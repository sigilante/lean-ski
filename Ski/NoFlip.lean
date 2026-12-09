import Ski.ReturnBase
open Term HnfS

/-!
# No flip: nothing that contains the second mark is applied to the first (UNIV-P4-FEEDBACK §198, §200, §202, §207)

Notes: `notes/UNIV-P4-FEEDBACK.md` §198, §200, §202; review §207.  From the probe `notes/checks/univ/probes/wzflip_Flip.lean`.

THE MARKS, and how they differ from `MonoRank` and `GrowthWall`.  Here the start is `x I K r`: the FIRST argument is the mark `I`, the SECOND the mark `K`, and there may be further arguments `r`.  In `MonoRank` and `GrowthWall` the start is `X K I`: the first argument is `K`, the second `I`, and there are no further arguments.  The two files use the marks in OPPOSITE roles.

The hand claim: in a head run, when an inert atom `b` that stood as an argument comes to the head, its first argument is the entry that followed it on the spine, or a term that contains `b`; so from `x a b ⋯` no `x` reaches `b a ⋯`.  Here `a = I`, `b = K`.  Head step: `S a b c r ⋯ → a c (b c) r ⋯`; a run `Hd` goes on only while the head is `S`.

WHAT IS PROVED.
* The invariant `Inv P t`: in every subterm `f c` of `t` (the spine of `t` included) in which `f` contains `K`, the argument `c` has the property `P`.  `inv_run`: a head run keeps `Inv P`, for every `P` such that (1) `P b`, `P c` give `P (b c)` and (2) `P (b c)` holds whenever `c` contains `K`.  For ALL terms; nothing is asked of the start but `Inv P`.
* `P = (· ≠ I)`, `NoKI t`: no subterm `f I` with `K` in `f`.  `noKI_run`: a head run keeps it.  `no_flip_inv`: from a term with `NoKI` no head run reaches `K I l`.
  `no_flip`: `x` without `K` (it may contain `I`), `r` with no entry that IS `I` and every entry with `NoKI`: no head run of `x I K r` reaches `K I l`.  `no_flip_S`: `x` over `S`, every entry of `r` without `K` and not `I`.  `no_flip_pure`: `x` and `r` over `S`.
* THE CONDITION ON THE FURTHER ARGUMENTS IS NEEDED, and it is more than "no further argument is literally `I`": no further argument may contain a subterm `f I` with `K` in `f` (so: all further arguments over `S` is enough; a further argument `K I` is not allowed).  `flips`: `S S I K I` comes in 2 steps to `K I (I K I)`; the `I` that `K` gets is the further argument, the entry that followed `K`, not the `I` that stood before it.  `flips_x`: the condition on `x` is needed too: `S K S I K` comes in 1 step to `K I (S I) K`, with the `K` of `x` at the head.
* `Arr t`: every argument of anything that contains `K` is `I`-free or contains `K`.  `arrival`: `x` without `K`, every entry of `r` `I`-free: when the head run of `x I K r` ends at `K c l`, `c` is `I`-free or contains `K`.  `arrival_gen`: the same for `r` whose entries have `Arr` and are `I`-free or contain `K`.
* `Built r c`: `c` is built from entries of `r` by application alone.  `arrival_built`: `x` and the entries of `r` without `K`: the first argument of `K` at its arrival contains `K` or is `Built r`: no part of `x` is in it, and not the `I` that stood before `K`.  `arrival_nil`: with no further arguments, the first argument of `K` contains `K`.

WHAT IS NOT PROVED.
* The hand claim's first clause as written ("IS the entry that followed it"): `arrival_built` gives "built from entries of `r`", not "is an entry of `r`", and "contains `K`", not "of the form `(y K)`".
* Nothing follows ONE occurrence of `K`: `Inv` speaks of all occurrences alike.  So `x` must be free of `K` (`flips_x`), and the entries of `r` are restricted (`flips`).
* `Hd` ends at the first term whose head is not `S`: "arrival" is the one arrival of `K` at the head of the whole term, and the statements say nothing if `I` arrives first or if no arrival happens.  Nothing about runs that go on after `K` or `I` is at the head: the rules of `K` and `I` do not keep `Inv` (`I K I → K I`).
* The marks are `K` and `I` only.  A run of the marked term is a run of a true term only while the marked head is `S`; no such transfer is stated here.
-/

namespace NoFlip
open ParityStack ParityReader
open SteeredLoop (on)
open Race (nK)

/-- The number of occurrences of `I`. -/
def nI : Term → Nat
  | .I => 1
  | .app f a => nI f + nI a
  | _ => 0

/-- In every subterm `f c` with `K` in `f`, the argument `c` has `P`. -/
def Inv (P : Term → Prop) : Term → Prop
  | .app f c => Inv P f ∧ Inv P c ∧ (nK f = 0 ∨ P c)
  | _ => True

theorem nK_app (f c : Term) : nK (f ⬝ c) = nK f + nK c := rfl

/-- A term without `K` has `Inv P`, for every `P`. -/
theorem inv_of_nK (P : Term → Prop) : ∀ {t : Term}, nK t = 0 → Inv P t
  | .S, _ => trivial
  | .K, _ => trivial
  | .I, _ => trivial
  | .app f c, h => by
    rw [nK_app] at h
    exact ⟨inv_of_nK P (Nat.eq_zero_of_add_eq_zero_right h), inv_of_nK P (Nat.eq_zero_of_add_eq_zero_left h),
      .inl (Nat.eq_zero_of_add_eq_zero_right h)⟩

/-- One head step of a term with head `S` keeps `Inv P`. -/
theorem inv_step {P : Term → Prop} (h1 : ∀ b c, P b → P c → P (b ⬝ c)) (h2 : ∀ b c, nK c ≠ 0 → P (b ⬝ c))
    {t u : Term} (h : Step t u) : hdS t = true → Inv P t → Inv P u := by
  induction h with
  | S a b c =>
    intro _ hi
    obtain ⟨⟨⟨_, ia, _⟩, ib, pb⟩, ic, pc⟩ := hi
    have ea : nK (S ⬝ a) = nK a := Nat.zero_add _
    have eab : nK (S ⬝ a ⬝ b) = nK a + nK b := by rw [nK_app, ea]
    rw [ea] at pb
    rw [eab] at pc
    refine ⟨⟨ia, ic, ?_⟩, ⟨ib, ic, ?_⟩, ?_⟩
    · exact pc.imp Nat.eq_zero_of_add_eq_zero_right id
    · exact pc.imp Nat.eq_zero_of_add_eq_zero_left id
    · rcases Nat.decEq (nK c) 0 with hc | hc
      · exact .inr (h2 b c hc)
      · rcases pb with ha | pb
        · exact .inl (by rw [nK_app, ha, hc])
        · rcases pc with hab | pc
          · exact .inl (by rw [nK_app, Nat.eq_zero_of_add_eq_zero_right hab, hc])
          · exact .inr (h1 b c pb pc)
  | K x y => intro hs; exact nomatch hs
  | I x => intro hs; exact nomatch hs
  | left x hf ih =>
    intro hs hi
    exact ⟨ih hs hi.1, hi.2.1, hi.2.2.imp (ReturnBase.nK_step hf) id⟩

/-- **A head run keeps `Inv P`.** -/
theorem inv_run {P : Term → Prop} (h1 : ∀ b c, P b → P c → P (b ⬝ c)) (h2 : ∀ b c, nK c ≠ 0 → P (b ⬝ c))
    {n : Nat} {t v : Term} (h : Hd n t v) : Inv P t → Inv P v := by
  induction h with
  | refl _ => exact id
  | step hs hd _ ih => exact fun hi => ih (inv_step h1 h2 (step?_sound hs) hd hi)

/-- `Inv P` of a term on further arguments gives `Inv P` of the term. -/
theorem inv_front (P : Term → Prop) : ∀ (l : List Term) {t : Term}, Inv P (on t l) → Inv P t
  | [], _, h => h
  | a :: l, t, h => (inv_front P l (t := t ⬝ a) h).1

/-- Further arguments that have `P` and `Inv P`. -/
theorem inv_on (P : Term → Prop) : ∀ (l : List Term) {t : Term}, Inv P t → (∀ e, e ∈ l → P e ∧ Inv P e) → Inv P (on t l)
  | [], _, h, _ => h
  | a :: l, t, h, hl =>
    inv_on P l (t := t ⬝ a) ⟨h, (hl a (List.mem_cons_self ..)).2, .inr (hl a (List.mem_cons_self ..)).1⟩
      fun e he => hl e (List.mem_cons_of_mem _ he)

/-- The start: `x` without `K` on `I`, `K` and further arguments. -/
theorem inv_start (P : Term → Prop) {x : Term} (hx : nK x = 0) {r : List Term} (hr : ∀ e, e ∈ r → P e ∧ Inv P e) :
    Inv P (on (x ⬝ I ⬝ K) r) :=
  inv_on P r ⟨⟨inv_of_nK P hx, trivial, .inl hx⟩, trivial, .inl (by rw [nK_app, hx]; rfl)⟩ hr

/-! ## Nothing that contains `K` is applied to `I` -/

/-- No subterm `f I` with `K` in `f`. -/
def NoKI : Term → Prop := Inv (· ≠ I)

/-- **A head run keeps `NoKI`**, from any term. -/
theorem noKI_run {n : Nat} {t v : Term} (h : Hd n t v) : NoKI t → NoKI v :=
  inv_run (fun _ _ _ _ e => nomatch e) (fun _ _ _ e => nomatch e) h

/-- From a term in which nothing with `K` is applied to `I`, no head run reaches `K I ⋯`. -/
theorem no_flip_inv {t : Term} (ht : NoKI t) (n : Nat) (l : List Term) : ¬ Hd n t (on K (I :: l)) := fun h => by
  have h3 : Inv (· ≠ I) (K ⬝ I) := inv_front _ l (noKI_run h ht)
  rcases h3.2.2 with e | e
  · exact nomatch e
  · exact e rfl

/-- **No flip**: `x` without `K`; no entry of `r` is `I`, and in no entry is something with `K` applied to `I`. -/
theorem no_flip {x : Term} (hx : nK x = 0) {r : List Term} (hr : ∀ e, e ∈ r → e ≠ I ∧ NoKI e) (n : Nat) (l : List Term) :
    ¬ Hd n (on (x ⬝ I ⬝ K) r) (on K (I :: l)) :=
  no_flip_inv (inv_start _ hx hr) n l

/-- `x` over `S`; the entries of `r` have no `K` and are not `I` (they may contain `I`). -/
theorem no_flip_S {x : Term} (hx : PureS x) {r : List Term} (hr : ∀ e, e ∈ r → e ≠ I ∧ nK e = 0) (n : Nat) (l : List Term) :
    ¬ Hd n (on (x ⬝ I ⬝ K) r) (on K (I :: l)) :=
  no_flip (EvenOdd.nK_pure hx) (fun e he => ⟨(hr e he).1, inv_of_nK _ (hr e he).2⟩) n l

/-- `x` and all further arguments over `S`. -/
theorem no_flip_pure {x : Term} (hx : PureS x) {r : List Term} (hr : ∀ e, e ∈ r → PureS e) (n : Nat) (l : List Term) :
    ¬ Hd n (on (x ⬝ I ⬝ K) r) (on K (I :: l)) :=
  no_flip_S hx (fun e he => And.intro (fun h => nomatch (h ▸ hr e he : PureS I)) (EvenOdd.nK_pure (hr e he))) n l

/-- **The condition on `r` is needed**: with the further argument `I`, `S S I K I` comes to `K I (I K I)`. -/
theorem flips : Hd 2 (on (S ⬝ S ⬝ I ⬝ K) [I]) (on K [I, I ⬝ K ⬝ I]) := .of_runH rfl

/-- **The condition on `x` is needed**: `x = S K S`, with a `K` of its own, on `I K`: that `K` comes to the head on `I`. -/
theorem flips_x : Hd 1 (on (S ⬝ K ⬝ S ⬝ I ⬝ K) []) (on K [I, S ⬝ I, K]) := .of_runH rfl

/-! ## The first argument of `K` at its arrival -/

/-- Every argument of anything that contains `K` is `I`-free or contains `K`. -/
def Arr : Term → Prop := Inv fun c => nI c = 0 ∨ nK c ≠ 0

theorem arr_run {n : Nat} {t v : Term} (h : Hd n t v) : Arr t → Arr v := by
  refine inv_run (fun b c hb hc => ?_) (fun b c hc => .inr ?_) h
  · rcases hb with hb | hb
    · rcases hc with hc | hc
      · exact .inl (show nI b + nI c = 0 by rw [hb, hc])
      · exact .inr (show nK b + nK c ≠ 0 from fun e => hc (Nat.eq_zero_of_add_eq_zero_left e))
    · exact .inr (show nK b + nK c ≠ 0 from fun e => hb (Nat.eq_zero_of_add_eq_zero_right e))
  · exact show nK b + nK c ≠ 0 from fun e => hc (Nat.eq_zero_of_add_eq_zero_left e)

/-- An `I`-free term has `Arr`. -/
theorem arr_of_nI : ∀ {t : Term}, nI t = 0 → Arr t
  | .S, _ => trivial
  | .K, _ => trivial
  | .I, _ => trivial
  | .app f c, h =>
    have h : nI f + nI c = 0 := h
    ⟨arr_of_nI (Nat.eq_zero_of_add_eq_zero_right h), arr_of_nI (Nat.eq_zero_of_add_eq_zero_left h),
      .inr (.inl (Nat.eq_zero_of_add_eq_zero_left h))⟩

/-- When `K` arrives with a first argument `c`, `c` is `I`-free or contains `K`; further arguments with `Arr`. -/
theorem arrival_gen {x : Term} (hx : nK x = 0) {r : List Term} (hr : ∀ e, e ∈ r → (nI e = 0 ∨ nK e ≠ 0) ∧ Arr e)
    {n : Nat} {c : Term} {l : List Term} (h : Hd n (on (x ⬝ I ⬝ K) r) (on K (c :: l))) : nI c = 0 ∨ nK c ≠ 0 := by
  have h3 : Inv (fun c => nI c = 0 ∨ nK c ≠ 0) (K ⬝ c) := inv_front _ l (arr_run h (inv_start _ hx hr))
  rcases h3.2.2 with e | e
  · exact nomatch e
  · exact e

/-- **The arrival of `K`**: `x` without `K`, further arguments `I`-free: the first argument of `K` is `I`-free or contains `K`. -/
theorem arrival {x : Term} (hx : nK x = 0) {r : List Term} (hr : ∀ e, e ∈ r → nI e = 0)
    {n : Nat} {c : Term} {l : List Term} (h : Hd n (on (x ⬝ I ⬝ K) r) (on K (c :: l))) : nI c = 0 ∨ nK c ≠ 0 :=
  arrival_gen hx (fun e he => ⟨.inl (hr e he), arr_of_nI (hr e he)⟩) h

/-! ## Sharper: the first argument is made of further arguments alone -/

/-- Built from entries of `r` by application alone. -/
inductive Built (r : List Term) : Term → Prop
  | mem {e : Term} : e ∈ r → Built r e
  | app {b c : Term} : Built r b → Built r c → Built r (b ⬝ c)

/-- Every argument of anything that contains `K` contains `K` or is built from entries of `r`. -/
def ArrB (r : List Term) : Term → Prop := Inv fun c => nK c ≠ 0 ∨ Built r c

theorem arrB_run (r : List Term) {n : Nat} {t v : Term} (h : Hd n t v) : ArrB r t → ArrB r v := by
  refine inv_run (fun b c hb hc => ?_) (fun b c hc => .inl ?_) h
  · rcases hb with hb | hb
    · exact .inl (show nK b + nK c ≠ 0 from fun e => hb (Nat.eq_zero_of_add_eq_zero_right e))
    · rcases hc with hc | hc
      · exact .inl (show nK b + nK c ≠ 0 from fun e => hc (Nat.eq_zero_of_add_eq_zero_left e))
      · exact .inr (.app hb hc)
  · exact show nK b + nK c ≠ 0 from fun e => hc (Nat.eq_zero_of_add_eq_zero_left e)

/-- **The arrival of `K`, sharper**: `x` and the entries of `r` without `K`: the first argument of `K` contains `K`,
or it is built from entries of `r` by application alone: no part of `x`, and not the `I` that stood before `K`. -/
theorem arrival_built {x : Term} (hx : nK x = 0) {r : List Term} (hr : ∀ e, e ∈ r → nK e = 0)
    {n : Nat} {c : Term} {l : List Term} (h : Hd n (on (x ⬝ I ⬝ K) r) (on K (c :: l))) : nK c ≠ 0 ∨ Built r c := by
  have h0 : ArrB r (on (x ⬝ I ⬝ K) r) := inv_start _ hx fun e he => ⟨.inr (.mem he), inv_of_nK _ (hr e he)⟩
  have h3 : Inv (fun c => nK c ≠ 0 ∨ Built r c) (K ⬝ c) := inv_front _ l (arrB_run r h h0)
  rcases h3.2.2 with e | e
  · exact nomatch e
  · exact e

theorem not_built_nil : ∀ {c : Term}, ¬ Built [] c
  | _, .mem h => nomatch h
  | _, .app h _ => not_built_nil h

/-- **No further arguments**: when `K` arrives in the run of `x I K` with an argument, its first argument contains `K`. -/
theorem arrival_nil {x : Term} (hx : nK x = 0) {n : Nat} {c : Term} {l : List Term} (h : Hd n (x ⬝ I ⬝ K) (on K (c :: l))) :
    nK c ≠ 0 :=
  (arrival_built (r := []) hx (fun _ he => nomatch he) h).elim id fun hb => (not_built_nil hb).elim


end NoFlip
