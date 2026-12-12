import Ski.FirstArrival
import Ski.MoveStep
open Term

/-!
# MoveData: a fixed program with a growing data entry; the move instruction is NOT reached; the late law

Notes: `notes/UNIV-P4-FEEDBACK.md` §262–§277 (the thread: escape E2 of §276, the seed of §277).  No script, no search,
no `#eval`: the law was found by hand and is proved; the two runs below were predicted by hand and checked by the
kernel (`.of_runH rfl`), both at the first check.

NOT REACHED.  No theorem here states a start, a round, a loop, a made tower or a halt.

PROVED (generic run `StallLaw.trun`: `S` rule only, `K`, `I` inert, variables never contracted):
* `late_args` (THE LATE LAW): a closed term on `x n, …, x (n + k - 1)` whose generic run ends with `x i` at the head on
  `u`: every item of `u` contains a variable `x j` with `j ≥ i`.  Behind it: `late_run`, the invariant `Late`
  ("at every application `f a`, `req f ≤ mv a`": `mv` is one more than the largest variable index, `req` is `mv` of
  the last argument, or `i + 1` for a bare `x i`) holds at the start (`late_init`) and is kept by every step
  (`late_step`).  So in any term of such a run an entry is only ever applied to terms holding itself or a later
  entry, and the items of the spine have non-decreasing `mv`.
* `data_take` (the law at the take of the thread): for EVERY closed program `k`: if `k` on generic
  `[x 1 (data), x 2 (new handle), x 3 (a x), x 4 (junk), x 5 (w)]` brings `x 2` up on `u` after `m` steps, then for
  every `P`, `a`, `v`, `w` the handle `S (un P) a` fired on `k v` with `w` comes in `5 + m` steps to the new handle
  `S P (k v)` on the instances of `u`, and every item of `u` contains one of `x 2 … x 5`.  `data_first`: the generic
  first arrival there is `x 1` (the data fired) or `x 2` (`FirstArrival`).
* `cc_walk` (FAILED DESIGN 2, the seed's entry-1 branch with the layer `cc`): the visitor tower `ct X r` (`r` layers
  `cc ·` on `X`) on `[h, A, rest…]` comes in exactly `3 r` steps to the bottom `X` on
  `[h, A, j 0, …, j (r - 1), rest…]`, `j i = h (ct X i h) A`.  `cc_layer`: one layer, 3 steps.
* `relay_data` (FAILED DESIGN 1, relay as data, kernel `rfl`): start `S (un (un (un P))) (S S (S S)) (S S B) w`:
  23 steps to `h2` on `[h3, …]` (end term exact in the statement), `h2 = S (un P) (S S (S S) (S S B))` the handle
  of the second take, `h3 = S P x2` the handle of the third, `x2 = S S (S S B) h2` the third visitor.
WHAT THE THEOREMS SAY FOR THE THREAD (readings, by hand, from the statements above).
* A program `k` whose data entry is PASSIVE (never brought to the head) cannot, in the generic run after the take,
  fire the new handle on `k` applied to a function of the data, nor on any term built from the data and constants:
  the first item of `u` holds the new handle, `a x`, the junk or `w` (`data_take`).  With two or more data entries
  the new handle cannot even come first (`FirstArrival.first_arrival`, `n = 1`).  So in this thread the data must be
  brought to the head (data-directed), or the next visitor holds one of the take's later entries.
* `relay_data`: the family `x (r + 1) = x (r - 1) x r` does not continue: the third visitor is `S S x0 h2`, not
  `x0 (x(-1) x0)`; it holds the second round's handle and, fired, brings that handle up on the new handle `h3`.  If
  `take_unit` is applied there (not stated here), `h2` takes again from `un P`, the remainder that `h3` holds.
* `cc_walk`: the data-directed branch with layers `cc`: the bottom gets the handle and `a x` at fixed places but the
  junk `j i` (each a firing of the current handle `h`) stands before the rest, so the take's junk and `w` are at
  places `r + 3`, `r + 4`, growing with the round; and by `late_args` the bottom (closed) fires `h` only on terms
  holding `h` itself, `A`, a junk item or a later entry (generic run of the bottom).
WHAT THIS IS NOT.  No move, no round, no family closed, no start of fixed size, no halt.  `late_args` is about the
GENERIC run up to its end (data as variables); it says nothing after a variable arrives, nor about runs where the data
is fired (the real run then follows the data), nor about real terms beyond `lift`.  "Contains `x j`" is about the
template; the real item contains the instance of `x j` as a subterm (not stated as a theorem here).  `relay_data` and
`cc_walk` stop at the stated terms.  Nothing about machines or universality.
FAILED DESIGNS.  (1) relay as data, `relay_data`; (2) visitor tower with layer `cc`, `cc_walk`; (3) fixed program with
passive data: excluded at the first arrival by `data_take`.  By hand, not proved: no layer
was found that passes `[h, X, w]` to the tower below with `h` and `w` bare at the same places.
AFTER REVIEW (§279; this block corrects the prose above where they differ).  `late_args` and the second conjunct of
`data_take` are about the OPEN TEMPLATE of the generic run, not about the real terms.  What is excluded: a template of
the handle's argument over `x 1` (the data) and closed code alone.  What is NOT excluded: real arguments built from the
data and closed code, because the take's own entries `a (k v)`, the junk and `w` are themselves built from `v` and closed
terms.  Kernel-checked instance (review, in a separate file): `k = S S` has template first item `x 3`, so the handle is fired on
`a (k v)`; with `a = S S` that is `k (k v)`.  So "(3) fixed program with passive data: excluded" above is too strong:
only the template over `x 1` and closed code is excluded at the first arrival; continuations through `a x` and `w`
remain open, and `relay_data` pins one instance only.  At `i = n` the late law says only that every item is open.
"Stale", "brings that handle up", "the next visitor holds" are readings; `cc_walk` is not connected to a take by any
theorem; with `r` layers the junk and `w` stand `r` places further back (one place per layer).  Runs that never reach
a variable head, and everything after the first arrival, are unconstrained.
-/
namespace MoveData
open StallLaw (Tm tstep thdS trun ton xs inst cl lift inst_ton inst_cl thd targs)
open FirstArrival (vfree thd_S ton_thd_targs tstep_ton)
open PausedCounter (un)
open ParityStack (Hd)
open SteeredLoop (on)
open MoveParts (nh tj take_unit)

/-! ## The late law -/

/-- One more than the largest index of a variable in `t`; `0` if `t` has no variable. -/
def mv : Tm → Nat
  | .x i => i + 1
  | .app f a => max (mv f) (mv a)
  | _ => 0

/-- What an argument of `t` must reach: `i + 1` for the bare variable `x i`, `mv` of the last argument for an
application, `0` for a constant. -/
def req : Tm → Nat
  | .x i => i + 1
  | .app _ a => mv a
  | _ => 0

/-- THE LATE INVARIANT: at every application `f a` in `t`, `req f ≤ mv a`. -/
def Late : Tm → Prop
  | .app f a => Late f ∧ Late a ∧ req f ≤ mv a
  | _ => True

/-- The variable `x j` occurs in `t`. -/
def occ (j : Nat) : Tm → Prop
  | .x i => i = j
  | .app f a => occ j f ∨ occ j a
  | _ => False

/-- The invariant along an argument list, starting from the bound `r`. -/
def Lch : Nat → List Tm → Prop
  | _, [] => True
  | r, v :: l => Late v ∧ r ≤ mv v ∧ Lch (mv v) l

theorem req_le : ∀ t : Tm, req t ≤ mv t
  | .x _ => Nat.le_refl _
  | .app f a => Nat.le_max_right (mv f) (mv a)
  | .S => Nat.le_refl _
  | .K => Nat.le_refl _
  | .I => Nat.le_refl _

theorem late_ton : ∀ (l : List Tm) (h : Tm), Late (ton h l) ↔ Late h ∧ Lch (req h) l
  | [], h => ⟨fun hh => ⟨hh, trivial⟩, fun hh => hh.1⟩
  | v :: l, h => by
    show Late (ton (.app h v) l) ↔ _
    rw [late_ton l (.app h v)]
    show (Late h ∧ Late v ∧ req h ≤ mv v) ∧ Lch (mv v) l ↔ Late h ∧ Late v ∧ req h ≤ mv v ∧ Lch (mv v) l
    exact ⟨fun ⟨⟨a, b, c⟩, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨⟨a, b, c⟩, d⟩⟩

theorem lch_le : ∀ (l : List Tm) (r : Nat), Lch r l → ∀ v ∈ l, r ≤ mv v
  | [], _, _, _, hv => absurd hv List.not_mem_nil
  | w :: l, r, ⟨_, hr, hl⟩, v, hv => by
    rcases List.mem_cons.mp hv with e | e
    · subst e; exact hr
    · exact Nat.le_trans hr (lch_le l (mv w) hl v e)

/-- One generic step keeps the invariant. -/
theorem late_step {t t' : Tm} (hL : Late t) (hs : thdS t = true) (h : tstep t = some t') : Late t' := by
  have e : t = ton .S (targs t) := by
    have := ton_thd_targs t; rw [thd_S hs] at this; exact this.symm
  generalize targs t = l at e
  subst e
  match l, h, hL with
  | [], h, _ => cases h
  | [_], h, _ => cases h
  | [_, _], h, _ => cases h
  | i1 :: i2 :: i3 :: R, h, hL =>
    have h3 : tstep (ton .S (i1 :: i2 :: i3 :: R)) = some (ton i1 (i3 :: .app i2 i3 :: R)) :=
      tstep_ton R (f := .app (.app (.app .S i1) i2) i3) rfl
    rw [h3] at h
    cases h
    obtain ⟨_, ⟨l1, _, l2, r12, l3, r23, lR⟩⟩ := (late_ton _ _).mp hL
    have hm : max (mv i2) (mv i3) = mv i3 := Nat.max_eq_right r23
    refine (late_ton _ _).mpr ⟨l1, l3, Nat.le_trans (req_le i1) (Nat.le_trans r12 r23),
      ⟨l2, l3, Nat.le_trans (req_le i2) r23⟩, Nat.le_max_right _ _, ?_⟩
    show Lch (max (mv i2) (mv i3)) R
    rw [hm]; exact lR

theorem late_run : ∀ (m : Nat) {t v : Tm}, Late t → trun m t = some v → Late v
  | 0, t, v, hL, h => by
    simp only [trun, Option.some.injEq] at h
    subst h; exact hL
  | m + 1, t, v, hL, h => by
    cases hs : thdS t with
    | false => simp [trun, hs] at h
    | true =>
      cases h1 : tstep t with
      | none => simp [trun, hs, h1] at h
      | some t₁ =>
        simp only [trun, hs, h1, if_true, Option.bind_some] at h
        exact late_run m (late_step hL hs h1) h

theorem late_closed : ∀ t : Tm, vfree t = true → Late t ∧ mv t = 0
  | .S, _ => ⟨trivial, rfl⟩
  | .K, _ => ⟨trivial, rfl⟩
  | .I, _ => ⟨trivial, rfl⟩
  | .x _, h => by cases h
  | .app f a, h => by
    have hf : vfree f = true := FirstArrival.and_l h
    have ha : vfree a = true := FirstArrival.and_r h
    obtain ⟨lf, mf⟩ := late_closed f hf
    obtain ⟨la, ma⟩ := late_closed a ha
    have rf : req f = 0 := Nat.le_zero.mp (mf ▸ req_le f)
    refine ⟨⟨lf, la, by rw [rf]; exact Nat.zero_le _⟩, ?_⟩
    show max (mv f) (mv a) = 0
    rw [mf, ma]; rfl

theorem lch_xs : ∀ (k n r : Nat), r ≤ n + 1 → Lch r (xs n k)
  | 0, _, _, _ => trivial
  | k + 1, n, _, hr => ⟨trivial, hr, lch_xs k (n + 1) (n + 1) (Nat.le_succ _)⟩

theorem late_init {t : Tm} (ht : vfree t = true) (n k : Nat) : Late (ton t (xs n k)) := by
  obtain ⟨lt, mt⟩ := late_closed t ht
  have rt : req t = 0 := Nat.le_zero.mp (mt ▸ req_le t)
  exact (late_ton _ _).mpr ⟨lt, lch_xs k n _ (by rw [rt]; exact Nat.zero_le _)⟩

theorem occ_of_mv : ∀ (v : Tm) {i : Nat}, i < mv v → ∃ j, i ≤ j ∧ occ j v
  | .x j, _, h => ⟨j, Nat.le_of_lt_succ h, rfl⟩
  | .app f a, i, h => by
    rcases Nat.le_total (mv f) (mv a) with e | e
    · have h' : i < mv a := by
        have : max (mv f) (mv a) = mv a := Nat.max_eq_right e
        show i < mv a; rw [← this]; exact h
      obtain ⟨j, hj, oj⟩ := occ_of_mv a h'
      exact ⟨j, hj, .inr oj⟩
    · have h' : i < mv f := by
        have : max (mv f) (mv a) = mv f := Nat.max_eq_left e
        show i < mv f; rw [← this]; exact h
      obtain ⟨j, hj, oj⟩ := occ_of_mv f h'
      exact ⟨j, hj, .inl oj⟩
  | .S, _, h => absurd h (Nat.not_lt_zero _)
  | .K, _, h => absurd h (Nat.not_lt_zero _)
  | .I, _, h => absurd h (Nat.not_lt_zero _)

/-- **THE LATE LAW.**  A closed term (`S`, `K`, `I`; `K` and `I` inert) on the variables `x n, …, x (n + k - 1)`:
if the generic head run ends with `x i` at the head on `u`, then EVERY item of `u` contains a variable `x j` with
`j ≥ i`.  (An entry is only ever applied to terms holding itself or a later entry.) -/
theorem late_args {t : Tm} (ht : vfree t = true) {n k m i : Nat} {u : List Tm}
    (h : trun m (ton t (xs n k)) = some (ton (.x i) u)) : ∀ v ∈ u, ∃ j, i ≤ j ∧ occ j v := by
  have hL := late_run m (late_init ht n k) h
  obtain ⟨_, hc⟩ := (late_ton _ _).mp hL
  intro v hv
  exact occ_of_mv v (lch_le u _ hc v hv)


/-! ## The law at a take whose visitor is a program on one data entry -/

/-- The entries of `k` after a take on the visitor `k v`: data `v`, new handle, `a (k v)`, junk, `w`. -/
def ev (v h A J w : Term) : Nat → Term
  | 1 => v
  | 2 => h
  | 3 => A
  | 4 => J
  | 5 => w
  | _ => .S

/-- **THE TAKE ON A PROGRAM WITH A DATA ENTRY.**  For every closed program `k`: if `k` on generic entries
`[x 1 (data), x 2 (new handle), x 3 (a x), x 4 (junk), x 5 (w)]` brings `x 2` to the head on `u` after `m` steps, then
for every input `P`, slot `a`, data `v`, last argument `w`, the handle `S (un P) a` fired on `k v` with `w` comes in
`5 + m` steps to the new handle `S P (k v)` on the instances of `u`, and every item of `u` contains one of
`x 2 … x 5`: the new handle is never fired (in this generic run) on a term built from the data and constants alone. -/
theorem data_take (k : Term) {m : Nat} {u : List Tm} (hg : trun m (ton (cl k) (xs 1 5)) = some (ton (.x 2) u))
    (P a v w : Term) :
    Hd (5 + m) (S ⬝ un P ⬝ a ⬝ (k ⬝ v) ⬝ w)
      (on (nh P (k ⬝ v)) (u.map (inst (ev v (nh P (k ⬝ v)) (a ⬝ (k ⬝ v)) (tj P (k ⬝ v) (a ⬝ (k ⬝ v))) w)))) ∧
    ∀ t ∈ u, ∃ j, 2 ≤ j ∧ occ j t := by
  refine ⟨?_, late_args (FirstArrival.vfree_cl k) hg⟩
  have h1 := take_unit P a (k ⬝ v) w
  have h2 := lift (ev v (nh P (k ⬝ v)) (a ⬝ (k ⬝ v)) (tj P (k ⬝ v) (a ⬝ (k ⬝ v))) w) hg
  rw [inst_ton, inst_ton, inst_cl] at h2
  exact h1.trans h2

/-- The two cases of `FirstArrival` at this take: the data or the new handle comes first. -/
theorem data_first (k : Term) {m i : Nat} {u : List Tm} (hg : trun m (ton (cl k) (xs 1 5)) = some (ton (.x i) u)) :
    i = 1 ∨ i = 2 := FirstArrival.first_arrival (FirstArrival.vfree_cl k) hg

/-! ## Failed designs, pinned -/

open KeepWalk (cc)

/-- The visitor tower of the seed with the layer `cc`: `r` layers `cc ·` on the bottom `X`. -/
def ct (X : Term) : Nat → Term
  | 0 => X
  | r + 1 => cc ⬝ ct X r

/-- One `cc` layer passes its two entries and puts junk third: 3 steps. -/
theorem cc_layer (x h A : Term) (rest : List Term) :
    Hd 3 (on (cc ⬝ x) (h :: A :: rest)) (on x (h :: A :: (h ⬝ (x ⬝ h) ⬝ A) :: rest)) :=
  SameCopy.over (l := [h, A, h ⬝ (x ⬝ h) ⬝ A]) (t := cc ⬝ x ⬝ h ⬝ A) (.of_runH rfl) rest

/-- FAILED DESIGN (seed (1), entry 1 first, layer `cc`): the visitor tower `ct X r` on `[h, A, rest…]` comes in
`3 r` steps to its bottom `X` on `[h, A, j 0, …, j (r - 1), rest…]`, `j i = h (ct X i h) A`: the `r` junk items
stand between `A` and the rest. -/
theorem cc_walk (X h A : Term) : ∀ (r : Nat) (rest : List Term),
    Hd (3 * r) (on (ct X r) (h :: A :: rest))
      (on X (h :: A :: ((List.range r).map (fun i => h ⬝ (ct X i ⬝ h) ⬝ A) ++ rest)))
  | 0, rest => .refl _
  | r + 1, rest => by
    have h1 := cc_layer (ct X r) h A rest
    have h2 := cc_walk X h A r ((h ⬝ (ct X r ⬝ h) ⬝ A) :: rest)
    have e : (List.range r).map (fun i => h ⬝ (ct X i ⬝ h) ⬝ A) ++ (h ⬝ (ct X r ⬝ h) ⬝ A) :: rest =
        (List.range (r + 1)).map (fun i => h ⬝ (ct X i ⬝ h) ⬝ A) ++ rest := by
      rw [List.range_succ, List.map_append, List.append_assoc]; rfl
    rw [e] at h2
    exact (h1.trans h2).cast (by rw [Nat.mul_succ, Nat.add_comm])

/-- FAILED DESIGN (relay as data, `x (r + 1) = x (r - 1) x r`, layer `S S`): visitors `S S (S S)`, then `S S B`, from
the start with three units: 23 steps.  The third visitor is NOT `x 0 x 1` but `S S x0 h2`, holding the second
round's handle `h2 = S (un P) (x(-1) x0)`; firing it brings that STALE handle up on the new handle `h3`. -/
theorem relay_data (P B w : Term) :
    let xm := S ⬝ S ⬝ (S ⬝ S)
    let x0 := S ⬝ S ⬝ B
    let A1 := xm ⬝ x0
    let h1 := nh (un (un P)) x0
    let w1 := B ⬝ h1 ⬝ A1
    let h2 := nh (un P) A1
    let x2 := S ⬝ S ⬝ x0 ⬝ h2
    let h3 := nh P x2
    Hd 23 (S ⬝ un (un (un P)) ⬝ xm ⬝ x0 ⬝ w)
      (on h2 [h3, x0 ⬝ h2 ⬝ h3, A1 ⬝ x2, tj P x2 (A1 ⬝ x2), B ⬝ h2 ⬝ x2, x0 ⬝ A1, tj (un P) A1 (x0 ⬝ A1), w1,
        tj (un (un P)) x0 A1, w]) := by
  intro xm x0 A1 h1 w1 h2 x2 h3
  exact .of_runH rfl

end MoveData
