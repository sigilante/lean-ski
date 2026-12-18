import Ski.LetterCell
import Ski.RoutingLaw
open Term

/-!
# TapeCell: a pure-`S` tape cell cannot hand its stored rest to a continuation (Goal K part 1, obstruction)

THE QUESTION.  A closed pure-`S` `X_a` with `X_a R C0 C1 J… ↠ C_a R jk J…` (`StallLaw.trun`, `n` fixed, for all
`R C0 C1 J`): the tape cell that stores its rest `R` and hands it to the chosen continuation.  ANSWER: NO, for
either letter, in the question's layout AND in the program-first layout `P C0 C1 (X R) J…` (the `Spec` state
`u t J…` with `u = P C0 C1`, `t = X R`).  No cell was built; this file is the obstruction.

THE ARGUMENT LAW (new in this repository, elementary; a sibling of S19's closed-prefix lemma, not a restatement; `tstep_arg`, `trun_arg`).  `Arg r t`: at every node `f (x r)` of `t`, `f` is variable-free.
One head step `S y z a → y a (z a)` keeps it: the new nodes `y a`, `z a` have `y`, `z` inside `S y z`, the function
`a` was already a direct argument of.  So a variable stored as `X R` (`X` closed) is, for the whole run, a direct
argument ONLY OF CLOSED TERMS: it can never be the bare first argument of `C0`, `C1`, or any term with a variable
(`not_head_first`).  Both layouts start with `Arg 0` (`start_first`, `start_prog`), so `no_store_first`,
`no_store_prog`, and the refutations of the cell spec `no_tape_cell_first`, `no_tape_cell_prog`.  The law is stated
for `trun`, in which `K` and `I` heads simply stall (so `X`, `P` may contain `K`, `I` only vacuously); preservation
under the head `kstep` with `K`, `I` is expected but NOT proved, and the law FAILS under full (non-head) SKI
reduction (`X = S(KK)(S(K(SI))K)` gives `X R C0 C1 ↠ C1 R`, by hand).  Tails `J` with `Arg 0` and no bare `x 0`.
`lettercell_not_arg`: `LetterCell`'s start `S C0 C1 R` breaks `Arg` (`R` supplied bare after `C0`), which is why
`C0 R` is reachable there.

THE WRAPPED VARIANT (`C_a` receives `M R`, `M` closed; `R` recoverable by a closed context).
* `R` first: EXCLUDED, `no_wrapped_first` (a corollary of S19's "no C, no T", `Routing.no_T`) (closed pure-`S` `X`, any `q` whose variables are below `C_a`), by ORD
  (`Routing.no_T`, bridged from `trun` through `RoutingLaw.emb`).
* Program first: NOT excluded by either law.  It is reachable with `M = X` (no letter consumed): this is
  `LetterCell.cell true C0 C1 (X R) J`, i.e. `S S C0 C1 (X R) ↠ C1 (X R) …`.  OPEN: whether some `P`, `X_a` give
  `C_a (M_a R) …` with `M_a R` read like `R` (a `Rep` closed under a closed wrapper).  Any read of `R` itself must
  put `X R` at the head; nothing here says whether that can end with `C_a` holding a closed wrapper of `R`.

SCOPE.  `trun` (S-only head run) for the laws on `Tm`; `no_wrapped_first` uses `VSteps` (any reduct) via the
bridge, for `X` a closed pure-`S` `VTerm`, `J = []`.  `R, C0, C1 = x 0, x 1, x 2`.  The refutations specialise
the spec's `∀ R C0 C1 J` to variables and `J = []`.  Not claimed: that no Scott-style cell exists in general — what is refuted is a uniform cell whose tape is literally `X R` handing over BARE `R` under `trun`; the spec's `Rep` is more general (the wrapped route above, and routes where the rest travels bundled with `C_a`, remain).  Also not claimed: anything about closed tapes read non-uniformly
(a run that puts a closed `R` at the head is a read of `R`, outside the stored-rest question).
-/

namespace TapeCell

open StallLaw (Tm trun tstep thdS ton)

/-- `nv t`: no variable occurs in `t`. -/
def nv : Tm → Bool
  | .x _ => false
  | .app f a => nv f && nv a
  | _ => true

/-- `Arg r t`: at every application node `f (x r)` of `t` (the variable `x r` as a DIRECT argument), the function
part `f` has no variable. -/
def Arg (r : Nat) : Tm → Prop
  | .app f a => Arg r f ∧ Arg r a ∧ (a = .x r → nv f = true)
  | _ => True

/-- A head step keeps a variable-free term variable-free. -/
theorem tstep_nv : ∀ {t t' : Tm}, tstep t = some t' → nv t = true → nv t' = true
  | .app f a, t', h, hn => by
    simp only [nv, Bool.and_eq_true] at hn
    unfold tstep at h
    split at h
    · rename_i f' hf
      cases h
      simp only [nv, Bool.and_eq_true]
      exact ⟨tstep_nv hf hn.1, hn.2⟩
    · split at h
      · cases h
        simp only [nv, Bool.and_eq_true] at hn ⊢
        exact ⟨⟨hn.1.1.2, hn.2⟩, ⟨hn.1.2, hn.2⟩⟩
      · cases h
  | .S, _, h, _ => by simp [tstep] at h
  | .K, _, h, _ => by simp [tstep] at h
  | .I, _, h, _ => by simp [tstep] at h
  | .x _, _, h, _ => by simp [tstep] at h

/-- A head step never produces a bare variable. -/
theorem tstep_not_x : ∀ {t t' : Tm}, tstep t = some t' → ∀ r, t' ≠ .x r
  | .app f a, t', h, r => by
    unfold tstep at h
    split at h
    · cases h; exact fun e => by cases e
    · split at h
      · cases h; exact fun e => by cases e
      · cases h
  | .S, _, h, _ => by simp [tstep] at h
  | .K, _, h, _ => by simp [tstep] at h
  | .I, _, h, _ => by simp [tstep] at h
  | .x _, _, h, _ => by simp [tstep] at h

/-- **The argument law, one step.**  A head step keeps `Arg r`: a variable that is a direct argument only of
variable-free functions stays so.  (The rule `S y z a → y a (z a)` makes `a` a direct argument of `y` and `z`,
which were inside `S y z`, the function `a` was already a direct argument of.) -/
theorem tstep_arg {r : Nat} : ∀ {t t' : Tm}, tstep t = some t' → Arg r t → Arg r t'
  | .app f a, t', h, hA => by
    obtain ⟨hf, ha, hfa⟩ := hA
    unfold tstep at h
    split at h
    · rename_i f' hf'
      cases h
      exact ⟨tstep_arg hf' hf, ha, fun e => tstep_nv hf' (hfa e)⟩
    · split at h
      · rename_i y z
        cases h
        obtain ⟨⟨_, hy, hSy⟩, hz, hSyz⟩ := hf
        refine ⟨⟨hy, ha, fun e => ?_⟩, ⟨hz, ha, fun e => ?_⟩, fun e => by cases e⟩
        · have := hfa e; simp only [nv, Bool.and_eq_true] at this; exact this.1.2
        · have := hfa e; simp only [nv, Bool.and_eq_true] at this; exact this.2
      · cases h
  | .S, _, h, _ => by simp [tstep] at h
  | .K, _, h, _ => by simp [tstep] at h
  | .I, _, h, _ => by simp [tstep] at h
  | .x _, _, h, _ => by simp [tstep] at h

/-- **The argument law** for the `S`-only head run. -/
theorem trun_arg {r : Nat} : ∀ (n : Nat) {t u : Tm}, trun n t = some u → Arg r t → Arg r u
  | 0, t, u, h, hA => by simp only [trun, Option.some.injEq] at h; exact h ▸ hA
  | n + 1, t, u, h, hA => by
    unfold trun at h
    split at h
    · cases h1 : tstep t with
      | none => rw [h1] at h; cases h
      | some t₁ => rw [h1] at h; exact trun_arg n h (tstep_arg h1 hA)
    · cases h

/-- `Arg` of a spine gives `Arg` of its head part. -/
theorem arg_ton_head {r : Nat} : ∀ (l : List Tm) {t : Tm}, Arg r (ton t l) → Arg r t
  | [], _, h => h
  | a :: l, t, h => (arg_ton_head l (t := .app t a) h).1

/-- `Arg` of a spine from its parts: no item is the bare `x r`, and every item has `Arg r`. -/
theorem arg_ton {r : Nat} : ∀ (l : List Tm) {t : Tm}, Arg r t → (∀ a ∈ l, Arg r a ∧ a ≠ .x r) → Arg r (ton t l)
  | [], _, h, _ => h
  | a :: l, t, h, hl => by
    obtain ⟨ha, hne⟩ := hl a (List.mem_cons_self ..)
    exact arg_ton l (t := .app t a) ⟨h, ha, fun e => absurd e hne⟩ (fun b hb => hl b (List.mem_cons_of_mem _ hb))

/-- **No function with a variable takes the bare `x r` as its first argument, under `Arg r`.** -/
theorem not_head_first {r : Nat} {C u : Tm} (hC : nv C = false) (hA : Arg r u) (rest : List Tm) :
    u ≠ ton C (.x r :: rest) := fun e => by
  rw [e] at hA
  have := (arg_ton_head rest (t := .app C (.x r)) hA).2.2 rfl
  rw [hC] at this; cases this

/-- A variable-free term has `Arg r`. -/
theorem arg_of_nv {r : Nat} : ∀ {t : Tm}, nv t = true → Arg r t
  | .app f a, h => by
    simp only [nv, Bool.and_eq_true] at h
    exact ⟨arg_of_nv h.1, arg_of_nv h.2, fun _ => h.1⟩
  | .S, _ => trivial
  | .K, _ => trivial
  | .I, _ => trivial
  | .x _, h => by cases h

/-- The variable `x i`. -/
def v (i : Nat) : Tm := .x i

/-- The stored tape `X R` (closed `X`) has `Arg 0`. -/
theorem arg_tape {X : Tm} (hX : nv X = true) : Arg 0 (.app X (v 0)) := ⟨arg_of_nv hX, trivial, fun _ => hX⟩

/-- Start of the question's layout `X R C0 C1 J…` (`R, C0, C1 = x 0, x 1, x 2`). -/
theorem start_first {X : Tm} (hX : nv X = true) {J : List Tm} (hJ : ∀ j ∈ J, Arg 0 j ∧ j ≠ .x 0) :
    Arg 0 (ton X (v 0 :: v 1 :: v 2 :: J)) :=
  arg_ton (v 1 :: v 2 :: J) (t := .app X (v 0)) (arg_tape hX) (fun a ha => by
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨trivial, by simp [v]⟩
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨trivial, by simp [v]⟩
    exact hJ a ha)

/-- Start of the program-first layout `P C0 C1 (X R) J…` (the `Spec` state `u t J…` with `u = P C0 C1`, `t = X R`). -/
theorem start_prog {P X : Tm} (hP : nv P = true) (hX : nv X = true) {J : List Tm}
    (hJ : ∀ j ∈ J, Arg 0 j ∧ j ≠ .x 0) : Arg 0 (ton P (v 1 :: v 2 :: .app X (v 0) :: J)) :=
  arg_ton _ (arg_of_nv hP) (fun a ha => by
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨trivial, by simp [v]⟩
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨trivial, by simp [v]⟩
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨arg_tape hX, by simp [v]⟩
    exact hJ a ha)

/-- **No stored rest, `R` first.**  For every variable-free `X`, every count `n` and every tail `J` (no item is
`x 0` or has `x 0` as a direct argument of a non-closed function), the run from `X R C0 C1 J…` never reaches
`C R rest…` for any `C` containing a variable (in particular `C = C0`, `C = C1`). -/
theorem no_store_first {X : Tm} (hX : nv X = true) {J : List Tm} (hJ : ∀ j ∈ J, Arg 0 j ∧ j ≠ .x 0)
    {n : Nat} {u : Tm} (h : trun n (ton X (v 0 :: v 1 :: v 2 :: J)) = some u) {C : Tm} (hC : nv C = false)
    (rest : List Tm) : u ≠ ton C (v 0 :: rest) :=
  not_head_first hC (trun_arg n h (start_first hX hJ)) rest

/-- **No stored rest, program first.**  The same for `P C0 C1 (X R) J…` with `P`, `X` variable-free. -/
theorem no_store_prog {P X : Tm} (hP : nv P = true) (hX : nv X = true) {J : List Tm}
    (hJ : ∀ j ∈ J, Arg 0 j ∧ j ≠ .x 0) {n : Nat} {u : Tm}
    (h : trun n (ton P (v 1 :: v 2 :: .app X (v 0) :: J)) = some u) {C : Tm} (hC : nv C = false)
    (rest : List Tm) : u ≠ ton C (v 0 :: rest) :=
  not_head_first hC (trun_arg n h (start_prog hP hX hJ)) rest

/-- **The tape cell of the question does not exist** (either letter): no variable-free `X` and count `n` with
`X R C0 C1 J… ↠ C R jk J…`, `C ∈ {C0, C1}`, for all `R C0 C1 J` (`jk` may depend on `R C0 C1`). -/
theorem no_tape_cell_first : ¬ ∃ (X : Tm) (n : Nat), nv X = true ∧ ∀ R C0 C1 : Tm, ∀ J : List Tm,
    ∃ C jk, (C = C0 ∨ C = C1) ∧ trun n (ton X (R :: C0 :: C1 :: J)) = some (ton C (R :: jk ++ J)) := by
  rintro ⟨X, n, hX, hcell⟩
  obtain ⟨C, jk, hC, h⟩ := hcell (v 0) (v 1) (v 2) []
  have hC' : nv C = false := by rcases hC with rfl | rfl <;> rfl
  exact no_store_first hX (J := []) (fun _ h => by cases h) h hC' (jk ++ []) rfl

/-- **Nor in the program-first layout**: no variable-free `P`, `X` and count `n` with
`P C0 C1 (X R) J… ↠ C R jk J…`, `C ∈ {C0, C1}`, for all `R C0 C1 J`. -/
theorem no_tape_cell_prog : ¬ ∃ (P X : Tm) (n : Nat), nv P = true ∧ nv X = true ∧ ∀ R C0 C1 : Tm,
    ∀ J : List Tm, ∃ C jk, (C = C0 ∨ C = C1) ∧
      trun n (ton P (C0 :: C1 :: .app X R :: J)) = some (ton C (R :: jk ++ J)) := by
  rintro ⟨P, X, n, hP, hX, hcell⟩
  obtain ⟨C, jk, hC, h⟩ := hcell (v 0) (v 1) (v 2) []
  have hC' : nv C = false := by rcases hC with rfl | rfl <;> rfl
  exact no_store_prog hP hX (J := []) (fun _ h => by cases h) h hC' (jk ++ []) rfl

/-- Sharpness: `LetterCell`'s start `S C0 C1 R` (R supplied bare after the continuations) violates `Arg` for
`R = x 2`, which is why `C0 R` is reachable there. -/
theorem lettercell_not_arg : ¬ Arg 2 (ton (LetterCell.d false) [v 0, v 1, v 2]) := fun h => by
  have := h.2.2 rfl
  cases this

/-! ## The wrapped variant in the `R`-first layout: excluded by ORD (`Routing.no_T`)

Variant: `C_a` receives `R' = M R` (`M` closed) instead of `R`.  `Arg` allows this; in the `R`-first layout the
order invariant forbids it, since `μ (M R) = R < C_a`.  Bridge from `trun` to `VSteps` via `RoutingLaw.emb`. -/

section Wrapped
open PureSBasics.Open
open RoutingLaw (emb trun_emb)

/-- Head reduction is reduction. -/
theorem hsteps_vsteps {t u : VTerm} (h : Horizon.HSteps t u) : VSteps t u := by
  induction h with
  | refl t => exact .refl t
  | step s _ ih => exact .step s.vstep ih

theorem emb_inj : ∀ {s t : VTerm}, emb s = emb t → s = t
  | .S, .S, _ => rfl
  | .var _, .var _, h => by cases h; rfl
  | .app f a, .app g b, h => by
    have e : Tm.app (emb f) (emb a) = Tm.app (emb g) (emb b) := h
    injection e with e1 e2
    rw [emb_inj e1, emb_inj e2]
  | .S, .var _, h => by cases h
  | .S, .app _ _, h => by cases h
  | .var _, .S, h => by cases h
  | .var _, .app _ _, h => by cases h
  | .app _ _, .S, h => by cases h
  | .app _ _, .var _, h => by cases h

/-- A spine prefix of an image is the image of a subterm. -/
theorem ton_sub : ∀ (rest : List Tm) {T : Tm} {u : VTerm}, emb u = ton T rest → ∃ s, Routing.Sub s u ∧ emb s = T
  | [], _, u, h => ⟨u, .refl u, h⟩
  | a :: rest, T, u, h => by
    obtain ⟨s, hs, es⟩ := ton_sub rest (T := .app T a) h
    match s, es with
    | .app s1 s2, es =>
      have e : Tm.app (emb s1) (emb s2) = Tm.app T a := es
      injection e with e1 _
      exact ⟨s1, Routing.Sub.trans (.left s2 (.refl s1)) hs, e1⟩

/-- **No wrapped rest, `R` first.**  For closed pure-`S` `X`, `c ∈ {1, 2}` (`C0`, `C1`) and any `q` all of whose
variables are below `c` (e.g. `q = M R`, `M` closed), the head run from `X R C0 C1` never reaches `C_c q rest…`. -/
theorem no_wrapped_first {X : VTerm} (hX : Routing.vc X = true) {c : Nat} {q : VTerm}
    (hq : ∀ m, 0 < occ m q → m < c) {n : Nat} {u' : Tm}
    (h : trun n (ton (emb X) [v 0, v 1, v 2]) = some u') (rest : List Tm) :
    u' ≠ ton (.x c) (emb q :: rest) := fun e => by
  have h' : trun n (emb (vapps X [0, 1, 2])) = some u' := h
  obtain ⟨u, eu, hs⟩ := trun_emb n h'
  rw [e] at eu
  obtain ⟨s, hsub, es⟩ := ton_sub rest (T := .app (.x c) (emb q)) eu
  have : s = .app (.var c) q := emb_inj es
  subst this
  exact Routing.no_T (by decide) hX (hsteps_vsteps hs) hq hsub

end Wrapped

end TapeCell
