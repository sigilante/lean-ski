import Ski.Alternation

/-!
# Interleave: the interleaved layout `(c, k0, c, k1)`, tags before `k1` (Goal O, part 2)

S-only head run `StallLaw.trun`.  `c = S S`.  The read of a letter `x` from the state `(c, K0, c, Z)` is
`rd x R K0 Z = S x R c K0 c Z` (`R = x 7`, `K0 = x 0`, `Z = x 1` generic, or arbitrary terms in the traces).
In this layout the alternation law is silent: the chain `c` is a front item of `k1` at time 0.

PROVED.
* `read_S` (all `R`, `K0`, `K1`; 4 steps): the letter `S` gives `R c K0 c (K0 (R c K0) c) K1`: the state comes
  back with a `K0`-headed tag at slot 3, BEFORE `K1` (the authorized search's observation, here kernel-checked).
  `word_SS` (8 steps): read twice, the tags stack before `K1`: `R c K0 c T' T K1`.
* `second_read` (genericity, EVERY closed pure-`S` letter `x`): if read 1 with generic `k1 = x 1` reaches `w` in
  `n` steps, then from the state left by a previous read that put a tag `T` at slot 3, `rd x R K0 T` followed by
  ANY rest `r` (holding `K1` and older tags) reaches `w[T/x 1]` applied to `r`, in the same `n` steps.
* `tag_before_k1_obstructed`: hence, for every closed pure-`S` letter `x` whose read 1 stops at an `R`-headed
  term, the second read after a tag `T` not headed by `k1` (e.g. the `K0`-tag of `read_S`) stops at an `R`-headed
  term (the unique stopping term, `stop_unique`) whose slot-3 item is NOT headed by `k1`: `K1`, which stands
  behind the tag, is never reached (it lies in the hidden rest, by `second_read`).  So in the layout with tags inserted before `k1`, no such letter can tag `k1` on
  a read that follows a `k0`-tag, where a read means: the run stops `R`-headed with at least 4 arguments and the tag at slot 3.  Under that definition the word "0 then 1" cannot be read.  This is a law over all closed letters whose generic read 1 stops `R`-headed with at least 4 arguments
  (genericity + `OrbitCouple.trun_ton`), not a search; letters whose read 1 diverges or stops at a `k0`/`k1`/short `S` head are not stated here.
NOT PROVED / OPEN.
* Tags AFTER `K1` (slot 4, state `(c, K0, c, K1)` restored, older tags behind): no letter is known for either
  value.  The authorized search (letters ≤ 6 leaves, fuel 40) found none; hand analysis (notes) shows that any
  such read must consume `k1` (the tag lies behind it), and a `k1`-tag needs two `k1`-headed items at the end.
  Neither constructed nor obstructed here.
* No other chains or layouts were tried in Lean.  Nothing about universality.
-/

namespace Interleave

open StallLaw (Tm trun tstep thdS ton thd targs)
open RoundCert (subst)
open ChainGate (ps)

local infixl:100 " ⋆ " => Tm.app

/-- The chain `c = S S`. -/
def c : Tm := .S ⋆ .S

/-- The read of letter `x` from the state `(c, K0, c, Z)`. -/
def rd (x R K0 Z : Tm) : Tm := .S ⋆ x ⋆ R ⋆ c ⋆ K0 ⋆ c ⋆ Z

/-- The letter `S`: tag `K0 (R c K0) c` at slot 3, before `K1`. -/
theorem read_S (R K0 K1 : Tm) :
    trun 4 (rd .S R K0 K1) = some (R ⋆ c ⋆ K0 ⋆ c ⋆ (K0 ⋆ (R ⋆ c ⋆ K0) ⋆ c) ⋆ K1) := rfl

/-- Read twice (`R = S S R'`): the second tag stacks in front of the first, both before `K1`. -/
theorem word_SS (R K0 K1 : Tm) :
    trun 8 (rd .S (.S ⋆ .S ⋆ R) K0 K1) = some (R ⋆ c ⋆ K0 ⋆ c ⋆ (K0 ⋆ (R ⋆ c ⋆ K0) ⋆ c)
      ⋆ (K0 ⋆ (.S ⋆ .S ⋆ R ⋆ c ⋆ K0) ⋆ c) ⋆ K1) := rfl

/-! ## Genericity: the read cannot see behind the slot-3 item -/

/-- `x 1 ↦ T`, every other variable fixed. -/
def sg (T : Tm) : Nat → Tm := fun j => if j = 1 then T else .x j

theorem thdS_subst (σ : Nat → Tm) : ∀ {t : Tm}, thdS t = true → thdS (subst σ t) = true
  | .S, _ => rfl
  | .app f _, h => thdS_subst σ (t := f) h
  | .K, h | .I, h | .x _, h => by cases h

/-- A head run lifts to every substitution (each term before the end has head `S`). -/
theorem lift (σ : Nat → Tm) : ∀ {n : Nat} {t u : Tm}, trun n t = some u → trun n (subst σ t) = some (subst σ u)
  | 0, t, u, h => by simp only [trun, Option.some.injEq] at h ⊢; rw [h]
  | n + 1, t, u, h => by
    cases hs : thdS t with
    | false => simp [trun, hs] at h
    | true =>
      cases h1 : tstep t with
      | none => simp [trun, hs, h1] at h
      | some t₁ =>
        simp only [trun, hs, h1, if_true, Option.bind_some] at h
        simp only [trun, thdS_subst σ hs, if_true, MultiCounter.tstep_subst σ hs, h1, Option.map_some,
          Option.bind_some]
        exact lift σ h

theorem subst_ps (σ : Nat → Tm) : ∀ {t : Tm}, ps t = true → subst σ t = t
  | .S, _ => rfl
  | .app f a, h => by
    simp only [ps, Bool.and_eq_true] at h
    show Tm.app (subst σ f) (subst σ a) = .app f a
    rw [subst_ps σ h.1, subst_ps σ h.2]
  | .K, h | .I, h | .x _, h => by cases h

/-- **Second read.**  Generic read 1 in `n` steps gives read 2 after a slot-3 tag `T`, with any rest, in `n`
steps. -/
theorem second_read {x : Tm} (px : ps x = true) {n : Nat} {w : Tm}
    (h : trun n (rd x (.x 7) (.x 0) (.x 1)) = some w) (T : Tm) (r : List Tm) :
    trun n (ton (rd x (.x 7) (.x 0) T) r) = some (ton (subst (sg T) w) r) := by
  have e : subst (sg T) (rd x (.x 7) (.x 0) (.x 1)) = rd x (.x 7) (.x 0) T := by
    simp [rd, c, subst, sg, subst_ps _ px]
  have h2 := lift (sg T) h
  rw [e] at h2
  exact OrbitImage.OrbitCouple.trun_ton r h2

theorem thd_subst_sg (T : Tm) : ∀ t : Tm, thd t ≠ .x 1 → thd (subst (sg T) t) = thd t
  | .S, _ | .K, _ | .I, _ => rfl
  | .x i, hd => by
    have hi : i ≠ 1 := fun e => hd (by rw [e]; rfl)
    simp [subst, sg, hi, thd]
  | .app f _, hd => thd_subst_sg T f hd

theorem targs_subst_sg (T : Tm) : ∀ t : Tm, thd t ≠ .x 1 →
    targs (subst (sg T) t) = (targs t).map (subst (sg T))
  | .S, _ | .K, _ | .I, _ => rfl
  | .x i, hd => by
    have hi : i ≠ 1 := fun e => hd (by rw [e]; rfl)
    simp [subst, sg, hi, targs]
  | .app f a, hd => by
    show targs (subst (sg T) f) ++ [subst (sg T) a] = (targs f ++ [a]).map _
    rw [targs_subst_sg T f hd, List.map_append]; rfl

/-- After the substitution no head is `x 1` unless `T`'s is. -/
theorem thd_sg_ne {T : Tm} (hT : thd T ≠ .x 1) : ∀ Y : Tm, thd (subst (sg T) Y) ≠ .x 1
  | .app f _ => thd_sg_ne hT f
  | .S => by intro e; cases e
  | .K => by intro e; cases e
  | .I => by intro e; cases e
  | .x j => by
    show thd (sg T j) ≠ .x 1
    unfold sg
    split
    · exact hT
    · rename_i hj; intro e; apply hj; cases e; rfl

/-- The stopping term is unique (`TapeHead.trun_stop_unique`). -/
theorem stop_unique {t u u' : Tm} {n n' : Nat} (h : trun n t = some u) (hu : thdS u = false)
    (h' : trun n' t = some u') (hu' : thdS u' = false) : u = u' :=
  TapeHead.trun_stop_unique h hu h' hu'

/-- **Tags before `k1` are obstructed.**  For every closed pure-`S` letter `x` whose generic read 1 stops at an
`R`-headed `w`, and every slot-3 tag `T` not headed by `k1`, read 2 (any rest `r`) reaches in the same `n` steps
an `R`-headed term whose arguments are `w`'s (with `T` for `x 1`) followed by `r`; its slot-3 item is not headed
by `k1`, and it is the only stopping term of read 2. -/
theorem tag_before_k1_obstructed {x : Tm} (px : ps x = true) {n : Nat} {w : Tm}
    (h : trun n (rd x (.x 7) (.x 0) (.x 1)) = some w) (hw : thd w = .x 7)
    {a0 a1 a2 Y : Tm} {rest : List Tm} (hargs : targs w = a0 :: a1 :: a2 :: Y :: rest)
    {T : Tm} (hT : thd T ≠ .x 1) (r : List Tm) :
    ∃ w', trun n (ton (rd x (.x 7) (.x 0) T) r) = some w' ∧ thd w' = .x 7 ∧
      (∃ Y' rest', targs w' = subst (sg T) a0 :: subst (sg T) a1 :: subst (sg T) a2 :: Y' :: rest' ∧
        thd Y' ≠ .x 1) ∧
      ∀ m u, trun m (ton (rd x (.x 7) (.x 0) T) r) = some u → thdS u = false → u = w' := by
  have hne : thd w ≠ .x 1 := by rw [hw]; intro e; cases e
  have hr := second_read px h T r
  have hd : thd (ton (subst (sg T) w) r) = .x 7 := by
    rw [StallLaw.thd_ton, thd_subst_sg T w hne, hw]
  have hS : thdS (ton (subst (sg T) w) r) = false := by rw [TapeHead.thdS_thd, hd]; rfl
  refine ⟨_, hr, hd, ⟨subst (sg T) Y, rest.map (subst (sg T)) ++ r, ?_, thd_sg_ne hT Y⟩, ?_⟩
  · rw [StallLaw.targs_ton, targs_subst_sg T w hne, hargs]; simp
  · intro m u hm hu
    exact stop_unique hm hu hr hS

end Interleave
