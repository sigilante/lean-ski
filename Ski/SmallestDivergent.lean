import Ski.PureSBasics
import Ski.Fuel
open Term

/-!
# The smallest divergent S-term: the head run behind Theorem WB

For the S18 paper (`notes/DICHOTOMY-XT-LINK.md`, with the Wizard repairs W1–W9 at its end).
The paper "Toward the Dichotomy, I" calls `W = S S S (S S) S S` its smallest divergent term.
`W` has a head normal form, `S A B`, and its divergence sits in `B = c A`.  This module
mechanizes the head-run facts behind Theorem WB, the closed form of `B`'s head run.

Families (§3 of the note): `a = S (S A)`, `x₀ = S a (S a)`, `e_j = S a (S x_j)`,
`x_{j+1} = S x_j e_j`; and `V_j = x_{j+1} (S x_{j+1}) (S x_{j+1})`, `U_j = V_j (S a V_j)`,
`W_j = U_j (S U_j) (S U_j)` (`Wj` here, to keep `W` for the term itself; it is the paper's `Q_j`).

Exact head-step counts are stated with `iter k t = some u` (`Ski/Fuel.lean`): exactly `k`
head steps take `t` to `u`.  `iter_sound` turns each into `Steps`.

* `W_run`: `W` reaches `S A B` in 8 head steps; `A_normal`.
* `Lx`, `L0`, `Lc`: the three head-run lemmas (1, 6 and 5 steps), for every term `z`.
* `phase`: the state `x_j (S x_j)` reaches `x_{j+1} (S x_{j+1})` in `2j + 23` head steps,
  pushing the exact list `items j` of `2j + 10` arguments, under any further arguments.
* `prelude`: `B` reaches `x₀ (S x₀)` under 30 arguments in 80 head steps (a kernel computation).
* `run`: after `j² + 22j + 80` head steps `B` is in state `x_j (S x_j)` (phase `j` start).
* `B_diverges`, `B_no_hnf_run`: hence `B` has no head normal form, from the run alone (W2, W3).
* `fold_x`, `fold_e`: `fold (x j) = fold (e j) = 31` for all `j`; `B_no_hnf_fold`: the fold
  route (`HnfS.no_hnf_of_bot`).
* The block facts of Theorem WB(c): the cited table entries (`beta_0_0` … `beta_27_bot`,
  `row31_bot`, `rowBot_bot`), `fold_c = 25`, `fold_A = 30`, `fold_a = 27`; every `x_i y` and
  `e_i y` with `y` pure S has block ⊥ (`fold_x_app`, `fold_e_app`).
* `no_hnf_teeth`: the seven ⊥ teeth of the paper's Table 1 have no head normal form;
  `no_hnf_facts`: the states' facts (the unstable-stem states of the phase have no hnf).
* `B_no_nf`, `SAB_no_nf`, `W_no_nf`: `B`, `S A B` and `W` have no normal form.
-/

namespace SmallestDivergent
open HnfS PureSBasics

/-! ## The terms -/

def u : Term := S ⬝ (S ⬝ S) ⬝ S
def c : Term := S ⬝ u ⬝ S
def A : Term := S ⬝ (S ⬝ S) ⬝ c
def B : Term := c ⬝ A
/-- The paper's smallest divergent term. -/
def W : Term := S ⬝ S ⬝ S ⬝ (S ⬝ S) ⬝ S ⬝ S

def a : Term := S ⬝ (S ⬝ A)

/-- `x₀ = S a (S a)`, `x_{j+1} = S x_j (S a (S x_j)) = S x_j e_j`. -/
def x : Nat → Term
  | 0 => S ⬝ a ⬝ (S ⬝ a)
  | j + 1 => S ⬝ x j ⬝ (S ⬝ a ⬝ (S ⬝ x j))

/-- `e_j = S a (S x_j)`. -/
def e (j : Nat) : Term := S ⬝ a ⬝ (S ⬝ x j)

theorem x_succ (j : Nat) : x (j + 1) = S ⬝ x j ⬝ e j := rfl

def V (j : Nat) : Term := x (j + 1) ⬝ (S ⬝ x (j + 1)) ⬝ (S ⬝ x (j + 1))
def U (j : Nat) : Term := V j ⬝ (S ⬝ a ⬝ V j)
def Wj (j : Nat) : Term := U j ⬝ (S ⬝ U j) ⬝ (S ⬝ U j)

/-! ## Counted head runs -/

theorem iter_add : ∀ (m n : Nat) (t : Term), iter (m + n) t = (iter m t).bind (iter n)
  | 0, n, t => by simp [iter]
  | m + 1, n, t => by
    rw [Nat.succ_add]
    simp only [iter]
    cases step? t with
    | none => rfl
    | some t' => exact iter_add m n t'

theorem iter_trans {m n : Nat} {t u v : Term} (h₁ : iter m t = some u) (h₂ : iter n u = some v) :
    iter (m + n) t = some v := by
  rw [iter_add, h₁]; exact h₂

theorem iter_left : ∀ {n : Nat} {f f' : Term} (y : Term), iter n f = some f' →
    iter n (f ⬝ y) = some (f' ⬝ y)
  | 0, _, _, _, h => by cases h; rfl
  | n + 1, f, f', y, h => by
    simp only [iter] at h ⊢
    cases hs : step? f with
    | none => rw [hs] at h; cases h
    | some g =>
      rw [hs] at h
      have : step? (f ⬝ y) = some (g ⬝ y) := by simp [step?, hs]
      rw [this]
      exact iter_left y h

theorem iter_apps {n : Nat} {f f' : Term} (h : iter n f = some f') :
    ∀ rs : List Term, iter n (apps f rs) = some (apps f' rs) := by
  intro rs
  induction rs generalizing f f' with
  | nil => exact h
  | cons r rs ih => exact ih (iter_left r h)

theorem iter_whnf {v : Term} (hv : Whnf v) (n : Nat) : iter (n + 1) v = none := by
  simp only [iter, (whnf_iff_step?_none.mp hv)]; rfl

theorem steps_iter {t v : Term} (h : Steps t v) : ∃ k, iter k t = some v := by
  induction h with
  | refl t => exact ⟨0, rfl⟩
  | step h _ ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, by simp only [iter, step?_complete h]; exact hk⟩

/-! ## `W ↠ S A B`, `A` normal -/

/-- `W` reaches the head normal form `S A B` in exactly 8 head steps. -/
theorem W_run : iter 8 W = some (S ⬝ A ⬝ B) := by decide +kernel

theorem W_steps : Steps W (S ⬝ A ⬝ B) := iter_sound W_run

theorem A_normal : InfNF.Normal A :=
  NoImp.normal_S2 (NoImp.normal_S1 NoImp.normal_S)
    (NoImp.normal_S2 (NoImp.normal_S2 (NoImp.normal_S1 NoImp.normal_S) NoImp.normal_S)
      NoImp.normal_S)

theorem a_normal : InfNF.Normal a := NoImp.normal_S1 (NoImp.normal_S1 A_normal)

/-- Every `x_j` is normal. -/
theorem x_normal : ∀ j, InfNF.Normal (x j)
  | 0 => NoImp.normal_S2 a_normal (NoImp.normal_S1 a_normal)
  | j + 1 => NoImp.normal_S2 (x_normal j) (NoImp.normal_S2 a_normal (NoImp.normal_S1 (x_normal j)))

/-- Every `e_j` is normal. -/
theorem e_normal (j : Nat) : InfNF.Normal (e j) :=
  NoImp.normal_S2 a_normal (NoImp.normal_S1 (x_normal j))

/-! ## The three head-run lemmas -/

/-- **(L-x)** `x_{i+1} z → x_i z (e_i z)`, one head step, for every `z`. -/
theorem Lx (i : Nat) (z : Term) : iter 1 (x (i + 1) ⬝ z) = some (x i ⬝ z ⬝ (e i ⬝ z)) := rfl

/-- **(L-0)** `x₀ z ↠ c Y (S a z Y) (Y (c Y) (S a z Y))` with `Y = z (S a z)`, in exactly 6 head
steps, for every `z`. -/
theorem L0 (z : Term) :
    iter 6 (x 0 ⬝ z) = some (c ⬝ (z ⬝ (S ⬝ a ⬝ z)) ⬝ (S ⬝ a ⬝ z ⬝ (z ⬝ (S ⬝ a ⬝ z)))
      ⬝ (z ⬝ (S ⬝ a ⬝ z) ⬝ (c ⬝ (z ⬝ (S ⬝ a ⬝ z))) ⬝ (S ⬝ a ⬝ z ⬝ (z ⬝ (S ⬝ a ⬝ z))))) := rfl

/-- **(L-c)** `c z ↠ z Z (S z Z)` with `Z = z (S z) (S z)`, in exactly 5 head steps, for every
`z`. -/
theorem Lc (z : Term) :
    iter 5 (c ⬝ z) = some (z ⬝ (z ⬝ (S ⬝ z) ⬝ (S ⬝ z)) ⬝ (S ⬝ z ⬝ (z ⬝ (S ⬝ z) ⬝ (S ⬝ z)))) := rfl

/-- `e_0 z, …, e_{i-1} z`. -/
def eRun : Nat → Term → List Term
  | 0, _ => []
  | i + 1, z => eRun i z ++ [e i ⬝ z]

theorem eRun_length : ∀ (i : Nat) (z : Term), (eRun i z).length = i
  | 0, _ => rfl
  | i + 1, z => by simp [eRun, eRun_length i z]

/-- (L-x) iterated: `x_i z r⃗ ↠ x₀ z (e₀ z) ⋯ (e_{i-1} z) r⃗` in exactly `i` head steps. -/
theorem Lx_run : ∀ (i : Nat) (z : Term) (rs : List Term),
    iter i (apps (x i ⬝ z) rs) = some (apps (x 0 ⬝ z) (eRun i z ++ rs))
  | 0, _, _ => rfl
  | i + 1, z, rs => by
    have h1 : iter 1 (apps (x (i + 1) ⬝ z) rs) = some (apps (x i ⬝ z) (e i ⬝ z :: rs)) :=
      iter_apps (Lx i z) rs
    have h2 := iter_trans h1 (Lx_run i z (e i ⬝ z :: rs))
    rw [Nat.add_comm] at h2
    simpa [eRun, List.append_assoc] using h2

/-! ## One phase -/

/-- The `2j + 10` arguments pushed by phase `j`, in application order (the new state's first
argument first; reversed, this is the note's tooth list, moves 11 down to 1). -/
def items (j : Nat) : List Term :=
  [S ⬝ x (j + 1), S ⬝ a ⬝ V j, Wj j, S ⬝ U j ⬝ Wj j, S ⬝ a ⬝ V j ⬝ U j,
    U j ⬝ (c ⬝ U j) ⬝ (S ⬝ a ⬝ V j ⬝ U j)] ++ eRun (j + 1) (V j) ++
  [S ⬝ x (j + 1) ⬝ V j, e j ⬝ x (j + 1), x (j + 1) ⬝ (c ⬝ x (j + 1)) ⬝ (e j ⬝ x (j + 1))] ++
  eRun j (S ⬝ x j)

theorem items_length (j : Nat) : (items j).length = 2 * j + 10 := by
  simp [items, eRun_length]; omega

/-- The state at the start of phase `j`, under the arguments `rs`. -/
def state (j : Nat) (rs : List Term) : Term := apps (x j ⬝ (S ⬝ x j)) rs

/-- **Phase `j`.**  From `x_j (S x_j) r⃗`, exactly `2j + 23` head steps reach
`x_{j+1} (S x_{j+1}) (items j) r⃗`, for every `j` and every argument list `r⃗`. -/
theorem phase (j : Nat) (rs : List Term) :
    iter (2 * j + 23) (state j rs) = some (state (j + 1) (items j ++ rs)) := by
  -- moves 1: `x_j z ↠ x₀ z (e₀ z) ⋯`, z = S x_j
  have h1 := Lx_run j (S ⬝ x j) rs
  -- (L-0) at z = S x_j: Y = x_{j+1}, S a z Y = e_j x_{j+1}
  have h2 := iter_apps (L0 (S ⬝ x j)) (eRun j (S ⬝ x j) ++ rs)
  -- (L-c) at x_{j+1}: Z = V_j
  have h3 := iter_apps (Lc (x (j + 1)))
    ([e j ⬝ x (j + 1), x (j + 1) ⬝ (c ⬝ x (j + 1)) ⬝ (e j ⬝ x (j + 1))] ++ eRun j (S ⬝ x j) ++ rs)
  -- (L-x) run at z = V_j
  have h4 := Lx_run (j + 1) (V j)
    ([S ⬝ x (j + 1) ⬝ V j, e j ⬝ x (j + 1), x (j + 1) ⬝ (c ⬝ x (j + 1)) ⬝ (e j ⬝ x (j + 1))] ++
      eRun j (S ⬝ x j) ++ rs)
  -- (L-0) at z = V_j: Y = U_j
  have h5 := iter_apps (L0 (V j))
    (eRun (j + 1) (V j) ++ ([S ⬝ x (j + 1) ⬝ V j, e j ⬝ x (j + 1),
      x (j + 1) ⬝ (c ⬝ x (j + 1)) ⬝ (e j ⬝ x (j + 1))] ++ eRun j (S ⬝ x j) ++ rs))
  -- (L-c) at U_j: Z = W_j
  have h6 := iter_apps (Lc (U j))
    ([S ⬝ a ⬝ V j ⬝ U j, U j ⬝ (c ⬝ U j) ⬝ (S ⬝ a ⬝ V j ⬝ U j)] ++ (eRun (j + 1) (V j) ++
      ([S ⬝ x (j + 1) ⬝ V j, e j ⬝ x (j + 1),
        x (j + 1) ⬝ (c ⬝ x (j + 1)) ⬝ (e j ⬝ x (j + 1))] ++ eRun j (S ⬝ x j) ++ rs)))
  have hc : 2 * j + 23 = j + (6 + (5 + ((j + 1) + (6 + 5)))) := by omega
  rw [hc]
  refine iter_trans h1 (iter_trans h2 (iter_trans h3 (iter_trans h4 (iter_trans h5 ?_))))
  refine h6.trans ?_
  simp only [state, items, apps, List.append_assoc, List.cons_append, List.nil_append]
  rfl

/-! ## The prelude and the whole run -/

/-- `t` with its last `k` arguments split off. -/
def peel : Nat → Term → Term × List Term
  | 0, t => (t, [])
  | k + 1, .app f y => ((peel k f).1, (peel k f).2 ++ [y])
  | _ + 1, t => (t, [])

/-- The 30 prelude arguments: the arguments of `B`'s 80th head reduct (computed). -/
def prel : List Term := (peel 30 ((iter 80 B).getD S)).2

theorem prel_length : prel.length = 30 := by decide +kernel

theorem apps_snoc : ∀ (t : Term) (l : List Term) (y : Term), apps t (l ++ [y]) = apps t l ⬝ y
  | _, [], _ => rfl
  | t, z :: l, y => apps_snoc (t ⬝ z) l y

theorem apps_peel : ∀ (k : Nat) (t : Term), apps (peel k t).1 (peel k t).2 = t
  | 0, _ => rfl
  | _ + 1, .S => rfl
  | _ + 1, .K => rfl
  | _ + 1, .I => rfl
  | k + 1, .app f y => by
    show apps (peel k f).1 ((peel k f).2 ++ [y]) = f ⬝ y
    rw [apps_snoc, apps_peel k f]

/-- Structural equality as a `Bool` (cheaper in the kernel than the derived `DecidableEq`). -/
def teq : Term → Term → Bool
  | .S, .S => true
  | .K, .K => true
  | .I, .I => true
  | .app f y, .app g z => teq f g && teq y z
  | _, _ => false

theorem teq_eq : ∀ {s t : Term}, teq s t = true → s = t
  | .S, .S, _ => rfl
  | .K, .K, _ => rfl
  | .I, .I, _ => rfl
  | .app f y, .app g z, h => by
    simp only [teq, Bool.and_eq_true] at h
    rw [teq_eq h.1, teq_eq h.2]
  | .S, .K, h | .S, .I, h | .S, .app _ _, h | .K, .S, h | .K, .I, h | .K, .app _ _, h
  | .I, .S, h | .I, .K, h | .I, .app _ _, h | .app _ _, .S, h | .app _ _, .K, h
  | .app _ _, .I, h => by simp [teq] at h

theorem prelude_check :
    (iter 80 B).map (fun t => teq (peel 30 t).1 (x 0 ⬝ (S ⬝ x 0))) = some true := by
  decide +kernel

/-- **Prelude** (kernel computation).  `B` reaches `x₀ (S x₀)` under the 30 arguments `prel` in
exactly 80 head steps. -/
theorem prelude : iter 80 B = some (state 0 prel) := by
  have h := prelude_check
  cases hi : iter 80 B with
  | none => rw [hi] at h; cases h
  | some t =>
    rw [hi] at h
    have h' : teq (peel 30 t).1 (x 0 ⬝ (S ⬝ x 0)) = true := Option.some.inj h
    have hp : prel = (peel 30 t).2 := by simp only [prel, hi, Option.getD_some]
    rw [hp, state, ← teq_eq h', apps_peel]

/-- The arguments at the start of phase `j`. -/
def args : Nat → List Term
  | 0 => prel
  | j + 1 => items j ++ args j

/-- **The run of `B`.**  For every `j`, exactly `j² + 22j + 80` head steps take `B` to the
start of phase `j`, `x_j (S x_j)` under `args j`. -/
theorem run : ∀ j, iter (j * j + 22 * j + 80) B = some (state j (args j))
  | 0 => by
    have e : 0 * 0 + 22 * 0 + 80 = 80 := by decide
    rw [e]; exact prelude
  | j + 1 => by
    have h := iter_trans (run j) (phase j (args j))
    have e : (j + 1) * (j + 1) + 22 * (j + 1) + 80 = j * j + 22 * j + 80 + (2 * j + 23) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
    rw [e]; exact h

/-- No head reduct exists beyond a weak head normal form. -/
theorem no_iter_past {t v s : Term} {k m : Nat} (hk : iter k t = some v) (hw : Whnf v)
    (h : iter (k + (m + 1)) t = some s) : False := by
  rw [iter_add, hk] at h
  exact absurd ((iter_whnf hw m).symm.trans h) (by simp)

/-- **`B` diverges**: no head reduct of `B` is a weak head normal form.  Uses only the head-run
lemmas and the 80-step prelude; no fold, no (M2). -/
theorem B_diverges : Diverges B := by
  intro v hv
  obtain ⟨hs, hw⟩ := hv
  obtain ⟨k, hk⟩ := steps_iter hs
  have h := run k
  generalize state k (args k) = s at h
  generalize k * k = q at h
  have e : q + 22 * k + 80 = k + ((q + 21 * k + 79) + 1) := by omega
  rw [e] at h
  exact no_iter_past hk hw h

theorem isHnf_whnf {t : Term} (h : IsHnf t) : Whnf t := by
  rcases h with rfl | ⟨y, rfl⟩ | ⟨y, z, rfl⟩
  · exact .S
  · exact .S1 y
  · exact .S2 y z

/-- **`B` has no head normal form**, from the run alone (W3): every weak reduct of `B` fails to be
`S`, `S X` or `S X Y`. -/
theorem B_no_hnf_run : ¬ HasHnf B := by
  rintro ⟨w, hs, hw⟩
  obtain ⟨v, he, _⟩ := eval_back hs ⟨Steps.refl w, isHnf_whnf hw⟩
  exact B_diverges v he

/-! ## The fold route -/

theorem fold_app (f y : Term) : fold (f ⬝ y) = β (fold f) (fold y) := rfl
theorem fold_S : fold S = 0 := rfl

theorem pure_A : PureS A := by
  unfold A c u; repeat constructor
theorem pure_c : PureS c := by
  unfold c u; repeat constructor
theorem pure_a : PureS a := .app .S (.app .S pure_A)
theorem pure_B : PureS B := .app pure_c pure_A

theorem pure_x : ∀ j, PureS (x j)
  | 0 => .app (.app .S pure_a) (.app .S pure_a)
  | j + 1 => .app (.app .S (pure_x j)) (.app (.app .S pure_a) (.app .S (pure_x j)))

theorem pure_e (j : Nat) : PureS (e j) := .app (.app .S pure_a) (.app .S (pure_x j))

theorem fold_a : fold a = 27 := by decide +kernel
theorem fold_c : fold c = 25 := by decide +kernel

/-- `fold (x j) = 31` for every `j`. -/
theorem fold_x : ∀ j, fold (x j) = 31
  | 0 => by decide +kernel
  | j + 1 => by
    show β (β 0 (fold (x j))) (β (β 0 (fold a)) (β 0 (fold (x j)))) = 31
    rw [fold_x j, fold_a]; decide +kernel

/-- `fold (e j) = 31` for every `j`. -/
theorem fold_e (j : Nat) : fold (e j) = 31 := by
  show β (β 0 (fold a)) (β 0 (fold (x j))) = 31
  rw [fold_x j, fold_a]; decide +kernel

theorem fold_B : fold B = 36 := by decide +kernel

/-- **`B` has no head normal form**, by the fold (`HnfS.no_hnf_of_bot`, (M2)). -/
theorem B_no_hnf_fold : ¬ HasHnf B := no_hnf_of_bot pure_B fold_B

theorem fold_V (j : Nat) : fold (V j) = 36 := by
  simp only [V, fold_app, fold_x]; decide +kernel
theorem fold_U (j : Nat) : fold (U j) = 36 := by
  simp only [U, fold_app, fold_V]; decide +kernel
theorem fold_Wj (j : Nat) : fold (Wj j) = 36 := by
  simp only [Wj, fold_app, fold_U]; decide +kernel

/-- **The states' facts: the no-hnf facts of Theorem WB's segmentation**, for all `i` and `j` (the note needs
`i ≤ j`, resp. `i ≤ j + 1`): `x_i (S x_j)`, `c x′ (e x′)`, `c x′`, `x′ V`, `V`, `x_i V`,
`c U (S a V U)`, `c U`, `U W`, `U` have fold ⊥, hence no head normal form
(`x′ = x_{j+1}`, `e = e_j`). -/
theorem no_hnf_facts (i j : Nat) :
    ¬ HasHnf (x i ⬝ (S ⬝ x j)) ∧
    ¬ HasHnf (c ⬝ x (j + 1) ⬝ (e j ⬝ x (j + 1))) ∧
    ¬ HasHnf (c ⬝ x (j + 1)) ∧
    ¬ HasHnf (x (j + 1) ⬝ V j) ∧
    ¬ HasHnf (V j) ∧
    ¬ HasHnf (x i ⬝ V j) ∧
    ¬ HasHnf (c ⬝ U j ⬝ (S ⬝ a ⬝ V j ⬝ U j)) ∧
    ¬ HasHnf (c ⬝ U j) ∧
    ¬ HasHnf (U j ⬝ Wj j) ∧
    ¬ HasHnf (U j) := by
  have px := pure_x; have pe := pure_e
  have pV : PureS (V j) := .app (.app (px _) (.app .S (px _))) (.app .S (px _))
  have pU : PureS (U j) := .app pV (.app (.app .S pure_a) pV)
  have pW : PureS (Wj j) := .app (.app pU (.app .S pU)) (.app .S pU)
  refine ⟨no_hnf_of_bot (.app (px i) (.app .S (px j))) ?_,
    no_hnf_of_bot (.app (.app pure_c (px _)) (.app (pe j) (px _))) ?_,
    no_hnf_of_bot (.app pure_c (px _)) ?_,
    no_hnf_of_bot (.app (px _) pV) ?_,
    no_hnf_of_bot pV (fold_V j),
    no_hnf_of_bot (.app (px i) pV) ?_,
    no_hnf_of_bot (.app (.app pure_c pU) (.app (.app (.app .S pure_a) pV) pU)) ?_,
    no_hnf_of_bot (.app pure_c pU) ?_,
    no_hnf_of_bot (.app pU pW) ?_,
    no_hnf_of_bot pU (fold_U j)⟩ <;>
  simp only [fold_app, fold_S, fold_x, fold_e, fold_c, fold_a, fold_V, fold_U, fold_Wj] <;>
  decide +kernel

/-! ## The block facts of Theorem WB(c) -/

theorem beta_0_0 : β 0 0 = 1 := by decide +kernel
theorem beta_0_1 : β 0 1 = 2 := by decide +kernel
theorem beta_2_0 : β 2 0 = 7 := by decide +kernel
theorem beta_0_7 : β 0 7 = 11 := by decide +kernel
theorem beta_11_0 : β 11 0 = 25 := by decide +kernel
theorem beta_2_25 : β 2 25 = 30 := by decide +kernel
theorem beta_0_27 : β 0 27 = 27 := by decide +kernel
theorem beta_0_30 : β 0 30 = 27 := by decide +kernel
theorem beta_0_31 : β 0 31 = 27 := by decide +kernel
theorem beta_27_27 : β 27 27 = 31 := by decide +kernel
theorem beta_27_31 : β 27 31 = 31 := by decide +kernel
/-- The row-7 entry of Theorem WB(c): `β(27, ⊥) = 31`. -/
theorem beta_27_bot : β 27 36 = 31 := by decide +kernel

/-- Row 31 of the block table is constant ⊥. -/
theorem row31_bot : ∀ b, b < 38 → β 31 b = 36 := by decide +kernel

/-- Row ⊥ of the block table is constant ⊥ (⊥ absorbs on the left). -/
theorem rowBot_bot : ∀ b, b < 38 → β 36 b = 36 := by decide +kernel

theorem fold_A : fold A = 30 := by decide +kernel

/-- Every `x_i y` with `y` pure S has block ⊥. -/
theorem fold_x_app (i : Nat) {y : Term} (hy : PureS y) : fold (x i ⬝ y) = 36 := by
  rw [fold_app, fold_x]; exact row31_bot _ (fold_lt hy)

/-- Every `e_i y` with `y` pure S has block ⊥. -/
theorem fold_e_app (i : Nat) {y : Term} (hy : PureS y) : fold (e i ⬝ y) = 36 := by
  rw [fold_app, fold_e]; exact row31_bot _ (fold_lt hy)

/-- An application whose function has block ⊥ has block ⊥. -/
theorem fold_bot_app {f y : Term} (hf : fold f = 36) (hy : PureS y) : fold (f ⬝ y) = 36 := by
  rw [fold_app, hf]; exact rowBot_bot _ (fold_lt hy)

theorem pure_V (j : Nat) : PureS (V j) :=
  .app (.app (pure_x _) (.app .S (pure_x _))) (.app .S (pure_x _))
theorem pure_U (j : Nat) : PureS (U j) := .app (pure_V j) (.app (.app .S pure_a) (pure_V j))
theorem pure_Wj (j : Nat) : PureS (Wj j) :=
  .app (.app (pure_U j) (.app .S (pure_U j))) (.app .S (pure_U j))

/-- **The seven ⊥ teeth of Table 1** (rows 1, 2, 3, 5, 6, 7, 9): `e_i (S x_j)`,
`x′ (c x′) (e x′)`, `e x′`, `e_i V`, `U (c U) (S a V U)`, `S a V U` and `Q = Wj j`, with
`x′ = x (j+1)` and `e = e j`, have no head normal form, for all `i` and `j`. -/
theorem no_hnf_teeth (i j : Nat) :
    ¬ HasHnf (e i ⬝ (S ⬝ x j)) ∧
    ¬ HasHnf (x (j + 1) ⬝ (c ⬝ x (j + 1)) ⬝ (e j ⬝ x (j + 1))) ∧
    ¬ HasHnf (e j ⬝ x (j + 1)) ∧
    ¬ HasHnf (e i ⬝ V j) ∧
    ¬ HasHnf (U j ⬝ (c ⬝ U j) ⬝ (S ⬝ a ⬝ V j ⬝ U j)) ∧
    ¬ HasHnf (S ⬝ a ⬝ V j ⬝ U j) ∧
    ¬ HasHnf (Wj j) := by
  have pSx : PureS (S ⬝ x j) := .app .S (pure_x j)
  have pcx : PureS (c ⬝ x (j + 1)) := .app pure_c (pure_x _)
  have pex : PureS (e j ⬝ x (j + 1)) := .app (pure_e j) (pure_x _)
  have pcU : PureS (c ⬝ U j) := .app pure_c (pure_U j)
  have pSaV : PureS (S ⬝ a ⬝ V j) := .app (.app .S pure_a) (pure_V j)
  have pSaVU : PureS (S ⬝ a ⬝ V j ⬝ U j) := .app pSaV (pure_U j)
  -- row 7: β(β(β(0,27),⊥),⊥) = β(β(27,⊥),⊥) = β(31,⊥) = ⊥
  have h7 : fold (S ⬝ a ⬝ V j ⬝ U j) = 36 := by
    rw [fold_app, fold_app, fold_app, fold_S, fold_a, beta_0_27, fold_V, beta_27_bot, fold_U]
    exact row31_bot 36 (by decide)
  refine ⟨no_hnf_of_bot (.app (pure_e i) pSx) (fold_e_app i pSx),
    no_hnf_of_bot (.app (.app (pure_x _) pcx) pex)
      (fold_bot_app (fold_x_app _ pcx) pex),
    no_hnf_of_bot pex (fold_e_app j (pure_x _)),
    no_hnf_of_bot (.app (pure_e i) (pure_V j)) (fold_e_app i (pure_V j)),
    no_hnf_of_bot (.app (.app (pure_U j) pcU) pSaVU)
      (fold_bot_app (fold_bot_app (fold_U j) pcU) pSaVU),
    no_hnf_of_bot pSaVU h7,
    no_hnf_of_bot (pure_Wj j) (fold_Wj j)⟩

/-! ## No normal form -/

/-- Every weak reduct of `S a b` is `S a' b'` with `a ↠ a'` and `b ↠ b'`. -/
theorem wsteps_S2_args {a b w : Term} (h : WSteps (S ⬝ a ⬝ b) w) :
    ∃ a' b', w = S ⬝ a' ⬝ b' ∧ WSteps a a' ∧ WSteps b b' := by
  generalize he : S ⬝ a ⬝ b = s at h
  induction h generalizing a b with
  | refl => exact ⟨a, b, he.symm, .refl a, .refl b⟩
  | step s _ ih =>
    subst he
    cases s with
    | left _ h =>
      cases h with
      | left _ h => cases h
      | right _ h =>
        obtain ⟨a', b', hw, ha, hb⟩ := ih rfl
        exact ⟨a', b', hw, .step h ha, hb⟩
    | right _ h =>
      obtain ⟨a', b', hw, ha, hb⟩ := ih rfl
      exact ⟨a', b', hw, ha, .step h hb⟩

theorem normal_whnf {n : Term} (hn : InfNF.Normal n) : Whnf n := by
  rcases progress n with hw | ⟨u, hs⟩
  · exact hw
  · exact absurd hs.weak (hn u)

/-- **`B` has no normal form.** -/
theorem B_no_nf : ¬ ∃ n, WSteps B n ∧ InfNF.Normal n := by
  rintro ⟨n, hs, hn⟩
  obtain ⟨v, he, _⟩ := eval_back hs ⟨Steps.refl n, normal_whnf hn⟩
  exact B_diverges v he

/-- **`S A B` has no normal form.** -/
theorem SAB_no_nf : ¬ ∃ n, WSteps (S ⬝ A ⬝ B) n ∧ InfNF.Normal n := by
  rintro ⟨n, hs, hn⟩
  obtain ⟨a', b', rfl, _, hb⟩ := wsteps_S2_args hs
  exact B_no_nf ⟨b', hb, fun u h => hn _ (.right _ h)⟩

/-- **`W` has no normal form** (Church–Rosser). -/
theorem W_no_nf : ¬ ∃ n, WSteps W n ∧ InfNF.Normal n := by
  rintro ⟨n, hs, hn⟩
  obtain ⟨w, h1, h2⟩ := church_rosser hs W_steps.weak
  have e : w = n := NoImp.normal_wsteps hn h1
  subst e
  exact SAB_no_nf ⟨w, h2, hn⟩

end SmallestDivergent
