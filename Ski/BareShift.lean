import Ski.BareLookahead
import Ski.HnfDeath
open Term

/-!
# SHIFT, CLOSED-DEATH and PULL-WHNF: from the fold death lemmas to the bare machine

Notes: `notes/UNIV-P4-BARE-PROOF.md` §1–§2 (node, read event, Theorem CV),
`notes/UNIV-P4-DEATH.md` §3.1 (CLOSED-DEATH), `notes/UNIV-P4-LIVECONV.md` §2.1 (PULL-WHNF),
`notes/UNIV-ROUTE-SEARCH.md` §3.1 (SHIFT).  The machine is `BareLookahead`'s lazy bare
machine; the death certificates are `HnfDeath`'s, about closed pure-S `Term`s.

## The bridge
* Closed pure-S `Term`s enter the machine through `PureSBasics.Open.emb`; a reader `r` and
  cells `c i` give the start `⟨emb r, [], 0, 0⟩` and the cell function `emb ∘ c`.
* `toTerm` goes back (every variable becomes `S`): a `VStep` is a `WStep` of the images
  (`vstep_toTerm`), and `toTerm (emb t) = t` on pure S (`toTerm_emb`).  So an S-, `S p`- or
  `S p q`-shaped reduct of `emb t` is a head normal form of `t` in `HnfS`'s sense.
* `tspine t c a n = t (c a) ⋯ (c (a+n-1))` (and `vspine` on `VTerm`); the closed program of
  the word of length `m` is `t_w = tspine r c 1 m`.
* `vsubst f` substitutes `f i` for every `var i`.  The **closed-program image** of a state at
  word length `m` is `img cell m σ`: the state's term (head applied to the stack), with every
  position `i ≤ m` replaced by its cell, applied to the cells of the positions `L+1, …, m`
  that are not yet pulled.  Positions `> m` stay variables.

## Results
* `shift` (**SHIFT**, simultaneous form, and Theorem CV): along any run from `σ₀` with
  `σ₀.L ≤ m` that ends with at most `m` known positions, the image after `n` S-steps is
  exactly the `n`-th head reduct (`viter n`, the deterministic head reduction
  `WriteOnlyMono.hstep`) of `img σ₀ x_{m+1} ⋯ x_L`, `L` the end state's pull count.  Each
  S-step of the machine is one head step of the image; unfoldings, known substitutions, read
  moves at positions `≤ m` and pulls of positions `≤ m` leave the image unchanged; a pull of
  a position `> m` appends that variable.  From the reader start, `img σ₀ = emb t_w`
  (`img_init`).
* `reduct_shape` (CLOSED-DEATH, item 1): if `T` has no head normal form, every reduct (any
  `VStep`s) of `T x_a ⋯ x_{a+n-1}` is `T' x_a ⋯ x_{a+n-1}` with `T →* T'`.
* `closed_death` (**CLOSED-DEATH**): if `t_w` has no head normal form, no state of the bare run
  has a variable head `x_j` with `j > m`, and no read move goes past `m`: `node(w)` does not
  exist, whether by a read at `m + 1` or by a skip.  `head_le` is the per-state form.
* `cv_subst` (Theorem CV's substitution step): closing `x_m` by a closed `w` maps reducts of
  `T x_m x_{m+1} ⋯` to reducts of `(T w) x_{m+1} ⋯` (`vstep_subst`: substitution commutes with
  the S-rule).  `closed_death` does not need it: `shift` handles the skip case directly.
* `hnf_of_pull`, `pull_of_hnf`, `live_iff` (**PULL-WHNF**): position `K + 1` is pulled on the
  run iff `r c₁ ⋯ c_K` has a head normal form; so the run is live (the known prefix grows
  without bound, `Live`) iff every prefix has one.  The machine pulls lazily, so the finite
  list / `S^ω` issue of the LIVECONV Wizard review (F1) does not arise.
* Capstones: `depth2_no_read` (from `HnfDeath.depth2`): for `J₀ ∈ 𝓛`, `n ≥ 4`, `e ≠ S` and
  `c, c' ∈ {S, e}`, the bare run with reader `J₀` on any word that begins `Sⁿ e c c'` never
  reads past position `n + 3`; `depth2_any_no_read` likewise for `Sⁿ c₁ c₂ c₃ c₄`, `c₁ ≠ S`;
  `chain_not_live` (from `HnfDeath.liveS_fold`): a cyclic chain with a cell other than `S` is
  not live.

Scope: `Live` is "the known prefix `k` is unbounded"; by `path_mono` and `window` this is
"unboundedly many read moves" up to the notes' wording, but that equivalence is not stated
here.  The number of S-steps before the pull equals the number of head steps to the whnf
(`shift`), but `pull_of_hnf` states only existence.
-/

namespace BareShift
open PureSBasics.Open
open WriteOnlyMono (vhd vargs isOpen Below hstep viter hstep_sound viter_sound hstep_foldl
  vhd_of_closed below_vhd below_mono vhd_atom vhd_foldl)
open BareLookahead (BState Cells Aux Pull SStep Read Path Init Reach Inv inv_reach unfold_path
  path_mono window)
open HnfS (PureS HasHnf IsHnf)

local infixl:70 " ∙ " => VTerm.app

/-! ## 1. Spines, `toTerm`, closedness -/

/-- `vspine t f a n = t (f a) (f (a+1)) ⋯ (f (a+n-1))`. -/
def vspine (t : VTerm) (f : Nat → VTerm) (a : Nat) : Nat → VTerm
  | 0 => t
  | n + 1 => vspine t f a n ∙ f (a + n)

/-- `tspine t f a n = t (f a) (f (a+1)) ⋯ (f (a+n-1))`, on `Term`. -/
def tspine (t : Term) (f : Nat → Term) (a : Nat) : Nat → Term
  | 0 => t
  | n + 1 => tspine t f a n ⬝ f (a + n)

theorem vspine_cons (t : VTerm) (f : Nat → VTerm) (a : Nat) :
    ∀ n, vspine (t ∙ f a) f (a + 1) n = vspine t f a (n + 1)
  | 0 => rfl
  | n + 1 => by
    show vspine (t ∙ f a) f (a + 1) n ∙ f (a + 1 + n) = vspine t f a (n + 1) ∙ f (a + (n + 1))
    rw [vspine_cons t f a n, Nat.add_assoc, Nat.add_comm 1 n]

theorem vhd_vspine (t : VTerm) (f : Nat → VTerm) (a : Nat) : ∀ n, vhd (vspine t f a n) = vhd t
  | 0 => rfl
  | n + 1 => vhd_vspine t f a n

theorem emb_tspine (t : Term) (f : Nat → Term) (a : Nat) :
    ∀ n, emb (tspine t f a n) = vspine (emb t) (fun i => emb (f i)) a n
  | 0 => rfl
  | n + 1 => by simp only [tspine, vspine, emb, emb_tspine t f a n]

theorem tspine_pure {t : Term} {f : Nat → Term} (ht : PureS t) (hf : ∀ i, PureS (f i)) (a : Nat) :
    ∀ n, PureS (tspine t f a n)
  | 0 => ht
  | n + 1 => .app (tspine_pure ht hf a n) (hf _)

/-- Back from `VTerm` to `Term`: variables become `S`. -/
def toTerm : VTerm → Term
  | .S => S
  | .var _ => S
  | .app f x => toTerm f ⬝ toTerm x

theorem toTerm_emb : ∀ {t : Term}, PureS t → toTerm (emb t) = t
  | .S, _ => rfl
  | .K, h => absurd h HnfS.PureS.not_K
  | .I, h => absurd h HnfS.PureS.not_I
  | .app _ _, h => by
    simp only [emb, toTerm, toTerm_emb h.app_inv.1, toTerm_emb h.app_inv.2]

theorem vstep_toTerm {t u : VTerm} (h : VStep t u) : WStep (toTerm t) (toTerm u) := by
  induction h with
  | S f g x => exact .S _ _ _
  | left x _ ih => exact .left _ ih
  | right f _ ih => exact .right _ ih

theorem vsteps_toTerm {t u : VTerm} (h : VSteps t u) : WSteps (toTerm t) (toTerm u) := by
  induction h with
  | refl => exact .refl _
  | step s _ ih => exact .step (vstep_toTerm s) ih

theorem vsteps_snoc {t u v : VTerm} (h : VSteps t u) (s : VStep u v) : VSteps t v := by
  induction h with
  | refl => exact .step s (.refl _)
  | step s' _ ih => exact .step s' (ih s)

theorem emb_closed : ∀ {t : Term}, PureS t → isOpen (emb t) = false
  | .S, _ => rfl
  | .K, h => absurd h HnfS.PureS.not_K
  | .I, h => absurd h HnfS.PureS.not_I
  | .app _ _, h => by
    simp only [emb, isOpen, emb_closed h.app_inv.1, emb_closed h.app_inv.2, Bool.or_false]

theorem vstep_closed {t u : VTerm} (h : VStep t u) (ht : isOpen t = false) : isOpen u = false := by
  induction h with
  | S f g x =>
    simp only [isOpen, Bool.false_or, Bool.or_eq_false_iff] at ht ⊢
    exact ⟨⟨ht.1.1, ht.2⟩, ht.1.2, ht.2⟩
  | left x _ ih =>
    simp only [isOpen, Bool.or_eq_false_iff] at ht ⊢
    exact ⟨ih ht.1, ht.2⟩
  | right f _ ih =>
    simp only [isOpen, Bool.or_eq_false_iff] at ht ⊢
    exact ⟨ht.1, ih ht.2⟩

theorem vsteps_closed {t u : VTerm} (h : VSteps t u) (ht : isOpen t = false) : isOpen u = false := by
  induction h with
  | refl => exact ht
  | step s _ ih => exact ih (vstep_closed s ht)

/-- An `S`-, `S p`- or `S p q`-shaped term is a head normal form after `toTerm`. -/
theorem isHnf_foldl_S : ∀ {l : List VTerm}, l.length < 3 →
    IsHnf (toTerm (l.foldl (· ∙ ·) .S))
  | [], _ => Or.inl rfl
  | [_], _ => Or.inr (Or.inl ⟨_, rfl⟩)
  | [_, _], _ => Or.inr (Or.inr ⟨_, _, rfl⟩)
  | _ :: _ :: _ :: _, h =>
    absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h)))
      (Nat.not_succ_le_zero _)

/-! ## 2. Head reduction: `viter` lemmas -/

theorem hstep_app {u u' : VTerm} (x : VTerm) (h : hstep u = some u') :
    hstep (u ∙ x) = some (u' ∙ x) :=
  hstep_foldl [x] h

theorem hstep_vspine {t t' : VTerm} (f : Nat → VTerm) (a : Nat) (h : hstep t = some t') :
    ∀ n, hstep (vspine t f a n) = some (vspine t' f a n)
  | 0 => h
  | n + 1 => hstep_app _ (hstep_vspine f a h n)

theorem viter_succ' : ∀ (n : Nat) (t : VTerm), viter (n + 1) t = (viter n t).bind hstep
  | 0, t => by
    show (hstep t).bind (viter 0) = hstep t
    cases hstep t <;> rfl
  | n + 1, t => by
    show (hstep t).bind (viter (n + 1)) = ((hstep t).bind (viter n)).bind hstep
    cases hstep t with
    | none => rfl
    | some t' => exact viter_succ' n t'

theorem viter_app : ∀ {n : Nat} {u v : VTerm} (x : VTerm), viter n u = some v →
    viter n (u ∙ x) = some (v ∙ x)
  | 0, u, v, x, h => by cases h; rfl
  | n + 1, u, v, x, h => by
    simp only [viter] at h ⊢
    cases hs : hstep u with
    | none => rw [hs] at h; cases h
    | some u' =>
      rw [hs, Option.bind_some] at h
      rw [hstep_app x hs, Option.bind_some]
      exact viter_app x h

/-! ## 3. Substitution (Theorem CV's substitution step) -/

/-- Substitute `f i` for every variable `var i`. -/
def vsubst (f : Nat → VTerm) : VTerm → VTerm
  | .S => .S
  | .var i => f i
  | .app a b => vsubst f a ∙ vsubst f b

theorem vsubst_closed (f : Nat → VTerm) : ∀ {t : VTerm}, isOpen t = false → vsubst f t = t
  | .S, _ => rfl
  | .var _, h => by cases h
  | .app a b, h => by
    simp only [isOpen, Bool.or_eq_false_iff] at h
    simp only [vsubst, vsubst_closed f h.1, vsubst_closed f h.2]

theorem vsubst_foldl (f : Nat → VTerm) : ∀ (l : List VTerm) (h : VTerm),
    vsubst f (l.foldl (· ∙ ·) h) = (l.map (vsubst f)).foldl (· ∙ ·) (vsubst f h)
  | [], _ => rfl
  | w :: l, h => by simp only [List.foldl_cons, List.map_cons, vsubst_foldl f l]; rfl

/-- **Substitution commutes with the S-rule.** -/
theorem vstep_subst (f : Nat → VTerm) {t u : VTerm} (h : VStep t u) :
    VStep (vsubst f t) (vsubst f u) := by
  induction h with
  | S a b c => exact .S _ _ _
  | left x _ ih => exact .left _ ih
  | right g _ ih => exact .right _ ih

theorem vsteps_subst (f : Nat → VTerm) {t u : VTerm} (h : VSteps t u) :
    VSteps (vsubst f t) (vsubst f u) := by
  induction h with
  | refl => exact .refl _
  | step s _ ih => exact .step (vstep_subst f s) ih

theorem vsubst_vspine_var (f : Nat → VTerm) (t : VTerm) {a : Nat}
    (hf : ∀ i, a ≤ i → f i = .var i) : ∀ n, vsubst f (vspine t .var a n) = vspine (vsubst f t) .var a n
  | 0 => rfl
  | n + 1 => by
    simp only [vspine, vsubst, vsubst_vspine_var f t hf n, hf (a + n) (Nat.le_add_right _ _)]

/-- Replace the variable `x` by `w`. -/
def single (x : Nat) (w : VTerm) (i : Nat) : VTerm := if i = x then w else .var i

/-- **Theorem CV, substitution step.** If `T` is closed, closing the variable `x_m` by `w` maps
    every reduct of `T x_m x_{m+1} ⋯ x_{m+n}` to a reduct of `(T w) x_{m+1} ⋯ x_{m+n}`.  (In the
    skip case of the notes: `node(w⁻)`, a reduct of `t_{w⁻} x_m ⋯`, maps to a reduct of
    `t_w x_{m+1} ⋯`.) -/
theorem cv_subst {T w u : VTerm} (hT : isOpen T = false) {m n : Nat}
    (h : VSteps (vspine T .var m (n + 1)) u) :
    VSteps (vspine (T ∙ w) .var (m + 1) n) (vsubst (single m w) u) := by
  have e : vsubst (single m w) (vspine T .var m (n + 1)) = vspine (T ∙ w) .var (m + 1) n := by
    rw [← vspine_cons T .var m n, vsubst_vspine_var _ _ (fun i hi => by
      simp only [single]; exact if_neg (by omega))]
    simp only [vsubst, vsubst_closed _ hT, single, if_pos]
  rw [← e]
  exact vsteps_subst _ h

/-! ## 4. The closed-program image of a machine state -/

/-- The term of a state: the head applied to the stack. -/
def st (σ : BState) : VTerm := σ.s.foldl (· ∙ ·) σ.h

/-- Close the positions `≤ m` by their cells. -/
def cl (cell : Nat → VTerm) (m : Nat) (i : Nat) : VTerm := if i ≤ m then cell i else .var i

/-- **The closed-program image** at word length `m`: the state's term with every position
    `≤ m` closed by its cell, applied to the cells of the positions `L+1, …, m` not yet
    pulled.  Positions `> m` stay variables. -/
def img (cell : Nat → VTerm) (m : Nat) (σ : BState) : VTerm :=
  vspine (vsubst (cl cell m) (st σ)) cell (σ.L + 1) (m - σ.L)

variable {cell : Nat → VTerm}

theorem img_aux (hc : Cells cell) {m : Nat} {τ σ : BState} (x : Aux cell τ σ) (hk : τ.k ≤ m) :
    img cell m σ = img cell m τ := by
  cases x with
  | unfold f x s L k => rfl
  | known i s L k hi =>
    simp only [img, st, vsubst_foldl, vsubst, vsubst_closed _ (hc i), cl,
      if_pos (Nat.le_trans hi hk)]

theorem img_read {m : Nat} {τ σ : BState} (x : Read τ σ) : img cell m σ = img cell m τ := by
  cases x; rfl

theorem st_pull (s : List VTerm) (L : Nat) :
    st ⟨.S, s ++ [.var (L + 1)], L + 1, 0⟩ = st ⟨.S, s, L, 0⟩ ∙ .var (L + 1) := by
  simp only [st, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem img_pull_lt {m : Nat} {τ σ : BState} (x : Pull τ σ) (hL : τ.L < m) :
    img cell m σ = img cell m τ := by
  cases x with
  | pull s L k _ =>
    simp only at hL
    have e : m - L = (m - (L + 1)) + 1 := by omega
    simp only [img, st, List.foldl_append, List.foldl_cons, List.foldl_nil, vsubst, cl,
      if_pos (show L + 1 ≤ m by omega), e]
    exact vspine_cons _ cell (L + 1) _

theorem img_pull_ge {m : Nat} {τ σ : BState} (x : Pull τ σ) (hL : m ≤ τ.L) :
    img cell m σ = img cell m τ ∙ .var (τ.L + 1) := by
  cases x with
  | pull s L k _ =>
    simp only at hL
    simp only [img, st, List.foldl_append, List.foldl_cons, List.foldl_nil, vsubst, cl,
      if_neg (show ¬ L + 1 ≤ m by omega), show m - (L + 1) = 0 by omega,
      show m - L = 0 by omega, vspine]

theorem img_step {m : Nat} {τ σ : BState} (x : SStep τ σ) :
    hstep (img cell m τ) = some (img cell m σ) := by
  cases x with
  | step a b c r L k =>
    apply hstep_vspine
    simp only [st, List.foldl_cons, vsubst_foldl, vsubst]
    exact hstep_foldl _ rfl

/-! ## 5. SHIFT (simultaneous form) and Theorem CV -/

/-- **SHIFT (simultaneous form; Theorem CV).**  Let a run of the bare machine go from `σ₀`
    (with `σ₀.L ≤ m`) to `σ`, with `n` S-steps, ending with at most `m` known positions.  Then
    the image of `σ` at word length `m` is exactly the `n`-th head reduct of the image of `σ₀`
    applied to the fresh variables `x_{m+1}, …, x_{σ.L}` (none if `σ.L ≤ m`): the machine run
    agrees step for step with head reduction of the closed program. -/
theorem shift (hc : Cells cell) {m n r : Nat} {σ₀ σ : BState} (p : Path cell n r σ₀ σ)
    (h0 : σ₀.L ≤ m) (hk : σ.k ≤ m) :
    viter n (vspine (img cell m σ₀) .var (m + 1) (σ.L - m)) = some (img cell m σ) := by
  induction p with
  | refl τ => rw [show τ.L - m = 0 by omega]; rfl
  | @aux n r σ₁ τ σ' p x ih =>
    have := x.fields
    rw [this.1, img_aux hc x (by omega)]
    exact ih h0 (by omega)
  | @pull n r σ₁ τ σ' p x ih =>
    obtain ⟨hL, hk', -, -⟩ := x.fields
    rcases Nat.lt_or_ge τ.L m with hlt | hge
    · rw [img_pull_lt x hlt, hL, show τ.L + 1 - m = τ.L - m by omega]
      exact ih h0 (by omega)
    · rw [img_pull_ge x hge, hL, show τ.L + 1 - m = (τ.L - m) + 1 by omega]
      have e : m + 1 + (τ.L - m) = τ.L + 1 := by omega
      show viter n (vspine _ .var (m + 1) (τ.L - m) ∙ .var (m + 1 + (τ.L - m))) = _
      rw [e]
      exact viter_app _ (ih h0 (by omega))
  | @step n r σ₁ τ σ' p x ih =>
    have := x.fields
    rw [this.1, viter_succ', ih h0 (by omega), Option.bind_some, img_step x]
  | @read n r σ₁ τ σ' p x ih =>
    have := x.fields
    rw [this.1, img_read x]
    exact ih h0 (by omega)

/-- The image of the reader start is the closed program `t_w = R w₁ ⋯ w_m`. -/
theorem img_init {R : VTerm} (hR : isOpen R = false) (m : Nat) :
    img cell m ⟨R, [], 0, 0⟩ = vspine R cell 1 m := by
  simp only [img, st, List.foldl_nil, vsubst_closed _ hR, Nat.sub_zero]

/-! ## 6. CLOSED-DEATH -/

/-- The spine `t x_a ⋯ x_{a+n-1}` is `S f g` only when `t` is `S`, `S p` or `S p q`. -/
theorem hnf_of_spine {t f g : VTerm} {a : Nat} :
    ∀ {n : Nat}, vspine t .var a n = .S ∙ f ∙ g → IsHnf (toTerm t)
  | 0, h => by subst h; exact Or.inr (Or.inr ⟨_, _, rfl⟩)
  | 1, h => by
    simp only [vspine, VTerm.app.injEq] at h
    rw [h.1]; exact Or.inr (Or.inl ⟨_, rfl⟩)
  | 2, h => by
    simp only [vspine, VTerm.app.injEq] at h
    rw [h.1.1]; exact Or.inl rfl
  | n + 3, h => by
    simp only [vspine, VTerm.app.injEq] at h
    obtain ⟨⟨h1, -⟩, -⟩ := h
    cases h1

/-- One step of `t' x_a ⋯` is a step inside `t'`, unless `t'` is a head normal form. -/
theorem step_shape {t' : VTerm} (hn : ¬ IsHnf (toTerm t')) {a : Nat} :
    ∀ {n : Nat} {u : VTerm}, VStep (vspine t' .var a n) u →
      ∃ t'', VStep t' t'' ∧ u = vspine t'' .var a n
  | 0, u, h => ⟨u, h, rfl⟩
  | n + 1, u, h => by
    change VStep (vspine t' .var a n ∙ .var (a + n)) u at h
    generalize hv : vspine t' .var a n = v at h
    cases h with
    | S f g x => exact absurd (hnf_of_spine hv) hn
    | left x h' =>
      subst hv
      obtain ⟨t'', h1, rfl⟩ := step_shape hn h'
      exact ⟨t'', h1, rfl⟩
    | right f h' => cases h'

/-- **CLOSED-DEATH, item 1.** If `T` has no head normal form, every reduct of
    `T x_a ⋯ x_{a+n-1}` is `T' x_a ⋯ x_{a+n-1}` with `T →* T'`: no step uses a variable. -/
theorem reduct_shape {T : VTerm} (hT : ¬ HasHnf (toTerm T)) {a n : Nat} {u : VTerm}
    (h : VSteps (vspine T .var a n) u) : ∃ T', VSteps T T' ∧ u = vspine T' .var a n := by
  suffices H : ∀ {s u : VTerm}, VSteps s u → ∀ t', VSteps T t' → s = vspine t' .var a n →
      ∃ T', VSteps T T' ∧ u = vspine T' .var a n from H h T (.refl _) rfl
  intro s u h
  induction h with
  | refl => intro t' ht' e; exact ⟨t', ht', e⟩
  | step s _ ih =>
    intro t' ht' e
    subst e
    have hn : ¬ IsHnf (toTerm t') := fun hh => hT ⟨_, vsteps_toTerm ht', hh⟩
    obtain ⟨t'', h1, rfl⟩ := step_shape hn s
    exact ih t'' (vsteps_snoc ht' h1) rfl

theorem vhd_img_var {m j : Nat} {σ : BState} (hh : σ.h = .var j) (hj : m < j) :
    vhd (img cell m σ) = .var j := by
  simp only [img, vhd_vspine, st, vsubst_foldl, vhd_foldl, hh, vsubst, cl,
    if_neg (show ¬ j ≤ m by omega)]
  rfl

theorem cells_emb {c : Nat → Term} (hc : ∀ i, PureS (c i)) : Cells (fun i => emb (c i)) :=
  fun i => emb_closed (hc i)

section reader
variable {r : Term} {c : Nat → Term} (hr : PureS r) (hc : ∀ i, PureS (c i))
include hr hc

omit hc in
/-- The image of the start, as the embedded closed program `t_w`. -/
theorem img_start (m : Nat) :
    img (fun i => emb (c i)) m ⟨emb r, [], 0, 0⟩ = emb (tspine r c 1 m) := by
  rw [img_init (emb_closed hr), emb_tspine]

/-- Every state with at most `m` known positions on a run from the reader start is
    S-headed or headed by a position `≤ m`, if `t_w` has no head normal form. -/
theorem head_le {m : Nat} (h : ¬ HasHnf (tspine r c 1 m)) {n q : Nat} {σ : BState}
    (p : Path (fun i => emb (c i)) n q ⟨emb r, [], 0, 0⟩ σ) (hk : σ.k ≤ m) :
    ∀ j, σ.h = .var j → j ≤ m := by
  intro j hj
  refine Decidable.byContradiction fun hjm => ?_
  have hs := shift (cells_emb hc) p (Nat.zero_le _) hk
  rw [img_start hr] at hs
  have hT : ¬ HasHnf (toTerm (emb (tspine r c 1 m))) := by
    rw [toTerm_emb (tspine_pure hr hc 1 m)]; exact h
  obtain ⟨T', hT', e⟩ := reduct_shape hT (viter_sound hs)
  have h1 := vhd_img_var (cell := fun i => emb (c i)) hj (Nat.lt_of_not_le hjm)
  rw [e, vhd_vspine,
    vhd_of_closed (vsteps_closed hT' (emb_closed (tspine_pure hr hc 1 m)))] at h1
  cases h1

/-- **CLOSED-DEATH.** If the closed program `t_w = r c₁ ⋯ c_m` has no head normal form, then
    no state of the bare run from the reader start has a variable head `x_j` with `j > m`, and
    the known prefix never passes `m`: `node(w)` does not exist (neither a read at `m + 1` nor a
    skip). -/
theorem closed_death {m : Nat} (h : ¬ HasHnf (tspine r c 1 m)) {n q : Nat} {σ : BState}
    (p : Path (fun i => emb (c i)) n q ⟨emb r, [], 0, 0⟩ σ) :
    σ.k ≤ m ∧ ∀ j, σ.h = .var j → j ≤ m := by
  suffices hk : σ.k ≤ m from ⟨hk, head_le hr hc h p hk⟩
  generalize hσ₀ : (⟨emb r, [], 0, 0⟩ : BState) = σ₀ at p
  induction p with
  | refl => subst hσ₀; exact Nat.zero_le _
  | aux _ x ih => rw [x.fields.2]; exact ih hσ₀
  | pull _ x ih => rw [x.fields.2.1]; exact ih hσ₀
  | step _ x ih => rw [x.fields.2.1]; exact ih hσ₀
  | @read n q σ₁ τ σ' p x ih =>
    subst hσ₀
    cases x with
    | read j s L k hkj => exact head_le hr hc h p (ih rfl) j rfl

end reader

/-! ## 7. PULL-WHNF -/

/-- On a run that pulls past `K` there is a pull of position `K + 1`. -/
theorem find_pull {K n q : Nat} {σ₀ σ : BState} (p : Path cell n q σ₀ σ)
    (h0 : σ₀.L ≤ K) (hK : K < σ.L) :
    ∃ n' q' τ τ', Path cell n' q' σ₀ τ ∧ Pull τ τ' ∧ τ.L = K := by
  induction p with
  | refl => exact absurd hK (Nat.not_lt.mpr h0)
  | aux p x ih => exact ih h0 (by have := x.fields.1; omega)
  | step p x ih => exact ih h0 (by have := x.fields.1; omega)
  | read p x ih => exact ih h0 (by have := x.fields.1; omega)
  | @pull n q σ₁ τ σ' p x ih =>
    rcases Nat.lt_or_ge K τ.L with h | h
    · exact ih h0 h
    · have := x.fields.1
      exact ⟨n, q, τ, σ', p, x, by omega⟩

section reader1
variable {r : Term} {c : Nat → Term} (hr : PureS r) (hc : ∀ i, PureS (c i))
include hr hc

/-- **PULL-WHNF (only if).** If the run pulls position `K + 1`, then `r c₁ ⋯ c_K` has a head
    normal form. -/
theorem hnf_of_pull {K n q : Nat} {σ : BState}
    (p : Path (fun i => emb (c i)) n q ⟨emb r, [], 0, 0⟩ σ) (hK : K < σ.L) :
    HasHnf (tspine r c 1 K) := by
  obtain ⟨n', q', τ, τ', p', x, hτ⟩ := find_pull p (Nat.zero_le _) hK
  have hreach : Reach (fun i => emb (c i)) τ := ⟨_, n', q', .reader _ (emb_closed hr), p'⟩
  have hkL : τ.k ≤ K := hτ ▸ (inv_reach (cells_emb hc) hreach).2.2.1
  have hs := shift (cells_emb hc) p' (Nat.zero_le _) hkL
  rw [img_start hr, hτ, Nat.sub_self] at hs
  cases x with
  | pull s L k hlen =>
    simp only at hτ
    subst hτ
    have e : img (fun i => emb (c i)) L ⟨.S, s, L, k⟩ =
        (s.map (vsubst (cl (fun i => emb (c i)) L))).foldl (· ∙ ·) .S := by
      simp only [img, st, Nat.sub_self, vspine, vsubst_foldl, vsubst]
    rw [e] at hs
    refine ⟨_, ?_, isHnf_foldl_S (l := s.map (vsubst (cl (fun i => emb (c i)) L)))
      (by simpa using hlen)⟩
    have := vsteps_toTerm (viter_sound hs)
    simp only [vspine] at this
    rwa [toTerm_emb (tspine_pure hr hc 1 L)] at this

end reader1

/-- A term with a head normal form reaches, by head steps, a term with no head step. -/
theorem hnf_viter {t : Term} (ht : PureS t) (h : HasHnf t) :
    ∃ n v, viter n (emb t) = some v ∧ hstep v = none := by
  obtain ⟨u, hw, hu⟩ := h
  have hwu : Whnf u := by
    rcases hu with rfl | ⟨x, rfl⟩ | ⟨x, y, rfl⟩
    · exact .S
    · exact .S1 x
    · exact .S2 x y
  obtain ⟨v, ⟨hs, hv⟩, -⟩ := eval_back hw ⟨.refl u, hwu⟩
  clear hw hu hwu
  induction hs with
  | refl t =>
    refine ⟨0, emb t, rfl, ?_⟩
    rw [WriteOnlyMono.hstep_emb ht, whnf_iff_step?_none.mp hv]
    rfl
  | @step t t' w s _ ih =>
    obtain ⟨n, v', h1, h2⟩ := ih (HnfS.wstep_pure s.weak ht).1 hv
    refine ⟨n + 1, v', ?_, h2⟩
    simp only [viter, WriteOnlyMono.hstep_emb ht, step?_complete s, Option.map_some,
      Option.bind_some]
    exact h1

/-- From a state at head `t` (variables `≤ K`), unfoldings, known substitutions and at most one
    read reach an S-state without a step or a pull, with at most `K` known positions. -/
theorem settle (hc : Cells cell) {K : Nat} (t : VTerm) (s : List VTerm) (L k : Nat) (hk : k ≤ K)
    (ht : Below (K + 1) t) :
    ∃ s' k' q, k' ≤ K ∧ Path cell 0 q ⟨t, s, L, k⟩ ⟨.S, s', L, k'⟩ := by
  have p1 := unfold_path (cell := cell) t s L k
  rcases vhd_atom t with h | ⟨v, h⟩
  · rw [h] at p1
    exact ⟨_, k, 0, hk, p1⟩
  · rw [h] at p1
    have hv : v < K + 1 := below_vhd ht h
    have p3 := unfold_path (cell := cell) (cell v) (vargs t ++ s) L
    by_cases hvk : v ≤ k
    · have p2 := Path.aux p1 (Aux.known v (vargs t ++ s) L k hvk)
      have p := p2.trans (p3 k)
      rw [vhd_of_closed (hc v)] at p
      exact ⟨_, k, 0, hk, p⟩
    · have p2 := Path.aux (Path.read p1 (Read.read v (vargs t ++ s) L k (by omega)))
        (Aux.known v (vargs t ++ s) L v (Nat.le_refl v))
      have p := p2.trans (p3 v)
      rw [vhd_of_closed (hc v)] at p
      exact ⟨_, v, 1, by omega, p⟩

/-- The forward half of PULL-WHNF: while the image at word length `K` has a head normal form
    `n` head steps away and `d` positions `≤ K` remain unpulled, the run reaches the pull of
    position `K + 1`. -/
theorem drive (hc : Cells cell) {K : Nat} {v : VTerm} (hv : hstep v = none) :
    ∀ (N n d : Nat) (σ : BState), n + d < N → Reach cell σ → σ.L + d = K → σ.k ≤ K →
      viter n (img cell K σ) = some v → ∃ n' q' σ', Path cell n' q' σ σ' ∧ σ'.L = K + 1 := by
  intro N
  induction N with
  | zero => intro n d σ h; exact absurd h (Nat.not_lt_zero _)
  | succ N ih =>
    intro n d σ hN hr hL hk hn
    obtain ⟨h, s, L, k⟩ := σ
    simp only at hL hk
    have hB : Below (K + 1) h := below_mono (show L + 1 ≤ K + 1 by omega) (inv_reach hc hr).1
    obtain ⟨s', k', q, hk', p1⟩ := settle hc h s L k hk hB
    have hr1 := hr.path p1
    have e1 : img cell K ⟨.S, s', L, k'⟩ = img cell K ⟨h, s, L, k⟩ := by
      have := shift hc p1 (show L ≤ K by omega) hk'
      rw [show L - K = 0 by omega] at this
      exact (Option.some.inj this).symm
    rw [← e1] at hn
    rcases Nat.lt_or_ge s'.length 3 with hlen | hlen
    · have x := Pull.pull s' L k' hlen
      cases d with
      | zero => exact ⟨_, _, _, Path.pull p1 x, by simp only; omega⟩
      | succ d =>
        have p2 : Path cell 0 0 ⟨.S, s', L, k'⟩ ⟨.S, s' ++ [.var (L + 1)], L + 1, k'⟩ :=
          .pull (.refl _) x
        have e2 := shift hc p2 (show L ≤ K by omega) hk'
        rw [show L + 1 - K = 0 by omega] at e2
        have e2 := (Option.some.inj e2)
        obtain ⟨n', q', σ', p3, h3⟩ := ih n d _ (by omega) (hr1.path p2) (by simp only; omega)
          hk' (by rw [← e2]; exact hn)
        exact ⟨_, _, σ', p1.trans (p2.trans p3), h3⟩
    · obtain ⟨a, b, c, rest, rfl⟩ : ∃ a b c rest, s' = a :: b :: c :: rest := by
        match s', hlen with
        | a :: b :: c :: rest, _ => exact ⟨a, b, c, rest, rfl⟩
      have p2 : Path cell 1 0 ⟨.S, a :: b :: c :: rest, L, k'⟩ ⟨a, c :: (b ∙ c) :: rest, L, k'⟩ :=
        .step (.refl _) (SStep.step a b c rest L k')
      have e2 := shift hc p2 (show L ≤ K by omega) hk'
      rw [show L - K = 0 by omega] at e2
      have hs : hstep (img cell K ⟨.S, a :: b :: c :: rest, L, k'⟩) =
          some (img cell K ⟨a, c :: (b ∙ c) :: rest, L, k'⟩) := by
        simpa [viter, vspine] using e2
      cases n with
      | zero =>
        simp only [viter, Option.some.injEq] at hn
        rw [← hn, hs] at hv
        cases hv
      | succ n =>
        simp only [viter, hs, Option.bind_some] at hn
        obtain ⟨n', q', σ', p3, h3⟩ := ih n d _ (by omega) (hr1.path p2) (by simp only; omega)
          hk' hn
        exact ⟨_, _, σ', p1.trans (p2.trans p3), h3⟩

section reader2
variable {r : Term} {c : Nat → Term} (hr : PureS r) (hc : ∀ i, PureS (c i))
include hr hc

/-- **PULL-WHNF (if).** If `r c₁ ⋯ c_K` has a head normal form, the run from the reader start
    pulls position `K + 1`. -/
theorem pull_of_hnf {K : Nat} (h : HasHnf (tspine r c 1 K)) :
    ∃ n q σ, Path (fun i => emb (c i)) n q ⟨emb r, [], 0, 0⟩ σ ∧ σ.L = K + 1 := by
  obtain ⟨n, v, h1, h2⟩ := hnf_viter (tspine_pure hr hc 1 K) h
  have hreach : Reach (fun i => emb (c i)) ⟨emb r, [], 0, 0⟩ :=
    ⟨_, 0, 0, .reader _ (emb_closed hr), .refl _⟩
  exact drive (cells_emb hc) h2 (n + K + 1) n K _ (by omega) hreach (by simp only; omega)
    (Nat.zero_le _) (by rw [img_start hr]; exact h1)

/-- The run is *live*: its known prefix grows without bound. -/
def Live (cell : Nat → VTerm) (σ₀ : BState) : Prop :=
  ∀ N, ∃ n q σ, Path cell n q σ₀ σ ∧ N ≤ σ.k

/-- **PULL-WHNF.** The bare run with reader `r` and cells `c` is live iff every prefix
    `r c₁ ⋯ c_K` of the closed program has a head normal form. -/
theorem live_iff :
    Live (fun i => emb (c i)) ⟨emb r, [], 0, 0⟩ ↔ ∀ K, HasHnf (tspine r c 1 K) := by
  constructor
  · intro hl K
    obtain ⟨n, q, σ, p, hk⟩ := hl (K + 1)
    have hreach : Reach (fun i => emb (c i)) σ := ⟨_, n, q, .reader _ (emb_closed hr), p⟩
    have := (inv_reach (cells_emb hc) hreach).2.2.1
    exact hnf_of_pull hr hc p (by omega)
  · intro h N
    obtain ⟨n, q, σ, p, hL⟩ := pull_of_hnf hr hc (h (N + 3))
    have hreach : Reach (fun i => emb (c i)) σ := ⟨_, n, q, .reader _ (emb_closed hr), p⟩
    have := window (cells_emb hc) hreach
    exact ⟨n, q, σ, p, by omega⟩

end reader2

/-! ## 8. Capstones -/

theorem tspine_S {J : Term} {g : Nat → Term} {n : Nat} (hS : ∀ i, 1 ≤ i → i ≤ n → g i = S) :
    ∀ j, j ≤ n → tspine J g 1 j = HnfDeath.appS J j
  | 0, _ => rfl
  | j + 1, hj => by
    simp only [tspine, HnfDeath.appS, tspine_S hS j (by omega), hS (1 + j) (by omega) (by omega)]

/-- **DEPTH-2 in the machine.** For `J₀ ∈ 𝓛`, `n ≥ 4`, a cell `e ≠ S` and `c, c' ∈ {S, e}`, the
    bare run with reader `J₀` on any tape whose first `n + 3` cells are `Sⁿ e c c'` never reads
    a position beyond `n + 3` and never has a variable head beyond it: `node(Sⁿ e c c')` does
    not exist. -/
theorem depth2_no_read {J e c c' : Term} (hJ : PureS J) (hL : HnfDeath.InL J) {n : Nat}
    (hn : 4 ≤ n) (he : PureS e) (hne : e ≠ S) (hc : c = S ∨ c = e) (hc' : c' = S ∨ c' = e)
    {g : Nat → Term} (hg : ∀ i, PureS (g i)) (hS : ∀ i, 1 ≤ i → i ≤ n → g i = S)
    (h1 : g (n + 1) = e) (h2 : g (n + 2) = c) (h3 : g (n + 3) = c') {N q : Nat} {σ : BState}
    (p : Path (fun i => emb (g i)) N q ⟨emb J, [], 0, 0⟩ σ) :
    σ.k ≤ n + 3 ∧ ∀ j, σ.h = .var j → j ≤ n + 3 := by
  apply closed_death hJ hg _ p
  have e : tspine J g 1 (n + 3) = HnfDeath.appS J n ⬝ e ⬝ c ⬝ c' := by
    simp only [tspine, tspine_S hS n (Nat.le_refl n), show 1 + n = n + 1 by omega,
      show 1 + (n + 1) = n + 2 by omega, show 1 + (n + 2) = n + 3 by omega, h1, h2, h3]
  rw [e]
  exact HnfDeath.depth2 hJ hL hn he hne hc hc'

/-- **DEPTH-2 (a) in the machine.** For `J₀ ∈ 𝓛` and `n ≥ 4`, on any tape that begins
    `Sⁿ c₁ c₂ c₃ c₄` with `c₁ ≠ S`, the bare run never reads beyond position `n + 4`. -/
theorem depth2_any_no_read {J : Term} (hJ : PureS J) (hL : HnfDeath.InL J) {n : Nat} (hn : 4 ≤ n)
    {g : Nat → Term} (hg : ∀ i, PureS (g i)) (hS : ∀ i, 1 ≤ i → i ≤ n → g i = S)
    (hne : g (n + 1) ≠ S) {N q : Nat} {σ : BState}
    (p : Path (fun i => emb (g i)) N q ⟨emb J, [], 0, 0⟩ σ) :
    σ.k ≤ n + 4 ∧ ∀ j, σ.h = .var j → j ≤ n + 4 := by
  apply closed_death hJ hg _ p
  have e : tspine J g 1 (n + 4) =
      HnfDeath.appS J n ⬝ g (n + 1) ⬝ g (n + 2) ⬝ g (n + 3) ⬝ g (n + 4) := by
    simp only [tspine, tspine_S hS n (Nat.le_refl n), show 1 + n = n + 1 by omega,
      show 1 + (n + 1) = n + 2 by omega, show 1 + (n + 2) = n + 3 by omega,
      show 1 + (n + 3) = n + 4 by omega]
  rw [e]
  exact HnfDeath.depth2_any hJ hL hn (hg _) (hg _) (hg _) (hg _) hne

/-- The cell function of the cyclic chain `β`: position `i ≥ 1` holds `β_i`. -/
def chainCell (bs : List Term) (i : Nat) : Term := bs.getD ((i - 1) % bs.length) S

theorem tspine_chain (J : Term) (bs : List Term) :
    ∀ j, tspine J (chainCell bs) 1 j = HnfDeath.chainT J bs j
  | 0 => rfl
  | j + 1 => by
    simp only [tspine, HnfDeath.chainT, tspine_chain J bs j, chainCell,
      show 1 + j - 1 = j by omega]

/-- **LIVE-S in the machine.** A cyclic chain `(J₀, β)` with a cell other than `S` is not
    live: its bare run's known prefix is bounded. -/
theorem chain_not_live {J : Term} {bs : List Term} (hJ : PureS J) (hbs : ∀ b ∈ bs, PureS b)
    (hne : ∃ b ∈ bs, b ≠ S) :
    ¬ Live (fun i => emb (chainCell bs i)) ⟨emb J, [], 0, 0⟩ := by
  intro hl
  have hc : ∀ i, PureS (chainCell bs i) := fun i => HnfDeath.getD_pure hbs _
  obtain ⟨K, -, hK⟩ := HnfDeath.liveS_fold hJ hbs hne
  have := (live_iff hJ hc).1 hl K
  rw [tspine_chain] at this
  exact hK this

end BareShift
