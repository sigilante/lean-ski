import Ski.BareLookahead
import Ski.HnfDeath
open Term

/-!
# Machine ↔ closed image, CLOSED-DEATH, PULL-WHNF: the fold death lemmas on the bare machine

Notes: `notes/UNIV-P4-BARE-PROOF.md` §1–§2 (node, read event, Theorem CV),
`notes/UNIV-P4-DEATH.md` §3.1 (CLOSED-DEATH), `notes/UNIV-P4-LIVECONV.md` §2.1 (PULL-WHNF),
`notes/UNIV-ROUTE-SEARCH.md` §3.1 (SHIFT; only partly covered, see `shift` below).  The
machine is `BareLookahead`'s lazy bare machine; the death certificates are `HnfDeath`'s, about
closed pure-S `Term`s.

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
* `shift` (the **machine ↔ closed-image** form: PULL-WHNF item 1 together with Theorem CV):
  along any run from `σ₀` with `σ₀.L ≤ m` that ends with at most `m` known positions, the
  image after `n` S-steps is exactly the `n`-th head reduct (`viter n`, the deterministic head
  reduction `WriteOnlyMono.hstep`) of `img σ₀ x_{m+1} ⋯ x_L`, `L` the end state's pull count.
  Each S-step of the machine is one head step of the image; unfoldings, known substitutions,
  read moves at positions `≤ m` and pulls of positions `≤ m` leave the image unchanged; a pull
  of a position `> m` appends that variable.  From the reader start, `img σ₀ = emb t_w`
  (`img_init`).  This relates one run to head reduction of the closed image at one fixed
  word length `m`.  It is **not** ROUTE-SEARCH §3.1's SHIFT (the run for `w u` is the image of
  the run for `w` under `[W := u]`, step for step): no lemma here relates the images at `m`
  and `m + 1`.  The symbolic form X4 (runs whose opaque labels contain variables) is not
  covered either: `Cells` requires every cell to be closed.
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
* Capstones: `depth2_no_read` (from `HnfDeath.depth2`): for `J₀ ∈ 𝓛` **used as the
  machine's reader** (the prefix `x` is empty), `n ≥ 4`, `e ≠ S` and `c, c' ∈ {S, e}`, the
  bare run with reader `J₀` on any word that begins `Sⁿ e c c'` never reads past position
  `n + 3`; `depth2_any_no_read` likewise for `Sⁿ c₁ c₂ c₃ c₄`, `c₁ ≠ S`.  The general form,
  reader `r` and prefix `x` of length `a` with `t_x = tspine r c 1 a ∈ 𝓛`, is
  `depth2_no_read_prefix` / `depth2_any_no_read_prefix` (bounds `a + n + 3`, `a + n + 4`),
  through the glue `tspine_glue : tspine r c 1 (a + b) = tspine (tspine r c 1 a) c (a + 1) b`.
  `chain_not_live` (from `HnfDeath.liveS_fold`): a cyclic chain with a cell other than `S` is
  not live; this is the LIVE-S half of LIVE-SYN only.
* `live_iff_reads`: from a reachable state, `Live` (the known prefix `k` is unbounded) iff the
  number of read moves is unbounded (`path_mono` one way; `k_le_reads`, each read raises `k`
  by at most 3, the other).
* `R = none` (`Init.none`, start `⟨x₁, [], 1, 0⟩`): `none_path` / `none_of_reader` reindex its
  run as the read of `x₁`, the substitution of `c₁`, then the run with reader `c₁` on the
  shifted cells `i ↦ c_{i+1}`, with every position shifted up by one (`bren`), step for step.
  Hence `closed_death_none` (if `c₁ ⋯ c_{m+1}` has no head normal form, the run never reads or
  has a variable head past `m + 1`) and `live_iff_none` (live iff every `c₁ ⋯ c_{K+1}` has a
  head normal form).

Scope: the number of S-steps before the pull equals the number of head steps to the whnf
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

/-! ## 5. The machine ↔ closed-image correspondence (PULL-WHNF item 1, Theorem CV) -/

/-- **Machine ↔ closed image (PULL-WHNF item 1; Theorem CV).**  Let a run of the bare machine
    go from `σ₀` (with `σ₀.L ≤ m`) to `σ`, with `n` S-steps, ending with at most `m` known
    positions.  Then the image of `σ` at word length `m` is exactly the `n`-th head reduct of
    the image of `σ₀` applied to the fresh variables `x_{m+1}, …, x_{σ.L}` (none if
    `σ.L ≤ m`): the machine run agrees step for step with head reduction of the closed
    program.  This is for one fixed word length `m` and closed cells (`Cells`).  It is not
    ROUTE-SEARCH §3.1's SHIFT (the run for `w u` is the image of the run for `w` under
    `[W := u]`), which would need a lemma relating the images at `m` and `m + 1`; nor does it
    cover the symbolic runs of X4, whose opaque labels contain variables. -/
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

/-- **DEPTH-2 in the machine, reader `J₀`.** For `J₀ ∈ 𝓛` used as the machine's reader (empty
    prefix `x = ε`), `n ≥ 4`, a cell `e ≠ S` and `c, c' ∈ {S, e}`, the bare run with reader `J₀`
    on any tape whose first `n + 3` cells are `Sⁿ e c c'` never reads a position beyond `n + 3`
    and never has a variable head beyond it: `node(Sⁿ e c c')` does not exist.  For a reader `r`
    and a nonempty prefix `x` with `t_x ∈ 𝓛`, see `depth2_no_read_prefix`. -/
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

/-- **DEPTH-2 (a) in the machine, reader `J₀`.** For `J₀ ∈ 𝓛` used as the machine's reader
    (empty prefix) and `n ≥ 4`, on any tape that begins `Sⁿ c₁ c₂ c₃ c₄` with `c₁ ≠ S`, the bare
    run with reader `J₀` never reads beyond position `n + 4`.  For a reader `r` and a prefix `x`
    with `t_x ∈ 𝓛`, see `depth2_any_no_read_prefix`. -/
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

/-- Spines compose: `t f_a ⋯ f_{a+n+b-1} = (t f_a ⋯ f_{a+n-1}) f_{a+n} ⋯ f_{a+n+b-1}`. -/
theorem tspine_add (t : Term) (f : Nat → Term) (a n : Nat) :
    ∀ b, tspine t f a (n + b) = tspine (tspine t f a n) f (a + n) b
  | 0 => rfl
  | b + 1 => by
    show tspine t f a (n + b) ⬝ f (a + (n + b)) = tspine (tspine t f a n) f (a + n) b ⬝ f (a + n + b)
    rw [tspine_add t f a n b, Nat.add_assoc]

/-- **Glue.** `t_{xy} = t_x y₁ ⋯ y_b` with `t_x = tspine r c 1 a`: the closed program of a word
    with prefix `x` of length `a` is `t_x` applied to the cells after the prefix. -/
theorem tspine_glue (r : Term) (c : Nat → Term) (a b : Nat) :
    tspine r c 1 (a + b) = tspine (tspine r c 1 a) c (a + 1) b := by
  rw [tspine_add, Nat.add_comm 1 a]

theorem tspine_S_from {J : Term} {g : Nat → Term} {a n : Nat}
    (hS : ∀ i, 1 ≤ i → i ≤ n → g (a + i) = S) :
    ∀ j, j ≤ n → tspine J g (a + 1) j = HnfDeath.appS J j
  | 0, _ => rfl
  | j + 1, hj => by
    simp only [tspine, HnfDeath.appS, tspine_S_from hS j (Nat.le_of_succ_le hj), Nat.add_assoc,
      hS (1 + j) (Nat.le_add_right 1 j) (by rw [Nat.add_comm]; exact hj)]

/-- **DEPTH-2 in the machine, reader `R` and prefix `x`.** For a reader `r`, a prefix of
    length `a` with `t_x = r c₁ ⋯ c_a ∈ 𝓛`, `n ≥ 4`, a cell `e ≠ S` and `c, c' ∈ {S, e}`: the
    bare run with reader `r` on any tape that continues the prefix with `Sⁿ e c c'` never reads
    a position beyond `a + n + 3` and never has a variable head beyond it. -/
theorem depth2_no_read_prefix {r e c c' : Term} (hr : PureS r) {g : Nat → Term}
    (hg : ∀ i, PureS (g i)) {a : Nat} (hL : HnfDeath.InL (tspine r g 1 a)) {n : Nat}
    (hn : 4 ≤ n) (he : PureS e) (hne : e ≠ S) (hc : c = S ∨ c = e) (hc' : c' = S ∨ c' = e)
    (hS : ∀ i, 1 ≤ i → i ≤ n → g (a + i) = S) (h1 : g (a + n + 1) = e)
    (h2 : g (a + n + 2) = c) (h3 : g (a + n + 3) = c') {N q : Nat} {σ : BState}
    (p : Path (fun i => emb (g i)) N q ⟨emb r, [], 0, 0⟩ σ) :
    σ.k ≤ a + (n + 3) ∧ ∀ j, σ.h = .var j → j ≤ a + (n + 3) := by
  apply closed_death hr hg _ p
  have e : tspine r g 1 (a + (n + 3)) =
      HnfDeath.appS (tspine r g 1 a) n ⬝ e ⬝ c ⬝ c' := by
    rw [tspine_glue]
    simp only [tspine, tspine_S_from hS n (Nat.le_refl n), show a + 1 + n = a + n + 1 by omega,
      show a + 1 + (n + 1) = a + n + 2 by omega, show a + 1 + (n + 2) = a + n + 3 by omega,
      h1, h2, h3]
  rw [e]
  exact HnfDeath.depth2 (tspine_pure hr hg 1 a) hL hn he hne hc hc'

/-- **DEPTH-2 (a) in the machine, reader `R` and prefix `x`.** For a reader `r`, a prefix of
    length `a` with `t_x ∈ 𝓛` and `n ≥ 4`, on any tape that continues the prefix with
    `Sⁿ c₁ c₂ c₃ c₄`, `c₁ ≠ S`, the bare run never reads beyond position `a + n + 4`. -/
theorem depth2_any_no_read_prefix {r : Term} (hr : PureS r) {g : Nat → Term}
    (hg : ∀ i, PureS (g i)) {a : Nat} (hL : HnfDeath.InL (tspine r g 1 a)) {n : Nat}
    (hn : 4 ≤ n) (hS : ∀ i, 1 ≤ i → i ≤ n → g (a + i) = S) (hne : g (a + n + 1) ≠ S)
    {N q : Nat} {σ : BState} (p : Path (fun i => emb (g i)) N q ⟨emb r, [], 0, 0⟩ σ) :
    σ.k ≤ a + (n + 4) ∧ ∀ j, σ.h = .var j → j ≤ a + (n + 4) := by
  apply closed_death hr hg _ p
  have e : tspine r g 1 (a + (n + 4)) = HnfDeath.appS (tspine r g 1 a) n ⬝ g (a + n + 1) ⬝
      g (a + n + 2) ⬝ g (a + n + 3) ⬝ g (a + n + 4) := by
    rw [tspine_glue]
    simp only [tspine, tspine_S_from hS n (Nat.le_refl n), show a + 1 + n = a + n + 1 by omega,
      show a + 1 + (n + 1) = a + n + 2 by omega, show a + 1 + (n + 2) = a + n + 3 by omega,
      show a + 1 + (n + 3) = a + n + 4 by omega]
  rw [e]
  exact HnfDeath.depth2_any (tspine_pure hr hg 1 a) hL hn (hg _) (hg _) (hg _) (hg _) hne

/-- The cell function of the cyclic chain `β`: position `i ≥ 1` holds `β_i`. -/
def chainCell (bs : List Term) (i : Nat) : Term := bs.getD ((i - 1) % bs.length) S

theorem tspine_chain (J : Term) (bs : List Term) :
    ∀ j, tspine J (chainCell bs) 1 j = HnfDeath.chainT J bs j
  | 0 => rfl
  | j + 1 => by
    simp only [tspine, HnfDeath.chainT, tspine_chain J bs j, chainCell,
      show 1 + j - 1 = j by omega]

/-- **LIVE-S in the machine.** A cyclic chain `(J₀, β)` with a cell other than `S` is not
    live: its bare run's known prefix is bounded.  This is the LIVE-S half of LIVE-SYN only;
    the rest of LIVE-SYN is not stated in this file. -/
theorem chain_not_live {J : Term} {bs : List Term} (hJ : PureS J) (hbs : ∀ b ∈ bs, PureS b)
    (hne : ∃ b ∈ bs, b ≠ S) :
    ¬ Live (fun i => emb (chainCell bs i)) ⟨emb J, [], 0, 0⟩ := by
  intro hl
  have hc : ∀ i, PureS (chainCell bs i) := fun i => HnfDeath.getD_pure hbs _
  obtain ⟨K, -, hK⟩ := HnfDeath.liveS_fold hJ hbs hne
  have := (live_iff hJ hc).1 hl K
  rw [tspine_chain] at this
  exact hK this

/-! ## 9. `Live` counts read moves -/

/-- A read move raises `k` by at most 3 (it jumps to `j ≤ L` and `L - k ≤ 3`). -/
theorem k_le_reads (hc : Cells cell) {n q : Nat} {σ₀ σ : BState} (h0 : Reach cell σ₀)
    (p : Path cell n q σ₀ σ) : σ.k ≤ σ₀.k + 3 * q := by
  induction p with
  | refl => exact Nat.le_add_right _ _
  | aux _ x ih => rw [x.fields.2]; exact ih h0
  | pull _ x ih => rw [x.fields.2.1]; exact ih h0
  | step _ x ih => rw [x.fields.2.1]; exact ih h0
  | @read n q σ₁ τ υ p x ih =>
    have hτ := inv_reach hc (h0.path p)
    have hw := window hc (h0.path p)
    have ih := ih h0
    cases x with
    | read j s L k hkj =>
      have hj : j < L + 1 := hτ.1
      simp only at hw ih ⊢
      rw [Nat.mul_succ]
      omega

/-- **`Live` = unboundedly many read moves.** From a reachable state, the known prefix grows
    without bound iff the number of read moves does. -/
theorem live_iff_reads (hc : Cells cell) {σ₀ : BState} (h0 : Reach cell σ₀) :
    Live cell σ₀ ↔ ∀ N, ∃ n q σ, Path cell n q σ₀ σ ∧ N ≤ q := by
  constructor
  · intro hl N
    obtain ⟨n, q, σ, p, hk⟩ := hl (σ₀.k + 3 * N)
    refine ⟨n, q, σ, p, ?_⟩
    have h := Nat.le_trans hk (k_le_reads hc h0 p)
    exact Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_left h) (by decide : 0 < 3)
  · intro hr N
    obtain ⟨n, q, σ, p, hq⟩ := hr N
    exact ⟨n, q, σ, p, Nat.le_trans hq (Nat.le_trans (Nat.le_add_left _ _) (path_mono p).2)⟩

/-! ## 10. Reindexing: the `R = none` start -/

/-- Rename position `i` to `i + 1`. -/
def up (i : Nat) : VTerm := .var (i + 1)

/-- Shift a state up by one position: `x_i ↦ x_{i+1}`, `L ↦ L + 1`, `k ↦ k + 1`. -/
def bren (σ : BState) : BState := ⟨vsubst up σ.h, σ.s.map (vsubst up), σ.L + 1, σ.k + 1⟩

theorem up_eq_S : ∀ {t : VTerm}, vsubst up t = .S → t = .S
  | .S, _ => rfl
  | .var _, h => by cases h
  | .app _ _, h => by cases h

theorem up_eq_var : ∀ {t : VTerm} {j : Nat}, vsubst up t = .var j → ∃ i, t = .var i ∧ j = i + 1
  | .S, _, h => by cases h
  | .var i, _, h => by cases h; exact ⟨i, rfl, rfl⟩
  | .app _ _, _, h => by cases h

theorem up_eq_app : ∀ {t f x : VTerm}, vsubst up t = f ∙ x →
    ∃ f' x', t = f' ∙ x' ∧ vsubst up f' = f ∧ vsubst up x' = x
  | .S, _, _, h => by cases h
  | .var _, _, _, h => by cases h
  | .app f' x', _, _, h => by cases h; exact ⟨f', x', rfl, rfl, rfl⟩

/-- The reader run on the shifted cells maps, move for move, to a run on the cells. -/
theorem ren_path (hc : Cells cell) {n q : Nat} {σ τ : BState}
    (p : Path (fun i => cell (i + 1)) n q σ τ) : Path cell n q (bren σ) (bren τ) := by
  induction p with
  | refl => exact .refl _
  | aux _ x ih =>
    cases x with
    | unfold f a s L k => exact .aux ih (Aux.unfold _ _ _ _ _)
    | known i s L k hi =>
      have e : bren ⟨cell (i + 1), s, L, k⟩ = ⟨cell (i + 1), s.map (vsubst up), L + 1, k + 1⟩ := by
        simp only [bren, vsubst_closed _ (hc _)]
      rw [e]
      exact .aux ih (Aux.known _ _ _ _ (Nat.succ_le_succ hi))
  | pull _ x ih =>
    cases x with
    | pull s L k h =>
      have e : bren ⟨.S, s ++ [.var (L + 1)], L + 1, k⟩ =
          ⟨.S, s.map (vsubst up) ++ [.var (L + 1 + 1)], L + 1 + 1, k + 1⟩ := by
        simp only [bren, List.map_append, List.map_cons, List.map_nil, vsubst, up]
      rw [e]
      exact .pull ih (Pull.pull _ _ _ (by rw [List.length_map]; exact h))
  | step _ x ih =>
    cases x with
    | step a b c r L k => exact .step ih (SStep.step _ _ _ _ _ _)
  | read _ x ih =>
    cases x with
    | read j s L k h => exact .read ih (Read.read (j + 1) _ _ _ (Nat.succ_lt_succ h))

theorem aux_back (hc : Cells cell) {τ υ : BState} (x : Aux cell (bren τ) υ) :
    ∃ υ', Aux (fun i => cell (i + 1)) τ υ' ∧ υ = bren υ' := by
  obtain ⟨h, s, L, k⟩ := τ
  generalize hb : bren ⟨h, s, L, k⟩ = β at x
  cases x with
  | unfold f a s' L' k' =>
    simp only [bren, BState.mk.injEq] at hb
    obtain ⟨h1, rfl, rfl, rfl⟩ := hb
    obtain ⟨f', a', rfl, rfl, rfl⟩ := up_eq_app h1
    exact ⟨⟨f', a' :: s, L, k⟩, Aux.unfold _ _ _ _ _, rfl⟩
  | known i s' L' k' hi =>
    simp only [bren, BState.mk.injEq] at hb
    obtain ⟨h1, rfl, rfl, rfl⟩ := hb
    obtain ⟨i', rfl, rfl⟩ := up_eq_var h1
    refine ⟨⟨cell (i' + 1), s, L, k⟩, Aux.known i' s L k (Nat.le_of_succ_le_succ hi), ?_⟩
    simp only [bren, vsubst_closed _ (hc _)]

theorem pull_back {τ υ : BState} (x : Pull (bren τ) υ) : ∃ υ', Pull τ υ' ∧ υ = bren υ' := by
  obtain ⟨h, s, L, k⟩ := τ
  generalize hb : bren ⟨h, s, L, k⟩ = β at x
  cases x with
  | pull s' L' k' hlen =>
    simp only [bren, BState.mk.injEq] at hb
    obtain ⟨h1, rfl, rfl, rfl⟩ := hb
    cases up_eq_S h1
    refine ⟨_, Pull.pull s L k (by simpa using hlen), ?_⟩
    simp only [bren, List.map_append, List.map_cons, List.map_nil, vsubst, up]

theorem step_back {τ υ : BState} (x : SStep (bren τ) υ) : ∃ υ', SStep τ υ' ∧ υ = bren υ' := by
  obtain ⟨h, s, L, k⟩ := τ
  generalize hb : bren ⟨h, s, L, k⟩ = β at x
  cases x with
  | step a b c r L' k' =>
    simp only [bren, BState.mk.injEq] at hb
    obtain ⟨h1, h2, rfl, rfl⟩ := hb
    cases up_eq_S h1
    rcases s with _ | ⟨a', _ | ⟨b', _ | ⟨c', r'⟩⟩⟩
    · cases h2
    · cases h2
    · cases h2
    · simp only [List.map_cons, List.cons.injEq] at h2
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h2
      exact ⟨⟨a', c' :: (b' ∙ c') :: r', L, k⟩, SStep.step _ _ _ _ _ _, rfl⟩

theorem read_back {τ υ : BState} (x : Read (bren τ) υ) : ∃ υ', Read τ υ' ∧ υ = bren υ' := by
  obtain ⟨h, s, L, k⟩ := τ
  generalize hb : bren ⟨h, s, L, k⟩ = β at x
  cases x with
  | read j s' L' k' hj =>
    simp only [bren, BState.mk.injEq] at hb
    obtain ⟨h1, rfl, rfl, rfl⟩ := hb
    obtain ⟨i, rfl, rfl⟩ := up_eq_var h1
    exact ⟨⟨.var i, s, L, i⟩, Read.read i s L k (Nat.lt_of_succ_lt_succ hj), rfl⟩

/-- **Reindexing the `R = none` run.** A run from the `R = none` start `⟨x₁, [], 1, 0⟩` is the
    start itself, its read move (to `⟨x₁, [], 1, 1⟩`), or, after the substitution of `cell 1`,
    the image under `bren` (positions shifted up by one) of a run with the same number of
    S-steps and one read move fewer from the reader start `⟨cell 1, [], 0, 0⟩` on the shifted
    cells `i ↦ cell (i + 1)`. -/
theorem none_path (hc : Cells cell) {n q : Nat} {σ : BState}
    (p : Path cell n q ⟨.var 1, [], 1, 0⟩ σ) :
    (σ = ⟨.var 1, [], 1, 0⟩ ∧ n = 0 ∧ q = 0) ∨ (σ = ⟨.var 1, [], 1, 1⟩ ∧ n = 0 ∧ q = 1) ∨
    ∃ τ q', Path (fun i => cell (i + 1)) n q' ⟨cell 1, [], 0, 0⟩ τ ∧ σ = bren τ ∧ q = q' + 1 := by
  generalize hσ₀ : (⟨.var 1, [], 1, 0⟩ : BState) = σ₀ at p
  induction p with
  | refl => subst hσ₀; exact Or.inl ⟨rfl, rfl, rfl⟩
  | aux _ x ih =>
    subst hσ₀
    rcases ih rfl with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨τ', q', p', rfl, rfl⟩
    · cases x with
      | known _ _ _ _ hi => exact absurd hi (Nat.not_succ_le_zero 0)
    · cases x with
      | known _ _ _ _ hi =>
        refine Or.inr (Or.inr ⟨⟨cell 1, [], 0, 0⟩, 0, .refl _, ?_, rfl⟩)
        simp only [bren, List.map_nil, vsubst_closed _ (hc _)]
    · obtain ⟨υ', x', rfl⟩ := aux_back hc x
      exact Or.inr (Or.inr ⟨υ', q', .aux p' x', rfl, rfl⟩)
  | pull _ x ih =>
    subst hσ₀
    rcases ih rfl with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨τ', q', p', rfl, rfl⟩
    · cases x
    · cases x
    · obtain ⟨υ', x', rfl⟩ := pull_back x
      exact Or.inr (Or.inr ⟨υ', q', .pull p' x', rfl, rfl⟩)
  | step _ x ih =>
    subst hσ₀
    rcases ih rfl with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨τ', q', p', rfl, rfl⟩
    · cases x
    · cases x
    · obtain ⟨υ', x', rfl⟩ := step_back x
      exact Or.inr (Or.inr ⟨υ', q', .step p' x', rfl, rfl⟩)
  | read _ x ih =>
    subst hσ₀
    rcases ih rfl with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨τ', q', p', rfl, rfl⟩
    · cases x with
      | read j _ _ _ hj => exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
    · cases x with
      | read j _ _ _ hj => exact absurd hj (Nat.lt_irrefl 1)
    · obtain ⟨υ', x', rfl⟩ := read_back x
      exact Or.inr (Or.inr ⟨υ', q' + 1, .read p' x', rfl, rfl⟩)

/-- The converse: the read of `x₁` and the substitution of `cell 1`, followed by the image of a
    reader run on the shifted cells, is a run from the `R = none` start. -/
theorem none_of_reader (hc : Cells cell) {n q : Nat} {τ : BState}
    (p : Path (fun i => cell (i + 1)) n q ⟨cell 1, [], 0, 0⟩ τ) :
    Path cell n (1 + q) ⟨.var 1, [], 1, 0⟩ (bren τ) := by
  have e : bren ⟨cell 1, [], 0, 0⟩ = ⟨cell 1, [], 1, 1⟩ := by
    simp only [bren, List.map_nil, vsubst_closed _ (hc _)]
  have p0 : Path cell 0 1 ⟨.var 1, [], 1, 0⟩ (bren ⟨cell 1, [], 0, 0⟩) := by
    rw [e]
    exact .aux (.read (.refl _) (Read.read 1 [] 1 0 Nat.zero_lt_one))
      (Aux.known 1 [] 1 1 (Nat.le_refl 1))
  have := p0.trans (ren_path hc p)
  rwa [Nat.zero_add] at this

theorem tspine_shift (t : Term) (f : Nat → Term) (a : Nat) :
    ∀ n, tspine t (fun i => f (i + 1)) a n = tspine t f (a + 1) n
  | 0 => rfl
  | n + 1 => by simp only [tspine, tspine_shift t f a n, Nat.add_right_comm a 1 n]

/-- **CLOSED-DEATH for `R = none`.** If `c₁ c₂ ⋯ c_{m+1}` has no head normal form, no state of
    the `R = none` run has a variable head beyond `m + 1`, and the known prefix never passes
    `m + 1`. -/
theorem closed_death_none {c : Nat → Term} (hc : ∀ i, PureS (c i)) {m : Nat}
    (h : ¬ HasHnf (tspine (c 1) c 2 m)) {n q : Nat} {σ : BState}
    (p : Path (fun i => emb (c i)) n q ⟨.var 1, [], 1, 0⟩ σ) :
    σ.k ≤ m + 1 ∧ ∀ j, σ.h = .var j → j ≤ m + 1 := by
  rcases none_path (cells_emb hc) p with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ | ⟨τ, q', p', rfl, -⟩
  · exact ⟨Nat.zero_le _, fun j hj => by cases hj; exact Nat.le_add_left 1 m⟩
  · exact ⟨Nat.le_add_left 1 m, fun j hj => by cases hj; exact Nat.le_add_left 1 m⟩
  · have h' : ¬ HasHnf (tspine (c 1) (fun i => c (i + 1)) 1 m) := by
      rw [tspine_shift]; exact h
    obtain ⟨hk, hh⟩ := closed_death (hc 1) (fun i => hc (i + 1)) h' p'
    refine ⟨Nat.succ_le_succ hk, fun j hj => ?_⟩
    obtain ⟨i, hi, rfl⟩ := up_eq_var (t := τ.h) hj
    exact Nat.succ_le_succ (hh i hi)

/-- **PULL-WHNF for `R = none`.** The `R = none` run on cells `c` is live iff every
    `c₁ c₂ ⋯ c_{K+1}` has a head normal form. -/
theorem live_iff_none {c : Nat → Term} (hc : ∀ i, PureS (c i)) :
    Live (fun i => emb (c i)) ⟨.var 1, [], 1, 0⟩ ↔ ∀ K, HasHnf (tspine (c 1) c 2 K) := by
  have hl := live_iff (hc 1) (fun i => hc (i + 1))
  constructor
  · intro hlive K
    have := hl.1 (fun N => by
      obtain ⟨n, q, σ, p, hN⟩ := hlive (N + 2)
      rcases none_path (cells_emb hc) p with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ | ⟨τ, q', p', rfl, -⟩
      · exact absurd hN (Nat.not_succ_le_zero _)
      · exact absurd (Nat.le_of_succ_le_succ hN) (Nat.not_succ_le_zero _)
      · exact ⟨n, q', τ, p', Nat.le_of_succ_le (Nat.le_of_succ_le_succ hN)⟩) K
    rwa [tspine_shift] at this
  · intro h N
    obtain ⟨n, q, τ, p, hN⟩ := hl.2 (fun K => by rw [tspine_shift]; exact h K) N
    exact ⟨_, _, _, none_of_reader (cell := fun i => emb (c i)) (cells_emb hc) p,
      Nat.le_succ_of_le hN⟩

end BareShift
