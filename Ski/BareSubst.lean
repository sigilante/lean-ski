import Ski.BareShift

/-!
# SHIFT and the symbolic run (X4): head reduction and the bare machine under substitution

Notes: `notes/UNIV-ROUTE-SEARCH.md` §3.1 (Lemma SHIFT and its Corollary) and
`notes/UNIV-P4-BARE-PROOF.md` §13.2 item X4 (the run of a closed term on items `F⃗` is the image
of its run on fresh variables up to the first head of an `Fᵢ`) and its uses in §13.4
(E-COLUMN: the symbolic run `Σ` with opaque labels).  `BareShift.shift` relates one machine run
to head reduction of its closed image at one fixed word length; this file adds the
substitution lemmas that relate different images.

## Results
* `viter_vsubst` (**the substitution lemma for head runs**): for any substitution `θ` and any
  term `t`, if none of the reducts `t₀ = t, t₁, …, t_{n-1}` has a head variable moved by `θ`
  (`Fixed`), then `viter n (θ t) = θ (viter n t)`, as `Option`s: the run of `θ t` is the image
  of the run of `t`, step for step, through step `n`, and it halts at step `n` exactly when
  the run of `t` does.  No closedness is assumed.  The `n`-th reduct itself may have a moved
  head (agreement holds up to and including the first moved head; after it the runs may part).
  `viter_vsubst_some` is the unconditional form for steps that exist (a term with a head step
  has head `S`, which no substitution moves).  `hstep_vsubst`: the one-step form.
* `shift_route` (**ROUTE-SEARCH Lemma SHIFT**, per step): `R`, `u₁, u₂, …` closed;
  `ρ_k` = the head run of `R u₁ ⋯ u_k W V₁ ⋯ V_m` with `W = x_{k+1}`, `V_j = x_{k+1+j}`;
  `ρ′` = the head run of `R u₁ ⋯ u_{k+1} V₁ ⋯ V_m`.  If none of `ρ_k`'s first `n` terms has
  head `W`, then `ρ′`'s `n`-th term is the `[W := u_{k+1}]`-image of `ρ_k`'s, both `none` or
  both `some`.  `shift_route_run` is the notes' statement (`ρ_k` never heads `W` ⇒ the runs
  agree at every step); `shift_route_head` is the Corollary's first item, with the Wizard's
  correction of the index: a tail head `V_j` of `ρ_k` is the same variable `V_j` (position
  `k+1+j`) at the same step of `ρ′`, and an `S`-headed hnf stays an hnf.
* `x4_term` (**X4, term form**): `T` closed, items `F_a, …, F_{a+r-1}` arbitrary (open terms
  allowed): the run of `T F_a ⋯ F_{a+r-1}` is the image of the run of `T x_a ⋯ x_{a+r-1}`
  under `[x_i := F_i]`, step for step, as long as no earlier reduct has head some `x_i`.
* Machine form of SHIFT: `timg cell m N σ` is the state's term on the variable tail
  `x_{L+1} ⋯ x_N`, with every position `≤ m` closed by its cell.  `shift_tail` (the form of
  `BareShift.shift` with a fixed tail end `N ≥ σ.L`, no hypothesis on `σ₀.L`): along a run
  ending with at most `m` known positions, the `n`-th head reduct of `timg m N σ₀` is
  `timg m N σ`.  `timg_succ`: `[x_{m+1} := cell (m+1)]` maps `timg m N σ` to
  `timg (m+1) N σ`, for every state.  `shift_machine` combines them: one machine run gives
  both the word-length-`m` and the word-length-`(m+1)` head runs, related by the substitution
  state by state.  `timg_init`: for `m ≤ N`, from the reader start `timg m N` is `R c₁ ⋯ c_m x_{m+1} ⋯ x_N`.
* **X4, machine form** (`path_subst`): `bsub θ` substitutes in the head and the stack of a
  state.  A run of the machine on *any* cells (open ones allowed, `Cells` is not assumed),
  whose every move is taken from a state whose head variable `θ` fixes and, for a pull, whose
  pulled position `θ` fixes (`Guard`), maps to a run of the machine on the cells `θ ∘ cell`
  with the same numbers of S-steps and read moves.  The statement relates the end states; apply
  it to each prefix for intermediate states.  `path_subst_closed`:
  with closed cells, the image run is on the same cells.  `path_label`: the case of one opaque
  label held in `x₀` (position `0` is never pulled or read, so the only guard is that no move
  starts at a state headed by the label): this is the symbolic run `Σ` of E-COLUMN up to its
  first seat, **for one fixed `N`** (fixed frontier coordinates); the `N`-independence of `Σ`
  needs a renaming that fixes `x₀` and shifts positions `≥ 1`, which is not here.  Only this direction is proved: with `move_det` each image state has no other
  successor, but no theorem here says that every run from the image state is an image.

## Not covered
* The renaming between frontier coordinates for different `N` (E-COLUMN's `P = |x| + N`):
  `bsub` keeps `L` and `k`, so it does not move positions.
* The seat rule of `Σ` (the conveyor return of a live label, CJ-SYN), and the claim that the
  pulls during a seat "depend only on how many `Fᵢ` are present": only the run *up to* the
  first seat is the image of the symbolic run here.
* The datum beyond the counts `n` and `q`: fire provenance ("no `S` inside a label fires"),
  the seat code and `ρ`.  A state-by-state version of `path_subst` would give provenance;
  none is stated.
* The iteration of SHIFT over prefix lengths (the Corollary's second item, "every longer
  prefix"): a short induction from `shift_route_run`, not stated.
* The machine form of fact (i) and of the seat pulls for open items (derivable through
  `path_subst` with items at fresh high indices; not stated).
* ROUTE-SEARCH's tail-length bookkeeping for the `S`-hnf case and its loop-identity
  heuristics (seat abstraction, time shift ≤ 300); and the uses of SHIFT for Q2's verdict.
-/

namespace BareSubst
open PureSBasics.Open
open WriteOnlyMono (vhd isOpen hstep viter hstep_var vhd_atom)
open BareLookahead (BState Cells Aux Pull SStep Read Move Path path_mono)
open BareShift (vspine vsubst vsubst_closed vsubst_foldl hstep_app hstep_vspine viter_succ' single
  cl st)

local infixl:70 " ∙ " => VTerm.app

/-! ## 1. Substitution lemmas -/

theorem vsubst_congr {f g : Nat → VTerm} (h : ∀ i, f i = g i) : ∀ t, vsubst f t = vsubst g t
  | .S => rfl
  | .var i => h i
  | .app a b => by simp only [vsubst, vsubst_congr h a, vsubst_congr h b]

theorem vsubst_comp (f g : Nat → VTerm) :
    ∀ t, vsubst g (vsubst f t) = vsubst (fun i => vsubst g (f i)) t
  | .S => rfl
  | .var _ => rfl
  | .app a b => by simp only [vsubst, vsubst_comp f g a, vsubst_comp f g b]

theorem vsubst_vspine (θ : Nat → VTerm) (t : VTerm) (g : Nat → VTerm) (a : Nat) :
    ∀ n, vsubst θ (vspine t g a n) = vspine (vsubst θ t) (fun i => vsubst θ (g i)) a n
  | 0 => rfl
  | n + 1 => by simp only [vspine, vsubst, vsubst_vspine θ t g a n]

theorem vspine_congr {t : VTerm} {f g : Nat → VTerm} {a : Nat} :
    ∀ {n : Nat}, (∀ i, a ≤ i → i < a + n → f i = g i) → vspine t f a n = vspine t g a n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [vspine]
    rw [vspine_congr (n := n) (fun i h1 h2 => h i h1 (Nat.lt_succ_of_lt h2)),
      h (a + n) (Nat.le_add_right a n) (Nat.lt_succ_self _)]

theorem vspine_add (t : VTerm) (f : Nat → VTerm) (a n : Nat) :
    ∀ b, vspine t f a (n + b) = vspine (vspine t f a n) f (a + n) b
  | 0 => rfl
  | b + 1 => by
    show vspine t f a (n + b) ∙ f (a + (n + b)) = vspine (vspine t f a n) f (a + n) b ∙ f (a + n + b)
    rw [vspine_add t f a n b, Nat.add_assoc]

theorem vspine_closed {t : VTerm} {f : Nat → VTerm} (ht : isOpen t = false)
    (hf : ∀ i, isOpen (f i) = false) (a : Nat) : ∀ n, isOpen (vspine t f a n) = false
  | 0 => ht
  | n + 1 => by simp only [vspine, isOpen, vspine_closed ht hf a n, hf, Bool.or_self]

/-! ## 2. Head reduction under substitution -/

/-- `Fixed θ t`: the head of `t` is not moved by `θ`: if it is a variable `x_i`, `θ i = x_i`. -/
def Fixed (θ : Nat → VTerm) (t : VTerm) : Prop := ∀ i, vhd t = .var i → θ i = .var i

/-- The head redex step of `f x` when `f` itself has no head step. -/
def redex : VTerm → VTerm → Option VTerm
  | .app (.app .S y) z, x => some (y ∙ x ∙ (z ∙ x))
  | _, _ => none

theorem hstep_app_none {f : VTerm} (x : VTerm) (h : hstep f = none) :
    hstep (f ∙ x) = redex f x := by
  rcases f with _ | _ | ⟨_ | _ | ⟨_ | _ | _, _⟩, _⟩
  all_goals first | rfl | (rw [WriteOnlyMono.hstep.eq_2 _ x (fun _ _ e => by cases e), h]; rfl)

theorem redex_vsubst {θ : Nat → VTerm} (x : VTerm) :
    ∀ {f : VTerm}, Fixed θ f → redex (vsubst θ f) (vsubst θ x) = (redex f x).map (vsubst θ)
  | .S, _ => rfl
  | .var i, h => by show redex (θ i) _ = none; rw [h i rfl]; rfl
  | .app .S _, _ => rfl
  | .app (.var j) _, h => by
    show redex (θ j ∙ _) _ = none; rw [h j rfl]; rfl
  | .app (.app .S _) _, _ => rfl
  | .app (.app (.var j) _) _, h => by
    show redex (θ j ∙ _ ∙ _) _ = none; rw [h j rfl]; rfl
  | .app (.app (.app _ _) _) _, _ => rfl

/-- **One head step under substitution.** If the head of `t` is not moved by `θ`, the head step
    of `θ t` is the image of the head step of `t` (both `none` or both `some`). -/
theorem hstep_vsubst {θ : Nat → VTerm} : ∀ {t : VTerm}, Fixed θ t →
    hstep (vsubst θ t) = (hstep t).map (vsubst θ)
  | .S, _ => rfl
  | .var i, h => by show hstep (θ i) = none; rw [h i rfl]; rfl
  | .app f x, h => by
    have ih : hstep (vsubst θ f) = (hstep f).map (vsubst θ) := hstep_vsubst (t := f) h
    show hstep (vsubst θ f ∙ vsubst θ x) = (hstep (f ∙ x)).map (vsubst θ)
    cases hf : hstep f with
    | some f' =>
      rw [hf] at ih
      rw [hstep_app x hf, hstep_app _ ih]
      rfl
    | none =>
      rw [hf] at ih
      rw [hstep_app_none x hf, hstep_app_none _ ih]
      exact redex_vsubst x h

/-- A term with a head step has head `S`, which no substitution moves. -/
theorem fixed_of_hstep {θ : Nat → VTerm} {t u : VTerm} (h : hstep t = some u) : Fixed θ t := by
  intro i hi
  rw [hstep_var hi] at h
  cases h

theorem hstep_vsubst_some (θ : Nat → VTerm) {t u : VTerm} (h : hstep t = some u) :
    hstep (vsubst θ t) = some (vsubst θ u) := by
  rw [hstep_vsubst (fixed_of_hstep h), h]
  rfl

/-- **Head runs under substitution, unconditional form.** Every existing head reduct maps to
    the head reduct of the image, for any substitution. -/
theorem viter_vsubst_some (θ : Nat → VTerm) :
    ∀ {n : Nat} {t u : VTerm}, viter n t = some u → viter n (vsubst θ t) = some (vsubst θ u)
  | 0, _, _, h => by cases h; rfl
  | n + 1, t, u, h => by
    simp only [viter] at h ⊢
    cases hs : hstep t with
    | none => rw [hs] at h; cases h
    | some t' =>
      rw [hs, Option.bind_some] at h
      rw [hstep_vsubst_some θ hs, Option.bind_some]
      exact viter_vsubst_some θ h

/-- **The substitution lemma for head runs (SHIFT / X4, term form).** If none of the first `n`
    terms `t₀ = t, …, t_{n-1}` of the head run of `t` has a head variable moved by `θ`, then
    the `n`-th term of the head run of `θ t` is the image of the `n`-th term of the run of
    `t`: both runs are defined through step `n`, or both stop before it at the same step. -/
theorem viter_vsubst (θ : Nat → VTerm) (t : VTerm) :
    ∀ n, (∀ j, j < n → ∀ v, viter j t = some v → Fixed θ v) →
      viter n (vsubst θ t) = (viter n t).map (vsubst θ)
  | 0, _ => rfl
  | n + 1, h => by
    rw [viter_succ', viter_succ',
      viter_vsubst θ t n (fun j hj v hv => h j (Nat.lt_succ_of_lt hj) v hv)]
    cases hv : viter n t with
    | none => rfl
    | some v =>
      show hstep (vsubst θ v) = (hstep v).map (vsubst θ)
      exact hstep_vsubst (h n (Nat.lt_succ_self n) v hv)

/-- A head normal form whose head is not moved stays a head normal form. -/
theorem hnf_vsubst {θ : Nat → VTerm} {v : VTerm} (hv : hstep v = none) (hf : Fixed θ v) :
    hstep (vsubst θ v) = none := by
  rw [hstep_vsubst hf, hv]
  rfl

theorem vhd_vsubst {θ : Nat → VTerm} : ∀ {t : VTerm}, Fixed θ t → vhd (vsubst θ t) = vhd t
  | .S, _ => rfl
  | .var i, h => by show vhd (θ i) = .var i; rw [h i rfl]; rfl
  | .app f _, h => vhd_vsubst (t := f) h

/-! ## 3. ROUTE-SEARCH Lemma SHIFT -/

theorem fixed_single {x : Nat} {w v : VTerm} (h : vhd v ≠ .var x) : Fixed (single x w) v := by
  intro i hi
  have hix : i ≠ x := fun e => h (e ▸ hi)
  show (if i = x then w else .var i) = .var i
  exact if_neg hix

/-- The substitution `[W := u_{k+1}]` maps the start of `ρ_k` to the start of `ρ′`. -/
theorem shift_start {cell : Nat → VTerm} {R : VTerm} (hR : isOpen R = false) (hc : Cells cell)
    (k m : Nat) :
    vsubst (single (k + 1) (cell (k + 1))) (vspine (vspine R cell 1 k) .var (k + 1) (m + 1)) =
      vspine (vspine R cell 1 (k + 1)) .var (k + 2) m := by
  have hT := vspine_closed hR hc 1 k
  rw [← BareShift.vspine_cons, BareShift.vsubst_vspine_var _ _ (fun i hi => by
    show (if i = k + 1 then _ else _) = _
    exact if_neg (by omega))]
  simp only [vsubst, vsubst_closed _ hT, single, if_pos]
  show vspine (vspine R cell 1 k ∙ cell (k + 1)) .var (k + 1 + 1) m =
    vspine (vspine R cell 1 k ∙ cell (1 + k)) .var (k + 2) m
  rw [Nat.add_comm 1 k]

/-- **Lemma SHIFT (ROUTE-SEARCH §3.1), per step.** Let `R` and the cells be closed, `W = x_{k+1}`
    and `V_j = x_{k+1+j}` (`1 ≤ j ≤ m`); `ρ_k` is the head run of `R u₁ ⋯ u_k W V₁ ⋯ V_m` and
    `ρ′` that of `R u₁ ⋯ u_{k+1} V₁ ⋯ V_m`.  If none of the first `n` terms of `ρ_k` has head
    `W`, then the `n`-th term of `ρ′` is the `[W := u_{k+1}]`-image of the `n`-th term of
    `ρ_k` (both exist, or neither). -/
theorem shift_route {cell : Nat → VTerm} {R : VTerm} (hR : isOpen R = false) (hc : Cells cell)
    (k m n : Nat)
    (hW : ∀ j, j < n → ∀ v, viter j (vspine (vspine R cell 1 k) .var (k + 1) (m + 1)) = some v →
      vhd v ≠ .var (k + 1)) :
    viter n (vspine (vspine R cell 1 (k + 1)) .var (k + 2) m) =
      (viter n (vspine (vspine R cell 1 k) .var (k + 1) (m + 1))).map
        (vsubst (single (k + 1) (cell (k + 1)))) := by
  rw [← shift_start hR hc k m]
  exact viter_vsubst _ _ n (fun j hj v hv => fixed_single (hW j hj v hv))

/-- **Lemma SHIFT, the notes' statement.** If `ρ_k` never has `W` at its head, `ρ′` is the image
    of `ρ_k` under `[W := u_{k+1}]`, step for step (so one is eternal iff the other is, and
    they halt at the same step). -/
theorem shift_route_run {cell : Nat → VTerm} {R : VTerm} (hR : isOpen R = false)
    (hc : Cells cell) (k m : Nat)
    (hW : ∀ j v, viter j (vspine (vspine R cell 1 k) .var (k + 1) (m + 1)) = some v →
      vhd v ≠ .var (k + 1)) (n : Nat) :
    viter n (vspine (vspine R cell 1 (k + 1)) .var (k + 2) m) =
      (viter n (vspine (vspine R cell 1 k) .var (k + 1) (m + 1))).map
        (vsubst (single (k + 1) (cell (k + 1)))) :=
  shift_route hR hc k m n (fun j _ v hv => hW j v hv)

/-- **SHIFT, Corollary (first item, index corrected).** If `ρ_k` reaches, at step `n`, a term
    whose head is not `W` (an `S` head or a tail variable `x_i`, `i ≠ k + 1`), and has not
    headed `W` before, then `ρ′` reaches at step `n` a term with the same head; if the term of
    `ρ_k` is a head normal form, so is that of `ρ′`. -/
theorem shift_route_head {cell : Nat → VTerm} {R : VTerm} (hR : isOpen R = false)
    (hc : Cells cell) {k m n : Nat}
    (hW : ∀ j, j < n → ∀ v, viter j (vspine (vspine R cell 1 k) .var (k + 1) (m + 1)) = some v →
      vhd v ≠ .var (k + 1))
    {v : VTerm} (hv : viter n (vspine (vspine R cell 1 k) .var (k + 1) (m + 1)) = some v)
    (hvW : vhd v ≠ .var (k + 1)) :
    ∃ v', viter n (vspine (vspine R cell 1 (k + 1)) .var (k + 2) m) = some v' ∧
      vhd v' = vhd v ∧ (hstep v = none → hstep v' = none) := by
  refine ⟨vsubst (single (k + 1) (cell (k + 1))) v, ?_, vhd_vsubst (fixed_single hvW),
    fun h => hnf_vsubst h (fixed_single hvW)⟩
  rw [shift_route hR hc k m n hW, hv]
  rfl

/-! ## 4. X4, term form -/

/-- Put the item `F i` at the positions `a ≤ i < a + r`; leave every other variable. -/
def items (F : Nat → VTerm) (a r : Nat) (i : Nat) : VTerm :=
  if a ≤ i ∧ i < a + r then F i else .var i

theorem items_start {T : VTerm} (hT : isOpen T = false) (F : Nat → VTerm) (a r : Nat) :
    vsubst (items F a r) (vspine T .var a r) = vspine T F a r := by
  rw [vsubst_vspine, vsubst_closed _ hT]
  exact vspine_congr (fun i h1 h2 => if_pos ⟨h1, h2⟩)

/-- **X4, term form.** For a closed `T` and items `F_a, …, F_{a+r-1}` (arbitrary terms, open
    ones allowed), the `n`-th term of the head run of `T F_a ⋯ F_{a+r-1}` is the image under
    `[x_i := F_i]` of the `n`-th term of the head run of `T x_a ⋯ x_{a+r-1}`, provided none of
    the first `n` terms of the latter has a head `x_i` with `a ≤ i < a + r`. -/
theorem x4_term {T : VTerm} (hT : isOpen T = false) (F : Nat → VTerm) (a r n : Nat)
    (h : ∀ j, j < n → ∀ v, viter j (vspine T .var a r) = some v →
      ∀ i, vhd v = .var i → ¬ (a ≤ i ∧ i < a + r)) :
    viter n (vspine T F a r) = (viter n (vspine T .var a r)).map (vsubst (items F a r)) := by
  rw [← items_start hT F a r]
  exact viter_vsubst _ _ n (fun j hj v hv i hi => if_neg (h j hj v hv i hi))

/-! ## 5. SHIFT on the machine -/

/-- The state's term on the variable tail `x_{L+1} ⋯ x_N`, with every position `≤ m` closed
    by its cell (positions `> m` stay variables). -/
def timg (cell : Nat → VTerm) (m N : Nat) (σ : BState) : VTerm :=
  vsubst (cl cell m) (vspine (st σ) .var (σ.L + 1) (N - σ.L))

variable {cell : Nat → VTerm}

theorem timg_init {R : VTerm} (hR : isOpen R = false) {m N : Nat}
    (hmN : m ≤ N) :
    timg cell m N ⟨R, [], 0, 0⟩ = vspine (vspine R cell 1 m) .var (m + 1) (N - m) := by
  have e : N - 0 = m + (N - m) := by omega
  simp only [timg, st, List.foldl_nil, Nat.zero_add]
  rw [vsubst_vspine, vsubst_closed _ hR, e, vspine_add, Nat.add_comm 1 m]
  rw [vspine_congr (g := .var) (fun i h1 _ => by
      show (if i ≤ m then cell i else .var i) = .var i
      exact if_neg (by omega)),
    vspine_congr (f := fun i => vsubst (cl cell m) (.var i)) (g := cell) (fun i _ h2 => by
      show (if i ≤ m then cell i else .var i) = cell i
      exact if_pos (by omega))]

theorem timg_pull {m N : Nat} {τ σ : BState} (x : Pull τ σ) (hN : σ.L ≤ N) :
    timg cell m N σ = timg cell m N τ := by
  cases x with
  | pull s L k _ =>
    simp only at hN
    have e : N - L = (N - (L + 1)) + 1 := by omega
    simp only [timg, st, List.foldl_append, List.foldl_cons, List.foldl_nil, e]
    rw [← BareShift.vspine_cons]

theorem timg_aux (hc : Cells cell) {m N : Nat} {τ σ : BState} (x : Aux cell τ σ) (hk : τ.k ≤ m) :
    timg cell m N σ = timg cell m N τ := by
  cases x with
  | unfold f x s L k => rfl
  | known i s L k hi =>
    simp only at hk
    simp only [timg, vsubst_vspine, st, vsubst_foldl, vsubst, cl, if_pos (Nat.le_trans hi hk),
      vsubst_closed _ (hc i)]

theorem timg_read {m N : Nat} {τ σ : BState} (x : Read τ σ) : timg cell m N σ = timg cell m N τ := by
  cases x; rfl

theorem timg_step {m N : Nat} {τ σ : BState} (x : SStep τ σ) :
    hstep (timg cell m N τ) = some (timg cell m N σ) := by
  cases x with
  | step a b c r L k =>
    apply hstep_vsubst_some
    apply hstep_vspine
    simp only [st, List.foldl_cons]
    exact WriteOnlyMono.hstep_foldl _ rfl

/-- **Machine ↔ closed image on a fixed variable tail.** Along a run from `σ₀` to `σ` with `n`
    S-steps that ends with at most `m` known positions, and any tail end `N ≥ σ.L`, the `n`-th
    head reduct of `timg m N σ₀` is `timg m N σ`.  (`BareShift.shift` is the tail-free form,
    with the tail running exactly to the end state's pull count.) -/
theorem shift_tail (hc : Cells cell) {m N n q : Nat} {σ₀ σ : BState} (p : Path cell n q σ₀ σ)
    (hk : σ.k ≤ m) (hN : σ.L ≤ N) :
    viter n (timg cell m N σ₀) = some (timg cell m N σ) := by
  induction p with
  | refl => rfl
  | @aux n q σ₁ τ σ' p x ih =>
    have := x.fields
    rw [timg_aux hc x (by omega)]
    exact ih (by omega) (by omega)
  | @pull n q σ₁ τ σ' p x ih =>
    have := x.fields
    rw [timg_pull x hN]
    exact ih (by omega) (by omega)
  | @step n q σ₁ τ σ' p x ih =>
    have := x.fields
    rw [viter_succ', ih (by omega) (by omega), Option.bind_some, timg_step x]
  | @read n q σ₁ τ σ' p x ih =>
    have := x.fields
    rw [timg_read x]
    exact ih (by omega) (by omega)

/-- `[x_{m+1} := cell (m+1)]` maps the word-length-`m` image of any state to its
    word-length-`(m+1)` image. -/
theorem timg_succ (hc : Cells cell) (m N : Nat) (σ : BState) :
    vsubst (single (m + 1) (cell (m + 1))) (timg cell m N σ) = timg cell (m + 1) N σ := by
  simp only [timg]
  rw [vsubst_comp]
  apply vsubst_congr
  intro i
  simp only [cl]
  by_cases h1 : i ≤ m
  · rw [if_pos h1, if_pos (Nat.le_succ_of_le h1), vsubst_closed _ (hc i)]
  · rw [if_neg h1]
    by_cases h2 : i = m + 1
    · subst h2
      rw [if_pos (Nat.le_refl _)]
      show (if m + 1 = m + 1 then cell (m + 1) else .var (m + 1)) = cell (m + 1)
      exact if_pos rfl
    · rw [if_neg (by omega)]
      show (if i = m + 1 then cell (m + 1) else .var i) = .var i
      exact if_neg h2

/-- **SHIFT on the machine.** One machine run, ending with at most `m` known positions, carries
    both head runs: the word-length-`m` image (`W = x_{m+1}` a variable) and the
    word-length-`(m+1)` image (`W` closed by `cell (m+1)`).  After `n` S-steps they are
    `timg m N σ` and its `[W := cell (m+1)]`-image. -/
theorem shift_machine (hc : Cells cell) {m N n q : Nat} {σ₀ σ : BState} (p : Path cell n q σ₀ σ)
    (hk : σ.k ≤ m) (hN : σ.L ≤ N) :
    viter n (timg cell m N σ₀) = some (timg cell m N σ) ∧
      viter n (timg cell (m + 1) N σ₀) =
        some (vsubst (single (m + 1) (cell (m + 1))) (timg cell m N σ)) := by
  refine ⟨shift_tail hc p hk hN, ?_⟩
  rw [timg_succ hc]
  exact shift_tail hc p (Nat.le_succ_of_le hk) hN

/-! ## 6. X4 on the machine: runs with opaque labels -/

/-- Substitute in the head and the stack of a state. -/
def bsub (θ : Nat → VTerm) (σ : BState) : BState :=
  ⟨vsubst θ σ.h, σ.s.map (vsubst θ), σ.L, σ.k⟩

/-- The guard for a move `τ → υ`: `θ` fixes the head variable of `τ` (if any), and, if the
    move is a pull, the pulled position `τ.L + 1`. -/
def Guard (θ : Nat → VTerm) (τ υ : BState) : Prop :=
  (∀ i, τ.h = .var i → θ i = .var i) ∧ (Pull τ υ → θ (τ.L + 1) = .var (τ.L + 1))

theorem aux_subst {θ : Nat → VTerm} {τ υ : BState} (x : Aux cell τ υ) (hg : Guard θ τ υ) :
    Aux (fun i => vsubst θ (cell i)) (bsub θ τ) (bsub θ υ) := by
  cases x with
  | unfold f a s L k => exact Aux.unfold _ _ _ _ _
  | known i s L k hi =>
    have e : bsub θ ⟨.var i, s, L, k⟩ = ⟨.var i, s.map (vsubst θ), L, k⟩ := by
      simp only [bsub, vsubst, hg.1 i rfl]
    rw [e]
    exact Aux.known i _ L k hi

theorem pull_subst {θ : Nat → VTerm} {τ υ : BState} (x : Pull τ υ) (hg : Guard θ τ υ) :
    Pull (bsub θ τ) (bsub θ υ) := by
  have h := hg.2 x
  cases x with
  | pull s L k hlen =>
    have e : bsub θ ⟨.S, s ++ [.var (L + 1)], L + 1, k⟩ =
        ⟨.S, s.map (vsubst θ) ++ [.var (L + 1)], L + 1, k⟩ := by
      simp only [bsub, vsubst, List.map_append, List.map_cons, List.map_nil]
      rw [h]
    rw [e]
    exact Pull.pull _ L k (by rw [List.length_map]; exact hlen)

theorem step_subst {θ : Nat → VTerm} {τ υ : BState} (x : SStep τ υ) :
    SStep (bsub θ τ) (bsub θ υ) := by
  cases x with
  | step a b c r L k => exact SStep.step _ _ _ _ _ _

theorem read_subst {θ : Nat → VTerm} {τ υ : BState} (x : Read τ υ) (hg : Guard θ τ υ) :
    Read (bsub θ τ) (bsub θ υ) := by
  cases x with
  | read j s L k hj =>
    have e : ∀ k', bsub θ ⟨.var j, s, L, k'⟩ = ⟨.var j, s.map (vsubst θ), L, k'⟩ := by
      intro k'
      simp only [bsub, vsubst, hg.1 j rfl]
    rw [e, e]
    exact Read.read j _ L k hj

/-- **X4, machine form.** Let a run of the machine go from `σ` to `τ` on any cells (open cells,
    e.g. cells containing labels, allowed), and let every move of the run be guarded: it starts
    at a state whose head variable `θ` fixes and, if it is a pull, `θ` fixes the pulled
    position.  Then the images under `θ` of the states form a run of the machine on the cells
    `θ ∘ cell`, with the same numbers of S-steps and read moves. -/
theorem path_subst {θ : Nat → VTerm} {n q : Nat} {σ τ : BState} (p : Path cell n q σ τ)
    (hg : ∀ {n₁ q₁ n₂ q₂ : Nat} {τ₁ τ₂ : BState}, Path cell n₁ q₁ σ τ₁ → Move cell τ₁ τ₂ →
      Path cell n₂ q₂ τ₂ τ → Guard θ τ₁ τ₂) :
    Path (fun i => vsubst θ (cell i)) n q (bsub θ σ) (bsub θ τ) := by
  revert hg
  induction p with
  | refl => intro _; exact .refl _
  | aux p x ih =>
    intro hg
    exact .aux (ih fun p1 m p2 => hg p1 m (.aux p2 x))
      (aux_subst x (hg p (.inl x) (.refl _)))
  | pull p x ih =>
    intro hg
    exact .pull (ih fun p1 m p2 => hg p1 m (.pull p2 x))
      (pull_subst x (hg p (.inr (.inl x)) (.refl _)))
  | step p x ih =>
    intro hg
    exact .step (ih fun p1 m p2 => hg p1 m (.step p2 x)) (step_subst x)
  | read p x ih =>
    intro hg
    exact .read (ih fun p1 m p2 => hg p1 m (.read p2 x))
      (read_subst x (hg p (.inr (.inr (.inr x))) (.refl _)))

/-- **X4, machine form, closed cells.** With closed cells the image run is a run on the same
    cells. -/
theorem path_subst_closed (hc : Cells cell) {θ : Nat → VTerm} {n q : Nat} {σ τ : BState}
    (p : Path cell n q σ τ)
    (hg : ∀ {n₁ q₁ n₂ q₂ : Nat} {τ₁ τ₂ : BState}, Path cell n₁ q₁ σ τ₁ → Move cell τ₁ τ₂ →
      Path cell n₂ q₂ τ₂ τ → Guard θ τ₁ τ₂) :
    Path cell n q (bsub θ σ) (bsub θ τ) := by
  have e : (fun i => vsubst θ (cell i)) = cell := funext fun i => vsubst_closed _ (hc i)
  have := path_subst p hg
  rw [e] at this
  exact this

/-- One opaque label, held in `x₀`, with value `F`.  Position `0` is never pulled or read
    (pulls and reads are of positions `≥ 1`). -/
def label (F : VTerm) (i : Nat) : VTerm := if i = 0 then F else .var i

/-- **The symbolic run with one opaque label (E-COLUMN's `Σ`), up to its first seat, for one fixed `N`.** Let a run
    of the machine on closed cells go from a symbolic state `σ` (which may contain the label
    `x₀`) to `τ`, and let no move of it start at a state headed by the label (a *seat*).  Then
    replacing the label by any value `F` gives a run of the machine on the same cells, with the
    same numbers of S-steps and read moves (end states; apply to each prefix for intermediate
    states).  This is for one fixed `N`: `bsub` keeps `L` and `k`, so the `N`-independence of
    `Σ` is not covered. -/
theorem path_label (hc : Cells cell) (F : VTerm) {n q : Nat} {σ τ : BState}
    (p : Path cell n q σ τ)
    (hs : ∀ {n₁ q₁ n₂ q₂ : Nat} {τ₁ τ₂ : BState}, Path cell n₁ q₁ σ τ₁ → Move cell τ₁ τ₂ →
      Path cell n₂ q₂ τ₂ τ → τ₁.h ≠ .var 0) :
    Path cell n q (bsub (label F) σ) (bsub (label F) τ) := by
  refine path_subst_closed hc p fun p1 m p2 => ⟨fun i hi => ?_, fun _ => ?_⟩
  · have hi0 : i ≠ 0 := fun e => hs p1 m p2 (e ▸ hi)
    exact if_neg hi0
  · exact if_neg (Nat.succ_ne_zero _)

/-! ## 7. A check: ROUTE-SEARCH's smallest separating reader `S (S S S)` with `u = S`

`ρ₀` is the run of `S (S S S) W V₁ V₂` (`W = x₁`, `V₁ = x₂`), `ρ′` that of `S (S S S) S V₁ V₂`.
At step 3 both have head `V₁ = x₂`, and `ρ′`'s term is the `[W := S]`-image of `ρ₀`'s. -/

example : viter 3 (vspine (vspine (.S ∙ (.S ∙ .S ∙ .S)) (fun _ => .S) 1 0) .var 1 3) =
    some (.var 2 ∙ (.var 1 ∙ .var 2) ∙ (.S ∙ .var 2 ∙ (.var 1 ∙ .var 2)) ∙ .var 3) := rfl

example : viter 3 (vspine (vspine (.S ∙ (.S ∙ .S ∙ .S)) (fun _ => .S) 1 1) .var 2 2) =
    some (.var 2 ∙ (.S ∙ .var 2) ∙ (.S ∙ .var 2 ∙ (.S ∙ .var 2)) ∙ .var 3) := rfl

end BareSubst
