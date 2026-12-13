import Ski.SealClosed
open Term HnfS
open SteeredLoop (on)

/-!
# SealLayouts: the rest is not sealed with the live entry in the other pure layouts

Head reduction only (`ParityStack.Hd`).  Two inert marks: `K` stands for a rest, `I` for a live entry.

THE QUESTION (as in `SealClosed`, for other layouts).  Let the unit `F` and the other entries be free of `K` and `I`.
Can the head run form the node `K ⬝ I` (the rest sealed with the live entry) when the layout is not `F K σ I`: several
entries between the rest and the live entry, entries behind the live entry, entries between the unit and the rest?

WHAT IS PROVED.  For `F` free of `K` and `I` (equivalently pure: `SealClosed.pure_iff`), no term of the head run, the
final term included, contains the node `K ⬝ I`, in these layouts:
- `layout_between`: `F K σ₁ … σ_k I` with `k ≥ 1` entries between, free of `K` and `I`, and `F ≠ S` or `k ≥ 2` (the
  atom `S` needs two entries between);
- `layout_behind`: the same followed by entries `τ₁ … τ_m` behind the live entry, free of `I` (they may contain `K`);
  `copies_behind` is the case `k = 1`, `F ≠ S`; the general form is `clear_behind` (any `I`-free `m` that is not
  dangerous before the live entry, each `τ` `Clear` and not the atom `I`);
- `layout_prefix`: `F ρ₁ … ρ_j K σ₁ … σ_k I τ₁ … τ_m` with `j ≥ 1` entries between `F` and the rest, free of `K` and
  `I`; here `F ≠ S` is not needed;
- `layout_pure`: `layout_behind` over pure S-terms;
- `layout_ext`, for `F ≠ S`: `F K e A B` where `e` and the entries of `A` are free of `K` (they may contain `I`; an
  entry of `A` may be the atom `I`, a second live entry; `e` is not the atom `I`), and the entries of `B` are free of
  `I` (they may contain `K`).

THE ARGUMENT.  `SealClosed`'s invariant `Q` holds at the start `a K (b K) σ₁ … σ_k` for every `k ≥ 1`
(`q_start_gen`): of the entries after `b K` only the last, `σ_k`, matters, and it is free of `K`.  Hence the start is
not dangerous (`no_danger_open_gen`, `not_danger_one_gen`, `not_danger_atom2`; lifted along `F`'s run in
`no_danger_layout`), and `Seal.clear_of_not_danger` gives `layout_between`.  `Seal.clear_step` takes the live entry
at any place of the spine, so `Clear` at the start (`clear_start`) is kept along the run (`Seal.clear_hd`), which
gives the entries behind.  For `layout_ext`, `Clear` is built entry by entry (`clear_seg`): a new spine node `H ⬝ I`
has `H = F K e A'` with every entry free of `K`, not dangerous by `no_danger_layout`, and nodes inside an entry free of
`K` are harmless, since a dangerous term contains `K` (`danger_hasK`).

NECESSITY OF THE HYPOTHESES.  `Between useNe useF` is the statement of `layout_between` with the hypotheses
`σs ≠ []` and `F ≠ S ∨ 2 ≤ k` switchable.  `between_holds : Between true true`; `ctrl_a : ¬ Between false true`
(`k0_fails`: `S S K I ⇒¹ S I (K I)`); `ctrl_b : ¬ Between true false` (`S K S I ⇒¹ K I (S I)`; `atom_k1_fails`, also
with an entry behind).  `atom_k2_run`: at the atom with `k = 2` the run stops after one step.  `ctrl_c_trivial`: an
entry `K ⬝ I` behind already holds the node at the start.  `ext_first_needed`: `S S S K I ⇒² K I (S K I)`, so the
hypothesis `e ≠ I` of `layout_ext` is needed.

OPEN (questions).  An entry between the rest and the live entry that contains `K`; an entry containing `I` standing
behind an entry containing `K`; units containing the token (such a unit can call the token on the bare rest in one
step: `FirstCall.unit_holds_token`); rounds that use the structure of their inputs; the analogue of `layout_ext` for
the atom `S`; whether `¬ Danger` is necessary for a no (`Seal`'s question).

MODEL.  Head reduction through `S`-headed terms only; `K` and `I` are inert, and the run stops at a `K`- or `I`-headed
term.  "No term of the head run" means this run.  No claim about universality.

AFTER REVIEW (statement fidelity; mechanical check; hand re-derivation).  Every result elaborates with no `sorry`, no
`native_decide`, no axiom declaration and no `set_option`; `#print axioms` on every declaration gives `propext` and
`Quot.sound` only (several use fewer).  `layout_between` is the copies question with k ≥ 1 entries between:
hypotheses `F` and `σ₁ … σ_k` free of `K` and of `I`, `σs ≠ []`, and `F ≠ S ∨ 2 ≤ k` (syntactic); conclusion: no
term of any head run from `F K σ₁ … σ_k I`, the final term included, contains the node `K ⬝ I`.  `layout_behind`
adds `τ₁ … τ_m` behind the live entry, free of `I` and possibly containing `K`; a `K` inside a `τ` is covered, since
every node `f ⬝ I` is tracked and `K` is dangerous.  Both hypotheses are necessary: without `σs ≠ []`,
`S S K I ⇒¹ S I (K I)`; without `F ≠ S ∨ 2 ≤ k`, `S K S I ⇒¹ K I (S I)` (both refutations of the exact statement are
kernel-checked).  The invariant `Q` is reused unchanged; the new start `a K (b K) σ₁ … σ_k` was re-derived by hand
(counts 2 and 1, last entry `σ_k` free of `K`).  `Seal.clear_step` was re-read: its spine case takes the live entry
at any place `r = pre ++ I :: post`, so it never assumes the live entry last.  The review added `layout_ext`: for
`F ≠ S`, entries after the rest that are free of `K` may contain `I` and, past the first place, may be `I` (a second
live entry), followed by entries free of `I`; the first entry may not be the atom `I` (`S S S K I ⇒² K I (S K I)`).
Scope: head reduction with `K` and `I` inert.  Not covered: an entry between that contains `K`; an entry containing
`I` behind one containing `K`; units holding the token; rounds that use the structure of their inputs; whether
`¬ Danger` is necessary.  No claim about universality.  The results `layout_ext`, `clear_seg`, `clear_of_noK`,
`danger_hasK` and `ext_first_needed` were contributed by the review itself: they are kernel-checked and gated, but have
had no second reading.
-/

namespace SealLayouts
open ParityReader (hdS hdK)
open ParityStack (Hd)
open WriteCompare (Occ)
open FreeRound (hasK)
open Seal (Danger Clear)
open SealClosed

/-! ## 0. Small facts -/

theorem mem_of_last : ∀ {l : List Term} {z : Term}, l.getLast? = some z → z ∈ l
  | [], _, h => by cases h
  | [x], z, h => by simp at h; subst h; simp
  | x :: y :: l, z, h => by
    have : (y :: l).getLast? = some z := by simpa using h
    exact List.mem_cons_of_mem _ (mem_of_last this)

/-- `K` is no argument in a `K`-free term -/
theorem noA_of_noK {t : Term} (h : hasK t = false) : ¬ Adjacency.AOcc K t := by
  rintro ⟨f, hf⟩
  have := CopyRegress.hasK_occ hf ((FreeRound.hasK_app f K).2 (.inr rfl))
  rw [h] at this; cases this

theorem noA_app {H y : Term} (hH : ¬ Adjacency.AOcc K H) (hy : hasK y = false) : ¬ Adjacency.AOcc K (H ⬝ y) := by
  rintro ⟨f, hf⟩
  rcases Routes.occ_inv hf with e | h1 | h1
  · injection e with _ e2; subst e2; cases hy
  · exact hH ⟨f, h1⟩
  · exact noA_of_noK hy ⟨f, h1⟩

theorem noA_on {H : Term} : ∀ (l : List Term), ¬ Adjacency.AOcc K H → (∀ y ∈ l, hasK y = false) →
    ¬ Adjacency.AOcc K (on H l)
  | [], h, _ => h
  | y :: l, h, hl => noA_on (H := H ⬝ y) l (noA_app h (hl y (by simp))) (fun z hz => hl z (by simp [hz]))

theorem noA_Kapp {y : Term} (hy : hasK y = false) : ¬ Adjacency.AOcc K (K ⬝ y) := by
  rintro ⟨f, hf⟩
  rcases Routes.occ_inv hf with e | h1 | h1
  · injection e with _ e2; subst e2; cases hy
  · cases h1
  · exact noA_of_noK hy ⟨f, h1⟩

theorem cK_list_zero {σs : List Term} (h : ∀ x ∈ σs, hasK x = false) : cK σs = 0 := cK_zero h
theorem cH_list_zero {σs : List Term} (h : ∀ x ∈ σs, hasK x = false) : cH σs = 0 := cH_zero h

/-! ## 1. The two-argument case: the invariant `Q` holds at the start for any `k ≥ 1` -/

/-- **Start.**  `a K (b K) σ₁ … σ_k` (k ≥ 1, all free of `K`) satisfies `Q`: the same frozen configuration `Norm`
(two `K`-entries, one `K`-headed, the other with a `K`-headed argument, the last entry `σ_k` `K`-free). -/
theorem q_start_gen {a b : Term} {σs : List Term} (ha : hasK a = false) (hb : hasK b = false)
    (hσ : ∀ x ∈ σs, hasK x = false) (hne : σs ≠ []) : Q (on a (K :: b ⬝ K :: σs)) := by
  cases hsa : hdS a with
  | false => exact .inl ⟨by rw [hdS_on, hsa], on_ne_K a K _⟩
  | true =>
  refine .inr ⟨by rw [hdS_on, hsa], ?_⟩
  rw [GrowthWall.args_on]
  have argsK := args_noK ha
  have hbK : hasK (b ⬝ K) = true := (FreeRound.hasK_app b K).2 (.inr rfl)
  have hbH : hdK (b ⬝ K) = false := (hdK_false_of_noK hb : hdK b = false)
  have eL : ∀ z, (GrowthWall.args a ++ K :: b ⬝ K :: σs).getLast? = some z → z ∈ σs := by
    intro z hz
    have e : GrowthWall.args a ++ K :: b ⬝ K :: σs = (GrowthWall.args a ++ [K, b ⬝ K]) ++ σs := by simp
    rw [e, last_append hne] at hz
    exact mem_of_last hz
  refine ⟨?_, ?_, .inr ⟨?_, ?_, ?_, ?_⟩⟩
  · intro z hz e; subst e; have := hσ K (eL K hz); cases this
  · intro x y e
    obtain ⟨s, ss, es⟩ := List.exists_cons_of_ne_nil hne
    subst es
    have := congrArg List.length e
    simp only [List.length_append, List.length_cons, List.length_nil] at this; omega
  · rw [cK_append, cK_zero argsK]
    show 0 + (bn true + (bn (hasK (b ⬝ K)) + cK σs)) = 2
    rw [hbK, cK_list_zero hσ]; rfl
  · rw [cH_append, cH_zero argsK]
    show 0 + (bn true + (bn (hdK (b ⬝ K)) + cH σs)) = 1
    rw [hbH, cH_list_zero hσ]; rfl
  · intro x hx hxk hxh
    rcases List.mem_append.1 hx with hx | hx
    · rw [argsK x hx] at hxk; cases hxk
    rcases List.mem_cons.1 hx with e | hx
    · subst e; cases hxh
    rcases List.mem_cons.1 hx with e | hx
    · subst e; exact ⟨K, by rw [GrowthWall.args_app]; simp, rfl⟩
    · rw [hσ x hx] at hxk; cases hxk
  · intro z hz; exact hσ z (eL z hz)

/-- **No danger at `S a b K σ₁ … σ_k`** (k ≥ 1; `a`, `b`, the `σ`s free of `K`). -/
theorem no_danger_open_gen {a b : Term} {σs : List Term} (ha : hasK a = false) (hb : hasK b = false)
    (hσ : ∀ x ∈ σs, hasK x = false) (hne : σs ≠ []) : ¬ Danger (on S (a :: b :: K :: σs)) := by
  intro hD
  obtain ⟨n, v, hv, hend⟩ := (Seal.danger_iff _).1 hD
  cases hv with
  | refl =>
    rcases hend with e | ⟨x, y, e, -⟩
    · exact on_ne_K S a _ e
    · have := congrArg GrowthWall.args e
      rw [Adjacency.args_onS] at this
      have := congrArg List.length this; simp [GrowthWall.args] at this
  | step h1 _ hrest =>
    rw [Adjacency.step_of a b K σs] at h1; injection h1 with h1; subst h1
    exact q_end (q_hd hrest (q_start_gen ha hb hσ hne)) hend

/-! ## 2. The one-argument case and the atom -/

/-- **One argument, any `k ≥ 1`.**  `S x K σ₁ … σ_k ⇒¹ x σ₁ (K σ₁) σ₂ … σ_k`: `K` is no argument any more. -/
theorem not_danger_one_gen {x σ : Term} {rest : List Term} (hx : hasK x = false) (hσ : hasK σ = false)
    (hr : ∀ y ∈ rest, hasK y = false) : ¬ Danger (on S (x :: K :: σ :: rest)) := by
  refine Seal.safe_of_reach (Adjacency.hd1 x K σ rest) (on_ne_K x σ _) (.inl ?_)
  show ¬ Adjacency.AOcc K (on (x ⬝ σ ⬝ (K ⬝ σ)) rest)
  refine noA_on rest ?_ hr
  rintro ⟨f, hf⟩
  rcases Routes.occ_inv hf with e | h1 | h1
  · injection e with _ e2; injection e2
  · exact noA_app (noA_of_noK hx) hσ ⟨f, h1⟩
  · exact noA_Kapp hσ ⟨f, h1⟩

/-- **The atom, `k ≥ 2`.**  `S K σ₁ σ₂ … ⇒¹ K σ₂ (σ₁ σ₂) …`: `K`-headed, not `K`: not dangerous. -/
theorem not_danger_atom2 (σ₁ σ₂ : Term) (rest : List Term) : ¬ Danger (on S (K :: σ₁ :: σ₂ :: rest)) :=
  Seal.safe_of_reach (Adjacency.hd1 K σ₁ σ₂ rest) (on_ne_K K σ₂ _) (.inr (by rw [hdS_on]; rfl))

/-! ## 3. Every unit -/

/-- **No danger, `k ≥ 1` entries between.**  `F` free of `K` and `I`, the `σ`s free of `K`, `k ≥ 1`, and `F ≠ S` or
`k ≥ 2`: `F K σ₁ … σ_k` is not dangerous. -/
theorem no_danger_layout {F : Term} {σs : List Term} (hFK : hasK F = false) (hFI : ¬ Routes.tI F)
    (hσ : ∀ x ∈ σs, hasK x = false) (hne : σs ≠ []) (hF : F ≠ S ∨ 2 ≤ σs.length) :
    ¬ Danger (on F (K :: σs)) := by
  intro tF
  obtain ⟨m, u, hu, hend⟩ := (Seal.danger_iff _).1 tF
  rcases lift_or_short m F u (K :: σs) hu with ⟨k, w, hw, hx⟩ | ⟨w, hw, e⟩
  · obtain ⟨wK, wI⟩ := pure_hd hw hFK hFI
    have ws := pure_hdS wK wI
    have hx' : (GrowthWall.args w).length ≤ 2 := by
      rcases hx with hx | hx
      · rw [ws] at hx; cases hx
      · exact hx
    have ew : w = on S (GrowthWall.args w) := by rw [← GrowthWall.hdS_hd ws, GrowthWall.on_hd_args]
    have argsK := args_noK wK
    have tw : Danger (on w (K :: σs)) := Seal.danger_hd (hw.apps (K :: σs)) tF
    rcases e : GrowthWall.args w with _ | ⟨x, _ | ⟨y, _ | ⟨z, rest⟩⟩⟩
    · rw [e] at ew
      rcases hF with hF | hF
      · exact never_S hw hF ew
      · rw [ew] at tw
        rcases σs with _ | ⟨σ₁, _ | ⟨σ₂, rest⟩⟩
        · exact hne rfl
        · simp at hF
        · exact not_danger_atom2 σ₁ σ₂ rest tw
    · rw [e] at ew argsK; rw [ew] at tw
      rcases σs with _ | ⟨σ₁, rest⟩
      · exact hne rfl
      · exact not_danger_one_gen (argsK x (by simp)) (hσ σ₁ (by simp)) (fun y hy => hσ y (by simp [hy])) tw
    · rw [e] at ew argsK; rw [ew] at tw
      exact no_danger_open_gen (argsK x (by simp)) (argsK y (by simp)) hσ hne tw
    · rw [e] at hx'; simp at hx'
  · subst e
    rcases hend with e | ⟨x, y, e, -⟩
    · exact on_ne_K w K _ e
    · have hl := congrArg GrowthWall.args e
      rw [GrowthWall.args_on] at hl
      have hlen := congrArg List.length hl
      simp only [List.length_append, List.length_cons] at hlen
      have h2 : (GrowthWall.args (S ⬝ x ⬝ y)).length = 2 := rfl
      rw [h2] at hlen
      obtain ⟨s, ss, es⟩ := List.exists_cons_of_ne_nil hne
      subst es
      simp only [List.length_cons] at hlen
      have h0 : GrowthWall.args w = [] := by
        rcases e2 : GrowthWall.args w with _ | ⟨p, ps⟩
        · rfl
        · rw [e2] at hlen; simp only [List.length_cons] at hlen; omega
      have hh := congrArg GrowthWall.hd e
      rw [GrowthWall.hd_on] at hh
      have ew : w = S := by
        rw [← GrowthWall.on_hd_args w, h0, hh]; rfl
      rcases hF with hF | hF
      · exact never_S hw hF ew
      · rw [h0] at hlen; simp only [List.length_nil, List.length_cons] at hlen hF; omega

theorem tI_layout {F : Term} {σs : List Term} (hFI : ¬ Routes.tI F) (hσI : ∀ x ∈ σs, ¬ Routes.tI x) :
    ¬ Routes.tI (on F (K :: σs)) := by
  intro t
  rcases (tI_on_iff _ _).1 t with t | ⟨x, hx, t⟩
  · exact hFI t
  rcases List.mem_cons.1 hx with e | hx
  · subst e; exact absurd t (by decide : ¬ (Routes.hasI K = true))
  · exact hσI x hx t

/-- **`k ≥ 1` ENTRIES BETWEEN.**  `F` and `σ₁ … σ_k` free of `K` and `I`, `k ≥ 1`, and `F ≠ S` or `k ≥ 2`: no term
of the head run from `F K σ₁ … σ_k I` contains the node `K ⬝ I`. -/
theorem layout_between {F : Term} {σs : List Term} (hFK : hasK F = false) (hFI : ¬ Routes.tI F)
    (hσK : ∀ x ∈ σs, hasK x = false) (hσI : ∀ x ∈ σs, ¬ Routes.tI x) (hne : σs ≠ [])
    (hF : F ≠ S ∨ 2 ≤ σs.length) {n : Nat} {v : Term} (h : Hd n (on F (K :: σs) ⬝ I) v) :
    ¬ Occ (K ⬝ I) v :=
  Seal.clear_of_not_danger (tI_layout hFI hσI) (no_danger_layout hFK hFI hσK hne hF) h

/-! ## 4. Entries behind the live entry -/

/-- `Clear` extends over an argument that is `Clear` and is not the atom `I`. -/
theorem clear_app {H y : Term} (hH : Clear H) (hy : Clear y) (hyI : y ≠ I) : Clear (H ⬝ y) := by
  intro f ho
  rcases Routes.occ_inv ho with e | h1 | h1
  · injection e with _ e2; exact absurd e2.symm hyI
  · exact hH f h1
  · exact hy f h1

theorem clear_on {H : Term} : ∀ (l : List Term), Clear H → (∀ y ∈ l, Clear y ∧ y ≠ I) → Clear (on H l)
  | [], h, _ => h
  | y :: l, h, hl =>
    clear_on (H := H ⬝ y) l (clear_app h (hl y (by simp)).1 (hl y (by simp)).2) (fun z hz => hl z (by simp [hz]))

theorem clear_of_noI {y : Term} (hy : ¬ Routes.tI y) : Clear y ∧ y ≠ I :=
  ⟨fun f ho => absurd ho (Seal.no_I_node hy f), fun e => by subst e; exact hy rfl⟩

/-- the start `m I τ₁ … τ_m` is `Clear` when `m` is `I`-free and not dangerous and every `τ` is `Clear` and not `I` -/
theorem clear_start {m : Term} (hm : ¬ Routes.tI m) (hT : ¬ Danger m) (τs : List Term)
    (hτ : ∀ y ∈ τs, Clear y ∧ y ≠ I) : Clear (on (m ⬝ I) τs) := by
  refine clear_on τs ?_ hτ
  intro f ho
  rcases Routes.occ_inv ho with e | h1 | h1
  · injection e with e1 _; subst e1; exact hT
  · exact absurd h1 (Seal.no_I_node hm f)
  · cases h1

/-- **The reduction with entries behind.**  For `m` free of `I`, not dangerous, and `τ`s each `Clear` and not the atom
`I`: no term of the head run from `m I τ₁ … τ_j` contains `K ⬝ I`. -/
theorem clear_behind {m : Term} (hm : ¬ Routes.tI m) (hT : ¬ Danger m) {τs : List Term}
    (hτ : ∀ y ∈ τs, Clear y ∧ y ≠ I) {n : Nat} {v : Term} (h : Hd n (on (m ⬝ I) τs) v) : ¬ Occ (K ⬝ I) v :=
  fun hk => Seal.clear_hd h (clear_start hm hT τs hτ) K hk .base

/-- **Entries behind the live entry.**  `F`, `σ₁ … σ_k` free of `K` and `I`, `k ≥ 1`, `F ≠ S` or `k ≥ 2`, and `τ₁ … τ_j` free of `I`
(they MAY contain `K`): no term of the head run from `F K σ₁ … σ_k I τ₁ … τ_j` contains the node `K ⬝ I`. -/
theorem layout_behind {F : Term} {σs τs : List Term} (hFK : hasK F = false) (hFI : ¬ Routes.tI F)
    (hσK : ∀ x ∈ σs, hasK x = false) (hσI : ∀ x ∈ σs, ¬ Routes.tI x) (hne : σs ≠ [])
    (hF : F ≠ S ∨ 2 ≤ σs.length) (hτ : ∀ y ∈ τs, ¬ Routes.tI y) {n : Nat} {v : Term}
    (h : Hd n (on F (K :: σs ++ I :: τs)) v) : ¬ Occ (K ⬝ I) v := by
  have e : on F (K :: σs ++ I :: τs) = on (on F (K :: σs) ⬝ I) τs := by
    simp [SteeredLoop.on, List.foldl_append]
  rw [e] at h
  exact clear_behind (tI_layout hFI hσI) (no_danger_layout hFK hFI hσK hne hF)
    (fun y hy => clear_of_noI (hτ y hy)) h

/-- Entries behind at the original layout (`k = 1`, `F ≠ S`), the `τ`s free of `I`. -/
theorem copies_behind {F σ : Term} {τs : List Term} (hFK : hasK F = false) (hFI : ¬ Routes.tI F) (hF : F ≠ S)
    (hσK : hasK σ = false) (hσI : ¬ Routes.tI σ) (hτ : ∀ y ∈ τs, ¬ Routes.tI y) {n : Nat} {v : Term}
    (h : Hd n (on (F ⬝ K ⬝ σ ⬝ I) τs) v) : ¬ Occ (K ⬝ I) v :=
  clear_behind (Seal.no_I_three hFI hσI) (no_danger_unit hFK hFI hF hσK) (fun y hy => clear_of_noI (hτ y hy)) h


/-! ## 5. Corollaries: a pure prefix before the rest; the pure-S form -/

/-- **A prefix before the rest.**  `F ρ₁ … ρ_j K σ₁ … σ_k I τ₁ … τ_m` with `j ≥ 1`: `F ρ₁ … ρ_j` is a compound unit, so
only `k ≥ 1` is needed. -/
theorem layout_prefix {F : Term} {ρs σs τs : List Term} (hFK : hasK F = false) (hFI : ¬ Routes.tI F)
    (hρK : ∀ x ∈ ρs, hasK x = false) (hρI : ∀ x ∈ ρs, ¬ Routes.tI x) (hρ : ρs ≠ [])
    (hσK : ∀ x ∈ σs, hasK x = false) (hσI : ∀ x ∈ σs, ¬ Routes.tI x) (hne : σs ≠ [])
    (hτ : ∀ y ∈ τs, ¬ Routes.tI y) {n : Nat} {v : Term}
    (h : Hd n (on F (ρs ++ K :: σs ++ I :: τs)) v) : ¬ Occ (K ⬝ I) v := by
  have e : on F (ρs ++ K :: σs ++ I :: τs) = on (on F ρs) (K :: σs ++ I :: τs) := by
    simp [SteeredLoop.on, List.foldl_append]
  rw [e] at h
  have hK : hasK (on F ρs) = false := by
    cases c : hasK (on F ρs) with
    | false => rfl
    | true =>
      rcases (hasK_on_iff _ _).1 c with c | ⟨x, hx, c⟩
      · rw [hFK] at c; cases c
      · rw [hρK x hx] at c; cases c
  have hI : ¬ Routes.tI (on F ρs) := by
    intro t
    rcases (tI_on_iff _ _).1 t with t | ⟨x, hx, t⟩
    · exact hFI t
    · exact hρI x hx t
  have hS : on F ρs ≠ S := by
    obtain ⟨ρ, rest, eρ⟩ := List.exists_cons_of_ne_nil hρ
    subst eρ
    obtain ⟨p, q, e2⟩ := Routes.on_app_is_app rest F ρ
    show on (F ⬝ ρ) rest ≠ S
    rw [e2]; intro c; cases c
  exact layout_behind hK hI hσK hσI hne (.inl hS) hτ h

/-- **Over pure S-terms.**  `F`, `σ₁ … σ_k`, `τ₁ … τ_m` pure, `k ≥ 1`, `F ≠ S` or `k ≥ 2`. -/
theorem layout_pure {F : Term} {σs τs : List Term} (hF : HnfS.PureS F) (hσ : ∀ x ∈ σs, HnfS.PureS x)
    (hτ : ∀ y ∈ τs, HnfS.PureS y) (hne : σs ≠ []) (hFS : F ≠ S ∨ 2 ≤ σs.length) {n : Nat} {v : Term}
    (h : Hd n (on F (K :: σs ++ I :: τs)) v) : ¬ Occ (K ⬝ I) v :=
  have a := (pure_iff F).2 hF
  layout_behind a.1 a.2 (fun x hx => ((pure_iff x).2 (hσ x hx)).1) (fun x hx => ((pure_iff x).2 (hσ x hx)).2) hne
    hFS (fun y hy => ((pure_iff y).2 (hτ y hy)).2) h

/-! ## 6. Necessity of the hypotheses -/

/-- `k = 0` fails: `S S K I ⇒¹ S I (K I)`. -/
theorem k0_fails : Hd 1 (S ⬝ S ⬝ K ⬝ I) (S ⬝ I ⬝ (K ⬝ I)) := .of_runH rfl

/-- `F = S`, `k = 1` fails, also with anything behind: `S K σ I τ ⇒¹ K I (σ I) τ`. -/
theorem atom_k1_fails (σ τ : Term) : Hd 1 (S ⬝ K ⬝ σ ⬝ I ⬝ τ) (K ⬝ I ⬝ (σ ⬝ I) ⬝ τ) := .of_runH rfl

/-- `F = S`, `k = 2` is covered: `S K σ₁ σ₂ I ⇒¹ K σ₂ (σ₁ σ₂) I`, stuck. -/
theorem atom_k2_run (σ₁ σ₂ : Term) : Hd 1 (S ⬝ K ⬝ σ₁ ⬝ σ₂ ⬝ I) (K ⬝ σ₂ ⬝ (σ₁ ⬝ σ₂) ⬝ I) := .of_runH rfl

/-- an instance of `layout_between` at the atom with `k = 2`: pure `σ`s -/
example {σ₁ σ₂ : Term} (h1 : HnfS.PureS σ₁) (h2 : HnfS.PureS σ₂) {n : Nat} {v : Term}
    (h : Hd n (S ⬝ K ⬝ σ₁ ⬝ σ₂ ⬝ I) v) : ¬ Occ (K ⬝ I) v := by
  have p1 := (pure_iff σ₁).2 h1
  have p2 := (pure_iff σ₂).2 h2
  refine layout_between (F := S) (σs := [σ₁, σ₂]) rfl (fun t => absurd t (by decide : ¬ (Routes.hasI S = true))) ?_ ?_ (by simp) (.inr (by simp)) h
  · intro x hx; simp at hx; rcases hx with e | e
    · subst e; exact p1.1
    · subst e; exact p2.1
  · intro x hx; simp at hx; rcases hx with e | e
    · subst e; exact p1.2
    · subst e; exact p2.2

/-- the statement shape of `layout_between`, with a switch for each hypothesis -/
def Between (useNe useF : Bool) : Prop :=
  ∀ (F : Term) (σs : List Term), hasK F = false → ¬ Routes.tI F → (∀ x ∈ σs, hasK x = false) →
    (∀ x ∈ σs, ¬ Routes.tI x) → (useNe = true → σs ≠ []) → (useF = true → (F ≠ S ∨ 2 ≤ σs.length)) →
    ∀ (n : Nat) (v : Term), Hd n (on F (K :: σs) ⬝ I) v → ¬ Occ (K ⬝ I) v

/-- the theorem itself is `Between true true` -/
theorem between_holds : Between true true := fun _ _ a b c d e f _ _ h =>
  layout_between a b c d (e rfl) (f rfl) h

/-- control (a): without `hne` the statement is FALSE (k = 0, F = S S) -/
theorem ctrl_a : ¬ Between false true := by
  intro H
  exact H (S ⬝ S) [] rfl (fun t => absurd t (by decide : ¬ (Routes.hasI (S ⬝ S) = true))) (by simp) (by simp)
    (fun h => by cases h) (fun _ => .inl (by intro h; cases h)) 1 _ k0_fails (.right _ .refl)

/-- control (b): without `hF` the statement is FALSE (k = 1, F = S, σ = S) -/
theorem ctrl_b : ¬ Between true false := by
  intro H
  have hSI : ¬ Routes.tI S := fun t => absurd t (by decide : ¬ (Routes.hasI S = true))
  have run : Hd 1 (on S (K :: [S]) ⬝ I) (K ⬝ I ⬝ (S ⬝ I)) := Adjacency.hd1 K S I []
  exact H S [S] rfl hSI (by intro x hx; simp at hx; subst hx; rfl) (by intro x hx; simp at hx; subst hx; exact hSI)
    (fun _ => by simp) (fun h => by cases h) 1 _ run (.left _ .refl)

/-- control (c), trivial: dropping `hτ` outright fails at n = 0 with τ = K ⬝ I -/
theorem ctrl_c_trivial : Hd 0 (on S (K :: [S, S] ++ I :: [K ⬝ I])) (on S (K :: [S, S] ++ I :: [K ⬝ I])) ∧
    Occ (K ⬝ I) (on S (K :: [S, S] ++ I :: [K ⬝ I])) := ⟨.refl _, .right _ .refl⟩

/-! ## 7. Review additions: entries after the rest free of `K` may contain `I`, and may be `I` past the first place -/

theorem danger_hasK {f : Term} (h : Danger f) : hasK f = true := by
  rcases Seal.danger_aocc h with e | ⟨g, hg⟩
  · subst e; rfl
  · exact CopyRegress.hasK_occ hg ((FreeRound.hasK_app g K).2 (.inr rfl))

theorem clear_of_noK {y : Term} (hy : hasK y = false) : Clear y := by
  intro f ho tf
  have := CopyRegress.hasK_occ ho ((FreeRound.hasK_app f I).2 (.inl (danger_hasK tf)))
  rw [hy] at this; cases this

/-- growing a `K`-free segment after the rest: a new entry `I` is harmless since the prefix is not dangerous -/
theorem clear_seg {F : Term} (hFK : hasK F = false) (hFI : ¬ Routes.tI F) :
    ∀ (l pre : List Term), pre ≠ [] → (F ≠ S ∨ 2 ≤ pre.length) → (∀ y ∈ pre, hasK y = false) →
    (∀ y ∈ l, hasK y = false) → Clear (on F (K :: pre)) → Clear (on F (K :: pre ++ l))
  | [], pre, _, _, _, _, g => by simpa using g
  | y :: l, pre, hne, hF, hp, hl, g => by
    have g1 : Clear (on F (K :: pre) ⬝ y) := by
      intro f ho
      rcases Routes.occ_inv ho with e | h1 | h1
      · injection e with e1 _; subst e1
        exact no_danger_layout hFK hFI hp hne hF
      · exact g f h1
      · exact clear_of_noK (hl y (by simp)) f h1
    have e : on F (K :: pre ++ y :: l) = on F (K :: (pre ++ [y]) ++ l) := by simp
    rw [e]
    refine clear_seg hFK hFI l (pre ++ [y]) (by simp) ?_ ?_ (fun z hz => hl z (by simp [hz])) ?_
    · rcases hF with hF | hF
      · exact .inl hF
      · exact .inr (by simp; omega)
    · intro z hz; rcases List.mem_append.1 hz with hz | hz
      · exact hp z hz
      · simp at hz; subst hz; exact hl _ (by simp)
    · have e2 : on F (K :: (pre ++ [y])) = on F (K :: pre) ⬝ y := by simp [SteeredLoop.on, List.foldl_append]
      rw [e2]; exact g1

/-- **Extension (F ≠ S).**  `F` free of `K` and `I`, `F ≠ S`; after the rest: `e`, then `A`, all `K`-free (they MAY
contain `I`; entries of `A` may BE `I`; `e` is not the atom `I`), then `B`, all `I`-free (may contain `K`). -/
theorem layout_ext {F e : Term} {A B : List Term} (hFK : hasK F = false) (hFI : ¬ Routes.tI F) (hF : F ≠ S)
    (he : hasK e = false) (heI : e ≠ I) (hA : ∀ y ∈ A, hasK y = false) (hB : ∀ y ∈ B, ¬ Routes.tI y)
    {n : Nat} {v : Term} (h : Hd n (on F (K :: e :: A ++ B)) v) : ¬ Occ (K ⬝ I) v := by
  have g0 : Clear (on F [K]) := fun f ho => absurd ho (Seal.no_I_node
    (tI_layout (σs := []) hFI (by simp)) f)
  have g1 : Clear (on F (K :: [e])) := clear_app g0 (clear_of_noK he) heI
  have g2 : Clear (on F (K :: [e] ++ A)) :=
    clear_seg hFK hFI A [e] (by simp) (.inl hF) (by simpa using he) hA g1
  have g3 : Clear (on (on F (K :: [e] ++ A)) B) :=
    clear_on B g2 (fun y hy => clear_of_noI (hB y hy))
  have e3 : on F (K :: e :: A ++ B) = on (on F (K :: [e] ++ A)) B := by
    simp [SteeredLoop.on, List.foldl_append]
  rw [e3] at h
  exact fun hk => Seal.clear_hd h g3 K hk .base

/-- instance: a `K`-free τ containing `I`, and a SECOND live entry behind: `F K σ I (S I) I` with F, σ pure, F ≠ S -/
example {F σ : Term} (hF : HnfS.PureS F) (hFS : F ≠ S) (hσ : HnfS.PureS σ) {n : Nat} {v : Term}
    (h : Hd n (on F [K, σ, I, S ⬝ I, I]) v) : ¬ Occ (K ⬝ I) v := by
  have a := (SealClosed.pure_iff F).2 hF
  have b := (SealClosed.pure_iff σ).2 hσ
  refine layout_ext (A := [I, S ⬝ I, I]) (B := []) a.1 a.2 hFS b.1 (by intro e; subst e; exact b.2 rfl) ?_ (by simp) h
  intro y hy; simp at hy; rcases hy with e | e | e <;> subst e <;> rfl

/-- the first entry being the atom `I` can fail: `S S S K I ⇒² K I (S K I)` -/
theorem ext_first_needed : Hd 2 (S ⬝ S ⬝ S ⬝ K ⬝ I) (K ⬝ I ⬝ (S ⬝ K ⬝ I)) := .of_runH rfl

end SealLayouts
