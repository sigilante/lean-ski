import Ski.Divide
open Term HnfS

/-!
# Types for "the marker comes to the head" and "the head run stops" (UNIV-P4-FEEDBACK §95, Theorem A)

**Setting.**  Head reduction of terms over `S` and `K`, with `K` an inert marker, as in `Race`: `Hits t` says that `K` comes to
the head of `t` in a run through heads `S`; `Race.Stops t` that the run ends, at the marker or for lack of arguments.

**Types.**  The strict types are `o` ("the marker comes to the head"), `h` ("the run stops") and `σ ⇒ τ` with `σ` a finite list
of strict types; the empty list `nil` asks nothing of the argument.  A term of type `o` also has the types `h` and `nil ⇒ o`
(`up`).  For finite lists `F`, `A` of types, `ap F A` is the list of types that a term `f a` gets from types `F` of `f` and `A`
of `a`: the `τ` with `σ ⇒ τ` in `F` and all of `σ` in `A`, up to `up`.  `Der t τ` is derivability:
* `K` has the type `o`;
* `S` has the types `h`, `nil ⇒ h` and `nil ⇒ nil ⇒ h`, as `S`, `S x` and `S x y` have no head step; and `α ⇒ β ⇒ ρ ⇒ τ` if `τ`
  is in `ap (ap α ρ) (ap β ρ)`, the types of `x z (y z)` from types of `x`, `y`, `z`;
* applications get types by `ap`.

**Results.**
* `hits_iff`: `Hits t` iff `Der t o`, for every term.  `stops_iff`: `Stops t` iff `Der t h`, for terms over `S` and `K`.
  Soundness holds for all terms; completeness for stopping needs the condition, as the bare `I` stops and has no type
  (`need_SK`).
* **Finite sets of types give tables.**  `tab Θ t` gives each subterm only types in the finite list `Θ`, up to `up`; the side
  condition of the rule for `S` is not restricted to `Θ`.  It is computed from `tab Θ f` and `tab Θ a` at an application.
  `table`: for fixed `Θ` it is a finite table in the sense of `Race.no_table`.  `der_of_tab`: what it has is derivable; so, with
  `sound_stops` and `sound_hits`, a term with `h` (with `o`) in `tab Θ t` does stop (does bring the marker to the head).
  `tab_of_der`, `stops_union`: every term over `S` and `K` that stops is accepted in this way by some `Θ`.  The content is that
  the tables are computed from `Θ`, sound and uniform; every set of terms is a union of regular sets.
* **No single `Θ`.**  `no_single`: no `Θ` accepts all terms that stop.  `race_unbounded`: none accepts all `A k (B k)` of `Race`,
  which all stop.
* **One rule.**  Contexts `Ctx` may have the hole any number of times.  `periodic`: for a fixed `Θ`, a fixed context `C`, rule `R`
  and start `P`, the set of `n` such that `Θ` accepts `C[Rⁿ[P]]` is eventually periodic.  `stops_periodic`: if one `Θ` accepts all
  terms `C[Rⁿ[P]]` that stop, then the set of `n` that stop is eventually periodic.  `stops_bounded`: the same if `Θ` may depend
  on `n` and only its length is bounded.  So a rule whose stopping set is not eventually periodic needs unboundedly many types.

**What this is not.**
* Not a decision procedure: `Θ` depends on the term, and no bound on it is given.  Nothing is said about a single run.
* The converses of `stops_periodic` and `stops_bounded` fail: needing unboundedly many types is no sign of a stopping set that is not periodic.  For
  the rule `x ↦ L O x`, the start `S (β K)` and the context `[·] S ([·] S)`, a number that races its own copy, the marker comes to
  the head for every `n` (`self_hits`), and for no `N` is every `n` accepted by some `Θ` of at most `N` types (`no_bound`); in
  particular no single `Θ` accepts all `n` (`one_rule_unbounded`).
* It does not say that the stopping set of one rule is always eventually periodic.  Numbers with codes that depend on the
  position, as in `Divide`, are not of the form `Rⁿ[P]`.
* Nothing here says anything about universality.

In this form, with `S`, `S x`, `S x y` typed whatever `x` and `y` are, `h` characterises weak head normalisation; that such
characterisations by intersection types are known is recalled, not checked against the literature.  The order law of §95
(Theorem B) is `ColourOrd`.
-/

namespace HeadTypes
open ParityReader (hdS hdK FirstK)
open ParityStack (Hd)
open Race (SK Stops pigeon no_table_stops hd_of_firstK)

/-- Strict types (`o`, `h`, `arr`) and finite lists of them (`nil`, `cons`), in one inductive type.  It also has terms that are
neither, such as `arr o τ`, which acts like `nil ⇒ τ`; they do no harm, as soundness and completeness hold as stated. -/
inductive Ty
  | o
  | h
  | arr (σ τ : Ty)
  | nil
  | cons (s l : Ty)
  deriving DecidableEq

/-- The list of types that a type on the left of an arrow stands for. -/
def flat : Ty → List Ty
  | .cons s l => s :: flat l
  | _ => []

def ofL : List Ty → Ty
  | [] => .nil
  | s :: l => .cons s (ofL l)

theorem flat_ofL : ∀ l, flat (ofL l) = l
  | [] => rfl
  | _ :: l => congrArg _ (flat_ofL l)

/-- A term of type `o` also has the types `h` and `nil ⇒ o`. -/
def up (F : List Ty) : List Ty := F ++ if Ty.o ∈ F then [.h, .arr .nil .o] else []

/-- The types `τ` with `σ ⇒ τ` in `F` and all of `σ` in `A`. -/
def raw : List Ty → List Ty → List Ty
  | [], _ => []
  | .arr σ τ :: F, A => if ∀ s ∈ flat σ, s ∈ A then τ :: raw F A else raw F A
  | _ :: F, A => raw F A

/-- The types of `f a` from types of `f` and of `a`. -/
def ap (F A : List Ty) : List Ty := up (raw (up F) (up A))

theorem mem_up {F : List Ty} {τ : Ty} : τ ∈ up F ↔ τ ∈ F ∨ (Ty.o ∈ F ∧ (τ = .h ∨ τ = .arr .nil .o)) := by
  unfold up
  rw [List.mem_append]
  by_cases ho : Ty.o ∈ F
  · simp [ho]
  · simp [ho]

theorem mem_raw {A : List Ty} {τ : Ty} : ∀ {F : List Ty}, τ ∈ raw F A ↔ ∃ σ, Ty.arr σ τ ∈ F ∧ ∀ s ∈ flat σ, s ∈ A
  | [] => ⟨fun h => absurd h List.not_mem_nil, fun ⟨_, h, _⟩ => absurd h List.not_mem_nil⟩
  | t :: F => by
    have ih := mem_raw (A := A) (τ := τ) (F := F)
    cases t with
    | arr σ ρ =>
      show τ ∈ (if ∀ s ∈ flat σ, s ∈ A then ρ :: raw F A else raw F A) ↔ _
      split
      · next hs =>
        rw [List.mem_cons, ih]
        constructor
        · rintro (rfl | ⟨σ', h1, h2⟩)
          · exact ⟨σ, List.mem_cons_self .., hs⟩
          · exact ⟨σ', List.mem_cons_of_mem _ h1, h2⟩
        · rintro ⟨σ', h1, h2⟩
          rcases List.mem_cons.mp h1 with e | h1
          · cases e; exact .inl rfl
          · exact .inr ⟨σ', h1, h2⟩
      · next hs =>
        rw [ih]
        constructor
        · rintro ⟨σ', h1, h2⟩; exact ⟨σ', List.mem_cons_of_mem _ h1, h2⟩
        · rintro ⟨σ', h1, h2⟩
          rcases List.mem_cons.mp h1 with e | h1
          · cases e; exact absurd h2 hs
          · exact ⟨σ', h1, h2⟩
    | _ =>
      show τ ∈ raw F A ↔ _
      rw [ih]
      constructor
      · rintro ⟨σ', h1, h2⟩; exact ⟨σ', List.mem_cons_of_mem _ h1, h2⟩
      · rintro ⟨σ', h1, h2⟩
        rcases List.mem_cons.mp h1 with e | h1
        · cases e
        · exact ⟨σ', h1, h2⟩

theorem up_mono {F G : List Ty} (h : ∀ τ ∈ F, τ ∈ G) : ∀ τ ∈ up F, τ ∈ up G := fun _ hτ =>
  mem_up.2 ((mem_up.1 hτ).imp (h _) fun ⟨ho, e⟩ => ⟨h _ ho, e⟩)

theorem raw_mono {F G A B : List Ty} (h : ∀ τ ∈ F, τ ∈ G) (h' : ∀ τ ∈ A, τ ∈ B) : ∀ τ ∈ raw F A, τ ∈ raw G B := fun _ hτ =>
  let ⟨σ, h1, h2⟩ := mem_raw.1 hτ
  mem_raw.2 ⟨σ, h _ h1, fun s hs => h' s (h2 s hs)⟩

theorem ap_mono {F G A B : List Ty} (h : ∀ τ ∈ F, τ ∈ G) (h' : ∀ τ ∈ A, τ ∈ B) : ∀ τ ∈ ap F A, τ ∈ ap G B :=
  up_mono (raw_mono (up_mono h) (up_mono h'))

/-- The types of the atom `S`. -/
def isS : Ty → Bool
  | .h => true
  | .arr α τ => decide (Ty.arr α τ = .arr .nil .h) || decide (Ty.arr α τ = .arr .nil (.arr .nil .h)) ||
      match τ with
      | .arr β (.arr ρ τ) => decide (τ ∈ ap (ap (flat α) (flat ρ)) (ap (flat β) (flat ρ)))
      | _ => false
  | _ => false

/-- Derivability. -/
inductive Der : Term → Ty → Prop
  | K : Der K .o
  | S {τ : Ty} : isS τ = true → Der S τ
  | app {f a : Term} {σ τ : Ty} : Der f (.arr σ τ) → (∀ s ∈ flat σ, Der a s) → Der (f ⬝ a) τ
  | uph {f : Term} : Der f .o → Der f .h
  | upo {f : Term} : Der f .o → Der f (.arr .nil .o)

theorem Der.up {f : Term} {F : List Ty} (h : ∀ τ ∈ F, Der f τ) : ∀ τ ∈ up F, Der f τ := fun τ hτ => by
  rcases mem_up.1 hτ with h1 | ⟨ho, rfl | rfl⟩
  · exact h τ h1
  · exact .uph (h _ ho)
  · exact .upo (h _ ho)

theorem Der.ap {f a : Term} {F A : List Ty} (hf : ∀ τ ∈ F, Der f τ) (ha : ∀ τ ∈ A, Der a τ) : ∀ τ ∈ ap F A, Der (f ⬝ a) τ :=
  Der.up fun _ hτ =>
    let ⟨_, h1, h2⟩ := mem_raw.1 hτ
    .app (Der.up hf _ h1) fun s hs => Der.up ha s (h2 s hs)

/-! ## Soundness -/

/-- The marker comes to the head, in a run through heads `S`. -/
def Hits (t : Term) : Prop := ∃ N v, Hd N t v ∧ hdK v = true

theorem Hits.stops {t : Term} (h : Hits t) : Stops t := let ⟨N, v, h1, h2⟩ := h; ⟨N, v, h1, .inl h2⟩

theorem Hits.app {t : Term} (h : Hits t) (a : Term) : Hits (t ⬝ a) :=
  let ⟨N, v, h1, h2⟩ := h; ⟨N, v ⬝ a, h1.apps [a], h2⟩

/-- The meaning of a strict type (first) and of a list of types (second). -/
def sem : Ty → (Term → Prop) × (Term → Prop)
  | .o => (Hits, fun _ => True)
  | .h => (Stops, fun _ => True)
  | .arr σ τ => (fun t => ∀ a, (sem σ).2 a → (sem τ).1 (t ⬝ a), fun _ => True)
  | .nil => (fun _ => True, fun _ => True)
  | .cons s l => (fun _ => True, fun t => (sem s).1 t ∧ (sem l).2 t)

theorem sem_flat : ∀ {σ : Ty} {t : Term}, (sem σ).2 t ↔ ∀ s ∈ flat σ, (sem s).1 t
  | .o, _ => ⟨fun _ _ h => absurd h List.not_mem_nil, fun _ => trivial⟩
  | .h, _ => ⟨fun _ _ h => absurd h List.not_mem_nil, fun _ => trivial⟩
  | .arr _ _, _ => ⟨fun _ _ h => absurd h List.not_mem_nil, fun _ => trivial⟩
  | .nil, _ => ⟨fun _ _ h => absurd h List.not_mem_nil, fun _ => trivial⟩
  | .cons s l, t => by
    show ((sem s).1 t ∧ (sem l).2 t) ↔ ∀ s' ∈ s :: flat l, (sem s').1 t
    rw [sem_flat (σ := l)]
    constructor
    · rintro ⟨h1, h2⟩ s' hs'
      rcases List.mem_cons.mp hs' with rfl | hs'
      · exact h1
      · exact h2 s' hs'
    · exact fun h => ⟨h s (List.mem_cons_self ..), fun s' hs' => h s' (List.mem_cons_of_mem _ hs')⟩

/-- The meaning of a strict type is closed under head expansion. -/
theorem sem_exp : ∀ {τ : Ty} {n : Nat} {t u : Term}, Hd n t u → (sem τ).1 u → (sem τ).1 t
  | .o, _, _, _, h, ⟨_, v, h1, h2⟩ => ⟨_, v, h.trans h1, h2⟩
  | .h, _, _, _, h, ⟨_, v, h1, h2⟩ => ⟨_, v, h.trans h1, h2⟩
  | .arr _ τ, _, _, _, h, hu => fun a ha => sem_exp (τ := τ) (h.apps [a]) (hu a ha)
  | .nil, _, _, _, _, _ => trivial
  | .cons _ _, _, _, _, _, _ => trivial

theorem sem_up {f : Term} {F : List Ty} (h : ∀ τ ∈ F, (sem τ).1 f) : ∀ τ ∈ up F, (sem τ).1 f := fun τ hτ => by
  rcases mem_up.1 hτ with h1 | ⟨ho, rfl | rfl⟩
  · exact h τ h1
  · exact Hits.stops (h _ ho)
  · exact fun a _ => Hits.app (h _ ho) a

theorem sem_ap {f a : Term} {F A : List Ty} (hf : ∀ τ ∈ F, (sem τ).1 f) (ha : ∀ τ ∈ A, (sem τ).1 a) :
    ∀ τ ∈ ap F A, (sem τ).1 (f ⬝ a) :=
  sem_up fun _ hτ =>
    let ⟨_, h1, h2⟩ := mem_raw.1 hτ
    sem_up hf _ h1 a (sem_flat.2 fun s hs => sem_up ha s (h2 s hs))

theorem sem_S : ∀ {τ : Ty}, isS τ = true → (sem τ).1 S
  | .h, _ => ⟨0, _, .refl _, .inr rfl⟩
  | .o, h => nomatch h
  | .nil, h => nomatch h
  | .cons _ _, h => nomatch h
  | .arr α τ, h => by
    have h' : (Ty.arr α τ = .arr .nil .h ∨ Ty.arr α τ = .arr .nil (.arr .nil .h)) ∨
        ∃ β ρ τ', τ = .arr β (.arr ρ τ') ∧ τ' ∈ ap (ap (flat α) (flat ρ)) (ap (flat β) (flat ρ)) := by
      unfold isS at h
      rw [Bool.or_eq_true, Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff] at h
      rcases h with h | h
      · exact .inl h
      · split at h
        · next β ρ τ' => exact .inr ⟨β, ρ, τ', rfl, of_decide_eq_true h⟩
        · cases h
    rcases h' with (e | e) | ⟨β, ρ, τ', rfl, hm⟩
    · cases e; exact fun a _ => ⟨0, _, .refl _, .inr rfl⟩
    · cases e; exact fun a _ b _ => ⟨0, _, .refl _, .inr rfl⟩
    · intro x hx y hy z hz
      have s1 : Hd 1 (S ⬝ x ⬝ y ⬝ z) (x ⬝ z ⬝ (y ⬝ z)) := .of_runH rfl
      exact sem_exp s1 (sem_ap (sem_ap (sem_flat.1 hx) (sem_flat.1 hz)) (sem_ap (sem_flat.1 hy) (sem_flat.1 hz)) _ hm)

/-- **Soundness**, for all terms. -/
theorem sound {t : Term} {τ : Ty} (h : Der t τ) : (sem τ).1 t := by
  induction h with
  | K => exact ⟨0, _, .refl _, rfl⟩
  | S h => exact sem_S h
  | app _ _ ih1 ih2 => exact ih1 _ (sem_flat.2 ih2)
  | uph _ ih => exact Hits.stops ih
  | upo _ ih => exact fun a _ => Hits.app ih a

theorem sound_hits {t : Term} (h : Der t .o) : Hits t := sound h
theorem sound_stops {t : Term} (h : Der t .h) : Stops t := sound h

/-! ## Completeness -/

/-- A derivation for `f a` uses finitely many types of `f` and of `a`. -/
theorem split {f a : Term} {τ : Ty} (h : Der (f ⬝ a) τ) :
    ∃ F A, (∀ s ∈ F, Der f s) ∧ (∀ s ∈ A, Der a s) ∧ τ ∈ ap F A := by
  generalize e : f ⬝ a = t at h
  induction h with
  | K => cases e
  | S _ => cases e
  | @app f' a' σ τ h1 h2 _ _ =>
    cases e
    refine ⟨[.arr σ τ], flat σ, fun s hs => ?_, h2, ?_⟩
    · rw [List.mem_singleton.mp hs]; exact h1
    · exact mem_up.2 (.inl (mem_raw.2 ⟨σ, mem_up.2 (.inl (List.mem_singleton.2 rfl)), fun s hs => mem_up.2 (.inl hs)⟩))
  | uph _ ih =>
    obtain ⟨F, A, h1, h2, h3⟩ := ih e
    exact ⟨F, A, h1, h2, mem_up.2 (.inr ⟨(mem_up.1 h3).elim id fun h => h.1, .inl rfl⟩)⟩
  | upo _ ih =>
    obtain ⟨F, A, h1, h2, h3⟩ := ih e
    exact ⟨F, A, h1, h2, mem_up.2 (.inr ⟨(mem_up.1 h3).elim id fun h => h.1, .inr rfl⟩)⟩

/-- The same for finitely many types of `f a` at once. -/
theorem splits {f a : Term} : ∀ {T : List Ty}, (∀ τ ∈ T, Der (f ⬝ a) τ) →
    ∃ F A, (∀ s ∈ F, Der f s) ∧ (∀ s ∈ A, Der a s) ∧ ∀ τ ∈ T, τ ∈ ap F A
  | [], _ => ⟨[], [], fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩
  | τ :: T, h => by
    obtain ⟨F, A, h1, h2, h3⟩ := split (h τ (List.mem_cons_self ..))
    obtain ⟨F', A', h1', h2', h3'⟩ := splits fun τ' h' => h τ' (List.mem_cons_of_mem _ h')
    refine ⟨F ++ F', A ++ A', fun s hs => (List.mem_append.1 hs).elim (h1 s) (h1' s),
      fun s hs => (List.mem_append.1 hs).elim (h2 s) (h2' s), fun τ' h' => ?_⟩
    rcases List.mem_cons.mp h' with rfl | h'
    · exact ap_mono (fun _ => List.mem_append_left _) (fun _ => List.mem_append_left _) _ h3
    · exact ap_mono (fun _ => List.mem_append_right _) (fun _ => List.mem_append_right _) _ (h3' _ h')

/-- **Expansion at the redex.** -/
theorem expand {x y z : Term} {τ : Ty} (h : Der (x ⬝ z ⬝ (y ⬝ z)) τ) : Der (S ⬝ x ⬝ y ⬝ z) τ := by
  obtain ⟨F, G, h1, h2, h3⟩ := split h
  obtain ⟨A, C, hA, hC, hF⟩ := splits h1
  obtain ⟨B, C', hB, hC', hG⟩ := splits h2
  have hm : τ ∈ ap (ap A (C ++ C')) (ap B (C ++ C')) :=
    ap_mono (fun s hs => ap_mono (fun _ h => h) (fun _ => List.mem_append_left _) s (hF s hs))
      (fun s hs => ap_mono (fun _ h => h) (fun _ => List.mem_append_right _) s (hG s hs)) τ h3
  have hS : isS (.arr (ofL A) (.arr (ofL B) (.arr (ofL (C ++ C')) τ))) = true := by
    unfold isS
    simp only [flat_ofL, hm, decide_true, Bool.or_true]
  refine .app (.app (.app (.S hS) ?_) ?_) ?_
  · rw [flat_ofL]; exact hA
  · rw [flat_ofL]; exact hB
  · rw [flat_ofL]; exact fun s hs => (List.mem_append.1 hs).elim (hC s) (hC' s)

theorem exp_app {t u : Term} (h : ∀ τ, Der u τ → Der t τ) (a : Term) : ∀ τ, Der (u ⬝ a) τ → Der (t ⬝ a) τ := fun τ hτ =>
  let ⟨_, _, h1, h2, h3⟩ := split hτ
  Der.ap (fun s hs => h s (h1 s hs)) h2 τ h3

theorem exp_step : ∀ {t u : Term}, step? t = some u → hdS t = true → ∀ τ, Der u τ → Der t τ
  | .S, _, h, _ => nomatch h
  | .K, _, h, _ => nomatch h
  | .I, _, h, _ => nomatch h
  | .app f x, u, h, hd => by
    unfold step? at h
    cases hf : step? f with
    | some f' =>
      rw [hf] at h
      cases h
      exact exp_app (exp_step hf hd) x
    | none =>
      rw [hf] at h
      match f, hd, h with
      | .app (.app .S y) z, _, h => cases h; exact fun τ => expand
      | .S, _, h => cases h
      | .app .S _, _, h => cases h
      | .app (.app (.app _ _) _) _, _, h => cases h

theorem exp_hd {n : Nat} {t u : Term} (h : Hd n t u) : ∀ τ, Der u τ → Der t τ := by
  induction h with
  | refl => exact fun _ h => h
  | step h1 h2 _ ih => exact fun τ hτ => exp_step h1 h2 τ (ih τ hτ)

theorem der_hdK : ∀ {v : Term}, hdK v = true → Der v .o
  | .K, _ => .K
  | .S, h => nomatch h
  | .I, h => nomatch h
  | .app f _, h => .app (.upo (der_hdK (v := f) h)) fun _ hs => absurd hs List.not_mem_nil

/-- **Completeness for the marker.** -/
theorem complete_hits {t : Term} (h : Hits t) : Der t .o := let ⟨_, _, h1, h2⟩ := h; exp_hd h1 _ (der_hdK h2)

theorem der_none : ∀ {v : Term}, hdS v = true → step? v = none → Der v .h
  | .S, _, _ => .S rfl
  | .app .S _, _, _ => .app (.S (τ := .arr .nil .h) rfl) fun _ hs => absurd hs List.not_mem_nil
  | .app (.app .S _) _, _, _ => .app (.app (.S (τ := .arr .nil (.arr .nil .h)) rfl) fun _ hs => absurd hs List.not_mem_nil)
      fun _ hs => absurd hs List.not_mem_nil
  | .app (.app (.app f x) y) z, hd, h => by
    obtain ⟨w, hw⟩ := three (f := f) x y z hd
    rw [hw] at h
    cases h
  | .K, h, _ => nomatch h
  | .I, h, _ => nomatch h
  | .app .K _, h, _ => nomatch h
  | .app .I _, h, _ => nomatch h
  | .app (.app .K _) _, h, _ => nomatch h
  | .app (.app .I _) _, h, _ => nomatch h
where
  /-- `S` with three or more arguments has a step. -/
  three : ∀ {f : Term} (x y z : Term), hdS f = true → ∃ w, step? (f ⬝ x ⬝ y ⬝ z) = some w
    | .S, _, _, _, _ => ⟨_, rfl⟩
    | .app .S a, x, y, z, _ => ⟨_, S10.step?_foldl (h := S ⬝ a ⬝ x ⬝ y) rfl [z]⟩
    | .app (.app .S a) b, x, y, z, _ => ⟨_, S10.step?_foldl (h := S ⬝ a ⬝ b ⬝ x) rfl [y, z]⟩
    | .app (.app (.app f a) b) c, x, y, z, h => let ⟨_, hw⟩ := three (f := f) a b c h; ⟨_, S10.step?_foldl hw [x, y, z]⟩
    | .K, _, _, _, h => nomatch h
    | .I, _, _, _, h => nomatch h
    | .app .K _, _, _, _, h => nomatch h
    | .app .I _, _, _, _, h => nomatch h
    | .app (.app .K _) _, _, _, _, h => nomatch h
    | .app (.app .I _) _, _, _, _, h => nomatch h

theorem sk_hd {n : Nat} {t v : Term} (h : Hd n t v) (ht : SK t) : SK v := by
  induction h with
  | refl => exact ht
  | step h1 _ _ ih => exact ih (SK.step (step?_sound h1) ht)

/-- **Completeness for stopping**, for terms over `S` and `K`. -/
theorem complete_stops {t : Term} (ht : SK t) (h : Stops t) : Der t .h := by
  obtain ⟨N, v, h1, h2⟩ := h
  refine exp_hd h1 _ ?_
  cases hk : hdK v with
  | true => exact .uph (der_hdK hk)
  | false =>
    rcases h2 with h2 | h2
    · rw [hk] at h2; cases h2
    · exact der_none (SK.hdS (sk_hd h1 ht) hk) h2

theorem hits_iff (t : Term) : Hits t ↔ Der t .o := ⟨complete_hits, sound_hits⟩
theorem stops_iff {t : Term} (ht : SK t) : Stops t ↔ Der t .h := ⟨complete_stops ht, sound_stops⟩

/-- `Hits` is "`K` comes to the head" of `Race`, for terms over `S` and `K`. -/
theorem hits_firstK {t : Term} (ht : SK t) : Hits t ↔ ∃ N, FirstK t N :=
  ⟨fun ⟨N, _, h1, h2⟩ => ⟨N, UnitNum.firstK_of_hd h1 h2⟩, fun ⟨N, h⟩ => let ⟨v, hv⟩ := hd_of_firstK N ht h; ⟨N, v, hv⟩⟩

/-- The bare `I` has no type. -/
theorem no_der_I {t : Term} {τ : Ty} (h : Der t τ) : t ≠ I := by
  induction h with
  | K => exact nofun
  | S _ => exact nofun
  | app => exact nofun
  | uph _ ih => exact ih
  | upo _ ih => exact ih

/-- `stops_iff` needs its condition: `I` alone stops and does not have the type `h`. -/
theorem need_SK : Stops I ∧ ¬ Der I .h := ⟨⟨0, _, .refl _, .inr rfl⟩, fun h => no_der_I h rfl⟩

/-! ## A finite set of types is a finite table -/

/-- The types in `Θ` of a term, where each subterm is given only types in `Θ`, up to `up`. -/
def tab (Θ : List Ty) : Term → List Ty
  | .S => Θ.filter isS
  | .K => Θ.filter fun τ => decide (τ ∈ up [.o])
  | .I => []
  | .app f a => Θ.filter fun τ => decide (τ ∈ ap (tab Θ f) (tab Θ a))

theorem mem_tab_app {Θ : List Ty} {f a : Term} {τ : Ty} : τ ∈ tab Θ (f ⬝ a) ↔ τ ∈ Θ ∧ τ ∈ ap (tab Θ f) (tab Θ a) := by
  show τ ∈ Θ.filter _ ↔ _
  rw [List.mem_filter, decide_eq_true_iff]

theorem mem_tab_K {Θ : List Ty} {τ : Ty} : τ ∈ tab Θ K ↔ τ ∈ Θ ∧ τ ∈ up [.o] := by
  show τ ∈ Θ.filter _ ↔ _
  rw [List.mem_filter, decide_eq_true_iff]

theorem mem_tab_S {Θ : List Ty} {τ : Ty} : τ ∈ tab Θ S ↔ τ ∈ Θ ∧ isS τ = true := List.mem_filter

theorem der_of_tab {Θ : List Ty} : ∀ {t : Term} {τ : Ty}, τ ∈ tab Θ t → Der t τ
  | .S, _, h => .S (mem_tab_S.1 h).2
  | .K, _, h => Der.up (fun _ h => by rw [List.mem_singleton.mp h]; exact .K) _ (mem_tab_K.1 h).2
  | .I, _, h => absurd h List.not_mem_nil
  | .app _ _, _, h => Der.ap (fun _ => der_of_tab) (fun _ => der_of_tab) _ (mem_tab_app.1 h).2

theorem tab_mono {Θ Θ' : List Ty} (h : ∀ τ ∈ Θ, τ ∈ Θ') : ∀ {t : Term} {τ : Ty}, τ ∈ tab Θ t → τ ∈ tab Θ' t
  | .S, _, hτ => let ⟨h1, h2⟩ := mem_tab_S.1 hτ; mem_tab_S.2 ⟨h _ h1, h2⟩
  | .K, _, hτ => let ⟨h1, h2⟩ := mem_tab_K.1 hτ; mem_tab_K.2 ⟨h _ h1, h2⟩
  | .I, _, hτ => hτ
  | .app _ _, _, hτ =>
    let ⟨h1, h2⟩ := mem_tab_app.1 hτ
    mem_tab_app.2 ⟨h _ h1, ap_mono (fun _ => tab_mono h) (fun _ => tab_mono h) _ h2⟩

theorem tab_up {Θ : List Ty} {t : Term} {τ : Ty} (h : Ty.o ∈ tab Θ t) (hτ : τ ∈ up [.o]) (hΘ : τ ∈ Θ) : τ ∈ tab Θ t := by
  have key : ∀ {X : List Ty}, Ty.o ∈ up X → τ ∈ up X := fun {X} ho => by
    have ho' : Ty.o ∈ X := (mem_up.1 ho).elim id fun h => h.1
    rcases mem_up.1 hτ with h1 | ⟨_, h1⟩
    · rw [List.mem_singleton.mp h1]; exact ho
    · exact mem_up.2 (.inr ⟨ho', h1⟩)
  cases t with
  | S => exact absurd (mem_tab_S.1 h).2 (by decide)
  | K => exact mem_tab_K.2 ⟨hΘ, hτ⟩
  | I => exact absurd h List.not_mem_nil
  | app f a => exact mem_tab_app.2 ⟨hΘ, key (mem_tab_app.1 h).2⟩

/-- **Every derivable type is derived inside some finite `Θ`.** -/
theorem tab_of_der {t : Term} {τ : Ty} (h : Der t τ) : ∃ Θ, τ ∈ tab Θ t := by
  induction h with
  | K => exact ⟨[.o], by decide⟩
  | @S τ h => exact ⟨[τ], mem_tab_S.2 ⟨List.mem_singleton.2 rfl, h⟩⟩
  | @app f a σ τ _ _ ih1 ih2 =>
    obtain ⟨Θ, h1⟩ := ih1
    have : ∀ l : List Ty, (∀ s ∈ l, ∃ Θ, s ∈ tab Θ a) → ∃ Θ, ∀ s ∈ l, s ∈ tab Θ a := by
      intro l
      induction l with
      | nil => exact fun _ => ⟨[], fun _ h => absurd h List.not_mem_nil⟩
      | cons s l ih =>
        intro hl
        obtain ⟨Θ₁, h1⟩ := hl s (List.mem_cons_self ..)
        obtain ⟨Θ₂, h2⟩ := ih fun s' hs' => hl s' (List.mem_cons_of_mem _ hs')
        refine ⟨Θ₁ ++ Θ₂, fun s' hs' => ?_⟩
        rcases List.mem_cons.mp hs' with rfl | hs'
        · exact tab_mono (fun _ => List.mem_append_left _) h1
        · exact tab_mono (fun _ => List.mem_append_right _) (h2 s' hs')
    obtain ⟨Θ', h2⟩ := this _ ih2
    refine ⟨τ :: (Θ ++ Θ'), mem_tab_app.2 ⟨List.mem_cons_self .., mem_up.2 (.inl (mem_raw.2 ⟨σ, mem_up.2 (.inl ?_), fun s hs => mem_up.2 (.inl ?_)⟩))⟩⟩
    · exact tab_mono (fun _ h => List.mem_cons_of_mem _ (List.mem_append_left _ h)) h1
    · exact tab_mono (fun _ h => List.mem_cons_of_mem _ (List.mem_append_right _ h)) (h2 s hs)
  | uph _ ih =>
    obtain ⟨Θ, h⟩ := ih
    exact ⟨.h :: Θ, tab_up (tab_mono (fun _ => List.mem_cons_of_mem _) h) (by decide) (List.mem_cons_self ..)⟩
  | upo _ ih =>
    obtain ⟨Θ, h⟩ := ih
    exact ⟨.arr .nil .o :: Θ, tab_up (tab_mono (fun _ => List.mem_cons_of_mem _) h) (by decide) (List.mem_cons_self ..)⟩

/-- **The terms that stop are the union of the sets accepted by the finite `Θ`.** -/
theorem stops_union {t : Term} (ht : SK t) : Stops t ↔ ∃ Θ, Ty.h ∈ tab Θ t :=
  ⟨fun h => tab_of_der (complete_stops ht h), fun ⟨_, h⟩ => sound_stops (der_of_tab h)⟩

theorem hits_union (t : Term) : Hits t ↔ ∃ Θ, Ty.o ∈ tab Θ t :=
  ⟨fun h => tab_of_der (complete_hits h), fun ⟨_, h⟩ => sound_hits (der_of_tab h)⟩

/-! ### States as numbers -/

/-- The subset of `Θ` that lies in `X`, as a number. -/
def enc : List Ty → List Ty → Nat
  | [], _ => 0
  | θ :: Θ, X => (if θ ∈ X then 1 else 0) + 2 * enc Θ X

def dec : List Ty → Nat → List Ty
  | [], _ => []
  | θ :: Θ, n => if n % 2 = 1 then θ :: dec Θ (n / 2) else dec Θ (n / 2)

theorem enc_lt : ∀ Θ X, enc Θ X < 2 ^ Θ.length
  | [], _ => Nat.one_pos
  | θ :: Θ, X => by
    have h := enc_lt Θ X
    show (if θ ∈ X then 1 else 0) + 2 * enc Θ X < 2 ^ (Θ.length + 1)
    rw [Nat.pow_succ]
    split <;> omega

theorem mem_dec_enc {X : List Ty} {τ : Ty} : ∀ {Θ : List Ty}, τ ∈ dec Θ (enc Θ X) ↔ τ ∈ Θ ∧ τ ∈ X
  | [] => ⟨fun h => absurd h List.not_mem_nil, fun h => h.1⟩
  | θ :: Θ => by
    have ih := mem_dec_enc (X := X) (τ := τ) (Θ := Θ)
    show τ ∈ (if ((if θ ∈ X then 1 else 0) + 2 * enc Θ X) % 2 = 1 then
      θ :: dec Θ (((if θ ∈ X then 1 else 0) + 2 * enc Θ X) / 2) else dec Θ (((if θ ∈ X then 1 else 0) + 2 * enc Θ X) / 2)) ↔ _
    by_cases hθ : θ ∈ X
    · rw [if_pos hθ, show (1 + 2 * enc Θ X) % 2 = 1 by omega, show (1 + 2 * enc Θ X) / 2 = enc Θ X by omega, if_pos rfl,
        List.mem_cons, List.mem_cons, ih]
      constructor
      · rintro (rfl | h)
        · exact ⟨.inl rfl, hθ⟩
        · exact ⟨.inr h.1, h.2⟩
      · rintro ⟨rfl | h1, h2⟩
        · exact .inl rfl
        · exact .inr ⟨h1, h2⟩
    · rw [if_neg hθ, show (0 + 2 * enc Θ X) % 2 = 0 by omega, show (0 + 2 * enc Θ X) / 2 = enc Θ X by omega,
        if_neg (by decide), List.mem_cons, ih]
      constructor
      · exact fun h => ⟨.inr h.1, h.2⟩
      · rintro ⟨rfl | h1, h2⟩
        · exact absurd h2 hθ
        · exact ⟨h1, h2⟩

theorem enc_congr {X Y : List Ty} : ∀ {Θ : List Ty}, (∀ τ ∈ Θ, (τ ∈ X ↔ τ ∈ Y)) → enc Θ X = enc Θ Y
  | [], _ => rfl
  | θ :: Θ, h => by
    show (if θ ∈ X then 1 else 0) + 2 * enc Θ X = (if θ ∈ Y then 1 else 0) + 2 * enc Θ Y
    rw [enc_congr fun τ hτ => h τ (List.mem_cons_of_mem _ hτ)]
    by_cases hx : θ ∈ X
    · rw [if_pos hx, if_pos ((h θ (List.mem_cons_self ..)).1 hx)]
    · rw [if_neg hx, if_neg fun hy => hx ((h θ (List.mem_cons_self ..)).2 hy)]

theorem tab_sub {Θ : List Ty} {τ : Ty} : ∀ {t : Term}, τ ∈ tab Θ t → τ ∈ Θ
  | .S, h => (mem_tab_S.1 h).1
  | .K, h => (mem_tab_K.1 h).1
  | .I, h => absurd h List.not_mem_nil
  | .app _ _, h => (mem_tab_app.1 h).1

/-- The state of a term. -/
def st (Θ : List Ty) (t : Term) : Nat := enc Θ (tab Θ t)

/-- The table: the state of `f a` from the states of `f` and `a`. -/
def stAp (Θ : List Ty) (i j : Nat) : Nat := enc Θ (ap (dec Θ i) (dec Θ j))

theorem mem_dec_st {Θ : List Ty} {t : Term} {τ : Ty} : τ ∈ dec Θ (st Θ t) ↔ τ ∈ tab Θ t :=
  mem_dec_enc.trans ⟨fun h => h.2, fun h => ⟨tab_sub h, h⟩⟩

theorem st_app (Θ : List Ty) (f a : Term) : st Θ (f ⬝ a) = stAp Θ (st Θ f) (st Θ a) := enc_congr fun τ hτ => by
  rw [mem_tab_app]
  constructor
  · exact fun h => ap_mono (fun _ => mem_dec_st.2) (fun _ => mem_dec_st.2) _ h.2
  · exact fun h => ⟨hτ, ap_mono (fun _ => mem_dec_st.1) (fun _ => mem_dec_st.1) _ h⟩

/-- **A finite `Θ` is a finite table** in the sense of `Race.no_table`: finitely many states, compatible with application, and
the state decides which types in `Θ` a term has. -/
theorem table (Θ : List Ty) : (∀ t, st Θ t < 2 ^ Θ.length) ∧ (∀ f a, st Θ (f ⬝ a) = stAp Θ (st Θ f) (st Θ a)) ∧
    ∀ τ t, τ ∈ tab Θ t ↔ τ ∈ dec Θ (st Θ t) :=
  ⟨fun _ => enc_lt _ _, st_app Θ, fun _ _ => mem_dec_st.symm⟩

/-- **No single finite `Θ` accepts all terms that stop.** -/
theorem no_single (Θ : List Ty) : ¬ ∀ t, SK t → Stops t → Ty.h ∈ tab Θ t := fun h =>
  no_table_stops (2 ^ Θ.length) (st Θ) (stAp Θ) (fun i => Ty.h ∈ dec Θ i) (fun t _ => (table Θ).1 t) (fun a b _ _ => st_app Θ a b)
    fun t ht _ => ⟨fun hs => mem_dec_st.2 (h t ht hs), fun hs => sound_stops (der_of_tab (mem_dec_st.1 hs))⟩

/-- **The races alone need unboundedly many types**: all `A k (B k)` stop, and no single `Θ` accepts them all. -/
theorem race_unbounded (Θ : List Ty) : ¬ ∀ k, Ty.h ∈ tab Θ (Race.A k ⬝ Race.B k) := by
  intro h
  obtain ⟨i, j, hij, _, e⟩ := pigeon (2 ^ Θ.length) (fun k => st Θ (Race.A k)) fun _ _ => enc_lt _ _
  have e' : st Θ (Race.A j ⬝ Race.B i) = st Θ (Race.A i ⬝ Race.B i) := by
    rw [st_app, st_app, show st Θ (Race.A j) = st Θ (Race.A i) from e.symm]
  have := h i
  rw [(table Θ).2.2, ← e', ← (table Θ).2.2] at this
  exact (Race.marker_no hij).not_stops (sound_stops (der_of_tab this))

/-! ## One rule, used `n` times -/

/-- Contexts; the hole may occur any number of times. -/
inductive Ctx
  | hole
  | tm (t : Term)
  | app (f a : Ctx)

def Ctx.plug : Ctx → Term → Term
  | .hole, t => t
  | .tm u, _ => u
  | .app f a, t => f.plug t ⬝ a.plug t

/-- `Rⁿ[P]`. -/
def itr (R : Ctx) (P : Term) : Nat → Term
  | 0 => P
  | n + 1 => R.plug (itr R P n)

theorem st_plug (Θ : List Ty) {t u : Term} (h : st Θ t = st Θ u) : ∀ C : Ctx, st Θ (C.plug t) = st Θ (C.plug u)
  | .hole => h
  | .tm _ => rfl
  | .app f a => by
    show st Θ (f.plug t ⬝ a.plug t) = st Θ (f.plug u ⬝ a.plug u)
    rw [st_app, st_app, st_plug Θ h f, st_plug Θ h a]

/-- Eventually periodic. -/
def EvPer (Q : Nat → Prop) : Prop := ∃ p q, 0 < q ∧ ∀ n, p ≤ n → (Q (n + q) ↔ Q n)

theorem st_itr (Θ : List Ty) (R : Ctx) (P : Term) : ∃ p q, 0 < q ∧ ∀ n, p ≤ n → st Θ (itr R P (n + q)) = st Θ (itr R P n) := by
  obtain ⟨i, j, hij, _, e⟩ := pigeon (2 ^ Θ.length) (fun n => st Θ (itr R P n)) fun _ _ => enc_lt _ _
  refine ⟨i, j - i, by omega, fun n hn => ?_⟩
  obtain ⟨d, rfl⟩ := Nat.le.dest hn
  induction d with
  | zero => rw [Nat.add_zero, show i + (j - i) = j by omega]; exact e.symm
  | succ d ih =>
    rw [show i + (d + 1) + (j - i) = (i + d + (j - i)) + 1 by omega]
    exact st_plug Θ (ih (by omega)) R

/-- **For a fixed `Θ` the accepted `n` are eventually periodic.** -/
theorem periodic (Θ : List Ty) (τ : Ty) (C R : Ctx) (P : Term) : EvPer fun n => τ ∈ tab Θ (C.plug (itr R P n)) := by
  obtain ⟨p, q, hq, h⟩ := st_itr Θ R P
  refine ⟨p, q, hq, fun n hn => ?_⟩
  show τ ∈ tab Θ (C.plug (itr R P (n + q))) ↔ τ ∈ tab Θ (C.plug (itr R P n))
  rw [(table Θ).2.2, (table Θ).2.2, st_plug Θ (h n hn) C]

/-- **If one `Θ` serves the whole family, its stopping set is eventually periodic.** -/
theorem stops_periodic (Θ : List Ty) (C R : Ctx) (P : Term)
    (h : ∀ n, Stops (C.plug (itr R P n)) → Ty.h ∈ tab Θ (C.plug (itr R P n))) : EvPer fun n => Stops (C.plug (itr R P n)) := by
  obtain ⟨p, q, hq, hp⟩ := periodic Θ .h C R P
  have e : ∀ n, Stops (C.plug (itr R P n)) ↔ Ty.h ∈ tab Θ (C.plug (itr R P n)) := fun n => ⟨h n, fun h => sound_stops (der_of_tab h)⟩
  exact ⟨p, q, hq, fun n hn => (e _).trans ((hp n hn).trans (e n).symm)⟩

/-- The same for the marker. -/
theorem hits_periodic (Θ : List Ty) (C R : Ctx) (P : Term)
    (h : ∀ n, Hits (C.plug (itr R P n)) → Ty.o ∈ tab Θ (C.plug (itr R P n))) : EvPer fun n => Hits (C.plug (itr R P n)) := by
  obtain ⟨p, q, hq, hp⟩ := periodic Θ .o C R P
  have e : ∀ n, Hits (C.plug (itr R P n)) ↔ Ty.o ∈ tab Θ (C.plug (itr R P n)) := fun n => ⟨h n, fun h => sound_hits (der_of_tab h)⟩
  exact ⟨p, q, hq, fun n hn => (e _).trans ((hp n hn).trans (e n).symm)⟩

/-- A common multiple of `1, …, M`. -/
theorem common : ∀ M : Nat, ∃ q, 0 < q ∧ ∀ d, 0 < d → d ≤ M → d ∣ q
  | 0 => ⟨1, Nat.one_pos, fun d h h' => absurd h (by omega)⟩
  | M + 1 => by
    obtain ⟨q, hq, h⟩ := common M
    refine ⟨q * (M + 1), Nat.mul_pos hq (Nat.succ_pos _), fun d h1 h2 => ?_⟩
    rcases Nat.lt_or_eq_of_le h2 with h3 | rfl
    · exact Nat.dvd_trans (h d h1 (by omega)) (Nat.dvd_mul_right _ _)
    · exact Nat.dvd_mul_left _ _

/-- One preperiod and one period for all `Θ` with at most `N` types. -/
theorem st_uniform (N : Nat) : ∃ q, 0 < q ∧ ∀ (Θ : List Ty) (R : Ctx) (P : Term), Θ.length ≤ N →
    ∀ n, 2 ^ N ≤ n → st Θ (itr R P (n + q)) = st Θ (itr R P n) := by
  obtain ⟨q, hq, hd⟩ := common (2 ^ N)
  refine ⟨q, hq, fun Θ R P hΘ n hn => ?_⟩
  have hp : 2 ^ Θ.length ≤ 2 ^ N := Nat.pow_le_pow_right (by decide) hΘ
  obtain ⟨i, j, hij, hj, e⟩ := pigeon (2 ^ Θ.length) (fun n => st Θ (itr R P n)) fun _ _ => enc_lt _ _
  have step : ∀ n, i ≤ n → st Θ (itr R P (n + (j - i))) = st Θ (itr R P n) := by
    intro n hn
    obtain ⟨d, rfl⟩ := Nat.le.dest hn
    induction d with
    | zero => rw [Nat.add_zero, show i + (j - i) = j by omega]; exact e.symm
    | succ d ih =>
      rw [show i + (d + 1) + (j - i) = (i + d + (j - i)) + 1 by omega]
      exact st_plug Θ (ih (by omega)) R
  have many : ∀ m n, i ≤ n → st Θ (itr R P (n + (j - i) * m)) = st Θ (itr R P n) := by
    intro m
    induction m with
    | zero => intro n _; rfl
    | succ m ih => intro n hn; rw [Nat.mul_succ, ← Nat.add_assoc, step _ (by omega), ih n hn]
  obtain ⟨m, rfl⟩ := hd (j - i) (by omega) (by omega)
  exact many m n (by omega)

/-- **The same if `Θ` depends on `n`, with at most `N` types**: the stopping set is eventually periodic. -/
theorem stops_bounded (N : Nat) (C R : Ctx) (P : Term)
    (h : ∀ n, Stops (C.plug (itr R P n)) → ∃ Θ : List Ty, Θ.length ≤ N ∧ Ty.h ∈ tab Θ (C.plug (itr R P n))) :
    EvPer fun n => Stops (C.plug (itr R P n)) := by
  obtain ⟨q, hq, hs⟩ := st_uniform N
  refine ⟨2 ^ N, q, hq, fun n hn => ⟨fun H => ?_, fun H => ?_⟩⟩
  · obtain ⟨Θ, h1, h2⟩ := h _ H
    rw [(table Θ).2.2, st_plug Θ (hs Θ R P h1 n hn) C, ← (table Θ).2.2] at h2
    exact sound_stops (der_of_tab h2)
  · obtain ⟨Θ, h1, h2⟩ := h _ H
    rw [(table Θ).2.2, ← st_plug Θ (hs Θ R P h1 n hn) C, ← (table Θ).2.2] at h2
    exact sound_stops (der_of_tab h2)

/-! ## A number against its own copy -/

section
open Race Divide SteeredLoop ParityStack ParityReader ParitySwitch

/-- The rule `x ↦ L O x`, the start `S (β K)`, and the context `[·] S ([·] S)`. -/
def selfR : Ctx := .app (.tm S) (.app (.tm (J O)) .hole)
def selfP : Term := S ⬝ (β ⬝ K)
def selfC : Ctx := .app (.app .hole (.tm S)) (.app .hole (.tm S))

theorem self_itr : ∀ n, itr selfR selfP n = num (Ok n) selfP
  | 0 => rfl
  | n + 1 => by show S ⬝ (J O ⬝ itr selfR selfP n) = _; rw [self_itr n]; rfl

theorem self_zero (X : Term) (r : List Term) : ∃ v, Hd 24 (on (β ⬝ K ⬝ (S ⬝ (β ⬝ K) ⬝ X)) r) v ∧ hdK v = true := by
  have h : ∃ v, Hd 24 (β ⬝ K ⬝ (S ⬝ (β ⬝ K) ⬝ X)) v ∧ hdK v = true := ⟨_, .of_runH rfl, rfl⟩
  obtain ⟨v, h, hv⟩ := h
  exact ⟨_, h.apps r, hdK_foldl r hv⟩

/-- **The marker comes to the head for every `n`.** -/
theorem self_hits (n : Nat) : Hits (selfC.plug (itr selfR selfP n)) := by
  rw [self_itr]
  obtain ⟨X, r, h⟩ := branch_le (β ⬝ K) selfP (Ok n) (Ok n) (Nat.le_refl _) S S []
  rw [List.drop_length] at h
  obtain ⟨v, h2, hv⟩ := self_zero X r
  exact ⟨_, v, h.trans h2, hv⟩

/-- Two different sizes, the smaller in front: an endless run. -/
theorem self_off {i j : Nat} (h : i < j) : Endless (num (Ok i) selfP ⬝ S ⬝ (num (Ok j) selfP ⬝ S)) := by
  obtain ⟨X, r, h1⟩ := branch_le (β ⬝ K) selfP (Ok i) (Ok j) (by rw [len_Ok, len_Ok]; omega) S S []
  rw [len_Ok, List.drop_replicate, show j - i = (j - i - 1) + 1 by omega] at h1
  obtain ⟨r', h2⟩ := at_half K O (num (Ok (j - i - 1)) selfP) X r
  exact .of_hd (h1.trans h2) (endless_O.apps r')

/-- **The converse of `stops_bounded` fails**: one rule, every `n` stops, and no bound on the length of `Θ` serves all `n`. -/
theorem no_bound (N : Nat) : ¬ ∀ n, ∃ Θ : List Ty, Θ.length ≤ N ∧ Ty.h ∈ tab Θ (selfC.plug (itr selfR selfP n)) := by
  intro h
  obtain ⟨q, hq, hs⟩ := st_uniform N
  obtain ⟨Θ, h1, h2⟩ := h (2 ^ N)
  have e := hs Θ selfR selfP h1 (2 ^ N) (Nat.le_refl _)
  rw [(table Θ).2.2] at h2
  have e' : st Θ (itr selfR selfP (2 ^ N) ⬝ S ⬝ (itr selfR selfP (2 ^ N + q) ⬝ S)) = st Θ (selfC.plug (itr selfR selfP (2 ^ N))) := by
    show _ = st Θ (itr selfR selfP (2 ^ N) ⬝ S ⬝ (itr selfR selfP (2 ^ N) ⬝ S))
    rw [st_app, st_app Θ (itr selfR selfP (2 ^ N + q)), e, ← st_app, ← st_app]
  rw [← e', ← (table Θ).2.2, self_itr, self_itr] at h2
  exact (self_off (by omega)).not_stops (sound_stops (der_of_tab h2))

/-- In particular no single `Θ` accepts all `n`. -/
theorem one_rule_unbounded (Θ : List Ty) : ¬ ∀ n, Ty.h ∈ tab Θ (selfC.plug (itr selfR selfP n)) :=
  fun h => no_bound Θ.length fun n => ⟨Θ, Nat.le_refl _, h n⟩

end

end HeadTypes
