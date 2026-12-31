import Ski.Quote
import Ski.SelfInterp
import Ski.SFConfluence

/-!
# No quoter, on two normal terms

`no_quote` (`Ski/Quote.lean`) says that no closed `{S, K, I}` term quotes every closed term.
Stated over every term, that already follows from confluence of weak reduction and the fact that
codes of distinct terms have no common reduct (`SelfInterp.quote_inj`)
(`no_quote_IK`): `Q (I K)` would reduce to the codes of both `I K` and `K`.
The same holds in the `SF`-calculus (`sf_no_quote_all`), although there a term
quotes every *normal* term (`SFReify.quoteSF_spec`).

The statement with content is the one on normal terms:
`no_quote_two_normal` says that no `Q` quotes even `S K S` and `S K K`, which are normal
(`SKS_normal`, `SKK_normal`).
It follows from `no_quote_pair_of_separated`, whose proof is that of `no_quote_of_separated`:
that proof uses only those two
arguments.
-/

set_option autoImplicit false

open Term Lam

/-- `S K S` is normal for weak reduction. -/
theorem SKS_normal : ∀ u, ¬ WStep (.S ⬝ .K ⬝ .S) u := by
  intro u h
  cases h with
  | left _ h => cases h with
    | left _ h => cases h
    | right _ h => cases h
  | right _ h => cases h

/-- `S K K` is normal for weak reduction. -/
theorem SKK_normal : ∀ u, ¬ WStep (.S ⬝ .K ⬝ .K) u := by
  intro u h
  cases h with
  | left _ h => cases h with
    | left _ h => cases h
    | right _ h => cases h
  | right _ h => cases h

/-- If the λ-translations of the encodings of `S K S` and `S K K` have different β-normal forms,
    no `Q` sends each of
    these two terms to its encoding. -/
theorem no_quote_pair_of_separated (enc : Term → Term) {n₁ n₂ : Lam}
    (h₁ : LSteps (tr (enc (.S ⬝ .K ⬝ .S))) n₁) (w₁ : LNormal n₁)
    (h₂ : LSteps (tr (enc (.S ⬝ .K ⬝ .K))) n₂) (w₂ : LNormal n₂) (hne : n₁ ≠ n₂) :
    ¬ ∃ Q : Term, WSteps (Q ⬝ (.S ⬝ .K ⬝ .S)) (enc (.S ⬝ .K ⬝ .S)) ∧
      WSteps (Q ⬝ (.S ⬝ .K ⬝ .K)) (enc (.S ⬝ .K ⬝ .K)) := by
  intro ⟨Q, hS, hK⟩
  have z₁ : LSteps (tr (Q ⬝ (.S ⬝ .K ⬝ .S))) (app (tr Q) (lam (var 0))) :=
    LSteps.appR (tr Q) (tr_SK .S)
  have z₂ : LSteps (tr (Q ⬝ (.S ⬝ .K ⬝ .K))) (app (tr Q) (lam (var 0))) :=
    LSteps.appR (tr Q) (tr_SK .K)
  have q₁ : LSteps (tr (Q ⬝ (.S ⬝ .K ⬝ .S))) n₁ := (tr_wsteps hS).trans h₁
  have q₂ : LSteps (tr (Q ⬝ (.S ⬝ .K ⬝ .K))) n₂ := (tr_wsteps hK).trans h₂
  obtain ⟨v₁, a₁, b₁⟩ := lsteps_confluent q₁ z₁
  obtain ⟨v₂, a₂, b₂⟩ := lsteps_confluent q₂ z₂
  have e₁ : v₁ = n₁ := w₁.steps_eq a₁
  have e₂ : v₂ = n₂ := w₂.steps_eq a₂
  rw [e₁] at b₁
  rw [e₂] at b₂
  exact hne (normal_unique b₁ b₂ w₁ w₂)

/-- No closed `{S, K, I}` term quotes both of the normal terms `S K S` and
    `S K K`, for the encoding `quoteT`. -/
theorem no_quote_two_normal :
    ¬ ∃ Q : Term, WSteps (Q ⬝ (.S ⬝ .K ⬝ .S)) (quoteT (.S ⬝ .K ⬝ .S)) ∧
      WSteps (Q ⬝ (.S ⬝ .K ⬝ .K)) (quoteT (.S ⬝ .K ⬝ .K)) := by
  have h := quote_separated
  cases e₁ : lnf 200 (tr (quoteT (.S ⬝ .K ⬝ .S))) with
  | none => rw [e₁] at h; cases h
  | some a =>
    cases e₂ : lnf 200 (tr (quoteT (.S ⬝ .K ⬝ .K))) with
    | none => rw [e₁, e₂] at h; cases h
    | some b =>
      rw [e₁, e₂] at h
      have hne : a ≠ b := fun hab => by rw [hab] at h; simp at h
      obtain ⟨ha, wa⟩ := lnf_sound e₁
      obtain ⟨hb, wb⟩ := lnf_sound e₂
      exact no_quote_pair_of_separated quoteT ha wa hb wb hne

/-- Over all terms, confluence and `SelfInterp.quote_inj` suffice, with no λ-translation: no `Q` quotes both
    `I K` and `K`, since `I K` reduces to `K`. -/
theorem no_quote_IK :
    ¬ ∃ Q : Term, WSteps (Q ⬝ (.I ⬝ .K)) (quoteT (.I ⬝ .K)) ∧
      WSteps (Q ⬝ .K) (quoteT .K) := by
  intro ⟨Q, h1, h2⟩
  obtain ⟨w, a, b⟩ := church_rosser h1 ((WSteps.single (.right Q (.I .K))).trans h2)
  have := SelfInterp.quote_inj _ _ ⟨w, a, b⟩
  cases this

open SFReify in
/-- In the `SF`-calculus too, no term quotes every term: `I S` reduces to `S`,
    and their quotations are told apart. -/
theorem sf_no_quote_all : ¬ ∃ Q : SFTerm, ∀ M, SFSteps (Q ⋆ M) (astSF M) := by
  intro ⟨Q, h⟩
  obtain ⟨w, a, b⟩ := SFConfluence.sfsteps_confluent (h (I_sf ⋆ .S))
    ((SFSteps.appR Q (I_sf_steps .S)).trans (h .S))
  let P : SFTerm := K_sf ⋆ (K_sf ⋆ .F)
  have ctx : ∀ {x y : SFTerm}, SFSteps x y → SFSteps (x ⋆ .S ⋆ .F ⋆ P) (y ⋆ .S ⋆ .F ⋆ P) :=
    fun s => SFSteps.appL _ (SFSteps.appL _ (SFSteps.appL _ s))
  have t1 : SFSteps (astSF (I_sf ⋆ .S) ⋆ .S ⋆ .F ⋆ P) .F :=
    (mkAstApp_steps _ _ _ _ _).trans ((SFSteps.appL _ (K_sf_steps _ _)).trans (K_sf_steps _ _))
  have t2 : SFSteps (astSF .S ⋆ .S ⋆ .F ⋆ P) .S := astS_steps _ _ _
  obtain ⟨p, c1, d1⟩ := SFConfluence.sfsteps_confluent t1 (ctx a)
  obtain ⟨q, c2, d2⟩ := SFConfluence.sfsteps_confluent t2 (ctx b)
  have e1 := SFConfluence.sfNorm_steps_eq .F c1
  have e2 := SFConfluence.sfNorm_steps_eq .S c2
  subst e1; subst e2
  obtain ⟨r, u1, u2⟩ := SFConfluence.sfsteps_confluent d1 d2
  have := (SFConfluence.sfNorm_steps_eq .F u1).trans (SFConfluence.sfNorm_steps_eq .S u2).symm
  cases this
