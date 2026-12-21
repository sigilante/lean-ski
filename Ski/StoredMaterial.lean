import Ski.TowerFreeze
open Term HnfS

/-!
# StoredMaterial: closed material behind variables is built from the stored item; blueprint B1.2 dies

Notes: `notes/P3-ORBIT-ALGEBRA.md` (2026-12-21, goal "GenuineCoupled certificate", component K1 of blueprint B1.2).
Law found by the Poet (hand proof); mechanized here.

SETTING.  Head runs `Hd`; `K`, `I` inert.  `K` stands for the variables `x0`, `x2`, `I` for the accumulator `x1`; a
term is TAINTED if it contains `K` or `I` (`Taint.tb`), CLOSED otherwise.  Fix a closed STORED item `V`; `VT V` is
the closure of `{V}` under application.

PROVED.
* `IV V t` (law I_V): at every node `f ⬝ a` of `t`, if `f` is tainted and `a` closed, then `a ∈ VT V`.
  `iv_step`, `iv_hd`: head runs keep it.
* `J W t`: every node `f ⬝ (W ⬝ I)` of `t` has `f` free of `K`.  `j_step`, `ivj_hd`: if `W ∉ VT V`, head runs keep
  `IV V ∧ J V W`.
* `no_b12`: if `W` is closed, `W ∉ VT V`, and the start satisfies `IV V` and `J W`, no head run reaches
  `G ⬝ K ⬝ V ⬝ (W ⬝ I)` followed by any items — the target `G x0 V (W x1) ⋯` of blueprint B1.2 (template
  `G x0 V x1 x2`, layer `W`, `x0 := K`, `x1 := I`, `x2 := K ⬝ K`; reading the KCert open-run block as this head run
  is `StallLaw.lift`, by hand: any one instance refutes the open block).
* `start_iv_j`: the B1.2 block start `G (W K) V I (K ⬝ K)` satisfies both, for closed `G`, `W`, `V`.
* `not_vt_b12`: for the tower `V = tower (n+1)` and `c ≠ tower n`, the layer `W = S c V` is not in `VT V`.
* `no_b12_start` (combined): for those `V`, `c` (closed) and any closed `G`, no run of any length from the B1.2 block
  start reaches its target.  So B1.2 is impossible for every tower `V ≠ S` and every closed `c ≠ tower n`.  The law
  `no_b12` itself covers every closed layer `W ∉ VT V`, not only `S c V`.  The remaining case `c = tower n`
  (`W = V V ∈ VT V`) is killed by hand in the notes (its peel brings `x0` to the head), not here.

* `j_step_or_break` (J-break; independent of the stored item `V`, which `J` does not mention; no `VT` or closedness
  hypothesis on `W`): a head step keeps `J W` unless its redex is a
  write `S a W I` with `K` in `a`; `must_break`: so a run from a `J`-start to a `J`-violating term (such as the block
  target, `target_not_j`) passes, strictly before its end, through a term `S a W I ⋯` with `K` (for `x0` or
  `x2`) in `a`; `break_from_start` combines this with the block start — a necessary condition for every
  remaining B1 door (E1: `V = S`; B1.3: `W ∈ VT V`).  (Law proposed by the Poet.)

WHAT THIS IS NOT.  It does not kill layers `W ∈ VT V` (blueprint B1.3) or the stored item `V = S` (case E1: every
pure term is in `VT S`).  Nothing about universality.
-/

namespace StoredMaterial
open ParityStack (Hd)
open ParityReader (hdS)
open SteeredLoop (on)
open WriteCompare (Occ)
open Taint (tb)

/-- The closure of `{V}` under application. -/
inductive VT (V : Term) : Term → Prop
  | base : VT V V
  | app {a b : Term} : VT V a → VT V b → VT V (a ⬝ b)

/-- **Law I_V**: closed material behind tainted material is built from `V`. -/
def IV (V t : Term) : Prop := ∀ f a, Occ (f ⬝ a) t → tb f = true → tb a = false → VT V a

/-- `K` occurs. -/
def hK : Term → Bool
  | .K => true
  | .app f x => hK f || hK x
  | _ => false

/-- **Law J**: every node `f ⬝ (W ⬝ I)` has `f` free of `K`. -/
def J (W t : Term) : Prop := ∀ f, Occ (f ⬝ (W ⬝ I)) t → hK f = false

theorem tb_app (f x : Term) : tb (f ⬝ x) = (tb f || tb x) := rfl
theorem hK_app (f x : Term) : hK (f ⬝ x) = (hK f || hK x) := rfl

/-- Monotonicity of a compositional Boolean predicate along a spine. -/
theorem on_mono (p : Term → Bool) (hp : ∀ f x, p (f ⬝ x) = (p f || p x)) :
    ∀ (l : List Term) (X Y : Term), (p X = true → p Y = true) → p (on X l) = true → p (on Y l) = true
  | [], _, _, h, hx => h hx
  | z :: l, X, Y, h, hx => on_mono p hp l (X ⬝ z) (Y ⬝ z)
      (fun hxz => by
        rw [hp] at hxz ⊢
        simp only [Bool.or_eq_true] at hxz ⊢
        rcases hxz with h1 | h1
        · exact .inl (h h1)
        · exact .inr h1) hx

theorem acbc_S {p : Term → Bool} (hp : ∀ f x, p (f ⬝ x) = (p f || p x)) (a b c : Term)
    (h : p (a ⬝ c ⬝ (b ⬝ c)) = true) : p (S ⬝ a ⬝ b ⬝ c) = true := by
  simp only [hp, Bool.or_eq_true] at h ⊢
  rcases h with (h | h) | h | h
  · exact .inl (.inl (.inr h))
  · exact .inr h
  · exact .inl (.inr h)
  · exact .inr h

theorem hK_le_tb : ∀ {t : Term}, tb t = false → hK t = false
  | .S, _ => rfl
  | .K, h => by cases h
  | .I, _ => rfl
  | .app f x, h => by
    obtain ⟨h1, h2⟩ := (NoQuine.tb_or f x).1 h
    simp [hK, hK_le_tb h1, hK_le_tb h2]

/-- **One head step keeps I_V.** -/
theorem iv_step {V t u : Term} (hs : hdS t = true) (h : step? t = some u) (hp : IV V t) : IV V u := by
  intro F C hO hF hC
  obtain ⟨a, b, c, r, ht, hc⟩ := Adjacency.occ_step hs h hO
  have hQ : Occ (S ⬝ a ⬝ b ⬝ c) t := by rw [ht]; exact Adjacency.occ_self_on (S ⬝ a ⬝ b ⬝ c) r
  rcases hc with hold | e | e | ⟨r₁, r₂, er, e⟩
  · exact hp F C hold hF hC
  · injection e with e1 e2; subst e1 e2
    exact hp (S ⬝ a ⬝ F) C hQ (by simp [tb_app, hF]) hC
  · injection e with e1 e2; subst e1 e2
    exact hp (S ⬝ F ⬝ b) C hQ (by simp [tb_app, hF]) hC
  · rcases List.eq_nil_or_concat r₁ with rfl | ⟨r₀, z, rfl⟩
    · have e' : F ⬝ C = a ⬝ c ⬝ (b ⬝ c) := e
      injection e' with e1 e2; subst e1 e2
      obtain ⟨hb, hc0⟩ := (NoQuine.tb_or b c).1 hC
      have ha : tb a = true := by
        simp only [tb_app, hc0, Bool.or_false] at hF; exact hF
      have hSab : Occ (S ⬝ a ⬝ b) t := (WriteCompare.Occ.left c .refl).trans hQ
      exact .app (hp (S ⬝ a) b hSab (by simp [tb_app, ha]) hb) (hp (S ⬝ a ⬝ b) c hQ (by simp [tb_app, ha]) hc0)
    · rw [List.concat_eq_append] at e er
      have e' : F ⬝ C = on (a ⬝ c ⬝ (b ⬝ c)) r₀ ⬝ z := by rw [e]; simp [List.foldl_append]
      injection e' with e1 e2; subst e1 e2
      have hOcc : Occ (on (S ⬝ a ⬝ b ⬝ c) r₀ ⬝ C) t := by
        have h1 := Adjacency.occ_prefix (S ⬝ a ⬝ b ⬝ c) (r₀ ++ [C]) r₂
        rw [ht, er]
        have e3 : on (S ⬝ a ⬝ b ⬝ c) (r₀ ++ [C]) = on (S ⬝ a ⬝ b ⬝ c) r₀ ⬝ C := by simp [List.foldl_append]
        rw [e3] at h1; exact h1
      exact hp _ C hOcc (on_mono tb tb_app r₀ _ _ (acbc_S tb_app a b c) hF) hC

/-- **One head step keeps J**, given I_V, a closed `W` and `W ∉ VT V`. -/
theorem j_step {V W t u : Term} (hW : tb W = false) (hWV : ¬ VT V W) (hs : hdS t = true) (h : step? t = some u)
    (hp : IV V t) (hj : J W t) : J W u := by
  intro F hO
  obtain ⟨a, b, c, r, ht, hc⟩ := Adjacency.occ_step hs h hO
  have hQ : Occ (S ⬝ a ⬝ b ⬝ c) t := by rw [ht]; exact Adjacency.occ_self_on (S ⬝ a ⬝ b ⬝ c) r
  rcases hc with hold | e | e | ⟨r₁, r₂, er, e⟩
  · exact hj F hold
  · injection e with e1 e2; subst e1; rw [← e2] at hQ
    have := hj (S ⬝ a ⬝ F) hQ
    simp only [hK_app, Bool.or_eq_false_iff] at this; exact this.2
  · injection e with e1 e2; subst e1; rw [← e2] at hQ
    have := hj (S ⬝ F ⬝ b) hQ
    simp only [hK_app, Bool.or_eq_false_iff] at this; exact this.1.2
  · rcases List.eq_nil_or_concat r₁ with rfl | ⟨r₀, z, rfl⟩
    · have e' : F ⬝ (W ⬝ I) = a ⬝ c ⬝ (b ⬝ c) := e
      injection e' with e1 e2
      injection e2 with e3 e4
      subst e1; subst e3; subst e4
      have hSab : Occ (S ⬝ a ⬝ W) t := (WriteCompare.Occ.left I .refl).trans hQ
      have ha : tb a = false := by
        cases hta : tb a with
        | false => rfl
        | true => exact (hWV (hp (S ⬝ a) W hSab (by simp [tb_app, hta]) hW)).elim
      simp [hK_app, hK_le_tb ha, hK]
    · rw [List.concat_eq_append] at e er
      have e' : F ⬝ (W ⬝ I) = on (a ⬝ c ⬝ (b ⬝ c)) r₀ ⬝ z := by rw [e]; simp [List.foldl_append]
      injection e' with e1 e2; subst e1; subst e2
      have hOcc : Occ (on (S ⬝ a ⬝ b ⬝ c) r₀ ⬝ (W ⬝ I)) t := by
        have h1 := Adjacency.occ_prefix (S ⬝ a ⬝ b ⬝ c) (r₀ ++ [W ⬝ I]) r₂
        rw [ht, er]
        have e3 : on (S ⬝ a ⬝ b ⬝ c) (r₀ ++ [W ⬝ I]) = on (S ⬝ a ⬝ b ⬝ c) r₀ ⬝ (W ⬝ I) := by
          simp [List.foldl_append]
        rw [e3] at h1; exact h1
      have h0 := hj _ hOcc
      cases hF : hK (on (a ⬝ c ⬝ (b ⬝ c)) r₀) with
      | false => rfl
      | true => rw [on_mono hK hK_app r₀ _ _ (acbc_S hK_app a b c) hF] at h0; cases h0

/-- **Head runs keep I_V and J** (closed `W ∉ VT V`). -/
theorem ivj_hd {V W : Term} (hW : tb W = false) (hWV : ¬ VT V W) :
    ∀ {n : Nat} {t v : Term}, Hd n t v → IV V t → J W t → IV V v ∧ J W v := by
  intro n t v h
  induction h with
  | refl => exact fun a b => ⟨a, b⟩
  | step h1 h2 _ ih => exact fun hp hj => ih (iv_step h2 h1 hp) (j_step hW hWV h2 h1 hp hj)

/-- **No B1.2 block**: from a start satisfying I_V and J (closed `W ∉ VT V`), no head run reaches a term of the form
`G ⬝ K ⬝ V ⬝ (W ⬝ I)` followed by any items (the block target `G x0 V (W x1) ⋯`). -/
theorem no_b12 {V W G t : Term} (hW : tb W = false) (hWV : ¬ VT V W) (hp : IV V t) (hj : J W t) {n : Nat}
    (L : List Term) : ¬ Hd n t (on (G ⬝ K ⬝ V ⬝ (W ⬝ I)) L) := by
  intro h
  have := (ivj_hd hW hWV h hp hj).2 (G ⬝ K ⬝ V) (Adjacency.occ_self_on _ L)
  simp [hK_app, hK] at this

theorem closed_node {f a X : Term} (hO : Occ (f ⬝ a) X) (hX : tb X = false) : tb f = false :=
  ((NoQuine.tb_or f a).1 (NoQuine.tb_occ hO hX)).1

theorem closed_arg {f a X : Term} (hO : Occ (f ⬝ a) X) (hX : tb X = false) : tb a = false :=
  ((NoQuine.tb_or f a).1 (NoQuine.tb_occ hO hX)).2

/-- **The B1.2 block start meets the hypotheses**: `G (W K) V I (K K)` with closed `G`, `W`, `V`. -/
theorem start_iv_j {G W V : Term} (hG : tb G = false) (hW : tb W = false) (hV : tb V = false) :
    IV V (G ⬝ (W ⬝ K) ⬝ V ⬝ I ⬝ (K ⬝ K)) ∧ J W (G ⬝ (W ⬝ K) ⬝ V ⬝ I ⬝ (K ⬝ K)) := by
  constructor
  · intro f a hO hf ha
    rcases WriteCompare.Occ.app_inv hO with e | h1 | h1
    · injection e with _ e2; subst e2; cases ha
    · rcases WriteCompare.Occ.app_inv h1 with e | h2 | h2
      · injection e with _ e2; subst e2; cases ha
      · rcases WriteCompare.Occ.app_inv h2 with e | h3 | h3
        · injection e with _ e2; subst e2; exact .base
        · rcases WriteCompare.Occ.app_inv h3 with e | h4 | h4
          · injection e with e1 _; subst e1; rw [hG] at hf; cases hf
          · rw [closed_node h4 hG] at hf; cases hf
          · rcases WriteCompare.Occ.app_inv h4 with e | h5 | h5
            · injection e with e1 _; subst e1; rw [hW] at hf; cases hf
            · rw [closed_node h5 hW] at hf; cases hf
            · cases h5
        · rw [closed_node h3 hV] at hf; cases hf
      · cases h2
    · rcases WriteCompare.Occ.app_inv h1 with e | h2 | h2
      · injection e with _ e2; subst e2; cases ha
      · cases h2
      · cases h2
  · intro f hO
    have hWI : tb (W ⬝ I) = true := by simp [tb_app, tb]
    rcases WriteCompare.Occ.app_inv hO with e | h1 | h1
    · injection e with _ e2; injection e2 with _ e3; cases e3
    · rcases WriteCompare.Occ.app_inv h1 with e | h2 | h2
      · injection e with _ e2; cases e2
      · rcases WriteCompare.Occ.app_inv h2 with e | h3 | h3
        · injection e with _ e2; rw [e2, hV] at hWI; cases hWI
        · rcases WriteCompare.Occ.app_inv h3 with e | h4 | h4
          · injection e with _ e2; injection e2 with _ e3; cases e3
          · have := closed_arg h4 hG; rw [hWI] at this; cases this
          · rcases WriteCompare.Occ.app_inv h4 with e | h5 | h5
            · injection e with _ e2; cases e2
            · have := closed_arg h5 hW; rw [hWI] at this; cases this
            · cases h5
        · have := closed_arg h3 hV; rw [hWI] at this; cases this
      · cases h2
    · rcases WriteCompare.Occ.app_inv h1 with e | h2 | h2
      · injection e with _ e2; cases e2
      · cases h2
      · cases h2

/-- **B1.2's layers are not stored material**: for the tower `V = tower (n+1)` and `c ≠ tower n`, the layer
`S ⬝ c ⬝ V` is not in `VT V`. -/
theorem not_vt_b12 (n : Nat) {c : Term} (hc : c ≠ TowerFreeze.tower n) :
    ¬ VT (TowerFreeze.tower (n + 1)) (S ⬝ c ⬝ TowerFreeze.tower (n + 1)) := by
  show ¬ VT (S ⬝ TowerFreeze.tower n) (S ⬝ c ⬝ (S ⬝ TowerFreeze.tower n))
  intro h
  have hS : ¬ VT (S ⬝ TowerFreeze.tower n) S := by intro h1; cases h1
  cases h with
  | app h1 _ =>
    cases h1 with
    | base => exact hc rfl
    | app h2 _ => exact hS h2

/-- **B1.2 dies (combined)**: for the tower `V = tower (n+1)`, a closed `c ≠ tower n`, the layer `W = S c V` and any
closed template head `G`, no head run of any length from the block start `G (W K) V I (K ⬝ K)` reaches the block
target `G K V (W I)` followed by any items. -/
theorem no_b12_start (n : Nat) {c G : Term} (hc : c ≠ TowerFreeze.tower n) (hc0 : tb c = false) (hG : tb G = false)
    {m : Nat} (L : List Term) :
    ¬ Hd m (G ⬝ ((S ⬝ c ⬝ TowerFreeze.tower (n + 1)) ⬝ K) ⬝ TowerFreeze.tower (n + 1) ⬝ I ⬝ (K ⬝ K))
      (on (G ⬝ K ⬝ TowerFreeze.tower (n + 1) ⬝ ((S ⬝ c ⬝ TowerFreeze.tower (n + 1)) ⬝ I)) L) := by
  have hV : tb (TowerFreeze.tower (n + 1)) = false := by
    have : ∀ k, tb (TowerFreeze.tower k) = false := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => simp [TowerFreeze.tower, tb_app, ih, tb]
    exact this _
  have hW : tb (S ⬝ c ⬝ TowerFreeze.tower (n + 1)) = false := by simp [tb_app, hc0, hV, tb]
  obtain ⟨hp, hj⟩ := start_iv_j hG hW hV
  exact no_b12 hW (not_vt_b12 n hc) hp hj L

/-- **J-break (any `V`)**: a head step keeps `J W` unless its redex is a write `S a W I` with `K` in `a`. -/
theorem j_step_or_break {W t u : Term} (hs : hdS t = true) (h : step? t = some u) (hj : J W t) :
    J W u ∨ ∃ a r, t = on (S ⬝ a ⬝ W ⬝ I) r ∧ hK a = true := by
  have hs' : GrowthWall.hd t = S := GrowthWall.hdS_hd hs
  obtain ⟨x, g, s, r0, hargs, _⟩ := GrowthWall.step_S h hs'
  by_cases hb : g = W ∧ s = I ∧ hK x = true
  · refine .inr ⟨x, r0, ?_, hb.2.2⟩
    rw [← GrowthWall.on_hd_args t, hs', hargs, hb.1, hb.2.1]; rfl
  · refine .inl ?_
    intro F hO
    obtain ⟨a, b, c, r, ht, hc⟩ := Adjacency.occ_step hs h hO
    have hQ : Occ (S ⬝ a ⬝ b ⬝ c) t := by rw [ht]; exact Adjacency.occ_self_on (S ⬝ a ⬝ b ⬝ c) r
    rcases hc with hold | e | e | ⟨r₁, r₂, er, e⟩
    · exact hj F hold
    · injection e with e1 e2; subst e1; rw [← e2] at hQ
      have := hj (S ⬝ a ⬝ F) hQ
      simp only [hK_app, Bool.or_eq_false_iff] at this; exact this.2
    · injection e with e1 e2; subst e1; rw [← e2] at hQ
      have := hj (S ⬝ F ⬝ b) hQ
      simp only [hK_app, Bool.or_eq_false_iff] at this; exact this.1.2
    · rcases List.eq_nil_or_concat r₁ with rfl | ⟨r₀, z, rfl⟩
      · have e' : F ⬝ (W ⬝ I) = a ⬝ c ⬝ (b ⬝ c) := e
        injection e' with e1 e2
        injection e2 with e3 e4
        subst e1; subst e3; subst e4
        have ea : GrowthWall.args t = a :: W :: I :: r := by rw [ht, GrowthWall.args_on]; rfl
        rw [ea] at hargs
        injection hargs with ex hrest; injection hrest with eg hrest2; injection hrest2 with es _
        cases ha : hK a with
        | false => simp [hK_app, ha, hK]
        | true => exact (hb ⟨eg.symm, es.symm, ex ▸ ha⟩).elim
      · rw [List.concat_eq_append] at e er
        have e' : F ⬝ (W ⬝ I) = on (a ⬝ c ⬝ (b ⬝ c)) r₀ ⬝ z := by rw [e]; simp [List.foldl_append]
        injection e' with e1 e2; subst e1; subst e2
        have hOcc : Occ (on (S ⬝ a ⬝ b ⬝ c) r₀ ⬝ (W ⬝ I)) t := by
          have h1 := Adjacency.occ_prefix (S ⬝ a ⬝ b ⬝ c) (r₀ ++ [W ⬝ I]) r₂
          rw [ht, er]
          have e3 : on (S ⬝ a ⬝ b ⬝ c) (r₀ ++ [W ⬝ I]) = on (S ⬝ a ⬝ b ⬝ c) r₀ ⬝ (W ⬝ I) := by
            simp [List.foldl_append]
          rw [e3] at h1; exact h1
        have h0 := hj _ hOcc
        cases hF : hK (on (a ⬝ c ⬝ (b ⬝ c)) r₀) with
        | false => rfl
        | true => rw [on_mono hK hK_app r₀ _ _ (acbc_S hK_app a b c) hF] at h0; cases h0

/-- **Every block that writes the layer behind `x0` passes a tainted write** (any stored item, `E1` and `B1.3`
included): if `J W` holds at the start and a head run reaches a term violating `J W` (such as the block target
`G K V (W I) ⋯`), the run passes, strictly before its end and while `J W` still holds, through a term `S a W I ⋯` with `K` in `a`
(`K` stands for `x0` or `x2`). -/
theorem must_break {W : Term} : ∀ {n : Nat} {t v : Term}, Hd n t v → J W t → ¬ J W v →
    ∃ m w a r, m < n ∧ Hd m t w ∧ J W w ∧ w = on (S ⬝ a ⬝ W ⬝ I) r ∧ hK a = true := by
  intro n t v h
  induction h with
  | refl => exact fun hj hv => (hv hj).elim
  | step h1 h2 hrest ih =>
    intro hj hv
    rcases j_step_or_break h2 h1 hj with hj' | ⟨a, r, e, ha⟩
    · obtain ⟨m, w, a, r, hm, hw, hjw, e, ha⟩ := ih hj' hv
      exact ⟨m + 1, w, a, r, by omega, .step h1 h2 hw, hjw, e, ha⟩
    · exact ⟨0, _, a, r, Nat.succ_pos _, .refl _, hj, e, ha⟩

/-- The block target violates `J`: its node `(G ⬝ K ⬝ V) ⬝ (W ⬝ I)` has `K` in the function part. -/
theorem target_not_j (G V W : Term) (L : List Term) : ¬ J W (on (G ⬝ K ⬝ V ⬝ (W ⬝ I)) L) := fun hj => by
  have := hj (G ⬝ K ⬝ V) (Adjacency.occ_self_on _ L)
  simp [hK_app, hK] at this

/-- **Necessary condition from the block start** (every closed `G`, `W`, `V`, the doors E1 and B1.3 included): a run
from `G (W K) V I (K ⬝ K)` to the block target `G K V (W I)` followed by any items passes, strictly before its end,
through a write `S a W I ⋯` with `K` in `a`. -/
theorem break_from_start {G W V : Term} (hG : tb G = false) (hW : tb W = false) (hV : tb V = false) {n : Nat}
    (L : List Term) (h : Hd n (G ⬝ (W ⬝ K) ⬝ V ⬝ I ⬝ (K ⬝ K)) (on (G ⬝ K ⬝ V ⬝ (W ⬝ I)) L)) :
    ∃ m w a r, m < n ∧ Hd m (G ⬝ (W ⬝ K) ⬝ V ⬝ I ⬝ (K ⬝ K)) w ∧ w = on (S ⬝ a ⬝ W ⬝ I) r ∧ hK a = true := by
  obtain ⟨m, w, a, r, hm, hw, _, e, ha⟩ := must_break h (start_iv_j hG hW hV).2 (target_not_j G V W L)
  exact ⟨m, w, a, r, hm, hw, e, ha⟩

end StoredMaterial
