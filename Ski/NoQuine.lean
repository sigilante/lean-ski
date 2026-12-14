import Ski.Taint
import Ski.HeadRec
import Ski.Adjacency
import Ski.SlotRound
open Term HnfS

/-!
# NoQuine: a pure-S program run on opaque arguments is never re-born as an argument

Notes: `notes/UNIV-P4-FEEDBACK.md` §313.  Written during a review, integrated unchanged.

PROVED (S-rule head runs `Hd`; `K` and `I` are inert atoms; the taint is "contains `K` or `I`"):
* `never_arg`: let `w` be pure S; let the start `t0` be `Taint.Good` for that taint (in every spine the closed items
  form a prefix), let every pure subterm of `t0` be a subterm of `w`, and let `w` be no argument of `t0`.  Then `w` is an
  argument of no term of the head run from `t0`.  Proof: `Taint.good_hd` keeps the prefix property; every pure subterm
  of a reachable term descends by weak reduction from a subterm of `w` (`run`, `one`, `Der`); a birth of `w` as `b c`
  would give `s →⁺ C[s]` for a closed `s`, against `HeadRec.no_ground_loop` (Waldmann 2000, Cor. 17).
* `no_open_piece`: for every pure-S `w` and all `U`, `J`, `n`: `w (S K) I` does not reach `Zl U w` on `S K :: J`.
  So the open piece of `SlotRound` AS STATED THERE ("for every `σ = S T` and every `x`") is impossible for pure-S `w`:
  one instance with atoms refutes it.
* `hW_const`: the hypothesis `hW` of `FreeRound.loop_of_piece` fails for every CONSTANT pure-S family `W`.

WHAT THIS IS NOT.  Not "no quine" in general: the law is FALSE without its hypotheses (`S a S a → a a (S a)` gives
birth to `S a`: supplied closed parts must be excluded; `Predecessor.reassembly_example` is a different example: see AFTER REVIEW below).  It does not exclude the
piece that the loop actually needs: there the arguments are pure-S terms (`σ = S (tw S k)`, `x = S S Q`), which the
program may FIRE; only uniform solutions (runs that are images of the atom run) are excluded, and that transfer is by
hand [SUPERSEDED: see AFTER REVIEW below: "only uniform solutions are excluded" is NOT yet an argument; it needs a
two-atom substitution lemma and a preimage argument].  The hypothesis `hL` of `loop_of_L` and non-constant families `W_k` are open.  The library's loops do not
contradict it: `SelfWrite`'s code is STORED in the start (an old argument, copied), never born [SUPERSEDED: see AFTER REVIEW below: for `SelfWrite` the law's hypotheses simply fail; "copied, never born" is
a hand reading].  No claim about
universality.
AFTER REVIEW (§315; this block corrects the prose above where they differ).  `Good` for this taint says: no part
containing `K` or `I` is applied to a pure part (in a spine, a tainted head forces all entries tainted; otherwise the
pure entries come first).  The hypothesis on pure subterms counts those INSIDE the arguments too: the law covers
arguments whose pure parts already lie inside `w` (such as `S K`, `I`), not arguments like `K S`.  The conclusion is
about `w` as an ARGUMENT (any depth); `never_arg` alone says nothing about `w` in function position.  The proof uses
the prefix invariant, a descent invariant (`Der`: every pure subterm of a reachable term lies in a weak reduct of a
subterm of `w`) and `HeadRec.no_ground_loop`.  `no_open_piece` needs `w` pure (so `U` pure) and refutes the target
`Zl U w` on `σ :: J` by the instance `T = K`, `x = I`.  ADDED: `no_pure_birth` (under the same hypotheses no step builds
a new pure node containing `w`) and `no_step7` (the lead's step-7 state, where `w` occurs only applied, is not
reached either, for the same atom instance).  The counterexample without hypotheses is `S S S S → S S (S S)` (the
pure-parts hypothesis fails); `Predecessor.reassembly_example` is a different example.  "Only uniform solutions are
excluded" is NOT yet an argument: it needs a two-atom substitution lemma and a preimage argument.  For `SelfWrite` the
law's hypotheses simply fail (its code is an argument of the start); "copied, never born" is a hand reading.
-/

namespace NoQuine
open ParityReader (hdS)
open ParityStack (Hd)
open SteeredLoop (on)
open WriteCompare (Occ)
open Adjacency (AOcc)
open Taint (Good tb tb_app)

theorem lift {Q Q' : Term} (hq : WStep Q Q') : ∀ {v : Term}, HeadRec.Sub Q v → ∃ v', WStep v v' ∧ HeadRec.Sub Q' v' := by
  intro v h
  induction h with
  | refl => exact ⟨Q', hq, .refl⟩
  | left x _ ih => obtain ⟨v', h1, h2⟩ := ih; exact ⟨v' ⬝ x, .left x h1, .left x h2⟩
  | right f _ ih => obtain ⟨v', h1, h2⟩ := ih; exact ⟨f ⬝ v', .right f h1, .right f h2⟩

theorem occ_sub {a b : Term} (h : Occ a b) : HeadRec.Sub a b := by
  induction h with
  | refl => exact .refl
  | left x _ ih => exact .left x ih
  | right f _ ih => exact .right f ih

theorem wstep_on : ∀ (l : List Term) {X Y : Term}, WStep X Y → WStep (on X l) (on Y l)
  | [], _, _, h => h
  | y :: l, _, _, h => wstep_on l (.left y h)

theorem plus {s v v' : Term} (h : WSteps s v) (h' : WStep v v') : ∃ t', WStep s t' ∧ WSteps t' v' := by
  cases h with
  | refl => exact ⟨v', h', .refl _⟩
  | step h1 hs => exact ⟨_, h1, hs.trans (.single h')⟩

theorem tb_or (a b : Term) : tb (a ⬝ b) = false ↔ tb a = false ∧ tb b = false := by
  show (tb a || tb b) = false ↔ _
  exact Bool.or_eq_false_iff

theorem tb_on : ∀ (l : List Term) (X : Term), tb (on X l) = false ↔ (tb X = false ∧ ∀ y ∈ l, tb y = false)
  | [], X => by simp
  | y :: l, X => by
    show tb (on (X ⬝ y) l) = false ↔ _
    rw [tb_on l, tb_or]
    simp only [List.mem_cons, forall_eq_or_imp]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩

theorem tb_occ {s t : Term} (h : Occ s t) (ht : tb t = false) : tb s = false := by
  induction h with
  | refl => exact ht
  | left x _ ih => exact ih ((tb_or _ _).1 ht).1
  | right f _ ih => exact ih ((tb_or _ _).1 ht).2

theorem pure_of_tb : ∀ {t : Term}, tb t = false → PureS t
  | S, _ => .S
  | K, h => absurd h (by simp [tb])
  | I, h => absurd h (by simp [tb])
  | a ⬝ b, h => .app (pure_of_tb ((tb_or a b).1 h).1) (pure_of_tb ((tb_or a b).1 h).2)

theorem tb_of_pure : ∀ {t : Term}, PureS t → tb t = false
  | _, .S => rfl
  | _, .app hf hx => (tb_or _ _).2 ⟨tb_of_pure hf, tb_of_pure hx⟩

/-- `T` (a pure subterm of the run) comes from a subterm `s` of `w` by weak reduction. -/
def Der (w T : Term) : Prop := ∃ s v, Occ s w ∧ WSteps s v ∧ HeadRec.Sub T v

/-- In a `Good` term, a head redex whose third entry is clean is clean. -/
theorem redex_clean {a b c : Term} {r : List Term} (g : Good (fun t => tb t = true) (on S (a :: b :: c :: r)))
    (hc : tb c = false) : tb (S ⬝ a ⬝ b ⬝ c) = false := by
  have gQ : Good (fun t => tb t = true) (S ⬝ a ⬝ b ⬝ c) := Taint.good_head r _ g
  have hab : tb (S ⬝ a ⬝ b) = false := by
    cases e : tb (S ⬝ a ⬝ b) with
    | false => rfl
    | true => have h3 : tb c = true := gQ.2.2 e; rw [hc] at h3; cases h3
  exact (tb_or _ _).2 ⟨hab, hc⟩

theorem one {w u u' : Term} (hs : hdS u = true) (h : step? u = some u') (g : Good (fun t => tb t = true) u)
    (D : ∀ T, Occ T u → tb T = false → Der w T) : ∀ T, Occ T u' → tb T = false → Der w T := by
  intro T hT hc
  obtain ⟨a, b, c, r, ht, hcase⟩ := Adjacency.occ_step hs h hT
  subst ht
  have hQocc : Occ (S ⬝ a ⬝ b ⬝ c) (on S (a :: b :: c :: r)) := Adjacency.occ_self_on _ _
  rcases hcase with hold | rfl | rfl | ⟨r₁, r₂, er, rfl⟩
  · exact D T hold hc
  · have hQ := redex_clean g ((tb_or _ _).1 hc).2
    obtain ⟨s, v, h1, h2, h3⟩ := D _ hQocc hQ
    obtain ⟨v', h4, h5⟩ := lift (WStep.S a b c) h3
    exact ⟨s, v', h1, h2.trans (.single h4), HeadRec.Sub.trans (.right _ .refl) h5⟩
  · have hQ := redex_clean g ((tb_or _ _).1 hc).2
    obtain ⟨s, v, h1, h2, h3⟩ := D _ hQocc hQ
    obtain ⟨v', h4, h5⟩ := lift (WStep.S a b c) h3
    exact ⟨s, v', h1, h2.trans (.single h4), HeadRec.Sub.trans (.left _ .refl) h5⟩
  · obtain ⟨h0, hr⟩ := (tb_on r₁ _).1 hc
    have hc0 : tb c = false := ((tb_or _ _).1 ((tb_or _ _).1 h0).1).2
    have hQ := redex_clean g hc0
    have hQ' : tb (on (S ⬝ a ⬝ b ⬝ c) r₁) = false := (tb_on r₁ _).2 ⟨hQ, hr⟩
    have hocc : Occ (on (S ⬝ a ⬝ b ⬝ c) r₁) (on S (a :: b :: c :: r)) := by
      show Occ _ (on (S ⬝ a ⬝ b ⬝ c) r); rw [er]; exact Adjacency.occ_prefix _ r₁ r₂
    obtain ⟨s, v, h1, h2, h3⟩ := D _ hocc hQ'
    obtain ⟨v', h4, h5⟩ := lift (wstep_on r₁ (WStep.S a b c)) h3
    exact ⟨s, v', h1, h2.trans (.single h4), h5⟩

theorem run {w : Term} : ∀ {n : Nat} {t v : Term}, Hd n t v → Good (fun t => tb t = true) t →
    (∀ T, Occ T t → tb T = false → Der w T) →
    Good (fun t => tb t = true) v ∧ ∀ T, Occ T v → tb T = false → Der w T := by
  intro n t v h
  induction h with
  | refl _ => exact fun g D => ⟨g, D⟩
  | step h1 h2 _ ih => exact fun g D => ih (Taint.good_step tb_app h2 h1 g) (one h2 h1 g D)

/-- **NO REBIRTH (generic).**  `w` pure S; the start `t0` is `Good` for the taint "contains `K` or `I`" (closed items
form a prefix in every spine), every pure subterm of `t0` is a subterm of `w`, and `w` is no argument of `t0`.  Then `w`
is an argument of no term of the head run. -/
theorem never_arg {w t0 : Term} (g0 : Good (fun t => tb t = true) t0)
    (h0 : ∀ T, Occ T t0 → tb T = false → Occ T w) (hn : ¬ AOcc w t0) (hw : PureS w)
    {n : Nat} {v : Term} (h : Hd n t0 v) : ¬ AOcc w v := by
  intro hv
  obtain ⟨j, a, b, c, r, -, hx, hwe, -⟩ := Adjacency.born h hv hn
  subst hwe
  have D0 : ∀ T, Occ T t0 → tb T = false → Der (b ⬝ c) T :=
    fun T hT hc => ⟨T, T, h0 T hT hc, .refl _, .refl⟩
  obtain ⟨g, D⟩ := run hx g0 D0
  have hc : tb c = false := ((tb_or _ _).1 (tb_of_pure hw)).2
  have hQo : Occ (S ⬝ a ⬝ b ⬝ c) (on S (a :: b :: c :: r)) := Adjacency.occ_self_on (S ⬝ a ⬝ b ⬝ c) r
  obtain ⟨s, v, h1, h2, h3⟩ := D _ hQo (redex_clean g hc)
  obtain ⟨v', h4, h5⟩ := lift (WStep.S a b c) h3
  obtain ⟨t', h6, h7⟩ := plus h2 h4
  have hsv : HeadRec.Sub s v' :=
    HeadRec.Sub.trans (occ_sub h1) (HeadRec.Sub.trans (.right _ .refl) h5)
  exact HeadRec.no_ground_loop (pure_of_tb (tb_occ h1 (tb_of_pure hw))) h6 h7 hsv

theorem occ_S {w : Term} : PureS w → Occ S w
  | .S => .refl
  | .app hf _ => .left _ (occ_S hf)

theorem not_occ_app {f w : Term} (h : Occ (f ⬝ w) w) : False := by
  have := h.sz_le
  have h2 := TransferLoop.sz_pos f
  simp only [TransferLoop.sz] at this; omega

/-- THE OPEN PIECE AS STATED IN SlotRound's header IS IMPOSSIBLE (instance `T := K`, `x := I`). -/
theorem no_open_piece (U w : Term) (J : List Term) (hw : PureS w) {n : Nat} :
    ¬ Hd n (w ⬝ (S ⬝ K) ⬝ I) (on (SlotRound.Zl U w) (S ⬝ K :: J)) := by
  intro h
  have g0 : Good (fun t => tb t = true) (w ⬝ (S ⬝ K) ⬝ I) :=
    Taint.good_on [S ⬝ K, I] w (Taint.good_clean (tb_of_pure hw)) (by
      intro x hx; simp at hx
      rcases hx with rfl | rfl
      · exact ⟨⟨trivial, trivial, fun _ => rfl⟩, rfl⟩
      · exact ⟨trivial, rfl⟩)
  refine never_arg g0 ?_ ?_ hw h ?_
  · intro T hT hc
    rcases WriteCompare.Occ.app_inv hT with rfl | hT | hT
    · simp [tb] at hc
    · rcases WriteCompare.Occ.app_inv hT with rfl | hT | hT
      · simp [tb] at hc
      · exact hT
      · rcases WriteCompare.Occ.app_inv hT with rfl | hT | hT
        · simp [tb] at hc
        · cases hT; exact occ_S hw
        · cases hT; simp [tb] at hc
    · cases hT; simp [tb] at hc
  · rintro ⟨f, hf⟩
    rcases WriteCompare.Occ.app_inv hf with e | hf | hf
    · cases (Term.app.inj e).2; cases hw
    · rcases WriteCompare.Occ.app_inv hf with e | hf | hf
      · cases (Term.app.inj e).2; cases hw with | app h1 h2 => cases h2
      · exact not_occ_app hf
      · rcases WriteCompare.Occ.app_inv hf with e | hf | hf
        · cases (Term.app.inj e).2; cases hw
        · cases hf
        · cases hf
    · cases hf
  · refine Adjacency.aocc_of_occ ⟨S ⬝ (S ⬝ (S ⬝ U)), .refl⟩ ?_
    have hY : Occ (SlotRound.Yw U w) (SlotRound.Zl U w) := .left _ (.right _ (.right _ (.left _ (.right _ (.right _ .refl)))))
    exact WriteCompare.Occ.trans hY (Adjacency.occ_self_on (SlotRound.Zl U w) (S ⬝ K :: J))

/-- `loop_of_piece`'s hypothesis `hW` fails for every CONSTANT pure-S family. -/
theorem hW_const (M W : Term) (N : Nat) (hw : PureS W)
    (hW : ∀ k x r, 2 ≤ k → ∃ n y l, Hd n (on (W ⬝ x) r)
      (on (PausedCounter.tw M (N + 1)) (S ⬝ PausedCounter.tw S (k + 1) ⬝ W :: y :: l))) : False := by
  obtain ⟨n, y, l, h⟩ := hW 2 K [] (Nat.le_refl _)
  have g0 : Good (fun t => tb t = true) (W ⬝ K) :=
    ⟨Taint.good_clean (tb_of_pure hw), trivial, fun _ => rfl⟩
  refine never_arg g0 ?_ ?_ hw h ?_
  · intro T hT hc
    rcases WriteCompare.Occ.app_inv hT with rfl | hT | hT
    · simp [tb] at hc
    · exact hT
    · cases hT; simp [tb] at hc
  · rintro ⟨f, hf⟩
    rcases WriteCompare.Occ.app_inv hf with e | hf | hf
    · cases (Term.app.inj e).2; cases hw
    · exact not_occ_app hf
    · cases hf
  · exact Adjacency.aocc_of_occ ⟨_, .refl⟩ (Adjacency.occ_mem _ (List.mem_cons_self ..))

/-! ## Extension (second review, §315): no new pure node containing `w`; the lead's step-7 state -/

/-- Under never_arg's hypotheses: no step of the run builds a NEW pure node containing `w`. -/
theorem no_pure_birth {w t0 : Term} (g0 : Good (fun t => tb t = true) t0)
    (h0 : ∀ T, Occ T t0 → tb T = false → Occ T w) (hw : PureS w)
    {n : Nat} {a b c : Term} {r : List Term} (h : Hd n t0 (on S (a :: b :: c :: r))) (N : Term)
    (hN : N = b ⬝ c ∨ N = a ⬝ c ∨ ∃ r₁ r₂, r = r₁ ++ r₂ ∧ N = on (a ⬝ c ⬝ (b ⬝ c)) r₁)
    (hNp : tb N = false) (hwN : Occ w N) : False := by
  have D0 : ∀ T, Occ T t0 → tb T = false → NoQuine.Der w T :=
    fun T hT hc => ⟨T, T, h0 T hT hc, .refl _, .refl⟩
  obtain ⟨g, D⟩ := run h g0 D0
  have hQo : Occ (S ⬝ a ⬝ b ⬝ c) (on S (a :: b :: c :: r)) := Adjacency.occ_self_on (S ⬝ a ⬝ b ⬝ c) r
  have fin : ∀ s v', Occ s w → WStep s v' ∨ (∃ t', WStep s t' ∧ WSteps t' v') → HeadRec.Sub s v' → False := by
    intro s v' h1 hst hsv
    rcases hst with hst | ⟨t', h6, h7⟩
    · exact HeadRec.no_ground_loop (pure_of_tb (tb_occ h1 (tb_of_pure hw))) hst (.refl _) hsv
    · exact HeadRec.no_ground_loop (pure_of_tb (tb_occ h1 (tb_of_pure hw))) h6 h7 hsv
  rcases hN with rfl | rfl | ⟨r₁, r₂, er, rfl⟩
  · have hc : tb c = false := ((tb_or _ _).1 hNp).2
    obtain ⟨s, v, h1, h2, h3⟩ := D _ hQo (redex_clean g hc)
    obtain ⟨v', h4, h5⟩ := lift (WStep.S a b c) h3
    obtain ⟨t', h6, h7⟩ := plus h2 h4
    exact fin s v' h1 (.inr ⟨t', h6, h7⟩)
      (HeadRec.Sub.trans (occ_sub h1) (HeadRec.Sub.trans (occ_sub hwN) (HeadRec.Sub.trans (.right _ .refl) h5)))
  · have hc : tb c = false := ((tb_or _ _).1 hNp).2
    obtain ⟨s, v, h1, h2, h3⟩ := D _ hQo (redex_clean g hc)
    obtain ⟨v', h4, h5⟩ := lift (WStep.S a b c) h3
    obtain ⟨t', h6, h7⟩ := plus h2 h4
    exact fin s v' h1 (.inr ⟨t', h6, h7⟩)
      (HeadRec.Sub.trans (occ_sub h1) (HeadRec.Sub.trans (occ_sub hwN) (HeadRec.Sub.trans (.left _ .refl) h5)))
  · obtain ⟨h0', hr⟩ := (tb_on r₁ _).1 hNp
    have hc0 : tb c = false := ((tb_or _ _).1 ((tb_or _ _).1 h0').1).2
    have hQ := redex_clean g hc0
    have hQ' : tb (on (S ⬝ a ⬝ b ⬝ c) r₁) = false := (tb_on r₁ _).2 ⟨hQ, hr⟩
    have hocc : Occ (on (S ⬝ a ⬝ b ⬝ c) r₁) (on S (a :: b :: c :: r)) := by
      show Occ _ (on (S ⬝ a ⬝ b ⬝ c) r); rw [er]; exact Adjacency.occ_prefix _ r₁ r₂
    obtain ⟨s, v, h1, h2, h3⟩ := D _ hocc hQ'
    obtain ⟨v', h4, h5⟩ := lift (wstep_on r₁ (WStep.S a b c)) h3
    obtain ⟨t', h6, h7⟩ := plus h2 h4
    exact fin s v' h1 (.inr ⟨t', h6, h7⟩) (HeadRec.Sub.trans (occ_sub h1) (HeadRec.Sub.trans (occ_sub hwN) h5))

/-- The lead's STEP-7 state (T := K) is not reached from `w (S K) I` either. -/
theorem no_step7 (U w : Term) (J : List Term) (hw : PureS w) {n : Nat} :
    ¬ Hd n (w ⬝ (S ⬝ K) ⬝ I)
      (on U ([SlotRound.Vis w (PausedCounter.un K), w ⬝ (S ⬝ PausedCounter.un K) ⬝ SlotRound.Vis w (PausedCounter.un K),
        PausedCounter.un K ⬝ (S ⬝ PausedCounter.un K), S ⬝ K ⬝ PausedCounter.un K] ++ J)) := by
  intro h
  have g0 : Good (fun t => tb t = true) (w ⬝ (S ⬝ K) ⬝ I) :=
    Taint.good_on [S ⬝ K, I] w (Taint.good_clean (tb_of_pure hw)) (by
      intro x hx; simp at hx
      rcases hx with rfl | rfl
      · exact ⟨⟨trivial, trivial, fun _ => rfl⟩, rfl⟩
      · exact ⟨trivial, rfl⟩)
  have h0 : ∀ T, Occ T (w ⬝ (S ⬝ K) ⬝ I) → tb T = false → Occ T w := by
    intro T hT hc
    rcases WriteCompare.Occ.app_inv hT with rfl | hT | hT
    · simp [tb] at hc
    · rcases WriteCompare.Occ.app_inv hT with rfl | hT | hT
      · simp [tb] at hc
      · exact hT
      · rcases WriteCompare.Occ.app_inv hT with rfl | hT | hT
        · simp [tb] at hc
        · cases hT; exact occ_S hw
        · cases hT; simp [tb] at hc
    · cases hT; simp [tb] at hc
  have hn : ¬ AOcc w (w ⬝ (S ⬝ K) ⬝ I) := by
    rintro ⟨f, hf⟩
    rcases WriteCompare.Occ.app_inv hf with e | hf | hf
    · cases (Term.app.inj e).2; cases hw
    · rcases WriteCompare.Occ.app_inv hf with e | hf | hf
      · cases (Term.app.inj e).2; cases hw with | app h1 h2 => cases h2
      · exact not_occ_app hf
      · rcases WriteCompare.Occ.app_inv hf with e | hf | hf
        · cases (Term.app.inj e).2; cases hw
        · cases hf
        · cases hf
    · cases hf
  -- the tainted node p = w (S (un K)) occurs in the target, not in the start
  have hp : Occ (w ⬝ (S ⬝ PausedCounter.un K)) (on U ([SlotRound.Vis w (PausedCounter.un K),
      w ⬝ (S ⬝ PausedCounter.un K) ⬝ SlotRound.Vis w (PausedCounter.un K),
      PausedCounter.un K ⬝ (S ⬝ PausedCounter.un K), S ⬝ K ⬝ PausedCounter.un K] ++ J)) :=
    WriteCompare.Occ.trans (WriteCompare.Occ.left (SlotRound.Vis w (PausedCounter.un K)) .refl) (Adjacency.occ_mem _ (by simp))
  have hp0 : ¬ Occ (w ⬝ (S ⬝ PausedCounter.un K)) (w ⬝ (S ⬝ K) ⬝ I) := by
    intro hq
    have big : ∀ {x : Term}, Occ (w ⬝ x) w → False := fun {x} h => by
      have := h.sz_le
      have h2 := TransferLoop.sz_pos x
      simp only [TransferLoop.sz] at this; omega
    rcases WriteCompare.Occ.app_inv hq with e | hq | hq
    · cases e
    · rcases WriteCompare.Occ.app_inv hq with e | hq | hq
      · cases e
      · exact big hq
      · rcases WriteCompare.Occ.app_inv hq with e | hq | hq
        · cases e
        · cases hq
        · cases hq
    · cases hq
  obtain ⟨j, a, b, c, r, -, hx, hcase⟩ := Adjacency.made h hp hp0
  have nv := fun (hA : AOcc w (on S (a :: b :: c :: r))) => never_arg g0 h0 hn hw hx hA
  rcases hcase with e | e | ⟨r₁, r₂, er, e⟩
  · cases (Term.app.inj e).1
    exact nv ⟨S ⬝ a, Adjacency.occ_self_on _ (c :: r)⟩
  · cases (Term.app.inj e).1
    exact nv ⟨S, Adjacency.occ_self_on _ (b :: c :: r)⟩
  · rcases List.eq_nil_or_concat r₁ with rfl | ⟨r₁', z, rfl⟩
    · -- a c (b c) = w (S (un K)): then a c = w pure, so c pure, but b c = S (un K) gives c = un K tainted
      have e1 := Term.app.inj e
      have hwac : a ⬝ c = w := e1.1.symm
      have hbc : b ⬝ c = S ⬝ PausedCounter.un K := e1.2.symm
      cases (Term.app.inj hbc).2
      have := tb_of_pure hw
      rw [← hwac] at this
      have := ((tb_or _ _).1 this).2
      simp [PausedCounter.un, tb] at this
    · rw [List.concat_eq_append, show on (a ⬝ c ⬝ (b ⬝ c)) (r₁' ++ [z]) = on (a ⬝ c ⬝ (b ⬝ c)) r₁' ⬝ z from List.foldl_append] at e
      have e1 := (Term.app.inj e).1
      exact no_pure_birth g0 h0 hw hx _ (.inr (.inr ⟨r₁', [z] ++ r₂, by rw [er]; simp, rfl⟩))
        (by rw [← e1]; exact tb_of_pure hw) (by rw [← e1]; exact .refl)


/-! ## Opaque inputs in general (review of paper S34, §316) -/

theorem good_occ {p : Term} : ∀ {t : Term}, Occ p t → Good (fun t => tb t = true) t → Good (fun t => tb t = true) p := by
  intro t h g
  induction h with
  | refl => exact g
  | left x _ ih => exact ih g.1
  | right f _ ih => exact ih g.2.1

/-- General opaque-argument corollary (title claim), derived from never_arg. -/
theorem opaqueArgs (w : Term) (hw : PureS w) (xs : List Term)
    (hx : ∀ x ∈ xs, tb x = true ∧ Good (fun t => tb t = true) x ∧ ∀ T, Occ T x → tb T = false → Occ T w)
    {n : Nat} {v : Term} (h : Hd n (on w xs) v) : ¬ AOcc w v := by
  have hwp := NoQuine.tb_of_pure hw
  refine NoQuine.never_arg ?_ ?_ ?_ hw h
  · exact Taint.good_on xs w (Taint.good_clean hwp) (fun x hm => ⟨(hx x hm).2.1, (hx x hm).1⟩)
  · intro T hT hc
    rcases Adjacency.occ_on w xs hT with h1 | ⟨z, hz, h1⟩ | ⟨l₁, z, l₂, e, rfl⟩
    · exact h1
    · exact (hx z hz).2.2 T h1 hc
    · have hzt := (hx z (by rw [e]; simp)).1
      have := ((NoQuine.tb_or _ _).1 hc).2
      rw [hzt] at this; cases this
  · rintro ⟨f, hf⟩
    rcases Adjacency.occ_on w xs hf with h1 | ⟨z, hz, h1⟩ | ⟨l₁, z, l₂, e, e2⟩
    · exact NoQuine.not_occ_app h1
    · have g := good_occ h1 (hx z hz).2.1
      have hf0 : tb f = false := by
        cases e : tb f with
        | false => rfl
        | true => have h3 : tb w = true := g.2.2 e; rw [hwp] at h3; cases h3
      have := (hx z hz).2.2 _ h1 ((NoQuine.tb_or _ _).2 ⟨hf0, hwp⟩)
      exact NoQuine.not_occ_app this
    · have hz := (hx z (by rw [e]; simp)).1
      cases (Term.app.inj e2).2
      rw [hwp] at hz; cases hz


/-- The pure-parts hypothesis is needed also for tainted inputs: here `w = S S` becomes an argument after 3 steps. -/
theorem opaque_needed : Hd 3 (S ⬝ S ⬝ K ⬝ (S ⬝ S ⬝ S ⬝ S ⬝ K) ⬝ I)
    (S ⬝ S ⬝ (S ⬝ S) ⬝ K ⬝ I ⬝ (K ⬝ (S ⬝ S ⬝ S ⬝ S ⬝ K) ⬝ I)) := .of_runH rfl

/-- Without the pure-parts hypothesis: `S S` is born as an argument in one step from a pure start. -/
theorem pure_parts_needed : Hd 1 (S ⬝ S ⬝ S ⬝ S) (S ⬝ S ⬝ (S ⬝ S)) := .of_runH rfl

/-- Without the prefix condition: `S K` applied to `S`; `S S` is born as an argument. -/
theorem prefix_needed : Hd 1 (S ⬝ K ⬝ S ⬝ S) (K ⬝ S ⬝ (S ⬝ S)) := .of_runH rfl

end NoQuine

