import Ski.EndlessBridge
open Term HnfS

/-!
# ProtectedTower: an input held under handles is never extended (Goal E, Design A, the law)

Design A of Goal E: the driver is the tower of leads `Zn (tw P n) w j` of `SlotRound` (one lead per round, each
carrying the round's text and a copy of the input), and the base `w` of that tower is the restart program, the
HOLE.  The restart lemma would be `EndlessBridge.FrameW P W c`.  This module proves that no `K`-free value
of the hole (in particular no pure-S value) gives it when the base `P` of the input is the inert atom `K`, and
names the invariant.

THE INVARIANT.  `wr t`: `t` is a WRAPPED TOWER over `K`: `K`, or `S t'`, or `T3 t'` with `t'` wrapped
(`T3 = S (S (S S))`; the unit of `PausedCounter` is `un P = T3 (S P)`, so `tw K n` is wrapped).  `jok t`: every
wrapped tower that occurs in `t` in ARGUMENT position is the argument of the bare `S` or of the bare `T3`.
In the formats of `SlotLaw` / `SlotRound` the input occurs only as `S (tw P m)` inside a handle `S (tw P m) a`,
inside a lead (`S (S (S U))`), or at the head.  `rs_ok` proves `jok` for the round states `RS K w n j p r` with
`w`, `r` free of `K`; other `SlotLaw` / `SlotRound` formats are not checked.

PROVED.  `step_inv`, `iter_inv`, `no_restart_iter` are about `Fuel.step?` / `Fuel.iter`, the head contraction
with the rules of `S`, `K` AND `I` (the control).  `hd_inv`, `no_taller`, `no_restart`, `no_frameW*` are stated
along `Hd`, which steps only `S`-headed terms (there `K` is inert).
* `step_inv`: one step from a `jok` term gives a `jok` term, and every wrapped tower that occurs in the result
  occurred before the step.  (A step `S y z x → y x (z x)` makes `x` the argument of `y` and of `z`, so `x` is
  not wrapped: `S y z` is neither `S` nor `T3`; and the new nodes `y x`, `z x`, `y x (z x)` are wrapped only if
  `x` is.)  `iter_inv`, `hd_inv`: the same along `Fuel.iter` and along `Hd`.
* `no_taller`: from a `jok` start in which the wrapped tower `u` does not occur, no term of the head run
  contains `u`.  NO wrapped tower is ever born: not a taller one, not a shorter one.
* `rs_ok`: the round state `RS K w n j p r` is `jok` and does not contain `tw K (n + 1)`, when `w` and `r` are
  free of `K`.
* `no_restart`: for every `K`-free `w` (in particular every pure-S `w`), every `K`-free rest, every `n`, `j`,
  `p`: no term reachable from `RS K w n j p r` by `Hd` contains `tw K (n + 1)`.  `no_restart_iter`: the same
  along `Fuel.iter` (rules of `S`, `K`, `I`).
* **`no_frameW_at`**: for every `K`-free `w` and every cycle `j`, the frame of that cycle fails, whatever the next
  continuation, lead count, made count, step count and rest.  The content is in the cycles `j ≥ 1`: there the
  proof goes from the round state (which holds the input in its leads) through `rounds_pump` and `no_restart`.
  At `j = 0` the frame start is `w ⬝ S (tw S 1)`, with no copy of the input, and the claim follows from
  `K`-freeness alone.
* **`no_frameW`**: for every family `W` of `K`-free terms and every `c`, `¬ FrameW K W c`; proved from cycle
  `j = 1` (a cycle with the input in the start).

WHERE THE LAW STOPS (the opening it leaves).
* The made count is NOT protected: it travels as the item `σ = S T`, an argument of the lead and of the
  continuation, so `jok` says nothing about it, and the lead does extend it (`un T = T3 σ`).  An input carried
  the same way (as an item `S U`, not inside a handle or a lead) is outside this law.  No such round is built here.
* The base must be the atom `K`.  For a closed pure-S base the wrapped towers are ordinary terms and can be born:
  with base `S` the input `tw S n` is a made tower.  For the exit form `FrameM` (the base `M` is the restart
  program and comes to the head) nothing is proved here.
* `wr` is syntactic: classes of terms that only behave like a taller tower (wrappers, S30 Def. 5) are not excluded.
Nothing about universality.
-/

namespace ProtectedTower
open PausedCounter (un tw)
open ParityStack (Hd)
open SteeredLoop (on)
open SlotRound (Zl Zn)
open EndlessBridge (RS FrameW rF)

/-- `T3 = S (S (S S))`, the head of the unit `un P = T3 (S P)`. -/
def T3 : Term := S ⬝ (S ⬝ (S ⬝ S))

/-- A wrapped tower over the atom `K`. -/
def wr : Term → Bool
  | K => true
  | f ⬝ a => (decide (f = S) || decide (f = T3)) && wr a
  | _ => false

/-- Every wrapped tower in argument position is the argument of the bare `S` or of the bare `T3`. -/
def jok : Term → Bool
  | f ⬝ a => jok f && jok a && (!wr a || decide (f = S) || decide (f = T3))
  | _ => true

/-- `u` occurs in `t`. -/
def sub (u : Term) : Term → Bool
  | f ⬝ a => decide (f ⬝ a = u) || sub u f || sub u a
  | t => decide (t = u)

theorem wr_app {f a : Term} (h : wr (f ⬝ a) = true) : (f = S ∨ f = T3) ∧ wr a = true := by
  have h' : ((decide (f = S) || decide (f = T3)) && wr a) = true := h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h'
  exact h'

theorem jok_app {f a : Term} (h : jok (f ⬝ a) = true) :
    jok f = true ∧ jok a = true ∧ (wr a = true → f = S ∨ f = T3) := by
  have h' : (jok f && jok a && (!wr a || decide (f = S) || decide (f = T3))) = true := h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h'
  refine ⟨h'.1.1, h'.1.2, fun hw => ?_⟩
  rcases h'.2 with (h1 | h1) | h1
  · rw [hw] at h1; cases h1
  · exact Or.inl h1
  · exact Or.inr h1

theorem jok_mk {f a : Term} (hf : jok f = true) (ha : jok a = true) (hw : wr a = false) : jok (f ⬝ a) = true := by
  show (jok f && jok a && (!wr a || decide (f = S) || decide (f = T3))) = true
  rw [hf, ha, hw]; rfl

theorem sub_app {u f a : Term} (h : sub u (f ⬝ a) = true) : f ⬝ a = u ∨ sub u f = true ∨ sub u a = true := by
  have h' : (decide (f ⬝ a = u) || sub u f || sub u a) = true := h
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h'
  rcases h' with (h1 | h1) | h1
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr h1)

theorem sub_left {u f : Term} (a : Term) (h : sub u f = true) : sub u (f ⬝ a) = true := by
  show (decide (f ⬝ a = u) || sub u f || sub u a) = true
  rw [h, Bool.or_true, Bool.true_or]

theorem sub_right {u a : Term} (f : Term) (h : sub u a = true) : sub u (f ⬝ a) = true := by
  show (decide (f ⬝ a = u) || sub u f || sub u a) = true
  rw [h, Bool.or_true]

theorem wr_app_false {f a : Term} (h : wr a = false) : wr (f ⬝ a) = false := by
  show ((decide (f = S) || decide (f = T3)) && wr a) = false
  rw [h, Bool.and_false]

theorem step4 (a b c d x t' : Term) (hf : step? (a ⬝ b ⬝ c ⬝ d) = none)
    (h : step? (a ⬝ b ⬝ c ⬝ d ⬝ x) = some t') : False := by
  rw [step?] at h
  · rw [hf] at h; cases h
  all_goals (intros; rename_i e; cases e)

/-- **One head step (rules of `S`, `K`, `I`) keeps `jok` and gives birth to no wrapped tower.** -/
theorem step_inv : ∀ {t t' : Term}, step? t = some t' → jok t = true →
    jok t' = true ∧ ∀ u, wr u = true → sub u t' = true → sub u t = true
  | f ⬝ x, t', h, hj => by
    obtain ⟨jf, jx, jw⟩ := jok_app hj
    cases hf : step? f with
    | some f' =>
      simp only [step?, hf, Option.some.injEq] at h; subst h
      obtain ⟨jf', hs⟩ := step_inv hf jf
      have hwx : wr x = false := by
        cases hx : wr x with
        | false => rfl
        | true =>
          rcases jw hx with e | e
          · rw [e] at hf; cases hf
          · rw [e] at hf; cases hf
      refine ⟨jok_mk jf' jx hwx, fun u hu hsu => ?_⟩
      rcases sub_app hsu with e | h1 | h1
      · rw [← e, wr_app_false hwx] at hu; cases hu
      · exact sub_left x (hs u hu h1)
      · exact sub_right f h1
    | none =>
      match f, hf, h, jf, jw with
      | I, _, h, _, _ =>
        simp only [step?, Option.some.injEq] at h; subst h
        exact ⟨jx, fun u _ hsu => sub_right I hsu⟩
      | K ⬝ y, hf, h, jf, _ =>
        simp only [step?, Option.some.injEq] at h; subst h
        exact ⟨(jok_app jf).2.1, fun u _ hsu => sub_left x (sub_right K hsu)⟩
      | S ⬝ y ⬝ z, hf, h, jf, jw =>
        simp only [step?, Option.some.injEq] at h; subst h
        obtain ⟨jsy, jz, _⟩ := jok_app jf
        obtain ⟨_, jy, _⟩ := jok_app jsy
        have hwx : wr x = false := by
          cases hx : wr x with
          | false => rfl
          | true =>
            rcases jw hx with e | e
            · cases e
            · cases e
        refine ⟨jok_mk (jok_mk jy jx hwx) (jok_mk jz jx hwx) (wr_app_false hwx), fun u hu hsu => ?_⟩
        rcases sub_app hsu with e | h1 | h1
        · rw [← e, wr_app_false (wr_app_false hwx)] at hu; cases hu
        · rcases sub_app h1 with e | h2 | h2
          · rw [← e, wr_app_false hwx] at hu; cases hu
          · exact sub_left x (sub_left z (sub_right S h2))
          · exact sub_right _ h2
        · rcases sub_app h1 with e | h2 | h2
          · rw [← e, wr_app_false hwx] at hu; cases hu
          · exact sub_left x (sub_right _ h2)
          · exact sub_right _ h2
      | S, _, h, _, _ | K, _, h, _, _ => simp [step?] at h
      | S ⬝ _, _, h, _, _ => simp [step?] at h
      | I ⬝ _, hf, _, _, _ => cases hf
      | K ⬝ _ ⬝ _, hf, _, _, _ => cases hf
      | I ⬝ _ ⬝ _, hf, _, _, _ => cases hf
      | _ ⬝ _ ⬝ _ ⬝ _, hf, h, _, _ =>
        exact (step4 _ _ _ _ _ _ hf h).elim
  | S, _, h, _ | K, _, h, _ | I, _, h, _ => by simp [step?] at h

theorem iter_inv : ∀ (n : Nat) {t t' : Term}, iter n t = some t' → jok t = true →
    jok t' = true ∧ ∀ u, wr u = true → sub u t' = true → sub u t = true
  | 0, t, t', h, hj => by
    simp only [iter, Option.some.injEq] at h; subst h
    exact ⟨hj, fun _ _ hs => hs⟩
  | n + 1, t, t', h, hj => by
    cases h1 : step? t with
    | none => simp [iter, h1] at h
    | some t₁ =>
      simp only [iter, h1, Option.bind_some] at h
      obtain ⟨j1, s1⟩ := step_inv h1 hj
      obtain ⟨j2, s2⟩ := iter_inv n h j1
      exact ⟨j2, fun u hu hs => s1 u hu (s2 u hu hs)⟩

theorem hd_inv {n : Nat} {t t' : Term} (h : Hd n t t') (hj : jok t = true) :
    jok t' = true ∧ ∀ u, wr u = true → sub u t' = true → sub u t = true :=
  iter_inv n h.iter.1 hj

/-- **No wrapped tower is born**: a wrapped tower absent from a `jok` start is absent from the whole head run. -/
theorem no_taller {n : Nat} {t t' u : Term} (h : Hd n t t') (hj : jok t = true) (hu : wr u = true)
    (h0 : sub u t = false) : sub u t' = false := by
  cases hs : sub u t' with
  | false => rfl
  | true => rw [(hd_inv h hj).2 u hu hs] at h0; cases h0

/-! ## Towers over `K` and `K`-free terms -/

/-- `K` does not occur. -/
def noK : Term → Bool
  | K => false
  | f ⬝ a => noK f && noK a
  | _ => true

theorem noK_app {f a : Term} (h : noK (f ⬝ a) = true) : noK f = true ∧ noK a = true := by
  have h' : (noK f && noK a) = true := h
  simp only [Bool.and_eq_true] at h'; exact h'

theorem wr_noK : ∀ {t : Term}, noK t = true → wr t = false
  | S, _ => rfl
  | I, _ => rfl
  | K, h => by cases h
  | f ⬝ a, h => wr_app_false (wr_noK (noK_app h).2)

theorem jok_noK : ∀ {t : Term}, noK t = true → jok t = true
  | S, _ => rfl
  | I, _ => rfl
  | K, _ => rfl
  | f ⬝ a, h => jok_mk (jok_noK (noK_app h).1) (jok_noK (noK_app h).2) (wr_noK (noK_app h).2)

theorem sub_noK {u : Term} (hu : wr u = true) : ∀ {t : Term}, noK t = true → sub u t = false
  | S, _ => by
    show decide (S = u) = false
    exact decide_eq_false (fun e => by rw [← e] at hu; cases hu)
  | I, _ => by
    show decide (I = u) = false
    exact decide_eq_false (fun e => by rw [← e] at hu; cases hu)
  | K, h => by cases h
  | f ⬝ a, h => by
    show (decide (f ⬝ a = u) || sub u f || sub u a) = false
    rw [sub_noK hu (noK_app h).1, sub_noK hu (noK_app h).2,
      decide_eq_false (fun e => by rw [← e, wr_noK h] at hu; cases hu)]
    rfl

theorem wr_tw : ∀ n, wr (tw K n) = true
  | 0 => rfl
  | n + 1 => by
    show ((decide (Launch.T3 = S) || decide (Launch.T3 = T3)) &&
      ((decide (S = S) || decide (S = T3)) && wr (tw K n))) = true
    rw [wr_tw n]; rfl

theorem jok_tw : ∀ n, jok (tw K n) = true
  | 0 => rfl
  | n + 1 => by
    show (jok Launch.T3 && (jok S && jok (tw K n) && (!wr (tw K n) || decide (S = S) || decide (S = T3))) &&
      (!wr (S ⬝ tw K n) || decide (Launch.T3 = S) || decide (Launch.T3 = T3))) = true
    rw [jok_tw n]
    have e : decide (Launch.T3 = T3) = true := decide_eq_true rfl
    rw [e]
    have e2 : jok Launch.T3 = true := rfl
    rw [e2]; simp [jok]

/-- Size, to separate towers of different heights. -/
def sz : Term → Nat
  | f ⬝ a => sz f + sz a + 1
  | _ => 0

theorem sub_sz {u : Term} : ∀ {t : Term}, sub u t = true → sz u ≤ sz t
  | S, h => by have e : S = u := of_decide_eq_true h; rw [← e]; exact Nat.le_refl _
  | K, h => by have e : K = u := of_decide_eq_true h; rw [← e]; exact Nat.le_refl _
  | I, h => by have e : I = u := of_decide_eq_true h; rw [← e]; exact Nat.le_refl _
  | f ⬝ a, h => by
    rcases sub_app h with e | h1 | h1
    · rw [← e]; exact Nat.le_refl _
    · have := sub_sz h1; show sz u ≤ sz f + sz a + 1; omega
    · have := sub_sz h1; show sz u ≤ sz f + sz a + 1; omega

theorem sz_tw_lt (n : Nat) : sz (tw K n) < sz (tw K (n + 1)) := by
  show sz (tw K n) < sz Launch.T3 + (sz S + sz (tw K n) + 1) + 1
  omega

theorem sub_tw_self (n : Nat) : sub (tw K (n + 1)) (tw K n) = false := by
  cases h : sub (tw K (n + 1)) (tw K n) with
  | false => rfl
  | true => have := sub_sz h; have := sz_tw_lt n; omega

/-! ## The round state is protected -/

theorem sub_app_false {u f a : Term} (hne : f ⬝ a ≠ u) (hf : sub u f = false) (ha : sub u a = false) :
    sub u (f ⬝ a) = false := by
  show (decide (f ⬝ a = u) || sub u f || sub u a) = false
  rw [hf, ha, decide_eq_false hne]; rfl

/-- A term that is `jok`, is not wrapped, and does not contain the taller tower. -/
def Ok (n : Nat) (t : Term) : Prop := jok t = true ∧ wr t = false ∧ sub (tw K (n + 1)) t = false

theorem ok_noK (n : Nat) {t : Term} (h : noK t = true) : Ok n t :=
  ⟨jok_noK h, wr_noK h, sub_noK (wr_tw (n + 1)) h⟩

/-- Application of `Ok` terms, when the result is not wrapped. -/
theorem ok_app {n : Nat} {f a : Term} (hf : Ok n f) (ha : Ok n a) : Ok n (f ⬝ a) :=
  ⟨jok_mk hf.1 ha.1 ha.2.1, wr_app_false ha.2.1,
    sub_app_false (fun e => by have := wr_tw (n + 1); rw [← e, wr_app_false ha.2.1] at this; cases this)
      hf.2.2 ha.2.2⟩

theorem ok_S (n : Nat) : Ok n S := ok_noK n rfl

/-- `S (S (S U))` with `U = tw K n`: the input inside a lead. -/
theorem ok_lead_core (n : Nat) (w : Term) (hw : Ok n w) : Ok n (S ⬝ (S ⬝ (S ⬝ tw K n)) ⬝ w) := by
  have hU := wr_tw n
  have w1 : wr (S ⬝ tw K n) = true := by
    show ((decide (S = S) || decide (S = T3)) && wr (tw K n)) = true
    rw [hU]; rfl
  have w2 : wr (S ⬝ (S ⬝ tw K n)) = true := by
    show ((decide (S = S) || decide (S = T3)) && wr (S ⬝ tw K n)) = true
    rw [w1]; rfl
  have j1 : jok (S ⬝ tw K n) = true := by
    show (jok S && jok (tw K n) && (!wr (tw K n) || decide (S = S) || decide (S = T3))) = true
    rw [jok_tw n]; simp [jok]
  have j2 : jok (S ⬝ (S ⬝ tw K n)) = true := by
    show (jok S && jok (S ⬝ tw K n) && (!wr (S ⬝ tw K n) || decide (S = S) || decide (S = T3))) = true
    rw [j1]; simp [jok]
  have j3 : jok (S ⬝ (S ⬝ (S ⬝ tw K n))) = true := by
    show (jok S && jok (S ⬝ (S ⬝ tw K n)) && (!wr (S ⬝ (S ⬝ tw K n)) || decide (S = S) || decide (S = T3))) = true
    rw [j2]; simp [jok]
  have big := sz_tw_lt n
  have s0 : sub (tw K (n + 1)) (tw K n) = false := sub_tw_self n
  have nS : sub (tw K (n + 1)) S = false := sub_noK (wr_tw (n + 1)) rfl
  have ne : ∀ {t : Term}, sz t ≠ sz (tw K (n + 1)) → t ≠ tw K (n + 1) := fun h e => h (by rw [e])
  have e1 : (S ⬝ tw K n) ≠ tw K (n + 1) := by
    intro e
    have e' : S ⬝ tw K n = Launch.T3 ⬝ (S ⬝ tw K n) := e
    injection e' with a _
    cases a
  have s1 : sub (tw K (n + 1)) (S ⬝ tw K n) = false := sub_app_false e1 nS s0
  have e2 : (S ⬝ (S ⬝ tw K n)) ≠ tw K (n + 1) := by
    intro e
    have e' : S ⬝ (S ⬝ tw K n) = Launch.T3 ⬝ (S ⬝ tw K n) := e
    injection e' with a _
    cases a
  have s2 : sub (tw K (n + 1)) (S ⬝ (S ⬝ tw K n)) = false := sub_app_false e2 nS s1
  have e3 : (S ⬝ (S ⬝ (S ⬝ tw K n))) ≠ tw K (n + 1) := by
    intro e
    have e' : S ⬝ (S ⬝ (S ⬝ tw K n)) = Launch.T3 ⬝ (S ⬝ tw K n) := e
    injection e' with a _
    cases a
  have s3 : sub (tw K (n + 1)) (S ⬝ (S ⬝ (S ⬝ tw K n))) = false := sub_app_false e3 nS s2
  refine ⟨jok_mk j3 hw.1 hw.2.1, wr_app_false hw.2.1, sub_app_false ?_ s3 hw.2.2⟩
  intro e
  have := wr_tw (n + 1)
  rw [← e, wr_app_false hw.2.1] at this; cases this

theorem ok_T3 (n : Nat) : Ok n SlotRound.T3 := ok_noK n rfl

/-- A lead over an `Ok` continuation is `Ok`. -/
theorem ok_Zl (n : Nat) (w : Term) (hw : Ok n w) : Ok n (Zl (tw K n) w) := by
  have c := ok_lead_core n w hw
  exact ok_app (ok_app (ok_S n) (ok_app (ok_S n) (ok_app (ok_app (ok_S n) (ok_app (ok_S n) c)) (ok_S n)))) (ok_T3 n)

theorem ok_Zn (n : Nat) (w : Term) (hw : Ok n w) : ∀ j, Ok n (Zn (tw K n) w j)
  | 0 => hw
  | j + 1 => ok_Zl n _ (ok_Zn n w hw j)

theorem noK_twS : ∀ p, noK (tw S p) = true
  | 0 => rfl
  | p + 1 => by
    show (noK Launch.T3 && (noK S && noK (tw S p))) = true
    rw [noK_twS p]; rfl

theorem ok_on {n : Nat} : ∀ (r : List Term) (t : Term), Ok n t → (∀ x ∈ r, Ok n x) → Ok n (on t r)
  | [], _, ht, _ => ht
  | a :: r, t, ht, hr =>
    ok_on r (t ⬝ a) (ok_app ht (hr a (List.mem_cons_self ..)))
      (fun x hx => hr x (List.mem_cons_of_mem _ hx))

/-- The round state over the marker `K` is protected and does not contain the taller input. -/
theorem rs_ok (w : Term) (n j p : Nat) (r : List Term) (hw : noK w = true) (hr : ∀ x ∈ r, noK x = true) :
    Ok n (RS K w n j p r) := by
  have hσ : Ok n (S ⬝ tw S p) := ok_noK n (by show (noK S && noK (tw S p)) = true; rw [noK_twS p]; rfl)
  exact ok_on r _ (ok_app (ok_Zn n w (ok_noK n hw) j) hσ) (fun x hx => ok_noK n (hr x hx))

/-- **No restart, any program.**  From the round state over the marker `K`, with a `K`-free continuation `w`
and a `K`-free rest, no term of the head run contains the input with one more unit. -/
theorem no_restart (w : Term) (n j p : Nat) (r : List Term) (hw : noK w = true) (hr : ∀ x ∈ r, noK x = true)
    {m : Nat} {t' : Term} (h : Hd m (RS K w n j p r) t') : sub (tw K (n + 1)) t' = false :=
  no_taller h (rs_ok w n j p r hw hr).1 (wr_tw (n + 1)) (rs_ok w n j p r hw hr).2.2

/-! ## The next state contains the taller input -/

theorem sub_refl (t : Term) : sub t t = true := by
  cases t with
  | S => exact decide_eq_true rfl
  | K => exact decide_eq_true rfl
  | I => exact decide_eq_true rfl
  | app f a =>
    show (decide (f ⬝ a = f ⬝ a) || sub (f ⬝ a) f || sub (f ⬝ a) a) = true
    rw [decide_eq_true rfl]; rfl

theorem sub_on {u : Term} : ∀ (r : List Term) {t : Term}, sub u t = true → sub u (on t r) = true
  | [], _, h => h
  | a :: r, t, h => sub_on r (t := t ⬝ a) (sub_left a h)

theorem sub_Zl (U w : Term) : sub U (Zl U w) = true :=
  sub_left _ (sub_right _ (sub_right _ (sub_left _ (sub_right _ (sub_right _ (sub_left _ (sub_right _
    (sub_right _ (sub_right _ (sub_refl U))))))))))

/-- A state with at least one lead contains its input. -/
theorem sub_RS (P w : Term) (n j p : Nat) (r : List Term) : sub (tw P n) (RS P w n (j + 1) p r) = true :=
  sub_on r (sub_left _ (sub_Zl (tw P n) (Zn (tw P n) w j)))

/-- **Design A, budget form, fails in every cycle, for every restart program**: no `K`-free `w` and no step
count take the end of the `j` rounds (last continuation `w` at the head) to a state with the input of `j + 4`
units and at least one lead, whatever its continuation, made count and rest. -/
theorem no_frameW_at (w w' : Term) (hw : noK w = true) (j j' p' c : Nat) (r' : List Term) :
    ¬ Hd c (RS K w (j + 3) 0 (1 + j * 1) (OrbitNest.pumpOut (rF K w (j + 3)) 1 j 1 []))
      (RS K w' (j + 4) (j' + 1) p' r') := by
  intro h
  have h1 := EndlessBridge.rounds_pump K w (j + 3) j 1 [] (Nat.le_refl 1) (by omega)
  have h2 := no_restart w (j + 3) j 1 [] hw (fun x hx => by cases hx) (h1.trans h)
  rw [sub_RS K w' (j + 4) j' p' r'] at h2
  cases h2

/-- **No `K`-free value of the hole gives the restart lemma** (input base the marker `K`; proved from cycle
`j = 1`, whose start holds the input): `FrameW K W c` fails for every
family `W` of `K`-free terms and every `c`. -/
theorem no_frameW (W : Nat → Term) (c : Nat → Nat) (hW : ∀ j, noK (W j) = true) : ¬ FrameW K W c := by
  intro hF
  obtain ⟨r', h⟩ := hF 1 []
  exact no_frameW_at (W 1) (W 2) (hW 1) 1 1 1 (c 1) r' h

/-- `no_restart` along the head run with the rules of `S`, `K` and `I` (`Fuel.iter`): the control. -/
theorem no_restart_iter (w : Term) (n j p : Nat) (r : List Term) (hw : noK w = true) (hr : ∀ x ∈ r, noK x = true)
    {m : Nat} {t' : Term} (h : iter m (RS K w n j p r) = some t') : sub (tw K (n + 1)) t' = false := by
  cases hs : sub (tw K (n + 1)) t' with
  | false => rfl
  | true =>
    have h0 := (rs_ok w n j p r hw hr).2.2
    rw [(iter_inv m h (rs_ok w n j p r hw hr).1).2 _ (wr_tw (n + 1)) hs] at h0
    cases h0

end ProtectedTower
