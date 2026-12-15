import Ski.OrbitImage
open Term

/-!
# OrbitLaw: the driver always has a twin (context survival in checked `KCert` certificates)

Goal (B), outcome (i) for an explicit class.  `OrbitImage.VarLaw.src_ne_drv` says that a frame never refills a
mentioned slot from the consumed driver.  Here that law is followed around the cycle of phases.

DEFINITIONS.
* `Live c i j := j < k ∧ occ j (ph i).top ∧ hasVar (cx j)`: slot `j` is mentioned by phase `i`'s template and its
  context keeps the hole.
* `Carried c i γ β := ∃ j, Live c i j ∧ cx j = γ ∧ bs j = β`: the (context, base) pair `(γ, β)` is carried by a
  live slot of phase `i`.
* The class `LoneDriver c := ∀ i h, h < k → occ h (ph i).top → h ≠ drv i → ¬ (cx h = cx (drv i) ∧ bs h = bs (drv i))`:
  at every phase, no slot that the template mentions, other than the driver, has the driver's context and base.

PROVED (axioms `propext`, `Quot.sound` only), for every checked `KCert` `c` on every term `t` (pure-S or not):
* `src_live` (one frame): if slot `j` is live at phase `i + 1`, then `src j` is live at phase `i`, differs from
  `drv i`, and has the same context and base as `j`.
* `carried_const` (context survival): the set of (context, base) pairs carried by live slots is the same at every
  phase.
* `twin` (the driver has a twin): every live slot `j` of phase `i` has a live slot `j' ≠ drv i` of phase `i` with
  the same context and base.  For `j = drv i` this is the content: a live driver always has a second live slot of
  its own context and base beside it.
* `genuine_twin`: in a genuinely coupled phase (`GenuineCoupledAt c i j`) the next template mentions a slot
  `h ≠ drv'` with the context and base of `drv'`; `genuine_third_slot`: if the coupled slot's (context, base)
  differs from the driver's, `h` is a third slot (`h ≠ j`, `h ≠ drv'`).
* OUTCOME (i), class `LoneDriver`: `loneDriver_not_live` (in a checked lone-driver certificate no driver is live)
  and `loneDriver_not_genuine` (no checked lone-driver certificate on any term is `GenuineCoupled`).
* OUTCOME (i), two slots: `two_slot_genuine` (a genuinely coupled two-slot certificate has both slots of the same
  context and base) and `two_slot_not_genuine` (if the two slots differ in context or base, the certificate is
  not `GenuineCoupled`); `cblock_ctxs_not_genuine`: no certificate with `CBlock`'s two contexts `S (S [·]) S`,
  `S [·]` is `GenuineCoupled`.

WHY THE CLASSES ARE NATURAL.  `CBlock` couples by writing a slot `Y` whose context `S [·]` differs from the
driver's `S (S [·]) S`; any certificate built around such a block with the driver as the only slot of its context
is `LoneDriver`, and with two slots it is in the two-slot class.  The law says that such designs cannot close into
a checked cycle at all (when the driver is live): the next driver must be refilled from a live slot of its own
context, and the only one is the consumed driver.

NOT CLAIMED.  Nothing about certificates outside these classes: a checked certificate whose driver has a live twin
(for example a single-context certificate such as `Ex15.c15`) is not ruled out from genuine coupling, and none is
constructed.  The laws are about the certificate data and its open-run tests, not about orbit-level degree (see
`OrbitImage`, Wizard note O1), and nothing here concerns universality, any census class, or decidability.
-/

namespace OrbitImage.OrbitLaw
open StallLaw (Tm cl trun)
open MultiCounter
open OrbitImage.VarLaw (occ occ_subst occ_itrT_inv occ_cl occ_ton occ_subst_of occ_itrT occ_trun)
open OrbitImage.Genuine (GenuineCoupledAt GenuineCoupled)

/-- Every slot variable of the frame start comes from a non-driver slot that the template mentions. -/
theorem occ_frameStart_inv (c : KCert) (p : Phase) (l : Nat) (h : occ l (c.frameStart p) = true)
    (hl : l < c.k) : occ l p.top = true ∧ l ≠ p.drv := by
  obtain ⟨l', h1, h2⟩ := occ_subst l _ p.top h
  simp only [subK] at h2
  by_cases hl' : l' < c.k
  · rw [if_pos hl'] at h2
    have h3 := occ_itrT_inv l _ _ _ h2
    by_cases hd : l' = p.drv
    · rw [if_pos hd, occ_cl] at h3; exact absurd h3 Bool.false_ne_true
    · rw [if_neg hd] at h3
      simp only [occ, decide_eq_true_eq] at h3
      subst h3
      exact ⟨h1, hd⟩
  · rw [if_neg hl'] at h2
    by_cases hk : l' = c.k
    · rw [if_pos hk] at h2; simp only [occ, decide_eq_true_eq] at h2; omega
    · rw [if_neg hk] at h2; simp only [occ, decide_eq_true_eq] at h2; omega

/-- Slot `j` is LIVE at phase `i`: a slot, mentioned by phase `i`'s template, whose context keeps its hole. -/
def Live (c : KCert) (i j : Nat) : Prop :=
  j < c.k ∧ occ j (c.ph i).top = true ∧ OrbitImage.hasVar (c.cx j) = true

/-- **One frame**: a slot live at phase `i + 1` is copied from a slot live at phase `i`, other than the consumed
driver, with the same context and base. -/
theorem src_live (c : KCert) (i : Nat) (h : c.PhaseOk i) (j : Nat) (hl : Live c (i + 1) j) :
    Live c i ((c.ph i).srcAt j) ∧ (c.ph i).srcAt j ≠ (c.ph i).drv ∧
      c.cx ((c.ph i).srcAt j) = c.cx j ∧ c.bs ((c.ph i).srcAt j) = c.bs j := by
  obtain ⟨hj, ho, hv⟩ := hl
  have hs := h.2.2.2.2.2.2.2.1 j hj
  have h1 : occ ((c.ph i).srcAt j) (c.frameEnd (c.ph i) (c.ph (i + 1))) = true := by
    apply occ_ton
    apply occ_subst_of _ _ _ j ho
    simp only [subK, if_pos hj]
    exact occ_itrT _ _ _ hv (by simp [occ]) _
  have h2 := occ_trun _ h.2.2.2.2.2.1 h1
  obtain ⟨t1, t2⟩ := occ_frameStart_inv c _ _ h2 hs.1
  exact ⟨⟨hs.1, t1, by rw [hs.2.1]; exact hv⟩, t2, hs.2.1, hs.2.2⟩

/-- Following the copies back `n + 1` frames: a slot live at phase `i + n + 1` has an ancestor live at phase `i`,
other than `drv i`, with the same context and base. -/
theorem live_back (c : KCert) (h : ∀ i, c.PhaseOk i) (i : Nat) : ∀ (n j : Nat), Live c (i + n + 1) j →
    ∃ j', Live c i j' ∧ j' ≠ (c.ph i).drv ∧ c.cx j' = c.cx j ∧ c.bs j' = c.bs j
  | 0, j, hl => by
    have s := src_live c i (h i) j hl
    exact ⟨_, s.1, s.2.1, s.2.2.1, s.2.2.2⟩
  | n + 1, j, hl => by
    have s := src_live c (i + n + 1) (h _) j hl
    obtain ⟨j', a, b, e1, e2⟩ := live_back c h i n _ s.1
    exact ⟨j', a, b, e1.trans s.2.2.1, e2.trans s.2.2.2⟩

theorem ph_period (c : KCert) (i m : Nat) : c.ph (i + c.len * m) = c.ph i := by
  simp only [KCert.ph, Nat.add_mul_mod_self_left]

theorem live_period (c : KCert) (i m j : Nat) : Live c (i + c.len * m) j ↔ Live c i j := by
  simp only [Live, ph_period]

theorem len_pos {c : KCert} {t : Term} (hc : check c t = true) : 0 < c.len := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
  exact hc.1.1

/-- **The driver has a twin.**  In a checked certificate, every slot live at phase `i` has a live slot of phase
`i`, other than the driver `drv i`, with the same context and base.  (For `j ≠ drv i` take `j' = j`; the content
is the case `j = drv i`.) -/
theorem twin (c : KCert) {t : Term} (hc : check c t = true) (i j : Nat) (hl : Live c i j) :
    ∃ j', Live c i j' ∧ j' ≠ (c.ph i).drv ∧ c.cx j' = c.cx j ∧ c.bs j' = c.bs j := by
  have hlen := len_pos hc
  have e : i + (c.len - 1) + 1 = i + c.len * 1 := by rw [Nat.mul_one]; omega
  have hl' : Live c (i + (c.len - 1) + 1) j := by rw [e]; exact (live_period c i 1 j).2 hl
  exact live_back c (c.phaseOk_all hc) i (c.len - 1) j hl'

/-- The (context, base) pair `(γ, β)` is carried by a live slot of phase `i`. -/
def Carried (c : KCert) (i : Nat) (γ : Tm) (β : Term) : Prop :=
  ∃ j, Live c i j ∧ c.cx j = γ ∧ c.bs j = β

theorem carried_back (c : KCert) (h : ∀ i, c.PhaseOk i) (i : Nat) (γ : Tm) (β : Term) :
    ∀ n, Carried c (i + n) γ β → Carried c i γ β
  | 0, hc => hc
  | n + 1, ⟨j, hl, e1, e2⟩ => by
    have s := src_live c (i + n) (h _) j hl
    exact carried_back c h i γ β n ⟨_, s.1, s.2.2.1.trans e1, s.2.2.2.trans e2⟩

/-- **Context survival**: in a checked certificate the set of (context, base) pairs carried by live slots is the
same at every phase. -/
theorem carried_const (c : KCert) {t : Term} (hc : check c t = true) (i i' : Nat) (γ : Tm) (β : Term) :
    Carried c i γ β ↔ Carried c i' γ β := by
  have h := c.phaseOk_all hc
  have hlen := len_pos hc
  have key : ∀ a b, Carried c a γ β → Carried c b γ β := by
    intro a b ha
    have ha' : Carried c (a + c.len * b) γ β := by
      obtain ⟨j, hl, e1, e2⟩ := ha; exact ⟨j, (live_period c a b j).2 hl, e1, e2⟩
    have hb : b ≤ c.len * b := Nat.le_mul_of_pos_left b hlen
    have e : a + c.len * b = b + (a + c.len * b - b) := by omega
    rw [e] at ha'
    exact carried_back c h b γ β _ ha'
  exact ⟨key i i', key i' i⟩

/-! ## Consequences for genuine coupling -/

/-- **A genuinely coupled phase has a twin of the next driver**: the next template mentions a slot `h ≠ drv'`
with the context and base of `drv'`. -/
theorem genuine_twin (c : KCert) {t : Term} (hc : check c t = true) (i j : Nat) (hg : GenuineCoupledAt c i j) :
    ∃ h, h < c.k ∧ h ≠ (c.ph (i + 1)).drv ∧ occ h (c.ph (i + 1)).top = true ∧
      c.cx h = c.cx (c.ph (i + 1)).drv ∧ c.bs h = c.bs (c.ph (i + 1)).drv := by
  obtain ⟨_, _, _, hod, hnd⟩ := hg
  have hd := (c.phaseOk_all hc (i + 1)).1
  obtain ⟨h', ⟨a, b, _⟩, d, e1, e2⟩ := twin c hc (i + 1) _ ⟨hd, hod, hnd.1⟩
  exact ⟨h', a, d, b, e1, e2⟩

/-- **The third slot**: if the coupled slot's context or base differs from the next driver's, the next template
mentions a third slot, distinct from both, with the driver's context and base. -/
theorem genuine_third_slot (c : KCert) {t : Term} (hc : check c t = true) (i j : Nat) (hg : GenuineCoupledAt c i j)
    (hne : ¬ (c.cx j = c.cx (c.ph (i + 1)).drv ∧ c.bs j = c.bs (c.ph (i + 1)).drv)) :
    ∃ h, h < c.k ∧ h ≠ j ∧ h ≠ (c.ph (i + 1)).drv ∧ occ h (c.ph (i + 1)).top = true ∧
      c.cx h = c.cx (c.ph (i + 1)).drv ∧ c.bs h = c.bs (c.ph (i + 1)).drv := by
  obtain ⟨h, a, d, b, e1, e2⟩ := genuine_twin c hc i j hg
  refine ⟨h, a, ?_, d, b, e1, e2⟩
  intro hj; subst hj; exact hne ⟨e1, e2⟩

/-- The class of LONE-DRIVER certificates: at every phase, no slot that the template mentions, other than the
driver, has the driver's context and base. -/
def LoneDriver (c : KCert) : Prop :=
  ∀ i h, h < c.k → occ h (c.ph i).top = true → h ≠ (c.ph i).drv →
    ¬ (c.cx h = c.cx (c.ph i).drv ∧ c.bs h = c.bs (c.ph i).drv)

/-- **In a checked lone-driver certificate no driver is live**: no phase's template mentions its driver with a
hole-keeping context. -/
theorem loneDriver_not_live (c : KCert) {t : Term} (hc : check c t = true) (hL : LoneDriver c) (i : Nat) :
    ¬ Live c i (c.ph i).drv := by
  intro hl
  obtain ⟨h, ⟨a, b, _⟩, d, e1, e2⟩ := twin c hc i _ hl
  exact hL i h a b d ⟨e1, e2⟩

/-- **Outcome (i), lone drivers**: no checked lone-driver certificate, on any term, is genuinely coupled. -/
theorem loneDriver_not_genuine (c : KCert) (t : Term) (hL : LoneDriver c) : ¬ GenuineCoupled c t := by
  intro ⟨hc, i, j, _, hg⟩
  obtain ⟨h, a, d, b, e1, e2⟩ := genuine_twin c hc i j hg
  exact hL (i + 1) h a b d ⟨e1, e2⟩

/-- **Two slots**: a genuinely coupled two-slot certificate has both slots of the same context and base (the
coupled slot is the driver's twin). -/
theorem two_slot_genuine (c : KCert) {t : Term} (hc : check c t = true) (hk : c.k = 2) (i j : Nat) (hj : j < c.k)
    (hg : GenuineCoupledAt c i j) : c.cx j = c.cx (c.ph (i + 1)).drv ∧ c.bs j = c.bs (c.ph (i + 1)).drv := by
  obtain ⟨h, a, d, _, e1, e2⟩ := genuine_twin c hc i j hg
  have hjd := hg.1.1
  have hdk := (c.phaseOk_all hc (i + 1)).1
  have e : h = j := by omega
  subst e; exact ⟨e1, e2⟩

/-- **Outcome (i), two slots**: a two-slot certificate whose slots differ in context or base is never genuinely
coupled, on any term. -/
theorem two_slot_not_genuine (c : KCert) (t : Term) (hk : c.k = 2)
    (hd : ¬ (c.cx 0 = c.cx 1 ∧ c.bs 0 = c.bs 1)) : ¬ GenuineCoupled c t := by
  intro ⟨hc, i, j, hj, hg⟩
  have hjd := hg.1.1
  have hdk := (c.phaseOk_all hc (i + 1)).1
  obtain ⟨e1, e2⟩ := two_slot_genuine c hc hk i j hj hg
  rw [hk] at hj hdk
  match j, hj, (c.ph (i + 1)).drv, hdk, hjd, e1, e2 with
  | 0, _, 0, _, hjd, _, _ => exact hjd rfl
  | 0, _, 1, _, _, e1, e2 => exact hd ⟨e1, e2⟩
  | 1, _, 0, _, _, e1, e2 => exact hd ⟨e1.symm, e2.symm⟩
  | 1, _, 1, _, hjd, _, _ => exact hjd rfl

/-- **`CBlock`'s contexts cannot be genuinely coupled**: no certificate whose two slots carry `CBlock`'s contexts
`S (S [·]) S` and `S [·]` is genuinely coupled, whatever its bases, phases and term. -/
theorem cblock_ctxs_not_genuine (c : KCert) (t : Term) (hx : c.ctxs = OrbitImage.CBlock.cb.ctxs) :
    ¬ GenuineCoupled c t := by
  have hk : c.k = 2 := by simp only [KCert.k, hx]; rfl
  apply two_slot_not_genuine c t hk
  intro ⟨e, _⟩
  simp only [KCert.cx, hx] at e
  exact absurd e (by decide)

end OrbitImage.OrbitLaw
