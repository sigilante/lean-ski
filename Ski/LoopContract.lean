import Ski.ReloadRun
open Term HnfS

/-!
# The reload loop up to behaviour: contracts for pairs, stores and holders (UNIV-ROAD step 1)

Notes: `notes/UNIV-ROAD.md` (step 1); checks in `notes/checks/p4/contract/`.  The loop is `ReusedLoop`'s with the
reload of `ReloadBase`.  There the pairs form the inductive class `ReloadBase.Lq`, defined by exact shapes.  Here
the objects of the loop are described by runs that are SUFFICIENT for the loop; none of the contracts is claimed
to be necessary.

**The contracts** (`Go n a b`: `a` comes to `b` in `n` head steps, whatever follows `a`):
* `PairC Z g f s y q`: the pair `q` starts the round (`go`, `g` steps), hands every visitor that calls its first
  argument to the first side `y` (`first`, `f + κ` steps) and every visitor `cv w` to the second side `Z`
  (`second`, `s` steps).  `Lq.down` is a consequence (`PairC.down`).
* `StoreC n U F Y`: the first store `Y` answers every visitor `V` with `V (nn u) (F (nn u) (V (nn u)))` for some
  `u` with `U V u`.  At a base `u = J C V` (`base_store`); at a letter `u = J C G`, `G` a term that falls to the
  layer of `V` (`letter_store`, `LetU`).
* `HoldC k Y R H`: `H X →ᵏ X (Y X) (R X) ⋯` for every `X`.
* `HoldB k i R H`, weaker: `H X →ᵏ X A B ⋯` with `B →ⁱ R X ⋯`.  `HoldW k a i Y R H`: also `A →ᵃ Y X ⋯`.
* `WriteC F u R k j a i Y H`: the program `F`, on this `nn u` and this `R`, comes in `k` steps to `R H`, and `H`
  is a `HoldW` holder with first side `Y`.  A letter is such a program (`fm_write`), and so is the base program
  `cb Y`.  `BaseC` is the special case with `HoldC`, for all `u` and `R` at once (`BaseC.write`).

**Proved here.**
* Closure: `PairC.hl` (the first pair) and `PairC.rh`: the pair `rh q t H = T3 (oo q t) (S H)` for any `HoldW`
  holder `H`.  The round's new pair is of this form (`nw_rh`), so `PairC.nw` is a case of it.
* `reload_of_holdB`: `rr q t u ⬝ H` comes in `122 + 5 k + 2 i` steps to `q ⬝ zv (rh q t H)` if `HoldB k i (rr q t u) H`;
  `reload_of_hold` is the case `HoldC`, `reload_lit` the 147 steps of `ReloadBase.reload`.
* Neither `HoldC` nor `HoldB` is necessary for the reload: the holder `hl Y (S S R)` of `ReLoop.reload` reloads
  in 162 steps and meets neither, for any step counts (`reload_other`, `other_not_holdB`, `other_not_holdC`).
* `HoldC` has holders that are not literally `hl Y R`: `ss_hold`, `S (S S) (S (T3 Y)) R` with `k = 8`.  It is a wrapped
  `hl Y R`: on `X` it comes to `hl Y R X ⋯` in 3 steps (`ss_wrap`).
* `visit`: one visit to a store whose program meets `WriteC` at the actual reader `rr q t u`, for the `u` that the
  store can produce.  `zero` (a reload, by a program `C`) and `round` (a decrement, by the letter `fm y`) are both
  cases of it.  In `zero` the first side `Yf u R`, the holder and the step counts may depend on `u` and on the reader;
  in every literal instance here `Yf` is constant.
* `pass`: `m` rounds and a reload on a store chain `Chain C U m Y`, for all `m`.  It names the reloaded store,
  so that passes can be chained when that store is again the start of a chain.  `two_passes`: this happens twice for literal
  stores with nested base programs.  `endless_inv`: if an invariant of the calls that occur is kept by every
  visit, there are runs of every length (`endless_of_chain` is a case).  Its hypothesis is a sufficient form of the
  missing component (UNIV-ROAD step 2), and no instance is known.
* Corollaries: `lq_pairC`, and `round_lq`, `zero_lq`, `pass_lq`: exactly the statements of `ReloadBase.round`,
  `ReloadBase.zero` and `ReloadRun.pass`; `chain_mus` (the literal stacks `mus (ba e C) m` are chains).

**What this is not.**
* Some literal pieces remain: the code `nn u` and the shape `V (nn u) (F (nn u) (V (nn u)))` in `StoreC`; the
  term `R` in the holder contracts, where `R X` is an item in `HoldC` and the literal end of a run in `HoldB`;
  the visitors `rd o`, `vk qf o`, `cv w` and the sides `y V`, `Z (cv w)` in `PairC`; the reader `rr q t u`.
* `pass` gives only the end of the run and that a step count exists; the count is not computed (it is
  in `pass_lq`, for literal stores).
* No lazy holder that keeps a store is built (`LazyHolder`: a law on inert `u`, `R`, and what firing `u` allows).
* No fixed point, no endless run (only the conditional `endless_inv` and `endless_of_chain`), nothing about universality.
-/

namespace LoopContract
open OpenLetter hiding G
open OwnRacer hiding G
open S10 ParityReader ParityStack SteeredLoop RaceRound SelfStop SameCopy
open PushPop hiding rd
open Launch hiding push_rule read_top decides wd
open TruePop hiding rest_rule
open StackTable (mu fm mu_write)
open MuPair (mus nu_mus)
open FirstReader (Pk pk_vb hl re vk)
open LastingPair (cv cv_picks)
open ReusedLoop (cl zv qf rd oo call holder nw again)
open ReLoop (rr)
open ReloadBase (cb cb_rule rq Lq gq fq)
open ReloadRun (ps)

/-! ## Runs whatever follows -/

/-- `Go n a b`: `a` comes to `b` in `n` head steps, whatever follows `a`. -/
def Go (n : Nat) (a b : Term) : Prop := ∀ r, ∃ r', Hd n (on a r) (on b r')
theorem Go.trans {n m : Nat} {a b c : Term} (h : Go n a b) (h' : Go m b c) : Go (n + m) a c := fun r =>
  let ⟨r₁, h1⟩ := h r
  let ⟨r₂, h2⟩ := h' r₁
  ⟨r₂, h1.trans h2⟩
theorem Go.refl (a : Term) : Go 0 a a := fun r => ⟨r, .refl _⟩
theorem Go.cast {n m : Nat} {a b : Term} (h : Go n a b) (e : n = m) : Go m a b := e ▸ h
/-- Two more items after `a` change nothing. -/
theorem Go.two {n : Nat} {a b : Term} (h : Go n a b) (x y : Term) : Go n (a ⬝ x ⬝ y) b := fun r => h (x :: y :: r)
theorem go_of {n : Nat} {a b : Term} (h : ∃ l, Hd n a (on b l)) : Go n a b := fun r =>
  let ⟨_, h⟩ := h
  ⟨_, over h r⟩

/-! ## The contracts -/

/-- **The pair contract**: enough for a round on the pair `q` (first side `y`, second side `Z`). -/
structure PairC (Z : Term) (g f s : Nat) (y q : Term) : Prop where
  go : ∀ o, Go g (q ⬝ (rd ⬝ o)) (o ⬝ vk qf o)
  first : ∀ {κ : Nat} {V : Term}, Pk κ V → Go (f + κ) (q ⬝ V) (y ⬝ V)
  second : ∀ w, Go s (q ⬝ cv w) (Z ⬝ cv w)

/-- **The store contract**: the first store `Y` answers every visitor `V` with a code `nn u`, `U V u`, and `F`. -/
def StoreC (n : Nat) (U : Term → Term → Prop) (F Y : Term) : Prop :=
  ∀ V r, ∃ u r', U V u ∧ Hd n (on (Y ⬝ V) r) (on (V ⬝ nn u ⬝ (F ⬝ nn u ⬝ (V ⬝ nn u))) r')

/-- **The holder contract**: `H` hands every term `X` the pair `(Y X) (R X)`, other items after them. -/
def HoldC (k : Nat) (Y R H : Term) : Prop :=
  ∀ X, ∃ l, Hd k (H ⬝ X) (on (X ⬝ (Y ⬝ X) ⬝ (R ⬝ X)) l)

/-- **The weaker holder contract**: the second item only comes to `R X`; nothing is asked of the first. -/
def HoldB (k i : Nat) (R H : Term) : Prop :=
  ∀ X, ∃ A B l, Hd k (H ⬝ X) (on (X ⬝ A ⬝ B) l) ∧ Go i B (R ⬝ X)

/-- `HoldB`, where the first item comes to `Y X`: enough for a pair with first side `Y`. -/
def HoldW (k a i : Nat) (Y R H : Term) : Prop :=
  ∀ X, ∃ A B l, Hd k (H ⬝ X) (on (X ⬝ A ⬝ B) l) ∧ Go a A (Y ⬝ X) ∧ Go i B (R ⬝ X)

theorem HoldW.b {k a i : Nat} {Y R H : Term} (h : HoldW k a i Y R H) : HoldB k i R H := fun X =>
  let ⟨A, B, l, h1, _, h3⟩ := h X
  ⟨A, B, l, h1, h3⟩
theorem HoldC.w {k : Nat} {Y R H : Term} (h : HoldC k Y R H) : HoldW k 0 0 Y R H := fun X =>
  let ⟨l, h1⟩ := h X
  ⟨_, _, l, h1, .refl _, .refl _⟩

/-- **The program contract**, at one `u` and one `R`: `F` hands `R` the holder `H`, with first side `Y`. -/
def WriteC (F u R : Term) (k j a i : Nat) (Y H : Term) : Prop :=
  HoldW j a i Y R H ∧ Go k (F ⬝ nn u ⬝ R) (R ⬝ H)

/-- The special case for all `u` and `R` at once, with `HoldC`. -/
def BaseC (C : Term) (k j : Nat) (Y : Term → Term) (h : Term → Term → Term) : Prop :=
  ∀ u R, HoldC j (Y u) R (h u R) ∧ Go k (C ⬝ nn u ⬝ R) (R ⬝ h u R)
theorem BaseC.write {C : Term} {k j : Nat} {Y : Term → Term} {h : Term → Term → Term} (hC : BaseC C k j Y h)
    (u R : Term) : WriteC C u R k j 0 0 (Y u) (h u R) := ⟨(hC u R).1.w, (hC u R).2⟩

/-- The pair after a visit, for any holder `H`. -/
def rh (q t H : Term) : Term := T3 ⬝ oo q t ⬝ (S ⬝ H)
theorem rq_rh (q t u Y : Term) : rq q t u Y = rh q t (hl Y (rr q t u)) := rfl
theorem nw_rh (q t y u : Term) : nw q t y u = rh q t (hl y (nn u ⬝ rr q t u)) := rfl

/-! ## The literal objects meet the contracts -/

theorem hl_hold (Y R : Term) : HoldC 5 Y R (hl Y R) := fun _ => ⟨[_], .of_runH rfl⟩
/-- A holder that is not literally `hl Y R`; it is a wrapped `hl Y R` (`ss_wrap`). -/
theorem ss_hold (Y R : Term) : HoldC 8 Y R (S ⬝ (S ⬝ S) ⬝ (S ⬝ (T3 ⬝ Y)) ⬝ R) := fun _ => ⟨[_, _], .of_runH rfl⟩
theorem ss_wrap (Y R X : Term) : Go 3 (S ⬝ (S ⬝ S) ⬝ (S ⬝ (T3 ⬝ Y)) ⬝ R ⬝ X) (hl Y R ⬝ X) := go_of ⟨[_], .of_runH rfl⟩
theorem nn_go (u R X : Term) : Go 2 (nn u ⬝ R ⬝ X) (R ⬝ X) := go_of ⟨[_], .of_runH rfl⟩
/-- The holder of a letter: its second side is `nn u R`, which comes to `R`. -/
theorem hl_holdW (y u R : Term) : HoldW 5 0 2 y R (hl y (nn u ⬝ R)) := fun X =>
  let ⟨l, h⟩ := hl_hold y (nn u ⬝ R) X
  ⟨_, _, l, h, .refl _, nn_go u R X⟩
/-- **A letter is a program that writes a holder.** -/
theorem fm_write (y u R : Term) : WriteC (fm y) u R 8 5 0 2 y (hl y (nn u ⬝ R)) :=
  ⟨hl_holdW y u R, go_of ⟨[_, _, _], .of_runH rfl⟩⟩
theorem cb_base (Y : Term) : BaseC (cb Y) 4 5 (fun _ => Y) (fun _ R => hl Y R) :=
  fun u R => ⟨hl_hold Y R, fun r => cb_rule Y (nn u) R r⟩

/-- The `u` of a letter on `y`, `y` a number on a base with program `C`. -/
def LetU (C y : Term) (f : Nat) (V u : Term) : Prop := ∃ G q, Falls f G (ly (fm y) V q) ∧ u = J C ⬝ G
/-- `FirstReader.at_letter`, with its `u`. -/
theorem letter_store {e C y : Term} {w f : Nat} (h : Ln (ba e C) w f y) :
    StoreC (62 + w + f) (LetU C y f) (fm y) (mu y) := fun V r => by
  obtain ⟨q, r₁, h1⟩ := mu_write y V r
  obtain ⟨G, r₂, hG, h2⟩ := h _ V q r₁
  obtain ⟨r₃, h3⟩ := SameCopy.base_rule e C G r₂
  obtain ⟨x, r₄, h4⟩ := hG (J C ⬝ G) _ r₃
  obtain ⟨x1, x2, h5⟩ := ly_rule (fm y) V q (J C ⬝ G)
  exact ⟨_, x1 :: x2 :: x :: r₄, ⟨G, q, hG, rfl⟩,
    ((((h1.trans h2).trans h3).trans h4).trans (h5.apps (x :: r₄))).cast (by omega)⟩
theorem base_store (e C : Term) : StoreC 10 (fun V u => u = J C ⬝ V) C (ba e C) := fun V r =>
  let ⟨r', h⟩ := SameCopy.base_rule e C V r
  ⟨_, r', rfl, h⟩

/-! ## Holders are pairs, and the closure of the pairs -/

theorem rd_go (o a b : Term) : Go 38 (rd ⬝ o ⬝ a ⬝ b) (o ⬝ vk qf o) :=
  go_of ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩

/-- **A holder is a pair** whose second side is `R`. -/
theorem HoldW.pair {k a i : Nat} {Y R H : Term} (hH : HoldW k a i Y R H) :
    PairC R (k + 38) (k + a) (k + 5 + i) Y H where
  go o := by
    obtain ⟨A, B, l, h1, _, _⟩ := hH (rd ⬝ o)
    exact (go_of ⟨l, h1⟩).trans (rd_go o A B)
  first {κ V} hV := by
    obtain ⟨A, B, l, h1, h2, _⟩ := hH V
    exact (((go_of ⟨l, h1⟩).trans (fun r => hV A B r)).trans h2).cast (by omega)
  second w := by
    obtain ⟨A, B, l, h1, _, h3⟩ := hH (cv w)
    exact ((go_of ⟨l, h1⟩).trans (fun r => cv_picks w A B r)).trans h3

/-- The first pair. -/
theorem PairC.hl (Y Z : Term) : PairC Z 43 5 10 Y (hl Y Z) := (hl_hold Y Z).w.pair

theorem rh_shell (q t H X : Term) : Go 5 (rh q t H ⬝ X) (H ⬝ X) := go_of ⟨[_, _], .of_runH rfl⟩
theorem rr_holder (q t u w : Term) : Go 61 (rr q t u ⬝ cv w) (q ⬝ cv w) :=
  Go.trans (fun r => again (oo q t) u w r) (fun r => holder q t (cv w) r)

/-- **The new pair**, for any `HoldW` holder; only its second side uses the old pair. -/
theorem PairC.rh {Z y₀ q Y H : Term} {g f s k a i : Nat} (hq : PairC Z g f s y₀ q) {t u : Term}
    (hH : HoldW k a i Y (rr q t u) H) :
    PairC Z (5 + (k + 38)) (5 + (k + a)) (5 + (k + 5 + i) + 61 + s) Y (rh q t H) where
  go o := (rh_shell q t H _).trans (hH.pair.go o)
  first hV := ((rh_shell q t H _).trans (hH.pair.first hV)).cast (by omega)
  second w := (((rh_shell q t H _).trans (hH.pair.second w)).trans (rr_holder q t u w)).trans (hq.second w)

/-- The round's new pair. -/
theorem PairC.nw {Z y₀ q : Term} {g f s : Nat} (hq : PairC Z g f s y₀ q) (t y u : Term) :
    PairC Z 48 10 (78 + s) y (nw q t y u) := hq.rh (hl_holdW y u (rr q t u))

/-! ## The reload, from the holder contract -/

theorem rl_0 (q t u H : Term) : Go 12 (rr q t u ⬝ H) (H ⬝ (S ⬝ H)) := go_of ⟨[_, _, _, _, _], .of_runH rfl⟩
theorem rl_1 (H a b : Term) : Go 1 (S ⬝ H ⬝ a ⬝ b) (H ⬝ b) := go_of ⟨[a ⬝ b], .of_runH rfl⟩
theorem rl_2 (q t u H : Term) : Go 13 (rr q t u ⬝ (S ⬝ H)) (H ⬝ (S ⬝ S ⬝ qf ⬝ (T3 ⬝ oo q t) ⬝ (S ⬝ H))) :=
  go_of ⟨[_, _, _, _, _], .of_runH rfl⟩
theorem rl_3 (q t H : Term) : Go 7 (S ⬝ S ⬝ qf ⬝ (T3 ⬝ oo q t) ⬝ (S ⬝ H)) (H ⬝ (qf ⬝ (T3 ⬝ oo q t) ⬝ (S ⬝ H))) :=
  go_of ⟨[_, _], .of_runH rfl⟩
set_option maxRecDepth 8000 in
theorem rl_4 (q t H : Term) : Go 23 (qf ⬝ (T3 ⬝ oo q t) ⬝ (S ⬝ H)) (H ⬝ zv (rh q t H)) :=
  go_of ⟨[_, _, _, _, _, _, _, _, _], .of_runH rfl⟩

/-- **The reload up to behaviour**: the reader on any `HoldB` holder starts the next round, with the new pair
`rh q t H`.  The holder is called five times. -/
theorem reload_of_holdB {k i : Nat} {q t u H : Term} (hH : HoldB k i (rr q t u) H) :
    Go (122 + 5 * k + 2 * i) (rr q t u ⬝ H) (q ⬝ zv (rh q t H)) := by
  obtain ⟨A1, B1, l1, h1, g1⟩ := hH (S ⬝ H)
  obtain ⟨A2, B2, l2, h2, _⟩ := hH B1
  obtain ⟨A3, B3, l3, h3, _⟩ := hH (S ⬝ S ⬝ qf ⬝ (T3 ⬝ oo q t) ⬝ (S ⬝ H))
  obtain ⟨A4, B4, l4, h4, _⟩ := hH (qf ⬝ (T3 ⬝ oo q t) ⬝ (S ⬝ H))
  obtain ⟨A5, B5, l5, h5, g5⟩ := hH (zv (rh q t H))
  have c5 : Go 5 (zv (rh q t H) ⬝ A5 ⬝ B5) B5 := fun r => cv_picks _ _ _ r
  exact ((rl_0 q t u H).trans ((go_of ⟨l1, h1⟩).trans ((rl_1 H A1 B1).trans ((go_of ⟨l2, h2⟩).trans
    ((g1.two A2 B2).trans ((rl_2 q t u H).trans ((go_of ⟨l3, h3⟩).trans (((rl_3 q t H).two _ _).trans
    ((go_of ⟨l4, h4⟩).trans (((rl_4 q t H).two _ _).trans ((go_of ⟨l5, h5⟩).trans (c5.trans (g5.trans
    (rr_holder q t u _)))))))))))))).cast (by omega)

theorem reload_of_hold {k : Nat} {q t u Y H : Term} (hH : HoldC k Y (rr q t u) H) :
    Go (122 + 5 * k) (rr q t u ⬝ H) (q ⬝ zv (rh q t H)) := reload_of_holdB hH.w.b
theorem reload_lit (q t u Y : Term) (r : List Term) : ∃ r', Hd 147 (on (rr q t u ⬝ hl Y (rr q t u)) r)
    (on (q ⬝ zv (rq q t u Y)) r') := reload_of_hold (hl_hold Y (rr q t u)) r

/-! ## The holder contracts are not necessary -/

/-- `ReLoop.reload`: another holder that reloads. -/
theorem reload_other (q t u Y : Term) :
    Go 162 (rr q t u ⬝ hl Y (S ⬝ S ⬝ rr q t u)) (q ⬝ zv (rh q t (hl Y (S ⬝ S ⬝ rr q t u)))) :=
  fun r => ReLoop.reload q t u Y r
theorem other_not_holdB (k i : Nat) (q t u Y : Term) : ¬ HoldB k i (rr q t u) (hl Y (S ⬝ S ⬝ rr q t u)) := by
  intro h
  obtain ⟨A, B, l, h1, h2⟩ := h K
  have h3 : ∃ a, Hd 5 (hl Y (S ⬝ S ⬝ rr q t u) ⬝ K) (on (K ⬝ (Y ⬝ K) ⬝ (S ⬝ S ⬝ rr q t u ⬝ K)) [a]) :=
    ⟨_, .of_runH rfl⟩
  obtain ⟨a, h3⟩ := h3
  have e := (AddrStack.K_inj (AddrStack.hd_uniq h1 (by rw [AddrStack.hdS_on]; rfl) rfl h3)).2
  subst e
  obtain ⟨r', h4⟩ := h2 []
  have key : ∀ {v : Term}, (AddrStack.spine v []).length ≤ 3 → v ≠ on (rr q t u ⬝ K) r' := by
    intro v hv e
    rw [e, AddrStack.spine_on] at hv
    exact absurd hv (by simp [rr, vk, FirstReader.vb, T3, AddrStack.spine])
  generalize e : on (rr q t u ⬝ K) r' = v at h4
  cases h4 with
  | refl => exact key (v := S ⬝ S ⬝ rr q t u ⬝ K) (Nat.le_refl 3) e.symm
  | step s1 _ h5 =>
    cases s1
    cases h5 with
    | refl => exact key (v := S ⬝ K ⬝ (rr q t u ⬝ K)) (Nat.le_succ 2) e.symm
    | step s2 _ _ => cases s2
theorem other_not_holdC (k : Nat) (q t u Y Y' : Term) : ¬ HoldC k Y' (rr q t u) (hl Y (S ⬝ S ⬝ rr q t u)) :=
  fun h => other_not_holdB k 0 q t u Y h.w.b

/-! ## A visit to the first store, from the contracts -/

theorem PairC.down {Z y q : Term} {g f s : Nat} (h : PairC Z g f s y q) (t : Term) :
    Go (21 + g + f) (cl ⬝ zv q ⬝ t) (y ⬝ vk qf (oo q t)) :=
  (((Go.trans (fun r => call q t r) (h.go (oo q t))).trans (fun r => holder q t (vk qf (oo q t)) r)).trans
    (h.first (pk_vb _ : Pk 4 (vk qf (oo q t))))).cast (by omega)

/-- **A visit to the first store.**  The store fixes `u`; if its program `F` writes a holder at this `u` and at
the reader `rr q t u`, the second side gets the visitor of the new pair. -/
theorem visit {Z Y q F : Term} {U : Term → Term → Prop} {g f s n : Nat} (hq : PairC Z g f s Y q)
    (hY : StoreC n U F Y) (t : Term) (r : List Term) : ∃ u, U (vk qf (oo q t)) u ∧
    ∀ {k j a i : Nat} {Y' H : Term}, WriteC F u (rr q t u) k j a i Y' H →
      PairC Z (5 + (j + 38)) (5 + (j + a)) (5 + (j + 5 + i) + 61 + s) Y' (rh q t H) ∧
      ∃ r', Hd (155 + g + f + n + k + 5 * j + 2 * i + s) (on (cl ⬝ zv q ⬝ t) r) (on (Z ⬝ zv (rh q t H)) r') := by
  obtain ⟨r₁, h1⟩ := hq.down t r
  obtain ⟨u, r₂, hu, h2⟩ := hY (vk qf (oo q t)) r₁
  refine ⟨u, hu, fun {k j a i Y' H} hw => ⟨hq.rh hw.1, ?_⟩⟩
  obtain ⟨r₃, h3⟩ := EndOfPass.at_base qf (oo q t) F u (rr q t u) r₂
  obtain ⟨r₄, h4⟩ := hw.2 r₃
  obtain ⟨r₅, h5⟩ := reload_of_holdB hw.1.b r₄
  obtain ⟨r₆, h6⟩ := hq.second (S ⬝ rh q t H) r₅
  exact ⟨r₆, (((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).cast (by omega)⟩

/-- **A reload**: the program `C` is asked only at the reader `rr q t u` and at the `u` that the store can
produce; the new first side, the holder and the step counts may depend on `u` and on the reader. -/
theorem zero {Z Y q C : Term} {U : Term → Term → Prop} {g f s n : Nat} {k j a i : Term → Term → Nat}
    {Yf h : Term → Term → Term} (hq : PairC Z g f s Y q) (hY : StoreC n U C Y) (t : Term)
    (hC : ∀ u, U (vk qf (oo q t)) u → WriteC C u (rr q t u) (k u (rr q t u)) (j u (rr q t u)) (a u (rr q t u))
      (i u (rr q t u)) (Yf u (rr q t u)) (h u (rr q t u))) (r : List Term) :
    ∃ u r', U (vk qf (oo q t)) u ∧
    PairC Z (5 + (j u (rr q t u) + 38)) (5 + (j u (rr q t u) + a u (rr q t u)))
      (5 + (j u (rr q t u) + 5 + i u (rr q t u)) + 61 + s) (Yf u (rr q t u)) (rh q t (h u (rr q t u))) ∧
    Hd (155 + g + f + n + k u (rr q t u) + 5 * j u (rr q t u) + 2 * i u (rr q t u) + s)
      (on (cl ⬝ zv q ⬝ t) r) (on (Z ⬝ zv (rh q t (h u (rr q t u)))) r') := by
  obtain ⟨u, hu, hv⟩ := visit hq hY t r
  obtain ⟨hp, r', h1⟩ := hv (hC u hu)
  exact ⟨u, r', hu, hp, h1⟩

/-- **A decrement**: the visit to a store whose program is the letter `fm y`. -/
theorem round {Z Y q y : Term} {U : Term → Term → Prop} {g f s n : Nat} (hq : PairC Z g f s Y q)
    (hY : StoreC n U (fm y) Y) (t : Term) (r : List Term) : ∃ u r', U (vk qf (oo q t)) u ∧
    PairC Z 48 10 (78 + s) y (nw q t y u) ∧
    Hd (192 + g + f + n + s) (on (cl ⬝ zv q ⬝ t) r) (on (Z ⬝ zv (nw q t y u)) r') := by
  obtain ⟨u, hu, hv⟩ := visit hq hY t r
  obtain ⟨_, r', h1⟩ := hv (fm_write y u _)
  exact ⟨u, r', hu, hq.nw t y u, h1.cast (by omega)⟩

/-! ## A pass: the letters of a chain, then the reload -/

/-- `Chain C U m Y`: the first store `Y` has `m` letters above a store with program `C`.  A letter is any program
that writes, at the readers of the loop, a holder whose first side is a chain with one letter less. -/
def Chain (C : Term) (U : Term → Term → Prop) : Nat → Term → Prop
  | 0, Y => ∃ n, StoreC n U C Y
  | m + 1, Y => ∃ n U' F, StoreC n U' F Y ∧ ∀ q t u, U' (vk qf (oo q t)) u →
      ∃ k j a i y H, WriteC F u (rr q t u) k j a i y H ∧ Chain C U m y

theorem chain_mus (e C : Term) : ∀ m, Chain C (fun V u => u = J C ⬝ V) m (mus (ba e C) m)
  | 0 => ⟨_, base_store e C⟩
  | m + 1 => ⟨_, _, _, letter_store (nu_mus (ba e C) m).ln, fun _ _ u _ =>
      ⟨_, _, _, _, _, _, fm_write _ u _, chain_mus e C m⟩⟩

theorem front (D V : Term) (r : List Term) : Hd 1 (on (S ⬝ cl ⬝ D ⬝ V) r) (on (cl ⬝ V ⬝ (D ⬝ V)) r) :=
  (Hd.of_runH rfl : Hd 1 (S ⬝ cl ⬝ D ⬝ V) (cl ⬝ V ⬝ (D ⬝ V))).apps r

/-- **A pass**: with the program `cl` in front of the second store `D`, the `m` letters of a chain are taken
off one by one and then the program `C` reloads, for all `m`.  The first side of the new pair is the reloaded
store `Yf u R`, for the last reader `R = rr q₀ t₀ u`; if that store is a chain again, `pass` applies again.  Only
the end of the run is stated, and that a step count `N` exists.  The end is `S cl D` on the visitor; one more step
(`front`) is the next call of `cl`. -/
theorem pass {C D : Term} {U : Term → Term → Prop} {Yf h : Term → Term → Term}
    (hC : ∀ q t u, U (vk qf (oo q t)) u →
      ∃ k j a i, WriteC C u (rr q t u) k j a i (Yf u (rr q t u)) (h u (rr q t u))) :
    ∀ (m : Nat) {Y q : Term} {g f s : Nat}, Chain C U m Y → PairC (S ⬝ cl ⬝ D) g f s Y q → ∀ t r,
    ∃ q₀ t₀ u g' f' s' N r', U (vk qf (oo q₀ t₀)) u ∧
      PairC (S ⬝ cl ⬝ D) g' f' s' (Yf u (rr q₀ t₀ u)) (rh q₀ t₀ (h u (rr q₀ t₀ u))) ∧
      Hd N (on (cl ⬝ zv q ⬝ t) r) (on (S ⬝ cl ⬝ D ⬝ zv (rh q₀ t₀ (h u (rr q₀ t₀ u)))) r')
  | 0, _, q, _, _, _, ⟨_, hY⟩, hq, t, r => by
    obtain ⟨u, hu, hv⟩ := visit hq hY t r
    obtain ⟨_, _, _, _, hw⟩ := hC q t u hu
    obtain ⟨hp, r', h1⟩ := hv hw
    exact ⟨q, t, u, _, _, _, _, r', hu, hp, h1⟩
  | m + 1, _, q, _, _, _, ⟨_, _, _, hY, hc⟩, hq, t, r => by
    obtain ⟨u, hu, hv⟩ := visit hq hY t r
    obtain ⟨_, _, _, _, _, _, hw, hc'⟩ := hc q t u hu
    obtain ⟨hp, r₁, h1⟩ := hv hw
    obtain ⟨q₀, t₀, u', g', f', s', N, r', hu', hp', h2⟩ := pass hC m hc' hp _ r₁
    exact ⟨q₀, t₀, u', g', f', s', _, r', hu', hp', (h1.trans (front D _ r₁)).trans h2⟩

/-- **Two passes from literal parts**: the first pass reloads the store written in the outer base program, and
the second pass reads that store and reloads `Y`.  So the hypotheses of `pass` are met twice in one run. -/
theorem two_passes (e D Y : Term) (m m' : Nat) {q : Term} {g f s : Nat}
    (hq : PairC (S ⬝ cl ⬝ D) g f s (mus (ba e (cb (mus (ba e (cb Y)) m'))) m) q) (t : Term) (r : List Term) :
    ∃ q₁ N r', (∃ g f s, PairC (S ⬝ cl ⬝ D) g f s Y q₁) ∧
      Hd N (on (cl ⬝ zv q ⬝ t) r) (on (S ⬝ cl ⬝ D ⬝ zv q₁) r') := by
  obtain ⟨_, _, _, _, _, _, _, r₁, _, hp, h1⟩ := pass (D := D) (Yf := fun _ _ => mus (ba e (cb Y)) m')
    (h := fun _ R => hl _ R) (fun _ _ u _ => ⟨_, _, _, _, (cb_base _).write u _⟩) m (chain_mus e _ m) hq t r
  obtain ⟨_, _, _, _, _, _, _, r₂, _, hp', h2⟩ := pass (D := D) (Yf := fun _ _ => Y) (h := fun _ R => hl _ R)
    (fun _ _ u _ => ⟨_, _, _, _, (cb_base _).write u _⟩) m' (chain_mus e (cb Y) m') hp _ r₁
  exact ⟨_, _, r₂, ⟨_, _, _, hp'⟩, (h1.trans (front D _ r₁)).trans h2⟩

/-- **Conditional endless run, by an invariant of the calls that occur.**  `P Y q t` is any property of a call
`cl (zv q) t` whose pair has first side `Y`.  If at every such call `Y` answers as a store, its program writes a
holder for the `u` it can give, and the next call has the property again (`hP`), then the run from a call with `P`
has runs of every length.  A letter and a reload are treated alike, and the program may change from call to call.
`hP` is a sufficient form of the missing component (UNIV-ROAD step 2), and the one to aim at; no useful `P` is
known.  It is not necessary: `StoreC` and `HoldW` still ask for all visitors. -/
theorem endless_inv {D : Term} {P : Term → Term → Term → Prop}
    (hP : ∀ Y q t, P Y q t → ∃ n U F, StoreC n U F Y ∧ ∀ u, U (vk qf (oo q t)) u →
      ∃ k j a i Y' H, WriteC F u (rr q t u) k j a i Y' H ∧ P Y' (rh q t H) (D ⬝ zv (rh q t H))) :
    ∀ (n : Nat) {Y q t : Term} {g f s : Nat}, P Y q t → PairC (S ⬝ cl ⬝ D) g f s Y q → ∀ r,
    ∃ N s', n ≤ N ∧ Hd N (on (cl ⬝ zv q ⬝ t) r) s'
  | 0, _, _, _, _, _, _, _, _, _ => ⟨0, _, Nat.le_refl _, .refl _⟩
  | n + 1, _, _, t, _, _, _, hp, hq, r => by
    obtain ⟨_, _, _, hY, hw⟩ := hP _ _ _ hp
    obtain ⟨u, hu, hv⟩ := visit hq hY t r
    obtain ⟨_, _, _, _, _, _, hw, hp'⟩ := hw u hu
    obtain ⟨hq', r₁, h1⟩ := hv hw
    obtain ⟨_, s', hN, h2⟩ := endless_inv hP n hp' hq' r₁
    exact ⟨_, s', by omega, (h1.trans (front D _ r₁)).trans h2⟩

/-- The case of `endless_inv` with one program `C` and the invariant "`Y` is a chain over `C`": if every store that
`C` reloads is again a chain (`hY`), there are runs of every length.  `hC` and `hY` ask this for ALL `q` and `t`, not
only for the pairs of the run, so a loop may fail them and still be endless.  No `C` that meets both is known;
`two_passes` is not an instance, since its two programs differ. -/
theorem endless_of_chain {C D : Term} {U : Term → Term → Prop} {Yf h : Term → Term → Term}
    (hC : ∀ q t u, U (vk qf (oo q t)) u →
      ∃ k j a i, WriteC C u (rr q t u) k j a i (Yf u (rr q t u)) (h u (rr q t u)))
    (hY : ∀ q t u, U (vk qf (oo q t)) u → ∃ m, Chain C U m (Yf u (rr q t u)))
    (n : Nat) {m : Nat} {Y q : Term} {g f s : Nat} (hc : Chain C U m Y) (hq : PairC (S ⬝ cl ⬝ D) g f s Y q)
    (t : Term) (r : List Term) : ∃ N s', n ≤ N ∧ Hd N (on (cl ⬝ zv q ⬝ t) r) s' :=
  endless_inv (P := fun Y _ _ => ∃ m, Chain C U m Y) (fun Y q t ⟨m, hc⟩ => by
    cases m with
    | zero =>
      obtain ⟨n, hs⟩ := hc
      refine ⟨n, U, C, hs, fun u hu => ?_⟩
      obtain ⟨k, j, a, i, hw⟩ := hC q t u hu
      exact ⟨k, j, a, i, _, _, hw, hY q t u hu⟩
    | succ m =>
      obtain ⟨n, U', F, hs, hl⟩ := hc
      refine ⟨n, U', F, hs, fun u hu => ?_⟩
      obtain ⟨k, j, a, i, y, H, hw, hc'⟩ := hl q t u hu
      exact ⟨k, j, a, i, y, H, hw, m, hc'⟩) n ⟨m, hc⟩ hq r

/-! ## Corollaries: the literal loop of `ReloadBase` -/

/-- **Every pair of `Lq` meets the pair contract**, with the steps of `Lq`. -/
theorem lq_pairC {Z y q : Term} {c : Nat} {b : Bool} (h : Lq Z c b y q) : PairC Z (gq b) (fq b) (10 + c) y q := by
  induction h with
  | nil Y => exact PairC.hl Y Z
  | @cons c' b' y' q' t u _ ih =>
    have := ih.nw t y' u
    rw [show 10 + (c' + 78) = 78 + (10 + c') from by omega]
    exact this
  | @re c' b' y' q' t u Y _ ih =>
    have := ih.rh (hl_hold Y (rr q' t u)).w
    rw [show 10 + (c' + 76) = 5 + (5 + 5) + 61 + (10 + c') from by omega]
    exact this

/-- `ReloadBase.round`, through the contracts. -/
theorem round_lq {Z e C y q : Term} {c w f : Nat} {b : Bool} (hy : Ln (ba e C) w f y) (h : Lq Z c b (mu y) q)
    (t : Term) (r : List Term) : ∃ q' r', Lq Z (c + 78) false y q' ∧
    Hd (264 + w + f + c + gq b + fq b) (on (cl ⬝ zv q ⬝ t) r) (on (Z ⬝ zv q') r') := by
  obtain ⟨u, r', _, _, h1⟩ := round (lq_pairC h) (letter_store hy) t r
  exact ⟨_, r', .cons t u h, h1.cast (by omega)⟩

/-- `ReloadBase.zero`, through the contracts. -/
theorem zero_lq {Z e Y q : Term} {c : Nat} {b : Bool} (h : Lq Z c b (ba e (cb Y)) q) (t : Term) (r : List Term) :
    ∃ q' r', Lq Z (c + 76) false Y q' ∧
    Hd (204 + c + gq b + fq b) (on (cl ⬝ zv q ⬝ t) r) (on (Z ⬝ zv q') r') := by
  obtain ⟨u, r', _, _, h1⟩ := zero (k := fun _ _ => 4) (j := fun _ _ => 5)
    (a := fun _ _ => 0) (i := fun _ _ => 0) (Yf := fun _ _ => Y) (h := fun _ R => hl Y R) (lq_pairC h) (base_store e (cb Y)) t
    (fun u _ => (cb_base Y).write u _) r
  exact ⟨_, r', .re t u Y h, h1.cast (by omega)⟩

/-- `ReloadRun.pass`, through the contracts: the count `ps c b m`, the pair in `Lq`, the end at the call of `cl`. -/
theorem pass_lq (e D Y : Term) : ∀ (m c : Nat) (b : Bool) {q : Term}, Lq (S ⬝ cl ⬝ D) c b (mus (ba e (cb Y)) m) q →
    ∀ t r, ∃ q' t' r', Lq (S ⬝ cl ⬝ D) (c + 78 * m + 76) false Y q' ∧
      Hd (ps c b m) (on (cl ⬝ zv q ⬝ t) r) (on (cl ⬝ zv q' ⬝ t') r')
  | 0, _, _, _, h, t, r => by
    obtain ⟨q', r₁, hq, h1⟩ := zero_lq h t r
    exact ⟨q', _, r₁, hq, (h1.trans (front D _ r₁)).cast (by simp only [ps]; omega)⟩
  | m + 1, c, _, _, h, t, r => by
    obtain ⟨_, r₁, hq, h1⟩ := round_lq (nu_mus (ba e (cb Y)) m).ln h t r
    obtain ⟨q', t', r', hq', h2⟩ := pass_lq e D Y m (c + 78) false hq _ r₁
    exact ⟨q', t', r', by rw [show c + 78 * (m + 1) + 76 = c + 78 + 78 * m + 76 by omega]; exact hq',
      ((h1.trans (front D _ r₁)).trans h2).cast (by simp only [ps]; omega)⟩

end LoopContract
