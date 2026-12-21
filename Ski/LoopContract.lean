import Ski.ReloadBase
open Term HnfS

/-!
# The reload loop up to behaviour: contracts for pairs, stores and holders (UNIV-ROAD step 1)

Notes: `notes/UNIV-ROAD.md` (step 1); checks in `notes/checks/p4/contract/`.  The loop is `ReusedLoop`'s with the
reload of `ReloadBase`.  There the pairs form the inductive class `ReloadBase.Lq`, defined by exact shapes.  Here
every object of the loop is described by what the loop asks of it, by a run.

**The contracts** (all are run-level statements for all terms in the free places):
* `PairC Z g f s y q`: the pair `q` starts the round (`go`, `g` steps), hands every visitor that calls its first
  argument to the first side `y` (`first`, `f + κ` steps) and every visitor `cv w` to the second side `Z`
  (`second`, `s` steps).  These are the three fields of `Lq.go`, `Lq.first`, `Lq.second`; the fourth,
  `Lq.down`, is a consequence (`PairC.down`).
* `StoreC n F Y`: the first store `Y` answers every visitor `V` with `V (nn u) (F (nn u) (V (nn u)))` for some
  `u`.  `F = fm y` is a letter on `y` (`letter_store`), `F = C` is the base with program `C` (`base_store`).
* `HoldC k Y R H`: the holder `H` hands every term `X` the pair `(Y X) (R X)`:
  `H X →ᵏ X (Y X) (R X) ⋯`.  This one clause is all the reload asks of the holder (`reload_of_hold`).
* `BaseC C k j Y h`: the base program `C`, on `nn u` and `R`, comes in `k` steps to `R (h u R)`, a holder with
  first side `Y u`.

**Proved here.**
* Closure: `PairC.hl` (the first pair), `PairC.nw` (the round's new pair), `PairC.rh` (the reload's new pair
  `rh q t H = T3 (oo q t) (S H)` for ANY holder `H` meeting `HoldC`); `HoldC.pair` (a holder is a pair whose
  second side is `R`).
* `reload_of_hold`: on any `H` with `HoldC k Y (rr q t u) H`, the reader `rr q t u ⬝ H` comes in `122 + 5 k`
  steps to `q ⬝ zv (rh q t H)`.  The holder is called five times, on `S H`, `rr q t u (S H)`, two terms of the
  round reader and `zv (rh q t H)`; `Y` and what follows `R X` never reach the head.  For `hl Y R`, `k = 5`
  and the run is `ReloadBase.reload`'s 147 steps (`reload_lit`).
* `round`, `zero` from the contracts only (no `Lq` in their proofs); `pass`: `m` rounds and a reload on a
  store chain `Chain C m Y` (stores given by contract, letter by letter), for all `m`, steps not computed.
* Corollaries: `lq_pairC` (every pair of `Lq` meets `PairC` with the steps of `Lq`), `round_lq` and `zero_lq`
  (exactly the statements of `ReloadBase.round` and `ReloadBase.zero`, re-derived through the contracts),
  `chain_mus` (the literal stacks `mus (ba e C) m` are chains).

**What this is not.**
* `StoreC` keeps one syntactic piece: the letter's rest is `fm y` literally, because `ReusedLoop.back` runs
  `fm y` and builds the new pair `nw q t y u` from its text (with `fm y` opaque the run stops at step 12 with it
  at the head; `notes/checks/p4/contract/trace.lean`).  The first store itself, the pairs, the holder and the
  base program are behavioural.
* No lazy holder is built.  Whether a holder `y (nn u) R` meets `HoldC` is the decisive test of the plan; the
  obligation is exactly `y (nn u) R X ⋯ ↠ X (Y X) (R X) ⋯` for all `X` (with `y` opaque the run stops at once);
  no `y` that meets it is constructed here and no law excludes one.
* No fixed point, no endless run, nothing about universality.
-/

namespace LoopContract
open OpenLetter hiding G
open OwnRacer hiding G
open S10 ParityReader ParityStack SteeredLoop RaceRound SelfStop SameCopy
open PushPop hiding rd
open Launch hiding push_rule read_top decides wd
open TruePop hiding rest_rule
open StackTable (mu fm)
open MuPair (mus nu_mus)
open FirstReader (Pk pk_vb hl re vk at_letter)
open LastingPair (cv first_all hl_second cv_picks)
open ReusedLoop (cl zv qf rd oo call holder nw go_hl go_nw back nw_second again)
open ReLoop (rr)
open ReloadBase (cb cb_rule rq Lq gq fq)

/-! ## The contracts -/

/-- **The pair contract**: what a round asks of the pair `q` (first side `y`, second side `Z`). -/
structure PairC (Z : Term) (g f s : Nat) (y q : Term) : Prop where
  go : ∀ o r, ∃ r', Hd g (on (q ⬝ (rd ⬝ o)) r) (on (o ⬝ vk qf o) r')
  first : ∀ {κ : Nat} {V : Term}, Pk κ V → ∀ r, ∃ r', Hd (f + κ) (on (q ⬝ V) r) (on (y ⬝ V) r')
  second : ∀ w r, ∃ r', Hd s (on (q ⬝ cv w) r) (on (Z ⬝ cv w) r')

/-- **The store contract**: the first store `Y` answers every visitor with the code `nn u` and `F`. -/
def StoreC (n : Nat) (F Y : Term) : Prop :=
  ∀ V r, ∃ u r', Hd n (on (Y ⬝ V) r) (on (V ⬝ nn u ⬝ (F ⬝ nn u ⬝ (V ⬝ nn u))) r')

/-- **The holder contract**: `H` hands every term `X` the pair `(Y X) (R X)`, other items after them. -/
def HoldC (k : Nat) (Y R H : Term) : Prop :=
  ∀ X, ∃ l, Hd k (H ⬝ X) (on (X ⬝ (Y ⬝ X) ⬝ (R ⬝ X)) l)

/-- **The base-program contract**: on `nn u` and `R` the program hands `R` the holder `h u R`. -/
def BaseC (C : Term) (k j : Nat) (Y : Term → Term) (h : Term → Term → Term) : Prop :=
  ∀ u R, HoldC j (Y u) R (h u R) ∧ ∀ r, ∃ r', Hd k (on (C ⬝ nn u ⬝ R) r) (on (R ⬝ h u R) r')

/-- The pair after a reload, for any holder `H`. -/
def rh (q t H : Term) : Term := T3 ⬝ oo q t ⬝ (S ⬝ H)
theorem rq_rh (q t u Y : Term) : rq q t u Y = rh q t (hl Y (rr q t u)) := rfl

/-! ## The literal objects meet the contracts -/

theorem hl_hold (Y R : Term) : HoldC 5 Y R (hl Y R) := fun _ => ⟨[_], .of_runH rfl⟩
theorem letter_store {e C y : Term} {w f : Nat} (h : Ln (ba e C) w f y) : StoreC (62 + w + f) (fm y) (mu y) :=
  fun V r => at_letter h V r
theorem base_store (e C : Term) : StoreC 10 C (ba e C) := fun V r => ⟨_, SameCopy.base_rule e C V r⟩
theorem cb_base (Y : Term) : BaseC (cb Y) 4 5 (fun _ => Y) (fun _ R => hl Y R) :=
  fun u R => ⟨hl_hold Y R, fun r => cb_rule Y (nn u) R r⟩

/-! ## Holders are pairs -/

theorem rd_go (o a b : Term) : ∃ l, Hd 38 (rd ⬝ o ⬝ a ⬝ b) (on (o ⬝ vk qf o) l) :=
  ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩

/-- **A holder is a pair** whose second side is `R`. -/
theorem HoldC.pair {k : Nat} {Y R H : Term} (hH : HoldC k Y R H) : PairC R (k + 38) k (k + 5) Y H where
  go o r := by
    obtain ⟨l, h1⟩ := hH (rd ⬝ o)
    obtain ⟨l₂, h2⟩ := rd_go o (Y ⬝ (rd ⬝ o)) (R ⬝ (rd ⬝ o))
    exact ⟨_, (over h1 r).trans (over h2 (l ++ r))⟩
  first {κ V} hV r := by
    obtain ⟨l, h1⟩ := hH V
    obtain ⟨r', h2⟩ := hV (Y ⬝ V) (R ⬝ V) (l ++ r)
    exact ⟨r', (over h1 r).trans h2⟩
  second w r := by
    obtain ⟨l, h1⟩ := hH (cv w)
    obtain ⟨r', h2⟩ := cv_picks w (Y ⬝ cv w) (R ⬝ cv w) (l ++ r)
    exact ⟨r', (over h1 r).trans h2⟩

/-! ## Closure under the constructors of the loop -/

/-- The first pair. -/
theorem PairC.hl (Y Z : Term) : PairC Z 43 5 10 Y (hl Y Z) := (hl_hold Y Z).pair

/-- **The round's new pair**: only its second side uses the old pair, through its contract. -/
theorem PairC.nw {Z y₀ q : Term} {g f s : Nat} (hq : PairC Z g f s y₀ q) (t y u : Term) :
    PairC Z 48 10 (78 + s) y (nw q t y u) where
  go o r := go_nw q t y u o r
  first hV r := first_all hV _ _ _ r
  second w r := by
    obtain ⟨r₁, h1⟩ := nw_second q t y u w r
    obtain ⟨r₂, h2⟩ := hq.second w r₁
    exact ⟨r₂, h1.trans h2⟩

theorem rh_shell (q t H X : Term) : ∃ l, Hd 5 (rh q t H ⬝ X) (on (H ⬝ X) l) := ⟨[_, _], .of_runH rfl⟩
theorem rr_holder (q t u w : Term) (r : List Term) : ∃ r', Hd 61 (on (rr q t u ⬝ cv w) r) (on (q ⬝ cv w) r') := by
  obtain ⟨r₁, h1⟩ := again (oo q t) u w r
  obtain ⟨r₂, h2⟩ := holder q t (cv w) r₁
  exact ⟨r₂, h1.trans h2⟩

/-- **The reload's new pair**, for any holder that meets the holder contract. -/
theorem PairC.rh {Z y₀ q Y H : Term} {g f s k : Nat} (hq : PairC Z g f s y₀ q) {t u : Term}
    (hH : HoldC k Y (rr q t u) H) : PairC Z (5 + (k + 38)) (5 + k) (5 + (k + 5) + 61 + s) Y (rh q t H) where
  go o r := by
    obtain ⟨l, h1⟩ := rh_shell q t H (rd ⬝ o)
    obtain ⟨r', h2⟩ := hH.pair.go o (l ++ r)
    exact ⟨r', (over h1 r).trans h2⟩
  first {κ V} hV r := by
    obtain ⟨l, h1⟩ := rh_shell q t H V
    obtain ⟨r', h2⟩ := hH.pair.first hV (l ++ r)
    exact ⟨r', ((over h1 r).trans h2).cast (by omega)⟩
  second w r := by
    obtain ⟨l, h1⟩ := rh_shell q t H (cv w)
    obtain ⟨r₂, h2⟩ := hH.pair.second w (l ++ r)
    obtain ⟨r₃, h3⟩ := rr_holder q t u w r₂
    obtain ⟨r₄, h4⟩ := hq.second w r₃
    exact ⟨r₄, (((over h1 r).trans h2).trans h3).trans h4⟩

/-! ## The reload, from the holder contract alone -/

theorem rl_0 (q t u H : Term) : ∃ l, Hd 12 (rr q t u ⬝ H) (on (H ⬝ (S ⬝ H)) l) :=
  ⟨[_, _, _, _, _], .of_runH rfl⟩
theorem rl_1 (H a b : Term) : Hd 1 (S ⬝ H ⬝ a ⬝ b) (on (H ⬝ b) [a ⬝ b]) := .of_runH rfl
theorem rl_2 (q t u H : Term) : ∃ l, Hd 13 (rr q t u ⬝ (S ⬝ H))
    (on (H ⬝ (S ⬝ S ⬝ qf ⬝ (T3 ⬝ oo q t) ⬝ (S ⬝ H))) l) := ⟨[_, _, _, _, _], .of_runH rfl⟩
theorem rl_3 (q t H : Term) : ∃ l, Hd 7 (S ⬝ S ⬝ qf ⬝ (T3 ⬝ oo q t) ⬝ (S ⬝ H))
    (on (H ⬝ (qf ⬝ (T3 ⬝ oo q t) ⬝ (S ⬝ H))) l) := ⟨[_, _], .of_runH rfl⟩
set_option maxRecDepth 8000 in
theorem rl_4 (q t H : Term) : ∃ l, Hd 23 (qf ⬝ (T3 ⬝ oo q t) ⬝ (S ⬝ H)) (on (H ⬝ zv (rh q t H)) l) :=
  ⟨[_, _, _, _, _, _, _, _, _], .of_runH rfl⟩

/-- `Go n a b`: `a` comes to `b` in `n` head steps, whatever follows `a`. -/
def Go (n : Nat) (a b : Term) : Prop := ∀ r, ∃ r', Hd n (on a r) (on b r')
theorem Go.trans {n m : Nat} {a b c : Term} (h : Go n a b) (h' : Go m b c) : Go (n + m) a c := fun r =>
  let ⟨r₁, h1⟩ := h r
  let ⟨r₂, h2⟩ := h' r₁
  ⟨r₂, h1.trans h2⟩
theorem go_of {n : Nat} {a b : Term} (h : ∃ l, Hd n a (on b l)) : Go n a b := fun r =>
  let ⟨_, h⟩ := h
  ⟨_, over h r⟩
theorem go_of2 {n : Nat} {a b : Term} (h : ∃ l, Hd n a (on b l)) (x y : Term) : Go n (a ⬝ x ⬝ y) b := fun r =>
  let ⟨_, h⟩ := h
  ⟨_, over h (x :: y :: r)⟩

/-- **The reload up to behaviour**: the reader of the zero branch on any holder that meets the contract
starts the next round, with the new pair `rh q t H`.  The holder is called five times. -/
theorem reload_of_hold {k : Nat} {q t u Y H : Term} (hH : HoldC k Y (rr q t u) H) (r : List Term) :
    ∃ r', Hd (122 + 5 * k) (on (rr q t u ⬝ H) r) (on (q ⬝ zv (rh q t H)) r') := by
  have hc : ∀ X, Go k (H ⬝ X) (X ⬝ (Y ⬝ X) ⬝ (rr q t u ⬝ X)) := fun X => go_of (hH X)
  have h1 : ∀ a b, Go 1 (S ⬝ H ⬝ a ⬝ b) (H ⬝ b) := fun a b => go_of ⟨_, rl_1 H a b⟩
  have h5 : ∀ p, Go 5 (zv (rh q t H) ⬝ p ⬝ (rr q t u ⬝ zv (rh q t H))) (rr q t u ⬝ zv (rh q t H)) :=
    fun p r => cv_picks _ p _ r
  have h6 : Go 61 (rr q t u ⬝ zv (rh q t H)) (q ⬝ zv (rh q t H)) := fun r => rr_holder q t u _ r
  have := (go_of (rl_0 q t u H)).trans ((hc _).trans ((h1 _ _).trans ((hc _).trans ((go_of2 (rl_2 q t u H) _ _).trans
    ((hc _).trans ((go_of2 (rl_3 q t H) _ _).trans ((hc _).trans ((go_of2 (rl_4 q t H) _ _).trans
    ((hc _).trans ((h5 _).trans h6))))))))))
  obtain ⟨r', h⟩ := this r
  exact ⟨r', h.cast (by omega)⟩

theorem reload_lit (q t u Y : Term) (r : List Term) : ∃ r', Hd 147 (on (rr q t u ⬝ hl Y (rr q t u)) r)
    (on (q ⬝ zv (rq q t u Y)) r') := reload_of_hold (hl_hold Y (rr q t u)) r

/-! ## Round and reload from the contracts -/

theorem PairC.down {Z y q : Term} {g f s : Nat} (h : PairC Z g f s y q) (t : Term) (r : List Term) :
    ∃ r', Hd (21 + g + f) (on (cl ⬝ zv q ⬝ t) r) (on (y ⬝ vk qf (oo q t)) r') := by
  obtain ⟨r₁, h1⟩ := call q t r
  obtain ⟨r₂, h2⟩ := h.go (oo q t) r₁
  obtain ⟨r₃, h3⟩ := holder q t (vk qf (oo q t)) r₂
  obtain ⟨r₄, h4⟩ := h.first (pk_vb _ : Pk 4 (vk qf (oo q t))) r₃
  exact ⟨r₄, (((h1.trans h2).trans h3).trans h4).cast (by omega)⟩

/-- **A decrement, from the contracts**: a pair `q` whose first side is a letter on `y`. -/
theorem round {Z Y q y : Term} {g f s n : Nat} (hq : PairC Z g f s Y q) (hY : StoreC n (fm y) Y)
    (t : Term) (r : List Term) : ∃ u r', PairC Z 48 10 (78 + s) y (nw q t y u) ∧
    Hd (192 + g + f + n + s) (on (cl ⬝ zv q ⬝ t) r) (on (Z ⬝ zv (nw q t y u)) r') := by
  obtain ⟨r₁, h1⟩ := hq.down t r
  obtain ⟨u, r₂, h2⟩ := hY (vk qf (oo q t)) r₁
  obtain ⟨r₃, h3⟩ := back q t y u r₂
  obtain ⟨r₄, h4⟩ := hq.second (S ⬝ nw q t y u) r₃
  exact ⟨u, r₄, hq.nw t y u, (((h1.trans h2).trans h3).trans h4).cast (by omega)⟩

/-- **A reload, from the contracts**: a pair `q` whose first side is a base with a program that meets
`BaseC`. -/
theorem zero {Z Y q C : Term} {g f s n k j : Nat} {Yf : Term → Term} {h : Term → Term → Term}
    (hq : PairC Z g f s Y q) (hY : StoreC n C Y) (hC : BaseC C k j Yf h) (t : Term) (r : List Term) :
    ∃ u r', PairC Z (5 + (j + 38)) (5 + j) (5 + (j + 5) + 61 + s) (Yf u) (rh q t (h u (rr q t u))) ∧
    Hd (155 + g + f + n + k + 5 * j + s) (on (cl ⬝ zv q ⬝ t) r) (on (Z ⬝ zv (rh q t (h u (rr q t u)))) r') := by
  obtain ⟨r₁, h1⟩ := hq.down t r
  obtain ⟨u, r₂, h2⟩ := hY (vk qf (oo q t)) r₁
  obtain ⟨r₃, h3⟩ := EndOfPass.at_base qf (oo q t) C u (vk qf (oo q t) ⬝ nn u) r₂
  obtain ⟨hH, hk⟩ := hC u (rr q t u)
  obtain ⟨r₄, h4⟩ := hk r₃
  obtain ⟨r₅, h5⟩ := reload_of_hold hH r₄
  obtain ⟨r₆, h6⟩ := hq.second (S ⬝ rh q t (h u (rr q t u))) r₅
  exact ⟨u, r₆, hq.rh hH, (((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).cast (by omega)⟩

/-! ## A pass: letters of a chain, then the reload -/

/-- `Chain C m Y`: the first store `Y` has `m` letters (by contract) above a base with program `C`. -/
def Chain (C : Term) : Nat → Term → Prop
  | 0, Y => ∃ n, StoreC n C Y
  | m + 1, Y => ∃ n y, StoreC n (fm y) Y ∧ Chain C m y

theorem chain_mus (e C : Term) : ∀ m, Chain C m (mus (ba e C) m)
  | 0 => ⟨_, base_store e C⟩
  | m + 1 => ⟨_, _, letter_store (nu_mus (ba e C) m).ln, chain_mus e C m⟩

theorem front (D V : Term) (r : List Term) : Hd 1 (on (S ⬝ cl ⬝ D ⬝ V) r) (on (cl ⬝ V ⬝ (D ⬝ V)) r) :=
  (Hd.of_runH rfl : Hd 1 (S ⬝ cl ⬝ D ⬝ V) (cl ⬝ V ⬝ (D ⬝ V))).apps r

/-- **A pass**: with the program `cl` in front of the second store `D`, the `m` letters of a chain are taken
off one by one and then the base program reloads; the run comes back to the second side with a new pair, for
all `m`.  The steps are not computed here. -/
theorem pass {C D : Term} {k j : Nat} {Yf : Term → Term} {h : Term → Term → Term} (hC : BaseC C k j Yf h) :
    ∀ (m : Nat) {Y q : Term} {g f s : Nat}, Chain C m Y → PairC (S ⬝ cl ⬝ D) g f s Y q → ∀ t r,
    ∃ q' Y' g' f' s' N r', PairC (S ⬝ cl ⬝ D) g' f' s' Y' q' ∧
      Hd N (on (cl ⬝ zv q ⬝ t) r) (on (S ⬝ cl ⬝ D ⬝ zv q') r')
  | 0, _, _, _, _, _, ⟨_, hY⟩, hq, t, r => by
    obtain ⟨_, r', hp, h1⟩ := zero hq hY hC t r
    exact ⟨_, _, _, _, _, _, r', hp, h1⟩
  | m + 1, _, _, _, _, _, ⟨_, _, hY, hc⟩, hq, t, r => by
    obtain ⟨_, r₁, hp, h1⟩ := round hq hY t r
    obtain ⟨q', Y', g', f', s', N, r', hp', h2⟩ := pass hC m hc hp _ r₁
    exact ⟨q', Y', g', f', s', _, r', hp', (h1.trans (front D _ r₁)).trans h2⟩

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
    have := ih.rh (hl_hold Y (rr q' t u))
    rw [show 10 + (c' + 76) = 5 + (5 + 5) + 61 + (10 + c') from by omega]
    exact this

/-- `ReloadBase.round`, through the contracts. -/
theorem round_lq {Z e C y q : Term} {c w f : Nat} {b : Bool} (hy : Ln (ba e C) w f y) (h : Lq Z c b (mu y) q)
    (t : Term) (r : List Term) : ∃ q' r', Lq Z (c + 78) false y q' ∧
    Hd (264 + w + f + c + gq b + fq b) (on (cl ⬝ zv q ⬝ t) r) (on (Z ⬝ zv q') r') := by
  obtain ⟨u, r', _, h1⟩ := round (lq_pairC h) (letter_store hy) t r
  exact ⟨_, r', .cons t u h, h1.cast (by omega)⟩

/-- `ReloadBase.zero`, through the contracts. -/
theorem zero_lq {Z e Y q : Term} {c : Nat} {b : Bool} (h : Lq Z c b (ba e (cb Y)) q) (t : Term) (r : List Term) :
    ∃ q' r', Lq Z (c + 76) false Y q' ∧
    Hd (204 + c + gq b + fq b) (on (cl ⬝ zv q ⬝ t) r) (on (Z ⬝ zv q') r') := by
  obtain ⟨u, r', _, h1⟩ := zero (lq_pairC h) (base_store e (cb Y)) (cb_base Y) t r
  exact ⟨_, r', .re t u Y h, h1.cast (by omega)⟩

end LoopContract
