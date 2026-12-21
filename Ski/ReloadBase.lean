import Ski.ReLoop
open Term HnfS

/-!
# Goal Q, stage 2: the reload written into the zero branch (pairs, rules, one pass)

Notes: `notes/P3-ORBIT-ALGEBRA.md` (Goal Q).  The loop is `ReusedLoop`'s, with its program `cl` written once.

**Proved here** (by running the terms; every statement holds for all terms in its free places):
* `cb_rule`: the base program `cb Y`, 10 leaves plus `Y`, called by the reader of the round as the base of the
  first store is called (`Cz ⬝ n ⬝ R`), comes in 4 steps to `R ⬝ hl Y R`: the zero branch is handed `R`
  directly (`ReusedLoop.finish`), not through the second store.
* `reload`: `R = rr q t u` on the holder `hl Y R` (second side `R` itself, not `S S R` as in `ReLoop.reload`)
  starts the next round in 147 steps, with the new pair `rq q t u Y`.
* `Lq`: a class of pairs closed under the rounds (`nw`) AND the reload (`rq`), so the loop may be iterated
  through reloads; `Lq.first`, `Lq.second`, `Lq.go` with exact steps (`c` is the cost of the second side).
* `round`, `zero`: one decrement and one reload on `Lq` (`m` decrements and a reload, for all `m`: `ReloadRun.pass`).

**Not proved here.** The reload value `Y` is a term written into `cb Y`; a store whose base is `cb Y` cannot
hold itself, so each reload is written by another base program and a run has finitely many reloads (the
depth of the nesting, `ReloadRun`).  An endless run needs a base program `Cz` with
`Cz ⬝ n ⬝ R ↠ R ⬝ hl (mus (ba e Cz) m) R` (a fixed point); none is built.  The second store `D` is not used
for the reload.  Nothing about universality.
-/

namespace ReloadBase
open OpenLetter hiding G
open OwnRacer hiding G
open S10 ParityReader ParityStack SteeredLoop RaceRound SelfStop SameCopy
open PushPop hiding rd
open Launch hiding push_rule read_top decides wd
open TruePop hiding rest_rule
open StackTable (mu fm)
open FirstReader (Pk pk_vb hl re vk at_letter)
open LastingPair (cv first_all hl_second)
open ReusedLoop (cl zv qf rd oo call holder nw go_hl go_nw back nw_second)
open ReLoop (rr)

/-- **The base program of the reload**: it writes the holder `hl Y R` for the reader `R` it is handed. -/
def cb (Y : Term) : Term := S ⬝ (S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ (T3 ⬝ Y)))
theorem cb_size (Y : Term) : TransferLoop.sz (cb Y) = 10 + TransferLoop.sz Y := by
  simp only [cb, T3, TransferLoop.sz]; omega
theorem cb_rule (Y n R : Term) (r : List Term) : ∃ r', Hd 4 (on (cb Y ⬝ n ⬝ R) r) (on (R ⬝ hl Y R) r') := by
  have h : ∃ l, Hd 4 (cb Y ⬝ n ⬝ R) (on (R ⬝ hl Y R) l) := ⟨[_, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩

/-- The pair after a reload: first side `Y`; its second side leads back to `q`. -/
def rq (q t u Y : Term) : Term := T3 ⬝ oo q t ⬝ (S ⬝ hl Y (rr q t u))

set_option maxRecDepth 8000 in
/-- **The reload**: the reader of the zero branch on `hl Y R` starts the next round. -/
theorem reload (q t u Y : Term) (r : List Term) : ∃ r', Hd 147 (on (rr q t u ⬝ hl Y (rr q t u)) r)
    (on (q ⬝ zv (rq q t u Y)) r') := by
  have h : ∃ l, Hd 147 (rr q t u ⬝ hl Y (rr q t u)) (on (q ⬝ zv (rq q t u Y)) l) :=
    ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
set_option maxRecDepth 8000 in
theorem rq_second (q t u Y w : Term) (r : List Term) : ∃ r', Hd 76 (on (rq q t u Y ⬝ cv w) r) (on (q ⬝ cv w) r') := by
  have h : ∃ l, Hd 76 (rq q t u Y ⬝ cv w) (on (q ⬝ cv w) l) :=
    ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
set_option maxRecDepth 8000 in
theorem rq_go (q t u Y o : Term) (r : List Term) : ∃ r', Hd 48 (on (rq q t u Y ⬝ (rd ⬝ o)) r) (on (o ⬝ vk qf o) r') := by
  have h : ∃ l, Hd 48 (rq q t u Y ⬝ (rd ⬝ o)) (on (o ⬝ vk qf o) l) :=
    ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩

/-- `Lq Z c b y q`: `q` is a pair with first side `y` and second side `Z`, reached in `10 + c` steps;
`b` says it is the first pair `hl y Z`.  Rounds put `nw` around, reloads put `rq` around. -/
inductive Lq (Z : Term) : Nat → Bool → Term → Term → Prop
  | nil (Y : Term) : Lq Z 0 true Y (hl Y Z)
  | cons {c b y q} (t u : Term) : Lq Z c b (mu y) q → Lq Z (c + 78) false y (nw q t y u)
  | re {c b y q} (t u Y : Term) : Lq Z c b y q → Lq Z (c + 76) false Y (rq q t u Y)

def gq (b : Bool) : Nat := if b then 43 else 48
def fq (b : Bool) : Nat := if b then 5 else 10

theorem Lq.go {Z y q : Term} {c : Nat} {b : Bool} (h : Lq Z c b y q) (o : Term) (r : List Term) :
    ∃ r', Hd (gq b) (on (q ⬝ (rd ⬝ o)) r) (on (o ⬝ vk qf o) r') := by
  cases h with
  | nil => exact go_hl _ _ o r
  | cons t u _ => exact go_nw _ t _ u o r
  | re t u _ _ => exact rq_go _ t u _ o r
theorem Lq.first {Z y q : Term} {c : Nat} {b : Bool} (h : Lq Z c b y q) {κ : Nat} {V : Term} (hV : Pk κ V)
    (r : List Term) : ∃ r', Hd (fq b + κ) (on (q ⬝ V) r) (on (y ⬝ V) r') := by
  cases h with
  | nil => exact hV.hold _ _ r
  | cons t u _ => exact first_all hV _ _ _ r
  | re t u _ _ => exact first_all hV _ _ _ r
theorem Lq.second {Z y q : Term} {c : Nat} {b : Bool} (h : Lq Z c b y q) (w : Term) :
    ∀ r, ∃ r', Hd (10 + c) (on (q ⬝ cv w) r) (on (Z ⬝ cv w) r') := by
  induction h with
  | nil Y₁ => exact hl_second Y₁ Z w
  | cons t u _ ih =>
    intro r
    obtain ⟨r₁, h1⟩ := nw_second _ t _ u w r
    obtain ⟨r₂, h2⟩ := ih r₁
    exact ⟨r₂, (h1.trans h2).cast (by omega)⟩
  | re t u _ _ ih =>
    intro r
    obtain ⟨r₁, h1⟩ := rq_second _ t u _ w r
    obtain ⟨r₂, h2⟩ := ih r₁
    exact ⟨r₂, (h1.trans h2).cast (by omega)⟩
theorem Lq.down {Z y q : Term} {c : Nat} {b : Bool} (h : Lq Z c b y q) (t : Term) (r : List Term) :
    ∃ r', Hd (21 + gq b + fq b) (on (cl ⬝ zv q ⬝ t) r) (on (y ⬝ vk qf (oo q t)) r') := by
  obtain ⟨r₁, h1⟩ := call q t r
  obtain ⟨r₂, h2⟩ := h.go (oo q t) r₁
  obtain ⟨r₃, h3⟩ := holder q t (vk qf (oo q t)) r₂
  obtain ⟨r₄, h4⟩ := h.first (pk_vb _ : Pk 4 (vk qf (oo q t))) r₃
  exact ⟨r₄, (((h1.trans h2).trans h3).trans h4).cast (by omega)⟩

/-- **A decrement**: one letter off the first store; the second side gets the visitor of the new pair. -/
theorem round {Z e C y q : Term} {c w f : Nat} {b : Bool} (hy : Ln (ba e C) w f y) (h : Lq Z c b (mu y) q)
    (t : Term) (r : List Term) : ∃ q' r', Lq Z (c + 78) false y q' ∧
    Hd (264 + w + f + c + gq b + fq b) (on (cl ⬝ zv q ⬝ t) r) (on (Z ⬝ zv q') r') := by
  obtain ⟨r₁, h1⟩ := h.down t r
  obtain ⟨u, r₂, h2⟩ := at_letter hy (vk qf (oo q t)) r₁
  obtain ⟨r₃, h3⟩ := back q t y u r₂
  obtain ⟨r₄, h4⟩ := h.second (S ⬝ nw q t y u) r₃
  exact ⟨_, r₄, .cons t u h, (((h1.trans h2).trans h3).trans h4).cast (by omega)⟩
/-- **A reload**: on the empty first store with base `cb Y` the second side gets the visitor of a pair
with first side `Y`. -/
theorem zero {Z e Y q : Term} {c : Nat} {b : Bool} (h : Lq Z c b (ba e (cb Y)) q) (t : Term) (r : List Term) :
    ∃ q' r', Lq Z (c + 76) false Y q' ∧
    Hd (204 + c + gq b + fq b) (on (cl ⬝ zv q ⬝ t) r) (on (Z ⬝ zv q') r') := by
  obtain ⟨r₁, h1⟩ := h.down t r
  obtain ⟨r₂, h2⟩ := base_rule e (cb Y) (vk qf (oo q t)) r₁
  obtain ⟨r₃, h3⟩ := EndOfPass.at_base qf _ (cb Y) _ _ r₂
  obtain ⟨r₄, h4⟩ := cb_rule Y _ (vk qf (oo q t) ⬝ nn (J (cb Y) ⬝ vk qf (oo q t))) r₃
  obtain ⟨r₅, h5⟩ := reload q t (J (cb Y) ⬝ vk qf (oo q t)) Y r₄
  obtain ⟨r₆, h6⟩ := h.second (S ⬝ rq q t _ Y) r₅
  exact ⟨_, r₆, .re t _ Y h, (((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).cast (by omega)⟩

end ReloadBase
