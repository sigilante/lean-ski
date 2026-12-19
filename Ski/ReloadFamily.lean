import Ski.ReloadRun
open Term HnfS

/-!
# Goal Q, stage 5: a family of bases (the visitor as the next base)

Notes: `notes/P3-ORBIT-ALGEBRA.md` (Goal Q, stage 5); evidence `notes/checks/p3/family/`.

**Proved here** (by running the terms; every statement holds for all terms in its free places):
* `proxy` (test 3, the Ok-shape base `J C ⬝ a₀`): in 3 steps the head is `n`, with `C ⬝ n ⬝ (a₀ ⬝ n)` among its arguments (whether `C` is ever called depends on `n`), the proxy
  `a₀ ⬝ n`, and the reader `R` is left behind them.  (Bounded `#eval` for `a₀ ∈ {S, S S, T3}`, `C = cb Y`:
  `cb Y` is called with second argument `S (S n)`, `S S n`, `T3 n`, never the reader; no reload.)
* `cascade` (test 2, base = an old visitor): the base `nn (J C ⬝ vk qf o₀)` — the visitor a zero branch with
  base `C` and pair-probe `o₀` hands out — called as a base (`⬝ nn u ⬝ (vk qf o ⬝ nn u)`) calls `C` with the
  SAME `nn u` and the OLD reader `vk qf o₀ ⬝ nn u`, in 33 steps, for every `C`.
* `chain`: for the family `bs C o (k + 1) = nn (J (bs C o k) ⬝ vk qf (o k))` the call falls through all
  `k + 1` levels to `C`, with the oldest reader `vk qf (o 0)`: `33 (k + 1)` steps.
* `zero_old`: a zero branch whose base is `bs (cb Y) o (k + 1)` with `o 0 = oo q₀ t₀` reloads `Y` through
  the OLD pair `q₀` (old `G` is not a defect: `vk qf (oo q₀ t₀) ⬝ nn u = rr q₀ t₀ u`, and `Lq.re` accepts any
  pair of `Lq`); the new pair `rq q₀ t₀ u Y` is again in `Lq`.

**Not proved here.**  No endless run.  The family never writes a NEW store: every reload installs the
written `Y` of the bottom program `cb Y`, and `Y` cannot have a base of the form `bs (cb Y) o k` (it would
contain itself).  The family would be endless IF there were an *installer* `Inst` (sketch, unproved; the converse is not argued) (written once) with
`Inst ⬝ nn u ⬝ R ↠ R ⬝ hl (mus (ba e (nn u)) m) R` (trailing arguments allowed): then every zero branch's
base is the previous visitor, `chain` brings the call down to `Inst` with the current `nn u`, and the
reload goes through `q₀`.  No such `Inst` is built or excluded here.  Also: `zero_old`'s hypothesis `Lq … (ba e (bs (cb Y) o (k+1))) q` is satisfiable (`Lq.nil`) but no theorem shows a run PRODUCES it after a reload (a reload installs `Y`); in a run it comes from the hand-written initial pair, and the second-side cost is `c₀` (the old pair's), not `c`.  Nothing about universality.
-/

namespace ReloadFamily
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
open ReloadBase

/-- **Test 3**: the Ok-shape base `J C ⬝ a₀` hands `C` the proxy `a₀ ⬝ n`; `R` stays behind. -/
theorem proxy (C a₀ n R : Term) :
    Hd 3 (J C ⬝ a₀ ⬝ n ⬝ R) (n ⬝ (a₀ ⬝ n) ⬝ (C ⬝ n ⬝ (a₀ ⬝ n)) ⬝ R) := .of_runH rfl

set_option maxRecDepth 8000 in
/-- **Test 2, one level**: an old visitor as base calls its program on the new `nn u` and its old reader. -/
theorem cascade (C o₀ o u : Term) (r : List Term) : ∃ r', Hd 33
    (on (nn (J C ⬝ vk qf o₀) ⬝ nn u ⬝ (vk qf o ⬝ nn u)) r) (on (C ⬝ nn u ⬝ (vk qf o₀ ⬝ nn u)) r') := by
  have h : ∃ l, Hd 33 (nn (J C ⬝ vk qf o₀) ⬝ nn u ⬝ (vk qf o ⬝ nn u)) (on (C ⬝ nn u ⬝ (vk qf o₀ ⬝ nn u)) l) :=
    ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩

/-- The family of bases: each the visitor handed out by a zero branch on the previous one. -/
def bs (C : Term) (o : Nat → Term) : Nat → Term
  | 0 => C
  | k + 1 => nn (J (bs C o k) ⬝ vk qf (o k))

/-- **The call falls through the family** to the bottom program, with the oldest reader. -/
theorem chain (C : Term) (o : Nat → Term) (u : Term) : ∀ (k : Nat) (o' : Term) (r : List Term), ∃ r',
    Hd (33 * (k + 1)) (on (bs C o (k + 1) ⬝ nn u ⬝ (vk qf o' ⬝ nn u)) r) (on (C ⬝ nn u ⬝ (vk qf (o 0) ⬝ nn u)) r')
  | 0, o', r => by
    obtain ⟨r₁, h1⟩ := cascade C (o 0) o' u r
    exact ⟨r₁, h1.cast (by omega)⟩
  | k + 1, o', r => by
    obtain ⟨r₁, h1⟩ := cascade (bs C o (k + 1)) (o (k + 1)) o' u r
    obtain ⟨r₂, h2⟩ := chain C o u k (o (k + 1)) r₁
    exact ⟨r₂, (h1.trans h2).cast (by omega)⟩

/-- **A reload through the old pair**: base `bs (cb Y) o (k + 1)` with `o 0 = oo q₀ t₀`. -/
theorem zero_old {Z e Y q q₀ t₀ y₀ : Term} {c c₀ : Nat} {b b₀ : Bool} (o : Nat → Term) (ho : o 0 = oo q₀ t₀)
    (k : Nat) (h₀ : Lq Z c₀ b₀ y₀ q₀) (h : Lq Z c b (ba e (bs (cb Y) o (k + 1))) q) (t : Term) (r : List Term) :
    ∃ q' r', Lq Z (c₀ + 76) false Y q' ∧
    Hd (204 + 33 * (k + 1) + c₀ + gq b + fq b) (on (cl ⬝ zv q ⬝ t) r) (on (Z ⬝ zv q') r') := by
  obtain ⟨r₁, h1⟩ := h.down t r
  obtain ⟨r₂, h2⟩ := base_rule e (bs (cb Y) o (k + 1)) (vk qf (oo q t)) r₁
  obtain ⟨r₃, h3⟩ := EndOfPass.at_base qf _ (bs (cb Y) o (k + 1)) _ _ r₂
  obtain ⟨r₄, h4⟩ := chain (cb Y) o _ k (oo q t) r₃
  rw [ho] at h4
  obtain ⟨r₅, h5⟩ := cb_rule Y _ (vk qf (oo q₀ t₀) ⬝ nn (J (bs (cb Y) o (k + 1)) ⬝ vk qf (oo q t))) r₄
  obtain ⟨r₆, h6⟩ := reload q₀ t₀ (J (bs (cb Y) o (k + 1)) ⬝ vk qf (oo q t)) Y r₅
  obtain ⟨r₇, h7⟩ := h₀.second (S ⬝ rq q₀ t₀ _ Y) r₆
  exact ⟨_, r₇, .re t₀ _ Y h₀,
    ((((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans h7).cast (by omega)⟩

end ReloadFamily
