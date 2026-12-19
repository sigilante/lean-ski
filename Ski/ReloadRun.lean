import Ski.ReloadBase
open Term HnfS

/-!
# Goal Q, stage 2: a countdown-and-reload run (all counter values; and one exact run)

Notes: `notes/P3-ORBIT-ALGEBRA.md` (Goal Q).  Pairs, rules and the base program `cb` are in `ReloadBase`.

**Proved here** (by running the terms; all terms in free places are arbitrary):
* `pass`: from a call of `cl` on a pair of `Lq` whose first store has `m` letters on the base `cb Y`,
  the run takes the `m` letters off one by one (`m` decrements), reloads (the zero branch writes the pair
  with first side `Y`), and comes to the next call of `cl`, on a pair of `Lq` with first side `Y`, in
  `ps c b m` steps.  For all `m`; iterable, as the end pair is again in `Lq`.
* `ends`: the same with the base `ReusedLoop.cy`: after the letters the run leaves through the second store
  `D = mus (ba e' CD) (k + 1)` and hands `CD` a packet with `k` letters (`ReusedLoop.deliver`).
* `two_reloads`: from `Start2` (first store `X0`, 2 letters on `cb Y1`; `Y1` has 2 letters on `cb Y2`;
  `Y2` has 2 letters on `cy`), the run makes 2 decrements, a reload with `Y1`, 2 decrements, a reload with
  `Y2`, 2 decrements, and then hands `CD` the packet: exactly `5926 + 104 k` steps.  Closed and pure S
  if `CD` is (`start2_pure`).

**What this is not.**  The reload values are written in the base programs `cb Y1`, `cb Y2`: the number of
reloads is the nesting depth of the written stores (here 2), and every reload is done by another program
text (only `cl` is written once).  `D` is not read by the reload: during the rounds and reloads it is the
same term; one letter of a copy is spent at the very end only.  No endless run, no universality.
-/

namespace ReloadRun
open OpenLetter hiding G
open OwnRacer hiding G
open S10 ParityReader ParityStack SteeredLoop RaceRound SelfStop SameCopy
open PushPop hiding rd
open Launch hiding push_rule read_top decides wd
open TruePop hiding rest_rule
open StackTable (mu fm)
open MuPair (mus nu_mus)
open FirstReader (Pk pk_vb hl vk Ms)
open LastingPair (cv wk hl_second)
open ReusedLoop (cl zv qf oo holder leave deliver cy)
open ReloadBase

/-- The steps of a pass: `m` decrements, a reload, and the step into `cl`. -/
def ps : Nat → Bool → Nat → Nat
  | c, b, 0 => 205 + c + gq b + fq b
  | c, b, m + 1 => 265 + 52 * m + c + gq b + fq b + ps (c + 78) false m

theorem front (D V : Term) (r : List Term) : Hd 1 (on (S ⬝ cl ⬝ D ⬝ V) r) (on (cl ⬝ V ⬝ (D ⬝ V)) r) :=
  (Hd.of_runH rfl : Hd 1 (S ⬝ cl ⬝ D ⬝ V) (cl ⬝ V ⬝ (D ⬝ V))).apps r

/-- **A pass, for every counter value `m`**: `m` decrements and one reload, back to the call of `cl`. -/
theorem pass (e D Y : Term) : ∀ (m c : Nat) (b : Bool) {q : Term}, Lq (S ⬝ cl ⬝ D) c b (mus (ba e (cb Y)) m) q →
    ∀ t r, ∃ q' t' r', Lq (S ⬝ cl ⬝ D) (c + 78 * m + 76) false Y q' ∧
      Hd (ps c b m) (on (cl ⬝ zv q ⬝ t) r) (on (cl ⬝ zv q' ⬝ t') r')
  | 0, c, b, q, h, t, r => by
    obtain ⟨q', r₁, hq, h1⟩ := zero h t r
    exact ⟨q', _, r₁, by simpa using hq, (h1.trans (front D _ r₁)).cast (by simp only [ps]; omega)⟩
  | m + 1, c, b, q, h, t, r => by
    obtain ⟨q₁, r₁, hq, h1⟩ := round (nu_mus (ba e (cb Y)) m).ln h t r
    obtain ⟨q', t', r', hq', h2⟩ := pass e D Y m (c + 78) false hq _ r₁
    exact ⟨q', t', r', by rw [show c + 78 * (m + 1) + 76 = c + 78 + 78 * m + 76 by omega]; exact hq',
      ((h1.trans (front D _ r₁)).trans h2).cast (by simp only [ps]; omega)⟩

/-- The empty first store with `cy`: the visitor goes to the second side (`ReusedLoop.finish` on `Lq`). -/
theorem finish {Z e E q : Term} {c : Nat} {b : Bool} (h : Lq Z c b (ba e (EndOfPass.ce E)) q) (t : Term) (r : List Term) :
    ∃ R r', Hd (149 + c + gq b + fq b) (on (cl ⬝ zv q ⬝ t) r) (on (Z ⬝ cv (wk E R)) r') := by
  obtain ⟨r₁, h1⟩ := h.down t r
  obtain ⟨r₂, h2⟩ := base_rule e (EndOfPass.ce E) (vk qf (oo q t)) r₁
  obtain ⟨r₃, h3⟩ := EndOfPass.at_base qf _ (EndOfPass.ce E) _ _ r₂
  obtain ⟨r₄, h4⟩ := EndOfPass.enter E _ _ r₃
  obtain ⟨r₅, h5⟩ := ReusedLoop.again (oo q t) _ _ r₄
  obtain ⟨r₆, h6⟩ := holder q t _ r₅
  obtain ⟨r₇, h7⟩ := h.second _ r₆
  exact ⟨_, r₇, ((((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans h7).cast (by omega)⟩

def es (k : Nat) : Nat → Nat → Bool → Nat
  | 0, c, b => 441 + 104 * k + c + gq b + fq b
  | m + 1, c, b => 265 + 52 * m + c + gq b + fq b + es k m (c + 78) false

/-- **The last pass**: `m` decrements, then `CD` gets the second store less one letter. -/
theorem ends (e e' CD : Term) (k : Nat) : ∀ (m c : Nat) (b : Bool) {q : Term},
    Lq (S ⬝ cl ⬝ mus (ba e' CD) (k + 1)) c b (mus (ba e cy) m) q → ∀ t r, ∃ N w f a o u r',
      Ms (ba e' CD) k w f a o N ∧ Hd (es k m c b) (on (cl ⬝ zv q ⬝ t) r) (on (CD ⬝ pk2 N u) r')
  | 0, c, b, q, h, t, r => by
    obtain ⟨R, r₁, h1⟩ := finish h t r
    obtain ⟨r₂, h2⟩ := leave R (mus (ba e' CD) (k + 1) ⬝ cv (wk (S ⬝ F2) R)) r₁
    obtain ⟨N, w, f, a, o, u, r₃, hN, h3⟩ := deliver e' CD R k r₂
    exact ⟨N, w, f, a, o, u, r₃, hN, (((h1.trans (front _ _ r₁)).trans h2).trans h3).cast (by simp only [es]; omega)⟩
  | m + 1, c, b, q, h, t, r => by
    obtain ⟨q₁, r₁, hq, h1⟩ := round (nu_mus (ba e cy) m).ln h t r
    obtain ⟨N, w, f, a, o, u, r₂, hN, h2⟩ := ends e e' CD k m (c + 78) false hq _ r₁
    exact ⟨N, w, f, a, o, u, r₂, hN, ((h1.trans (front _ _ r₁)).trans h2).cast (by simp only [es]; omega)⟩

/-- The stores of the exact run: `Y2` ends with `cy`; `Y1` reloads `Y2`; `X0` reloads `Y1`. -/
def Y2 (e : Term) : Term := mus (ba e cy) 2
def Y1 (e : Term) : Term := mus (ba e (cb (Y2 e))) 2
def X0 (e : Term) : Term := mus (ba e (cb (Y1 e))) 2
def Start2 (e e' CD : Term) (k : Nat) : Term := F1 ⬝ hl (X0 e) (S ⬝ cl ⬝ mus (ba e' CD) (k + 1))

/-- **Two reloads, exact**: 2 decrements, reload, 2 decrements, reload, 2 decrements, and `CD` gets a
packet with the `k` letters of the second store less one, after exactly `5926 + 104 k` steps. -/
theorem two_reloads (e e' CD : Term) (k : Nat) (r : List Term) : ∃ N w f a o u r', Ms (ba e' CD) k w f a o N ∧
    Hd (5926 + 104 * k) (on (Start2 e e' CD k) r) (on (CD ⬝ pk2 N u) r') := by
  obtain ⟨r₁, h1⟩ := ReusedLoop.start (hl (X0 e) (S ⬝ cl ⬝ mus (ba e' CD) (k + 1))) r
  obtain ⟨r₂, h2⟩ := hl_second (X0 e) _ (S ⬝ hl (X0 e) (S ⬝ cl ⬝ mus (ba e' CD) (k + 1))) r₁
  obtain ⟨q₁, t₁, r₃, hq₁, h3⟩ := pass e _ (Y1 e) 2 0 true (.nil _) _ r₂
  obtain ⟨q₂, t₂, r₄, hq₂, h4⟩ := pass e _ (Y2 e) 2 _ false hq₁ t₁ r₃
  obtain ⟨N, w, f, a, o, u, r₅, hN, h5⟩ := ends e e' CD k 2 _ false hq₂ t₂ r₄
  exact ⟨N, w, f, a, o, u, r₅, hN, ((((h1.trans h2).trans (front _ _ r₂)).trans h3).trans h4 |>.trans h5).cast
    (by simp only [ps, es, gq, fq, Bool.false_eq_true, ↓reduceIte]; omega)⟩

/-- The start is closed and pure if `CD` is; its size. -/
theorem start2_pure {CD : Term} (h : PureS CD) (k : Nat) : PureS (Start2 S S CD k) ∧
    TransferLoop.sz (Start2 S S CD k) = 422 + 33 * k + TransferLoop.sz CD := by
  have h1 : PureS (X0 S) := by simp only [X0, Y1, Y2, cb, cy]; repeat first | exact (ReusedLoop.mus_pure (by repeat constructor) _) | constructor
  have h2 : PureS (mus (ba S CD) (k + 1)) := ReusedLoop.mus_pure (by repeat first | exact h | constructor) _
  have h3 := ReusedLoop.cl_closed.1
  refine ⟨.app (by repeat constructor) (.app (.app .S (.app (by repeat constructor) h1)) (.app (.app .S h3) h2)), ?_⟩
  have e1 : TransferLoop.sz (Start2 S S CD k) = 17 + (1 + (4 + TransferLoop.sz (X0 S)) + (1 + 61 + TransferLoop.sz (mus (ba S CD) (k + 1)))) := rfl
  have e2 : TransferLoop.sz (X0 S) = 294 := rfl
  have e3 : TransferLoop.sz (ba S CD) = 11 + TransferLoop.sz CD := by simp only [ba, U, J, TransferLoop.sz]; omega
  rw [e1, e2, ReusedLoop.mus_size, e3]; omega

end ReloadRun
