import Ski.ReloadRun
open Term HnfS

/-!
# ConstClock: a constant reload value makes a clock (Goal R, D2, constant case only)

Notes: `notes/P3-ORBIT-ALGEBRA.md` (Goal R; Hobbit: D2 constant case only).  Built on `ReloadRun` / `ReloadBase`.

**Proved.**  A *call* (`Call`) is a term `cl ⬝ zv q ⬝ t ⬝ r…` whose pair `q` is in `Lq Z` with first store `y`
(`Z = S cl D`).  `Tr Z l y s y' s'` records that the run passes through calls with these labels (consecutiveness not proved; determinism of step? makes them occur in this order): label `true` is a
DECREMENT (`ReloadBase.round`: store `mu y₁` ↦ `y₁`, one letter off), label `false` a RELOAD
(`ReloadBase.zero`: store at the base `ba e (cb y₁)` ↦ `y₁`); each label is fixed by the store's shape.
* `nest e Y m k`: `k` nested stores, each with the SAME count `m` of letters on `cb` of the next (constant reload
  value `m`); the innermost loads `Y`.
* `clock`: from any call on `nest e Y m k`, the run goes through `k (m + 1)` segments with labels `pat m k`
  (`m` decrements, one reload, repeated) and comes to a call on `Y`.
* `pat_get`: the `n`-th label is a decrement iff `n % (m + 1) ≠ m`.  The label sequence depends on `m` and `k`
  only: not on `e`, `D`, `Y`, the pair history, `t` or `r`.  With a constant reload value the branches are a clock.

**What this is not.**  The depth `k` is the nesting depth of the WRITTEN stores (finite, as in `two_reloads`);
no endless run.  Nothing is said about data-driven D2 (reload values that vary with the data): this is not a kill
of D2.  Nothing about universality.
-/

namespace ConstClock
open OpenLetter hiding G
open OwnRacer hiding G
open S10 ParityReader ParityStack SteeredLoop RaceRound SelfStop SameCopy
open PushPop hiding rd
open Launch hiding push_rule read_top decides wd
open TruePop hiding rest_rule
open StackTable (mu fm)
open MuPair (mus nu_mus)
open ReusedLoop (cl zv)
open ReloadBase

/-- A call of `cl` on a pair of `Lq Z` with first store `y`. -/
def Call (Z y : Term) (c : Nat) (b : Bool) (s : Term) : Prop := ∃ q t r, Lq Z c b y q ∧ s = on (cl ⬝ zv q ⬝ t) r

/-- The labelled run from call to call: `true` = decrement, `false` = reload. -/
inductive Tr (Z : Term) : List Bool → Term → Term → Term → Term → Prop
  | nil (y s : Term) : Tr Z [] y s y s
  | dec {l y₁ s s₁ y' s'} {T c b c₁ b₁} : Call Z (mu y₁) c b s → Hd T s s₁ → Call Z y₁ c₁ b₁ s₁ →
      Tr Z l y₁ s₁ y' s' → Tr Z (true :: l) (mu y₁) s y' s'
  | rel {l y₁ s s₁ y' s'} {T c b c₁ b₁} (e : Term) : Call Z (ba e (cb y₁)) c b s → Hd T s s₁ → Call Z y₁ c₁ b₁ s₁ →
      Tr Z l y₁ s₁ y' s' → Tr Z (false :: l) (ba e (cb y₁)) s y' s'

theorem Tr.append {Z : Term} {l₁ l₂ : List Bool} {y s y₁ s₁ y' s' : Term} (h : Tr Z l₁ y s y₁ s₁)
    (h' : Tr Z l₂ y₁ s₁ y' s') : Tr Z (l₁ ++ l₂) y s y' s' := by
  induction h with
  | nil => exact h'
  | dec a b c _ ih => exact .dec a b c (ih h')
  | rel e a b c _ ih => exact .rel e a b c (ih h')

/-- One segment from a call to the next (`ReloadBase.round` or `zero`, then `ReloadRun.front`). -/
theorem seg_dec {D e C y : Term} {w f c : Nat} {b : Bool} {s : Term} (hy : PushPop.Ln (ba e C) w f y)
    (h : Call (S ⬝ cl ⬝ D) (mu y) c b s) : ∃ T s', Hd T s s' ∧ Call (S ⬝ cl ⬝ D) y (c + 78) false s' := by
  obtain ⟨q, t, r, hq, rfl⟩ := h
  obtain ⟨q', r', hq', h1⟩ := round hy hq t r
  exact ⟨_, _, h1.trans (ReloadRun.front D _ r'), q', _, r', hq', rfl⟩

theorem seg_rel {D e Y : Term} {c : Nat} {b : Bool} {s : Term} (h : Call (S ⬝ cl ⬝ D) (ba e (cb Y)) c b s) :
    ∃ T s', Hd T s s' ∧ Call (S ⬝ cl ⬝ D) Y (c + 76) false s' := by
  obtain ⟨q, t, r, hq, rfl⟩ := h
  obtain ⟨q', r', hq', h1⟩ := zero hq t r
  exact ⟨_, _, h1.trans (ReloadRun.front D _ r'), q', _, r', hq', rfl⟩

/-- One pass: `m` decrements, then a reload of `Y`. -/
theorem pass_tr (D e Y : Term) : ∀ (m c : Nat) (b : Bool) (s : Term), Call (S ⬝ cl ⬝ D) (mus (ba e (cb Y)) m) c b s →
    ∃ c' s', Call (S ⬝ cl ⬝ D) Y c' false s' ∧
      Tr (S ⬝ cl ⬝ D) (List.replicate m true ++ [false]) (mus (ba e (cb Y)) m) s Y s'
  | 0, c, b, s, h => by
    obtain ⟨T, s', h1, h2⟩ := seg_rel h
    exact ⟨_, s', h2, .rel e h h1 h2 (.nil _ _)⟩
  | m + 1, c, b, s, h => by
    obtain ⟨T, s₁, h1, h2⟩ := seg_dec (nu_mus (ba e (cb Y)) m).ln h
    obtain ⟨c', s', h3, h4⟩ := pass_tr D e Y m _ _ s₁ h2
    exact ⟨c', s', h3, .dec h h1 h2 h4⟩

/-- `k` nested stores with the same count `m`; the innermost loads `Y`. -/
def nest (e Y : Term) (m : Nat) : Nat → Term
  | 0 => Y
  | k + 1 => mus (ba e (cb (nest e Y m k))) m

/-- The label pattern: `m` decrements and a reload, `k` times. -/
def pat (m : Nat) : Nat → List Bool
  | 0 => []
  | k + 1 => (List.replicate m true ++ [false]) ++ pat m k

/-- **A constant reload value is a clock.** -/
theorem clock (D e Y : Term) (m : Nat) : ∀ (k c : Nat) (b : Bool) (s : Term),
    Call (S ⬝ cl ⬝ D) (nest e Y m k) c b s →
    ∃ c' b' s', Call (S ⬝ cl ⬝ D) Y c' b' s' ∧ Tr (S ⬝ cl ⬝ D) (pat m k) (nest e Y m k) s Y s'
  | 0, c, b, s, h => ⟨c, b, s, h, .nil _ _⟩
  | k + 1, c, b, s, h => by
    obtain ⟨c₁, s₁, h1, t1⟩ := pass_tr D e (nest e Y m k) m c b s h
    obtain ⟨c', b', s', h2, t2⟩ := clock D e Y m k c₁ false s₁ h1
    exact ⟨c', b', s', h2, t1.append t2⟩

theorem pat_length (m : Nat) : ∀ k, (pat m k).length = k * (m + 1)
  | 0 => by simp [pat]
  | k + 1 => by simp only [pat, List.length_append, List.length_replicate, List.length_singleton, pat_length m k, Nat.succ_mul]; omega

/-- **The `n`-th branch is a decrement iff `n % (m + 1) ≠ m`.** -/
theorem pat_get (m : Nat) : ∀ (k n : Nat) (h : n < (pat m k).length), (pat m k)[n] = decide (n % (m + 1) ≠ m)
  | 0, n, h => absurd h (by simp [pat])
  | k + 1, n, h => by
    simp only [pat] at h ⊢
    by_cases hn : n < m + 1
    · rw [List.getElem_append_left (by simp; omega), Nat.mod_eq_of_lt hn]
      by_cases hm : n < m
      · rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]; simp; omega
      · rw [List.getElem_append_right (by simp; omega)]; simp; omega
    · rw [List.getElem_append_right (by simp; omega)]
      have h2 : n - (m + 1) < (pat m k).length := by
        simp only [List.length_append, List.length_replicate, List.length_singleton] at h; omega
      simp only [List.length_append, List.length_replicate, List.length_singleton]
      rw [pat_get m k _ h2, ← Nat.mod_eq_sub_mod (by omega)]

end ConstClock
