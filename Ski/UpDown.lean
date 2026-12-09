import Ski.UnitMaker
open Term HnfS

/-!
# Up and down: a tower that gains one layer per round and is walked down in every round (UNIV-P4-FEEDBACK §223)

Notes: `notes/UNIV-P4-FEEDBACK.md` §223; `notes/checks/univ/fb242_updown.py` (own check, 55 arrivals, rounds 0 to 8), `fb241b_look.py`.

THE TERMS, for a name `σ` of the text.  `gw σ = S (T3 (S σ))` and `nu σ = uz σ (gw σ)` are those of `UnitMaker`; `zc = T3 (S S)` is the text of `PausedCounter.countdown`.  The layers: `hh σ 0 = S (gw σ) (S S (nu σ))`, `hh σ (j + 1) = S (gw σ) (S S (hh σ j))`; `lay σ j` is what stands under layer `j` (`lay σ 0 = nu σ`, `lay σ (j + 1) = hh σ j`).  `dd σ x c = x V (S σ (S S x V))` with `V = S S (hh σ c)`: the layer `x` fired by the visitor of round `c`, on a way back.

THE RULES, for ALL terms, exact steps.
* `first_rule`: `zc (nu σ) z` comes in 12 steps to `σ` on `hh σ 0`.
* `top_rule`: `zc` on a layer `S (gw σ) (S S x)` comes in 15 steps to `σ` on `x V (S σ (S S x V))`, `V = S S` of that layer.  So `zc (hh σ c) z` comes to `σ` on `dd σ (lay σ c) c`.
* `down_rule`: `zc` on `S (gw σ) (S S x') (S S w) A` comes in 15 steps to `σ` on `x' (S S w) (S σ (S S x' (S S w)))`: one layer down, the same visitor.
* `turn_rule`: `zc` on `nu σ (S S w) A` comes in 12 steps to `σ` on `S (gw σ) (S S w)`: on the made unit the visitor is turned into a new layer.

THE LOOP (`updown`).  `K` marks the text, `zc` is its text; the start is `K (nu K) d`.  For all `d`, `c` and `i ≤ c + 1` and all further arguments: the mark is at the head after exactly `nc c + i` calls and exactly `sc c + 15 i` steps, with first argument `ar K c i`: that is `hh K c` for `i = 0`, `dd K (hh K (c - i)) c` for `1 ≤ i ≤ c`, and `dd K (nu K) c` for `i = c + 1` (`ar_forms`).  `nc 0 = 1`, `nc (c + 1) = nc c + c + 2`, so `2 * nc c = 2 + c (c + 3)` (`nc_eq`); `sc 0 = 12`, `sc (c + 1) = sc c + 15 (c + 1) + 12`, so `2 * sc c = 24 (c + 1) + 15 c (c + 1)` (`sc_eq`).
So ROUND `c` HAS EXACTLY `c + 2` ARRIVALS (`nc_unique`, `updown_round`: the round `c` and the place `i ≤ c + 1` are determined by the number of calls).  In round `c` the text is called `c + 2` times: first on the top layer `hh c`, bare; then, for each lower layer `hh (c - 1)`, …, `hh 0`, and last for the made unit `nu`, on that layer or unit ALREADY APPLIED to the round's visitor `S S (hh c)` and to a way back (the term `dd`).  Then the tower has one layer more.
* `updown_at`: every arrival of the mark is the start itself (no call, no step) or one of these.  `updown_endless`: there is a marked run with `q + 1` calls for every `q`.  `updown_never`: no marked run from the start ends at a term whose head is neither `S` nor the mark.
* `updown_pure`: the same steps and the same forms with `zc` itself for the mark everywhere; only the head and the first argument are stated for the pure run (`z` and `l` are chosen independently of the marked run).  `updown_same`: every marked run maps into that pure run, for `d` over `S` (this one direction).
* `updown_closed`: `zc` has 6 leaves, `nu K` 15, `hh K c` has `25 + 10 c` leaves and holds the mark exactly `c + 3` times; the start holds the mark exactly 3 times for `d` over `S`; and `hh K c` is not a subterm of the start, for `d` over `S`: the layers are not in the start.

HOW IT STANDS TO THE EARLIER LOOPS.  `PausedCounter.countdown`: a count fixed by the `k + 1` copies in the start, going down once.  `UnitMaker.addloop`: something grows every round, one call per round; the number of calls per round is the same in every round, while the steps are not: 31 to the first arrival, then `35 + k` from the arrival after `k + 1` calls to the next (`stp`, `addloop_at`).  `PausedCounter.loop`: one mark, no count.  HERE: a count made in the run, without bound, from a start with three marks (`d` over `S`), whose value sets the length of every round.

WHAT THIS IS NOT.
* The text is one six-leaf term, the countdown's `zc`.  The marked start holds the mark THREE times, for `d` over `S`, and the same start serves for every number of rounds.  The copies in the run grow: `hh K c` holds `c + 3` of them, made by the duplication of `S`.
* THE COUNT that changes is the height of the tower.  It shows in the run only as the number of arrivals per round (`c + 2`).  No result says that anything depends on the count other than the length of the round, the call and step numbers (`nc`, `sc`), and the forms of the first argument together with the sizes and mark counts of the layers (`ar_forms`, `updown_closed`); the list behind the first argument is not described.  Nothing is decremented: by the definitions of `hh` and `lay` (not stated as a theorem), the walk's first arguments are built on `hh K (c - 1)`, …, `hh K 0` and `nu K`, all subterms of the top layer `hh K c`.  The text is the same `zc` at every call; a layer and the made unit differ only in what firing them does (`down_rule`: 15 steps, one layer down; `turn_rule`: 12 steps, a new layer).  That the text reads nothing is a description, not a theorem.  ROUNDS AND CALLS: round `c` consists of the `c + 2` arrivals of the mark after `nc c`, …, `nc c + c + 1` calls; at each the mark is replaced by `zc`, so round `c` makes exactly `c + 2` calls (calls `nc c + 1` to `nc (c + 1)`); before round 0 there is one opening call, at the start (`first_rule`).  That every arrival is followed by a call holds by the definitions of `Run` and `Hd`, not by a separate theorem.
* No exit (`updown_never`).  No input: the arrivals and the steps are the same for every `d`.  No other result is stated, and what accumulates behind the first argument is not described.
* The layers are HANDLES `S (gw σ) (S S ·)`, each holding the made unit's rest `gw σ`, stacked on the made unit `nu σ` itself (the base of the tower is `nu σ`); they are not units `uz Z P`.
* "Called" is about the marked run.  For the pure run only the form of the term at the given steps is stated (`updown_pure`), and that marked runs map into it (`updown_same`); it is not shown that `zc` stands at the head at no other step.
* WHICH COPY of the mark each call uses is not stated.
* Nothing about a machine or universality.
-/

namespace UpDown
open PausedCounter
open UnitMaker (gw nu)
open MonoRank (Occ)
open ParityReader (hdS hdK)
open ParityStack (Hd)
open SteeredLoop (on)
open SameCopy (over)
open SelfStop (Run er)
open Launch (T3)
open TransferLoop (sz)

/-! ## The terms -/

/-- The layers: `c + 1` handles `S (gw σ) (S S ·)` on the made unit `nu σ`. -/
def hh (σ : Term) : Nat → Term
  | 0 => S ⬝ gw σ ⬝ (S ⬝ S ⬝ nu σ)
  | j + 1 => S ⬝ gw σ ⬝ (S ⬝ S ⬝ hh σ j)
/-- What stands under layer `j`: the made unit, or the layer below. -/
def lay (σ : Term) : Nat → Term
  | 0 => nu σ
  | j + 1 => hh σ j
/-- The layer `x` fired by the visitor of round `c`, on a way back. -/
def dd (σ x : Term) (c : Nat) : Term := x ⬝ (S ⬝ S ⬝ hh σ c) ⬝ (S ⬝ σ ⬝ (S ⬝ S ⬝ x ⬝ (S ⬝ S ⬝ hh σ c)))
/-- The first argument of the mark at arrival `i` of round `c`. -/
def ar (σ : Term) (c : Nat) : Nat → Term
  | 0 => hh σ c
  | i + 1 => dd σ (lay σ (c - i)) c
/-- The calls before round `c`. -/
def nc : Nat → Nat
  | 0 => 1
  | c + 1 => nc c + (c + 2)
/-- The steps before round `c`. -/
def sc : Nat → Nat
  | 0 => 12
  | c + 1 => sc c + (15 * (c + 1) + 12)
theorem hh_eq (σ : Term) : ∀ j, hh σ j = S ⬝ gw σ ⬝ (S ⬝ S ⬝ lay σ j)
  | 0 => rfl
  | _ + 1 => rfl
theorem ar_forms (σ : Term) (c : Nat) : ar σ c 0 = hh σ c ∧ (∀ i, 1 ≤ i → i ≤ c → ar σ c i = dd σ (hh σ (c - i)) c) ∧ ar σ c (c + 1) = dd σ (nu σ) c := by
  refine ⟨rfl, fun i h1 h2 => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    show dd σ (lay σ (c - m)) c = _
    rw [show c - m = c - (m + 1) + 1 by omega]; rfl
  · show dd σ (lay σ (c - c)) c = _
    rw [Nat.sub_self]; rfl
theorem nc_eq : ∀ c, 2 * nc c = 2 + c * (c + 3)
  | 0 => rfl
  | c + 1 => by
    have ih := nc_eq c
    show 2 * (nc c + (c + 2)) = _
    have e : (c + 1) * (c + 1 + 3) = c * (c + 3) + 2 * c + 4 := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
    rw [e]; omega
theorem sc_eq : ∀ c, 2 * sc c = 24 * (c + 1) + 15 * (c * (c + 1))
  | 0 => rfl
  | c + 1 => by
    have ih := sc_eq c
    show 2 * (sc c + (15 * (c + 1) + 12)) = _
    have e : (c + 1) * (c + 1 + 1) = c * (c + 1) + 2 * c + 2 := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
    rw [e]; omega

/-! ## The rules -/

theorem first_run (σ z : Term) : ∃ z' l, Hd 12 (zc ⬝ nu σ ⬝ z) (on (σ ⬝ hh σ 0 ⬝ z') l) := ⟨_, [_, _, _, _], .of_runH rfl⟩
theorem top_run (σ x z : Term) : ∃ z' l, Hd 15 (zc ⬝ (S ⬝ gw σ ⬝ (S ⬝ S ⬝ x)) ⬝ z)
    (on (σ ⬝ (x ⬝ (S ⬝ S ⬝ (S ⬝ gw σ ⬝ (S ⬝ S ⬝ x))) ⬝ (S ⬝ σ ⬝ (S ⬝ S ⬝ x ⬝ (S ⬝ S ⬝ (S ⬝ gw σ ⬝ (S ⬝ S ⬝ x)))))) ⬝ z') l) := ⟨_, [_, _, _, _, _], .of_runH rfl⟩
theorem down_run (σ x' w A z : Term) : ∃ z' l, Hd 15 (zc ⬝ (S ⬝ gw σ ⬝ (S ⬝ S ⬝ x') ⬝ (S ⬝ S ⬝ w) ⬝ A) ⬝ z)
    (on (σ ⬝ (x' ⬝ (S ⬝ S ⬝ w) ⬝ (S ⬝ σ ⬝ (S ⬝ S ⬝ x' ⬝ (S ⬝ S ⬝ w)))) ⬝ z') l) := ⟨_, [_, _, _, _, _, _, _], .of_runH rfl⟩
theorem turn_run (σ w A z : Term) : ∃ z' l, Hd 12 (zc ⬝ (nu σ ⬝ (S ⬝ S ⬝ w) ⬝ A) ⬝ z) (on (σ ⬝ (S ⬝ gw σ ⬝ (S ⬝ S ⬝ w)) ⬝ z') l) := ⟨_, [_, _, _, _, _, _], .of_runH rfl⟩
/-- **The first call**: the text on the made unit comes to `σ` on the first layer. -/
theorem first_rule (σ z : Term) : ∃ z' l, ∀ r, Hd 12 (on (zc ⬝ nu σ ⬝ z) r) (on (σ ⬝ hh σ 0 ⬝ z') (l ++ r)) :=
  let ⟨z', l, h⟩ := first_run σ z; ⟨z', l, fun r => over h r⟩
/-- **The top of a round**: the text on a layer on `x` fires it with `V = S S` of that layer and comes to `σ` on `x V (S σ (S S x V))`. -/
theorem top_rule (σ x z : Term) : ∃ z' l, ∀ r, Hd 15 (on (zc ⬝ (S ⬝ gw σ ⬝ (S ⬝ S ⬝ x)) ⬝ z) r)
    (on (σ ⬝ (x ⬝ (S ⬝ S ⬝ (S ⬝ gw σ ⬝ (S ⬝ S ⬝ x))) ⬝ (S ⬝ σ ⬝ (S ⬝ S ⬝ x ⬝ (S ⬝ S ⬝ (S ⬝ gw σ ⬝ (S ⬝ S ⬝ x)))))) ⬝ z') (l ++ r)) :=
  let ⟨z', l, h⟩ := top_run σ x z; ⟨z', l, fun r => over h r⟩
/-- **One layer down**: the same visitor `S S w`, the layer below, and a new way back. -/
theorem down_rule (σ x' w A z : Term) : ∃ z' l, ∀ r, Hd 15 (on (zc ⬝ (S ⬝ gw σ ⬝ (S ⬝ S ⬝ x') ⬝ (S ⬝ S ⬝ w) ⬝ A) ⬝ z) r)
    (on (σ ⬝ (x' ⬝ (S ⬝ S ⬝ w) ⬝ (S ⬝ σ ⬝ (S ⬝ S ⬝ x' ⬝ (S ⬝ S ⬝ w)))) ⬝ z') (l ++ r)) :=
  let ⟨z', l, h⟩ := down_run σ x' w A z; ⟨z', l, fun r => over h r⟩
/-- **The turn**: on the made unit the visitor `S S w` is put into a new layer. -/
theorem turn_rule (σ w A z : Term) : ∃ z' l, ∀ r, Hd 12 (on (zc ⬝ (nu σ ⬝ (S ⬝ S ⬝ w) ⬝ A) ⬝ z) r) (on (σ ⬝ (S ⬝ gw σ ⬝ (S ⬝ S ⬝ w)) ⬝ z') (l ++ r)) :=
  let ⟨z', l, h⟩ := turn_run σ w A z; ⟨z', l, fun r => over h r⟩

/-! ## The loop, for the marked run and for the pure run -/

section
variable {σ : Term} {R : Nat → Nat → Term → Term → Prop}
/-- Down a round: from the arrival on the top layer, `m + 1` arrivals further. -/
theorem ud_down (s : Sy σ zc R) {t : Term} {c q n : Nat} (hA : ∃ z l, R q n t (on (σ ⬝ hh σ c ⬝ z) l)) :
    ∀ m, m ≤ c → ∃ z l, R (q + (m + 1)) (n + 15 * (m + 1)) t (on (σ ⬝ dd σ (lay σ (c - m)) c ⬝ z) l) := by
  intro m
  induction m with
  | zero =>
    intro _
    obtain ⟨z, l, h0⟩ := hA
    have e := hh_eq σ c
    obtain ⟨z', l', h1⟩ := top_run σ (lay σ c) z
    rw [← e] at h1
    exact ⟨z', l' ++ l, s.to (s.tr h0 (s.tr (s.call (hh σ c :: z :: l)) (s.hd (SameCopy.over h1 l)))) rfl rfl⟩
  | succ m ih =>
    intro hm
    obtain ⟨z, l, h0⟩ := ih (by omega)
    have e : c - m = c - (m + 1) + 1 := by omega
    rw [e] at h0
    obtain ⟨z', l', h1⟩ := down_run σ (lay σ (c - (m + 1))) (hh σ c) (S ⬝ σ ⬝ (S ⬝ S ⬝ lay σ (c - (m + 1) + 1) ⬝ (S ⬝ S ⬝ hh σ c))) z
    have h1' : Hd 15 (zc ⬝ dd σ (lay σ (c - (m + 1) + 1)) c ⬝ z) (on (σ ⬝ dd σ (lay σ (c - (m + 1))) c ⬝ z') l') := by
      have e2 : lay σ (c - (m + 1) + 1) = S ⬝ gw σ ⬝ (S ⬝ S ⬝ lay σ (c - (m + 1))) := hh_eq σ _
      show Hd 15 (zc ⬝ (lay σ (c - (m + 1) + 1) ⬝ (S ⬝ S ⬝ hh σ c) ⬝ (S ⬝ σ ⬝ (S ⬝ S ⬝ lay σ (c - (m + 1) + 1) ⬝ (S ⬝ S ⬝ hh σ c)))) ⬝ z) _
      rw [e2]; rw [e2] at h1; exact h1
    exact ⟨z', l' ++ l, s.to (s.tr h0 (s.tr (s.call (dd σ (lay σ (c - (m + 1) + 1)) c :: z :: l)) (s.hd (SameCopy.over h1' l)))) (by omega) (by omega)⟩
/-- The first arrival of every round: on the top layer `hh σ c`. -/
theorem ud_top (s : Sy σ zc R) (d : Term) : ∀ c, ∃ z l, R (nc c) (sc c) (σ ⬝ nu σ ⬝ d) (on (σ ⬝ hh σ c ⬝ z) l)
  | 0 => by
    obtain ⟨z', l, h1⟩ := first_run σ d
    exact ⟨z', l, s.to (s.tr (s.call [nu σ, d]) (s.hd h1)) rfl rfl⟩
  | c + 1 => by
    obtain ⟨z, l, h0⟩ := ud_down s (ud_top s d c) c (Nat.le_refl c)
    rw [Nat.sub_self] at h0
    obtain ⟨z', l', h1⟩ := turn_run σ (hh σ c) (S ⬝ σ ⬝ (S ⬝ S ⬝ nu σ ⬝ (S ⬝ S ⬝ hh σ c))) z
    exact ⟨z', l' ++ l, s.to (s.tr h0 (s.tr (s.call (dd σ (nu σ) c :: z :: l)) (s.hd (SameCopy.over h1 l))))
      (by show nc c + (c + 1) + (1 + 0) = nc c + (c + 2); omega) (by show sc c + 15 * (c + 1) + (0 + 12) = sc c + (15 * (c + 1) + 12); omega)⟩
/-- Every arrival: round `c`, arrival `i ≤ c + 1`. -/
theorem ud_all (s : Sy σ zc R) (d : Term) (c i : Nat) (hi : i ≤ c + 1) : ∃ z l, R (nc c + i) (sc c + 15 * i) (σ ⬝ nu σ ⬝ d) (on (σ ⬝ ar σ c i ⬝ z) l) := by
  cases i with
  | zero => exact ud_top s d c
  | succ m => exact ud_down s (ud_top s d c) m (Nat.le_of_succ_le_succ hi)
end

/-- **UP AND DOWN.**  `K` marks the text `zc`.  For every `d`, every round `c` and every `i ≤ c + 1`, under any further arguments: in the run of `K (nu K) d` the mark is at the head after exactly `nc c + i` calls and exactly `sc c + 15 i` steps, with first argument `ar K c i`: the top layer `hh K c` (`i = 0`), then one layer down at each arrival, `dd K (hh K (c - i)) c`, and at last the made unit, `dd K (nu K) c` (`i = c + 1`).  So in round `c` the text is called `c + 2` times: first on the top layer `hh K c`, bare; then on each lower layer, and last on the made unit, ALREADY APPLIED to the round's visitor `S S (hh K c)` and to a way back (the term `dd`). -/
theorem updown (d : Term) (c i : Nat) (hi : i ≤ c + 1) : ∃ z l, ∀ r, Run zc (nc c + i) (sc c + 15 * i) (on (K ⬝ nu K ⬝ d) r) (on (K ⬝ ar K c i ⬝ z) (l ++ r)) :=
  let ⟨z, l, h⟩ := ud_all (sy_marks zc) d c i hi; ⟨z, l, fun r => (sy_marks zc).over h r⟩
/-- The same with the text `zc` itself for the mark everywhere: the same steps, the same forms. -/
theorem updown_pure (d : Term) (c i : Nat) (hi : i ≤ c + 1) : ∃ z l, ∀ r, Hd (sc c + 15 * i) (on (zc ⬝ nu zc ⬝ d) r) (on (zc ⬝ ar zc c i ⬝ z) (l ++ r)) :=
  let ⟨z, l, h⟩ := ud_all (sy_pure zc) d c i hi; ⟨z, l, fun r => over h r⟩
/-- Every number of calls from 1 on is `nc c + i` for a round `c` and an `i ≤ c + 1`. -/
theorem nc_cover : ∀ q, 1 ≤ q → ∃ c i, i ≤ c + 1 ∧ q = nc c + i
  | 0, h => absurd h (Nat.not_succ_le_zero 0)
  | 1, _ => ⟨0, 0, Nat.zero_le _, rfl⟩
  | q + 2, _ => by
    obtain ⟨c, i, hi, e⟩ := nc_cover (q + 1) (Nat.succ_le_succ (Nat.zero_le q))
    rcases Nat.lt_or_ge i (c + 1) with h | h
    · exact ⟨c, i + 1, h, by omega⟩
    · exact ⟨c + 1, 0, Nat.zero_le _, by show q + 2 = nc c + (c + 2) + 0; omega⟩
theorem nc_jump (c : Nat) : ∀ k, nc c + (c + 2) ≤ nc (c + 1 + k)
  | 0 => Nat.le_refl _
  | k + 1 => Nat.le_trans (nc_jump c k) (Nat.le_add_right _ _)
/-- **The round and the place are determined by the number of calls**: `nc c + i`, `i ≤ c + 1`, has one decomposition. -/
theorem nc_unique {c c' i i' : Nat} (hi : i ≤ c + 1) (hi' : i' ≤ c' + 1) (e : nc c + i = nc c' + i') : c = c' ∧ i = i' := by
  have key : ∀ {a b j j' : Nat}, j ≤ a + 1 → a < b → nc a + j = nc b + j' → False := by
    intro a b j j' hj hab e
    obtain ⟨k, rfl⟩ : ∃ k, b = a + 1 + k := ⟨b - (a + 1), by omega⟩
    have := nc_jump a k
    omega
  rcases Nat.lt_or_ge c c' with h | h
  · exact (key hi h e).elim
  · rcases Nat.lt_or_ge c' c with h' | h'
    · exact (key hi' h' e.symm).elim
    · obtain rfl := Nat.le_antisymm h' h
      exact ⟨rfl, Nat.add_left_cancel e⟩
/-- **The loop does not end**: a marked run with `q + 1` calls, for every `q`. -/
theorem updown_endless (d : Term) : ∀ q, ∃ m v, Run zc (q + 1) m (K ⬝ nu K ⬝ d) v
  | 0 => ⟨0, _, (Run.hd (.refl _)).next rfl⟩
  | q + 1 => by
    obtain ⟨c, i, hi, e⟩ := nc_cover (q + 1) (Nat.succ_le_succ (Nat.zero_le q))
    obtain ⟨z, l, h⟩ := updown d c i hi
    rw [e]
    exact ⟨_, _, (h []).next ((ReturnBase.hdK_eq _ _).trans rfl)⟩
/-- No marked run from the start ends at a term whose head is neither `S` nor the mark. -/
theorem updown_never (d : Term) {q m : Nat} {v : Term} (h : Run zc q m (K ⬝ nu K ⬝ d) v) : hdS v = true ∨ hdK v = true := by
  cases hs : hdS v with
  | true => exact .inl rfl
  | false =>
    cases hk : hdK v with
    | true => exact .inr rfl
    | false =>
      obtain ⟨m', v', h1⟩ := updown_endless d q
      exact absurd (h.stuck hs hk h1).1 (Nat.not_succ_le_self q)
/-- **Every arrival of the mark is the start or one of `updown`**: a marked run that ends with the mark at the head has no call and no step, or `nc c + i` calls and `sc c + 15 i` steps for a round `c` and an `i ≤ c + 1`. -/
theorem updown_at (d : Term) {q m : Nat} {v : Term} (h : Run zc q m (K ⬝ nu K ⬝ d) v) (hk : hdK v = true) :
    (q = 0 ∧ m = 0) ∨ ∃ c i, i ≤ c + 1 ∧ q = nc c + i ∧ m = sc c + 15 * i := by
  cases q with
  | zero =>
    have h0 : Run zc 1 0 (K ⬝ nu K ⬝ d) (SelfStop.unl zc (K ⬝ nu K ⬝ d)) := (Run.hd (.refl _)).next rfl
    exact .inl ⟨rfl, Nat.le_antisymm (h.le h0 (Nat.lt_succ_self 0)) (Nat.zero_le m)⟩
  | succ q =>
    obtain ⟨c, i, hi, e⟩ := nc_cover (q + 1) (Nat.succ_le_succ (Nat.zero_le q))
    obtain ⟨z, l, h2⟩ := updown d c i hi
    have h2' := h2 []
    rw [← e] at h2'
    exact .inr ⟨c, i, hi, e, Nat.le_antisymm (h.le (h2'.next ((ReturnBase.hdK_eq _ _).trans rfl)) (Nat.lt_succ_self _)) (h2'.le (h.next hk) (Nat.lt_succ_self _))⟩
/-- **ROUND `c` HAS EXACTLY `c + 2` ARRIVALS.**  A marked run from the start with `q ≥ 1` calls that ends with the mark at the head determines a round `c` and a place `i ≤ c + 1` with `q = nc c + i`; they are the only ones, and the run has exactly `sc c + 15 i` steps.  So the arrivals of round `c` are those with `i = 0, …, c + 1` and no others. -/
theorem updown_round (d : Term) {q m : Nat} {v : Term} (h : Run zc q m (K ⬝ nu K ⬝ d) v) (hk : hdK v = true) (hq : 1 ≤ q) :
    ∃ c i, i ≤ c + 1 ∧ q = nc c + i ∧ m = sc c + 15 * i ∧ ∀ c' i', i' ≤ c' + 1 → q = nc c' + i' → c' = c ∧ i' = i := by
  rcases updown_at d h hk with ⟨e, -⟩ | ⟨c, i, hi, e, em⟩
  · rw [e] at hq; exact absurd hq (Nat.not_succ_le_zero 0)
  · exact ⟨c, i, hi, e, em, fun c' i' hi' e' => nc_unique hi' hi (e'.symm.trans e)⟩
/-- **The marked run maps into the pure run** (this one direction), for `d` over `S`. -/
theorem updown_same {d : Term} (hd : PureS d) (u : Term) {q m : Nat} {v : Term} (h : Run zc q m (K ⬝ nu K ⬝ d) v) : Hd m (zc ⬝ nu zc ⬝ d) (er zc u v) := by
  have h1 := h.er u zc_pure
  have e : er zc u (K ⬝ nu K ⬝ d) = zc ⬝ nu zc ⬝ d := by
    show zc ⬝ nu zc ⬝ er zc u d = _
    rw [SelfStop.er_pure u hd]
  rwa [e] at h1

/-! ## Sizes and marks -/

theorem hh_size : ∀ c, sz (hh K c) = 25 + 10 * c
  | 0 => rfl
  | c + 1 => by
    show 1 + sz (gw K) + (1 + 1 + sz (hh K c)) = _
    rw [hh_size c, show sz (gw K) = 7 from rfl]; omega
theorem hh_marks : ∀ c, Race.nK (hh K c) = c + 3
  | 0 => rfl
  | c + 1 => by
    show 0 + Race.nK (gw K) + (0 + 0 + Race.nK (hh K c)) = _
    rw [hh_marks c, show Race.nK (gw K) = 1 from rfl]; omega
theorem occ_app_inv {s f g : Term} (h : Occ s (f ⬝ g)) : s = f ⬝ g ∨ Occ s f ∨ Occ s g := by
  cases h with
  | refl => exact .inl rfl
  | left h => exact .inr (.inl h)
  | right h => exact .inr (.inr h)
theorem hh_not_start {d : Term} (hd : PureS d) (c : Nat) : ¬ Occ (hh K c) (K ⬝ nu K ⬝ d) := by
  intro ho
  have hm := hh_marks c
  rcases occ_app_inv ho with e1 | h1 | h1
  · rw [hh_eq] at e1
    injection e1 with a _
    injection a with b _
    cases b
  · rcases occ_app_inv h1 with e2 | h2 | h2
    · rw [hh_eq] at e2
      injection e2 with a _
      cases a
    · have := UnitMaker.nK_occ h2
      rw [hm] at this
      exact absurd this (by show ¬ c + 3 ≤ 1; omega)
    · have := UnitMaker.nK_occ h2
      rw [hm, show Race.nK (nu K) = 2 from rfl] at this; omega
  · have := UnitMaker.nK_occ h1
    rw [hm, StackTable.nK_pure hd] at this; omega
/-- `zc` has 6 leaves, the made unit `13 + 2 sz σ` (15 for `K`), the layer `hh K c` has `25 + 10 c` leaves and holds the mark exactly `c + 3` times; the start holds the mark exactly 3 times for `d` over `S`, and no layer `hh K c` is a subterm of it. -/
theorem updown_closed : sz zc = 6 ∧ (∀ σ : Term, sz (nu σ) = 13 + 2 * sz σ) ∧ (∀ c, sz (hh K c) = 25 + 10 * c) ∧ (∀ c, Race.nK (hh K c) = c + 3) ∧
    ∀ {d : Term}, PureS d → Race.nK (K ⬝ nu K ⬝ d) = 3 ∧ ∀ c, ¬ Occ (hh K c) (K ⬝ nu K ⬝ d) :=
  ⟨rfl, UnitMaker.sizes.2.2, hh_size, hh_marks, @fun d hd => ⟨by
    show 1 + Race.nK (nu K) + Race.nK d = 3
    rw [show Race.nK (nu K) = 2 from rfl, StackTable.nK_pure hd], hh_not_start hd⟩⟩
end UpDown
