import Ski.ReRead
open Term HnfS

/-!
# A bottom that changes the register between passes: increment with ONE mark in the bottom (Part 2 of the §234 follow-up)

Script: `notes/checks/univ/fb245a_increment.py` (registered prediction, held at the first run, n = 1..5, passes 0..4, steps and
first and second entries).  NOT THE ASKED DESIGN (2a): the asked one had mark-free added layers, `n + k + 1` calls in pass `k`,
and two marks; this one has marked added layers, two calls per added layer, and four marks in the start for `d` mark-free.

THE TERMS (`σ` a name of the text `sg = S S S`).  Bottom `ib σ = S sg (S σ)`: 6 leaves, the name ONCE.  Tower `T = mt (ib σ) n`
(`n` layers `S sg ·` on `ib σ`).  `cc σ T 0 = T`, `cc σ T (k + 1) = S σ (cc σ T k)`.  Pass `p` has the visitor `cc (p + 1)` and
the tower `cc p`: the bottom wraps the whole old visitor `V` into the new one `S σ V`, so the old visitor becomes a new layer.
Start `K (T (cc K T 1)) d`.
THE RULES (all terms, exact steps): `vf_run`: the text on `[S σ C, X]` comes in 3 steps to `σ` on `[X, C X]`; `ml_run`: the text
on `[S σ C V, B]` in 3 steps to `σ` on `[V, C V]`; `ib_run`: the text on `[ib σ (S σ C), B]` in 6 steps to `σ` on
`[S σ (S σ C), C (S σ (S σ C))]`; a mark-free layer as in `UpThenDown.walk_run` (6 steps).
THE THEOREMS (marked run).  `qq n 0 = n + 1`, `qq n (p + 1) = qq n p + n + 2 (p + 1)` (`qq_eq`: `(p + 1) (n + p) + 1`);
`pp n 0 = 6 n + 6`, `pp n (p + 1) = pp n p + 6 n + 6 p + 9` (`pp_eq`: `6 (p + 1) n + 3 (p + 1)^2 + 3`).
* `increment_walk0`: pass 0, for `i ≤ n`: after `i` calls and `6 i` steps on `mt (ib K) (n - i) (cc K T 1)`.
* `increment`: the first arrival of pass `p + 1` is after exactly `qq n p` calls and `pp n p` steps, on
  `[cc K T (p + 2), cc K T p (cc K T (p + 2))]`.
* `increment_visit` (`m ≤ p`): after `qq n p + 2 m` calls and `pp n p + 6 m` steps on `[cc (p + 2), cc (p - m) (cc (p + 2))]`;
  `increment_layer` (`m ≤ p`): after `qq n p + 2 m + 1` calls and `pp n p + 6 m + 3` steps on
  `[cc (p - m) (cc (p + 2)), cc (p + 1) (cc (p - m) (cc (p + 2)))]` (for `m = p` the first entry is `T (cc (p + 2))`);
  `increment_walk` (`i ≤ n`): after `qq n p + 2 p + 1 + i` calls and `pp n p + 6 p + 3 + 6 i` steps on `mt (ib K) (n - i) (cc (p + 2))`.
  So pass 0 makes `n + 1` calls and pass `p + 1` makes `n + 2 (p + 1)` calls (`qq n (p + 1) - qq n p`): `n + 1, n + 2, n + 4, …`.
* `increment_never`: no marked run from the start ends at a term whose head is neither `S` nor the mark.
* `increment_pure`: the pure run (`sg` for the mark) at step `pp n p`: `sg` on `[cc sg T (p + 2), cc sg T p (cc sg T (p + 2))]`.
* `increment_marks`: `ib K` holds the mark once; for `d` mark-free the start holds it FOUR times for every `n`; the visitor
  `cc K T (p + 1)` holds it `p + 2` times.
WHAT THIS IS NOT.
* Not mark-free layers: every added layer `cc K T (k + 1) = S K (cc K T k)` holds the mark, and the copies in the run grow
  (`increment_marks`).  In the PURE run the same terms are mark-free layers `S sg ·` (read off the definitions, not stated).
* Not one call per added layer: an added layer makes two calls (one with the visitor first, `increment_visit`; one on the layer
  below, `increment_layer`).
* Not "these are all the arrivals": no theorem says that the arrivals above are the only ones (no cover/uniqueness proved),
  and no marked run with every number of calls is exhibited; only that the run does not end (`increment_never`).
* No decrement, no exit.  The list behind the first argument is not described except where the theorems say so.  Which copy
  of the mark each call uses is not stated.  For the pure run only the head and the first two arguments at the step `pp n p`.
* Nothing about machines or universality.

AFTER REVIEW.
* Every theorem was checked against the statement given for it above.  The call and step counts (`qq`, `pp`, `qq_eq`,
  `pp_eq`) and the four families of arrivals hold as stated.  The headline theorems depend on `propext` and `Quot.sound` only.
* Correction to "Pass `p` has the visitor `cc (p + 1)` and the tower `cc p`": `cc p` is the visitor's own tower (the
  visitor is `cc (p + 1) = S σ (cc p)`); it is not the part walked in pass `p`.  For `p ≥ 1`, pass `p` starts on
  `[cc (p + 1), cc (p - 1) (cc (p + 1))]`.  It walks the `p - 1` marked layers of `cc (p - 1)` (two calls each), makes one
  visitor-first call, then walks `T` and the bottom.  Pass 0 walks `T` alone.  The bottom wraps the old visitor `V` into the
  new visitor `S σ V`.  The next pass walks the old visitor's tower, and `V` itself is first walked, as a marked layer, two
  passes later.
* Correction to "no marked run with every number of calls is exhibited": the families do cover every number of calls.
  Pass 0 has offsets `0..n` (`increment_walk0`).  Pass `p + 1` has offsets `qq n p + j` for `j = 0 .. 2 p + 1 + n`
  (`increment_visit` gives the even `j ≤ 2 p`, `increment_layer` the odd `j ≤ 2 p + 1`, `increment_walk` gives
  `2 p + 1 .. 2 p + 1 + n`).  Since `qq n (p + 1) = qq n p + (2 p + 1 + n) + 1`, there is no gap.  This is arithmetic on
  the theorem statements and is NOT stated as a theorem here.  It is also NOT stated that the arrival after a given number
  of calls is unique.
* "First arrival of pass `p + 1`" is a name for the arrival after `qq n p` calls.  Passes are defined by these counts, not
  by a theorem.
* Not said above: the text `sg` also occurs UNMARKED in the start.  Each layer head `S sg ·` holds one copy and the bottom
  `ib K = S sg (S K)` holds one, so `T` holds `n + 1` copies.  `T` occurs twice in the start, so for `d` without `sg` the
  start holds `sg` at `2 (n + 1)` positions.  These layer heads come to the head unmarked at every layer walked, and those
  arrivals are not counted as calls.  The count was checked during review and is not stated as a theorem in this module.
  `ReReadText` replaces the text by `tx` for `ReRead` only, not for this increment.
* "Four marks" is `increment_marks` (for `d` mark-free).  The marked run's terms hold more marks as the passes go on (the
  visitor of pass `p` holds `p + 2`), so the run does not have a fixed number of marks.
-/

namespace ReRead2
open PausedCounter (sg Sy sy_marks sy_pure)
open ParityReader (hdS hdK)
open ParityStack (Hd)
open SteeredLoop (on)
open SameCopy (over)
open SelfStop (Run)
open UpThenDown (mt ud_walk)

/-- The increment bottom: one copy of the name. -/
def ib (σ : Term) : Term := S ⬝ sg ⬝ (S ⬝ σ)
/-- `cc 0 = T`; `cc (k + 1) = S σ (cc k)`.  The visitor of pass `p` is `cc (p + 1)`, its tower `cc p`. -/
def cc (σ T : Term) : Nat → Term
  | 0 => T
  | k + 1 => S ⬝ σ ⬝ cc σ T k
/-- Calls before the first arrival of pass `p + 1`. -/
def qq (n : Nat) : Nat → Nat
  | 0 => n + 1
  | p + 1 => qq n p + (n + 2 * (p + 1))
/-- Steps before the first arrival of pass `p + 1`. -/
def pp (n : Nat) : Nat → Nat
  | 0 => 6 * n + 6
  | p + 1 => pp n p + (6 * n + 6 * p + 9)

theorem qq_eq (n : Nat) : ∀ p, qq n p = (p + 1) * (n + p) + 1
  | 0 => by show n + 1 = 1 * (n + 0) + 1; omega
  | p + 1 => by
    show qq n p + (n + 2 * (p + 1)) = _
    rw [qq_eq n p, Nat.add_mul (p + 1) 1 (n + (p + 1)), Nat.one_mul, Nat.mul_add (p + 1) n (p + 1), Nat.mul_add (p + 1) n p,
      Nat.mul_add (p + 1) p 1, Nat.mul_one]
    omega
theorem pp_eq (n : Nat) : ∀ p, pp n p = 6 * ((p + 1) * n) + 3 * ((p + 1) * (p + 1)) + 3
  | 0 => by show 6 * n + 6 = 6 * (1 * n) + 3 * (1 * 1) + 3; omega
  | p + 1 => by
    show pp n p + (6 * n + 6 * p + 9) = _
    rw [pp_eq n p, Nat.add_mul (p + 1) 1 n, Nat.one_mul, Nat.add_mul (p + 1) 1 (p + 1 + 1), Nat.one_mul,
      Nat.mul_add (p + 1) (p + 1) 1, Nat.mul_one]
    omega
theorem qq_ge (n : Nat) : ∀ p, p + 1 ≤ qq n p
  | 0 => by show 1 ≤ n + 1; omega
  | p + 1 => by have := qq_ge n p; show p + 2 ≤ qq n p + (n + 2 * (p + 1)); omega

/-! ## The rules -/

/-- The visitor as first entry: the text on `[S σ C, X]` comes in 3 steps to `σ` on `[X, C X]`. -/
theorem vf_run (σ C X : Term) : Hd 3 (sg ⬝ (S ⬝ σ ⬝ C) ⬝ X) (on (σ ⬝ X ⬝ (C ⬝ X)) [S ⬝ (S ⬝ σ ⬝ C) ⬝ X]) := .of_runH rfl
/-- A marked layer: the text on `[S σ C V, B]` comes in 3 steps to `σ` on `[V, C V]`. -/
theorem ml_run (σ C V B : Term) : Hd 3 (sg ⬝ (S ⬝ σ ⬝ C ⬝ V) ⬝ B) (on (σ ⬝ V ⬝ (C ⬝ V)) [B, S ⬝ (S ⬝ σ ⬝ C ⬝ V) ⬝ B]) := .of_runH rfl
/-- The increment bottom: the text on `[ib σ V, B]`, `V = S σ C`, comes in 6 steps to `σ` on `[S σ V, C (S σ V)]`. -/
theorem ib_run (σ C B : Term) : ∃ l, Hd 6 (sg ⬝ (ib σ ⬝ (S ⬝ σ ⬝ C)) ⬝ B)
    (on (σ ⬝ (S ⬝ σ ⬝ (S ⬝ σ ⬝ C)) ⬝ (C ⬝ (S ⬝ σ ⬝ (S ⬝ σ ⬝ C)))) l) := ⟨[_, _, _], .of_runH rfl⟩

section
variable {σ : Term} {R : Nat → Nat → Term → Term → Prop}

/-- Down the marked layers: from `σ` on `[V, cc (j + m) V]`, `V = S σ D`, after `2 m` calls and `6 m` steps on `[V, cc j V]`. -/
theorem desc (s : Sy σ sg R) (T D : Term) : ∀ m j, ∃ l, R (2 * m) (6 * m) (σ ⬝ (S ⬝ σ ⬝ D) ⬝ (cc σ T (j + m) ⬝ (S ⬝ σ ⬝ D)))
    (on (σ ⬝ (S ⬝ σ ⬝ D) ⬝ (cc σ T j ⬝ (S ⬝ σ ⬝ D))) l)
  | 0, j => ⟨[], s.hd (.refl _)⟩
  | m + 1, j => by
    have h1 := vf_run σ D (cc σ T (j + m + 1) ⬝ (S ⬝ σ ⬝ D))
    have h2 := ml_run σ (cc σ T (j + m)) (S ⬝ σ ⬝ D) (D ⬝ (cc σ T (j + m + 1) ⬝ (S ⬝ σ ⬝ D)))
    obtain ⟨l, h3⟩ := desc s T D m j
    have hA := s.tr (s.call [S ⬝ σ ⬝ D, cc σ T (j + (m + 1)) ⬝ (S ⬝ σ ⬝ D)]) (s.hd h1)
    have hB := s.tr hA (s.tr (s.call [cc σ T (j + m + 1) ⬝ (S ⬝ σ ⬝ D), D ⬝ (cc σ T (j + m + 1) ⬝ (S ⬝ σ ⬝ D)),
      S ⬝ (S ⬝ σ ⬝ D) ⬝ (cc σ T (j + m + 1) ⬝ (S ⬝ σ ⬝ D))]) (s.hd (over h2 _)))
    exact ⟨_, s.to (s.tr hB (s.over h3 _)) (by omega) (by omega)⟩

/-- From `σ` on `[mt (ib σ) n V, B]`, `V = S σ D`: `n + 1` calls and `6 n + 6` steps to `σ` on `[S σ V, D (S σ V)]`. -/
theorem walk_bottom (s : Sy σ sg R) (D B : Term) (n : Nat) : ∃ l, R (n + 1) (6 * n + 6) (σ ⬝ (mt (ib σ) n ⬝ (S ⬝ σ ⬝ D)) ⬝ B)
    (on (σ ⬝ (S ⬝ σ ⬝ (S ⬝ σ ⬝ D)) ⬝ (D ⬝ (S ⬝ σ ⬝ (S ⬝ σ ⬝ D)))) l) := by
  obtain ⟨B', l, h⟩ := ud_walk s (ib σ) D n B
  obtain ⟨l', h1⟩ := ib_run σ D B'
  exact ⟨_, s.to (s.tr h (s.tr (s.call ((ib σ ⬝ (S ⬝ σ ⬝ D)) :: B' :: l)) (s.hd (over h1 l)))) (by omega) (by omega)⟩

/-- The first arrival of pass `p + 1`: after `qq n p` calls and `pp n p` steps, on `[cc (p + 2), cc p (cc (p + 2))]`. -/
theorem i_top (s : Sy σ sg R) (n : Nat) (d : Term) : ∀ p, ∃ l, R (qq n p) (pp n p)
    (σ ⬝ (mt (ib σ) n ⬝ cc σ (mt (ib σ) n) 1) ⬝ d) (on (σ ⬝ cc σ (mt (ib σ) n) (p + 2) ⬝ (cc σ (mt (ib σ) n) p ⬝ cc σ (mt (ib σ) n) (p + 2))) l)
  | 0 => walk_bottom s (mt (ib σ) n) d n
  | p + 1 => by
    obtain ⟨l0, h0⟩ := i_top s n d p
    obtain ⟨l1, h1⟩ := desc s (mt (ib σ) n) (cc σ (mt (ib σ) n) (p + 1)) p 0
    rw [Nat.zero_add] at h1
    have h2 := vf_run σ (cc σ (mt (ib σ) n) (p + 1)) (mt (ib σ) n ⬝ cc σ (mt (ib σ) n) (p + 2))
    obtain ⟨l3, h3⟩ := walk_bottom s (cc σ (mt (ib σ) n) (p + 1)) (cc σ (mt (ib σ) n) (p + 1) ⬝ (mt (ib σ) n ⬝ cc σ (mt (ib σ) n) (p + 2))) n
    have hA := s.tr h0 (s.over h1 l0)
    have hB := s.tr hA (s.tr (s.call (cc σ (mt (ib σ) n) (p + 2) :: mt (ib σ) n ⬝ cc σ (mt (ib σ) n) (p + 2) :: (l1 ++ l0))) (s.hd (over h2 (l1 ++ l0))))
    have hC := s.tr hB (s.over h3 _)
    exact ⟨_, s.to hC (by show _ = qq n p + (n + 2 * (p + 1)); omega) (by show _ = pp n p + (6 * n + 6 * p + 9); omega)⟩

/-- Visitor-first arrivals of pass `p + 1`, `m ≤ p`: after `qq n p + 2 m` calls and `pp n p + 6 m` steps, on `[cc (p + 2), cc (p - m) (cc (p + 2))]`. -/
theorem i_visit (s : Sy σ sg R) (n : Nat) (d : Term) (p : Nat) {m : Nat} (hm : m ≤ p) : ∃ l, R (qq n p + 2 * m) (pp n p + 6 * m)
    (σ ⬝ (mt (ib σ) n ⬝ cc σ (mt (ib σ) n) 1) ⬝ d) (on (σ ⬝ cc σ (mt (ib σ) n) (p + 2) ⬝ (cc σ (mt (ib σ) n) (p - m) ⬝ cc σ (mt (ib σ) n) (p + 2))) l) := by
  obtain ⟨l0, h0⟩ := i_top s n d p
  obtain ⟨l1, h1⟩ := desc s (mt (ib σ) n) (cc σ (mt (ib σ) n) (p + 1)) m (p - m)
  rw [Nat.sub_add_cancel hm] at h1
  exact ⟨_, s.tr h0 (s.over h1 l0)⟩

/-- Layer arrivals of pass `p + 1`, `m ≤ p`: after `qq n p + 2 m + 1` calls and `pp n p + 6 m + 3` steps, on
`[cc (p - m) (cc (p + 2)), cc (p + 1) (cc (p - m) (cc (p + 2)))]`; for `m = p` the first entry is `T (cc (p + 2))`. -/
theorem i_layer (s : Sy σ sg R) (n : Nat) (d : Term) (p : Nat) {m : Nat} (hm : m ≤ p) : ∃ l, R (qq n p + 2 * m + 1) (pp n p + 6 * m + 3)
    (σ ⬝ (mt (ib σ) n ⬝ cc σ (mt (ib σ) n) 1) ⬝ d)
    (on (σ ⬝ (cc σ (mt (ib σ) n) (p - m) ⬝ cc σ (mt (ib σ) n) (p + 2)) ⬝ (cc σ (mt (ib σ) n) (p + 1) ⬝ (cc σ (mt (ib σ) n) (p - m) ⬝ cc σ (mt (ib σ) n) (p + 2)))) l) := by
  obtain ⟨l0, h0⟩ := i_visit s n d p hm
  have h2 := vf_run σ (cc σ (mt (ib σ) n) (p + 1)) (cc σ (mt (ib σ) n) (p - m) ⬝ cc σ (mt (ib σ) n) (p + 2))
  exact ⟨_, s.to (s.tr h0 (s.tr (s.call (cc σ (mt (ib σ) n) (p + 2) :: cc σ (mt (ib σ) n) (p - m) ⬝ cc σ (mt (ib σ) n) (p + 2) :: l0)) (s.hd (over h2 l0)))) (by omega) (by omega)⟩

/-- Walk arrivals of pass `p + 1`, `i ≤ n`: after `qq n p + 2 p + 1 + i` calls and `pp n p + 6 p + 3 + 6 i` steps, on `mt (ib σ) (n - i) (cc (p + 2))`. -/
theorem i_walk (s : Sy σ sg R) (n : Nat) (d : Term) (p : Nat) {i : Nat} (hi : i ≤ n) : ∃ z l, R (qq n p + 2 * p + 1 + i) (pp n p + 6 * p + 3 + 6 * i)
    (σ ⬝ (mt (ib σ) n ⬝ cc σ (mt (ib σ) n) 1) ⬝ d) (on (σ ⬝ (mt (ib σ) (n - i) ⬝ cc σ (mt (ib σ) n) (p + 2)) ⬝ z) l) := by
  obtain ⟨l0, h0⟩ := i_layer s n d p (Nat.le_refl p)
  rw [Nat.sub_self] at h0
  obtain ⟨z, l1, h1⟩ := ReRead.cd_at s (ib σ) (cc σ (mt (ib σ) n) (p + 1))
    (cc σ (mt (ib σ) n) (p + 1) ⬝ (mt (ib σ) n ⬝ cc σ (mt (ib σ) n) (p + 2))) hi
  exact ⟨z, _, s.to (s.tr h0 (s.over h1 _)) (by omega) (by omega)⟩
end

/-- **THE INCREMENT LOOP WITH ONE MARK IN THE BOTTOM** (not the asked design: the added layers are marked).  `K` marks `sg`;
`T = mt (ib K) n`; visitor of pass `p` is `cc K T (p + 1)`, holding the mark `p + 2` times.  For every `n`, `d`, `p`: in the run of
`K (T (cc K T 1)) d` the mark is at the head after exactly `qq n p` calls and `pp n p` steps on `[cc K T (p + 2), cc K T p (cc K T (p + 2))]`. -/
theorem increment (n : Nat) (d : Term) (p : Nat) : ∃ l, ∀ r, Run sg (qq n p) (pp n p) (on (K ⬝ (mt (ib K) n ⬝ cc K (mt (ib K) n) 1) ⬝ d) r)
    (on (K ⬝ cc K (mt (ib K) n) (p + 2) ⬝ (cc K (mt (ib K) n) p ⬝ cc K (mt (ib K) n) (p + 2))) (l ++ r)) :=
  let ⟨l, h⟩ := i_top (sy_marks sg) n d p; ⟨l, fun r => (sy_marks sg).over h r⟩
theorem increment_visit (n : Nat) (d : Term) (p : Nat) {m : Nat} (hm : m ≤ p) : ∃ l, ∀ r, Run sg (qq n p + 2 * m) (pp n p + 6 * m)
    (on (K ⬝ (mt (ib K) n ⬝ cc K (mt (ib K) n) 1) ⬝ d) r)
    (on (K ⬝ cc K (mt (ib K) n) (p + 2) ⬝ (cc K (mt (ib K) n) (p - m) ⬝ cc K (mt (ib K) n) (p + 2))) (l ++ r)) :=
  let ⟨l, h⟩ := i_visit (sy_marks sg) n d p hm; ⟨l, fun r => (sy_marks sg).over h r⟩
theorem increment_layer (n : Nat) (d : Term) (p : Nat) {m : Nat} (hm : m ≤ p) : ∃ l, ∀ r, Run sg (qq n p + 2 * m + 1) (pp n p + 6 * m + 3)
    (on (K ⬝ (mt (ib K) n ⬝ cc K (mt (ib K) n) 1) ⬝ d) r)
    (on (K ⬝ (cc K (mt (ib K) n) (p - m) ⬝ cc K (mt (ib K) n) (p + 2)) ⬝ (cc K (mt (ib K) n) (p + 1) ⬝ (cc K (mt (ib K) n) (p - m) ⬝ cc K (mt (ib K) n) (p + 2)))) (l ++ r)) :=
  let ⟨l, h⟩ := i_layer (sy_marks sg) n d p hm; ⟨l, fun r => (sy_marks sg).over h r⟩
theorem increment_walk (n : Nat) (d : Term) (p : Nat) {i : Nat} (hi : i ≤ n) : ∃ z l, ∀ r, Run sg (qq n p + 2 * p + 1 + i) (pp n p + 6 * p + 3 + 6 * i)
    (on (K ⬝ (mt (ib K) n ⬝ cc K (mt (ib K) n) 1) ⬝ d) r) (on (K ⬝ (mt (ib K) (n - i) ⬝ cc K (mt (ib K) n) (p + 2)) ⬝ z) (l ++ r)) :=
  let ⟨z, l, h⟩ := i_walk (sy_marks sg) n d p hi; ⟨z, l, fun r => (sy_marks sg).over h r⟩
/-- Pass 0: arrival `i ≤ n` after `i` calls and `6 i` steps on `mt (ib K) (n - i) (cc K T 1)`. -/
theorem increment_walk0 (n : Nat) (d : Term) {i : Nat} (hi : i ≤ n) : ∃ z l, ∀ r, Run sg i (6 * i)
    (on (K ⬝ (mt (ib K) n ⬝ cc K (mt (ib K) n) 1) ⬝ d) r) (on (K ⬝ (mt (ib K) (n - i) ⬝ cc K (mt (ib K) n) 1) ⬝ z) (l ++ r)) :=
  let ⟨z, l, h⟩ := ReRead.cd_at (sy_marks sg) (ib K) (mt (ib K) n) d hi; ⟨z, l, fun r => (sy_marks sg).over h r⟩
/-- The pure run (`sg` for the mark everywhere): at the same steps `sg` is at the head on `[cc sg T (p + 2), cc sg T p (cc sg T (p + 2))]`. -/
theorem increment_pure (n : Nat) (d : Term) (p : Nat) : ∃ l, ∀ r, Hd (pp n p) (on (sg ⬝ (mt (ib sg) n ⬝ cc sg (mt (ib sg) n) 1) ⬝ d) r)
    (on (sg ⬝ cc sg (mt (ib sg) n) (p + 2) ⬝ (cc sg (mt (ib sg) n) p ⬝ cc sg (mt (ib sg) n) (p + 2))) (l ++ r)) :=
  let ⟨l, h⟩ := i_top (sy_pure sg) n d p; ⟨l, fun r => over h r⟩
/-- No marked run from the start ends at a term whose head is neither `S` nor the mark. -/
theorem increment_never (n : Nat) (d : Term) {q m : Nat} {v : Term} (h : Run sg q m (K ⬝ (mt (ib K) n ⬝ cc K (mt (ib K) n) 1) ⬝ d) v) :
    hdS v = true ∨ hdK v = true := by
  cases hs : hdS v with
  | true => exact .inl rfl
  | false =>
    cases hk : hdK v with
    | true => exact .inr rfl
    | false =>
      obtain ⟨l, h1⟩ := increment n d q
      exact absurd (Nat.le_trans (qq_ge n q) (h.stuck hs hk (h1 [])).1) (Nat.not_succ_le_self q)

theorem mt_nK1 : ∀ j, Race.nK (mt (ib K) j) = 1
  | 0 => rfl
  | j + 1 => by show 0 + (0 + (0 + 0 + 0)) + Race.nK (mt (ib K) j) = 1; rw [mt_nK1 j]
theorem cc_nK (n : Nat) : ∀ k, Race.nK (cc K (mt (ib K) n) k) = k + 1
  | 0 => mt_nK1 n
  | k + 1 => by show 0 + 1 + Race.nK (cc K (mt (ib K) n) k) = k + 2; rw [cc_nK n k]; omega
/-- **Marks**: the bottom `ib K` holds the mark once; for `d` mark-free the start holds it exactly FOUR times for every `n`
(head; the bottom in the walked tower; the visitor's own mark and the bottom in its tower); the visitor of pass `p` holds it `p + 2` times. -/
theorem increment_marks {d : Term} (hd : Race.nK d = 0) (n : Nat) : Race.nK (ib K) = 1 ∧
    Race.nK (K ⬝ (mt (ib K) n ⬝ cc K (mt (ib K) n) 1) ⬝ d) = 4 ∧ ∀ p, Race.nK (cc K (mt (ib K) n) (p + 1)) = p + 2 := by
  refine ⟨rfl, ?_, fun p => cc_nK n (p + 1)⟩
  show 1 + (Race.nK (mt (ib K) n) + Race.nK (cc K (mt (ib K) n) 1)) + Race.nK d = 4
  rw [mt_nK1 n, cc_nK n 1, hd]

end ReRead2
