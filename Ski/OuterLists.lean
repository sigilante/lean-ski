import Ski.ShiftLaw
open Term HnfS

/-!
# Goal P, part 3d: the concrete outer lists of the two calls, and where each first contact leads

Notes: `notes/P3-ORBIT-ALGEBRA.md` (Goal P; `ReLoop`, `TwoCalls`, `ShiftLaw`).

**Proved here** (all by running the terms; every statement holds for all `w t y u` and all further arguments).
* `end_cl_list`, `end_letter_list`: the existential lists of `ReLoop.end_cl` (7 items) and `ReLoop.end_letter`
  (11 items) made explicit: call 1 is `w ⬝ P₁ ⬝ L1 ⬝ r`, call 2 is `w ⬝ P₂ ⬝ L2 ⬝ r'` (`L1`, `L2` below; `r`, `r'`
  the unknown context stacks).
* `two_contacts` (any `w`, no equal-length assumption): if the open run of `w` on `N ≤ 8 + |r|, 12 + |r'|`
  variables puts `x i` at its head in `k` steps, then in `k` steps call 1 reaches entry `i` of `P₁ :: L1 ++ r` and
  call 2 entry `i` of `P₂ :: L2 ++ r'`, on instances of the same open arguments.
* The table (what each entry does when it is at the head; first non-`S` head, steps):

  | i | call 1 entry → head            | call 2 entry → head            |
  |---|--------------------------------|--------------------------------|
  | 0 | `P₁` → its argument `a` (5)    | `P₂` → its argument `a` (5)    |
  | 1 | `rd (w P₁)` → `w` (38)         | `y (w P₂)`: the letter `y` (0) |
  | 2 | `hl w t (w P₁)` → `w` (5)      | `X₂ (w P₂)` → `w` (7)          |
  | 3 | `rd …` → `w` (38)              | `y …`: the letter `y` (0)      |
  | 4 | `t P₁`: **`t`** (0)            | `nn u P₂` → its argument `a` (7) |
  | 5 | `w P₁ …`: `w` (0)              | `w P₂ …`: `w` (0)              |
  | 6 | `S (hl w t) P₁` → `a` (6)      | `u (cv w (nn u)) P₂`: `u` (0)  |
  | 7 | `t (hl w t)`: **`t`** (0)      | `cv w (nn u) X₂` → `w` (12)    |
  | 8–11 | context `r`, unknown        | `w` (17, 0, 20 with one argument, 0) |

  Proved: row 0 is `TwoCalls.pair_rule`; the 0-step cells hold by the definition of the entries; the runs in rows
  1, 2, 4, 6, 7 are `c1_rd`, `c1_side`, `c1_six`, `c2_side`, `c2_four`, `c2_seven`.  Row 3, call 1, follows in one line from `c1_rd` with the context `A :: B :: r` (checked by the Wizard, not stated as a theorem); rows 9 and 11, call 2, are 0-step by definition. NOT proved: rows 8 and 10, call 2
  : these were run by `#eval` on the open terms
  (`notes/checks/p3/twocall/outer_rows.lean`, `.out`).

**What this shows.**  Call 1 reaches `t` at once only at `i = 4, 7`; there call 2 hands control to `w`'s next
handed argument (`i = 4`) or calls `w` again (`i = 7`).  Every row ends at the head `w` (re-entry), a handed
argument, `t`, `u` or the letter `y`, never directly at the rebuild `rr q t u ⬝ hl Y (S S (rr q t u))` (whose run
heads for `q`), unless one of the free terms `t`, `u`, `y`, a handed argument or the re-entered `w` produces it.
So the two calls are NOT decided entry by entry: in most rows the decision moves to a re-entry of `w` or to a
handed argument.

**A correction to the `ShiftLaw` model** (and `shift_channel` is vacuous altogether: `RowFour.shift_channel_vacuous`).  `ShiftLaw.shift_channel` runs the SAME closed `B` in both calls.  In the
real calls `B` is the argument `w` hands to a pair (row 0), an instance of one open term `g` by two different
instantiations, and by `ShiftLaw.contact_args` its rightmost leaf is a variable, i.e. `P` or an entry of `L ++ r`,
which in general differ between the calls (for variables of index ≤ 7 they always differ; for index ≥ 8 the entries are context items and can coincide).  So B is in general two different instances of one open term, and the same-B case of ShiftLaw is not the general one; a
`two_calls_obstructed_closedB` would cover only that special case; it is NOT stated.  Also `|L1| = 7 ≠
11 = |L2|`, so equal stack lengths do not hold; `two_contacts` does without them.

**Not proved.**  `two_calls_obstructed` (for any `w`); what `w` does when it is called again; what handed
arguments, `y`, `u` and the context stacks do.  Nothing here is about universality.
-/

namespace OuterLists
open OpenLetter hiding G
open OwnRacer hiding G
open S10 ParityReader ParityStack SteeredLoop RaceRound SelfStop SameCopy
open FirstReader (hl re)
open LastingPair (cv)
open StackTable (fm)
open ReusedLoop (rd)

/-- The pair of call 1 (`ReLoop.end_cl`). -/
def P1 (w t : Term) : Term := hl rd (hl w t)
/-- The pair of call 2 (`ReLoop.end_letter`), with second side `X2`. -/
def X2 (w u : Term) : Term := nn u ⬝ (cv w ⬝ nn u)
def P2 (w y u : Term) : Term := hl y (X2 w u)

/-- The 7 entries behind `P₁` in call 1. -/
def L1 (w t : Term) : List Term :=
  [rd ⬝ (w ⬝ P1 w t), hl w t ⬝ (w ⬝ P1 w t),
   rd ⬝ (w ⬝ P1 w t) ⬝ (w ⬝ P1 w t ⬝ (rd ⬝ (w ⬝ P1 w t))) ⬝ (hl w t ⬝ (w ⬝ P1 w t)),
   t ⬝ P1 w t, w ⬝ P1 w t ⬝ (P1 w t ⬝ (w ⬝ P1 w t)) ⬝ (t ⬝ P1 w t), S ⬝ hl w t ⬝ P1 w t, t ⬝ hl w t]

/-- The argument `F` of the letter's frame in call 2. -/
def F2 (w y u : Term) : Term := fm y ⬝ nn u ⬝ (cv w ⬝ nn u)

/-- The 11 entries behind `P₂` in call 2. -/
def L2 (w y u : Term) : List Term :=
  [y ⬝ (w ⬝ P2 w y u), X2 w u ⬝ (w ⬝ P2 w y u),
   y ⬝ (w ⬝ P2 w y u) ⬝ (w ⬝ P2 w y u ⬝ (y ⬝ (w ⬝ P2 w y u))) ⬝ (X2 w u ⬝ (w ⬝ P2 w y u)),
   nn u ⬝ P2 w y u, w ⬝ P2 w y u ⬝ (P2 w y u ⬝ (w ⬝ P2 w y u)) ⬝ (nn u ⬝ P2 w y u),
   u ⬝ (cv w ⬝ nn u) ⬝ P2 w y u, cv w ⬝ nn u ⬝ X2 w u,
   P2 w y u ⬝ (X2 w u ⬝ P2 w y u) ⬝ (cv w ⬝ nn u ⬝ X2 w u),
   w ⬝ F2 w y u, nn u ⬝ F2 w y u, w ⬝ F2 w y u ⬝ (F2 w y u ⬝ (w ⬝ F2 w y u)) ⬝ (nn u ⬝ F2 w y u)]

theorem L1_length (w t : Term) : (L1 w t).length = 7 := rfl
theorem L2_length (w y u : Term) : (L2 w y u).length = 11 := rfl

set_option maxRecDepth 8000 in
/-- **Call 1, explicit**: `ReLoop.end_cl` with its list. -/
theorem end_cl_list (w t : Term) (r : List Term) :
    Hd 15 (on (ReusedLoop.cl ⬝ cv w ⬝ t) r) (on (w ⬝ P1 w t) (L1 w t ++ r)) :=
  over (Hd.of_runH rfl) r

set_option maxRecDepth 8000 in
/-- **Call 2, explicit**: `ReLoop.end_letter` with its list. -/
theorem end_letter_list (w y u : Term) (r : List Term) :
    Hd 23 (on (cv w ⬝ nn u ⬝ F2 w y u) r) (on (w ⬝ P2 w y u) (L2 w y u ++ r)) :=
  over (Hd.of_runH rfl) r

/-! ## Where each entry leads when it is at the head -/

set_option maxRecDepth 8000 in
/-- Row 1 (and 3), call 1: `rd` calls `w` again. -/
theorem c1_rd (w t : Term) (r : List Term) : ∃ r', Hd 38 (on (rd ⬝ (w ⬝ P1 w t)) r) (on w r') := by
  have h : ∃ l, Hd 38 (rd ⬝ (w ⬝ P1 w t)) (on w l) :=
    ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
set_option maxRecDepth 8000 in
/-- Row 2, call 1: the second side `hl w t` calls `w` again. -/
theorem c1_side (w t : Term) (r : List Term) : ∃ r', Hd 5 (on (hl w t ⬝ (w ⬝ P1 w t)) r) (on w r') := by
  have h : ∃ l, Hd 5 (hl w t ⬝ (w ⬝ P1 w t)) (on w l) := ⟨[_, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
set_option maxRecDepth 8000 in
/-- Row 6, call 1: control passes to the next argument. -/
theorem c1_six (w t a : Term) (r : List Term) : ∃ r', Hd 6 (on (S ⬝ hl w t ⬝ P1 w t ⬝ a) r) (on a r') := by
  have h : ∃ l, Hd 6 (S ⬝ hl w t ⬝ P1 w t ⬝ a) (on a l) := ⟨[_, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
set_option maxRecDepth 8000 in
/-- Row 2, call 2: the second side `X₂` calls `w` again. -/
theorem c2_side (w y u : Term) (r : List Term) : ∃ r', Hd 7 (on (X2 w u ⬝ (w ⬝ P2 w y u)) r) (on w r') := by
  have h : ∃ l, Hd 7 (X2 w u ⬝ (w ⬝ P2 w y u)) (on w l) := ⟨[_, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
set_option maxRecDepth 8000 in
/-- Row 4, call 2: control passes to the next argument (where call 1 is at `t`). -/
theorem c2_four (w y u a : Term) (r : List Term) : ∃ r', Hd 7 (on (nn u ⬝ P2 w y u ⬝ a) r) (on a r') := by
  have h : ∃ l, Hd 7 (nn u ⬝ P2 w y u ⬝ a) (on a l) := ⟨[_, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
set_option maxRecDepth 8000 in
/-- Row 7, call 2: `w` is called again (where call 1 is at `t`). -/
theorem c2_seven (w u : Term) (r : List Term) : ∃ r', Hd 12 (on (cv w ⬝ nn u ⬝ X2 w u) r) (on w r') := by
  have h : ∃ l, Hd 12 (cv w ⬝ nn u ⬝ X2 w u) (on w l) := ⟨[_, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩

/-! ## The first contact in both calls -/

open StallLaw in
/-- **Both first contacts** (no equal-length assumption): if the open run of `w` on `N` variables first puts
`x i` at its head after `k` steps, call 1 is at entry `i` of `P₁ :: L1 ++ r` and call 2 at entry `i` of
`P₂ :: L2 ++ r'`, on instances of the same open arguments, each ending in a variable `x j`, `j ≥ i`. -/
theorem two_contacts (w : Term) {N k i : Nat} {g : Tm} (h : trun k (ton (cl w) (xs 0 N)) = some g)
    (hi : TwoCalls.hd g = .x i) (t y u : Term) (r r' : List Term)
    (h1 : N ≤ 8 + r.length) (h2 : N ≤ 12 + r'.length) :
    ∃ l : List Tm, (∀ A ∈ l, ∃ j, i ≤ j ∧ ShiftLaw.rl A = .x j) ∧
      Hd k (on (w ⬝ P1 w t) (L1 w t ++ r)) (on ((P1 w t :: (L1 w t ++ r)).getD i .S)
        (l.map (inst fun j => (P1 w t :: (L1 w t ++ r)).getD j .S) ++ (P1 w t :: (L1 w t ++ r)).drop N)) ∧
      Hd k (on (w ⬝ P2 w y u) (L2 w y u ++ r')) (on ((P2 w y u :: (L2 w y u ++ r')).getD i .S)
        (l.map (inst fun j => (P2 w y u :: (L2 w y u ++ r')).getD j .S) ++ (P2 w y u :: (L2 w y u ++ r')).drop N)) := by
  obtain ⟨l, hg, hl⟩ := ShiftLaw.contact_args w N k h hi
  refine ⟨l, hl, ?_, ?_⟩
  · have c := ShiftLaw.contact_inst w h (P1 w t :: (L1 w t ++ r))
      (by simp only [List.length_cons, List.length_append, L1_length]; omega)
    rw [hg, inst_ton] at c; rw [ShiftLaw.on_cat ((P1 w t :: (L1 w t ++ r)).getD i .S)]
    exact c
  · have c := ShiftLaw.contact_inst w h (P2 w y u :: (L2 w y u ++ r'))
      (by simp only [List.length_cons, List.length_append, L2_length]; omega)
    rw [hg, inst_ton] at c; rw [ShiftLaw.on_cat ((P2 w y u :: (L2 w y u ++ r')).getD i .S)]
    exact c

end OuterLists
