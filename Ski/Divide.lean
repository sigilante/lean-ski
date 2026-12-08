import Ski.Race
open Term HnfS

/-!
# A race that restores the number in front: a counter, and division (UNIV-P4-FEEDBACK §91)

Notes: `notes/UNIV-P4-FEEDBACK.md` §91–§92, `notes/checks/univ/fb110_divide.py`, `fb111_why.py`.

**Setting.**  As in `Race`: plain head reduction, `Hd n t t'`, `on t r`, letters `L c N` with
`L c N B A →⁴ A (N A) (c A (N A)) (B A)`, numbers `num cs P`, half numbers `num cs P B`.

**Numbers as codes.**  `U ds P` has the letters `ds` (any codes, `k` of them) on the base `S (uu P)`, where `uu P` is the address
of the cells `W`, `S S`, then `P`.  It stands in front and races the number behind it.  If a letter of the number behind has a
number `U'` as its code, the second argument it hands to its visitor `A` is `U' A (N A)`: a new race of a whole `U'` against the
rest `N`.
* `restore`: the cells at `uu P`, run on a half number `L c N s`, start `c A (N A) ⋯` in `19` steps.
* `jump`: the number `U` with `k` letters in front takes off `k` letters of the number behind, and the code of the next letter
  comes to the front, in `8 k + 20` steps; the codes may be any terms.

**The counter law.**  `Tc k ks` has the number `k` in front, and behind it a number whose letters have the numbers `ks` as codes,
with one marker `K` at its base.  `pass c ks` reads the list once with one counter `c`: at `0` it loads the next entry, otherwise
it subtracts one and ignores the entry; it accepts if the counter is `0` at the end.  `counter`, `counter_stops`: the marker comes
to the head of `Tc k ks`, and the head run stops, iff `pass k ks` accepts; otherwise the run is endless (`counter_no`).

**Division** is the case of equal codes: `V ds P v l` has `l` letters with the code `U ds P` on the base `S v`.
* `round`: `U B (V_l X) ⋯` goes to `U B' (V_{l - (k + 1)} X') ⋯` in exactly `8 k + 20` steps, if `k + 1 ≤ l`; `rounds`: `q` times.
* `run_dvd`, `run_not`: the whole run, for every `k` and `l`, with `q = l / (k + 1)` and `r = l % (k + 1)`.  The head is at `v`
  with `full P v s = S (S S P (S v s))` on top after `q (8 k + 20) + 8 k + 10` steps if `r = k`, and with the half number that is
  left of `U`, of size `k - r - 1`, after `q (8 k + 20) + 8 r + 5` steps otherwise.  If the head of `v` is `S`, this arrival need
  not be the first.  `dvd_iff`: `r = k` iff `k + 1 ∣ l + 1`.
* `divides`, `divides_stops`: for `T k l = Tc k [k, …, k]` the marker comes to the head, and the head run stops, iff
  `k + 1 ∣ l + 1`.  `yes`: the exact step of its first arrival.

**The cell at `v`.**  There stands the cell `β`, then the marker, which is inert as in `Race`.
* `at_full`: on `full P v s` the marker comes to the head in `14` steps.
* `at_half`, `at_zero`: on a half number with a letter `L d N` the code `d` comes to the head in `18` steps, and on the half
  number `S (uu P) y` of size `0` the address `P` in `33` steps.  So for `d = P = O`, which has an endless run, the run is endless.

Not formal: the relation `k + 1 ∣ l + 1` is not semilinear.  Semilinear sets are the Presburger-definable ones (Ginsburg and
Spanier), so otherwise the set of all `l` such that no `k` with `0 < k < l` has `k + 1 ∣ l + 1` would be eventually periodic; but
it is, up to `l = 0`, the set of all `l` with `l + 1` prime.

**What this is not.**
* The terms are given, not made by a tape.  `T k l` has `13 k l + 13 k + 23 l + 28` leaves (`sz_T`), and `k` is written into it
  `l + 1` times.  Given such a term, one counter that reads it once decides the relation; that is the counter law.  So although
  the relation is not semilinear in `k` and `l`, nothing follows for the set of terms that stop beyond what `Race` has: it is not
  a regular tree language.  No class of tree languages with counters, equality tests or copying is excluded.
* For a fixed `k` the set of all `l` with `k + 1 ∣ l + 1` is periodic, and nothing is said about one number made by one rule in a
  fixed context.  With codes that depend on the position, a family in one parameter can have any infinite set as its stopping
  set (by the counter law, with the gaps as codes and the least element in front; not formal), even one that is not computable.  So a stopping
  set of such a family that is not periodic is no sign of computing power.
* Stopping is decidable on all these terms; nothing here shows that it is undecidable in general, and there is no claim about
  universality.
-/

namespace Divide
open S10 ParityReader ParitySwitch ParityStack SteeredLoop Race

/-- The cells `W`, `S S`, then `P`. -/
def uu (P : Term) : Term := Successor.W ⬝ (S ⬝ S ⬝ P)

theorem uu_tape (P : Term) : uu P = tape [Successor.W, S ⬝ S] P := rfl

/-- The number in front, restored in each round: the letters `ds` on the base `S (uu P)`. -/
def U (ds : List Term) (P : Term) : Term := num ds (S ⬝ uu P)

/-- The number that is divided: `l` letters with the code `U ds P`, on the base `S v`. -/
def V (ds : List Term) (P v : Term) (l : Nat) : Term := num (List.replicate l (U ds P)) (S ⬝ v)

theorem V_drop (ds : List Term) (P v : Term) (l k : Nat) :
    num ((List.replicate l (U ds P)).drop k) (S ⬝ v) = V ds P v (l - k) := by
  rw [List.drop_replicate, V]

/-- **The code is run on the visitor and the rest.** -/
theorem restore (P c N s : Term) (r : List Term) : ∃ A r', Hd 19 (on (uu P ⬝ (L c N ⬝ s)) r) (on (c ⬝ A ⬝ (N ⬝ A)) r') := by
  have h : ∃ A a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉, Hd 19 (uu P ⬝ (L c N ⬝ s))
      (c ⬝ A ⬝ (N ⬝ A) ⬝ a₁ ⬝ a₂ ⬝ a₃ ⬝ a₄ ⬝ a₅ ⬝ a₆ ⬝ a₇ ⬝ a₈ ⬝ a₉) := ⟨_, _, _, _, _, _, _, _, _, _, .of_runH rfl⟩
  obtain ⟨A, a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, h⟩ := h
  exact ⟨A, a₁ :: a₂ :: a₃ :: a₄ :: a₅ :: a₆ :: a₇ :: a₈ :: a₉ :: r, h.apps r⟩

/-- The entry on top at `v` when nothing is left over. -/
def full (P v s : Term) : Term := S ⬝ (S ⬝ S ⬝ P ⬝ (S ⬝ v ⬝ s))

theorem restore_zero (P v s : Term) (r : List Term) : ∃ r', Hd 9 (on (uu P ⬝ (S ⬝ v ⬝ s)) r) (on (v ⬝ full P v s) r') := by
  have h : ∃ a₁ a₂ a₃ a₄, Hd 9 (uu P ⬝ (S ⬝ v ⬝ s)) (v ⬝ full P v s ⬝ a₁ ⬝ a₂ ⬝ a₃ ⬝ a₄) := ⟨_, _, _, _, .of_runH rfl⟩
  obtain ⟨a₁, a₂, a₃, a₄, h⟩ := h
  exact ⟨a₁ :: a₂ :: a₃ :: a₄ :: r, h.apps r⟩

/-! ## The rounds -/

/-- **One round, any codes**: the number in front takes off as many letters as it has, and the code of the next letter comes to
the front. -/
theorem jump (ds pre vs : List Term) (c P Q B X : Term) (hp : pre.length = ds.length) (r : List Term) : ∃ A r',
    Hd (8 * ds.length + 20) (on (U ds P ⬝ B ⬝ (num (pre ++ c :: vs) Q ⬝ X)) r) (on (c ⬝ A ⬝ (num vs Q ⬝ A)) r') := by
  obtain ⟨X₁, r₁, h1⟩ := branch_le (uu P) Q ds (pre ++ c :: vs) (by rw [List.length_append]; omega) B X r
  rw [← hp, List.drop_left] at h1
  obtain ⟨A, r₂, h2⟩ := restore P c (num vs Q) X₁ r₁
  exact ⟨A, r₂, by rw [← hp]; exact h1.trans h2⟩

/-- **One round, equal codes**: the number behind loses `k + 1` letters, and the one in front is whole again. -/
theorem round (ds : List Term) (P v B X : Term) (l : Nat) (r : List Term) : ∃ B' X' r',
    Hd (8 * ds.length + 20) (on (U ds P ⬝ B ⬝ (V ds P v (l + (ds.length + 1)) ⬝ X)) r)
      (on (U ds P ⬝ B' ⬝ (V ds P v l ⬝ X')) r') := by
  have e : List.replicate (l + (ds.length + 1)) (U ds P) =
      List.replicate ds.length (U ds P) ++ U ds P :: List.replicate l (U ds P) := by
    rw [← List.replicate_succ, List.replicate_append_replicate]; congr 1; omega
  obtain ⟨A, r', h⟩ := jump ds (List.replicate ds.length (U ds P)) (List.replicate l (U ds P)) (U ds P) P (S ⬝ v) B X
    List.length_replicate r
  rw [← e] at h
  exact ⟨A, A, r', h⟩

theorem rounds (ds : List Term) (P v : Term) (m : Nat) : ∀ (q : Nat) (B X : Term) (r : List Term), ∃ B' X' r',
    Hd (q * (8 * ds.length + 20)) (on (U ds P ⬝ B ⬝ (V ds P v (m + q * (ds.length + 1)) ⬝ X)) r)
      (on (U ds P ⬝ B' ⬝ (V ds P v m ⬝ X')) r')
  | 0, B, X, r => ⟨B, X, r, by rw [Nat.zero_mul, Nat.zero_mul]; exact .refl _⟩
  | q + 1, B, X, r => by
    obtain ⟨B₁, X₁, r₁, h1⟩ := round ds P v B X (m + q * (ds.length + 1)) r
    obtain ⟨B₂, X₂, r₂, h2⟩ := rounds ds P v m q B₁ X₁ r₁
    have e : m + (q + 1) * (ds.length + 1) = m + q * (ds.length + 1) + (ds.length + 1) := by rw [Nat.succ_mul, Nat.add_assoc]
    rw [e]
    exact ⟨B₂, X₂, r₂, (h1.trans h2).cast (by rw [Nat.succ_mul q (8 * ds.length + 20)]; exact Nat.add_comm _ _)⟩

theorem split (l k : Nat) : l % (k + 1) + l / (k + 1) * (k + 1) = l := by
  rw [Nat.mul_comm]; exact Nat.mod_add_div l (k + 1)

/-- **The whole run, nothing left over.** -/
theorem run_dvd (ds : List Term) (P v B X : Term) (l : Nat) (r : List Term) (h : l % (ds.length + 1) = ds.length) : ∃ s r',
    Hd (l / (ds.length + 1) * (8 * ds.length + 20) + (8 * ds.length + 10)) (on (U ds P ⬝ B ⬝ (V ds P v l ⬝ X)) r)
      (on (v ⬝ full P v s) r') := by
  obtain ⟨B₁, X₁, r₁, h1⟩ := rounds ds P v (l % (ds.length + 1)) (l / (ds.length + 1)) B X r
  rw [split, h] at h1
  obtain ⟨X₂, r₂, h2⟩ := branch_le (uu P) (S ⬝ v) ds (List.replicate ds.length (U ds P))
    (by rw [List.length_replicate]; exact Nat.le_refl _) B₁ X₁ r₁
  rw [V_drop, Nat.sub_self] at h2
  obtain ⟨r₃, h3⟩ := restore_zero P v X₂ r₂
  exact ⟨X₂, r₃, (h1.trans (h2.trans h3)).cast (by omega)⟩

/-- **The whole run, something left over**: what is left of `U` is on top at `v`. -/
theorem run_not (ds : List Term) (P v B X : Term) (l : Nat) (r : List Term) (h : l % (ds.length + 1) ≠ ds.length) : ∃ Y r',
    Hd (l / (ds.length + 1) * (8 * ds.length + 20) + (8 * (l % (ds.length + 1)) + 5))
      (on (U ds P ⬝ B ⬝ (V ds P v l ⬝ X)) r) (on (v ⬝ (U (ds.drop (l % (ds.length + 1) + 1)) P ⬝ Y)) r') := by
  obtain ⟨B₁, X₁, r₁, h1⟩ := rounds ds P v (l % (ds.length + 1)) (l / (ds.length + 1)) B X r
  rw [split] at h1
  have hl : l % (ds.length + 1) < ds.length + 1 := Nat.mod_lt l (Nat.succ_pos ds.length)
  obtain ⟨Y, r₂, h2⟩ := branch_lt (S ⬝ uu P) v ds (List.replicate (l % (ds.length + 1)) (U ds P))
    (by rw [List.length_replicate]; omega) B₁ X₁ r₁
  rw [List.length_replicate] at h2
  exact ⟨Y, r₂, h1.trans h2⟩

/-- Nothing is left over iff `k + 1` divides `l + 1`. -/
theorem dvd_iff (k l : Nat) : k + 1 ∣ l + 1 ↔ l % (k + 1) = k := by
  have hs := split l k
  have hl : l % (k + 1) < k + 1 := Nat.mod_lt l (Nat.succ_pos k)
  constructor
  · intro h
    have h2 : k + 1 ∣ l / (k + 1) * (k + 1) + (l % (k + 1) + 1) := by
      rw [show l / (k + 1) * (k + 1) + (l % (k + 1) + 1) = l + 1 by omega]; exact h
    have h3 := Nat.le_of_dvd (Nat.succ_pos _) ((Nat.dvd_add_right (Nat.dvd_mul_left _ _)).1 h2)
    omega
  · intro h
    refine ⟨l / (k + 1) + 1, ?_⟩
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm]
    omega

/-! ## The cell `β` at `v` -/

/-- Nothing left over: the cell after `β` comes to the head. -/
theorem at_full (M P s : Term) (r : List Term) : ∃ A r', Hd 14 (on (β ⬝ M ⬝ full P (β ⬝ M) s) r) (on (M ⬝ A) r') := by
  have h : ∃ A B, Hd 14 (β ⬝ M ⬝ full P (β ⬝ M) s) (on (M ⬝ A) B) := ⟨_, [_, _, _, _, _, _], .of_runH rfl⟩
  obtain ⟨A, B, h⟩ := h
  have h' := h.apps r
  rw [← List.foldl_append] at h'
  exact ⟨A, B ++ r, h'⟩

/-- A letter left over: its code comes to the head. -/
theorem at_half (M d N y : Term) (r : List Term) : ∃ r', Hd 18 (on (β ⬝ M ⬝ (L d N ⬝ y)) r) (on d r') := by
  have h : ∃ B, Hd 18 (β ⬝ M ⬝ (L d N ⬝ y)) (on d B) := ⟨[_, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  obtain ⟨B, h⟩ := h
  have h' := h.apps r
  rw [← List.foldl_append] at h'
  exact ⟨B ++ r, h'⟩

/-- The base of `U` left over: the address `P` comes to the head. -/
theorem at_zero (M P y : Term) (r : List Term) : ∃ r', Hd 33 (on (β ⬝ M ⬝ (S ⬝ uu P ⬝ y)) r) (on P r') := by
  have h : ∃ B, Hd 33 (β ⬝ M ⬝ (S ⬝ uu P ⬝ y)) (on P B) := ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  obtain ⟨B, h⟩ := h
  have h' := h.apps r
  rw [← List.foldl_append] at h'
  exact ⟨B ++ r, h'⟩

/-- With endless codes and an endless `P`, what is left of `U` runs for ever. -/
theorem endless_left {P : Term} (hP : Endless P) (M y : Term) (r : List Term) : ∀ {ds : List Term}, (∀ d ∈ ds, Endless d) →
    Endless (on (β ⬝ M ⬝ (U ds P ⬝ y)) r)
  | [], _ => by
    obtain ⟨r', h⟩ := at_zero M P y r
    exact .of_hd h (hP.apps r')
  | d :: ds, hd => by
    obtain ⟨r', h⟩ := at_half M d (num ds (S ⬝ uu P)) y r
    exact .of_hd h ((hd d (List.mem_cons_self ..)).apps r')

/-! ## The counter law -/

/-- The codes of the number `k`: `k` times the endless `O`. -/
abbrev Ok (k : Nat) : List Term := List.replicate k O

/-- The number `k`, with `O` for its codes and for `P`. -/
def Uk (k : Nat) : Term := U (Ok k) O

/-- The base of the number behind: the cell `β`, then the marker. -/
def bK : Term := S ⬝ (β ⬝ K)

/-- The number `k` in front of a number whose letters have the numbers `ks` as codes. -/
def Tc (k : Nat) (ks : List Nat) : Term := Uk k ⬝ S ⬝ (num (ks.map Uk) bK ⬝ S)

/-- One counter, one pass: at `0` it loads the next entry, otherwise it subtracts one. -/
def pass : Nat → List Nat → Bool
  | c, [] => c == 0
  | 0, k :: ks => pass k ks
  | c + 1, _ :: ks => pass c ks

theorem pass_jump (k : Nat) (post : List Nat) : ∀ pre : List Nat, pass pre.length (pre ++ k :: post) = pass k post
  | [] => rfl
  | _ :: pre => pass_jump k post pre

theorem pass_end : ∀ ks : List Nat, pass ks.length ks = true
  | [] => rfl
  | _ :: ks => pass_end ks

theorem pass_long : ∀ (ks : List Nat) {c : Nat}, ks.length < c → pass c ks = false
  | [], _ + 1, _ => rfl
  | _ :: ks, _ + 1, h => pass_long ks (Nat.lt_of_succ_lt_succ h)

theorem len_Ok (k : Nat) : (Ok k).length = k := List.length_replicate

/-- The race of the number `k` against the list, from any arguments. -/
theorem counter_run : ∀ (n k : Nat) (ks : List Nat), ks.length ≤ n → ∀ (B X : Term) (r : List Term),
    (pass k ks = true → ∃ N v, Hd N (on (Uk k ⬝ B ⬝ (num (ks.map Uk) bK ⬝ X)) r) v ∧ hdK v = true) ∧
    (pass k ks = false → Endless (on (Uk k ⬝ B ⬝ (num (ks.map Uk) bK ⬝ X)) r)) := by
  intro n
  induction n with
  | zero =>
    intro k ks hn B X r
    exact short k ks (by omega) B X r
  | succ n ih =>
    intro k ks hn B X r
    rcases Nat.lt_or_ge k ks.length with h | h
    · obtain ⟨k', post, e⟩ : ∃ k' post, ks.drop k = k' :: post := by
        cases hd : ks.drop k with
        | nil => exact absurd (List.drop_eq_nil_iff.1 hd) (by omega)
        | cons a l => exact ⟨a, l, rfl⟩
      have hp : (ks.take k).length = k := by rw [List.length_take]; omega
      have e' : ks = ks.take k ++ k' :: post := by rw [← e, List.take_append_drop]
      have hl : post.length ≤ n := by
        have := congrArg List.length e
        rw [List.length_drop, List.length_cons] at this
        omega
      obtain ⟨A, r', h1⟩ := jump (Ok k) ((ks.take k).map Uk) (post.map Uk) (Uk k') O bK B X
        (by rw [List.length_map, hp, len_Ok]) r
      have em : (ks.take k).map Uk ++ Uk k' :: post.map Uk = ks.map Uk := by
        rw [← List.map_cons, ← List.map_append, ← e']
      rw [em] at h1
      have ep : pass k ks = pass k' post := by
        have := pass_jump k' post (ks.take k)
        rw [← e', hp] at this
        exact this
      rw [ep]
      obtain ⟨i1, i2⟩ := ih k' post hl A A r'
      refine ⟨fun h => ?_, fun h => .of_hd h1 (i2 h)⟩
      obtain ⟨N, v, h2, hv⟩ := i1 h
      exact ⟨_, v, h1.trans h2, hv⟩
    · exact short k ks h B X r
where
  /-- The last race: the list is not longer than the number in front. -/
  short (k : Nat) (ks : List Nat) (h : ks.length ≤ k) (B X : Term) (r : List Term) :
      (pass k ks = true → ∃ N v, Hd N (on (Uk k ⬝ B ⬝ (num (ks.map Uk) bK ⬝ X)) r) v ∧ hdK v = true) ∧
      (pass k ks = false → Endless (on (Uk k ⬝ B ⬝ (num (ks.map Uk) bK ⬝ X)) r)) := by
    rcases Nat.lt_or_eq_of_le h with h' | h'
    · refine ⟨fun hp => (by rw [pass_long ks h'] at hp; cases hp), fun _ => ?_⟩
      obtain ⟨Y, r₁, h1⟩ := branch_lt (S ⬝ uu O) (β ⬝ K) (Ok k) (ks.map Uk) (by rw [List.length_map, len_Ok]; exact h') B X r
      exact .of_hd h1 (endless_left endless_O K Y r₁ fun d hd => by
        rw [List.eq_of_mem_replicate (List.mem_of_mem_drop hd)]; exact endless_O)
    · subst h'
      refine ⟨fun _ => ?_, fun hp => (by rw [pass_end ks] at hp; cases hp)⟩
      obtain ⟨X₁, r₁, h1⟩ := branch_le (uu O) bK (Ok ks.length) (ks.map Uk)
        (by rw [List.length_map, len_Ok]; exact Nat.le_refl _) B X r
      rw [List.drop_eq_nil_of_le (by rw [List.length_map, len_Ok]; exact Nat.le_refl _)] at h1
      obtain ⟨r₂, h2⟩ := restore_zero O (β ⬝ K) X₁ r₁
      obtain ⟨A, r₃, h3⟩ := at_full K O X₁ r₂
      exact ⟨_, _, (h1.trans h2).trans h3, hdK_foldl (A :: r₃) rfl⟩

theorem counter_no {k : Nat} {ks : List Nat} (h : pass k ks = false) : Endless (Tc k ks) :=
  (counter_run ks.length k ks (Nat.le_refl _) S S []).2 h

/-- **The counter law**: the marker comes to the head iff one counter, in one pass, accepts. -/
theorem counter (k : Nat) (ks : List Nat) : (∃ N, FirstK (Tc k ks) N) ↔ pass k ks = true := by
  constructor
  · rintro ⟨N, hN⟩
    cases h : pass k ks with
    | true => rfl
    | false => exact absurd hN ((counter_no h).not_firstK N)
  · intro h
    obtain ⟨N, v, h1, hv⟩ := (counter_run ks.length k ks (Nat.le_refl _) S S []).1 h
    exact ⟨N, UnitNum.firstK_of_hd h1 hv⟩

/-- The same for "the head run stops, with the marker inert". -/
theorem counter_stops (k : Nat) (ks : List Nat) : Stops (Tc k ks) ↔ pass k ks = true := by
  constructor
  · intro hS
    cases h : pass k ks with
    | true => rfl
    | false => exact absurd hS (counter_no h).not_stops
  · intro h
    obtain ⟨N, v, h1, hv⟩ := (counter_run ks.length k ks (Nat.le_refl _) S S []).1 h
    exact ⟨N, v, h1, .inl hv⟩

theorem sk_num' {P : Term} (hP : SK P) : ∀ {cs : List Term}, (∀ c ∈ cs, SK c) → SK (num cs P)
  | [], _ => hP
  | c :: _, h => .app .S (.app (.app .S (.app (.app .S .S) (h c (List.mem_cons_self ..))))
      (sk_num' hP fun d hd => h d (List.mem_cons_of_mem _ hd)))

theorem sk_U (k : Nat) : SK (Uk k) :=
  sk_num' (.app .S (.app (.of_pure Successor.pure_W) (.app (.app .S .S) (.of_pure pure_O))))
    fun d hd => by rw [List.eq_of_mem_replicate hd]; exact .of_pure pure_O

/-- The terms are built from `S` and the marker. -/
theorem sk_Tc (k : Nat) (ks : List Nat) : SK (Tc k ks) :=
  .app (.app (sk_U k) .S) (.app (sk_num' (.app .S (.app (.of_pure pure_β) .K)) fun c hc => by
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 hc; exact sk_U j) .S)

/-! ## The decision of division -/

/-- All codes equal to the number in front. -/
def T (k l : Nat) : Term := Tc k (List.replicate l k)

theorem T_eq (k l : Nat) : T k l = U (Ok k) O ⬝ S ⬝ (V (Ok k) O (β ⬝ K) l ⬝ S) := by
  rw [T, Tc, List.map_replicate]; rfl

theorem pass_div (k : Nat) : ∀ q m, pass k (List.replicate (m + q * (k + 1)) k) = pass k (List.replicate m k)
  | 0, m => by rw [Nat.zero_mul, Nat.add_zero]
  | q + 1, m => by
    have e : List.replicate (m + (q + 1) * (k + 1)) k = List.replicate k k ++ k :: List.replicate (m + q * (k + 1)) k := by
      rw [← List.replicate_succ, List.replicate_append_replicate]; congr 1; rw [Nat.succ_mul]; omega
    have h := pass_jump k (List.replicate (m + q * (k + 1)) k) (List.replicate k k)
    rw [List.length_replicate, ← e] at h
    rw [h, pass_div k q m]

theorem pass_dvd (k l : Nat) : pass k (List.replicate l k) = true ↔ k + 1 ∣ l + 1 := by
  rw [dvd_iff, ← split l k, pass_div, split]
  have hl : l % (k + 1) < k + 1 := Nat.mod_lt l (Nat.succ_pos k)
  constructor
  · intro h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hl) with h' | h'
    · rw [pass_long _ (by rw [List.length_replicate]; exact h')] at h; cases h
    · exact h'
  · intro h
    have := pass_end (List.replicate (l % (k + 1)) k)
    rw [List.length_replicate] at this
    rw [← this]; congr 1; exact h.symm

/-- **The marker comes to the head iff `k + 1` divides `l + 1`.** -/
theorem divides (k l : Nat) : (∃ N, FirstK (T k l) N) ↔ k + 1 ∣ l + 1 := (counter k _).trans (pass_dvd k l)

/-- **The head run stops, with the marker inert, iff `k + 1` divides `l + 1`.** -/
theorem divides_stops (k l : Nat) : Stops (T k l) ↔ k + 1 ∣ l + 1 := (counter_stops k _).trans (pass_dvd k l)

/-- The exact step at which the marker first comes to the head. -/
theorem yes {k l : Nat} (h : k + 1 ∣ l + 1) : FirstK (T k l) (l / (k + 1) * (8 * k + 20) + 8 * k + 24) := by
  obtain ⟨s, r₁, h1⟩ := run_dvd (Ok k) O (β ⬝ K) S S l [] (by rw [len_Ok]; exact (dvd_iff k l).1 h)
  obtain ⟨A, r₂, h2⟩ := at_full K O s r₁
  rw [len_Ok] at h1
  rw [T_eq]
  exact UnitNum.firstK_of_hd ((h1.trans h2).cast (by omega)) (hdK_foldl (A :: r₂) rfl)

theorem no {k l : Nat} (h : ¬ k + 1 ∣ l + 1) : Endless (T k l) := by
  refine counter_no ?_
  cases hp : pass k (List.replicate l k) with
  | true => exact absurd ((pass_dvd k l).1 hp) h
  | false => rfl

theorem sk_T (k l : Nat) : SK (T k l) := sk_Tc k _

theorem sz_num (c P : Term) : ∀ n, TransferLoop.sz (num (List.replicate n c) P) = n * (TransferLoop.sz c + 4) + TransferLoop.sz P
  | 0 => by rw [Nat.zero_mul, Nat.zero_add]; rfl
  | n + 1 => by
    show 1 + (1 + (1 + 1 + TransferLoop.sz c) + TransferLoop.sz (num (List.replicate n c) P)) = _
    rw [sz_num c P n, Nat.succ_mul]; omega

/-- The number of leaves of `T k l`. -/
theorem sz_T (k l : Nat) : TransferLoop.sz (T k l) = 13 * (k * l) + 13 * k + 23 * l + 28 := by
  have hU : TransferLoop.sz (U (Ok k) O) = 13 * k + 19 := by
    rw [U, sz_num, show TransferLoop.sz O = 9 from rfl, show TransferLoop.sz (S ⬝ uu O) = 19 from rfl, Nat.mul_comm]
  rw [T_eq]
  show TransferLoop.sz (U (Ok k) O) + 1 + (TransferLoop.sz (V (Ok k) O (β ⬝ K) l) + 1) = _
  rw [V, sz_num, hU, show TransferLoop.sz (S ⬝ (β ⬝ K)) = 7 from rfl, show 13 * k + 19 + 4 = 13 * k + 23 by omega, Nat.mul_add,
    Nat.mul_left_comm, Nat.mul_comm l k]
  omega

end Divide
