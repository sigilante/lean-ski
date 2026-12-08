import Ski.Race
open Term HnfS

/-!
# A race that restores the shorter number: division (UNIV-P4-FEEDBACK §91)

Notes: `notes/UNIV-P4-FEEDBACK.md` §91, `notes/checks/univ/fb110_divide.py`, `fb111_why.py`.

**Setting.**  As in `Race`: plain head reduction, `Hd n t t'`, `on t r`, letters `L c N` with
`L c N B A →⁴ A (N A) (c A (N A)) (B A)`, numbers `num cs P`, half numbers `num cs P B`.

**The two numbers.**  `U ds P` has the letters `ds` (any codes, `k` of them) on the base `S (uu P)`, where `uu P` is the address
of the cells `W`, `S S`, then `P`.  `V ds P v l` has `l` letters on the base `S v`, and **the code of each of them is the number
`U` itself**.  So the second argument that a letter
of `V` hands to its visitor `A` is `U A (N A)`: a new race of a whole `U` against the rest `N`.
* `restore`: the cells at `uu P`, run on a half number `L c N s`, start `c A (N A) ⋯` in `19` steps.
* `round`: `U B (V_l X) ⋯` goes to `U B' (V_{l - (k + 1)} X') ⋯` in exactly `8 k + 20` steps, if `k + 1 ≤ l`; `rounds`: `q` times.
* `run_dvd`, `run_not`: the whole run, for every `k` and `l`, with `q = l / (k + 1)` and `r = l % (k + 1)`.  The address `v` is
  entered with `full P v s = S (S S P (S v s))` on top after `q (8 k + 20) + 8 k + 10` steps if `r = k`, and with the half number
  that is left of `U`, of size `k - r - 1`, after `q (8 k + 20) + 8 r + 5` steps otherwise.  `dvd_iff`: `r = k` iff
  `k + 1 ∣ l + 1`.

**The decision.**  `K` is used only as an inert marker, as in `Race`.  At `v` stands the cell `β`, then the marker.
* `at_full`: on `full P v s` the marker comes to the head in `14` steps.
* `at_half`, `at_zero`: on a half number with a letter `L d N` the code `d` comes to the head in `18` steps, and on the half
  number `S (uu P) y` of size `0` the address `P` in `33` steps.  So for `d = P = O`, which has an endless run, the run is endless.
* `divides`: for `T k l = U S (V_l S)` with these choices the marker comes to the head iff `k + 1 ∣ l + 1`; `divides_stops`: the
  same for "the head run stops" (`Race.Stops`).  The marker occurs in `T k l` only at the base of `V_l`.

Not formal: this relation is not semilinear.  Otherwise the set of all `l` such that no `k` with `0 < k < l` has `k + 1 ∣ l + 1`
would be semilinear too, so eventually periodic; but it is, up to `l = 0`, the set of all `l` with `l + 1` prime.

**What this is not.**  The terms are given, not made by a tape, and `V_l` contains `l` copies of `U`.  For a fixed `k` the set of
all `l` with `k + 1 ∣ l + 1` is periodic, and nothing is said about what a single number can do.  The relation is decidable;
nothing here shows that stopping is undecidable, and there is no claim about universality.
-/

namespace Divide
open S10 ParityReader ParitySwitch ParityStack SteeredLoop Race

/-- The cells `W`, `S S`, then `P`. -/
def uu (P : Term) : Term := Successor.W ⬝ (S ⬝ S ⬝ P)

theorem uu_tape (P : Term) : uu P = tape [Successor.W, S ⬝ S] P := rfl

/-- The shorter number: the letters `ds` on the base `S (uu P)`. -/
def U (ds : List Term) (P : Term) : Term := num ds (S ⬝ uu P)

/-- The longer number: `l` letters with the code `U ds P`, on the base `S v`. -/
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

/-- **One round**: the longer number loses `k + 1` letters, and the shorter one is whole again. -/
theorem round (ds : List Term) (P v B X : Term) (l : Nat) (r : List Term) : ∃ B' X' r',
    Hd (8 * ds.length + 20) (on (U ds P ⬝ B ⬝ (V ds P v (l + (ds.length + 1)) ⬝ X)) r)
      (on (U ds P ⬝ B' ⬝ (V ds P v l ⬝ X')) r') := by
  obtain ⟨X₁, r₁, h1⟩ := branch_le (uu P) (S ⬝ v) ds (List.replicate (l + (ds.length + 1)) (U ds P))
    (by rw [List.length_replicate]; omega) B X r
  rw [V_drop, show l + (ds.length + 1) - ds.length = l + 1 by omega] at h1
  obtain ⟨A, r₂, h2⟩ := restore P (U ds P) (V ds P v l) X₁ r₁
  exact ⟨A, A, r₂, h1.trans h2⟩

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

/-! ## The decision -/

/-- The codes of `U`: `k` times the endless `O`. -/
abbrev Ok (k : Nat) : List Term := List.replicate k O

/-- The two numbers, with `O` for the codes of `U` and for `P`, and `β`, then the marker `K`, at `v`. -/
def T (k l : Nat) : Term := U (Ok k) O ⬝ S ⬝ (V (Ok k) O (β ⬝ K) l ⬝ S)

theorem yes {k l : Nat} (h : k + 1 ∣ l + 1) : FirstK (T k l) (l / (k + 1) * (8 * k + 20) + 8 * k + 24) := by
  have e : (Ok k).length = k := List.length_replicate
  obtain ⟨s, r₁, h1⟩ := run_dvd (Ok k) O (β ⬝ K) S S l [] (by rw [e]; exact (dvd_iff k l).1 h)
  obtain ⟨A, r₂, h2⟩ := at_full K O s r₁
  rw [e] at h1
  exact UnitNum.firstK_of_hd ((h1.trans h2).cast (by omega)) (hdK_foldl r₂ rfl)

theorem no {k l : Nat} (h : ¬ k + 1 ∣ l + 1) : Endless (T k l) := by
  have e : (Ok k).length = k := List.length_replicate
  obtain ⟨Y, r₁, h1⟩ := run_not (Ok k) O (β ⬝ K) S S l [] (by rw [e]; exact fun he => h ((dvd_iff k l).2 he))
  exact .of_hd h1 (endless_left endless_O K Y r₁ fun d hd => by
    rw [List.eq_of_mem_replicate (List.mem_of_mem_drop hd)]; exact endless_O)

/-- **The marker comes to the head iff `k + 1` divides `l + 1`.** -/
theorem divides (k l : Nat) : (∃ N, FirstK (T k l) N) ↔ k + 1 ∣ l + 1 := by
  constructor
  · rintro ⟨N, hN⟩
    rcases Nat.decEq (l % (k + 1)) k with h | h
    · exact absurd hN ((no fun hd => h ((dvd_iff k l).1 hd)).not_firstK N)
    · exact (dvd_iff k l).2 h
  · exact fun h => ⟨_, yes h⟩

theorem sk_num' {P : Term} (hP : SK P) : ∀ {cs : List Term}, (∀ c ∈ cs, SK c) → SK (num cs P)
  | [], _ => hP
  | c :: _, h => .app .S (.app (.app .S (.app (.app .S .S) (h c (List.mem_cons_self ..))))
      (sk_num' hP fun d hd => h d (List.mem_cons_of_mem _ hd)))

theorem sk_U (k : Nat) : SK (U (Ok k) O) :=
  sk_num' (.app .S (.app (.of_pure Successor.pure_W) (.app (.app .S .S) (.of_pure pure_O))))
    fun d hd => by rw [List.eq_of_mem_replicate hd]; exact .of_pure pure_O

/-- The terms are built from `S` and the marker. -/
theorem sk_T (k l : Nat) : SK (T k l) :=
  .app (.app (sk_U k) .S) (.app (sk_num' (.app .S (.app (.of_pure pure_β) .K))
    fun c hc => by rw [List.eq_of_mem_replicate hc]; exact sk_U k) .S)

/-- **The head run stops, with the marker inert, iff `k + 1` divides `l + 1`.** -/
theorem divides_stops (k l : Nat) : Stops (T k l) ↔ k + 1 ∣ l + 1 := by
  constructor
  · intro hS
    rcases Nat.decEq (l % (k + 1)) k with h | h
    · exact absurd hS (no fun hd => h ((dvd_iff k l).1 hd)).not_stops
    · exact (dvd_iff k l).2 h
  · intro h
    obtain ⟨v, hv, hk⟩ := hd_of_firstK _ (sk_T k l) (yes h)
    exact ⟨_, v, hv, .inl hk⟩

end Divide
