import Ski.SteeredLoop
open Term HnfS

/-!
# Two numbers that run each other: comparison, and no finite table for a marker (UNIV-P4-FEEDBACK §88)

Notes: `notes/UNIV-P4-FEEDBACK.md` §86–§88, `notes/checks/univ/fb106_race.py`.

**Setting.**  Plain head reduction; `Hd n t t'` (`ParityStack`): `n` head steps from `t` to `t'`, through terms with head
`S`. `on t r` is `t` applied to the list `r`.

**Letters.**  `L c N = S (J c N)` with `J c = S (S S c)`.  `letter`: `L c N B A →⁴ A (N A) (c A (N A)) (B A)`, for all terms:
the letter passes over `B` and hands the head to `A`, with the rest `N` already applied to `A`.  `num cs P` is the number
with the letters `cs` on the base `P`; the codes `c` may differ from letter to letter.  A *half* number is `num cs P B`, with
one argument.

**The race.**  In `num us P B (num vs Q X)` the two numbers take turns, and after `8` steps each has lost one letter (`two`).
* `race_le`: if `us` is not longer than `vs`, the base `P` is at the head after `8 k` steps, `k` the length of `us`, with the
  rest of the other number, a half number, as second argument.
* `race_lt`: if `us` is longer, the base `Q` is at the head after `8 l + 4` steps, `l` the length of `vs`.
* `branch_le`, `branch_lt`: with bases `S u` and `S v`, one more step enters the address `u` or `v` with the half number of
  size `l - k` or `k - l - 1` on top.

**No finite table.**  `K` is used only as a marker: it stands for a symbol without a rule, and the run is looked at only
until `K` first comes to the head (`FirstK`).  For terms built from `S` and `K` every head before that is `S`, so the
rule of `K` is never used (`hd_of_firstK`).  `Endless t`: the head run of `t` does not stop, and every term of it has head `S`.
`O = S S S (S S S) (S S S)` has an endless run (`endless_O`, by an elementary argument, `Mill`).
* `marker_iff`: `K` comes to the head of `A k (B l)` iff `k ≤ l`, for the terms `A k = Lᵏ(K) S`, `B l = Lˡ(O) S`; otherwise
  the run is endless (`marker_no`).
* `chain_iff`: races chain.  With the number `m` on `K` in the base of the number `k`, the marker comes to the head iff
  `k + m ≤ l`; otherwise the run is endless (`chain_no`), so the run stops iff `k + m ≤ l` (`chain_stops`).
* `no_table`: let `Q` be a property of terms that holds if `K` comes to the head and fails if the run is endless.  Then no
  map `f` into `{0, …, m - 1}` that is compatible with application decides `Q`.  Here `f` needs to be a homomorphism,
  and bounded only on the terms built from `S` and `K`, and right about `Q` only on those with exactly one `K`. `no_table_K` is the case "`K` comes to the head".
  `no_table_stops` is the case "the run stops" (`Stops`): the head run, with `K` inert, comes to a term with head `K` or
  without a head step.  `Stops` is termination of head reduction; nothing is said about reaching a head normal form by some
  other weak reduction.  With the rule of `K`, "the run stops" is not a property of this kind (`rule_differs`).  For terms
  built from `S` alone a finite table decides whether there is a head normal form (`HnfSound.q10`).

**Cells.**
* `inc`: the cells `W`, `S`, `S S`, then `c`, take any term `N` on top to `L c N` on top at `c`, in `13` steps.
* `dec`, `dec_half`: the cells `J (S S)`, `S`, then `P`, take a number with a letter off to `P` with the half number of one
  letter less on top, in `10` steps, and in `8` from a half number.  `dec_zero`, `dec_half_zero`: at the base `S u` they
  enter `u`.
* `visit`, `reach`: **a round that returns.**  The tape `dd P` has the cells `J (S S)`, `S`, `W`, `S S`, then `P`.  On the
  number `R m` with `m ≥ 1` letters `L (dd P)` on `S u` it comes back to its start with `m - 1, …, 1` letters and then enters
  `u`, after `32 m - 13` steps.  The entry `T P u j s = S (S S P (R j s))` on top in between is not literally a number; run
  on two arguments it does what `R j` does, up to the later arguments and the number of steps (`T_succ`, `T_zero`).
* `odd`, `even`: let `C = S (J c (S S))` and `EC = S (S (S (S S)) C)`, for any term `c`.  With the one code `EC` in all
  letters, a run over `m ≥ 1` letters, started on the opponent `C h` for any `h`, enters `u` with the entry `S S X` on top if
  `m` is odd, and `EC Q (S u Q)` if `m` is even.  These are always different terms (`forms`); the difference is one of syntax
  only.

**What this is not.**  The numbers, their letters and the opponent in a race are given; no tape here makes them.  A race uses
up the shorter number and shortens the other; the theorems say nothing about the copies left in the further arguments.  In
`reach` each letter holds the address of the tape, and the numbers made by `inc` hold the address after the `inc`. `odd` and
`even` give two forms of an entry, and no cell is given that branches on them.  An arrival at an address with head `S` need
not be the first.  `no_table` excludes one finite table for all terms over `S` and `K`; it does not say that stopping is
undecidable, nor that the stopping set of one machine in one number is ever other than eventually periodic.  Nothing here
says anything about universality.
-/

namespace Race
open S10 ParityReader ParityStack SteeredLoop

/-! ## Letters and the race -/

/-- The letter. -/
def L (c N : Term) : Term := S ⬝ (J c ⬝ N)

/-- **The letter law.** -/
theorem letter (c N B A : Term) : Hd 4 (L c N ⬝ B ⬝ A) (A ⬝ (N ⬝ A) ⬝ (c ⬝ A ⬝ (N ⬝ A)) ⬝ (B ⬝ A)) := .of_runH rfl

/-- The number with the letters `cs`, first one outermost, on the base `P`. -/
def num : List Term → Term → Term
  | [], P => P
  | c :: cs, P => L c (num cs P)

/-- **Two letters of a race**: each number loses one. -/
theorem two (c d N M B X : Term) (r : List Term) : ∃ r',
    Hd 8 (on (L c N ⬝ B ⬝ (L d M ⬝ X)) r) (on (N ⬝ (L d M ⬝ X) ⬝ (M ⬝ (N ⬝ (L d M ⬝ X)))) r') :=
  ⟨_ :: _ :: _ :: _ :: r, ((letter c N B (L d M ⬝ X)).apps r).trans ((letter d M X (N ⬝ (L d M ⬝ X))).apps (_ :: _ :: r))⟩

/-- **The first number is not longer**: its base comes to the head, with the rest of the other number. -/
theorem race_le (P Q : Term) : ∀ (us vs : List Term), us.length ≤ vs.length → ∀ (B X : Term) (r : List Term),
    ∃ B' X' r', Hd (8 * us.length) (on (num us P ⬝ B ⬝ (num vs Q ⬝ X)) r)
      (on (P ⬝ B' ⬝ (num (vs.drop us.length) Q ⬝ X')) r')
  | [], _, _, B, X, r => ⟨B, X, r, .refl _⟩
  | _ :: _, [], h, _, _, _ => absurd h (Nat.not_succ_le_zero _)
  | c :: us, d :: vs, h, B, X, r => by
    obtain ⟨r₁, h1⟩ := two c d (num us P) (num vs Q) B X r
    obtain ⟨B', X', r', h2⟩ := race_le P Q us vs (Nat.le_of_succ_le_succ h) (L d (num vs Q) ⬝ X)
      (num us P ⬝ (L d (num vs Q) ⬝ X)) r₁
    exact ⟨B', X', r', (h1.trans h2).cast (by rw [List.length_cons]; omega)⟩

/-- **The first number is longer**: the base of the other one comes to the head. -/
theorem race_lt (P Q : Term) : ∀ (vs us : List Term), vs.length < us.length → ∀ (B X : Term) (r : List Term),
    ∃ X' r', Hd (8 * vs.length + 4) (on (num us P ⬝ B ⬝ (num vs Q ⬝ X)) r)
      (on (Q ⬝ X' ⬝ (num (us.drop (vs.length + 1)) P ⬝ (Q ⬝ X'))) r')
  | _, [], h, _, _, _ => absurd h (Nat.not_lt_zero _)
  | [], c :: us, _, B, X, r => ⟨X, _ :: _ :: r, (letter c (num us P) B (Q ⬝ X)).apps r⟩
  | d :: vs, c :: us, h, B, X, r => by
    obtain ⟨r₁, h1⟩ := two c d (num us P) (num vs Q) B X r
    obtain ⟨X', r', h2⟩ := race_lt P Q vs us (Nat.lt_of_succ_lt_succ h) (L d (num vs Q) ⬝ X)
      (num us P ⬝ (L d (num vs Q) ⬝ X)) r₁
    exact ⟨X', r', (h1.trans h2).cast (by rw [List.length_cons]; omega)⟩

theorem base (u B A : Term) : Hd 1 (S ⬝ u ⬝ B ⬝ A) (u ⬝ A ⬝ (B ⬝ A)) := .of_runH rfl

/-- **Branch, first case**: `u` is entered with the half number of size `l - k` on top. -/
theorem branch_le (u Q : Term) (us vs : List Term) (h : us.length ≤ vs.length) (B X : Term) (r : List Term) :
    ∃ X' r', Hd (8 * us.length + 1) (on (num us (S ⬝ u) ⬝ B ⬝ (num vs Q ⬝ X)) r)
      (on (u ⬝ (num (vs.drop us.length) Q ⬝ X')) r') := by
  obtain ⟨B', X', r', h1⟩ := race_le (S ⬝ u) Q us vs h B X r
  exact ⟨X', _ :: r', h1.trans ((base u B' _).apps r')⟩

/-- **Branch, second case**: `v` is entered with the half number of size `k - l - 1` on top. -/
theorem branch_lt (P v : Term) (us vs : List Term) (h : vs.length < us.length) (B X : Term) (r : List Term) :
    ∃ Y r', Hd (8 * vs.length + 5) (on (num us P ⬝ B ⬝ (num vs (S ⬝ v) ⬝ X)) r)
      (on (v ⬝ (num (us.drop (vs.length + 1)) P ⬝ Y)) r') := by
  obtain ⟨X', r', h1⟩ := race_lt P (S ⬝ v) vs us h B X r
  exact ⟨_, _ :: r', h1.trans ((base v X' _).apps r')⟩

/-! ## Endless runs -/

/-- An endless head run through terms with head `S`. -/
def Endless (t : Term) : Prop := ∀ j, ∃ v, _root_.iter j t = some v ∧ hdS v = true

theorem Endless.hd {t : Term} (h : Endless t) (j : Nat) : ∃ v, Hd j t v := by
  obtain ⟨v, hv, _⟩ := h j
  exact ⟨v, Hd.of_iter hv fun i _ => h i⟩

theorem Endless.apps {t : Term} (h : Endless t) (r : List Term) : Endless (on t r) := by
  intro j
  obtain ⟨v, hv⟩ := h.hd (j + 1)
  exact (hv.apps r).iter.2 j (Nat.lt_succ_self j)

theorem Endless.of_hd {n : Nat} {t u : Term} (h : Hd n t u) (hu : Endless u) : Endless t := by
  intro j
  obtain ⟨v, hv⟩ := hu.hd (j + 1)
  exact (h.trans hv).iter.2 j (by omega)

theorem Endless.not_firstK {t : Term} (h : Endless t) (N : Nat) : ¬ FirstK t N := by
  intro hK
  obtain ⟨v, hv, hk⟩ := hK.1
  obtain ⟨u, hu, hs⟩ := h N
  rw [hv] at hu
  cases hu
  rw [hdK_of_hdS hs] at hk
  cases hk

/-- A closed pure-S term whose head run is endless. -/
def O : Term := S ⬝ S ⬝ S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ S ⬝ S)

theorem pure_O : PureS O :=
  .app (.app (.app (.app .S .S) .S) (.app (.app .S .S) .S)) (.app (.app .S .S) .S)

/-- The terms made from `S S S` by `x, y ↦ S x y` and `x, y ↦ x y`.  With two arguments of this kind they never stop. -/
inductive Mill : Term → Prop
  | a : Mill (S ⬝ S ⬝ S)
  | s {x y : Term} : Mill x → Mill y → Mill (S ⬝ x ⬝ y)
  | app {x y : Term} : Mill x → Mill y → Mill (x ⬝ y)

theorem Mill.step {x : Term} (hx : Mill x) : ∀ p b, Mill p → Mill b → ∃ n x' a' b' r, 0 < n ∧ Mill x' ∧ Mill a' ∧ Mill b' ∧
    Hd n (x ⬝ p ⬝ b) (on (x' ⬝ a' ⬝ b') r) := by
  induction hx with
  | a => exact fun p b ha hb => ⟨2, p, b, _, [], by decide, ha, hb, .s ha hb, .of_runH rfl⟩
  | @s x y hx hy _ _ => exact fun p b ha _ => ⟨1, x, p, _, [b], by decide, hx, ha, .app hy ha, .of_runH rfl⟩
  | @app x y _ hy ih _ =>
    intro p b ha _
    obtain ⟨n, x', a', b', r, h0, h1, h2, h3, h4⟩ := ih y p hy ha
    refine ⟨n, x', a', b', r ++ [b], h0, h1, h2, h3, ?_⟩
    rw [on, List.foldl_append]
    exact h4.apps [b]

theorem Mill.long : ∀ (j : Nat) (x p b : Term) (r : List Term), Mill x → Mill p → Mill b → ∃ n v, j ≤ n ∧ Hd n (on (x ⬝ p ⬝ b) r) v
  | 0, _, _, _, _, _, _, _ => ⟨0, _, Nat.le_refl _, .refl _⟩
  | j + 1, x, p, b, r, hx, ha, hb => by
    obtain ⟨n, x', a', b', r', h0, h1, h2, h3, h4⟩ := hx.step p b ha hb
    obtain ⟨n', v, hn, h5⟩ := Mill.long j x' a' b' (r' ++ r) h1 h2 h3
    refine ⟨n + n', v, by omega, (h4.apps r).trans ?_⟩
    rw [on, List.foldl_append] at h5
    exact h5

theorem endless_O : Endless O := fun j => by
  obtain ⟨_, _, hn, h⟩ := Mill.long (j + 1) _ _ _ [] .a .a .a
  exact h.iter.2 j hn

/-! ## The marker -/

/-- `k` letters `L S`. -/
abbrev Sk (k : Nat) : List Term := List.replicate k S
/-- The number `k` on the marker, and the number `l` on `O`. -/
def A (k : Nat) : Term := num (Sk k) K ⬝ S
def B (l : Nat) : Term := num (Sk l) O ⬝ S

/-- For `k ≤ l` the marker first comes to the head after `8 k` steps. -/
theorem marker_yes {k l : Nat} (h : k ≤ l) : FirstK (A k ⬝ B l) (8 * k) := by
  obtain ⟨B', X', r', h1⟩ := race_le K O (Sk k) (Sk l) (by rw [List.length_replicate, List.length_replicate]; exact h) S S []
  have h2 := UnitNum.firstK_of_hd h1 (hdK_foldl r' rfl)
  rw [List.length_replicate] at h2
  exact h2

/-- For `l < k` the run is endless, through terms with head `S`. -/
theorem marker_no {k l : Nat} (h : l < k) : Endless (A k ⬝ B l) := by
  obtain ⟨X', r', h1⟩ := race_lt K O (Sk l) (Sk k) (by rw [List.length_replicate, List.length_replicate]; exact h) S S []
  exact .of_hd h1 (endless_O.apps (_ :: _ :: r'))

/-- **The marker comes to the head iff `k ≤ l`.** -/
theorem marker_iff (k l : Nat) : (∃ N, FirstK (A k ⬝ B l) N) ↔ k ≤ l := by
  constructor
  · rintro ⟨N, hN⟩
    exact Nat.le_of_not_lt fun h => (marker_no h).not_firstK N hN
  · exact fun h => ⟨_, marker_yes h⟩

/-- The number `k` with the number `m` on the marker in its base, against `B l`. -/
def Ch (k m l : Nat) : Term := num (Sk k) (S ⬝ A m) ⬝ S ⬝ B l

theorem chain_yes {k m l : Nat} (h : k + m ≤ l) : ∃ N v, Hd N (Ch k m l) v ∧ hdK v = true := by
  have ek : (Sk k).length = k := List.length_replicate
  have el : (Sk l).length = l := List.length_replicate
  have em : (Sk m).length = m := List.length_replicate
  obtain ⟨X', r', h1⟩ := branch_le (A m) O (Sk k) (Sk l) (by rw [ek, el]; omega) S S []
  have ed : ((Sk l).drop (Sk k).length).length = l - k := by rw [List.length_drop, ek, el]
  obtain ⟨B₂, X₂, r₂, h2⟩ := race_le K O (Sk m) ((Sk l).drop (Sk k).length) (by rw [ed, em]; omega) S X' r'
  exact ⟨_, _, h1.trans h2, hdK_foldl r₂ rfl⟩

theorem chain_no {k m l : Nat} (h : l < k + m) : Endless (Ch k m l) := by
  have ek : (Sk k).length = k := List.length_replicate
  have el : (Sk l).length = l := List.length_replicate
  have em : (Sk m).length = m := List.length_replicate
  rcases Nat.lt_or_ge l k with h' | h'
  · obtain ⟨X', r', h1⟩ := race_lt (S ⬝ A m) O (Sk l) (Sk k) (by rw [ek, el]; exact h') S S []
    exact .of_hd h1 (endless_O.apps (_ :: _ :: r'))
  · obtain ⟨X', r', h1⟩ := branch_le (A m) O (Sk k) (Sk l) (by rw [ek, el]; exact h') S S []
    have ed : ((Sk l).drop (Sk k).length).length = l - k := by rw [List.length_drop, ek, el]
    obtain ⟨X₂, r₂, h2⟩ := race_lt K O ((Sk l).drop (Sk k).length) (Sk m) (by rw [ed, em]; omega) S X' r'
    exact .of_hd (h1.trans h2) (endless_O.apps (_ :: _ :: r₂))

/-- **Races chain**: the marker comes to the head iff `k + m ≤ l`. -/
theorem chain_iff (k m l : Nat) : (∃ N, FirstK (Ch k m l) N) ↔ k + m ≤ l := by
  constructor
  · rintro ⟨N, hN⟩
    exact Nat.le_of_not_lt fun h => (chain_no h).not_firstK N hN
  · intro h
    obtain ⟨N, v, h1, hv⟩ := chain_yes h
    exact ⟨N, UnitNum.firstK_of_hd h1 hv⟩

/-! ## No finite table -/

/-- The terms built from `S` and the marker `K`. -/
inductive SK : Term → Prop
  | S : SK .S
  | K : SK .K
  | app {f x : Term} : SK f → SK x → SK (f ⬝ x)

theorem SK.of_pure {t : Term} (h : PureS t) : SK t := by
  induction h with
  | S => exact .S
  | app _ _ hf hx => exact .app hf hx

theorem sk_num {P : Term} (hP : SK P) : ∀ k, SK (num (Sk k) P)
  | 0 => hP
  | k + 1 => .app .S (.app (.app .S (.app (.app .S .S) .S)) (sk_num hP k))

/-- The number of occurrences of `K`. -/
def nK : Term → Nat
  | .K => 1
  | .app f a => nK f + nK a
  | _ => 0

theorem nK_num {P : Term} : ∀ k, nK (num (Sk k) P) = nK P
  | 0 => rfl
  | k + 1 => by show 0 + (0 + (0 + 0 + 0) + nK (num (Sk k) P)) = _; rw [nK_num k]; omega

theorem nK_AB (k l : Nat) : nK (A k ⬝ B l) = 1 := by
  show nK (num (Sk k) K) + 0 + (nK (num (Sk l) O) + 0) = 1
  rw [nK_num, nK_num]; rfl

/-- `m + 1` values below `m` are not all different. -/
theorem pigeon : ∀ (m : Nat) (f : Nat → Nat), (∀ i, i ≤ m → f i < m) → ∃ i j, i < j ∧ j ≤ m ∧ f i = f j
  | 0, _, h => absurd (h 0 (Nat.le_refl 0)) (Nat.not_lt_zero _)
  | m + 1, f, h => by
    have dec : ∀ b, (∃ i, i ≤ b ∧ f i = f (m + 1)) ∨ ∀ i, i ≤ b → f i ≠ f (m + 1) := by
      intro b
      induction b with
      | zero =>
        rcases Nat.decEq (f 0) (f (m + 1)) with h0 | h0
        · exact .inr fun i hi => by rw [Nat.le_zero.mp hi]; exact h0
        · exact .inl ⟨0, Nat.le_refl 0, h0⟩
      | succ b ih =>
        rcases ih with ⟨i, hi, e⟩ | ih
        · exact .inl ⟨i, Nat.le_succ_of_le hi, e⟩
        · rcases Nat.decEq (f (b + 1)) (f (m + 1)) with h0 | h0
          · exact .inr fun i hi => by
              rcases Nat.le_succ_iff.mp hi with h1 | h1
              · exact ih i h1
              · rw [h1]; exact h0
          · exact .inl ⟨b + 1, Nat.le_refl _, h0⟩
    rcases dec m with ⟨i, hi, e⟩ | hne
    · exact ⟨i, m + 1, by omega, Nat.le_refl _, e⟩
    · let g := fun i => if f i < f (m + 1) then f i else f i - 1
      have hl := h (m + 1) (Nat.le_refl _)
      obtain ⟨i, j, hij, hj, e⟩ := pigeon m g fun i hi => by
        have h1 := h i (Nat.le_succ_of_le hi)
        have h2 := hne i hi
        show (if f i < f (m + 1) then f i else f i - 1) < m
        split <;> omega
      refine ⟨i, j, hij, Nat.le_succ_of_le hj, ?_⟩
      have h1 := hne i (by omega)
      have h2 := hne j hj
      have e' : (if f i < f (m + 1) then f i else f i - 1) = (if f j < f (m + 1) then f j else f j - 1) := e
      split at e' <;> split at e' <;> omega

/-- **No finite table, not even one that is right only on the terms with exactly one `K`.**  `Q` is any property that holds if the marker comes to the head and fails if the run is endless; `f` is
a map of terms to `{0, …, m - 1}`, `ap` the table, `Acc` the accepting states.  Nothing is asked of `f` outside the terms built
from `S` and `K`. -/
theorem no_table {Q : Term → Prop} (h1 : ∀ t N, SK t → FirstK t N → Q t) (h2 : ∀ t, SK t → Endless t → ¬ Q t)
    (m : Nat) (f : Term → Nat) (ap : Nat → Nat → Nat) (Acc : Nat → Prop) (hm : ∀ t, SK t → f t < m)
    (hap : ∀ a b, SK a → SK b → f (a ⬝ b) = ap (f a) (f b)) (hA : ∀ t, SK t → nK t = 1 → (Q t ↔ Acc (f t))) : False := by
  have sA : ∀ k, SK (A k) := fun k => .app (sk_num .K k) .S
  have sB : ∀ l, SK (B l) := fun l => .app (sk_num (.of_pure pure_O) l) .S
  obtain ⟨i, j, hij, _, e⟩ := pigeon m (fun k => f (A k)) fun k _ => hm _ (sA k)
  have e' : f (A i ⬝ B i) = f (A j ⬝ B i) := by
    rw [hap _ _ (sA i) (sB i), hap _ _ (sA j) (sB i), show f (A i) = f (A j) from e]
  have s : ∀ k, SK (A k ⬝ B i) := fun k => .app (sA k) (sB i)
  exact h2 _ (s j) (marker_no hij) ((hA _ (s j) (nK_AB _ _)).2
    (e' ▸ (hA _ (s i) (nK_AB _ _)).1 (h1 _ _ (s i) (marker_yes (Nat.le_refl i)))))

/-- The case "the marker comes to the head". -/
theorem no_table_K (m : Nat) (f : Term → Nat) (ap : Nat → Nat → Nat) (Acc : Nat → Prop) (hm : ∀ t, SK t → f t < m)
    (hap : ∀ a b, SK a → SK b → f (a ⬝ b) = ap (f a) (f b)) :
    ¬ ∀ t, SK t → nK t = 1 → ((∃ N, FirstK t N) ↔ Acc (f t)) :=
  no_table (fun _ N _ h => ⟨N, h⟩) (fun _ _ h ⟨N, hN⟩ => h.not_firstK N hN) m f ap Acc hm hap

/-! ## The run stops, with the marker inert -/

/-- The head run, with `K` inert, comes to a term with head `K` or without a head step. -/
def Stops (t : Term) : Prop := ∃ N v, Hd N t v ∧ (hdK v = true ∨ step? v = none)

theorem SK.hdS : ∀ {t : Term}, SK t → hdK t = false → hdS t = true
  | _, .S, _ => rfl
  | _, .K, h => nomatch h
  | .app f _, .app hf _, h => SK.hdS (t := f) hf h

theorem SK.step {t t' : Term} (h : Step t t') (ht : SK t) : SK t' := by
  induction h with
  | S f g x => cases ht with | app h1 hx => cases h1 with | app h2 hg => cases h2 with | app _ hf =>
      exact .app (.app hf hx) (.app hg hx)
  | K x y => cases ht with | app h1 _ => cases h1 with | app _ hx => exact hx
  | I x => cases ht with | app h1 _ => cases h1
  | left x _ ih => cases ht with | app h1 hx => exact .app (ih h1) hx

/-- **The rule of `K` is not used** before `K` first comes to the head: every earlier term has head `S`. -/
theorem hd_of_firstK : ∀ (N : Nat) {t : Term}, SK t → FirstK t N → ∃ v, Hd N t v ∧ hdK v = true
  | 0, t, _, h => by
    obtain ⟨v, hv, hk⟩ := h.1
    cases hv
    exact ⟨t, .refl _, hk⟩
  | N + 1, t, ht, h => by
    obtain ⟨v, hv, hk⟩ := h.1
    obtain ⟨w, hw, h0⟩ := h.2 0 (Nat.succ_pos _)
    cases hw
    cases hs : step? t with
    | none => simp [_root_.iter, hs] at hv
    | some t₁ =>
      simp only [_root_.iter, hs, Option.bind_some] at hv
      obtain ⟨u, hu, hk'⟩ := hd_of_firstK N (ht.step (step?_sound hs)) ⟨⟨v, hv, hk⟩, fun k hk => by
        obtain ⟨w, hw, h1⟩ := h.2 (k + 1) (Nat.succ_lt_succ hk)
        simp only [_root_.iter, hs, Option.bind_some] at hw
        exact ⟨w, hw, h1⟩⟩
      exact ⟨u, .step hs (ht.hdS h0) hu, hk'⟩

theorem iter_none {N : Nat} {t v : Term} (h : Hd N t v) (hn : step? v = none) : _root_.iter (N + 1) t = none := by
  induction h with
  | refl _ => simp [_root_.iter, hn]
  | step h1 _ _ ih => rw [_root_.iter, h1, Option.bind_some]; exact ih hn

theorem Endless.not_stops {t : Term} (h : Endless t) : ¬ Stops t := by
  rintro ⟨N, v, hv, hk | hn⟩
  · exact h.not_firstK N (UnitNum.firstK_of_hd hv hk)
  · obtain ⟨w, hw, _⟩ := h (N + 1)
    rw [iter_none hv hn] at hw
    cases hw

/-- `chain_iff` for "the head run stops, with the marker inert". -/
theorem chain_stops (k m l : Nat) : Stops (Ch k m l) ↔ k + m ≤ l := by
  constructor
  · exact fun hS => Nat.le_of_not_lt fun h => (chain_no h).not_stops hS
  · intro h
    obtain ⟨N, v, h1, hv⟩ := chain_yes h
    exact ⟨N, v, h1, .inl hv⟩

/-- **No finite table decides whether the run stops.** -/
theorem no_table_stops (m : Nat) (f : Term → Nat) (ap : Nat → Nat → Nat) (Acc : Nat → Prop) (hm : ∀ t, SK t → f t < m)
    (hap : ∀ a b, SK a → SK b → f (a ⬝ b) = ap (f a) (f b)) : ¬ ∀ t, SK t → nK t = 1 → (Stops t ↔ Acc (f t)) :=
  no_table (fun _ N ht h => by obtain ⟨v, hv, hk⟩ := hd_of_firstK N ht h; exact ⟨N, v, hv, .inl hk⟩)
    (fun _ _ h => h.not_stops) m f ap Acc hm hap

/-- With the rule of `K` it is another matter: `K O S` has the marker at the head, and its run is endless. -/
theorem rule_differs : SK (K ⬝ O ⬝ S) ∧ FirstK (K ⬝ O ⬝ S) 0 ∧ ∀ n, _root_.iter n (K ⬝ O ⬝ S) ≠ none := by
  refine ⟨.app (.app .K (.of_pure pure_O)) .S, ⟨⟨_, rfl, rfl⟩, fun k hk => absurd hk (Nat.not_lt_zero _)⟩, ?_⟩
  intro n hn
  cases n with
  | zero => cases hn
  | succ n =>
    obtain ⟨v, hv, _⟩ := endless_O n
    rw [show _root_.iter (n + 1) (K ⬝ O ⬝ S) = _root_.iter n O from rfl, hv] at hn
    cases hn

/-! ## Add one and subtract one in constant time -/

/-- The cells `W`, `S`, `S S`, then `c`. -/
def INC (c : Term) : Term := Successor.W ⬝ (S ⬝ (S ⬝ S ⬝ c))
/-- The cells `J (S S)`, `S`, then `P`. -/
def DEC (P : Term) : Term := J (S ⬝ S) ⬝ (S ⬝ P)

theorem INC_tape (c : Term) : INC c = tape [Successor.W, S, S ⬝ S] c := rfl
theorem DEC_tape (P : Term) : DEC P = tape [J (S ⬝ S), S] P := rfl

/-- **Add one**: `N` is any term, and it is not run. -/
theorem inc (c N : Term) (r : List Term) : ∃ r', Hd 13 (on (INC c ⬝ N) r) (on (c ⬝ L c N) r') := by
  obtain ⟨z, z', h1⟩ := Successor.hd_W (J c) N
  have h2' : Hd 3 (J c ⬝ N ⬝ L c N) (L c N ⬝ (N ⬝ L c N) ⬝ (c ⬝ L c N ⬝ (N ⬝ L c N))) := .of_runH rfl
  have h3 := letter c N (N ⬝ L c N) (c ⬝ L c N ⬝ (N ⬝ L c N))
  exact ⟨_ :: _ :: _ :: _ :: z :: z' :: r, ((h1.apps r).trans (h2'.apps (z :: z' :: r))).trans (h3.apps (z :: z' :: r))⟩

/-- **Subtract one** from a number: the half number `M A` with one letter less is on top. -/
theorem dec (P c M : Term) (r : List Term) : ∃ X r', Hd 10 (on (DEC P ⬝ L c M) r) (on (P ⬝ (M ⬝ X)) r') := by
  have h : ∃ X a b d e, Hd 10 (DEC P ⬝ L c M) (P ⬝ (M ⬝ X) ⬝ a ⬝ b ⬝ d ⬝ e) := ⟨_, _, _, _, _, .of_runH rfl⟩
  obtain ⟨X, a, b, d, e, h⟩ := h
  exact ⟨X, a :: b :: d :: e :: r, h.apps r⟩

/-- **Subtract one** from a half number. -/
theorem dec_half (P c M s : Term) (r : List Term) : ∃ X r', Hd 8 (on (DEC P ⬝ (L c M ⬝ s)) r) (on (P ⬝ (M ⬝ X)) r') := by
  have h : ∃ X a b d e, Hd 8 (DEC P ⬝ (L c M ⬝ s)) (P ⬝ (M ⬝ X) ⬝ a ⬝ b ⬝ d ⬝ e) := ⟨_, _, _, _, _, .of_runH rfl⟩
  obtain ⟨X, a, b, d, e, h⟩ := h
  exact ⟨X, a :: b :: d :: e :: r, h.apps r⟩

/-- At the base the address `u` is entered. -/
theorem dec_zero (P u : Term) (r : List Term) : ∃ X r', Hd 4 (on (DEC P ⬝ (S ⬝ u)) r) (on (u ⬝ X) r') :=
  ⟨_, _ :: r, Hd.apps (b := u ⬝ _ ⬝ _) (.of_runH rfl) r⟩

theorem dec_half_zero (P u s : Term) (r : List Term) :
    ∃ X r', Hd 4 (on (DEC P ⬝ (S ⬝ u ⬝ s)) r) (on (u ⬝ X) r') :=
  ⟨_, _ :: _ :: r, Hd.apps (b := u ⬝ _ ⬝ _ ⬝ _) (.of_runH rfl) r⟩

/-! ## A round that returns -/

/-- The tape of the round: the cells `J (S S)`, `S`, `W`, `S S`, then `P`. -/
def dd (P : Term) : Term := DEC (Successor.W ⬝ (S ⬝ S ⬝ P))

theorem dd_tape (P : Term) : dd P = tape [J (S ⬝ S), S, Successor.W, S ⬝ S] P := rfl

/-- The number with `m` letters that hold the address of the round, on the base `S u`. -/
def R (P u : Term) : Nat → Term
  | 0 => S ⬝ u
  | m + 1 => L (dd P) (R P u m)

theorem R_eq (P u : Term) : ∀ m, R P u m = num (List.replicate m (dd P)) (S ⬝ u)
  | 0 => rfl
  | m + 1 => congrArg (L (dd P)) (R_eq P u m)

/-- The entry that stands for the number `j` after a round; `s` is an argument that is passed over. -/
def T (P u : Term) (j : Nat) (s : Term) : Term := S ⬝ (S ⬝ S ⬝ P ⬝ (R P u j ⬝ s))

/-- `T (j + 1)` run on two arguments has the same head and the same first two arguments as the letter of `R (j + 1)`, after `7`
steps instead of `4`; the later arguments differ. -/
theorem T_succ (P u : Term) (j : Nat) (s b a : Term) : ∃ z z' z'', Hd 7 (T P u (j + 1) s ⬝ b ⬝ a)
    (a ⬝ (R P u j ⬝ a) ⬝ (dd P ⬝ a ⬝ (R P u j ⬝ a)) ⬝ z ⬝ z' ⬝ z'') := ⟨_, _, _, .of_runH rfl⟩

/-- `T 0` run on two arguments enters `u` with the same first argument as `S u`, after `4` steps instead of `1`. -/
theorem T_zero (P u s b a : Term) : ∃ z z' z'', Hd 4 (T P u 0 s ⬝ b ⬝ a) (u ⬝ a ⬝ z ⬝ z' ⬝ z'') := ⟨_, _, _, .of_runH rfl⟩

/-- The second half of the round, on a half number with a letter: back to the start of the tape. -/
theorem repair (P u : Term) (j : Nat) (s : Term) (r : List Term) :
    ∃ r', Hd 19 (on (Successor.W ⬝ (S ⬝ S ⬝ P) ⬝ (R P u (j + 1) ⬝ s)) r) (on (dd P ⬝ T P u (j + 1) s) r') := by
  obtain ⟨z, z', h1⟩ := Successor.hd_W (S ⬝ S ⬝ P) (R P u (j + 1) ⬝ s)
  have h2 : ∀ x y, Hd 2 (S ⬝ S ⬝ P ⬝ x ⬝ y) (x ⬝ y ⬝ (P ⬝ x ⬝ y)) := fun _ _ => .of_runH rfl
  have h3 := letter (dd P) (R P u j) s (T P u (j + 1) s)
  obtain ⟨a, b, c, h4⟩ := T_succ P u j s (R P u j ⬝ T P u (j + 1) s) (dd P ⬝ T P u (j + 1) s ⬝ (R P u j ⬝ T P u (j + 1) s))
  let σ := z :: z' :: r
  let τ := (s ⬝ T P u (j + 1) s) :: (P ⬝ (R P u (j + 1) ⬝ s) ⬝ T P u (j + 1) s) :: σ
  exact ⟨_ :: _ :: _ :: a :: b :: c :: τ, (((h1.apps r).trans ((h2 _ _).apps σ)).trans
    (h3.apps ((P ⬝ (R P u (j + 1) ⬝ s) ⬝ T P u (j + 1) s) :: σ))).trans (h4.apps τ)⟩

/-- The same on a half number without a letter: `u` is entered. -/
theorem repair_zero (P u s : Term) (r : List Term) :
    ∃ r', Hd 9 (on (Successor.W ⬝ (S ⬝ S ⬝ P) ⬝ (R P u 0 ⬝ s)) r) (on (u ⬝ T P u 0 s) r') := by
  have h : ∃ a b c d, Hd 9 (Successor.W ⬝ (S ⬝ S ⬝ P) ⬝ (R P u 0 ⬝ s)) (u ⬝ T P u 0 s ⬝ a ⬝ b ⬝ c ⬝ d) :=
    ⟨_, _, _, _, .of_runH rfl⟩
  obtain ⟨a, b, c, d, h⟩ := h
  exact ⟨a :: b :: c :: d :: r, h.apps r⟩

/-- The first half of the round on the entry `T (j + 1)`. -/
theorem dec_T (P u : Term) (j : Nat) (s : Term) (r : List Term) :
    ∃ X r', Hd 13 (on (dd P ⬝ T P u (j + 1) s) r) (on (Successor.W ⬝ (S ⬝ S ⬝ P) ⬝ (R P u j ⬝ X)) r') := by
  have h : ∃ X a b c d e f, Hd 13 (dd P ⬝ T P u (j + 1) s)
      (Successor.W ⬝ (S ⬝ S ⬝ P) ⬝ (R P u j ⬝ X) ⬝ a ⬝ b ⬝ c ⬝ d ⬝ e ⬝ f) := ⟨_, _, _, _, _, _, _, .of_runH rfl⟩
  obtain ⟨X, a, b, c, d, e, f, h⟩ := h
  exact ⟨X, a :: b :: c :: d :: e :: f :: r, h.apps r⟩

/-- **The round returns**: started on `R (m + 2)`, the tape is entered again at step `29 + 32 i` with `m + 1 - i` on top. -/
theorem visit (P u : Term) (m : Nat) (r : List Term) : ∀ i, i ≤ m →
    ∃ s r', Hd (29 + 32 * i) (on (dd P ⬝ R P u (m + 2)) r) (on (dd P ⬝ T P u (m + 1 - i) s) r')
  | 0, _ => by
    obtain ⟨X, r₁, h1⟩ := dec (Successor.W ⬝ (S ⬝ S ⬝ P)) (dd P) (R P u (m + 1)) r
    obtain ⟨r₂, h2⟩ := repair P u m X r₁
    exact ⟨X, r₂, h1.trans h2⟩
  | i + 1, hi => by
    obtain ⟨s, r₁, h1⟩ := visit P u m r i (by omega)
    rw [show m + 1 - i = (m - i - 1 + 1) + 1 by omega] at h1
    obtain ⟨X, r₂, h2⟩ := dec_T P u (m - i - 1 + 1) s r₁
    obtain ⟨r₃, h3⟩ := repair P u (m - i - 1) X r₂
    rw [show m + 1 - (i + 1) = m - i - 1 + 1 by omega]
    exact ⟨X, r₃, ((h1.trans h2).trans h3).cast (by omega)⟩

/-- **The round ends**: from `R (m + 1)` the address `u` is entered after `32 (m + 1) - 13` steps. -/
theorem reach (P u : Term) (r : List Term) : ∀ m,
    ∃ s r', Hd (32 * m + 19) (on (dd P ⬝ R P u (m + 1)) r) (on (u ⬝ T P u 0 s) r')
  | 0 => by
    obtain ⟨X, r₁, h1⟩ := dec (Successor.W ⬝ (S ⬝ S ⬝ P)) (dd P) (R P u 0) r
    obtain ⟨r₂, h2⟩ := repair_zero P u X r₁
    exact ⟨X, r₂, h1.trans h2⟩
  | m + 1 => by
    obtain ⟨s, r₁, h1⟩ := visit P u m r m (Nat.le_refl m)
    rw [show m + 1 - m = 0 + 1 by omega] at h1
    obtain ⟨X, r₂, h2⟩ := dec_T P u 0 s r₁
    obtain ⟨r₃, h3⟩ := repair_zero P u X r₂
    exact ⟨X, r₃, ((h1.trans h2).trans h3).cast (by omega)⟩

/-! ## Even or odd -/

/-- The opponent `C h`; `c` is any term. -/
def C (c : Term) : Term := S ⬝ (J c ⬝ (S ⬝ S))
/-- The code of all letters. -/
def EC (c : Term) : Term := S ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ C c)

/-- The number with `m` letters `L (EC c)` on the base `S u`. -/
def M (c u : Term) : Nat → Term
  | 0 => S ⬝ u
  | m + 1 => L (EC c) (M c u m)

/-- From the opponent `C h` to the opponent `S S h`. -/
theorem toSS (c u a h : Term) (m : Nat) (r : List Term) : ∃ a' h' r',
    Hd 8 (on (M c u (m + 1) ⬝ a ⬝ (C c ⬝ h)) r) (on (M c u m ⬝ a' ⬝ (S ⬝ S ⬝ h')) r') := by
  have e : ∃ p q s t, Hd 8 (M c u (m + 1) ⬝ a ⬝ (C c ⬝ h))
      (M c u m ⬝ (C c ⬝ h) ⬝ (S ⬝ S ⬝ (M c u m ⬝ (C c ⬝ h))) ⬝ p ⬝ q ⬝ s ⬝ t) := ⟨_, _, _, _, .of_runH rfl⟩
  obtain ⟨p, q, s, t, e⟩ := e
  exact ⟨_, _, p :: q :: s :: t :: r, e.apps r⟩

/-- From the opponent `S S h` over one letter. -/
theorem over (c u a h : Term) (m : Nat) (r : List Term) : ∃ r', Hd 6 (on (M c u (m + 1) ⬝ a ⬝ (S ⬝ S ⬝ h)) r)
    (on (M c u m ⬝ (S ⬝ S ⬝ h) ⬝ (EC c ⬝ (S ⬝ S ⬝ h) ⬝ (M c u m ⬝ (S ⬝ S ⬝ h)))) r') := by
  have e : ∃ p q, Hd 6 (M c u (m + 1) ⬝ a ⬝ (S ⬝ S ⬝ h))
      (M c u m ⬝ (S ⬝ S ⬝ h) ⬝ (EC c ⬝ (S ⬝ S ⬝ h) ⬝ (M c u m ⬝ (S ⬝ S ⬝ h))) ⬝ p ⬝ q) := ⟨_, _, .of_runH rfl⟩
  obtain ⟨p, q, e⟩ := e
  exact ⟨p :: q :: r, e.apps r⟩

/-- Two letters take `23` steps, and the opponent has the form `C h` again. -/
theorem pair (c u a h : Term) (m : Nat) (r : List Term) : ∃ a' h' r',
    Hd 23 (on (M c u (m + 3) ⬝ a ⬝ (C c ⬝ h)) r) (on (M c u (m + 1) ⬝ a' ⬝ (C c ⬝ h')) r') := by
  obtain ⟨a₁, h₁, r₁, e1⟩ := toSS c u a h (m + 2) r
  obtain ⟨r₂, e2⟩ := over c u a₁ h₁ (m + 1) r₁
  have e3 := (letter (EC c) (M c u m) (S ⬝ S ⬝ h₁) (EC c ⬝ (S ⬝ S ⬝ h₁) ⬝ (M c u (m + 1) ⬝ (S ⬝ S ⬝ h₁)))).apps r₂
  have e4 : ∀ q x, ∃ p p', Hd 5 (EC c ⬝ q ⬝ x) (x ⬝ (C c ⬝ x) ⬝ p ⬝ p') := fun _ _ => ⟨_, _, .of_runH rfl⟩
  obtain ⟨p, p', e4⟩ := e4 (S ⬝ S ⬝ h₁) (M c u (m + 1) ⬝ (S ⬝ S ⬝ h₁))
  exact ⟨_, _, p :: p' :: _ :: _ :: _ :: r₂, ((e1.trans e2).trans e3).trans (e4.apps (_ :: _ :: _ :: r₂))⟩

/-- **Odd**: `2 n + 1` letters end at `u` with an entry `S S X` on top. -/
theorem odd (c u : Term) : ∀ (n : Nat) (a h : Term) (r : List Term),
    ∃ X r', Hd (23 * n + 9) (on (M c u (2 * n + 1) ⬝ a ⬝ (C c ⬝ h)) r) (on (u ⬝ (S ⬝ S ⬝ X)) r')
  | 0, a, h, r => by
    obtain ⟨a', h', r₁, e1⟩ := toSS c u a h 0 r
    exact ⟨h', _ :: r₁, e1.trans ((base u a' _).apps r₁)⟩
  | n + 1, a, h, r => by
    obtain ⟨a', h', r₁, e1⟩ := pair c u a h (2 * n) r
    obtain ⟨X, r₂, e2⟩ := odd c u n a' h' r₁
    exact ⟨X, r₂, (e1.trans e2).cast (by omega)⟩

/-- **Even**: `2 n + 2` letters end at `u` with an entry `EC c Q (S u Q)` on top. -/
theorem even (c u : Term) : ∀ (n : Nat) (a h : Term) (r : List Term),
    ∃ Q r', Hd (23 * n + 15) (on (M c u (2 * n + 2) ⬝ a ⬝ (C c ⬝ h)) r) (on (u ⬝ (EC c ⬝ Q ⬝ (S ⬝ u ⬝ Q))) r')
  | 0, a, h, r => by
    obtain ⟨a', h', r₁, e1⟩ := toSS c u a h 1 r
    obtain ⟨r₂, e2⟩ := over c u a' h' 0 r₁
    exact ⟨_, _ :: r₂, (e1.trans e2).trans ((base u _ _).apps r₂)⟩
  | n + 1, a, h, r => by
    obtain ⟨a', h', r₁, e1⟩ := pair c u a h (2 * n + 1) r
    obtain ⟨Q, r₂, e2⟩ := even c u n a' h' r₁
    exact ⟨Q, r₂, (e1.trans e2).cast (by omega)⟩

/-! ## Purity -/

theorem pure_dd {P : Term} (hP : PureS P) : PureS (dd P) :=
  .app (pure_J (.app .S .S)) (.app .S (.app Successor.pure_W (.app (.app .S .S) hP)))

theorem pure_num {P : Term} (hP : PureS P) : ∀ {cs : List Term}, (∀ c ∈ cs, PureS c) → PureS (num cs P)
  | [], _ => hP
  | c :: _, h => .app .S (.app (pure_J (h c (List.mem_cons_self ..)))
      (pure_num hP fun d hd => h d (List.mem_cons_of_mem _ hd)))

/-- The entries of `odd` and `even` are always different terms. -/
theorem forms (c Q u X : Term) : S ⬝ S ⬝ X ≠ EC c ⬝ Q ⬝ (S ⬝ u ⬝ Q) := by
  intro h
  simp [EC] at h

end Race
