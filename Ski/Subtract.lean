import Ski.ReusedLoop
open Term HnfS

/-!
# Subtract and compare: one number runs on the other (UNIV-P4-FEEDBACK §172)

Notes: `notes/UNIV-P4-FEEDBACK.md` §172; `notes/checks/univ/fb223_brun.py` (I0, I1).  The letter `nu` was suggested in discussion.

Two numbers need not be two stores in one term.  Here the number `b` is a program and the number `a` is its argument: `nus M b` is `b` letters `nu` in front of a term `M`, and it is applied to the stack `mus (ba e C) a` of `a` letters `mu` on a base with the program `C`.

* **The letter** `nu q = l0 (rho q)`.  For every term `q` it takes one letter `mu` off any store of the class `FirstReader.Ms` and calls `q` on a store of the class with one letter less (`nu_pop`), in 6 steps more than `FirstReader.pop`.
  In `LQ Q` the program `Q` stands to the left of a closed `S`; `nu q` is a chain of closed prefixes on `q`, of 36 leaves (`nu_size`).
* **Programs write it** (`put`, `put_rule`).  `put M`, closed for closed `M`, comes from any term `q` to `M` on the literal `nu q`, in 10 steps.  The number of letters in front of an atom is determined by the term (`nus_inj`; `nus_unique` for every `M` that is not itself a letter on something).
  `puts_rule`: `b` copies of `put`, one inside the other, add `b` letters.
* **SUBTRACT AND COMPARE** (`compare`), for all `a`, `b` and all terms `M`, `C`, `e`, in one run from `nus M b ⬝ mus (ba e C) a`:
  if `b ≤ a`, then `M` is called on a store of the class with exactly `a - b` letters; if `a < b`, then `C` is called on a term `S S u`.  The steps are exact (`st`, `se`).
  In the second case `a + 1` letters `nu` are used up, the last one to find the stack empty, and the next argument of `C` is a reader, already applied to the same `S S u`, that holds the `b - a - 1` letters left.
* **Neither program is called before** (`first`, for the base `ba S C`), in this sense: with marks for `M` and `C` the head is `S` until the right mark comes, and up to there, for all `M` and `C`, the run is the marked run with `M` and `C` put for the marks.
* **The store can be used.**  Its count is determined by the term (`ReusedLoop.ms_unique`, and `ms_unique2` for two different bases); for `0 < b ≤ a` it is the literal stack of `a - b` letters under two wrappers (`handed`);
  and both cases hold again from any store of the class on a base (`compare_ms`).  The class promises something only for visitors that call their first argument.
* **The first mark tells** (`verdict`).  With the marks `K` and `I` for `M` and `C`, the run comes to `K` iff `b ≤ a`, and to `I` iff `a < b`.  Runs in the sense of `Hd` go on only while the head is `S`, so they stop at the first mark.

**What this is not.**
* Subtraction by itself is not new here: the letters `LQ` of `FirstReader` give it too, by `pop` and `pop_empty`.  A number `b` of this kind is "take one" written out `b` times and used up.  New is that a program can write the letter on a term it does not know.
* Writing and running are not joined: no theorem here writes `b` and then applies it to a stack in the same run.  `put M` leaves five new arguments behind `M (nu q)`, in front of the old ones (seen in the proof of `put_rule`, not in its statement).
* The two cases exclude each other for the marks only.  Programs that run can both be called in one run (`both`).
* `K` and `I` are marks: `step?` has rules for them, and it is `Hd` that stops there.  No verdict of a term of `S` alone is given.
* The number `b` drives the run.  No program is fetched again: each letter `nu` is used once, and there is no loop and no state.
* In the case `a < b` the letters that are left stand in the reader, literally, but nothing here uses them as a number again.
* `mus` and `nus` are two kinds of number, and the result `a - b` is of the first kind.
* The steps are few, the terms are not small: written out as a tree, the store handed over holds many copies of `M` and `C` (7805198 leaves for `a = 6`, `b = 1` in a run with marks; tested, not proved).
* Nothing is said about universality.
-/

namespace Subtract
open OpenLetter hiding G
open OwnRacer hiding G
open S10 ParityReader ParityStack SteeredLoop RaceRound SelfStop SameCopy PushPop
open Launch hiding push_rule read_top decides wd
open TruePop hiding rest_rule
open StackTable (mu fm mu_write)
open MuPair (mus)
open FirstReader (l0 v0 fin hl re launch0 picks0 Pk pk_ly Ms ms_mus pop_empty)

/-! ## The letter -/

/-- What stands in the program slot of the reader: closed prefixes on `q`. -/
def rho (q : Term) : Term := S ⬝ (S ⬝ (S ⬝ (S ⬝ g))) ⬝ (S ⬝ q)
/-- **The letter**: takes one from the argument and goes on with `q`. -/
def nu (q : Term) : Term := l0 (rho q)
theorem nu_size (q : Term) : TransferLoop.sz (nu q) = 36 + TransferLoop.sz q := by
  have h1 : TransferLoop.sz (S ⬝ (S ⬝ fin)) = 23 := rfl
  have h2 : TransferLoop.sz (S ⬝ (S ⬝ (S ⬝ (S ⬝ g)))) = 9 := rfl
  show TransferLoop.sz (S ⬝ (S ⬝ fin)) + (1 + (2 + (TransferLoop.sz (S ⬝ (S ⬝ (S ⬝ (S ⬝ g)))) + (1 + TransferLoop.sz q)))) = _
  rw [h1, h2]; omega
/-- `b` letters in front of `M`. -/
def nus (M : Term) : Nat → Term
  | 0 => M
  | b + 1 => nu (nus M b)

set_option maxRecDepth 8000 in
/-- **The read**: `q` gets the rest, under one more wrapper. -/
theorem read (q h y u : Term) (r : List Term) : ∃ r', Hd 81 (on (v0 (rho q) h ⬝ nn u ⬝ (fm y ⬝ nn u ⬝ (v0 (rho q) h ⬝ nn u))) r)
    (on (q ⬝ (S ⬝ re y (v0 (rho q) h) u ⬝ (S ⬝ q ⬝ (S ⬝ re y (v0 (rho q) h) u)))) r') := by
  have h : ∃ l, Hd 81 (v0 (rho q) h ⬝ nn u ⬝ (fm y ⬝ nn u ⬝ (v0 (rho q) h ⬝ nn u))) (on (q ⬝ (S ⬝ re y (v0 (rho q) h) u ⬝ (S ⬝ q ⬝ (S ⬝ re y (v0 (rho q) h) u)))) l) :=
    ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
/-- **Any first-kind visitor at the top letter** of a store of the class: the base calls it on the code of that letter. -/
theorem letter {e C b N : Term} {k w f j o wb fb : Nat} (hb : Nu (ba e C) wb fb b) (h : Ms b k w f j o N) : ∀ {m}, k = m + 1 → ∃ y w' f' j' o',
    Ms b m w' f' j' o' y ∧ w = w' + 9 * j' + o' + 46 ∧ f = f' + 6 ∧
    ∀ {κ : Nat} {V : Term}, Pk κ V → ∀ r, ∃ u r', Hd (10 + (w + f + (wb + fb)) + (5 + κ) * j + o) (on (N ⬝ V) r) (on (V ⬝ nn u ⬝ (fm y ⬝ nn u ⬝ (V ⬝ nn u))) r') := by
  induction h with
  | base => exact fun h => nomatch h
  | @push k w f j o y hy _ =>
    intro m hm
    cases hm
    refine ⟨y, w, f, j, o, hy, rfl, rfl, fun {κ V} _ r => ?_⟩
    obtain ⟨q, r₁, h1⟩ := mu_write y V r
    obtain ⟨G, x, r₂, h2⟩ := hy.trip hb (pk_ly (fm y) V q) r₁
    obtain ⟨x1, x2, h3⟩ := ly_rule (fm y) V q (J C ⬝ G)
    exact ⟨_, x1 :: x2 :: x :: r₂, ((h1.trans h2).trans (h3.apps (x :: r₂))).cast (by rw [Nat.mul_zero]; omega)⟩
  | pack u _ ih =>
    intro m hm
    obtain ⟨y, w', f', j', o', h1, h2, h3, h4⟩ := ih hm
    refine ⟨y, w', f', j', o', h1, h2, h3, fun {κ V} hV r => ?_⟩
    obtain ⟨r₁, h5⟩ := hV.kd _ u r
    obtain ⟨u', r', h6⟩ := h4 hV r₁
    exact ⟨u', r', (h5.trans h6).cast (by rw [Nat.mul_succ]; omega)⟩
  | hold X _ ih =>
    intro m hm
    obtain ⟨y, w', f', j', o', h1, h2, h3, h4⟩ := ih hm
    refine ⟨y, w', f', j', o', h1, h2, h3, fun {κ V} hV r => ?_⟩
    obtain ⟨r₁, h5⟩ := hV.hold _ X r
    obtain ⟨u', r', h6⟩ := h4 hV r₁
    exact ⟨u', r', (h5.trans h6).cast (by rw [Nat.mul_succ]; omega)⟩
  | rest n _ ih =>
    intro m hm
    obtain ⟨y, w', f', j', o', h1, h2, h3, h4⟩ := ih hm
    refine ⟨y, w', f', j', o', h1, h2, h3, fun {κ V} hV r => ?_⟩
    obtain ⟨u', r', h6⟩ := h4 hV ((n ⬝ V) :: r)
    exact ⟨u', r', (((TruePop.rest_rule _ n _).apps r).trans h6).cast (by omega)⟩
/-- **ONE LETTER RUNS**: for every term `q`, `nu q` takes a letter off any store of the class and calls `q` on a store of the class with one letter less; 6 steps more than `FirstReader.pop`. -/
theorem nu_pop {e C b N : Term} {m w f j o wb fb : Nat} (hb : Nu (ba e C) wb fb b) (h : Ms b (m + 1) w f j o N) : ∃ w' f' j' o',
    w = w' + 9 * j' + o' + 46 ∧ f = f' + 6 ∧ ∀ q r, ∃ N' r', Ms b m w' f' (j' + 1) (o' + 1) N' ∧
      Hd (124 + (w + f + (wb + fb)) + 9 * j + o) (on (nu q ⬝ N) r) (on (q ⬝ N') r') := by
  obtain ⟨y, w', f', j', o', hy, e1, e2, h1⟩ := letter hb h rfl
  refine ⟨w', f', j', o', e1, e2, fun q r => ?_⟩
  obtain ⟨r₁, h2⟩ := launch0 (rho q) N r
  obtain ⟨u, r₂, h3⟩ := h1 (picks0 (rho q) N) r₁
  obtain ⟨r', h4⟩ := read q N y u r₂
  exact ⟨_, r', (hy.hold _).rest _, ((h2.trans h3).trans h4).cast (by omega)⟩

/-! ## Programs write the letter -/

/-- Writes `nu` on its argument and goes on with `M`. -/
def put (M : Term) : Term := U S (U (S ⬝ (S ⬝ (S ⬝ (S ⬝ g)))) (U (S ⬝ S) (U S (U (S ⬝ (S ⬝ fin)) M))))
/-- **ADD ONE**: for every term `q` the program `put M` comes to `M` on the literal `nu q`. -/
theorem put_rule (M q : Term) (r : List Term) : ∃ r', Hd 10 (on (put M ⬝ q) r) (on (M ⬝ nu q) r') := by
  have h : ∃ l, Hd 10 (put M ⬝ q) (on (M ⬝ nu q) l) := ⟨[_, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
theorem put_closed {M : Term} (h : PureS M) : PureS (put M) := by
  show PureS (U _ _)
  repeat first | exact h | constructor
theorem nus_closed {M : Term} (h : PureS M) : ∀ b, PureS (nus M b)
  | 0 => h
  | b + 1 => by
    have := nus_closed h b
    show PureS (nu (nus M b))
    repeat first | exact this | constructor
/-- `put` on a number of this kind gives the next one. -/
theorem put_nus (M M' : Term) (b : Nat) (r : List Term) : ∃ r', Hd 10 (on (put M' ⬝ nus M b) r) (on (M' ⬝ nus M (b + 1)) r') := put_rule M' _ r
theorem nu_inj {q q' : Term} (h : nu q = nu q') : q = q' := by simpa [nu, l0, rho, U] using h
/-- **One count**: if `M` is not itself a letter on something, the number of letters is determined by the term. -/
theorem nus_unique {M : Term} (hM : ∀ q, M ≠ nu q) : ∀ {b b' : Nat}, nus M b = nus M b' → b = b'
  | 0, 0, _ => rfl
  | 0, _ + 1, h => (hM _ h).elim
  | _ + 1, 0, h => (hM _ h.symm).elim
  | _ + 1, _ + 1, h => congrArg Nat.succ (nus_unique hM (nu_inj h))
theorem nus_inj {b b' : Nat} (h : nus K b = nus K b') : b = b' := nus_unique (fun q h => by simp [nu, l0, U] at h) h

/-- `b` copies of `put`, one inside the other. -/
def puts (M' : Term) : Nat → Term
  | 0 => M'
  | b + 1 => put (puts M' b)
/-- **ADD `b`**: the program has `b` parts, one for each letter; it is no loop. -/
theorem puts_rule (M M' : Term) : ∀ (b c : Nat) (r : List Term), ∃ r', Hd (10 * b) (on (puts M' b ⬝ nus M c) r) (on (M' ⬝ nus M (c + b)) r')
  | 0, _, r => ⟨r, .refl _⟩
  | b + 1, c, r => by
    obtain ⟨r₁, h1⟩ := put_nus M (puts M' b) c r
    obtain ⟨r', h2⟩ := puts_rule M M' b (c + 1) r₁
    have h := (h1.trans h2).cast (show 10 + 10 * b = 10 * (b + 1) by omega)
    rw [show c + 1 + b = c + (b + 1) by omega] at h
    exact ⟨r', h⟩

/-! ## Subtract and compare -/

/-- **Any store of the class** with `d + b` letters: `M` gets a store of the class with `d`. -/
theorem subs {e C b₀ : Term} {wb fb d : Nat} (hb : Nu (ba e C) wb fb b₀) (M : Term) : ∀ (b : Nat) {w f j o : Nat} {N : Term}, Ms b₀ (d + b) w f j o N → ∀ r,
    ∃ n w' f' j' o' N' r', Ms b₀ d w' f' j' o' N' ∧ Hd n (on (nus M b ⬝ N) r) (on (M ⬝ N') r')
  | 0, _, _, _, _, N, h, r => ⟨0, _, _, _, _, N, r, h, .refl _⟩
  | b + 1, _, _, _, _, _, h, r => by
    obtain ⟨_, _, _, _, _, _, h1⟩ := nu_pop hb h
    obtain ⟨_, r₁, hN, h2⟩ := h1 (nus M b) r
    obtain ⟨n, w', f', j', o', N', r', h3, h4⟩ := subs hb M b hN r₁
    exact ⟨_, w', f', j', o', N', r', h3, h2.trans h4⟩
/-- The same with exact steps, from a store under one holder and one rest, as a pop leaves it. -/
theorem subs1 (e C : Term) (d : Nat) (M : Term) : ∀ (b : Nat) {N : Term}, Ms (ba e C) (d + b) (46 * (d + b)) (6 * (d + b)) 1 1 N → ∀ r, ∃ N' r',
    Ms (ba e C) d (46 * d) (6 * d) 1 1 N' ∧ Hd (26 * (b * b) + 160 * b + 52 * (d * b)) (on (nus M b ⬝ N) r) (on (M ⬝ N') r')
  | 0, N, h, r => ⟨N, r, h, (Hd.refl _).cast (by simp)⟩
  | b + 1, N, h, r => by
    obtain ⟨w', f', j', o', e1, e2, h1⟩ := nu_pop (m := d + b) (Nu.zero _) h
    obtain ⟨N₁, r₁, hN, h2⟩ := h1 (nus M b) r
    obtain ⟨e3, e4⟩ := hN.count
    obtain rfl : w' = 46 * (d + b) := by omega
    obtain rfl : f' = 6 * (d + b) := by omega
    obtain rfl : j' = 0 := by omega
    obtain rfl : o' = 0 := by omega
    obtain ⟨N', r', h3, h4⟩ := subs1 e C d M b hN r₁
    refine ⟨N', r', h3, (h2.trans h4).cast ?_⟩
    have a1 : (b + 1) * (b + 1) = b * b + 2 * b + 1 := by rw [Nat.add_mul, Nat.mul_add]; omega
    have a2 : d * (b + 1) = d * b + d := Nat.mul_succ d b
    rw [a1, a2]; omega

/-- The steps from `d + b` literal letters to `M`; for `b = 0` there are none. -/
def st (d b : Nat) : Nat := 26 * (b * b) + 160 * b + 52 * (d * b) - 10
/-- The steps from `a` literal letters to `C`. -/
def se (a : Nat) : Nat := 26 * (a * a) + 160 * a + 55
/-- From the literal stack. -/
theorem subs0 (e C : Term) (d : Nat) (M : Term) (b : Nat) (r : List Term) : ∃ w f j o N r', (b = 0 → j = 0 ∧ o = 0) ∧ (0 < b → w = 46 * d ∧ f = 6 * d ∧ j = 1 ∧ o = 1) ∧
    Ms (ba e C) d w f j o N ∧ Hd (st d b) (on (nus M b ⬝ mus (ba e C) (d + b)) r) (on (M ⬝ N) r') := by
  cases b with
  | zero => exact ⟨_, _, 0, 0, _, r, fun _ => ⟨rfl, rfl⟩, fun h => (Nat.lt_irrefl 0 h).elim, ms_mus _ d, (Hd.refl _).cast (by simp [st])⟩
  | succ b =>
    obtain ⟨w', f', j', o', e1, e2, h1⟩ := nu_pop (m := d + b) (Nu.zero _) (ms_mus (ba e C) (d + b + 1))
    obtain ⟨N₁, r₁, hN, h2⟩ := h1 (nus M b) r
    obtain ⟨e3, e4⟩ := hN.count
    obtain rfl : w' = 46 * (d + b) := by omega
    obtain rfl : f' = 6 * (d + b) := by omega
    obtain rfl : j' = 0 := by omega
    obtain rfl : o' = 0 := by omega
    obtain ⟨N', r', h3, h4⟩ := subs1 e C d M b hN r₁
    refine ⟨_, _, 1, 1, N', r', (fun h => nomatch h), fun _ => ⟨rfl, rfl, rfl, rfl⟩, h3, (h2.trans h4).cast ?_⟩
    have a1 : (b + 1) * (b + 1) = b * b + 2 * b + 1 := by rw [Nat.add_mul, Nat.mul_add]; omega
    have a2 : d * (b + 1) = d * b + d := Nat.mul_succ d b
    rw [st, a1, a2]; omega
theorem nus_add (M : Term) (c : Nat) : ∀ a, nus (nus M c) a = nus M (c + a)
  | 0 => rfl
  | a + 1 => congrArg nu (nus_add M c a)

/-- **SUBTRACT AND COMPARE**, for all numbers `a`, `b` and all terms `M`, `C`, `e`, in one run.
If `b ≤ a`, then `M` is called on a store with exactly `a - b` letters.  If `a < b`, then `C` is called on `S S u`.  By then `a + 1` letters `nu` are used up, the last one to find the stack empty; the next argument is a reader, already applied to the same `S S u`, that holds the `b - a - 1` letters left in front of `M`.
That neither program is called before is `first`. -/
theorem compare (e C M : Term) (a b : Nat) (r : List Term) :
    (b ≤ a → ∃ w f j o N r', Ms (ba e C) (a - b) w f j o N ∧ Hd (st (a - b) b) (on (nus M b ⬝ mus (ba e C) a) r) (on (M ⬝ N) r')) ∧
    (a < b → ∃ N u r', Hd (se a) (on (nus M b ⬝ mus (ba e C) a) r) (on (C ⬝ nn u) ((v0 (rho (nus M (b - a - 1))) N ⬝ nn u) :: r'))) := by
  constructor
  · intro h
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' h
    obtain ⟨w, f, j, o, N, r', _, _, h1, h2⟩ := subs0 e C d M b r
    rw [Nat.add_sub_cancel]
    exact ⟨w, f, j, o, N, r', h1, h2⟩
  · intro h
    obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 + a := ⟨b - a - 1, by omega⟩
    rw [show c + 1 + a - a - 1 = c by omega]
    obtain ⟨w, f, j, o, N, r₁, i0, i1, h1, h2⟩ := subs0 e C 0 (nus M (c + 1)) a r
    obtain ⟨u, r', h3⟩ := pop_empty h1 (rho (nus M c)) r₁
    rw [nus_add, Nat.zero_add] at h2
    refine ⟨N, u, r', (h2.trans h3).cast ?_⟩
    rw [st, se, Nat.zero_mul]
    cases a with
    | zero => obtain ⟨rfl, rfl⟩ := i0 rfl; rfl
    | succ a => obtain ⟨_, _, rfl, rfl⟩ := i1 (Nat.succ_pos a); omega
/-- **The same from any store of the class** on a base, for instance one that an earlier number has left; without step counts. -/
theorem compare_ms {e C N : Term} {a w f j o : Nat} (h : Ms (ba e C) a w f j o N) (M : Term) (b : Nat) (r : List Term) :
    (b ≤ a → ∃ n w' f' j' o' N' r', Ms (ba e C) (a - b) w' f' j' o' N' ∧ Hd n (on (nus M b ⬝ N) r) (on (M ⬝ N') r')) ∧
    (a < b → ∃ n N' u r', Hd n (on (nus M b ⬝ N) r) (on (C ⬝ nn u) ((v0 (rho (nus M (b - a - 1))) N' ⬝ nn u) :: r'))) := by
  constructor
  · intro hb
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hb
    rw [Nat.add_sub_cancel]
    exact subs (Nu.zero _) M b h r
  · intro hb
    obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 + a := ⟨b - a - 1, by omega⟩
    rw [show c + 1 + a - a - 1 = c by omega]
    have h' : Ms (ba e C) (0 + a) w f j o N := by rw [Nat.zero_add]; exact h
    obtain ⟨n, _, _, _, _, N', r₁, h1, h2⟩ := subs (d := 0) (Nu.zero _) (nus M (c + 1)) a h' r
    obtain ⟨u, r', h3⟩ := pop_empty h1 (rho (nus M c)) r₁
    rw [nus_add] at h2
    exact ⟨_, N', u, r', h2.trans h3⟩
/-- Without wrappers the store is the literal stack. -/
theorem lit {b N : Term} {m w f j o : Nat} (h : Ms b m w f j o N) : w = 46 * m → j = 0 → o = 0 → N = mus b m := by
  induction h with
  | base => exact fun _ _ _ => rfl
  | push h ih =>
    intro hw _ _
    have := h.count
    rw [ih (by omega) (by omega) (by omega)]; rfl
  | pack => exact fun _ h => nomatch h
  | hold => exact fun _ h => nomatch h
  | rest => exact fun _ _ h => nomatch h
/-- With one wrapper of each kind the literal stack stands inside. -/
theorem shape {b N : Term} {m : Nat} (h : Ms b m (46 * m) (6 * m) 1 1 N) :
    (∃ X n, N = S ⬝ hl (mus b m) X ⬝ n) ∨ (∃ X n, N = hl (S ⬝ mus b m ⬝ n) X) ∨
    (∃ u n, N = S ⬝ hq (mus b m) u ⬝ n) ∨ (∃ u n, N = hq (S ⬝ mus b m ⬝ n) u) := by
  generalize hw : 46 * m = w at h
  generalize hf : 6 * m = f at h
  generalize hj : 1 = j at h
  generalize ho : 1 = o at h
  cases h with
  | base => cases hj
  | push => cases hj
  | pack u h =>
    cases hj; cases ho
    cases h with | rest n h => exact .inr (.inr (.inr ⟨u, n, by rw [lit h hw.symm rfl rfl]⟩))
  | hold X h =>
    cases hj; cases ho
    cases h with | rest n h => exact .inr (.inl ⟨X, n, by rw [lit h hw.symm rfl rfl]⟩)
  | rest n h =>
    cases hj; cases ho
    cases h with
    | pack u h => exact .inr (.inr (.inl ⟨u, n, by rw [lit h hw.symm rfl rfl]⟩))
    | hold X h => exact .inl ⟨X, n, by rw [lit h hw.symm rfl rfl]⟩
/-- **What `M` gets**, for `0 < b ≤ a`: the literal stack of `a - b` letters under two wrappers. -/
theorem handed (e C M : Term) {a b : Nat} (hb : 0 < b) (h : b ≤ a) (r : List Term) : ∃ N r', Hd (st (a - b) b) (on (nus M b ⬝ mus (ba e C) a) r) (on (M ⬝ N) r') ∧
    ((∃ X n, N = S ⬝ hl (mus (ba e C) (a - b)) X ⬝ n) ∨ (∃ X n, N = hl (S ⬝ mus (ba e C) (a - b) ⬝ n) X) ∨
      (∃ u n, N = S ⬝ hq (mus (ba e C) (a - b)) u ⬝ n) ∨ (∃ u n, N = hq (S ⬝ mus (ba e C) (a - b) ⬝ n) u)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' h
  obtain ⟨w, f, j, o, N, r', _, i1, h1, h2⟩ := subs0 e C d M b r
  obtain ⟨rfl, rfl, rfl, rfl⟩ := i1 hb
  rw [Nat.add_sub_cancel]
  exact ⟨N, r', h2, shape h1⟩

/-! ## The outcome tells -/

/-- Two runs from one term cannot end at `K` and at `I`. -/
theorem apart {n n' : Nat} {T x x' : Term} {r r' : List Term} (h : Hd n T (on (K ⬝ x) r)) (h' : Hd n' T (on (I ⬝ x') r')) : False := by
  have s := ReturnBase.hdS_eq r (K ⬝ x)
  have s' := ReturnBase.hdS_eq r' (I ⬝ x')
  obtain rfl : n = n' := Nat.le_antisymm (hd_le h h' s') (hd_le h' h s)
  have k := congrArg hdK (hd_same h h')
  rw [ReturnBase.hdK_eq, ReturnBase.hdK_eq] at k
  exact nomatch k
/-- **THE VERDICT**: with the marks `K` for `M` and `I` for `C` the run from the two numbers comes to `K` iff `b ≤ a`, and to `I` iff `a < b`.  `Hd` goes on only while the head is `S`, so this is about the FIRST mark that comes to the head. -/
theorem verdict (e : Term) (a b : Nat) :
    ((∃ n x r, Hd n (nus K b ⬝ mus (ba e I) a) (on (K ⬝ x) r)) ↔ b ≤ a) ∧ ((∃ n x r, Hd n (nus K b ⬝ mus (ba e I) a) (on (I ⬝ x) r)) ↔ a < b) := by
  obtain ⟨h1, h2⟩ := compare e I K a b []
  refine ⟨⟨fun ⟨_, _, _, h⟩ => ?_, fun h => ?_⟩, ⟨fun ⟨_, _, _, h⟩ => ?_, fun h => ?_⟩⟩
  · cases Nat.lt_or_ge a b with
    | inl h' => obtain ⟨_, _, _, h3⟩ := h2 h'; exact (apart h h3).elim
    | inr h' => exact h'
  · obtain ⟨_, _, _, _, N, r', _, h3⟩ := h1 h; exact ⟨_, N, r', h3⟩
  · cases Nat.lt_or_ge a b with
    | inl h' => exact h'
    | inr h' => obtain ⟨_, _, _, _, _, _, _, h3⟩ := h1 h'; exact (apart h3 h).elim
  · obtain ⟨_, u, r', h3⟩ := h2 h; exact ⟨_, _, _, h3⟩
/-! ## Neither program is called before -/

/-- Puts `M` for the mark `K` and `C` for the mark `I`. -/
def sb (M C : Term) : Term → Term
  | K => M | I => C | S => S | app f x => sb M C f ⬝ sb M C x
theorem sb_hdS (M C : Term) : ∀ {t}, hdS t = true → hdS (sb M C t) = true
  | S, _ => rfl
  | app f _, h => sb_hdS M C (t := f) h
  | K, h => by simp [hdS] at h
  | I, h => by simp [hdS] at h
theorem sb_step (M C : Term) {t t' : Term} (h : Step t t') : hdS t = true → Step (sb M C t) (sb M C t') := by
  induction h with
  | S f g x => exact fun _ => .S _ _ _
  | K => intro h; simp [hdS] at h
  | I => intro h; simp [hdS] at h
  | left x _ ih => exact fun h => .left _ (ih h)
theorem sb_hd (M C : Term) {n : Nat} {t t' : Term} (h : Hd n t t') : Hd n (sb M C t) (sb M C t') := by
  induction h with
  | refl => exact .refl _
  | step h1 h2 _ ih => exact .step (step?_complete (sb_step M C (step?_sound h1) h2)) (sb_hdS M C h2) ih
theorem sb_nus (M C : Term) : ∀ b, sb M C (nus K b) = nus M b
  | 0 => rfl
  | b + 1 => by show _ = nu (nus M b); rw [← sb_nus M C b]; rfl
theorem sb_mus (M C : Term) : ∀ a, sb M C (mus (ba S I) a) = mus (ba S C) a
  | 0 => rfl
  | a + 1 => by show _ = mu (mus (ba S C) a); rw [← sb_mus M C a]; rfl

/-- **FIRST**: run the two numbers with the marks `K` and `I` for the two programs.  After `n` steps, the number of `compare`, the right mark is at the head; at every step before, the head is `S`,
and for ALL terms `M` and `C` the run with these programs is at that step the marked run with `M` and `C` put for the marks.  In this sense neither program is called before.  (The other parameter of the base is `S` here.) -/
theorem first (a b : Nat) : ∃ n T, n = (if b ≤ a then st (a - b) b else se a) ∧
    _root_.iter n (nus K b ⬝ mus (ba S I) a) = some T ∧
    (b ≤ a → ∃ x r, T = on (K ⬝ x) r) ∧ (a < b → ∃ x r, T = on (I ⬝ x) r) ∧
    ∀ k, k < n → ∃ v, _root_.iter k (nus K b ⬝ mus (ba S I) a) = some v ∧ hdS v = true ∧
      ∀ M C, _root_.iter k (nus M b ⬝ mus (ba S C) a) = some (sb M C v) := by
  have key : ∀ {n T}, Hd n (nus K b ⬝ mus (ba S I) a) T → _root_.iter n (nus K b ⬝ mus (ba S I) a) = some T ∧
      ∀ k, k < n → ∃ v, _root_.iter k (nus K b ⬝ mus (ba S I) a) = some v ∧ hdS v = true ∧
      ∀ M C, _root_.iter k (nus M b ⬝ mus (ba S C) a) = some (sb M C v) := by
    intro n T h
    refine ⟨h.iter.1, fun k hk => ?_⟩
    obtain ⟨v, h1, h2⟩ := h.iter.2 k hk
    refine ⟨v, h1, h2, fun M C => ?_⟩
    have h3 : Hd k (nus K b ⬝ mus (ba S I) a) v := Hd.of_iter h1 fun i hi => h.iter.2 i (Nat.lt_trans hi hk)
    have h4 := (sb_hd M C h3).iter.1
    have h5 : sb M C (nus K b ⬝ mus (ba S I) a) = nus M b ⬝ mus (ba S C) a := by
      show sb M C (nus K b) ⬝ sb M C (mus (ba S I) a) = _
      rw [sb_nus, sb_mus]
    rwa [h5] at h4
  obtain ⟨h1, h2⟩ := compare S I K a b []
  cases Nat.lt_or_ge a b with
  | inl h =>
    obtain ⟨N, u, r', h3⟩ := h2 h
    exact ⟨_, _, by rw [if_neg (Nat.not_le.2 h)], (key h3).1, fun h' => absurd h (Nat.not_lt.2 h'), fun _ => ⟨_, _, rfl⟩, (key h3).2⟩
  | inr h =>
    obtain ⟨_, _, _, _, N, r', _, h3⟩ := h1 h
    exact ⟨_, _, by rw [if_pos h], (key h3).1, fun _ => ⟨_, _, rfl⟩, fun h' => absurd h (Nat.not_le.2 h'), (key h3).2⟩
/-- **The two cases do not exclude each other for programs that run**: with no letters at all and the program `nu M`, the program is called at once, and the same run then calls `C`. -/
theorem both (e C M : Term) : ∃ r u r', Hd 0 (nus (nu M) 0 ⬝ mus (ba e C) 0) (on (nu M ⬝ mus (ba e C) 0) r) ∧ Hd (se 0) (nus (nu M) 0 ⬝ mus (ba e C) 0) (on (C ⬝ nn u) r') := by
  obtain ⟨_, h2⟩ := compare e C M 0 1 []
  obtain ⟨_, u, _, h⟩ := h2 Nat.one_pos
  exact ⟨[], u, _, .refl _, h⟩
theorem st_values : [st 0 0, st 5 0, st 0 1, st 2 1, st 0 2, st 3 3] = [0, 0, 176, 280, 414, 1172] := rfl
theorem se_values : [se 0, se 1, se 2, se 3] = [55, 241, 479, 769] := rfl
end Subtract
