import Ski.ReusedLoop
open Term HnfS

/-!
# Subtract and compare: one number runs on the other (UNIV-P4-FEEDBACK §172)

Notes: `notes/UNIV-P4-FEEDBACK.md` §172; `notes/checks/univ/fb223_brun.py` (I0, I1).  The letter `nu` is the Poet's.

Two numbers need not be two stores in one term.  Here the number `b` is a program and the number `a` is its argument: `nus M b` is `b` letters `nu` in front of a term `M`, and it is applied to the stack `mus (ba e C) a` of `a` letters `mu` on a base with the program `C`.

* **The letter** `nu q = l0 (rho q)`.  For every term `q` it takes one letter `mu` off any store of the class `FirstReader.Ms` and calls `q` on a store of the class with one letter less (`nu_pop`), in 6 steps more than `FirstReader.pop`.
  In `LQ Q` the program `Q` stands to the left of a closed `S`; `nu q` is a chain of closed prefixes on `q`, of 36 leaves (`nu_size`).
* **Programs write it** (`put`, `put_rule`).  `put M`, closed for closed `M`, comes from any term `q` to `M` on the literal `nu q`, in 10 steps.  The number of letters in front of an atom is determined by the term (`nus_inj`; `nus_unique` for every `M` that is not itself a letter on something).
* **SUBTRACT AND COMPARE** (`compare`), for all `a`, `b` and all terms `M`, `C`, `e`, in one run from `nus M b ⬝ mus (ba e C) a`:
  if `b ≤ a`, then `M` is called on a store of the class with exactly `a - b` letters; if `a < b`, then `C` is called on a term `S S u`, and its next argument is a reader that holds the remaining `b - a - 1` letters.  The steps are exact (`st`, `se`).
  The count of the store is determined by the term (`ReusedLoop.ms_unique`), and the store can be used by whatever works on the class, for instance by further letters `nu` (`subs` starts from any store of the class).
* **The outcome tells** (`verdict`).  With the atoms `K` and `I`, which have no rule in head reduction as it is used here, for `M` and `C`: the run comes to `K` iff `b ≤ a`, and to `I` iff `a < b`.  It stops there, so it never comes to both.

**What this is not.**
* `M` and `C` are called at the end and not before; with terms `M` and `C` that run, `compare` says only that the run comes to them.  That the two cases exclude each other is shown for the two atoms.
* The number `b` drives the run.  No program is fetched again: each letter `nu` is used once, and there is no loop and no state.
* In the case `a < b` the letters that are left stand in the reader, literally, but nothing here uses them as a number again.
* That `mus` and `nus` are two kinds of number stays: the result `a - b` is of the first kind.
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
theorem subs0 (e C : Term) (d : Nat) (M : Term) (b : Nat) (r : List Term) : ∃ w f j o N r', (b = 0 → j = 0 ∧ o = 0) ∧ (0 < b → j = 1 ∧ o = 1) ∧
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
    refine ⟨_, _, 1, 1, N', r', (fun h => nomatch h), fun _ => ⟨rfl, rfl⟩, h3, (h2.trans h4).cast ?_⟩
    have a1 : (b + 1) * (b + 1) = b * b + 2 * b + 1 := by rw [Nat.add_mul, Nat.mul_add]; omega
    have a2 : d * (b + 1) = d * b + d := Nat.mul_succ d b
    rw [st, a1, a2]; omega
theorem nus_add (M : Term) (c : Nat) : ∀ a, nus (nus M c) a = nus M (c + a)
  | 0 => rfl
  | a + 1 => congrArg nu (nus_add M c a)

/-- **SUBTRACT AND COMPARE**, for all numbers `a`, `b` and all terms `M`, `C`, `e`, in one run.
If `b ≤ a`, then `M` is called on a store with exactly `a - b` letters.  If `a < b`, then `C` is called, and its second argument is a reader that holds the other `b - a - 1` letters in front of `M`. -/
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
    | succ a => obtain ⟨rfl, rfl⟩ := i1 (Nat.succ_pos a); omega

/-! ## The outcome tells -/

/-- Two runs from one term cannot end at `K` and at `I`. -/
theorem apart {n n' : Nat} {T x x' : Term} {r r' : List Term} (h : Hd n T (on (K ⬝ x) r)) (h' : Hd n' T (on (I ⬝ x') r')) : False := by
  have s := ReturnBase.hdS_eq r (K ⬝ x)
  have s' := ReturnBase.hdS_eq r' (I ⬝ x')
  obtain rfl : n = n' := Nat.le_antisymm (hd_le h h' s') (hd_le h' h s)
  have k := congrArg hdK (hd_same h h')
  rw [ReturnBase.hdK_eq, ReturnBase.hdK_eq] at k
  exact nomatch k
/-- **THE VERDICT**: with the atoms `K` for `M` and `I` for `C` the run from the two numbers comes to `K` iff `b ≤ a`, and to `I` iff `a < b`. -/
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
theorem st_values : [st 0 0, st 5 0, st 0 1, st 2 1, st 0 2, st 3 3] = [0, 0, 176, 280, 414, 1172] := rfl
theorem se_values : [se 0, se 1, se 2, se 3] = [55, 241, 479, 769] := rfl
end Subtract
