import Ski.SelfStop
open Term HnfS

/-!
# Letters with a chosen code: a word that carries programs, as a list for the growing number (UNIV-P4-FEEDBACK §134)

Notes: `notes/UNIV-P4-FEEDBACK.md` §134; `notes/checks/univ/fb164_coded.py`, `fb165_written.py`.  The written word as the next base: `Handover`.

**Setting.**  As in `SelfStop`: plain head reduction, `Hd n t t'` is a run of `n` head steps, `on t r` is `t` applied to the list `r`.  `J e = S (S S e)`, `wl N` is the letter that writes, `Cp` the program with `38` leaves.
A **word** `wd t cs` has one letter `S (J c ·)` for each code `c` in the list `cs`, outermost first, on the bottom `t`.  This is the form in which numbers write (`OwnRacer`, `Rac`), here with the codes explicit.

* **The code** (`call`, `skip`).  `th c N = J N (S c (J N))`.  On `S S a`, the form of the numbers that a code gets in `SelfStop` (`nx`), it comes to `c (S S a) ⋯` in `6` steps; on a written visitor `S (J ν M)` it comes to `N` in `7`.
* **The letter** (`write_c`, `write_cs`).  `wc c N = wl (th c N)` writes one letter with the code `th c N`, in `20` steps.  `cw b cs` is a number with a list of codes on the base `b`.  On `S (J ν M)` it comes to `b` with the literal word `wd (S (J ν M)) (codes b cs)`,
  in `20` steps for each letter.  Each code in `codes b cs` is `th c N` for a `c` in `cs` and some `N` (`codes_th`).
* **A program puts this letter on any term** (`put_rule`): `put c M n` goes to `M (wc c n) ⋯` in `13` steps, literally.  `Cc c` is `Cp` with `wc c` for `wl`, with `49` leaves besides `c` (`size_Cc`).  `Nm b m s O` is a number with a free count `s` of steps.
  `round_c`: on a number `m` whose base has a list of codes, `Cc c` calls the code of letter `m + 3`, in `100 + s + 8 m` steps, and the next number has `m + 1` letters and the count `s + 33`.  With the count `s = 33 m`, which is that of a number made from the base by `m` such rounds, this is `100 + 41 m` (`round_41`); only the single round is stated, not the loop.
  `next_writes`: the letter that this next number writes first has the code `th c O`.
* **A word as a base** (`bw A = S tau A`, a closed prefix on `A`).  `word_le`, `word_gt`: run on a written word with `b ≥ 1` letters on `t`, a word `A` with `a ≥ 1` letters on `s` comes to `t` at step `8 b + 5` if `b ≤ a`, and to `s` at step `8 a + 9` if `a < b`.
  The codes do not matter, and `s`, `t` are arbitrary.
* **The list in a word** (`roundW`).  With the base `bw A` the round of `Cp` with the number `m` calls the code of letter `m + 2` of `A` on the number `m + 1`, in `82 + 34 m` steps.  All codes and the bottom of `A` are arbitrary.  `called`: if that code is `th c N`, then `c` is on the number
  at step `88 + 34 m`.  `Cc_called` is the same for the program `Cc c`.
* **A word of coded letters drives the loop** (`drives`, `drives_out`).  If `A` has the codes `th Cp N`, with any `N` in each letter, then `Cp` is on a number `i` at step `17 i² + 71 i`, for every `i` with `i + 2 ≤` the number of letters.  The first and the last letter are never called; `Handover.drives_mid` asks nothing of them.  If the bottom is `S u`, then `u` comes to the head
  in the next round.
* **Such a word is what a number writes** (`written_drives`): for `cs` all `Cp`, the word that `cw b cs` hands to its base is of this kind, with the visitor at its bottom, so `Cp` on the base `bw` of it makes the same calls.  The bound `i + 2 ≤ n` is not sharp: the visitor `S (J ν M)` is a letter of the word too, so there is one call more (`Handover.one_run`).  For the same reason the exit of `drives_out` is not the end of the loop on a written word: there `J ν M` stands in the place of `u`.

**What this is not.**  In this file no run hands the word over: that a number writes the word, and that the word can be a base, are separate runs, joined only by the statement that the term is the same.  A base that hands it over takes two steps (`Handover.hand`), and then it is one run (`Handover.one_run`).
No program writes itself: `c` is a part of `Cc c`, so `Cc c` does not put letters with the code `Cc c` in this way, and the word with the codes `th Cp N` is written by a number that is given.  The number `m` calls letter `m + 2` (`roundW`), so different rounds call different letters; which written copies serve is in `Handover.serves`.
There is no tape machine here, no rule that depends on a symbol, and no Collatz map.  Steps say that a term stands at the head then, not that it does so for the first time.  Nothing is said about universality.
-/

namespace CodedLetter
open S10 ParityStack SteeredLoop RaceRound OpenLetter OwnRacer SelfStop

/-! ## The code and the letter -/

/-- A code that acts as `c` on numbers `S S a`, and as `N` on written visitors. -/
def th (c N : Term) : Term := J N ⬝ (S ⬝ c ⬝ J N)
/-- The letter that writes a letter with this code. -/
def wc (c N : Term) : Term := wl (th c N)

/-- **On a number the chosen code is called.** -/
theorem call (c N a : Term) (r : List Term) : ∃ r', Hd 6 (on (th c N ⬝ (S ⬝ S ⬝ a)) r) (on (c ⬝ (S ⬝ S ⬝ a) ⬝ (J N ⬝ (S ⬝ S ⬝ a))) r') := by
  have h : ∃ x y, Hd 6 (th c N ⬝ (S ⬝ S ⬝ a)) (c ⬝ (S ⬝ S ⬝ a) ⬝ (J N ⬝ (S ⬝ S ⬝ a)) ⬝ x ⬝ y) := ⟨_, _, .of_runH rfl⟩
  obtain ⟨x, y, h⟩ := h
  exact ⟨x :: y :: r, h.apps r⟩
/-- **On a written visitor the rest is called**, with an entry below. -/
theorem skip (c N ν M : Term) (r : List Term) : ∃ s r', Hd 7 (on (th c N ⬝ (S ⬝ (J ν ⬝ M))) r) (on (N ⬝ (S ⬝ (J ν ⬝ M))) (s :: r')) := by
  have h : ∃ a b c' d, Hd 7 (th c N ⬝ (S ⬝ (J ν ⬝ M))) (N ⬝ (S ⬝ (J ν ⬝ M)) ⬝ a ⬝ b ⬝ c' ⬝ d) := ⟨_, _, _, _, .of_runH rfl⟩
  obtain ⟨a, b, c', d, h⟩ := h
  exact ⟨a, b :: c' :: d :: r, h.apps r⟩

/-- **The letter writes a letter with the chosen code.** -/
theorem write_c (c N ν M : Term) (r : List Term) : ∃ s r', Hd 20 (on (wc c N ⬝ (S ⬝ (J ν ⬝ M))) r) (on (N ⬝ (S ⬝ (J (th c N) ⬝ (S ⬝ (J ν ⬝ M))))) (s :: r')) :=
  let ⟨r₁, h1⟩ := write1 (th c N) (S ⬝ (J ν ⬝ M)) r
  let ⟨s, r', h2⟩ := skip c N (th c N) (S ⬝ (J ν ⬝ M)) r₁
  ⟨s, r', h1.trans h2⟩

/-! ## Words -/

/-- A word: one letter `S (J c ·)` for each code, outermost first, on the bottom `t`. -/
def wd (t : Term) : List Term → Term
  | [] => t
  | c :: cs => S ⬝ (J c ⬝ wd t cs)
/-- A word without its outermost `S`. -/
def un (t : Term) : List Term → Term
  | [] => t
  | c :: cs => J c ⬝ wd t cs

theorem wd_append (t : Term) (ds : List Term) : ∀ cs, wd t (cs ++ ds) = wd (wd t ds) cs
  | [] => rfl
  | c :: cs => congrArg (fun x => S ⬝ (J c ⬝ x)) (wd_append t ds cs)
theorem rac_wd (t : Term) : ∀ cs, Rac t cs.length (wd t cs)
  | [] => .zero
  | c :: cs => .succ c (rac_wd t cs)
/-- The racers of `SelfStop` are words on `S u`, without the outermost `S`. -/
theorem wd_lsL (u : Term) : ∀ cs, wd (S ⬝ u) cs = S ⬝ lsL u cs
  | [] => rfl
  | c :: cs => by show S ⬝ (J c ⬝ wd (S ⬝ u) cs) = S ⬝ (J c ⬝ (S ⬝ lsL u cs)); rw [wd_lsL u cs]

/-- A number with a list of codes, the outermost letter first, on the base `b`. -/
def cw (b : Term) : List Term → Term
  | [] => b
  | c :: cs => wc c (cw b cs)
/-- The codes of the word it writes, the outermost letter of the word first: the letter that is read last comes first. -/
def codes (b : Term) : List Term → List Term
  | [] => []
  | c :: cs => codes b cs ++ [th c (cw b cs)]

theorem codes_length (b : Term) : ∀ cs, (codes b cs).length = cs.length
  | [] => rfl
  | c :: cs => by show (codes b cs ++ [_]).length = cs.length + 1; rw [List.length_append, codes_length b cs]; rfl
/-- Every code in the word is `th c N` for a chosen `c`. -/
theorem codes_th (b : Term) : ∀ (cs : List Term) {d : Term}, d ∈ codes b cs → ∃ c N, c ∈ cs ∧ d = th c N
  | [], _, h => nomatch h
  | c :: cs, d, h => by
    rcases List.mem_append.mp h with h | h
    · obtain ⟨c', N, hc, e⟩ := codes_th b cs h
      exact ⟨c', N, List.mem_cons_of_mem _ hc, e⟩
    · exact ⟨c, cw b cs, List.mem_cons_self, List.mem_singleton.mp h⟩

/-- **A number with a list of codes writes the word with these codes**, literally, on the visitor. -/
theorem write_cs (b : Term) : ∀ (cs : List Term) (ν M : Term) (r : List Term), ∃ r', Hd (20 * cs.length) (on (cw b cs ⬝ (S ⬝ (J ν ⬝ M))) r) (on (b ⬝ wd (S ⬝ (J ν ⬝ M)) (codes b cs)) r')
  | [], _, _, r => ⟨r, .refl _⟩
  | c :: cs, ν, M, r => by
    obtain ⟨s, r₁, h1⟩ := write_c c (cw b cs) ν M r
    obtain ⟨r', h2⟩ := write_cs b cs (th c (cw b cs)) (S ⬝ (J ν ⬝ M)) (s :: r₁)
    have e : wd (S ⬝ (J ν ⬝ M)) (codes b (c :: cs)) = wd (S ⬝ (J (th c (cw b cs)) ⬝ (S ⬝ (J ν ⬝ M)))) (codes b cs) := wd_append _ [_] _
    rw [e]
    exact ⟨r', (h1.trans h2).cast (by simp only [List.length_cons]; omega)⟩

/-! ## A program that puts the letter on an unknown term -/

/-- Puts `wc c` on its argument and goes on with `M`. -/
def put (c M : Term) : Term := U (S ⬝ S) (U S (U (S ⬝ c) (S ⬝ U (S ⬝ S) (U S (U (S ⬝ (S ⬝ g)) M)))))
theorem put_rule (c M n : Term) (r : List Term) : ∃ r', Hd 13 (on (put c M ⬝ n) r) (on (M ⬝ wc c n) r') := by
  have h : ∃ x1 x2 x3 x4 x5 x6, Hd 13 (put c M ⬝ n) (M ⬝ wc c n ⬝ x1 ⬝ x2 ⬝ x3 ⬝ x4 ⬝ x5 ⬝ x6) := ⟨_, _, _, _, _, _, .of_runH rfl⟩
  obtain ⟨x1, x2, x3, x4, x5, x6, h⟩ := h
  exact ⟨x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: r, h.apps r⟩

/-- The program `Cp` with the letter `wc c` in the place of `wl`. -/
def Cc (c : Term) : Term := put c (U (S ⬝ S) (U S (U (S ⬝ (S ⬝ TT)) Dp)))
theorem size_Cc (c : Term) : TransferLoop.sz (Cc c) = 49 + TransferLoop.sz c := by
  simp only [Cc, put, U, TT, Dp, g, TransferLoop.sz]; omega
theorem pure_Cc {c : Term} (h : PureS c) : PureS (Cc c) := by
  repeat first | exact h | constructor
theorem start_c (c O : Term) (r : List Term) : ∃ r', Hd 34 (on (Cc c ⬝ O) r) (on (wc c O ⬝ (S ⬝ (J (wc c O) ⬝ bot (wc c O)))) r') :=
  let ⟨r₁, h1⟩ := put_rule c (U (S ⬝ S) (U S (U (S ⬝ (S ⬝ TT)) Dp))) O r
  let ⟨r', h2⟩ := start_y (wc c O) r₁
  ⟨r', h1.trans h2⟩

/-! ## Numbers with a free count of steps -/

/-- `O` is a number `m` on the base `b`: on a written visitor it writes `m` letters and calls `b`, in `s` steps. -/
def Nm (b : Term) (m s : Nat) (O : Term) : Prop := ∀ (ν M w : Term) (r : List Term), ∃ A r', Rac M (m + 1) A ∧ Hd s (on (O ⬝ (S ⬝ (J ν ⬝ M))) (w :: r)) (on (b ⬝ A) r')
theorem Nm.zero (b : Term) : Nm b 0 0 b := fun ν _ s r => ⟨_, s :: r, .succ ν .zero, .refl _⟩
theorem Nm.of_num {b O : Term} {m : Nat} (h : Num b m O) : Nm b m (26 * m) O := h

/-- The number that a round of `Cc c` hands over. -/
def nc (c O P : Term) : Term := S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ wc c O) ⬝ P)
/-- **It writes first a letter with the code `th c O`**, and goes on with `O`. -/
theorem next_writes (c O P ν M w : Term) (r : List Term) : ∃ s r', Hd 33 (on (nc c O P ⬝ (S ⬝ (J ν ⬝ M))) (w :: r)) (on (O ⬝ (S ⬝ (J (th c O) ⬝ (S ⬝ (J ν ⬝ M))))) (s :: r')) :=
  let ⟨r₁, h1⟩ := acts (wc c O) P ν M w r
  let ⟨s, r', h2⟩ := write_c c O ν M r₁
  ⟨s, r', h1.trans h2⟩
theorem Nm.next {b O : Term} {m s : Nat} (h : Nm b m s O) (c P : Term) : Nm b (m + 1) (s + 33) (nc c O P) := fun ν M w r =>
  let ⟨s₁, r₁, h1⟩ := next_writes c O P ν M w r
  let ⟨A, r', hA, h2⟩ := h (th c O) (S ⬝ (J ν ⬝ M)) s₁ r₁
  ⟨A, r', Rac.up hA, (h1.trans h2).cast (by omega)⟩

/-- **The round of `Cc c`** on a base with a list of codes: the code `d` of letter `m + 3` gets the next number. -/
theorem round_c (c u x y d e : Term) (p cs : List Term) {O : Term} {s : Nat} (h : Nm (bsL u (x :: y :: p ++ d :: e :: cs)) p.length s O) (r : List Term) :
    ∃ P r', Nm (bsL u (x :: y :: p ++ d :: e :: cs)) (p.length + 1) (s + 33) (nc c O P) ∧ Hd (100 + s + 8 * p.length) (on (Cc c ⬝ O) r) (on (d ⬝ nc c O P) r') := by
  obtain ⟨r₁, h1⟩ := start_c c O r
  obtain ⟨s₂, r₂, h2⟩ := write_c c O (wc c O) (bot (wc c O)) r₁
  obtain ⟨A, r₃, hA, h3⟩ := h (th c O) (S ⬝ (J (wc c O) ⬝ bot (wc c O))) s₂ r₂
  obtain ⟨G, r₄, h4⟩ := baseL u (bot (wc c O)) x y p (d :: e :: cs) (Rac.up hA) r₃
  obtain ⟨r', h5⟩ := retL d e (lsL u cs) (wc c O) G r₄
  exact ⟨_, r', h.next c _, ((((h1.trans h2).trans h3).trans h4).trans h5).cast (by omega)⟩
/-- With the count `33 m` of a number made by such rounds from the base. -/
theorem round_41 (c u x y d e : Term) (p cs : List Term) {O : Term} (h : Nm (bsL u (x :: y :: p ++ d :: e :: cs)) p.length (33 * p.length) O) (r : List Term) :
    ∃ P r', Nm (bsL u (x :: y :: p ++ d :: e :: cs)) (p.length + 1) (33 * (p.length + 1)) (nc c O P) ∧ Hd (100 + 41 * p.length) (on (Cc c ⬝ O) r) (on (d ⬝ nc c O P) r') :=
  let ⟨P, r', h1, h2⟩ := round_c c u x y d e p cs h r
  ⟨P, r', h1, h2.cast (by omega)⟩

/-! ## A word as a base -/

/-- The base made from a word: a closed prefix. -/
def bw (A : Term) : Term := S ⬝ tau ⬝ A

theorem split_at : ∀ (l : List Term) (k : Nat), k < l.length → ∃ p d q, l = p ++ d :: q ∧ p.length = k
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | c :: l, 0, _ => ⟨[], c, l, rfl, rfl⟩
  | c :: l, k + 1, h =>
    let ⟨p, d, q, e, hp⟩ := split_at l k (Nat.lt_of_succ_lt_succ h)
    ⟨c :: p, d, q, congrArg (c :: ·) e, congrArg (· + 1) hp⟩
theorem Rac.split {t : Term} {j : Nat} : ∀ (n : Nat) {B : Term}, Rac t (j + n) B → ∃ T, Rac t j T ∧ Rac T n B
  | 0, B, h => ⟨B, h, .zero⟩
  | n + 1, _, .succ ν h => let ⟨T, h1, h2⟩ := Rac.split n h; ⟨T, h1, .succ ν h2⟩
theorem wd_tail (t x d : Term) (q : List Term) : ∀ p, wd t (x :: (p ++ d :: q)) = S ⬝ (J x ⬝ (S ⬝ un t (p ++ d :: q)))
  | [] => rfl
  | _ :: _ => rfl

/-- Two letters of the visitor against the first of the word. -/
theorem two (μ N ν₁ ν₂ M : Term) (r : List Term) : ∃ G r', Hd 18 (on (bw (S ⬝ (J μ ⬝ (S ⬝ N))) ⬝ (S ⬝ (J ν₁ ⬝ (S ⬝ (J ν₂ ⬝ M))))) r) (on (N ⬝ (M ⬝ (S ⬝ N ⬝ G))) r') := by
  have h : ∃ G x1 x2 x3 x4 x5 x6 x7 x8, Hd 18 (bw (S ⬝ (J μ ⬝ (S ⬝ N))) ⬝ (S ⬝ (J ν₁ ⬝ (S ⬝ (J ν₂ ⬝ M))))) (N ⬝ (M ⬝ (S ⬝ N ⬝ G)) ⬝ x1 ⬝ x2 ⬝ x3 ⬝ x4 ⬝ x5 ⬝ x6 ⬝ x7 ⬝ x8) :=
    ⟨_, _, _, _, _, _, _, _, _, .of_runH rfl⟩
  obtain ⟨G, x1, x2, x3, x4, x5, x6, x7, x8, h⟩ := h
  exact ⟨G, x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: r, h.apps r⟩

/-- The race goes on, one letter against one, until `d` is the next letter of the word. -/
theorem laterW (t T d : Term) (q : List Term) : ∀ (p : List Term) {M : Term}, Rac T p.length M → ∀ (G : Term) (r : List Term), ∃ G' r',
    Hd (8 * p.length) (on (un t (p ++ d :: q) ⬝ (M ⬝ (S ⬝ un t (p ++ d :: q) ⬝ G))) r) (on (un t (d :: q) ⬝ (T ⬝ (S ⬝ un t (d :: q) ⬝ G'))) r')
  | [], _, .zero, Y, r => ⟨Y, r, .refl _⟩
  | [c], _, .succ ν .zero, _, r => later' c (un t (d :: q)) ν T _ r
  | c :: c' :: p, _, .succ ν hM, _, r =>
    let ⟨_, r₁, h1⟩ := later' c (un t (c' :: p ++ d :: q)) ν _ _ r
    let ⟨G₂, r', h2⟩ := laterW t T d q (c' :: p) hM _ r₁
    ⟨G₂, r', (h1.trans h2).cast (by simp only [List.length_cons]; omega)⟩

/-- The base made from a word, on a written word with one letter more than are passed before `d`. -/
theorem baseW (t T x d : Term) (q p : List Term) {B : Term} (hB : Rac T (p.length + 2) B) (r : List Term) : ∃ G r',
    Hd (8 * p.length + 18) (on (bw (wd t (x :: (p ++ d :: q))) ⬝ B) r) (on (un t (d :: q) ⬝ (T ⬝ (S ⬝ un t (d :: q) ⬝ G))) r') := by
  rw [wd_tail]
  cases hB with
  | succ ν₁ hB =>
    cases hB with
    | succ ν₂ hM =>
      obtain ⟨G, r₁, h1⟩ := two x (un t (p ++ d :: q)) ν₁ ν₂ _ r
      obtain ⟨G', r', h2⟩ := laterW t T d q p hM G r₁
      exact ⟨G', r', (h1.trans h2).cast (by omega)⟩

/-- **Word against word, `1 ≤ b ≤ a`**: the bottom `t` of the visitor comes to the head. -/
theorem word_le (s t : Term) (cs : List Term) {b : Nat} (h1 : 1 ≤ b) (h : b ≤ cs.length) {B : Term} (hB : Rac t b B) (r : List Term) : ∃ r',
    Hd (8 * b + 5) (on (bw (wd s cs) ⬝ B) r) (on t r') := by
  cases cs with
  | nil => exact absurd (Nat.le_trans h1 h) (Nat.not_succ_le_zero 0)
  | cons x cs =>
    match b, h1, h, hB with
    | 1, _, _, .succ ν .zero =>
      have e : ∃ x1 x2 x3 x4 x5 x6 x7, Hd 13 (bw (S ⬝ (J x ⬝ wd s cs)) ⬝ (S ⬝ (J ν ⬝ t))) (t ⬝ x1 ⬝ x2 ⬝ x3 ⬝ x4 ⬝ x5 ⬝ x6 ⬝ x7) := ⟨_, _, _, _, _, _, _, .of_runH rfl⟩
      obtain ⟨x1, x2, x3, x4, x5, x6, x7, e⟩ := e
      exact ⟨x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: r, e.apps r⟩
    | n + 2, _, h, hB =>
      obtain ⟨p, d, q, rfl, rfl⟩ := split_at cs n (by simp only [List.length_cons] at h; omega)
      obtain ⟨G, r₁, e1⟩ := baseW s t x d q p hB r
      have e2 : Hd 3 (un s (d :: q) ⬝ (t ⬝ (S ⬝ un s (d :: q) ⬝ G))) (t ⬝ (S ⬝ un s (d :: q) ⬝ G) ⬝ (wd s q ⬝ (t ⬝ (S ⬝ un s (d :: q) ⬝ G))) ⬝
        (d ⬝ (t ⬝ (S ⬝ un s (d :: q) ⬝ G)) ⬝ (wd s q ⬝ (t ⬝ (S ⬝ un s (d :: q) ⬝ G))))) := .of_runH rfl
      exact ⟨_ :: _ :: _ :: r₁, (e1.trans (e2.apps r₁)).cast (by omega)⟩

/-- **Word against word, `1 ≤ a < b`**: the bottom `s` of the word in the base comes to the head. -/
theorem word_gt (s t : Term) (cs : List Term) {b : Nat} (h1 : 1 ≤ cs.length) (h : cs.length < b) {B : Term} (hB : Rac t b B) (r : List Term) : ∃ r',
    Hd (8 * cs.length + 9) (on (bw (wd s cs) ⬝ B) r) (on s r') := by
  match cs, h1, h with
  | [x], _, h =>
    obtain ⟨j, rfl⟩ : ∃ j, b = j + 2 := ⟨b - 2, by simp only [List.length_cons, List.length_nil] at h; omega⟩
    cases hB with
    | succ ν₁ hB =>
      cases hB with
      | succ ν₂ hM =>
        rename_i M
        have e : ∃ x1 x2 x3 x4 x5 x6 x7 x8 x9, Hd 17 (bw (S ⬝ (J x ⬝ s)) ⬝ (S ⬝ (J ν₁ ⬝ (S ⬝ (J ν₂ ⬝ M))))) (s ⬝ x1 ⬝ x2 ⬝ x3 ⬝ x4 ⬝ x5 ⬝ x6 ⬝ x7 ⬝ x8 ⬝ x9) :=
          ⟨_, _, _, _, _, _, _, _, _, .of_runH rfl⟩
        obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, e⟩ := e
        exact ⟨x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: r, e.apps r⟩
  | x :: y :: cs, _, h =>
    obtain ⟨p, d, q, e0, hp⟩ := split_at (y :: cs) cs.length (by simp only [List.length_cons]; omega)
    have hq : q = [] := by
      have := congrArg List.length e0
      simp only [List.length_cons, List.length_append] at this
      exact List.length_eq_zero_iff.mp (by omega)
    subst hq
    obtain ⟨j, rfl⟩ : ∃ j, b = (j + 1) + (p.length + 2) := ⟨b - (p.length + 3), by simp only [List.length_cons] at h; omega⟩
    obtain ⟨T, hT, hB'⟩ := Rac.split (p.length + 2) hB
    rw [e0]
    obtain ⟨G, r₁, e1⟩ := baseW s T x d [] p hB' r
    cases hT with
    | succ ν hM =>
      rename_i M
      have e2 : ∃ x1 x2 x3 x4 x5, Hd 7 (J d ⬝ s ⬝ (S ⬝ (J ν ⬝ M) ⬝ (S ⬝ (J d ⬝ s) ⬝ G))) (s ⬝ x1 ⬝ x2 ⬝ x3 ⬝ x4 ⬝ x5) := ⟨_, _, _, _, _, .of_runH rfl⟩
      obtain ⟨x1, x2, x3, x4, x5, e2⟩ := e2
      exact ⟨x1 :: x2 :: x3 :: x4 :: x5 :: r₁, (e1.trans (e2.apps r₁)).cast (by simp only [List.length_cons, List.length_append, List.length_nil]; omega)⟩

/-! ## The list in a word -/

/-- The way back with any bottom under the last letter: the outer code is called. -/
theorem retW (d e W y G : Term) (r : List Term) : ∃ r', Hd 24 (on (J d ⬝ (S ⬝ (J e ⬝ W)) ⬝ (bot y ⬝ (S ⬝ (J d ⬝ (S ⬝ (J e ⬝ W))) ⬝ G))) r)
    (on (d ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ y) ⬝ (S ⬝ (J d ⬝ (S ⬝ (J e ⬝ W))) ⬝ G)))) r') := by
  have h : ∃ x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12, Hd 24 (J d ⬝ (S ⬝ (J e ⬝ W)) ⬝ (bot y ⬝ (S ⬝ (J d ⬝ (S ⬝ (J e ⬝ W))) ⬝ G)))
    (d ⬝ (S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ y) ⬝ (S ⬝ (J d ⬝ (S ⬝ (J e ⬝ W))) ⬝ G))) ⬝ x1 ⬝ x2 ⬝ x3 ⬝ x4 ⬝ x5 ⬝ x6 ⬝ x7 ⬝ x8 ⬝ x9 ⬝ x10 ⬝ x11 ⬝ x12) := ⟨_, _, _, _, _, _, _, _, _, _, _, _, .of_runH rfl⟩
  obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, h⟩ := h
  exact ⟨x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: x11 :: x12 :: r, h.apps r⟩

/-- **The round of `Cp` with a word in the base**: the number `m = p.length` selects the code `d` of letter `m + 2`.  All codes and the bottom `t` are arbitrary. -/
theorem roundW (t x d e : Term) (p q : List Term) {O : Term} (h : Num (bw (wd t (x :: (p ++ d :: e :: q)))) p.length O) (r : List Term) : ∃ P r',
    Num (bw (wd t (x :: (p ++ d :: e :: q)))) (p.length + 1) (nx O P) ∧ Hd (82 + 34 * p.length) (on (Cp ⬝ O) r) (on (d ⬝ nx O P) r') := by
  obtain ⟨r₁, h1⟩ := start O r
  obtain ⟨s₂, r₂, h2⟩ := write1' O (S ⬝ (J (wl O) ⬝ bot (wl O))) r₁
  obtain ⟨A, r₃, hA, h3⟩ := h O (S ⬝ (J (wl O) ⬝ bot (wl O))) s₂ r₂
  obtain ⟨G, r₄, h4⟩ := baseW t (bot (wl O)) x d (e :: q) p (Rac.up hA) r₃
  obtain ⟨r', h5⟩ := retW d e (wd t q) (wl O) G r₄
  exact ⟨_, r', h.next _, ((((h1.trans h2).trans h3).trans h4).trans h5).cast (by omega)⟩
/-- **A coded letter**: the chosen program `c` is on the next number. -/
theorem called (t x c N e : Term) (p q : List Term) {O : Term} (h : Num (bw (wd t (x :: (p ++ th c N :: e :: q)))) p.length O) (r : List Term) : ∃ P r',
    Num (bw (wd t (x :: (p ++ th c N :: e :: q)))) (p.length + 1) (nx O P) ∧ Hd (88 + 34 * p.length) (on (Cp ⬝ O) r) (on (c ⬝ nx O P) r') :=
  let ⟨P, r₁, h1, h2⟩ := roundW t x (th c N) e p q h r
  let ⟨r', h3⟩ := call c N _ r₁
  ⟨P, _ :: r', h1, (h2.trans h3).cast (by omega)⟩
/-- The same for the program `Cc c'`, which puts a coded letter on the number: the program `c` in the base gets the next number. -/
theorem Cc_called (c' t x c N e : Term) (p q : List Term) {O : Term} {s : Nat} (h : Nm (bw (wd t (x :: (p ++ th c N :: e :: q)))) p.length s O) (r : List Term) : ∃ P r',
    Nm (bw (wd t (x :: (p ++ th c N :: e :: q)))) (p.length + 1) (s + 33) (nc c' O P) ∧ Hd (102 + s + 8 * p.length) (on (Cc c' ⬝ O) r) (on (c ⬝ nc c' O P) r') := by
  obtain ⟨r₁, h1⟩ := start_c c' O r
  obtain ⟨s₂, r₂, h2⟩ := write_c c' O (wc c' O) (bot (wc c' O)) r₁
  obtain ⟨A, r₃, hA, h3⟩ := h (th c' O) (S ⬝ (J (wc c' O) ⬝ bot (wc c' O))) s₂ r₂
  obtain ⟨G, r₄, h4⟩ := baseW t (bot (wc c' O)) x (th c N) (e :: q) p (Rac.up hA) r₃
  obtain ⟨r₅, h5⟩ := retW (th c N) e (wd t q) (wc c' O) G r₄
  obtain ⟨r', h6⟩ := call c N _ r₅
  exact ⟨_, _ :: r', h.next c' _, (((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).cast (by omega)⟩

/-! ## A word of coded letters drives the loop -/

/-- **The calls**: if every code is `th Cp N` for some `N`, the program is on a number `i` at step `17 i² + 71 i`. -/
theorem drives (t : Term) (cs : List Term) (hc : ∀ d ∈ cs, ∃ N, d = th Cp N) (r : List Term) : ∀ i, i + 2 ≤ cs.length → ∃ O r',
    Num (bw (wd t cs)) i O ∧ Hd (17 * (i * i) + 71 * i) (on (Cp ⬝ bw (wd t cs)) r) (on (Cp ⬝ O) r')
  | 0, _ => ⟨_, r, .zero _, .refl _⟩
  | i + 1, hi => by
    obtain ⟨O, r₁, hO, h1⟩ := drives t cs hc r i (by omega)
    match cs, hc, hi, hO, h1 with
    | x :: cs, hc, hi, hO, h1 =>
      obtain ⟨p, d, q, e0, hp⟩ := split_at cs i (by simp only [List.length_cons] at hi; omega)
      cases q with
      | nil =>
        exfalso
        have := congrArg List.length e0
        simp only [List.length_cons, List.length_append, List.length_nil] at this hi
        omega
      | cons e q =>
        obtain ⟨N, rfl⟩ := hc d (e0 ▸ List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))
        subst hp
        rw [e0] at hO h1 ⊢
        obtain ⟨P, r', hO', h2⟩ := called t x Cp N e p q hO r₁
        refine ⟨_, r', hO', (h1.trans h2).cast ?_⟩
        have := sq p.length
        omega

/-- **The exit**: with the bottom `S u` and `k + 2` letters, `u` comes to the head in the round after the `k`-th return. -/
theorem drives_out (u : Term) (cs : List Term) (hc : ∀ d ∈ cs, ∃ N, d = th Cp N) {k : Nat} (hk : cs.length = k + 2) (r : List Term) : ∃ r',
    Hd (17 * (k * k) + 105 * k + 79) (on (Cp ⬝ bw (wd (S ⬝ u) cs)) r) (on u r') := by
  obtain ⟨O, r₁, hO, h1⟩ := drives (S ⬝ u) cs hc r k (by omega)
  match cs, hk, hO, h1 with
  | x :: cs, hk, hO, h1 =>
    obtain ⟨p, d, q, e0, hp⟩ := split_at cs k (by simp only [List.length_cons] at hk; omega)
    have hq : q = [] := by
      have := congrArg List.length e0
      simp only [List.length_cons, List.length_append] at this hk
      exact List.length_eq_zero_iff.mp (by omega)
    subst hq hp
    rw [e0] at hO h1 ⊢
    obtain ⟨r₂, f1⟩ := start O r₁
    obtain ⟨s₃, r₃, f2⟩ := write1' O (S ⬝ (J (wl O) ⬝ bot (wl O))) r₂
    obtain ⟨A, r₄, hA, f3⟩ := hO O (S ⬝ (J (wl O) ⬝ bot (wl O))) s₃ r₃
    obtain ⟨G, r₅, f4⟩ := baseW (S ⬝ u) (bot (wl O)) x d [] p (Rac.up hA) r₄
    obtain ⟨r', f5⟩ := leave d u (wl O) G r₅
    exact ⟨_ :: _ :: r', (((((h1.trans f1).trans f2).trans f3).trans f4).trans f5).cast (by omega)⟩

/-- **Such a word is what a number writes.**  A number with `n` letters `wc Cp` on any base `b`, run on a visitor `S (J ν M)`, hands `b` a word `A` with `n` letters on that visitor; and with `A` in the base the program makes the calls of `drives`. -/
theorem written_drives (b ν M : Term) (n : Nat) (r : List Term) : ∃ A, (∃ r', Hd (20 * n) (on (cw b (List.replicate n Cp) ⬝ (S ⬝ (J ν ⬝ M))) r) (on (b ⬝ A) r')) ∧
    Rac (S ⬝ (J ν ⬝ M)) n A ∧ ∀ i, i + 2 ≤ n → ∀ q, ∃ O q', Num (bw A) i O ∧ Hd (17 * (i * i) + 71 * i) (on (Cp ⬝ bw A) q) (on (Cp ⬝ O) q') := by
  have hl : (codes b (List.replicate n Cp)).length = n := by rw [codes_length, List.length_replicate]
  refine ⟨wd (S ⬝ (J ν ⬝ M)) (codes b (List.replicate n Cp)), ?_, ?_, fun i hi q => ?_⟩
  · obtain ⟨r', h⟩ := write_cs b (List.replicate n Cp) ν M r
    exact ⟨r', h.cast (by rw [List.length_replicate])⟩
  · have := rac_wd (S ⬝ (J ν ⬝ M)) (codes b (List.replicate n Cp)); rwa [hl] at this
  · refine drives _ _ (fun d hd => ?_) q i (by rw [hl]; exact hi)
    obtain ⟨c, N, hc, e⟩ := codes_th b _ hd
    exact ⟨N, by rw [e, List.eq_of_mem_replicate hc]⟩

end CodedLetter
