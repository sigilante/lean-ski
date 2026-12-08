import Ski.CodedLetter
open Term HnfS

/-!
# The written word becomes the next base, in one run; what stands in the place of `tau` runs in every round (UNIV-P4-FEEDBACK §134, §136)

Notes: `notes/UNIV-P4-FEEDBACK.md` §134, §136; `notes/checks/univ/fb164_coded.py`, `fb165_written.py`, `fb167_handover.py`.

**Setting.**  As in `CodedLetter`: `wd t cs` is a word with the codes `cs` on the bottom `t`, `bw A = S tau A` the base made from a word, `cw b cs` a number with the codes `cs` on the base `b`, outermost letter first, `codes b cs` the codes of the word that it writes, `Cp` the program with `38` leaves.

* **Handover** (`hand`, `first_call`).  `hb c = U (S tau) c` is a base: on any term `W` it goes to `c (bw W) ⋯` in `2` steps.  So a number on the base `hb c` writes its word and then `c` is on the base made from this word.
* **One run** (`one_run`).  The number `cw (hb Cp) (Cp, …, Cp)` with `n` letters, run once on `S (J ν M)`, writes the word, hands it over, and the loop runs on it: `Cp` is on a number `i` at step `20 n + 2 + 17 i² + 71 i`, for every `i < n`.  Nothing is joined by hand, unlike in `CodedLetter.written_drives`.
  After the last call the run leaves the loop by itself, for `M` (`one_exit`).
  The bound `i < n` is one better than there, because the visitor `S (J ν M)` is a letter of the word too.  `drives_mid` is `drives` with a condition only on the letters that are called.
* **The copies** (`serves`).  The first call is that of the copy in the base.  If the letter of the number with `i + 1` letters inside it has the code `c`, and the `i` letters between it and the innermost one have the code `Cp`, then `c` is on the number `i + 1` at step `20 n + 2 + 17 (i + 1)² + 71 (i + 1)`,
  for any `c`, and whatever the innermost letter and the letters outside are.  So each letter except the innermost serves one later call.  This gives the call of each copy; that no copy is called twice follows by counting the calls and is not stated as a theorem.
* **The seat of `tau`** (`seat`, `one_tau`).  With any `X` in the place of `tau`, a round comes to `X B (W B) ⋯` in `41 + 26 m` steps, `B` the word just written, with `m + 2` letters on `bot (wl O)`, `W` the word in the base.  With a label in this place (`Log`): the one written `tau` is called once in each round,
  at step `17 i² + 97 i + 41`.  It only starts the race; each round still uses another letter of the list.
* **A limit for a program in the seat** (`no_bare`).  While its two arguments are inert (the marks `K`, `I`), a program without marks applies whatever holds a mark only to terms that hold a mark.  So it cannot apply anything that holds one of its arguments to bare code.
* **The base comes back through the word** (`supply`, `cycles`, `closed`, `one_be`).  `Wr D` is the word that `Cp` writes on the base `D`; its outermost code is `D`.  `ff (Wr D)`, `ff` the opener `S (S (S S)) S`, acts as `D` on written words, `12` steps for each such layer.  So for every `β` at the bottom,
  `Cp` on the `k`-th base comes to `β (Wr ⋯)` with the new word, literally, in `40 + 12 k` steps.  With `be = U ff Cp` the closed pure S term `Cp be` has `83` leaves and runs for ever: cycle `k` takes `42 + 12 k` steps, and the word just written is inside the next base.
  `one_be`: with a label in the place of `be`, this one written copy is called exactly once in each cycle.
* **A list written by a plain number** (`calls_base`).  If the code selected is a rest of a plain number, `j` letters `wl` on `β`, then `β` comes to the head on the next number under `j` written letters.

**What this is not.**  In `one_run` the number is given, with a written copy of the program in each of its letters, so the start pays for the rounds in advance, and after the last letter the run leaves for the bottom `M` (`one_exit`).  In the loop `Cp be` the word is carried along and not used as a list: nothing is selected, there is no race and no decision, and as an endless
closed counter it is not new (`SelfCount`, `ReturnBase`).  No program here reads a symbol and writes another one.  `no_bare` ends when one of the two arguments comes to the head, so it does not exclude an interpreter.  Nothing is said about universality.
-/

namespace Handover
open S10 ParityStack SteeredLoop RaceRound OwnRacer SelfStop CodedLetter
open OpenLetter hiding wd
open ParityReader (hdS hdK)

/-! ## A base that hands the word over -/

/-- The base that makes the next base from its argument and starts `c` on it. -/
def hb (c : Term) : Term := U (S ⬝ tau) c
/-- **Handover**, for any `c` and `W`. -/
theorem hand (c W : Term) (r : List Term) : Hd 2 (on (hb c ⬝ W) r) (on (c ⬝ bw W) ((W ⬝ bw W) :: r)) :=
  (show Hd 2 (hb c ⬝ W) (c ⬝ bw W ⬝ (W ⬝ bw W)) from .of_runH rfl).apps r
/-- A number with any codes on this base: `c` gets the base made from the word just written. -/
theorem first_call (c : Term) (cs : List Term) (ν M : Term) (r : List Term) : ∃ r', Hd (20 * cs.length + 2) (on (cw (hb c) cs ⬝ (S ⬝ (J ν ⬝ M))) r)
    (on (c ⬝ bw (wd (S ⬝ (J ν ⬝ M)) (codes (hb c) cs))) r') :=
  let ⟨r₁, h1⟩ := write_cs (hb c) cs ν M r
  ⟨_, h1.trans (hand c _ r₁)⟩

/-- `drives` with a condition only on the letters that are called: not the first, and not those after the last call. -/
theorem drives_mid (t : Term) (cs r : List Term) : ∀ i, (∀ p d e q, cs = p ++ d :: e :: q → p ≠ [] → p.length ≤ i → ∃ N, d = th Cp N) → i + 2 ≤ cs.length → ∃ O r',
    Num (bw (wd t cs)) i O ∧ Hd (17 * (i * i) + 71 * i) (on (Cp ⬝ bw (wd t cs)) r) (on (Cp ⬝ O) r')
  | 0, _, _ => ⟨_, r, .zero _, .refl _⟩
  | i + 1, hc, hi => by
    obtain ⟨O, r₁, hO, h1⟩ := drives_mid t cs r i (fun p d e q h hp hl => hc p d e q h hp (Nat.le_succ_of_le hl)) (by omega)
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
        obtain ⟨N, rfl⟩ := hc (x :: p) d e q (by rw [e0]; rfl) (fun h => nomatch h) (by rw [List.length_cons, hp]; exact Nat.le_refl _)
        subst hp
        rw [e0] at hO h1 ⊢
        obtain ⟨P, r', hO', h2⟩ := called t x Cp N e p q hO r₁
        refine ⟨_, r', hO', (h1.trans h2).cast ?_⟩
        have := sq p.length
        omega

theorem mem_front {d : Term} {R R' : List Term} : ∀ (P p : List Term), P ++ R = p ++ d :: R' → p.length < P.length → d ∈ P
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | a :: P, [], h, _ => by injection h with h1 _; rw [h1]; exact List.mem_cons_self
  | a :: P, b :: p, h, hl => by injection h with _ h2; exact List.mem_cons_of_mem _ (mem_front P p h2 (Nat.lt_of_succ_lt_succ hl))
/-- **The code after `i` letters of the loop is called on the number `i + 1`**, whatever it is and whatever the other letters are. -/
theorem selects (t x c N e : Term) (P q : List Term) (hP : ∀ d ∈ P, ∃ N, d = th Cp N) (r : List Term) : ∃ O r', Num (bw (wd t (x :: (P ++ th c N :: e :: q)))) (P.length + 1) O ∧
    Hd (17 * ((P.length + 1) * (P.length + 1)) + 71 * (P.length + 1)) (on (Cp ⬝ bw (wd t (x :: (P ++ th c N :: e :: q)))) r) (on (c ⬝ O) r') := by
  obtain ⟨O, r₁, hO, h1⟩ := drives_mid t (x :: (P ++ th c N :: e :: q)) r P.length (fun p d e' q' h hp hl => by
    cases p with
    | nil => exact absurd rfl hp
    | cons a p => injection h with _ h2; exact hP d (mem_front P p h2 hl)) (by simp only [List.length_cons, List.length_append]; omega)
  obtain ⟨Q, r', hO', h2⟩ := called t x c N e P q hO r₁
  refine ⟨_, r', hO', (h1.trans h2).cast ?_⟩
  have := sq P.length
  omega

/-! ## One run -/

theorem cw_append (b : Term) (ds : List Term) : ∀ cs, cw b (cs ++ ds) = cw (cw b ds) cs
  | [] => rfl
  | c :: cs => congrArg (wc c) (cw_append b ds cs)
theorem codes_append (b : Term) (ds : List Term) : ∀ cs, codes b (cs ++ ds) = codes b ds ++ codes (cw b ds) cs
  | [] => (List.append_nil _).symm
  | c :: cs => by
    show codes b (cs ++ ds) ++ [th c (cw b (cs ++ ds))] = codes b ds ++ (codes (cw b ds) cs ++ [th c (cw (cw b ds) cs)])
    rw [codes_append b ds cs, cw_append b ds cs, List.append_assoc]
theorem codes_rep (b c : Term) (n : Nat) {d : Term} (h : d ∈ codes b (List.replicate n c)) : ∃ N, d = th c N :=
  let ⟨_, N, hc, e⟩ := codes_th b _ h
  ⟨N, by rw [e, List.eq_of_mem_replicate hc]⟩
theorem not_last {d e v : Term} {q : List Term} : ∀ (p l : List Term), p ++ d :: e :: q = l ++ [v] → d ∈ l
  | [], [], h => by simp at h
  | [], a :: l, h => by injection h with h1 _; rw [h1]; exact List.mem_cons_self
  | a :: p, [], h => by cases p <;> simp at h
  | a :: p, b :: l, h => by injection h with _ h2; exact List.mem_cons_of_mem _ (not_last p l h2)

/-- **One run**: a number writes the word, hands it over, and the loop runs on it, for `n` calls. -/
theorem one_run (ν M : Term) {n i : Nat} (hi : i + 1 ≤ n) (r : List Term) : ∃ O r', Num (bw (wd (S ⬝ (J ν ⬝ M)) (codes (hb Cp) (List.replicate n Cp)))) i O ∧
    Hd (20 * n + 2 + (17 * (i * i) + 71 * i)) (on (cw (hb Cp) (List.replicate n Cp) ⬝ (S ⬝ (J ν ⬝ M))) r) (on (Cp ⬝ O) r') := by
  obtain ⟨r₁, h1⟩ := first_call Cp (List.replicate n Cp) ν M r
  have e : wd (S ⬝ (J ν ⬝ M)) (codes (hb Cp) (List.replicate n Cp)) = wd M (codes (hb Cp) (List.replicate n Cp) ++ [ν]) := (wd_append M [ν] _).symm
  obtain ⟨O, r', hO, h2⟩ := drives_mid M (codes (hb Cp) (List.replicate n Cp) ++ [ν]) r₁ i (fun p d e q h _ _ => codes_rep (hb Cp) Cp n (not_last p _ h.symm))
    (by rw [List.length_append, codes_length, List.length_replicate]; simp only [List.length_cons, List.length_nil]; omega)
  rw [← e] at hO h2
  exact ⟨O, r', hO, (h1.trans h2).cast (by rw [List.length_replicate])⟩

/-- With `k + 2` letters, after the `k`-th return, the bottom `t` of the word in the base comes to the head. -/
theorem drives_end (t : Term) (cs : List Term) {k : Nat} (hk : cs.length = k + 2) {O : Term} (hO : Num (bw (wd t cs)) k O) (r : List Term) : ∃ r', Hd (78 + 34 * k) (on (Cp ⬝ O) r) (on t r') := by
  match cs, hk, hO with
  | x :: cs, hk, hO =>
    obtain ⟨p, d, q, e0, hp⟩ := split_at cs k (by simp only [List.length_cons] at hk; omega)
    have hq : q = [] := by
      have := congrArg List.length e0
      simp only [List.length_cons, List.length_append] at this hk
      exact List.length_eq_zero_iff.mp (by omega)
    subst hq hp
    rw [e0] at hO
    obtain ⟨r₂, f1⟩ := start O r
    obtain ⟨s₃, r₃, f2⟩ := write1' O (S ⬝ (J (wl O) ⬝ bot (wl O))) r₂
    obtain ⟨A, r₄, hA, f3⟩ := hO O (S ⬝ (J (wl O) ⬝ bot (wl O))) s₃ r₃
    obtain ⟨G, r₅, f4⟩ := baseW t (bot (wl O)) x d [] p (Rac.up hA) r₄
    have f5 : ∃ a b c d' e f g' h i j, Hd 20 (J d ⬝ t ⬝ (bot (wl O) ⬝ (S ⬝ (J d ⬝ t) ⬝ G))) (t ⬝ a ⬝ b ⬝ c ⬝ d' ⬝ e ⬝ f ⬝ g' ⬝ h ⬝ i ⬝ j) := ⟨_, _, _, _, _, _, _, _, _, _, .of_runH rfl⟩
    obtain ⟨a, b, c, d', e, f, g', h, i, j, f5⟩ := f5
    exact ⟨a :: b :: c :: d' :: e :: f :: g' :: h :: i :: j :: r₅, ((((f1.trans f2).trans f3).trans f4).trans (f5.apps r₅)).cast (by omega)⟩
/-- **The exit**: `78 + 34 i` steps after the last call, `i = n - 1`, the run leaves the loop by itself, for `M`. -/
theorem one_exit (ν M : Term) (i : Nat) (r : List Term) : ∃ r',
    Hd (20 * (i + 1) + 2 + (17 * (i * i) + 71 * i) + (78 + 34 * i)) (on (cw (hb Cp) (List.replicate (i + 1) Cp) ⬝ (S ⬝ (J ν ⬝ M))) r) (on M r') := by
  obtain ⟨O, r₁, hO, h1⟩ := one_run ν M (Nat.le_refl (i + 1)) r
  rw [show wd (S ⬝ (J ν ⬝ M)) (codes (hb Cp) (List.replicate (i + 1) Cp)) = wd M (codes (hb Cp) (List.replicate (i + 1) Cp) ++ [ν]) from (wd_append M [ν] _).symm] at hO
  obtain ⟨r', h2⟩ := drives_end M _ (by rw [List.length_append, codes_length, List.length_replicate]; rfl) hO r₁
  exact ⟨r', h1.trans h2⟩

/-- **Which copy serves**: `c` is the code of one letter, with `i` letters of the loop and one more letter `z` inside it.  The letters `cs` outside it and `z` are arbitrary. -/
theorem serves (c z ν M : Term) (cs : List Term) (i : Nat) (r : List Term) : ∃ O r',
    Num (bw (wd (S ⬝ (J ν ⬝ M)) (codes (hb Cp) (cs ++ c :: (List.replicate i Cp ++ [z]))))) (i + 1) O ∧
    Hd (20 * (cs.length + i + 2) + 2 + (17 * ((i + 1) * (i + 1)) + 71 * (i + 1))) (on (cw (hb Cp) (cs ++ c :: (List.replicate i Cp ++ [z])) ⬝ (S ⬝ (J ν ⬝ M))) r) (on (c ⬝ O) r') := by
  obtain ⟨r₁, h1⟩ := first_call Cp (cs ++ c :: (List.replicate i Cp ++ [z])) ν M r
  have hl : (cs ++ c :: (List.replicate i Cp ++ [z])).length = cs.length + i + 2 := by
    simp only [List.length_append, List.length_cons, List.length_replicate, List.length_nil]; omega
  rw [hl] at h1
  have e1 : codes (hb Cp) (cs ++ c :: (List.replicate i Cp ++ [z])) = th z (hb Cp) :: (codes (cw (hb Cp) [z]) (List.replicate i Cp) ++
      th c (cw (hb Cp) (List.replicate i Cp ++ [z])) :: codes (cw (hb Cp) (c :: (List.replicate i Cp ++ [z]))) cs) := by
    rw [codes_append, show codes (hb Cp) (c :: (List.replicate i Cp ++ [z])) = codes (hb Cp) (List.replicate i Cp ++ [z]) ++ [th c (cw (hb Cp) (List.replicate i Cp ++ [z]))] from rfl, codes_append]
    show ([th z (hb Cp)] ++ _ ++ [_]) ++ _ = _
    rw [List.append_assoc, List.append_assoc]; rfl
  obtain ⟨e, q, hq⟩ : ∃ e q, codes (cw (hb Cp) (c :: (List.replicate i Cp ++ [z]))) cs ++ [ν] = e :: q := by
    cases codes (cw (hb Cp) (c :: (List.replicate i Cp ++ [z]))) cs with
    | nil => exact ⟨ν, [], rfl⟩
    | cons a l => exact ⟨a, l ++ [ν], rfl⟩
  have e2 : wd (S ⬝ (J ν ⬝ M)) (codes (hb Cp) (cs ++ c :: (List.replicate i Cp ++ [z]))) =
      wd M (th z (hb Cp) :: (codes (cw (hb Cp) [z]) (List.replicate i Cp) ++ th c (cw (hb Cp) (List.replicate i Cp ++ [z])) :: e :: q)) := by
    rw [e1, ← hq]
    refine (wd_append M [ν] _).symm.trans (congrArg (wd M) ?_)
    rw [List.cons_append, List.append_assoc]; rfl
  obtain ⟨O, r', hO, h2⟩ := selects M (th z (hb Cp)) c (cw (hb Cp) (List.replicate i Cp ++ [z])) e (codes (cw (hb Cp) [z]) (List.replicate i Cp)) q (fun d hd => codes_rep _ Cp i hd) r₁
  rw [codes_length, List.length_replicate, ← e2] at hO h2
  exact ⟨O, r', hO, h1.trans h2⟩

/-! ## The seat of `tau` -/

/-- A round comes to the base with the word just written. -/
theorem to_base {b O : Term} {m : Nat} (h : Num b m O) (r : List Term) : ∃ B r', Rac (bot (wl O)) (m + 2) B ∧ Hd (40 + 26 * m) (on (Cp ⬝ O) r) (on (b ⬝ B) r') := by
  obtain ⟨r₁, h1⟩ := start O r
  obtain ⟨s₂, r₂, h2⟩ := write1' O (S ⬝ (J (wl O) ⬝ bot (wl O))) r₁
  obtain ⟨A, r₃, hA, h3⟩ := h O (S ⬝ (J (wl O) ⬝ bot (wl O))) s₂ r₂
  exact ⟨A, r₃, Rac.up hA, ((h1.trans h2).trans h3).cast (by omega)⟩
/-- **Whatever stands in the place of `tau`** comes to the head in every round, on the word just written. -/
theorem seat (X W : Term) {O : Term} {m : Nat} (h : Num (S ⬝ X ⬝ W) m O) (r : List Term) : ∃ B r', Rac (bot (wl O)) (m + 2) B ∧
    Hd (41 + 26 * m) (on (Cp ⬝ O) r) (on (X ⬝ B ⬝ (W ⬝ B)) r') := by
  obtain ⟨B, r', hB, e⟩ := to_base h r
  have e1 : Hd 1 (S ⬝ X ⬝ W ⬝ B) (X ⬝ B ⬝ (W ⬝ B)) := .step rfl rfl (.refl _)
  exact ⟨B, r', hB, (e.trans (e1.apps r')).cast (by omega)⟩


/-- The label `K` at the head is replaced by `C`, at no cost. -/
def unt (C : Term) : Term → Term
  | .K => C
  | .app f x => unt C f ⬝ x
  | t => t
theorem unt_on (C : Term) : ∀ (r : List Term) (t : Term), unt C (on t r) = on (unt C t) r
  | [], _ => rfl
  | x :: r, t => unt_on C r (t ⬝ x)
/-- A run in which the label stands for `C`.  The list has the steps at which a label was called, the latest first.  `Hd` makes steps only with head `S`, so no call is passed over. -/
inductive Log (C : Term) : List Nat → Nat → Term → Term → Prop
  | refl (t) : Log C [] 0 t t
  | hd {q n m t v w} : Log C q n t v → Hd m v w → Log C q (n + m) t w
  | call {q n t v} : Log C q n t v → hdK v = true → Log C (n :: q) n t (unt C v)

/-- `C` for the label, everywhere. -/
def lb (C : Term) : Term → Term
  | .K => C
  | .app f x => lb C f ⬝ lb C x
  | t => t
theorem lb_unt {C : Term} (hC : lb C C = C) : ∀ {v : Term}, hdK v = true → lb C (unt C v) = lb C v
  | .K, _ => hC
  | .app f x, h => congrArg (· ⬝ lb C x) (lb_unt hC (v := f) h)
theorem lb_hdS (C : Term) : ∀ {v : Term}, hdS v = true → hdS (lb C v) = true
  | .S, _ => rfl
  | .app f _, h => lb_hdS C (v := f) h
theorem lb_step (C : Term) : ∀ {t v : Term}, step? t = some v → hdS t = true → step? (lb C t) = some (lb C v)
  | .app f x, v, h, hs => by
    unfold step? at h
    cases hf : step? f with
    | some f' =>
      rw [hf] at h; cases h
      show step? (lb C f ⬝ lb C x) = _
      unfold step?
      rw [lb_step C hf hs]; rfl
    | none =>
      rw [hf] at h
      match f, hs, h with
      | .app (.app .S y) z, _, h => cases h; rfl
      | .app (.app (.app _ _) _) _, _, h => cases h
      | .app .S _, _, h => cases h
      | .S, _, h => cases h
theorem lb_hd (C : Term) {n : Nat} {t v : Term} (h : Hd n t v) : Hd n (lb C t) (lb C v) := by
  induction h with
  | refl => exact .refl _
  | step h1 h2 _ ih => exact .step (lb_step C h1 h2) (lb_hdS C h2) ih
/-- **With `C` for the label this is the head run, step for step.**  The hypothesis says that `C` holds no label. -/
theorem Log.er {C : Term} (hC : lb C C = C) {q : List Nat} {n : Nat} {t v : Term} (h : Log C q n t v) : Hd n (lb C t) (lb C v) := by
  induction h with
  | refl => exact .refl _
  | hd _ e ih => exact ih.trans (lb_hd C e)
  | call _ hk ih => rw [lb_unt hC hk]; exact ih

theorem tail1 {n : Nat} {W B v : Term} {r : List Term} (h : Hd (n + 1) (on (bw W ⬝ B) r) v) : Hd n (on (tau ⬝ B ⬝ (W ⬝ B)) r) v := by
  have e1 : Hd 1 (on (bw W ⬝ B) r) (on (tau ⬝ B ⬝ (W ⬝ B)) r) := (show Hd 1 (S ⬝ tau ⬝ W ⬝ B) _ from .step rfl rfl (.refl _)).apps r
  cases e1 with
  | step a _ b =>
    cases b with
    | refl => cases h with
      | step c _ d => rw [a] at c; cases c; exact d

/-- The steps of the first `i` calls of the label. -/
def ats : Nat → List Nat
  | 0 => []
  | i + 1 => (17 * (i * i) + 97 * i + 41) :: ats i

/-- **One written `tau` is called once in each round**, at step `17 i² + 97 i + 41`.  The label stands in its place; every letter but the first and the last has the code `th Cp N` for some `N`. -/
theorem one_tau (t : Term) (cs : List Term) (hc : ∀ p d e q, cs = p ++ d :: e :: q → p ≠ [] → ∃ N, d = th Cp N) : ∀ i, i + 2 ≤ cs.length → ∃ O r',
    Num (S ⬝ K ⬝ wd t cs) i O ∧ Log tau (ats i) (17 * (i * i) + 71 * i) (Cp ⬝ (S ⬝ K ⬝ wd t cs)) (on (Cp ⬝ O) r')
  | 0, _ => ⟨_, [], .zero _, .refl _⟩
  | i + 1, hi => by
    obtain ⟨O, r₁, hO, h1⟩ := one_tau t cs hc i (by omega)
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
        obtain ⟨N, rfl⟩ := hc (x :: p) d e q (by rw [e0]; rfl) (fun h => nomatch h)
        subst hp
        rw [e0] at hO h1 ⊢
        obtain ⟨B, r₂, hB, f1⟩ := seat K _ hO r₁
        obtain ⟨G, r₃, f2⟩ := baseW t (bot (wl O)) x (th Cp N) (e :: q) p hB r₂
        obtain ⟨r₄, f3⟩ := retW (th Cp N) e (wd t q) (wl O) G r₃
        obtain ⟨r₅, f4⟩ := call Cp N _ r₄
        have g1 := (h1.hd f1).call (ReturnBase.hdK_eq (_ :: _ :: r₂) K)
        have hu : unt tau (on (K ⬝ B ⬝ (wd t (x :: (p ++ th Cp N :: e :: q)) ⬝ B)) r₂) = on (tau ⬝ B ⬝ (wd t (x :: (p ++ th Cp N :: e :: q)) ⬝ B)) r₂ := unt_on tau r₂ _
        rw [hu] at g1
        have g2 := g1.hd (((tail1 f2).trans f3).trans f4)
        refine ⟨nx O (S ⬝ (J (th Cp N) ⬝ (S ⬝ (J e ⬝ wd t q))) ⬝ G), (J N ⬝ nx O (S ⬝ (J (th Cp N) ⬝ (S ⬝ (J e ⬝ wd t q))) ⬝ G)) :: r₅, hO.next _, ?_⟩
        have s := sq p.length
        have a1 : 17 * (p.length * p.length) + 71 * p.length + (41 + 26 * p.length) = 17 * (p.length * p.length) + 97 * p.length + 41 := by omega
        have a2 : 17 * (p.length * p.length) + 71 * p.length + (41 + 26 * p.length) + (8 * p.length + 17 + 24 + 6) = 17 * ((p.length + 1) * (p.length + 1)) + 71 * (p.length + 1) := by omega
        rw [a2, a1] at g2
        exact g2

/-! ## A limit for a program in this place -/

/-- Holds a mark (`K` or `I`). -/
def mk : Term → Bool
  | .S => false
  | .K => true
  | .I => true
  | .app f c => mk f || mk c
/-- What holds a mark is applied only to terms that hold a mark. -/
def Ok : Term → Prop
  | .app f c => Ok f ∧ Ok c ∧ (mk f = true → mk c = true)
  | _ => True
theorem mk_red (a b c : Term) : mk (a ⬝ c ⬝ (b ⬝ c)) = mk (S ⬝ a ⬝ b ⬝ c) := by
  show ((mk a || mk c) || (mk b || mk c)) = (((false || mk a) || mk b) || mk c)
  cases mk a <;> cases mk b <;> cases mk c <;> rfl
theorem mk_st {t u : Term} (h : RightRank.St t u) : mk u = mk t := by
  induction h with
  | red a b c => exact mk_red a b c
  | left c _ ih => show (mk _ || mk c) = (mk _ || mk c); rw [ih]
  | right f _ ih => show (mk f || mk _) = (mk f || mk _); rw [ih]
theorem Ok.st {t u : Term} (h : RightRank.St t u) : Ok t → Ok u := by
  induction h with
  | red a b c =>
    rintro ⟨⟨⟨_, oa, _⟩, ob, _⟩, oc, hc⟩
    have ha : mk a = true → mk c = true := fun h => hc (by show ((false || mk a) || mk b) = true; rw [h]; rfl)
    have hb : mk b = true → mk c = true := fun h => hc (by show ((false || mk a) || mk b) = true; rw [h]; cases mk a <;> rfl)
    refine ⟨⟨oa, oc, ha⟩, ⟨ob, oc, hb⟩, fun h => ?_⟩
    have : mk c = true := by
      cases ea : mk a with
      | true => exact ha ea
      | false => rw [show mk (a ⬝ c) = (mk a || mk c) from rfl, ea] at h; exact h
    show (mk b || mk c) = true; rw [this]; cases mk b <;> rfl
  | left c h ih => exact fun ⟨h1, h2, h3⟩ => ⟨ih h1, h2, fun p => h3 (by rw [← mk_st h]; exact p)⟩
  | right f h ih => exact fun ⟨h1, h2, h3⟩ => ⟨h1, ih h2, fun p => by rw [mk_st h]; exact h3 p⟩
theorem Ok.hd {n : Nat} {t v : Term} (h : Hd n t v) : Ok t → Ok v := by
  induction h with
  | refl _ => exact id
  | step h1 h2 _ ih => exact fun c => ih (Ok.st (RightRank.St.of_step (step?_sound h1) h2) c)
theorem ok_free : ∀ {t : Term}, mk t = false → Ok t
  | .S, _ => trivial
  | .K, _ => trivial
  | .I, _ => trivial
  | .app f c, h => by
    have h' : (mk f || mk c) = false := h
    cases ef : mk f with
    | true => rw [ef] at h'; cases h'
    | false => rw [ef] at h'; exact ⟨ok_free ef, ok_free h', fun p => by rw [ef] at p; cases p⟩
theorem Ok.part {f c t : Term} (h : RightRank.Part (f ⬝ c) t) : Ok t → mk f = true → mk c = true := by
  induction h with
  | refl => exact fun h => h.2.2
  | left c _ ih => exact fun h => ih h.1
  | right f _ ih => exact fun h => ih h.2.1
/-- **No bare code**: `p` has no mark, its two arguments are the inert marks `K` and `I`.  Whatever holds one of them is applied only to terms that hold one of them. -/
theorem no_bare {p : Term} (hp : mk p = false) {n : Nat} {v f c : Term} (h : Hd n (p ⬝ K ⬝ I) v) (hv : RightRank.Part (f ⬝ c) v) (hf : mk f = true) : mk c = true :=
  Ok.part hv (Ok.hd h ⟨⟨ok_free hp, trivial, fun _ => rfl⟩, trivial, fun _ => rfl⟩) hf

/-! ## The base comes back through the written word -/

/-- The opener: `ff N t` goes to `N (S N) t`. -/
abbrev ff : Term := g
/-- What `Cp` writes on the base `D`. -/
def Wr (D : Term) : Term := S ⬝ (J D ⬝ (S ⬝ (J (wl D) ⬝ bot (wl D))))
/-- The `k`-th base: `k` layers on `β`. -/
def Db (β : Term) : Nat → Term
  | 0 => β
  | k + 1 => ff ⬝ Wr (Db β k)
theorem write_D (E : Term) (r : List Term) : ∃ s r', Hd 40 (on (Cp ⬝ E) r) (on (E ⬝ Wr E) (s :: r')) :=
  let ⟨r₁, h1⟩ := start E r
  let ⟨s, r', h2⟩ := write1' E (S ⬝ (J (wl E) ⬝ bot (wl E))) r₁
  ⟨s, r', h1.trans h2⟩
theorem layer (E ν M : Term) (r : List Term) : ∃ s r', Hd 12 (on (ff ⬝ Wr E ⬝ (S ⬝ (J ν ⬝ M))) r) (on (E ⬝ (S ⬝ (J ν ⬝ M))) (s :: r')) := by
  have h : ∃ a b c d e f, Hd 12 (ff ⬝ Wr E ⬝ (S ⬝ (J ν ⬝ M))) (E ⬝ (S ⬝ (J ν ⬝ M)) ⬝ a ⬝ b ⬝ c ⬝ d ⬝ e ⬝ f) := ⟨_, _, _, _, _, _, .of_runH rfl⟩
  obtain ⟨a, b, c, d, e, f, h⟩ := h
  exact ⟨a, b :: c :: d :: e :: f :: r, h.apps r⟩
/-- **Whatever program `β` is at the bottom, it gets each new word literally.** -/
theorem reach (β ν M : Term) : ∀ k r, ∃ r', Hd (12 * k) (on (Db β k ⬝ (S ⬝ (J ν ⬝ M))) r) (on (β ⬝ (S ⬝ (J ν ⬝ M))) r')
  | 0, r => ⟨r, .refl _⟩
  | k + 1, r =>
    let ⟨s, r₁, h1⟩ := layer (Db β k) ν M r
    let ⟨r', h2⟩ := reach β ν M k (s :: r₁)
    ⟨r', (h1.trans h2).cast (by omega)⟩
theorem supply (β : Term) (k : Nat) (r : List Term) : ∃ r', Hd (40 + 12 * k) (on (Cp ⬝ Db β k) r) (on (β ⬝ Wr (Db β k)) r') :=
  let ⟨s, r₁, h1⟩ := write_D (Db β k) r
  let ⟨r', h2⟩ := reach β _ _ k (s :: r₁)
  ⟨r', h1.trans h2⟩
/-- The closed program: take the word, make it the next base, start again. -/
def be : Term := U ff Cp
theorem be_rule (W : Term) (r : List Term) : Hd 2 (on (be ⬝ W) r) (on (Cp ⬝ (ff ⬝ W)) ((W ⬝ (ff ⬝ W)) :: r)) :=
  (show Hd 2 (be ⬝ W) (Cp ⬝ (ff ⬝ W) ⬝ (W ⬝ (ff ⬝ W))) from .of_runH rfl).apps r
theorem cycle (k : Nat) (r : List Term) : ∃ r', Hd (42 + 12 * k) (on (Cp ⬝ Db be k) r) (on (Cp ⬝ Db be (k + 1)) r') :=
  let ⟨_, h1⟩ := supply be k r
  ⟨_, (h1.trans (be_rule _ _)).cast (by omega)⟩
theorem cycles : ∀ k, ∃ r', Hd (6 * (k * k) + 36 * k) (Cp ⬝ be) (on (Cp ⬝ Db be k) r')
  | 0 => ⟨[], .refl _⟩
  | k + 1 =>
    let ⟨r₁, h1⟩ := cycles k
    let ⟨r', h2⟩ := cycle k r₁
    ⟨r', (h1.trans h2).cast (by have := sq k; omega)⟩
/-- **The closed loop**: `83` leaves, pure S, endless. -/
theorem closed : PureS (Cp ⬝ be) ∧ TransferLoop.sz (Cp ⬝ be) = 83 ∧ Race.Endless (Cp ⬝ be) := by
  refine ⟨by repeat constructor, rfl, fun j => ?_⟩
  obtain ⟨_, h⟩ := cycles (j + 1)
  exact h.iter.2 j (by omega)

/-- The steps of the first `k` calls of `be`. -/
def bts : Nat → List Nat
  | 0 => []
  | k + 1 => (6 * (k * k) + 48 * k + 40) :: bts k
/-- **The same written copy of `be` in every cycle**: with the label in its place it is called exactly once in each cycle. -/
theorem one_be : ∀ k, ∃ r', Log be (bts k) (6 * (k * k) + 36 * k) (Cp ⬝ K) (on (Cp ⬝ Db K k) r')
  | 0 => ⟨[], .refl _⟩
  | k + 1 => by
    obtain ⟨r₁, h1⟩ := one_be k
    obtain ⟨r₂, h2⟩ := supply K k r₁
    have g1 := (h1.hd h2).call (ReturnBase.hdK_eq r₂ (K ⬝ Wr (Db K k)))
    rw [unt_on] at g1
    have g2 := g1.hd (be_rule (Wr (Db K k)) r₂)
    have s := sq k
    rw [show 6 * (k * k) + 36 * k + (40 + 12 * k) + 2 = 6 * ((k + 1) * (k + 1)) + 36 * (k + 1) by omega, show 6 * (k * k) + 36 * k + (40 + 12 * k) = 6 * (k * k) + 48 * k + 40 by omega] at g2
    exact ⟨_, g2⟩
/-- Without the label this is the run of the closed term. -/
theorem be_er {q : List Nat} {n : Nat} {v : Term} (h : Log be q n (Cp ⬝ K) v) : Hd n (Cp ⬝ be) (lb be v) := h.er rfl

/-! ## A list written by a plain number -/

/-- If the selected code is a rest of a plain number on `β`, then `β` comes to the head, with the next number under `j` written letters. -/
theorem calls_base (β t x e : Term) (j : Nat) (p q : List Term) {O : Term} (h : Num (bw (wd t (x :: (p ++ OwnRacer.word wl β j :: e :: q)))) p.length O) (r : List Term) : ∃ P r',
    Num (bw (wd t (x :: (p ++ OwnRacer.word wl β j :: e :: q)))) (p.length + 1) (nx O P) ∧
    Hd (82 + 34 * p.length + 13 * j) (on (Cp ⬝ O) r) (on (β ⬝ wrote wl β j (nx O P)) r') :=
  let ⟨P, r₁, h1, h2⟩ := roundW t x _ e p q h r
  let ⟨r', h3⟩ := write β j (nx O P) r₁
  ⟨P, r', h1, h2.trans h3⟩

end Handover
