import Ski.SlotToll
open Term HnfS

/-!
# A number run on its own successor; which visitors climb two letters (UNIV-P4-FEEDBACK §101)

Notes: `notes/UNIV-P4-FEEDBACK.md` §100, §101; `notes/checks/univ/fb121_rebuild.py`.

**Setting.**  Plain head reduction; `Hd n t t'` (`ParityStack`): `n` head steps from `t` to `t'`, through terms with head `S`.
`J e = S (S S e)` is the first-taker of `SteeredLoop`, `e` any term; `nm e b k = J e (J e (⋯ b))` is the number `k` on the base `b`.

**Through a number to its base.**  The visitor arrives whole, at any base `b`, with more entries below it.
* `pass`: a visitor `J e' D` with any code and any rest takes `6 k` steps.
* `pass_SS`: the visitor `S S D` takes `5 k` steps, and `pass_code`: `J D` takes `8 k` steps if the letters have the code `S S`; in both `D`
  may be any term, so it is never run (take `D = K`: every head before the end is `S`).

**The loop.**  `q e = S (S (S S)) (J e)`.
* `turn`: `q e y s` leads in `4` steps to `y (J e y) s ⋯`: a number is run on its own successor.
* `count`: from `q e (q e) S` the state `q e (nm e (q e) k) ⋯` is reached at step `k (3 k + 1)`, for every `k` and `e`.  `nm_inj`: these numbers
  are different terms.  For pure `e` the term is pure S (`pure_start`), and it has `17` leaves for `e = S` (`seventeen`).
* `rounds`: the bases `bs e i` (`q e` under `i` letters `U e M = S (S M) (J e)`) add `i + 1` in each round; `count` is `i = 0`.
* `endless`: the runs never end.
* `add`: `U eⁿ b y` leads in `2 n` steps to `b (nm e y n) ⋯`; `y` is never run.

**Two letters and a visitor** (the rest toll).  `L c (L c' N)` on the slot `B` and the visitor `g`, all terms with labelled leaves as in
`SlotToll`.  `rest_toll`: unless `g` is `S` or `S S`, no leaf of `B` comes to the head before every leaf of `N` has been there.
`only_two`: so if `N` and `B` are unknowns, `B` never comes to the head.  `climb_S`, `climb_SS`: the visitor `S` gets `B g` to the head in `9`
steps for all codes, and `S S` in `12` if the outer code is `S S`.

**Related files.**  `q e` is the cell `ParityLoad.push (J e)` (`q_push`).  The loop is a relative of `SteeredLoop`: there a tape writes the letter
`J (h ·)` with an address in it, and the count is carried through itself to a base that holds the loop address; here there is
no tape, the letters are all `J e`, and the base `q e` does the work.  That the term `q S (q S) S` has no head normal form, and so runs for
ever, is already decided by the block table of `HnfS` (`block`); new here are the states it passes.  The pattern itself, a number run on
its successor so that `N (n, n)` leads to `N (n + 1, n + 1)`, is in the notes for paths through Böhm trees (`notes/LOCK1-FFALL.md`, T3.3,
Lemma F: terms of 8 to 10 leaves); there it goes on from child to child, here within one head run.  No other file of the library
was found to contain this term or its count.

**What this is not.**  The count steers itself through its own base: there is no exit, no second number and no decision.  These
numbers let a visitor pass and are not shortened against each other, so they are not compared by a race (searches, notes §98).  That `q e`
comes to the head with a number on top at no other step is tested, not proved.  Nothing is said about universality.
-/

namespace SelfCount
open S10 ParityReader ParityStack SteeredLoop

/-! ## Numbers of first-takers -/

/-- The number `k` on the base `b`: `k` letters `J e`. -/
def nm (e b : Term) : Nat → Term
  | 0 => b
  | k + 1 => J e ⬝ nm e b k

theorem nm_shift (e b : Term) : ∀ k, nm e (J e ⬝ b) k = nm e b (k + 1)
  | 0 => rfl
  | k + 1 => congrArg (J e ⬝ ·) (nm_shift e b k)

theorem nm_add (e b : Term) (j : Nat) : ∀ k, nm e (nm e b j) k = nm e b (j + k)
  | 0 => rfl
  | k + 1 => congrArg (J e ⬝ ·) (nm_add e b j k)

theorem sz_nm (e b : Term) (k : Nat) : ∀ d, TransferLoop.sz (nm e b k) < TransferLoop.sz (nm e b (k + d + 1))
  | 0 => by
    show _ < TransferLoop.sz (J e) + TransferLoop.sz (nm e b k)
    have := TransferLoop.sz_pos (J e); omega
  | d + 1 => by
    have h := sz_nm e b k d
    show _ < TransferLoop.sz (J e) + TransferLoop.sz (nm e b (k + d + 1))
    omega

/-- Different numbers on one base are different terms. -/
theorem nm_inj (e b : Term) {j k : Nat} (h : nm e b j = nm e b k) : j = k := by
  rcases Nat.lt_trichotomy j k with l | l | l
  · have := sz_nm e b j (k - j - 1)
    rw [show j + (k - j - 1) + 1 = k by omega, h] at this
    exact absurd this (Nat.lt_irrefl _)
  · exact l
  · have := sz_nm e b k (j - k - 1)
    rw [show k + (j - k - 1) + 1 = j by omega, h] at this
    exact absurd this (Nat.lt_irrefl _)

/-- The letter law. -/
theorem letter (e M y : Term) : Hd 3 (J e ⬝ M ⬝ y) (y ⬝ (M ⬝ y) ⬝ (e ⬝ y ⬝ (M ⬝ y))) := .of_runH rfl

/-- **Through the number**, for a visitor that is itself a letter on any rest. -/
theorem pass (e b e' D : Term) : ∀ (k : Nat) (s : Term) (r : List Term),
    ∃ s' r', Hd (6 * k) (on (nm e b k ⬝ (J e' ⬝ D)) (s :: r)) (on (b ⬝ (J e' ⬝ D)) (s' :: r'))
  | 0, s, r => ⟨s, r, .refl _⟩
  | k + 1, s, r => by
    have h : ∃ x z w, Hd 6 (J e ⬝ nm e b k ⬝ (J e' ⬝ D)) (nm e b k ⬝ (J e' ⬝ D) ⬝ x ⬝ z ⬝ w) := ⟨_, _, _, .of_runH rfl⟩
    obtain ⟨x, z, w, h⟩ := h
    obtain ⟨s', r', h'⟩ := pass e b e' D k x (z :: w :: s :: r)
    exact ⟨s', r', ((h.apps (s :: r)).trans h').cast (by omega)⟩

/-- The visitor `S S D`; `D` is any term. -/
theorem pass_SS (e b D : Term) : ∀ (k : Nat) (r : List Term),
    ∃ r', Hd (5 * k) (on (nm e b k ⬝ (S ⬝ S ⬝ D)) r) (on (b ⬝ (S ⬝ S ⬝ D)) r')
  | 0, r => ⟨r, .refl _⟩
  | k + 1, r => by
    have h : ∃ x z, Hd 5 (J e ⬝ nm e b k ⬝ (S ⬝ S ⬝ D)) (nm e b k ⬝ (S ⬝ S ⬝ D) ⬝ x ⬝ z) := ⟨_, _, .of_runH rfl⟩
    obtain ⟨x, z, h⟩ := h
    obtain ⟨r', h'⟩ := pass_SS e b D k (x :: z :: r)
    exact ⟨r', ((h.apps r).trans h').cast (by omega)⟩

/-- The visitor `J D`, with `D` as its code, through letters with the code `S S`; `D` is any term. -/
theorem pass_code (b D : Term) : ∀ (k : Nat) (r : List Term),
    ∃ r', Hd (8 * k) (on (nm (S ⬝ S) b k ⬝ J D) r) (on (b ⬝ J D) r')
  | 0, r => ⟨r, .refl _⟩
  | k + 1, r => by
    have h : ∃ x z w, Hd 8 (J (S ⬝ S) ⬝ nm (S ⬝ S) b k ⬝ J D) (nm (S ⬝ S) b k ⬝ J D ⬝ x ⬝ z ⬝ w) := ⟨_, _, _, .of_runH rfl⟩
    obtain ⟨x, z, w, h⟩ := h
    obtain ⟨r', h'⟩ := pass_code b D k (x :: z :: w :: r)
    exact ⟨r', ((h.apps r).trans h').cast (by omega)⟩

/-! ## The loop -/

/-- The base that runs a number on its own successor. -/
def q (e : Term) : Term := S ⬝ (S ⬝ (S ⬝ S)) ⬝ J e

theorem q_push (e : Term) : q e = ParityLoad.push (J e) := rfl

/-- **The turn.** -/
theorem turn (e y s : Term) : Hd 4 (q e ⬝ y ⬝ s) (y ⬝ (J e ⬝ y) ⬝ s ⬝ (J e ⬝ y ⬝ (y ⬝ (J e ⬝ y)) ⬝ s)) := .of_runH rfl

/-- The letter that adds one to its visitor. -/
def U (e M : Term) : Term := S ⬝ (S ⬝ M) ⬝ J e

theorem U_rule (e M y : Term) : Hd 2 (U e M ⬝ y) (M ⬝ (J e ⬝ y) ⬝ (y ⬝ (J e ⬝ y))) := .of_runH rfl

/-- `n` letters `U e` on `b`. -/
def us (e b : Term) : Nat → Term
  | 0 => b
  | n + 1 => U e (us e b n)

/-- **Addition.** -/
theorem add (e b : Term) : ∀ (n : Nat) (y s : Term) (r : List Term),
    ∃ s' r', Hd (2 * n) (on (us e b n ⬝ y) (s :: r)) (on (b ⬝ nm e y n) (s' :: r'))
  | 0, _, s, r => ⟨s, r, .refl _⟩
  | n + 1, y, s, r => by
    obtain ⟨s', r', h⟩ := add e b n (J e ⬝ y) (y ⬝ (J e ⬝ y)) (s :: r)
    rw [nm_shift] at h
    exact ⟨s', r', (((U_rule e (us e b n) y).apps (s :: r)).trans h).cast (by omega)⟩

/-- The base that adds `i + 1` in each round. -/
def bs (e : Term) (i : Nat) : Term := us e (q e) i

/-- One round. -/
theorem round (e : Term) (i k : Nat) (s : Term) (r : List Term) : ∃ s' r',
    Hd (6 * k + 8 * i + 4) (on (bs e i ⬝ nm e (bs e i) k) (s :: r)) (on (bs e i ⬝ nm e (bs e i) (k + i + 1)) (s' :: r')) := by
  obtain ⟨s₁, r₁, h1⟩ := add e (q e) i (nm e (bs e i) k) s r
  rw [nm_add] at h1
  have h2 := (turn e (nm e (bs e i) (k + i)) s₁).apps r₁
  obtain ⟨s', r', h3⟩ := pass e (bs e i) e (nm e (bs e i) (k + i)) (k + i) s₁ (_ :: r₁)
  exact ⟨s', r', ((h1.trans h2).trans h3).cast (by omega)⟩

/-- **The rounds**: after `j` of them the number is `(i + 1) j`. -/
theorem rounds (e : Term) (i : Nat) (s : Term) (r : List Term) : ∀ j : Nat, ∃ s' r',
    Hd (j * (3 * ((i + 1) * j) + 5 * i + 1)) (on (bs e i ⬝ bs e i) (s :: r)) (on (bs e i ⬝ nm e (bs e i) ((i + 1) * j)) (s' :: r'))
  | 0 => ⟨s, r, Hd.cast (.refl _) (Nat.zero_mul _).symm⟩
  | j + 1 => by
    obtain ⟨s₁, r₁, h1⟩ := rounds e i s r j
    obtain ⟨s', r', h2⟩ := round e i ((i + 1) * j) s₁ r₁
    rw [show (i + 1) * j + i + 1 = (i + 1) * (j + 1) by rw [Nat.mul_succ]; omega] at h2
    refine ⟨s', r', (h1.trans h2).cast ?_⟩
    have a1 : (i + 1) * (j + 1) = (i + 1) * j + (i + 1) := Nat.mul_succ _ _
    have a2 : j * (3 * (i + 1)) = 3 * ((i + 1) * j) := by
      rw [Nat.mul_comm j, Nat.mul_assoc]
    rw [a1, Nat.add_mul j 1, show 3 * ((i + 1) * j + (i + 1)) + 5 * i + 1 = (3 * ((i + 1) * j) + 5 * i + 1) + 3 * (i + 1) by omega]
    generalize hX : 3 * ((i + 1) * j) + 5 * i + 1 = X
    rw [Nat.mul_add j X, a2]
    omega

/-- **The count**: from `q e (q e) S`, the number `k` at step `3 k² + k`. -/
theorem count (e : Term) (k : Nat) : ∃ s r, Hd (k * (3 * k + 1)) (q e ⬝ q e ⬝ S) (on (q e ⬝ nm e (q e) k) (s :: r)) := by
  obtain ⟨s, r, h⟩ := rounds e 0 S [] k
  rw [show (0 + 1) * k = k by omega] at h
  exact ⟨s, r, h⟩

/-- **The runs never end.** -/
theorem endless (e : Term) (i : Nat) (s : Term) (r : List Term) : Race.Endless (on (bs e i ⬝ bs e i) (s :: r)) := by
  intro j
  obtain ⟨s', r', h⟩ := rounds e i s r (j + 1)
  refine h.iter.2 j (Nat.lt_of_lt_of_le (Nat.lt_succ_self j) ?_)
  exact Nat.le_mul_of_pos_right _ (by omega)

theorem pure_q {e : Term} (he : PureS e) : PureS (q e) := .app (.app .S (.app .S (.app .S .S))) (pure_J he)

theorem pure_start {e : Term} (he : PureS e) : PureS (q e ⬝ q e ⬝ S) := .app (.app (pure_q he) (pure_q he)) .S

theorem seventeen : TransferLoop.sz (q S ⬝ q S ⬝ S) = 17 := rfl

/-- The block table knows already that the term has no head normal form. -/
theorem block : fold (q S ⬝ q S ⬝ S) = 36 := by decide +kernel

/-! ## Two letters and a visitor -/

/-- The visitor `S` climbs, for all codes. -/
theorem climb_S (c c' N B : Term) : ∃ x y z w, Hd 9 (Race.L c (Race.L c' N) ⬝ B ⬝ S) (B ⬝ S ⬝ x ⬝ y ⬝ z ⬝ w) :=
  ⟨_, _, _, _, .of_runH rfl⟩

/-- The visitor `S S` climbs if the outer code is `S S`. -/
theorem climb_SS (c' N B : Term) : ∃ x y z w u, Hd 12 (Race.L (S ⬝ S) (Race.L c' N) ⬝ B ⬝ (S ⬝ S))
    (B ⬝ (S ⬝ S) ⬝ x ⬝ y ⬝ z ⬝ w ⬝ u) := ⟨_, _, _, _, _, .of_runH rfl⟩

open SlotToll
local infixl:70 " ∙ " => LT.app

/-- From `s`, as long as the leaf `a` has not been at the head, the leaf `b` is not at the head. -/
def Quiet (a b : Lf) (s : St) : Prop := ∀ hs s', SlotToll.Run hs s s' → a ∉ hs → s'.1 ≠ b

theorem quiet_step {a b : Lf} {s s₁ : St} (h : stp s = some s₁) (hb : s.1 ≠ b) (hq : s.1 ≠ a → Quiet a b s₁) : Quiet a b s := by
  intro hs s' hr hn
  cases hr with
  | nil _ => exact hb
  | cons h1 h2 =>
    rw [h] at h1; cases h1
    exact hq (fun e => hn (e ▸ List.mem_cons_self ..)) _ _ h2 fun hm => hn (List.mem_cons_of_mem _ hm)

theorem quiet_none {a b : Lf} {s : St} (h : stp s = none) (hb : s.1 ≠ b) : Quiet a b s := by
  intro hs s' hr _
  cases hr with
  | nil _ => exact hb
  | cons h1 _ => rw [h] at h1; cases h1

theorem quiet_at {a b : Lf} {s : St} (h : s.1 = a) (hb : s.1 ≠ b) : Quiet a b s := by
  intro hs s' hr hn
  cases hr with
  | nil _ => exact hb
  | cons _ _ => exact absurd (h ▸ List.mem_cons_self ..) hn

/-- `t` has no leaf `b`. -/
abbrev Fr (b : Lf) (t : LT) : Prop := has (is b) t = false
/-- `t` has the leaf `a` and not the leaf `b`. -/
abbrev Gd (a b : Lf) (t : LT) : Prop := has (is a) t = true ∧ Fr b t

theorem fr_hd {b : Lf} : ∀ {t : LT}, Fr b t → hd t ≠ b
  | .leaf x, h => fun e => by
    have h' : is b x = false := h
    rw [show x = b from e, show is b b = true from decide_eq_true rfl] at h'; cases h'
  | .app f _, h => fr_hd (t := f) (by rw [Fr, has, Bool.or_eq_false_iff] at h; exact h.1)

theorem fr_app {b : Lf} {f x : LT} (hf : Fr b f) (hx : Fr b x) : Fr b (f ∙ x) := by rw [Fr, has, hf, hx]; rfl
theorem gd_right {a b : Lf} {f x : LT} (hf : Fr b f) (hx : Gd a b x) : Gd a b (f ∙ x) := ⟨by rw [has, hx.1, Bool.or_true], fr_app hf hx.2⟩
theorem gd_left {a b : Lf} {f x : LT} (hf : Gd a b f) (hx : Fr b x) : Gd a b (f ∙ x) := ⟨by rw [has, hf.1, Bool.true_or], fr_app hf.2 hx⟩

/-- Three entries with `a`, and no `b` above `β`. -/
theorem quiet_three {a b : Lf} {β : List LT} {hs : List Lf} {s s' : St} (h : SlotToll.Run hs s s') : ∀ W, s.2 = W ++ β → s.1 ≠ b →
    3 ≤ cnt (is a) W → (∀ v ∈ W, Fr b v) → a ∉ hs → s'.1 ≠ b := by
  induction h with
  | nil _ => exact fun _ _ hb _ _ _ => hb
  | @cons s s₁ s₂ hs h1 h2 ih =>
    intro W hW _ hc hf hn
    obtain ⟨l, x, y, z, r, rfl, rfl⟩ := stp_S h1
    obtain ⟨x', y', z', V, rfl⟩ := three (Nat.le_trans hc (cnt_le_length _ W))
    obtain ⟨rfl, rfl, rfl, rfl⟩ : x = x' ∧ y = y' ∧ z = z' ∧ r = V ++ β := by
      simpa only [List.cons_append, List.cons.injEq] using hW
    have hx := hf x (List.mem_cons_self ..)
    have hy := hf y (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hz := hf z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have hb : (st x (z :: (y ∙ z) :: (V ++ β))).1 ≠ b := fr_hd hx
    cases h2 with
    | nil _ => exact hb
    | cons h3 h4 =>
      have ha : is a (hd x) = false := is_false fun e => hn (e ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))
      refine ih (args x ++ z :: (y ∙ z) :: V) (by simp only [st, List.append_assoc, List.cons_append]) hb
        (Nat.le_trans hc (count_step ha y z V)) ?_ fun hm => hn (List.mem_cons_of_mem _ hm)
      intro v hv
      simp only [List.mem_append, List.mem_cons] at hv
      rcases hv with hv | rfl | rfl | hv
      · exact has_args hx v hv
      · exact hz
      · exact fr_app hy hz
      · exact hf v (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hv)))

theorem cnt_gd {a b : Lf} {x : LT} (h : Gd a b x) (W : List LT) : cnt (is a) (x :: W) = cnt (is a) W + 1 := by
  rw [cnt_cons, h.1]; rfl

/-- A term applied to three good entries is quiet, whatever lies below. -/
theorem quiet_app3 {a b : Lf} {t x y z : LT} (ht : Fr b t) (hx : Gd a b x) (hy : Gd a b y) (hz : Gd a b z) (β : List LT) :
    Quiet a b (st t (x :: y :: z :: β)) := fun _ _ h hn =>
  quiet_three (β := β) h (args t ++ [x, y, z]) (by simp only [st, List.append_assoc, List.cons_append, List.nil_append]) (fr_hd ht)
    (by rw [cnt_append, cnt_gd hx, cnt_gd hy, cnt_gd hz]; omega)
    (by
      intro v hv
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with hv | rfl | rfl | rfl
      · exact has_args ht v hv
      · exact hx.2
      · exact hy.2
      · exact hz.2) hn

/-- A good term applied to two good entries is quiet. -/
theorem quiet_good2 {a b : Lf} {t x y : LT} (ht : Gd a b t) (hx : Gd a b x) (hy : Gd a b y) (β : List LT) :
    Quiet a b (st t (x :: y :: β)) := by
  rcases Bool.eq_false_or_eq_true (is a (hd t)) with e | e
  · exact quiet_at (of_decide_eq_true e) (fr_hd ht.2)
  · intro _ _ h hn
    refine quiet_three (β := β) h (args t ++ [x, y]) (by simp only [st, List.append_assoc, List.cons_append, List.nil_append]) (fr_hd ht.2) ?_ ?_ hn
    · have := cnt_args e ht.1
      rw [cnt_append, cnt_gd hx, cnt_gd hy]; omega
    · intro v hv
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with hv | rfl | rfl
      · exact has_args ht.2 v hv
      · exact hx.2
      · exact hy.2

/-- Two entries without `a` at least, then good entries. -/
theorem quiet_two {a b : Lf} {β : List LT} {hs : List Lf} {s s' : St} (h : SlotToll.Run hs s s') : ∀ (E : List LT) (x y : LT),
    s.2 = E ++ x :: y :: β → s.1 ≠ b → (∀ v ∈ E, Fr b v) → 2 ≤ E.length → Gd a b x → Gd a b y → a ∉ hs → s'.1 ≠ b := by
  induction h with
  | nil _ => exact fun _ _ _ _ hb _ _ _ _ _ => hb
  | @cons s s₁ s₂ hs h1 h2 ih =>
    intro E x₀ y₀ e _ hE hl hx₀ hy₀ hn
    obtain ⟨l, x, y, z, r, rfl, rfl⟩ := stp_S h1
    have hn' := fun hm => hn (List.mem_cons_of_mem _ hm)
    match E, hl, hE, e with
    | [x', y'], _, hE, e =>
      obtain ⟨rfl, rfl, rfl, rfl⟩ : x = x' ∧ y = y' ∧ z = x₀ ∧ r = y₀ :: β := by
        simpa only [List.cons_append, List.nil_append, List.cons.injEq] using e
      have hy := hE y (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      exact quiet_app3 (hE x (List.mem_cons_self ..)) hx₀ (gd_right hy hx₀) hy₀ β _ _ h2 hn'
    | x' :: y' :: z' :: E, _, hE, e =>
      obtain ⟨rfl, rfl, rfl, rfl⟩ : x = x' ∧ y = y' ∧ z = z' ∧ r = E ++ x₀ :: y₀ :: β := by
        simpa only [List.cons_append, List.nil_append, List.cons.injEq] using e
      have hx := hE x (List.mem_cons_self ..)
      have hy := hE y (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have hz := hE z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      refine ih (args x ++ z :: (y ∙ z) :: E) x₀ y₀ (by simp only [st, List.append_assoc, List.cons_append]) (fr_hd hx) ?_
        (by simp only [List.length_append, List.length_cons]; omega) hx₀ hy₀ hn'
      intro v hv
      simp only [List.mem_append, List.mem_cons] at hv
      rcases hv with hv | rfl | rfl | hv
      · exact has_args hx v hv
      · exact hz
      · exact fr_app hy hz
      · exact hE v (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hv)))

/-- A handler outside `Sig` on two good entries. -/
theorem quiet_sig {a b : Lf} {β : List LT} : ∀ (t : LT), Fr b t → ¬ Sig t → ∀ {x y : LT}, Gd a b x → Gd a b y →
    Quiet a b (st t (x :: y :: β))
  | .leaf (none, l), _, hS, _, _, _, _ => absurd (.S l) hS
  | .leaf (some _, _), ht, _, _, _, _, _ => quiet_none rfl (fr_hd ht)
  | .app (.leaf (some _, _)) _, ht, _, _, _, _, _ => quiet_none rfl (fr_hd ht)
  | .app (.leaf (none, l)) c, ht, hS, x, y, hx, hy =>
    have hc : Fr b c := by rw [Fr, has, Bool.or_eq_false_iff] at ht; exact ht.2
    quiet_step (s₁ := st c (y :: (x ∙ y) :: β)) rfl (fr_hd ht) fun _ =>
      quiet_sig c hc (fun h => hS (.app l h)) hy (gd_right hx.2 hy)
  | .app (.app f d) c, ht, _, x, y, hx, hy => fun _ _ h hn =>
    quiet_two (β := β) h (args (f ∙ d ∙ c)) x y (rfl) (fr_hd ht) (has_args ht)
      (by simp only [SlotToll.args, List.length_append, List.length_singleton]; omega) hx hy hn

theorem sig_or : ∀ t : LT, Sig t ∨ ¬ Sig t
  | .leaf (none, l) => .inl (.S l)
  | .leaf (some _, _) => .inr fun h => nomatch h
  | .app (.leaf (some _, _)) _ => .inr fun h => nomatch h
  | .app (.app _ _) _ => .inr fun h => nomatch h
  | .app (.leaf (none, l)) t => (sig_or t).imp (.app l) fun h h' => by cases h' with | app _ ht => exact h ht

/-- `A` applied to one or more good entries. -/
inductive Ap (a b : Lf) (A : LT) : LT → Prop
  | one {w : LT} : Gd a b w → Ap a b A (A ∙ w)
  | more {u w : LT} : Ap a b A u → Gd a b w → Ap a b A (u ∙ w)

/-- `B` applied to one or more good entries, the first of them an `Ap` of `A`. -/
inductive Bp (a b : Lf) (A B : LT) : LT → Prop
  | one {w : LT} : Ap a b A w → Gd a b w → Bp a b A B (B ∙ w)
  | more {u w : LT} : Bp a b A B u → Gd a b w → Bp a b A B (u ∙ w)

theorem Ap.good {a b : Lf} {A u : LT} (hA : Fr b A) (h : Ap a b A u) : Gd a b u := by
  induction h with
  | one hw => exact gd_right hA hw
  | more _ hw ih => exact gd_right ih.2 hw

theorem Bp.good {a b : Lf} {A B u : LT} (hB : Fr b B) (h : Bp a b A B u) : Gd a b u := by
  induction h with
  | one _ hw => exact gd_right hB hw
  | more _ hw ih => exact gd_right ih.2 hw

section
variable {a b : Lf} {l₁ l₂ l₃ l₄ : Nat} {c c' N g : LT}

/-- The rest `L c' N g` with a good argument. -/
theorem quiet_A (hA : Fr b (Lt l₁ l₂ l₃ l₄ c' N ∙ g)) {w : LT} (hw : Gd a b w) (β : List LT) :
    Quiet a b (st (Lt l₁ l₂ l₃ l₄ c' N ∙ g) (w :: β)) := by
  have hr := hA
  simp only [Lt, Fr, has, Bool.or_eq_false_iff] at hr
  obtain ⟨⟨h1, ⟨h2, ⟨h3, h4⟩, hc⟩, hN'⟩, hg⟩ := hr
  have ne : ∀ {l : Nat}, is b (none, l) = false → ((none, l) : Lf) ≠ b := fun h e => by
    rw [e, show is b b = true from decide_eq_true rfl] at h; cases h
  refine quiet_step (s₁ := st (.leaf (none, l₂) ∙ (.leaf (none, l₃) ∙ .leaf (none, l₄) ∙ c') ∙ N) (w :: (g ∙ w) :: β)) rfl (ne h1) fun _ => ?_
  refine quiet_step (s₁ := st (.leaf (none, l₃) ∙ .leaf (none, l₄) ∙ c') (w :: (N ∙ w) :: (g ∙ w) :: β)) rfl (ne h2) fun _ => ?_
  refine quiet_step (s₁ := st (.leaf (none, l₄)) (w :: (c' ∙ w) :: (N ∙ w) :: (g ∙ w) :: β)) rfl (ne h3) fun _ => ?_
  refine quiet_step (s₁ := st w ((N ∙ w) :: (c' ∙ w ∙ (N ∙ w)) :: (g ∙ w) :: β)) rfl (ne h4) fun _ => ?_
  have k1 : Gd a b (N ∙ w) := gd_right hN' hw
  exact quiet_app3 hw.2 k1 (gd_right (fr_app hc hw.2) k1) (gd_right hg hw) β

theorem quiet_Ap (hA : Fr b (Lt l₁ l₂ l₃ l₄ c' N ∙ g)) {u : LT} (h : Ap a b (Lt l₁ l₂ l₃ l₄ c' N ∙ g) u) :
    ∀ β, Quiet a b (st u β) := by
  induction h with
  | one hw => intro β; rw [st_app]; exact quiet_A hA hw β
  | more _ _ ih => intro β; rw [st_app]; exact ih _

/-- A handler in `Sig` on two terms `Ap`. -/
theorem quiet_AA (hA : Fr b (Lt l₁ l₂ l₃ l₄ c' N ∙ g)) {t : LT} (ht : Sig t) : Fr b t → ∀ {u v : LT},
    Ap a b (Lt l₁ l₂ l₃ l₄ c' N ∙ g) u → Ap a b (Lt l₁ l₂ l₃ l₄ c' N ∙ g) v → ∀ β, Quiet a b (st t (u :: v :: β)) := by
  induction ht with
  | S l =>
    intro hf u v hu _ β
    cases β with
    | nil => exact quiet_none rfl (fr_hd hf)
    | cons z β => exact quiet_step (s₁ := st u (z :: (v ∙ z) :: β)) rfl (fr_hd hf) fun _ => quiet_Ap hA hu _
  | @app l t _ ih =>
    intro hf u v hu hv β
    have hf' : Fr b t := by rw [Fr, has, Bool.or_eq_false_iff] at hf; exact hf.2
    exact quiet_step (s₁ := st t (v :: (u ∙ v) :: β)) rfl (fr_hd hf) fun _ => ih hf' hv (.more hu (hv.good hA)) β

/-- The entry `c g (L c' N g)` with one or more good arguments, the first an `Ap`. -/
theorem quiet_Bp (hc : Fr b c) (hA : Fr b (Lt l₁ l₂ l₃ l₄ c' N ∙ g)) (hAg : Gd a b (Lt l₁ l₂ l₃ l₄ c' N ∙ g))
    (hg : Sig g) {u : LT}
    (h : Bp a b (Lt l₁ l₂ l₃ l₄ c' N ∙ g) (c ∙ g ∙ (Lt l₁ l₂ l₃ l₄ c' N ∙ g)) u) : ∀ β, Quiet a b (st u β) := by
  have hfg : Fr b g := by rw [Fr, has, Bool.or_eq_false_iff] at hA; exact hA.2
  have one : ∀ {w : LT}, Ap a b (Lt l₁ l₂ l₃ l₄ c' N ∙ g) w → Gd a b w → ∀ β,
      Quiet a b (st (c ∙ g) ((Lt l₁ l₂ l₃ l₄ c' N ∙ g) :: w :: β)) := by
    intro w hw hwg β
    rcases Bool.eq_false_or_eq_true (has (is a) (c ∙ g)) with e | e
    · exact quiet_good2 ⟨e, fr_app hc hfg⟩ hAg hwg β
    · rcases sig_or (c ∙ g) with hs | hs
      · cases hs with
        | app l _ =>
          exact quiet_step (s₁ := st g (w :: (Lt l₁ l₂ l₃ l₄ c' N ∙ g ∙ w) :: β)) rfl (fr_hd (t := .leaf (none, l)) hc) fun _ =>
            quiet_AA hA hg hfg hw (.one hwg) β
      · exact quiet_sig _ (fr_app hc hfg) hs hAg hwg
  induction h with
  | one hw hwg => intro β; rw [st_app, st_app]; exact one hw hwg β
  | more _ _ ih => intro β; rw [st_app]; exact ih _

/-- A handler in `Sig` on one term `Ap` and one term `Bp`, in either order. -/
theorem quiet_alt (hc : Fr b c) (hA : Fr b (Lt l₁ l₂ l₃ l₄ c' N ∙ g)) (hAg : Gd a b (Lt l₁ l₂ l₃ l₄ c' N ∙ g))
    (hg : Sig g) {t : LT} (ht : Sig t) : Fr b t → ∀ {u v : LT}, Ap a b (Lt l₁ l₂ l₃ l₄ c' N ∙ g) u →
    Bp a b (Lt l₁ l₂ l₃ l₄ c' N ∙ g) (c ∙ g ∙ (Lt l₁ l₂ l₃ l₄ c' N ∙ g)) v → ∀ β,
    Quiet a b (st t (u :: v :: β)) ∧ Quiet a b (st t (v :: u :: β)) := by
  have hfg : Fr b g := by rw [Fr, has, Bool.or_eq_false_iff] at hA; exact hA.2
  have hB : Fr b (c ∙ g ∙ (Lt l₁ l₂ l₃ l₄ c' N ∙ g)) := fr_app (fr_app hc hfg) hA
  induction ht with
  | S l =>
    intro hf u v hu hv β
    cases β with
    | nil => exact ⟨quiet_none rfl (fr_hd hf), quiet_none rfl (fr_hd hf)⟩
    | cons z β =>
      exact ⟨quiet_step (s₁ := st u (z :: (v ∙ z) :: β)) rfl (fr_hd hf) fun _ => quiet_Ap hA hu _,
        quiet_step (s₁ := st v (z :: (u ∙ z) :: β)) rfl (fr_hd hf) fun _ => quiet_Bp hc hA hAg hg hv _⟩
  | @app l t _ ih =>
    intro hf u v hu hv β
    have hf' : Fr b t := by rw [Fr, has, Bool.or_eq_false_iff] at hf; exact hf.2
    exact ⟨quiet_step (s₁ := st t (v :: (u ∙ v) :: β)) rfl (fr_hd hf) fun _ => (ih hf' (.more hu (hv.good hB)) hv β).2,
      quiet_step (s₁ := st t (u :: (v ∙ u) :: β)) rfl (fr_hd hf) fun _ => (ih hf' hu (.more hv (hu.good hA)) β).1⟩
end

theorem fr_of {b : Lf} : ∀ {t : LT}, b ∉ leaves t → Fr b t
  | .leaf _, h => is_false fun e => h (e ▸ List.mem_singleton.mpr rfl)
  | .app _ _, h => fr_app (fr_of fun hm => h (List.mem_append.mpr (.inl hm))) (fr_of fun hm => h (List.mem_append.mpr (.inr hm)))

/-- **The rest toll.**  Two letters `L c (L c' N)` on the slot `B` and a visitor `g` that is neither `S` nor `S S`: a leaf `b` that is in
neither the letters nor `g` (so it is in `B` or below) is not at the head before every leaf `a` of `N` has been there. -/
theorem rest_toll (k₁ k₂ k₃ k₄ l₁ l₂ l₃ l₄ : Nat) (c c' N B g : LT) (ρ : List LT) (h1 : ∀ l, g ≠ .leaf (none, l))
    (h2 : ∀ l l', g ≠ .leaf (none, l) ∙ .leaf (none, l')) {a b : Lf} (ha : a ∈ leaves N)
    (hb : b ∉ leaves (Lt k₁ k₂ k₃ k₄ c (Lt l₁ l₂ l₃ l₄ c' N))) (hbg : b ∉ leaves g) {hs : List Lf} {s : St}
    (h : SlotToll.Run hs (st (Lt k₁ k₂ k₃ k₄ c (Lt l₁ l₂ l₃ l₄ c' N)) (B :: g :: ρ)) s) (hn : a ∉ hs) : s.1 ≠ b := by
  have hf := fr_of hb
  have hfg := fr_of hbg
  have hf' := hf
  rw [Lt] at hf'
  simp only [Fr, has, Bool.or_eq_false_iff] at hf'
  obtain ⟨e1, ⟨e2, ⟨e3, e4⟩, hc⟩, hr⟩ := hf'
  have ne : ∀ {l : Nat}, is b (none, l) = false → ((none, l) : Lf) ≠ b := fun h e => by
    rw [e, show is b b = true from decide_eq_true rfl] at h; cases h
  have hA : Fr b (Lt l₁ l₂ l₃ l₄ c' N ∙ g) := fr_app hr hfg
  have hN := has_is ha
  have hAg : Gd a b (Lt l₁ l₂ l₃ l₄ c' N ∙ g) := ⟨by simp only [Lt, has, hN, Bool.or_true, Bool.true_or], hA⟩
  have hBg : Gd a b (c ∙ g ∙ (Lt l₁ l₂ l₃ l₄ c' N ∙ g)) := gd_right (fr_app hc hfg) hAg
  have key : Quiet a b (after c (Lt l₁ l₂ l₃ l₄ c' N) B g ρ) := by
    rcases Bool.eq_false_or_eq_true (has (is a) g) with e | e
    · exact quiet_good2 ⟨e, hfg⟩ hAg hBg _
    · rcases sig_or g with hs | hs
      · cases hs with
        | S l => exact absurd rfl (h1 l)
        | @app l t ht =>
          cases ht with
          | S l' => exact absurd rfl (h2 l l')
          | @app l' t ht =>
            have f1 := hfg
            simp only [Fr, has, Bool.or_eq_false_iff] at f1
            refine quiet_step (s₁ := st (.leaf (none, l') ∙ t) (_ :: (_ ∙ _) :: _)) rfl (ne f1.1) fun _ => ?_
            refine quiet_step (s₁ := st t (_ :: (_ ∙ _) :: _)) rfl (ne f1.2.1) fun _ => ?_
            exact (quiet_alt hc hA hAg (.app l (.app l' ht)) ht f1.2.2 (.one hBg) (.one (.one hBg) (gd_right hA hBg)) _).1
      · exact quiet_sig g hfg hs hAg hBg
  have start : Quiet a b (st (Lt k₁ k₂ k₃ k₄ c (Lt l₁ l₂ l₃ l₄ c' N)) (B :: g :: ρ)) :=
    quiet_step (s₁ := st (.leaf (none, k₂) ∙ (.leaf (none, k₃) ∙ .leaf (none, k₄) ∙ c) ∙ Lt l₁ l₂ l₃ l₄ c' N) (g :: (B ∙ g) :: ρ)) rfl (ne e1)
      fun _ => quiet_step (s₁ := st (.leaf (none, k₃) ∙ .leaf (none, k₄) ∙ c) (g :: (Lt l₁ l₂ l₃ l₄ c' N ∙ g) :: (B ∙ g) :: ρ)) rfl (ne e2)
      fun _ => quiet_step (s₁ := st (.leaf (none, k₄)) (g :: (c ∙ g) :: (Lt l₁ l₂ l₃ l₄ c' N ∙ g) :: (B ∙ g) :: ρ)) rfl (ne e3)
      fun _ => quiet_step (s₁ := after c (Lt l₁ l₂ l₃ l₄ c' N) B g ρ) rfl (ne e4) fun _ => key
  exact start _ _ h hn

/-- **Only `S` and `S S` climb** a number whose rest is unknown: with the unknowns `n` for the rest and `m` in the slot, and any other
visitor without `m`, the unknown `m` does not come to the head. -/
theorem only_two (k₁ k₂ k₃ k₄ l₁ l₂ l₃ l₄ i n m : Nat) (c c' B g : LT) (ρ : List LT) (h1 : ∀ l, g ≠ .leaf (none, l))
    (h2 : ∀ l l', g ≠ .leaf (none, l) ∙ .leaf (none, l'))
    (hb : ∀ l, (some m, l) ∉ leaves (Lt k₁ k₂ k₃ k₄ c (Lt l₁ l₂ l₃ l₄ c' (.leaf (some n, i))))) (hbg : ∀ l, (some m, l) ∉ leaves g) :
    ¬ ∃ hs s, SlotToll.Run hs (st (Lt k₁ k₂ k₃ k₄ c (Lt l₁ l₂ l₃ l₄ c' (.leaf (some n, i)))) (B :: g :: ρ)) s ∧ s.1.1 = some m := by
  rintro ⟨hs, s, h, e⟩
  refine rest_toll k₁ k₂ k₃ k₄ l₁ l₂ l₃ l₄ c c' (.leaf (some n, i)) B g ρ h1 h2 (a := (some n, i)) (b := (some m, s.1.2))
    (List.mem_singleton.mpr rfl) (hb _) (hbg _) h (fun hm => ?_) (Prod.ext e rfl)
  have := h.heads _ hm
  cases this

end SelfCount
