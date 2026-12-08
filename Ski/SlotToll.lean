import Ski.Race
open Term HnfS

/-!
# What a visitor pays to pass a slot (UNIV-P4-FEEDBACK §97, §100)

Notes: `notes/UNIV-P4-FEEDBACK.md` §97 and §100 (hand proofs by a reviewer, 2026-12-08).

**Setting.**  Head reduction on a stack, for terms whose leaves carry labels (`LT`): a leaf is `S` or an unknown `n`, with a label
that its copies keep.  `Run hs s s'`: head steps lead from the state `s` to `s'`, and `hs` lists the head leaves of the states
before `s'`.  An unknown at the head ends a run.  "A copy of the leaf `q` has been at the head" is `q ∈ hs`.  For terms over `S`,
`K`, `I` these are the runs `Hd` through heads `S` (`Run.toHd`, `lift`).

**The count law** (`count_step`, `blocked`).  Mark any leaves.  As long as no marked leaf comes to the head, the number of
stack entries with a marked leaf does not fall; so three such entries block everything below them.

**The slot toll.**  The letter `L c N` on the slot `B` and the visitor `g` leads to `g (N g) (c g (N g)) (B g) ⋯` (`letter`).
* `toll`: for all terms, the entry `B g` is untouched as long as some leaf of `g` has not been at the head.
* `price`, `price_letter`: so it is not taken before as many head steps as `g` has leaves (for terms over `S`, `K`, `I`).
* `exit_toll`: what lies below `B g` is untouched until every leaf of `N`, or every leaf of `B`, has been at the head.

**Other letters.**  For a handler `t` without marks and marked `a₁`, `a₂`, the entry after `t a₁ a₂` is reached before a marked leaf
comes to the head iff `t` is one of `S`, `S S`, `S (S S)`, … (`sig_blocks`, `sig_takes`).  So the toll depends on the letter: with
the slot in first or second place a visitor can pass it and carry any `D` that is never run (`free_first`, `free_second`).

**Descent to a base.**
* `sealed_unknown`: if every `x` in a term lies in some `S z ·`, or in the slot of a letter `L c M ·` with `z` in `M` and no `h` in it,
  and the run brings `x` to the head, then the first argument of `x` does not contain `h`.  (The run has then met neither `z` nor
  `h`, since an unknown at the head ends it.)
* `handed`, `opaque_probe`: a rest is itself an opaque argument.  If a visitor gets through `j` letters and through `j + 1` letters
  to the base `S z`, the entry with which it arrives after `j` letters does not bring `x` to the head on unknown arguments; their
  number may be at most two more than that of the entries below it.  `handed` is the same for any `T` in place of the base that hands the head to
  its first argument.

**What this is not.**  No machine is excluded by this file.  The toll asks that the data of a visitor be run in full at every
slot it passes; a number may be run while other copies of it stay whole, and the price is a factor, no obstacle to
computing.  `sealed_unknown` and `opaque_probe` are about unknowns: fetching an entry with the help of known terms is open, and a
visitor chosen for a given `j` can do it.  Nothing is said about letters that are not treated above, about a round machine, or about
universality.
-/

namespace SlotToll
open S10 ParityReader ParityStack SteeredLoop

/-! ## Labelled terms and head runs on a stack -/

/-- A leaf: `none` is the combinator `S`, `some n` the unknown `n`; the second component is a label. -/
abbrev Lf := Option Nat × Nat

/-- Terms with labelled leaves. -/
inductive LT
  | leaf (q : Lf)
  | app (f a : LT)
  deriving DecidableEq

local infixl:70 " ∙ " => LT.app

/-- The head leaf. -/
def hd : LT → Lf
  | .leaf q => q
  | .app f _ => hd f

/-- The arguments of the head leaf. -/
def args : LT → List LT
  | .leaf _ => []
  | .app f a => args f ++ [a]

/-- A state: the head leaf and the stack of its arguments. -/
abbrev St := Lf × List LT

/-- The state of the term `t` applied to the list `r`. -/
def st (t : LT) (r : List LT) : St := (hd t, args t ++ r)

/-- The head step `S x y z ⋯ → x z (y z) ⋯`.  The copies of `z` keep their labels; an unknown at the head has no step. -/
def stp : St → Option St
  | ((none, _), x :: y :: z :: r) => some (st x (z :: (y ∙ z) :: r))
  | _ => none

/-- `Run hs s s'`: head steps lead from `s` to `s'`, and `hs` lists the head leaves of the states before `s'`, `s` included. -/
inductive Run : List Lf → St → St → Prop
  | nil (s : St) : Run [] s s
  | cons {s s₁ s₂ : St} {hs : List Lf} : stp s = some s₁ → Run hs s₁ s₂ → Run (s.1 :: hs) s s₂

theorem st_app (f a : LT) (r : List LT) : st (f ∙ a) r = st f (a :: r) := by
  simp only [st, hd, args, List.append_assoc, List.singleton_append]

theorem Run.trans {hs gs : List Lf} {a b c : St} (h : Run hs a b) (h' : Run gs b c) : Run (hs ++ gs) a c := by
  induction h with
  | nil _ => exact h'
  | cons h1 _ ih => exact .cons h1 (ih h')

/-- Only `S` is ever contracted. -/
theorem stp_S {s s' : St} (h : stp s = some s') : ∃ l x y z r, s = ((none, l), x :: y :: z :: r) ∧ s' = st x (z :: (y ∙ z) :: r) := by
  obtain ⟨⟨a, l⟩, w⟩ := s
  cases a with
  | some n => cases w <;> cases h
  | none =>
    match w, h with
    | x :: y :: z :: r, h => exact ⟨l, x, y, z, r, rfl, (Option.some.inj h).symm⟩

theorem Run.heads {hs : List Lf} {s s' : St} (h : Run hs s s') : ∀ q ∈ hs, q.1 = none := by
  induction h with
  | nil _ => exact fun _ h => absurd h List.not_mem_nil
  | cons h1 _ ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · obtain ⟨l, x, y, z, r, rfl, _⟩ := stp_S h1; rfl
    · exact ih q hq

/-- A state with an unknown at the head is the end of its run. -/
theorem Run.stuck {hs : List Lf} {s s' : St} (h : Run hs s s') {n : Nat} (hn : s.1.1 = some n) : hs = [] ∧ s' = s := by
  cases h with
  | nil _ => exact ⟨rfl, rfl⟩
  | cons h1 _ => obtain ⟨l, x, y, z, r, rfl, _⟩ := stp_S h1; cases hn

/-- Two runs from one state: the one that ends with an unknown at the head goes at least as far. -/
theorem Run.rest {hs gs : List Lf} {a b c : St} (h : Run hs a b) (h' : Run gs a c) {n : Nat} (hn : c.1.1 = some n) :
    ∃ ks, gs = hs ++ ks ∧ Run ks b c := by
  induction h generalizing gs with
  | nil _ => exact ⟨gs, rfl, h'⟩
  | cons h1 _ ih =>
    cases h' with
    | nil _ => obtain ⟨l, x, y, z, r, rfl, _⟩ := stp_S h1; cases hn
    | cons h2 h3 =>
      rw [h1] at h2; cases h2
      obtain ⟨ks, e, hk⟩ := ih h3
      exact ⟨ks, by rw [e]; rfl, hk⟩

/-! ## The count law -/

/-- Some leaf of the term is marked. -/
def has (p : Lf → Bool) : LT → Bool
  | .leaf q => p q
  | .app f a => has p f || has p a

/-- The number of entries with a marked leaf. -/
def cnt (p : Lf → Bool) (W : List LT) : Nat := W.countP (has p)

theorem cnt_nil (p : Lf → Bool) : cnt p [] = 0 := rfl

theorem cnt_cons (p : Lf → Bool) (x : LT) (W : List LT) : cnt p (x :: W) = cnt p W + (has p x).toNat := by
  unfold cnt
  cases h : has p x
  · rw [List.countP_cons_of_neg (by rw [h]; exact Bool.false_ne_true)]; rfl
  · rw [List.countP_cons_of_pos h]; rfl

theorem cnt_append (p : Lf → Bool) : ∀ V W, cnt p (V ++ W) = cnt p V + cnt p W
  | [], W => by rw [List.nil_append, cnt_nil, Nat.zero_add]
  | x :: V, W => by rw [List.cons_append, cnt_cons, cnt_cons, cnt_append p V W]; omega

theorem cnt_le_length (p : Lf → Bool) : ∀ W, cnt p W ≤ W.length
  | [] => Nat.le_refl _
  | x :: W => by
    have := cnt_le_length p W
    rw [cnt_cons, List.length_cons]
    cases has p x <;> simp only [Bool.toNat] <;> simp <;> omega

/-- A marked term whose head leaf is not marked has a marked argument. -/
theorem cnt_args {p : Lf → Bool} : ∀ {t : LT}, p (hd t) = false → has p t = true → 1 ≤ cnt p (args t)
  | .leaf q, h, h' => absurd (h.symm.trans (show p q = true from h')) Bool.false_ne_true
  | .app f a, h, h' => by
    rw [args, cnt_append, cnt_cons, cnt_nil]
    cases hf : has p f with
    | true => have := cnt_args (t := f) h hf; omega
    | false =>
      have : has p a = true := by rw [has, hf, Bool.false_or] at h'; exact h'
      rw [this]; simp

/-- **The count law, one step.**  If the new head leaf is not marked, the number of marked entries does not fall. -/
theorem count_step {p : Lf → Bool} {x : LT} (h : p (hd x) = false) (y z : LT) (W : List LT) :
    cnt p (x :: y :: z :: W) ≤ cnt p (args x ++ z :: (y ∙ z) :: W) := by
  rw [cnt_append, cnt_cons, cnt_cons, cnt_cons, cnt_cons, cnt_cons, has]
  cases hx : has p x with
  | false => cases has p y <;> cases has p z <;> simp [Bool.toNat] <;> omega
  | true =>
    have := cnt_args h hx
    cases has p y <;> cases has p z <;> simp [Bool.toNat] <;> omega

theorem three {W : List LT} (h : 3 ≤ W.length) : ∃ x y z V, W = x :: y :: z :: V :=
  match W, h with
  | x :: y :: z :: V, _ => ⟨x, y, z, V, rfl⟩

theorem has_args {p : Lf → Bool} : ∀ {t : LT}, has p t = false → ∀ v ∈ args t, has p v = false
  | .leaf _, _, _, h => absurd h List.not_mem_nil
  | .app f a, h, v, hv => by
    rw [has, Bool.or_eq_false_iff] at h
    rw [args, List.mem_append, List.mem_singleton] at hv
    rcases hv with hv | rfl
    · exact has_args h.1 v hv
    · exact h.2

/-- **The count law.**  Three marked entries block everything below them: as long as no marked leaf has been at the head, the
stack below is untouched; and what is above it stays free of any other mark `g` it was free of. -/
theorem blocked {p : Lf → Bool} {β : List LT} {hs : List Lf} {s s' : St} (h : Run hs s s') :
    ∀ W, s.2 = W ++ β → 3 ≤ cnt p W → (∀ q ∈ hs, p q = false) → ∃ W', s'.2 = W' ++ β ∧
      (hs ≠ [] → 2 ≤ W'.length) ∧ ∀ g, (∀ v ∈ W, has g v = false) → ∀ v ∈ W', has g v = false := by
  induction h with
  | nil _ => exact fun W hW _ _ => ⟨W, hW, fun h => absurd rfl h, fun _ h => h⟩
  | @cons s s₁ s₂ hs h1 h2 ih =>
    intro W hW hc hp
    obtain ⟨l, x, y, z, r, rfl, rfl⟩ := stp_S h1
    obtain ⟨x', y', z', V, rfl⟩ := three (Nat.le_trans hc (cnt_le_length p W))
    obtain ⟨rfl, rfl, rfl, rfl⟩ : x = x' ∧ y = y' ∧ z = z' ∧ r = V ++ β := by
      simpa only [List.cons_append, List.cons.injEq] using hW
    have e : (st x (z :: (y ∙ z) :: (V ++ β))).2 = (args x ++ z :: (y ∙ z) :: V) ++ β := by
      simp only [st, List.append_assoc, List.cons_append]
    have free : ∀ g, (∀ v ∈ x :: y :: z :: V, has g v = false) → ∀ v ∈ args x ++ z :: (y ∙ z) :: V, has g v = false := by
      intro g hg v hv
      have hy := hg y (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have hz := hg z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      simp only [List.mem_append, List.mem_cons] at hv
      rcases hv with hv | rfl | rfl | hv
      · exact has_args (hg x (List.mem_cons_self ..)) v hv
      · exact hz
      · rw [has, hy, hz]; rfl
      · exact hg v (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hv)))
    cases h2 with
    | nil _ => exact ⟨_, e, fun _ => by simp only [List.length_append, List.length_cons]; omega, free⟩
    | cons h3 h4 =>
      have hx : p (hd x) = false := hp _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      obtain ⟨W', hW', hl, hf⟩ := ih _ e (Nat.le_trans hc (count_step hx y z V)) fun q hq => hp q (List.mem_cons_of_mem _ hq)
      exact ⟨W', hW', fun _ => hl (List.cons_ne_nil _ _), fun g hg => hf g (free g hg)⟩

/-! ## The slot toll -/

/-- The leaves of a term, with their labels. -/
def leaves : LT → List Lf
  | .leaf q => [q]
  | .app f a => leaves f ++ leaves a

/-- The mark of one leaf. -/
def is (q : Lf) : Lf → Bool := fun x => decide (x = q)

theorem has_is {q : Lf} : ∀ {t : LT}, q ∈ leaves t → has (is q) t = true
  | .leaf x, h => by rw [leaves, List.mem_singleton] at h; subst h; exact decide_eq_true rfl
  | .app f a, h => by
    rw [leaves, List.mem_append] at h
    rw [has]
    rcases h with h | h
    · rw [has_is h, Bool.true_or]
    · rw [has_is h, Bool.or_true]

theorem is_false {q x : Lf} (h : x ≠ q) : is q x = false := decide_eq_false h

/-- The state to which the letter `L c N` leads on the slot `B` and the visitor `g`. -/
def after (c N B g : LT) (ρ : List LT) : St := st g ((N ∙ g) :: (c ∙ g ∙ (N ∙ g)) :: (B ∙ g) :: ρ)

/-- A labelled letter `S (S (S S c) N)`. -/
def Lt (l₁ l₂ l₃ l₄ : Nat) (c N : LT) : LT :=
  .leaf (none, l₁) ∙ (.leaf (none, l₂) ∙ (.leaf (none, l₃) ∙ .leaf (none, l₄) ∙ c) ∙ N)

theorem one (l : Nat) (x y z : LT) (r : List LT) : Run [(none, l)] ((none, l), x :: y :: z :: r) (st x (z :: (y ∙ z) :: r)) :=
  .cons (s := ((none, l), x :: y :: z :: r)) rfl (.nil _)

theorem letter (l₁ l₂ l₃ l₄ : Nat) (c N B g : LT) (ρ : List LT) :
    Run [(none, l₁), (none, l₂), (none, l₃), (none, l₄)] (st (Lt l₁ l₂ l₃ l₄ c N) (B :: g :: ρ)) (after c N B g ρ) :=
  (one l₁ (.leaf (none, l₂) ∙ (.leaf (none, l₃) ∙ .leaf (none, l₄) ∙ c) ∙ N) B g ρ).trans
    ((one l₂ (.leaf (none, l₃) ∙ .leaf (none, l₄) ∙ c) N g ((B ∙ g) :: ρ)).trans
      ((one l₃ (.leaf (none, l₄)) c g ((N ∙ g) :: (B ∙ g) :: ρ)).trans (one l₄ g (c ∙ g) (N ∙ g) ((B ∙ g) :: ρ))))

/-- **The slot toll.**  As long as some leaf `q` of the visitor `g` has not been at the head, the slot `B g` is untouched. -/
theorem toll (c N B g : LT) (ρ : List LT) {q : Lf} (hq : q ∈ leaves g) {hs : List Lf} {s : St}
    (h : Run hs (after c N B g ρ) s) (hn : q ∉ hs) : ∃ W, s.2 = W ++ (B ∙ g) :: ρ := by
  have e : (after c N B g ρ).2 = (args g ++ [N ∙ g, c ∙ g ∙ (N ∙ g)]) ++ (B ∙ g) :: ρ := by
    simp only [after, st, List.append_assoc, List.cons_append, List.nil_append]
  cases h with
  | nil _ => exact ⟨_, e⟩
  | @cons _ s₁ _ hs h1 h2 =>
    have hg : is q (hd g) = false := is_false fun h => hn (h ▸ List.mem_cons_self ..)
    have hm := has_is hq
    have hc : 3 ≤ cnt (is q) (args g ++ [N ∙ g, c ∙ g ∙ (N ∙ g)]) := by
      have := cnt_args hg hm
      rw [cnt_append, cnt_cons, cnt_cons, cnt_nil]
      simp only [has, hm, Bool.or_true, Bool.toNat_true]
      omega
    obtain ⟨W, hW, _, _⟩ := blocked (.cons h1 h2) _ e hc fun x hx => is_false fun h => hn (h ▸ hx)
    exact ⟨W, hW⟩

/-- **The exit toll.**  What lies below the slot is untouched until every leaf of `N`, or every leaf of `B`, has been at the
head (and every leaf of `g`, by `toll`). -/
theorem exit_toll (c N B g : LT) (ρ : List LT) {a b : Lf} (ha : a ∈ leaves N) (hb : b ∈ leaves B) {hs : List Lf} {s : St}
    (h : Run hs (after c N B g ρ) s) (hna : a ∉ hs) (hnb : b ∉ hs) : ∃ W, s.2 = W ++ ρ := by
  let p : Lf → Bool := fun x => is a x || is b x
  have hor : ∀ {q : Lf}, (∀ x, is q x = true → p x = true) → ∀ {t : LT}, has (is q) t = true → has p t = true := by
    intro q hq t
    induction t with
    | leaf x => exact hq x
    | app f y ihf ihy =>
      intro h
      rw [has, Bool.or_eq_true] at h ⊢
      exact h.imp ihf ihy
  have hN : has p N = true := hor (fun x h => by show (is a x || is b x) = true; rw [h, Bool.true_or]) (has_is ha)
  have hB : has p B = true := hor (fun x h => by show (is a x || is b x) = true; rw [h, Bool.or_true]) (has_is hb)
  have hc : 3 ≤ cnt p (args g ++ [N ∙ g, c ∙ g ∙ (N ∙ g), B ∙ g]) := by
    rw [cnt_append, cnt_cons, cnt_cons, cnt_cons, cnt_nil]
    simp only [has, hN, hB, Bool.or_true, Bool.true_or, Bool.toNat_true]
    omega
  have e : (after c N B g ρ).2 = (args g ++ [N ∙ g, c ∙ g ∙ (N ∙ g), B ∙ g]) ++ ρ := by
    simp only [after, st, List.append_assoc, List.cons_append, List.nil_append]
  have hp : ∀ x ∈ hs, p x = false := fun x hx => by
    have h1 : is a x = false := is_false fun h => hna (h ▸ hx)
    have h2 : is b x = false := is_false fun h => hnb (h ▸ hx)
    show (is a x || is b x) = false
    rw [h1, h2]; rfl
  obtain ⟨W, hW, _, _⟩ := blocked h _ e hc hp
  exact ⟨W, hW⟩

/-! ## The same for terms, and the price -/

/-- Forget the labels; the unknowns `0` and `1, 2, …` become `K` and `I`, which never act in the runs considered. -/
def er : LT → Term
  | .leaf (none, _) => S
  | .leaf (some 0, _) => K
  | .leaf (some (_ + 1), _) => I
  | .app f a => er f ⬝ er a

/-- The term of a state. -/
def tm (s : St) : Term := on (er (.leaf s.1)) (s.2.map er)

theorem tm_st : ∀ (t : LT) (r : List LT), tm (st t r) = on (er t) (r.map er)
  | .leaf _, _ => rfl
  | .app f a, r => by rw [st_app, tm_st f]; rfl

theorem stp_tm {s s' : St} (h : stp s = some s') : Hd 1 (tm s) (tm s') := by
  obtain ⟨l, x, y, z, r, rfl, rfl⟩ := stp_S h
  rw [tm_st]
  have h1 : Hd 1 (S ⬝ er x ⬝ er y ⬝ er z) (er x ⬝ er z ⬝ (er y ⬝ er z)) := .of_runH rfl
  exact h1.apps (r.map er)

/-- A labelled run is a head run of the term. -/
theorem Run.toHd {hs : List Lf} {s s' : St} (h : Run hs s s') : Hd hs.length (tm s) (tm s') := by
  induction h with
  | nil _ => exact .refl _
  | cons h1 _ ih => exact ((stp_tm h1).trans ih).cast (by rw [List.length_cons]; omega)

/-- Every head run through heads `S` is the image of a labelled run. -/
theorem lift {n : Nat} {a b : Term} (h : Hd n a b) : ∀ s, tm s = a → ∃ hs s', hs.length = n ∧ Run hs s s' ∧ tm s' = b := by
  induction h with
  | refl _ => exact fun s e => ⟨[], s, rfl, .nil s, e⟩
  | @step n a a₁ b h1 h2 _ ih =>
    rintro ⟨⟨q, l⟩, w⟩ rfl
    match q, w, h1, h2 with
    | none, [], h1, _ => cases h1
    | none, [_], h1, _ => cases h1
    | none, [_, _], h1, _ => cases h1
    | none, x :: y :: z :: r, h1, _ =>
      have h3 : stp ((none, l), x :: y :: z :: r) = some (st x (z :: (y ∙ z) :: r)) := rfl
      obtain ⟨hs, s', e, hr, hb⟩ := ih (st x (z :: (y ∙ z) :: r)) (by
        have h4 := (stp_tm h3).iter.1
        simp only [_root_.iter, h1, Option.bind_some, Option.some.injEq] at h4
        exact h4.symm)
      exact ⟨_ :: hs, s', by rw [List.length_cons, e], .cons h3 hr, hb⟩
    | some 0, w, _, h2 => exact absurd (hdK_of_hdS h2) (by rw [show tm ((some 0, l), w) = on K (w.map er) from rfl, hdK_foldl _ rfl]; exact Bool.noConfusion)
    | some (_ + 1), w, _, h2 =>
      have : ∀ (w : List Term) (t : Term), hdS t = false → hdS (on t w) = false := by
        intro w
        induction w with
        | nil => exact fun _ h => h
        | cons a w ih => exact fun t h => ih (t ⬝ a) h
      rw [show tm ((some (_ + 1), l), w) = on I (w.map er) from rfl, this _ I rfl] at h2
      cases h2

/-- Label the leaves of a term from left to right by `k, k + 1, …`. -/
def lab (k : Nat) : Term → LT
  | .S => .leaf (none, k)
  | .K => .leaf (some 0, k)
  | .I => .leaf (some 1, k)
  | .app f a => lab k f ∙ lab (k + TransferLoop.sz f) a

theorem er_lab : ∀ (t : Term) (k : Nat), er (lab k t) = t
  | .S, _ => rfl
  | .K, _ => rfl
  | .I, _ => rfl
  | .app f a, k => by rw [lab, er, er_lab f, er_lab a]

theorem lab_leaves : ∀ (t : Term) (k i : Nat), k ≤ i → i < k + TransferLoop.sz t → ∃ a, (a, i) ∈ leaves (lab k t)
  | .S, k, i, h, h' => ⟨none, by rw [show i = k by simp only [TransferLoop.sz] at h'; omega]; exact List.mem_singleton.mpr rfl⟩
  | .K, k, i, h, h' => ⟨some 0, by rw [show i = k by simp only [TransferLoop.sz] at h'; omega]; exact List.mem_singleton.mpr rfl⟩
  | .I, k, i, h, h' => ⟨some 1, by rw [show i = k by simp only [TransferLoop.sz] at h'; omega]; exact List.mem_singleton.mpr rfl⟩
  | .app f a, k, i, h, h' => by
    simp only [TransferLoop.sz] at h'
    rcases Nat.lt_or_ge i (k + TransferLoop.sz f) with hi | hi
    · obtain ⟨b, hb⟩ := lab_leaves f k i h hi
      exact ⟨b, List.mem_append.mpr (.inl hb)⟩
    · obtain ⟨b, hb⟩ := lab_leaves a (k + TransferLoop.sz f) i hi (by omega)
      exact ⟨b, List.mem_append.mpr (.inr hb)⟩

/-- A list that contains `0, …, k - 1` has at least `k` entries. -/
theorem cover : ∀ (k : Nat) (l : List Nat), (∀ i, i < k → i ∈ l) → k ≤ l.length
  | 0, _, _ => Nat.zero_le _
  | k + 1, l, h => by
    have h1 := cover k (l.filter (· != k)) fun i hi =>
      List.mem_filter.mpr ⟨h i (Nat.lt_succ_of_lt hi), bne_iff_ne.mpr (Nat.ne_of_lt hi)⟩
    have h2 : ∀ l : List Nat, k ∈ l → (l.filter (· != k)).length < l.length := by
      intro l
      induction l with
      | nil => exact fun h => absurd h List.not_mem_nil
      | cons a l ih =>
        intro hk
        rw [List.filter_cons]
        have h3 := List.length_filter_le (· != k) l
        split
        · rename_i ha
          rcases List.mem_cons.mp hk with rfl | hk
          · exact absurd rfl (bne_iff_ne.mp ha)
          · exact Nat.succ_lt_succ (ih hk)
        · exact Nat.lt_succ_of_le h3
    exact Nat.lt_of_le_of_lt h1 (h2 l (h k (Nat.lt_succ_self k)))

/-- **The price of a slot**, counted from the state to which the letter leads: the slot `B g` is not taken before as many head
steps as `g` has leaves. -/
theorem price (c N B g : Term) (ρ : List Term) {m : Nat} {v : Term}
    (h : Hd m (on (g ⬝ (N ⬝ g) ⬝ (c ⬝ g ⬝ (N ⬝ g)) ⬝ (B ⬝ g)) ρ) v) (hv : ∀ u, v ≠ on (u ⬝ (B ⬝ g)) ρ) :
    TransferLoop.sz g ≤ m := by
  have em : ∀ ρ : List Term, (ρ.map (lab 0)).map er = ρ := by
    intro ρ
    induction ρ with
    | nil => rfl
    | cons a ρ ih => rw [List.map_cons, List.map_cons, er_lab, ih]
  obtain ⟨hs, s, e, hr, rfl⟩ := lift h (after (lab 0 c) (lab 0 N) (lab 0 B) (lab 0 g) (ρ.map (lab 0))) (by
    rw [after, tm_st]
    simp only [List.map_cons, er, er_lab, em, List.foldl_cons])
  have h1 : ∀ i, i < TransferLoop.sz g → i ∈ hs.map Prod.snd := by
    intro i hi
    obtain ⟨a, ha⟩ := lab_leaves g 0 i (Nat.zero_le i) (by omega)
    by_cases hm : (a, i) ∈ hs
    · exact List.mem_map.mpr ⟨_, hm, rfl⟩
    · obtain ⟨W, hW⟩ := toll _ _ _ _ _ ha hr hm
      refine absurd ?_ (hv (on (er (.leaf s.1)) (W.map er)))
      rw [tm, hW, List.map_append, List.map_cons, em, er, er_lab, er_lab]
      exact List.foldl_append ..
  have := cover _ _ h1
  rw [List.length_map, e] at this
  exact this

theorem cut {n m : Nat} {a b c : Term} (h : Hd n a b) (h' : Hd (n + m) a c) : Hd m b c := by
  induction h with
  | refl _ => exact h'.cast (Nat.zero_add m)
  | @step n a a₁ b h1 _ _ ih =>
    rw [Nat.succ_add] at h'
    cases h' with
    | step h2 _ h3 => rw [h1] at h2; cases h2; exact ih h3

/-- **The price of a slot, from the letter.** -/
theorem price_letter (c N B g : Term) (ρ : List Term) {m : Nat} {v : Term} (h : Hd (4 + m) (on (Race.L c N ⬝ B ⬝ g) ρ) v)
    (hv : ∀ u, v ≠ on (u ⬝ (B ⬝ g)) ρ) : TransferLoop.sz g ≤ m :=
  price c N B g ρ (cut ((Race.letter c N B g).apps ρ) h) hv

/-! ## Which handlers let the third entry through -/

/-- `S`, `S S`, `S (S S)`, …. -/
inductive Sig : LT → Prop
  | S (l : Nat) : Sig (.leaf (none, l))
  | app (l : Nat) {t : LT} : Sig t → Sig (.leaf (none, l) ∙ t)

theorem two_closed {p : Lf → Bool} {β : List LT} {hs : List Lf} {s s' : St} (h : Run hs s s') : ∀ (E : List LT) (a : LT) (M : List LT),
    s.2 = E ++ a :: M ++ β → (∀ v ∈ E, has p v = false) → 2 ≤ E.length → has p a = true → 1 ≤ cnt p M →
    (∀ q ∈ hs, p q = false) → ∃ W, s'.2 = W ++ β := by
  induction h with
  | nil _ => exact fun E a M e _ _ _ _ _ => ⟨_, e⟩
  | @cons s s₁ s₂ hs h1 h2 ih =>
    intro E a M e hE hl ha hM hp
    obtain ⟨l, x, y, z, r, rfl, rfl⟩ := stp_S h1
    match E, hl, hE, e with
    | [x', y'], _, hE, e =>
      obtain ⟨rfl, rfl, rfl, rfl⟩ : x = x' ∧ y = y' ∧ z = a ∧ r = M ++ β := by
        simpa only [List.cons_append, List.nil_append, List.cons.injEq] using e
      have hc : 3 ≤ cnt p (args x ++ z :: (y ∙ z) :: M) := by
        rw [cnt_append, cnt_cons, cnt_cons, has, ha, Bool.or_true, Bool.toNat_true]; omega
      have e2 : (st x (z :: (y ∙ z) :: (M ++ β))).2 = (args x ++ z :: (y ∙ z) :: M) ++ β := by
        simp only [st, List.append_assoc, List.cons_append]
      obtain ⟨W, hW, _, _⟩ := blocked h2 _ e2 hc fun q hq => hp q (List.mem_cons_of_mem _ hq)
      exact ⟨W, hW⟩
    | x' :: y' :: z' :: E, _, hE, e =>
      obtain ⟨rfl, rfl, rfl, rfl⟩ : x = x' ∧ y = y' ∧ z = z' ∧ r = E ++ a :: M ++ β := by
        simpa only [List.cons_append, List.nil_append, List.cons.injEq] using e
      refine ih (args x ++ z :: (y ∙ z) :: E) a M (by simp only [st, List.append_assoc, List.cons_append]) ?_
        (by simp only [List.length_append, List.length_cons]; omega) ha hM fun q hq => hp q (List.mem_cons_of_mem _ hq)
      intro v hv
      have hy := hE y (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have hz := hE z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      simp only [List.mem_append, List.mem_cons] at hv
      rcases hv with hv | rfl | rfl | hv
      · exact has_args (hE x (List.mem_cons_self ..)) v hv
      · exact hz
      · rw [has, hy, hz]; rfl
      · exact hE v (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hv)))

/-- **A handler outside `Sig` blocks the third entry**: for `t` without marks and `a₁`, `a₂` marked, the stack below `t a₁ a₂` is
untouched as long as no marked leaf has been at the head. -/
theorem sig_blocks {p : Lf → Bool} {β : List LT} : ∀ (t : LT), has p t = false → ¬ Sig t → ∀ {a₁ a₂ : LT}, has p a₁ = true →
    has p a₂ = true → ∀ {hs : List Lf} {s : St}, Run hs (st t (a₁ :: a₂ :: β)) s → (∀ q ∈ hs, p q = false) → ∃ W, s.2 = W ++ β
  | .leaf (none, l), _, hS, _, _, _, _, _, _, _, _ => absurd (.S l) hS
  | .leaf (some n, l), _, _, a₁, a₂, _, _, _, _, h, _ => ⟨[a₁, a₂], by rw [(h.stuck rfl).2]; rfl⟩
  | .app (.leaf (some n, l)) c, _, _, a₁, a₂, _, _, _, _, h, _ => ⟨[c, a₁, a₂], by rw [(h.stuck rfl).2]; rfl⟩
  | .app (.leaf (none, l)) c, ht, hS, a₁, a₂, h₁, h₂, _, _, h, hp => by
    rw [has, Bool.or_eq_false_iff] at ht
    cases h with
    | nil _ => exact ⟨[c, a₁, a₂], rfl⟩
    | cons h1 h2 =>
      have e : stp (st (.leaf (none, l) ∙ c) (a₁ :: a₂ :: β)) = some (st c (a₂ :: (a₁ ∙ a₂) :: β)) := rfl
      rw [e] at h1; cases h1
      exact sig_blocks c ht.2 (fun hc => hS (.app l hc)) h₂ (by rw [has, h₂, Bool.or_true]) h2
        fun q hq => hp q (List.mem_cons_of_mem _ hq)
  | .app (.app f b) c, ht, _, a₁, a₂, h₁, h₂, _, _, h, hp =>
    two_closed h (args (f ∙ b ∙ c)) a₁ [a₂] (by simp only [st, List.append_assoc, List.cons_append, List.nil_append]) (has_args ht)
      (by simp only [args, List.length_append, List.length_singleton]; omega) h₁
      (by rw [cnt_cons, h₂, cnt_nil, Bool.toNat_true]; omega) hp

/-- **A handler in `Sig` takes it**: the run comes to a state in which `b` is the third argument of `S`, and only leaves of `t` have
been at the head. -/
theorem sig_takes {t : LT} (ht : Sig t) : ∀ (a₁ a₂ b : LT) (ρ : List LT), ∃ hs l x y,
    Run hs (st t (a₁ :: a₂ :: b :: ρ)) ((none, l), x :: y :: b :: ρ) ∧ (∀ q ∈ hs, q ∈ leaves t) ∧ (none, l) ∈ leaves t := by
  induction ht with
  | S l => exact fun a₁ a₂ b ρ => ⟨[], l, a₁, a₂, .nil _, fun _ h => absurd h List.not_mem_nil, List.mem_singleton.mpr rfl⟩
  | @app l t _ ih =>
    intro a₁ a₂ b ρ
    obtain ⟨hs, l', x, y, h, h1, h2⟩ := ih a₂ (a₁ ∙ a₂) b ρ
    refine ⟨(none, l) :: hs, l', x, y, (one l t a₁ a₂ (b :: ρ)).trans h, ?_, List.mem_append.mpr (.inr h2)⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact List.mem_append.mpr (.inl (List.mem_singleton.mpr rfl))
    · exact List.mem_append.mpr (.inr (h1 q hq))

/-- **The toll depends on the letter.**  The letter `S (S S N)` lets the visitor `S S D` pass its slot, `D` never at the head. -/
theorem free_first (N B D : Term) : ∃ q, Hd 5 (S ⬝ (S ⬝ S ⬝ N) ⬝ B ⬝ (S ⬝ S ⬝ D)) (B ⬝ (S ⬝ S ⬝ D) ⬝ q ⬝ (D ⬝ (B ⬝ (S ⬝ S ⬝ D)) ⬝ q)) :=
  ⟨_, .of_runH rfl⟩

/-- With the slot in second place, `S (S S D)` takes it, `D` never at the head. -/
theorem free_second (e b D : Term) : Hd 3 (S ⬝ (S ⬝ S ⬝ D) ⬝ e ⬝ b) (b ⬝ (e ⬝ b) ⬝ (D ⬝ b ⬝ (e ⬝ b))) := .of_runH rfl

/-! ## A number's rest is an opaque argument -/

/-- The unknown `n`. -/
def var (n : Nat) : LT := .leaf (some n, 0)

/-- Substitution for the unknowns. -/
def sub (σ : Nat → LT) : LT → LT
  | .leaf (none, l) => .leaf (none, l)
  | .leaf (some n, _) => σ n
  | .app f a => sub σ f ∙ sub σ a

/-- The unknown `n` occurs. -/
def Occ (n : Nat) (t : LT) : Prop := has (fun q => decide (q.1 = some n)) t = true

theorem sub_congr {σ τ : Nat → LT} : ∀ {t : LT}, (∀ n, Occ n t → σ n = τ n) → sub σ t = sub τ t
  | .leaf (none, _), _ => rfl
  | .leaf (some n, _), h => h n (decide_eq_true rfl)
  | .app f a, h => by
    have h1 := sub_congr (t := f) fun n hn => h n (show (_ || _) = true by rw [show has _ f = true from hn, Bool.true_or])
    have h2 := sub_congr (t := a) fun n hn => h n (show (_ || _) = true by rw [show has _ a = true from hn, Bool.or_true])
    rw [sub, sub, h1, h2]

theorem args_sub : ∀ (σ : Nat → LT) (t : LT) (r : List LT), st (sub σ (.leaf (hd t))) ((args t ++ r).map (sub σ)) = st (sub σ t) (r.map (sub σ))
  | _, .leaf _, _ => rfl
  | σ, .app f a, r => by
    rw [hd, args, List.append_assoc, args_sub σ f, sub, st_app]; rfl

/-- A run stays a run under substitution and with more arguments below. -/
theorem sub_run {hs : List Lf} {s s' : St} (h : Run hs s s') (σ : Nat → LT) (ρ : List LT) :
    Run hs (st (sub σ (.leaf s.1)) (s.2.map (sub σ) ++ ρ)) (st (sub σ (.leaf s'.1)) (s'.2.map (sub σ) ++ ρ)) := by
  induction h with
  | nil _ => exact .nil _
  | @cons s s₁ s₂ hs h1 _ ih =>
    obtain ⟨l, x, y, z, r, rfl, rfl⟩ := stp_S h1
    have e : st (sub σ (.leaf (hd x))) ((args x ++ z :: (y ∙ z) :: r).map (sub σ) ++ ρ) =
        st (sub σ x) (sub σ z :: (sub σ y ∙ sub σ z) :: (r.map (sub σ) ++ ρ)) := by
      have := congrArg (fun s : St => (s.1, s.2 ++ ρ)) (args_sub σ x (z :: (y ∙ z) :: r))
      simpa only [st, List.append_assoc, List.map_cons, List.cons_append, sub] using this
    rw [show (st x (z :: (y ∙ z) :: r)) = (hd x, args x ++ z :: (y ∙ z) :: r) from rfl] at ih
    exact (one l (sub σ x) (sub σ y) (sub σ z) (r.map (sub σ) ++ ρ)).trans (e ▸ ih)

/-- The same from the state of a term. -/
theorem sub_run_st {hs : List Lf} {t : LT} {r : List LT} {s' : St} (h : Run hs (st t r) s') (σ : Nat → LT) (ρ : List LT) :
    Run hs (st (sub σ t) (r.map (sub σ) ++ ρ)) (st (sub σ (.leaf s'.1)) (s'.2.map (sub σ) ++ ρ)) := by
  have h1 := sub_run h σ ρ
  have e := congrArg (fun s : St => (s.1, s.2 ++ ρ)) (args_sub σ t r)
  rw [show st (sub σ (.leaf (st t r).1)) ((st t r).2.map (sub σ) ++ ρ) = st (sub σ t) (r.map (sub σ) ++ ρ) by
    simpa only [st, List.append_assoc] using e] at h1
  exact h1

/-- `rs` gets `es`, every other unknown itself. -/
def asg : List Nat → List LT → Nat → LT
  | a :: rs, e :: es, n => if n = a then e else asg rs es n
  | _, _, n => var n

theorem asg_ne {a n : Nat} (h : n ≠ a) (rs : List Nat) (e : LT) (es : List LT) : asg (a :: rs) (e :: es) n = asg rs es n :=
  if_neg h

theorem asg_not : ∀ {rs : List Nat} {es : List LT} {n : Nat}, n ∉ rs → asg rs es n = var n
  | [], [], _, _ => rfl
  | [], _ :: _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | a :: rs, e :: es, n, h => by
    have hne : n ≠ a := fun h' => h (by rw [h']; exact List.mem_cons_self ..)
    rw [asg_ne hne]
    exact asg_not fun h' => h (List.mem_cons_of_mem _ h')

theorem asg_map : ∀ {rs : List Nat} {es : List LT}, rs.Nodup → rs.length = es.length → rs.map (asg rs es) = es
  | [], [], _, _ => rfl
  | a :: rs, e :: es, hn, hl => by
    rw [List.nodup_cons] at hn
    have h1 : rs.map (asg (a :: rs) (e :: es)) = rs.map (asg rs es) :=
      List.map_congr_left fun n hn' => asg_ne (fun h : n = a => hn.1 (h ▸ hn')) rs e es
    rw [List.map_cons, show asg (a :: rs) (e :: es) a = e from if_pos rfl, h1, asg_map hn.2 (Nat.succ.inj hl)]

/-- `z` gets `T`, every other unknown itself. -/
def at1 (z : Nat) (T : LT) (n : Nat) : LT := if n = z then T else var n

/-- **A rest is an opaque argument.**  The run of `t` comes to the unknown `z` with `A` on top.  `T`, put for `z`, hands the head to its
first argument, with the entries `F` after it.  If `A` on unknown arguments `rs`, at most as many as there are in `F`, brings the
unknown `x` to the head, then so does `t` with `T` for `z`. -/
theorem handed {z x : Nat} (hx : x ≠ z) {t A T : LT} {r F : List LT} {l : Nat} {hs gs ks : List Lf} {rs : List Nat} {s : St}
    (h1 : Run hs (st t []) ((some z, l), A :: r))
    (h2 : Run gs (st T (sub (at1 z T) A :: r.map (sub (at1 z T)))) (st (sub (at1 z T) A) F))
    (h3 : Run ks (st A (rs.map var)) s) (hs' : s.1.1 = some x) (hn : rs.Nodup) (hz : z ∉ rs) (hxr : x ∉ rs)
    (hA : ∀ n ∈ rs, ¬ Occ n A) (hl : rs.length ≤ F.length) :
    ∃ js s', Run js (st (sub (at1 z T) t) []) s' ∧ s'.1.1 = some x := by
  have a1 := sub_run_st h1 (at1 z T) []
  rw [show sub (at1 z T) (.leaf (some z, l)) = T from if_pos rfl] at a1
  simp only [List.map_nil, List.append_nil, List.map_cons] at a1
  let σ : Nat → LT := fun n => if n = z then T else asg rs (F.take rs.length) n
  have e1 : sub σ A = sub (at1 z T) A := sub_congr fun n hO => by
    show (if n = z then T else _) = if n = z then T else _
    split
    · rfl
    · exact asg_not fun h => hA n h hO
  have e2 : (rs.map var).map (sub σ) = F.take rs.length := by
    rw [List.map_map, ← asg_map (es := F.take rs.length) hn (by rw [List.length_take, Nat.min_eq_left hl])]
    refine List.map_congr_left fun n hn' => ?_
    exact if_neg fun h : n = z => hz (h ▸ hn')
  have a3 := sub_run_st h3 σ (F.drop rs.length)
  rw [e1, e2, List.take_append_drop] at a3
  obtain ⟨⟨q, m⟩, w⟩ := s
  cases hs'
  rw [show sub σ (.leaf (some x, m)) = var x from (if_neg hx).trans (asg_not hxr)] at a3
  exact ⟨_, _, (a1.trans h2).trans a3, rfl⟩

/-- `j` letters `L c` on `Y`. -/
def ln (c : LT) : Nat → LT → LT
  | 0, Y => Y
  | j + 1, Y => Lt 0 0 0 0 c (ln c j Y)

theorem ln_in (c : LT) : ∀ (j : Nat) (Y : LT), ln c j (Lt 0 0 0 0 c Y) = ln c (j + 1) Y
  | 0, _ => rfl
  | j + 1, Y => by rw [ln, ln_in c j Y]; rfl

theorem sub_free {z : Nat} {T : LT} : ∀ {t : LT}, ¬ Occ z t → (∀ q ∈ leaves t, q.1 ≠ none → q.2 = 0) → sub (at1 z T) t = t
  | .leaf (none, _), _, _ => rfl
  | .leaf (some n, l), h, h' => by
    have : n ≠ z := fun e => h (show decide (some n = some z) = true from decide_eq_true (congrArg some e))
    have hl : l = 0 := h' (some n, l) (List.mem_singleton.mpr rfl) (fun h => nomatch h)
    rw [hl]; exact if_neg this
  | .app f a, h, h' => by
    rw [sub, sub_free (fun hf => h (show (_ || _) = true by rw [show has _ f = true from hf, Bool.true_or]))
        fun q hq => h' q (List.mem_append.mpr (.inl hq)),
      sub_free (fun ha => h (show (_ || _) = true by rw [show has _ a = true from ha, Bool.or_true]))
        fun q hq => h' q (List.mem_append.mpr (.inr hq))]

/-- A term without the unknown `z`, whose unknowns carry the label `0`. -/
def Free (z : Nat) (t : LT) : Prop := ¬ Occ z t ∧ ∀ q ∈ leaves t, q.1 ≠ none → q.2 = 0

/-- **The opaque probe.**  If the visitor `w` gets through `j` letters and also through `j + 1` letters to the base `S z`, then the
entry `A` with which it arrives after `j` letters does not bring the unknown `x` to the head on unknown arguments. -/
theorem opaque_probe {z x : Nat} (hx : x ≠ z) {c B w A : LT} (hc : Free z c) (hB : Free z B) (hw : Free z w) {j l l' : Nat}
    {r r' : List LT} {hs hs' : List Lf}
    (h1 : Run hs (st (ln c j (.leaf (none, 0) ∙ var z)) [B, w]) ((some z, l), A :: r))
    (h1' : Run hs' (st (ln c (j + 1) (.leaf (none, 0) ∙ var z)) [B, w]) ((some z, l'), r'))
    {rs : List Nat} (hn : rs.Nodup) (hz : z ∉ rs) (hxr : x ∉ rs) (hA : ∀ n ∈ rs, ¬ Occ n A) (hl : rs.length ≤ r.length + 2) :
    ¬ ∃ ks s, Run ks (st A (rs.map var)) s ∧ s.1.1 = some x := by
  rintro ⟨ks, s, h3, hs3⟩
  let Z : LT := .leaf (none, 0) ∙ var z
  let T : LT := .leaf (none, 0) ∙ (.leaf (none, 0) ∙ .leaf (none, 0) ∙ c) ∙ Z
  let A' := sub (at1 z T) A
  have h2 : Run _ (st T (A' :: r.map (sub (at1 z T)))) (st A' ((Z ∙ A') :: (c ∙ A' ∙ (Z ∙ A')) :: r.map (sub (at1 z T)))) :=
    (one 0 (.leaf (none, 0) ∙ .leaf (none, 0) ∙ c) Z A' (r.map (sub (at1 z T)))).trans
      ((one 0 (.leaf (none, 0)) c A' ((Z ∙ A') :: r.map (sub (at1 z T)))).trans (one 0 A' (c ∙ A') (Z ∙ A') (r.map (sub (at1 z T)))))
  have e0 : st (ln c j Z) [B, w] = st (ln c j Z ∙ B ∙ w) [] := by rw [st_app, st_app]
  rw [show Run hs (st (ln c j (.leaf (none, 0) ∙ var z)) [B, w]) _ = Run hs (st (ln c j Z ∙ B ∙ w) []) _ from congrArg (Run hs · _) e0] at h1
  obtain ⟨js, s', h4, h5⟩ := handed hx h1 h2 h3 hs3 hn hz hxr hA (by simp only [List.length_cons, List.length_map]; omega)
  have e1 : ∀ j, sub (at1 z T) (ln c j Z) = ln c j (Lt 0 0 0 0 c Z) := by
    intro j
    induction j with
    | zero => show (.leaf (none, 0) : LT) ∙ (if z = z then T else _) = _; rw [if_pos rfl]; rfl
    | succ j ih => show Lt 0 0 0 0 (sub (at1 z T) c) (sub (at1 z T) (ln c j Z)) = _; rw [ih, sub_free hc.1 hc.2]; rfl
  rw [show sub (at1 z T) (ln c j Z ∙ B ∙ w) = ln c (j + 1) Z ∙ B ∙ w by
    rw [sub, sub, e1, ln_in, sub_free hB.1 hB.2, sub_free hw.1 hw.2], st_app, st_app] at h4
  obtain ⟨ks', _, h6⟩ := h1'.rest h4 h5
  have := (h6.stuck (n := z) rfl).2
  rw [this] at h5
  exact hx (Option.some.inj h5).symm

/-! ## An unknown in a slot -/

/-- The mark of the unknown `n`. -/
def un (n : Nat) : Lf → Bool := fun q => decide (q.1 = some n)

theorem un_S {n : Nat} {q : Lf} (h : q.1 = none) : un n q = false :=
  decide_eq_false (by rw [h]; exact fun h => nomatch h)

theorem un_true {n : Nat} {q : Lf} (h : un n q = true) : q.1 = some n := of_decide_eq_true h

/-- **Sealed.**  Every occurrence of the unknown `x` lies in the second argument of some `S z ·`, or in the slot `q` of some letter
`L c M q` with `z` in its rest `M` and with no `h` in `c`, `M`, `q`. -/
inductive Sealed (x z h : Nat) : LT → Prop
  | leaf (q : Lf) : q.1 ≠ some x → Sealed x z h (.leaf q)
  | app {f a : LT} : Sealed x z h f → Sealed x z h a → Sealed x z h (f ∙ a)
  | base (l l' : Nat) (u : LT) : Sealed x z h (.leaf (none, l) ∙ .leaf (some z, l') ∙ u)
  | slot (l₁ l₂ l₃ l₄ : Nat) {c M q : LT} : Sealed x z h c → Sealed x z h M → has (un z) M = true → has (un h) c = false →
      has (un h) M = false → has (un h) q = false → Sealed x z h (Lt l₁ l₂ l₃ l₄ c M ∙ q)

theorem sealed_free {x z h : Nat} : ∀ {t : LT}, has (un x) t = false → Sealed x z h t
  | .leaf q, hx => .leaf q fun e => absurd e (of_decide_eq_false hx)
  | .app _ _, hx => by
    rw [has, Bool.or_eq_false_iff] at hx
    exact .app (sealed_free hx.1) (sealed_free hx.2)

theorem sealed_hd {x z h : Nat} {t : LT} (ht : Sealed x z h t) : (hd t).1 ≠ some x := by
  induction ht with
  | leaf _ hq => exact hq
  | app _ _ ih _ => exact ih
  | base => exact fun h => nomatch h
  | slot => exact fun h => nomatch h

/-- `t` applied to the list `r`. -/
def ons (t : LT) (r : List LT) : LT := r.foldl LT.app t

theorem st_ons : ∀ (r : List LT) (t : LT), st (ons t r) [] = st t r
  | [], _ => rfl
  | a :: r, t => by rw [ons, List.foldl_cons]; exact (st_ons r (t ∙ a)).trans (st_app t a r)

theorem ons_args : ∀ (t : LT) (r : List LT), ons (.leaf (hd t)) (args t ++ r) = ons t r
  | .leaf _, _ => rfl
  | .app f a, r => by rw [hd, args, List.append_assoc, ons_args f]; rfl

theorem sealed_ons {x z h : Nat} : ∀ {r : List LT} {t : LT}, Sealed x z h t → (∀ v ∈ r, Sealed x z h v) → Sealed x z h (ons t r)
  | [], _, ht, _ => ht
  | a :: r, _, ht, hr => sealed_ons (r := r) (.app ht (hr a (List.mem_cons_self ..))) fun v hv => hr v (List.mem_cons_of_mem _ hv)

/-- After the second argument nothing is sealed as a whole. -/
theorem ons_sealed {x z h : Nat} : ∀ {r : List LT} {f a b : LT}, Sealed x z h (ons (f ∙ a ∙ b) r) →
    Sealed x z h (f ∙ a ∙ b) ∧ ∀ v ∈ r, Sealed x z h v
  | [], _, _, _, h => ⟨h, fun _ h => absurd h List.not_mem_nil⟩
  | c :: r, f, a, b, hs => by
    obtain ⟨h1, h2⟩ := ons_sealed (r := r) (f := f ∙ a) (a := b) (b := c) hs
    have h3 : Sealed x z h (f ∙ a ∙ b) ∧ Sealed x z h c := by
      generalize e : f ∙ a ∙ b = g at h1
      cases h1 with
      | app hf ha => exact ⟨hf, ha⟩
      | base => cases e
      | slot => cases e
    exact ⟨h3.1, fun v hv => (List.mem_cons.mp hv).elim (fun e => e ▸ h3.2) (h2 v)⟩

/-- The statement for a state whose upper part `W` is sealed, and is all of the stack or has `h` in three entries. -/
theorem sealed_run {x z h : Nat} (hxz : x ≠ z) (hxh : x ≠ h) : ∀ (n : Nat) {hs : List Lf} {q : Lf} {W β : List LT} {s : St},
    hs.length ≤ n → Run hs (q, W ++ β) s → s.1.1 = some x → Sealed x z h (ons (.leaf q) W) → (β = [] ∨ 3 ≤ cnt (un h) W) →
    ∀ b r, s.2 = b :: r → has (un h) b = false := by
  intro n
  induction n with
  | zero =>
    intro hs q W β s hn hr hx hW _ b r _
    cases hr with
    | nil _ =>
      have := sealed_hd hW
      rw [show hd (ons (.leaf q) W) = q from congrArg Prod.fst (st_ons W (.leaf q))] at this
      exact absurd hx this
    | cons _ _ => exact absurd hn (Nat.not_succ_le_zero _)
  | succ n ih =>
    intro hs q W β s hn hr hx hW hβ
    cases hr with
    | nil _ =>
      have := sealed_hd hW
      rw [show hd (ons (.leaf q) W) = q from congrArg Prod.fst (st_ons W (.leaf q))] at this
      exact absurd hx this
    | @cons _ s₁ _ hs h1 h2 =>
      have hr := Run.cons h1 h2
      obtain ⟨l, a, b, d, r, e, rfl⟩ := stp_S h1
      obtain rfl : q = (none, l) := congrArg Prod.fst e
      replace e : W ++ β = a :: b :: d :: r := congrArg Prod.snd e
      -- the three arguments lie in `W`
      obtain ⟨V, rfl, rfl⟩ : ∃ V, W = a :: b :: d :: V ∧ r = V ++ β := by
        rcases hβ with rfl | hc
        · exact ⟨r, by rw [List.append_nil] at e; exact e, (List.append_nil r).symm⟩
        · obtain ⟨a', b', d', V, rfl⟩ := three (Nat.le_trans hc (cnt_le_length _ W))
          simp only [List.cons_append, List.cons.injEq] at e
          obtain ⟨rfl, rfl, rfl, rfl⟩ := e
          exact ⟨V, rfl, rfl⟩
      obtain ⟨hab, hV⟩ := ons_sealed (f := .leaf (none, l)) (a := a) (b := b) (r := d :: V) hW
      have hd' := hV d (List.mem_cons_self ..)
      have hV' : ∀ v ∈ V, Sealed x z h v := fun v hv => hV v (List.mem_cons_of_mem _ hv)
      have hlen : hs.length ≤ n := Nat.le_of_succ_le_succ hn
      -- a step that opens nothing
      have plain : Sealed x z h a → Sealed x z h b → ∀ b' r', s.2 = b' :: r' → has (un h) b' = false := by
        intro ha hb
        by_cases hh : (hd a).1 = some h
        · have := (h2.stuck hh).2
          rw [this, show (st a (d :: (b ∙ d) :: (V ++ β))).1 = hd a from rfl, hh] at hx
          exact absurd (Option.some.inj hx).symm hxh
        · refine ih (W := args a ++ d :: (b ∙ d) :: V) (β := β) hlen (q := hd a) ?_ hx ?_ ?_
          · have : st a (d :: (b ∙ d) :: (V ++ β)) = (hd a, (args a ++ d :: (b ∙ d) :: V) ++ β) := by
              simp only [st, List.append_assoc, List.cons_append]
            exact this ▸ h2
          · rw [ons_args]
            refine sealed_ons ha fun v hv => ?_
            rcases List.mem_cons.mp hv with rfl | hv
            · exact hd'
            · rcases List.mem_cons.mp hv with rfl | hv
              · exact .app hb hd'
              · exact hV' v hv
          · refine hβ.imp id fun hc => Nat.le_trans hc (count_step ?_ b d V)
            cases hu : un h (hd a) with
            | false => rfl
            | true => exact absurd (un_true hu) hh
      generalize eg : (.leaf (none, l) : LT) ∙ a ∙ b = g at hab
      cases hab with
      | leaf => cases eg
      | app hf hb =>
        cases eg
        refine plain ?_ hb
        generalize eg : (.leaf (none, l) : LT) ∙ a = g at hf
        cases hf with
        | leaf => cases eg
        | app _ ha => cases eg; exact ha
        | base => cases eg
        | slot => cases eg
      | base l l' u =>
        cases eg
        have := (h2.stuck (n := z) rfl).2
        rw [this] at hx
        exact absurd (Option.some.inj hx).symm hxz
      | @slot l₁ l₂ l₃ l₄ c M _ hc hM hzM hhc hhM hhq =>
        cases eg
        cases hxq : has (un x) b with
        | false =>
          exact plain (.app (.app (.leaf _ fun h => nomatch h) (.app (.app (.leaf _ fun h => nomatch h) (.leaf _ fun h => nomatch h)) hc)) hM)
            (sealed_free hxq)
        | true =>
          obtain ⟨ks, ek, hk⟩ := (letter l l₂ l₃ l₄ c M b d (V ++ β)).rest hr hx
          have hlk : ks.length ≤ n := by
            have := congrArg List.length ek
            simp only [List.length_append, List.length_cons, List.length_nil] at this hn
            omega
          cases hhd : has (un h) d with
          | false =>
            -- no `h` above `V ++ β`, and three entries with `z` or `x`
            let p : Lf → Bool := fun q => un z q || un x q
            have hor : ∀ {m : Nat}, (∀ q, un m q = true → p q = true) → ∀ {t : LT}, has (un m) t = true → has p t = true := by
              intro m hm t
              induction t with
              | leaf q => exact hm q
              | app f y ihf ihy => intro h; rw [has, Bool.or_eq_true] at h ⊢; exact h.imp ihf ihy
            have hMp : has p M = true := hor (fun q h => by show (un z q || un x q) = true; rw [h, Bool.true_or]) hzM
            have hbp : has p b = true := hor (fun q h => by show (un z q || un x q) = true; rw [h, Bool.or_true]) hxq
            have hc3 : 3 ≤ cnt p (args d ++ [M ∙ d, c ∙ d ∙ (M ∙ d), b ∙ d]) := by
              rw [cnt_append, cnt_cons, cnt_cons, cnt_cons, cnt_nil]
              simp only [has, hMp, hbp, Bool.or_true, Bool.true_or, Bool.toNat_true]
              omega
            have e3 : (after c M b d (V ++ β)).2 = (args d ++ [M ∙ d, c ∙ d ∙ (M ∙ d), b ∙ d]) ++ (V ++ β) := by
              simp only [after, st, List.append_assoc, List.cons_append, List.nil_append]
            obtain ⟨W', hW', hl, hf⟩ := blocked hk _ e3 hc3 fun q hq => by
              have := hk.heads q hq
              show (un z q || un x q) = false
              rw [un_S this, un_S this]; rfl
            have hfree := hf (un h) fun v hv => by
              simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
              rcases hv with hv | rfl | rfl | rfl
              · exact has_args hhd v hv
              all_goals simp only [has, hhd, hhc, hhM, hhq, Bool.or_false]
            intro b' r' eb
            cases W' with
            | nil =>
              cases hk with
              | nil _ =>
                have := congrArg List.length (hW'.symm.trans e3)
                simp only [List.length_append, List.length_cons, List.length_nil] at this
                omega
              | cons _ _ => exact absurd (hl (List.cons_ne_nil _ _)) (by simp)
            | cons v W' =>
              rw [hW', List.cons_append] at eb
              exact (List.cons.inj eb).1 ▸ hfree v (List.mem_cons_self ..)
          | true =>
            by_cases hh : (hd d).1 = some h
            · have := (hk.stuck (s := after c M b d (V ++ β)) hh).2
              rw [this, show (after c M b d (V ++ β)).1 = hd d from rfl, hh] at hx
              exact absurd (Option.some.inj hx).symm hxh
            · have hu : un h (hd d) = false := by
                cases hu : un h (hd d) with
                | false => rfl
                | true => exact absurd (un_true hu) hh
              refine ih (W := args d ++ [M ∙ d, c ∙ d ∙ (M ∙ d)]) (β := (b ∙ d) :: (V ++ β)) hlk (q := hd d) ?_ hx ?_ (.inr ?_)
              · have : after c M b d (V ++ β) = (hd d, (args d ++ [M ∙ d, c ∙ d ∙ (M ∙ d)]) ++ (b ∙ d) :: (V ++ β)) := by
                  simp only [after, st, List.append_assoc, List.cons_append, List.nil_append]
                exact this ▸ hk
              · rw [ons_args]
                refine sealed_ons hd' fun v hv => ?_
                rcases List.mem_cons.mp hv with rfl | hv
                · exact .app hM hd'
                · rw [List.mem_singleton.mp hv]; exact .app (.app hc hd') (.app hM hd')
              · have := cnt_args hu hhd
                rw [cnt_append, cnt_cons, cnt_cons, cnt_nil]
                simp only [has, hhd, Bool.or_true, Bool.toNat_true]
                omega

/-- **An unknown in a slot never gets `h`.**  If all `x` in `t` are sealed and the head run of `t` brings `x` to the head (so neither
`z` nor `h` came before), the first argument of `x` does not contain `h`. -/
theorem sealed_unknown {x z h : Nat} (hxz : x ≠ z) (hxh : x ≠ h) {t : LT} (ht : Sealed x z h t) {hs : List Lf} {l : Nat} {b : LT}
    {r : List LT} (hr : Run hs (st t []) ((some x, l), b :: r)) : has (un h) b = false :=
  sealed_run hxz hxh hs.length (W := args t) (β := []) (Nat.le_refl _) hr rfl
    (by have := ons_args t []; rw [List.append_nil] at this; rw [this]; exact ht) (.inl rfl) b r rfl

end SlotToll
