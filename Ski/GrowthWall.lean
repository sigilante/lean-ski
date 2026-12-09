import Ski.MonoRank
open Term HnfS

/-!
# The wall: term shapes that the run of `X K I` never has (UNIV-P4-FEEDBACK §204, §205, §207)

Notes: `notes/UNIV-P4-FEEDBACK.md` §204, §205; review §207.  From the probe `notes/checks/univ/probes/wzwall_Wall.lean`.  `Mono` and its lemmas are those of `MonoRank`; nothing is defined twice.

THE MARKS.  The start is `X K I`, `X` over `S`, with no further argument: the first argument is the mark `K`, the second the mark `I` (as in `MonoRank`; `NoFlip` uses the marks in the opposite roles).  A run in the sense of `Hd` ends at the first arrival of a mark at the head.

WHAT IS PROVED: the theorems exclude NAMED TERM SHAPES in the run of `X K I`, up to the first arrival of a mark.
* The invariant `INV` (`inv_step`, `inv_run`, `inv_of_start`): `Mono`; at a term with head `S` the entries that end in `K` form an admissible block (`ABlk`: none, the bare `K`, an admissible pair, or at least three) and the entries that end in `I` are admissible (`BG`); if some entry ends in `K`, no entry that ends in `I` is a closed prefix on an `I`-ending term (`PoB`).
* (i) `K` THE STATE, `I` THE RETURNER.  `no_grown_head`: no term of the run is `C r₁ … r_k` with `C` a counter on `K` in the form `PausedCounter.Num`, of count at least 1, and every `r_i` ending in `I`.  `no_would_grow`: so no term is `un (un K) I q r` with `q` (ANY term that ends in `I`) and `r` ending in `I`: the left side of `MonoRank.would_grow` for this order is not reached.  `b_args_bg`, `b_never_gets_counter`: at a term whose head is `I`, no argument is a `Num` counter on `K`, of any count.
* (ii) `K` THE RETURNER, `I` THE STATE.  `prefix_step`: one step that puts a closed prefix on an `I`-ending term.  `buried`: at a term with head `S` that has an ENTRY which is a closed prefix on an `I`-ending term, no entry ends in `K`, and EVERY entry that holds `K` ends in `I`.  `stays_buried`, `buried_for_good`: the same at every later term with head `S`.  `prefix_buries`: the same after the first step of the form of `prefix_step`, wherever in the run it happens.  `single_first`: a one-entry block of entries ending in `K` is the bare `K`.
  `left_of_growth`, `k_never_gets_free_growth`: no subterm headed by `K` ever has an argument that is free of `K` and holds a closed prefix on an `I`-ending term.  `k_never_gets_free_counter`: so no subterm headed by `K` has as an argument a `Num` counter on `I` of count at least 1 that is free of `K`.

WHAT IS NOT PROVED.
* "A GROWING ROUND CANNOT BE BUILT FROM TWO INERT ARGUMENTS" IS NOT A THEOREM.  "A growing round" is not defined here.  What is excluded are the term shapes named above, and nothing else.
* THE ESCAPES, none of them excluded:
  - running the state (a state that is called instead of fired);
  - firing a counter with some argument that ends in `K` (`un (un K) K K I` is not excluded by `no_grown_head`);
  - a returner that is handed a term which only CONTAINS a counter (the theorems speak of an argument that IS one);
  - counters that are not in the form `Num`, for instance `PausedCounter.ct`, which has wrappers;
  - grown states that carry the returner (`k_never_gets_free_counter` asks that the counter be free of `K`);
  - more marks, or further arguments after `X K I`;
  - true terms in the places of the marks: there is no transfer from the marks to true terms after the first arrival of a mark.
* (ii) starts from an ENTRY of the form `PoB` at a term with head `S` (or from a step of the form of `prefix_step`); a closed prefix on an `I`-ending term deeper inside a term is covered by `k_never_gets_free_growth` only.
* `Mono` is kept by head steps only (see `MonoRank`).
-/

namespace GrowthWall
open MonoRank
open PausedCounter
open ParityStack (Hd)
open SteeredLoop (on)
/-! ## Basic facts about Mono -/

/-- Under Mono, ending in `S` is being over `S`. -/
theorem mono_pure : ∀ {t : Term}, Mono t → rl t = S → PureS t
  | S, _, _ => .S
  | K, _, h => by simp [rl] at h
  | I, _, h => by simp [rl] at h
  | app f g, ⟨h0, hf, hg⟩, h => by
    have hg' : rl g = S := h
    have : rl f = S := by
      rcases rl_leaf f with e | e | e <;> simp [e, hg', rk] at h0 ⊢
    exact .app (mono_pure hf this) (mono_pure hg hg')

theorem pure_noK : ∀ {t : Term}, PureS t → ¬ Occ K t
  | _, .S, h => by cases h
  | _, .app hf hx, h => by
    cases h with
    | left h => exact pure_noK hf h
    | right h => exact pure_noK hx h

/-! ## The spine -/

def hd : Term → Term
  | app f _ => hd f
  | t => t
def args : Term → List Term
  | app f x => args f ++ [x]
  | _ => []

theorem hd_app (f x : Term) : hd (f ⬝ x) = hd f := rfl
theorem args_app (f x : Term) : args (f ⬝ x) = args f ++ [x] := rfl

theorem hd_on : ∀ (l : List Term) (t : Term), hd (on t l) = hd t
  | [], _ => rfl
  | a :: l, t => by show hd (on (t ⬝ a) l) = hd t; rw [hd_on l]; rfl
theorem args_on : ∀ (l : List Term) (t : Term), args (on t l) = args t ++ l
  | [], _ => by simp
  | a :: l, t => by show args (on (t ⬝ a) l) = _; rw [args_on l]; simp [args]
theorem on_hd_args : ∀ t : Term, on (hd t) (args t) = t
  | app f x => by
    show List.foldl Term.app (hd f) (args f ++ [x]) = f ⬝ x
    rw [List.foldl_append]; simp only [List.foldl]; exact congrArg (· ⬝ x) (on_hd_args f)
  | S => rfl
  | K => rfl
  | I => rfl

theorem hd_pure : ∀ {t : Term}, PureS t → hd t = S
  | _, .S => rfl
  | _, .app hf _ => by simp only [hd]; exact hd_pure hf

theorem args_pure : ∀ {t : Term}, PureS t → ∀ e ∈ args t, PureS e
  | _, .S => by simp [args]
  | _, .app hf hx => by
    intro e he
    simp only [args, List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact args_pure hf e he
    · exact hx

/-- Under Mono no argument and no head ends higher than the term. -/
theorem args_le : ∀ {t : Term}, Mono t → ∀ e ∈ args t, rk (rl e) ≤ rk (rl t)
  | S, _ => by simp [args]
  | K, _ => by simp [args]
  | I, _ => by simp [args]
  | app f g, ⟨h0, hf, _⟩ => by
    intro e he
    simp only [args, List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact Nat.le_trans (args_le hf e he) h0
    · exact Nat.le_refl _

theorem hd_le : ∀ {t : Term}, Mono t → rk (hd t) ≤ rk (rl t)
  | S, _ => Nat.le_refl _
  | K, _ => Nat.le_refl _
  | I, _ => Nat.le_refl _
  | app f _, ⟨h0, hf, _⟩ => Nat.le_trans (hd_le (t := f) hf) h0

theorem args_mono : ∀ {t : Term}, Mono t → ∀ e ∈ args t, Mono e
  | S, _ => by simp [args]
  | K, _ => by simp [args]
  | I, _ => by simp [args]
  | app f g, ⟨_, hf, hg⟩ => by
    intro e he
    simp only [args, List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact args_mono hf e he
    · exact hg

/-- Sorted argument lists. -/
def Srt : Nat → List Term → Prop
  | _, [] => True
  | c, e :: l => c ≤ rk (rl e) ∧ Mono e ∧ Srt (rk (rl e)) l

theorem mono_on : ∀ (l : List Term) (t : Term), Mono (on t l) ↔ Mono t ∧ Srt (rk (rl t)) l
  | [], t => by simp [Srt]
  | e :: l, t => by
    show Mono (on (t ⬝ e) l) ↔ _
    rw [mono_on l]
    show (_ ∧ Mono t ∧ Mono e) ∧ Srt (rk (rl e)) l ↔ _
    simp only [Srt]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩; exact ⟨h2, h1, h3, h4⟩
    · rintro ⟨h2, h1, h3, h4⟩; exact ⟨⟨h1, h2, h3⟩, h4⟩

theorem rk_hd_leaf : ∀ t : Term, rl (hd t) = hd t
  | app f _ => rk_hd_leaf f
  | S => rfl
  | K => rfl
  | I => rfl

theorem mono_srt {t : Term} (hm : Mono t) : Srt (rk (hd t)) (args t) := by
  have := (mono_on (args t) (hd t)).1 (by rw [on_hd_args]; exact hm)
  rw [rk_hd_leaf] at this; exact this.2

theorem srt_mem : ∀ {c : Nat} {l : List Term}, Srt c l → ∀ e ∈ l, c ≤ rk (rl e) ∧ Mono e
  | _, [], _ => by simp
  | _, a :: l, ⟨h1, h2, h3⟩ => by
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨h1, h2⟩
    · have := srt_mem h3 e he; exact ⟨Nat.le_trans h1 this.1, this.2⟩

theorem srt_append : ∀ {c : Nat} {l1 : List Term} {e : Term} {l2 : List Term}, Srt c (l1 ++ e :: l2) → Srt (rk (rl e)) l2
  | _, [], _, _, ⟨_, _, h⟩ => h
  | _, _ :: l1, _, _, ⟨_, _, h⟩ => srt_append (l1 := l1) h

/-- **(i) SPINE ORDER.**  Under Mono the arguments on the spine are ordered by the rank of their last
leaf: an entry never ends higher than an entry to its right. -/
theorem spine_order {t : Term} (hm : Mono t) {l1 l2 : List Term} {e1 e2 : Term}
    (h : args t = l1 ++ e1 :: l2) (h2 : e2 ∈ l2) : rk (rl e1) ≤ rk (rl e2) := by
  have := mono_srt hm; rw [h] at this
  exact (srt_mem (srt_append this) e2 h2).1

theorem rank2 {e : Term} (h : 2 ≤ rk (rl e)) : rl e = I := by
  rcases rl_leaf e with x | x | x <;> simp [x, rk] at h ⊢

/-! ## Heads, steps -/

theorem hdS_hd : ∀ {t : Term}, ParityReader.hdS t = true → hd t = S
  | S, _ => rfl
  | K, h => by simp [ParityReader.hdS] at h
  | I, h => by simp [ParityReader.hdS] at h
  | app f _, h => hdS_hd (t := f) h

theorem step_on {a b : Term} (h : step? a = some b) : ∀ r : List Term, step? (on a r) = some (on b r)
  | [] => h
  | c :: r => step_on (a := a ⬝ c) (b := b ⬝ c) (by simp [step?, h]) r

theorem step_S {t u : Term} (h : step? t = some u) (hs : hd t = S) :
    ∃ x g s r, args t = x :: g :: s :: r ∧ u = on (x ⬝ s ⬝ (g ⬝ s)) r := by
  have ht : t = on S (args t) := by rw [← hs, on_hd_args]
  generalize args t = l at ht
  subst ht
  match l, h with
  | [], h => simp [step?] at h
  | [_], h => simp [step?] at h
  | [_, _], h => simp [step?] at h
  | x :: g :: s :: r, h =>
    refine ⟨x, g, s, r, rfl, ?_⟩
    have := step_on (a := S ⬝ x ⬝ g ⬝ s) (b := x ⬝ s ⬝ (g ⬝ s)) rfl r
    rw [show on S (x :: g :: s :: r) = on (S ⬝ x ⬝ g ⬝ s) r from rfl, this] at h
    exact (Option.some.inj h).symm

@[simp] theorem rl_app (f g : Term) : rl (f ⬝ g) = rl g := rfl

/-! ## Blocks: the entries that end in the first argument `K`, and those that end in the second `I` -/

def Ab (l : List Term) : List Term := l.filter (fun e => decide (rl e = K))
def Bb (l : List Term) : List Term := l.filter (fun e => decide (rl e = I))

@[simp] theorem Ab_nil : Ab [] = [] := rfl
@[simp] theorem Bb_nil : Bb [] = [] := rfl
theorem Ab_cons (e : Term) (l : List Term) : Ab (e :: l) = if rl e = K then e :: Ab l else Ab l := by
  unfold Ab; rw [List.filter_cons]; simp only [decide_eq_true_eq]
theorem Bb_cons (e : Term) (l : List Term) : Bb (e :: l) = if rl e = I then e :: Bb l else Bb l := by
  unfold Bb; rw [List.filter_cons]; simp only [decide_eq_true_eq]
theorem Ab_append (l1 l2 : List Term) : Ab (l1 ++ l2) = Ab l1 ++ Ab l2 := List.filter_append ..
theorem Bb_append (l1 l2 : List Term) : Bb (l1 ++ l2) = Bb l1 ++ Bb l2 := List.filter_append ..
theorem mem_Ab {e : Term} {l : List Term} : e ∈ Ab l ↔ e ∈ l ∧ rl e = K := by simp [Ab, List.mem_filter]
theorem mem_Bb {e : Term} {l : List Term} : e ∈ Bb l ↔ e ∈ l ∧ rl e = I := by simp [Bb, List.mem_filter]
theorem ab_nil_of : ∀ {l : List Term}, (∀ e ∈ l, rl e ≠ K) → Ab l = []
  | [], _ => rfl
  | e :: l, h => by
    rw [Ab_cons, if_neg (h e (List.Mem.head _)), ab_nil_of (fun e' he' => h e' (List.Mem.tail _ he'))]
theorem bb_nil_of : ∀ {l : List Term}, (∀ e ∈ l, rl e ≠ I) → Bb l = []
  | [], _ => rfl
  | e :: l, h => by
    rw [Bb_cons, if_neg (h e (List.Mem.head _)), bb_nil_of (fun e' he' => h e' (List.Mem.tail _ he'))]
theorem ab_pure {x : Term} (px : PureS x) : Ab (args x) = [] :=
  ab_nil_of fun e he => by rw [(pure_mono (args_pure px e he)).2]; simp
theorem bb_pure {x : Term} (px : PureS x) : Bb (args x) = [] :=
  bb_nil_of fun e he => by rw [(pure_mono (args_pure px e he)).2]; simp
theorem bb_aend {x : Term} (mx : Mono x) (ex : rl x = K) : Bb (args x) = [] :=
  bb_nil_of fun e he h => by have := args_le mx e he; rw [h, ex] at this; simp [rk] at this
theorem mem_r_I {c : Nat} {r : List Term} (hr : Srt c r) (hc : 2 ≤ c) {e : Term} (he : e ∈ r) : rl e = I :=
  rank2 (Nat.le_trans hc (srt_mem hr e he).1)
theorem ab_srt2 {c : Nat} {r : List Term} (hr : Srt c r) (hc : 2 ≤ c) : Ab r = [] :=
  ab_nil_of fun e he h => by rw [mem_r_I hr hc he] at h; cases h
theorem ab_args_ne {x : Term} (ex : rl x = K) (hx : hd x = S) : Ab (args x) ≠ [] := by
  cases x with
  | S => simp [rl] at ex
  | K => simp [hd] at hx
  | I => simp [rl] at ex
  | app f y => rw [args_app, Ab_append]; simp [Ab_cons, show rl y = K from ex]
theorem hd_ne_I {x : Term} (mx : Mono x) (ex : rl x ≠ I) : hd x ≠ I := by
  intro h; have := hd_le mx; rw [h] at this
  rcases rl_leaf x with e | e | e <;> simp_all [rk]

/-! ## The invariant -/

/-- Admissible members of a two-entry first block: a term headed by the first argument, or an
`S`-headed term whose entries ending in the first argument are the bare first argument followed by
admissible terms. -/
inductive G : Term → Prop
  | hk {t : Term} : hd t = K → G t
  | sh {t : Term} (rest : List Term) : hd t = S → Ab (args t) = K :: rest → (∀ c ∈ rest, G c) → G t

/-- Admissible entries ending in the second argument: headed by the first argument; headed by the
second with admissible arguments; or `S`-headed with no entry ending in the first argument and every
entry ending in the second admissible. -/
inductive BG : Term → Prop
  | hk {t : Term} : hd t = K → BG t
  | hi {t : Term} : hd t = I → (∀ c ∈ args t, BG c) → BG t
  | sh {t : Term} : hd t = S → Ab (args t) = [] → (∀ c ∈ Bb (args t), BG c) → BG t

/-- A closed prefix put on a term that ends in the second argument. -/
def PoB (t : Term) : Prop := ∃ g u, t = g ⬝ u ∧ PureS g ∧ rl u = I

/-- The first block: empty, the bare first argument, an admissible pair, or three or more entries. -/
def ABlk (l : List Term) : Prop :=
  l = [] ∨ l = [K] ∨ (∃ x y, l = [x, y] ∧ G x ∧ G y ∧ (hd x = K ∨ hd y = K)) ∨ 3 ≤ l.length

def INVS (l : List Term) : Prop :=
  ABlk (Ab l) ∧ (∀ e ∈ Bb l, BG e) ∧ (Ab l ≠ [] → ∀ e ∈ Bb l, ¬ PoB e)

def INV (t : Term) : Prop :=
  Mono t ∧ (hd t = S → INVS (args t)) ∧ (hd t = I → ∀ c ∈ args t, BG c)

theorem ablk_single {e : Term} (h : ABlk [e]) : e = K := by
  rcases h with h | h | ⟨x, y, h, _⟩ | h
  · cases h
  · simpa using h
  · simp at h
  · simp at h
theorem ablk_pair {a b : Term} (h : ABlk [a, b]) : G a ∧ G b ∧ (hd a = K ∨ hd b = K) := by
  rcases h with h | h | ⟨x, y, h, h1, h2, h3⟩ | h
  · cases h
  · simp at h
  · simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨h1, h2, h3⟩
  · simp at h
theorem ablk_Krest : ∀ {rest : List Term}, (∀ c ∈ rest, G c) → ABlk (K :: rest)
  | [], _ => .inr (.inl rfl)
  | [c], h => .inr (.inr (.inl ⟨K, c, rfl, .hk rfl, h c (by simp), .inl rfl⟩))
  | _ :: _ :: _, _ => .inr (.inr (.inr (by simp)))
theorem ablk_long {l : List Term} (h : 3 ≤ l.length) : ABlk l := .inr (.inr (.inr h))

theorem g_app {g s : Term} (hg : G g) (es : rl s = K) (hs : G s) : G (g ⬝ s) := by
  cases hg with
  | hk h => exact .hk h
  | sh rest h1 h2 h3 =>
    refine .sh (rest ++ [s]) h1 ?_ ?_
    · rw [args_app, Ab_append, h2]; simp [Ab_cons, es]
    · intro c hc
      rcases List.mem_append.1 hc with hc | hc
      · exact h3 c hc
      · simp at hc; subst hc; exact hs
theorem g_inv_S {t : Term} (h : G t) (hs : hd t = S) : ∃ rest, Ab (args t) = K :: rest ∧ ∀ c ∈ rest, G c := by
  cases h with
  | hk h => rw [hs] at h; cases h
  | sh rest _ h2 h3 => exact ⟨rest, h2, h3⟩
theorem bg_inv_S {t : Term} (h : BG t) (hs : hd t = S) : Ab (args t) = [] ∧ ∀ c ∈ Bb (args t), BG c := by
  cases h with
  | hk h => rw [hs] at h; cases h
  | hi h => rw [hs] at h; cases h
  | sh _ h2 h3 => exact ⟨h2, h3⟩
theorem bg_inv_I {t : Term} (h : BG t) (hs : hd t = I) : ∀ c ∈ args t, BG c := by
  cases h with
  | hk h => rw [hs] at h; cases h
  | hi _ h2 => exact h2
  | sh h => rw [hs] at h; cases h
theorem bg_app {g s : Term} (hg : BG g) (hs : BG s) (es : rl s = I) : BG (g ⬝ s) := by
  cases hg with
  | hk h => exact .hk h
  | hi h h2 =>
    refine .hi h ?_
    intro c hc; rw [args_app] at hc
    rcases List.mem_append.1 hc with hc | hc
    · exact h2 c hc
    · simp at hc; subst hc; exact hs
  | sh h1 h2 h3 =>
    refine .sh h1 (by rw [args_app, Ab_append, h2]; simp [Ab_cons, es]) ?_
    intro c hc; rw [args_app, Bb_append] at hc
    rcases List.mem_append.1 hc with hc | hc
    · exact h3 c hc
    · simp [Bb_cons, es] at hc; subst hc; exact hs
theorem bg_pure_app {g s : Term} (pg : PureS g) (hs : BG s) (es : rl s = I) : BG (g ⬝ s) := by
  refine .sh (hd_pure (t := g) pg) (by rw [args_app, Ab_append, ab_pure pg]; simp [Ab_cons, es]) ?_
  intro c hc; rw [args_app, Bb_append, bb_pure pg] at hc
  simp [Bb_cons, es] at hc; subst hc; exact hs
theorem not_pob {g s : Term} (eg : rl g ≠ S) : ¬ PoB (g ⬝ s) := by
  rintro ⟨g', u, h, pg, _⟩
  cases h; exact eg (pure_mono pg).2

theorem inv_start {X : Term} (hX : PureS X) : INV (X ⬝ K ⬝ I) := by
  have hh : hd (X ⬝ K ⬝ I) = S := hd_pure (t := X) hX
  have ha : args (X ⬝ K ⬝ I) = args X ++ [K, I] := by simp [args]
  refine ⟨start_mono hX, fun _ => ?_, fun h => by rw [hh] at h; cases h⟩
  rw [ha]
  have eA : Ab (args X ++ [K, I]) = [K] := by rw [Ab_append, ab_pure hX]; simp [Ab_cons, rl]
  have eB : Bb (args X ++ [K, I]) = [I] := by rw [Bb_append, bb_pure hX]; simp [Bb_cons, rl]
  refine ⟨by rw [eA]; exact .inr (.inl rfl), ?_, ?_⟩
  · rw [eB]; intro e he; simp at he; subst he; exact .hi rfl (by simp [args])
  · rw [eB]; intro _ e he; simp at he; subst he; rintro ⟨g, u, h, _⟩; cases h

/-- **One step keeps the invariant**; and an empty first block stays empty. -/
theorem inv_step {t u : Term} (h : step? t = some u) (hs : hd t = S) (hi : INV t) :
    INV u ∧ (Ab (args t) = [] → hd u = S → Ab (args u) = []) := by
  obtain ⟨hm, hS, _⟩ := hi
  obtain ⟨x, g, s, r, hl, rfl⟩ := step_S h hs
  have hmu := (step_mono h hm).1
  obtain ⟨hA, hB, hP⟩ := hS hs
  rw [hl] at hA hB hP
  have hsrt := mono_srt hm
  rw [hs, hl] at hsrt
  obtain ⟨-, mx, hxg, mg, hgs, ms, hr⟩ := hsrt
  have hN : args (on (x ⬝ s ⬝ (g ⬝ s)) r) = args x ++ s :: (g ⬝ s) :: r := by
    rw [args_on]; simp [args]
  have hH : hd (on (x ⬝ s ⬝ (g ⬝ s)) r) = hd x := by rw [hd_on]; rfl
  suffices H : (hd x = S → INVS (args x ++ s :: (g ⬝ s) :: r)) ∧
      (hd x = I → ∀ c ∈ args x ++ s :: (g ⬝ s) :: r, BG c) ∧
      (Ab (x :: g :: s :: r) = [] → hd x = S → Ab (args x ++ s :: (g ⬝ s) :: r) = []) by
    refine ⟨⟨hmu, ?_, ?_⟩, ?_⟩
    · rw [hH, hN]; exact H.1
    · rw [hH, hN]; exact H.2.1
    · rw [hl, hH, hN]; exact H.2.2
  have hB' : ∀ e ∈ x :: g :: s :: r, rl e = I → BG e := fun e he h => hB e (mem_Bb.2 ⟨he, h⟩)
  rcases rl_leaf x with ex | ex | ex <;> rcases rl_leaf g with eg | eg | eg <;>
    rcases rl_leaf s with es | es | es <;>
    (try (simp [ex, eg, es, rk] at hxg hgs; done))
  · -- S S S : nothing changes
    have px := mono_pure mx ex; have pg := mono_pure mg eg; have ps := mono_pure ms es
    have hx : hd x = S := hd_pure px
    have eA : Ab (args x ++ s :: (g ⬝ s) :: r) = Ab (x :: g :: s :: r) := by
      simp [Ab_append, Ab_cons, ab_pure px, ex, eg, es]
    have eB : Bb (args x ++ s :: (g ⬝ s) :: r) = Bb (x :: g :: s :: r) := by
      simp [Bb_append, Bb_cons, bb_pure px, ex, eg, es]
    refine ⟨fun _ => ?_, fun h => (by rw [hx] at h; cases h), fun h _ => by rw [eA]; exact h⟩
    unfold INVS; rw [eA, eB]; exact ⟨hA, hB, hP⟩
  · -- S S K : a closed prefix on the front of the first block
    have px := mono_pure mx ex; have pg := mono_pure mg eg
    have hx : hd x = S := hd_pure px
    have eL : Ab (x :: g :: s :: r) = s :: Ab r := by simp [Ab_cons, ex, eg, es]
    have eLb : Bb (x :: g :: s :: r) = Bb r := by simp [Bb_cons, ex, eg, es]
    have eA : Ab (args x ++ s :: (g ⬝ s) :: r) = s :: (g ⬝ s) :: Ab r := by
      simp [Ab_append, Ab_cons, ab_pure px, es]
    have eB : Bb (args x ++ s :: (g ⬝ s) :: r) = Bb r := by
      simp [Bb_append, Bb_cons, bb_pure px, es]
    rw [eL] at hA hP; rw [eLb] at hB hP
    refine ⟨fun _ => ⟨?_, ?_, ?_⟩, fun h => (by rw [hx] at h; cases h), fun h => by rw [eL] at h; simp at h⟩
    · rw [eA]
      cases hr' : Ab r with
      | nil =>
        rw [hr'] at hA; obtain rfl := ablk_single hA
        refine .inr (.inr (.inl ⟨K, g ⬝ K, rfl, .hk rfl, .sh [] (hd_pure (t := g) pg) ?_ (by simp), .inl rfl⟩))
        rw [args_app, Ab_append, ab_pure pg]; simp [Ab_cons, rl]
      | cons c l => exact ablk_long (by simp)
    · rw [eB]; exact hB
    · rw [eB]; intro _; exact hP (by simp)
  · -- S S I : a closed prefix on the front of the second block
    have px := mono_pure mx ex; have pg := mono_pure mg eg
    have hx : hd x = S := hd_pure px
    have hr0 : Ab r = [] := ab_srt2 hr (by rw [es]; simp [rk])
    have eA : Ab (args x ++ s :: (g ⬝ s) :: r) = [] := by
      simp [Ab_append, Ab_cons, ab_pure px, es, hr0]
    have eB : Bb (args x ++ s :: (g ⬝ s) :: r) = s :: (g ⬝ s) :: Bb r := by
      simp [Bb_append, Bb_cons, bb_pure px, es]
    refine ⟨fun _ => ⟨?_, ?_, ?_⟩, fun h => (by rw [hx] at h; cases h), fun _ _ => eA⟩
    · rw [eA]; exact .inl rfl
    · rw [eB]; intro e he
      have hsB := hB' s (by simp) es
      rcases List.mem_cons.1 he with rfl | he
      · exact hsB
      rcases List.mem_cons.1 he with rfl | he
      · exact bg_pure_app pg hsB es
      · exact hB e (by simp [Bb_cons, ex, eg, es, he])
    · rw [eA]; intro h; exact absurd rfl h
  · -- S K K : inside the first block
    have px := mono_pure mx ex
    have hx : hd x = S := hd_pure px
    have eL : Ab (x :: g :: s :: r) = g :: s :: Ab r := by simp [Ab_cons, ex, eg, es]
    have eLb : Bb (x :: g :: s :: r) = Bb r := by simp [Bb_cons, ex, eg, es]
    have eA : Ab (args x ++ s :: (g ⬝ s) :: r) = s :: (g ⬝ s) :: Ab r := by
      simp [Ab_append, Ab_cons, ab_pure px, es]
    have eB : Bb (args x ++ s :: (g ⬝ s) :: r) = Bb r := by
      simp [Bb_append, Bb_cons, bb_pure px, es]
    rw [eL] at hA hP; rw [eLb] at hB hP
    refine ⟨fun _ => ⟨?_, ?_, ?_⟩, fun h => (by rw [hx] at h; cases h), fun h => by rw [eL] at h; simp at h⟩
    · rw [eA]
      cases hr' : Ab r with
      | nil =>
        rw [hr'] at hA; obtain ⟨Gg, Gs, alt⟩ := ablk_pair hA
        refine .inr (.inr (.inl ⟨s, g ⬝ s, rfl, Gs, g_app Gg es Gs, ?_⟩))
        rcases alt with h | h
        · exact .inr h
        · exact .inl h
      | cons c l => exact ablk_long (by simp)
    · rw [eB]; exact hB
    · rw [eB]; intro _; exact hP (by simp)
  · -- S K I : the last of a one-entry first block is applied to the front of the second
    have px := mono_pure mx ex
    have hx : hd x = S := hd_pure px
    have hr0 : Ab r = [] := ab_srt2 hr (by rw [es]; simp [rk])
    have eL : Ab (x :: g :: s :: r) = [g] := by simp [Ab_cons, ex, eg, es, hr0]
    rw [eL] at hA
    obtain rfl := ablk_single hA
    have eA : Ab (args x ++ s :: (K ⬝ s) :: r) = [] := by
      simp [Ab_append, Ab_cons, ab_pure px, es, hr0]
    have eB : Bb (args x ++ s :: (K ⬝ s) :: r) = s :: (K ⬝ s) :: Bb r := by
      simp [Bb_append, Bb_cons, bb_pure px, es]
    refine ⟨fun _ => ⟨?_, ?_, ?_⟩, fun h => (by rw [hx] at h; cases h), fun _ _ => eA⟩
    · rw [eA]; exact .inl rfl
    · rw [eB]; intro e he
      rcases List.mem_cons.1 he with rfl | he
      · exact hB' e (by simp) es
      rcases List.mem_cons.1 he with rfl | he
      · exact .hk rfl
      · exact hB e (by simp [Bb_cons, ex, es, rl, he])
    · rw [eA]; intro h; exact absurd rfl h
  · -- S I I : inside the second block
    have px := mono_pure mx ex
    have hx : hd x = S := hd_pure px
    have hr0 : Ab r = [] := ab_srt2 hr (by rw [es]; simp [rk])
    have eA : Ab (args x ++ s :: (g ⬝ s) :: r) = [] := by
      simp [Ab_append, Ab_cons, ab_pure px, es, hr0]
    have eB : Bb (args x ++ s :: (g ⬝ s) :: r) = s :: (g ⬝ s) :: Bb r := by
      simp [Bb_append, Bb_cons, bb_pure px, es]
    refine ⟨fun _ => ⟨?_, ?_, ?_⟩, fun h => (by rw [hx] at h; cases h), fun _ _ => eA⟩
    · rw [eA]; exact .inl rfl
    · rw [eB]; intro e he
      have hsB := hB' s (by simp) es
      rcases List.mem_cons.1 he with rfl | he
      · exact hsB
      rcases List.mem_cons.1 he with rfl | he
      · exact bg_app (hB' g (by simp) eg) hsB es
      · exact hB e (by simp [Bb_cons, ex, eg, es, he])
    · rw [eA]; intro h; exact absurd rfl h
  · -- K K K : a first block of three or more stays so, and the second block is untouched
    have eL : Ab (x :: g :: s :: r) = x :: g :: s :: Ab r := by simp [Ab_cons, ex, eg, es]
    have eLb : Bb (x :: g :: s :: r) = Bb r := by simp [Bb_cons, ex, eg, es]
    have eB : Bb (args x ++ s :: (g ⬝ s) :: r) = Bb r := by
      simp [Bb_append, Bb_cons, bb_aend mx ex, es]
    rw [eL] at hP; rw [eLb] at hB hP
    refine ⟨fun hx => ⟨?_, ?_, ?_⟩, fun h => absurd h (hd_ne_I mx (by rw [ex]; simp)),
      fun h => by rw [eL] at h; simp at h⟩
    · have eA : Ab (args x ++ s :: (g ⬝ s) :: r) = Ab (args x) ++ s :: (g ⬝ s) :: Ab r := by
        simp [Ab_append, Ab_cons, es]
      rw [eA]; apply ablk_long
      have := ab_args_ne ex hx
      cases hh : Ab (args x) with
      | nil => exact absurd hh this
      | cons _ _ => simp; omega
    · rw [eB]; exact hB
    · rw [eB]; intro _; exact hP (by simp)
  · -- K K I : a two-entry first block; its front is opened
    have hr0 : Ab r = [] := ab_srt2 hr (by rw [es]; simp [rk])
    have eL : Ab (x :: g :: s :: r) = [x, g] := by simp [Ab_cons, ex, eg, es, hr0]
    have eLb : Bb (x :: g :: s :: r) = s :: Bb r := by simp [Bb_cons, ex, eg, es]
    rw [eL] at hA hP; rw [eLb] at hB hP
    obtain ⟨Gx, _, alt⟩ := ablk_pair hA
    refine ⟨fun hx => ?_, fun h => absurd h (hd_ne_I mx (by rw [ex]; simp)), fun h => by rw [eL] at h; simp at h⟩
    obtain ⟨rest, hrest, Grest⟩ := g_inv_S Gx hx
    have hg : hd g = K := alt.resolve_left (by rw [hx]; intro h; cases h)
    have eA : Ab (args x ++ s :: (g ⬝ s) :: r) = K :: rest := by
      simp [Ab_append, Ab_cons, es, hr0, hrest]
    have eB : Bb (args x ++ s :: (g ⬝ s) :: r) = s :: (g ⬝ s) :: Bb r := by
      simp [Bb_append, Bb_cons, bb_aend mx ex, es]
    refine ⟨by rw [eA]; exact ablk_Krest Grest, ?_, ?_⟩
    · rw [eB]; intro e he
      rcases List.mem_cons.1 he with rfl | he
      · exact hB e (by simp)
      rcases List.mem_cons.1 he with rfl | he
      · exact .hk hg
      · exact hB e (by simp [he])
    · rw [eB]; intro _ e he
      rcases List.mem_cons.1 he with rfl | he
      · exact hP (by simp) e (by simp)
      rcases List.mem_cons.1 he with rfl | he
      · exact not_pob (by rw [eg]; simp)
      · exact hP (by simp) e (by simp [he])
  · -- K I I : a one-entry first block is the bare first argument: arrival
    have hr0 : Ab r = [] := ab_srt2 hr (by rw [es]; simp [rk])
    have eL : Ab (x :: g :: s :: r) = [x] := by simp [Ab_cons, ex, eg, es, hr0]
    rw [eL] at hA
    obtain rfl := ablk_single hA
    exact ⟨fun h => (by cases h), fun h => (by cases h), fun h => (by rw [eL] at h; simp at h)⟩
  · -- I I I : the front of the second block is opened
    have hr0 : Ab r = [] := ab_srt2 hr (by rw [es]; simp [rk])
    have Bx : BG x := hB' x (by simp) ex
    have hsB : BG s := hB' s (by simp) es
    have hgsB : BG (g ⬝ s) := bg_app (hB' g (by simp) eg) hsB es
    have hrB : ∀ e ∈ r, BG e := fun e he => hB' e (by simp [he]) (mem_r_I hr (by rw [es]; simp [rk]) he)
    refine ⟨fun hx => ?_, fun hx => ?_, fun _ hx => ?_⟩
    · obtain ⟨hxa, hxb⟩ := bg_inv_S Bx hx
      have eA : Ab (args x ++ s :: (g ⬝ s) :: r) = [] := by
        simp [Ab_append, Ab_cons, es, hr0, hxa]
      refine ⟨by rw [eA]; exact .inl rfl, ?_, by rw [eA]; intro h; exact absurd rfl h⟩
      intro e he
      rw [Bb_append] at he
      rcases List.mem_append.1 he with he | he
      · exact hxb e he
      rcases mem_Bb.1 he with ⟨he, _⟩
      rcases List.mem_cons.1 he with rfl | he
      · exact hsB
      rcases List.mem_cons.1 he with rfl | he
      · exact hgsB
      · exact hrB e he
    · have hxa := bg_inv_I Bx hx
      intro e he
      rcases List.mem_append.1 he with he | he
      · exact hxa e he
      rcases List.mem_cons.1 he with rfl | he
      · exact hsB
      rcases List.mem_cons.1 he with rfl | he
      · exact hgsB
      · exact hrB e he
    · simp [Ab_append, Ab_cons, es, hr0, (bg_inv_S Bx hx).1]

/-- **The invariant holds along every head run.** -/
theorem inv_run {n : Nat} {t v : Term} (h : Hd n t v) (hi : INV t) : INV v := by
  induction h with
  | refl _ => exact hi
  | step h1 h2 _ ih => exact ih (inv_step h1 (hdS_hd h2) hi).1

theorem inv_of_start {X : Term} (hX : PureS X) {n : Nat} {v : Term} (h : Hd n (X ⬝ K ⬝ I) v) : INV v :=
  inv_run h (inv_start hX)

/-! ## Consequences -/

theorem occ_args : ∀ {t : Term}, hd t = S → Occ K t → ∃ c ∈ args t, Occ K c
  | S, _, h => by cases h
  | K, hs, _ => by simp [hd] at hs
  | I, hs, _ => by simp [hd] at hs
  | app f x, hs, h => by
    cases h with
    | left h =>
      obtain ⟨c, hc, h⟩ := occ_args (t := f) hs h
      exact ⟨c, by simp [args, hc], h⟩
    | right h => exact ⟨x, by simp [args], h⟩

theorem hd_start {n : Nat} {t v : Term} (h : Hd n t v) (hv : hd v = S) : hd t = S := by
  cases h with
  | refl => exact hv
  | step _ h2 _ => exact hdS_hd h2

/-- **(ii) A CLOSED PREFIX ON A TERM ENDING IN THE SECOND ARGUMENT** (one step, any Mono term with head
`S`): if the step `S x g s r⃗ → x s (g s) r⃗` has `s` ending in `I` and `x` or `g` over `S`, then `x` is
over `S`, the new head is `S`, every entry is over `S` or ends in `I`, and every occurrence of `K` lies
inside an entry that ends in `I`. -/
theorem prefix_step {t u : Term} (hm : Mono t) (h : step? t = some u) (hs : hd t = S)
    {x g s : Term} {r : List Term} (hl : args t = x :: g :: s :: r) (es : rl s = I)
    (hp : PureS x ∨ PureS g) :
    PureS x ∧ hd u = S ∧ (∀ e ∈ args u, PureS e ∨ rl e = I) ∧
      (Occ K u → ∃ e ∈ args u, rl e = I ∧ Occ K e) := by
  obtain ⟨x', g', s', r', hl', rfl⟩ := step_S h hs
  rw [hl] at hl'; simp only [List.cons.injEq] at hl'; obtain ⟨rfl, rfl, rfl, rfl⟩ := hl'
  have hsrt := mono_srt hm; rw [hs, hl] at hsrt
  obtain ⟨-, mx, hxg, mg, hgs, ms, hr⟩ := hsrt
  have px : PureS x := by
    rcases hp with hp | hp
    · exact hp
    · apply mono_pure mx; rw [(pure_mono hp).2] at hxg
      rcases rl_leaf x with e | e | e <;> simp_all [rk]
  have hN : args (on (x ⬝ s ⬝ (g ⬝ s)) r) = args x ++ s :: (g ⬝ s) :: r := by
    rw [args_on]; simp [args]
  have hH : hd (on (x ⬝ s ⬝ (g ⬝ s)) r) = S := by rw [hd_on]; exact hd_pure (t := x) px
  have hall : ∀ e ∈ args (on (x ⬝ s ⬝ (g ⬝ s)) r), PureS e ∨ rl e = I := by
    rw [hN]; intro e he
    rcases List.mem_append.1 he with he | he
    · exact .inl (args_pure px e he)
    rcases List.mem_cons.1 he with rfl | he
    · exact .inr es
    rcases List.mem_cons.1 he with rfl | he
    · exact .inr es
    · exact .inr (mem_r_I hr (by rw [es]; simp [rk]) he)
  refine ⟨px, hH, hall, fun ho => ?_⟩
  obtain ⟨c, hc, hoc⟩ := occ_args hH ho
  rcases hall c hc with hp | hp
  · exact absurd hoc (pure_noK hp)
  · exact ⟨c, hc, hp, hoc⟩

/-- §204 says such a step "has the form `S x g t` with `x` and `g` over `S`".  When the closed prefix
is `x` (the head, not an entry), `g` need not be over `S`: here `g = K`, and the term is the start
`X K I` with `X = S (S S S)`. -/
theorem prefix_by_x : step? (S ⬝ (S ⬝ S ⬝ S) ⬝ K ⬝ I) = some (S ⬝ S ⬝ S ⬝ I ⬝ (K ⬝ I)) := rfl

/-- **A ONE-ENTRY FIRST BLOCK IS THE BARE FIRST ARGUMENT.**  In the run of `X K I` (`X` over `S`), at
every term with head `S`: if exactly one entry ends in `K`, that entry is `K` itself. -/
theorem single_first {X : Term} (hX : PureS X) {n : Nat} {v : Term} (h : Hd n (X ⬝ K ⬝ I) v)
    (hv : hd v = S) {e : Term} (he : Ab (args v) = [e]) : e = K := by
  have := ((inv_of_start hX h).2.1 hv).1; rw [he] at this; exact ablk_single this

/-- With no entry ending in `K`, every entry of a Mono term that holds `K` ends in `I`. -/
theorem every_I {v : Term} (hm : Mono v) (h0 : Ab (args v) = []) : ∀ c ∈ args v, Occ K c → rl c = I := by
  intro c hc hoc
  have mc := args_mono hm c hc
  rcases rl_leaf c with ec | ec | ec
  · exact absurd hoc (pure_noK (mono_pure mc ec))
  · have : c ∈ Ab (args v) := mem_Ab.2 ⟨hc, ec⟩
    rw [h0] at this; cases this
  · exact ec

/-- **BURIED.**  In the run of `X K I`, at every term with head `S` that has an entry which is a
closed prefix on a term ending in `I`: no entry ends in `K`, and EVERY entry that holds `K` ends in
`I`.  (So, by `occ_args`, if `K` occurs at all it lies inside an entry that ends in `I`.) -/
theorem buried {X : Term} (hX : PureS X) {n : Nat} {v : Term} (h : Hd n (X ⬝ K ⬝ I) v)
    (hv : hd v = S) {e : Term} (he : e ∈ args v) (hp : PoB e) :
    Ab (args v) = [] ∧ ∀ c ∈ args v, Occ K c → rl c = I := by
  have hi := inv_of_start hX h
  obtain ⟨-, -, hP⟩ := hi.2.1 hv
  have h0 : Ab (args v) = [] := by
    cases hc : Ab (args v) with
    | nil => rfl
    | cons a l =>
      obtain ⟨g, u, rfl, pg, hu⟩ := hp
      exact absurd ⟨g, u, rfl, pg, hu⟩ (hP (by rw [hc]; simp) _ (mem_Bb.2 ⟨he, hu⟩))
  exact ⟨h0, every_I hi.1 h0⟩

/-- **ONCE EMPTY, THE FIRST BLOCK STAYS EMPTY** along any run, at every later term with head `S`. -/
theorem stays_buried {n : Nat} {t v : Term} (h : Hd n t v) (hi : INV t) (ht : hd t = S)
    (h0 : Ab (args t) = []) (hv : hd v = S) : Ab (args v) = [] := by
  induction h with
  | refl => exact h0
  | step h1 _ hrest ih =>
    have := inv_step h1 ht hi
    have ht1 := hd_start hrest hv
    exact ih this.1 ht1 (this.2 h0 ht1) hv

/-- **BURIED FOR GOOD**: after a term of the run of `X K I` with a closed prefix on an `I`-ending term
as an entry, at every later term with head `S` no entry ends in `K`, and EVERY entry that holds `K`
ends in `I`. -/
theorem buried_for_good {X : Term} (hX : PureS X) {n m : Nat} {v w : Term} (h : Hd n (X ⬝ K ⬝ I) v)
    (hv : hd v = S) {e : Term} (he : e ∈ args v) (hp : PoB e) (h' : Hd m v w) (hw : hd w = S) :
    Ab (args w) = [] ∧ ∀ c ∈ args w, Occ K c → rl c = I := by
  have h0 := stays_buried h' (inv_of_start hX h) hv (buried hX h hv he hp).1 hw
  exact ⟨h0, every_I (inv_of_start hX (h.trans h')).1 h0⟩

/-- **THE FIRST CLOSED PREFIX, WHEREVER IT IS PUT.**  If a term `t` of the run of `X K I` makes a step
of the form of `prefix_step` (`S x g s r⃗ → x s (g s) r⃗` with `s` ending in `I` and `x` or `g` over
`S`), then at every later term with head `S` no entry ends in `K`, and every entry that holds `K` ends
in `I`. -/
theorem prefix_buries {X : Term} (hX : PureS X) {n m : Nat} {t u w : Term} (h : Hd n (X ⬝ K ⬝ I) t) (h1 : Hd 1 t u)
    {x g s : Term} {r : List Term} (hl : args t = x :: g :: s :: r) (es : rl s = I) (hp : PureS x ∨ PureS g)
    (h' : Hd m u w) (hw : hd w = S) : Ab (args w) = [] ∧ ∀ c ∈ args w, Occ K c → rl c = I := by
  have hit := inv_of_start hX h
  have hiu := inv_of_start hX (h.trans h1)
  cases h1 with
  | step hs hd1 hrest =>
    cases hrest
    obtain ⟨-, hu, hall, -⟩ := prefix_step hit.1 hs (hdS_hd hd1) hl es hp
    have h0u : Ab (args _) = [] := ab_nil_of fun e he hk => by
      rcases hall e he with hp' | hp'
      · rw [(pure_mono hp').2] at hk; cases hk
      · rw [hp'] at hk; cases hk
    have h0 := stays_buried h' hiu hu h0u hw
    exact ⟨h0, every_I (inv_of_start hX ((h.trans (.step hs hd1 (.refl _))).trans h')).1 h0⟩

/-! ## Counters on the first argument -/

theorem args_un (N : Term) : args (un N) = [S ⬝ (S ⬝ S), S ⬝ N] := rfl
theorem hd_un (N : Term) : hd (un N) = S := rfl

theorem num_occ : ∀ {m k : Nat} {N : Term}, Num K m k N → Occ K N := by
  intro m k N hN
  induction hN with
  | zero => exact .refl
  | unit _ ih => exact .right (.right ih)
  | hand _ _ ih => exact .left (.right ih)

theorem num_rl_ne_S {m k : Nat} {N : Term} (hN : Num K m k N) (hm : Mono N) : rl N ≠ S :=
  fun e => pure_noK (mono_pure hm e) (num_occ hN)

theorem num_ne_K {m k : Nat} {N : Term} (hN : Num K (m + 1) k N) : N ≠ K := by
  cases hN <;> exact fun h => by cases h

theorem num_hd {m k : Nat} {N : Term} (hN : Num K (m + 1) k N) : hd N = S := by
  cases hN <;> rfl

/-- A counter on `K` that ends in `I` is never an admissible entry of the second block. -/
theorem num_not_bg : ∀ {m k : Nat} {N : Term}, Num K m k N → Mono N → rl N = I → ¬ BG N := by
  intro m k N hN
  induction hN with
  | zero => intro _ h; simp [rl] at h
  | @unit n h N' hN' ih =>
    intro hm e hb
    have e' : rl N' = I := e
    have mN : Mono N' := hm.2.2.2.2
    have h1 := (bg_inv_S hb rfl).2 (S ⬝ N') (by rw [args_un]; simp [Bb_cons, e', rl])
    have h2 := (bg_inv_S h1 rfl).2 N' (by simp [args, Bb_cons, e'])
    exact ih mN e' h2
  | @hand n h N' d hN' ih =>
    intro hm e hb
    obtain ⟨ha, hbb⟩ := bg_inv_S hb rfl
    have mN : Mono N' := hm.2.1.2.2
    rcases rl_leaf N' with e' | e' | e'
    · exact num_rl_ne_S hN' mN e'
    · have : N' ∈ Ab (args (S ⬝ N' ⬝ d)) := mem_Ab.2 ⟨by simp [args], e'⟩
      rw [ha] at this; cases this
    · exact ih mN e' (hbb N' (mem_Bb.2 ⟨by simp [args], e'⟩))

/-- A counter on `K` with at least one unit that ends in `K` is never an admissible member of a
two-entry first block. -/
theorem num_not_G {m k : Nat} {N : Term} (hN : Num K (m + 1) k N) (hm : Mono N) (e : rl N = K) : ¬ G N := by
  intro hG
  obtain ⟨rest, hrest, _⟩ := g_inv_S hG (num_hd hN)
  cases hN with
  | @unit n' h' N' hN' =>
    rcases rl_leaf N' with e' | e' | e' <;> simp [args_un, Ab_cons, e', rl] at hrest
  | @hand n' h' N' d hN' =>
    have mN : Mono N' := hm.2.1.2.2
    have hle : rk (rl N') ≤ rk (rl d) := hm.1
    rcases rl_leaf N' with e' | e' | e'
    · exact num_rl_ne_S hN' mN e'
    · simp [args, Ab_cons, e'] at hrest
      exact num_ne_K hN' hrest.1
    · have ed : rl d = I := rank2 (by rw [e'] at hle; exact hle)
      simp [args, Ab_cons, e', ed] at hrest

/-- **THE WALL FOR THE ORDER (STATE, RETURNER).**  In the run of `X K I` (`X` over `S`, `K` the state,
`I` the returner), no term is a counter on `K` with at least one unit (any units and handles, any
handle data) applied to arguments that all end in `I`: in particular a grown counter is never fired
with a visitor that ends in the returner, whatever follows. -/
theorem no_grown_head {X : Term} (hX : PureS X) {n : Nat} {v : Term} (h : Hd n (X ⬝ K ⬝ I) v)
    {C : Term} {m k : Nat} (hC : Num K (m + 1) k C) (r : List Term) (hr : ∀ e ∈ r, rl e = I) :
    v ≠ on C r := by
  intro hv; subst hv
  have hi := inv_of_start hX h
  have hhd : hd (on C r) = S := by rw [hd_on]; exact num_hd hC
  obtain ⟨hA, hB, _⟩ := hi.2.1 hhd
  have mC : Mono C := ((mono_on r C).1 hi.1).1
  have hr0 : Ab r = [] := ab_nil_of fun e he h => by rw [hr e he] at h; cases h
  rw [args_on, Ab_append, hr0, List.append_nil] at hA
  have hB' : ∀ e ∈ args C, rl e = I → BG e :=
    fun e he h => hB e (mem_Bb.2 ⟨by rw [args_on]; exact List.mem_append_left _ he, h⟩)
  cases hC with
  | @unit n' h' N hN =>
    have mN : Mono N := mC.2.2.2.2
    rcases rl_leaf N with e | e | e
    · exact num_rl_ne_S hN mN e
    · rw [args_un] at hA; simp [Ab_cons, e, rl] at hA
      cases ablk_single hA
    · have h1 := hB' (S ⬝ N) (by rw [args_un]; simp) e
      have h2 := (bg_inv_S h1 rfl).2 N (by simp [args, Bb_cons, e])
      exact num_not_bg hN mN e h2
  | @hand n' h' N d hN =>
    have mN : Mono N := mC.2.1.2.2
    have hle : rk (rl N) ≤ rk (rl d) := mC.1
    rcases rl_leaf N with e | e | e
    · exact num_rl_ne_S hN mN e
    · rcases rl_leaf d with ed | ed | ed
      · rw [e, ed] at hle; simp [rk] at hle
      · have : Ab (args (S ⬝ N ⬝ d)) = [N, d] := by simp [args, Ab_cons, e, ed]
        rw [this] at hA
        exact num_not_G hN mN e (ablk_pair hA).1
      · have : Ab (args (S ⬝ N ⬝ d)) = [N] := by simp [args, Ab_cons, e, ed]
        rw [this] at hA
        exact num_ne_K hN (ablk_single hA)
    · exact num_not_bg hN mN e (hB' N (by simp [args]) e)

/-- In particular the left side of `MonoRank.would_grow` for this order is never reached: no term of the
run is `un (un K) I q r⃗`, for any `q` that ends in `I` and any further arguments that end in `I`. -/
theorem no_would_grow {X : Term} (hX : PureS X) {n : Nat} {v : Term} (h : Hd n (X ⬝ K ⬝ I) v)
    (q : Term) (hq : rl q = I) (r : List Term) (hr : ∀ e ∈ r, rl e = I) :
    v ≠ on (un (un K)) (I :: q :: r) :=
  no_grown_head hX h (.unit (.unit .zero)) (I :: q :: r) (by
    intro e he; rcases List.mem_cons.1 he with rfl | he; · rfl
    rcases List.mem_cons.1 he with rfl | he; · exact hq
    exact hr e he)

/-- **THE RETURNER NEVER RECEIVES THE STATE AS A COUNTER.**  At every term of the run of `X K I` whose
head is `I` (an arrival of the second argument), every argument is an admissible `I`-ending term; so
no argument is a counter on `K` of any count, with any handles. -/
theorem b_args_bg {X : Term} (hX : PureS X) {n : Nat} {v : Term} (h : Hd n (X ⬝ K ⬝ I) v)
    (hv : hd v = I) : ∀ c ∈ args v, BG c :=
  (inv_of_start hX h).2.2 hv

theorem b_never_gets_counter {X : Term} (hX : PureS X) {n : Nat} {v : Term} (h : Hd n (X ⬝ K ⬝ I) v)
    (hv : hd v = I) {C : Term} {m k : Nat} (hC : Num K m k C) : C ∉ args v := by
  intro hc
  have hi := inv_of_start hX h
  have mC := args_mono hi.1 C hc
  have hs := mono_srt hi.1; rw [hv] at hs
  have eC : rl C = I := rank2 (srt_mem hs C hc).1
  exact num_not_bg hC mC eC (b_args_bg hX h hv C hc)


/-! ## The order (returner, state): growth that does not carry the returner never reaches it -/

theorem mono_of_run {X : Term} (hX : PureS X) {n : Nat} {v : Term} (h : Hd n (X ⬝ K ⬝ I) v) : Mono v :=
  (inv_of_start hX h).1

/-- Free of the first argument `K`. -/
def KF (t : Term) : Prop := ¬ Occ K t
/-- Holds a closed prefix put on a term that ends in `I` ("grown"). -/
def Gr (t : Term) : Prop := ∃ p, Occ p t ∧ PoB p
/-- At an application whose argument is `K`-free and grown, the function part is `K`-free. -/
def Loc : Term → Prop
  | app f e => KF e → Gr e → KF f
  | _ => True
def CL (t : Term) : Prop := ∀ w, Occ w t → Loc w

theorem occ_trans {a b c : Term} (h1 : Occ a b) (h2 : Occ b c) : Occ a c := by
  induction h2 with
  | refl => exact h1
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

theorem kf_app {f g : Term} : KF (f ⬝ g) ↔ KF f ∧ KF g := by
  constructor
  · intro h; exact ⟨fun h' => h (.left h'), fun h' => h (.right h')⟩
  · rintro ⟨h1, h2⟩ h; cases h with
    | left h => exact h1 h
    | right h => exact h2 h
theorem kf_on : ∀ (l : List Term) (h : Term), KF (on h l) ↔ KF h ∧ ∀ e ∈ l, KF e
  | [], h => by simp
  | a :: l, h => by
    show KF (on (h ⬝ a) l) ↔ _
    rw [kf_on l, kf_app]; simp [and_assoc]

theorem occ_base : ∀ (l : List Term) (h : Term), Occ h (on h l)
  | [], _ => .refl
  | a :: l, h => occ_trans (.left .refl) (occ_base l (h ⬝ a))
theorem occ_mem : ∀ (l : List Term) (h : Term) {e : Term}, e ∈ l → Occ e (on h l)
  | [], _, _, he => by cases he
  | a :: l, h, e, he => by
    rcases List.mem_cons.1 he with rfl | he
    · exact occ_trans (.right .refl) (occ_base l (h ⬝ e))
    · exact occ_mem l (h ⬝ a) he
theorem occ_prefix (h : Term) (l1 l2 : List Term) (e : Term) : Occ (on h l1 ⬝ e) (on h (l1 ++ e :: l2)) := by
  rw [show on h (l1 ++ e :: l2) = on (on h l1 ⬝ e) l2 by simp [on, List.foldl_append]]
  exact occ_base l2 _

theorem occ_on : ∀ (l : List Term) {h w : Term}, Occ w (on h l) →
    Occ w h ∨ (∃ e ∈ l, Occ w e) ∨ ∃ l1 l2 e, l = l1 ++ e :: l2 ∧ w = on h l1 ⬝ e
  | [], _, _, hw => .inl hw
  | a :: l, h, w, hw => by
    rcases occ_on l (h := h ⬝ a) hw with hw | ⟨e, he, hw⟩ | ⟨l1, l2, e, rfl, rfl⟩
    · cases hw with
      | refl => exact .inr (.inr ⟨[], l, a, rfl, rfl⟩)
      | left hw => exact .inl hw
      | right hw => exact .inr (.inl ⟨a, by simp, hw⟩)
    · exact .inr (.inl ⟨e, by simp [he], hw⟩)
    · exact .inr (.inr ⟨a :: l1, l2, e, rfl, rfl⟩)

theorem pure_occ {p t : Term} (h : Occ p t) (ht : PureS t) : PureS p := by
  induction h with
  | refl => exact ht
  | left _ ih => exact ih (ht.app_inv).1
  | right _ ih => exact ih (ht.app_inv).2
theorem pure_not_gr {t : Term} (ht : PureS t) : ¬ Gr t := by
  rintro ⟨p, hp, g, u, rfl, _, hu⟩
  have := (pure_mono (pure_occ hp ht).app_inv.2).2
  rw [hu] at this; cases this
theorem gr_app {g s : Term} (h : Gr (g ⬝ s)) : Gr g ∨ Gr s ∨ PoB (g ⬝ s) := by
  obtain ⟨p, hp, hpo⟩ := h
  cases hp with
  | refl => exact .inr (.inr hpo)
  | left hp => exact .inl ⟨p, hp, hpo⟩
  | right hp => exact .inr (.inl ⟨p, hp, hpo⟩)

theorem cl_start {X : Term} (hX : PureS X) : CL (X ⬝ K ⬝ I) := by
  intro w hw
  cases hw with
  | refl => intro _ hg; obtain ⟨p, hp, g, u, rfl, _⟩ := hg; cases hp
  | left hw =>
    cases hw with
    | refl => intro hk; exact absurd .refl hk
    | left hw =>
      have pw := pure_occ hw hX
      cases w with
      | app f e => exact fun _ hg => absurd hg (pure_not_gr pw.app_inv.2)
      | _ => trivial
    | right hw => cases hw; trivial
  | right hw => cases hw; trivial

/-- **One step keeps `CL`.** -/
theorem cl_step {t u : Term} (h : step? t = some u) (hs : hd t = S) (hm : Mono t) (hc : CL t) : CL u := by
  obtain ⟨x, g, s, r, hl, rfl⟩ := step_S h hs
  have ht : t = on (S ⬝ x ⬝ g ⬝ s) r := by rw [← on_hd_args t, hs, hl]; rfl
  have hsrt := mono_srt hm; rw [hs, hl] at hsrt
  obtain ⟨-, mx, hxg, mg, -, -, -⟩ := hsrt
  have old : ∀ w, Occ w (S ⬝ x ⬝ g ⬝ s) → Loc w := fun w hw => hc w (by rw [ht]; exact occ_trans hw (occ_base r _))
  have oldx : ∀ w, Occ w x → Loc w := fun w hw => old w (.left (.left (.right hw)))
  have oldg : ∀ w, Occ w g → Loc w := fun w hw => old w (.left (.right hw))
  have olds : ∀ w, Occ w s → Loc w := fun w hw => old w (.right hw)
  have L3 : KF s → Gr s → KF (S ⬝ x ⬝ g) := old _ .refl
  have L2 : KF g → Gr g → KF (S ⬝ x) := old _ (.left .refl)
  have Lxs : Loc (x ⬝ s) := fun h1 h2 => (kf_app.1 (L3 h1 h2)).1 |> fun h => (kf_app.1 h).2
  have Lgs : Loc (g ⬝ s) := fun h1 h2 => (kf_app.1 (L3 h1 h2)).2
  have Lxsgs : Loc (x ⬝ s ⬝ (g ⬝ s)) := by
    intro h1 h2
    obtain ⟨kg, ks⟩ := kf_app.1 h1
    have kx : KF x := by
      rcases gr_app h2 with h2 | h2 | h2
      · exact (kf_app.1 (L2 kg h2)).2
      · exact (kf_app.1 (kf_app.1 (L3 ks h2)).1).2
      · obtain ⟨g', u', he, pg, _⟩ := h2
        cases he
        have : rl x = S := by
          rw [(pure_mono pg).2] at hxg; rcases rl_leaf x with e | e | e <;> simp_all [rk]
        exact pure_noK (mono_pure mx this)
    exact kf_app.2 ⟨kx, ks⟩
  intro w hw
  rcases occ_on r hw with hw | ⟨e, he, hw⟩ | ⟨l1, l2, e, rfl, rfl⟩
  · cases hw with
    | refl => exact Lxsgs
    | left hw =>
      cases hw with
      | refl => exact Lxs
      | left hw => exact oldx w hw
      | right hw => exact olds w hw
    | right hw =>
      cases hw with
      | refl => exact Lgs
      | left hw => exact oldg w hw
      | right hw => exact olds w hw
  · exact hc w (by rw [ht]; exact occ_trans hw (occ_mem r _ he))
  · intro h1 h2
    have hL : Loc (on (S ⬝ x ⬝ g ⬝ s) l1 ⬝ e) := hc _ (by rw [ht]; exact occ_prefix _ l1 l2 e)
    have := hL h1 h2
    rw [kf_on] at this ⊢
    obtain ⟨k0, k1⟩ := this
    obtain ⟨k0, ks⟩ := kf_app.1 k0
    obtain ⟨k0, kg⟩ := kf_app.1 k0
    obtain ⟨-, kx⟩ := kf_app.1 k0
    exact ⟨kf_app.2 ⟨kf_app.2 ⟨kx, ks⟩, kf_app.2 ⟨kg, ks⟩⟩, k1⟩

theorem cl_run {n : Nat} {t v : Term} (h : Hd n t v) (hm : Mono t) (hc : CL t) : CL v := by
  induction h with
  | refl => exact hc
  | step h1 h2 _ ih => exact ih (step_mono h1 hm).1 (cl_step h1 (hdS_hd h2) hm hc)

theorem cl_of_start {X : Term} (hX : PureS X) {n : Nat} {v : Term} (h : Hd n (X ⬝ K ⬝ I) v) : CL v :=
  cl_run h (start_mono hX) (cl_start hX)

/-- **GROWTH LEFT OF THE RETURNER.**  In the run of `X K I`, in every subterm `w` of every term: if an
argument of `w` is free of `K` and holds a closed prefix on an `I`-ending term, then the head of `w`
and every argument to its left are free of `K`. -/
theorem left_of_growth {X : Term} (hX : PureS X) {n : Nat} {v : Term} (h : Hd n (X ⬝ K ⬝ I) v)
    {w : Term} (hw : Occ w v) {l1 l2 : List Term} {e : Term} (he : args w = l1 ++ e :: l2)
    (hk : KF e) (hg : Gr e) : KF (hd w) ∧ ∀ c ∈ l1, KF c := by
  have hn : Occ (on (hd w) l1 ⬝ e) v := by
    refine occ_trans ?_ hw
    have := occ_prefix (hd w) l1 l2 e
    rwa [← he, on_hd_args] at this
  have := cl_of_start hX h _ hn hk hg
  rw [kf_on] at this; exact this

/-- **THE WALL FOR THE ORDER (RETURNER, STATE).**  In the run of `X K I` (`K` the returner, `I` the
state), nowhere and at no time is a term headed by `K` applied to an argument that is free of `K`
and holds a closed prefix on an `I`-ending term. -/
theorem k_never_gets_free_growth {X : Term} (hX : PureS X) {n : Nat} {v : Term}
    (h : Hd n (X ⬝ K ⬝ I) v) {w : Term} (hw : Occ w v) (hk : hd w = K) {e : Term}
    (he : e ∈ args w) (hkf : KF e) : ¬ Gr e := by
  intro hg
  obtain ⟨l1, l2, hl⟩ := List.append_of_mem he
  have := (left_of_growth hX h hw hl hkf hg).1
  rw [hk] at this; exact this .refl

theorem num_I_rl : ∀ {m k : Nat} {N : Term}, Num I m k N → Mono N → rl N = I := by
  intro m k N hN
  induction hN with
  | zero => intro _; rfl
  | unit _ ih => intro hm; exact ih hm.2.2.2.2
  | hand d _ ih =>
    intro hm
    have := hm.1; simp only [rl_app] at this; rw [ih hm.2.1.2.2] at this
    exact rank2 this
theorem num_I_gr : ∀ {m k : Nat} {N : Term}, Num I m k N → 1 ≤ m → Mono N → Gr N := by
  intro m k N hN
  induction hN with
  | zero => intro h; cases h
  | @unit n h N' hN' _ =>
    intro _ hm
    exact ⟨un N', .refl, S ⬝ (S ⬝ (S ⬝ S)), S ⬝ N', rfl, .app .S (.app .S (.app .S .S)),
      by have e := num_I_rl hN' hm.2.2.2.2; exact e⟩
  | @hand n h N' a _ ih =>
    intro h1 hm
    obtain ⟨p, hp, hpo⟩ := ih h1 hm.2.1.2.2
    exact ⟨p, .left (.right hp), hpo⟩

/-- **The returner is never handed a grown state that does not hold the returner.**  In the run of
`X K I`, no term headed by `K`, anywhere and at any time, has as an argument a counter on `I` with at
least one unit (any units and handles) that is free of `K`. -/
theorem k_never_gets_free_counter {X : Term} (hX : PureS X) {n : Nat} {v : Term}
    (h : Hd n (X ⬝ K ⬝ I) v) {w : Term} (hw : Occ w v) (hk : hd w = K) {C : Term} {m k : Nat}
    (hC : Num I (m + 1) k C) (hc : C ∈ args w) (hkf : KF C) : False := by
  have hm : Mono C := mono_occ (occ_trans (by
      have := occ_mem (args w) (hd w) hc; rwa [on_hd_args] at this) hw) (GrowthWall.mono_of_run hX h)
  exact k_never_gets_free_growth hX h hw hk hc hkf (num_I_gr hC (Nat.succ_le_succ (Nat.zero_le _)) hm)

end GrowthWall

