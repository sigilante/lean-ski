import Ski.RaceRound
open Term HnfS

/-!
# Words of first-takers: a program sees only the order in which the codes first occur and the last one, unless a tower comes as a later argument (UNIV-P4-FEEDBACK §113)

Notes: `notes/UNIV-P4-FEEDBACK.md` §83, §98, §113; `notes/checks/univ/fb136_raceround.py`.

**Setting.**  Plain head reduction; only `S` is contracted, `K` and `I` are inert.  `J e = S (S S e)`; `word b [e₁, …, eₙ] = J e₁ (J e₂ (⋯ (J eₙ b)))`; the count
`nm e b k` (`SelfCount`) is the word of `k` letters with the one code `e`.  Codes and bases are any terms.  Towers are `S`, `S S`, `S (S S)`, …
(`SlotToll.Tower`).  `Hits t`: `K` comes to the head in the run of `t`.  `Ends t`: the run ends in a head normal form with head `S`.  The proofs are on terms with
labelled leaves and unknowns (`SlotToll`, `Forget`).

**The main result**, `blind_word`: `P (word b es) a₁ ⋯ aₘ` for ANY term `P` and arguments `aⱼ` that are not towers (`m = 0` is allowed).  Whether `K` comes to the head
depends only on the order in which the codes in `es` first occur (`firsts`) and on the last code.  `blind_word_ends`: the same for `Ends`.  No condition on `P`
is needed, since `S x y z → x z (y z)` gives the word as arguments only the `aⱼ` and terms that hold the word, and none of these is a tower (an informal reading; the kernel proof does not rest on it).
* `word_short`, `finite_words`: so over a list `cs` of codes every word may be replaced by one of at most `cs.length + 1` letters, with the same verdict for all `P`, `b`, `aⱼ` as above, at once: so
  the words over finitely many codes fall into finitely many classes, each class having one verdict in every such program, however long the word is.
* `blind`, `blind_ends`, `blind_stops`: the case of one code: `P (nm e b i) a₁ ⋯ aₘ` has the same verdict for all `i ≥ 1`.  `blind_stops` is for `Race.Stops`, on terms
  over `S` and `K`, where a run that stops is one of `Hits` and `Ends` (`stops_or`).  `blind_base`: the case `b = P`.  `blind_turn`: a count run on its successor.
* `blind_V`: the count `V k` of `SteeredLoop` is a word with the TWO codes `c` and `rd` (`V_word`); the same verdict for all `k ≥ 1`.  This says nothing about calls in which
  a tower comes after `V k` or is its visitor.
* `invisible`, `invisible_ends`, `invisible_stops`: the general form.  `Same t t'`: `t'` is `t` with some words changed into others that are alike, at any places, independently,
  each on its own base; where the function part of an application is changed, its argument must not be a tower.
* `same_end`: if the run of `t` ends with head `S`, the run of `t'` ends after the SAME number of steps, and the ends are again `Same`.
* `visitor`: `nm e b i v r` for a visitor `v` that is no tower does not depend on `i ≥ 1` nor on `r`; `v` may hold the count itself.

**The slot and the arrival.**  `J e N v β` leads in `3` steps to `v (N v) (e v (N v)) β` (`letterJ`).  `core_dead`: if `v` is no tower, `β` is never touched.  `visit_no_nf`: and the
run does not end with head `S`.  `arrival`: if the unknown base comes to the head from one letter after `T` steps, it does so from `k` letters with the same code after `k T`
steps, for every `k ≥ 1`, with `v` on top and literally the same second entry.

**What a tower as the visitor can see of a count** (one code; `Hits` only; at least one entry `s` below the visitor).
* PROVED: `tower_S`: for the visitor `S` and a fixed `s`, the verdict is the same for all counts from `2` on, whatever lies below `s`.  `tower_big`: for every tower with three or
  more leaves it is the same for all counts from `2` on, whatever `s` and the entries below are.
* NOT PROVED: the visitor `S S`; and the step from these visitors to arbitrary contexts, that is, `blind` from `2` on without the condition on the `aⱼ`.  For both there is only a
  sketch; random tests found no change after `2`, but no script for them is kept in the notes.

**The conditions are needed.**  `blind_needs`: `P = S` with the later arguments `K` and `S` tells `1` from `2`.  `tower_sees`: so does the visitor `S`.  `zero_seen`: `0` can be told from `1`.
`order_seen`, `last_seen`: the order of the codes and the last code can both be seen, with no tower as an argument.

**How it can be used.**  `P`, `b` and the `aⱼ` are the same for the words that are compared; nothing else in the term may depend on the word, other than through words that
are alike.  But the result can be used at each `k` separately: `P_k (nm e b_k k) as_k`, `k ≥ 1`, has the verdict of `P_k (nm e b_k 1) as_k`.  The count adds nothing; `P_k`,
`b_k` and `as_k` may still carry information.  Several counts with different codes may be changed at once.

**Idea of the proof.**  Let two words meet the same visitor `v`.  A letter makes `v (N v) (e v (N v))`, with `N` the rest.  As long as `N` is not at the head, the rest does not
matter.  When it is, it is applied to `v` again, above a tail that is dead.  So a letter whose code was met before, and let `v` pass, lets it pass again; only the last letter
gives the base its entries.  The induction is on the length of the given run, and on the rules for the two lists (`Rel`, `rel_iff`).

**What this is not.**  The results are about verdicts, with `K` inert.  For `Hits` the numbers of steps differ, and what is left at the end may still contain the word.
A run that comes to the head `I` is neither `Hits` nor `Ends`; `claim` covers it (unknown `1`), but there is no theorem for terms.  Not covered: race letters `l c` (they can be compared,
`RaceRound`) and the letters of `DoubleLetter`.  Nothing is said about universality.
-/

namespace Invisible
open ParityReader ParityStack SteeredLoop SlotToll Forget
open HeadTypes (Hits)
open SelfCount (nm)

local infixl:70 " ∙ " => LT.app

/-! ## The slot of a letter `J` -/

/-- The leaf `S`. -/
def o : LT := .leaf (none, 0)

/-- The letter `J e` on the rest `N`. -/
def Jt (e N : LT) : LT := o ∙ (o ∙ o ∙ e) ∙ N

/-- `k` letters `J e` on `b`. -/
def zn (e b : LT) : Nat → LT
  | 0 => b
  | k + 1 => Jt e (zn e b k)

/-- What a letter makes of its visitor: `v (N v) (e v (N v))`. -/
def core (e N v : LT) : LT := v ∙ (N ∙ v) ∙ (e ∙ v ∙ (N ∙ v))

theorem letterJ (e N v : LT) (r : List LT) : Run [(none, 0), (none, 0), (none, 0)] (st (Jt e N) (v :: r)) (st (core e N v) r) := by
  have h := (one 0 (o ∙ o ∙ e) N v r).trans ((one 0 o e v ((N ∙ v) :: r)).trans (one 0 v (e ∙ v) (N ∙ v) r))
  rw [core, st_app, st_app]; exact h

/-- **The law of the slot.**  If the visitor `v` of a letter `J e` is not a tower, the entries below it are never touched, whatever the
shape of `v`, the code `e` and the rest `N`. -/
theorem core_dead (e N : LT) {v : LT} (hv : ¬ Sig v) (β : List LT) : Dead β (st (core e N v) β) := by
  intro hs s h
  have nN : ¬ Sig (N ∙ v) := not_sig_app hv
  refine never_run h (args v) [N ∙ v, e ∙ v ∙ (N ∙ v)] (by rw [core, st_app, st_app]; rfl) ?_ (.inr ⟨Nat.le_refl _, ?_⟩)
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact nN
    · exact not_sig_app nN
  · have : ons (.leaf (hd v)) (args v) = v := by have := ons_args v []; rwa [List.append_nil] at this
    exact fun h => hv (this ▸ h)

theorem dead_nil (s : St) : Dead [] s := fun _ s' _ => ⟨s'.2, (List.append_nil _).symm⟩

/-- A run that brings the unknown `u` to the head, in at most `n` steps. -/
def Rch (n : Nat) (s : St) (u : Nat) : Prop := ∃ hs s', Run hs s s' ∧ s'.1.1 = some u ∧ hs.length ≤ n

theorem Rch.after {n : Nat} {a b : St} {u : Nat} {hs : List Lf} (h : Run hs a b) (h' : Rch n b u) : Rch (hs.length + n) a u :=
  let ⟨gs, s', a1, a2, a3⟩ := h'; ⟨hs ++ gs, s', h.trans a1, a2, by rw [List.length_append]; omega⟩

theorem Rch.drop {n : Nat} {a b : St} {u : Nat} {hs : List Lf} (h : Run hs a b) (h' : Rch n a u) : hs.length ≤ n ∧ Rch (n - hs.length) b u := by
  obtain ⟨gs, s', a1, a2, a3⟩ := h'
  obtain ⟨ks, rfl, hk⟩ := h.rest a1 a2
  rw [List.length_append] at a3
  exact ⟨by omega, ks, s', hk, a2, by omega⟩

/-- A dead tail can be exchanged. -/
theorem swap {n : Nat} {t : LT} (hd : ∀ β, Dead β (st t β)) (β β' : List LT) {u : Nat} (h : Rch n (st t β) u) : Rch n (st t β') u := by
  obtain ⟨hs, s', a1, a2, a3⟩ := h
  obtain ⟨V, _, h2⟩ := twin (β' := β') a1 (args t) rfl (hd β) (hd β')
  exact ⟨hs, _, h2, a2, a3⟩

/-! ## A term for an unknown -/

/-- The state with `X` for the unknown `x`, also if `x` is at the head. -/
def pt (x : Nat) (X : LT) (s : St) : St := st (put x X (.leaf s.1)) (s.2.map (put x X))

theorem pt_st (x : Nat) (X : LT) : ∀ (t : LT) (r : List LT), pt x X (st t r) = st (put x X t) (r.map (put x X))
  | .leaf _, _ => rfl
  | .app f a, r => by rw [st_app, pt_st x X f, List.map_cons, put_app, st_app]

theorem pt_ne {x : Nat} {X : LT} {s : St} (h : mk x s.1 = false) : pt x X s = (s.1, s.2.map (put x X)) := by
  rw [pt, put_free (t := .leaf s.1) h]; rfl

theorem pt_run (x : Nat) (X : LT) {hs : List Lf} {s s' : St} (h : Run hs s s') : Run hs (pt x X s) (pt x X s') := by
  induction h with
  | nil _ => exact .nil _
  | @cons s s₁ s₂ hs h1 _ ih =>
    obtain ⟨l, a, b, c, r, rfl, rfl⟩ := stp_S h1
    rw [pt_st] at ih
    rw [pt_ne (s := ((none, l), a :: b :: c :: r)) rfl]
    exact (one l (put x X a) (put x X b) (put x X c) (r.map (put x X))).trans ih

/-- A run of the state with `X` for `x` follows the run with `x`, up to the first time `x` is at the head there. -/
theorem lift_or {x : Nat} {X : LT} {u : Nat} {hs : List Lf} {a b : St} (h : Run hs a b) : ∀ s, a = pt x X s → b.1.1 = some u →
    (∃ s', Run hs s s' ∧ s'.1.1 = some u) ∨
    ∃ hs₁ hs₂ s₁, hs = hs₁ ++ hs₂ ∧ Run hs₁ s s₁ ∧ s₁.1.1 = some x ∧ Run hs₂ (pt x X s₁) b := by
  induction h with
  | nil a =>
    intro s e hu
    cases hx : mk x s.1 with
    | true => exact .inr ⟨[], [], s, rfl, .nil s, of_decide_eq_true hx, e ▸ .nil _⟩
    | false => rw [e, pt_ne hx] at hu; exact .inl ⟨s, .nil s, hu⟩
  | @cons a a₁ b hs h1 h2 ih =>
    intro s e hu
    cases hx : mk x s.1 with
    | true => exact .inr ⟨[], _, s, rfl, .nil s, of_decide_eq_true hx, e ▸ .cons h1 h2⟩
    | false =>
      rw [pt_ne hx] at e
      obtain ⟨l, y₁, y₂, y₃, r, rfl, rfl⟩ := stp_S h1
      obtain ⟨q, w⟩ := s
      obtain rfl : (none, l) = q := congrArg Prod.fst e
      match w, congrArg Prod.snd e with
      | x₀ :: y₀ :: z₀ :: r₀, e2 =>
        simp only [List.map_cons, List.cons.injEq] at e2
        obtain ⟨rfl, rfl, rfl, rfl⟩ := e2
        have o := one l x₀ y₀ z₀ r₀
        rcases ih (st x₀ (z₀ :: (y₀ ∙ z₀) :: r₀)) (by rw [pt_st]; rfl) hu with ⟨s', h3, h4⟩ | ⟨hs₁, hs₂, s₁, rfl, h3, h4, h5⟩
        · exact .inl ⟨s', o.trans h3, h4⟩
        · exact .inr ⟨(none, l) :: hs₁, hs₂, s₁, rfl, o.trans h3, h4, h5⟩

/-- All large unknowns are fresh. -/
theorem fresh : ∀ t : LT, ∃ B, ∀ x, B ≤ x → has (mk x) t = false
  | .leaf (none, _) => ⟨0, fun _ _ => rfl⟩
  | .leaf (some n, _) => ⟨n + 1, fun x hx => decide_eq_false fun h => by have := Option.some.inj h; omega⟩
  | .app f a => by
    obtain ⟨B, hB⟩ := fresh f
    obtain ⟨C, hC⟩ := fresh a
    exact ⟨B + C, fun x hx => has_app.mpr ⟨hB x (by omega), hC x (by omega)⟩⟩

/-! ## The unknown rest is only ever applied to the visitor -/

/-- The unknown `x`. -/
def X (x : Nat) : LT := .leaf (some x, 0)

/-- The unknown `x` occurs only in `x v`. -/
inductive Own (x : Nat) (v : LT) : LT → Prop
  | free {t : LT} : has (mk x) t = false → Own x v t
  | own : Own x v (X x ∙ v)
  | app {f a : LT} : Own x v f → Own x v a → Own x v (f ∙ a)

/-- The same for a state. -/
def OwnS (x : Nat) (v : LT) (s : St) : Prop := (mk x s.1 = false ∧ ∀ w ∈ s.2, Own x v w) ∨ (s.1 = (some x, 0) ∧ ∃ V, s.2 = v :: V)

theorem own_st {x : Nat} {v t : LT} (h : Own x v t) : ∀ r : List LT, (∀ w ∈ r, Own x v w) → OwnS x v (st t r) := by
  have fr : ∀ {t : LT}, has (mk x) t = false → ∀ r : List LT, (∀ w ∈ r, Own x v w) → OwnS x v (st t r) := by
    intro t
    induction t with
    | leaf q => exact fun h r hr => .inl ⟨h, hr⟩
    | app f a ih _ =>
      intro h r hr
      rw [st_app]
      exact ih (has_app.mp h).1 _ fun w hw => (List.mem_cons.mp hw).elim (fun e => e ▸ .free (has_app.mp h).2) (hr w)
  induction h with
  | free h => exact fr h
  | own => exact fun r _ => .inr ⟨rfl, r, rfl⟩
  | app _ ha ih _ =>
    intro r hr
    rw [st_app]
    exact ih _ fun w hw => (List.mem_cons.mp hw).elim (fun e => e ▸ ha) (hr w)

theorem own_run {x : Nat} {v : LT} {hs : List Lf} {s s' : St} (h : Run hs s s') : OwnS x v s → OwnS x v s' := by
  induction h with
  | nil _ => exact id
  | cons h1 _ ih =>
    intro h
    obtain ⟨l, a, b, c, r, rfl, rfl⟩ := stp_S h1
    rcases h with ⟨_, h⟩ | ⟨h, _⟩
    · refine ih (own_st (h a (by simp)) _ fun w hw => ?_)
      simp only [List.mem_cons] at hw
      rcases hw with rfl | rfl | hw
      · exact h _ (by simp)
      · exact .app (h b (by simp)) (h c (by simp))
      · exact h w (by simp [hw])
    · cases h

/-- When the rest comes to the head, the visitor is its first argument. -/
theorem arrives {x : Nat} {e v : LT} (he : has (mk x) e = false) (hv : has (mk x) v = false) {hs : List Lf} {s : St}
    (h : Run hs (st (core e (X x) v) []) s) (hx : s.1.1 = some x) : ∃ V, s = ((some x, 0), v :: V) := by
  have h0 : Own x v (core e (X x) v) := .app (.app (.free hv) .own) (.app (.app (.free he) (.free hv)) .own)
  rcases own_run h (own_st h0 [] fun _ h => absurd h List.not_mem_nil) with ⟨h1, _⟩ | ⟨h1, V, h2⟩
  · exact absurd (decide_eq_true hx) (by rw [show decide (s.1.1 = some x) = false from h1]; exact Bool.false_ne_true)
  · exact ⟨V, Prod.ext h1 h2⟩

theorem put_core {x : Nat} {N e v : LT} (he : has (mk x) e = false) (hv : has (mk x) v = false) :
    put x N (core e (X x) v) = core e N v := by
  rw [core, put_app, put_app, put_app, put_app, put_app, put_app, put_free he, put_free hv, X, put_un]; rfl

/-- One layer: if the unknown rest comes to the head, any rest `N` does, on the same visitor. -/
theorem layer {x : Nat} {e v : LT} (he : has (mk x) e = false) (hv : has (mk x) v = false) {n : Nat} (N : LT)
    (h : Rch n (st (core e (X x) v) []) x) : ∃ hs V, hs.length ≤ n ∧ Run hs (st (core e N v) []) (st N (v :: V)) := by
  obtain ⟨hs, s, h1, h2, h3⟩ := h
  obtain ⟨V, rfl⟩ := arrives he hv h1 h2
  have h4 := pt_run x N h1
  rw [pt_st, put_core he hv, List.map_nil] at h4
  refine ⟨hs, V.map (put x N), h3, ?_⟩
  have e5 : pt x N ((some x, 0), v :: V) = st N (v :: V.map (put x N)) := by rw [pt, put_un, List.map_cons, put_free hv]
  exact e5 ▸ h4

/-! ## Words -/

/-- The word of letters `J e`, `e` in the list, on `b`. -/
def wd (b : LT) : List LT → LT
  | [] => b
  | e :: es => Jt e (wd b es)

/-- `Rel A es es'`: the same order of first occurrences outside `A`, and the same last entry; as rules (`rel_iff`). -/
inductive Rel {α : Type} : List α → List α → List α → Prop
  | one {A : List α} (e : α) : Rel A [e] [e]
  | skipR {A es t' : List α} {e : α} : e ∈ A → Rel A es t' → Rel A es (e :: t')
  | skipL {A t es' : List α} {e : α} : e ∈ A → Rel A t es' → Rel A (e :: t) es'
  | both {A t t' : List α} {e : α} : Rel (e :: A) t t' → Rel A (e :: t) (e :: t')
  | oneR {A t' : List α} {e : α} : Rel (e :: A) [e] t' → Rel A [e] (e :: t')
  | oneL {A t : List α} {e : α} : Rel (e :: A) t [e] → Rel A (e :: t) [e]

theorem Rel.symm {α : Type} {A es es' : List α} (h : Rel A es es') : Rel A es' es := by
  induction h with
  | one e => exact .one e
  | skipR h _ ih => exact .skipL h ih
  | skipL h _ ih => exact .skipR h ih
  | both _ ih => exact .both ih
  | oneR _ ih => exact .oneL ih
  | oneL _ ih => exact .oneR ih

theorem Rel.map {α β : Type} (f : α → β) {A es es' : List α} (h : Rel A es es') : Rel (A.map f) (es.map f) (es'.map f) := by
  induction h with
  | one e => exact .one _
  | skipR h _ ih => exact .skipR (List.mem_map_of_mem h) ih
  | skipL h _ ih => exact .skipL (List.mem_map_of_mem h) ih
  | both _ ih => exact .both ih
  | oneR _ ih => exact .oneR ih
  | oneL _ ih => exact .oneL ih

theorem Rel.ne {α : Type} {A es es' : List α} (h : Rel A es es') : (∃ e t, es = e :: t) ∧ ∃ e t, es' = e :: t := by
  induction h with
  | one e => exact ⟨⟨_, _, rfl⟩, _, _, rfl⟩
  | skipR _ _ ih => exact ⟨ih.1, _, _, rfl⟩
  | skipL _ _ ih => exact ⟨⟨_, _, rfl⟩, ih.2⟩
  | both _ _ => exact ⟨⟨_, _, rfl⟩, _, _, rfl⟩
  | oneR _ _ => exact ⟨⟨_, _, rfl⟩, _, _, rfl⟩
  | oneL _ _ => exact ⟨⟨_, _, rfl⟩, _, _, rfl⟩

/-- The entries that are not in `A`, each once, in the order of their first occurrences. -/
def firsts {α : Type} [DecidableEq α] : List α → List α → List α
  | _, [] => []
  | A, e :: es => if e ∈ A then firsts A es else e :: firsts (e :: A) es

theorem firsts_in {α : Type} [DecidableEq α] {A : List α} {e : α} (h : e ∈ A) (es : List α) : firsts A (e :: es) = firsts A es := if_pos h
theorem firsts_out {α : Type} [DecidableEq α] {A : List α} {e : α} (h : e ∉ A) (es : List α) : firsts A (e :: es) = e :: firsts (e :: A) es := if_neg h

/-- The rules say what they should. -/
theorem rel_of {α : Type} [DecidableEq α] : ∀ (n : Nat) (A es es' : List α), es.length + es'.length ≤ n → es ≠ [] → es' ≠ [] →
    firsts A es = firsts A es' → es.getLast? = es'.getLast? → Rel A es es'
  | _, _, [], _, _, h, _, _, _ => absurd rfl h
  | _, _, _ :: _, [], _, _, h, _, _ => absurd rfl h
  | 0, _, _ :: _, _ :: _, h, _, _, _, _ => absurd h (by simp)
  | n + 1, A, e :: t, e' :: t', hn, _, _, h1, h2 => by
    simp only [List.length_cons] at hn
    by_cases he : e ∈ A
    · match t, h1, h2, hn with
      | e₂ :: t, h1, h2, hn =>
        rw [firsts_in he] at h1
        rw [List.getLast?_cons_cons] at h2
        exact .skipL he (rel_of n A (e₂ :: t) (e' :: t') (by simp only [List.length_cons] at hn ⊢; omega) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) h1 h2)
      | [], h1, h2, hn =>
        by_cases he' : e' ∈ A
        · match t', h1, h2, hn with
          | [], _, h2, _ => cases h2; exact .one e
          | e₂ :: t', h1, h2, hn =>
            rw [firsts_in he'] at h1
            rw [List.getLast?_cons_cons] at h2
            exact .skipR he' (rel_of n A [e] (e₂ :: t') (by simp only [List.length_cons] at hn ⊢; omega) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) h1 h2)
        · rw [firsts_in he, firsts_out he'] at h1; cases h1
    · by_cases he' : e' ∈ A
      · match t', h1, h2, hn with
        | [], h1, _, _ => rw [firsts_out he, firsts_in he'] at h1; cases h1
        | e₂ :: t', h1, h2, hn =>
          rw [firsts_in he'] at h1
          rw [List.getLast?_cons_cons (a := e')] at h2
          exact .skipR he' (rel_of n A (e :: t) (e₂ :: t') (by simp only [List.length_cons] at hn ⊢; omega) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) h1 h2)
      · rw [firsts_out he, firsts_out he'] at h1
        injection h1 with h0 h1
        subst h0
        have hm : e ∈ e :: A := List.mem_cons_self ..
        match t, t', h1, h2, hn with
        | [], [], _, _, _ => exact .one e
        | [], e₂ :: t', h1, h2, hn =>
          rw [List.getLast?_cons_cons] at h2
          exact .oneR (rel_of n _ [e] (e₂ :: t') (by simp only [List.length_cons, List.length_nil] at hn ⊢; omega) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
            ((firsts_in hm []).trans h1) h2)
        | e₂ :: t, [], h1, h2, hn =>
          rw [List.getLast?_cons_cons] at h2
          exact .oneL (rel_of n _ (e₂ :: t) [e] (by simp only [List.length_cons, List.length_nil] at hn ⊢; omega) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
            (h1.trans (firsts_in hm []).symm) h2)
        | e₂ :: t, e₃ :: t', h1, h2, hn =>
          rw [List.getLast?_cons_cons, List.getLast?_cons_cons] at h2
          exact .both (rel_of n _ (e₂ :: t) (e₃ :: t') (by simp only [List.length_cons] at hn ⊢; omega) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) h1 h2)

theorem Rel.spec {α : Type} [DecidableEq α] {A es es' : List α} (h : Rel A es es') : firsts A es = firsts A es' ∧ es.getLast? = es'.getLast? := by
  have last : ∀ {A es es' : List α} (e : α), Rel A es es' → (e :: es).getLast? = es.getLast? ∧ (e :: es').getLast? = es'.getLast? := by
    intro A es es' e h
    obtain ⟨⟨_, _, rfl⟩, _, _, rfl⟩ := h.ne
    exact ⟨List.getLast?_cons_cons, List.getLast?_cons_cons⟩
  have fc : ∀ {A t t' : List α} (e : α), firsts (e :: A) t = firsts (e :: A) t' → firsts A (e :: t) = firsts A (e :: t') := by
    intro A t t' e h
    by_cases he : e ∈ A
    · have mono : ∀ (t A B : List α), (∀ x, x ∈ A ↔ x ∈ B) → firsts A t = firsts B t := by
        intro t
        induction t with
        | nil => exact fun _ _ _ => rfl
        | cons a t ih =>
          intro A B h
          by_cases ha : a ∈ A
          · rw [firsts_in ha, firsts_in ((h a).mp ha), ih A B h]
          · rw [firsts_out ha, firsts_out (fun h' => ha ((h a).mpr h')), ih (a :: A) (a :: B) fun x => by rw [List.mem_cons, List.mem_cons, h x]]
      have m : ∀ x, x ∈ A ↔ x ∈ e :: A := fun x => ⟨List.mem_cons_of_mem _, fun h => (List.mem_cons.mp h).elim (fun h => h ▸ he) id⟩
      rw [firsts_in he, firsts_in he, mono t _ _ m, mono t' _ _ m, h]
    · rw [firsts_out he, firsts_out he, h]
  induction h with
  | one e => exact ⟨rfl, rfl⟩
  | skipR ha h ih => exact ⟨by rw [firsts_in ha, ih.1], by rw [(last _ h).2, ih.2]⟩
  | skipL ha h ih => exact ⟨by rw [firsts_in ha, ih.1], by rw [(last _ h).1, ih.2]⟩
  | both h ih => exact ⟨fc _ ih.1, by rw [(last _ h).1, (last _ h).2, ih.2]⟩
  | oneR h ih => exact ⟨fc _ ((firsts_in (List.mem_cons_self ..) []).symm.trans ih.1), by rw [(last _ h).2, ih.2]⟩
  | oneL h ih => exact ⟨fc _ (ih.1.trans (firsts_in (List.mem_cons_self ..) [])), by rw [(last _ h).1, ih.2]⟩

/-- Two lists of codes that cannot be told apart: the codes have the same order of first occurrences, and the last code is the same. -/
def Alike (es es' : List Term) : Prop := firsts [] es = firsts [] es' ∧ es.getLast? = es'.getLast?

theorem rel_iff (es es' : List Term) : Rel [] es es' ↔ es ≠ [] ∧ Alike es es' := by
  constructor
  · intro h
    obtain ⟨⟨_, _, h1⟩, _⟩ := h.ne
    exact ⟨h1 ▸ List.cons_ne_nil _ _, h.spec⟩
  · rintro ⟨h, h1, h2⟩
    refine rel_of _ [] es es' (Nat.le_refl _) h ?_ h1 h2
    rintro rfl
    match es, h, h2 with
    | [], h, _ => exact h rfl
    | e :: t, _, h2 => rw [List.getLast?_eq_some_getLast (List.cons_ne_nil e t)] at h2; cases h2

/-! ## Terms that differ in words only -/

/-- **The same up to words.**  `t'` comes from `t` by changing words of letters `J` into others that are alike, at any places, each on
its own base; and where `f` differs from `f'`, its argument is not a tower. -/
inductive R : LT → LT → Prop
  | refl (t : LT) : R t t
  | num {b e e' : LT} {t t' : List LT} : Rel [] (e :: t) (e' :: t') → R (wd b (e :: t)) (wd b (e' :: t'))
  | app {f f' a a' : LT} : R f f' → R a a' → (f = f' ∨ (¬ Sig a ∧ ¬ Sig a')) → R (f ∙ a) (f' ∙ a')

theorem R.symm {t t' : LT} (h : R t t') : R t' t := by
  induction h with
  | refl t => exact .refl t
  | num h => exact .num h.symm
  | app _ _ c ih1 ih2 => exact .app ih1 ih2 (c.imp Eq.symm And.symm)

theorem Jt_not_sig (e N : LT) : ¬ Sig (Jt e N) := fun h => by cases h

/-- A tower holds no word. -/
theorem R.sig {t t' : LT} (h : R t t') : Sig t → t = t' := by
  induction h with
  | refl _ => exact fun _ => rfl
  | num _ => exact fun h => absurd h (Jt_not_sig _ _)
  | @app f f' a a' h1 _ c _ ih2 =>
    intro h
    have ha := h.arg
    rcases c with rfl | c
    · rw [ih2 ha]
    · exact absurd ha c.1

/-- Different terms that are the same up to words are no towers. -/
theorem R.ns {t t' : LT} (h : R t t') : t = t' ∨ (¬ Sig t ∧ ¬ Sig t') := by
  by_cases h' : t = t'
  · exact .inl h'
  · exact .inr ⟨fun hs => h' (h.sig hs), fun hs => h' (h.symm.sig hs).symm⟩

/-- The contractum. -/
theorem R.step {x x' y y' z z' : LT} (hx : R x x') (hy : R y y') (hz : R z z')
    (c : (x = x' ∧ y = y') ∨ (¬ Sig z ∧ ¬ Sig z')) : R (x ∙ z ∙ (y ∙ z)) (x' ∙ z' ∙ (y' ∙ z')) := by
  refine .app (.app hx hz (c.imp And.left id)) (.app hy hz (c.imp And.right id)) ?_
  rcases c with ⟨rfl, rfl⟩ | c
  · rcases hz.ns with rfl | h
    · exact .inl rfl
    · exact .inr ⟨not_sig_app h.1, not_sig_app h.2⟩
  · exact .inr ⟨not_sig_app c.1, not_sig_app c.2⟩

theorem R.core {e N N' v v' : LT} (hN : R N N') (h : R v v') (nv : ¬ Sig v) (nv' : ¬ Sig v') :
    R (core e N v) (core e N' v') := by
  have h1 : R (N ∙ v) (N' ∙ v') := .app hN h (.inr ⟨nv, nv'⟩)
  have n1 : ¬ Sig (N ∙ v) ∧ ¬ Sig (N' ∙ v') := ⟨not_sig_app nv, not_sig_app nv'⟩
  exact .app (.app h h1 (.inr n1)) (.app (.app (.refl e) h (.inl rfl)) h1 (.inr n1)) (.inr ⟨not_sig_app n1.1, not_sig_app n1.2⟩)

/-- The part at the head may be replaced. -/
theorem R.repl : ∀ (E : List LT) (r t' : LT), 2 ≤ (args r).length → R (ons r E) t' →
    ∃ r' E', t' = ons r' E' ∧ R r r' ∧ ∀ w w', R w w' → (r = r' → w = w') → R (ons w E) (ons w' E')
  | [], r, t', _, h => ⟨t', [], rfl, h, fun _ _ h _ => h⟩
  | a :: E, r, t', hr, h => by
    obtain ⟨p, E', rfl, h1, h2⟩ := R.repl E (r ∙ a) t' (by simp [args]; omega) h
    have key : ∃ r' a', p = r' ∙ a' ∧ R r r' ∧ R a a' ∧ (r = r' ∨ (¬ Sig a ∧ ¬ Sig a')) := by
      generalize ep : r ∙ a = p' at h1
      cases h1 with
      | refl _ => exact ⟨r, a, ep.symm, .refl r, .refl a, .inl rfl⟩
      | num _ => injection ep with e1 _; subst e1; simp [o, args] at hr
      | app a1 a2 a3 => injection ep with e1 e2; subst e1; subst e2; exact ⟨_, _, rfl, a1, a2, a3⟩
    obtain ⟨r', a', rfl, k1, k2, k3⟩ := key
    refine ⟨r', a' :: E', rfl, k1, fun w w' hw hc => h2 (w ∙ a) (w' ∙ a') (.app hw k2 (k3.imp hc id)) fun h => ?_⟩
    injection h with e1 e2
    rw [hc e1, e2]

/-! ## The simulation -/

/-- The claim for runs of at most `n` steps. -/
def Cl (n : Nat) : Prop := ∀ t t' u, R t t' → Rch n (st t []) u → ∃ m, Rch m (st t' []) u

/-- The letter `J a` lets `v` pass. -/
def Pa (a v : LT) : Prop := ∃ x m, has (mk x) a = false ∧ has (mk x) v = false ∧ Rch m (st (core a (X x) v) []) x

/-- From the part that a letter makes to the letter; the entries below do not matter. -/
theorem up {a N v : LT} (nv : ¬ Sig v) (E : List LT) {u : Nat} (h : ∃ m, Rch m (st (core a N v) []) u) : ∃ m, Rch m (st (Jt a N) (v :: E)) u :=
  let ⟨_, h⟩ := h; ⟨_, Rch.after (letterJ a N v E) (swap (core_dead a _ nv) [] E h)⟩

/-- A letter that lets `v` pass does so for every rest. -/
theorem pass {a v : LT} (h : Pa a v) (nv : ¬ Sig v) (N : LT) (E : List LT) {u : Nat} (h' : ∀ V, ∃ m, Rch m (st N (v :: V)) u) :
    ∃ m, Rch m (st (Jt a N) (v :: E)) u := by
  obtain ⟨x, m, h1, h2, h3⟩ := h
  obtain ⟨hs, V, _, h4⟩ := layer h1 h2 N h3
  obtain ⟨m', h5⟩ := h' V
  exact up nv E ⟨_, Rch.after h4 h5⟩

/-- The first letter: the run is decided in it, whatever the rest; or it passes on the visitor. -/
theorem cut {e N v : LT} (nv : ¬ Sig v) {x u n : Nat} (he : has (mk x) e = false) (hv : has (mk x) v = false) {E : List LT}
    (h : Rch n (st (Jt e N) (v :: E)) u) : 3 ≤ n ∧ (Rch (n - 3) (st (core e (X x) v) []) u ∨
      (Rch (n - 3) (st (core e (X x) v) []) x ∧ ∃ V, Rch (n - 3) (st N (v :: V)) u)) := by
  obtain ⟨hn, h⟩ := h.drop (letterJ e N v E)
  have h := swap (core_dead e _ nv) E [] h
  simp only [List.length_cons, List.length_nil] at h hn
  refine ⟨hn, ?_⟩
  obtain ⟨hs, s, h1, h2, h3⟩ := h
  rcases lift_or (x := x) h1 (st (core e (X x) v) []) (by rw [pt_st, put_core he hv]; rfl) h2 with
    ⟨s', h4, h5⟩ | ⟨hs₁, hs₂, s₁, rfl, h4, h5, h6⟩
  · exact .inl ⟨hs, s', h4, h5, h3⟩
  · rw [List.length_append] at h3
    refine .inr ⟨⟨hs₁, s₁, h4, h5, by omega⟩, ?_⟩
    obtain ⟨V, rfl⟩ := arrives he hv h4 h5
    rw [pt, put_un, List.map_cons, put_free hv] at h6
    exact ⟨_, hs₂, s, h6, h2, by omega⟩

/-- A run that is decided within the letter is the same for every rest. -/
theorem fin {e v : LT} (nv : ¬ Sig v) {x u : Nat} (hx : u ≠ x) (he : has (mk x) e = false) (hv : has (mk x) v = false) (N : LT) (E : List LT)
    (h : ∃ m, Rch m (st (core e (X x) v) []) u) : ∃ m, Rch m (st (Jt e N) (v :: E)) u := by
  obtain ⟨m, gs, s'', h6, h7, h8⟩ := h
  refine up nv E ⟨m, gs, _, (by have := pt_run x N h6; rwa [pt_st, put_core he hv] at this), ?_, h8⟩
  rw [pt_ne (decide_eq_false (by rw [h7]; exact fun h => hx (Option.some.inj h)))]; exact h7

/-- A letter cannot both let `v` pass and decide the run. -/
theorem clash {e v : LT} {x u : Nat} (hx : u ≠ x) (h : Pa e v) (h' : ∃ m, Rch m (st (core e (X x) v) []) u) : False := by
  obtain ⟨y, m, h1, h2, h3⟩ := h
  obtain ⟨hs, V, _, h4⟩ := layer h1 h2 (X x) h3
  obtain ⟨_, gs, s, h5, h6, _⟩ := h'
  obtain ⟨ks, _, h7⟩ := h4.rest h5 h6
  obtain ⟨_, rfl⟩ := h7.stuck (n := x) rfl
  exact hx (Option.some.inj h6).symm

/-- **A word on a visitor that is not a tower**, given the claim for shorter runs.  `A` are codes whose letters are known to let the visitor
pass.  The entries `E`, `E'` below need not be related. -/
theorem visit {b : LT} : ∀ (n : Nat), (∀ m, m < n → Cl m) → ∀ (A es es' : List LT), Rel A es es' → ∀ (v v' : LT) (E E' : List LT) (u : Nat),
    R v v' → ¬ Sig v → ¬ Sig v' → (∀ a ∈ A, Pa a v') → Rch n (st (wd b es) (v :: E)) u → ∃ m, Rch m (st (wd b es') (v' :: E')) u := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ihn =>
  intro IH A es es' hr
  have fr : ∀ (e v v' : LT) (u : Nat), ∃ x, u ≠ x ∧ has (mk x) e = false ∧ has (mk x) v = false ∧ has (mk x) v' = false := by
    intro e v v' u
    obtain ⟨B₁, f1⟩ := fresh e
    obtain ⟨B₂, f2⟩ := fresh v
    obtain ⟨B₃, f3⟩ := fresh v'
    exact ⟨B₁ + B₂ + B₃ + u + 1, by omega, f1 _ (by omega), f2 _ (by omega), f3 _ (by omega)⟩
  have ext : ∀ {A : List LT} {e v' : LT}, Pa e v' → (∀ a ∈ A, Pa a v') → ∀ a ∈ e :: A, Pa a v' := fun h h' a ha =>
    (List.mem_cons.mp ha).elim (fun e => e ▸ h) (h' a)
  induction hr with
  | one e =>
    intro v v' E E' u hv nv nv' _ h
    obtain ⟨hn, h⟩ := h.drop (letterJ e b v E)
    have h := swap (core_dead e _ nv) E [] h
    simp only [List.length_cons, List.length_nil] at h hn
    exact up nv' E' (IH (n - 3) (by omega) _ _ u (.core (.refl b) hv nv nv') h)
  | skipR ha _ ih =>
    intro v v' E E' u hv nv nv' hA h
    exact pass (hA _ ha) nv' _ E' fun V => ih v v' E V u hv nv nv' hA h
  | @skipL A t es' e ha hr _ =>
    intro v v' E E' u hv nv nv' hA h
    obtain ⟨x, hx, he, h1, h2⟩ := fr e v v' u
    obtain ⟨hn, h | ⟨_, V, h⟩⟩ := cut nv he h1 h
    · exact (clash hx (hA _ ha) (IH (n - 3) (by omega) _ _ u (.core (.refl (X x)) hv nv nv') h)).elim
    · exact ihn (n - 3) (by omega) (fun m hm => IH m (by omega)) A t es' hr v v' V E' u hv nv nv' hA h
  | @both A t t' e hr _ =>
    intro v v' E E' u hv nv nv' hA h
    obtain ⟨x, hx, he, h1, h2⟩ := fr e v v' u
    obtain ⟨hn, h | ⟨h3, V, h⟩⟩ := cut nv he h1 h
    · exact fin nv' hx he h2 _ E' (IH (n - 3) (by omega) _ _ u (.core (.refl (X x)) hv nv nv') h)
    · obtain ⟨m, h4⟩ := IH (n - 3) (by omega) _ _ x (.core (.refl (X x)) hv nv nv') h3
      have hp : Pa e v' := ⟨x, m, he, h2, h4⟩
      exact pass hp nv' _ E' fun V' => ihn (n - 3) (by omega) (fun m hm => IH m (by omega)) _ t t' hr v v' V V' u hv nv nv' (ext hp hA) h
  | @oneR A t' e hr ih =>
    intro v v' E E' u hv nv nv' hA h0
    obtain ⟨x, hx, he, h1, h2⟩ := fr e v v' u
    obtain ⟨hn, h | ⟨h3, V, h⟩⟩ := cut nv he h1 h0
    · exact fin nv' hx he h2 _ E' (IH (n - 3) (by omega) _ _ u (.core (.refl (X x)) hv nv nv') h)
    · obtain ⟨m, h4⟩ := IH (n - 3) (by omega) _ _ x (.core (.refl (X x)) hv nv nv') h3
      have hp : Pa e v' := ⟨x, m, he, h2, h4⟩
      exact pass hp nv' _ E' fun V' => ih v v' E V' u hv nv nv' (ext hp hA) h0
  | @oneL A t e hr _ =>
    intro v v' E E' u hv nv nv' hA h
    obtain ⟨x, hx, he, h1, h2⟩ := fr e v v' u
    obtain ⟨hn, h | ⟨h3, V, h⟩⟩ := cut nv he h1 h
    · exact fin nv' hx he h2 _ E' (IH (n - 3) (by omega) _ _ u (.core (.refl (X x)) hv nv nv') h)
    · obtain ⟨m, h4⟩ := IH (n - 3) (by omega) _ _ x (.core (.refl (X x)) hv nv nv') h3
      have hp : Pa e v' := ⟨x, m, he, h2, h4⟩
      exact ihn (n - 3) (by omega) (fun m hm => IH m (by omega)) _ t [e] hr v v' V E' u hv nv nv' (ext hp hA) h

/-- **One step of two terms that are the same up to words**: both step, and stay the same up to words; or both have a word at the head,
with at least one letter, on a visitor that is not a tower. -/
theorem redexes {t t' : LT} (hR : R t t') {l : Nat} {x y z : LT} {E : List LT} (e2 : st t [] = ((none, l), x :: y :: z :: E)) :
    (∃ t₁, R (ons (x ∙ z ∙ (y ∙ z)) E) t₁ ∧ Run [(none, l)] (st t' []) (st t₁ [])) ∨
    ∃ b e₁ e₂ q₁ q₂ z' E', Rel [] (e₁ :: q₁) (e₂ :: q₂) ∧ R z z' ∧ ¬ Sig z ∧ ¬ Sig z' ∧ st t [] = st (wd b (e₁ :: q₁)) (z :: E) ∧ st t' [] = st (wd b (e₂ :: q₂)) (z' :: E') := by
  have et : t = ons (.leaf (none, l) ∙ x ∙ y ∙ z) E := by
    have h := ons_args t []
    rw [show hd t = (none, l) from congrArg Prod.fst e2, show args t ++ [] = x :: y :: z :: E from congrArg Prod.snd e2] at h
    exact h.symm
  subst et
  obtain ⟨r', E', rfl, k1, k2⟩ := hR.repl E _ _ (by simp [args])
  have go : ∀ x' y' z', r' = .leaf (none, l) ∙ x' ∙ y' ∙ z' → R x x' → R y y' → R z z' →
      ((x = x' ∧ y = y') ∨ (¬ Sig z ∧ ¬ Sig z')) →
      ∃ t₁, R (ons (x ∙ z ∙ (y ∙ z)) E) t₁ ∧ Run [(none, l)] (st (ons r' E') []) (st t₁ []) := by
    rintro x' y' z' rfl hx hy hz c
    refine ⟨_, k2 _ _ (R.step hx hy hz c) fun h => ?_, ?_⟩
    · injection h with h5 h6; injection h5 with h7 h8; injection h7 with _ h9; rw [h6, h8, h9]
    · rw [st_ons, st_ons, st_app, st_app, st_app, st_app, st_app]; exact one l x' y' z' E'
  generalize er : LT.leaf (none, l) ∙ x ∙ y ∙ z = r at k1
  cases k1 with
  | refl _ => exact .inl (go x y z er.symm (.refl _) (.refl _) (.refl _) (.inl ⟨rfl, rfl⟩))
  | num _ => injection er with h _; cases h
  | @app f f' a z' m1 hz c =>
    injection er with e3 e4; subst e4
    generalize ef : f = p at m1
    cases m1 with
    | refl _ => subst ef; subst e3; exact .inl (go x y z' rfl (.refl _) (.refl _) hz (.inl ⟨rfl, rfl⟩))
    | @num _ e₁ e₂ q₁ q₂ hq =>
      rw [ef] at e3
      have e5 : LT.leaf (none, l) ∙ x ∙ y = wd _ (e₁ :: q₁) := e3
      rcases c with c | c
      · exact .inl (go x y z' (by rw [← c, ef, ← e5]) (.refl _) (.refl _) hz (.inl ⟨rfl, rfl⟩))
      · exact .inr ⟨_, e₁, e₂, q₁, q₂, z', E', hq, hz, c.1, c.2, by rw [st_ons, st_app], by rw [st_ons, st_app]⟩
    | @app g g' b1 y' m2 hy d =>
      rw [ef] at e3 c
      injection e3 with e5 e6; subst e6
      generalize eg : g = p' at m2
      cases m2 with
      | refl _ =>
        subst eg; subst e5
        refine .inl (go x y' z' rfl (.refl _) hy hz (c.imp (fun h => ?_) id))
        injection h with _ h; exact ⟨rfl, h⟩
      | num _ => rw [eg] at e5; injection e5 with h _; cases h
      | @app g1 g2 x1 x' m3 hx _ =>
        rw [eg] at e5 c
        injection e5 with e7 e8; subst e8; subst e7
        generalize eq : LT.leaf (none, l) = p'' at m3
        cases m3 with
        | refl _ =>
          subst eq
          refine .inl (go x' y' z' rfl hx hy hz (c.imp (fun h => ?_) id))
          injection h with h h'; injection h with _ h; exact ⟨h, h'⟩
        | num _ => cases eq
        | app _ _ _ => cases eq

/-- **The simulation**: the same unknowns come to the head. -/
theorem claim : ∀ n, Cl n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n IH =>
  intro t t' u hR h
  obtain ⟨hs, s, h1, h2, h3⟩ := h
  have h0 := h1
  generalize ea : st t [] = a at h1
  cases h1 with
  | nil _ =>
    subst ea
    have : ∀ {t t' : LT}, R t t' → (hd t).1 = some u → hd t' = hd t := by
      intro t t' h
      induction h with
      | refl _ => exact fun _ => rfl
      | num _ => exact fun h => nomatch h
      | app _ _ _ ih _ => exact ih
    exact ⟨0, [], _, .nil _, (congrArg Prod.fst (this hR h2)).trans h2, Nat.le_refl _⟩
  | @cons _ s₁ _ hs g1 g2 =>
    obtain ⟨l, x, y, z, E, e1, rfl⟩ := stp_S g1
    rcases redexes hR (ea.trans e1) with ⟨t₁, h4, h5⟩ | ⟨b, e₁, e₂, q₁, q₂, z', E', hq, hz, nz, nz', e6, e7⟩
    · rw [List.length_cons] at h3
      obtain ⟨m, h6⟩ := IH (n - 1) (by omega) _ _ u h4 ⟨hs, s, by rw [st_ons, st_app, st_app]; exact g2, h2, by omega⟩
      exact ⟨_, Rch.after h5 h6⟩
    · rw [e7]; exact visit n IH [] _ _ hq z z' E E' u hz nz nz' (fun _ h => absurd h List.not_mem_nil) (e6 ▸ ⟨_, s, h0, h2, h3⟩)

/-! ## Head normal forms -/

/-- `S` at the head with fewer than three arguments. -/
def Nf (s : St) : Prop := s.1.1 = none ∧ s.2.length < 3

theorem Nf.stp {s s' : St} (h : Nf s) (h' : stp s = some s') : False := by
  obtain ⟨l, x, y, z, r, rfl, _⟩ := stp_S h'
  have := h.2; simp at this; omega

theorem nf_rest {hs gs : List Lf} {a b c : St} (h : Run hs a b) (h' : Run gs a c) (hc : Nf c) : ∃ ks, Run ks b c := by
  induction h generalizing gs with
  | nil _ => exact ⟨gs, h'⟩
  | cons h1 _ ih =>
    cases h' with
    | nil _ => exact (hc.stp h1).elim
    | cons h2 h3 => rw [h1] at h2; cases h2; exact ih h3

/-- A letter `J e` on a visitor that is not a tower has no head normal form with head `S`. -/
theorem visit_no_nf (e N : LT) {v : LT} (nv : ¬ Sig v) (E : List LT) {hs : List Lf} {s : St} (h : Run hs (st (Jt e N) (v :: E)) s) : ¬ Nf s := by
  intro hn
  obtain ⟨ks, h1⟩ := nf_rest (letterJ e N v E) h hn
  obtain ⟨V, h2, h3⟩ := twin (β' := [o, o, o]) h1 (args _) rfl (core_dead e N nv E) (core_dead e N nv _)
  obtain ⟨⟨q, l⟩, w⟩ := s
  obtain ⟨hq, hl⟩ := hn
  cases hq
  rw [show w = V ++ E from h2, List.length_append] at hl
  have d : Dead [o, o, o] ((none, l), V ++ [o, o, o]) := fun _ _ h => core_dead e N nv _ _ _ (h3.trans h)
  obtain ⟨x, y, z, r, h4⟩ := three (W := V ++ [o, o, o]) (by simp)
  rw [h4] at d
  obtain ⟨E', rfl, _⟩ := three_above (l := l) h4.symm d
  simp at hl; omega

/-- If the run ends with head `S`, the other run has the same length, and the ends are again the same up to words. -/
theorem claim_nf {hs : List Lf} {a s : St} (h : Run hs a s) (hn : Nf s) : ∀ t t', a = st t [] → R t t' →
    ∃ gs w w', gs.length = hs.length ∧ s = st w [] ∧ R w w' ∧ Run gs (st t' []) (st w' []) := by
  induction h with
  | nil s => rintro t t' rfl hR; exact ⟨[], t, t', rfl, rfl, hR, .nil _⟩
  | cons g1 g2 ih =>
    rintro t t' ea hR
    have h0 := Run.cons g1 g2
    obtain ⟨l, x, y, z, E, e1, rfl⟩ := stp_S g1
    rcases redexes hR (ea.symm.trans e1) with ⟨t₁, h4, h5⟩ | ⟨b, e₁, e₂, q₁, q₂, z', E', _, _, nz, _, e6, _⟩
    · obtain ⟨gs, w, w', h6, h7, h8, h9⟩ := ih hn _ t₁ (by rw [st_ons, st_app, st_app]) h4
      exact ⟨_, w, w', by rw [List.length_append, h6]; simp; omega, h7, h8, h5.trans h9⟩
    · rw [ea, e6] at h0; exact absurd hn (visit_no_nf e₁ (wd b q₁) nz E h0)

theorem Nf.same {t t' : LT} (h : R t t') (hn : Nf (st t [])) : Nf (st t' []) := by
  have : hd t' = hd t ∧ (args t').length = (args t).length := by
    clear hn
    induction h with
    | refl _ => exact ⟨rfl, rfl⟩
    | num _ => exact ⟨rfl, rfl⟩
    | app _ _ _ ih _ => exact ⟨ih.1, by rw [args, args, List.length_append, List.length_append, ih.2]; rfl⟩
  have h2 := hn.2
  refine ⟨(congrArg Prod.fst this.1).trans hn.1, ?_⟩
  simp only [st, List.append_nil] at h2 ⊢; omega

/-! ## The arrival at an unknown base -/

/-- When the unknown rest comes to the head, there is a second entry that comes from the letter. -/
theorem second {x : Nat} {e v : LT} (he : has (mk x) e = false) (hv : has (mk x) v = false) (nv : ¬ Sig v) {hs : List Lf} {V : List LT}
    (h : Run hs (st (core e (X x) v) []) ((some x, 0), v :: V)) : ∃ W V', V = W :: V' := by
  cases V with
  | cons W V' => exact ⟨W, V', rfl⟩
  | nil =>
    have h1 := pt_run x (o ∙ o) h
    rw [pt_st, put_core he hv, List.map_nil, pt, put_un, List.map_cons, put_free hv, List.map_nil] at h1
    obtain ⟨V, h2, h3⟩ := twin (β' := [o]) h1 (args _) rfl (dead_nil _) (core_dead e (o ∙ o) nv [o])
    rw [List.append_nil] at h2
    subst h2
    have d : Dead [o] ((none, 0), o :: v :: o :: []) := fun _ _ h => core_dead e (o ∙ o) nv [o] _ _ (h3.trans h)
    obtain ⟨E, h4, _⟩ := three_above (W := [o, v]) rfl d
    cases h4

/-- **The arrival.**  The base is the unknown `x`; code and visitor do not hold it, and the visitor `v` is no tower.  If `x` comes to the head
from one letter, after `T` steps, then from `k + 1` letters it does so after `(k + 1) T` steps, whatever the entries below, with `v` on top, and the
next entry `W` is literally the same for every `k` (as are the entries `V`). -/
theorem arrival {x : Nat} {e v : LT} (he : has (mk x) e = false) (hv : has (mk x) v = false) (nv : ¬ Sig v) {β : List LT} {hs : List Lf} {s : St}
    (h : Run hs (st (Jt e (X x)) (v :: β)) s) (hx : s.1.1 = some x) : ∃ W V, ∀ (k : Nat) (β' : List LT), ∃ gs β'',
      gs.length = (k + 1) * hs.length ∧ Run gs (st (zn e (X x) (k + 1)) (v :: β')) ((some x, 0), v :: W :: (V ++ β'')) := by
  obtain ⟨ks, rfl, h1⟩ := (letterJ e (X x) v β).rest h hx
  obtain ⟨V₀, _, h2⟩ := twin (β' := []) h1 (args _) rfl (core_dead e _ nv β) (core_dead e _ nv [])
  obtain ⟨V₁, h3⟩ := arrives he hv h2 hx
  rw [h3] at h2
  change SlotToll.Run ks (st (core e (X x) v) []) _ at h2
  obtain ⟨W, V, rfl⟩ := second he hv nv h2
  -- one letter, with any rest
  have lay : ∀ (N : LT) (β' : List LT), ∃ V', Run ([(none, 0), (none, 0), (none, 0)] ++ ks) (st (Jt e N) (v :: β')) (st N (v :: V')) := by
    intro N β'
    have h4 := pt_run x N h2
    rw [pt_st, put_core he hv, List.map_nil, pt, put_un, List.map_cons, put_free hv] at h4
    obtain ⟨V', h5, h6⟩ := twin (β' := β') h4 (args _) rfl (dead_nil _) (core_dead e N nv β')
    rw [List.append_nil] at h5
    subst h5
    refine ⟨(W :: V).map (put x N) ++ β', (letterJ e N v β').trans ?_⟩
    have e7 : ((st N (v :: (W :: V).map (put x N))).1, (st N (v :: (W :: V).map (put x N))).2 ++ β') =
        st N (v :: ((W :: V).map (put x N) ++ β')) := by simp only [st, List.append_assoc, List.cons_append]
    exact e7 ▸ h6
  refine ⟨W, V, fun k => ?_⟩
  induction k with
  | zero =>
    intro β'
    obtain ⟨V', h5, h6⟩ := twin (β' := β') h2 (args _) rfl (dead_nil _) (core_dead e (X x) nv β')
    rw [List.append_nil] at h5
    subst h5
    exact ⟨_, β', by omega, (letterJ e (X x) v β').trans h6⟩
  | succ k ih =>
    intro β'
    obtain ⟨V', h5⟩ := lay (zn e (X x) (k + 1)) β'
    obtain ⟨gs, β'', h6, h7⟩ := ih V'
    exact ⟨_, β'', by rw [List.length_append, h6, Nat.add_mul (k + 1) 1]; omega, h5.trans h7⟩

/-- If an unknown `u` comes to the head from one word, it does so from every word that is alike. -/
theorem arrival_iff (b : LT) {es es' : List LT} (h : Rel [] es es') {v v' : LT} (hv : R v v') (nv : ¬ Sig v) (nv' : ¬ Sig v') (β β' : List LT) (u : Nat) :
    (∃ m, Rch m (st (wd b es) (v :: β)) u) ↔ ∃ m, Rch m (st (wd b es') (v' :: β')) u :=
  ⟨fun ⟨m, h'⟩ => visit m (fun m _ => claim m) [] _ _ h v v' β β' u hv nv nv' (fun _ h => absurd h List.not_mem_nil) h',
    fun ⟨m, h'⟩ => visit m (fun m _ => claim m) [] _ _ h.symm v' v β' β u hv.symm nv' nv (fun _ h => absurd h List.not_mem_nil) h'⟩

/-! ## Towers as visitors: `S` -/

/-- The entry that a letter leaves under the visitor `S` and the next entry `s`. -/
def En (e N s : LT) : LT := e ∙ o ∙ (N ∙ o) ∙ s

theorem one_S (e N s : LT) (E : List LT) : ∃ hs, Run hs (st (Jt e N) (o :: s :: E)) (st N (o :: s :: En e N s :: E)) := by
  have h := (letterJ e N o (s :: E)).trans (by rw [core, st_app, st_app]; exact one 0 (N ∙ o) (e ∙ o ∙ (N ∙ o)) s E)
  rw [st_app] at h
  exact ⟨_, h⟩

/-- From two letters on, the base gets `S`, `s` and two entries that do not depend on the count. -/
theorem down_S (e b s : LT) : ∀ (k : Nat) (E : List LT), ∃ hs E', Run hs (st (zn e b (k + 2)) (o :: s :: E))
    (st b (o :: s :: En e b s :: En e (Jt e b) s :: E'))
  | 0, E => by
    obtain ⟨h1, a1⟩ := one_S e (Jt e b) s E
    obtain ⟨h2, a2⟩ := one_S e b s (En e (Jt e b) s :: E)
    exact ⟨_, _, a1.trans a2⟩
  | k + 1, E => by
    obtain ⟨h1, a1⟩ := one_S e (zn e b (k + 2)) s E
    obtain ⟨h2, E', a2⟩ := down_S e b s k (En e (zn e b (k + 2)) s :: E)
    exact ⟨_, E', a1.trans a2⟩

/-- A term with two last arguments that are not towers, and a part before them that is none, keeps what lies below. -/
theorem dead_two {t p q : LT} (ht : ¬ Sig t) (hp : ¬ Sig p) (hq : ¬ Sig q) (E : List LT) : Dead E (st (t ∙ p ∙ q) E) := by
  intro hs s' h
  refine never_run h (args t) [p, q] (by simp [st, args]) ?_ (.inr ⟨Nat.le_refl _, ?_⟩)
  · intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl <;> assumption
  · have : ons (.leaf (hd t)) (args t) = t := by have := ons_args t []; rwa [List.append_nil] at this
    exact fun h => ht (this ▸ h)

theorem key_S (e b s : LT) (i j : Nat) (E E' : List LT) (u : Nat) (h : ∃ m, Rch m (st (zn e b (i + 2)) (o :: s :: E)) u) :
    ∃ m, Rch m (st (zn e b (j + 2)) (o :: s :: E')) u := by
  obtain ⟨m, h⟩ := h
  obtain ⟨h1, E1, a1⟩ := down_S e b s i E
  obtain ⟨h2, E2, a2⟩ := down_S e b s j E'
  obtain ⟨_, h⟩ := h.drop a1
  have fold : ∀ (E : List LT) (p q : LT), st b (o :: s :: p :: q :: E) = st (b ∙ o ∙ s ∙ p ∙ q) E := fun E p q => by rw [st_app, st_app, st_app, st_app]
  rw [fold] at h a2
  exact ⟨_, Rch.after a2 (swap (dead_two (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)) E1 E2 h)⟩

/-! ## Towers as visitors: three leaves and more -/

/-- The tower with `n + 1` leaves. -/
def tl : Nat → LT
  | 0 => o
  | n + 1 => o ∙ tl n

/-- A tower with an odd number of leaves brings its first argument to the head.  The entries `M` and `c` depend on the two arguments only. -/
theorem climb : ∀ (m : Nat) (p q : LT), ∃ M c, ∀ (s : LT) (E : List LT), ∃ hs, Run hs (st (tl (2 * m)) (p :: q :: s :: E)) (st p (M ++ s :: (c ∙ s) :: E))
  | 0, p, q => ⟨[], q, fun s E => ⟨_, one 0 p q s E⟩⟩
  | m + 1, p, q => by
    obtain ⟨M, c, h⟩ := climb m (p ∙ q) (q ∙ (p ∙ q))
    refine ⟨q :: M, c, fun s E => ?_⟩
    obtain ⟨hs, h⟩ := h s E
    have h1 := (one 0 (tl (2 * m + 1)) p q (s :: E)).trans (one 0 (tl (2 * m)) q (p ∙ q) (s :: E))
    rw [st_app] at h
    exact ⟨_, h1.trans h⟩

/-- Three or more leaves: the first entry after `p` is `q`. -/
theorem climb_odd (m : Nat) (p q : LT) : ∃ M c, ∀ (s : LT) (E : List LT), ∃ hs,
    Run hs (st (tl (2 * m + 2)) (p :: q :: s :: E)) (st p (q :: (M ++ s :: (c ∙ s) :: E))) := by
  obtain ⟨M, c, h⟩ := climb m (p ∙ q) (q ∙ (p ∙ q))
  refine ⟨M, c, fun s E => ?_⟩
  obtain ⟨hs, h⟩ := h s E
  have h1 := (one 0 (tl (2 * m + 1)) p q (s :: E)).trans (one 0 (tl (2 * m)) q (p ∙ q) (s :: E))
  rw [st_app] at h
  exact ⟨_, h1.trans h⟩

/-- A tower with an even number of leaves, four or more, brings its second argument `q` to the head, on `p q`. -/
theorem climb_even (m : Nat) (p q s : LT) (E : List LT) : ∃ hs s' E', Run hs (st (tl (2 * m + 3)) (p :: q :: s :: E)) (st q ((p ∙ q) :: s' :: E')) := by
  obtain ⟨M, c, h⟩ := climb_odd m q (p ∙ q)
  obtain ⟨hs, h⟩ := h s E
  have h1 := (one 0 (tl (2 * m + 2)) p q (s :: E)).trans h
  cases M with
  | nil => exact ⟨_, _, _, h1⟩
  | cons a M => exact ⟨_, _, _, h1⟩

/-- **Odd towers with at least three leaves**: from two letters on, the base gets entries that do not depend on the count, nor on what lay below,
and two of them are no towers. -/
theorem down_odd (m : Nat) (e b : LT) : ∃ t p q, ¬ Sig t ∧ ¬ Sig p ∧ ¬ Sig q ∧ ∀ (k : Nat) (s : LT) (E : List LT), ∃ hs E',
    Run hs (st (zn e b (k + 2)) (tl (2 * m + 2) :: s :: E)) (st (t ∙ p ∙ q) E') := by
  let T := tl (2 * m + 2)
  let β := fun N : LT => e ∙ T ∙ (N ∙ T)
  have nβ : ∀ N, ¬ Sig (β N) := fun N h => by cases h
  have lay : ∀ N, ∃ M c, ∀ (s : LT) (E : List LT), ∃ hs, Run hs (st (Jt e N) (T :: s :: E)) (st N (T :: β N :: (M ++ s :: (c ∙ s) :: E))) := by
    intro N
    obtain ⟨M, c, h⟩ := climb_odd m (N ∙ T) (β N)
    refine ⟨M, c, fun s E => ?_⟩
    obtain ⟨hs, h⟩ := h s E
    have h1 := letterJ e N T (s :: E)
    rw [core, st_app, st_app] at h1
    rw [st_app] at h
    exact ⟨_, h1.trans h⟩
  obtain ⟨M, c, h0⟩ := lay b
  refine ⟨ons (b ∙ T ∙ β b) M, β (Jt e b), c ∙ β (Jt e b), ?_, nβ _, not_sig_app (nβ _), fun k => ?_⟩
  · have key : ∀ (M : List LT) (f a b : LT), ¬ Sig (ons (f ∙ a ∙ b) M) := by
      intro M
      induction M with
      | nil => intro f a b h; cases h
      | cons c M ih => intro f a b h; exact ih (f ∙ a) b c h
    exact key M _ _ _
  · induction k with
    | zero =>
      intro s E
      obtain ⟨M₁, c₁, h1⟩ := lay (Jt e b)
      obtain ⟨g1, h1⟩ := h1 s E
      obtain ⟨g2, h2⟩ := h0 (β (Jt e b)) (M₁ ++ s :: (c₁ ∙ s) :: E)
      refine ⟨g1 ++ g2, M₁ ++ s :: (c₁ ∙ s) :: E, ?_⟩
      have e1 : ∀ (M : List LT) (t : LT) (r : List LT), st (ons t M) r = st t (M ++ r) := by
        intro M
        induction M with
        | nil => exact fun _ _ => rfl
        | cons a M ih => exact fun t r => (ih (t ∙ a) r).trans (st_app _ _ _)
      rw [st_app, st_app, e1, st_app, st_app]
      exact h1.trans h2
    | succ k ih =>
      intro s E
      obtain ⟨M₁, c₁, h1⟩ := lay (zn e b (k + 2))
      obtain ⟨g1, h1⟩ := h1 s E
      obtain ⟨g2, E', h2⟩ := ih (β (zn e b (k + 2))) (M₁ ++ s :: (c₁ ∙ s) :: E)
      exact ⟨_, E', h1.trans h2⟩

theorem key_odd (m : Nat) (e b s s' : LT) (i j : Nat) (E E' : List LT) (u : Nat) (h : ∃ n, Rch n (st (zn e b (i + 2)) (tl (2 * m + 2) :: s :: E)) u) :
    ∃ n, Rch n (st (zn e b (j + 2)) (tl (2 * m + 2) :: s' :: E')) u := by
  obtain ⟨n, h⟩ := h
  obtain ⟨t, p, q, nt, np, nq, hr⟩ := down_odd m e b
  obtain ⟨h1, E1, a1⟩ := hr i s E
  obtain ⟨h2, E2, a2⟩ := hr j s' E'
  obtain ⟨_, h⟩ := h.drop a1
  exact ⟨_, Rch.after a2 (swap (dead_two nt np nq) E1 E2 h)⟩

/-- If a letter `J e` with any rest `N` turns the visitor `T` into `g N`, above entries that are never touched, and `g` uses the rest only in `N T`, then
all counts from two on have the same verdict. -/
theorem key_of {e T : LT} (g : LT → LT) (hT : ∀ x, has (mk x) T = false) (hg : ∀ x N, has (mk x) e = false → put x N (g (X x)) = g N)
    (ho : ∀ x, has (mk x) e = false → Own x T (g (X x))) (hd : ∀ f a β, Dead β (st (g (f ∙ a)) β))
    (hr : ∀ N s E, ∃ hs E', Run hs (st (Jt e N) (T :: s :: E)) (st (g N) E')) (b : LT) (u : Nat) :
    ∀ (k : Nat) (s s' : LT) (E E' : List LT), (∃ n, Rch n (st (zn e b (k + 2)) (T :: s :: E)) u) ↔ ∃ n, Rch n (st (zn e b 2) (T :: s' :: E')) u := by
  -- one letter whose rest is not a leaf
  have lay : ∀ (f a s : LT) (E : List LT), (∃ n, Rch n (st (Jt e (f ∙ a)) (T :: s :: E)) u) ↔ ∃ n, Rch n (st (g (f ∙ a)) []) u := by
    intro f a s E
    obtain ⟨hs, E', h⟩ := hr (f ∙ a) s E
    exact ⟨fun ⟨n, h'⟩ => ⟨_, swap (hd f a) E' [] (h'.drop h).2⟩, fun ⟨n, h'⟩ => ⟨_, Rch.after h (swap (hd f a) [] E' h')⟩⟩
  obtain ⟨B, hB⟩ := fresh e
  let x := B + u + 1
  have he : has (mk x) e = false := hB x (by omega)
  have hx : u ≠ x := by omega
  -- when the unknown rest comes to the head, it is on `T` and a further entry
  have arr : ∀ {hs : List Lf} {s : St}, Run hs (st (g (X x)) []) s → s.1.1 = some x → ∃ W V, s = ((some x, 0), T :: W :: V) := by
    intro hs s h h'
    rcases own_run h (own_st (ho x he) [] fun _ h => absurd h List.not_mem_nil) with ⟨h1, _⟩ | ⟨h1, V, h2⟩
    · exact absurd (decide_eq_true h') (by rw [show decide (s.1.1 = some x) = false from h1]; exact Bool.false_ne_true)
    · obtain rfl : s = ((some x, 0), T :: V) := Prod.ext h1 h2
      cases V with
      | cons W V => exact ⟨W, V, rfl⟩
      | nil =>
        have h3 := pt_run x (o ∙ o) h
        rw [pt_st, hg x _ he, List.map_nil, pt, put_un, List.map_cons, put_free (hT x), List.map_nil] at h3
        obtain ⟨V, h4, h5⟩ := twin (β' := [o]) h3 (args _) rfl (dead_nil _) (hd o o [o])
        rw [List.append_nil] at h4
        subst h4
        have d : Dead [o] ((none, 0), o :: T :: o :: []) := fun _ _ h => hd o o [o] _ _ (h5.trans h)
        obtain ⟨E, h6, _⟩ := three_above (W := [o, T]) rfl d
        cases h6
  -- the run from `g N`: decided before the rest comes to the head, or not
  have split : ∀ N, (∃ n, Rch n (st (g N) []) u) → (∀ N', ∃ n, Rch n (st (g N') []) u) ∨
      ((∀ N', ∃ hs W V, Run hs (st (g N') []) (st N' (T :: W :: V))) ∧ ∃ n W V, Rch n (st N (T :: W :: V)) u) := by
    rintro N ⟨n, hs, s, h1, h2, h3⟩
    rcases lift_or (x := x) h1 (st (g (X x)) []) (by rw [pt_st, hg x _ he]; rfl) h2 with ⟨s', h4, h5⟩ | ⟨hs₁, hs₂, s₁, rfl, h4, h5, h6⟩
    · refine .inl fun N' => ⟨_, hs, _, (by have := pt_run x N' h4; rwa [pt_st, hg x _ he] at this), ?_, Nat.le_refl _⟩
      rw [pt_ne (decide_eq_false (by rw [h5]; exact fun h => hx (Option.some.inj h)))]; exact h5
    · obtain ⟨W, V, rfl⟩ := arr h4 h5
      have e1 : ∀ N', pt x N' ((some x, 0), T :: W :: V) = st N' (T :: put x N' W :: V.map (put x N')) := fun N' => by
        rw [pt, put_un, List.map_cons, List.map_cons, put_free (hT x)]
      refine .inr ⟨fun N' => ⟨hs₁, _, _, (by have := pt_run x N' h4; rwa [pt_st, hg x _ he, e1] at this)⟩, _, _, _, hs₂, s, e1 N ▸ h6, h2, Nat.le_refl _⟩
  intro k
  induction k with
  | zero => exact fun s s' E E' => (lay _ _ s E).trans (lay _ _ s' E').symm
  | succ k ih =>
    intro s s' E E'
    constructor
    · intro h
      rcases split _ ((lay _ _ s E).mp h) with h1 | ⟨_, n, W, V, h1⟩
      · exact (lay _ _ s' E').mpr (h1 _)
      · exact (ih W s' V E').mp ⟨n, h1⟩
    · intro h
      refine (lay _ _ s E).mpr ?_
      rcases split _ ((lay _ _ s' E').mp h) with h1 | ⟨h1, _⟩
      · exact h1 _
      · obtain ⟨hs, W, V, h2⟩ := h1 (zn e b (k + 2))
        obtain ⟨n, h3⟩ := (ih W s' V E').mpr h
        exact ⟨_, Rch.after h2 h3⟩

theorem tl_sig : ∀ n, Sig (tl n)
  | 0 => .S 0
  | n + 1 => .app 0 (tl_sig n)

/-- **Even towers with at least four leaves.** -/
theorem key_even (m : Nat) (e b : LT) (u k : Nat) (s s' : LT) (E E' : List LT) :
    (∃ n, Rch n (st (zn e b (k + 2)) (tl (2 * m + 3) :: s :: E)) u) ↔ ∃ n, Rch n (st (zn e b 2) (tl (2 * m + 3) :: s' :: E')) u := by
  let T := tl (2 * m + 3)
  have hT : ∀ x, has (mk x) T = false := fun x => sig_un (tl_sig _)
  -- the second entry `e T (N T)`, and `N T` on it
  let q := fun N : LT => e ∙ T ∙ (N ∙ T)
  let a := fun N : LT => N ∙ T ∙ q N
  have nq : ∀ N, ¬ Sig (q N) := fun N h => by cases h
  have na : ∀ N, ¬ Sig (a N) := fun N => not_sig_app (nq N)
  have oq : ∀ x, has (mk x) e = false → Own x T (q (X x)) := fun x he => .app (.app (.free he) (.free (hT x))) .own
  have pY : ∀ x N, put x N (X x ∙ T) = N ∙ T := fun x N => by rw [put_app, put_free (hT x), X, put_un]
  have pq : ∀ x N, has (mk x) e = false → put x N (q (X x)) = q N := fun x N he => by
    change put x N (e ∙ T ∙ (X x ∙ T)) = _
    rw [put_app, pY, put_app, put_free he, put_free (hT x)]
  have pa : ∀ x N, has (mk x) e = false → put x N (a (X x)) = a N := fun x N he => by
    change put x N (X x ∙ T ∙ q (X x)) = _
    rw [put_app, pY, pq x N he]
  have nY : ∀ f a : LT, ¬ Sig (f ∙ a ∙ T) := fun f a h => by cases h
  have r1 : ∀ N s E, ∃ hs s' E', Run hs (st (Jt e N) (T :: s :: E)) (st e (T :: (N ∙ T) :: a N :: s' :: E')) := by
    intro N s E
    obtain ⟨hs, s', E', h⟩ := climb_even m (N ∙ T) (q N) s E
    have h1 := letterJ e N T (s :: E)
    rw [core, st_app, st_app] at h1
    rw [st_app, st_app] at h
    exact ⟨_, s', E', h1.trans h⟩
  have hc : Sig (e ∙ T) ∨ ¬ Sig (e ∙ T) :=
    match e with
    | .leaf (none, l) => .inl (.app l (tl_sig _))
    | .leaf (some _, _) => .inr fun h => nomatch h
    | .app _ _ => .inr fun h => nomatch h
  rcases hc with hS | hS
  · -- the code is `S`: the tower climbs once more, and the rest comes to the head
    obtain ⟨l, rfl⟩ : ∃ l, e = .leaf (none, l) := by cases hS with | app l _ => exact ⟨l, rfl⟩
    refine key_of (fun N => N ∙ T ∙ a N ∙ (a N ∙ (N ∙ T ∙ a N))) hT ?_ ?_ ?_ ?_ b u k s s' E E'
    · intro x N he
      have h1 : put x N (X x ∙ T ∙ a (X x)) = N ∙ T ∙ a N := by rw [put_app, pY, pa x N he]
      change put x N (X x ∙ T ∙ a (X x) ∙ (a (X x) ∙ (X x ∙ T ∙ a (X x)))) = _
      rw [put_app, h1, put_app, pa x N he, h1]
    · exact fun x he => .app (.app .own (.app .own (oq x he))) (.app (.app .own (oq x he)) (.app .own (.app .own (oq x he))))
    · exact fun f c β => dead_two (nY f c) (na _) (not_sig_app (not_sig_app (na _))) β
    · intro N s E
      obtain ⟨g1, s₁, E₁, h1⟩ := r1 N s E
      obtain ⟨g2, s₂, E₂, h2⟩ := climb_even m (a N) (N ∙ T ∙ a N) s₁ E₁
      refine ⟨g1 ++ [(none, l)] ++ g2, s₂ :: E₂, (h1.trans (one l T (N ∙ T) (a N) (s₁ :: E₁))).trans ?_⟩
      rw [st_app]
      exact h2
  · refine key_of (fun N => e ∙ T ∙ (N ∙ T) ∙ a N) hT ?_ ?_ ?_ ?_ b u k s s' E E'
    · intro x N he
      rw [put_app, pa x N he]; exact congrArg (· ∙ a N) (pq x N he)
    · exact fun x he => .app (oq x he) (.app .own (oq x he))
    · exact fun f c β => dead_two hS (nY f c) (na _) β
    · intro N s E
      obtain ⟨g1, s₁, E₁, h1⟩ := r1 N s E
      exact ⟨_, s₁ :: E₁, by rw [st_app, st_app, st_app]; exact h1⟩

/-! ## Terms -/

/-- Letters `J e` for the codes in the list, on `b`. -/
def word (b : Term) : List Term → Term
  | [] => b
  | e :: es => J e ⬝ word b es

/-- **The same up to words**, for terms: some words of letters `J` are exchanged for others on the same base that are alike, at any places, also inside
each other's visitors; where the function part is changed, the argument is not a tower. -/
inductive Same : Term → Term → Prop
  | refl (t : Term) : Same t t
  | word (b : Term) {es es' : List Term} : Alike es es' → Same (word b es) (word b es')
  | app {f f' a a' : Term} : Same f f' → Same a a' → (f = f' ∨ (¬ Tower a ∧ ¬ Tower a')) → Same (f ⬝ a) (f' ⬝ a')

/-- A term with all labels `0`. -/
def lb : Term → LT
  | .S => .leaf (none, 0)
  | .K => .leaf (some 0, 0)
  | .I => .leaf (some 1, 0)
  | .app f a => lb f ∙ lb a

theorem er_lb : ∀ t : Term, er (lb t) = t
  | .S => rfl
  | .K => rfl
  | .I => rfl
  | .app f a => by rw [lb, er, er_lb f, er_lb a]

theorem map_lb : ∀ r : List Term, (r.map lb).map er = r
  | [] => rfl
  | a :: r => by rw [List.map_cons, List.map_cons, er_lb, map_lb r]

theorem lb_word (b : Term) : ∀ es, lb (word b es) = wd (lb b) (es.map lb)
  | [] => rfl
  | e :: es => by rw [word, List.map_cons, wd, ← lb_word b es]; rfl

theorem er_wd (b : LT) : ∀ es, er (wd b es) = word (er b) (es.map er)
  | [] => rfl
  | e :: es => by rw [wd, List.map_cons, word, ← er_wd b es]; rfl

theorem lb_nm (e b : Term) : ∀ k, lb (nm e b k) = zn (lb e) (lb b) k
  | 0 => rfl
  | k + 1 => by rw [nm, zn, ← lb_nm e b k]; rfl

theorem tower_er {t : LT} (h : Sig t) : Tower (er t) := by
  induction h with
  | S _ => exact .S
  | app _ _ ih => exact .app ih

theorem not_sig_lb {t : Term} (h : ¬ Tower t) : ¬ Sig (lb t) := fun h' => h (er_lb t ▸ tower_er h')

theorem sig_er : ∀ {t : LT}, Tower (er t) → Sig t
  | .leaf (none, l), _ => .S l
  | .leaf (some 0, _), h => nomatch h
  | .leaf (some (_ + 1), _), h => nomatch h
  | .app (.leaf (none, l)) _, .app h => .app l (sig_er h)
  | .app (.leaf (some 0, _)) _, h => nomatch h
  | .app (.leaf (some (_ + 1), _)) _, h => nomatch h
  | .app (.app _ _) _, h => nomatch h

theorem Same.toR {t t' : Term} (h : Same t t') : R (lb t) (lb t') := by
  induction h with
  | refl t => exact .refl _
  | @word b es es' h =>
    match es, es', h with
    | [], [], _ => exact .refl _
    | [], e :: t, h => have := h.2; rw [List.getLast?_eq_some_getLast (List.cons_ne_nil e t)] at this; cases this
    | e :: t, es', h =>
      have h1 := ((rel_iff _ _).mpr ⟨List.cons_ne_nil e t, h⟩).map lb
      obtain ⟨_, e', t', h2⟩ := h1.ne
      rw [lb_word, lb_word]
      rw [h2] at h1 ⊢
      exact .num h1
  | app _ _ c ih1 ih2 => exact .app ih1 ih2 (c.imp (congrArg lb) fun c => ⟨not_sig_lb c.1, not_sig_lb c.2⟩)

theorem R.toSame {t t' : LT} (h : R t t') : Same (er t) (er t') := by
  induction h with
  | refl t => exact .refl _
  | num h => rw [er_wd, er_wd]; exact .word _ ((rel_iff _ _).mp (h.map er)).2
  | app _ _ c ih1 ih2 => exact .app ih1 ih2 (c.imp (congrArg er) fun c => ⟨fun h => c.1 (sig_er h), fun h => c.2 (sig_er h)⟩)

theorem tm_lb (t : Term) : tm (st (lb t) []) = t := by rw [tm_st, er_lb]; rfl

theorem hdK_tm (s : St) : hdK (tm s) = true ↔ s.1.1 = some 0 := by
  rw [hdK_atom, atom_tm]
  obtain ⟨⟨q, l⟩, w⟩ := s
  match q with
  | none => exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  | some 0 => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | some (n + 1) => exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩

theorem hits_tm (s : St) : Hits (tm s) ↔ ∃ m, Rch m s 0 := by
  constructor
  · rintro ⟨n, v, h, hv⟩
    obtain ⟨hs, s', _, h1, rfl⟩ := lift h s rfl
    exact ⟨_, hs, s', h1, (hdK_tm s').mp hv, Nat.le_refl _⟩
  · rintro ⟨_, hs, s', h1, h2, _⟩
    exact ⟨_, _, h1.toHd, (hdK_tm s').mpr h2⟩

/-- **Invisibility.**  If two terms are the same up to words, `K` comes to the head of both or of none.  Codes and bases are any terms, `K` may
occur anywhere. -/
theorem invisible {t t' : Term} (h : Same t t') : Hits t ↔ Hits t' := by
  have h1 := hits_tm (st (lb t) [])
  have h2 := hits_tm (st (lb t') [])
  rw [tm_lb] at h1 h2
  exact h1.trans (Iff.trans ⟨fun ⟨m, h'⟩ => claim m _ _ 0 h.toR h', fun ⟨m, h'⟩ => claim m _ _ 0 h.toR.symm h'⟩ h2.symm)

/-- The run of `t` ends in a head normal form with head `S`. -/
def Ends (t : Term) : Prop := ∃ n v, Hd n t v ∧ hdS v = true ∧ step? v = none

theorem nf_tm (s : St) : Nf s ↔ hdS (tm s) = true ∧ step? (tm s) = none := by
  have e0 : ∀ (r : List Term) (t : Term), hdS (on t r) = hdS t := by
    intro r
    induction r with
    | nil => exact fun _ => rfl
    | cons a r ih => exact fun t => ih (t ⬝ a)
  obtain ⟨⟨q, l⟩, w⟩ := s
  match q, w with
  | none, [] => exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, by simp⟩⟩
  | none, [_] => exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, by simp⟩⟩
  | none, [_, _] => exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, by simp⟩⟩
  | none, x :: y :: z :: r =>
    refine ⟨fun h => (h.stp (s' := st x (z :: (y ∙ z) :: r)) rfl).elim, fun h => ?_⟩
    have h1 := stp_tm (s := ((none, l), x :: y :: z :: r)) rfl
    cases h1 with | step h2 _ _ => rw [h.2] at h2; cases h2
  | some 0, w => exact ⟨fun h => (nomatch h.1), fun h => by have := h.1; rw [tm, e0] at this; cases this⟩
  | some (n + 1), w => exact ⟨fun h => (nomatch h.1), fun h => by have := h.1; rw [tm, e0] at this; cases this⟩

/-- **The ends of the runs.**  If `t` comes in `n` steps to a head normal form with head `S`, so does `t'`, in the SAME number of steps, and
the two ends are again the same up to words. -/
theorem same_end {t t' : Term} (h : Same t t') {n : Nat} {v : Term} (h1 : Hd n t v) (h2 : hdS v = true) (h3 : step? v = none) :
    ∃ v', Hd n t' v' ∧ hdS v' = true ∧ step? v' = none ∧ Same v v' := by
  obtain ⟨hs, s, e1, h4, rfl⟩ := lift h1 _ (tm_lb t)
  have hn := (nf_tm s).mpr ⟨h2, h3⟩
  obtain ⟨gs, w, w', e2, rfl, h5, h6⟩ := claim_nf h4 hn _ _ rfl h.toR
  have h7 := (nf_tm _).mp (hn.same h5)
  have e3 : ∀ w, tm (st w []) = er w := fun w => by rw [tm_st]; rfl
  refine ⟨_, (tm_lb t' ▸ h6.toHd).cast (by omega), h7.1, h7.2, ?_⟩
  rw [e3, e3]; exact h5.toSame

theorem Same.symm {t t' : Term} (h : Same t t') : Same t' t := by
  induction h with
  | refl t => exact .refl t
  | word b h => exact .word b ⟨h.1.symm, h.2.symm⟩
  | app _ _ c ih1 ih2 => exact .app ih1 ih2 (c.imp Eq.symm And.symm)

/-- **Invisibility for the end of the run**: both have a head normal form with head `S`, or neither. -/
theorem invisible_ends {t t' : Term} (h : Same t t') : Ends t ↔ Ends t' :=
  have key : ∀ {t t'}, Same t t' → Ends t → Ends t' := fun h ⟨n, _, h1, h2, h3⟩ => let ⟨v', h4, h5, h6, _⟩ := same_end h h1 h2 h3; ⟨n, v', h4, h5, h6⟩
  ⟨key h, key h.symm⟩

/-- On terms over `S` and `K`, a run that stops has brought `K` to the head or has ended with head `S`. -/
theorem stops_or {t : Term} (ht : Race.SK t) : Race.Stops t ↔ Hits t ∨ Ends t := by
  constructor
  · rintro ⟨n, v, h1, h2⟩
    cases hk : hdK v with
    | true => exact .inl ⟨n, v, h1, hk⟩
    | false =>
      rcases h2 with h2 | h2
      · rw [hk] at h2; cases h2
      · exact .inr ⟨n, v, h1, (HeadTypes.sk_hd h1 ht).hdS hk, h2⟩
  · rintro (⟨n, v, h1, h2⟩ | ⟨n, v, h1, _, h2⟩)
    · exact ⟨n, v, h1, .inl h2⟩
    · exact ⟨n, v, h1, .inr h2⟩

/-- **Invisibility for `Race.Stops`**, on terms over `S` and `K`. -/
theorem invisible_stops {t t' : Term} (h : Same t t') (ht : Race.SK t) (ht' : Race.SK t') : Race.Stops t ↔ Race.Stops t' :=
  (stops_or ht).trans ((or_congr (invisible h) (invisible_ends h)).trans (stops_or ht').symm)

theorem same_on : ∀ (as : List Term) {t t' : Term}, Same t t' → (∀ a ∈ as, ¬ Tower a) → Same (on t as) (on t' as)
  | [], _, _, h, _ => h
  | a :: as, _, _, h, ha => same_on as (.app h (.refl a) (.inr ⟨ha a (List.mem_cons_self ..), ha a (List.mem_cons_self ..)⟩))
      fun x hx => ha x (List.mem_cons_of_mem _ hx)

/-- **Words of first-takers.**  `P` and the base `b` are any terms, the codes are any terms, and the arguments after the word, if any, are not towers.
Then the verdict depends only on the order in which the codes first occur and on the last code. -/
theorem blind_word (P b : Term) {es es' : List Term} (h1 : firsts [] es = firsts [] es') (h2 : es.getLast? = es'.getLast?) (as : List Term)
    (ha : ∀ a ∈ as, ¬ Tower a) : Hits (on (P ⬝ word b es) as) ↔ Hits (on (P ⬝ word b es') as) :=
  invisible (same_on as (.app (.refl P) (.word b ⟨h1, h2⟩) (.inl rfl)) ha)

theorem blind_word_ends (P b : Term) {es es' : List Term} (h1 : firsts [] es = firsts [] es') (h2 : es.getLast? = es'.getLast?) (as : List Term)
    (ha : ∀ a ∈ as, ¬ Tower a) : Ends (on (P ⬝ word b es) as) ↔ Ends (on (P ⬝ word b es') as) :=
  invisible_ends (same_on as (.app (.refl P) (.word b ⟨h1, h2⟩) (.inl rfl)) ha)

/-! ### Finitely many verdicts -/

theorem firsts_mem {α : Type} [DecidableEq α] : ∀ (es A : List α) (x : α), x ∈ firsts A es → x ∈ es ∧ x ∉ A
  | [], _, _, h => nomatch h
  | e :: es, A, x, h => by
    by_cases he : e ∈ A
    · rw [firsts_in he] at h
      exact ⟨List.mem_cons_of_mem _ (firsts_mem es A x h).1, (firsts_mem es A x h).2⟩
    · rw [firsts_out he] at h
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨List.mem_cons_self .., he⟩
      · have := firsts_mem es _ x h
        exact ⟨List.mem_cons_of_mem _ this.1, fun h => this.2 (List.mem_cons_of_mem _ h)⟩

/-- `firsts` is no longer than any list that holds its members. -/
theorem firsts_length {α : Type} [DecidableEq α] : ∀ (es A cs : List α), (∀ x ∈ es, x ∉ A → x ∈ cs) → (firsts A es).length ≤ cs.length
  | [], _, _, _ => Nat.zero_le _
  | e :: es, A, cs, h => by
    by_cases he : e ∈ A
    · rw [firsts_in he]; exact firsts_length es A cs fun x hx => h x (List.mem_cons_of_mem _ hx)
    · rw [firsts_out he]
      obtain ⟨s, t, rfl⟩ := List.append_of_mem (h e (List.mem_cons_self ..) he)
      have h2 := firsts_length es (e :: A) (s ++ t) fun x hx hA => by
        rcases List.mem_append.mp (h x (List.mem_cons_of_mem _ hx) fun h' => hA (List.mem_cons_of_mem _ h')) with h' | h'
        · exact List.mem_append.mpr (.inl h')
        · rcases List.mem_cons.mp h' with h' | h'
          · exact absurd (List.mem_cons.mpr (.inl h')) hA
          · exact List.mem_append.mpr (.inr h')
      rw [List.length_append] at h2
      rw [List.length_append, List.length_cons, List.length_cons]
      exact Nat.succ_le_succ h2

theorem firsts_again {α : Type} [DecidableEq α] (f : α) : ∀ (es A : List α), f ∈ es ∨ f ∈ A → firsts A (firsts A es ++ [f]) = firsts A es
  | [], A, h => by rcases h with h | h; (· cases h); exact firsts_in h []
  | e :: es, A, h => by
    by_cases he : e ∈ A
    · rw [firsts_in he]
      refine firsts_again f es A ?_
      rcases h with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact .inr he
        · exact .inl h
      · exact .inr h
    · rw [firsts_out he, List.cons_append, firsts_out he, firsts_again f es (e :: A)]
      rcases h with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact .inr (List.mem_cons_self ..)
        · exact .inl h
      · exact .inr (List.mem_cons_of_mem _ h)

/-- Every word over the codes `cs` is alike to one with at most `cs.length + 1` letters over `cs`. -/
theorem word_short (cs es : List Term) (h : ∀ e ∈ es, e ∈ cs) : ∃ es', es'.length ≤ cs.length + 1 ∧ (∀ e ∈ es', e ∈ cs) ∧ Alike es es' := by
  cases hl : es.getLast? with
  | none => cases List.getLast?_eq_none_iff.mp hl; exact ⟨[], Nat.zero_le _, h, rfl, rfl⟩
  | some f =>
    have hf := List.mem_of_getLast? hl
    refine ⟨firsts [] es ++ [f], ?_, ?_, (firsts_again f es [] (.inl hf)).symm, ?_⟩
    · rw [List.length_append]; exact Nat.succ_le_succ (firsts_length es [] cs fun x hx _ => h x hx)
    · intro e he
      rcases List.mem_append.mp he with he | he
      · exact h e (firsts_mem es [] e he).1
      · rw [List.mem_singleton.mp he]; exact h f hf
    · rw [hl, List.getLast?_concat]

/-- **Finitely many verdicts.**  Over the codes `cs` every word has a short one, of at most `cs.length + 1` letters, with the same verdict in every program. -/
theorem finite_words (cs es : List Term) (h : ∀ e ∈ es, e ∈ cs) : ∃ es', es'.length ≤ cs.length + 1 ∧ (∀ e ∈ es', e ∈ cs) ∧
    ∀ (P b : Term) (as : List Term), (∀ a ∈ as, ¬ Tower a) →
      (Hits (on (P ⬝ word b es) as) ↔ Hits (on (P ⬝ word b es') as)) ∧ (Ends (on (P ⬝ word b es) as) ↔ Ends (on (P ⬝ word b es') as)) := by
  obtain ⟨es', h1, h2, h3, h4⟩ := word_short cs es h
  exact ⟨es', h1, h2, fun P b as ha => ⟨blind_word P b h3 h4 as ha, blind_word_ends P b h3 h4 as ha⟩⟩

/-! ### One code -/

theorem nm_word (e b : Term) : ∀ k, nm e b k = word b (List.replicate k e)
  | 0 => rfl
  | k + 1 => congrArg (J e ⬝ ·) (nm_word e b k)

theorem alike_one (e : Term) (i j : Nat) : Alike (List.replicate (i + 1) e) (List.replicate (j + 1) e) := by
  have key : ∀ i, Rel [] [e] (List.replicate (i + 1) e) := by
    have h : ∀ i, Rel [e] [e] (List.replicate (i + 1) e) := by
      intro i
      induction i with
      | zero => exact .one e
      | succ i ih => exact .skipR (List.mem_cons_self ..) ih
    intro i
    cases i with
    | zero => exact .one e
    | succ i => exact .oneR (h i)
  have h1 := (key i).spec
  have h2 := (key j).spec
  exact ⟨h1.1.symm.trans h2.1, h1.2.symm.trans h2.2⟩

theorem Same.num (e b : Term) (i j : Nat) : Same (nm e b (i + 1)) (nm e b (j + 1)) := by rw [nm_word, nm_word]; exact .word b (alike_one e i j)

/-- **A count on a visitor that is no tower**: the verdict does not depend on the count, nor on the further arguments.  The visitor may hold the
count itself. -/
theorem visitor (e b : Term) {v v' : Term} (h : Same v v') (hv : ¬ Tower v) (hv' : ¬ Tower v') (i j : Nat) (r r' : List Term) :
    Hits (on (nm e b (i + 1) ⬝ v) r) ↔ Hits (on (nm e b (j + 1) ⬝ v') r') := by
  have et : ∀ es v r, tm (st (wd (lb b) (es.map lb)) (lb v :: r.map lb)) = on (word b es ⬝ v) r := fun es v r => by
    rw [tm_st, List.map_cons, map_lb, ← lb_word, er_lb, er_lb]; rfl
  rw [nm_word, nm_word, ← et, ← et, hits_tm, hits_tm]
  exact arrival_iff _ (((rel_iff _ _).mpr ⟨List.cons_ne_nil _ _, alike_one e i j⟩).map lb) h.toR (not_sig_lb hv) (not_sig_lb hv') _ _ 0

/-- **One code**: `blind_word` for counts.  No program tells two counts from `1` on apart, unless a tower comes as a later argument. -/
theorem blind (P e b : Term) (i j : Nat) (as : List Term) (ha : ∀ a ∈ as, ¬ Tower a) :
    Hits (on (P ⬝ nm e b (i + 1)) as) ↔ Hits (on (P ⬝ nm e b (j + 1)) as) := by
  rw [nm_word, nm_word]; exact blind_word P b (alike_one e i j).1 (alike_one e i j).2 as ha

theorem blind_ends (P e b : Term) (i j : Nat) (as : List Term) (ha : ∀ a ∈ as, ¬ Tower a) :
    Ends (on (P ⬝ nm e b (i + 1)) as) ↔ Ends (on (P ⬝ nm e b (j + 1)) as) := by
  rw [nm_word, nm_word]; exact blind_word_ends P b (alike_one e i j).1 (alike_one e i j).2 as ha

theorem sk_on : ∀ {as : List Term} {t : Term}, Race.SK t → (∀ a ∈ as, Race.SK a) → Race.SK (on t as)
  | [], _, h, _ => h
  | a :: as, t, h, ha => sk_on (as := as) (t := t ⬝ a) (.app h (ha a (List.mem_cons_self ..))) fun x hx => ha x (List.mem_cons_of_mem _ hx)

theorem sk_nm {e b : Term} (he : Race.SK e) (hb : Race.SK b) : ∀ k, Race.SK (nm e b k)
  | 0 => hb
  | k + 1 => .app (.app .S (.app (.app .S .S) he)) (sk_nm he hb k)

/-- **`blind` for `Race.Stops`**, on terms over `S` and `K`. -/
theorem blind_stops {P e b : Term} (hP : Race.SK P) (he : Race.SK e) (hb : Race.SK b) (i j : Nat) (as : List Term) (hs : ∀ a ∈ as, Race.SK a)
    (ha : ∀ a ∈ as, ¬ Tower a) : Race.Stops (on (P ⬝ nm e b (i + 1)) as) ↔ Race.Stops (on (P ⬝ nm e b (j + 1)) as) :=
  invisible_stops (same_on as (.app (.refl P) (.num e b i j) (.inl rfl)) ha) (sk_on (.app hP (sk_nm he hb _)) hs) (sk_on (.app hP (sk_nm he hb _)) hs)

/-- The case of a base that is given its own count, as in the loops of `SelfCount` and `RaceRound`. -/
theorem blind_base (p e : Term) (i j : Nat) : Hits (p ⬝ nm e p (i + 1)) ↔ Hits (p ⬝ nm e p (j + 1)) := blind p e p i j [] (fun _ h => nomatch h)

theorem nm_not_tower (e b : Term) (i : Nat) : ¬ Tower (nm e b (i + 1)) := fun h => by cases h

/-- A count run on its successor, with any further arguments, as after every turn of these loops. -/
theorem blind_turn (e b : Term) (i j : Nat) (r r' : List Term) :
    Hits (on (nm e b (i + 1) ⬝ (J e ⬝ nm e b (i + 1))) r) ↔ Hits (on (nm e b (j + 1) ⬝ (J e ⬝ nm e b (j + 1))) r') :=
  visitor e b (.num e b (i + 1) (j + 1)) (nm_not_tower e b (i + 1)) (nm_not_tower e b (j + 1)) i j r r'

/-! ### Two codes: the count of `SteeredLoop` -/

/-- `(c d)ᵏ c`. -/
def alt (c d : Term) : Nat → List Term
  | 0 => [c]
  | k + 1 => c :: d :: alt c d k

theorem alt_rel (c d : Term) (i j : Nat) : Rel [] (alt c d (i + 1)) (alt c d (j + 1)) := by
  have one : ∀ {A : List Term}, c ∈ A → d ∈ A → ∀ k, Rel A [c] (alt c d k) := by
    intro A h1 h2 k
    induction k with
    | zero => exact .one _
    | succ k ih => exact .skipR h1 (.skipR h2 ih)
  have key : ∀ {A : List Term}, c ∈ A → d ∈ A → ∀ i j, Rel A (alt c d i) (alt c d j) := by
    intro A h1 h2 i j
    induction i with
    | zero => exact one h1 h2 j
    | succ i ih => exact .skipL h1 (.skipL h2 ih)
  exact .both (.both (key (by simp) (by simp) i j))

/-- The count `V k` of `SteeredLoop` is such a word, with the two codes `c` and `rd`. -/
theorem V_word (c Q x : Term) : ∀ k, V c Q x k = word (h0 c Q ⬝ x) (alt c (rd c Q) k)
  | 0 => rfl
  | k + 1 => by rw [alt, word, word, ← V_word c Q x k]; rfl

/-- **The count `V k` of `SteeredLoop`, from `1` on, is invisible as well**, unless a tower comes as a later argument. -/
theorem blind_V (P c Q x : Term) (i j : Nat) (as : List Term) (ha : ∀ a ∈ as, ¬ Tower a) :
    Hits (on (P ⬝ V c Q x (i + 1)) as) ↔ Hits (on (P ⬝ V c Q x (j + 1)) as) := by
  rw [V_word, V_word]; exact blind_word P _ (alt_rel c _ i j).spec.1 (alt_rel c _ i j).spec.2 as ha

/-! ### Towers as visitors -/

theorem tm_nm (e b v s : Term) (k : Nat) (r : List Term) : tm (st (zn (lb e) (lb b) k) (lb v :: lb s :: r.map lb)) = on (nm e b k ⬝ v ⬝ s) r := by
  rw [tm_st, List.map_cons, List.map_cons, map_lb, ← lb_nm, er_lb, er_lb, er_lb]; rfl

/-- **The visitor `S`** sees of a count at most whether it is `0`, `1` or more; from `2` on the entries `r` below the next one `s` do not matter either. -/
theorem tower_S (e b s : Term) (i j : Nat) (r r' : List Term) :
    Hits (on (nm e b (i + 2) ⬝ S ⬝ s) r) ↔ Hits (on (nm e b (j + 2) ⬝ S ⬝ s) r') := by
  rw [← tm_nm, ← tm_nm, hits_tm, hits_tm]
  exact ⟨key_S _ _ _ i j _ _ 0, key_S _ _ _ j i _ _ 0⟩

theorem tower_tl {T : Term} (h : Tower T) : ∃ n, lb T = tl n := by
  induction h with
  | S => exact ⟨0, rfl⟩
  | app _ ih => obtain ⟨n, h⟩ := ih; exact ⟨n + 1, by rw [lb, h]; rfl⟩

/-- **The towers with three or more leaves** see of a count at most whether it is `0`, `1` or more; and from `2` on NO entry below the visitor matters, if there is one. -/
theorem tower_big (e b : Term) {T : Term} (hT : Tower T) (s s' : Term) (i j : Nat) (r r' : List Term) :
    Hits (on (nm e b (i + 2) ⬝ (S ⬝ (S ⬝ T)) ⬝ s) r) ↔ Hits (on (nm e b (j + 2) ⬝ (S ⬝ (S ⬝ T)) ⬝ s') r') := by
  obtain ⟨n, hn⟩ := tower_tl hT
  have e1 : lb (S ⬝ (S ⬝ T)) = tl (n + 2) := congrArg (fun t => o ∙ (o ∙ t)) hn
  rw [← tm_nm, ← tm_nm, hits_tm, hits_tm, e1]
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
    exact ⟨key_odd m _ _ _ _ i j _ _ 0, key_odd m _ _ _ _ j i _ _ 0⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
    exact (key_even m _ _ 0 i _ (lb s) _ []).trans (key_even m _ _ 0 j _ (lb s) _ []).symm

/-! ## The conditions are needed -/

theorem no_hit {n : Nat} {t v : Term} (h : Hd n t v) (h1 : step? v = none ∨ hdS v = false) (h2 : hdK v = false) : ¬ Hits t := fun h' => by
  obtain ⟨N, w, h3, h4⟩ := (hits_hd h).mp h'
  cases h3 with
  | refl _ => rw [h2] at h4; cases h4
  | step h5 h6 _ =>
    rcases h1 with h1 | h1
    · rw [h1] at h5; cases h5
    · rw [h1] at h6; cases h6

/-- **The condition on the arguments in `blind` is needed**: `P = S`, and the later arguments `K` and the tower `S`. -/
theorem blind_needs : ¬ Hits (S ⬝ nm S S 1 ⬝ K ⬝ S) ∧ Hits (S ⬝ nm S S 2 ⬝ K ⬝ S) :=
  ⟨no_hit (.of_runH (n := 6) rfl) (.inl rfl) rfl, ⟨_, _, .of_runH (n := 13) rfl, rfl⟩⟩

/-- **A tower as the visitor can tell `1` from `2`**: the visitor `S`, code and base `S`, and `K` as a further argument. -/
theorem tower_sees : ¬ Hits (nm S S 1 ⬝ S ⬝ K) ∧ Hits (nm S S 2 ⬝ S ⬝ K) :=
  ⟨no_hit (.of_runH (n := 5) rfl) (.inl rfl) rfl, ⟨_, _, .of_runH (n := 12) rfl, rfl⟩⟩

/-- `0` can be told from `1`. -/
theorem zero_seen : ¬ Hits (nm S S 0 ⬝ K) ∧ Hits (nm S S 1 ⬝ K) :=
  ⟨no_hit (.refl _) (.inl rfl) rfl, ⟨_, _, .of_runH (n := 3) rfl, rfl⟩⟩

/-- The order of the first occurrences can be seen: the same codes `K`, `I` and the same last code, on a visitor that is no tower. -/
theorem order_seen : Hits (word S [K, I, K] ⬝ (S ⬝ (S ⬝ S ⬝ S))) ∧ ¬ Hits (word S [I, K] ⬝ (S ⬝ (S ⬝ S ⬝ S))) :=
  ⟨⟨_, _, .of_runH (n := 6) rfl, rfl⟩, no_hit (.of_runH (n := 6) rfl) (.inr rfl) rfl⟩

/-- The last code can be seen: the same order `K`, `I` of first occurrences, on a visitor that is no tower. -/
theorem last_seen : Hits (word (S ⬝ S ⬝ S) [K, I, K] ⬝ (S ⬝ S ⬝ S)) ∧ ¬ Hits (word (S ⬝ S ⬝ S) [K, I] ⬝ (S ⬝ S ⬝ S)) :=
  ⟨⟨_, _, .of_runH (n := 19) rfl, rfl⟩, no_hit (.of_runH (n := 14) rfl) (.inr rfl) rfl⟩

end Invisible
