import Ski.UntouchedSuffix
open Term

/-!
# LawTwo: where `SecondArg.Law2` can fail, and `Law2` for the driver context `u ↦ S S u`

SETTING.  The open head run (`StallLaw.trun`, `S` rule only) from `S y (x d) A1 A2 R…` with `y`, `A1`, `A2` and
every item of `R` free of `x d` (Goal J residue, open sentence (a)).  `N = x d A1` is the driver node.  An ARRIVAL
is a term `x d A1' B2 R'…`; `SecondArg.Law2` asks that `B2` be frozen (`= A2`), absent (free of `x v`) or signed
(carrying `x d`): `OK`.  Its failure, stated positively, is `Bad`: `B2 ≠ A2`, `B2` carries `x v`, `B2` is free
of `x d`.

THE FAILURE PREDICATE (proved).  A driver node gets its first argument only in a step `S a b c → a c (b c)` with
`a = N` (the next term IS an arrival with second argument `c`) or `b = N` (the wrap `N c` is created).  Call the
window `a b c` BAD (`BadWin`) when `a = N` or `b = N` and `c` is `Bad`.  The invariant `Ok2` ("every applied
copy `N z` has `OK z`; bare copies allowed or not by a flag"; what sits inside an applied copy is never read again,
since `N z…` decomposes only at the head, which is an arrival) is kept by every step whose window is not bad
(`ok2_step`, `ok2_trun`).  Hence:
* `law2_or_bad`: every arrival of the run has `OK B2`, or the run passed a bad window earlier (on an admissible
  term).  No hypothesis on `v` (not `d ≠ v`, not `y`, `A1` free of `v`) is used.
* `law2_of_noBad`: no bad window, `Law2`.  `law2_no_bad_E0`: conversely `Law2` forbids a bad window with
  `a = N` (it is the failing arrival itself).  A bad window with `b = N` fails `Law2` only if its wrap `N c` is
  later exposed at the head: that direction is NOT characterized here.
* `law2_of_frozen_at`: if the run ever reaches a term with no bare copy of `N` outside the arguments of applied copies (those are never read again; every outermost copy applied to an
  admissible argument), `Law2` holds.

`LAW2` FOR `y = S` (`law2_yS`, for every `v`, any `A1`, `A2`, `R` free of `x d`): NOT NEW — it re-derives through `Ok2` the frozen-arguments law already on master, `OrbitCouple.frozen_args` (run form) and `OrbitCouple.frozen_block` (phase form); `ZAbsorber` cites it for `y = S`.  Two steps give
`A1 A2 (N A2) R…`: the only copy of `N` is applied to `A2`, so `law2_of_frozen_at` applies.  KCert corollary
`conserve_second_SS`: in a phase that passes its tests, driver context acting as `u ↦ S S u`, template
`x drv a1 a2 rest…` with `a1`, `a2`, `rest` free of `x drv` and `a2` free of `Z`, every slot with a non-degenerate
context occurring in `a2` has `wrAt = rdAt` (`SecondArg.headSy2_wr_eq_rd` plus `law2_yS`; the CAVEAT of
`SecondArg` does not bite, since `Law2` is proved for every `A1 A2 R`, not assumed per block).  Not checked on any
certificate in the repository (`c15`/`c39` have this driver context, but their `a2` is closed).

WHAT REMAINS (the obstacle, precisely).  For `y ≠ S` the first touch of `A2` is the step
`S L (b' L) A2 R… → L A2 (b' L A2) R…` where `L` is the previous last front item (a chain
`b_k (… (b_1 N))` carrying a BARE `N`), so bare copies survive the touch and `law2_of_frozen_at` does not apply.
`Law2` then REQUIRES (one direction mechanized: `law2_no_bad_E0`; the converse is not proved): no bad window `S N b c` and no exposed bad wrap from `S a N c`.  Hand analysis (prose,
not mechanized): in the simplest shape `L = b_1 N` (e.g. `y = S (S S)`) the bare `N` stands right before `A2`, a
copy step `S a b N → … N (b N) …` puts the signed wrap `b N` right after the copy, and nothing else moves the
items after a bare `N` before it is consumed; so bare copies of THAT line meet only `A2`, signed wraps, or `W`.
The touch wrap `W = b' L A2` gets only signed first arguments while it stays a top
item (the items before it always end in `A2` or an application, never `S`).  Both arguments break when a
signed item holding a bare `N` (e.g. `S p N`, or `W` itself as an argument of a later wrap) is torn at the head:
its pieces then meet whatever item stands third at that moment.  The suggested order invariant ("every `x d`-free
`v`-carrier has a signed item after it") is NOT inductive for the same reason (a torn signed item whose last piece
is `A2` can be followed by `v`-free items only).  No counterexample to `Law2` was built and none is claimed
impossible; no search was run (none was authorized).

NOT CLAIMED.  `Law2` for any `y ≠ S`; anything about rest positions `≥ 3`, non-driver-headed templates, census
classes or universality.
-/

namespace LawTwo
open StallLaw (Tm trun tstep thdS ton targs thd thd_ton targs_ton)
open OrbitImage.VarLaw (occ occ_app)
open OrbitImage.OrbitCouple (thdS_ton tstep_ton trun_add ton_append)
open TwinLaw (step_items step_three eq_ton)
open FirstArrival (thd_S)
open SecondArg (startT Law2)
open UntouchedSuffix (trun_one free_targs)

local infixl:100 " ⋆ " => Tm.app

/-! ## The failure predicate -/

/-- The law's disjunction for a second argument `z`: frozen (`z = A2`), absent (free of `x v`), or signed
(carries `x d`). -/
def OK (d v : Nat) (A2 z : Tm) : Prop := z = A2 ∨ occ v z = false ∨ occ d z = true

/-- Its failure, stated positively: `z` is not `A2`, carries `x v`, and is free of `x d`. -/
def Bad (d v : Nat) (A2 z : Tm) : Prop := z ≠ A2 ∧ occ v z = true ∧ occ d z = false

theorem ok_or_bad (d v : Nat) (A2 z : Tm) : OK d v A2 z ∨ Bad d v A2 z := by
  cases decEq z A2 with
  | isTrue e => exact Or.inl (Or.inl e)
  | isFalse e =>
    cases hv : occ v z with
    | false => exact Or.inl (Or.inr (Or.inl hv))
    | true =>
      cases hd : occ d z with
      | true => exact Or.inl (Or.inr (Or.inr hd))
      | false => exact Or.inr ⟨e, hv, hd⟩

theorem not_ok_of_bad {d v : Nat} {A2 z : Tm} (hb : Bad d v A2 z) : ¬ OK d v A2 z := by
  obtain ⟨e, hv, hd⟩ := hb
  rintro (h | h | h)
  · exact e h
  · rw [hv] at h; cases h
  · rw [hd] at h; cases h

/-- The window `a b c` of a step `S a b c → a c (b c)` gives a bare driver node `N = x d A1` its first argument
`c` (`a = N`: the step IS an arrival with second argument `c`; `b = N`: the wrap `N c` is created). It is BAD
when `c` is bad. -/
def BadWin (d v : Nat) (A1 A2 a b c : Tm) : Prop :=
  (a = .x d ⋆ A1 ∨ b = .x d ⋆ A1) ∧ Bad d v A2 c

theorem win_split (d v : Nat) (A1 A2 a b c : Tm) :
    ((a = .x d ⋆ A1 → OK d v A2 c) ∧ (b = .x d ⋆ A1 → OK d v A2 c)) ∨ BadWin d v A1 A2 a b c := by
  rcases ok_or_bad d v A2 c with hc | hc
  · exact Or.inl ⟨fun _ => hc, fun _ => hc⟩
  · cases decEq a (.x d ⋆ A1) with
    | isTrue ea => exact Or.inr ⟨Or.inl ea, hc⟩
    | isFalse ea =>
      cases decEq b (.x d ⋆ A1) with
      | isTrue eb => exact Or.inr ⟨Or.inr eb, hc⟩
      | isFalse eb => exact Or.inl ⟨fun e => absurd e ea, fun e => absurd e eb⟩

/-! ## The invariant: every applied driver node has an admissible first argument -/

/-- `Ok2 d A1 P bare t`: every occurrence of `x d` in `t` is inside a copy of `N = x d A1`, and every APPLIED
copy `N z` has `P z`; a BARE copy `N` (not in function position) is allowed only when `bare = true`. -/
inductive Ok2 (d : Nat) (A1 : Tm) (P : Tm → Prop) (bare : Bool) : Tm → Prop
  | free {t : Tm} : occ d t = false → Ok2 d A1 P bare t
  | bareN : bare = true → Ok2 d A1 P bare (.x d ⋆ A1)
  | node {z : Tm} : P z → Ok2 d A1 P bare (.x d ⋆ A1 ⋆ z)
  | app {f a : Tm} : f ≠ .x d ⋆ A1 → Ok2 d A1 P bare f → Ok2 d A1 P bare a → Ok2 d A1 P bare (f ⋆ a)

theorem not_ok2_x {d : Nat} {A1 : Tm} {P : Tm → Prop} {bare : Bool} : ¬ Ok2 d A1 P bare (.x d) := by
  intro h
  cases h with
  | free h0 => simp [occ] at h0

/-- With `bare = false` the node itself is not admissible. -/
theorem not_ok2_N {d : Nat} {A1 : Tm} {P : Tm → Prop} : ¬ Ok2 d A1 P false (.x d ⋆ A1) := by
  intro h
  cases h with
  | free h0 => simp [occ] at h0
  | bareN h => cases h
  | app _ gf _ => exact not_ok2_x gf

/-- The items of an `S`-headed admissible term are admissible. -/
theorem ok2_items {d : Nat} {A1 : Tm} {P : Tm → Prop} {bare : Bool} :
    ∀ {t : Tm}, thd t = .S → Ok2 d A1 P bare t → ∀ x ∈ targs t, Ok2 d A1 P bare x
  | .S, _, _, x, hx => by simp [targs] at hx
  | .K, _, _, x, hx => by simp [targs] at hx
  | .I, _, _, x, hx => by simp [targs] at hx
  | .x _, _, _, x, hx => by simp [targs] at hx
  | .app f a, hs, h, x, hx => by
    have hf : thd f = .S := hs
    have hx' : x ∈ targs f ++ [a] := hx
    cases h with
    | free h0 => exact .free (free_targs h0 x hx)
    | bareN _ => simp [thd] at hf
    | node _ => simp [thd] at hf
    | app _ gf ga =>
      rcases List.mem_append.1 hx' with h1 | h1
      · exact ok2_items hf gf x h1
      · rw [List.mem_singleton] at h1; subst h1; exact ga

/-- Building a spine of at least two arguments from admissible pieces. -/
theorem ok2_ton {d : Nat} {A1 : Tm} {P : Tm → Prop} {bare : Bool} :
    ∀ (R : List Tm) {f : Tm}, Ok2 d A1 P bare f → 2 ≤ (targs f).length →
      (∀ r ∈ R, Ok2 d A1 P bare r) → Ok2 d A1 P bare (ton f R)
  | [], _, hf, _, _ => hf
  | r :: R, f, hf, hl, hR => by
    have hne : f ≠ .x d ⋆ A1 := by
      intro e; rw [e] at hl; simp [targs] at hl
    have hl' : 2 ≤ (targs (f ⋆ r)).length := by
      show 2 ≤ (targs f ++ [r]).length
      rw [List.length_append]; omega
    exact ok2_ton R (.app hne hf (hR r (List.mem_cons_self ..))) hl'
      (fun x hx => hR x (List.mem_cons_of_mem r hx))

/-- Peeling a spine of at least two arguments. -/
theorem ok2_of_ton {d : Nat} {A1 : Tm} {P : Tm → Prop} {bare : Bool} :
    ∀ (R : List Tm) {f : Tm}, 2 ≤ (targs f).length → Ok2 d A1 P bare (ton f R) → Ok2 d A1 P bare f
  | [], _, _, h => h
  | r :: R, f, hl, h => by
    have hl' : 2 ≤ (targs (f ⋆ r)).length := by
      show 2 ≤ (targs f ++ [r]).length
      rw [List.length_append]; omega
    have h' := ok2_of_ton R hl' h
    cases h' with
    | free h0 => exact .free (by simp only [occ, Bool.or_eq_false_iff] at h0; exact h0.1)
    | bareN _ => simp [targs] at hl
    | node _ => simp [targs] at hl
    | app _ gf _ => exact gf

/-- **At an arrival, the second argument satisfies `P`.** -/
theorem ok2_arrival {d : Nat} {A1 : Tm} {P : Tm → Prop} {bare : Bool} {A1' B2 : Tm} {R' : List Tm}
    (h : Ok2 d A1 P bare (ton (.x d ⋆ A1' ⋆ B2) R')) : P B2 := by
  have h2 := ok2_of_ton R' (f := .x d ⋆ A1' ⋆ B2) (by simp [targs]) h
  cases h2 with
  | free h0 => simp [occ] at h0
  | node hz => exact hz
  | app hne gf _ =>
    cases gf with
    | free h0 => simp [occ] at h0
    | bareN _ => exact absurd rfl hne
    | app _ gx _ => exact absurd gx not_ok2_x

/-! ## One step, and the run -/

/-- **One step keeps the invariant** unless the window gives a bare node an inadmissible argument. -/
theorem ok2_step {d : Nat} {A1 : Tm} {P : Tm → Prop} {bare : Bool} {t t' a b c : Tm} {R : List Tm}
    (hs : thdS t = true) (ht : targs t = a :: b :: c :: R) (h : tstep t = some t')
    (hg : Ok2 d A1 P bare t) (hn : (a = .x d ⋆ A1 → P c) ∧ (b = .x d ⋆ A1 → P c)) :
    Ok2 d A1 P bare t' := by
  have hit := ok2_items (thd_S hs) hg
  have ga := hit a (by rw [ht]; exact List.mem_cons_self ..)
  have gb := hit b (by rw [ht]; simp)
  have gc := hit c (by rw [ht]; simp)
  have gR : ∀ r ∈ R, Ok2 d A1 P bare r := fun r hr => hit r (by rw [ht]; simp [hr])
  obtain ⟨h1, h2⟩ := step_items hs ht h
  have et' : t' = ton (a ⋆ c ⋆ (b ⋆ c)) R := by
    rw [eq_ton t', h1, h2, ← ton_append, ← eq_ton a]; rfl
  have hac : Ok2 d A1 P bare (a ⋆ c) := by
    cases decEq a (.x d ⋆ A1) with
    | isTrue ea => rw [ea]; exact .node (hn.1 ea)
    | isFalse ea => exact .app ea ga gc
  have hbc : Ok2 d A1 P bare (b ⋆ c) := by
    cases decEq b (.x d ⋆ A1) with
    | isTrue eb => rw [eb]; exact .node (hn.2 eb)
    | isFalse eb => exact .app eb gb gc
  have hne : a ⋆ c ≠ .x d ⋆ A1 := by
    intro e; injection e with e1 _; rw [e1] at ga; exact not_ok2_x ga
  have hl : 2 ≤ (targs (a ⋆ c ⋆ (b ⋆ c))).length := by
    show 2 ≤ (targs a ++ [c] ++ [b ⋆ c]).length
    simp only [List.length_append, List.length_singleton]; omega
  rw [et']
  exact ok2_ton R (.app hne hac hbc) hl gR

/-- A bad window at time `s` of the run from `t0`, on an admissible term. -/
def BadAt (d v : Nat) (A1 A2 : Tm) (bare : Bool) (t0 : Tm) (s : Nat) : Prop :=
  ∃ a b c R, trun s t0 = some (ton .S (a :: b :: c :: R)) ∧
    Ok2 d A1 (OK d v A2) bare (ton .S (a :: b :: c :: R)) ∧ BadWin d v A1 A2 a b c

/-- **Along the run the invariant holds, or a bad window came first.** -/
theorem ok2_trun {d v : Nat} {A1 A2 : Tm} {bare : Bool} {t0 : Tm} (h0 : Ok2 d A1 (OK d v A2) bare t0) :
    ∀ {L : Nat} {t : Tm}, trun L t0 = some t →
      Ok2 d A1 (OK d v A2) bare t ∨ ∃ s, s < L ∧ BadAt d v A1 A2 bare t0 s
  | 0, t, h => by
    simp only [trun, Option.some.injEq] at h
    subst h; exact Or.inl h0
  | L + 1, t, h => by
    rw [trun_add 1 L t0] at h
    cases hL : trun L t0 with
    | none => rw [hL] at h; cases h
    | some u =>
      rw [hL, Option.bind_some, trun_one] at h
      cases hs : thdS u with
      | false => rw [hs, if_neg Bool.false_ne_true] at h; cases h
      | true =>
        rw [hs, if_pos rfl] at h
        rcases ok2_trun h0 hL with gu | ⟨s, hsL, hb⟩
        · obtain ⟨a, b, c, R, ht⟩ := step_three hs h
          have eu : u = ton .S (a :: b :: c :: R) := by rw [eq_ton u, thd_S hs, ht]
          rcases win_split d v A1 A2 a b c with hw | hw
          · exact Or.inl (ok2_step hs ht h gu hw)
          · exact Or.inr ⟨L, Nat.lt_succ_self L, a, b, c, R, by rw [hL, eu], by rw [← eu]; exact gu, hw⟩
        · exact Or.inr ⟨s, Nat.lt_succ_of_lt hsL, hb⟩

/-- With no bare node there is never a bad window: the invariant holds along the whole run. -/
theorem ok2_trun_false {d v : Nat} {A1 A2 : Tm} {t0 : Tm} (h0 : Ok2 d A1 (OK d v A2) false t0)
    {L : Nat} {t : Tm} (h : trun L t0 = some t) : Ok2 d A1 (OK d v A2) false t := by
  rcases ok2_trun h0 h with g | ⟨_, _, a, b, c, R, _, gt, hw, _⟩
  · exact g
  · exfalso
    have hit := ok2_items (by rw [thd_ton]; rfl) gt
    rw [targs_ton] at hit
    rcases hw with e | e
    · exact not_ok2_N (e ▸ hit a (by simp))
    · exact not_ok2_N (e ▸ hit b (by simp))

/-! ## The run from `S y (x d) A1 A2 R…` -/

open UntouchedSuffix (start_step)

/-- After one step the term `y A1 N A2 R…` is admissible with one bare node, when `y`, `A1`, `A2`, `R` are free
of `x d`. -/
theorem ok2_one {d v : Nat} {y A1 A2 : Tm} {R : List Tm} (hy : occ d y = false) (h1 : occ d A1 = false)
    (h2 : occ d A2 = false) (hR : ∀ r ∈ R, occ d r = false) :
    Ok2 d A1 (OK d v A2) true (ton (y ⋆ A1 ⋆ (.x d ⋆ A1)) (A2 :: R)) := by
  have hyA : occ d (y ⋆ A1) = false := by simp only [occ, hy, h1, Bool.or_false]
  have hne : y ⋆ A1 ≠ .x d ⋆ A1 := by
    intro e; injection e with e1; rw [e1] at hy; simp [occ] at hy
  refine ok2_ton (A2 :: R) (.app hne (.free hyA) (.bareN rfl)) (by simp [targs]) ?_
  intro r hr
  rcases List.mem_cons.1 hr with e | e
  · exact .free (e ▸ h2)
  · exact .free (hR r e)

theorem trun_succ_start {d : Nat} {y A1 A2 : Tm} {R : List Tm} (L : Nat) :
    trun (L + 1) (startT d y A1 A2 R) = trun L (ton (y ⋆ A1 ⋆ (.x d ⋆ A1)) (A2 :: R)) := by
  rw [Nat.add_comm, trun_add L 1, start_step, Option.bind_some]

theorem not_arrival_zero {d : Nat} {y A1 A2 A1' B2 : Tm} {R R' : List Tm}
    (h : trun 0 (startT d y A1 A2 R) = some (ton (.x d ⋆ A1' ⋆ B2) R')) : False := by
  simp only [trun, Option.some.injEq] at h
  have e : thd (startT d y A1 A2 R) = .S := by unfold startT; rw [thd_ton]; rfl
  have e' : thd (ton (.x d ⋆ A1' ⋆ B2) R') = .x d := by rw [thd_ton]; rfl
  rw [h, e'] at e; cases e

/-- **Where `Law2` can fail (the failure predicate, mechanized).**  With `y`, `A1`, `A2`, `R` free of `x d`:
every arrival `x d A1' B2 R'…` of the run from `S y (x d) A1 A2 R…` has `B2` frozen, absent or signed, OR at an
earlier time the term was `S a b c R''…` with `a = N` or `b = N` (`N = x d A1` bare) and `c` BAD (not `A2`,
carrying `x v`, free of `x d`). No hypothesis on `v` is needed. -/
theorem law2_or_bad {d v : Nat} {y A1 A2 : Tm} {R : List Tm} (hy : occ d y = false) (h1 : occ d A1 = false)
    (h2 : occ d A2 = false) (hR : ∀ r ∈ R, occ d r = false)
    {L : Nat} {A1' B2 : Tm} {R' : List Tm} (h : trun L (startT d y A1 A2 R) = some (ton (.x d ⋆ A1' ⋆ B2) R')) :
    OK d v A2 B2 ∨ ∃ s, s < L ∧ BadAt d v A1 A2 true (startT d y A1 A2 R) s := by
  cases L with
  | zero => exact (not_arrival_zero h).elim
  | succ L =>
    rw [trun_succ_start] at h
    rcases ok2_trun (ok2_one (v := v) hy h1 h2 hR) h with g | ⟨s, hs, a, b, c, R'', hst, gt, hw⟩
    · exact Or.inl (ok2_arrival g)
    · exact Or.inr ⟨s + 1, Nat.succ_lt_succ hs, a, b, c, R'', by rw [trun_succ_start]; exact hst, gt, hw⟩

/-- No bad window, no failure: `Law2` holds. -/
theorem law2_of_noBad {d v : Nat} {y A1 A2 : Tm} {R : List Tm} (hy : occ d y = false) (h1 : occ d A1 = false)
    (h2 : occ d A2 = false) (hR : ∀ r ∈ R, occ d r = false)
    (hn : ∀ s, ¬ BadAt d v A1 A2 true (startT d y A1 A2 R) s) : Law2 d v y A1 A2 R := by
  intro L A1' B2 R' h
  rcases law2_or_bad (v := v) hy h1 h2 hR h with g | ⟨s, _, hb⟩
  · exact g
  · exact (hn s hb).elim

/-- **Conversely, a bad window at position 0 IS a failure**: the next term is the arrival `N c (b c) R''…` with
second argument `c`.  (A bad window at position 1 creates the wrap `N c`, a failure only if that wrap is later
exposed at the head.) -/
theorem law2_no_bad_E0 {d v : Nat} {y A1 A2 : Tm} {R : List Tm} (hlaw : Law2 d v y A1 A2 R)
    {s : Nat} {b c : Tm} {R'' : List Tm}
    (hs : trun s (startT d y A1 A2 R) = some (ton .S ((.x d ⋆ A1) :: b :: c :: R''))) : ¬ Bad d v A2 c := by
  intro hb
  have hstep : trun (s + 1) (startT d y A1 A2 R) =
      some (ton (.x d ⋆ A1 ⋆ c) ((b ⋆ c) :: R'')) := by
    have eS : thdS Tm.S = true := rfl
    rw [trun_add 1 s, hs, Option.bind_some, trun_one, thdS_ton, eS, if_pos rfl]
    exact tstep_ton (t := .S ⋆ (.x d ⋆ A1) ⋆ b ⋆ c) rfl R''
  exact not_ok_of_bad hb (hlaw _ _ _ _ hstep)

/-! ## When every node is applied: `Law2` holds -/

/-- An arrival ends the run. -/
theorem trun_after_arrival {t0 : Tm} {L : Nat} {d : Nat} {A1' B2 : Tm} {R' : List Tm}
    (h : trun L t0 = some (ton (.x d ⋆ A1' ⋆ B2) R')) : ∀ m, L < m → trun m t0 = none := by
  have h1 : trun (L + 1) t0 = none := by
    rw [trun_add 1 L, h, Option.bind_some, trun_one, thdS_ton]; rfl
  exact fun m hm => CoupledDesign.trun_none_of_le h1 m hm

/-- **Frozen from time `s` on.**  If at some time `s` the run from `S y (x d) A1 A2 R…` reaches a term in which
every OUTERMOST copy of `N = x d A1` is applied to an admissible argument (no bare node outside the arguments of applied copies, which are never read again), `Law2` holds. -/
theorem law2_of_frozen_at {d v : Nat} {y A1 A2 : Tm} {R : List Tm} {s : Nat} {t : Tm}
    (hs : trun s (startT d y A1 A2 R) = some t) (ht : Ok2 d A1 (OK d v A2) false t) : Law2 d v y A1 A2 R := by
  intro L A1' B2 R' h
  by_cases hL : s ≤ L
  · obtain ⟨e, rfl⟩ : ∃ e, L = s + e := ⟨L - s, by omega⟩
    rw [trun_add e s, hs, Option.bind_some] at h
    exact ok2_arrival (ok2_trun_false ht h)
  · rw [trun_after_arrival h s (by omega)] at hs; cases hs

/-- **`Law2` for `y = S`** (driver context `u ↦ S S u`), for every `v`, with `A1`, `A2`, `R` free of `x d`: two
steps reach `A1 A2 (N A2) R…`, where the only copy of `N` is applied to `A2` (frozen). -/
theorem law2_yS {d v : Nat} {A1 A2 : Tm} {R : List Tm} (h1 : occ d A1 = false) (h2 : occ d A2 = false)
    (hR : ∀ r ∈ R, occ d r = false) : Law2 d v .S A1 A2 R := by
  have hs : trun 2 (startT d .S A1 A2 R) = some (ton (A1 ⋆ A2 ⋆ (.x d ⋆ A1 ⋆ A2)) R) := by
    rw [trun_add 1 1, start_step, Option.bind_some, trun_one, thdS_ton]
    have eS : thdS (.S ⋆ A1 ⋆ (.x d ⋆ A1)) = true := rfl
    rw [eS, if_pos rfl]
    exact tstep_ton (t := .S ⋆ A1 ⋆ (.x d ⋆ A1) ⋆ A2) rfl R
  refine law2_of_frozen_at hs ?_
  have hA : occ d (A1 ⋆ A2) = false := by simp only [occ, h1, h2, Bool.or_false]
  have hne : A1 ⋆ A2 ≠ .x d ⋆ A1 := by
    intro e; injection e with e1; rw [e1] at h1; simp [occ] at h1
  refine ok2_ton R (.app hne (.free hA) (.node (Or.inl rfl))) (by simp [targs]) ?_
  exact fun r hr => .free (hR r hr)

/-! ## The `KCert` corollary: driver context `u ↦ S S u` -/

open MultiCounter
open RoundCert (fill)
open OrbitImage (NonDeg)

/-- **A second-position slot of a driver-headed phase with driver context `u ↦ S S u` conserves.**  Template
`x drv a1 a2 rest…` with `a1`, `a2`, `rest` free of the driver variable, `a2` free of `Z`; a slot `j` with a
non-degenerate context occurring in `a2`: `wrAt j = rdAt j`.  (`SecondArg.headSy2_wr_eq_rd` with `Law2` supplied
by `law2_yS` (equivalently `OrbitCouple.frozen_block`, already on master); the substituted items are free of `x drv` by `UntouchedSuffix.sr_free`.) -/
theorem conserve_second_SS (c : KCert) (i : Nat) (hP : c.PhaseOk i) {a1 a2 : Tm} {rest : List Tm}
    (htop : (c.ph i).top = ton (.x (c.ph i).drv ⋆ a1 ⋆ a2) rest)
    (hcx : ∀ u, fill (c.cx (c.ph i).drv) u = .S ⋆ .S ⋆ u)
    (h1 : occ (c.ph i).drv a1 = false) (hrest : ∀ r ∈ rest, occ (c.ph i).drv r = false)
    (j : Nat) (hj : j < c.k) (hn : NonDeg (c.cx j)) (ho2 : occ j a2 = true)
    (hd2 : occ (c.ph i).drv a2 = false) (hz2 : occ c.k a2 = false) :
    (c.ph i).wrAt j = (c.ph i).rdAt j := by
  have hd : (c.ph i).drv < c.k := hP.1
  refine SecondArg.headSy2_wr_eq_rd c i hP htop hcx j hj hn ho2 hd2 hz2 (law2_yS ?_ ?_ ?_)
  · exact UntouchedSuffix.sr_free c (c.ph i) hd h1
  · exact UntouchedSuffix.sr_free c (c.ph i) hd hd2
  · intro r hr
    obtain ⟨r0, hr0, rfl⟩ := List.mem_map.1 hr
    exact UntouchedSuffix.sr_free c (c.ph i) hd (hrest r0 hr0)

end LawTwo
