import Ski.LayerShape
import Ski.CcHalve
import Ski.FirstCall
open Term HnfS

/-!
# TowerFreeze: behind a non-tower guard the marked argument is never consumed

Notes: `notes/P3-ORBIT-ALGEBRA.md` (2026-12-21, goal "GenuineCoupled certificate", component K1 of blueprint B1.1).
Law found by the Poet (hand proof); mechanized here.

SETTING.  Head runs `Hd`; `K`, `I` inert; `I` marks the accumulator `x1`.  TOWERS: `tower 0 = S`,
`tower (n+1) = S ⬝ tower n`.  Fix a predicate `A` that holds of no tower; a term is ANCHORED (`Anch A`) if its right
spine `t, v, v', …` (`t = u ⬝ v`, `v = u' ⬝ v'`, …) meets `A`.  Anchored terms are not towers (`anch_not_tower`).

INVARIANT (`Inv A p nb g`) on an S-headed state whose spine arguments are `p ++ [nb, g] ++ I :: R` with no `I` in
`p`, `nb`, `g`: `p ≠ []`, the guard `g` is anchored, if `p` has one item it is not a tower, and if `p` has at least
two items the neighbour `nb` is anchored.

PROVED.
* `inv_step`: a head step from such a state consumes three items of `p ++ [nb, g]` (|p| ≥ 1 leaves at least three
  items before the marked `I`; this is in the proof, not the statement), and the result is again of the form `p' ++ [nb', g'] ++ I :: R` with no `I` before the marked one; if its head is
  `S`, the invariant holds again.
* `freeze`: along every head run from such a state, every reached term keeps the literal suffix `I :: R` with no `I`
  before it (`args v = es ++ I :: R`, `NoI es`); by the invariant every step taken consumes three items left of the
  marked `I`, so it is never consumed.
* `b11_freeze`: blueprint B1.1 (template `M x0 W x1 x2`, `M = S(SS)`, `W = S c d` with `c`, `d` free of `K` and `I` (`Taint.tb`; as template `Tm` also free of slot variables), `x0 := K`,
  `x1 := I`): from the state after the router step, `S c d K W I R`, every reached term has spine arguments
  `es ++ I :: R` with no `I` in `es`.
* `no_b11`: so the B1.1 block target `M K W (W I) ⋯` (any trailing items) is never reached from that state.
* `b11_router`: the block start `M (W K) W I Z` reaches that state in 3 steps; `no_b11_from_start`: no run of at
  least 3 steps from the block start reaches the target; `no_b11_all`: no run of ANY length does (0–2 steps by
  explicit computation). The reading of the KCert open-run block as this head run is `StallLaw.lift` (any
  environment, same steps); the law needs only `hI c = hI d = false`.

WHAT THIS IS NOT.  It does not exclude blueprint B1 with other templates or contexts: a TOWER as the stored item,
the guard, or the first piece of a layer (W₁ = S T_k; the Poet's escapes, B1.2) is not covered.  Nothing about universality.
-/

namespace TowerFreeze
open ParityStack (Hd)
open ParityReader (hdS)
open SteeredLoop (on)
open GrowthWall (hd args hd_on args_on on_hd_args step_S)
open LayerShape (hI hI_app)

def tower : Nat → Term
  | 0 => S
  | n + 1 => S ⬝ tower n

def IsTower (t : Term) : Prop := ∃ n, t = tower n

/-- Anchored: the right spine meets `A`. -/
inductive Anch (A : Term → Prop) : Term → Prop
  | base {t : Term} : A t → Anch A t
  | right (u : Term) {v : Term} : Anch A v → Anch A (u ⬝ v)

theorem anch_not_tower {A : Term → Prop} (hA : ∀ n, ¬ A (tower n)) : ∀ {t : Term}, Anch A t → ¬ IsTower t
  | _, .base h, ⟨n, e⟩ => hA n (e ▸ h)
  | _, .right _ h, ⟨n, e⟩ => by
    cases n with
    | zero => cases e
    | succ n => injection e with _ e2; exact anch_not_tower hA h ⟨n, e2⟩

/-- No `I` in a list of items. -/
def NoI (l : List Term) : Prop := ∀ e ∈ l, hI e = false

structure Inv (A : Term → Prop) (p : List Term) (nb g : Term) : Prop where
  ne : p ≠ []
  guard : Anch A g
  one : p.length = 1 → ¬ IsTower (p.headD S)
  two : 2 ≤ p.length → Anch A nb

theorem hI_args : ∀ {t : Term}, hI t = false → ∀ e ∈ args t, hI e = false
  | .app f x, h, e, he => by
    simp only [hI_app, Bool.or_eq_false_iff] at h
    simp only [GrowthWall.args_app, List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact hI_args h.1 e he
    · exact h.2
  | .S, _, _, he => by simp [args] at he
  | .K, _, _, he => by simp [args] at he
  | .I, _, _, he => by simp [args] at he

theorem args_xsg (x s g : Term) : args (x ⬝ s ⬝ (g ⬝ s)) = args x ++ [s, g ⬝ s] := by
  simp [GrowthWall.args_app]

theorem tower_of_args {x : Term} (hx : hd x = S) (h0 : args x = []) : x = tower 0 := by
  rw [← on_hd_args x, hx, h0]; rfl

theorem tower_of_args1 {x w : Term} (hx : hd x = S) (h1 : args x = [w]) : x = S ⬝ w := by
  rw [← on_hd_args x, hx, h1]; rfl

/-- **One step.**  From an S-headed state `p ++ [nb, g] ++ I :: R` with the invariant, the next state is again of
that form with no `I` before the marked one, and if S-headed it satisfies the invariant. -/
theorem inv_step {A : Term → Prop} (hA : ∀ n, ¬ A (tower n)) {t u : Term} {p : List Term} {nb g : Term}
    {R : List Term} (hs : hd t = S) (ht : args t = p ++ [nb, g] ++ I :: R) (hn : NoI (p ++ [nb, g]))
    (hi : Inv A p nb g) (h : step? t = some u) :
    ∃ p' nb' g', args u = p' ++ [nb', g'] ++ I :: R ∧ NoI (p' ++ [nb', g']) ∧ (hd u = S → Inv A p' nb' g') := by
  obtain ⟨x, g0, s, r, hargs, rfl⟩ := step_S h hs
  rw [ht] at hargs
  have hdu : hd (on (x ⬝ s ⬝ (g0 ⬝ s)) r) = hd x := by rw [hd_on]; rfl
  have hau : args (on (x ⬝ s ⬝ (g0 ⬝ s)) r) = args x ++ [s, g0 ⬝ s] ++ r := by
    rw [args_on, args_xsg]
  rw [hdu, hau]
  match p, hargs, hi, hn with
  | [], _, hi, _ => exact absurd rfl hi.ne
  | [x'], hargs, hi, hn =>
    -- m = 3: x = x', g0 = nb, s = g, r = I :: R
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at hargs
    obtain ⟨e1, e2, e3, e4⟩ := hargs
    subst x'; subst nb; subst g; subst r
    have hxI : hI x = false := hn x (by simp)
    have hgI : hI g0 = false := hn g0 (by simp)
    have hsI : hI s = false := hn s (by simp)
    refine ⟨args x, s, g0 ⬝ s, by simp, ?_, fun hx => ?_⟩
    · intro e he
      simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with he | rfl | rfl
      · exact hI_args hxI e he
      · exact hsI
      · simp [hI_app, hgI, hsI]
    · refine ⟨fun h0 => hi.one rfl ⟨0, tower_of_args hx h0⟩, .right _ hi.guard, fun h1 => ?_, fun _ => hi.guard⟩
      obtain ⟨w, hw⟩ := List.length_eq_one_iff.1 h1
      rintro ⟨n, e⟩
      simp only [hw, List.headD_cons] at e
      exact hi.one rfl ⟨n + 1, by rw [tower_of_args1 hx hw, e]; rfl⟩
  | [x', y'], hargs, hi, hn =>
    -- m = 4: x = x', g0 = y', s = nb, r = g :: I :: R
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at hargs
    obtain ⟨e1, e2, e3, e4⟩ := hargs
    subst x'; subst y'; subst nb; subst r
    have hxI : hI x = false := hn x (by simp)
    have hgI : hI g0 = false := hn g0 (by simp)
    have hsI : hI s = false := hn s (by simp)
    have hgdI : hI g = false := hn g (by simp)
    have hnb : Anch A s := hi.two (by simp)
    refine ⟨args x ++ [s], g0 ⬝ s, g, by simp, ?_, fun hx => ?_⟩
    · intro e he
      simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with (he | rfl) | rfl | rfl
      · exact hI_args hxI e he
      · exact hsI
      · simp [hI_app, hgI, hsI]
      · exact hgdI
    · refine ⟨by simp, hi.guard, fun h1 => ?_, fun _ => .right _ hnb⟩
      have h0 : args x = [] := by
        cases hax : args x with
        | nil => rfl
        | cons a l =>
          rw [hax] at h1
          simp only [List.cons_append, List.length_cons, List.length_append, List.length_nil] at h1
          exact absurd h1 (by omega)
      simp only [h0, List.nil_append, List.headD_cons]
      exact anch_not_tower hA hnb
  | x' :: y' :: z' :: q, hargs, hi, hn =>
    -- m ≥ 5: x = x', g0 = y', s = z', r = q ++ [nb, g] ++ I :: R
    simp only [List.cons_append, List.cons.injEq] at hargs
    obtain ⟨e1, e2, e3, e4⟩ := hargs
    subst x'; subst y'; subst z'; subst r
    have hxI : hI x = false := hn x (by simp)
    have hgI : hI g0 = false := hn g0 (by simp)
    have hsI : hI s = false := hn s (by simp)
    refine ⟨args x ++ [s, g0 ⬝ s] ++ q, nb, g, by simp, ?_, fun _ => ?_⟩
    · intro e he
      simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with ((he | rfl | rfl) | he) | rfl | rfl
      · exact hI_args hxI e he
      · exact hsI
      · simp [hI_app, hgI, hsI]
      · exact hn e (by simp [he])
      · exact hn _ (by simp)
      · exact hn _ (by simp)
    · refine ⟨by simp, hi.guard, fun h1 => ?_, fun _ => hi.two (by simp)⟩
      simp only [List.length_append, List.length_cons, List.length_nil] at h1
      exact absurd h1 (by omega)

/-- **Freeze.**  Along every head run from an S-headed state with the invariant, the marked `I` and everything
after it stay in place, and no item to its left contains `I`. -/
theorem freeze {A : Term → Prop} (hA : ∀ n, ¬ A (tower n)) :
    ∀ {n : Nat} {t v : Term} {p : List Term} {nb g : Term} {R : List Term},
    Hd n t v → args t = p ++ [nb, g] ++ I :: R → NoI (p ++ [nb, g]) → (hd t = S → Inv A p nb g) →
    ∃ es, args v = es ++ I :: R ∧ NoI es := by
  intro n t v p nb g R h
  induction h generalizing p nb g with
  | refl => intro ht hn _; exact ⟨_, ht, hn⟩
  | step h1 h2 _ ih =>
    intro ht hn hi
    have hs : hd _ = S := GrowthWall.hdS_hd h2
    obtain ⟨p', nb', g', ht', hn', hi'⟩ := inv_step hA hs ht hn (hi hs) h1
    exact ih ht' hn' hi'

/-! ## Blueprint B1.1 -/

def M : Term := S ⬝ (S ⬝ S)

/-- The anchors of B1.1: the stand-in `K` for `x0` and the stored item `W = S c d`. -/
def A11 (W : Term) (t : Term) : Prop := t = K ∨ t = W

theorem a11_no_tower (c d : Term) : ∀ n, ¬ A11 (S ⬝ c ⬝ d) (tower n)
  | 0, h => by rcases h with h | h <;> cases h
  | n + 1, h => by
    rcases h with h | h
    · cases h
    · injection h with h1 _; cases h1

/-- **Freeze in B1.1**: from the state after the router step, `S c d K W I R` (`W = S c d`, `c`, `d` closed), every
reached term has spine arguments `es ++ I :: R` with no `I` in `es`. -/
theorem b11_freeze {c d : Term} (hc : Taint.tb c = false) (hd0 : Taint.tb d = false) (R : List Term) {n : Nat}
    {v : Term} (h : Hd n (on (S ⬝ c ⬝ d ⬝ K ⬝ (S ⬝ c ⬝ d) ⬝ I) R) v) :
    ∃ es, args v = es ++ I :: R ∧ NoI es := by
  have hcI := LayerShape.noI_of_closed hc
  have hdI := LayerShape.noI_of_closed hd0
  refine freeze (a11_no_tower c d) (p := [c, d]) (nb := K) (g := S ⬝ c ⬝ d) h ?_ ?_ ?_
  · rw [args_on]; rfl
  · intro e he
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact hcI
    · exact hdI
    · rfl
    · simp [hI_app, hI, hcI, hdI]
  · intro _
    exact ⟨by simp, .base (.inr rfl), fun h1 => by simp at h1, fun _ => .base (.inl rfl)⟩

/-- **The B1.1 target is never reached** from the post-router state: a term `M ⬝ K ⬝ W ⬝ (W ⬝ I)` followed by any
items has the item `W ⬝ I` (which contains `I`) before any bare `I`. -/
theorem no_b11 {c d : Term} (hc : Taint.tb c = false) (hd0 : Taint.tb d = false) (R L : List Term) {n : Nat} :
    ¬ Hd n (on (S ⬝ c ⬝ d ⬝ K ⬝ (S ⬝ c ⬝ d) ⬝ I) R) (on (M ⬝ K ⬝ (S ⬝ c ⬝ d) ⬝ ((S ⬝ c ⬝ d) ⬝ I)) L) := by
  intro h
  obtain ⟨es, he, hn⟩ := b11_freeze hc hd0 R h
  rw [args_on] at he
  have e0 : args (M ⬝ K ⬝ (S ⬝ c ⬝ d) ⬝ ((S ⬝ c ⬝ d) ⬝ I)) = [S ⬝ S, K, S ⬝ c ⬝ d, (S ⬝ c ⬝ d) ⬝ I] := rfl
  rw [e0] at he
  have hWI : hI ((S ⬝ c ⬝ d) ⬝ I) = true := by simp [hI_app, hI]
  rcases es with _ | ⟨e0, _ | ⟨e1, _ | ⟨e2, _ | ⟨e3, es'⟩⟩⟩⟩
  · simp at he
  · simp at he
  · simp at he
  · simp only [List.cons_append, List.nil_append, List.cons.injEq] at he
    obtain ⟨_, _, _, h4, _⟩ := he
    cases h4
  · simp only [List.cons_append, List.cons.injEq] at he
    obtain ⟨_, _, _, h4, _⟩ := he
    have := hn e3 (by simp)
    rw [← h4, hWI] at this; cases this

/-- **The router step**: the B1.1 block start reaches the post-router state in 3 steps (any `c`, `d`, `Z`). -/
theorem b11_router (c d Z : Term) :
    Hd 3 (M ⬝ ((S ⬝ c ⬝ d) ⬝ K) ⬝ (S ⬝ c ⬝ d) ⬝ I ⬝ Z)
      (on (S ⬝ c ⬝ d ⬝ K ⬝ (S ⬝ c ⬝ d) ⬝ I) [(S ⬝ c ⬝ d) ⬝ ((S ⬝ c ⬝ d) ⬝ K ⬝ (S ⬝ c ⬝ d)) ⬝ I, Z]) := .of_runH rfl

/-- **No B1.1 block**: from the block start `M (W K) W I Z`, no run of at least 3 steps reaches the target. -/
theorem no_b11_from_start {c d : Term} (hc : Taint.tb c = false) (hd0 : Taint.tb d = false) (Z : Term)
    (L : List Term) {n : Nat} (hn3 : 3 ≤ n) :
    ¬ Hd n (M ⬝ ((S ⬝ c ⬝ d) ⬝ K) ⬝ (S ⬝ c ⬝ d) ⬝ I ⬝ Z) (on (M ⬝ K ⬝ (S ⬝ c ⬝ d) ⬝ ((S ⬝ c ⬝ d) ⬝ I)) L) := by
  intro h
  obtain ⟨w, h1, h2⟩ := CcHalve.hd_split 3 h hn3
  rw [FirstCall.hd_det h1 (b11_router c d Z)] at h2
  exact no_b11 hc hd0 _ L h2

/-- **No B1.1 block, any length**: from the block start no head run of any length reaches the target (runs of
0, 1, 2 steps are the three explicit terms below; from 3 steps on, `no_b11_from_start`). -/
theorem no_b11_all {c d : Term} (hc : Taint.tb c = false) (hd0 : Taint.tb d = false) (Z : Term)
    (L : List Term) (n : Nat) :
    ¬ Hd n (M ⬝ ((S ⬝ c ⬝ d) ⬝ K) ⬝ (S ⬝ c ⬝ d) ⬝ I ⬝ Z) (on (M ⬝ K ⬝ (S ⬝ c ⬝ d) ⬝ ((S ⬝ c ⬝ d) ⬝ I)) L) := by
  intro h
  have eT : args (on (M ⬝ K ⬝ (S ⬝ c ⬝ d) ⬝ ((S ⬝ c ⬝ d) ⬝ I)) L) =
      S ⬝ S :: K :: (S ⬝ c ⬝ d) :: ((S ⬝ c ⬝ d) ⬝ I) :: L := by rw [args_on]; rfl
  rcases n with _ | _ | _ | n
  · have e := FirstCall.hd_det h (.refl _)
    have e2 := congrArg args e
    rw [eT] at e2
    have e3 : args (M ⬝ ((S ⬝ c ⬝ d) ⬝ K) ⬝ (S ⬝ c ⬝ d) ⬝ I ⬝ Z) =
        [S ⬝ S, (S ⬝ c ⬝ d) ⬝ K, S ⬝ c ⬝ d, I, Z] := rfl
    rw [e3] at e2
    simp only [List.cons.injEq] at e2
    obtain ⟨_, h2, _⟩ := e2
    cases h2
  · have h1 : Hd 1 (M ⬝ ((S ⬝ c ⬝ d) ⬝ K) ⬝ (S ⬝ c ⬝ d) ⬝ I ⬝ Z)
        (S ⬝ S ⬝ (S ⬝ c ⬝ d) ⬝ ((S ⬝ c ⬝ d) ⬝ K ⬝ (S ⬝ c ⬝ d)) ⬝ I ⬝ Z) := .of_runH rfl
    have e2 := congrArg args (FirstCall.hd_det h h1)
    rw [eT] at e2
    have e3 : args (S ⬝ S ⬝ (S ⬝ c ⬝ d) ⬝ ((S ⬝ c ⬝ d) ⬝ K ⬝ (S ⬝ c ⬝ d)) ⬝ I ⬝ Z) =
        [S, S ⬝ c ⬝ d, (S ⬝ c ⬝ d) ⬝ K ⬝ (S ⬝ c ⬝ d), I, Z] := rfl
    rw [e3] at e2
    simp only [List.cons.injEq] at e2
    obtain ⟨h2, _⟩ := e2
    cases h2
  · have h1 : Hd 2 (M ⬝ ((S ⬝ c ⬝ d) ⬝ K) ⬝ (S ⬝ c ⬝ d) ⬝ I ⬝ Z)
        (S ⬝ ((S ⬝ c ⬝ d) ⬝ K ⬝ (S ⬝ c ⬝ d)) ⬝ ((S ⬝ c ⬝ d) ⬝ ((S ⬝ c ⬝ d) ⬝ K ⬝ (S ⬝ c ⬝ d))) ⬝ I ⬝ Z) :=
      .of_runH rfl
    have e2 := congrArg args (FirstCall.hd_det h h1)
    rw [eT] at e2
    have e3 : args (S ⬝ ((S ⬝ c ⬝ d) ⬝ K ⬝ (S ⬝ c ⬝ d)) ⬝ ((S ⬝ c ⬝ d) ⬝ ((S ⬝ c ⬝ d) ⬝ K ⬝ (S ⬝ c ⬝ d))) ⬝ I ⬝ Z) =
        [(S ⬝ c ⬝ d) ⬝ K ⬝ (S ⬝ c ⬝ d), (S ⬝ c ⬝ d) ⬝ ((S ⬝ c ⬝ d) ⬝ K ⬝ (S ⬝ c ⬝ d)), I, Z] := rfl
    rw [e3] at e2
    simp only [List.cons.injEq] at e2
    obtain ⟨h2, _⟩ := e2
    injection h2 with h3 _
    cases h3
  · exact no_b11_from_start hc hd0 Z L (by omega) h

end TowerFreeze
