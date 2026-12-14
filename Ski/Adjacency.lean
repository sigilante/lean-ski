import Ski.FetchLoop
import Ski.EntryCalc
open Term HnfS

/-!
# The adjacency calculus: what one head step does to the entry list (UNIV-P4-FEEDBACK §289 ADJACENCY, §290)

No script, no search, no enumeration.  Everything below is proved for all terms; the instances are corollaries of runs
already in the library, and one hand trace (`join_layer_steps`) is kernel-checked step by step (`rfl`).

SPINES.  `GrowthWall.hd`, `GrowthWall.args`: every term is `on (hd t) (args t)`; the ENTRIES of `t` are `args t`.  Places are
counted from 1 in prose, list indices from 0 in Lean.  `Hd` moves only terms whose head is `S`, so every step of a run is
`S a b c r → a c (b c) r`.

PROVED.
* A1 `step_entries`: a head step goes from `t = on S (a :: b :: c :: r)` to `u = on a (c :: b c :: r)`, with `hd u = hd a`
  and `args u = args a ++ c :: b c :: r`.  So every entry of `u` is (i) an argument of the old first entry, (ii) the old third
  entry `c`, (iii) the ONE new term `b c`, directly behind `c`, or (iv) an old entry from place 4 on, unchanged and in order.
  Entries are consumed only from the front.  (`step_of`, `hd1`: the step itself.)
* A2, main spine (`nb_step`; `Nb x y l`: `x` directly in front of `y` in `l`): a consecutive pair of `args u` is consecutive
  in `args a`, or consecutive in `r` (old places ≥ 4), or `(c, b c)`, or `(last argument of a, c)`, or `(b c, r₀)`.
  A2, every spine (`adj_step`; `Adj x y t`: some subterm `f x y`, i.e. `x`, `y` consecutive arguments of SOME spine of `t`):
  the same five cases with "consecutive before" read in any spine of `t`, plus a sixth: `(last argument of b, c)`, the pair
  inside the new node `b c`.  `adj_of_on`: main-spine pairs are `Adj` pairs.  THE INVARIANT FORM (`adj_run`): for a predicate
  `Φ` on pairs, `Good Φ t` = every `Adj` pair of `t` satisfies `Φ`; if `Φ` holds for the pairs `(c, b c)`, `(x, c)` when
  `a = f x`, `(x, c)` when `b = f x`, and `(b c, y)` when `y` is the fourth entry, at every term `S` on `[a, b, c, …]` that is
  `Good Φ`, then `Good Φ` is kept along every run.
* A3.  `step_spine'`, `made_spine'`: `WriteLaw.made_spine` re-derived from `step_entries` (`args a ++ [c, b c] ++ r = [P, Q]`
  forces `args a = []`, `c = P`, `Q = b P`).  `EntryCalc.third_needs_call` is NOT re-derived here: its conclusion is about
  EntryCalc's designated entries (a pure PROGRAM in front of a designated list; its M3 is a step whose program is the bare
  `S`), and the spine calculus has no program/entry split.  The nearest spine statement is `kept_run` (below).
* A4, BORN BEHIND (`AOcc w t`: `w` is the right part of some application in `t`, i.e. an entry of some spine of `t`).
  `aocc_step`: one step makes exactly one new argument, `b c`.  `born`: along any run, a `w` that is an argument of a later
  term but no argument (at any depth) of the start was born at a step from `S` on `[a, b, c, …]` as `w = b c`, and the next
  term is `a` on `[c, w, …]`: born directly behind `c`.  `occ_step`, `made`: for any subterm: a new subterm is `b c`, `a c`, or
  a node `on (a c (b c)) r₁` of the new main spine (`r₁` a prefix of `r`).  `back`: the generic trace-back along a run.
* A5, DRIFT.  `step_suffix`: a suffix `s` of the entry list standing behind at least three entries is untouched by the step:
  it is still a suffix (same distance from the END; nothing is inserted behind any of its entries), and the part in front of
  it changes length by `|args a| - 1`.  `kept_run`: along a run in which `s` stands behind at least three entries at every
  step, `s` stays a suffix and moves at most one place forward per step.  `drift_run`: if moreover every step's first entry has
  at least `d + 1` arguments, `s` moves back at least `d` places per step.  `bare_step`: first entry the bare `S`: one place
  forward (drift `-1`).
* INSTANCES.  `fire_drift`: `PausedCounter.fire` (`un P a z ⇒ a (S P a) z J`, 4 steps) moves what stands behind `z` from
  place 5 to place `|args a| + 4`: drift `|args a| - 1`; `fire_handle`: with a visitor `S P' a'` (two arguments: a handle;
  a unit `un X = S cc (S X)` also has two) the drift of one fire is exactly `+1`.  `layer_drift`, `layer_drift_unit`: one
  layer of the compare walk (`ReaderCompare.r1_handle_full`, 10 steps) moves what stands behind `w` from place 5 to place
  `|args A| + 7`: drift `|args A| + 2`, which is 4 when `A` is a unit: `walk_keep`'s four places per layer, layer by layer.
  `join_drift0`: the join loop's layer with the text `S` (`JoinLoop.layer_run`, then the text step): the kept `Y` is entry 4
  before and stands at place `|args x| + 2` after, directly behind `V = S S W`; for a layer `x = S cc x'` that is place 4
  again: drift 0.  `join_layer_steps`: the six steps of that layer, each term written out.  `sg_pass`: `sg x y ⇒ x y (S x y)`.

THE EXCHANGE, WHAT IS PROVED.  "An exchange in which both sides hand handles" is read here as one fire of a unit whose visitor
has two arguments (`fire_handle`): over that fire the entries behind the visitor's next entry `z` move back exactly one
place.  A layer of the compare walk is more than one fire; for it the drift is four (`layer_drift_unit`).  NOT stated: that
every handle-passing exchange of every unit format has drift `≥ 1`.  `drift_run` needs a bound on EVERY step's first entry,
and a fire itself has a step with the bare `S` first (its third step, drift `-1`; by the rule); only the total over the fire
is stated.
HOW DRIFT 0 ARISES (the contrast).  `kept_run` and `drift_run` are about entries that are NOT touched.  In both library walks
with drift 0 the kept entry IS touched: it is the third entry `c` of a step and is put back at place `|args a| + 1`, with the
new `b c` directly behind it (A1 (iii)).  Join (`join_layer_steps`): `Y` is the third entry at the 4th and the 6th step of the
layer (the 6th is the text call `S (x V) (W (x V)) Y`), and the 3rd and 5th steps have the bare `S` first (each moves `Y` one
place forward); `Y` ends where it began because `x V` has three arguments.  `TriDec.unroll` [read off its one-step rule, not
restated here]: the visitor `u` is the third entry of every step, the first entry `lt N g j` has two arguments, so `u` stays
at place 3 and the item `g (lt N g j) u` is born directly behind it.  So "a bare first entry moves kept entries forward, which
is how drift 0 arises" holds for untouched entries only; in both walks drift 0 is the touched kept entry re-placed.

WHAT THIS IS NOT.  No statement about which configurations are reachable from a given start (for that see
`ReturnLaw`); `adj_run` is a closure principle whose hypotheses must be checked for each `Φ`.  Nothing about machines or
universality.
AFTER REVIEW (§295; this block corrects the prose above where they differ).  `adj_step` has FOUR new kinds of pair
besides the old ones: `(c, b c)`; `(x, c)` with `a = f x`; `(x, c)` with `b = f x` (inside the new node `b c`);
`(b c, r₀)`.  `adj_run`'s closure conditions must hold at EVERY `Good Φ` term, not only at reachable ones.  `born`:
an argument (any spine, any depth) of a later term that is an argument nowhere in the start was born at some step as
`b c` with the next term `a` on `[c, b c, r…]`; it does not say the later occurrence descends from that birth.
`kept_run` / `drift_run` ASSUME the suffix at every step before the last (the one-step fact is `step_suffix`) and state
totals.  THE GOAL'S GENERALISED DRIFT LEMMA IS NOT PROVED AS A LEMMA: what exists is `drift_run` (needs a bound at
every step, which fails inside a fire: its third step has the bare `S` first) and exact drifts for two shapes: one
fire with a handle-shaped visitor (+1, `fire_handle`) and one compare layer on a unit (+4, `layer_drift_unit`).  In the
join layer `Y` returns to place 4 only for a layer `x = S cc x'` (in general it ends at place `|args x| + 2`); that it
does so "because" it is re-placed is a hand reading of `join_layer_steps`.
-/

namespace Adjacency
open GrowthWall (hd args hd_on args_on on_hd_args step_S hdS_hd step_on)
open ParityReader (hdS)
open ParityStack (Hd)
open SteeredLoop (on)
open WriteCompare (Occ)

/-- **A1.**  The exact entry list after one head step. -/
theorem step_entries {t u : Term} (hs : hdS t = true) (h : step? t = some u) :
    ∃ a b c r, t = on S (a :: b :: c :: r) ∧ u = on a (c :: (b ⬝ c) :: r) ∧
      hd u = hd a ∧ args u = args a ++ c :: (b ⬝ c) :: r := by
  obtain ⟨a, b, c, r, ha, hu⟩ := step_S h (hdS_hd hs)
  have ht : t = on S (a :: b :: c :: r) := by rw [← ha, ← hdS_hd hs, on_hd_args]
  have hu' : u = on a (c :: (b ⬝ c) :: r) := hu
  refine ⟨a, b, c, r, ht, hu', ?_, ?_⟩
  · rw [hu', hd_on]
  · rw [hu', args_on]

theorem step_of (a b c : Term) (r : List Term) :
    step? (on S (a :: b :: c :: r)) = some (on a (c :: (b ⬝ c) :: r)) :=
  step_on (a := S ⬝ a ⬝ b ⬝ c) (b := a ⬝ c ⬝ (b ⬝ c)) rfl r

theorem hd1 (a b c : Term) (r : List Term) : Hd 1 (on S (a :: b :: c :: r)) (on a (c :: (b ⬝ c) :: r)) :=
  .step (step_of a b c r) (ParityReader.hdS_foldl _ rfl) (.refl _)

/-- Consecutive entries of a list. -/
inductive Nb (x y : Term) : List Term → Prop
  | here (l : List Term) : Nb x y (x :: y :: l)
  | there (z : Term) {l : List Term} : Nb x y l → Nb x y (z :: l)

theorem nb_append {x y : Term} : ∀ (A B : List Term), Nb x y (A ++ B) →
    Nb x y A ∨ Nb x y B ∨ (A.getLast? = some x ∧ B.head? = some y)
  | [], B, h => .inr (.inl h)
  | [z], B, h => by
    cases h with
    | here l => exact .inr (.inr ⟨rfl, rfl⟩)
    | there _ h => exact .inr (.inl h)
  | z :: w :: A, B, h => by
    cases h with
    | here l => exact .inl (.here _)
    | there _ h =>
      rcases nb_append (w :: A) B h with h | h | h
      · exact .inl (.there _ h)
      · exact .inr (.inl h)
      · exact .inr (.inr ⟨by simpa using h.1, h.2⟩)

/-- **A2, main spine.** -/
theorem nb_step (a b c : Term) (r : List Term) {x y : Term} (h : Nb x y (args a ++ c :: (b ⬝ c) :: r)) :
    Nb x y (args a) ∨ Nb x y r ∨ (x = c ∧ y = b ⬝ c) ∨ ((args a).getLast? = some x ∧ y = c) ∨
      (x = b ⬝ c ∧ r.head? = some y) := by
  rcases nb_append _ _ h with h | h | ⟨h1, h2⟩
  · exact .inl h
  · cases h with
    | here l => exact .inr (.inr (.inl ⟨rfl, rfl⟩))
    | there _ h =>
      cases h with
      | here l => exact .inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))
      | there _ h => exact .inr (.inl h)
  · exact .inr (.inr (.inr (.inl ⟨h1, by simpa using h2.symm⟩)))


/-! ## Subterms of `on Q r` -/

theorem occ_self_on (Q : Term) : ∀ l : List Term, Occ Q (on Q l)
  | [] => .refl
  | x :: l => by
    have := occ_self_on (Q ⬝ x) l
    exact WriteCompare.Occ.trans (.left x .refl) this

theorem occ_prefix (Q : Term) (l₁ l₂ : List Term) : Occ (on Q l₁) (on Q (l₁ ++ l₂)) := by
  rw [show on Q (l₁ ++ l₂) = on (on Q l₁) l₂ from List.foldl_append]
  exact occ_self_on _ _

theorem occ_mem (Q : Term) {z : Term} {l : List Term} (hz : z ∈ l) : Occ z (on Q l) := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hz
  have h := occ_prefix Q (l₁ ++ [z]) l₂
  rw [List.append_assoc] at h
  refine WriteCompare.Occ.trans ?_ h
  rw [show on Q (l₁ ++ [z]) = on Q l₁ ⬝ z from List.foldl_append]
  exact .right _ .refl

/-- Every subterm of `on Q l` is in `Q`, in an entry, or a spine node `on Q l₁` with `l₁` a non-empty prefix. -/
theorem occ_on {p : Term} : ∀ (Q : Term) (l : List Term), Occ p (on Q l) →
    Occ p Q ∨ (∃ z ∈ l, Occ p z) ∨ ∃ l₁ z l₂, l = l₁ ++ z :: l₂ ∧ p = on Q l₁ ⬝ z
  | Q, [], h => .inl h
  | Q, x :: l, h => by
    rcases occ_on (Q ⬝ x) l h with h | ⟨z, hz, h⟩ | ⟨l₁, z, l₂, e, hp⟩
    · rcases WriteCompare.Occ.app_inv h with e | h | h
      · exact .inr (.inr ⟨[], x, l, rfl, e⟩)
      · exact .inl h
      · exact .inr (.inl ⟨x, List.mem_cons_self .., h⟩)
    · exact .inr (.inl ⟨z, List.mem_cons_of_mem _ hz, h⟩)
    · exact .inr (.inr ⟨x :: l₁, z, l₂, by rw [e]; rfl, hp⟩)

/-! ## Consecutive arguments anywhere (A2 on every spine) -/

/-- `x` and `y` are consecutive arguments of some spine of `t` (the main spine or one inside a subterm). -/
def Adj (x y t : Term) : Prop := ∃ f, Occ (f ⬝ x ⬝ y) t

theorem adj_of_on {Q x y : Term} {l : List Term} (h : Nb x y l) : Adj x y (on Q l) := by
  induction h generalizing Q with
  | here l => exact ⟨Q, occ_self_on (Q ⬝ x ⬝ y) l⟩
  | there z _ ih => exact ih (Q := Q ⬝ z)

theorem adj_sub {x y s t : Term} (h : Adj x y s) (hs : Occ s t) : Adj x y t :=
  let ⟨f, hf⟩ := h; ⟨f, hf.trans hs⟩

/-- **A2, every spine.**  After a head step from `S a b c r`, consecutive arguments `(x, y)` (in any spine) were consecutive
before, or are `(c, b c)`, or `(x, c)` with `a = f x`, or `(x, c)` with `b = f x` (inside the new node `b c`), or `(b c, r₀)`. -/
theorem adj_step {t u x y : Term} (hs : hdS t = true) (h : step? t = some u) (hA : Adj x y u) :
    ∃ a b c r, t = on S (a :: b :: c :: r) ∧
      (Adj x y t ∨ (x = c ∧ y = b ⬝ c) ∨ (∃ f, a = f ⬝ x ∧ y = c) ∨ (∃ f, b = f ⬝ x ∧ y = c) ∨
        (x = b ⬝ c ∧ ∃ r', r = y :: r')) := by
  obtain ⟨a, b, c, r, ht, hu, -, -⟩ := step_entries hs h
  refine ⟨a, b, c, r, ht, ?_⟩
  obtain ⟨f, hf⟩ := hA
  have hu2 : u = on (a ⬝ c ⬝ (b ⬝ c)) r := hu
  have ht2 : t = on (S ⬝ a ⬝ b ⬝ c) r := ht
  rw [hu2] at hf
  have old : ∀ s, Occ s a ∨ Occ s b ∨ Occ s c → Occ s t := by
    intro s hs
    have hQ : Occ (S ⬝ a ⬝ b ⬝ c) t := by rw [ht2]; exact occ_self_on _ _
    rcases hs with hs | hs | hs
    · exact hs.trans ((WriteCompare.Occ.left _ (.left _ (.right _ .refl))).trans hQ)
    · exact hs.trans ((WriteCompare.Occ.left _ (.right _ .refl)).trans hQ)
    · exact hs.trans ((WriteCompare.Occ.right _ .refl).trans hQ)
  rcases occ_on _ r hf with hq | ⟨z, hz, hq⟩ | ⟨l₁, z, l₂, e, hp⟩
  · rcases WriteCompare.Occ.app_inv hq with e | hq | hq
    · injection e with e1 e2; injection e1 with _ e3
      exact .inr (.inl ⟨e3, e2⟩)
    · rcases WriteCompare.Occ.app_inv hq with e | hq | hq
      · injection e with e1 e2
        exact .inr (.inr (.inl ⟨f, e1.symm, e2⟩))
      · exact .inl ⟨f, old _ (.inl hq)⟩
      · exact .inl ⟨f, old _ (.inr (.inr hq))⟩
    · rcases WriteCompare.Occ.app_inv hq with e | hq | hq
      · injection e with e1 e2
        exact .inr (.inr (.inr (.inl ⟨f, e1.symm, e2⟩)))
      · exact .inl ⟨f, old _ (.inr (.inl hq))⟩
      · exact .inl ⟨f, old _ (.inr (.inr hq))⟩
  · exact .inl ⟨f, hq.trans (by rw [ht2]; exact occ_mem _ hz)⟩
  · injection hp with e1 e2
    subst e2
    rcases List.eq_nil_or_concat l₁ with h1 | ⟨l₀, w, h1⟩
    · subst h1
      injection e1 with _ e3
      exact .inr (.inr (.inr (.inr ⟨e3, l₂, by simpa using e⟩)))
    · subst h1
      rw [List.concat_eq_append] at e1 e
      rw [show on (a ⬝ c ⬝ (b ⬝ c)) (l₀ ++ [w]) = on (a ⬝ c ⬝ (b ⬝ c)) l₀ ⬝ w from List.foldl_append] at e1
      injection e1 with _ e3
      subst e3
      refine .inl ⟨on (S ⬝ a ⬝ b ⬝ c) l₀, ?_⟩
      have := occ_prefix (S ⬝ a ⬝ b ⬝ c) (l₀ ++ [x, y]) l₂
      rw [show on (S ⬝ a ⬝ b ⬝ c) (l₀ ++ [x, y]) = on (S ⬝ a ⬝ b ⬝ c) l₀ ⬝ x ⬝ y from List.foldl_append] at this
      rw [ht2, e]
      rw [show l₀ ++ [x] ++ y :: l₂ = (l₀ ++ [x, y]) ++ l₂ by simp]
      exact this

/-- `Good Φ t`: every pair of consecutive arguments (in any spine) of `t` satisfies `Φ`. -/
def Good (Φ : Term → Term → Prop) (t : Term) : Prop := ∀ x y, Adj x y t → Φ x y

/-- **A2, the invariant form.** -/
theorem adj_run (Φ : Term → Term → Prop)
    (hc : ∀ a b c r, Good Φ (on S (a :: b :: c :: r)) → Φ c (b ⬝ c))
    (ha : ∀ f x b c r, Good Φ (on S ((f ⬝ x) :: b :: c :: r)) → Φ x c)
    (hb : ∀ a f x c r, Good Φ (on S (a :: (f ⬝ x) :: c :: r)) → Φ x c)
    (hr : ∀ a b c y r, Good Φ (on S (a :: b :: c :: y :: r)) → Φ (b ⬝ c) y) :
    ∀ {n : Nat} {t v : Term}, Hd n t v → Good Φ t → Good Φ v := by
  intro n t v h
  induction h with
  | refl _ => exact id
  | step h1 hs _ ih =>
    intro hg
    apply ih
    intro x y hA
    obtain ⟨a, b, c, r, ht, hcase⟩ := adj_step hs h1 hA
    subst ht
    rcases hcase with h | ⟨e1, e2⟩ | ⟨f, e1, e2⟩ | ⟨f, e1, e2⟩ | ⟨e1, r', e2⟩
    · exact hg x y h
    · subst e1; subst e2; exact hc _ _ _ r hg
    · subst e1; subst e2; exact ha _ _ _ _ r hg
    · subst e1; subst e2; exact hb _ _ _ _ r hg
    · subst e1; subst e2; exact hr _ _ _ _ _ hg


/-! ## Births (A4) -/

/-- `w` occurs in `t` as an argument (the right part of some application): an entry of some spine of `t`. -/
def AOcc (w t : Term) : Prop := ∃ f, Occ (f ⬝ w) t

theorem aocc_of_occ {w s t : Term} (h : AOcc w s) (hs : Occ s t) : AOcc w t := let ⟨f, hf⟩ := h; ⟨f, hf.trans hs⟩

theorem aocc_mem (Q : Term) {w : Term} {l : List Term} (hw : w ∈ l) : AOcc w (on Q l) := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hw
  refine ⟨on Q l₁, ?_⟩
  have h := occ_prefix Q (l₁ ++ [w]) l₂
  rw [List.append_assoc, show on Q (l₁ ++ [w]) = on Q l₁ ⬝ w from List.foldl_append] at h
  exact h

/-- One step makes ONE new argument, `b c`. -/
theorem aocc_step {t u w : Term} (hs : hdS t = true) (h : step? t = some u) (hA : AOcc w u) :
    ∃ a b c r, t = on S (a :: b :: c :: r) ∧ (AOcc w t ∨ w = b ⬝ c) := by
  obtain ⟨a, b, c, r, ht, hu, -, -⟩ := step_entries hs h
  refine ⟨a, b, c, r, ht, ?_⟩
  obtain ⟨f, hf⟩ := hA
  have hu2 : u = on (a ⬝ c ⬝ (b ⬝ c)) r := hu
  have ht2 : t = on (S ⬝ a ⬝ b ⬝ c) r := ht
  rw [hu2] at hf
  have hQ : Occ (S ⬝ a ⬝ b ⬝ c) t := by rw [ht2]; exact occ_self_on _ _
  have old : ∀ s, Occ s a ∨ Occ s b ∨ Occ s c → Occ s t := by
    intro s hs
    rcases hs with hs | hs | hs
    · exact hs.trans ((WriteCompare.Occ.left _ (.left _ (.right _ .refl))).trans hQ)
    · exact hs.trans ((WriteCompare.Occ.left _ (.right _ .refl)).trans hQ)
    · exact hs.trans ((WriteCompare.Occ.right _ .refl).trans hQ)
  have hc : AOcc c t := ⟨S ⬝ a ⬝ b, hQ⟩
  rcases occ_on _ r hf with hq | ⟨z, hz, hq⟩ | ⟨l₁, z, l₂, e, hp⟩
  · rcases WriteCompare.Occ.app_inv hq with e | hq | hq
    · injection e with _ e2; exact .inr e2
    · rcases WriteCompare.Occ.app_inv hq with e | hq | hq
      · injection e with _ e2; subst e2; exact .inl hc
      · exact .inl ⟨f, old _ (.inl hq)⟩
      · exact .inl ⟨f, old _ (.inr (.inr hq))⟩
    · rcases WriteCompare.Occ.app_inv hq with e | hq | hq
      · injection e with _ e2; subst e2; exact .inl hc
      · exact .inl ⟨f, old _ (.inr (.inl hq))⟩
      · exact .inl ⟨f, old _ (.inr (.inr hq))⟩
  · exact .inl ⟨f, hq.trans (by rw [ht2]; exact occ_mem _ hz)⟩
  · injection hp with _ e2
    subst e2
    exact .inl (by rw [ht2, e]; exact aocc_mem _ (List.mem_append_right _ (List.mem_cons_self ..)))

/-- Tracing a property back along a run: it held at the start, or some term of the run is where it was made. -/
theorem back {P R : Term → Prop} (hstep : ∀ t u, hdS t = true → step? t = some u → P u → P t ∨ R t) :
    ∀ {n : Nat} {t v : Term}, Hd n t v → P v → P t ∨ ∃ j w, j < n ∧ Hd j t w ∧ R w := by
  intro n t v h
  induction h with
  | refl _ => exact .inl
  | @step n t t₁ t' h1 hs _ ih =>
    intro hv
    rcases ih hv with h | ⟨j, w, hj, hw, hR⟩
    · rcases hstep t t₁ hs h1 h with h | h
      · exact .inl h
      · exact .inr ⟨0, t, Nat.succ_pos n, .refl _, h⟩
    · exact .inr ⟨j + 1, w, Nat.succ_lt_succ hj, .step h1 hs hw, hR⟩

/-- **A4, BORN BEHIND.**  An argument of a term of the run that is no argument of the start was born as `b c` at a step
from `S a b c r`, and the next term is `a` on `[c, b c, r…]`: the new entry stands directly behind `c`. -/
theorem born {n : Nat} {t v w : Term} (h : Hd n t v) (hv : AOcc w v) (ht : ¬ AOcc w t) :
    ∃ j a b c r, j < n ∧ Hd j t (on S (a :: b :: c :: r)) ∧ w = b ⬝ c ∧ Hd (j + 1) t (on a (c :: w :: r)) := by
  have hstep : ∀ t u, hdS t = true → step? t = some u → AOcc w u →
      AOcc w t ∨ ∃ a b c r, t = on S (a :: b :: c :: r) ∧ w = b ⬝ c := by
    intro t u hs h1 hA
    obtain ⟨a, b, c, r, ht, hc⟩ := aocc_step hs h1 hA
    rcases hc with hc | hc
    · exact .inl hc
    · exact .inr ⟨a, b, c, r, ht, hc⟩
  rcases back hstep h hv with h0 | ⟨j, x, hj, hx, a, b, c, r, rfl, hw⟩
  · exact absurd h0 ht
  · subst hw
    exact ⟨j, a, b, c, r, hj, hx, rfl, hx.trans (hd1 a b c r)⟩

/-- Every subterm made by a step is `b c`, `a c`, or a node of the new main spine `on (a c (b c)) r₁`, `r₁` a prefix of `r`. -/
theorem occ_step {t u p : Term} (hs : hdS t = true) (h : step? t = some u) (hp : Occ p u) :
    ∃ a b c r, t = on S (a :: b :: c :: r) ∧
      (Occ p t ∨ p = b ⬝ c ∨ p = a ⬝ c ∨ ∃ r₁ r₂, r = r₁ ++ r₂ ∧ p = on (a ⬝ c ⬝ (b ⬝ c)) r₁) := by
  obtain ⟨a, b, c, r, ht, hu, -, -⟩ := step_entries hs h
  refine ⟨a, b, c, r, ht, ?_⟩
  have hu2 : u = on (a ⬝ c ⬝ (b ⬝ c)) r := hu
  have ht2 : t = on (S ⬝ a ⬝ b ⬝ c) r := ht
  rw [hu2] at hp
  have hQ : Occ (S ⬝ a ⬝ b ⬝ c) t := by rw [ht2]; exact occ_self_on _ _
  have old : ∀ s, Occ s a ∨ Occ s b ∨ Occ s c → Occ s t := by
    intro s hs
    rcases hs with hs | hs | hs
    · exact hs.trans ((WriteCompare.Occ.left _ (.left _ (.right _ .refl))).trans hQ)
    · exact hs.trans ((WriteCompare.Occ.left _ (.right _ .refl)).trans hQ)
    · exact hs.trans ((WriteCompare.Occ.right _ .refl).trans hQ)
  rcases occ_on _ r hp with hq | ⟨z, hz, hq⟩ | ⟨l₁, z, l₂, e, e2⟩
  · rcases WriteCompare.Occ.app_inv hq with e | hq | hq
    · exact .inr (.inr (.inr ⟨[], r, rfl, e⟩))
    · rcases WriteCompare.Occ.app_inv hq with e | hq | hq
      · exact .inr (.inr (.inl e))
      · exact .inl (old _ (.inl hq))
      · exact .inl (old _ (.inr (.inr hq)))
    · rcases WriteCompare.Occ.app_inv hq with e | hq | hq
      · exact .inr (.inl e)
      · exact .inl (old _ (.inr (.inl hq)))
      · exact .inl (old _ (.inr (.inr hq)))
  · exact .inl (hq.trans (by rw [ht2]; exact occ_mem _ hz))
  · refine .inr (.inr (.inr ⟨l₁ ++ [z], l₂, by rw [e]; simp, ?_⟩))
    rw [e2]; exact (show on (a ⬝ c ⬝ (b ⬝ c)) (l₁ ++ [z]) = on (a ⬝ c ⬝ (b ⬝ c)) l₁ ⬝ z from List.foldl_append).symm

/-- The general birth of a subterm along a run. -/
theorem made {n : Nat} {t v p : Term} (h : Hd n t v) (hv : Occ p v) (ht : ¬ Occ p t) :
    ∃ j a b c r, j < n ∧ Hd j t (on S (a :: b :: c :: r)) ∧
      (p = b ⬝ c ∨ p = a ⬝ c ∨ ∃ r₁ r₂, r = r₁ ++ r₂ ∧ p = on (a ⬝ c ⬝ (b ⬝ c)) r₁) := by
  have hstep : ∀ t u, hdS t = true → step? t = some u → Occ p u →
      Occ p t ∨ ∃ a b c r, t = on S (a :: b :: c :: r) ∧
        (p = b ⬝ c ∨ p = a ⬝ c ∨ ∃ r₁ r₂, r = r₁ ++ r₂ ∧ p = on (a ⬝ c ⬝ (b ⬝ c)) r₁) := by
    intro t u hs h1 hA
    obtain ⟨a, b, c, r, ht, hc⟩ := occ_step hs h1 hA
    rcases hc with hc | hc
    · exact .inl hc
    · exact .inr ⟨a, b, c, r, ht, hc⟩
  rcases back hstep h hv with h0 | ⟨j, x, hj, hx, a, b, c, r, rfl, hw⟩
  · exact absurd h0 ht
  · exact ⟨j, a, b, c, r, hj, hx, hw⟩

/-! ## A3: `WriteLaw.made_spine` from the entry list -/

theorem step_spine' {t P Q : Term} (hs : hdS t = true) (h : step? t = some (S ⬝ P ⬝ Q)) : ∃ y, Q = y ⬝ P := by
  obtain ⟨a, b, c, r, -, -, -, hargs⟩ := step_entries hs h
  have e : [P, Q] = args a ++ c :: (b ⬝ c) :: r := hargs
  rcases ha : args a with _ | ⟨x, l⟩
  · rw [ha] at e
    simp only [List.nil_append, List.cons.injEq] at e
    exact ⟨b, by rw [e.2.1, e.1]⟩
  · rw [ha] at e
    simp only [List.cons_append, List.cons.injEq] at e
    obtain ⟨-, e⟩ := e
    cases l with
    | nil => simp at e
    | cons x2 l2 => simp at e

/-- **A3**: `WriteLaw.made_spine`, re-derived from `step_entries`. -/
theorem made_spine' : ∀ {n : Nat} {t P Q : Term}, Hd (n + 1) t (S ⬝ P ⬝ Q) → ∃ y, Q = y ⬝ P
  | 0, _, _, _, .step h1 hs h2 => by cases h2; exact step_spine' hs h1
  | _ + 1, _, _, _, .step _ _ h2 => made_spine' h2


/-! ## A5: the drift -/

theorem args_onS (l : List Term) : args (on S l) = l := by rw [args_on]; rfl

/-- **A5, one step.**  A suffix `s` of the entry list that stands at place 4 or later (behind at least three entries) is
untouched: it is still a suffix after the step (same distance from the END, nothing inserted behind its first entry), and the
part in front of it changes length by `|args a| - 1`, `a` the first entry. -/
theorem step_suffix {t u : Term} (hs : hdS t = true) (h : step? t = some u) {L s : List Term}
    (hL : args t = L ++ s) (h3 : 3 ≤ L.length) :
    ∃ a L', L.head? = some a ∧ args u = L' ++ s ∧ L'.length + 1 = L.length + (args a).length := by
  obtain ⟨a, b, c, r, ht, -, -, hu⟩ := step_entries hs h
  rw [ht, args_onS] at hL
  match L, hL, h3 with
  | x :: y :: z :: L₀, hL, _ =>
    simp only [List.cons_append, List.cons.injEq] at hL
    obtain ⟨e1, e2, e3, e4⟩ := hL
    subst e1; subst e2; subst e3; subst e4
    refine ⟨a, args a ++ c :: (b ⬝ c) :: L₀, rfl, by rw [hu]; simp, by simp; omega⟩

/-- **A5, a run in which the suffix is never touched**: it stays a suffix; each step moves it at most one place forward. -/
theorem kept_run (s : List Term) : ∀ {n : Nat} {t v : Term}, Hd n t v → ∀ L, args t = L ++ s →
    (∀ j w, j < n → Hd j t w → ∃ L₁, args w = L₁ ++ s ∧ 3 ≤ L₁.length) →
    ∃ L', args v = L' ++ s ∧ L.length ≤ L'.length + n := by
  intro n t v h
  induction h with
  | refl _ => intro L hL _; exact ⟨L, hL, Nat.le_add_right _ _⟩
  | @step n t t₁ t' h1 hs _ ih =>
    intro L hL hk
    obtain ⟨L₁, hL₁, h3⟩ := hk 0 t (Nat.succ_pos n) (.refl _)
    have eL : L = L₁ := by rw [hL] at hL₁; exact List.append_cancel_right hL₁
    subst eL
    obtain ⟨a, L', -, hu, hlen⟩ := step_suffix hs h1 hL h3
    obtain ⟨L'', hv, hle⟩ := ih L' hu (fun j w hj hw => hk (j + 1) w (Nat.succ_lt_succ hj) (.step h1 hs hw))
    exact ⟨L'', hv, by omega⟩

/-- **A5, the drift lemma**: if moreover every step's first entry has at least `d + 1` arguments, the suffix moves back at
least `d` places per step. -/
theorem drift_run (s : List Term) (d : Nat) : ∀ {n : Nat} {t v : Term}, Hd n t v → ∀ L, args t = L ++ s →
    (∀ j w, j < n → Hd j t w → ∃ L₁ a, args w = L₁ ++ s ∧ 3 ≤ L₁.length ∧ L₁.head? = some a ∧ d + 1 ≤ (args a).length) →
    ∃ L', args v = L' ++ s ∧ L.length + d * n ≤ L'.length := by
  intro n t v h
  induction h with
  | refl _ => intro L hL _; exact ⟨L, hL, by simp⟩
  | @step n t t₁ t' h1 hs _ ih =>
    intro L hL hk
    obtain ⟨L₁, a₁, hL₁, h3, ha₁, hd⟩ := hk 0 t (Nat.succ_pos n) (.refl _)
    have eL : L = L₁ := by rw [hL] at hL₁; exact List.append_cancel_right hL₁
    subst eL
    obtain ⟨a, L', ha, hu, hlen⟩ := step_suffix hs h1 hL h3
    rw [ha] at ha₁; injection ha₁ with e; subst e
    obtain ⟨L'', hv, hle⟩ := ih L' hu (fun j w hj hw => hk (j + 1) w (Nat.succ_lt_succ hj) (.step h1 hs hw))
    refine ⟨L'', hv, ?_⟩
    rw [Nat.mul_succ]; omega

/-- A step whose first entry is the bare `S`: everything from place 4 on moves ONE place forward (drift `-1`). -/
theorem bare_step (b c : Term) (r : List Term) : Hd 1 (on S (S :: b :: c :: r)) (on S (c :: (b ⬝ c) :: r)) := hd1 S b c r

/-! ## Instances -/

theorem on_spine (a : Term) (l : List Term) : on a l = on (hd a) (args a ++ l) := by
  rw [show on (hd a) (args a ++ l) = on (on (hd a) (args a)) l from List.foldl_append, on_hd_args]

/-- **A fire of a unit** (`PausedCounter.fire`, `un P a z ⇒ a (S P a) z J`): the entries behind `z` stand at place 5
before (behind `cc, S P, a, z`) and at place `|args a| + 4` after: drift `|args a| - 1`. -/
theorem fire_drift (P a z : Term) (r : List Term) :
    args (on (PausedCounter.un P) (a :: z :: r)) = [KeepWalk.cc, S ⬝ P, a, z] ++ r ∧
    ∃ L, L.length = (args a).length + 3 ∧ Hd 4 (on (PausedCounter.un P) (a :: z :: r)) (on (hd a) (L ++ r)) := by
  refine ⟨by rw [args_on]; rfl, ?_⟩
  refine ⟨args a ++ [S ⬝ P ⬝ a, z, S ⬝ P ⬝ a ⬝ (a ⬝ (S ⬝ P ⬝ a)) ⬝ z], by simp, ?_⟩
  have h := PausedCounter.fire P a z r
  rw [List.append_assoc, ← on_spine]
  exact h

/-- With a visitor that has two arguments (a handle `S P' a'`, or a unit), a fire moves the entries behind `z` back ONE place. -/
theorem fire_handle (P P' a' z : Term) (r : List Term) :
    ∃ L, L.length = 5 ∧ Hd 4 (on (PausedCounter.un P) ((S ⬝ P' ⬝ a') :: z :: r)) (on S (L ++ r)) := by
  obtain ⟨-, L, hL, h⟩ := fire_drift P (S ⬝ P' ⬝ a') z r
  exact ⟨L, hL, h⟩

/-- **The layer of the compare walk** (`ReaderCompare.r1_handle_full`): whatever stands behind `w` moves from place 5 to place
`|args A| + 7`: drift `|args A| + 2`; four places when `A` is a unit (`walk_keep`'s four places per layer). -/
theorem layer_drift (A P a w : Term) (s : List Term) :
    args (on (JoinLoop.rd A ⬝ (S ⬝ PausedCounter.un P ⬝ a) ⬝ w) s) = [KeepWalk.cc, S ⬝ A, S ⬝ PausedCounter.un P ⬝ a, w] ++ s ∧
    ∃ L, L.length = (args A).length + 6 ∧ Hd 10 (on (JoinLoop.rd A ⬝ (S ⬝ PausedCounter.un P ⬝ a) ⬝ w) s) (on (hd A) (L ++ s)) := by
  refine ⟨by rw [args_on]; rfl, ?_⟩
  obtain ⟨x₁, x₂, x₃, h⟩ := ReaderCompare.r1_handle_full A P a w
  have h2 := SameCopy.over h s
  refine ⟨args A ++ [S ⬝ P ⬝ (S ⬝ A ⬝ (S ⬝ PausedCounter.un P ⬝ a)),
    S ⬝ PausedCounter.un P ⬝ a ⬝ (S ⬝ P ⬝ (S ⬝ A ⬝ (S ⬝ PausedCounter.un P ⬝ a))), x₁, x₂, w, x₃], by simp, ?_⟩
  rw [List.append_assoc, ← on_spine]
  exact h2

theorem layer_drift_unit (B P a w : Term) (s : List Term) :
    ∃ L, L.length = 8 ∧ Hd 10 (on (JoinLoop.rd (PausedCounter.un B) ⬝ (S ⬝ PausedCounter.un P ⬝ a) ⬝ w) s) (on S (L ++ s)) := by
  obtain ⟨-, L, hL, h⟩ := layer_drift (PausedCounter.un B) P a w s
  exact ⟨L, hL, h⟩

/-- **The join loop's layer with the text `S`** (`JoinLoop.layer_run`, `text_run`): the kept `Y` is the FOURTH entry before
(place 4, behind `cc, x, V`) and stands at place `|args x| + 2` after, directly behind `V`: with `x` a layer `S cc x'` that is
place 4 again (drift 0).  `Y` is NOT untouched: the text call `S (x V) (W (x V)) Y` takes it as its third argument. -/
theorem join_drift0 (W x Y : Term) (s : List Term) : ∃ l,
    Hd 6 (on (S ⬝ KeepWalk.cc ⬝ x ⬝ (S ⬝ S ⬝ W) ⬝ Y) s) (on (hd x) (args x ++ (S ⬝ S ⬝ W) :: Y :: (l ++ s))) := by
  obtain ⟨l, h⟩ := JoinLoop.layer_run S W x Y
  have h2 := h.trans (hd1 (x ⬝ (S ⬝ S ⬝ W)) (W ⬝ (x ⬝ (S ⬝ S ⬝ W))) Y l)
  refine ⟨(W ⬝ (x ⬝ (S ⬝ S ⬝ W)) ⬝ Y) :: l, ?_⟩
  have h3 := SameCopy.over h2 s
  rw [show on (hd x) (args x ++ (S ⬝ S ⬝ W) :: Y :: ((W ⬝ (x ⬝ (S ⬝ S ⬝ W)) ⬝ Y) :: l ++ s)) =
      on (x ⬝ (S ⬝ S ⬝ W)) (Y :: (W ⬝ (x ⬝ (S ⬝ S ⬝ W)) ⬝ Y) :: l ++ s) by
    rw [← on_spine]; rfl]
  exact h3

/-- A "transparent" item: `sg x y ⇒ x y (S x y)`: the next entry `x` comes to the head, and a new term is born behind `y`. -/
theorem sg_pass (x y : Term) (r : List Term) :
    Hd 2 (on PausedCounter.sg (x :: y :: r)) (on x (y :: (S ⬝ x ⬝ y) :: r)) :=
  (Hd.of_runH rfl : Hd 2 (PausedCounter.sg ⬝ x ⬝ y) _).apps r


/-- **The join layer, step by step** (hand trace, each step kernel-checked): `Y` is the third entry before the 4th and the 6th
step; the 3rd and the 5th step have the bare `S` first. -/
theorem join_layer_steps (W x Y : Term) :
    Hd 1 (S ⬝ KeepWalk.cc ⬝ x ⬝ (S ⬝ S ⬝ W) ⬝ Y) (on S [S ⬝ S, S ⬝ S ⬝ W, x ⬝ (S ⬝ S ⬝ W), Y]) ∧
    Hd 1 (on S [S ⬝ S, S ⬝ S ⬝ W, x ⬝ (S ⬝ S ⬝ W), Y]) (on S [S, x ⬝ (S ⬝ S ⬝ W), S ⬝ S ⬝ W ⬝ (x ⬝ (S ⬝ S ⬝ W)), Y]) ∧
    Hd 1 (on S [S, x ⬝ (S ⬝ S ⬝ W), S ⬝ S ⬝ W ⬝ (x ⬝ (S ⬝ S ⬝ W)), Y])
      (on S [S ⬝ S ⬝ W ⬝ (x ⬝ (S ⬝ S ⬝ W)), x ⬝ (S ⬝ S ⬝ W) ⬝ (S ⬝ S ⬝ W ⬝ (x ⬝ (S ⬝ S ⬝ W))), Y]) ∧
    Hd 1 (on S [S ⬝ S ⬝ W ⬝ (x ⬝ (S ⬝ S ⬝ W)), x ⬝ (S ⬝ S ⬝ W) ⬝ (S ⬝ S ⬝ W ⬝ (x ⬝ (S ⬝ S ⬝ W))), Y])
      (on S [S, W, x ⬝ (S ⬝ S ⬝ W), Y, x ⬝ (S ⬝ S ⬝ W) ⬝ (S ⬝ S ⬝ W ⬝ (x ⬝ (S ⬝ S ⬝ W))) ⬝ Y]) ∧
    Hd 1 (on S [S, W, x ⬝ (S ⬝ S ⬝ W), Y, x ⬝ (S ⬝ S ⬝ W) ⬝ (S ⬝ S ⬝ W ⬝ (x ⬝ (S ⬝ S ⬝ W))) ⬝ Y])
      (on S [x ⬝ (S ⬝ S ⬝ W), W ⬝ (x ⬝ (S ⬝ S ⬝ W)), Y, x ⬝ (S ⬝ S ⬝ W) ⬝ (S ⬝ S ⬝ W ⬝ (x ⬝ (S ⬝ S ⬝ W))) ⬝ Y]) ∧
    Hd 1 (on S [x ⬝ (S ⬝ S ⬝ W), W ⬝ (x ⬝ (S ⬝ S ⬝ W)), Y, x ⬝ (S ⬝ S ⬝ W) ⬝ (S ⬝ S ⬝ W ⬝ (x ⬝ (S ⬝ S ⬝ W))) ⬝ Y])
      (on (x ⬝ (S ⬝ S ⬝ W)) [Y, W ⬝ (x ⬝ (S ⬝ S ⬝ W)) ⬝ Y, x ⬝ (S ⬝ S ⬝ W) ⬝ (S ⬝ S ⬝ W ⬝ (x ⬝ (S ⬝ S ⬝ W))) ⬝ Y]) :=
  ⟨.of_runH rfl, .of_runH rfl, .of_runH rfl, .of_runH rfl, .of_runH rfl, .of_runH rfl⟩

end Adjacency
