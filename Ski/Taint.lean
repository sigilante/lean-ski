import Ski.Rebase
import Ski.SlotRound
open Term HnfS

/-!
# Taint: a taint-order invariant of head runs, and what it says about writing a counter over opaque data

Notes: `notes/UNIV-P4-FEEDBACK.md` §302–§311 (here §304, §308).  Integrated from kernel-checked drafts
(`Taint.lean`, and the parts of `Build.lean` about writing; namespace `QuineR`, now `Taint`; the rest of `Build.lean` is
in `Ski.NoWriter`).  No script, no search, no enumeration.  Statements are unchanged from the drafts.

PROVED.  `tn` is any predicate on terms; the HYPOTHESIS `happ : ∀ a b, tn (a ⬝ b) ↔ tn a ∨ tn b` is carried by every
general statement.  `Good tn t`: `t` has no node `a ⬝ b` with `tn a` and `¬ tn b`.  `Has p t`: `p` is a subterm of `t`.
* `good_step` (one head step from `t` with `hdS t = true` keeps `Good tn`), `good_hd` (head runs `Hd n t u` keep it).
* `no_inverted`: from a `Good tn` start, for `tn p` and `¬ tn g`, no term of the run has `p ⬝ g` as a subterm.
  `no_al`: no `al g x` with `tn x`, `¬ tn g`.  `no_ul` (extra hypothesis `¬ tn S`): no `ul x` with `tn x`.
* `good_on` (a `Good` head part on entries that are `Good` and tainted is `Good`), `good_clean`, `good_code_data`.
* The concrete taint `tb` = "contains `K` or `I`" (the atoms `K`, `I` are inert under `Hd`: an OPAQUE datum).
  `no_writer`: for `E` with `Good` (taint `tb`) and EVERY entry of `r` `Good` and tainted, no term of the head run from
  `on E r` contains `ul K`.  So the statement is about an OPAQUE ATOM `K` held right-nested (no tainted ⬝ clean node),
  with all entries tainted and `Good`.  Instances `no_writer_FX` (`F K` on `[I, I]`, `F` clean) and `no_writer_FGX`
  (`F (G K)` on `[I, I]`).
* `zl_not_good` (with `¬ tn S`, `tn w`: the lead `SlotRound.Zl U w` is not `Good`), `vis_good` (`U ⬝ Vis w T'` is `Good`
  when `U` is clean and `Good`, `w`, `T'` `Good`, `T'` tainted).
* `sb_hd`: substituting a term `X` for the atom `K` maps a head run to a head run of the same length.  This is about
  RUNS only: that "contains `ul K`" transfers to "contains `ul X`" under substitution is NOT proved, so `no_writer` is
  not a statement about any concrete counter.
* One-step patterns (rfl, all pieces symbolic): `spine_birth`, `chain`, `chain_ul` (3 steps: the new counter `ul X` is
  written applied to `g₂`, `g₃`, and `g₂` is at the head), `two_behind`.  `front_copy_fired` pins ONE end term:
  `S (S n) (S (S n)) S r₀` with `n = al T3 X` reaches `X` on `[T3 (ul X), ul X (T3 (ul X)), S (ul X), r₀]` in 4 steps
  (the old counter `X` is at the head).  Helpers: `good_head`, `good_swap`, `good_sub`, `tb_app`, `sb`, `sb_on`.

NOT COVERED by `no_writer` (the list of §304): an INVERTED context around the data (a clean right sibling above
`K`); runs that FIRE the data during the write (the run with the atom stops when `K` is at the head); lazy counters;
a concrete counter substituted for the atom (see `sb_hd` above).  For SELF-CODE the atom model is not faithful: a clean
copy of the code can be RE-ASSEMBLED from its own children (`Predecessor.reassembly_example`), and such a copy carries
no taint.  [SUPERSEDED: see AFTER REVIEW below: "the atom model is not faithful" is overstated; `reassembly_example`
supplies the parts, and for a pure-S code started on atom arguments the whole code is never re-born
(`NoQuine.never_arg`).]  By hand only (§304): no counting argument closes the inverted-context case.

WHAT THIS IS NOT.  Not a theorem that no writer exists; nothing about a concrete counter.  No claim of universality.
The self-reproducing continuation (SlotRound's open piece) is not built; as stated for every `σ = S T` and every `x` it
is impossible for pure-S `w` (`NoQuine.no_open_piece`); for the pure-S arguments the loop supplies, which `w` may fire,
it is neither built nor excluded.
Source: notes §303–§311 (here §304, §308).
AFTER REVIEW (§313; this block corrects the prose above where they differ).  The taints satisfying `happ` are exactly
"contains an atom from a fixed set"; with `¬ tn S` they are false on all pure-S terms, where `Good` is vacuous.
`no_writer` needs every INITIAL entry Good and tainted (a pure-S handle, `z` or junk entry breaks it); its conclusion
is about `ul K`, not about a concrete counter; "passive" means only: the run stops when an atom is at the head.  The
instances that exist are `no_writer_FX` and `no_writer_FGX` only.  "Not reachable from a Good start" means: no term of
a run from a Good start contains it.  "The atom model is not faithful" overstated: `reassembly_example` supplies the
parts; for a pure-S code started on atom arguments the whole code is never re-born (`NoQuine.never_arg`).
-/



namespace Taint
open ParityReader (hdS)
open ParityStack (Hd)
open SteeredLoop (on)
open PausedCounter (un tw)
open Rebase (al ul ut ct)

/-- No node with a tainted function part and a clean argument part. -/
def Good (tn : Term → Prop) : Term → Prop
  | a ⬝ b => Good tn a ∧ Good tn b ∧ (tn a → tn b)
  | _ => True

/-- `p` occurs in `t` as a subterm. -/
def Has (p : Term) : Term → Prop
  | a ⬝ b => a ⬝ b = p ∨ Has p a ∨ Has p b
  | t => t = p

variable {tn : Term → Prop}

theorem good_head : ∀ (l : List Term) (h : Term), Good tn (on h l) → Good tn h
  | [], _, g => g
  | x :: l, h, g => (good_head l (h ⬝ x) g).1

/-- Replace the head part by another one that is tainted only if the old one was. -/
theorem good_swap (happ : ∀ a b, tn (a ⬝ b) ↔ tn a ∨ tn b) :
    ∀ (l : List Term) (h h' : Term), Good tn (on h l) → Good tn h' → (tn h' → tn h) → Good tn (on h' l)
  | [], _, _, _, g', _ => g'
  | x :: l, h, h', g, g', i => by
    have gx := good_head l (h ⬝ x) g
    refine good_swap happ l (h ⬝ x) (h' ⬝ x) g ⟨g', gx.2.1, fun t => gx.2.2 (i t)⟩ ?_
    intro t
    rcases (happ h' x).1 t with t | t
    · exact (happ h x).2 (.inl (i t))
    · exact (happ h x).2 (.inr t)

/-- **One head step keeps `Good`.** -/
theorem good_step (happ : ∀ a b, tn (a ⬝ b) ↔ tn a ∨ tn b) {t u : Term}
    (hs : hdS t = true) (h : step? t = some u) (g : Good tn t) : Good tn u := by
  obtain ⟨a, b, c, r, rfl, rfl, -, -⟩ := Adjacency.step_entries hs h
  have g0 : Good tn (S ⬝ a ⬝ b ⬝ c) := good_head r (S ⬝ a ⬝ b ⬝ c) g
  obtain ⟨⟨⟨-, ga, -⟩, gb, -⟩, gc, i⟩ := g0
  have ia : tn a → tn c := fun t => i ((happ _ _).2 (.inl ((happ _ _).2 (.inr t))))
  have ib : tn b → tn c := fun t => i ((happ _ _).2 (.inr t))
  refine good_swap happ r (S ⬝ a ⬝ b ⬝ c) (a ⬝ c ⬝ (b ⬝ c)) g ⟨⟨ga, gc, ia⟩, ⟨gb, gc, ib⟩, ?_⟩ ?_
  · intro t
    rcases (happ a c).1 t with t | t
    · exact (happ b c).2 (.inr (ia t))
    · exact (happ b c).2 (.inr t)
  · intro t
    have tc : tn c := by
      rcases (happ _ _).1 t with t | t
      · rcases (happ a c).1 t with t | t
        · exact ia t
        · exact t
      · rcases (happ b c).1 t with t | t
        · exact ib t
        · exact t
    exact (happ _ _).2 (.inr tc)

/-- **Head runs keep `Good`.** -/
theorem good_hd (happ : ∀ a b, tn (a ⬝ b) ↔ tn a ∨ tn b) {n : Nat} {t u : Term} (h : Hd n t u) :
    Good tn t → Good tn u := by
  induction h with
  | refl _ => exact id
  | step h1 h2 _ ih => exact fun g => ih (good_step happ h2 h1 g)

theorem good_sub {p : Term} : ∀ {t : Term}, Good tn t → Has p t → Good tn p
  | S, g, h => by cases h; exact g
  | K, g, h => by cases h; exact g
  | I, g, h => by cases h; exact g
  | a ⬝ b, g, h => by
    rcases h with h | h | h
    · subst h; exact g
    · exact good_sub g.1 h
    · exact good_sub g.2.1 h

/-- **NO INVERTED NODE IS EVER BORN.**  From a `Good` start, no term of the head run has a subterm `p ⬝ g` with `p`
tainted and `g` clean. -/
theorem no_inverted (happ : ∀ a b, tn (a ⬝ b) ↔ tn a ∨ tn b) {n : Nat} {t u p g : Term} (h : Hd n t u)
    (gt : Good tn t) (hp : tn p) (hg : ¬ tn g) : ¬ Has (p ⬝ g) u :=
  fun hh => hg ((good_sub (good_hd happ h gt) hh).2.2 hp)

/-- No iterator layer `al g x = S (S x) g` over tainted `x` with a clean constant `g`. -/
theorem no_al (happ : ∀ a b, tn (a ⬝ b) ↔ tn a ∨ tn b) {n : Nat} {t u x g : Term} (h : Hd n t u)
    (gt : Good tn t) (hx : tn x) (hg : ¬ tn g) : ¬ Has (al g x) u :=
  no_inverted happ h gt ((happ _ _).2 (.inr ((happ _ _).2 (.inr hx)))) hg

/-- **No unit layer `ul x` over a tainted `x`** (only `S` clean is used). -/
theorem no_ul (happ : ∀ a b, tn (a ⬝ b) ↔ tn a ∨ tn b) (hS : ¬ tn S) {n : Nat} {t u x : Term} (h : Hd n t u)
    (gt : Good tn t) (hx : tn x) : ¬ Has (ul x) u :=
  no_al happ h gt ((happ _ _).2 (.inl ((happ _ _).2 (.inr ((happ _ _).2 (.inr hx)))))) hS

/-- Building a `Good` start: a `Good` head part on `Good` tainted entries. -/
theorem good_on : ∀ (l : List Term) (h : Term), Good tn h → (∀ x ∈ l, Good tn x ∧ tn x) → Good tn (on h l)
  | [], _, g, _ => g
  | x :: l, h, g, hl =>
    good_on l (h ⬝ x) ⟨g, (hl x (List.mem_cons_self ..)).1, fun _ => (hl x (List.mem_cons_self ..)).2⟩
      (fun y hy => hl y (List.mem_cons_of_mem _ hy))

/-! ## The concrete taint: "contains `K` or `I`" (the atoms `K`, `I` are inert under `Hd`: they serve as opaque data) -/

def tb : Term → Bool
  | S => false
  | K => true
  | I => true
  | a ⬝ b => tb a || tb b

theorem tb_app (a b : Term) : tb (a ⬝ b) = true ↔ tb a = true ∨ tb b = true := by
  show (tb a || tb b) = true ↔ _
  exact Iff.of_eq (Bool.or_eq_true _ _)

theorem good_clean : ∀ {t : Term}, tb t = false → Good (fun t => tb t = true) t
  | S, _ => trivial
  | K, _ => trivial
  | I, _ => trivial
  | a ⬝ b, h => by
    have h' : (tb a || tb b) = false := h
    rw [Bool.or_eq_false_iff] at h'
    exact ⟨good_clean h'.1, good_clean h'.2, fun t => by have t2 : tb a = true := t; rw [h'.1] at t2; cases t2⟩

/-- A clean code on a `Good` tainted datum is `Good`. -/
theorem good_code_data {F d : Term} (hF : tb F = false) (gd : Good (fun t => tb t = true) d) :
    Good (fun t => tb t = true) (F ⬝ d) :=
  ⟨good_clean hF, gd, fun t => by have t2 : tb F = true := t; rw [hF] at t2; cases t2⟩

/-- **T2, RIGHT-NESTED DATA: NO WRITER.**  Data `K` (opaque), a continuation `E` in which the data is right-nested
(`Good`), fired on any entries that are tainted and `Good` (the handle `h`, the entry `z`, the junk, all opaque):
no term of the head run has `ul K` as a subterm. -/
theorem no_writer {n : Nat} {E u : Term} {r : List Term} (gE : Good (fun t => tb t = true) E)
    (hr : ∀ x ∈ r, Good (fun t => tb t = true) x ∧ tb x = true) (h : Hd n (on E r) u) : ¬ Has (ul K) u :=
  no_ul (tn := fun t => tb t = true) tb_app (by simp [tb]) h (good_on r E gE hr) rfl

/-- Instances: `E = F K` (code on the bare datum), `E = S A B K` (the redex datum), `E = D D' K`, `E = F (G K)`, on `[I, I]`. -/
theorem no_writer_FX {n : Nat} {F u : Term} (hF : tb F = false) (h : Hd n (F ⬝ K ⬝ I ⬝ I) u) : ¬ Has (ul K) u :=
  no_writer (E := F ⬝ K) (r := [I, I]) (good_code_data hF trivial)
    (by intro x hx; simp at hx; subst hx; exact ⟨trivial, rfl⟩) h

theorem no_writer_FGX {n : Nat} {F G u : Term} (hF : tb F = false) (hG : tb G = false)
    (h : Hd n (F ⬝ (G ⬝ K) ⬝ I ⬝ I) u) : ¬ Has (ul K) u :=
  no_writer (E := F ⬝ (G ⬝ K)) (r := [I, I]) (good_code_data hF (good_code_data hG trivial))
    (by intro x hx; simp at hx; subst hx; exact ⟨trivial, rfl⟩) h

/-- The lead `Zl U w` with `w` tainted is not `Good` (so it is not reachable from a `Good` start), while the
lead's step-7 head part `U ⬝ Vis w T'` is `Good` when `U` is clean and `w`, `T'` are `Good`. -/
theorem zl_not_good {tn : Term → Prop} (happ : ∀ a b, tn (a ⬝ b) ↔ tn a ∨ tn b) (hS : ¬ tn S) {U w : Term}
    (hw : tn w) : ¬ Good tn (SlotRound.Zl U w) := by
  intro g
  have g1 : Good tn (S ⬝ (S ⬝ SlotRound.Yw U w) ⬝ S) := g.1.2.1.2.1
  exact hS (g1.2.2 ((happ _ _).2 (.inr ((happ _ _).2 (.inr ((happ _ _).2 (.inr hw)))))))

theorem vis_good {tn : Term → Prop} (happ : ∀ a b, tn (a ⬝ b) ↔ tn a ∨ tn b) {U w T' : Term}
    (gU : Good tn U) (hU : ¬ tn U) (gw : Good tn w) (gT : Good tn T') (hT : tn T') :
    Good tn (U ⬝ SlotRound.Vis w T') := by
  have hs : tn (S ⬝ T') := (happ _ _).2 (.inr hT)
  have gs : Good tn (S ⬝ T') := ⟨trivial, gT, fun _ => hT⟩
  exact ⟨gU, ⟨gs, ⟨gw, gs, fun _ => hs⟩, fun _ => (happ _ _).2 (.inr hs)⟩, fun t => absurd t hU⟩

end Taint


namespace Taint
open ParityReader (hdS)
open ParityStack (Hd)
open SteeredLoop (on)
open SameCopy (over)
open PausedCounter (un tw)
open Launch (T3)
open ReaderCompare (hh)
open Rebase (al ul ut ct uj)

/-! ## Births of inverted nodes (tainted ⬝ constant): the three patterns -/

/-- From the spine: the datum followed by a constant in the SAME spine: one step. -/
theorem spine_birth (a ν g : Term) : Hd 1 (S ⬝ a ⬝ ν ⬝ g) (a ⬝ g ⬝ (ν ⬝ g)) := .of_runH rfl

/-- THE CHAIN: `S S ν g₁ g₂` writes `ν g₁ g₂` and fires `g₁` on `g₂`: two constants behind `ν` are appended. -/
theorem chain (ν g₁ g₂ : Term) : Hd 2 (S ⬝ S ⬝ ν ⬝ g₁ ⬝ g₂) (g₁ ⬝ g₂ ⬝ (ν ⬝ g₁ ⬝ g₂)) := .of_runH rfl

/-- The chain with `g₁ = S`: three entries behind `ν` are appended, and the SECOND one is fired on the third.
With `ν = S (S (al T3 X))` the written term is `ul X ⬝ g₂ ⬝ g₃`: the new counter applied to `g₂` and `g₃`, as a term (not
fired), and `g₂` is at the head on `[g₃, ul X ⬝ g₂ ⬝ g₃]`. -/
theorem chain_ul (X g₂ g₃ : Term) :
    Hd 3 (S ⬝ S ⬝ (S ⬝ (S ⬝ al T3 X)) ⬝ S ⬝ g₂ ⬝ g₃) (g₂ ⬝ g₃ ⬝ (ul X ⬝ g₂ ⬝ g₃)) := .of_runH rfl

/-- TWO BEHIND: a handle-shaped term `S q τ` at place 1, any `y`, the constant `c` at place 3: `τ c` is born. -/
theorem two_behind (q τ y c : Term) : Hd 2 (S ⬝ (S ⬝ q ⬝ τ) ⬝ y ⬝ c) (q ⬝ c ⬝ (τ ⬝ c) ⬝ (y ⬝ c)) := .of_runH rfl

/-! ## Generic runs are runs for every datum: substitution for the atom `K` -/

def sb (X : Term) : Term → Term
  | K => X
  | a ⬝ b => sb X a ⬝ sb X b
  | t => t

theorem sb_on (X : Term) : ∀ (l : List Term) (h : Term), sb X (on h l) = on (sb X h) (l.map (sb X))
  | [], _ => rfl
  | x :: l, h => sb_on X l (h ⬝ x)

/-- A head run with the opaque atom `K` is a head run of the same length for every term put in its place. -/
theorem sb_hd (X : Term) {n : Nat} {t u : Term} (h : Hd n t u) : Hd n (sb X t) (sb X u) := by
  induction h with
  | refl _ => exact .refl _
  | @step n t t₁ t' h1 h2 _ ih =>
    obtain ⟨a, b, c, r, rfl, rfl, -, -⟩ := Adjacency.step_entries h2 h1
    have e1 : sb X (on S (a :: b :: c :: r)) = on S (sb X a :: sb X b :: sb X c :: r.map (sb X)) := sb_on X _ S
    have e2 : sb X (on a (c :: (b ⬝ c) :: r)) = on (sb X a) (sb X c :: (sb X b ⬝ sb X c) :: r.map (sb X)) := sb_on X _ a
    rw [e1]
    rw [e2] at ih
    exact ((Adjacency.hd1 _ _ _ _).trans ih).cast (by omega)

end Taint

namespace Taint
open ParityStack (Hd)
open Launch (T3)
open Rebase (al ul)

/-- THE FRONT COPY, fired: after a wrap `[c, b c, g, …]` under a head `S`, the only removal of the front copy `c` that
leaves `b c` next to `g` fires `c`: with `c = S n`, `b = S`, `g = S` (the last two births of `ul X`, `n = al T3 X`) the
new counter `ul X` is born and the OLD layer `n` is fired on it (2 steps); with `n = al T3 X` the old counter `X` is then
fired on `T3 (ul X)` (2 more steps).  END TERM: `X` on `[T3 (ul X), ul X (T3 (ul X)), S (ul X), r…]`. -/
theorem front_copy_fired (X r₀ : Term) :
    Hd 4 (S ⬝ (S ⬝ al T3 X) ⬝ (S ⬝ (S ⬝ al T3 X)) ⬝ S ⬝ r₀)
      (X ⬝ (T3 ⬝ ul X) ⬝ (ul X ⬝ (T3 ⬝ ul X)) ⬝ (S ⬝ ul X) ⬝ r₀) := .of_runH rfl

end Taint
