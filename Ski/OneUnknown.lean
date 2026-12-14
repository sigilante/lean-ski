import Ski.OwnRacer
import Ski.RightRank
open Term HnfS

/-!
# What a program can make from one unknown: the order law (UNIV-P4-FEEDBACK §131, §132)

Notes: `notes/UNIV-P4-FEEDBACK.md` §131, §132.

The unknown `N` is an inert mark, the atom `K` or `I` (`RightRank.Mark`): `Hd` contracts only S-heads.  `Part u t`: `u` is a subterm of `t`.

* `Ord.st`, `Ord.hd`: if in a term every part that holds `N` is applied only to terms that hold `N` and are not `N` itself, then an S-step at any place keeps this.
* `order`: **let `p` be free of `N`.  In the run of `p N`, wherever a part `f` that holds `N` is applied to `c`, `c` also holds `N` and is not `N`.**
* `no_twice`: **no program makes `f N` with `N` in `f`**, at any place and time, while `N` has not come to the head.  This holds with any further arguments beside `N`, as long as they are free of `N`; it rests on a weaker invariant (`Apt`) than `order`.
  `no_lam`: so no program makes the letter `lam N = J (wl N) N` of `OwnRacer` from an unknown `N`.

**What this is not.**  Terms with the unknown in two places are not excluded: `SelfStop.start_y` makes `S (J y (bot y))` from any `y`.  The law asks only that the right one be inside an application.
So a term that only acts like `lam N` is not excluded, nor is anything that a program makes after `N` has been run.  In `order`, unlike `no_twice` and `no_lam`, there may be no further argument beside `N` at the start.  Nothing is said about universality.
-/

namespace OneUnknown
open S10 ParityStack SteeredLoop RaceRound OpenLetter OwnRacer
open RightRank (Part Mark)

/-- Wherever a part that holds `N` is applied, its argument holds `N` and is not `N` itself. -/
def Ord (N : Term) : Term → Prop
  | .app f c => Ord N f ∧ Ord N c ∧ (Part N f → Part N c ∧ c ≠ N)
  | _ => True
theorem mark_app {N : Term} (hN : Mark N) (b c : Term) : b ⬝ c ≠ N := by rcases hN with rfl | rfl <;> exact fun h => nomatch h
theorem part_app {N f c : Term} (hN : Mark N) (h : Part N (f ⬝ c)) : Part N f ∨ Part N c := by
  generalize e : f ⬝ c = t at h
  cases h with
  | refl => exact (mark_app hN _ _ e).elim
  | left _ h => injection e with e1 _; exact .inl (e1 ▸ h)
  | right _ h => injection e with _ e2; exact .inr (e2 ▸ h)
theorem Ord.red {N a b c : Term} (hN : Mark N) (h : Ord N (S ⬝ a ⬝ b ⬝ c)) : Ord N (a ⬝ c ⬝ (b ⬝ c)) := by
  obtain ⟨⟨⟨_, oa, _⟩, ob, _⟩, oc, hc⟩ := h
  have ha : Part N a → Part N c ∧ c ≠ N := fun p => hc (.left _ (.right _ p))
  have hb : Part N b → Part N c ∧ c ≠ N := fun p => hc (.right _ p)
  refine ⟨⟨oa, oc, ha⟩, ⟨ob, oc, hb⟩, fun p => ⟨.right _ ?_, mark_app hN _ _⟩⟩
  rcases part_app hN p with p | p
  · exact (ha p).1
  · exact p
theorem part_red {N a b c : Term} (hN : Mark N) (h : Part N (a ⬝ c ⬝ (b ⬝ c))) : Part N (S ⬝ a ⬝ b ⬝ c) := by
  rcases part_app hN h with h | h <;> rcases part_app hN h with h | h
  · exact .left _ (.left _ (.right _ h))
  · exact .right _ h
  · exact .left _ (.right _ h)
  · exact .right _ h
theorem part_st {N t u : Term} (hN : Mark N) (h : RightRank.St t u) : Part N u → Part N t := by
  induction h with
  | red a b c => exact part_red hN
  | left c _ ih => exact fun p => (part_app hN p).elim (fun p => .left _ (ih p)) (.right _)
  | right f _ ih => exact fun p => (part_app hN p).elim (.left _) (fun p => .right _ (ih p))
theorem part_st' {N t u : Term} (hN : Mark N) (h : RightRank.St t u) : Part N t → Part N u := by
  induction h with
  | red a b c =>
    intro p
    rcases part_app hN p with p | p
    · rcases part_app hN p with p | p
      · rcases part_app hN p with p | p
        · rcases hN with rfl | rfl <;> cases p
        · exact .left _ (.left _ p)
      · exact .right _ (.left _ p)
    · exact .right _ (.right _ p)
  | left c _ ih => exact fun p => (part_app hN p).elim (fun p => .left _ (ih p)) (.right _)
  | right f _ ih => exact fun p => (part_app hN p).elim (.left _) (fun p => .right _ (ih p))
/-- An `S`-step at any place keeps the order. -/
theorem Ord.st {N t u : Term} (hN : Mark N) (h : RightRank.St t u) : Ord N t → Ord N u := by
  induction h with
  | red a b c => exact Ord.red hN
  | left c h ih => exact fun ⟨h1, h2, h3⟩ => ⟨ih h1, h2, fun p => h3 (part_st hN h p)⟩
  | right f h ih =>
    refine fun ⟨h1, h2, h3⟩ => ⟨h1, ih h2, fun p => ⟨part_st' hN h (h3 p).1, ?_⟩⟩
    obtain ⟨x, y, rfl⟩ := h.app
    exact mark_app hN x y
theorem Ord.hd {N : Term} (hN : Mark N) {n : Nat} {t v : Term} (h : Hd n t v) : Ord N t → Ord N v := by
  induction h with
  | refl _ => exact id
  | step h1 h2 _ ih => exact fun c => ih (Ord.st hN (RightRank.St.of_step (step?_sound h1) h2) c)
theorem Ord.free {N : Term} : ∀ {t : Term}, ¬ Part N t → Ord N t
  | .S, _ => trivial
  | .K, _ => trivial
  | .I, _ => trivial
  | .app f _, h => ⟨Ord.free fun p => h (.left _ p), Ord.free fun p => h (.right f p), fun p => (h (.left _ p)).elim⟩
theorem Ord.part {N f c t : Term} (h : Part (f ⬝ c) t) : Ord N t → Part N f → Part N c ∧ c ≠ N := by
  induction h with
  | refl => exact fun h => h.2.2
  | left c _ ih => exact fun h => ih h.1
  | right f _ ih => exact fun h => ih h.2.1
/-- **The order law**: `p` free of the unknown `N`.  In the run of `p N`, wherever `f` holds `N` and is applied to `c`, `c` holds `N` and is not `N`. -/
theorem order {N p : Term} (hN : Mark N) (hp : ¬ Part N p) {n : Nat} {v f c : Term} (h : Hd n (p ⬝ N) v) (hv : Part (f ⬝ c) v) (hf : Part N f) : Part N c ∧ c ≠ N :=
  Ord.part hv (Ord.hd hN h ⟨.free hp, by rcases hN with rfl | rfl <;> trivial, fun q => (hp q).elim⟩) hf

/-! ## Further arguments -/

/-- No part that holds `N` is applied to `N` itself. -/
def Apt (N : Term) : Term → Prop
  | .app f c => Apt N f ∧ Apt N c ∧ (Part N f → c ≠ N)
  | _ => True
/-- An `S`-step at any place keeps this, whatever else the term holds. -/
theorem Apt.st {N t u : Term} (hN : Mark N) (h : RightRank.St t u) : Apt N t → Apt N u := by
  induction h with
  | red a b c =>
    rintro ⟨⟨⟨_, oa, _⟩, ob, _⟩, oc, hc⟩
    exact ⟨⟨oa, oc, fun p => hc (.left _ (.right _ p))⟩, ⟨ob, oc, fun p => hc (.right _ p)⟩, fun _ => mark_app hN _ _⟩
  | left c h ih => exact fun ⟨h1, h2, h3⟩ => ⟨ih h1, h2, fun p => h3 (part_st hN h p)⟩
  | right f h ih =>
    refine fun ⟨h1, h2, _⟩ => ⟨h1, ih h2, fun _ => ?_⟩
    obtain ⟨x, y, rfl⟩ := h.app
    exact mark_app hN x y
theorem Apt.hd {N : Term} (hN : Mark N) {n : Nat} {t v : Term} (h : Hd n t v) : Apt N t → Apt N v := by
  induction h with
  | refl _ => exact id
  | step h1 h2 _ ih => exact fun c => ih (Apt.st hN (RightRank.St.of_step (step?_sound h1) h2) c)
theorem Apt.free {N : Term} : ∀ {t : Term}, ¬ Part N t → Apt N t
  | .S, _ => trivial
  | .K, _ => trivial
  | .I, _ => trivial
  | .app f _, h => ⟨Apt.free fun p => h (.left _ p), Apt.free fun p => h (.right f p), fun p => (h (.left _ p)).elim⟩
theorem Apt.on {N : Term} : ∀ (r : List Term) {t : Term}, Apt N t → (∀ x ∈ r, ¬ Part N x) → Apt N (on t r)
  | [], _, h, _ => h
  | x :: r, _, h, hr => Apt.on r ⟨h, .free (hr x (.head _)), fun _ e => hr x (.head _) (e ▸ .refl)⟩ fun y hy => hr y (.tail _ hy)
theorem Apt.part {N f c t : Term} (h : Part (f ⬝ c) t) : Apt N t → Part N f → c ≠ N := by
  induction h with
  | refl => exact fun h => h.2.2
  | left c _ ih => exact fun h => ih h.1
  | right f _ ih => exact fun h => ih h.2.1
/-- **A program never makes `f N` with `N` in `f` from an unknown `N`**, whatever arguments free of `N` stand beside it. -/
theorem no_twice {N p : Term} (hN : Mark N) (hp : ¬ Part N p) (r : List Term) (hr : ∀ x ∈ r, ¬ Part N x) {n : Nat} {v f : Term} (h : Hd n (on (p ⬝ N) r) v) (hf : Part N f) :
    ¬ Part (f ⬝ N) v := fun q =>
  Apt.part q (Apt.hd hN h (Apt.on r ⟨.free hp, by rcases hN with rfl | rfl <;> trivial, fun q => (hp q).elim⟩ hr)) hf rfl
/-- **No program makes `lam N` from an unknown `N`**, nor any `J W N` with `N` in `W`. -/
theorem no_lam {N p : Term} (hN : Mark N) (hp : ¬ Part N p) (r : List Term) (hr : ∀ x ∈ r, ¬ Part N x) {n : Nat} {v : Term} (h : Hd n (on (p ⬝ N) r) v) : ¬ Part (lam N) v :=
  no_twice hN hp r hr h (.right _ (.right _ (.right _ (.right _ (.right _ .refl)))))

end OneUnknown
