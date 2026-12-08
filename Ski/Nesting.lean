import Ski.OneUnknown
open Term HnfS

/-!
# What a program can make from one unknown: the nesting law (UNIV-P4-FEEDBACK §130, §131, §142)

Notes: `notes/UNIV-P4-FEEDBACK.md` §130, §131, §142.

As in `OneUnknown`, the unknown `N` is an inert mark, the atom `K` or `I`, and `Part u t` says that `u` is a subterm of `t`.

* `nest`: **let `p` be free of `N`.  In the run of `p N`, wherever a part `Q a b` stands with `Q` free of `N` and `N` in `a`, the whole of `a` is a part of `b`.**  So of two things that a program makes from one unknown and puts side by side, the right one contains the left one.
* `letter`: so every part `J X Y` with `N` in the code `X` has `S S X` inside its rest `Y`.  `letter_U`: every part `U A Y = S (S Y) A` with `N` in `Y` has `S Y` inside `A`.
* `no_lamJ`: no program makes `J (wl N) (J S N)`, although that letter does have the two modes of `OwnRacer.lam`: it hands a visitor `J e M` on to `N` (`lamJ_pass`, `12` steps) and writes on `S (J ν M)` (`lamJ_write`, `20` steps), for all terms.  `OneUnknown.no_lam` left this letter open.
* `device`, `sharp`: in `S A S W → A W (S W)` the right term is the left one with one `S` before it.  So a program can make two terms with the unknown side by side, the left one a proper part of the right one.

**The proof** (`Inv`).  Until `N` comes to the head, the state is a program `P` free of `N` above entries `u₁, u₂, …` that all hold `N` (`Safe`).  Kept are:
`u₁` is a part of `u₂`; if `P` is a tower, so that it can hand over to an entry, then `u₁` and `u₂` *fit* above `u₃` (`Fit`): what `u₃` will meet when `u₁` or `u₂` is opened is a part of `u₃`, and so on inside them; and every entry keeps the law inside itself (`Good`) and the order law (`Hol`).

**Relation to `OneUnknown`.**  For the run of `p N` alone, `no_lam` follows from `letter` (`no_lam_again`), and `ReadReturn.no_jl` from `letter_U`.  `order` does not follow: it also says that the right term is not `N` itself, and it speaks of every part that holds `N`, not only of `Q a` with `Q` free.

**What this is not.**  Nothing is said about letters that only act two-mode, only about the literal forms.  Nothing is said about the time after `N` has been at the head, so nothing about what a number makes while it runs.
There may be no further argument beside `N` at the start: with one that is free of `N` the law fails at once (`beside`); whether `letter` survives such arguments, as `no_lam` does, is not settled here.  Nothing is said about universality.
-/

namespace Nesting
open S10 ParityReader ParityStack SteeredLoop RaceRound OpenLetter OwnRacer OneUnknown
open RightRank (Part Mark St)
open SlotToll (Tower)

/-! ## Parts -/

theorem Part.tr {a b c : Term} (h : Part a b) (h' : Part b c) : Part a c := by
  induction h' with
  | refl => exact h
  | left c _ ih => exact .left c ih
  | right f _ ih => exact .right f ih
theorem part_or {N : Term} (hN : Mark N) : ∀ t : Term, Part N t ∨ ¬ Part N t
  | .app f c => (part_or hN f).elim (fun h => .inl (.left _ h)) fun h =>
      (part_or hN c).elim (fun h' => .inl (.right _ h')) fun h' => .inr fun p => (part_app hN p).elim h h'
  | .S => .inr fun p => by rcases hN with rfl | rfl <;> cases p
  | .K => by rcases hN with rfl | rfl; exact .inl .refl; exact .inr fun p => by cases p
  | .I => by rcases hN with rfl | rfl; exact .inr fun p => by cases p; ; exact .inl .refl

/-! ## The invariant -/

/-- Whatever a part that holds `N` is applied to holds `N`: the order law without its second half. -/
def Hol (N : Term) : Term → Prop
  | .app f c => Hol N f ∧ Hol N c ∧ (Part N f → Part N c)
  | _ => True
theorem Hol.free {N : Term} : ∀ {t : Term}, ¬ Part N t → Hol N t
  | .S, _ => trivial
  | .K, _ => trivial
  | .I, _ => trivial
  | .app f _, h => ⟨Hol.free fun p => h (.left _ p), Hol.free fun p => h (.right f p), fun p => (h (.left _ p)).elim⟩

/-- `Fit N u p`: if the entry `p` is opened above `u`, the last argument of its free program is a part of `u`; the same inside its arguments. -/
def Fit (N u : Term) : Term → Prop
  | .app (.app q w) c => (¬ Part N (q ⬝ w) → Part c u) ∧ (¬ Part N q → Part N w → Fit N u w ∧ Fit N u c)
  | .app q c => ¬ Part N q → Part c u
  | _ => True
theorem Fit.of_part {N u : Term} : ∀ {p : Term}, Part p u → Fit N u p
  | .app (.app _ _) _, h => ⟨fun _ => Part.tr (.right _ .refl) h, fun _ _ =>
      ⟨Fit.of_part (Part.tr (.left _ (.right _ .refl)) h), Fit.of_part (Part.tr (.right _ .refl) h)⟩⟩
  | .app .S _, h => fun _ => Part.tr (.right _ .refl) h
  | .app .K _, h => fun _ => Part.tr (.right _ .refl) h
  | .app .I _, h => fun _ => Part.tr (.right _ .refl) h
  | .S, _ => trivial
  | .K, _ => trivial
  | .I, _ => trivial
theorem Fit.one {N u q w : Term} (h : Fit N u (q ⬝ w)) (hq : ¬ Part N q) : Part w u := by
  cases q with
  | app a b => exact h.1 hq
  | S => exact h hq
  | K => exact h hq
  | I => exact h hq

/-- What every entry keeps: the nesting law for its parts `Q a b`, and for `Q a b c` that `a` and `b` fit above `c`. -/
def Good (N t : Term) : Prop := ∀ Q a b : Term, ¬ Part N Q → Part N a →
  (Part (Q ⬝ a ⬝ b) t → Part a b) ∧ (∀ c, Part (Q ⬝ a ⬝ b ⬝ c) t → Fit N c a ∧ Fit N c b)
theorem Good.sub {N s t : Term} (h : Good N t) (hs : Part s t) : Good N s := fun Q a b h1 h2 =>
  ⟨fun p => (h Q a b h1 h2).1 (Part.tr p hs), fun c p => (h Q a b h1 h2).2 c (Part.tr p hs)⟩
theorem part_cases {u f c : Term} (h : Part u (f ⬝ c)) : u = f ⬝ c ∨ Part u f ∨ Part u c := by
  cases h with
  | refl => exact .inl rfl
  | left _ h => exact .inr (.inl h)
  | right _ h => exact .inr (.inr h)
theorem Good.app {N f c : Term} (hf : Good N f) (hc : Good N c) (h1 : ∀ Q a, f = Q ⬝ a → ¬ Part N Q → Part N a → Part a c)
    (h2 : ∀ Q a b, f = Q ⬝ a ⬝ b → ¬ Part N Q → Part N a → Fit N c a ∧ Fit N c b) : Good N (f ⬝ c) := by
  intro Q a b hQ ha
  refine ⟨fun p => ?_, fun d p => ?_⟩
  · rcases part_cases p with e | p | p
    · injection e with e1 e2; subst e2; exact h1 Q a e1.symm hQ ha
    · exact (hf Q a b hQ ha).1 p
    · exact (hc Q a b hQ ha).1 p
  · rcases part_cases p with e | p | p
    · injection e with e1 e2; subst e2; exact h2 Q a b e1.symm hQ ha
    · exact (hf Q a b hQ ha).2 d p
    · exact (hc Q a b hQ ha).2 d p
theorem Good.free {N t : Term} (h : ¬ Part N t) : Good N t := fun _ _ _ _ ha =>
  ⟨fun p => (h (Part.tr (.left _ (.right _ ha)) p)).elim, fun _ p => (h (Part.tr (.left _ (.left _ (.right _ ha))) p)).elim⟩

/-- A program `P` free of `N` above entries that hold `N`. -/
structure Safe (N P : Term) (us : List Term) : Prop where
  free : ¬ Part N P
  ent : ∀ u ∈ us, Part N u ∧ Good N u ∧ Hol N u
  two : ∀ a b r, us = a :: b :: r → Part a b
  three : Tower P → ∀ a b c r, us = a :: b :: c :: r → Fit N c a ∧ Fit N c b

/-- The state of the run: a program above its entries, or `N` at the head. -/
def Inv (N t : Term) : Prop := (∃ P us, t = on P us ∧ Safe N P us) ∨ ∃ us, t = on N us ∧ ∀ u ∈ us, Good N u

theorem decomp {N : Term} (hN : Mark N) : ∀ u : Term, Part N u → Hol N u → Good N u →
    (∃ ws, u = on N ws ∧ ∀ w ∈ ws, Part N w ∧ Good N w ∧ Hol N w) ∨ ∃ P w ws, u = on P (w :: ws) ∧ ¬ Part N P ∧ ∀ x ∈ w :: ws, Part N x ∧ Good N x ∧ Hol N x
  | .app f c, p, o, g => by
    have hc : Part N c → Part N c ∧ Good N c ∧ Hol N c := fun h => ⟨h, g.sub (.right _ .refl), o.2.1⟩
    rcases part_or hN f with hf | hf
    · have hc := hc (o.2.2 hf)
      rcases decomp hN f hf o.1 (g.sub (.left _ .refl)) with ⟨ws, e, h⟩ | ⟨P, w, ws, e, hP, h⟩
      · refine .inl ⟨ws ++ [c], by rw [e, EvenOdd.on_snoc], fun x hx => ?_⟩
        rcases List.mem_append.1 hx with hx | hx
        · exact h x hx
        · cases hx with | head => exact hc | tail _ h => cases h
      · refine .inr ⟨P, w, ws ++ [c], by rw [e, EvenOdd.on_snoc]; rfl, hP, fun x hx => ?_⟩
        rcases List.mem_append.1 (show x ∈ (w :: ws) ++ [c] from hx) with hx | hx
        · exact h x hx
        · cases hx with | head => exact hc | tail _ h => cases h
    · exact .inr ⟨f, c, [], rfl, hf, fun x hx => by
        cases hx with
        | head => exact hc ((part_app hN p).resolve_left hf)
        | tail _ h => cases h⟩
  | .S, p, _, _ => by rcases hN with rfl | rfl <;> cases p
  | .K, p, _, _ => .inl ⟨[], by cases p; rfl, fun _ h => by cases h⟩
  | .I, p, _, _ => .inl ⟨[], by cases p; rfl, fun _ h => by cases h⟩

theorem part_on {u : Term} : ∀ (r : List Term) {t : Term}, Part u t → Part u (on t r)
  | [], _, h => h
  | _ :: r, _, h => part_on r (.left _ h)
theorem part_mem {u : Term} : ∀ (r : List Term) (t x : Term), x ∈ r → Part u x → Part u (on t r)
  | _ :: r, t, _, .head _, h => part_on r (.right t h)
  | a :: r, t, x, .tail _ hx, h => part_mem r (t ⬝ a) x hx h
theorem step_on {x y : Term} (h : step? x = some y) : ∀ r : List Term, step? (on x r) = some (on y r)
  | [] => h
  | a :: r => step_on (x := x ⬝ a) (y := y ⬝ a) (by simp only [step?, h]) r
theorem hdS_on : ∀ (r : List Term) (x : Term), hdS (on x r) = hdS x
  | [], _ => rfl
  | a :: r, x => hdS_on r (x ⬝ a)
theorem hnf : ∀ P : Term, hdS P = true → step? P = none → P = S ∨ (∃ a, P = S ⬝ a) ∨ ∃ a b, P = S ⬝ a ⬝ b
  | .S, _, _ => .inl rfl
  | .K, h, _ => nomatch h
  | .I, h, _ => nomatch h
  | .app f c, h, h' => by
    have hf : step? f = none := by
      cases e : step? f with
      | none => rfl
      | some f' => simp only [step?, e] at h'; cases h'
    rcases hnf f h hf with rfl | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
    · exact .inr (.inl ⟨c, rfl⟩)
    · exact .inr (.inr ⟨a, c, rfl⟩)
    · exact absurd h' (by intro h; cases h)
theorem st_big {t u : Term} (h : Step t u) : hdS t = true → ∃ a b c, u = a ⬝ b ⬝ c := by
  induction h with
  | S a b c => exact fun _ => ⟨_, _, _, rfl⟩
  | K x y => exact fun h => nomatch h
  | I x => exact fun h => nomatch h
  | left c _ ih => intro h; obtain ⟨_, _, _, rfl⟩ := ih h; exact ⟨_, _, _, rfl⟩

/-- The entry that is at the head gives its program and its entries to the state. -/
theorem open_up {N p q u : Term} {r : List Term} (hN : Mark N) (hp : Part N p ∧ Good N p ∧ Hol N p) (hu : Part N u ∧ Good N u ∧ Hol N u)
    (hqu : Part N (q ⬝ u) ∧ Good N (q ⬝ u) ∧ Hol N (q ⬝ u)) (hr : ∀ x ∈ r, Part N x ∧ Good N x ∧ Hol N x) (hf : Fit N u p) : Inv N (on p (u :: (q ⬝ u) :: r)) := by
  have tl : ∀ ws : List Term, (∀ x ∈ ws, Part N x ∧ Good N x ∧ Hol N x) → ∀ x ∈ ws ++ u :: (q ⬝ u) :: r, Part N x ∧ Good N x ∧ Hol N x := fun ws h x hx => by
    rcases List.mem_append.1 hx with hx | hx
    · exact h x hx
    · cases hx with
      | head => exact hu
      | tail _ hx => cases hx with
        | head => exact hqu
        | tail _ hx => exact hr x hx
  rcases decomp hN p hp.1 hp.2.2 hp.2.1 with ⟨ws, rfl, h⟩ | ⟨P, w, ws, rfl, hP, h⟩
  · exact .inr ⟨ws ++ u :: (q ⬝ u) :: r, ReturnBase.on_app _ _ _, fun x hx => (tl ws h x hx).2.1⟩
  · refine .inl ⟨P, (w :: ws) ++ u :: (q ⬝ u) :: r, ReturnBase.on_app _ _ _, hP, tl _ h, ?_, ?_⟩
    · intro a b r' e
      cases ws with
      | nil => injection e with e1 e; injection e with e2 e; subst e1 e2; exact hf.one hP
      | cons w2 ws => injection e with e1 e; injection e with e2 e; subst e1 e2; exact (hp.2.1 P _ _ hP (h _ (.head _)).1).1 (part_on ws .refl)
    · intro _ a b c r' e
      cases ws with
      | nil =>
        injection e with e1 e; injection e with e2 e; injection e with e3 e; subst e1 e2 e3
        exact ⟨.of_part (.right _ (hf.one hP)), .of_part (.right _ .refl)⟩
      | cons w2 ws => cases ws with
        | nil => injection e with e1 e; injection e with e2 e; injection e with e3 e; subst e1 e2 e3; exact hf.2 hP (h _ (.head _)).1
        | cons w3 ws => injection e with e1 e; injection e with e2 e; injection e with e3 e; subst e1 e2 e3; exact (hp.2.1 P _ _ hP (h _ (.head _)).1).2 _ (part_on ws .refl)

/-- A head step keeps the invariant: the cases are a program with a redex of its own, `S`, `S P₁` and `S P₁ P₂`. -/
theorem inv_step {N t t' : Term} (hN : Mark N) (h1 : step? t = some t') (h2 : hdS t = true) (h : Inv N t) : Inv N t' := by
  rcases h with ⟨P, us, rfl, hs⟩ | ⟨us, rfl, _⟩
  case inr => rw [hdS_on] at h2; rcases hN with rfl | rfl <;> cases h2
  rw [hdS_on] at h2
  cases eP : step? P with
  | some P' =>
    rw [step_on eP] at h1; injection h1 with h1; subst h1
    obtain ⟨a, b, c, rfl⟩ := st_big (step?_sound eP) h2
    exact .inl ⟨_, us, rfl, fun p => hs.free (part_st hN (St.of_step (step?_sound eP) h2) p), hs.ent, hs.two, fun h => by cases h⟩
  | none =>
    rcases hnf P h2 eP with rfl | ⟨P1, rfl⟩ | ⟨P1, P2, rfl⟩
    · match us, hs with
      | [], _ => cases h1
      | [_], _ => cases h1
      | [_, _], _ => cases h1
      | a :: b :: c :: r, hs =>
        rw [show on S (a :: b :: c :: r) = on (S ⬝ a ⬝ b ⬝ c) r from rfl, step_on (show step? (S ⬝ a ⬝ b ⬝ c) = some (a ⬝ c ⬝ (b ⬝ c)) from rfl)] at h1
        injection h1 with h1; subst h1
        have ha := hs.ent a (.head _); have hb := hs.ent b (.tail _ (.head _)); have hc := hs.ent c (.tail _ (.tail _ (.head _)))
        obtain ⟨fa, fb⟩ := hs.three .S a b c r rfl
        refine open_up hN ha hc ⟨.left _ hb.1, .app hb.2.1 hc.2.1 (fun Q a e hQ _ => by subst e; exact fb.one hQ) (fun Q a d e hQ ha => by subst e; exact fb.2 hQ ha), hb.2.2, hc.2.2, fun _ => hc.1⟩
          (fun x hx => hs.ent x (.tail _ (.tail _ (.tail _ hx)))) fa
    · match us, hs with
      | [], _ => cases h1
      | [_], _ => cases h1
      | a :: b :: r, hs =>
        rw [show on (S ⬝ P1) (a :: b :: r) = on (S ⬝ P1 ⬝ a ⬝ b) r from rfl, step_on (show step? (S ⬝ P1 ⬝ a ⬝ b) = some (P1 ⬝ b ⬝ (a ⬝ b)) from rfl)] at h1
        injection h1 with h1; subst h1
        have ha := hs.ent a (.head _); have hb := hs.ent b (.tail _ (.head _)); have ab := hs.two a b r rfl
        refine .inl ⟨P1, b :: (a ⬝ b) :: r, rfl, fun p => hs.free (.right _ p), fun x hx => ?_, fun x y r' e => ?_, fun hT x y z r' e => ?_⟩
        · cases hx with
          | head => exact hb
          | tail _ hx => cases hx with
            | head =>
              refine ⟨.left _ ha.1, .app ha.2.1 hb.2.1 (fun Q w e _ _ => ?_) (fun Q w w' e _ _ => ?_), ha.2.2, hb.2.2, fun _ => hb.1⟩
              · subst e; exact Part.tr (.right _ .refl) ab
              · subst e; exact ⟨.of_part (Part.tr (.left _ (.right _ .refl)) ab), .of_part (Part.tr (.right _ .refl) ab)⟩
            | tail _ hx => exact hs.ent x (.tail _ (.tail _ hx))
        · injection e with e1 e; injection e with e2 e; subst e1 e2; exact .right _ .refl
        · injection e with e1 e; injection e with e2 e; subst e1 e2 e
          obtain ⟨fa, fb⟩ := hs.three (.app hT) _ _ _ _ rfl
          refine ⟨fb, ?_⟩
          have na : ¬ ¬ Part N a := fun h => h ha.1
          cases a with
          | app q w => exact ⟨fun h => (na h).elim, fun hq _ => ⟨.of_part (fa.one hq), fb⟩⟩
          | S => exact absurd ha.1 (by intro p; rcases hN with rfl | rfl <;> cases p)
          | K => exact fun h => (na h).elim
          | I => exact fun h => (na h).elim
    · match us, hs with
      | [], _ => cases h1
      | a :: r, hs =>
        rw [show on (S ⬝ P1 ⬝ P2) (a :: r) = on (S ⬝ P1 ⬝ P2 ⬝ a) r from rfl, step_on (show step? (S ⬝ P1 ⬝ P2 ⬝ a) = some (P1 ⬝ a ⬝ (P2 ⬝ a)) from rfl)] at h1
        injection h1 with h1; subst h1
        have ha := hs.ent a (.head _)
        have hP1 : ¬ Part N P1 := fun p => hs.free (.left _ (.right _ p))
        have hP2 : ¬ Part N P2 := fun p => hs.free (.right _ p)
        refine .inl ⟨P1, a :: (P2 ⬝ a) :: r, rfl, hP1, fun x hx => ?_, fun x y r' e => ?_, fun hT x y z r' e => ?_⟩
        · cases hx with
          | head => exact ha
          | tail _ hx => cases hx with
            | head => exact ⟨.right _ ha.1, .app (.free hP2) ha.2.1 (fun Q w e _ hw => (hP2 (e ▸ .right _ hw)).elim) (fun Q w w' e _ hw => (hP2 (e ▸ .left _ (.right _ hw))).elim), .free hP2, ha.2.2, fun h => (hP2 h).elim⟩
            | tail _ hx => exact hs.ent x (.tail _ hx)
        · injection e with e1 e; injection e with e2 e; subst e1 e2; exact .right _ .refl
        · injection e with e1 e; injection e with e2 e; subst e1 e2 e
          have h := hs.two _ _ _ rfl
          refine ⟨.of_part h, ?_⟩
          cases P2 with
          | app q w => exact ⟨fun _ => h, fun _ hw => (hP2 (.right _ hw)).elim⟩
          | S => exact fun _ => h
          | K => exact fun _ => h
          | I => exact fun _ => h

theorem inv_run {N : Term} (hN : Mark N) {n : Nat} {t v : Term} (h : Hd n t v) : Inv N t → Inv N v := by
  induction h with
  | refl _ => exact id
  | step h1 h2 _ ih => exact fun i => ih (inv_step hN h1 h2 i)
theorem good_mark {N : Term} (hN : Mark N) : Good N N := fun Q a b _ _ => by
  refine ⟨fun p => ?_, fun c p => ?_⟩ <;> rcases hN with rfl | rfl <;> cases p
/-! ## The law -/

/-- **The nesting law.**  `p` is free of the unknown `N`.  In the run of `p N`, at any time before `N` is at the head, wherever a part `Q a b` stands with `Q` free of `N` and `N` in `a`, the whole `a` is a part of `b`. -/
theorem nest {N p : Term} (hN : Mark N) (hp : ¬ Part N p) {n : Nat} {v Q a b : Term} (h : Hd n (p ⬝ N) v) (he : Part (Q ⬝ a ⬝ b) v) (hQ : ¬ Part N Q) (ha : Part N a) : Part a b := by
  have i0 : Inv N (p ⬝ N) := by
    refine .inl ⟨p, [N], rfl, hp, fun x hx => ?_, fun _ _ _ e => ?_, fun _ _ _ _ _ e => ?_⟩
    · cases hx with
      | head => exact ⟨.refl, good_mark hN, by rcases hN with rfl | rfl <;> trivial⟩
      | tail _ h => cases h
    · injection e with _ e; cases e
    · injection e with _ e; cases e
  have look : ∀ (us : List Term) (t : Term), Part (Q ⬝ a ⬝ b) (on t us) → Part (Q ⬝ a ⬝ b) t ∨ (∃ u ∈ us, Part (Q ⬝ a ⬝ b) u) ∨ ∃ us₁ u us₂, us = us₁ ++ u :: us₂ ∧ Q ⬝ a = on t us₁ ∧ b = u := by
    intro us
    induction us with
    | nil => exact fun t h => .inl h
    | cons u us ih =>
      intro t h
      rcases ih (t ⬝ u) h with h | ⟨x, hx, h⟩ | ⟨l1, x, l2, e, h1, h2⟩
      · rcases part_cases h with e | h | h
        · injection e with e1 e2; exact .inr (.inr ⟨[], u, us, rfl, e1, e2⟩)
        · exact .inl h
        · exact .inr (.inl ⟨u, .head _, h⟩)
      · exact .inr (.inl ⟨x, .tail _ hx, h⟩)
      · exact .inr (.inr ⟨u :: l1, x, l2, by rw [e]; rfl, h1, h2⟩)
  have split : ∀ (l : List Term) (t : Term), Q ⬝ a = on t l → l = [] ∧ Q ⬝ a = t ∨ ∃ l', l = l' ++ [a] ∧ Q = on t l' := by
    intro l
    induction l with
    | nil => exact fun t h => .inl ⟨rfl, h⟩
    | cons u l ih =>
      intro t h
      rcases ih (t ⬝ u) h with ⟨h0, h'⟩ | ⟨l', h0, h'⟩
      · injection h' with h1 h2; exact .inr ⟨[], by rw [h0, h2]; rfl, h1⟩
      · exact .inr ⟨u :: l', by rw [h0]; rfl, h'⟩
  rcases inv_run hN h i0 with ⟨P, us, rfl, hs⟩ | ⟨us, rfl, hg⟩
  · rcases look us P he with h | ⟨u, hu, h⟩ | ⟨l1, u, l2, e, h1, rfl⟩
    · exact (hs.free (Part.tr (.left _ (.right _ ha)) h)).elim
    · exact ((hs.ent u hu).2.1 Q a b hQ ha).1 h
    · rcases split l1 P h1 with ⟨_, h⟩ | ⟨l', rfl, h⟩
      · exact (hs.free (h ▸ .right _ ha)).elim
      · cases l' with
        | nil => exact hs.two a b l2 e
        | cons x l' => exact (hQ (h ▸ part_mem _ P x (.head _) (hs.ent x (e ▸ .head _)).1)).elim
  · rcases look us N he with h | ⟨u, hu, h⟩ | ⟨l1, u, l2, e, h1, rfl⟩
    · rcases hN with rfl | rfl <;> cases h
    · exact (hg u hu Q a b hQ ha).1 h
    · rcases split l1 N h1 with ⟨_, h⟩ | ⟨l', rfl, h⟩
      · rcases hN with rfl | rfl <;> cases h
      · exact (hQ (h ▸ part_on l' .refl)).elim
/-- **A letter `J X Y` that a program makes from an unknown `N`, with `N` in its code `X`, has `S S X` inside its rest `Y`.** -/
theorem letter {N p : Term} (hN : Mark N) (hp : ¬ Part N p) {n : Nat} {v X Y : Term} (h : Hd n (p ⬝ N) v) (hX : Part N X) (hv : Part (J X ⬝ Y) v) : Part (S ⬝ S ⬝ X) Y :=
  nest hN hp h hv (by intro q; rcases hN with rfl | rfl <;> cases q) (.right _ hX)
/-- **A part `U A Y` with `N` in `Y` has `S Y` inside `A`.**  So `ReadReturn.no_jl`: no `U (J c) N` with `c` free of `N`. -/
theorem letter_U {N p : Term} (hN : Mark N) (hp : ¬ Part N p) {n : Nat} {v A Y : Term} (h : Hd n (p ⬝ N) v) (hY : Part N Y) (hv : Part (U A Y) v) : Part (S ⬝ Y) A :=
  nest hN hp h hv (by intro q; rcases hN with rfl | rfl <;> cases q) (.right _ hY)
/-- `OneUnknown.no_lam` again, for a program with no further argument. -/
theorem no_lam_again {N p : Term} (hN : Mark N) (hp : ¬ Part N p) {n : Nat} {v : Term} (h : Hd n (p ⬝ N) v) : ¬ Part (lam N) v := fun q => by
  have := letter hN hp h (.right _ (.right _ (.right _ .refl))) q
  rcases hN with rfl | rfl <;> cases this

/-! ## A letter with two modes that no program makes -/

/-- A part is at most as large as the whole. -/
theorem sz_part {u t : Term} (h : Part u t) : TransferLoop.sz u ≤ TransferLoop.sz t := by
  induction h with
  | refl => exact Nat.le_refl _
  | left c _ ih => exact Nat.le_trans ih (Nat.le_add_right _ _)
  | right f _ ih => exact Nat.le_trans ih (Nat.le_add_left _ _)
/-- So no program makes `J (wl N) Y` with fewer than `sz (wl N) + 2` leaves in `Y`; in particular **not `J (wl N) (J S N)`**, which has both modes. -/
theorem no_lamJ {N p : Term} (hN : Mark N) (hp : ¬ Part N p) {n : Nat} {v : Term} (h : Hd n (p ⬝ N) v) : ¬ Part (J (wl N) ⬝ (J S ⬝ N)) v := fun q => by
  have := sz_part (letter hN hp h (.right _ (.right _ (.right _ .refl))) q)
  rcases hN with rfl | rfl <;> exact absurd this (by decide)
/-- `J (wl N) (J S N)` hands a visitor `J e M` on to `N`, literally. -/
theorem lamJ_pass (N e M t : Term) : ∃ l, Hd 12 (J (wl N) ⬝ (J S ⬝ N) ⬝ (J e ⬝ M) ⬝ t) (on (N ⬝ (J e ⬝ M)) l) := ⟨[_, _, _, _, _, _, _], .of_runH rfl⟩
/-- It writes on a visitor `S (J ν M)`, as `wl N` does. -/
theorem lamJ_write (N ν M t : Term) : ∃ l, Hd 20 (J (wl N) ⬝ (J S ⬝ N) ⬝ (S ⬝ (J ν ⬝ M)) ⬝ t) (on (N ⬝ (S ⬝ (J N ⬝ (S ⬝ (J ν ⬝ M))))) l) := ⟨[_, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩

/-! ## Sharpness, and the limit -/

/-- The device of `notes` §142, §143: a datum and `S` on it, side by side. -/
theorem device (A W : Term) : Hd 1 (S ⬝ A ⬝ S ⬝ W) (A ⬝ W ⬝ (S ⬝ W)) := .of_runH rfl
/-- **The two terms side by side can differ by one `S`**: for every program `A` free of `N` there is a program that makes `A N (S N)`. -/
theorem sharp {N A : Term} (hN : Mark N) (hA : ¬ Part N A) : ∃ p, ¬ Part N p ∧ Hd 1 (p ⬝ N) (A ⬝ N ⬝ (S ⬝ N)) := by
  refine ⟨S ⬝ A ⬝ S, fun q => ?_, device A N⟩
  rcases part_app hN q with q | q
  · rcases part_app hN q with q | q
    · rcases hN with rfl | rfl <;> cases q
    · exact hA q
  · rcases hN with rfl | rfl <;> cases q
/-- **With a further argument beside `N` the law fails**, already in the start term `S N S`: `S` and the second `S` are free of `N`, and `N` is no part of `S`. -/
theorem beside {N : Term} (hN : Mark N) : ¬ ∀ (p x : Term), ¬ Part N p → ¬ Part N x → ∀ (n : Nat) (v Q a b : Term), Hd n (p ⬝ N ⬝ x) v → Part (Q ⬝ a ⬝ b) v → ¬ Part N Q → Part N a → Part a b := fun h => by
  have hS : ¬ Part N S := by intro q; rcases hN with rfl | rfl <;> cases q
  exact hS (h S S hS hS 0 _ S N S (.refl _) .refl hS .refl)

end Nesting
