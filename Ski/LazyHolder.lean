import Ski.LoopContract
import Ski.TapeHead
open Term HnfS

/-!
# The lazy holder: a law on inert data, and what firing data allow

Notes: `notes/UNIV-ROAD.md` (step 1, decisive test); `LoopContract.HoldC`, `HoldB`, `HoldW` are the holder
contracts.  The lazy holder is `y (nn u) R`: the base program `S S y` hands it to `R` without writing the store
(`lazy_write`, 4 steps).  *Inert* means: with head `K`.  Such terms never fire under the head runs `Hd` (every
contracted term has head `S`), so `u` and `R` stand for opaque atoms here; the visitor is `I`.

**Proved here.**
* `only_S`: for pure `y` and inert `u`, `R`, a run of `y (nn u) R I` that brings the visitor `I` to the head has
  `y = S`.
* `no_lazy_holder`: for pure `y` and inert `u`, `R`, the term `y (nn u) R` does not meet `HoldC k Y R`, for any
  first side `Y` and any `k`.  For `y = S` the visitor comes to the head, but its second item is `u I (R I)`.  So no
  pure `y` works for all `u` and `R` (`not_all`).
* `no_lazy_holdB`: under the same hypotheses the weaker `HoldB` forces `y = S` and `u = R`.  That exception is real:
  `lazy_same`, for every `R`.
* On firing data `y = S` can meet the weak contract: `lazy_cv`, for `u = cv w` and every `R`.  Its first side is `R`,
  the reader, and not a store.  At the `u = J C V` of the literal stores and the reader `rr q t u` of the loop,
  `y = S` fails `HoldB` for all `C`, `V`, `q`, `t` and all step counts (`S_loop`).
* One datum `d` in the place of `nn u`: `no_visitor` (variables, any reduct: for closed `t`, no reduct of `t d R X` has
  `X` at the head) and `no_contact` (inert `d`, `R`, head runs).  With a whole opaque datum the visitor never comes to the head;
  the law above is about `nn u = S S u`, which does fire.
* The method.  `Tch z t`: `t` ends in the inert `z`.  After the first contact every item from the first `Tch` item on
  ends in `z`, and their number does not go down; with three of them no later argument is consumed (`three`).

**What this is not.**
* In the loop `u = J C V` and `R = rr q t u` can fire.  There only `y = S` is settled (`S_loop`); `y ≠ S` with firing
  `u`, `R` is open.
* `not_all` is about all `u` and `R`.  It does not say that no pure `y` works for all PURE `u` and `R`.
* `no_lazy_holder` refutes `HoldC` at the visitor `I`, and `no_lazy_holdB` at `I` and `K`.  They do not refute a
  contract asked only on pure visitors, or only on the visitors of the loop.
* The holder contracts are sufficient for a reload, not necessary (`LoopContract.other_not_holdB`), so failing them
  does not show that a holder does not reload.
-/

namespace LazyHolder
open ParityReader ParityStack SteeredLoop S10
open SameCopy (nn)
open AddrStack (hdS_on)
open LoopContract (HoldC HoldB HoldW Go go_of)
open LastingPair (cv cv_picks)
open ReLoop (rr)

/-! ## Terms with inert parts, and what ends in an inert term -/

def hdI : Term → Bool
  | I => true
  | app f _ => hdI f
  | _ => false
theorem hdI_on : ∀ (l : List Term) (t : Term), hdI (on t l) = hdI t
  | [], _ => rfl
  | a :: l, t => hdI_on l (t ⬝ a)

/-- Built from `S` and terms with head `K`. -/
inductive Ok : Term → Prop
  | S : Ok S
  | inert {t : Term} : hdK t = true → Ok t
  | app {f x : Term} : Ok f → Ok x → Ok (f ⬝ x)
theorem hdI_of_hdK : ∀ {t : Term}, hdK t = true → hdI t = false
  | K, _ => rfl
  | app f _, h => hdI_of_hdK (t := f) h
theorem Ok.hdI {t : Term} (h : Ok t) : hdI t = false := by
  induction h with
  | S => rfl
  | inert h => exact hdI_of_hdK h
  | app _ _ ih _ => exact ih
theorem Ok.pure {t : Term} (h : PureS t) : Ok t := by
  induction h with
  | S => exact .S
  | app _ _ ih1 ih2 => exact .app ih1 ih2

/-- `t` ends in `z`: it is `z`, or `g x` with `x` ending in `z`. -/
inductive Tch (z : Term) : Term → Prop
  | base : Tch z z
  | app {g x : Term} : Ok g → Tch z x → Tch z (g ⬝ x)
theorem Tch.ok {z t : Term} (hz : hdK z = true) (h : Tch z t) : Ok t := by
  induction h with
  | base => exact .inert hz
  | app hg _ ih => exact .app hg ih
theorem pure_hdK : ∀ {t : Term}, PureS t → hdK t = false
  | _, .S => rfl
  | _, .app (f := f) h _ => pure_hdK (t := f) h
theorem Tch.not_pure {z t : Term} (hz : hdK z = true) (h : Tch z t) : ¬ PureS t := by
  induction h with
  | base => exact fun hp => by rw [pure_hdK hp] at hz; cases hz
  | app _ _ ih => exact fun hp => ih hp.app_inv.2

/-- At least two items after the head. -/
def Two (t : Term) : Prop := ∃ f x y, t = f ⬝ x ⬝ y
/-- What a term can be: a head step leaves at least two items. -/
theorem split {a : Term} (h : Ok a) : a = S ∨ (∃ p, a = S ⬝ p ∧ Ok p) ∨ (∃ p p', a = S ⬝ p ⬝ p' ∧ Ok p ∧ Ok p') ∨
    hdK a = true ∨ ∃ a', step? a = some a' ∧ Ok a' ∧ Two a' := by
  induction h with
  | S => exact .inl rfl
  | inert h => exact .inr (.inr (.inr (.inl h)))
  | @app f x _ hx ih _ =>
    rcases ih with rfl | ⟨p, rfl, hp⟩ | ⟨p, p', rfl, hp, hp'⟩ | h | ⟨a', h, ha, f', x', y', rfl⟩
    · exact .inr (.inl ⟨x, rfl, hx⟩)
    · exact .inr (.inr (.inl ⟨p, x, rfl, hp, hx⟩))
    · exact .inr (.inr (.inr (.inr ⟨_, rfl, .app (.app hp hx) (.app hp' hx), _, _, _, rfl⟩)))
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr ⟨_, by simp only [step?, h], .app ha hx, _, _, _, rfl⟩)))

/-! ## Dead terms: `I` does not come to the head -/

/-- No run of `n` steps ends with `I` at the head. -/
def Dead (n : Nat) (s : Term) : Prop := ∀ s', Hd n s s' → hdI s' = false
theorem dead_zero {s : Term} (h : hdI s = false) : Dead 0 s := fun s' h' => by cases h'; exact h
theorem dead_step {n : Nat} {s s₁ : Term} (h : step? s = some s₁) (h₁ : Dead n s₁) : Dead (n + 1) s := fun s' h' => by
  cases h' with
  | step e _ h2 => rw [h] at e; cases e; exact h₁ s' h2
theorem dead_K {n : Nat} {s : Term} (h : hdK s = true) : Dead n s := fun s' h' => by
  cases h' with
  | refl => exact hdI_of_hdK h
  | step _ e _ => rw [hdK_of_hdS e] at h; cases h
theorem dead_K_on {n : Nat} {a : Term} (h : hdK a = true) (l : List Term) : Dead n (on a l) := dead_K (hdK_foldl l h)
/-- `S p q x` in front. -/
theorem dead_S {n : Nat} {p q x : Term} {l : List Term} (h : Dead n (on (p ⬝ x ⬝ (q ⬝ x)) l)) :
    Dead (n + 1) (on (S ⬝ p ⬝ q ⬝ x) l) := dead_step (step?_foldl rfl l) h
theorem dead_in {n : Nat} {a a' : Term} {l : List Term} (h : step? a = some a') (h' : Dead n (on a' l)) :
    Dead (n + 1) (on a l) := dead_step (step?_foldl h l) h'

/-- **Three items that end in `z`** and nothing after them is consumed. -/
theorem three {z : Term} (hz : hdK z = true) : ∀ (n : Nat) {a x y w : Term}, Ok a → Tch z x → Tch z y → Tch z w →
    ∀ l, Dead n (on a (x :: y :: w :: l))
  | 0, a, _, _, _, ha, _, _, _, l => dead_zero (by rw [hdI_on]; exact ha.hdI)
  | n + 1, a, x, y, w, ha, hx, hy, hw, l => by
    rcases split ha with rfl | ⟨p, rfl, hp⟩ | ⟨p, p', rfl, hp, hp'⟩ | h | ⟨a', h, ha', _⟩
    · refine dead_S (l := l) ?_
      cases hx with
      | base => exact dead_K_on hz (w :: (y ⬝ w) :: l)
      | app hg hx => exact three hz n hg hx hw (.app (hy.ok hz) hw) l
    · exact dead_S (l := w :: l) (three hz n hp hy (.app (hx.ok hz) hy) hw l)
    · exact dead_S (l := y :: w :: l) (three hz n hp hx (.app hp' hx) hy (w :: l))
    · exact dead_K_on h _
    · exact dead_in h (three hz n ha' hx hy hw l)

/-- A term with two items, on two items that end in `z`. -/
theorem two_two {z : Term} (hz : hdK z = true) : ∀ (n : Nat) {a x y : Term}, Ok a → Two a → Tch z x → Tch z y →
    ∀ l, Dead n (on a (x :: y :: l))
  | 0, a, _, _, ha, _, _, _, l => dead_zero (by rw [hdI_on]; exact ha.hdI)
  | n + 1, a, x, y, ha, ⟨f, u, v, e⟩, hx, hy, l => by
    rcases split ha with rfl | ⟨p, rfl, hp⟩ | ⟨p, p', rfl, hp, hp'⟩ | h | ⟨a', h, ha', h2⟩
    · cases e
    · cases e
    · exact dead_S (l := y :: l) (three hz n hp hx (.app hp' hx) hy l)
    · exact dead_K_on h _
    · exact dead_in h (two_two hz n ha' h2 hx hy l)

/-! ## The visitor after two items that end in `z` -/

/-- A term that is dead on every visitor: its head is inert, or it holds two inert items or three items in `z`. -/
inductive Bad (z : Term) : Term → Prop
  | inert {t : Term} : hdK t = true → Bad z t
  | two {g x y : Term} : Ok g → hdK x = true → hdK y = true → Tch z x → Tch z y → Bad z (g ⬝ x ⬝ y)
  | more {g x y w : Term} (l : List Term) : Ok g → Tch z x → Tch z y → Tch z w → Bad z (on g (x :: y :: w :: l))
theorem Bad.app {z t x : Term} (h : Bad z t) (hx : Tch z x) : Bad z (t ⬝ x) := by
  cases h with
  | inert h => exact .inert h
  | two hg _ _ h1 h2 => exact .more [] hg h1 h2 hx
  | @more g x₁ y₁ w₁ l hg h1 h2 h3 =>
    have : on g (x₁ :: y₁ :: w₁ :: l) ⬝ x = on g (x₁ :: y₁ :: w₁ :: (l ++ [x])) := by
      simp only [on, List.foldl_cons, List.foldl_append, List.foldl_nil]
    rw [this]; exact .more _ hg h1 h2 h3

/-- Two inert items in `z`, then the visitor `v`, any term. -/
theorem inert_two {z : Term} (hz : hdK z = true) : ∀ (n : Nat) {a x y : Term}, Ok a → hdK x = true → hdK y = true →
    Tch z x → Tch z y → ∀ v l, Dead n (on a (x :: y :: v :: l))
  | 0, a, _, _, ha, _, _, _, _, v, l => dead_zero (by rw [hdI_on]; exact ha.hdI)
  | n + 1, a, x, y, ha, kx, ky, hx, hy, v, l => by
    rcases split ha with rfl | ⟨p, rfl, hp⟩ | ⟨p, p', rfl, hp, hp'⟩ | h | ⟨a', h, ha', h2⟩
    · exact dead_S (l := l) (dead_K_on (a := x) kx (v :: (y ⬝ v) :: l))
    · exact dead_S (l := v :: l) (inert_two hz n (x := y) (y := x ⬝ y) hp ky kx hy (.app (hx.ok hz) hy) v l)
    · exact dead_S (l := y :: v :: l) (three hz n hp hx (.app hp' hx) hy (v :: l))
    · exact dead_K_on h _
    · exact dead_in h (two_two hz n ha' h2 hx hy (v :: l))
theorem Bad.dead {z t : Term} (hz : hdK z = true) (h : Bad z t) (n : Nat) (v : Term) (l : List Term) :
    Dead n (on t (v :: l)) := by
  cases h with
  | inert h => exact dead_K_on h _
  | two hg kx ky hx hy => exact inert_two hz n hg kx ky hx hy v l
  | @more g x y w l' hg hx hy hw =>
    have := three hz n hg hx hy hw (l' ++ v :: l)
    simpa only [on, List.foldl_cons, List.foldl_append] using this
/-- Two bad items, then the visitor. -/
theorem bad_two {z : Term} (hz : hdK z = true) : ∀ (n : Nat) {a x y : Term}, Ok a → Bad z x → Bad z y →
    Tch z x → Tch z y → ∀ v l, Dead n (on a (x :: y :: v :: l))
  | 0, a, _, _, ha, _, _, _, _, v, l => dead_zero (by rw [hdI_on]; exact ha.hdI)
  | n + 1, a, x, y, ha, bx, dy, hx, hy, v, l => by
    rcases split ha with rfl | ⟨p, rfl, hp⟩ | ⟨p, p', rfl, hp, hp'⟩ | h | ⟨a', h, ha', h2⟩
    · exact dead_S (l := l) (bx.dead hz n v ((y ⬝ v) :: l))
    · exact dead_S (l := v :: l) (bad_two hz n hp dy (bx.app hy) hy (.app (hx.ok hz) hy) v l)
    · exact dead_S (l := y :: v :: l) (three hz n hp hx (.app hp' hx) hy (v :: l))
    · exact dead_K_on h _
    · exact dead_in h (two_two hz n ha' h2 hx hy (v :: l))

/-- **After `S a b` has taken the inert `R`**: on `R`, `b R` and the visitor only `a = S S` is not dead. -/
theorem after_R {R : Term} (hR : hdK R = true) (n : Nat) {a b : Term} (ha : Ok a) (hb : Ok b) (hne : a ≠ S ⬝ S)
    (v : Term) (l : List Term) : Dead n (on a (R :: (b ⬝ R) :: v :: l)) := by
  have t0 : Tch R R := .base
  have t1 : Tch R (b ⬝ R) := .app hb t0
  have t2 : Tch R (R ⬝ (b ⬝ R)) := .app (.inert hR) t1
  have t3 : Tch R (b ⬝ R ⬝ (R ⬝ (b ⬝ R))) := .app (t1.ok hR) t2
  cases n with
  | zero => exact dead_zero (by rw [hdI_on]; exact ha.hdI)
  | succ n =>
    rcases split ha with rfl | ⟨p, rfl, hp⟩ | ⟨p, p', rfl, hp, hp'⟩ | h | ⟨a', h, ha', h2⟩
    · exact dead_S (l := l) (dead_K_on (a := R) hR (v :: (b ⬝ R ⬝ v) :: l))
    · refine dead_S (l := v :: l) ?_
      cases n with
      | zero => exact dead_zero (by show hdI (on p (_ :: _ :: v :: l)) = false; rw [hdI_on]; exact hp.hdI)
      | succ n =>
        rcases split hp with rfl | ⟨p₁, rfl, hp₁⟩ | ⟨p₁, p₂, rfl, hp₁, hp₂⟩ | h | ⟨a', h, ha', h2⟩
        · exact absurd rfl hne
        · exact dead_S (l := v :: l) (bad_two hR n (x := R ⬝ (b ⬝ R)) hp₁ (.inert hR) (.two (x := R) (y := R ⬝ (b ⬝ R)) hb hR hR t0 t2) t2 t3 v l)
        · exact dead_S (l := (R ⬝ (b ⬝ R)) :: v :: l) (three hR n hp₁ t1 (.app hp₂ t1) t2 (v :: l))
        · exact dead_K_on (a := p) h (_ :: _ :: v :: l)
        · exact dead_in (l := _ :: _ :: v :: l) h (two_two hR n ha' h2 t1 t2 (v :: l))
    · exact dead_S (l := (b ⬝ R) :: v :: l) (three hR n hp t0 (.app hp' t0) t1 (v :: l))
    · exact dead_K_on h _
    · exact dead_in h (two_two hR n ha' h2 t0 t1 (v :: l))

/-! ## Before `R`: the contact with `nn u` -/

/-- Two items that end in `u`, then `R` and the visitor: dead, since neither item is `S S`. -/
theorem u_two {u R : Term} (hu : hdK u = true) (hR : hdK R = true) : ∀ (n : Nat) {a x y : Term}, Ok a → Tch u x →
    Tch u y → ∀ v l, Dead n (on a (x :: y :: R :: v :: l))
  | 0, a, _, _, ha, _, _, v, l => dead_zero (by rw [hdI_on]; exact ha.hdI)
  | n + 1, a, x, y, ha, hx, hy, v, l => by
    rcases split ha with rfl | ⟨p, rfl, hp⟩ | ⟨p, p', rfl, hp, hp'⟩ | h | ⟨a', h, ha', h2⟩
    · exact dead_S (l := v :: l) (after_R hR n (hx.ok hu) (hy.ok hu)
        (fun e => hx.not_pure hu (e ▸ .app .S .S)) v l)
    · exact dead_S (l := R :: v :: l) (u_two hu hR n hp hy (.app (hx.ok hu) hy) v l)
    · exact dead_S (l := y :: R :: v :: l) (three hu n hp hx (.app hp' hx) hy (R :: v :: l))
    · exact dead_K_on h _
    · exact dead_in h (two_two hu n ha' h2 hx hy (R :: v :: l))
/-- A term with two items on one item that ends in `u`. -/
theorem u_one {u R : Term} (hu : hdK u = true) (hR : hdK R = true) : ∀ (n : Nat) {a x : Term}, Ok a → Two a →
    Tch u x → ∀ v l, Dead n (on a (x :: R :: v :: l))
  | 0, a, _, ha, _, _, v, l => dead_zero (by rw [hdI_on]; exact ha.hdI)
  | n + 1, a, x, ha, ⟨f, c, d, e⟩, hx, v, l => by
    rcases split ha with rfl | ⟨p, rfl, hp⟩ | ⟨p, p', rfl, hp, hp'⟩ | h | ⟨a', h, ha', h2⟩
    · cases e
    · cases e
    · exact dead_S (l := R :: v :: l) (u_two hu hR n hp hx (.app hp' hx) v l)
    · exact dead_K_on h _
    · exact dead_in h (u_one hu hR n ha' h2 hx v l)

/-! ## The law -/

theorem nn_tch {u : Term} : Tch u (nn u) := .app (.app .S .S) .base

/-- `nn u R` puts `R` at the head. -/
theorem nn_dead {u R : Term} (hR : hdK R = true) (n : Nat) (l : List Term) : Dead n (on (nn u) (R :: l)) := by
  match n, l with
  | 0, l => exact dead_zero (by rw [hdI_on]; rfl)
  | n + 1, [] => exact dead_S (l := []) (match n with
      | 0 => dead_zero rfl
      | _ + 1 => fun _ h => by cases h with | step e _ _ => cases e)
  | 1, v :: l => exact dead_S (l := v :: l) (dead_zero (by show hdI (on (S ⬝ R ⬝ (u ⬝ R)) (v :: l)) = false; rw [hdI_on]; rfl))
  | n + 2, v :: l => exact dead_S (l := v :: l) (dead_S (l := l) (dead_K_on (a := R) hR (v :: _ :: l)))

/-- **Only `y = S`** brings the visitor to the head. -/
theorem only_S {y u R s : Term} {n : Nat} (hy : PureS y) (hu : hdK u = true) (hR : hdK R = true)
    (h : Hd n (y ⬝ nn u ⬝ R ⬝ I) s) (hs : hdI s = true) : y = S := by
  have dead : ∀ {t : Term}, Dead n t → t = y ⬝ nn u ⬝ R ⬝ I → y = S := fun d e => by
    rw [d s (e ▸ h)] at hs; cases hs
  cases hy with
  | S => rfl
  | @app f p hf hp =>
    cases hf with
    | @app f' x' hf' hx' =>
      exact dead (u_one hu hR n (.app (.app (.pure hf') (.pure hx')) (.pure hp)) ⟨_, _, _, rfl⟩ nn_tch I []) rfl
    | S =>
      refine dead (t := on (S ⬝ p ⬝ nn u ⬝ R) [I]) ?_ rfl
      cases n with
      | zero => exact dead_zero rfl
      | succ n =>
        refine dead_S (l := [I]) ?_
        by_cases e : p = S ⬝ S
        · subst e
          cases n with
          | zero => exact dead_zero rfl
          | succ n =>
            refine dead_S (p := S) (q := R) (x := nn u ⬝ R) (l := [I]) ?_
            cases n with
            | zero => exact dead_zero rfl
            | succ n => exact dead_S (l := []) (nn_dead hR n [I, R ⬝ (nn u ⬝ R) ⬝ I])
        · exact after_R hR n (.pure hp) (nn_tch.ok hu) e I []

/-- **No lazy holder on inert data**: `y (nn u) R` does not meet the holder contract. -/
theorem no_lazy_holder {y u R : Term} (hy : PureS y) (hu : hdK u = true) (hR : hdK R = true) (k : Nat) (Y : Term) :
    ¬ HoldC k Y R (y ⬝ nn u ⬝ R) := by
  intro h
  obtain ⟨l, h1⟩ := h I
  have e := only_S hy hu hR h1 (by rw [hdI_on]; rfl)
  subst e
  have h2 : Hd 3 (S ⬝ nn u ⬝ R ⬝ I) (on (I ⬝ (R ⬝ I) ⬝ (u ⬝ I ⬝ (R ⬝ I))) []) := .of_runH rfl
  have e := congrArg (AddrStack.spine · []) (AddrStack.hd_uniq h1 (by rw [hdS_on]; rfl) rfl h2)
  simp only [AddrStack.spine_on] at e
  simp only [AddrStack.spine, List.append_nil, List.cons.injEq, Term.app.injEq] at e
  have : (R ⬝ I) = I := e.2.1.2.symm
  cases this

/-- So no pure `y` gives a holder for all `u` and `R`. -/
theorem not_all {y : Term} (hy : PureS y) : ¬ ∀ u R, ∃ k Y, HoldC k Y R (y ⬝ nn u ⬝ R) := fun h =>
  let ⟨k, Y, h⟩ := h K K
  no_lazy_holder hy rfl rfl k Y h

/-- The base program `S S y` hands `R` the lazy holder. -/
theorem lazy_write (y u R : Term) : Go 4 (S ⬝ S ⬝ y ⬝ nn u ⬝ R) (R ⬝ (y ⬝ nn u ⬝ R)) := go_of ⟨[_], .of_runH rfl⟩

/-! ## The weaker contract -/

theorem on_snoc (l : List Term) (t x : Term) : on t (l ++ [x]) = on t l ⬝ x := by
  simp only [on, List.foldl_append, List.foldl_cons, List.foldl_nil]
theorem spine_append : ∀ (t : Term) (l : List Term), AddrStack.spine t l = AddrStack.spine t [] ++ l
  | app f x, l => by
    simp only [AddrStack.spine]
    rw [spine_append f (x :: l), spine_append f [x], List.append_assoc]; rfl
  | S, _ => rfl
  | K, _ => rfl
  | I, _ => rfl
theorem same_or {u R X : Term} {r : List Term} (hx : R ⬝ X ≠ X) (h : on (R ⬝ X) r = u ⬝ X ⬝ (R ⬝ X)) :
    u = R ∨ ∃ i, u = on (R ⬝ X) i := by
  rcases List.eq_nil_or_concat r with rfl | ⟨r, b, rfl⟩
  · exact absurd (Term.app.inj h).2.symm hx
  · rw [List.concat_eq_append, on_snoc] at h
    have h := (Term.app.inj h).1
    rcases List.eq_nil_or_concat r with rfl | ⟨r, b, rfl⟩
    · exact .inl (Term.app.inj h).1.symm
    · rw [List.concat_eq_append, on_snoc] at h
      exact .inr ⟨_, (Term.app.inj h).1.symm⟩
/-- The items that `S (nn u) R` hands to a visitor that stops the run. -/
theorem S_items {u R X A B : Term} {k : Nat} {l : List Term} (hX : hdS X = false) (sX : AddrStack.spine X [] = [])
    (h : Hd k (S ⬝ nn u ⬝ R ⬝ X) (on (X ⬝ A ⬝ B) l)) : B = u ⬝ X ⬝ (R ⬝ X) := by
  have h3 : Hd 3 (S ⬝ nn u ⬝ R ⬝ X) (on (X ⬝ (R ⬝ X) ⬝ (u ⬝ X ⬝ (R ⬝ X))) []) := .of_runH rfl
  have e := congrArg (AddrStack.spine · []) (AddrStack.hd_uniq h (by rw [hdS_on]; exact hX) (by exact hX) h3)
  simp only [AddrStack.spine_on] at e
  simp only [AddrStack.spine] at e
  rw [spine_append X, spine_append X (_ :: _), sX] at e
  simp only [List.nil_append, List.append_nil, List.cons.injEq] at e
  exact e.2.1

/-- **On inert data the weaker contract forces `y = S` and `u = R`.** -/
theorem no_lazy_holdB {y u R : Term} (hy : PureS y) (hu : hdK u = true) (hR : hdK R = true) {k i : Nat}
    (h : HoldB k i R (y ⬝ nn u ⬝ R)) : y = S ∧ u = R := by
  have hs : y = S := by
    obtain ⟨A, B, l, h1, _⟩ := h I
    exact only_S hy hu hR h1 (by rw [hdI_on]; rfl)
  subst hs
  have key : ∀ X, hdS X = false → AddrStack.spine X [] = [] → ∃ r, on (R ⬝ X) r = u ⬝ X ⬝ (R ⬝ X) := by
    intro X hX sX
    obtain ⟨A, B, l, h1, h2⟩ := h X
    have eB := S_items hX sX h1
    subst eB
    obtain ⟨r', h4⟩ := h2 []
    generalize e' : on (R ⬝ X) r' = v at h4
    cases h4 with
    | refl => exact ⟨r', e'⟩
    | step _ s _ =>
      have := hdK_of_hdS s
      rw [show hdK (on (u ⬝ X ⬝ (R ⬝ X)) []) = hdK u from rfl, hu] at this; cases this
  refine ⟨rfl, ?_⟩
  obtain ⟨r1, e1⟩ := key I rfl rfl
  obtain ⟨r2, e2⟩ := key K rfl rfl
  rcases same_or (fun h => by cases h) e1 with h | ⟨i1, a1⟩
  · exact h
  rcases same_or (fun h => by cases h) e2 with h | ⟨i2, a2⟩
  · exact h
  have e := congrArg (AddrStack.spine · []) (a1.symm.trans a2)
  simp only [AddrStack.spine_on] at e
  simp only [AddrStack.spine] at e
  rw [spine_append R, spine_append R (K :: _)] at e
  cases List.append_cancel_left e
/-- The exception `u = R` is real, for every `R`; the first side is `R` too. -/
theorem lazy_same (R : Term) : HoldW 3 0 0 R R (S ⬝ nn R ⬝ R) :=
  fun _ => ⟨_, _, [], .of_runH rfl, .refl _, fun _ => ⟨_ :: _, .refl _⟩⟩
/-- **Firing data can give a weak lazy holder**: `u = cv w`.  Its first side is `R`, not a store. -/
theorem lazy_cv (w R : Term) : HoldW 3 0 5 R R (S ⬝ nn (cv w) ⬝ R) :=
  fun _ => ⟨_, _, [], .of_runH rfl, .refl _, fun r => cv_picks w _ _ r⟩

/-- **`y = S` in the loop**: at the `u = J C V` of the literal stores and the loop's own reader it does not meet
`HoldB`. -/
theorem S_loop (C V q t : Term) (k i : Nat) :
    ¬ HoldB k i (rr q t (J C ⬝ V)) (S ⬝ nn (J C ⬝ V) ⬝ rr q t (J C ⬝ V)) := by
  intro h
  obtain ⟨A, B, l, h1, h2⟩ := h I
  have eB := S_items rfl rfl h1
  subst eB
  obtain ⟨r', h4⟩ := h2 []
  generalize hR : rr q t (J C ⬝ V) = R at h4
  have key : ∀ {v : Term}, (AddrStack.spine v []).head? ≠ some (S ⬝ (S ⬝ S)) → on (R ⬝ I) r' ≠ v := by
    intro v hv e
    rw [← e, AddrStack.spine_on, ← hR] at hv
    exact hv rfl
  generalize e' : on (R ⬝ I) r' = v at h4
  cases h4 with
  | refl => exact key (v := J C ⬝ V ⬝ I ⬝ (R ⬝ I)) (by simp [AddrStack.spine, J]) e'
  | step s _ h5 =>
    cases s
    cases h5 with
    | refl => exact key (v := S ⬝ S ⬝ C ⬝ I ⬝ (V ⬝ I) ⬝ (R ⬝ I)) (by simp [AddrStack.spine]) e'
    | step s _ h6 =>
      cases s
      cases h6 with
      | refl => exact key (v := S ⬝ I ⬝ (C ⬝ I) ⬝ (V ⬝ I) ⬝ (R ⬝ I)) (by simp [AddrStack.spine]) e'
      | step s _ h7 =>
        cases s
        cases h7 with
        | refl => exact key (v := I ⬝ (V ⬝ I) ⬝ (C ⬝ I ⬝ (V ⬝ I)) ⬝ (R ⬝ I)) (by simp [AddrStack.spine]) e'
        | step _ s _ => cases s

/-! ## One opaque datum: the visitor never comes to the head -/

/-- On inert `d` and `R` no head run of `y d R I` brings the visitor to the head. -/
theorem no_contact {y d R : Term} (hy : PureS y) (hd : hdK d = true) (hR : hdK R = true) (n : Nat) :
    Dead n (y ⬝ d ⬝ R ⬝ I) := by
  cases hy with
  | S => cases n with
    | zero => exact dead_zero rfl
    | succ n => exact dead_S (l := []) (dead_K_on hd [I, R ⬝ I])
  | @app f p hf hp =>
    cases hf with
    | @app f' x' hf' hx' =>
      exact u_one hd hR n (.app (.app (.pure hf') (.pure hx')) (.pure hp)) ⟨_, _, _, rfl⟩ .base I []
    | S =>
      cases n with
      | zero => exact dead_zero rfl
      | succ n =>
        refine dead_S (l := [I]) ?_
        by_cases e : p = S ⬝ S
        · subst e
          cases n with
          | zero => exact dead_zero rfl
          | succ n =>
            refine dead_S (p := S) (q := R) (x := d ⬝ R) (l := [I]) ?_
            cases n with
            | zero => exact dead_zero rfl
            | succ n => exact dead_S (l := []) (dead_K (hdK_foldl [R, I, R ⬝ (d ⬝ R) ⬝ I] hd))
        · exact after_R hR n (.pure hp) (.inert hd) e I []

section Variables
open PureSBasics.Open Routing

/-- Every variable one place up. -/
def sh : VTerm → VTerm
  | .S => .S
  | .var n => .var (n + 1)
  | .app f x => .app (sh f) (sh x)
theorem sh_step {t u : VTerm} (h : VStep t u) : VStep (sh t) (sh u) := by
  induction h with
  | S f g x => exact .S _ _ _
  | left x _ ih => exact .left _ ih
  | right f _ ih => exact .right _ ih
theorem sh_steps {t u : VTerm} (h : VSteps t u) : VSteps (sh t) (sh u) := by
  induction h with
  | refl => exact .refl _
  | step h _ ih => exact .step (sh_step h) ih
theorem lf0 : ∀ {t : VTerm}, vc t = true → FifthArg.lf (.x 3) (RoutingLaw.emb (sh t)) = false
  | .S, _ => rfl
  | .var _, h => by cases h
  | .app f x, h => by
    simp only [vc, Bool.and_eq_true] at h
    simp only [sh, RoutingLaw.emb, FifthArg.lf, lf0 h.1, lf0 h.2, Bool.or_false]
theorem hv_sh : ∀ t : VTerm, Horizon.hv (sh t) = (Horizon.hv t).map (· + 1)
  | .S => rfl
  | .var _ => rfl
  | .app f _ => hv_sh f
/-- **For closed `t` no reduct of `t d R X`, on variables, has `X` at the head** (`TapeHead.tape_never_head_any`). -/
theorem no_visitor {t w : VTerm} (ht : vc t = true) (h : VSteps (vapps t [0, 1, 2]) w) : Horizon.hv w ≠ some 2 :=
  fun e => TapeHead.tape_never_head_any (P := sh t) (lf0 ht) (sh_steps h) (by rw [hv_sh, e]; rfl)
end Variables

end LazyHolder
