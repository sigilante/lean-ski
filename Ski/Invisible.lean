import Ski.RaceRound
open Term HnfS

/-!
# No program sees how many first-takers a count has (UNIV-P4-FEEDBACK §113)

Notes: `notes/UNIV-P4-FEEDBACK.md` §98, §113; `notes/checks/univ/fb136_raceround.py`.

**Setting.**  Plain head reduction; only `S` is contracted, `K` and `I` are inert.  `J e = S (S S e)`; the count `nm e b k` is `k` letters `J e` on the
base `b` (`SelfCount`).  The code `e` and the base `b` are any terms.  Towers are `S`, `S S`, `S (S S)`, ….  `Hits t`: `K` comes to the head in the run of
`t`.  `Ends t`: the run ends in a head normal form with head `S`.  The proofs are on terms with labelled leaves and unknowns (`SlotToll`, `Forget`).

**The slot.**  `J e N v β` leads in `3` steps to `v (N v) (e v (N v)) β` (`letterJ`).
* `core_dead`: if `v` is not a tower, `β` is never touched, for `v` of any shape (from `SlotToll.never_run`).
* `visit_no_nf`: and the run does not end in a head normal form with head `S`.

**The arrival.**  The base is an unknown `x`, not in `e` and `v`; `v` is not a tower.
* `arrival`: if `x` comes to the head from one letter after `T` steps, it does so from `k` letters after `k T` steps, for every `k ≥ 1`, with `v` on top
  and literally the same second entry.
* `arrival_iff`: which unknown comes to the head is the same for all `k ≥ 1`.

**Invisibility.**  `Same e b t t'`: `t'` is `t` with some counts `nm e b i`, `i ≥ 1`, changed into others with `i ≥ 1`, at any places and independently; where
the function part of an application is changed, its argument must not be a tower.
* `invisible`: then `Hits t ↔ Hits t'`.  `invisible_ends`: and `Ends t ↔ Ends t'`.
* `visitor`: `nm e b i v r` for a visitor `v` that is not a tower: `Hits` does not depend on `i ≥ 1` nor on the further arguments `r`.  `v` may hold
  the count itself.
* `blind`, `blind_ends`: `P (nm e b i) a₁ ⋯ aₘ` for ANY term `P` and arguments `aⱼ` that are not towers (`m = 0` is allowed): the verdict is the same
  for all `i ≥ 1`.  No condition on `P` is needed, since `S x y z → x z (y z)` gives the count only arguments that hold the count.
* `blind_base`: the case `b = P`, the form of the loops in `SelfCount` and `RaceRound`; `blind_turn`: a count run on its successor, with any further arguments.

**What is covered.**  `P`, `e`, `b` and the `aⱼ` are the same for the counts that are compared; they may hold `K` and other numbers, but nothing else in the
term may depend on `i` (other than through counts of this kind).

**The conditions are needed.**  `tower_sees`: the visitor `S`, with `K` below it, tells `1` from `2`.  `zero_seen`: `0` can be told from `1`.

**Idea of the proof.**  Let `z₁` and `z₂` meet the same visitor.  Both make `v (N v) (e v (N v))`, with `N = b` and `N = z₁`.  As long as `N` is not at the
head the runs agree.  When it is, it is applied to `v` again, so the second term is where the first one began, above a tail that is dead.
The induction is on the length of the given run, and, if the other count is larger, on that count.

**What this is not.**  The verdicts are the same, the numbers of steps are not.  Nothing is said about visitors that are towers beyond the example, about
counts with other letters (race letters `l c` can be compared, `RaceRound`), or about universality.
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

/-! ## Terms that differ in counts only -/

/-- **The same up to counts.**  `t'` comes from `t` by changing counts `zn e b i`, `i ≥ 1`, into others, at any places; and where `f`
differs from `f'`, its argument is not a tower. -/
inductive R (e b : LT) : LT → LT → Prop
  | refl (t : LT) : R e b t t
  | num (i j : Nat) : R e b (zn e b (i + 1)) (zn e b (j + 1))
  | app {f f' a a' : LT} : R e b f f' → R e b a a' → (f = f' ∨ (¬ Sig a ∧ ¬ Sig a')) → R e b (f ∙ a) (f' ∙ a')

theorem R.symm {e b t t' : LT} (h : R e b t t') : R e b t' t := by
  induction h with
  | refl t => exact .refl t
  | num i j => exact .num j i
  | app _ _ c ih1 ih2 => exact .app ih1 ih2 (c.imp Eq.symm And.symm)

theorem Jt_not_sig (e N : LT) : ¬ Sig (Jt e N) := fun h => by cases h

/-- A tower holds no count. -/
theorem R.sig {e b t t' : LT} (h : R e b t t') : Sig t → t = t' := by
  induction h with
  | refl _ => exact fun _ => rfl
  | num i j => exact fun h => absurd h (Jt_not_sig _ _)
  | @app f f' a a' h1 _ c _ ih2 =>
    intro h
    have ha := h.arg
    rcases c with rfl | c
    · rw [ih2 ha]
    · exact absurd ha c.1

/-- Different terms that are the same up to counts are no towers. -/
theorem R.ns {e b t t' : LT} (h : R e b t t') : t = t' ∨ (¬ Sig t ∧ ¬ Sig t') := by
  by_cases h' : t = t'
  · exact .inl h'
  · exact .inr ⟨fun hs => h' (h.sig hs), fun hs => h' (h.symm.sig hs).symm⟩

/-- The contractum. -/
theorem R.step {e b x x' y y' z z' : LT} (hx : R e b x x') (hy : R e b y y') (hz : R e b z z')
    (c : (x = x' ∧ y = y') ∨ (¬ Sig z ∧ ¬ Sig z')) : R e b (x ∙ z ∙ (y ∙ z)) (x' ∙ z' ∙ (y' ∙ z')) := by
  refine .app (.app hx hz (c.imp And.left id)) (.app hy hz (c.imp And.right id)) ?_
  rcases c with ⟨rfl, rfl⟩ | c
  · rcases hz.ns with rfl | h
    · exact .inl rfl
    · exact .inr ⟨not_sig_app h.1, not_sig_app h.2⟩
  · exact .inr ⟨not_sig_app c.1, not_sig_app c.2⟩

theorem R.core {e b N N' v v' : LT} (hN : R e b N N') (h : R e b v v') (nv : ¬ Sig v) (nv' : ¬ Sig v') :
    R e b (core e N v) (core e N' v') := by
  have h1 : R e b (N ∙ v) (N' ∙ v') := .app hN h (.inr ⟨nv, nv'⟩)
  have n1 : ¬ Sig (N ∙ v) ∧ ¬ Sig (N' ∙ v') := ⟨not_sig_app nv, not_sig_app nv'⟩
  exact .app (.app h h1 (.inr n1)) (.app (.app (.refl e) h (.inl rfl)) h1 (.inr n1)) (.inr ⟨not_sig_app n1.1, not_sig_app n1.2⟩)

/-- The part at the head may be replaced. -/
theorem R.repl {e b : LT} : ∀ (E : List LT) (r t' : LT), 2 ≤ (args r).length → R e b (ons r E) t' →
    ∃ r' E', t' = ons r' E' ∧ R e b r r' ∧ ∀ w w', R e b w w' → (r = r' → w = w') → R e b (ons w E) (ons w' E')
  | [], r, t', _, h => ⟨t', [], rfl, h, fun _ _ h _ => h⟩
  | a :: E, r, t', hr, h => by
    obtain ⟨p, E', rfl, h1, h2⟩ := R.repl E (r ∙ a) t' (by simp [args]; omega) h
    have key : ∃ r' a', p = r' ∙ a' ∧ R e b r r' ∧ R e b a a' ∧ (r = r' ∨ (¬ Sig a ∧ ¬ Sig a')) := by
      generalize ep : r ∙ a = p' at h1
      cases h1 with
      | refl _ => exact ⟨r, a, ep.symm, .refl r, .refl a, .inl rfl⟩
      | num i j => injection ep with e1 _; subst e1; simp [o, args] at hr
      | app a1 a2 a3 => injection ep with e1 e2; subst e1; subst e2; exact ⟨_, _, rfl, a1, a2, a3⟩
    obtain ⟨r', a', rfl, k1, k2, k3⟩ := key
    refine ⟨r', a' :: E', rfl, k1, fun w w' hw hc => h2 (w ∙ a) (w' ∙ a') (.app hw k2 (k3.imp hc id)) fun h => ?_⟩
    injection h with e1 e2
    rw [hc e1, e2]

/-! ## The simulation -/

/-- The claim for runs of at most `n` steps. -/
def Cl (e b : LT) (n : Nat) : Prop := ∀ t t' u, R e b t t' → Rch n (st t []) u → ∃ m, Rch m (st t' []) u

/-- A count on a visitor that is not a tower, given the claim for shorter runs.  The entries `E`, `E'` below need not be related. -/
theorem visit {e b : LT} : ∀ (n : Nat), (∀ m, m < n → Cl e b m) → ∀ (j i : Nat) (v v' : LT) (E E' : List LT) (u : Nat),
    R e b v v' → ¬ Sig v → ¬ Sig v' → Rch n (st (zn e b (i + 1)) (v :: E)) u → ∃ m, Rch m (st (zn e b (j + 1)) (v' :: E')) u := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ihn =>
  intro IH j
  induction j with
  | zero =>
    intro i v v' E E' u hv nv nv' h
    obtain ⟨hn, h⟩ := h.drop (letterJ e (zn e b i) v E)
    have h := swap (core_dead e _ nv) E [] h
    simp only [List.length_cons, List.length_nil] at h hn
    have up : (∃ m, Rch m (st (core e b v') []) u) → ∃ m, Rch m (st (zn e b (0 + 1)) (v' :: E')) u := fun ⟨_, h⟩ =>
      ⟨_, Rch.after (letterJ e b v' E') (swap (core_dead e _ nv') [] E' h)⟩
    cases i with
    | zero => exact up (IH (n - 3) (by omega) _ _ u (.core (.refl b) hv nv nv') h)
    | succ i =>
      obtain ⟨B₁, f1⟩ := fresh e
      obtain ⟨B₂, f2⟩ := fresh v
      obtain ⟨B₃, f3⟩ := fresh v'
      let x := B₁ + B₂ + B₃ + u + 1
      have he := f1 x (by omega)
      have hv1 := f2 x (by omega)
      have hv2 := f3 x (by omega)
      obtain ⟨hs, s, h1, h2, h3⟩ := h
      rcases lift_or (x := x) h1 (st (core e (X x) v) []) (by rw [pt_st, put_core he hv1]; rfl) h2 with
        ⟨s', h4, h5⟩ | ⟨hs₁, hs₂, s₁, rfl, h4, h5, h6⟩
      · obtain ⟨m, gs, s'', h6, h7, h8⟩ := IH (n - 3) (by omega) _ _ u (.core (.refl (X x)) hv nv nv') ⟨hs, s', h4, h5, h3⟩
        refine up ⟨m, gs, _, (by have := pt_run x b h6; rwa [pt_st, put_core he hv2] at this), ?_, h8⟩
        rw [pt_ne (decide_eq_false (by rw [h7]; exact fun h => by have := Option.some.inj h; omega))]; exact h7
      · obtain ⟨V, rfl⟩ := arrives he hv1 h4 h5
        rw [pt, put_un, List.map_cons, put_free hv1] at h6
        rw [List.length_append] at h3
        exact ihn (n - 3) (by omega) (fun m hm => IH m (by omega)) 0 i v v' _ E' u hv nv nv' ⟨hs₂, s, h6, h2, by omega⟩
  | succ j ihj =>
    intro i v v' E E' u hv nv nv' h0
    obtain ⟨hn, h⟩ := h0.drop (letterJ e (zn e b i) v E)
    have h := swap (core_dead e _ nv) E [] h
    simp only [List.length_cons, List.length_nil] at h hn
    have up : (∃ m, Rch m (st (core e (zn e b (j + 1)) v') []) u) → ∃ m, Rch m (st (zn e b (j + 1 + 1)) (v' :: E')) u := fun ⟨_, h⟩ =>
      ⟨_, Rch.after (letterJ e _ v' E') (swap (core_dead e _ nv') [] E' h)⟩
    cases i with
    | succ i => exact up (IH (n - 3) (by omega) _ _ u (.core (.num i j) hv nv nv') h)
    | zero =>
      obtain ⟨B₁, f1⟩ := fresh e
      obtain ⟨B₂, f2⟩ := fresh v
      obtain ⟨B₃, f3⟩ := fresh v'
      let x := B₁ + B₂ + B₃ + u + 1
      have he := f1 x (by omega)
      have hv1 := f2 x (by omega)
      have hv2 := f3 x (by omega)
      obtain ⟨hs, s, h1, h2, h3⟩ := h
      rcases lift_or (x := x) h1 (st (core e (X x) v) []) (by rw [pt_st, put_core he hv1]; rfl) h2 with
        ⟨s', h4, h5⟩ | ⟨hs₁, hs₂, s₁, rfl, h4, h5, h6⟩
      · obtain ⟨m, gs, s'', h6, h7, h8⟩ := IH (n - 3) (by omega) _ _ u (.core (.refl (X x)) hv nv nv') ⟨hs, s', h4, h5, h3⟩
        refine up ⟨m, gs, _, (by have := pt_run x (zn e b (j + 1)) h6; rwa [pt_st, put_core he hv2] at this), ?_, h8⟩
        rw [pt_ne (decide_eq_false (by rw [h7]; exact fun h => by have := Option.some.inj h; omega))]; exact h7
      · rw [List.length_append] at h3
        obtain ⟨m, hm⟩ := IH (n - 3) (by omega) _ _ x (.core (.refl (X x)) hv nv nv') ⟨hs₁, s₁, h4, h5, by omega⟩
        obtain ⟨gs, V, _, h7⟩ := layer he hv2 (zn e b (j + 1)) hm
        obtain ⟨m', h8⟩ := ihj 0 v v' E V u hv nv nv' h0
        exact up ⟨_, Rch.after h7 h8⟩

/-- **One step of two terms that are the same up to counts**: both step, and stay the same up to counts; or both have a count at the head,
with at least one letter, on a visitor that is not a tower. -/
theorem redexes {e b t t' : LT} (hR : R e b t t') {l : Nat} {x y z : LT} {E : List LT} (e2 : st t [] = ((none, l), x :: y :: z :: E)) :
    (∃ t₁, R e b (ons (x ∙ z ∙ (y ∙ z)) E) t₁ ∧ Run [(none, l)] (st t' []) (st t₁ [])) ∨
    ∃ i j z' E', R e b z z' ∧ ¬ Sig z ∧ ¬ Sig z' ∧ st t [] = st (zn e b (i + 1)) (z :: E) ∧ st t' [] = st (zn e b (j + 1)) (z' :: E') := by
  have et : t = ons (.leaf (none, l) ∙ x ∙ y ∙ z) E := by
    have h := ons_args t []
    rw [show hd t = (none, l) from congrArg Prod.fst e2, show args t ++ [] = x :: y :: z :: E from congrArg Prod.snd e2] at h
    exact h.symm
  subst et
  obtain ⟨r', E', rfl, k1, k2⟩ := hR.repl E _ _ (by simp [args])
  have go : ∀ x' y' z', r' = .leaf (none, l) ∙ x' ∙ y' ∙ z' → R e b x x' → R e b y y' → R e b z z' →
      ((x = x' ∧ y = y') ∨ (¬ Sig z ∧ ¬ Sig z')) →
      ∃ t₁, R e b (ons (x ∙ z ∙ (y ∙ z)) E) t₁ ∧ Run [(none, l)] (st (ons r' E') []) (st t₁ []) := by
    rintro x' y' z' rfl hx hy hz c
    refine ⟨_, k2 _ _ (R.step hx hy hz c) fun h => ?_, ?_⟩
    · injection h with h5 h6; injection h5 with h7 h8; injection h7 with _ h9; rw [h6, h8, h9]
    · rw [st_ons, st_ons, st_app, st_app, st_app, st_app, st_app]; exact one l x' y' z' E'
  generalize er : LT.leaf (none, l) ∙ x ∙ y ∙ z = r at k1
  cases k1 with
  | refl _ => exact .inl (go x y z er.symm (.refl _) (.refl _) (.refl _) (.inl ⟨rfl, rfl⟩))
  | num i j => injection er with h _; cases h
  | @app f f' a z' m1 hz c =>
    injection er with e3 e4; subst e4
    generalize ef : f = p at m1
    cases m1 with
    | refl _ => subst ef; subst e3; exact .inl (go x y z' rfl (.refl _) (.refl _) hz (.inl ⟨rfl, rfl⟩))
    | num i j =>
      rw [ef] at e3
      have e5 : LT.leaf (none, l) ∙ x ∙ y = zn e b (i + 1) := e3
      rcases c with c | c
      · exact .inl (go x y z' (by rw [← c, ef, ← e5]) (.refl _) (.refl _) hz (.inl ⟨rfl, rfl⟩))
      · exact .inr ⟨i, j, z', E', hz, c.1, c.2, by rw [st_ons, st_app], by rw [st_ons, st_app]⟩
    | @app g g' b1 y' m2 hy d =>
      rw [ef] at e3 c
      injection e3 with e5 e6; subst e6
      generalize eg : g = p' at m2
      cases m2 with
      | refl _ =>
        subst eg; subst e5
        refine .inl (go x y' z' rfl (.refl _) hy hz (c.imp (fun h => ?_) id))
        injection h with _ h; exact ⟨rfl, h⟩
      | num i j => rw [eg] at e5; injection e5 with h _; cases h
      | @app g1 g2 x1 x' m3 hx _ =>
        rw [eg] at e5 c
        injection e5 with e7 e8; subst e8; subst e7
        generalize eq : LT.leaf (none, l) = p'' at m3
        cases m3 with
        | refl _ =>
          subst eq
          refine .inl (go x' y' z' rfl hx hy hz (c.imp (fun h => ?_) id))
          injection h with h h'; injection h with _ h; exact ⟨h, h'⟩
        | num i j => cases eq
        | app _ _ _ => cases eq

/-- **The simulation**: the same unknowns come to the head. -/
theorem claim (e b : LT) : ∀ n, Cl e b n := by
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
    have : ∀ {t t' : LT}, R e b t t' → (hd t).1 = some u → hd t' = hd t := by
      intro t t' h
      induction h with
      | refl _ => exact fun _ => rfl
      | num i j => exact fun h => nomatch h
      | app _ _ _ ih _ => exact ih
    exact ⟨0, [], _, .nil _, (congrArg Prod.fst (this hR h2)).trans h2, Nat.le_refl _⟩
  | @cons _ s₁ _ hs g1 g2 =>
    obtain ⟨l, x, y, z, E, e1, rfl⟩ := stp_S g1
    rcases redexes hR (ea.trans e1) with ⟨t₁, h4, h5⟩ | ⟨i, j, z', E', hz, nz, nz', e6, e7⟩
    · rw [List.length_cons] at h3
      obtain ⟨m, h6⟩ := IH (n - 1) (by omega) _ _ u h4 ⟨hs, s, by rw [st_ons, st_app, st_app]; exact g2, h2, by omega⟩
      exact ⟨_, Rch.after h5 h6⟩
    · rw [e7]; exact visit n IH j i z z' E E' u hz nz nz' (e6 ▸ ⟨_, s, h0, h2, h3⟩)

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

theorem claim_nf {e b : LT} {hs : List Lf} {a s : St} (h : Run hs a s) (hn : Nf s) : ∀ t t', a = st t [] → R e b t t' →
    ∃ gs s', Run gs (st t' []) s' ∧ Nf s' := by
  induction h with
  | nil s =>
    rintro t t' rfl hR
    have : ∀ {t t' : LT}, R e b t t' → hd t' = hd t ∧ (args t').length = (args t).length := by
      intro t t' h
      induction h with
      | refl _ => exact ⟨rfl, rfl⟩
      | num i j => exact ⟨rfl, rfl⟩
      | app _ _ _ ih _ => exact ⟨ih.1, by rw [args, args, List.length_append, List.length_append, ih.2]; rfl⟩
    obtain ⟨h1, h2⟩ := this hR
    refine ⟨[], _, .nil _, (congrArg Prod.fst h1).trans hn.1, ?_⟩
    have := hn.2
    simp only [st, List.append_nil] at this ⊢; omega
  | cons g1 g2 ih =>
    rintro t t' ea hR
    have h0 := Run.cons g1 g2
    obtain ⟨l, x, y, z, E, e1, rfl⟩ := stp_S g1
    rcases redexes hR (ea.symm.trans e1) with ⟨t₁, h4, h5⟩ | ⟨i, j, z', E', _, nz, _, e6, _⟩
    · obtain ⟨gs, s', h6, h7⟩ := ih hn _ t₁ (by rw [st_ons, st_app, st_app]) h4
      exact ⟨_, s', h5.trans h6, h7⟩
    · rw [ea, e6] at h0; exact absurd hn (visit_no_nf e (zn e b i) nz E h0)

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

/-- If `x`, or any other unknown `u`, comes to the head from some number of letters, it does so from every other one. -/
theorem arrival_iff (e b : LT) {v v' : LT} (hv : R e b v v') (nv : ¬ Sig v) (nv' : ¬ Sig v') (β β' : List LT) (u i j : Nat) :
    (∃ m, Rch m (st (zn e b (i + 1)) (v :: β)) u) ↔ ∃ m, Rch m (st (zn e b (j + 1)) (v' :: β')) u :=
  ⟨fun ⟨m, h⟩ => visit m (fun m _ => claim e b m) j i v v' β β' u hv nv nv' h,
    fun ⟨m, h⟩ => visit m (fun m _ => claim e b m) i j v' v β' β u hv.symm nv' nv h⟩

/-! ## Terms -/

/-- The towers `S`, `S S`, `S (S S)`, …. -/
inductive Tower : Term → Prop
  | S : Tower S
  | app {t : Term} : Tower t → Tower (S ⬝ t)

/-- **The same up to counts**, for terms: some counts `nm e b i` with `i ≥ 1` are exchanged for others, at any places, also inside each other's
visitors; where the function part is changed, the argument is not a tower. -/
inductive Same (e b : Term) : Term → Term → Prop
  | refl (t : Term) : Same e b t t
  | num (i j : Nat) : Same e b (nm e b (i + 1)) (nm e b (j + 1))
  | app {f f' a a' : Term} : Same e b f f' → Same e b a a' → (f = f' ∨ (¬ Tower a ∧ ¬ Tower a')) → Same e b (f ⬝ a) (f' ⬝ a')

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

theorem lb_nm (e b : Term) : ∀ k, lb (nm e b k) = zn (lb e) (lb b) k
  | 0 => rfl
  | k + 1 => by rw [nm, zn, ← lb_nm e b k]; rfl

theorem tower_er {t : LT} (h : Sig t) : Tower (er t) := by
  induction h with
  | S _ => exact .S
  | app _ _ ih => exact .app ih

theorem not_sig_lb {t : Term} (h : ¬ Tower t) : ¬ Sig (lb t) := fun h' => h (er_lb t ▸ tower_er h')

theorem Same.toR {e b t t' : Term} (h : Same e b t t') : R (lb e) (lb b) (lb t) (lb t') := by
  induction h with
  | refl t => exact .refl _
  | num i j => rw [lb_nm, lb_nm]; exact .num i j
  | app _ _ c ih1 ih2 => exact .app ih1 ih2 (c.imp (congrArg lb) fun c => ⟨not_sig_lb c.1, not_sig_lb c.2⟩)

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

/-- **Invisibility.**  If two terms differ only in their counts `nm e b i`, `i ≥ 1`, then `K` comes to the head of both or of none.  `e` and `b`
are any terms, `K` may occur anywhere. -/
theorem invisible {e b t t' : Term} (h : Same e b t t') : Hits t ↔ Hits t' := by
  have et : ∀ t, tm (st (lb t) []) = t := fun t => by rw [tm_st, er_lb]; rfl
  have h1 := hits_tm (st (lb t) [])
  have h2 := hits_tm (st (lb t') [])
  rw [et] at h1 h2
  have sy : R (lb e) (lb b) (lb t') (lb t) := h.toR.symm
  exact h1.trans (Iff.trans ⟨fun ⟨m, h'⟩ => claim _ _ m _ _ 0 h.toR h', fun ⟨m, h'⟩ => claim _ _ m _ _ 0 sy h'⟩ h2.symm)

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

/-- **Invisibility for the end of the run**: if two terms are the same up to counts, both have a head normal form with head `S`, or neither. -/
theorem invisible_ends {e b t t' : Term} (h : Same e b t t') : Ends t ↔ Ends t' := by
  have et : ∀ t, tm (st (lb t) []) = t := fun t => by rw [tm_st, er_lb]; rfl
  have key : ∀ {t t'}, R (lb e) (lb b) (lb t) (lb t') → Ends t → Ends t' := by
    rintro t t' hR ⟨n, v, h1, h2⟩
    obtain ⟨hs, s, _, h3, rfl⟩ := lift h1 _ (et t)
    obtain ⟨gs, s', h4, h5⟩ := claim_nf h3 ((nf_tm s).mpr h2) _ _ rfl hR
    exact ⟨_, _, et t' ▸ h4.toHd, (nf_tm s').mp h5⟩
  exact ⟨key h.toR, key h.toR.symm⟩

/-- **A count on a visitor that is no tower**: the verdict does not depend on the count, nor on the further arguments.  The visitor may hold the
count itself. -/
theorem visitor {e b v v' : Term} (h : Same e b v v') (hv : ¬ Tower v) (hv' : ¬ Tower v') (i j : Nat) (r r' : List Term) :
    Hits (on (nm e b (i + 1) ⬝ v) r) ↔ Hits (on (nm e b (j + 1) ⬝ v') r') := by
  have et : ∀ k v r, tm (st (zn (lb e) (lb b) k) (lb v :: r.map lb)) = on (nm e b k ⬝ v) r := fun k v r => by
    rw [tm_st, List.map_cons, map_lb, ← lb_nm, er_lb, er_lb]; rfl
  rw [← et, ← et, hits_tm, hits_tm]
  exact arrival_iff _ _ h.toR (not_sig_lb hv) (not_sig_lb hv') _ _ 0 i j

theorem same_on {e b : Term} : ∀ (as : List Term) {t t' : Term}, Same e b t t' → (∀ a ∈ as, ¬ Tower a) → Same e b (on t as) (on t' as)
  | [], _, _, h, _ => h
  | a :: as, _, _, h, ha => same_on as (.app h (.refl a) (.inr ⟨ha a (List.mem_cons_self ..), ha a (List.mem_cons_self ..)⟩))
      fun x hx => ha x (List.mem_cons_of_mem _ hx)

/-- **Every program is blind to the count**: `P` is any term, and the arguments after the count, if any, are not towers. -/
theorem blind (P e b : Term) (i j : Nat) (as : List Term) (ha : ∀ a ∈ as, ¬ Tower a) :
    Hits (on (P ⬝ nm e b (i + 1)) as) ↔ Hits (on (P ⬝ nm e b (j + 1)) as) :=
  invisible (same_on as (.app (.refl P) (.num i j) (.inl rfl)) ha)

theorem blind_ends (P e b : Term) (i j : Nat) (as : List Term) (ha : ∀ a ∈ as, ¬ Tower a) :
    Ends (on (P ⬝ nm e b (i + 1)) as) ↔ Ends (on (P ⬝ nm e b (j + 1)) as) :=
  invisible_ends (same_on as (.app (.refl P) (.num i j) (.inl rfl)) ha)

/-- The case of a base that is given its own count, as in the loops of `SelfCount` and `RaceRound`. -/
theorem blind_base (p e : Term) (i j : Nat) : Hits (p ⬝ nm e p (i + 1)) ↔ Hits (p ⬝ nm e p (j + 1)) := blind p e p i j [] (fun _ h => nomatch h)

theorem nm_not_tower (e b : Term) (i : Nat) : ¬ Tower (nm e b (i + 1)) := fun h => by cases h

/-- A count run on its successor, with any further arguments, as after every turn of these loops. -/
theorem blind_turn (e b : Term) (i j : Nat) (r r' : List Term) :
    Hits (on (nm e b (i + 1) ⬝ (J e ⬝ nm e b (i + 1))) r) ↔ Hits (on (nm e b (j + 1) ⬝ (J e ⬝ nm e b (j + 1))) r') :=
  visitor (.num (i + 1) (j + 1)) (nm_not_tower e b (i + 1)) (nm_not_tower e b (j + 1)) i j r r'

/-! ## The conditions are needed -/

theorem no_hit {n : Nat} {t v : Term} (h : Hd n t v) (h1 : step? v = none) (h2 : hdK v = false) : ¬ Hits t := fun h' => by
  obtain ⟨N, w, h3, h4⟩ := (hits_hd h).mp h'
  cases h3 with
  | refl _ => rw [h2] at h4; cases h4
  | step h5 _ _ => rw [h1] at h5; cases h5

/-- **A tower can tell `1` from `2`**: the visitor `S`, code and base `S`, and `K` as a further argument. -/
theorem tower_sees : ¬ Hits (nm S S 1 ⬝ S ⬝ K) ∧ Hits (nm S S 2 ⬝ S ⬝ K) :=
  ⟨no_hit (.of_runH (n := 5) rfl) rfl rfl, ⟨_, _, .of_runH (n := 12) rfl, rfl⟩⟩

/-- `0` can be told from `1`. -/
theorem zero_seen : ¬ Hits (nm S S 0 ⬝ K) ∧ Hits (nm S S 1 ⬝ K) :=
  ⟨no_hit (.refl _) rfl rfl, ⟨_, _, .of_runH (n := 3) rfl, rfl⟩⟩

end Invisible
