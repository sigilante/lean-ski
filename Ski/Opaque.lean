import Ski.FireSkip
import Ski.Lock1Tables
open Term HnfS S10

/-!
# The Opaque Lemma: contexts see an hnf-less term only through one bit

`notes/UNIV-R3-R4P.md` §3 (Opaque Lemma, Corollary C) with its Wizard section, item 1.

**Setting.**  Frames, steps and seats are those of S10 (`S10Frame.lean`).  For a marker `M` (any
term), `FireM M l` says that some frame on the run of `l` has seat `M`; `Fire M t := FireM M (args t)`.
For `M = F` this is `FireSkip.Fire` (`fire_F_iff`).

**The inert constant.**  A pure-S context is a `Ctx`: a tree of `S` leaves and holes.  The hole is
the inert constant `ω`; `C.fill t` puts `t` in every hole.  The *ω-run* of a frame of contexts
(`crun`) is the S10 run, except that it stops (`none`) on a seat whose head is a hole: that is the
step at which `ω` reaches the head.
* `E M l`: some seat of the ω-run is a hole-free context equal to `M`;
* `H l`: the ω-run reaches a frame whose seat has a hole at its head (the next head is `ω`).
For a whole context `C` (`EC`, `HC`): if the head of `C` is the hole, `C[ω]` starts with `ω` at
the head, so `HC C` holds and `EC C` fails; otherwise both are read off the ω-run of `C`'s frame.

**Opaque Lemma** (`opaque_lemma`).  Let `M` be a normal pure-S term, `t` a closed pure-S term with no
head normal form, and `C` any context (any number of holes).  Then
`Fire M (C.fill t) ↔ EC M C ∨ (HC C ∧ Fire M t)`.

*Proof.*  While the seat has head `S`, a step of the ω-run maps to the step of the filled run
(`cstep_fill`, `crun_fill`).  A seat with a hole is filled to a term containing `t`, which is not
`M`, since every subterm of `M` has an hnf (`sub_hasHnf`) and `t` has none.  When the seat has a hole
at its head, the next filled frame is `args t ++ R` (`args_fill_hd`); `t` never halts
(`eternal_of_no_hnf`), so by locality `args t ++ R` fires iff `args t` does (`fireM_append`).

**Corollary C** (`nerode`).  On hnf-less pure-S terms, two terms are context-equivalent for `Fire M`
iff they agree on `Fire M`: the context congruence has at most two classes there.
-/

namespace Opaque

/-! ## Contexts -/

/-- Pure-S contexts: `S` leaves and holes (the hole is the inert constant `ω`). -/
inductive Ctx
  | hole
  | S
  | app (f a : Ctx)
  deriving DecidableEq

/-- Fill every hole with `t`. -/
def Ctx.fill (t : Term) : Ctx → Term
  | .hole => t
  | .S => .S
  | .app f a => f.fill t ⬝ a.fill t

/-- The hole-free contexts, read as terms. -/
def Ctx.toTerm : Ctx → Option Term
  | .hole => none
  | .S => some .S
  | .app f a =>
    match f.toTerm, a.toTerm with
    | some f', some a' => some (f' ⬝ a')
    | _, _ => none

/-- The head is the hole. -/
def Ctx.hd : Ctx → Bool
  | .hole => true
  | .S => false
  | .app f _ => f.hd

/-- The argument list of a context. -/
def Ctx.spine : Ctx → List Ctx
  | .app f a => f.spine ++ [a]
  | _ => []

/-- One step of the ω-run: as `fstep`, but stop when the seat's head is the hole. -/
def cstep : List Ctx → Option (List Ctx)
  | x :: y :: z :: r => if x.hd then none else some (x.spine ++ z :: Ctx.app y z :: r)
  | _ => none

/-- Exactly `n` steps of the ω-run. -/
def crun : Nat → List Ctx → Option (List Ctx)
  | 0, l => some l
  | n + 1, l => (cstep l).bind (crun n)

/-- The x-seat of a context frame. -/
def cseat : List Ctx → Option Ctx
  | x :: _ :: _ :: _ => some x
  | _ => none

/-! ## Firing for a marker `M` -/

/-- Some frame on the run of `l` has seat `M`. -/
def FireM (M : Term) (l : List Term) : Prop := ∃ k l', frun k l = some l' ∧ seat l' = some M

/-- `Fire_M` on terms (frame level, as `FireSkip.Fire`). -/
def Fire (M : Term) (t : Term) : Prop := FireM M (args t)

/-- `E`: the ω-run seats the hole-free `M`. -/
def E (M : Term) (l : List Ctx) : Prop :=
  ∃ k l' x, crun k l = some l' ∧ cseat l' = some x ∧ x.toTerm = some M

/-- `H`: the ω-run reaches a frame whose seat has the hole at its head. -/
def H (l : List Ctx) : Prop :=
  ∃ k x y z r, crun k l = some (x :: y :: z :: r) ∧ x.hd = true

/-- `E_C`: the run of `C[ω]` seats `M` before `ω` reaches the head. -/
def EC (M : Term) (C : Ctx) : Prop := C.hd = false ∧ E M C.spine

/-- `H_C`: `ω` reaches the head of the run of `C[ω]`. -/
def HC (C : Ctx) : Prop := C.hd = true ∨ H C.spine

/-! ## Filling commutes with frames -/

theorem args_fill_S (t : Term) : ∀ {x : Ctx}, x.hd = false →
    args (x.fill t) = x.spine.map (Ctx.fill t)
  | .hole, h => by cases h
  | .S, _ => rfl
  | .app f a, h => by
    show HnfSound.spine (f.fill t) ++ [a.fill t] = _
    have : args (f.fill t) = f.spine.map (Ctx.fill t) := args_fill_S t h
    simp only [args] at this
    simp [Ctx.spine, this]

theorem args_fill_hd (t : Term) : ∀ {x : Ctx}, x.hd = true →
    args (x.fill t) = args t ++ x.spine.map (Ctx.fill t)
  | .hole, _ => by simp [Ctx.fill, Ctx.spine]
  | .S, h => by cases h
  | .app f a, h => by
    show HnfSound.spine (f.fill t) ++ [a.fill t] = _
    have : args (f.fill t) = args t ++ f.spine.map (Ctx.fill t) := args_fill_hd t h
    simp only [args] at this
    simp [Ctx.spine, this, args]

/-- **Lockstep, one step.** -/
theorem cstep_fill (t : Term) {l l' : List Ctx} (h : cstep l = some l') :
    fstep (l.map (Ctx.fill t)) = some (l'.map (Ctx.fill t)) := by
  match l, h with
  | x :: y :: z :: r, h =>
    simp only [cstep] at h
    cases hx : x.hd with
    | true => rw [hx] at h; cases h
    | false =>
      rw [hx] at h
      simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h
      simp [fstep, args_fill_S t hx, Ctx.fill]

/-- **Lockstep.**  The ω-run of `l` maps to the run of `l` filled with `t`. -/
theorem crun_fill (t : Term) : ∀ {n : Nat} {l l' : List Ctx}, crun n l = some l' →
    frun n (l.map (Ctx.fill t)) = some (l'.map (Ctx.fill t))
  | 0, l, l', h => by
    simp only [crun, Option.some.injEq] at h
    subst h; rfl
  | n + 1, l, l', h => by
    simp only [crun] at h
    cases hs : cstep l with
    | none => rw [hs] at h; cases h
    | some m =>
      rw [hs] at h
      simp only [frun, cstep_fill t hs, Option.bind_some]
      exact crun_fill t h

theorem toTerm_fill (t : Term) : ∀ {x : Ctx} {u : Term}, x.toTerm = some u → x.fill t = u
  | .hole, _, h => by cases h
  | .S, _, h => by cases h; rfl
  | .app f a, u, h => by
    simp only [Ctx.toTerm] at h
    cases hf : f.toTerm with
    | none => rw [hf] at h; cases h
    | some f' =>
      cases ha : a.toTerm with
      | none => rw [hf, ha] at h; cases h
      | some a' =>
        rw [hf, ha] at h
        cases h
        show f.fill t ⬝ a.fill t = _
        rw [toTerm_fill t hf, toTerm_fill t ha]

/-! ## Seats containing `t` are not `M` -/

/-- Subterms. -/
inductive Sub : Term → Term → Prop
  | refl (u : Term) : Sub u u
  | left {u f : Term} (a : Term) : Sub u f → Sub u (f ⬝ a)
  | right {u a : Term} (f : Term) : Sub u a → Sub u (f ⬝ a)

/-- A context with a hole, filled with `t`, contains `t`. -/
theorem sub_fill (t : Term) : ∀ {x : Ctx}, x.toTerm = none → Sub t (x.fill t)
  | .hole, _ => .refl t
  | .S, h => by cases h
  | .app f a, h => by
    simp only [Ctx.toTerm] at h
    cases hf : f.toTerm with
    | none => exact .left _ (sub_fill t hf)
    | some f' =>
      cases ha : a.toTerm with
      | none => exact .right _ (sub_fill t ha)
      | some a' => rw [hf, ha] at h; cases h

/-- Normal terms: no weak step anywhere. -/
def Normal (n : Term) : Prop := ∀ u, ¬ WStep n u

theorem Normal.sub {M u : Term} (hs : Sub u M) (h : Normal M) : Normal u := by
  induction hs with
  | refl => exact h
  | left a _ ih => exact ih (fun v hv => h _ (WStep.left a hv))
  | right f _ ih => exact ih (fun v hv => h _ (WStep.right f hv))

theorem PureS.sub {M u : Term} (hs : Sub u M) (h : PureS M) : PureS u := by
  induction hs with
  | refl => exact h
  | left _ _ ih => exact ih h.app_inv.1
  | right _ _ ih => exact ih h.app_inv.2

/-- A normal pure-S term is a head normal form. -/
theorem isHnf_of_normal : ∀ {u : Term}, PureS u → Normal u → IsHnf u
  | _, .S, _ => Or.inl rfl
  | _, @PureS.app f a hf _, hn => by
    have hf' : Normal f := fun v hv => hn _ (WStep.left a hv)
    rcases isHnf_of_normal hf hf' with rfl | ⟨x, rfl⟩ | ⟨x, y, rfl⟩
    · exact Or.inr (Or.inl ⟨a, rfl⟩)
    · exact Or.inr (Or.inr ⟨x, a, rfl⟩)
    · exact absurd (WStep.S x y a) (hn _)

/-- Every subterm of a normal pure-S term has an hnf. -/
theorem sub_hasHnf {M : Term} (hM : Normal M) (hp : PureS M) {u : Term} (hs : Sub u M) :
    HasHnf u :=
  ⟨u, .refl u, isHnf_of_normal (PureS.sub hs hp) (Normal.sub hs hM)⟩

/-- A seat containing an hnf-less `t` is not a normal `M`. -/
theorem fill_ne {M t : Term} (hM : Normal M) (hp : PureS M) (hn : ¬ HasHnf t) {x : Ctx}
    (hx : x.toTerm = none) : x.fill t ≠ M := by
  intro e
  exact hn (sub_hasHnf hM hp (e ▸ sub_fill t hx))

/-! ## An hnf-less term never halts -/

theorem pure_foldl : ∀ (l : List Term) {h : Term}, PureS h → (∀ u ∈ l, PureS u) →
    PureS (l.foldl Term.app h)
  | [], _, hh, _ => hh
  | u :: l, _, hh, hl =>
    pure_foldl l (PureS.app hh (hl u (by simp))) (fun v hv => hl v (by simp [hv]))

theorem len_of_no_hnf {t : Term} (ht : PureS t) (hn : ¬ HasHnf t) {k : Nat} {l : List Term}
    (h : frun k (args t) = some l) : 3 ≤ l.length := by
  cases Nat.lt_or_ge l.length 3 with
  | inr h3 => exact h3
  | inl h3 =>
    exfalso
    have hi : iter k t = some (l.foldl Term.app S) := by rw [iter_eq_frun ht, h]; rfl
    have hp : PureS (l.foldl Term.app S) :=
      pure_foldl l .S (frun_pure (HnfSound.spine_pure ht) h)
    have hs : (HnfSound.spine (l.foldl Term.app S)).length ≤ 2 := by
      have := args_foldl l
      simp only [args] at this
      rw [this]; exact Nat.le_of_lt_succ h3
    exact hn ⟨_, Steps.weak (iter_sound hi), HnfSound.isHnf_of_short hp hs⟩

/-- **An hnf-less pure-S term never halts.** -/
theorem eternal_of_no_hnf {t : Term} (ht : PureS t) (hn : ¬ HasHnf t) : Eternal (args t) := by
  intro k
  induction k with
  | zero => exact ⟨args t, rfl, len_of_no_hnf ht hn (k := 0) rfl⟩
  | succ k ih =>
    obtain ⟨l, hl, h3⟩ := ih
    match l, h3 with
    | x :: y :: z :: r, _ =>
      have e : frun (k + 1) (args t) = some (args x ++ z :: (y ⬝ z) :: r) := by
        rw [frun_add, hl]; rfl
      exact ⟨_, e, len_of_no_hnf ht hn e⟩

/-- **Locality.**  An eternal frame fires for `M` iff it fires with any tail. -/
theorem fireM_append {M : Term} {l : List Term} (he : Eternal l) (R : List Term) :
    FireM M (l ++ R) ↔ FireM M l := by
  constructor
  · rintro ⟨k, l'', h, hs⟩
    obtain ⟨l', h1, h3⟩ := he k
    rw [frun_append R h1] at h
    cases h
    rw [seat_append R h3] at hs
    exact ⟨k, l', h1, hs⟩
  · rintro ⟨k, l', h, hs⟩
    exact ⟨k, l' ++ R, frun_append R h, by rw [seat_append R (seat_len hs)]; exact hs⟩

/-! ## The Opaque Lemma, frame level -/

theorem E.cons {M : Term} {l l₁ : List Ctx} (hs : cstep l = some l₁) (h : E M l₁) : E M l := by
  obtain ⟨k, l', x, h1, h2, h3⟩ := h
  exact ⟨k + 1, l', x, by simp only [crun, hs, Option.bind_some]; exact h1, h2, h3⟩

theorem H.cons {l l₁ : List Ctx} (hs : cstep l = some l₁) (h : H l₁) : H l := by
  obtain ⟨k, x, y, z, r, h1, h2⟩ := h
  exact ⟨k + 1, x, y, z, r, by simp only [crun, hs, Option.bind_some]; exact h1, h2⟩

theorem fire_frame_fwd {M t : Term} (hM : Normal M) (hp : PureS M) (ht : PureS t)
    (hn : ¬ HasHnf t) : ∀ (k : Nat) (l : List Ctx) (l'' : List Term),
    frun k (l.map (Ctx.fill t)) = some l'' → seat l'' = some M →
    E M l ∨ (H l ∧ FireM M (args t))
  | 0, l, l'', h, hs => by
    simp only [frun, Option.some.injEq] at h
    subst h
    match l, hs with
    | x :: y :: z :: r, hs =>
      simp only [List.map, seat, Option.some.injEq] at hs
      cases hx : x.toTerm with
      | none => exact absurd hs (fill_ne hM hp hn hx)
      | some u =>
        rw [toTerm_fill t hx] at hs
        subst hs
        exact Or.inl ⟨0, _, x, rfl, rfl, hx⟩
  | k + 1, l, l'', h, hs => by
    match l, h with
    | x :: y :: z :: r, h =>
      cases hx : x.hd with
      | false =>
        have hc : cstep (x :: y :: z :: r) = some (x.spine ++ z :: Ctx.app y z :: r) := by
          simp [cstep, hx]
        simp only [frun, cstep_fill t hc, Option.bind_some] at h
        rcases fire_frame_fwd hM hp ht hn k _ l'' h hs with he | ⟨hh, hf⟩
        · exact Or.inl (E.cons hc he)
        · exact Or.inr ⟨H.cons hc hh, hf⟩
      | true =>
        refine Or.inr ⟨⟨0, x, y, z, r, rfl, hx⟩, ?_⟩
        simp only [List.map, frun, fstep, Option.bind_some] at h
        rw [args_fill_hd t hx, List.append_assoc] at h
        exact (fireM_append (eternal_of_no_hnf ht hn) _).1 ⟨k, l'', h, hs⟩

/-- **Opaque Lemma, frame level.** -/
theorem fire_frame {M t : Term} (hM : Normal M) (hp : PureS M) (ht : PureS t)
    (hn : ¬ HasHnf t) (l : List Ctx) :
    FireM M (l.map (Ctx.fill t)) ↔ E M l ∨ (H l ∧ FireM M (args t)) := by
  constructor
  · rintro ⟨k, l'', h, hs⟩
    exact fire_frame_fwd hM hp ht hn k l l'' h hs
  · rintro (⟨k, l', x, h1, h2, h3⟩ | ⟨⟨m, x, y, z, r, h1, hx⟩, hf⟩)
    · refine ⟨k, _, crun_fill t h1, ?_⟩
      match l', h2 with
      | x' :: _ :: _ :: _, h2 =>
        simp only [cseat, Option.some.injEq] at h2
        subst h2
        simp [seat, toTerm_fill t h3]
    · obtain ⟨j, l', hj, hs⟩ := (fireM_append (M := M) (eternal_of_no_hnf ht hn)
        ((x.spine ++ z :: Ctx.app y z :: r).map (Ctx.fill t))).2 hf
      refine ⟨m + 1 + j, l', ?_, hs⟩
      rw [frun_add, frun_add, crun_fill t h1]
      simp only [Option.bind_some, List.map, frun, fstep]
      rw [args_fill_hd t hx, List.append_assoc]
      simpa [Ctx.fill] using hj

/-! ## The Opaque Lemma and Corollary C -/

/-- **Opaque Lemma.**  `M` normal pure-S, `t` closed pure-S without hnf, `C` any pure-S context
    (any number of holes, all filled with `t`):
    `Fire_M(C[t]) ↔ E_C ∨ (H_C ∧ Fire_M(t))`. -/
theorem opaque_lemma {M t : Term} (hM : Normal M) (hp : PureS M) (ht : PureS t) (hn : ¬ HasHnf t)
    (C : Ctx) : Fire M (C.fill t) ↔ EC M C ∨ (HC C ∧ Fire M t) := by
  unfold Fire EC HC
  cases hC : C.hd with
  | false =>
    rw [args_fill_S t hC, fire_frame hM hp ht hn]
    simp
  | true =>
    rw [args_fill_hd t hC, fireM_append (eternal_of_no_hnf ht hn)]
    simp

/-- **Corollary C (Nerode).**  For a normal pure-S `M` and hnf-less pure-S `t₁, t₂`: `t₁` and
    `t₂` are interchangeable in every pure-S context for `Fire M` iff they agree on `Fire M`.
    So the context congruence of `Fire M` has at most two classes on hnf-less terms. -/
theorem nerode {M t₁ t₂ : Term} (hM : Normal M) (hp : PureS M) (h₁ : PureS t₁)
    (n₁ : ¬ HasHnf t₁) (h₂ : PureS t₂) (n₂ : ¬ HasHnf t₂) :
    (∀ C : Ctx, Fire M (C.fill t₁) ↔ Fire M (C.fill t₂)) ↔ (Fire M t₁ ↔ Fire M t₂) := by
  constructor
  · intro h; exact h .hole
  · intro h C
    rw [opaque_lemma hM hp h₁ n₁ C, opaque_lemma hM hp h₂ n₂ C, h]

/-! ## `M = F` is `FireSkip.Fire` -/

theorem least_aux (P : Nat → Prop) [DecidablePred P] : ∀ k,
    (∃ n, n ≤ k ∧ P n ∧ ∀ j, j < n → ¬ P j) ∨ (∀ j, j ≤ k → ¬ P j)
  | 0 =>
    if h : P 0 then Or.inl ⟨0, Nat.le_refl 0, h, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
    else Or.inr (fun j hj => by rw [Nat.le_zero.1 hj]; exact h)
  | k + 1 =>
    match least_aux P k with
    | .inl ⟨n, hn, hp, hq⟩ => Or.inl ⟨n, Nat.le_succ_of_le hn, hp, hq⟩
    | .inr hq =>
      if h : P (k + 1) then
        Or.inl ⟨k + 1, Nat.le_refl _, h, fun j hj => hq j (Nat.le_of_lt_succ hj)⟩
      else
        Or.inr (fun j hj => by
          cases Nat.lt_or_ge j (k + 1) with
          | inl hlt => exact hq j (Nat.le_of_lt_succ hlt)
          | inr hge => rw [Nat.le_antisymm hj hge]; exact h)

/-- For the marker `F`, `Fire F` is `FireSkip.Fire` (the first firing exists, choice-free). -/
theorem fire_F_iff (t : Term) : FireSkip.Fire t ↔ Fire F t := by
  constructor
  · rintro ⟨n, ⟨l', h, hs⟩, _⟩
    exact ⟨n, l', h, hs⟩
  · rintro ⟨k, l', h, hs⟩
    have hk : (frun k (args t)).bind seat = some F := by rw [h]; exact hs
    have e : ∀ j l'', frun j (args t) = some l'' → (seat l'' = some F ↔
        (frun j (args t)).bind seat = some F) := by
      intro j l'' hj; rw [hj]; rfl
    rcases least_aux (fun j => (frun j (args t)).bind seat = some F) k with
      ⟨n, _, hp, hq⟩ | hq
    · refine ⟨n, ?_, ?_⟩
      · cases hn : frun n (args t) with
        | none => rw [hn] at hp; cases hp
        | some l'' => exact ⟨l'', rfl, (e n l'' hn).2 hp⟩
      · intro j hj l'' hl hs'
        exact hq j hj ((e j l'' hl).1 hs')
    · exact absurd hk (hq k (Nat.le_refl k))

/-- **Non-vacuity.** The hypotheses of `opaque_lemma` can be met: `U_0 U_0`
    (`Lock1Tables.Ufam`) is a closed pure-S term with no head normal form. -/
theorem exists_pure_no_hnf : ∃ t : Term, PureS t ∧ ¬ HasHnf t :=
  ⟨Lock1Tables.Ufam 0 ⬝ Lock1Tables.Ufam 0,
    PureS.app (Lock1Tables.pure_Ufam 0) (Lock1Tables.pure_Ufam 0), Lock1Tables.F1 0 0⟩

end Opaque
