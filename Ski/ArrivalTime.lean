import Ski.ForLoop
import Ski.Koopman
import Ski.TowerFin
open Term HnfS

/-!
# ArrivalTime: arrival time is not bounded by a constant times the size

Arrival time is measured in the vocabulary of `Koopman`: `Pre R L k t` is stage `k` of the chain from the set `L`
under the step relation `R`, and it holds exactly when `t` reaches `L` in at most `k` steps of `R` (`Koopman.pre_iff`).
`Path R k t u` is a path of exactly `k` steps.  `sz` counts leaves.

WHAT IS PROVED.
* `head_tau`: for `hT n = Nm K n ⬝ P n ⬝ (S ⬝ S) ⬝ S` (`4 n + 11` leaves, `sz_hT`, containing one `K`), the head run
  first reaches a `K`-headed term after exactly `n · (4 n + 11)` steps: `Pre HStep HK k (hT n) ↔ n * sz (hT n) ≤ k`.
  Arrival time = `n` · size.  (From `ForLoop.rounds` with `m := n`, and `Koopman.arrival_exact`.)
* `nf_tau`: the pure terms `nT n m = Nm S n ⬝ Nm S m ⬝ S` (`2 n + 2 m + 3` leaves) have a normal form `nV n m`, and
  every reduction of `nT n m` to a normal form, with steps at any positions (`WStep`), has at least `n (m + 1)` steps.
  `nf_is`: by confluence (`church_rosser`) every normal form reached is `nV n m`.  `nf_tau_diag`: the diagonal
  `n = m`, `4 n + 3` leaves, at least `n (n + 1)` steps.
* `nT_path`, `nf_bounds`: a path of exactly `2 n (m + 1)` steps from `nT n m` to `nV n m`, so the arrival time of
  `nT n m` at the normal forms lies between `n (m + 1)` and `2 n (m + 1)`; `nf_stage`: `nT n m` is in stage
  `2 n (m + 1)` of the chain from the normal forms.  `nT_one_one`: at `n = m = 1`, a path of 4 steps, written out step
  by step, ending at the normal form `nV 1 1`.
* METHOD for `nf_tau`: `rdepth t` is the depth of the rightmost leaf of `t`.  A step of a pure term at any position
  raises it by at most one (`rd_step`); `rdepth (nT n m) = 1` and `rdepth (nV n m) = n (m + 1) + 1` (`rd_nV`).  The
  law needs purity: with `K` present it is false, e.g. `K (S (S (S S))) S → S (S (S S))` raises `rdepth` by 2.

WHAT THIS IS FOR.  Arrival time is not bounded by a constant times the size on these two families.  BY HAND (not in
Lean): a series recognised by a bottom-up weighted tree automaton over `(ℕ ∪ {∞}, min, +)` is at most a constant times
the size of the tree wherever it is finite; so neither arrival-time function (head arrival at the `K`-headed terms;
normalisation length at any positions) is recognisable in that sense on a domain containing these families.  That
corollary is not part of any Lean statement here.

NOT PROVED.  Any upper bound on normalisation length in general; the exact arrival time of `nT n m` beyond the bounds
`n (m + 1) ≤ · ≤ 2 n (m + 1)` (at `n = m = 1` the value 4 is checked by hand only: one redex at every step); anything
about pure-S head runs to a stuck head; anything about growth rates of divergent runs; nothing about universality.

AFTER REVIEW.  `head_tau` is exact: `Pre` is "within `k` steps" (`pre_iff`) and the first arrival is unique
(`arrival_exact`), so the arrival time of `hT n` at the `K`-headed terms on the head chain is `n · (4 n + 11)`, `n`
times the size (one `K` in the term).  `nf_tau`: the right-depth law holds at every position for pure terms (false with
`K`), `nV n m` is proved normal, and confluence makes it the only normal form; so every reduction to normal form has at
least `n (m + 1)` steps.  The counted upper path of length `2 n (m + 1)` is now a theorem (`nT_path`), and the
`n = m = 1` path of length 4 is `nT_one_one`.  The weighted-automaton bound behind "not min-plus recognisable" holds
for weights in `ℕ` and is an argument by hand, not formalised here.
-/

namespace ArrivalTime
open ForLoop (Nm P)
open Koopman
open HeadRec (sz)
open InfNF (Normal)
open TowerFin (iter)

/-! ## Head arrival -/

/-- The head family: `4 n + 11` leaves, one `K`. -/
def hT (n : Nat) : Term := Nm K n ⬝ P n ⬝ (S ⬝ S) ⬝ S

theorem sz_NmK : ∀ n, sz (Nm K n) = 2 * n + 1
  | 0 => rfl
  | n + 1 => by show 1 + 1 + sz (Nm K n) = _; rw [sz_NmK n]; omega

theorem sz_P : ∀ n, sz (P n) = 2 * n + 7
  | 0 => rfl
  | n + 1 => by show 1 + 1 + sz (P n) = _; rw [sz_P n]; omega

theorem sz_hT (n : Nat) : sz (hT n) = 4 * n + 11 := by
  show sz (Nm K n) + sz (P n) + (1 + 1) + 1 = _
  rw [sz_NmK, sz_P]; omega

/-- **Head arrival is `n` times the size**: `hT n` (`4 n + 11` leaves) is in stage `k` of the head chain from the
`K`-headed terms exactly when `n * (4 n + 11) ≤ k`. -/
theorem head_tau (n k : Nat) : Pre HStep HK k (hT n) ↔ n * sz (hT n) ≤ k := by
  obtain ⟨e', l, h⟩ := ForLoop.rounds n n S
  have h0 := h []
  have hk : ParityReader.hdK (SteeredLoop.on (K ⬝ P n ⬝ (S ⬝ S) ⬝ e') (l ++ [])) = true := by
    rw [ArrNotRegular.hdK_on]; rfl
  have := arrival_exact h0 hk k
  rw [sz_hT]
  rw [show n * (4 * n + 11) = n * (4 * (n + 1) + 5 + 2) by congr 1]
  exact this

/-! ## Pure `S`, any position, normal forms -/

/-- The depth of the rightmost leaf. -/
def rdepth : Term → Nat
  | _ ⬝ x => rdepth x + 1
  | _ => 0

theorem pure_step {t u : Term} (h : WStep t u) : PureS t → PureS u := by
  induction h with
  | S f g x =>
    intro p
    obtain ⟨p1, px⟩ := p.app_inv
    obtain ⟨p2, pg⟩ := p1.app_inv
    obtain ⟨_, pf⟩ := p2.app_inv
    exact .app (.app pf px) (.app pg px)
  | K x y => intro p; exact nomatch p.app_inv.1.app_inv.1
  | I x => intro p; exact nomatch p.app_inv.1
  | left x _ ih => intro p; exact .app (ih p.app_inv.1) p.app_inv.2
  | right f _ ih => intro p; exact .app p.app_inv.1 (ih p.app_inv.2)

/-- **The right-depth law, any position**: a step of a pure term raises the depth of the rightmost leaf by at most
one.  (False with `K`: `K (S (S (S S))) S → S (S (S S))` raises it by 2.) -/
theorem rd_step {t u : Term} (h : WStep t u) : PureS t → rdepth u ≤ rdepth t + 1 := by
  induction h with
  | S f g x => intro _; exact Nat.le_refl _
  | K x y => intro p; exact nomatch p.app_inv.1.app_inv.1
  | I x => intro p; exact nomatch p.app_inv.1
  | left x _ _ => intro _; exact Nat.le_succ _
  | right f _ ih => intro p; exact Nat.succ_le_succ (ih p.app_inv.2)

theorem rd_path {k : Nat} {t u : Term} (h : Path WStep k t u) : PureS t → rdepth u ≤ rdepth t + k := by
  induction h with
  | refl _ => intro _; exact Nat.le_refl _
  | step h1 _ ih =>
    intro p
    have a := rd_step h1 p
    have b := ih (pure_step h1 p)
    omega

/-- **The numeral law, any position**: `Nm z n X s ↠ (X s)^n (z X s)`. -/
theorem nm_law (z X s : Term) : ∀ n, WSteps (Nm z n ⬝ X ⬝ s) (iter (fun y => X ⬝ s ⬝ y) n (z ⬝ X ⬝ s))
  | 0 => .refl _
  | n + 1 => by
    have h1 : WSteps (Nm z (n + 1) ⬝ X ⬝ s) (X ⬝ s ⬝ (Nm z n ⬝ X ⬝ s)) :=
      .step (.left s (.S S (Nm z n) X)) (.single (.S X (Nm z n ⬝ X) s))
    exact h1.trans (WSteps.right (X ⬝ s) (nm_law z X s n))

/-- The inner normal form: `m` wrappers `S y` around `S S y`. -/
def Phi (m : Nat) (y : Term) : Term := iter (fun w => S ⬝ y ⬝ w) m (S ⬝ S ⬝ y)

/-- The inner loop: `Nm S m ⬝ S ⬝ y ↠ Phi m y`. -/
theorem inner (m : Nat) (y : Term) : WSteps (Nm S m ⬝ S ⬝ y) (Phi m y) := nm_law S S y m

theorem iter_steps {f g : Term → Term} (hfg : ∀ y, WSteps (f y) (g y))
    (hf : ∀ y y', WSteps y y' → WSteps (f y) (f y')) : ∀ n y, WSteps (iter f n y) (iter g n y)
  | 0, y => .refl y
  | n + 1, y => (hf _ _ (iter_steps hfg hf n y)).trans (hfg _)

/-- The pure start: `2 n + 2 m + 3` leaves. -/
def nT (n m : Nat) : Term := Nm S n ⬝ Nm S m ⬝ S
/-- Its normal form. -/
def nV (n m : Nat) : Term := iter (Phi m) n (S ⬝ Nm S m ⬝ S)

theorem nT_steps (n m : Nat) : WSteps (nT n m) (nV n m) :=
  (nm_law S (Nm S m) S n).trans
    (iter_steps (f := fun y => Nm S m ⬝ S ⬝ y) (g := Phi m) (inner m) (fun _ _ h => WSteps.right _ h) n _)

theorem normal_Nm : ∀ m, Normal (Nm S m)
  | 0 => normal_S
  | m + 1 => normal_S2 normal_S (normal_Nm m)

theorem normal_wrap {y : Term} (hy : Normal y) : ∀ (m : Nat) {w : Term}, Normal w →
    Normal (iter (fun w => S ⬝ y ⬝ w) m w)
  | 0, _, hw => hw
  | m + 1, _, hw => normal_S2 hy (normal_wrap hy m hw)

theorem normal_Phi (m : Nat) {y : Term} (hy : Normal y) : Normal (Phi m y) :=
  normal_wrap hy m (normal_S2 normal_S hy)

theorem normal_nV (m : Nat) : ∀ n, Normal (nV n m)
  | 0 => normal_S2 (normal_Nm m) normal_S
  | n + 1 => normal_Phi m (normal_nV m n)

theorem rd_wrap (y : Term) : ∀ (m : Nat) (w : Term), rdepth (iter (fun w => S ⬝ y ⬝ w) m w) = rdepth w + m
  | 0, _ => rfl
  | m + 1, w => by show rdepth (iter (fun w => S ⬝ y ⬝ w) m w) + 1 = _; rw [rd_wrap y m w]; rfl

theorem rd_Phi (m : Nat) (y : Term) : rdepth (Phi m y) = rdepth y + (m + 1) := by
  show rdepth (iter (fun w => S ⬝ y ⬝ w) m (S ⬝ S ⬝ y)) = _
  rw [rd_wrap]; show rdepth y + 1 + m = _; omega

theorem rd_nV (m : Nat) : ∀ n, rdepth (nV n m) = n * (m + 1) + 1
  | 0 => by show 1 = 0 * (m + 1) + 1; rw [Nat.zero_mul]
  | n + 1 => by
    show rdepth (Phi m (nV n m)) = _
    rw [rd_Phi, rd_nV m n, Nat.succ_mul]; omega

theorem pure_Nm : ∀ m, PureS (Nm S m)
  | 0 => .S
  | m + 1 => .app (.app .S .S) (pure_Nm m)

theorem pure_nT (n m : Nat) : PureS (nT n m) := .app (.app (pure_Nm n) (pure_Nm m)) .S

theorem sz_NmS : ∀ n, sz (Nm S n) = 2 * n + 1
  | 0 => rfl
  | n + 1 => by show 1 + 1 + sz (Nm S n) = _; rw [sz_NmS n]; omega

theorem sz_nT (n m : Nat) : sz (nT n m) = 2 * n + 2 * m + 3 := by
  show sz (Nm S n) + sz (Nm S m) + 1 = _
  rw [sz_NmS, sz_NmS]; omega

theorem normal_stuck {u w : Term} (hu : Normal u) (h : WSteps u w) : u = w := by
  cases h with
  | refl => rfl
  | step h1 _ => exact absurd h1 (hu _)

/-- Every normal form reached from `nT n m` is `nV n m` (confluence: `church_rosser`). -/
theorem nf_is {n m k : Nat} {u : Term} (h : Path WStep k (nT n m) u) (hu : Normal u) : u = nV n m := by
  obtain ⟨w, h1, h2⟩ := church_rosser (path_wsteps h) (nT_steps n m)
  rw [normal_stuck hu h1, normal_stuck (normal_nV m n) h2]

/-- **Normalisation length is not linear in size, pure S, any position, every strategy.**  `nT n m` is pure, has
`2 n + 2 m + 3` leaves and a normal form, and every reduction of it to a normal form has at least `n * (m + 1)`
steps: it is in stage `k` of the chain from the normal forms only if `n * (m + 1) ≤ k`. -/
theorem nf_tau (n m : Nat) : PureS (nT n m) ∧ sz (nT n m) = 2 * n + 2 * m + 3 ∧
    (∃ v, WSteps (nT n m) v ∧ Normal v) ∧ ∀ k, Pre WStep Normal k (nT n m) → n * (m + 1) ≤ k := by
  refine ⟨pure_nT n m, sz_nT n m, ⟨nV n m, nT_steps n m, normal_nV m n⟩, fun k hk => ?_⟩
  obtain ⟨j, u, hj, hp, hu⟩ := (pre_iff k (nT n m)).1 hk
  have e := nf_is hp hu
  have a := rd_path hp (pure_nT n m)
  rw [e, rd_nV] at a
  have b : rdepth (nT n m) = 1 := rfl
  omega

/-- The diagonal: `4 n + 3` leaves, at least `n (n + 1)` steps. -/
theorem nf_tau_diag (n k : Nat) (h : Pre WStep Normal k (nT n n)) : n * (n + 1) ≤ k := (nf_tau n n).2.2.2 k h

/-! ## The counted upper path -/

theorem path_trans {a b : Nat} {t u v : Term} (h1 : Path WStep a t u) (h2 : Path WStep b u v) :
    Path WStep (a + b) t v := by
  induction h1 with
  | refl _ => rw [Nat.zero_add]; exact h2
  | step h _ ih => rw [Nat.succ_add]; exact .step h (ih h2)

theorem path_cast {a b : Nat} {t u : Term} (e : a = b) (h : Path WStep a t u) : Path WStep b t u := e ▸ h

/-- **The numeral law, counted**: `Nm z n X s` reaches `(X s)^n (z X s)` in exactly `2 n` steps. -/
theorem nm_path (z X s : Term) : ∀ n, Path WStep (2 * n) (Nm z n ⬝ X ⬝ s) (iter (fun y => X ⬝ s ⬝ y) n (z ⬝ X ⬝ s))
  | 0 => .refl _
  | n + 1 =>
    path_cast (by omega)
      (Path.step (.left s (.S S (Nm z n) X)) (Path.step (.S X (Nm z n ⬝ X) s)
        (path_right (X ⬝ s) (nm_path z X s n))))

theorem iter_path {f g : Term → Term} {k : Nat} (hfg : ∀ y, Path WStep k (f y) (g y))
    (hf : ∀ j y y', Path WStep j y y' → Path WStep j (f y) (f y')) :
    ∀ n y, Path WStep (n * k) (iter f n y) (iter g n y)
  | 0, y => path_cast (Nat.zero_mul k).symm (.refl y)
  | n + 1, y => path_cast (Nat.succ_mul n k).symm (path_trans (hf _ _ _ (iter_path hfg hf n y)) (hfg _))

/-- **The counted upper path**: `nT n m` reaches its normal form `nV n m` in exactly `2 n (m + 1)` steps. -/
theorem nT_path (n m : Nat) : Path WStep (2 * n * (m + 1)) (nT n m) (nV n m) :=
  path_cast (by rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc, Nat.mul_left_comm n 2 m]; exact Nat.add_comm _ _)
    (path_trans (nm_path S (Nm S m) S n)
      (iter_path (f := fun y => Nm S m ⬝ S ⬝ y) (g := Phi m) (fun y => nm_path S S y m)
        (fun _ _ _ h => path_right _ h) n _))

/-- `nT n m` is in stage `2 n (m + 1)` of the chain from the normal forms. -/
theorem nf_stage (n m : Nat) : Pre WStep Normal (2 * n * (m + 1)) (nT n m) :=
  (pre_iff _ _).2 ⟨_, nV n m, Nat.le_refl _, nT_path n m, normal_nV m n⟩

/-- **Both bounds**: every path from `nT n m` to a normal form has at least `n (m + 1)` steps, and a path of exactly
`2 n (m + 1)` steps to the normal form `nV n m` exists. -/
theorem nf_bounds (n m : Nat) :
    (∀ k u, Path WStep k (nT n m) u → Normal u → n * (m + 1) ≤ k) ∧
    Path WStep (2 * n * (m + 1)) (nT n m) (nV n m) ∧ Normal (nV n m) :=
  ⟨fun k u hp hu => (nf_tau n m).2.2.2 k ((pre_iff k _).2 ⟨k, u, Nat.le_refl k, hp, hu⟩),
   nT_path n m, normal_nV m n⟩

/-- **`n = m = 1`, step by step**: `S S S (S S S) S` reaches the normal form
`S (S (S S S) S) (S S (S (S S S) S))` in 4 steps, at the positions written out. -/
theorem nT_one_one : Path WStep 4 (nT 1 1) (nV 1 1) ∧ Normal (nV 1 1) :=
  ⟨.step (.left S (.S S S (S ⬝ S ⬝ S)))
    (.step (.S (S ⬝ S ⬝ S) (S ⬝ (S ⬝ S ⬝ S)) S)
    (.step (.left _ (.S S S S))
    (.step (.S S (S ⬝ S) (S ⬝ (S ⬝ S ⬝ S) ⬝ S)) (.refl _)))),
   normal_nV 1 1⟩

end ArrivalTime

