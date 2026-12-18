import Ski.ReadBranchReturn
open Term

/-!
# LetterCell: the pure-`S` two-letter cell (Goal K, part 1)

The letter cell of `notes/P3-K-interface-spec.md`: closed pure-`S` terms `d 0`, `d 1` and the fixed layout
`d a C0 C1 R J…`, such that the `S`-only head run (`StallLaw.trun`) brings `C_a` to the head with `R` (the rest of
the tape) as its FIRST argument, the unchosen `C_{1-a}` only in the junk, and the tail `J` untouched.

THE DESIGNS (by hand, from the last-step analysis below; no search).
* `d 0 = S`:    `S C0 C1 R J…  ↠  C0 R (C1 R) J…`            (1 step,  `jk 0 = [C1 R]`).
* `d 1 = S S`:  `S S C0 C1 R J… → S C1 (C0 C1) R J… → C1 R (C0 C1 R) J…`   (2 steps, `jk 1 = [C0 C1 R]`).
So for both letters the result is `ton C_a (R :: jk a ++ J)`: `R` in the same place (first argument), one junk
item, the unchosen continuation only inside it.  Every term before the end has head `S` (that is what `trun`
checks), so no `C_i`, `R` or tail item is ever at the head during the run.

WHY THESE.  A head step `S P Q W rest → P W (Q W) rest` makes the variable `x` the head with first argument `W`
exactly when `P = x` (or when `P` already is `x M …`).  So `C_a R …` comes most directly from `S C_a Q R`, i.e.
from `d a C0 C1 ↠ S C_a Q`.  For `a = 0` this is `d 0 = S` itself: THE CELL IS THE S RULE RESTATED (letter 1 is two applications of it); it reads no tape — the letter sits on the program side and `R` is supplied, never read — so it fixes a layout, not a result.  For `a = 1`, the only one-step predecessor
of a two-argument `S C1 Q` is `S S Q' C1` (with `Q = Q' C1`), and `d 1 C0 C1 = S S C0 C1` is one.
The spec's seeds put `R` LAST instead (`seed_first`, `seed_second`): `S S S` heads `C0` with first argument
`C1`, `S (S S) (S S)` heads `C1` with junk first; in both `R` stays the last argument.

PROOFS.  The generic runs on the variables `x 0, x 1, x 2` are kernel computations (`run0`, `run1`); `cell0`,
`cell1`, `cell` move them to ALL terms `C0 C1 R` by `MultiCounter.trun_subst` and to ALL tails `J` by
`OrbitCouple.trun_ton`.  `n a` (1 or 2) does not depend on `C0, C1, R, J`.

SCOPE / NOT CLAIMED.  This is the read of ONE letter in the layout `d a C0 C1 R J…` with `R` supplied as the
cell's third argument.  Not built: a tape term that stores `R` itself (a Scott cell `t_{a::w}` with
`t C0 C1 J… ↠ C_a t_w …`), the continuations `C_a` (program half), any `Spec tstep` instance.  The junk carries a
copy of `R` (both letters) and of `C1` (letter 1); whether downstream parts tolerate this is open.
-/

namespace LetterCell

open StallLaw (Tm trun tstep thdS ton thd targs)
open RoundCert (subst)

/-- The variable `x i`. -/
def v (i : Nat) : Tm := .x i

/-- The letter cells: `d false = S`, `d true = S S` (closed, pure `S`). -/
def d : Bool → Tm
  | false => .S
  | true => .app .S .S

/-- The step count of letter `a`. -/
def n : Bool → Nat
  | false => 1
  | true => 2

/-- The junk of letter `a`, in front of the tail. -/
def jk (C0 C1 R : Tm) : Bool → List Tm
  | false => [.app C1 R]
  | true => [.app (.app C0 C1) R]

/-- The chosen continuation. -/
def ch (C0 C1 : Tm) : Bool → Tm
  | false => C0
  | true => C1

/-- Generic run, letter 0 (kernel). -/
theorem run0 : trun 1 (ton (d false) [v 0, v 1, v 2]) = some (ton (v 0) (v 2 :: jk (v 0) (v 1) (v 2) false)) := by
  decide +kernel

/-- Generic run, letter 1 (kernel). -/
theorem run1 : trun 2 (ton (d true) [v 0, v 1, v 2]) = some (ton (v 1) (v 2 :: jk (v 0) (v 1) (v 2) true)) := by
  decide +kernel

/-- The substitution `x 0, x 1, x 2 ↦ C0, C1, R`. -/
def σ (C0 C1 R : Tm) : Nat → Tm := fun i => [C0, C1, R].getD i .S

/-- **Letter 0, for all `C0 C1 R J`**: one `S` step reaches `C0 R (C1 R) J…`. -/
theorem cell0 (C0 C1 R : Tm) (J : List Tm) :
    trun 1 (ton (d false) (C0 :: C1 :: R :: J)) = some (ton C0 (R :: jk C0 C1 R false ++ J)) :=
  OrbitImage.OrbitCouple.trun_ton J (MultiCounter.trun_subst (σ C0 C1 R) run0)

/-- **Letter 1, for all `C0 C1 R J`**: two `S` steps reach `C1 R (C0 C1 R) J…`. -/
theorem cell1 (C0 C1 R : Tm) (J : List Tm) :
    trun 2 (ton (d true) (C0 :: C1 :: R :: J)) = some (ton C1 (R :: jk C0 C1 R true ++ J)) :=
  OrbitImage.OrbitCouple.trun_ton J (MultiCounter.trun_subst (σ C0 C1 R) run1)

/-- **The letter cell**: for both letters, all continuations, all `R` and all tails, `n a` steps (fixed by `a`
alone) of the `S`-only head run reach `C_a R jk_a J…`; `J` is untouched and the unchosen `C_{1-a}` occurs only
in `jk_a`. -/
theorem cell (a : Bool) (C0 C1 R : Tm) (J : List Tm) :
    trun (n a) (ton (d a) (C0 :: C1 :: R :: J)) = some (ton (ch C0 C1 a) (R :: jk C0 C1 R a ++ J)) := by
  cases a
  · exact cell0 C0 C1 R J
  · exact cell1 C0 C1 R J

/-- The cell's step-clause shape (`∃ n u' t' jk, ∀ J`, as in `ReadBranchReturn.Spec.step_clause`): the count,
the head, the first argument and the junk are fixed before the tail.  SHAPE ONLY: it is `cell` repackaged, with the letter on the program side (u := d a C0 C1, t := R); it is not a `Spec` instance and uses `trun`, not `iter step`. -/
theorem cell_unread (a : Bool) (C0 C1 R : Tm) :
    ∃ m u' t' jk', ∀ J : List Tm, trun m (ton (d a) (C0 :: C1 :: R :: J)) = some (ton u' (t' :: jk' ++ J)) ∧
      u' = ch C0 C1 a ∧ t' = R :=
  ⟨n a, ch C0 C1 a, R, jk C0 C1 R a, fun J => ⟨cell a C0 C1 R J, rfl, rfl⟩⟩

/-- The cells are closed pure-`S` terms (no `K`, `I`, variables). -/
def pureS : Tm → Bool
  | .S => true
  | .app f a => pureS f && pureS a
  | _ => false

theorem d_pureS (a : Bool) : pureS (d a) = true := by cases a <;> rfl

/-- Remark: the spec's first-item seed `S S S` heads `C0` with first argument `C1`; `R` stays last. -/
theorem seed_first : trun 2 (ton (.app (.app .S .S) .S) [v 0, v 1, v 2]) =
    some (ton (v 0) [v 1, .app (.app .S (v 0)) (v 1), v 2]) := by decide +kernel

/-- Remark: the second-item seed `S (S S) (S S)` heads `C1` after 5 steps with junk first and `R` last. -/
theorem seed_second : ∃ u, trun 5 (ton (.app (.app .S (.app .S .S)) (.app .S .S)) [v 0, v 1, v 2]) = some u ∧
    thd u = v 1 ∧ (targs u).head? ≠ some (v 2) ∧ (targs u).getLast? = some (v 2) :=
  ⟨_, rfl, rfl, by decide +kernel, rfl⟩


/-! ### The cell stated against `ReadBranchReturn`'s step clause

`ReadBranchReturn.Spec.step_clause` runs `iter step n` on the state `ton u (t :: J)` (program `u`, tape `t`,
tail `J`) and asks for `ton u' (t' :: jk ++ J)` with `n u' t' jk` fixed before `J`.  `iter_of_trun` bridges the
S-only head run `trun` to `iter tstep`; `cell_clause` states the cell in exactly that form, with program
`u = d a ⋆ C0 ⋆ C1`, tape `t = R`, result program `u' = C_a`, result tape `t' = R`.  This is the clause's FORM
only: no `Spec` instance (no `Rep`, `Prog`, cyclic-tag data) is built, and the letter sits on the program side
(the tape `R` is not read); `TapeCell` proves that a tape storing its rest as `X R` cannot do the same. -/

/-- A successful S-only head run is an `iter tstep` run. -/
theorem iter_of_trun : ∀ (m : Nat) {t u : Tm}, trun m t = some u → ReadBranchReturn.iter tstep m t = some u
  | 0, t, u, h => by simpa [trun, ReadBranchReturn.iter] using h
  | m + 1, t, u, h => by
    unfold trun at h
    split at h
    · cases hs : tstep t with
      | none => rw [hs] at h; exact absurd h (by simp)
      | some t' =>
        rw [hs] at h
        show (tstep t).bind (ReadBranchReturn.iter tstep m) = some u
        rw [hs]; exact iter_of_trun m h
    · exact absurd h (by simp)

/-- **The cell in the step clause's form** (`∃ n u' t' jk, ∀ J, iter tstep n (ton u (t :: J)) = …`). -/
theorem cell_clause (a : Bool) (C0 C1 R : Tm) :
    ∃ m u' t' jk', ∀ J : List Tm,
      ReadBranchReturn.iter tstep m (ton (Tm.app (Tm.app (d a) C0) C1) (R :: J)) =
        some (ton u' (t' :: (jk' ++ J))) ∧ u' = ch C0 C1 a ∧ t' = R :=
  ⟨n a, ch C0 C1 a, R, jk C0 C1 R a, fun J =>
    ⟨iter_of_trun (n a) (by simpa [ton] using cell a C0 C1 R J), rfl, rfl⟩⟩
end LetterCell
