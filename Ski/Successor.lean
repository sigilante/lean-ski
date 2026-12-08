import Ski.TransferLoop
open Term HnfS

/-!
# A successor on the tape: numbers of one kind (UNIV-P4-FEEDBACK §78)

Notes: `notes/UNIV-P4-FEEDBACK.md` §78, `notes/checks/univ/fb89_succ.py`, `fb90_succ.py`.

**Setting.**  Plain head reduction; `Hd n t t'` (`ParityStack`): `n` head steps from `t` to `t'`, through terms with head `S`.
A tape is a nested term, a cell is called as `c P x y ⋯` with `P` the address after it.

**Numbers.**  `nb Z [E₁, …, Eₘ] = S (h₁ (S (h₂ (⋯ (S e)))))` with `hᵢ = S S (S (β Eᵢ))` and `e = β Z`: a number of size `m`
has `m` letters `S (hᵢ ·)`, where each handler `hᵢ` is an address of the form "cells `S S`, `S`, `β`, then `Eᵢ`", and the exit
`e` is an address of a cell `β`.  The addresses may differ from letter to letter.

**The block** `blk E = W (S S (S (β E)))` has the four cells `W`, `S S`, `S`, `β`, then `E`; `W` writes the letter (`hd_W`).
* `pass`: a handler `h` called on a number `M` of size `m` and any `a` runs through the number and back, and then `a` is at
  the head, with `E a X` as its second argument, `E` the address after the handler.
* `succ`: `blk E (nb Z l) ⋯` arrives in exactly `18 m + 35` head steps at `E (nb Z (E :: l)) ⋯`, `m` the size of `l`.
* `chain`: `n` blocks in a row take a number of size `m` to one of size `m + n`, in `n (9 n + 18 m + 26)` steps.
* `zero`: the cells `MARK = S (S (S S)) S` and `β`, then `E`, on any stack of at least one entry, arrive at `E` with the number
  `nb E []` of size `0` on top, in `15` steps.
* `count`: so the tape `MARK, β, blkⁿ, Q` arrives at `Q` with a number of size `n` on top, in `15 + n (9 n + 26)` steps; no
  number is given.  `count_K`: for `Q = K` this is the first arrival of `K`.
* `size_nb`: numbers of different size are different terms, if the size is read off with the function `size`.
If the head of `E` (of `Q`) is not `S`, the arrival is the first one; otherwise it need not be.

**A number as a jump.**  `jump`: a number run with a number as second argument goes to the address in its own newest letter, or
to `Z` if its size is `0`, with the second number on top; so it branches on zero.  `again`: in this way the zero of `count` leads
back to the first block.  These are laws about terms; no tape in this file sets up such a call.

**What this is not.**  The number of blocks is written on the tape: a fixed tape adds a fixed `n`.  The zero contains the rest
of the tape in its exit, so it depends on the tape.  In the runs of `count` the head does return to the cells after `W` of earlier
blocks, but no tape here tests a number, takes one off, holds two numbers, or jumps to a chosen state, and the further arguments
left behind are not controlled.  Nothing here says anything about universality.
-/

namespace Successor
open S10 ParityReader ParitySwitch ParityStack TransferLoop

/-- The cell that writes a letter. -/
def W : Term := S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ S))

/-- **Write**: the top stays, and the letter `S (P x)` is put under it. -/
theorem hd_W (P x : Term) : ∃ z z', Hd 6 (W ⬝ P ⬝ x) (P ⬝ x ⬝ (S ⬝ (P ⬝ x)) ⬝ z ⬝ z') := ⟨_, _, .of_runH rfl⟩

/-- The numbers with exit `β Z`; the list has the addresses after the handlers, the newest first. -/
def nb (Z : Term) : List Term → Term
  | [] => S ⬝ (β ⬝ Z)
  | E :: l => S ⬝ (hdl (rd E) ⬝ nb Z l)

/-- The size of a number: the letters `S (h ·)` before the exit `S (β Z)`. -/
def size : Term → Nat
  | .app .S (.app (.app (.app .S .S) _) N) => size N + 1
  | _ => 0

theorem size_nb (Z : Term) : ∀ l, size (nb Z l) = l.length
  | [] => rfl
  | E :: l => by show size (nb Z l) + 1 = _; rw [size_nb Z l]; rfl

/-- One layer, with the second argument of `a` shown. -/
theorem layer' (E M a : Term) : ∃ X z, Hd 6 (rd E ⬝ M ⬝ a) (a ⬝ X ⬝ (E ⬝ a ⬝ X) ⬝ z) := ⟨_, _, .of_runH rfl⟩

/-- **Through the number and back.** -/
theorem pass (Z : Term) : ∀ (l : List Term) (E a : Term) (r : List Term),
    ∃ X r', Hd (9 * l.length + 14) (List.foldl Term.app (hdl (rd E) ⬝ nb Z l ⬝ a) r)
      (List.foldl Term.app (a ⬝ X ⬝ (E ⬝ a ⬝ X)) r')
  | [], E, a, r => by
    obtain ⟨X, z, h3⟩ := layer' E (nb Z []) a
    have h1 : Hd 3 (hdl (rd E) ⬝ nb Z [] ⬝ a) (β ⬝ Z ⬝ (rd E ⬝ nb Z [] ⬝ a) ⬝ (a ⬝ (rd E ⬝ nb Z [] ⬝ a))) := .of_runH rfl
    have h2 : ∀ R, ∃ u v, Hd 5 (β ⬝ Z ⬝ R) (R ⬝ u ⬝ v) := fun _ => ⟨_, _, .of_runH rfl⟩
    obtain ⟨u, v, h2⟩ := h2 (rd E ⬝ nb Z [] ⬝ a)
    exact ⟨X, z :: u :: v :: _ :: r, ((h1.trans (h2.apps [_])).apps r).trans (h3.apps (u :: v :: _ :: r))⟩
  | F :: l, E, a, r => by
    have h1 : Hd 3 (hdl (rd E) ⬝ nb Z (F :: l) ⬝ a)
        (hdl (rd F) ⬝ nb Z l ⬝ (rd E ⬝ nb Z (F :: l) ⬝ a) ⬝ (a ⬝ (rd E ⬝ nb Z (F :: l) ⬝ a))) := .of_runH rfl
    obtain ⟨u, r₁, h2⟩ := pass Z l F (rd E ⬝ nb Z (F :: l) ⬝ a) (_ :: r)
    obtain ⟨X, z, h3⟩ := layer' E (nb Z (F :: l)) a
    exact ⟨X, z :: u :: _ :: r₁, (((h1.apps r).trans h2).trans (h3.apps (u :: _ :: r₁))).cast (by rw [List.length_cons]; omega)⟩

/-- The block: the cells `W`, `S S`, `S`, `β`, then `E`. -/
def blk (E : Term) : Term := W ⬝ hdl (rd E)

theorem blk_tape (E : Term) : blk E = tape [W, S ⬝ S, S, β] E := rfl

/-- **The successor.** -/
theorem succ (Z E : Term) (l r : List Term) :
    ∃ r', Hd (18 * l.length + 35) (List.foldl Term.app (blk E ⬝ nb Z l) r) (List.foldl Term.app (E ⬝ nb Z (E :: l)) r') := by
  obtain ⟨z, z', h1⟩ := hd_W (hdl (rd E)) (nb Z l)
  obtain ⟨X, r₁, h2⟩ := pass Z l E (nb Z (E :: l)) (z :: z' :: r)
  have h3 : ∀ Y, Hd 1 (nb Z (E :: l) ⬝ X ⬝ Y) (hdl (rd E) ⬝ nb Z l ⬝ Y ⬝ (X ⬝ Y)) := fun _ => .of_runH rfl
  obtain ⟨u, r₂, h4⟩ := pass Z l E (E ⬝ nb Z (E :: l) ⬝ X) ((X ⬝ (E ⬝ nb Z (E :: l) ⬝ X)) :: r₁)
  exact ⟨X :: u :: _ :: r₂, ((((h1.apps r).trans h2).trans ((h3 _).apps r₁)).trans h4).cast (by omega)⟩

/-- `n` blocks in a row, then `Q`. -/
def blks (Q : Term) : Nat → Term
  | 0 => Q
  | n + 1 => blk (blks Q n)

/-- The addresses that `n` blocks add to `l`. -/
def adds (Q : Term) : Nat → List Term → List Term
  | 0, l => l
  | n + 1, l => adds Q n (blks Q n :: l)

theorem adds_length (Q : Term) : ∀ n l, (adds Q n l).length = n + l.length
  | 0, l => (Nat.zero_add _).symm
  | n + 1, l => by rw [adds, adds_length Q n, List.length_cons]; omega

/-- **A chain of `n` blocks adds `n`.** -/
theorem chain (Z Q : Term) : ∀ (n : Nat) (l r : List Term),
    ∃ r', Hd (n * (9 * n + 18 * l.length + 26)) (List.foldl Term.app (blks Q n ⬝ nb Z l) r)
      (List.foldl Term.app (Q ⬝ nb Z (adds Q n l)) r')
  | 0, l, r => ⟨r, Hd.cast (.refl _) (Nat.zero_mul _).symm⟩
  | n + 1, l, r => by
    obtain ⟨r₁, h1⟩ := succ Z (blks Q n) l r
    obtain ⟨r₂, h2⟩ := chain Z Q n (blks Q n :: l) r₁
    refine ⟨r₂, (h1.trans h2).cast ?_⟩
    have e : ∀ Y k, n * (Y + k) = n * Y + k * n := fun Y k => by rw [Nat.mul_add, Nat.mul_comm n k]
    rw [List.length_cons, Nat.add_mul, show 9 * n + 18 * (l.length + 1) + 26 = (9 * n + 18 * l.length + 26) + 18 by omega,
      show 9 * (n + 1) + 18 * l.length + 26 = (9 * n + 18 * l.length + 26) + 9 by omega]
    generalize hY : 9 * n + 18 * l.length + 26 = Y
    rw [e Y 18, e Y 9]
    omega

/-- The cell that makes zero, with the cell `β` after it. -/
def MARK : Term := S ⬝ (S ⬝ (S ⬝ S)) ⬝ S

/-- **Zero is made by the tape.** -/
theorem zero (E x : Term) (r : List Term) :
    ∃ r', Hd 15 (List.foldl Term.app (MARK ⬝ (β ⬝ E) ⬝ x) r) (List.foldl Term.app (E ⬝ nb E []) r') := by
  have h : ∃ u v w z y y', Hd 15 (MARK ⬝ (β ⬝ E) ⬝ x) (E ⬝ nb E [] ⬝ u ⬝ v ⬝ w ⬝ z ⬝ y ⬝ y') := ⟨_, _, _, _, _, _, .of_runH rfl⟩
  obtain ⟨u, v, w, z, y, y', h⟩ := h
  exact ⟨u :: v :: w :: z :: y :: y' :: r, h.apps r⟩

/-- The tape `MARK`, `β`, then `n` blocks, then `Q`. -/
def cnt (Q : Term) (n : Nat) : Term := MARK ⬝ (β ⬝ blks Q n)

/-- The number it makes. -/
def made (Q : Term) (n : Nat) : Term := nb (blks Q n) (adds Q n [])

theorem size_made (Q : Term) (n : Nat) : size (made Q n) = n := by
  rw [made, size_nb, adds_length]; rfl

/-- **The tape makes the number `n`**, with no number given. -/
theorem count (Q x : Term) (n : Nat) (r : List Term) :
    ∃ r', Hd (15 + n * (9 * n + 26)) (List.foldl Term.app (cnt Q n ⬝ x) r) (List.foldl Term.app (Q ⬝ made Q n) r') := by
  obtain ⟨r₁, h1⟩ := zero (blks Q n) x r
  obtain ⟨r₂, h2⟩ := chain (blks Q n) Q n [] r₁
  exact ⟨r₂, (h1.trans h2).cast (by simp only [List.length_nil, Nat.mul_zero, Nat.add_zero])⟩

/-- With the marker `K` after the blocks: its first arrival, with the number on top. -/
theorem count_K (x : Term) (n : Nat) : FirstK (cnt K n ⬝ x) (15 + n * (9 * n + 26)) ∧
    ∃ r, _root_.iter (15 + n * (9 * n + 26)) (cnt K n ⬝ x) = some (List.foldl Term.app (K ⬝ made K n) r) := by
  obtain ⟨r, h⟩ := count K x n []
  exact ⟨UnitNum.firstK_of_hd h (hdK_foldl r rfl), r, h.iter.1⟩

/-! ## A number as a jump -/

/-- The address in the newest letter; the address after the exit if there is no letter. -/
def adr (Z : Term) : List Term → Term
  | [] => Z
  | E :: _ => E

/-- **A number run on two arguments** runs the second, with the address `adr Z l` beside it. -/
theorem through (Z : Term) : ∀ (l : List Term) (x y : Term) (r : List Term),
    ∃ X r', Hd (9 * l.length + 6) (List.foldl Term.app (nb Z l ⬝ x ⬝ y) r)
      (List.foldl Term.app (y ⬝ X ⬝ (adr Z l ⬝ y ⬝ X)) r')
  | [], x, y, r => by
    have h : ∃ X u, Hd 6 (nb Z [] ⬝ x ⬝ y) (y ⬝ X ⬝ (Z ⬝ y ⬝ X) ⬝ u) := ⟨_, _, .of_runH rfl⟩
    obtain ⟨X, u, h⟩ := h
    exact ⟨X, u :: r, h.apps r⟩
  | E :: l, x, y, r => by
    have h : Hd 1 (nb Z (E :: l) ⬝ x ⬝ y) (hdl (rd E) ⬝ nb Z l ⬝ y ⬝ (x ⬝ y)) := .of_runH rfl
    obtain ⟨X, r', h2⟩ := pass Z l E y ((x ⬝ y) :: r)
    exact ⟨X, r', ((h.apps r).trans h2).cast (by rw [List.length_cons]; omega)⟩

/-- **A number is a jump**: run with a number as second argument, it goes to `adr Z l` with that number on top. -/
theorem jump (Z Z' : Term) (l l' : List Term) (x : Term) (r : List Term) :
    ∃ r', Hd (9 * l.length + 9 * l'.length + 12) (List.foldl Term.app (nb Z l ⬝ x ⬝ nb Z' l') r)
      (List.foldl Term.app (adr Z l ⬝ nb Z' l') r') := by
  obtain ⟨X, r₁, h1⟩ := through Z l x (nb Z' l') r
  obtain ⟨Y, r₂, h2⟩ := through Z' l' X (adr Z l ⬝ nb Z' l' ⬝ X) r₁
  have h := (h1.trans h2).cast (m := 9 * l.length + 9 * l'.length + 12) (by omega)
  exact ⟨X :: Y :: _ :: r₂, h⟩

/-- The zero that `count` makes, run with a number as second argument, goes back to the first block, and the `n` blocks add
`n` to that number. -/
theorem again (Q Z' : Term) (n : Nat) (l' : List Term) (x : Term) (r : List Term) :
    ∃ r' N, Hd N (List.foldl Term.app (nb (blks Q n) [] ⬝ x ⬝ nb Z' l') r) (List.foldl Term.app (Q ⬝ nb Z' (adds Q n l')) r') := by
  obtain ⟨r₁, h1⟩ := jump (blks Q n) Z' [] l' x r
  obtain ⟨r₂, h2⟩ := chain Z' Q n l' r₁
  exact ⟨r₂, _, h1.trans h2⟩

/-! ## Purity -/

theorem pure_W : PureS W := .app .S (.app .S (.app (.app .S (.app .S (.app .S .S))) .S))

theorem pure_blks {Q : Term} (hQ : PureS Q) : ∀ n, PureS (blks Q n)
  | 0 => hQ
  | n + 1 => .app pure_W (.app (.app .S .S) (pure_rd (pure_blks hQ n)))

theorem pure_cnt {Q : Term} (hQ : PureS Q) (n : Nat) : PureS (cnt Q n) :=
  .app (.app (.app .S (.app .S (.app .S .S))) .S) (.app pure_β (pure_blks hQ n))

end Successor
