import Ski.TwoCalls
open Term HnfS

/-!
# Goal P, part 3c: the order law on the open head run, and the shift channel of the two calls

Notes: `notes/P3-ORBIT-ALGEBRA.md` (Goal P; `TwoCalls`).

**The order law** has the shape of S19's colour-ORD (`ColourOrd.cord_steps`, `block_ord`: labels by block, every node
`f a` has `mu f ≤ mu a`), proved here INDEPENDENTLY (same invariant shape; no formal link to ColourOrd, which works on labelled LTerm with all steps) for the open terms `Tm` of `StallLaw` and the head run `trun` used by
`TwoCalls.first_contact`, where it is short to prove directly.  Label `mx`: `0` for constants, `i + 1` for `x i`,
the maximum over a term.  `Ok t`: every node `f a` of `t` has `mx f ≤ mx a`.
* `tstep_ok`, `trun_ok`: a head step (the `S` rule) keeps `Ok` and keeps `mx` (S neither erases nor permutes).
* `start_ok`: a closed term on `x 0 … x (n-1)` is `Ok` with `mx = n`.
* `rl_ok`: in an `Ok` term the rightmost leaf carries the largest label.
* `never_erases` (any closed `w`, `n ≥ 1`): every term of the open head run of `w` on `x 0 … x (n-1)`
  has rightmost leaf `x (n-1)`.
* `ton_ok`: in `Ok (h a₁ ⋯ aₘ)` every `aₖ` has `mx h ≤ mx aₖ`.  So at a contact (head `x p`) every handed
  argument has its rightmost leaf a variable `x j` with `j ≥ p` (`contact_args`); in particular a bare argument
  `x j` has `j ≥ p`: no argument at or before the called one is handed over bare or as a right end.

**The shift channel** (`shift_channel`).  VACUOUS: by `RowFour.first_contact_le_one` the first contact of a closed program is always `x 0` or `x 1`, so the hypothesis `hd g = x (p + 4)` is never met (`RowFour.shift_channel_vacuous`); do not cite this theorem as a usable channel.  Let a closed `B` (pure `S` is not needed: the head run treats `K`, `I` as
inert), run on `N` variables, first put `x (p + 4)` (its fifth or later argument) at the head in `k` steps.
Call 1 runs `B` on `a₁, a₂, a₃, r…` (as `x_one`), call 2 on `a₁, a₂', a₃', a₄, r'…` (as `x_two`; the extra fourth
argument), with at least `N` entries each.  Then in `k` steps call 1 reaches the outer entry `r[p + 1]` at the head
and call 2 reaches `r'[p]`, both applied to instances of the SAME open arguments `l` (then the entries past `N`).
Every member of `l` has rightmost leaf a variable `x j`, `j ≥ p + 4`, whose instance is an outer entry (`r[j - 3]`,
resp. `r'[j - 4]`), never `a₁ … a₃` or `a₄`.  By `first_contact`, no non-`S` head occurs before step `k`.  So in this
channel the first non-`S` head of both calls is an outer entry, not `t`, `u` or a rebuilt holder, and with `r = r'`
the two calls call ADJACENT outer entries (call 1 the later one).  Whether either then reaches `t` or the rebuild
depends on those entries (which may contain `t` or `u`); that is not decided here.

**Not proved.**  `two_calls_obstructed` (no closed pure-`S` `w` reaches both targets) is NOT proved.  The channel is
reduced, not closed: what happens next depends on the concrete outer entries, which differ between the calls
(`ReLoop.end_cl`, `end_letter` give them only existentially) and are not generic.  Also open: `B` that is not
closed (in the real run `B` is built during `w`'s run and may contain the pair and outer entries), contacts at
positions 1, 3 and 4 (only position 2 is closed formally, `TwoCalls.direct_split`; the rest was by hand), and
calls of the concrete letter `y`.  Nothing here is about universality.
-/

namespace ShiftLaw
open StallLaw ParityStack SteeredLoop
open TwoCalls (hd)

/-- The label: `0` for constants, `i + 1` for `x i`, the maximum over the term. -/
def mx : Tm → Nat
  | .x i => i + 1
  | .app f a => max (mx f) (mx a)
  | .S => 0
  | .K => 0
  | .I => 0

/-- **Ordered**: every node `f a` has `mx f ≤ mx a` (colour-ORD's invariant I). -/
def Ok : Tm → Prop
  | .app f a => mx f ≤ mx a ∧ Ok f ∧ Ok a
  | .S => True
  | .K => True
  | .I => True
  | .x _ => True

/-- The rightmost leaf. -/
def rl : Tm → Tm
  | .app _ a => rl a
  | t => t

/-- **A head step keeps the order and the label.** -/
theorem tstep_ok : ∀ {t t' : Tm}, tstep t = some t' → Ok t → mx t' = mx t ∧ Ok t'
  | .app f a, t', h, ho => by
    obtain ⟨h1, h2, h3⟩ := ho
    cases hf : tstep f with
    | some f' =>
      have h' : tstep (.app f a) = some (.app f' a) := by simp only [tstep, hf]
      rw [h'] at h; cases h
      obtain ⟨e, o⟩ := tstep_ok hf h2
      refine ⟨by simp only [mx, e], ?_, o, h3⟩
      rw [e]; exact h1
    | none =>
      have h' := h
      simp only [tstep, hf] at h'
      match f, h', h1, h2 with
      | .app (.app .S y) z, h', h1, h2 =>
        simp only [Option.some.injEq] at h'; subst h'
        obtain ⟨_, ⟨_, _, hy⟩, hz⟩ := h2
        simp only [mx, Ok, Nat.zero_max] at h1 ⊢
        refine ⟨by omega, by omega, ⟨by omega, hy, h3⟩, ⟨by omega, hz, h3⟩⟩
      | .S, h', _, _ | .K, h', _, _ | .I, h', _, _ | .x _, h', _, _ => simp at h'
      | .app .S _, h', _, _ | .app .K _, h', _, _ | .app .I _, h', _, _ | .app (.x _) _, h', _, _ => simp at h'
      | .app (.app .K _) _, h', _, _ | .app (.app .I _) _, h', _, _ => simp at h'
      | .app (.app (.x _) _) _, h', _, _ | .app (.app (.app _ _) _) _, h', _, _ => simp at h'
  | .S, _, h, _ | .K, _, h, _ | .I, _, h, _ | .x _, _, h, _ => by simp [tstep] at h

/-- **The head run keeps the order and the label.** -/
theorem trun_ok : ∀ {n : Nat} {t t' : Tm}, trun n t = some t' → Ok t → mx t' = mx t ∧ Ok t'
  | 0, t, t', h, ho => by simp only [trun, Option.some.injEq] at h; subst h; exact ⟨rfl, ho⟩
  | n + 1, t, t', h, ho => by
    cases h0 : thdS t with
    | false => simp [trun, h0] at h
    | true =>
      cases h1 : tstep t with
      | none => simp [trun, h0, h1] at h
      | some t₁ =>
        simp only [trun, h0, h1, if_true, Option.bind_some] at h
        obtain ⟨e1, o1⟩ := tstep_ok h1 ho
        obtain ⟨e2, o2⟩ := trun_ok h o1
        exact ⟨e2.trans e1, o2⟩

theorem cl_ok : ∀ t : Term, Ok (cl t) ∧ mx (cl t) = 0
  | .S => ⟨trivial, rfl⟩
  | .K => ⟨trivial, rfl⟩
  | .I => ⟨trivial, rfl⟩
  | .app f a => by
    obtain ⟨o1, e1⟩ := cl_ok f
    obtain ⟨o2, e2⟩ := cl_ok a
    refine ⟨⟨by simp [e1, e2], o1, o2⟩, ?_⟩
    simp only [cl, mx, e1, e2, Nat.max_self]

theorem ton_xs : ∀ (m k : Nat) (t : Tm), Ok t → mx t ≤ k →
    Ok (ton t (xs k m)) ∧ mx (ton t (xs k m)) = if m = 0 then mx t else k + m
  | 0, _, _, o, _ => ⟨o, rfl⟩
  | m + 1, k, t, o, hk => by
    have o' : Ok (.app t (.x k)) := ⟨by simp only [mx]; omega, o, trivial⟩
    have hk' : mx (.app t (.x k)) ≤ k + 1 := by simp only [mx]; omega
    obtain ⟨o2, e2⟩ := ton_xs m (k + 1) _ o' hk'
    refine ⟨o2, ?_⟩
    rw [show ton t (xs k (m + 1)) = ton (.app t (.x k)) (xs (k + 1) m) from rfl, e2]
    by_cases hm : m = 0
    · subst hm; simp [mx]; omega
    · simp only [hm, if_false, Nat.add_one_ne_zero]; omega

/-- **Start**: a closed term on `x 0 … x (n-1)` is ordered, with label `n`. -/
theorem start_ok (w : Term) (n : Nat) : Ok (ton (cl w) (xs 0 n)) ∧ mx (ton (cl w) (xs 0 n)) = n := by
  obtain ⟨o, e⟩ := cl_ok w
  obtain ⟨o2, e2⟩ := ton_xs n 0 _ o (by rw [e]; exact Nat.le_refl _)
  refine ⟨o2, ?_⟩; rw [e2]; by_cases hn : n = 0 <;> simp [hn, e]

/-- **The rightmost leaf carries the largest label.** -/
theorem rl_ok : ∀ {t : Tm}, Ok t → mx (rl t) = mx t
  | .app f a, ⟨h, _, ho⟩ => by simp only [rl, mx, rl_ok ho]; omega
  | .S, _ | .K, _ | .I, _ | .x _, _ => rfl

theorem rl_var : ∀ {t : Tm} {n : Nat}, mx (rl t) = n + 1 → rl t = .x n
  | .app _ a, _, h => rl_var (t := a) h
  | .x _, _, h => congrArg Tm.x (Nat.succ.inj h)
  | .S, _, h | .K, _, h | .I, _, h => Nat.noConfusion h

/-- **S never erases**: every term of the open head run of a closed `w` on `x 0 … x n` ends in `x n`. -/
theorem never_erases (w : Term) (n k : Nat) {g : Tm} (h : trun k (ton (cl w) (xs 0 (n + 1))) = some g) :
    rl g = .x n := by
  obtain ⟨o, e⟩ := start_ok w (n + 1)
  obtain ⟨e2, o2⟩ := trun_ok h o
  exact rl_var (by rw [rl_ok o2, e2, e])

/-! ## Contacts -/

theorem ton_append (t : Tm) (l l' : List Tm) : ton t (l ++ l') = ton (ton t l) l' := List.foldl_append ..
theorem on_cat (x : Term) (m d : List Term) : on x (m ++ d) = on (on x m) d := List.foldl_append ..

/-- Every term is its head leaf applied to its spine. -/
theorem spine : ∀ g : Tm, ∃ l, g = ton (hd g) l
  | .app f a => by
    obtain ⟨l, hl⟩ := spine f
    exact ⟨l ++ [a], by simp only [hd]; rw [ton_append, ← hl]; rfl⟩
  | .S => ⟨[], rfl⟩
  | .K => ⟨[], rfl⟩
  | .I => ⟨[], rfl⟩
  | .x _ => ⟨[], rfl⟩

theorem ton_ok_head : ∀ (l : List Tm) (h : Tm), Ok (ton h l) → Ok h
  | [], _, o => o
  | a :: l, h, o => (ton_ok_head l (.app h a) o).2.1

/-- **No passing**: in an ordered `h a₁ ⋯ aₘ` every `aₖ` is ordered with `mx h ≤ mx aₖ`. -/
theorem ton_ok : ∀ (l : List Tm) (h : Tm), Ok (ton h l) → ∀ A ∈ l, mx h ≤ mx A ∧ Ok A
  | [], _, _, A, hA => absurd hA List.not_mem_nil
  | a :: l, h, o, A, hA => by
    have o1 := ton_ok_head l (.app h a) o
    rcases List.mem_cons.1 hA with rfl | hA
    · exact ⟨o1.1, o1.2.2⟩
    · obtain ⟨h1, h2⟩ := ton_ok l _ o A hA
      exact ⟨Nat.le_trans (Nat.le_max_left _ _) h1, h2⟩

/-- **At a contact** (head `x p`) every handed argument ends in a variable `x j` with `j ≥ p`. -/
theorem contact_args (w : Term) (N k : Nat) {g : Tm} {p : Nat} (h : trun k (ton (cl w) (xs 0 N)) = some g)
    (hp : hd g = .x p) : ∃ l, g = ton (.x p) l ∧ ∀ A ∈ l, ∃ j, p ≤ j ∧ rl A = .x j := by
  obtain ⟨l, hl⟩ := spine g
  rw [hp] at hl
  obtain ⟨_, o⟩ := trun_ok h (start_ok w N).1
  rw [hl] at o
  refine ⟨l, hl, fun A hA => ?_⟩
  obtain ⟨h1, h2⟩ := ton_ok l _ o A hA
  have e := rl_ok h2
  simp only [mx] at h1
  exact ⟨mx A - 1, by omega, rl_var (by rw [e]; omega)⟩

/-- The real run of a closed `B` on a list `L` passes through the instance of the open run on `N ≤ |L|` entries. -/
theorem contact_inst (B : Term) {N k : Nat} {g : Tm} (h : trun k (ton (cl B) (xs 0 N)) = some g) (L : List Term)
    (hN : N ≤ L.length) : Hd k (on B L) (on (inst (fun j => L.getD j .S) g) (L.drop N)) := by
  have hi : inst (fun j => L.getD j .S) (ton (cl B) (xs 0 N)) = on B (L.take N) := by
    rw [inst_ton, inst_cl, map_xs N 0 L _ (fun j => by rw [Nat.zero_add]) hN]
  have h2 := (lift (fun j => L.getD j .S) h).apps (L.drop N)
  rw [hi, ← List.foldl_append, List.take_append_drop] at h2
  exact h2

/-- **The shift channel**: a closed `B` whose first contact is its argument `p + 4` (fifth or later) hands control,
in call 1 (`a₁ a₂ a₃ r…`), to `r[p + 1]` and, in call 2 (`a₁ a₂' a₃' a₄ r'…`), to `r'[p]`, on instances of the same
open arguments, each ending in a variable `x j`, `j ≥ p + 4` (by a one-line hand corollary, not in the statement: an outer entry in both calls, never a1 … a4). -/
theorem shift_channel (B : Term) {N k p : Nat} {g : Tm} (h : trun k (ton (cl B) (xs 0 N)) = some g)
    (hp : hd g = .x (p + 4)) (a₁ a₂ a₃ a₂' a₃' a₄ : Term) (r r' : List Term)
    (h1 : N ≤ r.length + 3) (h2 : N ≤ r'.length + 4) :
    ∃ l : List Tm, (∀ A ∈ l, ∃ j, p + 4 ≤ j ∧ rl A = .x j) ∧
      Hd k (on B (a₁ :: a₂ :: a₃ :: r)) (on (r.getD (p + 1) .S)
        (l.map (inst (fun j => (a₁ :: a₂ :: a₃ :: r).getD j .S)) ++ (a₁ :: a₂ :: a₃ :: r).drop N)) ∧
      Hd k (on B (a₁ :: a₂' :: a₃' :: a₄ :: r')) (on (r'.getD p .S)
        (l.map (inst (fun j => (a₁ :: a₂' :: a₃' :: a₄ :: r').getD j .S)) ++ (a₁ :: a₂' :: a₃' :: a₄ :: r').drop N)) := by
  obtain ⟨l, hg, hl⟩ := contact_args B N k h hp
  refine ⟨l, hl, ?_, ?_⟩
  · have c := contact_inst B h (a₁ :: a₂ :: a₃ :: r) (by simp only [List.length_cons]; omega)
    rw [hg, inst_ton] at c; rw [on_cat]
    exact c
  · have c := contact_inst B h (a₁ :: a₂' :: a₃' :: a₄ :: r') (by simp only [List.length_cons]; omega)
    rw [hg, inst_ton] at c; rw [on_cat]
    exact c

end ShiftLaw
