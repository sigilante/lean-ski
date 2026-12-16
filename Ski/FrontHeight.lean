import Ski.DriverPiece
open Term

/-!
# FrontHeight: the block as a one-way reader of the template; the front height (Goal I, Poet's route A1)

Setting: a block start `ton D items`, `D` the driver's term (its spine arguments `targs D` are the first items)
and `items` the TEMPLATE items standing behind them.  A head step (`S` rule, `TwinLaw.step_items`) rewrites the
first three items `a b c` into `targs a ++ [c, b ⋆ c]` and leaves the rest where it was (`Dilemma.move`): the run
reads a template item only when fewer than three items stand before it.

THE READER (`St`, `readStep`, `rstep`, `rrun`).  A state is a head `hd` (an atom), the FRONT `front` (the items
built so far) and the number `r` of template items read; it denotes the term `ton hd (front ++ items.drop r)`
(`St.tm`).  The FRONT HEIGHT is `L = |front|`: the `k`-th unread template item stands at index `L + k`
(`template_index`).  `sim`, `rrun_tm`, `run_tm`: the reader simulates `trun` exactly, so every reader fact is a
fact about the head run of `ton D items` from `start D = ⟨thd D, targs D, 0⟩` (`start_tm`), with `L₀ = |targs D|`.

PROVED (over an arbitrary start `ton D items`; `a` is the first item of the step, `b c` the next two).
* `step_high`, `step_two`, `step_one`, `step_zero`: the exact shape of a step by the height `L`.
* `height_step`: at a step with `L ≥ 3` nothing is read (`r` fixed) and `L' + 1 = L + |targs a|`: the height falls
  (by one) exactly when the first item is an atom (`targs a = []`), else it stays or rises.  `height_read`: at a step with `L ≤ 2`
  exactly `3 - L` template items are read and `L' = 2 + |targs a|`.  `height_floor`: `L' ≥ 2` after every step.
  `read_iff_low`: a step reads (`r` grows) iff `L ≤ 2`.  `jump`: at `L = 0` the first item IS the template item
  `items[r]` and the head becomes its head.
* `cross_birth`: at a step with `L ≤ 1` the wrap `b ⋆ c` of two template items `items[r' - 2]`, `items[r' - 1]` is
  an item of the new front (it holds every variable of both: `occ_app`).
* `front_known` (the one-way reader): every variable in the head or the front of a reachable state occurs in `D`
  or in a template item already read (`items[k]`, `k < r`).  `cross_two_reads`: an item holding variables of two
  template items `items[k]`, `items[l]` (each variable occurring in no other item and not in `D`) has `k, l < r`:
  both were read.  (Informal corollary, not proved here: by `read_iff_low` each read happened at a step with
  `L ≤ 2`, and at one step only if `L ≤ 1` there, `cross_birth`.)
* `pair_step`, `pair_run`: two variables together in one item stay together in some item along the run, unless at
  some step the FIRST item holds both (it is unfolded: its head becomes the head, its arguments items, and the two
  may part).  `unfold_wrap`: unfolding a first item `b ⋆ c` makes `thd b` the head and `c` an item again, at
  index `|targs b|`.
* Instances (`decide`), template `ys = [x 11, x 12, x 13]` (`y1 y2 y3`), driver variable `x 0`:
  `Cs = S (S x0) S`: heights `[2, 3, 2]`, reads `[0, 1, 1]`: one read, at `L = 2`.
  `C2 = S (S x0) S S`: heights `[3, 3, 2]`, no read.
  `C3 = S (S (S x0) S) S`: heights `[2, 4, 4, 3]`, one read, at `L = 2`.
  `C5 = S (S S) (S x0)`: heights `[2, 3, 2, 4, 3]`, reads `[0, 1, 1, 2, 2]`: two reads (steps 1 and 3, both at
  `L = 2`); the cross item `y1 y2` is born at step 4 (`L = 4`, no read) from the front items `y1` (an argument of
  the unfolded `S x0 y1`) and `y2` (read at step 3); the reader stops after step 4 with `x 0` at the head.

NOT PROVED.  `two_reads_cross` in a multi-step form ("two template items read as `b` or `c` put a cross item at
the end unless one was unfolded"): what is proved is the single-step birth at `L ≤ 1` (`cross_birth`), the
persistence law `pair_run` with its unfolding escape, and the necessity `cross_two_reads`; `C5` shows that a cross
item can also be born at a high step from front copies of earlier reads, so the single-step birth is not the
general mechanism.  Nothing about certificates, `GenuineCoupledAt`, or universality.
-/

namespace FrontHeight
open StallLaw (Tm cl trun tstep thdS ton thd targs)
open OrbitImage.VarLaw (occ occ_app)
open TwinLaw (step_items eq_ton ton_append)

local infixl:100 " ⋆ " => Tm.app

/-! ## The reader -/

/-- A reader state: the head (an atom), the front (the items built so far), the number of template items read. -/
structure St where
  hd : Tm
  front : List Tm
  r : Nat
  deriving DecidableEq

/-- The term a state denotes, for the template `items`. -/
def St.tm (items : List Tm) (s : St) : Tm := ton s.hd (s.front ++ items.drop s.r)

/-- The front height. -/
def St.L (s : St) : Nat := s.front.length

/-- The state after the step on `a b c`, with `F` the rest of the front and `r'` items read. -/
def mk (a b c : Tm) (F : List Tm) (r' : Nat) : St := ⟨thd a, targs a ++ c :: (b ⋆ c) :: F, r'⟩

/-- The step on a front and the unread template `T`, reading from `T` the items the front lacks. -/
def readStep (front T : List Tm) (r : Nat) : Option St :=
  match front, T with
  | a :: b :: c :: F, _ => some (mk a b c F r)
  | [a, b], c :: _ => some (mk a b c [] (r + 1))
  | [a], b :: c :: _ => some (mk a b c [] (r + 2))
  | [], a :: b :: c :: _ => some (mk a b c [] (r + 3))
  | _, _ => none

/-- One reader step: the head step `S a b c → a c (b c)` when the head is `S`. -/
def rstep (items : List Tm) (s : St) : Option St :=
  if s.hd = .S then readStep s.front (items.drop s.r) s.r else none

def rrun (items : List Tm) : Nat → St → Option St
  | 0, s => some s
  | n + 1, s => (rstep items s).bind (rrun items n)

/-- The heights along `n` reader steps (shorter if the reader stops). -/
def heights (items : List Tm) : Nat → St → List Nat
  | 0, s => [s.L]
  | n + 1, s => s.L :: (match rstep items s with | some s' => heights items n s' | none => [])

/-- The read counts along `n` reader steps. -/
def reads (items : List Tm) : Nat → St → List Nat
  | 0, s => [s.r]
  | n + 1, s => s.r :: (match rstep items s with | some s' => reads items n s' | none => [])

/-- The start state of the driver's term `D`: head `thd D`, front `targs D`, nothing read. -/
def start (D : Tm) : St := ⟨thd D, targs D, 0⟩

/-! ## Simulation -/

theorem targs_thd : ∀ t : Tm, targs (thd t) = []
  | .app f _ => targs_thd f
  | .S | .K | .I | .x _ => rfl

theorem thdS_ton : ∀ (l : List Tm) (h : Tm), thdS (ton h l) = thdS h
  | [], _ => rfl
  | a :: l, h => thdS_ton l (h ⋆ a)

theorem thdS_atom {h : Tm} (ha : targs h = []) : thdS h = true ↔ h = .S := by
  cases h with
  | S => simp [thdS]
  | K => simp [thdS]
  | I => simp [thdS]
  | x i => simp [thdS]
  | app f a => simp [targs] at ha

/-- The head step on `S a b c R`, in reader form. -/
theorem step_S (a b c : Tm) (R : List Tm) :
    tstep (ton .S (a :: b :: c :: R)) = some (ton (thd a) (targs a ++ c :: (b ⋆ c) :: R)) := by
  have h := FirstArrival.tstep_ton R (f := .S ⋆ a ⋆ b ⋆ c) (f' := a ⋆ c ⋆ (b ⋆ c)) rfl
  rw [show ton .S (a :: b :: c :: R) = ton (.S ⋆ a ⋆ b ⋆ c) R from rfl, h]
  congr 1
  rw [show targs a ++ c :: (b ⋆ c) :: R = (targs a ++ [c, b ⋆ c]) ++ R by simp, ton_append, ton_append, ← eq_ton]
  rfl

theorem step_short : ∀ (l : List Tm), l.length < 3 → tstep (ton .S l) = none
  | [], _ => rfl
  | [_], _ => rfl
  | [_, _], _ => rfl
  | _ :: _ :: _ :: _, h => by simp only [List.length_cons] at h; omega

theorem drop_succ_of_drop {items : List Tm} {r : Nat} {c : Tm} {T : List Tm} (h : items.drop r = c :: T) :
    items.drop (r + 1) = T := by
  rw [← List.drop_drop (i := 1) (j := r), h]; rfl

theorem trun_one (t : Tm) : trun 1 t = if thdS t then tstep t else none := by
  unfold trun
  cases thdS t <;> cases tstep t <;> rfl

theorem trun_succ' (n : Nat) (t : Tm) : trun (n + 1) t = (trun 1 t).bind (trun n) := by
  rw [trun_one]
  show (if thdS t = true then (tstep t).bind (trun n) else none) = _
  cases thdS t <;> cases tstep t <;> rfl

/-- **Simulation.**  A reader step is one head step on the term the state denotes. -/
theorem sim (items : List Tm) (s : St) (hs : targs s.hd = []) :
    trun 1 (s.tm items) = (rstep items s).map (St.tm items) := by
  obtain ⟨hd, front, r⟩ := s
  show trun 1 (ton hd (front ++ items.drop r)) = (rstep items ⟨hd, front, r⟩).map (St.tm items)
  rw [trun_one, thdS_ton]
  by_cases hS : hd = .S
  · subst hS
    show tstep (ton .S (front ++ items.drop r)) = (readStep front (items.drop r) r).map (St.tm items)
    generalize hT : items.drop r = T
    match front, T with
    | a :: b :: c :: F, T =>
      show tstep (ton .S (a :: b :: c :: (F ++ T))) =
        some (ton (thd a) ((targs a ++ c :: (b ⋆ c) :: F) ++ items.drop r))
      rw [step_S, hT, List.append_assoc]; rfl
    | [a, b], c :: T' =>
      show tstep (ton .S (a :: b :: c :: T')) = some (ton (thd a) ((targs a ++ [c, b ⋆ c]) ++ items.drop (r + 1)))
      rw [step_S, drop_succ_of_drop hT, List.append_assoc]; rfl
    | [a], b :: c :: T' =>
      show tstep (ton .S (a :: b :: c :: T')) = some (ton (thd a) ((targs a ++ [c, b ⋆ c]) ++ items.drop (r + 2)))
      rw [step_S, show r + 2 = r + 1 + 1 from rfl, drop_succ_of_drop (drop_succ_of_drop hT), List.append_assoc]
      rfl
    | [], a :: b :: c :: T' =>
      show tstep (ton .S (a :: b :: c :: T')) = some (ton (thd a) ((targs a ++ [c, b ⋆ c]) ++ items.drop (r + 3)))
      rw [step_S, show r + 3 = r + 1 + 1 + 1 from rfl,
        drop_succ_of_drop (drop_succ_of_drop (drop_succ_of_drop hT)), List.append_assoc]
      rfl
    | [_, _], [] => exact step_short _ (by simp)
    | [_], [] | [_], [_] => exact step_short _ (by simp)
    | [], [] | [], [_] | [], [_, _] => exact step_short _ (by simp)
  · have hf : thdS hd = false := by
      cases h' : thdS hd
      · rfl
      · exact absurd ((thdS_atom hs).1 h') hS
    rw [hf]
    show none = (if hd = .S then readStep front (items.drop r) r else none).map (St.tm items)
    rw [if_neg hS]; rfl

/-- A step needs the head `S` and leaves an atom at the head. -/
theorem rstep_hd {items : List Tm} {s s' : St} (h : rstep items s = some s') : s.hd = .S ∧ targs s'.hd = [] := by
  obtain ⟨hd, front, r⟩ := s
  have hS : hd = .S := by
    cases hd <;> first | rfl | exact nomatch (h : (none : Option St) = some s')
  subst hS
  refine ⟨rfl, ?_⟩
  have h' : readStep front (items.drop r) r = some s' := h
  generalize items.drop r = T at h'
  match front, T, h' with
  | _ :: _ :: _ :: _, _, h' | [_, _], _ :: _, h' | [_], _ :: _ :: _, h' | [], _ :: _ :: _ :: _, h' =>
    rw [← Option.some.inj h']; exact targs_thd _
  | [_, _], [], h' | [_], [], h' | [_], [_], h' | [], [], h' | [], [_], h' | [], [_, _], h' =>
    exact nomatch (h' : (none : Option St) = some s')

/-- **Simulation of a run.** -/
theorem rrun_tm (items : List Tm) : ∀ (n : Nat) (s : St), targs s.hd = [] →
    trun n (s.tm items) = (rrun items n s).map (St.tm items)
  | 0, _, _ => rfl
  | n + 1, s, hs => by
    rw [trun_succ', sim items s hs]
    show ((rstep items s).map (St.tm items)).bind (trun n) = ((rstep items s).bind (rrun items n)).map (St.tm items)
    cases h : rstep items s with
    | none => rfl
    | some s' =>
      show trun n (s'.tm items) = (rrun items n s').map (St.tm items)
      exact rrun_tm items n s' (rstep_hd h).2

theorem start_tm (D : Tm) (items : List Tm) : (start D).tm items = ton D items := by
  simp only [St.tm, start, List.drop_zero, ton_append]
  rw [← eq_ton]

/-- **The head run of `ton D items` is the reader run from `start D`.** -/
theorem run_tm (D : Tm) (items : List Tm) (n : Nat) :
    trun n (ton D items) = (rrun items n (start D)).map (St.tm items) := by
  rw [← start_tm]; exact rrun_tm items n _ (targs_thd D)

theorem targs_tm (items : List Tm) (s : St) (hs : targs s.hd = []) :
    targs (s.tm items) = s.front ++ items.drop s.r := by
  rw [St.tm, StallLaw.targs_ton, hs, List.nil_append]

/-- **The template behind the front.**  The `k`-th unread template item stands at index `L + k`. -/
theorem template_index (items : List Tm) (s : St) (hs : targs s.hd = []) (k : Nat) :
    (targs (s.tm items))[s.L + k]? = items[s.r + k]? := by
  rw [targs_tm items s hs, List.getElem?_append_right (by unfold St.L; omega), List.getElem?_drop]
  rw [show s.r + (s.L + k - s.front.length) = s.r + k by unfold St.L; omega]

/-! ## The shape of a step, by the height -/

theorem list_three : ∀ (l : List Tm), 3 ≤ l.length → ∃ a b c F, l = a :: b :: c :: F
  | a :: b :: c :: F, _ => ⟨a, b, c, F, rfl⟩
  | [], h => absurd h (by decide)
  | [_], h => by have : 3 ≤ 1 := h; exact absurd this (by decide)
  | [_, _], h => by have : 3 ≤ 2 := h; exact absurd this (by decide)

theorem list_two : ∀ (l : List Tm), l.length = 2 → ∃ a b, l = [a, b]
  | [a, b], _ => ⟨a, b, rfl⟩
  | [], h => absurd h (by decide)
  | [_], h => by have : 1 = 2 := h; exact absurd this (by decide)
  | _ :: _ :: _ :: l, h => by have : l.length + 1 + 1 + 1 = 2 := h; exact absurd this (by omega)

theorem list_one : ∀ (l : List Tm), l.length = 1 → ∃ a, l = [a]
  | [a], _ => ⟨a, rfl⟩
  | [], h => absurd h (by decide)
  | _ :: _ :: l, h => by have : l.length + 1 + 1 = 1 := h; exact absurd this (by omega)

theorem list_zero : ∀ (l : List Tm), l.length = 0 → l = []
  | [], _ => rfl
  | _ :: l, h => by have : l.length + 1 = 0 := h; exact absurd this (by omega)

theorem rstep_S {items : List Tm} {s s' : St} (h : rstep items s = some s') : s.hd = .S := (rstep_hd h).1

/-- `L ≥ 3`: the three items are front items; nothing is read. -/
theorem step_high {items : List Tm} {s s' : St} (h : rstep items s = some s') (h3 : 3 ≤ s.L) :
    s.hd = .S ∧ ∃ a b c F, s.front = a :: b :: c :: F ∧ s' = mk a b c F s.r := by
  have hS := rstep_S h
  obtain ⟨hd, front, r⟩ := s
  obtain ⟨a, b, c, F, rfl⟩ := list_three front h3
  subst hS
  exact ⟨rfl, a, b, c, F, rfl, (Option.some.inj (h : some (mk a b c F r) = some s')).symm⟩

/-- `L = 2`: `a b` are the front, `c = items[r]` is read. -/
theorem step_two {items : List Tm} {s s' : St} (h : rstep items s = some s') (h2 : s.L = 2) :
    s.hd = .S ∧ ∃ a b c, s.front = [a, b] ∧ items[s.r]? = some c ∧ s' = mk a b c [] (s.r + 1) := by
  have hS := rstep_S h
  obtain ⟨hd, front, r⟩ := s
  obtain ⟨a, b, rfl⟩ := list_two front h2
  subst hS
  have h' : readStep [a, b] (items.drop r) r = some s' := h
  generalize hT : items.drop r = T at h'
  cases T with
  | nil => exact nomatch (h' : (none : Option St) = some s')
  | cons c T' =>
    refine ⟨rfl, a, b, c, rfl, ?_, (Option.some.inj (h' : some (mk a b c [] (r + 1)) = some s')).symm⟩
    show items[r + 0]? = some c
    rw [← List.getElem?_drop, hT]; rfl

/-- `L = 1`: `a` is the front, `b = items[r]` and `c = items[r+1]` are read. -/
theorem step_one {items : List Tm} {s s' : St} (h : rstep items s = some s') (h1 : s.L = 1) :
    s.hd = .S ∧ ∃ a b c, s.front = [a] ∧ items[s.r]? = some b ∧ items[s.r + 1]? = some c ∧
      s' = mk a b c [] (s.r + 2) := by
  have hS := rstep_S h
  obtain ⟨hd, front, r⟩ := s
  obtain ⟨a, rfl⟩ := list_one front h1
  subst hS
  have h' : readStep [a] (items.drop r) r = some s' := h
  generalize hT : items.drop r = T at h'
  match T, h' with
  | [], h' | [_], h' => exact nomatch (h' : (none : Option St) = some s')
  | b :: c :: T', h' =>
    refine ⟨rfl, a, b, c, rfl, ?_, ?_, (Option.some.inj (h' : some (mk a b c [] (r + 2)) = some s')).symm⟩
    · show items[r + 0]? = some b
      rw [← List.getElem?_drop, hT]; rfl
    · rw [← List.getElem?_drop, hT]; rfl

/-- `L = 0`: the front is empty; `a = items[r]`, `b = items[r+1]`, `c = items[r+2]` are read. -/
theorem step_zero {items : List Tm} {s s' : St} (h : rstep items s = some s') (h0 : s.L = 0) :
    s.hd = .S ∧ ∃ a b c, s.front = [] ∧ items[s.r]? = some a ∧ items[s.r + 1]? = some b ∧
      items[s.r + 2]? = some c ∧ s' = mk a b c [] (s.r + 3) := by
  have hS := rstep_S h
  obtain ⟨hd, front, r⟩ := s
  have hf := list_zero front h0
  subst hf
  subst hS
  have h' : readStep [] (items.drop r) r = some s' := h
  generalize hT : items.drop r = T at h'
  match T, h' with
  | [], h' | [_], h' | [_, _], h' => exact nomatch (h' : (none : Option St) = some s')
  | a :: b :: c :: T', h' =>
    refine ⟨rfl, a, b, c, rfl, ?_, ?_, ?_, (Option.some.inj (h' : some (mk a b c [] (r + 3)) = some s')).symm⟩
    · show items[r + 0]? = some a
      rw [← List.getElem?_drop, hT]; rfl
    · rw [← List.getElem?_drop, hT]; rfl
    · rw [← List.getElem?_drop, hT]; rfl

/-! ## The height -/

theorem mk_L (a b c : Tm) (F : List Tm) (r' : Nat) : (mk a b c F r').L = (targs a).length + 2 + F.length := by
  simp only [mk, St.L, List.length_append, List.length_cons]; omega

/-- **Height step.**  At a step with `L ≥ 3` nothing is read and `L' + 1 = L + |targs a|`, `a` the first item: the
height falls, by one, exactly when the first item is an atom (`targs a = []`); else it stays or rises.  (The
unread template items move with it: `template_index`; this is `Dilemma.move` for the index `L`.) -/
theorem height_step {items : List Tm} {s s' : St} (h : rstep items s = some s') (h3 : 3 ≤ s.L) :
    s'.r = s.r ∧ ∃ a F, s.front = a :: F ∧ s'.L + 1 = s.L + (targs a).length := by
  obtain ⟨_, a, b, c, F, hf, rfl⟩ := step_high h h3
  refine ⟨rfl, a, b :: c :: F, hf, ?_⟩
  rw [mk_L]; unfold St.L; rw [hf]; simp only [List.length_cons]; omega

/-- **Reading step.**  At a step with `L ≤ 2` exactly `3 - L` template items are read, and `L' = 2 + |targs a|`,
`a` the first item of the state (a front item if `L ≥ 1`, the template item `items[r]` if `L = 0`). -/
theorem height_read {items : List Tm} {s s' : St} (h : rstep items s = some s') (h2 : s.L ≤ 2) :
    s'.r = s.r + (3 - s.L) ∧ ∃ a, (s.front ++ items.drop s.r)[0]? = some a ∧ s'.L = 2 + (targs a).length := by
  rcases (show s.L = 2 ∨ s.L = 1 ∨ s.L = 0 by omega) with h2 | h1 | h0
  · obtain ⟨_, a, b, c, hf, _, rfl⟩ := step_two h h2
    refine ⟨by show s.r + 1 = s.r + (3 - s.L); omega, a, by rw [hf]; rfl, ?_⟩
    rw [mk_L, List.length_nil]; omega
  · obtain ⟨_, a, b, c, hf, _, _, rfl⟩ := step_one h h1
    refine ⟨by show s.r + 2 = s.r + (3 - s.L); omega, a, by rw [hf]; rfl, ?_⟩
    rw [mk_L, List.length_nil]; omega
  · obtain ⟨_, a, b, c, hf, ha, _, _, rfl⟩ := step_zero h h0
    refine ⟨by show s.r + 3 = s.r + (3 - s.L); omega, a, ?_, ?_⟩
    · rw [hf, List.nil_append, List.getElem?_drop]; exact ha
    · rw [mk_L, List.length_nil]; omega

/-- After every step the height is at least `2` (the items `c`, `b ⋆ c`). -/
theorem height_floor {items : List Tm} {s s' : St} (h : rstep items s = some s') : 2 ≤ s'.L := by
  rcases (show 3 ≤ s.L ∨ s.L ≤ 2 by omega) with h3 | h2
  · obtain ⟨_, a, b, c, F, _, rfl⟩ := step_high h h3
    rw [mk_L]; omega
  · obtain ⟨_, _, _, _⟩ := height_read h h2
    omega

/-- **Reads happen only low.**  A step reads a template item (`r` grows) iff the height is `≤ 2`. -/
theorem read_iff_low {items : List Tm} {s s' : St} (h : rstep items s = some s') : s.r < s'.r ↔ s.L ≤ 2 := by
  constructor
  · intro hr
    rcases Nat.lt_or_ge 2 s.L with h3 | h3
    · have := (height_step h (by omega)).1; omega
    · omega
  · intro h2; have := (height_read h h2).1; omega

/-- **The jump.**  At a step with `L = 0` the first item is the template item `items[r]`, and the head becomes its
head. -/
theorem jump {items : List Tm} {s s' : St} (h : rstep items s = some s') (h0 : s.L = 0) :
    ∃ a, items[s.r]? = some a ∧ s'.hd = thd a := by
  obtain ⟨_, a, b, c, _, ha, _, _, rfl⟩ := step_zero h h0
  exact ⟨a, ha, rfl⟩

/-- **Birth of a cross item in one step** (`L ≤ 1`).  The step wraps two template items, `items[r' - 2]` and
`items[r' - 1]` (`r'` the new read count), into the item `b ⋆ c` of the new front; by `occ_app` it holds every
variable of both. -/
theorem cross_birth {items : List Tm} {s s' : St} (h : rstep items s = some s') (h1 : s.L ≤ 1) :
    ∃ b c, items[s'.r - 2]? = some b ∧ items[s'.r - 1]? = some c ∧ (b ⋆ c) ∈ s'.front := by
  rcases (show s.L = 1 ∨ s.L = 0 by omega) with h1 | h0
  · obtain ⟨_, a, b, c, _, hb, hc, rfl⟩ := step_one h h1
    refine ⟨b, c, ?_, ?_, by simp [mk]⟩
    · show items[s.r + 2 - 2]? = some b
      rw [show s.r + 2 - 2 = s.r by omega]; exact hb
    · show items[s.r + 2 - 1]? = some c
      rw [show s.r + 2 - 1 = s.r + 1 by omega]; exact hc
  · obtain ⟨_, a, b, c, _, _, hb, hc, rfl⟩ := step_zero h h0
    refine ⟨b, c, ?_, ?_, by simp [mk]⟩
    · show items[s.r + 3 - 2]? = some b
      rw [show s.r + 3 - 2 = s.r + 1 by omega]; exact hb
    · show items[s.r + 3 - 1]? = some c
      rw [show s.r + 3 - 1 = s.r + 2 by omega]; exact hc

/-! ## The one-way reader: the front knows only what it has read -/

theorem occ_thd {i : Nat} : ∀ (t : Tm), occ i (thd t) = true → occ i t = true
  | .app f _, h => occ_app.2 (Or.inl (occ_thd f h))
  | .S, h | .K, h | .I, h | .x _, h => h

/-- Every variable of the head or of a front item occurs in `D` or in a template item already read. -/
def Known (D : Tm) (items : List Tm) (s : St) : Prop :=
  ∀ y, (y = s.hd ∨ y ∈ s.front) → ∀ i, occ i y = true →
    occ i D = true ∨ ∃ k, k < s.r ∧ ∃ z, items[k]? = some z ∧ occ i z = true

/-- `y` is a source of the step `s → s'`: a front item of `s` or a template item read at this step. -/
def Src (items : List Tm) (s s' : St) (y : Tm) : Prop :=
  y ∈ s.front ∨ ∃ k, s.r ≤ k ∧ k < s'.r ∧ items[k]? = some y

/-- The three items of a step are sources; the new state is `mk a b c F r'` with `F` from the front. -/
theorem rstep_sources {items : List Tm} {s s' : St} (h : rstep items s = some s') :
    s.r ≤ s'.r ∧ ∃ a b c F, s' = mk a b c F s'.r ∧ Src items s s' a ∧ Src items s s' b ∧ Src items s s' c ∧
      ∀ y ∈ F, y ∈ s.front := by
  rcases (show 3 ≤ s.L ∨ s.L = 2 ∨ s.L = 1 ∨ s.L = 0 by omega) with h3 | h2 | h1 | h0
  · obtain ⟨_, a, b, c, F, hf, rfl⟩ := step_high h h3
    exact ⟨Nat.le_refl _, a, b, c, F, rfl, Or.inl (by rw [hf]; simp), Or.inl (by rw [hf]; simp),
      Or.inl (by rw [hf]; simp), fun y hy => by rw [hf]; simp [hy]⟩
  · obtain ⟨_, a, b, c, hf, hc, rfl⟩ := step_two h h2
    exact ⟨Nat.le_succ _, a, b, c, [], rfl, Or.inl (by rw [hf]; simp), Or.inl (by rw [hf]; simp),
      Or.inr ⟨s.r, Nat.le_refl _, Nat.lt_succ_self _, hc⟩, fun y hy => by cases hy⟩
  · obtain ⟨_, a, b, c, hf, hb, hc, rfl⟩ := step_one h h1
    exact ⟨by show s.r ≤ s.r + 2; omega, a, b, c, [], rfl, Or.inl (by rw [hf]; simp),
      Or.inr ⟨s.r, Nat.le_refl _, by show s.r < s.r + 2; omega, hb⟩,
      Or.inr ⟨s.r + 1, by omega, by show s.r + 1 < s.r + 2; omega, hc⟩, fun y hy => by cases hy⟩
  · obtain ⟨_, a, b, c, _, ha, hb, hc, rfl⟩ := step_zero h h0
    exact ⟨by show s.r ≤ s.r + 3; omega, a, b, c, [], rfl,
      Or.inr ⟨s.r, Nat.le_refl _, by show s.r < s.r + 3; omega, ha⟩,
      Or.inr ⟨s.r + 1, by omega, by show s.r + 1 < s.r + 3; omega, hb⟩,
      Or.inr ⟨s.r + 2, by omega, by show s.r + 2 < s.r + 3; omega, hc⟩, fun y hy => by cases hy⟩

theorem known_start (D : Tm) (items : List Tm) : Known D items (start D) := by
  intro y hy i hi
  rcases hy with rfl | hy
  · exact Or.inl (occ_thd D hi)
  · exact Or.inl (Dilemma.occ_of_mem_targs hy hi)

theorem known_step {D : Tm} {items : List Tm} {s s' : St} (hk : Known D items s) (h : rstep items s = some s') :
    Known D items s' := by
  obtain ⟨hr, a, b, c, F, hs', ha, hb, hc, hF⟩ := rstep_sources h
  have src : ∀ y, Src items s s' y → ∀ i, occ i y = true →
      occ i D = true ∨ ∃ k, k < s'.r ∧ ∃ z, items[k]? = some z ∧ occ i z = true := by
    intro y hy i hi
    rcases hy with hy | ⟨k, _, hk2, hz⟩
    · rcases hk y (Or.inr hy) i hi with h1 | ⟨k, hk', z, hz, ho⟩
      · exact Or.inl h1
      · exact Or.inr ⟨k, by omega, z, hz, ho⟩
    · exact Or.inr ⟨k, hk2, y, hz, hi⟩
  intro y hy i hi
  rw [hs'] at hy
  simp only [mk, List.mem_append, List.mem_cons] at hy
  rcases hy with hy | hy | hy | hy | hy
  · rw [hy] at hi; exact src a ha i (occ_thd a hi)
  · exact src a ha i (Dilemma.occ_of_mem_targs hy hi)
  · rw [hy] at hi; exact src c hc i hi
  · rw [hy] at hi
    rcases occ_app.1 hi with h1 | h1
    · exact src b hb i h1
    · exact src c hc i h1
  · exact src y (Or.inl (hF y hy)) i hi

theorem known_run {D : Tm} {items : List Tm} : ∀ (n : Nat) {s s' : St}, Known D items s →
    rrun items n s = some s' → Known D items s'
  | 0, s, s', hk, h => by simp only [rrun, Option.some.injEq] at h; subst h; exact hk
  | n + 1, s, s', hk, h => by
    simp only [rrun] at h
    cases e : rstep items s with
    | none => rw [e] at h; simp at h
    | some s₁ => rw [e] at h; exact known_run n (known_step hk e) h

/-- **The one-way reader.**  Along the run of `ton D items`, every variable in the head or the front occurs in `D`
or in a template item already read. -/
theorem front_known {D : Tm} {items : List Tm} {n : Nat} {s : St} (h : rrun items n (start D) = some s) :
    Known D items s := known_run n (known_start D items) h

/-- **A cross item needs two reads.**  If the head or a front item of a reachable state holds variables `i`, `j`
that occur in no template item but `items[k]`, resp. `items[l]`, and not in `D`, then `k < r` and `l < r`: both
items have been read.  The statement proved is `k < r ∧ l < r`.  (Informal corollary, not proved here: by
`read_iff_low` each read happened at a step with `L ≤ 2`; at one step only if `L ≤ 1` there, `cross_birth`,
else at two.) -/
theorem cross_two_reads {D : Tm} {items : List Tm} {n : Nat} {s : St} (hr : rrun items n (start D) = some s)
    {y : Tm} (hy : y = s.hd ∨ y ∈ s.front) {i j k l : Nat} (hi : occ i y = true) (hj : occ j y = true)
    (hDi : occ i D = false) (hDj : occ j D = false)
    (hki : ∀ m z, items[m]? = some z → occ i z = true → m = k)
    (hlj : ∀ m z, items[m]? = some z → occ j z = true → m = l) : k < s.r ∧ l < s.r := by
  have hk := front_known hr
  constructor
  · rcases hk y hy i hi with h1 | ⟨m, hm, z, hz, ho⟩
    · rw [hDi] at h1; cases h1
    · rw [hki m z hz ho] at hm; exact hm
  · rcases hk y hy j hj with h1 | ⟨m, hm, z, hz, ho⟩
    · rw [hDj] at h1; cases h1
    · rw [hlj m z hz ho] at hm; exact hm

/-! ## Persistence of a pair of variables -/

/-- Two variables together in one item of `t`. -/
def Pair (i j : Nat) (t : Tm) : Prop := ∃ y ∈ targs t, occ i y = true ∧ occ j y = true

/-- **A pair survives a step** unless the first item (the one unfolded) holds both. -/
theorem pair_step {i j : Nat} {t t₁ : Tm} (hs : thdS t = true) (h : tstep t = some t₁) (hp : Pair i j t) :
    Pair i j t₁ ∨ ∃ a, (targs t)[0]? = some a ∧ occ i a = true ∧ occ j a = true := by
  obtain ⟨a, b, c, R, ht⟩ := UnitLaw.three_items hs h
  have hi := (step_items hs ht h).2
  obtain ⟨y, hy, hyi, hyj⟩ := hp
  rw [ht] at hy
  simp only [List.mem_cons] at hy
  rcases hy with hy | hy | hy | hy
  · subst hy; exact Or.inr ⟨y, by rw [ht]; rfl, hyi, hyj⟩
  · subst hy; exact Or.inl ⟨y ⋆ c, by rw [hi]; simp, occ_app.2 (Or.inl hyi), occ_app.2 (Or.inl hyj)⟩
  · subst hy; exact Or.inl ⟨y, by rw [hi]; simp, hyi, hyj⟩
  · exact Or.inl ⟨y, by rw [hi]; simp [hy], hyi, hyj⟩

/-- **Persistence of a pair.**  Two variables together in one item stay together in some item along the run,
unless at some step the first item holds both (and is unfolded: its head becomes the head, its arguments items). -/
theorem pair_run {i j : Nat} : ∀ (n : Nat) {t u : Tm}, trun n t = some u → Pair i j t →
    Pair i j u ∨ ∃ m, m < n ∧ ∃ v a, trun m t = some v ∧ (targs v)[0]? = some a ∧ occ i a = true ∧ occ j a = true
  | 0, t, u, h, hp => by simp only [trun, Option.some.injEq] at h; subst h; exact Or.inl hp
  | n + 1, t, u, h, hp => by
    obtain ⟨v, hv, hs, hst⟩ := TwinLaw.trun_last n h
    rcases pair_run n hv hp with h1 | ⟨m, hm, v', a, hv', ha, hi, hj⟩
    · rcases pair_step hs hst h1 with h2 | ⟨a, ha, hi, hj⟩
      · exact Or.inl h2
      · exact Or.inr ⟨n, by omega, v, a, hv, ha, hi, hj⟩
    · exact Or.inr ⟨m, by omega, v', a, hv', ha, hi, hj⟩

/-- **Unfolding a wrap.**  When the first item is `b ⋆ c`, the step makes `thd b` the head and `c` an item again,
at index `|targs b|`, with the arguments of `b` before it. -/
theorem unfold_wrap {t t₁ b c b' c' : Tm} {R : List Tm} (hs : thdS t = true) (ht : targs t = (b ⋆ c) :: b' :: c' :: R)
    (h : tstep t = some t₁) : thd t₁ = thd b ∧ targs t₁ = targs b ++ c :: c' :: (b' ⋆ c') :: R := by
  obtain ⟨h1, h2⟩ := step_items hs ht h
  exact ⟨h1, by rw [h2]; simp [targs]⟩

/-! ## Instances -/

def y1 : Tm := .x 11
def y2 : Tm := .x 12
def y3 : Tm := .x 13
/-- The template: three fresh variables. -/
def ys : List Tm := [y1, y2, y3]
/-- `C = S (S [·]) S` with the driver variable `x 0` in the hole. -/
def Cs : Tm := .S ⋆ (.S ⋆ .x 0) ⋆ .S
/-- `C2 = S (S [·]) S S`. -/
def C2 : Tm := .S ⋆ (.S ⋆ .x 0) ⋆ .S ⋆ .S
/-- `C3 = S (S (S [·]) S) S`. -/
def C3 : Tm := .S ⋆ (.S ⋆ (.S ⋆ .x 0) ⋆ .S) ⋆ .S
/-- `C5 = S (S S) (S [·])`. -/
def C5 : Tm := .S ⋆ (.S ⋆ .S) ⋆ (.S ⋆ .x 0)

/-- `C`: `L₀ = 2`; one read, at step 1 with `L = 2`; the run ends with `x 0` at the head. -/
theorem C_heights : heights ys 2 (start Cs) = [2, 3, 2] ∧ reads ys 2 (start Cs) = [0, 1, 1] := by decide
theorem C_end : rrun ys 2 (start Cs) = some ⟨.x 0, [.S ⋆ y1, y1 ⋆ (.S ⋆ y1)], 1⟩ := by decide
theorem C_run : trun 2 (ton Cs ys) = some (ton (.x 0) [.S ⋆ y1, y1 ⋆ (.S ⋆ y1), y2, y3]) := by decide

/-- `C2`: `L₀ = 3`; no read; the block ends with closed junk `S S`, `S (S S)` before the untouched template. -/
theorem C2_heights : heights ys 2 (start C2) = [3, 3, 2] ∧ reads ys 2 (start C2) = [0, 0, 0] := by decide
theorem C2_end : rrun ys 2 (start C2) = some ⟨.x 0, [.S ⋆ .S, .S ⋆ (.S ⋆ .S)], 0⟩ := by decide

/-- `C3`: `L₀ = 2`; one read, at step 1 with `L = 2`. -/
theorem C3_heights : heights ys 3 (start C3) = [2, 4, 4, 3] ∧ reads ys 3 (start C3) = [0, 1, 1, 1] := by decide
theorem C3_end : rrun ys 3 (start C3) = some ⟨.x 0, [.S ⋆ y1, y1 ⋆ (.S ⋆ y1), .S ⋆ y1], 1⟩ := by decide

/-- `C5`: `L₀ = 2`; two reads, at steps 1 and 3, both with `L = 2`. -/
theorem C5_heights : heights ys 4 (start C5) = [2, 3, 2, 4, 3] ∧ reads ys 4 (start C5) = [0, 1, 1, 2, 2] := by
  decide
/-- The state before step 4: `y1` (an argument of the unfolded `S x0 y1`) and `y2` (just read) at indices 1, 2. -/
theorem C5_before : rrun ys 3 (start C5) = some ⟨.S, [.x 0, y1, y2, y1 ⋆ (.S ⋆ .x 0 ⋆ y1) ⋆ y2], 2⟩ := by decide
/-- The end: the cross item `y1 y2` at index 1, born at step 4 (`L = 4`, no read) as the wrap `b ⋆ c`. -/
theorem C5_end : rrun ys 4 (start C5) = some ⟨.x 0, [y2, y1 ⋆ y2, y1 ⋆ (.S ⋆ .x 0 ⋆ y1) ⋆ y2], 2⟩ := by decide
theorem C5_cross : occ 11 (y1 ⋆ y2) = true ∧ occ 12 (y1 ⋆ y2) = true := by decide
/-- The reader stops after step 4 (`x 0` at the head); `trun` agrees (`run_tm`). -/
theorem C5_stop : rrun ys 5 (start C5) = none ∧ heights ys 5 (start C5) = [2, 3, 2, 4, 3] ∧
    trun 5 (ton C5 ys) = none := by decide

end FrontHeight
