import Ski.MoveParts
open Term HnfS

/-!
# StallLaw: the stall of the move design as a law (head runs are uniform in the entries); with its escapes

Notes: `notes/UNIV-P4-FEEDBACK.md` §264 (the wall as restated by the reviewer) and §268 (the task).  No script, no
search in the module.  Everything under PROVED is a theorem of Lean; THE WALL and ESCAPES are readings (corrected after review, §270).

GENERIC ENTRIES, HOW THEY ARE MODELLED.  `Tm` is `Term` with variables `x i` added.  A closed term enters as a
constant (`cl`), so the bottom `B` and the visitor `V` are FIXED terms (any terms, not only pure S), and the variables
cannot occur in them.  `tstep`, `thdS`, `trun` are the `S`-rule head step, the head test and the head run of
`ParityStack.runH`, read on `Tm`: a variable at the head, like `K` or `I`, is never contracted, so a generic run stops
at the first term whose head is not `S`.  `gen B V k` is `B` on `[V, x 2, …, x (k + 1)]`: entry `j` is `x j` (entry 1 is
`V`).  A visit `B` on `V :: l` instantiates `x (j + 2) := l[j]` (`ent V l`).  A generic run is a hypothesis
`trun m (gen B V k) = some …`; for a given `B` it can be checked by `rfl` when the run stops (as in `ss_gen`).

PROVED (pure head steps `Hd`, all terms `B`, `V`, `P`, `a`, `Y`, `J0`, all lists long enough: `k ≤ |l|`,
in the corollaries `+ 2`, `+ 3`, `+ 4`):
* (U) `lift`: every generic run of `m` steps is, under EVERY instantiation of the variables, a head run of exactly `m`
  steps between the instances (no side condition: variables are never contracted, so only `S`-headed terms are
  stepped).  `uniform`: `B` on `V :: l`, `k ≤ |l|`, runs exactly `m` steps to the instance of the generic end, followed
  by the entries past `k`.  `arrive`: if the generic end is `x i` on a template `u`, the visit is at entry `i` (of
  that visit) on `u` instantiated, after exactly `m` steps; every term before has head `S` (that is `Hd`).
* (D) `arrival_unique`: from one generic term (so for FIXED `k`; nothing is stated across different `k`, and
  existence of an arrival is not claimed) the step count, the arriving variable and its template are unique
  (`stop_unique`: a generic run stops at its first non-`S` head).  For the instantiated runs the library has
  determinism already: `SelfStop.hd_same` (the term after `m` steps is unique) and `SelfStop.hd_le`.
* (W) the two visits of `MoveParts`, the first `B` on `[V, Y, J0, r…]` (end of `walk_rem`, `J0 = h (B V) Y` there; here
  `J0` is any term) and the second `B` on `V :: v2 P a B V Y r = [V, S P (B V), a (B V), tj …, Y, r…]` (end of
  `junk_unit`, `junk_v2`).  For one generic run of `B` with visitor `V`, at both visits after the SAME `m` steps on the
  same OPEN template `u`, instantiated with each visit's own entries:
  `w3` (entry 3 first): `J0` at the first visit, `a (B V)` at the second.
  `w2` (entry 2 first): `Y` at the first visit, the new handle `S P (B V)` at the second; `w2_take`: if the template has
  at least two entries and `P = un P'`, a second take follows in 5 more steps (`MoveParts.take_unit`): the first
  template entry is handed the newer handle `S P' y0`, every term before it having head `S` (nothing about walks is stated).
  `w1`: if the generic run reaches `V` on a template after `m` steps, both visits do too.  This is a stop only if
  `V`'s head is not `S`; for a pure-S `V` it never is.
  `w45` (the escape entries): entry 4 first gives `tj` at the second visit and `r[0]` at the first; entry 5 first gives
  the kept `Y` at the second visit and `r[1]` at the first.
* `ss_drain_law`: `MoveParts.ss_drain`, the same statement, proved through the law: `ss_between` (11 steps from the
  first visit of `S S` to its second) and `w2` with the generic run `ss_gen` (`S S V x2 x3`, 2 steps, to `x 2` on
  `[x 3, V x2 x3]`).
THE WALL (reading of `w3`, `w2`; the hypothesis is about the GENERIC run, not about the real first visit: a real
visit where `J0` comes up first need not have a generic arrival at `x 3`): a bottom whose generic first arrival is
entry 3 brings `J0` up at the first visit and `a (B V)` up
at the second visit, not a walk with `Y`; a bottom whose first arrival is entry 2 fires the new handle on the same
template (a second take when the input goes on).  The generic first arrival (step count, entry index, open
template) is fixed by `B`, `V`, `k`; up to it the real run agrees for every list of at least `k` entries; after it
the real run depends on the entries.  Of `ss_drain` only the last 2 of the 13 steps are an instance of the law.
WITNESSES (review, kernel `rfl` in a separate file, not in the module): entry 3 first for `B = S (S S)`, `V = S S`
(5 steps); `V` first for `B = S S S`.  For entry 4 or later NO witness is known: `w45` may be vacuous.
LATER (§272–§273): `FirstArrival.w45_vacuous` proves that it IS vacuous: no generic run of `gen B V k` brings entry 4
or later up first, for any `B`, `V`.  The first escape below is thereby closed.
ESCAPES (what the statements leave open, by their hypotheses):
* first arrival at entry 4 or later: `w45` only says what comes up (`tj` or the kept `Y` at the second visit, the rest
  `r` at the first); whether that helps is not studied.  Whether a bottom `B` (pure S, or with inert `K`, `I`) with a
  first arrival at entry 4 or later EXISTS is not said: no example is given.
* everything after the first arrival: the laws stop there.  An arriving entry with head `S` (`S P (B V)`, `tj`, a
  `J0 = h (B V) Y`) goes on running; the theorems say nothing about that.
* generic runs that need more entries than a visit supplies (`k ≤ r.length + 2`, `+ 3`, `+ 4` are hypotheses).
* generic runs in which no entry reaches the head: they diverge, or stop at an `S`-headed term with fewer than three arguments
  (three-way split by hand, not proved), or stop at a constant (`K`, `I`, or a non-`S` head inside `V` or `B`); `uniform` still transfers every
  step of them, `arrive` and the (W) corollaries do not apply.
* `V` is fixed: the law compares two visits with the SAME visitor.  The generic run may depend on `V` (it runs
  through `V` when `V` is at the head with head `S`).
WHAT THIS IS NOT.  No design, no loop, no round, no halt; no claim that the move instruction is impossible: only that
a FIXED bottom with a FIXED visitor meets both visits with the same first arrival.  `a`, `P`, `Y`, `J0`, `r` are
arbitrary.  "At the head" means something only for heads other than `S`.  Nothing about machines or universality.
-/

namespace StallLaw
open ParityStack (Hd)
open SteeredLoop (on)
open SameCopy (over)
open PausedCounter (un)
open MoveParts (nh tj take_unit)
open ParityReader (hdS)

/-- Terms with open entries: the constants of `Term` and the variables `x i`. -/
inductive Tm
  | S | K | I
  | x (i : Nat)
  | app (f a : Tm)
  deriving DecidableEq

/-- A closed term as a term with no variables. -/
def cl : Term → Tm
  | .S => .S
  | .K => .K
  | .I => .I
  | .app f a => .app (cl f) (cl a)

/-- Instantiation of the variables by terms. -/
def inst (e : Nat → Term) : Tm → Term
  | .S => .S
  | .K => .K
  | .I => .I
  | .x i => e i
  | .app f a => inst e f ⬝ inst e a

/-- The head contraction, `S` rule only (`K` and `I` are inert here, as in `Hd`). -/
def tstep : Tm → Option Tm
  | .app f a =>
    match tstep f with
    | some f' => some (.app f' a)
    | none =>
      match f with
      | .app (.app .S y) z => some (.app (.app y a) (.app z a))
      | _ => none
  | _ => none

/-- The head is `S`. -/
def thdS : Tm → Bool
  | .S => true
  | .app f _ => thdS f
  | _ => false

/-- The head run with `n` steps, every term before the end with head `S` (the open form of `runH`). -/
def trun : Nat → Tm → Option Tm
  | 0, t => some t
  | n + 1, t => if thdS t then (tstep t).bind (trun n) else none

/-- `t` applied to a list. -/
def ton (t : Tm) (l : List Tm) : Tm := l.foldl Tm.app t

theorem inst_cl (e : Nat → Term) : ∀ t : Term, inst e (cl t) = t
  | .S => rfl
  | .K => rfl
  | .I => rfl
  | .app f a => by simp only [cl, inst, inst_cl e f, inst_cl e a]

theorem inst_ton (e : Nat → Term) : ∀ (l : List Tm) (t : Tm), inst e (ton t l) = on (inst e t) (l.map (inst e))
  | [], _ => rfl
  | a :: l, t => inst_ton e l (.app t a)

theorem hdS_inst (e : Nat → Term) : ∀ {t : Tm}, thdS t = true → hdS (inst e t) = true
  | .S, _ => rfl
  | .app f _, h => hdS_inst e (t := f) h

theorem step_inst (e : Nat → Term) : ∀ {t : Tm}, thdS t = true → step? (inst e t) = (tstep t).map (inst e)
  | .S, _ => rfl
  | .app f a, h => by
    have ih := step_inst e (t := f) h
    cases hf : tstep f with
    | some f' =>
      rw [hf] at ih
      simp only [inst, tstep, hf, step?, ih, Option.map_some]
    | none =>
      rw [hf] at ih
      match f, h, hf, ih with
      | .S, _, _, _ => rfl
      | .app .S b, _, _, _ => rfl
      | .app (.app .S c) b, _, _, _ => rfl
      | .app (.app (.app g p) q) b, h, hf, ih =>
        simp only [inst] at ih ⊢
        rw [step?.eq_def]; simp only [ih]; rw [tstep, hf]
        · rfl
        · intro y z hyz; cases hyz


/-- (U), the core: an open head run is, under every instantiation, a head run with the same number of steps. -/
theorem lift (e : Nat → Term) : ∀ {m : Nat} {t v : Tm}, trun m t = some v → Hd m (inst e t) (inst e v)
  | 0, t, v, h => by
    simp only [trun, Option.some.injEq] at h
    subst h; exact .refl _
  | m + 1, t, v, h => by
    cases hs : thdS t with
    | false => simp [trun, hs] at h
    | true =>
      cases h1 : tstep t with
      | none => simp [trun, hs, h1] at h
      | some t₁ =>
        simp only [trun, hs, h1, if_true, Option.bind_some] at h
        exact .step (by rw [step_inst e hs, h1]; rfl) (hdS_inst e hs) (lift e h)

/-- The variables `x n, …, x (n + k - 1)`. -/
def xs (n : Nat) : Nat → List Tm
  | 0 => []
  | k + 1 => .x n :: xs (n + 1) k

/-- The generic visit: `B` on `[V, x 2, …, x (k + 1)]` (entry `j` is `x j`; entry 1 is the visitor `V`, a constant). -/
def gen (B V : Term) (k : Nat) : Tm := ton (cl B) (cl V :: xs 2 k)

/-- The instantiation by a visit `B` on `V :: l`: entry `j + 2` is `l[j]` (`S` past the end, unused). -/
def ent (V : Term) (l : List Term) : Nat → Term
  | 0 => .S
  | 1 => V
  | j + 2 => l.getD j .S

theorem map_xs : ∀ (k n : Nat) (l : List Term) (f : Nat → Term), (∀ j, f (n + j) = l.getD j .S) → k ≤ l.length →
    (xs n k).map (inst f) = l.take k
  | 0, _, _, _, _, _ => rfl
  | _ + 1, _, [], _, _, hk => absurd hk (by simp)
  | k + 1, n, y :: l, f, hf, hk => by
    have h0 : inst f (.x n) = y := hf 0
    have h1 : ∀ j, f (n + 1 + j) = l.getD j .S := fun j => by
      rw [Nat.add_assoc, Nat.add_comm 1 j]; exact hf (j + 1)
    simp only [xs, List.map_cons, h0, List.take_succ_cons,
      map_xs k (n + 1) l f h1 (Nat.le_of_succ_le_succ hk)]

theorem inst_gen (B V : Term) {k : Nat} {l : List Term} (hk : k ≤ l.length) :
    on (inst (ent V l) (gen B V k)) (l.drop k) = on B (V :: l) := by
  have hx : (xs 2 k).map (inst (ent V l)) = l.take k :=
    map_xs k 2 l (ent V l) (fun j => by rw [Nat.add_comm]; rfl) hk
  simp only [gen, inst_ton, inst_cl, List.map_cons, hx]
  show on (on (B ⬝ V) (l.take k)) (l.drop k) = on (B ⬝ V) l
  show List.foldl Term.app (List.foldl Term.app (B ⬝ V) (l.take k)) (l.drop k) = List.foldl Term.app (B ⬝ V) l
  rw [← List.foldl_append, List.take_append_drop]

/-- (U) UNIFORMITY.  If `B` on `[V, x 2, …, x (k + 1)]` runs `m` steps to `v`, then `B` on `V :: l` runs exactly `m`
steps to `v` with `x (j + 2) := l[j]`, followed by the entries past `k`. -/
theorem uniform {B V : Term} {k m : Nat} {v : Tm} (hg : trun m (gen B V k) = some v) (l : List Term)
    (hk : k ≤ l.length) : Hd m (on B (V :: l)) (on (inst (ent V l) v) (l.drop k)) := by
  have h := (lift (ent V l) hg).apps (l.drop k)
  rwa [show (l.drop k).foldl Term.app (inst (ent V l) (gen B V k)) = on B (V :: l) from inst_gen B V hk] at h

/-- (U) for an ARRIVAL: the generic run ends with the entry `x i` at the head on the template `u`. -/
theorem arrive {B V : Term} {k m i : Nat} {u : List Tm} (hg : trun m (gen B V k) = some (ton (.x i) u))
    (l : List Term) (hk : k ≤ l.length) :
    Hd m (on B (V :: l)) (on (ent V l i) (u.map (inst (ent V l)) ++ l.drop k)) := by
  have h := uniform hg l hk
  rw [inst_ton] at h
  show Hd m _ (List.foldl Term.app (ent V l i) (u.map (inst (ent V l)) ++ l.drop k))
  rwa [List.foldl_append]

/-! ## (D) The first arrival is unique -/

/-- The head term of the spine. -/
def thd : Tm → Tm
  | .app f _ => thd f
  | t => t
/-- The arguments of the spine. -/
def targs : Tm → List Tm
  | .app f a => targs f ++ [a]
  | _ => []

theorem thd_ton : ∀ (u : List Tm) (t : Tm), thd (ton t u) = thd t
  | [], _ => rfl
  | a :: u, t => (thd_ton u (.app t a)).trans rfl
theorem targs_ton : ∀ (u : List Tm) (t : Tm), targs (ton t u) = targs t ++ u
  | [], _ => (List.append_nil _).symm
  | a :: u, t => by
    show targs (ton (.app t a) u) = _
    rw [targs_ton u (.app t a)]
    simp only [targs, List.append_assoc, List.singleton_append]

theorem thdS_ton_x (i : Nat) (u : List Tm) : thdS (ton (.x i) u) = false := by
  have : ∀ t : Tm, thdS t = thdS (thd t) := by
    intro t; induction t with
    | app f _ ih => exact ih
    | _ => rfl
  rw [this, thd_ton]; rfl

/-- An open term with a variable at the head determines the variable and the template. -/
theorem ton_x_inj {i j : Nat} {u w : List Tm} (h : ton (.x i) u = ton (.x j) w) : i = j ∧ u = w := by
  have h1 := congrArg thd h
  have h2 := congrArg targs h
  rw [thd_ton, thd_ton] at h1
  rw [targs_ton, targs_ton] at h2
  injection h1 with h1
  exact ⟨h1, by simpa [targs] using h2⟩

/-- A generic run stops at the first term whose head is not `S`: its length and its end are unique. -/
theorem stop_unique : ∀ {m m' : Nat} {t v v' : Tm}, trun m t = some v → thdS v = false →
    trun m' t = some v' → thdS v' = false → m = m' ∧ v = v'
  | 0, 0, t, v, v', h, _, h', _ => by
    simp only [trun, Option.some.injEq] at h h'; exact ⟨rfl, h.symm.trans h'⟩
  | 0, m' + 1, t, v, v', h, hv, h', _ => by
    simp only [trun, Option.some.injEq] at h; subst h; simp [trun, hv] at h'
  | m + 1, 0, t, v, v', h, _, h', hv' => by
    simp only [trun, Option.some.injEq] at h'; subst h'; simp [trun, hv'] at h
  | m + 1, m' + 1, t, v, v', h, hv, h', hv' => by
    cases hs : thdS t with
    | false => simp [trun, hs] at h
    | true =>
      cases h1 : tstep t with
      | none => simp [trun, hs, h1] at h
      | some t₁ =>
        simp only [trun, hs, h1, if_true, Option.bind_some] at h h'
        obtain ⟨e1, e2⟩ := stop_unique h hv h' hv'
        exact ⟨by rw [e1], e2⟩

/-- (D) THE FIRST ARRIVAL IS UNIQUE: from one generic visit, the step count, the arriving entry and its template are
determined.  (For the instantiated run: `SelfStop.hd_same`, `SelfStop.hd_le`.) -/
theorem arrival_unique {t : Tm} {m m' i j : Nat} {u w : List Tm} (h : trun m t = some (ton (.x i) u))
    (h' : trun m' t = some (ton (.x j) w)) : m = m' ∧ i = j ∧ u = w := by
  obtain ⟨e1, e2⟩ := stop_unique h (thdS_ton_x i u) h' (thdS_ton_x j w)
  exact ⟨e1, ton_x_inj e2⟩

/-! ## (W) The wall: the two visits of `MoveParts` -/

/-- The entries of `B` after `V` at the second visit (the end of `MoveParts.junk_unit`). -/
def v2 (P a B V Y : Term) (r : List Term) : List Term :=
  nh P (B ⬝ V) :: a ⬝ (B ⬝ V) :: tj P (B ⬝ V) (a ⬝ (B ⬝ V)) :: Y :: r

theorem junk_v2 (P a B V Y : Term) (r : List Term) : Hd 5 (on (S ⬝ un P ⬝ a ⬝ (B ⬝ V) ⬝ Y) r)
    (on B (V :: v2 P a B V Y r)) := MoveParts.junk_unit P a B V Y r

/-- (W3) FIRST ARRIVAL AT ENTRY 3.  At the first visit (`[V, Y, J0, r…]`) `J0` comes up; at the second visit the
entry `a (B V)` comes up, after the same `m` steps, on the same template. -/
theorem w3 {B V : Term} {k m : Nat} {u : List Tm} (hg : trun m (gen B V k) = some (ton (.x 3) u)) :
    (∀ (Y J0 : Term) (r : List Term), k ≤ r.length + 2 →
      Hd m (on B (V :: Y :: J0 :: r)) (on J0 (u.map (inst (ent V (Y :: J0 :: r))) ++ (Y :: J0 :: r).drop k))) ∧
    (∀ (P a Y : Term) (r : List Term), k ≤ r.length + 4 →
      Hd m (on B (V :: v2 P a B V Y r))
        (on (a ⬝ (B ⬝ V)) (u.map (inst (ent V (v2 P a B V Y r))) ++ (v2 P a B V Y r).drop k))) :=
  ⟨fun Y J0 r hk => arrive hg (Y :: J0 :: r) (by simpa using hk),
   fun P a Y r hk => arrive hg (v2 P a B V Y r) (by simpa [v2] using hk)⟩

/-- (W2) FIRST ARRIVAL AT ENTRY 2.  At the first visit `Y` comes up; at the second visit the new handle
`S P (B V)` comes up, after the same `m` steps, on the same template. -/
theorem w2 {B V : Term} {k m : Nat} {u : List Tm} (hg : trun m (gen B V k) = some (ton (.x 2) u)) :
    (∀ (Y J0 : Term) (r : List Term), k ≤ r.length + 2 →
      Hd m (on B (V :: Y :: J0 :: r)) (on Y (u.map (inst (ent V (Y :: J0 :: r))) ++ (Y :: J0 :: r).drop k))) ∧
    (∀ (P a Y : Term) (r : List Term), k ≤ r.length + 4 →
      Hd m (on B (V :: v2 P a B V Y r))
        (on (nh P (B ⬝ V)) (u.map (inst (ent V (v2 P a B V Y r))) ++ (v2 P a B V Y r).drop k))) :=
  ⟨fun Y J0 r hk => arrive hg (Y :: J0 :: r) (by simpa using hk),
   fun P a Y r hk => arrive hg (v2 P a B V Y r) (by simpa [v2] using hk)⟩

/-- (W2, the take) If moreover the template has at least two entries and the rest of the input is a unit `un P'`,
a second take follows in 5 more steps: the first template entry is the take's visitor and gets the newer handle. -/
theorem w2_take {B V : Term} {k m : Nat} {u0 u1 : Tm} {u : List Tm}
    (hg : trun m (gen B V k) = some (ton (.x 2) (u0 :: u1 :: u))) (P' a Y : Term) (r : List Term)
    (hk : k ≤ r.length + 4) :
    let l := v2 (un P') a B V Y r
    let y0 := inst (ent V l) u0
    Hd (m + 5) (on B (V :: l))
      (on y0 (nh P' y0 :: B ⬝ V ⬝ y0 :: tj P' y0 (B ⬝ V ⬝ y0) :: inst (ent V l) u1 ::
        (u.map (inst (ent V l)) ++ l.drop k))) := by
  intro l y0
  have h1 := (w2 hg).2 (un P') a Y r hk
  have h2 := over (take_unit P' (B ⬝ V) y0 (inst (ent V l) u1)) (u.map (inst (ent V l)) ++ l.drop k)
  exact h1.trans h2

/-- (W1) THE VISITOR FIRST: the generic run ends with `V` at the head; then so do both visits, after the same `m`
steps, on the same template. -/
theorem w1 {B V : Term} {k m : Nat} {u : List Tm} (hg : trun m (gen B V k) = some (ton (cl V) u)) :
    (∀ (Y J0 : Term) (r : List Term), k ≤ r.length + 2 →
      Hd m (on B (V :: Y :: J0 :: r)) (on V (u.map (inst (ent V (Y :: J0 :: r))) ++ (Y :: J0 :: r).drop k))) ∧
    (∀ (P a Y : Term) (r : List Term), k ≤ r.length + 4 →
      Hd m (on B (V :: v2 P a B V Y r))
        (on V (u.map (inst (ent V (v2 P a B V Y r))) ++ (v2 P a B V Y r).drop k))) := by
  have key : ∀ l : List Term, k ≤ l.length →
      Hd m (on B (V :: l)) (on V (u.map (inst (ent V l)) ++ l.drop k)) := fun l hk => by
    have h := uniform hg l hk
    rw [inst_ton, inst_cl] at h
    show Hd m _ (List.foldl Term.app V (u.map (inst (ent V l)) ++ l.drop k))
    rwa [List.foldl_append]
  exact ⟨fun Y J0 r hk => key _ (by simpa using hk), fun P a Y r hk => key _ (by simpa [v2] using hk)⟩

/-- ESCAPE, entries 4 and 5: at the second visit entry 4 is the take's junk `tj` and entry 5 is the kept `Y`; at the first
visit they are the first two entries of the rest `r`. -/
theorem w45 {B V : Term} {k m : Nat} {u : List Tm} :
    (trun m (gen B V k) = some (ton (.x 4) u) → ∀ (P a Y : Term) (r : List Term), k ≤ r.length + 4 →
      Hd m (on B (V :: v2 P a B V Y r))
        (on (tj P (B ⬝ V) (a ⬝ (B ⬝ V))) (u.map (inst (ent V (v2 P a B V Y r))) ++ (v2 P a B V Y r).drop k))) ∧
    (trun m (gen B V k) = some (ton (.x 5) u) → ∀ (P a Y : Term) (r : List Term), k ≤ r.length + 4 →
      Hd m (on B (V :: v2 P a B V Y r))
        (on Y (u.map (inst (ent V (v2 P a B V Y r))) ++ (v2 P a B V Y r).drop k))) ∧
    (trun m (gen B V k) = some (ton (.x 4) u) → ∀ (Y J0 r0 : Term) (r : List Term), k ≤ r.length + 3 →
      Hd m (on B (V :: Y :: J0 :: r0 :: r))
        (on r0 (u.map (inst (ent V (Y :: J0 :: r0 :: r))) ++ (Y :: J0 :: r0 :: r).drop k))) ∧
    (trun m (gen B V k) = some (ton (.x 5) u) → ∀ (Y J0 r0 r1 : Term) (r : List Term), k ≤ r.length + 4 →
      Hd m (on B (V :: Y :: J0 :: r0 :: r1 :: r))
        (on r1 (u.map (inst (ent V (Y :: J0 :: r0 :: r1 :: r))) ++ (Y :: J0 :: r0 :: r1 :: r).drop k))) :=
  ⟨fun hg P a Y r hk => arrive hg (v2 P a B V Y r) (by simpa [v2] using hk),
   fun hg P a Y r hk => arrive hg (v2 P a B V Y r) (by simpa [v2] using hk),
   fun hg Y J0 r0 r hk => arrive hg _ (by simpa using hk),
   fun hg Y J0 r0 r1 r hk => arrive hg _ (by simpa using hk)⟩


/-! ## `MoveParts.ss_drain` is the case `B = S S` of (W2) -/

/-- The generic run of the bottom `S S`, for every visitor `V`: entry 2 arrives after 2 steps on `[x 3, V x 2 x 3]`. -/
theorem ss_gen (V : Term) : trun 2 (gen (S ⬝ S) V 2) = some (ton (.x 2) [.x 3, .app (.app (cl V) (.x 2)) (.x 3)]) := rfl

/-- From the first visit of `S S` (kept `Y = S cc T`) to its second visit: 11 steps. -/
theorem ss_between (P a V T : Term) (r : List Term) :
    let B := S ⬝ S
    let Y := S ⬝ KeepWalk.cc ⬝ T
    let J0 := S ⬝ un P ⬝ a ⬝ (B ⬝ V) ⬝ Y
    Hd 11 (on B (V :: Y :: J0 :: r))
      (on B (V :: v2 P a B V Y (T ⬝ J0 :: V ⬝ Y ⬝ J0 :: T ⬝ J0 ⬝ (J0 ⬝ (T ⬝ J0)) ⬝ (V ⬝ Y ⬝ J0) :: r))) := by
  intro B Y J0
  exact over (l := []) (.of_runH rfl) r

/-- `MoveParts.ss_drain`, the same statement, now proved through the law: 11 steps to the second visit, then (W2)
with the generic run `ss_gen` (2 steps). -/
theorem ss_drain_law (P a V T : Term) (r : List Term) :
    let B := S ⬝ S
    let Y := S ⬝ KeepWalk.cc ⬝ T
    let J0 := S ⬝ un P ⬝ a ⬝ (B ⬝ V) ⬝ Y
    let h' := nh P (B ⬝ V)
    Hd 13 (on B (V :: Y :: J0 :: r))
      (on h' (a ⬝ (B ⬝ V) :: V ⬝ h' ⬝ (a ⬝ (B ⬝ V)) :: tj P (B ⬝ V) (a ⬝ (B ⬝ V)) :: Y :: T ⬝ J0 :: V ⬝ Y ⬝ J0 ::
        T ⬝ J0 ⬝ (J0 ⬝ (T ⬝ J0)) ⬝ (V ⬝ Y ⬝ J0) :: r)) := by
  intro B Y J0 h'
  have h1 := ss_between P a V T r
  have h2 := (w2 (ss_gen V)).2 P a Y (T ⬝ J0 :: V ⬝ Y ⬝ J0 :: T ⬝ J0 ⬝ (J0 ⬝ (T ⬝ J0)) ⬝ (V ⬝ Y ⬝ J0) :: r)
    (by simp)
  have h3 := h1.trans h2
  simp only [List.map, inst, inst_cl] at h3
  exact h3

end StallLaw

