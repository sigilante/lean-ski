import Ski.MultiCert
import Ski.LinearCerts
open Term

/-!
# OrbitAlg: the syntax of certified orbits and its compositional soundness

`MultiCert` certifies a head run by a counter (`ctx`, `base`), a cyclic list of phases and a transient.  This
module reads such a certificate as a WORD of generators and proves that the operations below map passing
certificates to passing certificates, with the stated effect on `steps`, `nAt`, `drift` and cycle length.

SYNTAX.
* `Entry`: what a frame must reach and what the phase law then runs: `top`, `cY` and the block (`blockLen`,
  `zn`, `push`).  `entry p` reads it off a phase.
* `Ctr`: a counter (`ctx`, `base`).  `Gen`: a GENERATOR, a phase `ph` with the entry `exit` its frame goes
  into.  `gOk K p e` (`Gen.ok`) is `MCert.phaseOk`'s four tests for one generator (`phaseOk_eq`, by `rfl`).
* Words: `linked w e` (each exit is the next generator's entry, the last is `e`); `closed w` (nonempty and the
  last exit is the first entry: a cyclic composition); `comp K w trLen n0 z0`, the certificate of a word.
* Operators on certificates: `seq c d` (the phases of `c`, then those of `d`), `pow c k` (the phase list
  repeated `k` times: one cycle of `pow c k` is `k` cycles of `c`), `conj c j` (the same cycle read from phase
  `j`; the transient becomes the first `j` phases of `c`'s run).  Spines: `checkPath_append`.

PROVED (generic, all certificates, all terms).
* Factorization.  `check_iff`: `check c t` iff `0 < len`, the chain of generators closes (`chainOk`), and the
  transient test `tr` passes.  `factor`: `comp (ctrOf c) (gensOf c) … = c`; `check_factor`: `check c t` iff
  `gensOf c` is closed, every generator passes, and `tr c t`.  `check_comp` (converse): a closed word of
  passing generators with a passing transient is a passing certificate (`endless_comp`).  `roundGen_ok`: a
  checked `RoundCert` gives a passing, self-closed generator, and `ofRound_comp`: `ofRound c` is its word.
* Splitting and cycles.  `cnt_split`, `lenK_split`; `nAt_eq` (`nAt r = cnt 0 r n0`), `steps_eq`
  (`steps r = trLen + lenK 0 r n0`); `cnt_cycles` (`k` cycles move the parameter by `k * drift`),
  `lenK_cycles`, `nAt_cycles`, `steps_cycles`; `cycles`: the head-run law of `k` cycles at once, for every
  `n`, `Z`, `rs`.  `cnt_congr`, `lenK_congr`: `cnt` and `lenK` read only the phases they pass (`Window`).
* Sequencing.  `check_seq`: `c` passes for `t`, `d` passes its phase tests over the same counter, and `d`'s
  first entry is `c`'s; then `seq c d` passes for `t`.  `drift_seq` (drift is additive), `cycLen_seq` (cycle
  length is `c`'s cycle from `n` plus `d`'s from `cnt 0 len n`), `cycle_seq` (the head-run law: `c`'s cycle
  then `d`'s, on the common round state).
* Period multiplication ("renormalisation" only in the weak sense: the run is unchanged, only the cycle
  boundaries are relabelled).  `ph_pow`: every phase index reads the same phase; hence `check_pow` (`pow c k` passes iff
  `c` does, `k ≥ 1`), `nAt_pow`, `steps_pow`, `stateAt_pow` (the same run), `drift_pow` (drift times `k`),
  `cycLen_pow` (one cycle is `k` cycles of `c`), `nAt_pow_cycles`, `steps_pow_cycles` (cycle `j` of `pow c k`
  is cycle `k * j` of `c`, at parameter `n0 + j * (k * drift)`).
* Conjugation.  `check_conj`: if `c` passes for `t`, `conj c j` passes for `t`, for every `j`;
  `nAt_conj`, `steps_conj` (round `r` of `conj c j` is round `r + j` of `c`), `drift_conj` (the drift is
  unchanged: `cnt_cycle_from`, a full cycle from any phase moves the parameter by `drift`).  The transient
  check uses `peel_on` (`peel v (on v l) = some l`) and `runH_of_Hd`.
* Spines.  `follow_append`, `checkPath_append`; `sound_append`: a path `p` to a node `u` of `t` and a passing
  `checkPath` along `q` from `u` give `MultiCert.sound` for `t` along `p ++ q`.

INSTANCES.  Spine 21 of `MultiCert` (`c21`, `t21`): `gens21` (closed, both generators pass), `check_pow21`,
`check_seq21'`, `check_conj21'` (each by `decide +kernel`, from scratch) and the same three from the generic
theorems; `drift_pow21` (`= 2`).  `roundGen_ex`: `RoundCert.Ex.cex` is a passing self-closed generator.
`split00`: the path of `LinearCerts` sample 0 split as `[(7, 1)] ++ [(4, 0), (2, 1)]`.

NOT CLAIMED.  Only per-certificate and per-term statements.  Nothing about a census class (PERIODIC, LINEAR or
any other) as a whole, nor that every non-normalizing term, or every bouncer, has a certificate in this syntax;
nothing about universality, or about decidability of normalization, firing or of any composition question.
The operators are sufficient constructions: the converse of `check_conj` (recovering `c` from `conj c j`) and
of `check_seq` are not stated.  "Fusing `k` cycles into ONE phase" is not an operator here: a phase's step
count is `frameLen + blockLen * (n + ga)`, and `k` cycles have `k` parameter-dependent block runs, so `pow`
repeats the phase list instead.  The counter-step conjugation `ctx ↦ ctx^k` is not given.
-/

namespace OrbitAlg
open ParityStack (Hd runH)
open SteeredLoop (on)
open StallLaw (Tm cl inst trun ton)
open RoundCert (peel)
open MultiCert (Phase MCert check)
open SpineLift (follow checkPath)

/-! ## List helpers -/

theorem getD_app_lt {α : Type} (d : α) : ∀ (l l' : List α) (j : Nat), j < l.length → (l ++ l').getD j d = l.getD j d
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, _, 0, _ => rfl
  | a :: l, l', j + 1, h => by
    rw [List.cons_append, List.getD_cons_succ, List.getD_cons_succ]
    exact getD_app_lt d l l' j (Nat.lt_of_succ_lt_succ h)

theorem getD_app_add {α : Type} (d : α) : ∀ (l l' : List α) (j : Nat), (l ++ l').getD (l.length + j) d = l'.getD j d
  | [], l', j => by rw [List.nil_append, List.length_nil, Nat.zero_add]
  | a :: l, l', j => by
    rw [List.cons_append, List.length_cons, show l.length + 1 + j = (l.length + j) + 1 by omega, List.getD_cons_succ]
    exact getD_app_add d l l' j

/-- `k` copies of a list. -/
def rep {α : Type} : Nat → List α → List α
  | 0, _ => []
  | k + 1, l => l ++ rep k l

theorem length_rep {α : Type} (l : List α) : ∀ k, (rep k l).length = k * l.length
  | 0 => by rw [rep, List.length_nil, Nat.zero_mul]
  | k + 1 => by rw [rep, List.length_append, length_rep l k, Nat.succ_mul, Nat.add_comm]

theorem getD_rep {α : Type} (d : α) (l : List α) : ∀ (k j : Nat), j < k * l.length → (rep k l).getD j d = l.getD (j % l.length) d
  | 0, j, h => by rw [Nat.zero_mul] at h; exact absurd h (Nat.not_lt_zero _)
  | k + 1, j, h => by
    rw [rep]
    by_cases hj : j < l.length
    · rw [getD_app_lt d l _ j hj, Nat.mod_eq_of_lt hj]
    · have hj' : j = l.length + (j - l.length) := by omega
      rw [Nat.succ_mul] at h
      rw [hj', getD_app_add, getD_rep d l k (j - l.length) (by omega), Nat.add_mod_left]

/-! ## Generators -/

/-- The ENTRY interface of a phase: what the previous phase's frame must reach (the template `top`, the counter
offset `cY`) and what the phase law then runs (the block `blockLen`, `zn`, `push`). -/
structure Entry where
  top : Tm
  blockLen : Nat
  zn : Tm
  push : List Tm
  cY : Nat
  deriving DecidableEq

/-- The entry of a phase. -/
def entry (p : Phase) : Entry := ⟨p.top, p.blockLen, p.zn, p.push, p.cY⟩

/-- A phase with the given entry and an empty frame (only its entry fields are ever read). -/
def Entry.stub (e : Entry) : Phase :=
  { top := e.top, blockLen := e.blockLen, zn := e.zn, push := e.push, frameLen := 0, cY := e.cY, ga := 0,
    yb := 0, fz := .S, fpush := [] }

/-- A counter: the context (every variable is the hole) and the base. -/
structure Ctr where
  ctx : Tm
  base : Term

/-- The counter as a certificate with no phases (used only to read `rc`, `frameStart`, `frameEnd`). -/
def Ctr.bare (K : Ctr) : MCert := ⟨K.ctx, K.base, [], 0, 0, .S⟩

/-- The counter of a certificate. -/
def ctrOf (c : MCert) : Ctr := ⟨c.ctx, c.base⟩

/-- The tests of one GENERATOR: phase `p` over the counter `K` (its block), with its frame exiting into the
entry `e`; `frameLen ≥ 1`; `cY` of the entry at most `yb`.  These are `MCert.phaseOk`'s four tests. -/
def gOk (K : Ctr) (p : Phase) (e : Entry) : Bool :=
  decide (trun p.blockLen (K.bare.rc p).blockStart = some (K.bare.rc p).blockEnd) &&
  decide (trun p.frameLen (K.bare.frameStart p) = some (K.bare.frameEnd p e.stub)) &&
  decide (0 < p.frameLen) &&
  decide (e.cY ≤ p.yb)

/-- `phaseOk` is the generator test of phase `i` exiting into the entry of phase `i + 1`. -/
theorem phaseOk_eq (c : MCert) (i : Nat) : c.phaseOk i = gOk (ctrOf c) (c.ph i) (entry (c.ph (i + 1))) := rfl

/-- A generator: a phase with the entry its frame exits into. -/
structure Gen where
  ph : Phase
  exit : Entry

/-- The generator passes its tests over `K`. -/
def Gen.ok (K : Ctr) (g : Gen) : Bool := gOk K g.ph g.exit

/-- The first entry of a phase list, `e` if it is empty. -/
def entryOr : List Phase → Entry → Entry
  | [], e => e
  | p :: _, _ => entry p

theorem entryOr_append (e : Entry) : ∀ (ps qs : List Phase), entryOr (ps ++ qs) e = entryOr ps (entryOr qs e)
  | [], _ => rfl
  | _ :: _, _ => rfl

/-- Words of generators link: each exit is the next generator's entry, the last exit is `e`. -/
def linked : List Gen → Entry → Bool
  | [], _ => true
  | g :: w, e => decide (g.exit = entryOr (w.map Gen.ph) e) && linked w e

/-- A word is CLOSED (a cyclic composition): nonempty, linked, the last exit the first entry. -/
def closed : List Gen → Bool
  | [] => false
  | g :: w => linked (g :: w) (entry g.ph)

/-- The cyclic composition of a word over the counter `K`, with a transient. -/
def comp (K : Ctr) (w : List Gen) (trLen n0 : Nat) (z0 : Term) : MCert := ⟨K.ctx, K.base, w.map Gen.ph, trLen, n0, z0⟩

/-- The factorization of a phase list into generators: each exit is read off the next phase, the last is `e`. -/
def gens : List Phase → Entry → List Gen
  | [], _ => []
  | p :: ps, e => ⟨p, entryOr ps e⟩ :: gens ps e

/-- The chain test: every phase passes as a generator into the next entry, the last into `e`. -/
def chainOk (K : Ctr) : List Phase → Entry → Bool
  | [], _ => true
  | p :: ps, e => gOk K p (entryOr ps e) && chainOk K ps e

theorem chainOk_append (K : Ctr) (e : Entry) : ∀ (ps qs : List Phase),
    chainOk K (ps ++ qs) e = (chainOk K ps (entryOr qs e) && chainOk K qs e)
  | [], qs => by rw [List.nil_append, chainOk, Bool.true_and]
  | p :: ps, qs => by
    rw [List.cons_append, chainOk, chainOk, chainOk_append K e ps qs, entryOr_append, Bool.and_assoc]

theorem map_gens (e : Entry) : ∀ ps : List Phase, (gens ps e).map Gen.ph = ps
  | [] => rfl
  | p :: ps => by rw [gens, List.map_cons, map_gens e ps]

theorem length_gens (e : Entry) (ps : List Phase) : (gens ps e).length = ps.length := by
  rw [← List.length_map (f := Gen.ph), map_gens]

theorem linked_gens (e : Entry) : ∀ ps : List Phase, linked (gens ps e) e = true
  | [] => rfl
  | p :: ps => by
    rw [gens, linked, map_gens, linked_gens e ps, Bool.and_true]
    exact decide_eq_true rfl

theorem chainOk_gens (K : Ctr) (e : Entry) : ∀ ps : List Phase, chainOk K ps e = (gens ps e).all (Gen.ok K)
  | [] => rfl
  | p :: ps => by rw [chainOk, gens, List.all_cons, chainOk_gens K e ps]; rfl

theorem chainOk_of_linked (K : Ctr) : ∀ (w : List Gen) (e : Entry), linked w e = true →
    chainOk K (w.map Gen.ph) e = w.all (Gen.ok K)
  | [], _, _ => rfl
  | g :: w, e, h => by
    rw [linked, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [List.map_cons, chainOk, List.all_cons, chainOk_of_linked K w e h.2, Gen.ok, h.1]

/-- The chain test, indexed. -/
theorem chainOk_iff (K : Ctr) : ∀ (ps : List Phase) (e : Entry), chainOk K ps e = true ↔
    ∀ i, i < ps.length → gOk K (ps.getD i default) (entryOr (ps.drop (i + 1)) e) = true
  | [], e => ⟨fun _ i h => absurd h (Nat.not_lt_zero i), fun _ => rfl⟩
  | p :: ps, e => by
    rw [chainOk, Bool.and_eq_true, chainOk_iff K ps e]
    constructor
    · intro ⟨h0, h⟩ i hi
      cases i with
      | zero => exact h0
      | succ i =>
        rw [List.getD_cons_succ, List.drop_succ_cons]
        exact h i (Nat.lt_of_succ_lt_succ hi)
    · intro h
      refine ⟨h 0 (Nat.succ_pos _), fun i hi => ?_⟩
      have := h (i + 1) (Nat.succ_lt_succ hi)
      rw [List.getD_cons_succ, List.drop_succ_cons] at this
      exact this

theorem entryOr_drop_lt (e : Entry) : ∀ (ps : List Phase) (j : Nat), j < ps.length →
    entryOr (ps.drop j) e = entry (ps.getD j default)
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: ps, j + 1, h => by
    rw [List.drop_succ_cons, List.getD_cons_succ]
    exact entryOr_drop_lt e ps j (Nat.lt_of_succ_lt_succ h)

theorem entryOr_drop_ge (e : Entry) : ∀ (ps : List Phase) (j : Nat), ps.length ≤ j → entryOr (ps.drop j) e = e
  | [], _, _ => by rw [List.drop_nil]; rfl
  | _ :: _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: ps, j + 1, h => by
    rw [List.drop_succ_cons]
    exact entryOr_drop_ge e ps j (Nat.le_of_succ_le_succ h)

/-! ## Factorization: every `MCert` is a cyclic composition of generators -/

section factor
variable (c : MCert)

theorem ph_lt {i : Nat} (h : i < c.len) : c.ph i = c.phases.getD i default := by
  simp only [MCert.ph, Nat.mod_eq_of_lt h]

theorem ph_len : c.ph c.len = c.ph 0 := by
  simp only [MCert.ph, Nat.mod_self, Nat.zero_mod]

/-- The transient test of `check`. -/
def tr (t : Term) : Bool := ((runH c.trLen t).bind (peel (c.R 0 c.n0 c.z0 []))).isSome

theorem allOk_iff :
    (List.range c.len).all c.phaseOk = true ↔ chainOk (ctrOf c) c.phases (entry (c.ph 0)) = true := by
  rw [chainOk_iff, List.all_eq_true]
  have key : ∀ i, i < c.len → c.phaseOk i =
      gOk (ctrOf c) (c.phases.getD i default) (entryOr (c.phases.drop (i + 1)) (entry (c.ph 0))) := by
    intro i hi
    rw [phaseOk_eq, ph_lt c hi]
    by_cases h1 : i + 1 < c.len
    · rw [entryOr_drop_lt _ _ _ h1, ph_lt c h1]
    · have e1 : i + 1 = c.len := by omega
      rw [entryOr_drop_ge _ _ _ (by show c.len ≤ i + 1; omega), e1, ph_len]
  constructor
  · intro hall i hi
    rw [← key i hi]; exact hall i (List.mem_range.2 hi)
  · intro hall i hi
    have hi' := List.mem_range.1 hi
    rw [key i hi']; exact hall i hi'

/-- **The checker, factored**: `check` is "nonempty, the chain of generators closes, the transient". -/
theorem check_iff (t : Term) :
    check c t = true ↔ 0 < c.len ∧ chainOk (ctrOf c) c.phases (entry (c.ph 0)) = true ∧ tr c t = true := by
  show (decide (0 < c.len) && (List.range c.len).all c.phaseOk && tr c t) = true ↔ _
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro ⟨⟨h0, h1⟩, h2⟩; exact ⟨h0, (allOk_iff c).1 h1, h2⟩
  · intro ⟨h0, h1, h2⟩; exact ⟨⟨h0, (allOk_iff c).2 h1⟩, h2⟩

/-- The generators of a certificate: phase `i` exiting into the entry of phase `i + 1` (cyclically). -/
def gensOf : List Gen := gens c.phases (entry (c.ph 0))

/-- **Factorization** (syntactic round trip: recovering the phases from the generator word is lossless; the
    content is `check_iff` and `check_comp`). -/
theorem factor : comp (ctrOf c) (gensOf c) c.trLen c.n0 c.z0 = c := by
  simp only [comp, gensOf, map_gens]; rfl

theorem closed_gensOf (h : 0 < c.len) : closed (gensOf c) = true := by
  obtain ⟨ctx, base, phases, trLen, n0, z0⟩ := c
  cases phases with
  | nil => exact absurd h (Nat.lt_irrefl 0)
  | cons p ps =>
    show linked (gens (p :: ps) _) (entry p) = true
    have : MCert.ph ⟨ctx, base, p :: ps, trLen, n0, z0⟩ 0 = p := by simp [MCert.ph]
    rw [this]; exact linked_gens _ _

/-- **Factorization, tests**: a certificate passes iff its generator word is closed, every generator passes,
and the transient passes. -/
theorem check_factor (t : Term) :
    check c t = true ↔ closed (gensOf c) = true ∧ (gensOf c).all (Gen.ok (ctrOf c)) = true ∧ tr c t = true := by
  rw [check_iff, chainOk_gens]
  constructor
  · intro ⟨h0, h1, h2⟩; exact ⟨closed_gensOf c h0, h1, h2⟩
  · intro ⟨h0, h1, h2⟩
    refine ⟨?_, h1, h2⟩
    cases hp : c.phases with
    | nil => simp only [gensOf, hp, gens, closed] at h0; cases h0
    | cons p ps => show 0 < c.phases.length; rw [hp]; exact Nat.succ_pos _

end factor

/-- **Composition is sound**: a closed word of passing generators, with a passing transient, is a passing
certificate. -/
theorem check_comp {K : Ctr} {w : List Gen} {trLen n0 : Nat} {z0 t : Term} (hw : closed w = true)
    (hok : w.all (Gen.ok K) = true) (ht : tr (comp K w trLen n0 z0) t = true) : check (comp K w trLen n0 z0) t = true := by
  cases w with
  | nil => cases hw
  | cons g w =>
    rw [check_iff]
    have hph : (comp K (g :: w) trLen n0 z0).ph 0 = g.ph := by simp [MCert.ph, comp]
    refine ⟨by simp [MCert.len, comp], ?_, ht⟩
    rw [hph]
    exact (chainOk_of_linked K (g :: w) (entry g.ph) hw).trans hok

theorem endless_comp {K : Ctr} {w : List Gen} {trLen n0 : Nat} {z0 t : Term} (hw : closed w = true)
    (hok : w.all (Gen.ok K) = true) (ht : tr (comp K w trLen n0 z0) t = true) : Race.Endless t :=
  MultiCert.endless (check_comp hw hok ht)

/-! ## `RoundCert` certificates are generators -/

/-- The phase of a `RoundCert` certificate (`cY = ga = 0`, `yb = 1`), as in `MultiCert.ofRound`. -/
def roundPhase (c : RoundCert.Cert) : Phase :=
  { top := c.top, blockLen := c.blockLen, zn := c.zn, push := c.push, frameLen := c.frameLen,
    cY := 0, ga := 0, yb := 1, fz := c.fz, fpush := c.fpush }

/-- The generator of a `RoundCert` certificate: its phase, exiting into itself. -/
def roundGen (c : RoundCert.Cert) : Gen := ⟨roundPhase c, entry (roundPhase c)⟩

theorem ofRound_comp (c : RoundCert.Cert) :
    MultiCert.ofRound c = comp ⟨c.ctx, c.base⟩ [roundGen c] c.trLen c.m0 c.z0 := rfl

/-- **A checked `RoundCert` certificate is a passing generator** whose one-letter word is closed. -/
theorem roundGen_ok {c : RoundCert.Cert} {t : Term} (h : RoundCert.check c t = true) :
    (roundGen c).ok ⟨c.ctx, c.base⟩ = true ∧ closed [roundGen c] = true := by
  have h1 := (check_factor _ t).1 (MultiCert.check_ofRound h)
  have hg : gensOf (MultiCert.ofRound c) = [roundGen c] := by
    simp only [gensOf, MultiCert.ofRound_ph]; rfl
  rw [hg] at h1
  have h2 := h1.2.1
  simp only [List.all_cons, List.all_nil, Bool.and_true] at h2
  exact ⟨h2, h1.1⟩

/-! ## Counter congruence -/

theorem itr_eq {c d : MCert} (h : d.ctx = c.ctx) (b : Term) : ∀ m, d.itr b m = c.itr b m
  | 0 => rfl
  | m + 1 => by
    show inst (fun _ => d.itr b m) d.ctx = inst (fun _ => c.itr b m) c.ctx
    rw [itr_eq h b m, h]

theorem X_eq {c d : MCert} (h1 : d.ctx = c.ctx) (h2 : d.base = c.base) : d.X = c.X := by
  funext m; show d.itr d.base m = c.itr c.base m; rw [h2, itr_eq h1]

/-- Two certificates with the same counter and the same entry at phase 0 have the same round state there. -/
theorem R0_eq {c d : MCert} (h1 : d.ctx = c.ctx) (h2 : d.base = c.base) (he : entry (d.ph 0) = entry (c.ph 0)) :
    d.R 0 = c.R 0 := by
  have ht : (d.ph 0).top = (c.ph 0).top := congrArg Entry.top he
  have hy : (d.ph 0).cY = (c.ph 0).cY := congrArg Entry.cY he
  funext n Z rs
  simp only [MCert.R, MultiCert.Phase.topI, ht, hy, X_eq h1 h2, h2]

/-! ## Windows: `cnt` and `lenK` read only the phases they pass -/

section window
variable {c d : MCert}

theorem nxt_congr {i j : Nat} (h0 : c.ph i = d.ph j) (h1 : entry (c.ph (i + 1)) = entry (d.ph (j + 1))) :
    c.nxt i = d.nxt j := by
  have hy : (c.ph (i + 1)).cY = (d.ph (j + 1)).cY := congrArg Entry.cY h1
  funext n; simp only [MCert.nxt, h0, hy]

theorem phaseLen_congr {i j : Nat} (h0 : c.ph i = d.ph j) (h1 : entry (c.ph (i + 1)) = entry (d.ph (j + 1))) :
    c.phaseLen i = d.phaseLen j := by
  have hb : (c.ph (i + 1)).blockLen = (d.ph (j + 1)).blockLen := congrArg Entry.blockLen h1
  funext n; simp only [MCert.phaseLen, h0, hb]

/-- The window hypothesis: phases `i … i + k - 1` of `c` are phases `j … j + k - 1` of `d`, and the entries
after them agree. -/
def Window (c d : MCert) (i j k : Nat) : Prop :=
  (∀ m, m < k → c.ph (i + m) = d.ph (j + m)) ∧ entry (c.ph (i + k)) = entry (d.ph (j + k))

theorem Window.head {i j k : Nat} (h : Window c d i j (k + 1)) :
    c.ph i = d.ph j ∧ entry (c.ph (i + 1)) = entry (d.ph (j + 1)) := by
  refine ⟨h.1 0 (Nat.succ_pos k), ?_⟩
  cases k with
  | zero => exact h.2
  | succ k => exact congrArg entry (h.1 1 (by omega))

theorem Window.tail {i j k : Nat} (h : Window c d i j (k + 1)) : Window c d (i + 1) (j + 1) k := by
  refine ⟨fun m hm => ?_, ?_⟩
  · have := h.1 (m + 1) (by omega)
    rwa [show i + (m + 1) = i + 1 + m by omega, show j + (m + 1) = j + 1 + m by omega] at this
  · have := h.2
    rwa [show i + (k + 1) = i + 1 + k by omega, show j + (k + 1) = j + 1 + k by omega] at this

theorem cnt_congr : ∀ {i j k : Nat}, Window c d i j k → ∀ n, c.cnt i k n = d.cnt j k n
  | _, _, 0, _, n => rfl
  | i, j, k + 1, h, n => by
    simp only [MCert.cnt]
    rw [nxt_congr h.head.1 h.head.2]
    exact cnt_congr h.tail _

theorem lenK_congr : ∀ {i j k : Nat}, Window c d i j k → ∀ n, c.lenK i k n = d.lenK j k n
  | _, _, 0, _, n => rfl
  | i, j, k + 1, h, n => by
    simp only [MCert.lenK]
    rw [nxt_congr h.head.1 h.head.2, phaseLen_congr h.head.1 h.head.2, lenK_congr h.tail]

end window

/-! ## Splitting runs of phases; cycles -/

section split
variable (c : MCert)

theorem cnt_split : ∀ (a i n b : Nat), c.cnt i (a + b) n = c.cnt (i + a) b (c.cnt i a n)
  | 0, i, n, b => by rw [Nat.zero_add, Nat.add_zero]; rfl
  | a + 1, i, n, b => by
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [MCert.cnt]
    rw [cnt_split a (i + 1) _ b, show i + 1 + a = i + (a + 1) by omega]

theorem lenK_split : ∀ (a i n b : Nat), c.lenK i (a + b) n = c.lenK i a n + c.lenK (i + a) b (c.cnt i a n)
  | 0, i, n, b => by rw [Nat.zero_add, Nat.add_zero]; simp only [MCert.lenK, MCert.cnt, Nat.zero_add]
  | a + 1, i, n, b => by
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [MCert.lenK, MCert.cnt]
    rw [lenK_split a (i + 1) _ b, show i + 1 + a = i + (a + 1) by omega, Nat.add_assoc]

/-- The run's parameter is the `k`-phase parameter from phase 0. -/
theorem nAt_eq : ∀ r, c.nAt r = c.cnt 0 r c.n0
  | 0 => rfl
  | r + 1 => by
    rw [MCert.nAt, nAt_eq r, cnt_split c r 0 c.n0 1, Nat.zero_add]; rfl

/-- The run's step count is the transient plus the `k`-phase length from phase 0. -/
theorem steps_eq : ∀ r, c.steps r = c.trLen + c.lenK 0 r c.n0
  | 0 => rfl
  | r + 1 => by
    rw [MCert.steps, steps_eq r, lenK_split c r 0 c.n0 1, Nat.zero_add, ← nAt_eq, Nat.add_assoc]
    simp only [MCert.lenK, Nat.add_zero]

theorem ph_shift (i k : Nat) : c.ph (i + k * c.len) = c.ph i := by
  simp only [MCert.ph, Nat.add_mul_mod_self_right]

theorem window_shift (i k b : Nat) : Window c c (i + k * c.len) i b := by
  refine ⟨fun m _ => ?_, ?_⟩
  · rw [show i + k * c.len + m = (i + m) + k * c.len by omega, ph_shift]
  · rw [show i + k * c.len + b = (i + b) + k * c.len by omega, ph_shift]

theorem cnt_shift (i k b n : Nat) : c.cnt (i + k * c.len) b n = c.cnt i b n := cnt_congr (window_shift c i k b) n

theorem lenK_shift (i k b n : Nat) : c.lenK (i + k * c.len) b n = c.lenK i b n := lenK_congr (window_shift c i k b) n

theorem R_shift (i : Nat) : ∀ k, c.R (i + k * c.len) = c.R i
  | 0 => by rw [Nat.zero_mul, Nat.add_zero]
  | k + 1 => by rw [Nat.succ_mul, ← Nat.add_assoc, c.R_period, R_shift i k]

/-- `k` cycles move the parameter by `k * drift`. -/
theorem cnt_cycles (h : ∀ i, c.phaseOk i = true) : ∀ k n, c.cnt 0 (k * c.len) n = n + k * c.drift
  | 0, n => by rw [Nat.zero_mul, Nat.zero_mul, Nat.add_zero]; rfl
  | k + 1, n => by
    rw [Nat.succ_mul, cnt_split, cnt_cycles h k n, cnt_shift c 0 k, c.cnt_add h, Nat.succ_mul, Nat.add_assoc]
    rfl

/-- `k + 1` cycles take `k` cycles and one more from the parameter `n + k * drift`. -/
theorem lenK_cycles (h : ∀ i, c.phaseOk i = true) (k n : Nat) :
    c.lenK 0 ((k + 1) * c.len) n = c.lenK 0 (k * c.len) n + c.lenK 0 c.len (n + k * c.drift) := by
  rw [Nat.succ_mul, lenK_split, cnt_cycles c h, lenK_shift c 0 k]

/-- **`k` cycles at once** (the renormalised cycle law): for every `n`, `Z`, `rs`. -/
theorem cycles (h : ∀ i, c.phaseOk i = true) (k n : Nat) (Z : Term) (rs : List Term) :
    Hd (c.lenK 0 (k * c.len) n) (c.R 0 n Z rs)
      (c.R 0 (n + k * c.drift) (c.outK 0 (k * c.len) n Z rs).1 (c.outK 0 (k * c.len) n Z rs).2) := by
  have h1 := c.multi h (k * c.len) 0 n Z rs
  rwa [cnt_cycles c h, R_shift c 0 k] at h1

/-- At cycle boundaries the parameter is `n0 + k * drift`. -/
theorem nAt_cycles (h : ∀ i, c.phaseOk i = true) (k : Nat) : c.nAt (k * c.len) = c.n0 + k * c.drift := by
  rw [nAt_eq, cnt_cycles c h]

theorem steps_cycles (h : ∀ i, c.phaseOk i = true) (k : Nat) :
    c.steps ((k + 1) * c.len) = c.steps (k * c.len) + c.lenK 0 c.len (c.n0 + k * c.drift) := by
  rw [steps_eq, steps_eq, lenK_cycles c h, Nat.add_assoc]

end split

/-! ## Sequencing: the cyclic composition of two certificates -/

/-- `seq c d`: the phases of `c`, then the phases of `d`; the counter and transient of `c`. -/
def seq (c d : MCert) : MCert := { c with phases := c.phases ++ d.phases }

section seq
variable (c d : MCert)

theorem len_seq : (seq c d).len = c.len + d.len := List.length_append

theorem ph_seq_lt {i : Nat} (h : i < c.len) : (seq c d).ph i = c.ph i := by
  rw [ph_lt _ (by rw [len_seq]; omega), ph_lt c h]
  exact getD_app_lt _ _ _ _ h

theorem ph_seq_add {j : Nat} (h : j < d.len) : (seq c d).ph (c.len + j) = d.ph j := by
  rw [ph_lt _ (by rw [len_seq]; omega), ph_lt d h]
  exact getD_app_add _ _ _ _

theorem ph_seq_len (hc : 0 < c.len) : (seq c d).ph (c.len + d.len) = c.ph 0 := by
  rw [← len_seq, ph_len, ph_seq_lt c d hc]

theorem R0_seq (hc : 0 < c.len) : (seq c d).R 0 = c.R 0 :=
  R0_eq rfl rfl (by rw [ph_seq_lt c d hc])

variable {c d}

/-- **Sequencing is sound**: if `c` passes for `t`, `d` passes its phase tests over the same counter, and `d`
enters where `c` does, then `seq c d` passes for `t`. -/
theorem check_seq {t : Term} (hc : check c t = true) (hd : ∀ i, d.phaseOk i = true) (h1 : d.ctx = c.ctx)
    (h2 : d.base = c.base) (hd0 : 0 < d.len) (he : entry (d.ph 0) = entry (c.ph 0)) : check (seq c d) t = true := by
  obtain ⟨hc0, hch, htr⟩ := (check_iff c t).1 hc
  have hdch : chainOk (ctrOf d) d.phases (entry (d.ph 0)) = true := (allOk_iff d).1 (by
    rw [List.all_eq_true]; intro i _; exact hd i)
  have hK : ctrOf d = ctrOf c := by simp only [ctrOf, h1, h2]
  rw [hK, he] at hdch
  refine (check_iff _ t).2 ⟨by rw [len_seq]; omega, ?_, ?_⟩
  · rw [ph_seq_lt c d hc0]
    show chainOk (ctrOf c) (c.phases ++ d.phases) _ = true
    rw [chainOk_append, Bool.and_eq_true]
    refine ⟨?_, hdch⟩
    have : entryOr d.phases (entry (c.ph 0)) = entry (c.ph 0) := by
      rw [← he]
      have h3 := entryOr_drop_lt (entry (d.ph 0)) d.phases 0 hd0
      rw [List.drop_zero] at h3
      rw [h3, ph_lt d hd0]
    rw [this]; exact hch
  · show ((runH c.trLen t).bind (peel ((seq c d).R 0 c.n0 c.z0 []))).isSome = true
    rw [R0_seq c d hc0]; exact htr

theorem window_seq_c (hd0 : 0 < d.len) (he : entry (d.ph 0) = entry (c.ph 0)) :
    Window (seq c d) c 0 0 c.len := by
  refine ⟨fun m hm => by simpa only [Nat.zero_add] using ph_seq_lt c d hm, ?_⟩
  show entry ((seq c d).ph (0 + c.len)) = entry (c.ph (0 + c.len))
  have h3 := ph_seq_add c d hd0
  rw [Nat.add_zero] at h3
  rw [Nat.zero_add, ph_len, h3, he]

theorem window_seq_d (hc : 0 < c.len) (he : entry (d.ph 0) = entry (c.ph 0)) :
    Window (seq c d) d c.len 0 d.len := by
  refine ⟨fun m hm => by simpa only [Nat.zero_add] using ph_seq_add c d hm, ?_⟩
  show entry ((seq c d).ph (c.len + d.len)) = entry (d.ph (0 + d.len))
  rw [Nat.zero_add, ph_seq_len c d hc, ph_len, he]

/-- **Drift is additive** under sequencing. -/
theorem drift_seq (hc : 0 < c.len) (hd : ∀ i, d.phaseOk i = true) (hd0 : 0 < d.len)
    (he : entry (d.ph 0) = entry (c.ph 0)) : (seq c d).drift = c.drift + d.drift := by
  show (seq c d).cnt 0 (seq c d).len 0 = _
  rw [len_seq, cnt_split, cnt_congr (window_seq_c hd0 he), Nat.zero_add, cnt_congr (window_seq_d hc he),
    d.cnt_add hd]
  rfl

/-- **Cycle length is additive** under sequencing: `c`'s cycle from `n`, then `d`'s from `n + drift c`. -/
theorem cycLen_seq (hc : 0 < c.len) (hd0 : 0 < d.len) (he : entry (d.ph 0) = entry (c.ph 0)) (n : Nat) :
    (seq c d).lenK 0 (seq c d).len n = c.lenK 0 c.len n + d.lenK 0 d.len (c.cnt 0 c.len n) := by
  rw [len_seq, lenK_split, lenK_congr (window_seq_c hd0 he), cnt_congr (window_seq_c hd0 he),
    Nat.zero_add, lenK_congr (window_seq_d hc he)]

/-- **The two cycles in succession**: the cycle of `c` followed by the cycle of `d`, on the common round state
    (not stated as an identity with the cycle law of `seq c d`). -/
theorem cycle_seq (hc : ∀ i, c.phaseOk i = true) (hd : ∀ i, d.phaseOk i = true) (h1 : d.ctx = c.ctx)
    (h2 : d.base = c.base) (he : entry (d.ph 0) = entry (c.ph 0)) (n : Nat) (Z : Term) (rs : List Term) :
    Hd (c.lenK 0 c.len n + d.lenK 0 d.len (n + c.drift)) (c.R 0 n Z rs)
      (c.R 0 (n + c.drift + d.drift)
        (d.outK 0 d.len (n + c.drift) (c.outK 0 c.len n Z rs).1 (c.outK 0 c.len n Z rs).2).1
        (d.outK 0 d.len (n + c.drift) (c.outK 0 c.len n Z rs).1 (c.outK 0 c.len n Z rs).2).2) := by
  have hR := R0_eq h1 h2 he
  have hcy := d.cycle hd (n + c.drift) (c.outK 0 c.len n Z rs).1 (c.outK 0 c.len n Z rs).2
  rw [hR] at hcy
  exact (c.cycle hc n Z rs).trans hcy

end seq

/-! ## Period multiplication: `k` cycles as one cycle (the run itself is unchanged) -/

/-- `pow c k`: the phase list of `c` repeated `k` times (one cycle of `pow c k` is `k` cycles of `c`). -/
def pow (c : MCert) (k : Nat) : MCert := { c with phases := rep k c.phases }

section pow
variable (c : MCert) {k : Nat}

theorem len_pow (k : Nat) : (pow c k).len = k * c.len := length_rep _ _

theorem rep_nil {α : Type} : ∀ k, rep k ([] : List α) = []
  | 0 => rfl
  | k + 1 => by rw [rep, rep_nil k]; rfl

/-- The phase at every index is unchanged. -/
theorem ph_pow (hk : 0 < k) : (pow c k).ph = c.ph := by
  funext i
  by_cases hL : c.len = 0
  · have hn : c.phases = [] := List.eq_nil_of_length_eq_zero hL
    simp only [MCert.ph, pow, hn, rep_nil, List.getD_nil]
  · have hpos : 0 < k * c.phases.length := Nat.mul_pos hk (Nat.pos_of_ne_zero hL)
    show (rep k c.phases).getD (i % (rep k c.phases).length) default = c.phases.getD (i % c.phases.length) default
    rw [length_rep, getD_rep _ _ k _ (Nat.mod_lt _ hpos), Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left _ k)]

theorem X_pow : (pow c k).X = c.X := X_eq rfl rfl

theorem R_pow (hk : 0 < k) : (pow c k).R = c.R := by
  funext i n Z rs; simp only [MCert.R, ph_pow c hk, X_pow]; rfl

theorem phaseOk_pow (hk : 0 < k) : (pow c k).phaseOk = c.phaseOk := by
  funext i; simp only [MCert.phaseOk, ph_pow c hk]; rfl

theorem nxt_pow (hk : 0 < k) : (pow c k).nxt = c.nxt := by
  funext i n; simp only [MCert.nxt, ph_pow c hk]

theorem phaseLen_pow (hk : 0 < k) : (pow c k).phaseLen = c.phaseLen := by
  funext i n; simp only [MCert.phaseLen, ph_pow c hk]

theorem phaseOut_pow (hk : 0 < k) : (pow c k).phaseOut = c.phaseOut := by
  funext i n Z rs; simp only [MCert.phaseOut, ph_pow c hk, X_pow]; rfl

theorem cnt_pow (hk : 0 < k) : (pow c k).cnt = c.cnt := by
  funext i b n
  induction b generalizing i n with
  | zero => rfl
  | succ b ih => simp only [MCert.cnt, nxt_pow c hk, ih]

theorem lenK_pow (hk : 0 < k) : (pow c k).lenK = c.lenK := by
  funext i b n
  induction b generalizing i n with
  | zero => rfl
  | succ b ih => simp only [MCert.lenK, nxt_pow c hk, phaseLen_pow c hk, ih]

theorem nAt_pow (hk : 0 < k) : (pow c k).nAt = c.nAt := by
  funext r
  induction r with
  | zero => rfl
  | succ r ih => simp only [MCert.nAt, nxt_pow c hk, ih]

theorem steps_pow (hk : 0 < k) : (pow c k).steps = c.steps := by
  funext r
  induction r with
  | zero => rfl
  | succ r ih => simp only [MCert.steps, phaseLen_pow c hk, nAt_pow c hk, ih]

theorem stateAt_pow (hk : 0 < k) (t : Term) : (pow c k).stateAt t = c.stateAt t := by
  have hrs : (pow c k).rs0 t = c.rs0 t := by
    show ((runH c.trLen t).bind (peel ((pow c k).R 0 c.n0 c.z0 []))).getD [] = _
    rw [R_pow c hk]; rfl
  funext r
  induction r with
  | zero => show (c.z0, (pow c k).rs0 t) = (c.z0, c.rs0 t); rw [hrs]
  | succ r ih => simp only [MCert.stateAt, phaseOut_pow c hk, nAt_pow c hk, ih]

/-- **Renormalisation is sound**: `pow c k` passes exactly when `c` does (`k ≥ 1`). -/
theorem check_pow (hk : 0 < k) (t : Term) : check (pow c k) t = check c t := by
  have e1 : (List.range (pow c k).len).all (pow c k).phaseOk = (List.range c.len).all c.phaseOk := by
    rw [phaseOk_pow c hk, len_pow]
    apply Bool.eq_iff_iff.2
    simp only [List.all_eq_true, List.mem_range]
    constructor
    · intro h i hi; exact h i (Nat.lt_of_lt_of_le hi (Nat.le_mul_of_pos_left _ hk))
    · intro h i hi
      have hL : 0 < c.len := Nat.pos_of_ne_zero (fun h0 => by rw [h0, Nat.mul_zero] at hi; exact absurd hi (Nat.not_lt_zero _))
      rw [← c.phaseOk_mod]; exact h _ (Nat.mod_lt _ hL)
  have e0 : decide (0 < (pow c k).len) = decide (0 < c.len) := by
    rw [len_pow]
    apply decide_eq_decide.2
    exact ⟨fun h => Nat.pos_of_ne_zero (fun h0 => by rw [h0, Nat.mul_zero] at h; exact Nat.lt_irrefl 0 h),
      fun h => Nat.mul_pos hk h⟩
  show (decide (0 < (pow c k).len) && (List.range (pow c k).len).all (pow c k).phaseOk &&
    ((runH c.trLen t).bind (peel ((pow c k).R 0 c.n0 c.z0 []))).isSome) = check c t
  rw [e0, e1, R_pow c hk]; rfl

/-- **Renormalisation multiplies drift by `k`.** -/
theorem drift_pow (hk : 0 < k) (h : ∀ i, c.phaseOk i = true) : (pow c k).drift = k * c.drift := by
  show (pow c k).cnt 0 (pow c k).len 0 = _
  rw [cnt_pow c hk, len_pow, cnt_cycles c h, Nat.zero_add]

/-- One cycle of `pow c k` is `k` cycles of `c`. -/
theorem cycLen_pow (hk : 0 < k) (n : Nat) : (pow c k).lenK 0 (pow c k).len n = c.lenK 0 (k * c.len) n := by
  rw [lenK_pow c hk, len_pow]

/-- **Round reindexing**: cycle `j` of `pow c k` starts at cycle `k * j` of `c`, with parameter
`n0 + j * (k * drift)`. -/
theorem nAt_pow_cycles (hk : 0 < k) (h : ∀ i, c.phaseOk i = true) (j : Nat) :
    (pow c k).nAt (j * (pow c k).len) = c.nAt ((k * j) * c.len) ∧
    (pow c k).nAt (j * (pow c k).len) = c.n0 + j * (pow c k).drift := by
  rw [nAt_pow c hk, len_pow, drift_pow c hk h, ← Nat.mul_assoc, Nat.mul_comm j k]
  refine ⟨rfl, ?_⟩
  rw [nAt_cycles c h, Nat.mul_assoc, Nat.mul_left_comm k j]

theorem steps_pow_cycles (hk : 0 < k) (j : Nat) : (pow c k).steps (j * (pow c k).len) = c.steps ((k * j) * c.len) := by
  rw [steps_pow c hk, len_pow, ← Nat.mul_assoc, Nat.mul_comm j k]

end pow

/-! ## Conjugation: moving the origin of the cycle by `j` phases -/

/-- Size of a term. -/
def sz : Term → Nat
  | .app f a => sz f + sz a + 1
  | _ => 1

theorem peel_self (v : Term) : peel v v = some [] := by
  cases v <;> simp [peel]

theorem peel_app_of {v w : Term} {m : List Term} (h : peel v w = some m) (hs : sz v ≤ sz w) (a : Term) :
    peel v (w ⬝ a) = some (m ++ [a]) := by
  have hne : Term.app w a ≠ v := fun e => by
    have := congrArg sz e; simp only [sz] at this; omega
  simp only [peel, hne, if_false, h, Option.map_some]

theorem peel_on_gen (v : Term) : ∀ (l : List Term) (w : Term) (m : List Term), peel v w = some m → sz v ≤ sz w →
    peel v (on w l) = some (m ++ l)
  | [], w, m, h, _ => by rw [List.append_nil]; exact h
  | a :: l, w, m, h, hs => by
    have := peel_on_gen v l (w ⬝ a) (m ++ [a]) (peel_app_of h hs a) (by simp only [sz]; omega)
    rw [List.append_assoc, List.singleton_append] at this
    exact this

/-- `peel` finds the argument list of `v` applied to a list. -/
theorem peel_on (v : Term) (l : List Term) : peel v (on v l) = some l := by
  have := peel_on_gen v l v [] (peel_self v) (Nat.le_refl _)
  rwa [List.nil_append] at this

theorem runH_of_Hd : ∀ {n : Nat} {a b : Term}, Hd n a b → runH n a = some b := by
  intro n a b h
  induction h with
  | refl _ => rfl
  | step h1 h2 _ ih => simp only [runH, h2, h1, if_true, Option.bind_some]; exact ih

theorem getD_map_range {α : Type} (f : Nat → α) (d : α) {n i : Nat} (h : i < n) :
    ((List.range n).map f).getD i d = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]; rfl

section conj
variable (c : MCert)

/-- The rotating entry at the start of phase `r` (it does not read the rest). -/
def zAt : Nat → Term
  | 0 => c.z0
  | r + 1 => (c.phaseOut r (c.nAt r) (zAt r) []).1

theorem stateAt_fst (t : Term) : ∀ r, (c.stateAt t r).1 = zAt c r
  | 0 => rfl
  | r + 1 => by
    show (c.phaseOut r (c.nAt r) (c.stateAt t r).1 (c.stateAt t r).2).1 = (c.phaseOut r (c.nAt r) (zAt c r) []).1
    rw [stateAt_fst t r]; rfl

/-- `conj c j`: the same cycle read from phase `j`; the transient is `c`'s run up to phase `j`. -/
def conj (j : Nat) : MCert :=
  { c with phases := (List.range c.len).map (fun i => c.ph (i + j)), trLen := c.steps j, n0 := c.nAt j,
           z0 := zAt c j }

variable {c} (j : Nat)

theorem len_conj : (conj c j).len = c.len := by
  show ((List.range c.len).map _).length = c.len
  rw [List.length_map, List.length_range]

theorem ph_conj (i : Nat) : (conj c j).ph i = c.ph (i + j) := by
  by_cases hL : c.len = 0
  · have hn : c.phases = [] := List.eq_nil_of_length_eq_zero hL
    show ((List.range c.len).map _).getD _ default = c.phases.getD _ default
    rw [hL, hn]; rfl
  · have hpos : 0 < c.len := Nat.pos_of_ne_zero hL
    show ((List.range c.len).map _).getD (i % (conj c j).len) default = c.ph (i + j)
    rw [len_conj, getD_map_range _ _ (Nat.mod_lt _ hpos)]
    show c.phases.getD ((i % c.len + j) % c.len) default = c.phases.getD ((i + j) % c.len) default
    rw [Nat.mod_add_mod]

theorem phaseOk_conj (i : Nat) : (conj c j).phaseOk i = c.phaseOk (i + j) := by
  simp only [MCert.phaseOk, ph_conj, Nat.add_right_comm i 1 j]; rfl

theorem R_conj (i : Nat) : (conj c j).R i = c.R (i + j) := by
  funext n Z rs
  simp only [MCert.R, ph_conj, X_eq (c := c) (d := conj c j) rfl rfl]; rfl

theorem nxt_conj (i : Nat) : (conj c j).nxt i = c.nxt (i + j) := by
  funext n; simp only [MCert.nxt, ph_conj, Nat.add_right_comm i 1 j]

theorem phaseLen_conj (i : Nat) : (conj c j).phaseLen i = c.phaseLen (i + j) := by
  funext n; simp only [MCert.phaseLen, ph_conj, Nat.add_right_comm i 1 j]

theorem nAt_conj : ∀ r, (conj c j).nAt r = c.nAt (r + j)
  | 0 => by rw [Nat.zero_add]; rfl
  | r + 1 => by rw [MCert.nAt, nAt_conj r, nxt_conj, Nat.add_right_comm r 1 j]; rfl

theorem steps_conj : ∀ r, (conj c j).steps r = c.steps (r + j)
  | 0 => by rw [Nat.zero_add]; rfl
  | r + 1 => by
    rw [MCert.steps, steps_conj r, phaseLen_conj, nAt_conj, Nat.add_right_comm r 1 j]; rfl

theorem R_on (i n : Nat) (Z : Term) (rs : List Term) : c.R i n Z rs = on (c.R i n Z []) rs := rfl

/-- **Conjugation is sound**: if `c` passes for `t`, so does `conj c j`, for every `j`. -/
theorem check_conj {t : Term} (h : check c t = true) : check (conj c j) t = true := by
  have hall := c.phaseOk_all h
  have hpos : 0 < c.len := ((check_iff c t).1 h).1
  show (decide (0 < (conj c j).len) && (List.range (conj c j).len).all (conj c j).phaseOk &&
    ((runH (c.steps j) t).bind (peel ((conj c j).R 0 (c.nAt j) (zAt c j) []))).isSome) = true
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, len_conj]
  refine ⟨⟨hpos, fun i _ => by rw [phaseOk_conj]; exact hall _⟩, ?_⟩
  rw [R_conj, Nat.zero_add, runH_of_Hd (MultiCert.run h j), ← stateAt_fst c t j, Option.bind_some,
    R_on j _ _ (c.stateAt t j).2, peel_on]
  rfl

theorem window_conj (i k : Nat) : Window (conj c j) c i (i + j) k := by
  refine ⟨fun m _ => ?_, ?_⟩
  · rw [ph_conj, Nat.add_right_comm]
  · rw [ph_conj, Nat.add_right_comm]

theorem cnt_conj (i k n : Nat) : (conj c j).cnt i k n = c.cnt (i + j) k n := cnt_congr (window_conj j i k) n

theorem lenK_conj (i k n : Nat) : (conj c j).lenK i k n = c.lenK (i + j) k n := lenK_congr (window_conj j i k) n

/-- A full cycle from any phase moves the parameter by `drift`. -/
theorem cnt_cycle_from (h : ∀ i, c.phaseOk i = true) : c.cnt j c.len 0 = c.drift := by
  have a1 : c.cnt 0 (j + c.len) 0 = c.cnt 0 j 0 + c.cnt j c.len 0 := by
    rw [cnt_split, Nat.zero_add, c.cnt_add h c.len j (c.cnt 0 j 0)]
  have a2 : c.cnt 0 (c.len + j) 0 = c.drift + c.cnt 0 j 0 := by
    have e3 := cnt_shift c 0 1 j c.drift
    rw [Nat.one_mul, Nat.zero_add] at e3
    rw [cnt_split, Nat.zero_add, show c.cnt 0 c.len 0 = c.drift from rfl, e3, c.cnt_add h j 0 c.drift]
  rw [Nat.add_comm j c.len, a2] at a1
  omega

/-- **Conjugation keeps the drift.** -/
theorem drift_conj (h : ∀ i, c.phaseOk i = true) : (conj c j).drift = c.drift := by
  show (conj c j).cnt 0 (conj c j).len 0 = _
  rw [len_conj, cnt_conj, Nat.zero_add, cnt_cycle_from j h]

end conj

/-! ## Spine composition: a certificate at a node, and a path above it -/

theorem follow_append : ∀ (p q : List (Nat × Nat)) (t : Term), follow (p ++ q) t = (follow p t).bind (follow q)
  | [], q, t => rfl
  | (n, i) :: p, q, t => by
    simp only [List.cons_append, follow, Option.bind_assoc]
    congr 1; funext u; congr 1; funext x; exact follow_append p q x

theorem checkPath_append (node : Term → Bool) (p q : List (Nat × Nat)) (t : Term) :
    checkPath node (p ++ q) t = checkPath (checkPath node q) p t := by
  unfold checkPath
  rw [follow_append]
  cases follow p t with
  | none => rfl
  | some u => rfl

/-- **Spine composition**: a path `p` to a node `u` of `t`, and a path `q` from `u` to a node passing `check c`,
give the soundness conclusion for `t` along `p ++ q`. -/
theorem sound_append {c : MCert} {p q : List (Nat × Nat)} {t u : Term} (hp : follow p t = some u)
    (hq : checkPath (fun v => check c v) q u = true) :
    ¬ Ncfp.Normalizing t ∧ MultiCert.RoundLaw c (p ++ q) t := by
  refine MultiCert.sound ?_
  rw [checkPath_append]; unfold checkPath; rw [hp]; exact hq

/-! ## Sanity instances (spine 21 of `MultiCert`; `RoundCert.Ex.cex`; sample 0 of `LinearCerts`) -/

section inst
open MultiCert (c21 t21 check21)

theorem check_c21 : check c21 t21 = true := check21

/-- Spine 21's certificate is the cyclic composition of its two generators; both pass (kernel). -/
theorem gens21 : closed (gensOf c21) = true ∧ (gensOf c21).all (Gen.ok (ctrOf c21)) = true := by decide +kernel

/-- Renormalising spine 21's certificate by `2`, checked by the kernel from scratch. -/
theorem check_pow21 : check (pow c21 2) t21 = true := by decide +kernel

/-- The same, from the generic theorem. -/
theorem check_pow21' : check (pow c21 2) t21 = true := by rw [check_pow c21 (by decide)]; exact check_c21

/-- The renormalised drift is `2 * 1`. -/
theorem drift_pow21 : (pow c21 2).drift = 2 :=
  (drift_pow c21 (by decide) (c21.phaseOk_all check_c21)).trans (by decide)

/-- Sequencing spine 21's certificate with itself, generic and kernel. -/
theorem check_seq21 : check (seq c21 c21) t21 = true :=
  check_seq check_c21 (c21.phaseOk_all check_c21) rfl rfl (by decide) rfl

theorem check_seq21' : check (seq c21 c21) t21 = true := by decide +kernel

/-- Conjugating spine 21's certificate by one phase, generic and kernel. -/
theorem check_conj21 : check (conj c21 1) t21 = true := check_conj 1 check_c21

theorem check_conj21' : check (conj c21 1) t21 = true := by decide +kernel

/-- The `RoundCert` example is a passing, self-closed generator. -/
theorem roundGen_ex :
    (roundGen RoundCert.Ex.cex).ok ⟨RoundCert.Ex.cex.ctx, RoundCert.Ex.cex.base⟩ = true ∧
    closed [roundGen RoundCert.Ex.cex] = true :=
  roundGen_ok RoundCert.Ex.check_ex

/-- Spine composition on sample 0 of `LinearCerts`: its path splits as `[(7, 1)] ++ [(4, 0), (2, 1)]`. -/
theorem split00 :
    checkPath (checkPath (fun v => check LinearCerts.c00 v) [(4, 0), (2, 1)]) [(7, 1)] LinearCerts.t00 = true := by
  rw [← checkPath_append]; exact LinearCerts.check00

end inst

end OrbitAlg
