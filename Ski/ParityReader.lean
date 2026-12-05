import Ski.S10Frame
import Ski.HnfSound
import Ski.Fuel
open Term HnfS

/-!
# A pure-S reader that counts mod 2 and keeps reading (UNIV-P4 §8, P4-input)

Notes: `notes/UNIV-P4.md` §7–8, `notes/UNIV-P4-BALLAST.md` §4.3–4.4 with the Wizard's errata,
`notes/checks/univ/ballast_closure.py`.

**The witness.**  Nested tape, reader `Rdr = S (S S) S S S S`, cells `d = S` and
`e = S (S (S (S S)) (S (S (S S) S)))`.  The reader runs on `Rdr (c₁ (c₂ (⋯ (cₗ U)))) V₁ ⋯ V₆ ⋯`.

**The model** (frame machine of `S10`, with a frontier marker).
* A frame is the argument list of an `S`-headed term; one head step pops `x y z` and pushes
  `args x ++ [z, y z]` (`S10.fstep`).
* The unread rest of the tape (the *frontier*) is the marker `K`.  Pure-S cells never contain `K`,
  so, for a pure-S tail `V`, a `K` leaf is always the frontier.  (The marker runs are stated for
  any tail; the reading of `K` as the frontier is literal only for pure-S `V`.)  A cell is *read* when the frontier comes to the head:
  the seat `x` of a step has head `K`.  `ReadIn t l l'`: from frame `l`, the first `t - 1` seats
  have head `S` and the `t`-th seat has head `K`; `l'` is the frame after those `t` steps, which
  is the argument list of the term `K l'` (the frontier at the head).  `t` is the cell's *gap*.
* Reading the next cell `c` from the stack `st` (the frontier `K` at the head): the tape
  `K` becomes `c K'`, so every old pointer is extended (`sub (c ⬝ K)`), and the frame is
  `enter c st = args c ++ K :: st.map (sub (c ⬝ K))`.  `ReadsW st w ts st'` reads the word `w`
  with gaps `ts`.  `Run V w t₀ ts st`: the reader on the tape `w`, tail `V`; the first read
  comes after `t₀` steps, then the cells of `w` take `ts`.
* All of these are deterministic (`ReadIn.det`, `ReadsW.det`, `Run.det`).
* **Bridge** (`Run.frames`, `Run.iter`, `Run.terms`, `Run.firstK`).  Substituting the actual rest
  of the tape `u` for the marker gives the concrete run: for a pure-S word `w` (hypothesis `hw`),
  a pure-S tail `V` and every `u`, head reduction (`Ski.Fuel.step?`) of `Rdr (tape w u) V₁ ⋯`
  reaches, after exactly `t₀ + Σ ts` steps, the term `u st[u]`, and every earlier term has head
  `S`.  With `u = K` (the combinator itself as the end of the tape): `K` first reaches the head
  at step `t₀ + Σ ts` (`FirstK`).

**Pattern closure** (the Wizard-corrected terms; `β = S A`, `A = S (S S) S`;
`P₂ = d (e K)` is the tape two cells behind the frontier):
* even: `Pe x = [S (P₂ x₀), S A (K (S (P₂ x₀))), x₁, x₂, x₃, x₄] ++ REST`;
* odd:  `Po x = [S (β x₀), K (S (β x₀)) (S (K (S (β x₀)))) x₁, x₂, x₃, x₄, x₅] ++ REST`.
`closure_even`/`closure_odd`: reading `d e d e` maps each pattern to an instance of itself
(gaps `1, 49, 1, 18` and `1, 18, 1, 49`).  The pattern variables and `REST` are Lean variables:
the kernel evaluates the run with them free, so no variable is ever at the head or traversed
(this is Lemma SHIFT, for all instances at once).  `base_even`, `base_odd`: the states after
`(de)²` and `(de)³` are instances.  `even_state`, `odd_state`: induction to all `n ≥ 2`.

**Main theorem** `parity_reader`: for every `n ≥ 2` and every tail `[V₁, …, V₆] ++ R` (the form
proved; six entries are not shown to be necessary), the gap of a cell `e` read after `(de)ⁿ` is `12` if `n` is even and `11` if `n` is odd, and the
reader goes on reading after it (`e e`: `g, g`; `e d`: `g, 1`; `d e`: `1, 49` or `1, 18`).
**Headline on head reduction** `parity_reader_hr`: for pure-S `V`, the same gaps are differences of
the first steps at which the combinator `K`, put at the end of the tape, reaches the head under
`Ski.Fuel.step?`.
-/

namespace ParityReader
open S10

/-! ## The terms -/

/-- `A = S (S S) S`; the notes write `β = S A`. -/
def A : Term := S ⬝ (S ⬝ S) ⬝ S

/-- The reader `R = S (S S) S S S S`. -/
def Rdr : Term := S ⬝ (S ⬝ S) ⬝ S ⬝ S ⬝ S ⬝ S

/-- The cell `d = S`. -/
def d : Term := S

/-- The cell `e = E₁₀ = S (S (S (S S)) (S (S (S S) S)))`. -/
def e : Term := S ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S) ⬝ S)))

/-- The nested tape `c₁ (c₂ (⋯ (cₗ u)))`. -/
def tape : List Term → Term → Term
  | [], u => u
  | c :: w, u => c ⬝ tape w u

/-- `(de)ⁿ`. -/
def dew : Nat → List Term
  | 0 => []
  | n + 1 => dew n ++ [d, e]

theorem pure_A : PureS A := by unfold A; repeat constructor
theorem pure_Rdr : PureS Rdr := by unfold Rdr; repeat constructor
theorem pure_d : PureS d := PureS.S
theorem pure_e : PureS e := by unfold e; repeat constructor

/-! ## The frontier marker -/

/-- Replace the frontier marker `K` by `u`. -/
def sub (u : Term) : Term → Term
  | K => u
  | app f x => app (sub u f) (sub u x)
  | S => S
  | I => I

/-- The head (leftmost leaf) is `S`. -/
def hdS : Term → Bool
  | S => true
  | app f _ => hdS f
  | _ => false

/-- The head is the frontier `K`. -/
def hdK : Term → Bool
  | K => true
  | app f _ => hdK f
  | _ => false

theorem hdK_of_hdS : ∀ {x : Term}, hdS x = true → hdK x = false
  | S, _ => rfl
  | app f _, h => hdK_of_hdS (x := f) h
  | K, h => by simp [hdS] at h
  | I, h => by simp [hdS] at h

/-! ## Reads -/

/-- `ReadIn t l l'`: from frame `l`, the first `t - 1` seats have head `S` and the `t`-th has
head `K` (the frontier reaches the head: the next cell is read); `l'` is the frame after these
`t` steps, i.e. the stack of the term `K l'`. -/
inductive ReadIn : Nat → List Term → List Term → Prop
  | hit {x y z : Term} {r : List Term} : hdK x = true →
      ReadIn 1 (x :: y :: z :: r) (args x ++ z :: (y ⬝ z) :: r)
  | step {x y z : Term} {r l' : List Term} {t : Nat} : hdS x = true →
      ReadIn t (args x ++ z :: (y ⬝ z) :: r) l' → ReadIn (t + 1) (x :: y :: z :: r) l'

/-- The frame for reading cell `c` when the frontier heads with stack `st`. -/
def enter (c : Term) (st : List Term) : List Term := args c ++ K :: st.map (sub (c ⬝ K))

/-- `ReadsW st w ts st'`: from the stack `st` at a read event, the cells of `w` are read with
gaps `ts`, ending at the read event with stack `st'`. -/
inductive ReadsW : List Term → List Term → List Nat → List Term → Prop
  | nil (st : List Term) : ReadsW st [] [] st
  | cons {st s₁ s₂ : List Term} {c : Term} {w : List Term} {t : Nat} {ts : List Nat} :
      ReadIn t (enter c st) s₁ → ReadsW s₁ w ts s₂ → ReadsW st (c :: w) (t :: ts) s₂

/-- The reader's frame `Rdr (tape) V`, with the tape as the frontier. -/
def start (V : List Term) : List Term := args Rdr ++ K :: V

/-- `Run V w t₀ ts st`: the reader on the tape `w` with tail `V` first reads after `t₀` steps,
then reads the cells of `w` with gaps `ts`, ending at the read event with stack `st`. -/
def Run (V w : List Term) (t₀ : Nat) (ts : List Nat) (st : List Term) : Prop :=
  ∃ st₀, ReadIn t₀ (start V) st₀ ∧ ReadsW st₀ w ts st

/-! ## Determinism -/

theorem ReadIn.det : ∀ {t t' : Nat} {l a b : List Term},
    ReadIn t l a → ReadIn t' l b → t = t' ∧ a = b := by
  intro t t' l a b h₁ h₂
  induction h₁ generalizing t' b with
  | hit hk =>
    cases h₂ with
    | hit _ => exact ⟨rfl, rfl⟩
    | step hs _ => rw [hdK_of_hdS hs] at hk; cases hk
  | step hs _ ih =>
    cases h₂ with
    | hit hk => rw [hdK_of_hdS hs] at hk; cases hk
    | step _ h' =>
      obtain ⟨e1, e2⟩ := ih h'
      exact ⟨by rw [e1], e2⟩

theorem ReadsW.det : ∀ {st w : List Term} {ts ts' : List Nat} {a b : List Term},
    ReadsW st w ts a → ReadsW st w ts' b → ts = ts' ∧ a = b := by
  intro st w ts ts' a b h₁ h₂
  induction h₁ generalizing ts' b with
  | nil => cases h₂; exact ⟨rfl, rfl⟩
  | cons hr _ ih =>
    cases h₂ with
    | cons hr' hw' =>
      obtain ⟨e1, e2⟩ := ReadIn.det hr hr'
      subst e1 e2
      obtain ⟨e3, e4⟩ := ih hw'
      exact ⟨by rw [e3], e4⟩

theorem Run.det {V w : List Term} {t t' : Nat} {ts ts' : List Nat} {a b : List Term}
    (h₁ : Run V w t ts a) (h₂ : Run V w t' ts' b) : t = t' ∧ ts = ts' ∧ a = b := by
  obtain ⟨s, r, h⟩ := h₁
  obtain ⟨s', r', h'⟩ := h₂
  obtain ⟨e1, e2⟩ := ReadIn.det r r'
  subst e2
  obtain ⟨e3, e4⟩ := ReadsW.det h h'
  exact ⟨e1, e3, e4⟩

/-! ## Composition and locality -/

theorem ReadsW.append {st s₁ s₂ w₁ w₂ : List Term} {ts₁ ts₂ : List Nat}
    (h₁ : ReadsW st w₁ ts₁ s₁) (h₂ : ReadsW s₁ w₂ ts₂ s₂) :
    ReadsW st (w₁ ++ w₂) (ts₁ ++ ts₂) s₂ := by
  induction h₁ with
  | nil => exact h₂
  | cons hr _ ih => exact ReadsW.cons hr (ih h₂)

theorem Run.extend {V w w₂ st st₂ : List Term} {t₀ : Nat} {ts ts₂ : List Nat}
    (h : Run V w t₀ ts st) (h₂ : ReadsW st w₂ ts₂ st₂) : Run V (w ++ w₂) t₀ (ts ++ ts₂) st₂ := by
  obtain ⟨s, r, hw⟩ := h
  exact ⟨s, r, hw.append h₂⟩

/-- Locality: a read never looks below its window, so any tail is carried along. -/
theorem ReadIn.append {t : Nat} {l l' : List Term} (R : List Term) (h : ReadIn t l l') :
    ReadIn t (l ++ R) (l' ++ R) := by
  induction h with
  | hit hk =>
    simp only [List.cons_append, List.append_assoc]
    exact ReadIn.hit hk
  | step hs _ ih =>
    simp only [List.cons_append, List.append_assoc] at ih ⊢
    exact ReadIn.step hs ih

/-- The tail as it is after the cells of `w` are read (every old pointer extended). -/
def subAll : List Term → List Term → List Term
  | [], R => R
  | c :: w, R => subAll w (R.map (sub (c ⬝ K)))

theorem enter_append (c : Term) (st R : List Term) :
    enter c (st ++ R) = enter c st ++ R.map (sub (c ⬝ K)) := by
  simp [enter, List.map_append]

theorem ReadsW.append_tail {st w st' : List Term} {ts : List Nat} (R : List Term)
    (h : ReadsW st w ts st') : ReadsW (st ++ R) w ts (st' ++ subAll w R) := by
  induction h generalizing R with
  | nil => exact ReadsW.nil _
  | cons hr _ ih =>
    refine ReadsW.cons ?_ (ih _)
    rw [enter_append]
    exact hr.append _

theorem Run.append_tail {V w st : List Term} {t₀ : Nat} {ts : List Nat} (R : List Term)
    (h : Run V w t₀ ts st) : Run (V ++ R) w t₀ ts (st ++ subAll w R) := by
  obtain ⟨s, r, hw⟩ := h
  refine ⟨s ++ R, ?_, hw.append_tail R⟩
  have : start (V ++ R) = start V ++ R := by simp [start]
  rw [this]
  exact r.append R

/-! ## Checked evaluation -/

/-- Run to the next read, refusing any seat whose head is neither `S` nor `K`. -/
def rd : Nat → List Term → Option (Nat × List Term)
  | 0, _ => none
  | f + 1, x :: y :: z :: r =>
    match hdK x, hdS x with
    | true, _ => some (1, args x ++ z :: (y ⬝ z) :: r)
    | false, true => (rd f (args x ++ z :: (y ⬝ z) :: r)).map fun p => (p.1 + 1, p.2)
    | false, false => none
  | _ + 1, _ => none

theorem rd_sound : ∀ {f : Nat} {l : List Term} {t : Nat} {l' : List Term},
    rd f l = some (t, l') → ReadIn t l l'
  | 0, _, _, _, h => by simp [rd] at h
  | f + 1, x :: y :: z :: r, t, l', h => by
    cases hK : hdK x <;> cases hS : hdS x <;> simp only [rd, hK, hS] at h
    · cases h
    · cases hr : rd f (args x ++ z :: (y ⬝ z) :: r) with
      | none => rw [hr] at h; cases h
      | some p =>
        rw [hr] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ReadIn.step hS (rd_sound hr)
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ReadIn.hit hK
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ReadIn.hit hK
  | _ + 1, [], _, _, h => by simp [rd] at h
  | _ + 1, [_], _, _, h => by simp [rd] at h
  | _ + 1, [_, _], _, _, h => by simp [rd] at h

/-- Read the cells of a word, each with fuel `f`. -/
def rdW (f : Nat) : List Term → List Term → Option (List Nat × List Term)
  | st, [] => some ([], st)
  | st, c :: cs => (rd f (enter c st)).bind fun p =>
      (rdW f p.2 cs).map fun q => (p.1 :: q.1, q.2)

theorem rdW_sound (f : Nat) : ∀ {st w : List Term} {ts : List Nat} {st' : List Term},
    rdW f st w = some (ts, st') → ReadsW st w ts st'
  | st, [], ts, st', h => by
    simp only [rdW, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ReadsW.nil _
  | st, c :: cs, ts, st', h => by
    simp only [rdW] at h
    cases h1 : rd f (enter c st) with
    | none => rw [h1] at h; cases h
    | some p =>
      rw [h1] at h
      simp only [Option.bind_some] at h
      cases h2 : rdW f p.2 cs with
      | none => rw [h2] at h; cases h
      | some q =>
        rw [h2] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ReadsW.cons (rd_sound (l' := p.2) (t := p.1) h1) (rdW_sound f h2)

theorem reads_of_rdW {f : Nat} {st w : List Term} {ts : List Nat}
    (h : (rdW f st w).map Prod.fst = some ts) : ∃ st', ReadsW st w ts st' := by
  cases hr : rdW f st w with
  | none => rw [hr] at h; cases h
  | some q =>
    rw [hr] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    exact ⟨q.2, rdW_sound f hr⟩

/-- The reader run, evaluated. -/
def runW (f : Nat) (V w : List Term) : Option (Nat × List Nat × List Term) :=
  (rd f (start V)).bind fun p => (rdW f p.2 w).map fun q => (p.1, q.1, q.2)

theorem runW_sound {f : Nat} {V w : List Term} {t₀ : Nat} {ts : List Nat} {st : List Term}
    (h : runW f V w = some (t₀, ts, st)) : Run V w t₀ ts st := by
  unfold runW at h
  cases h1 : rd f (start V) with
  | none => rw [h1] at h; cases h
  | some p =>
    rw [h1] at h
    simp only [Option.bind_some] at h
    cases h2 : rdW f p.2 w with
    | none => rw [h2] at h; cases h
    | some q =>
      rw [h2] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨p.2, rd_sound (t := p.1) h1, rdW_sound f h2⟩

/-! ## The patterns -/

/-- `P₂ = d (e K)`: the tape two cells behind the frontier (the word ends in `d e`). -/
def P2 : Term := d ⬝ (e ⬝ K)

/-- The even pattern over the top six entries:
`[S (P₂ x₀), S A (K (S (P₂ x₀))), x₁, x₂, x₃, x₄]` (`K` = `P₀`, the frontier). -/
def Pe (x0 x1 x2 x3 x4 : Term) : List Term :=
  [S ⬝ (P2 ⬝ x0), S ⬝ A ⬝ (K ⬝ (S ⬝ (P2 ⬝ x0))), x1, x2, x3, x4]

/-- The odd pattern over the top six entries:
`[S (β x₀), K (S (β x₀)) (S (K (S (β x₀)))) x₁, x₂, x₃, x₄, x₅]`, `β = S A`. -/
def Po (x0 x1 x2 x3 x4 x5 : Term) : List Term :=
  [S ⬝ (S ⬝ A ⬝ x0), K ⬝ (S ⬝ (S ⬝ A ⬝ x0)) ⬝ (S ⬝ (K ⬝ (S ⬝ (S ⬝ A ⬝ x0)))) ⬝ x1, x2, x3, x4, x5]

/-- Read off `x₀` from the first entry `S (_ x₀)`. -/
def g0 : List Term → Term
  | (app _ (app _ y)) :: _ => y
  | _ => S

/-- Read off `x₁` from the second entry `_ x₁` of the odd pattern. -/
def g1 : List Term → Term
  | _ :: (app _ y) :: _ => y
  | _ => S

/-- A stack read as an even instance: if `unPe l = l` then `l` is an instance of `Pe`. -/
def unPe (l : List Term) : List Term :=
  Pe (g0 l) (l.getD 2 S) (l.getD 3 S) (l.getD 4 S) (l.getD 5 S) ++ l.drop 6

def unPo (l : List Term) : List Term :=
  Po (g0 l) (g1 l) (l.getD 2 S) (l.getD 3 S) (l.getD 4 S) (l.getD 5 S) ++ l.drop 6

/-- The fuel per read (every gap here is at most 49). -/
abbrev fuel : Nat := 100

/-- The stack after `d e d e` from the even pattern. -/
def resE (x0 x1 x2 x3 x4 : Term) : List Term :=
  ((rdW fuel (Pe x0 x1 x2 x3 x4) [d, e, d, e]).map (·.2)).getD []

def resO (x0 x1 x2 x3 x4 x5 : Term) : List Term :=
  ((rdW fuel (Po x0 x1 x2 x3 x4 x5) [d, e, d, e]).map (·.2)).getD []

/-! ## (i) Closure: `d e d e` maps each pattern to an instance of itself -/

set_option maxRecDepth 100000 in
theorem rdW_closure_even (x0 x1 x2 x3 x4 : Term) :
    rdW fuel (Pe x0 x1 x2 x3 x4) [d, e, d, e] =
      some ([1, 49, 1, 18], unPe (resE x0 x1 x2 x3 x4)) := rfl

set_option maxRecDepth 100000 in
theorem rdW_closure_odd (x0 x1 x2 x3 x4 x5 : Term) :
    rdW fuel (Po x0 x1 x2 x3 x4 x5) [d, e, d, e] =
      some ([1, 18, 1, 49], unPo (resO x0 x1 x2 x3 x4 x5)) := rfl

/-- **Closure, even phase.**  For all terms `x₀ … x₄` and every tail `J`, reading `d e d e`
from `Pe x ++ J` takes gaps `1, 49, 1, 18` and ends at `Pe y ++ J'`. -/
theorem closure_even (x0 x1 x2 x3 x4 : Term) (J : List Term) :
    ∃ y0 y1 y2 y3 y4 J', ReadsW (Pe x0 x1 x2 x3 x4 ++ J) [d, e, d, e] [1, 49, 1, 18]
      (Pe y0 y1 y2 y3 y4 ++ J') := by
  have h := (rdW_sound fuel (rdW_closure_even x0 x1 x2 x3 x4)).append_tail J
  exact ⟨_, _, _, _, _, _, by simpa only [unPe, List.append_assoc] using h⟩

/-- **Closure, odd phase.**  Gaps `1, 18, 1, 49`. -/
theorem closure_odd (x0 x1 x2 x3 x4 x5 : Term) (J : List Term) :
    ∃ y0 y1 y2 y3 y4 y5 J', ReadsW (Po x0 x1 x2 x3 x4 x5 ++ J) [d, e, d, e] [1, 18, 1, 49]
      (Po y0 y1 y2 y3 y4 y5 ++ J') := by
  have h := (rdW_sound fuel (rdW_closure_odd x0 x1 x2 x3 x4 x5)).append_tail J
  exact ⟨_, _, _, _, _, _, _, by simpa only [unPo, List.append_assoc] using h⟩

/-! ## (ii) Base instances, `n = 2` and `n = 3` -/

def V6 (V1 V2 V3 V4 V5 V6 : Term) : List Term := [V1, V2, V3, V4, V5, V6]

def res2 (V1 V2 V3 V4 V5 V6' : Term) : List Term :=
  ((runW fuel (V6 V1 V2 V3 V4 V5 V6') (dew 2)).map (·.2.2)).getD []

def res3 (V1 V2 V3 V4 V5 V6' : Term) : List Term :=
  ((runW fuel (V6 V1 V2 V3 V4 V5 V6') (dew 3)).map (·.2.2)).getD []

set_option maxRecDepth 100000 in
theorem runW_base2 (V1 V2 V3 V4 V5 V6' : Term) :
    runW fuel (V6 V1 V2 V3 V4 V5 V6') (dew 2) =
      some (18, [1, 30, 1, 18], unPe (res2 V1 V2 V3 V4 V5 V6')) := rfl

set_option maxRecDepth 100000 in
theorem runW_base3 (V1 V2 V3 V4 V5 V6' : Term) :
    runW fuel (V6 V1 V2 V3 V4 V5 V6') (dew 3) =
      some (18, [1, 30, 1, 18, 1, 49], unPo (res3 V1 V2 V3 V4 V5 V6')) := rfl

/-- **Base, even.**  After `(de)²` the stack is an instance of the even pattern. -/
theorem base_even (V1 V2 V3 V4 V5 V6' : Term) (R : List Term) :
    ∃ y0 y1 y2 y3 y4 J, Run (V6 V1 V2 V3 V4 V5 V6' ++ R) (dew 2) 18 [1, 30, 1, 18]
      (Pe y0 y1 y2 y3 y4 ++ J) := by
  have h := (runW_sound (runW_base2 V1 V2 V3 V4 V5 V6')).append_tail R
  exact ⟨_, _, _, _, _, _, by simpa only [unPe, List.append_assoc] using h⟩

/-- **Base, odd.**  After `(de)³` the stack is an instance of the odd pattern. -/
theorem base_odd (V1 V2 V3 V4 V5 V6' : Term) (R : List Term) :
    ∃ y0 y1 y2 y3 y4 y5 J, Run (V6 V1 V2 V3 V4 V5 V6' ++ R) (dew 3) 18 [1, 30, 1, 18, 1, 49]
      (Po y0 y1 y2 y3 y4 y5 ++ J) := by
  have h := (runW_sound (runW_base3 V1 V2 V3 V4 V5 V6')).append_tail R
  exact ⟨_, _, _, _, _, _, _, by simpa only [unPo, List.append_assoc] using h⟩

/-! ## (iii) Induction to all `n ≥ 2` -/

theorem dew_add_two (n : Nat) : dew (n + 2) = dew n ++ [d, e, d, e] := by
  simp [dew, List.append_assoc]

/-- `rep m l` is `l` repeated `m` times. -/
def rep : Nat → List Nat → List Nat
  | 0, _ => []
  | m + 1, l => rep m l ++ l

/-- **Every even `n = 2 + 2m`**: the run on `(de)ⁿ` ends at an even instance; its gaps are
`18; 1, 30, 1, 18` followed by `m` copies of `1, 49, 1, 18`. -/
theorem even_state (V1 V2 V3 V4 V5 V6' : Term) (R : List Term) : ∀ m : Nat,
    ∃ y0 y1 y2 y3 y4 J, Run (V6 V1 V2 V3 V4 V5 V6' ++ R) (dew (2 + 2 * m)) 18
      ([1, 30, 1, 18] ++ rep m [1, 49, 1, 18]) (Pe y0 y1 y2 y3 y4 ++ J)
  | 0 => base_even V1 V2 V3 V4 V5 V6' R
  | m + 1 => by
    obtain ⟨y0, y1, y2, y3, y4, J, h⟩ := even_state V1 V2 V3 V4 V5 V6' R m
    obtain ⟨z0, z1, z2, z3, z4, J', hc⟩ := closure_even y0 y1 y2 y3 y4 J
    refine ⟨z0, z1, z2, z3, z4, J', ?_⟩
    have e1 : 2 + 2 * (m + 1) = (2 + 2 * m) + 2 := by omega
    rw [e1, dew_add_two]
    have := h.extend hc
    simpa only [rep, List.append_assoc] using this

/-- **Every odd `n = 3 + 2m`**: the run on `(de)ⁿ` ends at an odd instance; its gaps are
`18; 1, 30, 1, 18, 1, 49` followed by `m` copies of `1, 18, 1, 49`. -/
theorem odd_state (V1 V2 V3 V4 V5 V6' : Term) (R : List Term) : ∀ m : Nat,
    ∃ y0 y1 y2 y3 y4 y5 J, Run (V6 V1 V2 V3 V4 V5 V6' ++ R) (dew (3 + 2 * m)) 18
      ([1, 30, 1, 18, 1, 49] ++ rep m [1, 18, 1, 49]) (Po y0 y1 y2 y3 y4 y5 ++ J)
  | 0 => base_odd V1 V2 V3 V4 V5 V6' R
  | m + 1 => by
    obtain ⟨y0, y1, y2, y3, y4, y5, J, h⟩ := odd_state V1 V2 V3 V4 V5 V6' R m
    obtain ⟨z0, z1, z2, z3, z4, z5, J', hc⟩ := closure_odd y0 y1 y2 y3 y4 y5 J
    refine ⟨z0, z1, z2, z3, z4, z5, J', ?_⟩
    have e1 : 3 + 2 * (m + 1) = (3 + 2 * m) + 2 := by omega
    rw [e1, dew_add_two]
    have := h.extend hc
    simpa only [rep, List.append_assoc] using this

/-! ## (iv), (v) Probes on the patterns -/

/-- An evaluated probe, extended to any tail. -/
theorem probe {st w : List Term} {ts : List Nat} (h : (rdW fuel st w).map Prod.fst = some ts)
    (J : List Term) : ∃ s, ReadsW (st ++ J) w ts s := by
  obtain ⟨s, hs⟩ := reads_of_rdW h
  exact ⟨_, hs.append_tail J⟩

set_option maxRecDepth 100000 in
/-- Even phase: `e` has gap 12; `e e`: 12, 12; `e d`: 12, 1; `d e`: 1, 49. -/
theorem probes_even (x0 x1 x2 x3 x4 : Term) (J : List Term) :
    (∃ s, ReadsW (Pe x0 x1 x2 x3 x4 ++ J) [e] [12] s) ∧
    (∃ s, ReadsW (Pe x0 x1 x2 x3 x4 ++ J) [e, e] [12, 12] s) ∧
    (∃ s, ReadsW (Pe x0 x1 x2 x3 x4 ++ J) [e, d] [12, 1] s) ∧
    (∃ s, ReadsW (Pe x0 x1 x2 x3 x4 ++ J) [d, e] [1, 49] s) := by
  exact ⟨probe rfl J, probe rfl J, probe rfl J, probe rfl J⟩

set_option maxRecDepth 100000 in
/-- Odd phase: `e` has gap 11; `e e`: 11, 11; `e d`: 11, 1; `d e`: 1, 18. -/
theorem probes_odd (x0 x1 x2 x3 x4 x5 : Term) (J : List Term) :
    (∃ s, ReadsW (Po x0 x1 x2 x3 x4 x5 ++ J) [e] [11] s) ∧
    (∃ s, ReadsW (Po x0 x1 x2 x3 x4 x5 ++ J) [e, e] [11, 11] s) ∧
    (∃ s, ReadsW (Po x0 x1 x2 x3 x4 x5 ++ J) [e, d] [11, 1] s) ∧
    (∃ s, ReadsW (Po x0 x1 x2 x3 x4 x5 ++ J) [d, e] [1, 18] s) := by
  exact ⟨probe rfl J, probe rfl J, probe rfl J, probe rfl J⟩

/-- The gap of `e` after `(de)ⁿ`. -/
def eGap (n : Nat) : Nat := if n % 2 = 0 then 12 else 11

/-- The gap of the `e` in `d e` after `(de)ⁿ`. -/
def deGap (n : Nat) : Nat := if n % 2 = 0 then 49 else 18

/-- **The parity reader.**  Nested tape, reader `Rdr = S (S S) S S S S`, cells `d = S`,
`e = S (S (S (S S)) (S (S (S S) S)))`, any tail `V = [V₁, …, V₆] ++ R` (any terms; this form is what is proved, six
entries are not shown to be necessary), and any
`n ≥ 2`:
* the reader reads every cell of `(de)ⁿ` (the run `Run V (dew n)` exists, and it is unique by
  `Run.det`);
* for *the* run (every `t₀ ts st` with `Run V (dew n) t₀ ts st`), a following `e` is read with gap
  `eGap n` (`12` if `n` is even, `11` if `n` is odd), measured in head steps of the frame machine
  from the step after the read event that starts `e` to the step that brings the next tape
  pointer to the head, inclusive;
* the reader keeps reading after it: `e e` has gaps `eGap n, eGap n`, `e d` has `eGap n, 1`,
  and `d e` has `1, deGap n` (`49` / `18`).
Here the rest of the tape is the abstract frontier `K` (read literally as the frontier when `V` is
pure S).  This theorem is about the marker machine.  For pure-S `V`, `parity_reader_hr` restates
the gaps about real head reduction (`Ski.Fuel.step?`): as differences of the first steps at which
the combinator `K`, placed at the end of the tape, reaches the head. -/
theorem parity_reader (V1 V2 V3 V4 V5 V6' : Term) (R : List Term) (n : Nat) (hn : 2 ≤ n) :
    (∃ t₀ ts st, Run (V6 V1 V2 V3 V4 V5 V6' ++ R) (dew n) t₀ ts st) ∧
    ∀ t₀ ts st, Run (V6 V1 V2 V3 V4 V5 V6' ++ R) (dew n) t₀ ts st →
      (∃ s, ReadsW st [e] [eGap n] s) ∧
      (∃ s, ReadsW st [e, e] [eGap n, eGap n] s) ∧
      (∃ s, ReadsW st [e, d] [eGap n, 1] s) ∧
      (∃ s, ReadsW st [d, e] [1, deGap n] s) := by
  obtain ⟨m, hm | hm⟩ : ∃ m, n = 2 + 2 * m ∨ n = 3 + 2 * m :=
    ⟨(n - 2) / 2, by omega⟩
  · subst hm
    have g1 : eGap (2 + 2 * m) = 12 := if_pos (by omega)
    have g2 : deGap (2 + 2 * m) = 49 := if_pos (by omega)
    rw [g1, g2]
    obtain ⟨y0, y1, y2, y3, y4, J, h⟩ := even_state V1 V2 V3 V4 V5 V6' R m
    refine ⟨⟨_, _, _, h⟩, ?_⟩
    intro t₀ ts st h'
    obtain ⟨-, -, rfl⟩ := Run.det h' h
    exact probes_even y0 y1 y2 y3 y4 J
  · subst hm
    have g1 : eGap (3 + 2 * m) = 11 := if_neg (by omega)
    have g2 : deGap (3 + 2 * m) = 18 := if_neg (by omega)
    rw [g1, g2]
    obtain ⟨y0, y1, y2, y3, y4, y5, J, h⟩ := odd_state V1 V2 V3 V4 V5 V6' R m
    refine ⟨⟨_, _, _, h⟩, ?_⟩
    intro t₀ ts st h'
    obtain ⟨-, -, rfl⟩ := Run.det h' h
    exact probes_odd y0 y1 y2 y3 y4 y5 J

/-- **The parity is read out**: for `n, n' ≥ 2` of different parity, the `e`
after `(de)ⁿ` and the `e` after `(de)ⁿ'` have different gaps (12 versus 11).  That the reader keeps reading after this `e` is
`parity_reader` (probes `e e`, `e d`). -/
theorem parity_separates {n n' : Nat} (h : n % 2 ≠ n' % 2) : eGap n ≠ eGap n' := by
  unfold eGap
  cases Nat.mod_two_eq_zero_or_one n <;> cases Nat.mod_two_eq_zero_or_one n' <;>
    simp_all

/-! ## The bridge: the marker run is the concrete run -/

theorem sub_pure (u : Term) : ∀ {t : Term}, PureS t → sub u t = t
  | _, .S => rfl
  | _, .app hf hx => by simp only [sub, sub_pure u hf, sub_pure u hx]

theorem args_sub_S (u : Term) : ∀ {x : Term}, hdS x = true → args (sub u x) = (args x).map (sub u)
  | S, _ => rfl
  | app f a, h => by
    have ih := args_sub_S u (x := f) h
    simp only [sub, args_app, ih, List.map_append, List.map_cons, List.map_nil]
  | K, h => by simp [hdS] at h
  | I, h => by simp [hdS] at h
where args_app (f x : Term) : args (f ⬝ x) = args f ++ [x] := rfl

theorem args_sub_K (u : Term) : ∀ {x : Term}, hdK x = true →
    args (sub u x) = args u ++ (args x).map (sub u)
  | K, _ => by simp [sub, args, HnfSound.spine]
  | app f a, h => by
    have ih := args_sub_K u (x := f) h
    simp only [sub, args_sub_S.args_app, ih, List.map_append, List.map_cons, List.map_nil,
      List.append_assoc]
  | S, h => by simp [hdK] at h
  | I, h => by simp [hdK] at h

/-- **SHIFT for one read.**  Substituting any term `u` for the frontier turns the marker run
into the concrete run, step for step: after `t` steps the frame is `args u ++ l'[u]`, the frame of
the term `u l'[u]`. -/
theorem ReadIn.frames {t : Nat} {l l' : List Term} (h : ReadIn t l l') (u : Term) :
    frun t (l.map (sub u)) = some (args u ++ l'.map (sub u)) := by
  induction h with
  | @hit x y z r hk =>
    simp only [List.map_cons, frun, fstep, Option.bind_some, args_sub_K u hk, sub,
      List.map_append, List.append_assoc]
  | @step x y z r l' t hs _ ih =>
    simp only [List.map_cons, frun, fstep, Option.bind_some, args_sub_S u hs] at ih ⊢
    simpa only [List.map_append, List.map_cons, sub] using ih

theorem sub_sub {c : Term} (hc : PureS c) (u : Term) :
    ∀ t : Term, sub u (sub (c ⬝ K) t) = sub (c ⬝ u) t
  | K => by simp only [sub, sub_pure u hc]
  | app f x => by simp only [sub, sub_sub hc u f, sub_sub hc u x]
  | S => rfl
  | I => rfl

theorem enter_frames {c : Term} (hc : PureS c) (u : Term) (st : List Term) :
    (enter c st).map (sub u) = args (c ⬝ u) ++ st.map (sub (c ⬝ u)) := by
  have ha : (args c).map (sub u) = args c := by
    have hp := HnfSound.spine_pure hc
    calc (args c).map (sub u) = (args c).map id :=
          List.map_congr_left (fun v hv => sub_pure u (hp v hv))
      _ = args c := List.map_id _
  simp only [enter, List.map_append, List.map_cons, List.map_map, ha, sub]
  have : (sub u ∘ sub (c ⬝ K)) = sub (c ⬝ u) := funext (sub_sub hc u)
  rw [this, show args (c ⬝ u) = args c ++ [u] from rfl, List.append_assoc]
  rfl

/-- **SHIFT for a word.**  Concretely, at a read event the term is `T st[T]` with `T` the unread
tape.  Reading `w` from `st` with gaps `ts` is, for every rest `u`, a run of `Σ ts` frame steps
from the frame of `(tape w u) st[tape w u]` to the frame of `u st'[u]`. -/
theorem ReadsW.frames {st w st' : List Term} {ts : List Nat} (h : ReadsW st w ts st')
    (hw : ∀ c ∈ w, PureS c) (u : Term) :
    frun ts.sum (args (tape w u) ++ st.map (sub (tape w u))) = some (args u ++ st'.map (sub u)) := by
  induction h with
  | nil => rfl
  | @cons st s₁ s₂ c w t ts hr _ ih =>
    have hc : PureS c := hw c (by simp)
    have ih' := ih (fun c' hc' => hw c' (by simp [hc']))
    simp only [tape, List.sum_cons]
    rw [← enter_frames hc, frun_add, hr.frames]
    exact ih'

/-- **The bridge, frames.**  For every concrete rest of the tape `u` and pure-S tail `V`, the
frame run of the concrete term `Rdr (tape w u) V` takes exactly `t₀ + Σ ts` steps to the frame of
`u st[u]`: the rest of the tape at the head, with the marker stack instantiated. -/
theorem Run.frames {V w st : List Term} {t₀ : Nat} {ts : List Nat} (h : Run V w t₀ ts st)
    (hV : ∀ v ∈ V, PureS v) (hw : ∀ c ∈ w, PureS c) (u : Term) :
    frun (t₀ + ts.sum) (args Rdr ++ tape w u :: V) = some (args u ++ st.map (sub u)) := by
  obtain ⟨s₀, r, hr⟩ := h
  have e0 : (start V).map (sub (tape w u)) = args Rdr ++ tape w u :: V := by
    have hR : (args Rdr).map (sub (tape w u)) = args Rdr := rfl
    have hV' : V.map (sub (tape w u)) = V := by
      calc V.map (sub (tape w u)) = V.map id :=
            List.map_congr_left (fun v hv => sub_pure _ (hV v hv))
        _ = V := List.map_id _
    simp only [start, List.map_append, List.map_cons, hR, hV', sub]
  rw [frun_add, ← e0, r.frames]
  exact hr.frames hw u

theorem pure_tape : ∀ {w : List Term} {u : Term}, (∀ c ∈ w, PureS c) → PureS u →
    PureS (tape w u)
  | [], _, _, hu => hu
  | c :: w, _, hw, hu => PureS.app (hw c (by simp)) (pure_tape (fun c' h => hw c' (by simp [h])) hu)

/-- **The bridge, head reduction.**  For every pure-S rest of the tape `u` and pure-S tail `V`,
head reduction (`Ski.Fuel.iter`) of the term `Rdr (tape w u) V₁ ⋯` reaches, in exactly
`t₀ + Σ ts` steps, the term `u st[u]` (`u` applied to the stack with the marker replaced by `u`). -/
theorem Run.iter {V w st : List Term} {t₀ : Nat} {ts : List Nat} (h : Run V w t₀ ts st)
    (hV : ∀ v ∈ V, PureS v) (hw : ∀ c ∈ w, PureS c) {u : Term} (hu : PureS u) :
    _root_.iter (t₀ + ts.sum) ((tape w u :: V).foldl Term.app Rdr) =
      some ((st.map (sub u)).foldl Term.app u) := by
  have ht : (tape w u :: V).foldl Term.app Rdr = (args Rdr ++ tape w u :: V).foldl Term.app S := by
    rw [List.foldl_append]; rfl
  have hp : PureS ((args Rdr ++ tape w u :: V).foldl Term.app S) := by
    rw [← ht]
    have : ∀ (l : List Term) (f : Term), PureS f → (∀ v ∈ l, PureS v) → PureS (l.foldl Term.app f) := by
      intro l
      induction l with
      | nil => intro f hf _; exact hf
      | cons v l ih =>
        intro f hf hl
        exact ih _ (PureS.app hf (hl v (by simp))) (fun v' hv' => hl v' (by simp [hv']))
    exact this _ _ pure_Rdr (by
      intro v hv
      simp only [List.mem_cons] at hv
      rcases hv with rfl | hv
      · exact pure_tape hw hu
      · exact hV v hv)
  rw [ht, iter_eq_frun hp, args_foldl, h.frames hV hw u]
  have hu' : (args u).foldl Term.app S = u := (HnfSound.pure_eq_foldl hu).symm
  simp only [Option.map_some, List.foldl_append, hu']

/-! ## The bridge on terms, with first arrival of the frontier

Every seat before a hit has head `S`, so the frame step is the `S`-contraction of
`Ski.Fuel.step?` on the folded term, whatever the seat contains (no purity needed).  At the hit the
seat has head `K`, so the term after the step has the frontier at its head.  With `u = K` this
is a statement about head reduction of a closed SKI term: `K` first reaches the head exactly at
the read event. -/

theorem iter_add : ∀ (a b : Nat) (t : Term),
    _root_.iter (a + b) t = (_root_.iter a t).bind (_root_.iter b)
  | 0, b, t => by simp [_root_.iter]
  | a + 1, b, t => by
    rw [Nat.succ_add]
    simp only [_root_.iter]
    cases step? t with
    | none => rfl
    | some t' => exact iter_add a b t'

theorem hdS_foldl : ∀ (l : List Term) {f : Term}, hdS f = true → hdS (l.foldl Term.app f) = true
  | [], _, h => h
  | _ :: l, _, h => hdS_foldl l (f := _ ⬝ _) h

theorem hdK_foldl : ∀ (l : List Term) {f : Term}, hdK f = true → hdK (l.foldl Term.app f) = true
  | [], _, h => h
  | _ :: l, _, h => hdK_foldl l (f := _ ⬝ _) h

theorem sub_hdS (u : Term) : ∀ {x : Term}, hdS x = true →
    sub u x = ((args x).map (sub u)).foldl Term.app S
  | S, _ => rfl
  | app f a, h => by
    rw [sub, sub_hdS u (x := f) h, args_sub_S.args_app]
    simp [List.foldl_append]
  | K, h => by simp [hdS] at h
  | I, h => by simp [hdS] at h

theorem sub_hdK (u : Term) : ∀ {x : Term}, hdK x = true →
    sub u x = ((args x).map (sub u)).foldl Term.app u
  | K, _ => rfl
  | app f a, h => by
    rw [sub, sub_hdK u (x := f) h, args_sub_S.args_app]
    simp [List.foldl_append]
  | S, h => by simp [hdK] at h
  | I, h => by simp [hdK] at h

/-- The head step of a folded frame is the frame step, for any seat. -/
theorem step?_frame' (x y z : Term) (r : List Term) :
    step? ((x :: y :: z :: r).foldl Term.app S) = some (r.foldl Term.app (x ⬝ z ⬝ (y ⬝ z))) := by
  have h0 : step? (S ⬝ x ⬝ y ⬝ z) = some (x ⬝ z ⬝ (y ⬝ z)) := rfl
  exact step?_foldl h0 r

theorem fold_step {u x f : Term} (y z : Term) (r : List Term)
    (hx : sub u x = ((args x).map (sub u)).foldl Term.app f) :
    (r.map (sub u)).foldl Term.app (sub u x ⬝ sub u z ⬝ (sub u y ⬝ sub u z)) =
      ((args x ++ z :: (y ⬝ z) :: r).map (sub u)).foldl Term.app f := by
  rw [hx]
  simp [List.foldl_append, sub]

/-- **One read on terms.**  For every `u`, head reduction of the folded frame `l[u]` reaches
`u l'[u]` in exactly `t` steps, and every earlier term has head `S`. -/
theorem ReadIn.terms {t : Nat} {l l' : List Term} (h : ReadIn t l l') (u : Term) :
    _root_.iter t ((l.map (sub u)).foldl Term.app S) = some ((l'.map (sub u)).foldl Term.app u) ∧
    ∀ k, k < t → ∃ v, _root_.iter k ((l.map (sub u)).foldl Term.app S) = some v ∧ hdS v = true := by
  induction h with
  | @hit x y z r hk =>
    refine ⟨?_, ?_⟩
    · show (step? _).bind (_root_.iter 0) = _
      simp only [List.map_cons]
      rw [step?_frame']
      simp only [Option.bind_some, _root_.iter]
      rw [fold_step y z r (sub_hdK u hk)]
    · intro k hk'
      have : k = 0 := by omega
      subst this
      exact ⟨_, rfl, hdS_foldl _ rfl⟩
  | @step x y z r l' t hs _ ih =>
    have hstep : step? (((x :: y :: z :: r).map (sub u)).foldl Term.app S) =
        some (((args x ++ z :: (y ⬝ z) :: r).map (sub u)).foldl Term.app S) := by
      simp only [List.map_cons]
      rw [step?_frame', fold_step y z r (sub_hdS u hs)]
    refine ⟨?_, ?_⟩
    · simp only [_root_.iter, hstep, Option.bind_some]
      exact ih.1
    · intro k hk'
      cases k with
      | zero => exact ⟨_, rfl, hdS_foldl _ rfl⟩
      | succ j =>
        simp only [_root_.iter, hstep, Option.bind_some]
        exact ih.2 j (by omega)

theorem enter_term {c : Term} (hc : PureS c) (T : Term) (st : List Term) :
    ((enter c st).map (sub T)).foldl Term.app S = (st.map (sub (c ⬝ T))).foldl Term.app (c ⬝ T) := by
  rw [enter_frames hc, List.foldl_append]
  have : (args (c ⬝ T)).foldl Term.app S = c ⬝ T := by
    rw [args_sub_S.args_app, List.foldl_append]
    have hc' : (args c).foldl Term.app S = c := (HnfSound.pure_eq_foldl hc).symm
    simp [hc']
  rw [this]

/-- **A word on terms.**  From the term `(tape w u) st[tape w u]` (a read event), head reduction
reaches `u st'[u]` in exactly `Σ ts` steps, and every earlier term has head `S`. -/
theorem ReadsW.terms {st w st' : List Term} {ts : List Nat} (h : ReadsW st w ts st')
    (hw : ∀ c ∈ w, PureS c) (u : Term) :
    _root_.iter ts.sum ((st.map (sub (tape w u))).foldl Term.app (tape w u)) =
      some ((st'.map (sub u)).foldl Term.app u) ∧
    ∀ k, k < ts.sum → ∃ v, _root_.iter k ((st.map (sub (tape w u))).foldl Term.app (tape w u)) =
      some v ∧ hdS v = true := by
  induction h with
  | nil => exact ⟨rfl, fun k hk => absurd hk (by simp)⟩
  | @cons st s₁ s₂ c w t ts hr _ ih =>
    have hc : PureS c := hw c (by simp)
    have ih' := ih (fun c' hc' => hw c' (by simp [hc']))
    have hr' := hr.terms (tape w u)
    rw [enter_term hc] at hr'
    simp only [tape, List.sum_cons]
    refine ⟨?_, ?_⟩
    · rw [iter_add, hr'.1, Option.bind_some]
      exact ih'.1
    · intro k hk
      cases Nat.lt_or_ge k t with
      | inl hlt => exact hr'.2 k hlt
      | inr hge =>
        obtain ⟨j, rfl⟩ : ∃ j, k = t + j := ⟨k - t, by omega⟩
        rw [iter_add, hr'.1, Option.bind_some]
        exact ih'.2 j (by omega)

/-- **The bridge on terms.**  For a pure-S tail `V`, a pure-S word `w` and every rest of the tape
`u`, head reduction (`Ski.Fuel.step?`) of `Rdr (tape w u) V₁ ⋯` reaches `u st[u]` in exactly
`t₀ + Σ ts` steps, and every earlier term has head `S`. -/
theorem Run.terms {V w st : List Term} {t₀ : Nat} {ts : List Nat} (h : Run V w t₀ ts st)
    (hV : ∀ v ∈ V, PureS v) (hw : ∀ c ∈ w, PureS c) (u : Term) :
    _root_.iter (t₀ + ts.sum) ((tape w u :: V).foldl Term.app Rdr) =
      some ((st.map (sub u)).foldl Term.app u) ∧
    ∀ k, k < t₀ + ts.sum → ∃ v, _root_.iter k ((tape w u :: V).foldl Term.app Rdr) = some v ∧
      hdS v = true := by
  obtain ⟨s₀, r, hr⟩ := h
  have e0 : (tape w u :: V).foldl Term.app Rdr =
      ((start V).map (sub (tape w u))).foldl Term.app S := by
    have hV' : V.map (sub (tape w u)) = V := by
      calc V.map (sub (tape w u)) = V.map id :=
            List.map_congr_left (fun v hv => sub_pure _ (hV v hv))
        _ = V := List.map_id _
    have hR : (args Rdr).map (sub (tape w u)) = args Rdr := rfl
    simp only [start, List.map_append, List.map_cons, hR, hV', sub, List.foldl_append]
    rfl
  have h1 := r.terms (tape w u)
  have h2 := hr.terms hw u
  rw [e0]
  refine ⟨?_, ?_⟩
  · rw [iter_add, h1.1, Option.bind_some]
    exact h2.1
  · intro k hk
    cases Nat.lt_or_ge k t₀ with
    | inl hlt => exact h1.2 k hlt
    | inr hge =>
      obtain ⟨j, rfl⟩ : ∃ j, k = t₀ + j := ⟨k - t₀, by omega⟩
      rw [iter_add, h1.1, Option.bind_some]
      exact h2.2 j (by omega)

/-- `FirstK t N`: under head reduction, the combinator `K` is at the head of the `N`-th reduct of
`t` and at the head of no earlier reduct (all of which exist). -/
def FirstK (t : Term) (N : Nat) : Prop :=
  (∃ v, _root_.iter N t = some v ∧ hdK v = true) ∧
  ∀ k, k < N → ∃ v, _root_.iter k t = some v ∧ hdK v = false

theorem FirstK.cast {t : Term} {a b : Nat} (h : FirstK t a) (e : a = b) : FirstK t b := e ▸ h

theorem sub_K : ∀ t : Term, sub K t = t
  | K => rfl
  | app f x => by simp only [sub, sub_K f, sub_K x]
  | S => rfl
  | I => rfl

/-- **First arrival.**  Put the combinator `K` itself at the end of the tape.  For a pure-S tail
and word, `K` first reaches the head of `Rdr (tape w K) V₁ ⋯` under head reduction exactly at step
`t₀ + Σ ts`: the read event of the marker run is the first arrival of the end of the tape. -/
theorem Run.firstK {V w st : List Term} {t₀ : Nat} {ts : List Nat} (h : Run V w t₀ ts st)
    (hV : ∀ v ∈ V, PureS v) (hw : ∀ c ∈ w, PureS c) :
    FirstK ((tape w K :: V).foldl Term.app Rdr) (t₀ + ts.sum) := by
  have ⟨h1, h2⟩ := h.terms hV hw K
  refine ⟨⟨_, h1, hdK_foldl _ rfl⟩, fun k hk => ?_⟩
  obtain ⟨v, hv, hs⟩ := h2 k hk
  exact ⟨v, hv, hdK_of_hdS hs⟩

theorem pure_dew : ∀ n, ∀ c ∈ dew n, PureS c
  | 0, _, h => by simp [dew] at h
  | n + 1, c, h => by
    simp only [dew, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | rfl | rfl
    · exact pure_dew n c h
    · exact pure_d
    · exact pure_e

theorem pure_dew_app (n : Nat) {l : List Term} (hl : ∀ c ∈ l, PureS c) :
    ∀ c ∈ dew n ++ l, PureS c := by
  intro c hc
  rcases List.mem_append.mp hc with h | h
  · exact pure_dew n c h
  · exact hl c h

/-- The reader on the tape `w` ended by the combinator `K`, with tail `V`. -/
def hr (V w : List Term) : Term := (tape w K :: V).foldl Term.app Rdr

/-- **The parity reader, on head reduction.**  For pure-S `V₁ … V₆` and `R`, and `n ≥ 2`, let `N`
be the step at which `K`, put at the end of the tape `(de)ⁿ`, first reaches the head of
`Rdr (tape (de)ⁿ K) V₁ ⋯` under head reduction (`Ski.Fuel.step?`).  Then on the tapes
`(de)ⁿ e`, `(de)ⁿ e e`, `(de)ⁿ e d` and `(de)ⁿ d e`, each ended by `K`, `K` first reaches the head
at `N + g`, `N + g + g`, `N + g + 1` and `N + 1 + g'`, where `g = eGap n` (12 for even `n`, 11 for
odd) and `g' = deGap n` (49 / 18).  Composed from `parity_reader`, `Run.extend` and `Run.firstK`. -/
theorem parity_reader_hr (V1 V2 V3 V4 V5 V6' : Term) (R : List Term)
    (hV : ∀ v ∈ V6 V1 V2 V3 V4 V5 V6' ++ R, PureS v) (n : Nat) (hn : 2 ≤ n) :
    ∃ N, FirstK (hr (V6 V1 V2 V3 V4 V5 V6' ++ R) (dew n)) N ∧
      FirstK (hr (V6 V1 V2 V3 V4 V5 V6' ++ R) (dew n ++ [e])) (N + eGap n) ∧
      FirstK (hr (V6 V1 V2 V3 V4 V5 V6' ++ R) (dew n ++ [e, e])) (N + eGap n + eGap n) ∧
      FirstK (hr (V6 V1 V2 V3 V4 V5 V6' ++ R) (dew n ++ [e, d])) (N + eGap n + 1) ∧
      FirstK (hr (V6 V1 V2 V3 V4 V5 V6' ++ R) (dew n ++ [d, e])) (N + 1 + deGap n) := by
  obtain ⟨⟨t₀, ts, st, h⟩, hall⟩ := parity_reader V1 V2 V3 V4 V5 V6' R n hn
  obtain ⟨⟨s1, p1⟩, ⟨s2, p2⟩, ⟨s3, p3⟩, ⟨s4, p4⟩⟩ := hall t₀ ts st h
  have pe : ∀ c ∈ [e], PureS c := by simp [pure_e]
  have pee : ∀ c ∈ [e, e], PureS c := by simp [pure_e]
  have ped : ∀ c ∈ [e, d], PureS c := by simp [pure_e, pure_d]
  have pde : ∀ c ∈ [d, e], PureS c := by simp [pure_e, pure_d]
  refine ⟨t₀ + ts.sum, h.firstK hV (pure_dew n), ?_, ?_, ?_, ?_⟩
  · exact ((h.extend p1).firstK hV (pure_dew_app n pe)).cast (by simp [List.sum_append]; omega)
  · exact ((h.extend p2).firstK hV (pure_dew_app n pee)).cast (by simp [List.sum_append]; omega)
  · exact ((h.extend p3).firstK hV (pure_dew_app n ped)).cast (by simp [List.sum_append]; omega)
  · exact ((h.extend p4).firstK hV (pure_dew_app n pde)).cast (by simp [List.sum_append]; omega)

end ParityReader
