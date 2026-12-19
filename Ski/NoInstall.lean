import Ski.ReloadKeep
import Ski.StallLaw
open Term HnfS

/-!
# Goal Q, stage 4: the copy that the zero branch is handed is never a store base before it is run

Notes: `notes/P3-ORBIT-ALGEBRA.md` (Goal Q).  In the zero branch (`ReloadBase.zero`) the base program `C` is
called as `C ⬝ n ⬝ R` with `n = nn (J C ⬝ G) = S ⬝ S ⬝ (S ⬝ (S ⬝ S ⬝ C) ⬝ G)` and `R = G ⬝ n`, `G = vk qf (oo q t)`
(so `R = rr q t (J C ⬝ G)`).  The visitor `n` holds a copy of `C`.  An endless run needs `C` to put, in front of
`R`, a holder of a store `mus (ba e C') m` whose base `C'` is again such a program.

**Model.**  The copy of `C` inside `n` is marked by the variable `c₀ = x 0` and the reader `G` by `x 1`
(`StallLaw.Tm`); `C` itself is any closed term (`cl C`).  The open head run `trun` steps only `S`-headed terms, so
it stops at the first term whose head is not S — the FIRST contact (the copy is run, or the reader; in
particular every `R`-headed term `R ⬝ …`).  By `StallLaw.lift` each open run of `k` steps is, under `c₀ := C`,
`x 1 := G`, the real head run of `k` steps from `C ⬝ n ⬝ R` (`install_image`). The open run ALSO stops when an S-headed term has too few arguments; then the real zero branch continues into the trailing arguments r', which this module does not model (e.g. C = S: trun 1 (st S) = none). The result covers the run of C ⬝ n ⬝ R with nothing after it.

**Proved here** (every closed `C`, every term `G`, every `k`, every open `E`, `C'`, every `m`):
* `Ok` (an invariant): the copy occurs only as `c₀ ⬝ a`, `S ⬝ S ⬝ c₀ ⬝ a` or `S ⬝ (S ⬝ S ⬝ c₀) ⬝ a`, i.e. only as
  the program already applied to something (or inside the untouched cell `J c₀ ⬝ a`).  `ok_start`, `ok_step`, `ok_run`.
* `arg_ok`: every argument in an `Ok` term is `Ok`, or `c₀` (inside `S S c₀`), or `S S c₀` (inside `J c₀`); as
  `J c₀ = S ⬝ (S ⬝ S ⬝ c₀)` is none of these (`not_ok_J`), `J c₀` is never an argument.
* `base_ok`: the base `C'` of every store `tba E C'` in a term of the open run satisfies `Ok`: it holds the copy
  only applied (`c₀ ⬝ a`, …).  `no_copy_base`: so no store `tmus (tba E c₀) m` (any `E`, `m`) has the copy as
  its base (`tmus`, `tba` are `mus`, `ba` with open entries: `inst_store`).
* `install_image`: for each open run of `k` steps, the real run of `k` steps from `C ⬝ n ⬝ R` ends at its
  instance, and the open end has the properties above.  These are properties of the MARKED term: the real term
  may still contain `C` as a subterm made in another way (e.g. built by the closed part of `C`).
* `cb_open`: not vacuous: the written base `cb Y` (any closed `Y`, e.g. a store) reaches the reader with a
  holder of `Y` at its first contact; its store base is written, not the copy.

**Not proved.**  Nothing after the first contact: once the copy is run (`C ⬝ a ⬝ …` at the head) its closed
parts become terms of the run and may rebuild anything; once the reader runs, likewise.  Nothing about a base
`C'` BUILT by the closed part of `C` (a closed self-reproduction), nor about `C'` of the form `W ⬝ (C ⬝ a)`.  So the
stage-3 question (does an endless installing `C` exist?) is NOT decided here: this narrows it to the routes
"run the copy", "build `C'` from closed parts", "use `C` applied".  No endless run, nothing about universality.
-/

namespace NoInstall
open StallLaw (Tm cl inst tstep thdS trun ton lift inst_cl)
open SteeredLoop (J)
open SameCopy (ba nn)
open StackTable (mu fm)
open MuPair (mus)

local infixl:100 " ⋆ " => Tm.app

/-- The marked copy. -/
abbrev c₀ : Tm := .x 0

/-- The invariant: `c₀` only as the function part `c₀ ⬝ a`, or in `S S c₀ ⬝ a`, `S (S S c₀) ⬝ a`. -/
inductive Ok : Tm → Prop
  | S : Ok .S
  | K : Ok .K
  | I : Ok .I
  | x (i : Nat) : Ok (.x (i + 1))
  | app {f a : Tm} : Ok f → Ok a → Ok (f ⋆ a)
  | c0 {a : Tm} : Ok a → Ok (c₀ ⋆ a)
  | ss {a : Tm} : Ok a → Ok (.S ⋆ .S ⋆ c₀ ⋆ a)
  | u {a : Tm} : Ok a → Ok (.S ⋆ (.S ⋆ .S ⋆ c₀) ⋆ a)

theorem ok_cl : ∀ t : Term, Ok (cl t)
  | .S => .S
  | .K => .K
  | .I => .I
  | .app f a => .app (ok_cl f) (ok_cl a)

theorem not_ok_c0 : ¬ Ok c₀ := fun h => by cases h
theorem not_ok_ssc : ¬ Ok (.S ⋆ .S ⋆ c₀) := fun h => by
  cases h with
  | app _ h => exact not_ok_c0 h
theorem not_ok_J : ¬ Ok (.S ⋆ (.S ⋆ .S ⋆ c₀)) := fun h => by
  cases h with
  | app _ h => exact not_ok_ssc h

/-- A head step at the root is an `S` contraction. -/
theorem redex {f a t' : Tm} (h : tstep (f ⋆ a) = some t') (h1 : tstep f = none) :
    ∃ y z, f = .S ⋆ y ⋆ z ∧ t' = y ⋆ a ⋆ (z ⋆ a) := by
  simp only [tstep, h1] at h
  match f, h with
  | .app (.app .S y) z, h => exact ⟨y, z, rfl, (Option.some.inj h).symm⟩

/-- **The step keeps the invariant.** -/
theorem ok_step : ∀ {t t' : Tm}, tstep t = some t' → Ok t → Ok t'
  | .S, _, h, _ | .K, _, h, _ | .I, _, h, _ | .x _, _, h, _ => by simp [tstep] at h
  | .app f a, t', h, hok => by
    cases h1 : tstep f with
    | some f' =>
      simp only [tstep, h1, Option.some.injEq] at h
      subst h
      cases hok with
      | app hf ha => exact .app (ok_step h1 hf) ha
      | c0 _ => simp [tstep] at h1
      | ss _ => simp [tstep] at h1
      | u _ => simp [tstep] at h1
    | none =>
      obtain ⟨y, z, rfl, rfl⟩ := redex h h1
      cases hok with
      | app hf ha =>
        cases hf with
        | app hf1 hz =>
          cases hf1 with
          | app _ hy => exact .app (.app hy ha) (.app hz ha)
        | u hz => exact .app (.ss ha) (.app hz ha)
      | ss ha => exact .app (.app .S ha) (.c0 ha)

theorem ok_run : ∀ {k : Nat} {t v : Tm}, trun k t = some v → Ok t → Ok v
  | 0, _, _, h, hok => by simp only [trun, Option.some.injEq] at h; exact h ▸ hok
  | k + 1, t, v, h, hok => by
    cases hs : thdS t with
    | false => simp [trun, hs] at h
    | true =>
      cases h1 : tstep t with
      | none => simp [trun, hs, h1] at h
      | some t₁ =>
        simp only [trun, hs, h1, if_true, Option.bind_some] at h
        exact ok_run h (ok_step h1 hok)

/-! ## No store on the copy -/

/-- `s` is a subterm of `t`. -/
inductive Sb (s : Tm) : Tm → Prop
  | refl : Sb s s
  | left {f a : Tm} : Sb s f → Sb s (f ⋆ a)
  | right {f a : Tm} : Sb s a → Sb s (f ⋆ a)

theorem Sb.trans {r s t : Tm} (h : Sb r s) (h' : Sb s t) : Sb r t := by
  induction h' with
  | refl => exact h
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

/-- In an `Ok` term every argument is `Ok`, or is `c₀` (in `S S c₀`), or is `S S c₀` (in `J c₀`). -/
theorem arg_ok {t : Tm} (hok : Ok t) : ∀ {f a : Tm}, Sb (f ⋆ a) t → Ok a ∨ a = c₀ ∨ a = .S ⋆ .S ⋆ c₀ := by
  induction hok with
  | S | K | I | x _ => intro f a h; cases h
  | app _ hb ihf iha =>
    intro f a h
    cases h with
    | refl => exact .inl hb
    | left h => exact ihf h
    | right h => exact iha h
  | c0 hb ih =>
    intro f a h
    cases h with
    | refl => exact .inl hb
    | left h => cases h
    | right h => exact ih h
  | ss hb ih =>
    intro f a h
    cases h with
    | refl => exact .inl hb
    | left h =>
      cases h with
      | refl => exact .inr (.inl rfl)
      | left h => cases h with
        | refl => exact .inl .S
        | left h => cases h
        | right h => cases h
      | right h => cases h
    | right h => exact ih h
  | u hb ih =>
    intro f a h
    cases h with
    | refl => exact .inl hb
    | left h =>
      cases h with
      | refl => exact .inr (.inr rfl)
      | left h => cases h
      | right h => cases h with
        | refl => exact .inr (.inl rfl)
        | left h => cases h with
          | refl => exact .inl .S
          | left h => cases h
          | right h => cases h
        | right h => cases h
    | right h => exact ih h

/-- `J` and `ba` with open entries. -/
def tJ (X : Tm) : Tm := .S ⋆ (.S ⋆ .S ⋆ X)
def tba (E X : Tm) : Tm := .S ⋆ (.S ⋆ (tJ E ⋆ (.S ⋆ .S))) ⋆ tJ X
def tfm (y : Tm) : Tm := .S ⋆ (.S ⋆ (cl Launch.T3 ⋆ (.S ⋆ (cl Launch.T3 ⋆ y))))
def tmu (y : Tm) : Tm := .S ⋆ (.S ⋆ cl Launch.F1) ⋆ tJ (tfm y)
def tmus (b : Tm) : Nat → Tm
  | 0 => b
  | m + 1 => tmu (tmus b m)

/-- The open store is the store: `inst` takes `tmus (tba E X) m` to `mus (ba E' X') m`. -/
theorem inst_store (e : Nat → Term) (E X : Tm) : ∀ m, inst e (tmus (tba E X) m) = mus (ba (inst e E) (inst e X)) m
  | 0 => rfl
  | m + 1 => by
    simp only [tmus, mus, tmu, tfm, tJ, inst, inst_cl, inst_store e E X m]; rfl

theorem sb_tmus (b : Tm) : ∀ m, Sb b (tmus b m)
  | 0 => .refl
  | m + 1 => .right (.right (.right (.right (.right (.right (.right (.right (sb_tmus b m))))))))

/-- **The base of every store in an `Ok` term is `Ok`**: it holds the copy only applied. -/
theorem base_ok {v E C' : Tm} (hv : Ok v) (h : Sb (tba E C') v) : Ok C' := by
  have h1 : Sb (.S ⋆ .S ⋆ C') v := Sb.trans (.right .refl) (Sb.trans (.right .refl) h)
  rcases arg_ok hv h1 with hC | rfl | rfl
  · exact hC
  · rcases arg_ok hv h with h3 | h3 | h3
    · exact absurd h3 not_ok_J
    · cases h3
    · cases h3
  · rcases arg_ok hv h with h3 | h3 | h3
    · cases h3 with
      | app _ h => cases h with
        | app _ h => exact absurd h not_ok_ssc
    · cases h3
    · cases h3

/-- **No store whose base is the copy.** -/
theorem no_copy_base {v : Tm} (hv : Ok v) (E : Tm) (m : Nat) : ¬ Sb (tmus (tba E c₀) m) v :=
  fun h => not_ok_c0 (base_ok hv (Sb.trans (sb_tmus _ m) h))

/-! ## The zero branch -/

/-- The visitor `n` with the copy marked, and the start `C ⬝ n ⬝ (G ⬝ n)`. -/
def nh : Tm := .S ⋆ .S ⋆ (.S ⋆ (.S ⋆ .S ⋆ c₀) ⋆ .x 1)
def st (C : Term) : Tm := cl C ⋆ nh ⋆ (.x 1 ⋆ nh)
/-- The real entries: the copy is `C`, the reader is `G`. -/
def ev (C G : Term) : Nat → Term := fun i => if i = 0 then C else G

theorem ok_start (C : Term) : Ok (st C) :=
  have hn : Ok nh := .app (.app .S .S) (.u (.x 0))
  .app (.app (ok_cl C) hn) (.app (.x 0) hn)

theorem inst_start (C G : Term) : inst (ev C G) (st C) = C ⬝ nn (J C ⬝ G) ⬝ (G ⬝ nn (J C ⬝ G)) := by
  simp only [st, nh, inst, inst_cl]; rfl

/-- **Up to the first contact, in the real zero branch.**  Every open run of `k` steps is the real run of `k`
steps from `C ⬝ n ⬝ R`; every term on it holds the copy only applied, has no store on the copy, and every store
in it has an `Ok` base. -/
theorem install_image (C G : Term) {k : Nat} {v : Tm} (h : trun k (st C) = some v) :
    ParityStack.Hd k (C ⬝ nn (J C ⬝ G) ⬝ (G ⬝ nn (J C ⬝ G))) (inst (ev C G) v) ∧ Ok v ∧
      (∀ E m, ¬ Sb (tmus (tba E c₀) m) v) ∧ (∀ E C', Sb (tba E C') v → Ok C') := by
  have hv := ok_run h (ok_start C)
  exact ⟨inst_start C G ▸ lift (ev C G) h, hv, no_copy_base hv, fun _ _ => base_ok hv⟩

/-- Not vacuous: the written base `cb Y` reaches the reader with a holder of `Y` and two more arguments (first contact, 4 steps; `ReloadBase.cb_rule`). -/
theorem cb_open (Y : Term) :
    trun 4 (st (ReloadBase.cb Y)) = some (.x 1 ⋆ nh ⋆ (.S ⋆ (cl Launch.T3 ⋆ cl Y) ⋆ (.x 1 ⋆ nh)) ⋆
      (.S ⋆ (.x 1 ⋆ nh) ⋆ (.S ⋆ (cl Launch.T3 ⋆ cl Y) ⋆ (.x 1 ⋆ nh))) ⋆ (nh ⋆ (.x 1 ⋆ nh))) := rfl

end NoInstall
