import Ski.CompactCounter
import Ski.FirstCall
import Ski.Eden
open Term HnfS
open SteeredLoop (on)

/-!
# Routes: a ladder for an applied stack, a two-count zip under the caller, the slot pins inside the first-call law,
# and where handles and sealed pairs are born

Head reduction only (`ParityStack.Hd`); every fixed part is a pure S-term.  Built on `Ski/BorrowCounter.lean` (the
callers `Y`, `Y∘Q`, the loader `R`, `P = S Y`, `To`) and `Ski/CompactCounter.lean` (`V`, `V_rule`, `redirect`,
`calls_first`, `calls_second`).  Every run below was derived by hand from `S a b c r → a c (b c) r` and is pinned by
`.of_runH rfl` with symbolic parameters, or is an induction over such runs, or a law proved over all head runs.

THE LADDER (`Lad`, `rungs`, `ladder`, `ladder_to`, `resume`, `ladder_call`, `rung_skip`).  A stack of `n` uniform
units `S S x` (any fixed `x`) on a bare rest, called on any `L`, hands its base `W` exactly `n` arguments in exactly
`2 n` steps: the next term is `W L` on the residues `x A_0 L, …, x A_(n-1) L` (`A_i` the stack of height `i`, lowest
first) and nothing else.  It is a transfer (a stack height becomes a number of arguments of the base), not a test:
nothing reads that number.  Prior art: one unit is the unit rule `ForLoop.u_rule` (used here); "a stack of transparent
wrappers hands the visitor down" is `PausedCounter.wrap_rule`.  It is not the transfer `S (S W)` of `Eden.lazy_birth`
(there the passenger gains the arguments; here the base does and the passenger `L` gains none), and its unit is not
one of the counter's applied places.  New here: the stack of `n` uniform units on a bare rest for any `x`, the exact
residue list, `resume` (`x = S`: each residue is a handle on a lower stack), `ladder_call` (under `Y∘Q`).

THE ZIP (`cu`, `Zs`, `cu_rule`, `zip_round`, `zip_exit`, `two_rounds`, `zip_le`, `zip_gt`, `zip`, `cu_leaves`,
`Zs_leaves`).  With `P = S Y`, the unit `cu = S (S P)` and the tower `Zs e 0 = e`, `Zs e (n+1) = cu (S (Zs e n))`: for
all terms `e₁`, `e₂`, `y`, `y'` and all `a`, `b`, from the state `Y (S (Zs e₁ a) y (S (Zs e₂ b) y'))`:
 * if `a ≤ b`, after exactly `18 a + 6` head steps the term is `e₁ (S (Zs e₂ (b − a)) w)` on exactly `10 a + 4`
   further arguments;
 * if `b < a`, after exactly `18 b + 15` steps it is `e₂ (S (Zs e₁ (a − b − 1)) w)` on exactly `10 b + 9` arguments;
in both branches for SOME term `w`: `w` is only given existentially (for `a = 0` it is `y'`, for `b = 0 < a` it is
`S e₂ y'`; in general it holds the exit and the earlier handles).  The remainder is handed over as a handle on what is
left of the other tower.  This is `PausedCounter.cancel` under an IDLE caller: the units name the caller (`cu`
contains `S Y`), `Y` only calls, and the three arguments it supplies are never used (they are three of the five
trailing arguments of every round); 18 steps and 10 arguments per cancelled pair against 10 steps there.  It is a
destructive subtraction with a sign exit: the shorter tower is consumed, of the longer one only the difference survives
(`b − a`, or `a − b − 1`).  Both operands are prepaid towers in which each rest stands inside one `S`; the
continuations `e₁`, `e₂` are the BASES of the towers, i.e. parts of the data, not a fixed comparing term.

THE SLOT (`slot_token`, `both_bare`, `peel`, `slot_inv`, `slot_token_marked`, `slot_in_law`).  In the count `V t W`
(slot `t`, rest `W`) under `Y∘Q` the token in the slot is called on the bare rest `W` (`slot_token`, 14 steps).  This
is the second branch of the first-call law `FirstCall.first_call_inv`, not an exception to it: the marked state
`Y (Q (V K W))`, `W` free of `K`, is an `Inv` start for the class of `W`, because the rest stands DIRECTLY BEHIND the
token (`slot_inv`); the law then returns "the first argument contains the token or is `W`-headed", and the pinned first
argument is `W` itself (`slot_in_law`).  `both_bare`: with a second count in the slot, a fixed token is called on both
bare rests (the second is outside the law, which speaks of the first argument only); `peel`: with the token
`S (S R)` one caller round goes from the state of `V (V t rB) rA` to the state of `rB rA`: it peels, it does not
alternate.

BIRTH LAWS (`born_atomic_step`, `born_atomic`, `handle_born`, `seal_born`, `handle_at_head`, `handle_behind`).  A node
`f ⬝ x` with `f` an ATOM that is present after a head run and absent before was created at a term `S f b x …` (step to
`f x (b x) …`: the node is the head part) or at a term `S a f x …` (step to `a x (f x) …`: the node is the entry
directly behind `x`); no hypothesis on marks, purity or position.  So a handle `S r` is created at `S S b r …` (then
`r` is called at the next step) or at `S a S r …` (the handle is the entry directly behind the bare `r`); and the
product `r ⬝ x` (`r` bare) is formed only by a call of `r` on `x` or at `S a r x …`.

SCOPE PINS.  `handle_delivered`: `S (S x) S r t ⇒² x (S r) (r (S r)) t` for every `x`: a handle on a bare entry is
delivered as the first entry of an arbitrary unit `x`, and the entry `r` is never at the head (`handle_delivered_marked`)
— so "forming `S r` puts `r` at the head" is false as a general law.  `seal_sigma`: `S S r σ L ⇒² σ L (r σ L)`: an entry
`σ` between `r` and `L` can leave by going to the head, `r` sealed with `σ` and not called.  Also `seal_adjacent`,
`seal_called`, `refresh`, `trace`, and the end terms `wrap_V`, `wrap_VS`, `wrap_T3`, `two_calls_2`, `a2_handle`
(forming `S r` at `x = S` is `ForLoop.u_rule` at `c = S`; the first of the two calls is `ForLoop.u_rule` again).

THE ORIGINALS LAW (`originals_apart`, `originals_never_sealed`, `originals_never_sealed_run`, from
`SpineQueue.trk_order`).  Two original entries with exactly one entry between them at the start are never the second
and third entry of one term of the run; with `seal_born`, the original rest is never sealed with the original live
entry.  It does NOT cover copies: a rest is copied whenever it is a third entry.  `live_inv`, `seal_unit_clean`: from
`m ⬝ L`, `m` free of the live mark and nothing behind `L`, no term holding the mark is ever applied to a term free of
it; so at a sealing step `S a r L` the first entry `a` holds no copy of `L`.

CLOSED (answer no): `SealClosed.copies_no`.  The question: for `F`, `σ` free of `K` and `I`, `F` not the atom `S`,
does some term of the head run from `F K σ I` contain the node `K ⬝ I`?  The answer: no term of that run contains
it.  Eight compound units were worked by hand before the proof (`S S`, `S S S`, `S (S S)`, `S S (S S)`,
`S (S S) S`, `S (S S) (S S)`, `S (S (S S))`, `S (S S S)`) and stayed clear.  For the reduction (no, whenever `F K σ`
is not dangerous, a property of the head run of `F K σ` alone) see `Seal`; for why `σ` must be free of `I`, see
`Seal.header_needs_I_free`.

WHAT THIS IS NOT.  Nothing here compares the borrow counter's applied places (the zip's operands are prepaid towers,
the ladder's unit is `S S x`).  No claim about universality.

AFTER REVIEW (statement fidelity; mechanical check; hand recount).  Every result elaborates with no `sorry` and no
`native_decide`; axioms `propext` and `Quot.sound` only.  The runs are pinned by `.of_runH rfl`; altered pins were
checked to fail.  Hand recount agrees: `rung_skip` 3, `cu_rule` 3, `zip_round` 9 (5 + 1 + 3), `zip_exit` 6,
`two_rounds` 18 on 10 arguments, `slot_token` 14 (11 + 3), `both_bare` 17, `peel` 21 on 11, `wrap_V` 4, `wrap_VS` 4,
`wrap_T3` 6, `two_calls_2` 3.  Restated copies were replaced by the library's: the unit rule by `ForLoop.u_rule`;
`V`, `V_rule`, `redirect`, `calls_first`, `calls_second` by `CompactCounter`'s.  The results of the slot laws
(`slot_inv`, `slot_token_marked`, `slot_in_law`) and of the last section (births, scope pins, the originals law, the
live invariant) were contributed by the review itself: they are kernel-checked and gated, but have had no second
reading.
-/

namespace Routes
open ParityReader (hdS hdK)
open ParityStack (Hd runH)
open WriteCompare (Occ)
open PassiveNoGo (Inv Cl Pre tK tK_app not_tK)
open FreeRound (hasK hasK_app)
open BorrowCounter
open CompactCounter (V)

/-! ## 1. The ladder: an applied stack with a uniform unit on a bare rest -/

/-- the applied stack: `n` units `S S x` on the base `W`; every unit stands on a BARE rest -/
def Lad (x W : Term) : Nat → Term
  | 0 => W
  | n + 1 => S ⬝ S ⬝ x ⬝ Lad x W n

/-- the rungs: `x A_0 L, …, x A_(n-1) L`, lowest first -/
def rungs (x W L : Term) : Nat → List Term
  | 0 => []
  | n + 1 => rungs x W L n ++ [x ⬝ Lad x W n ⬝ L]

theorem rungs_length (x W L : Term) : ∀ n, (rungs x W L n).length = n
  | 0 => rfl
  | n + 1 => by simp [rungs, rungs_length x W L n]

/-- **THE LADDER.**  `n` units, any `x`, any base `W`, any `L`, any further arguments `r`: after exactly `2 n` steps the
base is at the head on `L`, then the `n` rungs, then `r`.  No junk.  One unit is `ForLoop.u_rule`. -/
theorem ladder (x W : Term) : ∀ (n : Nat) (L : Term) (r : List Term),
    Hd (2 * n) (on (Lad x W n ⬝ L) r) (on (W ⬝ L) (rungs x W L n ++ r))
  | 0, L, r => .refl _
  | n + 1, L, r => by
    have h1 : Hd 2 (on (Lad x W (n + 1) ⬝ L) r) (on (Lad x W n ⬝ L) ((x ⬝ Lad x W n ⬝ L) :: r)) :=
      (ForLoop.u_rule x (Lad x W n) L).apps r
    have h2 := ladder x W n L ((x ⬝ Lad x W n ⬝ L) :: r)
    have e : rungs x W L n ++ (x ⬝ Lad x W n ⬝ L) :: r = rungs x W L (n + 1) ++ r := by simp [rungs]
    rw [e] at h2
    exact (h1.trans h2).cast (by omega)

/-- the ladder as a `To`: the base on `L` has exactly `n` more arguments -/
theorem ladder_to (x W L : Term) (n : Nat) : To (2 * n) n (Lad x W n ⬝ L) (W ⬝ L) :=
  ⟨rungs x W L n, rungs_length x W L n, by simpa using ladder x W n L []⟩

/-- `x = S`: a rung is a handle on the stack of height `i`; called on `v` it unrolls that stack on `v` (`2 i + 1`
steps): the base on `v`, a new ladder of `i` rungs on `v`, then the junk `L v`. -/
theorem resume (W L v : Term) (i : Nat) (r : List Term) :
    Hd (2 * i + 1) (on (S ⬝ Lad S W i ⬝ L ⬝ v) r) (on (W ⬝ v) (rungs S W v i ++ (L ⬝ v) :: r)) := by
  have h1 : Hd 1 (on (S ⬝ Lad S W i ⬝ L ⬝ v) r) (on (Lad S W i ⬝ v) ((L ⬝ v) :: r)) :=
    (S_step (Lad S W i) L v).apps r
  exact (h1.trans (ladder S W i v ((L ⬝ v) :: r))).cast (by omega)

/-- in the caller `Y∘Q`: the count `X = Lad x W n` is unrolled on the caller's first argument `S X`; the base stands
on `S X`, the `n` rungs, and the caller's other six -/
theorem ladder_call (x W : Term) (n : Nat) :
    Hd (11 + 2 * n) (Y ⬝ (Q ⬝ Lad x W n))
      (on (W ⬝ a1 (Lad x W n)) (rungs x W (a1 (Lad x W n)) n ++
        [a2 (Lad x W n), a3 (Lad x W n), S ⬝ P ⬝ Lad x W n, a1 (Q ⬝ Lad x W n), a2 (Q ⬝ Lad x W n),
          a3 (Q ⬝ Lad x W n)])) :=
  (call (Lad x W n)).trans (ladder x W n (a1 (Lad x W n)) _)

/-- `x = S S`, `L = S`: a rung called on `c` passes `c` on to the entry behind it (the rung is eaten into the junk) -/
theorem rung_skip (a c d : Term) : Hd 3 (S ⬝ S ⬝ a ⬝ S ⬝ c ⬝ d) (c ⬝ d ⬝ (a ⬝ S ⬝ c ⬝ d)) := .of_runH rfl

/-! ## 2. The zip: two prepaid towers cancelled under the idle caller `Y` -/

/-- the unit: `cu t h ⇒³ Y (h (t h))`: it re-enters the caller on its visitor applied to `t h` -/
def cu : Term := S ⬝ (S ⬝ P)

/-- `n` units on the base `e`; every rest stands inside ONE `S` -/
def Zs (e : Term) : Nat → Term
  | 0 => e
  | n + 1 => cu ⬝ (S ⬝ Zs e n)

theorem cu_rule (t h : Term) : Hd 3 (cu ⬝ t ⬝ h) (on (Y ⬝ (h ⬝ (t ⬝ h))) [t ⬝ h ⬝ (h ⬝ (t ⬝ h))]) := .of_runH rfl

/-- **One caller round: pop one unit, hand over.**  State `Y (S (cu (S A)) y ⬝ v)`: the first tower is the handle
`S (cu (S A)) y`, the live other is `v`.  After 9 steps the state is `Y (v ⬝ S A v)`: the other is in front, and its
argument is a handle on the popped rest `A` that hides `v` behind ONE argument.  Five trailing arguments; the last
three are the caller's own and are never used. -/
theorem zip_round (A y v : Term) :
    Hd 9 (Y ⬝ (S ⬝ (cu ⬝ (S ⬝ A)) ⬝ y ⬝ v))
      (on (Y ⬝ (v ⬝ (S ⬝ A ⬝ v)))
        [S ⬝ A ⬝ v ⬝ (v ⬝ (S ⬝ A ⬝ v)), y ⬝ v, a1 (S ⬝ (cu ⬝ (S ⬝ A)) ⬝ y ⬝ v), a2 (S ⬝ (cu ⬝ (S ⬝ A)) ⬝ y ⬝ v),
          a3 (S ⬝ (cu ⬝ (S ⬝ A)) ⬝ y ⬝ v)]) := .of_runH rfl

/-- the exit: a handle on the base `e`: `e` is called on the live other `v` (then four arguments) -/
theorem zip_exit (e y v : Term) :
    Hd 6 (Y ⬝ (S ⬝ e ⬝ y ⬝ v))
      (on e [v, y ⬝ v, a1 (S ⬝ e ⬝ y ⬝ v), a2 (S ⬝ e ⬝ y ⬝ v), a3 (S ⬝ e ⬝ y ⬝ v)]) := .of_runH rfl

/-- two rounds: one unit of each; the state has the same form again -/
theorem two_rounds (A B y y' : Term) :
    To 18 10 (Y ⬝ (S ⬝ (cu ⬝ (S ⬝ A)) ⬝ y ⬝ (S ⬝ (cu ⬝ (S ⬝ B)) ⬝ y')))
      (Y ⬝ (S ⬝ A ⬝ (S ⬝ (cu ⬝ (S ⬝ B)) ⬝ y') ⬝ (S ⬝ B ⬝ (S ⬝ A ⬝ (S ⬝ (cu ⬝ (S ⬝ B)) ⬝ y'))))) :=
  To.trans
    (⟨_, rfl, zip_round A y (S ⬝ (cu ⬝ (S ⬝ B)) ⬝ y')⟩ :
      To 9 5 _ (Y ⬝ (S ⬝ (cu ⬝ (S ⬝ B)) ⬝ y' ⬝ (S ⬝ A ⬝ (S ⬝ (cu ⬝ (S ⬝ B)) ⬝ y')))))
    (⟨_, rfl, zip_round B y' (S ⬝ A ⬝ (S ⬝ (cu ⬝ (S ⬝ B)) ⬝ y'))⟩ : To 9 5 _ _)

/-- first tower not longer: its base `e₁` is called on a handle on the `b − a` units left of the second -/
theorem zip_le (e1 e2 : Term) : ∀ (a b : Nat) (y y' : Term), a ≤ b → ∃ w,
    To (18 * a + 6) (10 * a + 4) (Y ⬝ (S ⬝ Zs e1 a ⬝ y ⬝ (S ⬝ Zs e2 b ⬝ y'))) (e1 ⬝ (S ⬝ Zs e2 (b - a) ⬝ w))
  | 0, b, y, y', _ =>
    ⟨y', [y ⬝ (S ⬝ Zs e2 b ⬝ y'), a1 (S ⬝ e1 ⬝ y ⬝ (S ⬝ Zs e2 b ⬝ y')), a2 (S ⬝ e1 ⬝ y ⬝ (S ⬝ Zs e2 b ⬝ y')),
      a3 (S ⬝ e1 ⬝ y ⬝ (S ⬝ Zs e2 b ⬝ y'))], rfl, zip_exit e1 y (S ⬝ Zs e2 b ⬝ y')⟩
  | a + 1, 0, _, _, h => absurd h (by omega)
  | a + 1, b + 1, y, y', h => by
    obtain ⟨w, hw⟩ := zip_le e1 e2 a b (S ⬝ (cu ⬝ (S ⬝ Zs e2 b)) ⬝ y')
      (S ⬝ Zs e1 a ⬝ (S ⬝ (cu ⬝ (S ⬝ Zs e2 b)) ⬝ y')) (by omega)
    have h2 := two_rounds (Zs e1 a) (Zs e2 b) y y'
    refine ⟨w, ?_⟩
    rw [show b + 1 - (a + 1) = b - a by omega]
    exact (h2.trans hw).cast (by omega) (by omega)

/-- first tower longer: the base `e₂` is called on a handle on the `a − b − 1` units left of the first -/
theorem zip_gt (e1 e2 : Term) : ∀ (a b : Nat) (y y' : Term), b < a → ∃ w,
    To (18 * b + 15) (10 * b + 9) (Y ⬝ (S ⬝ Zs e1 a ⬝ y ⬝ (S ⬝ Zs e2 b ⬝ y'))) (e2 ⬝ (S ⬝ Zs e1 (a - b - 1) ⬝ w))
  | 0, _, _, _, h => absurd h (by omega)
  | a + 1, 0, y, y', _ => by
    have h1 : To 9 5 (Y ⬝ (S ⬝ Zs e1 (a + 1) ⬝ y ⬝ (S ⬝ e2 ⬝ y')))
        (Y ⬝ (S ⬝ e2 ⬝ y' ⬝ (S ⬝ Zs e1 a ⬝ (S ⬝ e2 ⬝ y')))) := ⟨_, rfl, zip_round (Zs e1 a) y (S ⬝ e2 ⬝ y')⟩
    have h2 : To 6 4 (Y ⬝ (S ⬝ e2 ⬝ y' ⬝ (S ⬝ Zs e1 a ⬝ (S ⬝ e2 ⬝ y'))))
        (e2 ⬝ (S ⬝ Zs e1 a ⬝ (S ⬝ e2 ⬝ y'))) :=
      ⟨[y' ⬝ (S ⬝ Zs e1 a ⬝ (S ⬝ e2 ⬝ y')), a1 (S ⬝ e2 ⬝ y' ⬝ (S ⬝ Zs e1 a ⬝ (S ⬝ e2 ⬝ y'))),
        a2 (S ⬝ e2 ⬝ y' ⬝ (S ⬝ Zs e1 a ⬝ (S ⬝ e2 ⬝ y'))), a3 (S ⬝ e2 ⬝ y' ⬝ (S ⬝ Zs e1 a ⬝ (S ⬝ e2 ⬝ y')))], rfl,
        zip_exit e2 y' (S ⬝ Zs e1 a ⬝ (S ⬝ e2 ⬝ y'))⟩
    refine ⟨S ⬝ e2 ⬝ y', ?_⟩
    rw [show a + 1 - 0 - 1 = a by omega]
    exact (h1.trans h2).cast (by omega) (by omega)
  | a + 1, b + 1, y, y', h => by
    obtain ⟨w, hw⟩ := zip_gt e1 e2 a b (S ⬝ (cu ⬝ (S ⬝ Zs e2 b)) ⬝ y')
      (S ⬝ Zs e1 a ⬝ (S ⬝ (cu ⬝ (S ⬝ Zs e2 b)) ⬝ y')) (by omega)
    have h2 := two_rounds (Zs e1 a) (Zs e2 b) y y'
    refine ⟨w, ?_⟩
    rw [show a + 1 - (b + 1) - 1 = a - b - 1 by omega]
    exact (h2.trans hw).cast (by omega) (by omega)

/-- **THE ZIP.**  Two towers of `a` and `b` units `cu` on wrapped rests, over ANY bases `e₁`, `e₂`, any `y`, `y'`;
state `Y (S A y (S B y'))`.  The caller rounds pop one unit alternately (first tower first).  `a ≤ b`: `e₁` is at the
head after exactly `18 a + 6` steps, on a handle on the `b − a` units left of the second tower, with `10 a + 4` further
arguments; `b < a`: `e₂` after exactly `18 b + 15` steps, on a handle on the `a − b − 1` units left of the first, with
`10 b + 9` further arguments.  The second part `w` of the handle is only given existentially. -/
theorem zip (e1 e2 y y' : Term) (a b : Nat) :
    (a ≤ b → ∃ w, To (18 * a + 6) (10 * a + 4) (Y ⬝ (S ⬝ Zs e1 a ⬝ y ⬝ (S ⬝ Zs e2 b ⬝ y')))
      (e1 ⬝ (S ⬝ Zs e2 (b - a) ⬝ w))) ∧
    (b < a → ∃ w, To (18 * b + 15) (10 * b + 9) (Y ⬝ (S ⬝ Zs e1 a ⬝ y ⬝ (S ⬝ Zs e2 b ⬝ y')))
      (e2 ⬝ (S ⬝ Zs e1 (a - b - 1) ⬝ w))) :=
  ⟨zip_le e1 e2 a b y y', zip_gt e1 e2 a b y y'⟩

/-- sizes: the unit has 10 leaves -/
theorem cu_leaves : PureSBasics.leaves cu = 10 := by decide

open PureSBasics in
/-- a tower of `n` units has `11 n` leaves over its base -/
theorem Zs_leaves (e : Term) : ∀ n, leaves (Zs e n) = leaves e + 11 * n
  | 0 => rfl
  | n + 1 => by
    have := Zs_leaves e n
    have e' : leaves cu = 10 := by decide
    show leaves cu + (leaves S + leaves (Zs e n)) = _
    simp only [leaves] at *; omega

/-! ## 3. The slot: the token is called on the bare rest, inside the first-call law -/

/-- **The token in the slot is called on the BARE rest.**  Count `X = V t W` (slot `t`, rest `W`) under `Y∘Q`: after
14 steps `t` is at the head; its first argument is the bare rest `W`, its second the caller's `S X`. -/
theorem slot_token (t W : Term) :
    Hd 14 (Y ⬝ (Q ⬝ (V ⬝ t ⬝ W)))
      (on t [W, a1 (V ⬝ t ⬝ W), W ⬝ (t ⬝ W) ⬝ a1 (V ⬝ t ⬝ W), a2 (V ⬝ t ⬝ W), a3 (V ⬝ t ⬝ W), S ⬝ P ⬝ (V ⬝ t ⬝ W),
        a1 (Q ⬝ (V ⬝ t ⬝ W)), a2 (Q ⬝ (V ⬝ t ⬝ W)), a3 (Q ⬝ (V ⬝ t ⬝ W))]) := .of_runH rfl

/-- **Both rests bare.**  The second count `V t rB` in the slot of the first: after 17 steps the fixed token `t` is at
the head on the bare rest `rB` and then the bare rest `rA`. -/
theorem both_bare (t rB rA : Term) :
    Hd 17 (Y ⬝ (Q ⬝ (V ⬝ (V ⬝ t ⬝ rB) ⬝ rA)))
      (on t [rB, rA, rB ⬝ (t ⬝ rB) ⬝ rA, a1 (V ⬝ (V ⬝ t ⬝ rB) ⬝ rA),
        rA ⬝ (V ⬝ t ⬝ rB ⬝ rA) ⬝ a1 (V ⬝ (V ⬝ t ⬝ rB) ⬝ rA), a2 (V ⬝ (V ⬝ t ⬝ rB) ⬝ rA),
        a3 (V ⬝ (V ⬝ t ⬝ rB) ⬝ rA), S ⬝ P ⬝ (V ⬝ (V ⬝ t ⬝ rB) ⬝ rA), a1 (Q ⬝ (V ⬝ (V ⬝ t ⬝ rB) ⬝ rA)),
        a2 (Q ⬝ (V ⬝ (V ⬝ t ⬝ rB) ⬝ rA)), a3 (Q ⬝ (V ⬝ (V ⬝ t ⬝ rB) ⬝ rA))]) := .of_runH rfl

/-- **Peel.**  With the token `S (S R)`: one caller round from the state of `V (V t rB) rA` to the state of `rB rA`
(`CompactCounter.redirect` after `both_bare`): it peels, it does not alternate. -/
theorem peel (rB rA : Term) :
    To 21 11 (Y ⬝ (Q ⬝ (V ⬝ (V ⬝ (S ⬝ (S ⬝ R)) ⬝ rB) ⬝ rA))) (Y ⬝ (Q ⬝ (rB ⬝ rA))) :=
  (To.trans (⟨_, rfl, both_bare (S ⬝ (S ⬝ R)) rB rA⟩ : To 17 9 _ (S ⬝ (S ⬝ R) ⬝ rB ⬝ rA))
    (⟨_, rfl, CompactCounter.redirect rB rA⟩ : To 4 2 _ _)).cast (by omega) (by omega)

theorem hasK_YQ : hasK Y = false ∧ hasK Q = false := ⟨by decide, by decide⟩

/-- the marked slot state `Y (Q (V K W))`, `W` free of `K`, is an `Inv` start for the class of `W`: the rest `W` is
the entry directly BEHIND the token -/
theorem slot_inv {W : Term} (hW : hasK W = false) : Inv tK (Cl tK W) (Y ⬝ (Q ⬝ (V ⬝ K ⬝ W))) :=
  ForLoop.node (ForLoop.clean hasK_YQ.1)
    (ForLoop.node (ForLoop.clean hasK_YQ.2)
      (ForLoop.node (ForLoop.node (ForLoop.clean (by decide)) trivial (.inl (by decide))) (ForLoop.clean hW)
        (.inr (.inr .refl)))
      (.inl hasK_YQ.2))
    (.inl hasK_YQ.1)

/-- the marked pin of `slot_token` -/
theorem slot_token_marked (W : Term) :
    Hd 14 (Y ⬝ (Q ⬝ (V ⬝ K ⬝ W)))
      (on (K ⬝ W) [a1 (V ⬝ K ⬝ W), W ⬝ (K ⬝ W) ⬝ a1 (V ⬝ K ⬝ W), a2 (V ⬝ K ⬝ W), a3 (V ⬝ K ⬝ W),
        S ⬝ P ⬝ (V ⬝ K ⬝ W), a1 (Q ⬝ (V ⬝ K ⬝ W)), a2 (Q ⬝ (V ⬝ K ⬝ W)), a3 (Q ⬝ (V ⬝ K ⬝ W))]) := .of_runH rfl

/-- **`slot_token` is inside the first-call law**: the law (`FirstCall.first_call_inv`) applies to the slot state
and returns "the first argument contains the token or is `W`-headed"; the pinned first argument is `W` itself. -/
theorem slot_in_law (t : Term) {W : Term} (hW : hasK W = false) :
    (∃ l, Hd 14 (SelfStop.er t I (Y ⬝ (Q ⬝ (V ⬝ K ⬝ W)))) (on (t ⬝ SelfStop.er t I W) l)) ∧
      (hasK W = true ∨ Pre W W) :=
  ⟨⟨_, (FirstCall.first_call_inv t (slot_inv hW) (slot_token_marked W)).1⟩,
    (FirstCall.first_call_inv t (slot_inv hW) (slot_token_marked W)).2⟩

/-! ## 4. Where a handle or a sealed pair is born -/

theorem occ_inv {w f x : Term} (h : Occ w (f ⬝ x)) : w = f ⬝ x ∨ Occ w f ∨ Occ w x := by
  cases h with
  | refl => exact .inl rfl
  | left _ h => exact .inr (.inl h)
  | right _ h => exact .inr (.inr h)

/-- A subterm of `H r₁ … r_k` is in `H`, in some `r_i`, or is a spine node `(H r₁ … r_j) ⬝ r_{j+1}`. -/
theorem occ_on {w : Term} : ∀ (r : List Term) (H : Term), Occ w (on H r) →
    Occ w H ∨ (∃ x ∈ r, Occ w x) ∨ (∃ pre y, w = on H pre ⬝ y)
  | [], _, h => .inl h
  | x :: r, H, h => by
    rcases occ_on r (H ⬝ x) h with h1 | ⟨z, hz, h2⟩ | ⟨pre, y, e⟩
    · rcases occ_inv h1 with e | h3 | h3
      · exact .inr (.inr ⟨[], x, e⟩)
      · exact .inl h3
      · exact .inr (.inl ⟨x, List.mem_cons_self .., h3⟩)
    · exact .inr (.inl ⟨z, List.mem_cons_of_mem _ hz, h2⟩)
    · exact .inr (.inr ⟨x :: pre, y, e⟩)

theorem on_app_is_app : ∀ (l : List Term) (p q : Term), ∃ p' q', on (p ⬝ q) l = p' ⬝ q'
  | [], p, q => ⟨p, q, rfl⟩
  | x :: l, p, q => on_app_is_app l (p ⬝ q) x

/-- `f` is an atom. -/
def Atom (f : Term) : Prop := ∀ p q, f ≠ p ⬝ q

theorem atom_S : Atom S := fun _ _ e => by cases e
theorem atom_K : Atom K := fun _ _ e => by cases e

/-- **BIRTH OF A NODE WITH AN ATOMIC FUNCTION PART, one step.**  If `f ⬝ x` (`f` an atom) occurs after a head step, it
occurred before, or the step was `S f b x r → f x (b x) r`, or it was `S a f x r → a x (f x) r`. -/
theorem born_atomic_step {f x t u : Term} (hf : Atom f) (hs : hdS t = true) (h : step? t = some u)
    (ho : Occ (f ⬝ x) u) :
    Occ (f ⬝ x) t ∨ (∃ b r, t = on S (f :: b :: x :: r)) ∨ (∃ a r, t = on S (a :: f :: x :: r)) := by
  obtain ⟨a, b, c, r, ht, hu, -, -⟩ := Adjacency.step_entries hs h
  have hu2 : u = on (a ⬝ c ⬝ (b ⬝ c)) r := hu
  have ia : Occ a t := by rw [ht]; exact Adjacency.occ_mem S (List.mem_cons_self ..)
  have ib : Occ b t := by
    rw [ht]; exact Adjacency.occ_mem S (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have ic : Occ c t := by
    rw [ht]; exact Adjacency.occ_mem S (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  rw [hu2] at ho
  rcases occ_on r _ ho with h1 | ⟨z, hz, h2⟩ | ⟨pre, y, e⟩
  · rcases occ_inv h1 with e | h3 | h3
    · injection e with e1 _
      exact absurd e1 (hf a c)
    · rcases occ_inv h3 with e | h4 | h4
      · injection e with e1 e2
        subst e1 e2
        exact .inr (.inl ⟨b, r, ht⟩)
      · exact .inl (h4.trans ia)
      · exact .inl (h4.trans ic)
    · rcases occ_inv h3 with e | h4 | h4
      · injection e with e1 e2
        subst e1 e2
        exact .inr (.inr ⟨a, r, ht⟩)
      · exact .inl (h4.trans ib)
      · exact .inl (h4.trans ic)
  · refine .inl (h2.trans ?_)
    rw [ht]
    exact Adjacency.occ_mem S
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)))
  · injection e with e1 _
    obtain ⟨p', q', e2⟩ := on_app_is_app pre (a ⬝ c) (b ⬝ c)
    exact absurd (e1.trans e2) (hf p' q')

/-- **The same along a run.**  A node `f ⬝ x` (`f` an atom) present at the end and absent at the start: the run
passes, strictly before the end, a term `S f b x r` or a term `S a f x r`. -/
theorem born_atomic {f x : Term} (hf : Atom f) {n : Nat} {t v : Term} (h : Hd n t v) (hv : Occ (f ⬝ x) v)
    (ht : ¬ Occ (f ⬝ x) t) :
    ∃ j w, j < n ∧ Hd j t w ∧ ((∃ b r, w = on S (f :: b :: x :: r)) ∨ (∃ a r, w = on S (a :: f :: x :: r))) := by
  rcases Adjacency.back (P := fun t => Occ (f ⬝ x) t)
      (R := fun w => (∃ b r, w = on S (f :: b :: x :: r)) ∨ (∃ a r, w = on S (a :: f :: x :: r)))
      (fun t u hs h1 hu => born_atomic_step hf hs h1 hu) h hv with h0 | h1
  · exact absurd h0 ht
  · exact h1

/-- **Where a handle is born.**  The handle `S ⬝ r` (here `r = K`; the statement holds for any term in its place by
`born_atomic`) is formed only at `S S b r … → S r (b r) …` or at `S a S r … → a r (S r) …`. -/
theorem handle_born {n : Nat} {t v : Term} (h : Hd n t v) (hv : Occ (S ⬝ K) v) (ht : ¬ Occ (S ⬝ K) t) :
    ∃ j w, j < n ∧ Hd j t w ∧ ((∃ b r, w = on S (S :: b :: K :: r)) ∨ (∃ a r, w = on S (a :: S :: K :: r))) :=
  born_atomic atom_S h hv ht

/-- **Where a sealed pair is born.**  The product `r ⬝ x` (`r = K` bare) is formed only at `S K b x …` (then `K` is
at the head after that step: `r` is CALLED on `x`) or at `S a K x … → a x (K x) …` (`r` second entry, `x` third). -/
theorem seal_born {x : Term} {n : Nat} {t v : Term} (h : Hd n t v) (hv : Occ (K ⬝ x) v) (ht : ¬ Occ (K ⬝ x) t) :
    ∃ j w, j < n ∧ Hd j t w ∧ ((∃ b r, w = on S (K :: b :: x :: r)) ∨ (∃ a r, w = on S (a :: K :: x :: r))) :=
  born_atomic atom_K h hv ht

/-- birth at the head: `S S b r z … ⇒² r z (b r z) …`: `r` is called at the next step (if an entry `z` follows) -/
theorem handle_at_head (b r z : Term) (l : List Term) :
    Hd 2 (on S (S :: b :: r :: z :: l)) (on r (z :: b ⬝ r ⬝ z :: l)) :=
  (Hd.of_runH rfl : Hd 2 (S ⬝ S ⬝ b ⬝ r ⬝ z) (r ⬝ z ⬝ (b ⬝ r ⬝ z))).apps l

/-- birth as an entry: `S a S r … → a r (S r) …`: the handle is the entry directly BEHIND the bare `r` -/
theorem handle_behind (a r : Term) (l : List Term) :
    Hd 1 (on S (a :: S :: r :: l)) (on a (r :: S ⬝ r :: l)) := Adjacency.hd1 a S r l

/-- **Scope pin: a handle delivered.**  For ANY `x`, `t`: `S (S x) S r t ⇒² x (S r) (r (S r)) t`.  The handle is the
FIRST entry of an arbitrary unit `x` standing in front; `r` has not been at the head and is sealed in the entry
`r (S r)`, which stands between the handle and `t`.  So "forming `S r` from a bare entry `r` puts `r` at the head" is
false as a general law. -/
theorem handle_delivered (x r t : Term) (l : List Term) :
    Hd 2 (on (S ⬝ (S ⬝ x) ⬝ S ⬝ r ⬝ t) l) (on x (S ⬝ r :: r ⬝ (S ⬝ r) :: t :: l)) :=
  (Hd.of_runH rfl : Hd 2 (S ⬝ (S ⬝ x) ⬝ S ⬝ r ⬝ t) (x ⬝ (S ⬝ r) ⬝ (r ⬝ (S ⬝ r)) ⬝ t)).apps l

/-- the inert instance: in those two steps the mark is never at the head (both terms before the end are `S`-headed
by the definition of `Hd`), and the end is `S`-headed again when `x` is -/
theorem handle_delivered_marked (x t : Term) :
    Hd 2 (S ⬝ (S ⬝ x) ⬝ S ⬝ K ⬝ t) (x ⬝ (S ⬝ K) ⬝ (K ⬝ (S ⬝ K)) ⬝ t) := handle_delivered x K t []

/-- **Scope pin: the entry between is overtaken.**  `S S r σ L ⇒² σ L (r σ L)` (`CompactCounter.calls_second`): `σ`
goes to the head, `r` is sealed with it and is not called. -/
theorem seal_sigma (r σ L : Term) : Hd 2 (S ⬝ S ⬝ r ⬝ σ ⬝ L) (σ ⬝ L ⬝ (r ⬝ σ ⬝ L)) :=
  CompactCounter.calls_second r σ L

/-- no entry between: the seal exists (`CompactCounter.calls_first`): `S (S S a) r L ⇒³ L (r L) …` -/
theorem seal_adjacent (a r L : Term) :
    Hd 3 (S ⬝ (S ⬝ S ⬝ a) ⬝ r ⬝ L) (L ⬝ (r ⬝ L) ⬝ (a ⬝ L ⬝ (r ⬝ L))) := CompactCounter.calls_first a r L

/-- one entry between, the unit the ATOM `S`: `r` is called on `L` (the general form of `FirstCall.behind_two_S`) -/
theorem seal_called (r σ L : Term) : Hd 1 (S ⬝ r ⬝ σ ⬝ L) (r ⬝ L ⬝ (σ ⬝ L)) := .of_runH rfl

/-- **Refresh.**  A copy of `r` is born BEHIND `r`; when the front `r` is disposed of without a call it leaves the
entry `r (b r)` behind the copy: `S (S S) b r σ L ⇒³ b r σ (r (b r) σ) L`: the unit `b` stands on `r`, `σ` again, and
there is one MORE entry between `σ` and `L`. -/
theorem refresh (b r σ L : Term) :
    Hd 3 (S ⬝ (S ⬝ S) ⬝ b ⬝ r ⬝ σ ⬝ L) (b ⬝ r ⬝ σ ⬝ (r ⬝ (b ⬝ r) ⬝ σ) ⬝ L) := .of_runH rfl

/-- **The trace.**  An entry that comes from index 2 to index 0 has, directly behind it, the product of its old
predecessor with itself (`Eden.pred_first`). -/
theorem trace (y E : Term) (l : List Term) : Hd 1 (on S (S :: y :: E :: l)) (on S (E :: y ⬝ E :: l)) :=
  Eden.pred_first y E l

/-- end term: forming `S r` with the unit `V`: `r` is called on `S r` -/
theorem wrap_V (r t : Term) :
    Hd 4 (S ⬝ V ⬝ S ⬝ r ⬝ t) (on r [S ⬝ r, t, S ⬝ r ⬝ (r ⬝ (S ⬝ r)) ⬝ t]) := .of_runH rfl

/-- end term: with `V S` the handle `S r t` is formed at the head and fires at once on junk -/
theorem wrap_VS (r t : Term) :
    Hd 4 (V ⬝ S ⬝ r ⬝ t) (r ⬝ (r ⬝ (S ⬝ r) ⬝ t) ⬝ (t ⬝ (r ⬝ (S ⬝ r) ⬝ t))) := .of_runH rfl

/-- end term: with `x = S (S (S S))` in `S x S`, `r` is called on `t` -/
theorem wrap_T3 (r t : Term) :
    Hd 6 (S ⬝ (S ⬝ (S ⬝ (S ⬝ S))) ⬝ S ⬝ r ⬝ t)
      (on r [t, r ⬝ (S ⬝ r) ⬝ t, r ⬝ (S ⬝ r) ⬝ (S ⬝ r ⬝ (r ⬝ (S ⬝ r))) ⬝ t]) := .of_runH rfl

/-- end term: the uniform unit `S S r` on a bare rest, SECOND call (through the handle `S (S S r) L`, on a fresh `Z`):
it yields again, `Z` on the junk `L Z`, and does not descend to `r` (`CompactCounter.calls_first`; the first call is
`ForLoop.u_rule`) -/
theorem two_calls_2 (r L Z : Term) :
    Hd 3 (S ⬝ (S ⬝ S ⬝ r) ⬝ L ⬝ Z) (Z ⬝ (L ⬝ Z) ⬝ (r ⬝ Z ⬝ (L ⬝ Z))) := CompactCounter.calls_first r L Z

/-- end term: the caller's second argument is a handle on the state: `a2 v Z → v Z (v (S v) Z)` -/
theorem a2_handle (v Z : Term) : Hd 1 (a2 v ⬝ Z) (v ⬝ Z ⬝ (v ⬝ (S ⬝ v) ⬝ Z)) := .of_runH rfl

/-! ### The originals law: the position map -/

/-- two tracked entries that start two apart are at least two apart -/
theorem originals_apart (ms : List Nat) (i j j' : Nat) (e : SpineQueue.trk ms i = some j)
    (e' : SpineQueue.trk ms (i + 2) = some j') : j + 2 ≤ j' := by
  have := SpineQueue.trk_order ms i (i + 2) j j' (by omega) e e'
  omega

/-- **THE ORIGINALS LAW.**  Along any head run, two original entries with exactly one entry between them at the start
are never the second and third entry of a term of the run: the step `S a r L → a L (r L)` never has the ORIGINAL `r`
and the ORIGINAL `L` in its places.  Copies are not covered. -/
theorem originals_never_sealed (ms : List Nat) (i : Nat) :
    ¬ (SpineQueue.trk ms i = some 1 ∧ SpineQueue.trk ms (i + 2) = some 2) := fun ⟨e, e'⟩ => by
  have := originals_apart ms i 1 2 e e'
  omega

/-- with the terms: in a run `Run ms cs t v`, if the tracked entry `i` of `t` is the second entry of `v`, the tracked
entry `i + 2` of `t` is not its third -/
theorem originals_never_sealed_run {ms : List Nat} {cs : List (Term × Term)} {t v : Term}
    (_h : SpineQueue.Run ms cs t v) (i : Nat) (e : SpineQueue.trk ms i = some 1) :
    SpineQueue.trk ms (i + 2) ≠ some 2 := fun e' => originals_never_sealed ms i ⟨e, e'⟩

/-! ### The live mark: nothing that contains `L` is applied to an `L`-free term -/

/-- the live mark `I` occurs -/
def hasI : Term → Bool
  | I => true
  | a ⬝ b => hasI a || hasI b
  | _ => false

def tI (t : Term) : Prop := hasI t = true

theorem tI_app (a b : Term) : tI (a ⬝ b) ↔ tI a ∨ tI b := by
  show (hasI a || hasI b) = true ↔ _
  rw [Bool.or_eq_true]; rfl

/-- the class: free of the live mark -/
def Free (g : Term) : Prop := ¬ tI g

/-- **THE LIVE INVARIANT.**  Start `m ⬝ I`, `m` free of `I` (nothing behind the live entry).  Along the head run no
node `f ⬝ g` has `I` in `f` and `g` free of `I`. -/
theorem live_inv {m : Term} (hm : ¬ tI m) {n : Nat} {v : Term} (h : Hd n (m ⬝ I) v) : Inv tI Free v := by
  have h0 : Inv tI Free (m ⬝ I) :=
    ⟨PassiveNoGo.inv_clean tI_app hm, trivial, fun c _ => c (rfl : hasI I = true)⟩
  exact PassiveNoGo.inv_hd tI_app (fun b c hb t => hb ((tI_app b c).2 (.inl t))) (fun _ c => c) h h0

/-- **The sealing unit is `L`-free.**  In a run from `m ⬝ I` (`m` free of `I`): whenever a term `S a K x …` of the
run has the bare mark `K` as second entry, its first entry `a` is free of `I`: the head part `S a r` that seals `r`
with the live entry holds no copy of the live entry. -/
theorem seal_unit_clean {m : Term} (hm : ¬ tI m) {n : Nat} {a x : Term} {r : List Term}
    (h : Hd n (m ⬝ I) (on S (a :: K :: x :: r))) : ¬ tI a := by
  have g := live_inv hm h
  have g1 : Inv tI Free (S ⬝ a ⬝ K) := (PassiveNoGo.inv_head r (S ⬝ a ⬝ K ⬝ x) g).1
  intro ta
  exact g1.2.2 (fun c => by cases c) ((tI_app S a).2 (.inr ta))

end Routes
