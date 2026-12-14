import Ski.Token
open Term
open SteeredLoop (on)

/-!
# TokenLaws: a conserved weight for the token machine, and a count law

The machine is `Token.step` (`Ski/Token.lean`): terms over `S` with `K` and `I` as inert constants, states
`(pos, down, tape, log)`, the position written as the path from the node up to the root, `false` = function side.
This file adds three conservation laws of that machine and reads them at the visits of `Token.sound`.

WHAT IS PROVED.  Let `t` be a term over `S` with inert `K`, `I`.
 (i) WEIGHT LAW (`weight_step`).  For every state `s` and every step `s → s'`, `Phi s' = Phi s`, where
     `Phi = w(tape) + w(log) − depth(pos)`, with `w(p) = w(X_o) = 1`, `w(Y_o[l]) = w(l)`, `w(Z1_o[l]) = w(l) − 1`,
     `w(Z2_o[l, l']) = w(l) + w(l') − 1` (recursive; summed over a tape or log).  This holds on EVERY state: no
     reachability hypothesis and no condition on labels is used.  From the start, `Phi = 0` (`weight_init`).
     LOG LAW (`log_step`, `log_init`): `|log| − boxes(pos)` is preserved by every step; from the start the height of
     the log is the number of argument edges on the path from the root to the node.
 (ii) COUNT LAW (`count_step` on every state, `count_law` from the start).  The quantity
     `|tape| − λ(pos) − ζ(tape) − ζ(log)` is preserved by every step, on any state; hence every state reached from
     the start satisfies `|tape| = λ(o) + ζ(tape) + ζ(log)`.  Here `λ(o)` (`lefts`) is the number of FUNCTION EDGES ON
     THE PATH FROM THE ROOT to `o`, and `ζ` (`z1`, `zT`, `zL`) counts `Z1` constructors at any depth of an address.
     `λ(o)` is NOT the static argument count of `o`, except on the root spine: in `T1 = S S S (S K) K` the head `K`
     at the root-first path `[f, r, r]` has no static argument, but `λ = 1`.
 (iii) HEAD FORM (`head_count`, through `Token.sound`; `arrival_count`).  If the `n`-th reduct of the head run is
     `x r₁ … r_k`, `x` an atom, with head occurrence originating at `o`, then the token passes some
     `(o, down, p^k, L)`; and EVERY state of the shape `(o, d, p^k, L)` reached from the start satisfies
     `k = λ(o) + ζ(L)` (in weights: `k + w(L) = depth o`, `arrival_weight`).
 Also: `w(a) = 1 − ζ(a)` (`wA_z1`), `#X(a) = #Z2(a) + 1` (`xs_z2`), `w = #X − #Z1 − #Z2` (`wA_counts`), for every
 address; the three exits of an S leaf on a tape `p p ?` (`exit_p`, `exit_Z1`, `exit_Z2`; with `X` or `Y` as the
 third symbol no line fires, `exit_none`); the count law read on the library's pins `T1`, `T2`, `T3`
 (`Pins.law1`–`Pins.law3`: `1 + 1`, `2 + 0`, `1 + 1` arguments).

DEPENDENCE.  The three laws are not independent: with `w(a) = 1 − ζ(a)` and `depth = λ + boxes`,
`Phi = C + (|log| − boxes)` where `C = |tape| − λ − ζ(tape) − ζ(log)`.  Any two of the weight, log and count laws give
the third (`count_step` is proved this way).

A READING (by hand, not a theorem).  In one head step `S a b c r₁ … r_m → a c (b c) r₁ … r_m`, every node of the FIRST
copy of `c` gains one function edge on its root path, and no other node does.  So `k − λ(o)` counts the head steps in
which an ancestor of the head occurrence sat in a first copy of the duplicated argument; (iii) says this number is the
number of `Z1` constructors in the log at the visit.  This is a count, not a matching of particular arguments to
particular addresses.

NOT PROVED.  A closed formula for the addresses along a run; anything about particular loops or constructions.

Axioms: `propext` and `Quot.sound` only (see `Ski/Audit.lean`).
-/

namespace Token

/-! ## The transitions as a relation (five shapes) -/

/-- The five shapes of a transition of `step`: down at an application, an S leaf, up with `p`, up into an argument,
out of an argument. -/
inductive Tr (t : Term) : St → St → Prop
  | D {pos : Pos} {f x : Term} (h : node t pos = some (f ⬝ x)) (T : List Sym) (L : List Ad) :
      Tr t ⟨pos, true, T, L⟩ ⟨false :: pos, true, .p :: T, L⟩
  | leaf {pos : Pos} (h : node t pos = some S) {T T' : List Sym} (hT : sLeaf pos T = some T') (L : List Ad) :
      Tr t ⟨pos, true, T, L⟩ ⟨pos, false, T', L⟩
  | up (m : Pos) (T : List Sym) (L : List Ad) : Tr t ⟨false :: m, false, .p :: T, L⟩ ⟨m, false, T, L⟩
  | into (m : Pos) (a : Ad) (T : List Sym) (L : List Ad) :
      Tr t ⟨false :: m, false, .l a :: T, L⟩ ⟨true :: m, true, T, a :: L⟩
  | out (m : Pos) (a : Ad) (T : List Sym) (L : List Ad) :
      Tr t ⟨true :: m, false, T, a :: L⟩ ⟨false :: m, true, .l a :: T, L⟩

/-- Every transition of `step` has one of the five shapes. -/
theorem step_tr {t : Term} {s s' : St} (h : step t s = some s') : Tr t s s' := by
  obtain ⟨pos, d, T, L⟩ := s
  cases d with
  | true =>
    cases hw : node t pos with
    | none => rw [step_none hw] at h; cases h
    | some w =>
      cases w with
      | S =>
        cases hT : sLeaf pos T with
        | none => rw [step_Sn hw hT] at h; cases h
        | some T' => rw [step_S hw hT] at h; cases h; exact .leaf hw hT L
      | K => rw [step_K hw] at h; cases h
      | I => rw [step_I hw] at h; cases h
      | app f x => rw [step_D hw] at h; cases h; exact .D hw T L
  | false =>
    cases pos with
    | nil => exact (none_ne h).elim
    | cons e m =>
      cases e with
      | false =>
        cases T with
        | nil => exact (none_ne h).elim
        | cons y T =>
          cases y with
          | p => cases Option.some.inj h; exact .up m T L
          | l a => cases Option.some.inj h; exact .into m a T L
      | true =>
        cases L with
        | nil => exact (none_ne h).elim
        | cons a L => cases Option.some.inj h; exact .out m a T L

/-! ## The weight law -/

/-- The weight of an address, recursive: `X` 1, `Z1[l]` `w l − 1`, `Y[l]` `w l`, `Z2[l, l']` `w l + w l' − 1`. -/
def wA : Ad → Int
  | .X _ => 1
  | .Z1 _ l => wA l - 1
  | .Y _ l => wA l
  | .Z2 _ l l' => wA l + wA l' - 1

/-- The weight of a tape symbol: `p` weighs 1. -/
def wS : Sym → Int
  | .p => 1
  | .l a => wA a

/-- The weight of a tape. -/
def wT : List Sym → Int
  | [] => 0
  | x :: T => wS x + wT T

/-- The weight of a log. -/
def wL : List Ad → Int
  | [] => 0
  | a :: L => wA a + wL L

/-- `Phi = weight of the tape + weight of the log − depth of the node`. -/
def Phi (s : St) : Int := wT s.tape + wL s.log - s.pos.length

/-- Every line of the table, in both directions, keeps the weight of the tape. -/
theorem sLeaf_w {o : Pos} {T T' : List Sym} (h : sLeaf o T = some T') : wT T' = wT T := by
  unfold sLeaf at h
  split at h <;> (try split at h) <;> (first | cases h | skip)
  all_goals (try subst_vars) <;> simp only [wT, wS, wA] <;> omega

/-- **Weight law.**  `Phi` is unchanged by every transition, on every state. -/
theorem weight_step {t : Term} {s s' : St} (h : step t s = some s') : Phi s' = Phi s := by
  cases step_tr h with
  | D hn T L => simp only [Phi, wT, wS, List.length_cons]; omega
  | leaf hn hT L => simp only [Phi, sLeaf_w hT]
  | up m T L => simp only [Phi, wT, wS, List.length_cons]; omega
  | into m a T L => simp only [Phi, wT, wS, wL, List.length_cons]; omega
  | out m a T L => simp only [Phi, wT, wS, wL, List.length_cons]; omega

/-- `Phi` is unchanged along every run. -/
theorem weight_run {t : Term} : ∀ (N : Nat) {s s' : St}, stepN t N s = some s' → Phi s' = Phi s
  | 0, _, _, h => by cases h; rfl
  | N + 1, s, s', h => by
    cases hx : step t s with
    | none => rw [show stepN t (N + 1) s = (step t s).bind (stepN t N) from rfl, hx] at h; cases h
    | some x =>
      rw [show stepN t (N + 1) s = (step t s).bind (stepN t N) from rfl, hx] at h
      exact (weight_run N h).trans (weight_step hx)

/-- From the start, `Phi = 0`. -/
theorem weight_init {t : Term} {N : Nat} {s : St} (h : stepN t N init = some s) : Phi s = 0 :=
  weight_run N h

/-! ## The log law -/

/-- The number of function edges on the path from the root to a node.  Not the static argument count of the node,
except on the root spine. -/
def lefts : Pos → Nat
  | [] => 0
  | false :: m => lefts m + 1
  | true :: m => lefts m

/-- Depth = function edges + argument edges. -/
theorem lefts_boxes : ∀ m : Pos, m.length = lefts m + boxes m
  | [] => rfl
  | false :: m => by simp only [List.length_cons, lefts, boxes, lefts_boxes m]; omega
  | true :: m => by simp only [List.length_cons, lefts, boxes, lefts_boxes m]; omega

/-- **Log law.**  `log height − argument edges above the node` is unchanged by every transition, on every state. -/
theorem log_step {t : Term} {s s' : St} (h : step t s = some s') :
    (s'.log.length : Int) - boxes s'.pos = (s.log.length : Int) - boxes s.pos := by
  cases step_tr h with
  | D hn T L => simp only [boxes]
  | leaf hn hT L => rfl
  | up m T L => simp only [boxes]
  | into m a T L => simp only [boxes, List.length_cons]; omega
  | out m a T L => simp only [boxes, List.length_cons]; omega

/-- The log law along every run. -/
theorem log_run {t : Term} : ∀ (N : Nat) {s s' : St}, stepN t N s = some s' →
    (s'.log.length : Int) - boxes s'.pos = (s.log.length : Int) - boxes s.pos
  | 0, _, _, h => by cases h; rfl
  | N + 1, s, s', h => by
    cases hx : step t s with
    | none => rw [show stepN t (N + 1) s = (step t s).bind (stepN t N) from rfl, hx] at h; cases h
    | some x =>
      rw [show stepN t (N + 1) s = (step t s).bind (stepN t N) from rfl, hx] at h
      exact (log_run N h).trans (log_step hx)

/-- From the start, the height of the log is the number of argument edges above the node. -/
theorem log_init {t : Term} {N : Nat} {s : St} (h : stepN t N init = some s) : s.log.length = boxes s.pos := by
  have := log_run N h
  simp only [init, List.length_nil, boxes] at this
  omega

/-! ## Counting constructors: `w a = 1 − #Z1(a)`, `#X(a) = #Z2(a) + 1` -/

/-- The number of `Z1` constructors in an address, at any depth. -/
def z1 : Ad → Nat
  | .X _ => 0
  | .Z1 _ l => z1 l + 1
  | .Y _ l => z1 l
  | .Z2 _ l l' => z1 l + z1 l'

/-- The number of `Z2` constructors in an address, at any depth. -/
def z2 : Ad → Nat
  | .X _ => 0
  | .Z1 _ l => z2 l
  | .Y _ l => z2 l
  | .Z2 _ l l' => z2 l + z2 l' + 1

/-- The number of `X` constructors in an address. -/
def xs : Ad → Nat
  | .X _ => 1
  | .Z1 _ l => xs l
  | .Y _ l => xs l
  | .Z2 _ l l' => xs l + xs l'

/-- Every address has one more `X` than `Z2`. -/
theorem xs_z2 : ∀ a : Ad, xs a = z2 a + 1
  | .X _ => rfl
  | .Z1 _ l => xs_z2 l
  | .Y _ l => xs_z2 l
  | .Z2 _ l l' => by simp only [xs, z2, xs_z2 l, xs_z2 l']; omega

/-- The weight of every address is `1 − #Z1`. -/
theorem wA_z1 : ∀ a : Ad, wA a = 1 - (z1 a : Int)
  | .X _ => rfl
  | .Z1 _ l => by simp only [wA, z1, wA_z1 l]; omega
  | .Y _ l => by simp only [wA, z1, wA_z1 l]
  | .Z2 _ l l' => by simp only [wA, z1, wA_z1 l, wA_z1 l']; omega

/-- The constructor form of the weight: `w = #X − #Z1 − #Z2`. -/
theorem wA_counts (a : Ad) : wA a = (xs a : Int) - z1 a - z2 a := by
  rw [wA_z1, xs_z2]; omega

/-- `Z1` constructors in a tape symbol. -/
def zS : Sym → Nat
  | .p => 0
  | .l a => z1 a

/-- `Z1` constructors in a tape. -/
def zT : List Sym → Nat
  | [] => 0
  | x :: T => zS x + zT T

/-- `Z1` constructors in a log. -/
def zL : List Ad → Nat
  | [] => 0
  | a :: L => z1 a + zL L

theorem wT_z : ∀ T : List Sym, wT T = (T.length : Int) - zT T
  | [] => rfl
  | .p :: T => by simp only [wT, wS, zT, zS, List.length_cons, wT_z T]; omega
  | .l a :: T => by simp only [wT, wS, zT, zS, List.length_cons, wT_z T, wA_z1 a]; omega

theorem wL_z : ∀ L : List Ad, wL L = (L.length : Int) - zL L
  | [] => rfl
  | a :: L => by simp only [wL, zL, List.length_cons, wL_z L, wA_z1 a]; omega

theorem zT_rep : ∀ k : Nat, zT (List.replicate k .p) = 0
  | 0 => rfl
  | k + 1 => by show zS .p + zT (List.replicate k .p) = 0; rw [zT_rep k]; rfl

/-! ## The count law -/

/-- **Count law, per step.**  `|tape| − (function edges above the node) − #Z1(tape) − #Z1(log)` is unchanged by every
transition, on every state.  (From the weight law and the log law: `Phi = C + (|log| − boxes)`.) -/
theorem count_step {t : Term} {s s' : St} (h : step t s = some s') :
    (s'.tape.length : Int) - lefts s'.pos - zT s'.tape - zL s'.log =
      (s.tape.length : Int) - lefts s.pos - zT s.tape - zL s.log := by
  have h1 := weight_step h
  have h2 := log_step h
  have h3 := lefts_boxes s.pos
  have h4 := lefts_boxes s'.pos
  simp only [Phi, wT_z, wL_z] at h1
  omega

/-- **Count law.**  On every state reached from the start: the length of the tape is the number of function edges on
the path from the root to the node plus the number of `Z1` constructors in the tape and in the log. -/
theorem count_law {t : Term} {N : Nat} {s : St} (h : stepN t N init = some s) :
    s.tape.length = lefts s.pos + zT s.tape + zL s.log := by
  have h1 := weight_init h
  have h2 := log_init h
  have h3 := lefts_boxes s.pos
  simp only [Phi, wT_z, wL_z] at h1
  omega

/-- **Arrival.**  Every reached state at `o` with tape `p^k` and log `L` (either direction) has
`k = lefts o + #Z1(L)`. -/
theorem arrival_count {t : Term} {N : Nat} {o : Pos} {d : Bool} {k : Nat} {L : List Ad}
    (h : stepN t N init = some ⟨o, d, List.replicate k .p, L⟩) : k = lefts o + zL L := by
  have := count_law h
  simp only [List.length_replicate, zT_rep] at this
  omega

/-- The arrival in weights: `k + w(L) = depth o`. -/
theorem arrival_weight {t : Term} {N : Nat} {o : Pos} {d : Bool} {k : Nat} {L : List Ad}
    (h : stepN t N init = some ⟨o, d, List.replicate k .p, L⟩) : (k : Int) + wL L = o.length := by
  have h1 := arrival_count h
  have h2 := log_init h
  have h3 := lefts_boxes o
  simp only at h2
  rw [wL_z]; omega

/-- **Head form** (through `Token.sound`).  For every reduct `x r₁ … r_k` of the head run of `t`, `x` a leaf, with
`o` the origin of its head occurrence: the token passes some `(o, down, p^k, L)`, and there `k = lefts o + #Z1(L)`
(`lefts o` = function edges on the path from the root to `o`).  By `arrival_count`, every reached state of that shape
has the same `#Z1(L)`. -/
theorem head_count {n : Nat} {t : Term} {o : Pos} {x : Term} {l : List Term} (h : HdO n t (on x l) o)
    (hl : Leaf x) : ∃ N L, stepN t N init = some ⟨o, true, List.replicate l.length .p, L⟩ ∧
      l.length = lefts o + zL L := by
  obtain ⟨N, L, hs, -⟩ := sound h x l rfl hl
  exact ⟨N, L, hs, arrival_count hs⟩

/-! ## The exits of an S leaf on a tape `p p ?` (all terms, all states)

At an S leaf `o` reached going down with two `p` on top, the third symbol decides: `p`: the leaf fires and the token
enters the argument of the leaf with `X_o` on the log (`exit_p`); `Z1_o[l]`: the token enters the same argument
carrying `l` (`exit_Z1`); `Z2_o[l, l']`: the token goes up one more function edge and enters the second argument
under `Y_o[l]`, carrying `l'` (`exit_Z2`).  `exit_p` and `exit_Z1` need one static argument of the leaf, `exit_Z2`
two.  With `X` or `Y` as the third symbol no line fires (`exit_none`). -/

theorem exit_p {t : Term} {m : Pos} (h : node t (false :: m) = some S) (T : List Sym) (L : List Ad) :
    stepN t 2 ⟨false :: m, true, .p :: .p :: .p :: T, L⟩ =
      some ⟨true :: m, true, .p :: .p :: T, .X (false :: m) :: L⟩ :=
  stepN_cons (step_S h (sl1 _ _) _) (stepN_cons (up_in _ _ _ _ _) rfl)

theorem exit_Z1 {t : Term} {m : Pos} (h : node t (false :: m) = some S) (a : Ad) (T : List Sym) (L : List Ad) :
    stepN t 2 ⟨false :: m, true, .p :: .p :: .l (.Z1 (false :: m) a) :: T, L⟩ =
      some ⟨true :: m, true, .l a :: T, .X (false :: m) :: L⟩ :=
  stepN_cons (step_S h (sl7 _ _ _) _) (stepN_cons (up_in _ _ _ _ _) rfl)

theorem exit_Z2 {t : Term} {m : Pos} (h : node t (false :: false :: m) = some S) (a a' : Ad) (T : List Sym)
    (L : List Ad) :
    stepN t 3 ⟨false :: false :: m, true, .p :: .p :: .l (.Z2 (false :: false :: m) a a') :: T, L⟩ =
      some ⟨true :: m, true, .l a' :: T, .Y (false :: false :: m) a :: L⟩ :=
  stepN_cons (step_S h (sl8 _ _ _ _) _) (stepN_cons (up_p _ _ _ _) (stepN_cons (up_in _ _ _ _ _) rfl))

/-- With `X` or `Y` as the third symbol under `p p`, no line of the table fires. -/
theorem exit_none (o o' : Pos) (a : Ad) (T : List Sym) :
    sLeaf o (.p :: .p :: .l (.X o') :: T) = none ∧ sLeaf o (.p :: .p :: .l (.Y o' a) :: T) = none :=
  ⟨rfl, rfl⟩

/-! ## The count law on the library's pins -/

namespace Pins
open Ad

/-- `T1 = S S S (S K) K`: the head `K` at `[f, r, r]` on `2 = 1 + 1` arguments (one function edge above it, no static
argument; one `Z1` in the log). -/
theorem law1 : (run T1 1000 init).pos = ps [f,r,r] ∧
    (run T1 1000 init).log = [X (ps [f,r,f]), Z1 (ps [f,f,f,f]) (X (ps [f,f,f,r]))] ∧
    (run T1 1000 init).tape.length = 2 ∧ lefts (run T1 1000 init).pos = 1 ∧ zL (run T1 1000 init).log = 1 := by
  decide

/-- `T2 = S (S S) K S`: stuck at `S` at `[f, f, r, r]` on `2 = 2 + 0` arguments. -/
theorem law2 : (run T2 1000 init).pos = ps [f,f,r,r] ∧
    (run T2 1000 init).log = [X (ps [f,f,r,f]), X (ps [f,f,f])] ∧
    (run T2 1000 init).tape.length = 2 ∧ lefts (run T2 1000 init).pos = 2 ∧ zL (run T2 1000 init).log = 0 := by
  decide

/-- `T3 = S (S S) S K K`: the head `K` at `[f, r]` on `2 = 1 + 1` arguments; the one `Z1` sits inside a `Z2`. -/
theorem law3 : (run T3 1000 init).pos = ps [f,r] ∧
    (run T3 1000 init).log =
      [Z2 (ps [f,f,f,f]) (Z1 (ps [f,f,f,r,f]) (X (ps [f,f,f,r,r]))) (X (ps [f,f,r]))] ∧
    (run T3 1000 init).tape.length = 2 ∧ lefts (run T3 1000 init).pos = 1 ∧ zL (run T3 1000 init).log = 1 := by
  decide

end Pins

end Token
