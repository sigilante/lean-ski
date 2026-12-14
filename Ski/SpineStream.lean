import Ski.RoundCert
open Term

/-!
# SpineStream: the argument stream of an endless head run; periodic truncations for round certificates

The census classifier (`ssearch/s_sweep.py` v2.6) labels an ω-spine PERIODIC when its argument stream, cut
at three depths, is eventually periodic.  This module defines that observable in Lean as an infinite-limit notion,
proves that a checked round certificate (`RoundCert.check`) determines the stream, and decides the question for the
one certified term `S(S(S(S(SS)S))S)SS`.

THE OBSERVABLE.  The run is plain head reduction, `iter n t` (`Ski.Fuel`).  `outer u` is the spine arguments of
`u` from the outermost one in, i.e. the script's queue read from its back.
* `Tooth t j a`: from some step on, the run exists and position `j` of `outer` holds `a`.  `IsStream t w`: every
  position `j` holds the tooth `w j`.  The stream is a function of the run (`IsStream.unique`); it need not exist
  (for instance if the run ends, or if the queue does not grow past position `j`).
* `trunc k t`: the tree of `t` cut at depth `k` (`Shape.cut` below depth `k`, `Shape.leaf` at atoms).
* `EvPeriodic w`: `∃ N p, 0 < p ∧ ∀ n ≥ N, w (n + p) = w n`.  `PeriodicAt w k`: `fun j => trunc k (w j)` is
  eventually periodic.

RELATION TO `s_sweep.py`.  `run_machine` (:282) is the same head run on the spine queue (`a1 a2 a3 ↦ args(a1) ++
[a3, a2 a3]`, one step per S-contraction).  Its "certified tail" is the longest common back part of the queue at steps
`0.8 T` and `T` (at most `tail_keep` entries), read from the back: a finite-time approximation of the teeth.  Its
`truncate_word` (:335) is `trunc` followed by a relabelling of shapes as integers in order of first appearance; the
relabelling is injective, so it does not change periodicity.  `eventual_period` (:372) tests a period `p` below a
third of a finite window that skips its first quarter; `EvPeriodic` is the limit notion it approximates.
`classify_stream` (:514) says PERIODIC when the test passes at depths `k0, k0 + 1, k0 + 2`, `k0` being the least
depth `≥ 2` where the window shows two shapes (with two further branches: a stream shorter than 60 entries is UNKNOWN, and a stream constant to depth 8 is PERIODIC).  None of the finite-window choices is formalised.

GENERIC (any certificate `c` with `check c t = true`; namespace `SpineStream.Cert`).
* `outer_prefix`: from step `c.steps r` on, every state of the run of `t` has the rest of round `r`, reversed, as the
  front of `outer`: the old queue is never rewritten.  (The run is followed through every step, not only at round
  starts: the live part runs on by itself, `live`, and `iter_on` carries the rest along.)
* `stream`: if moreover `c.fpush ≠ []` (so the rest grows by at least one entry per round), the stream of `t` exists
  and is `tooth c t`: the rest at round 0 (reversed), then each round's layer (reversed).  `tooth_layer` places the
  layer of round `r` at positions `|rest r|, …`.
* `evConst_of_layers`, `periodicAt_of_layers`: if from some round on every pushed entry has one shape at depth `k`,
  the truncated stream is eventually constant.
* `not_evPeriodic`: a value seen infinitely often, and windows of every length that avoid it, rule out `EvPeriodic`.

THE EXAMPLE (`Ex`).  The layer of round `r` (counter `m = r + 4`), read outermost first, is
`F2 m, F1 m, G, E1 0 m` and then `m - 1` pairs `(E2 _ (m+1) i, E1 i (m+1))`, `i = m - 1, …, 1` (`layer_rev`,
`lo_mem`), where `E1 i y = X i (S s (X i)) (X y)` and `X = D^· A` is the counter.  Cut at depth `k` the counter is
frozen from `X k` on (`X_cut`), so every entry's shape is fixed by finitely many cases, checked by `decide +kernel`.
* `const4`, `periodic_le4`: at every depth `k ≤ 4` the truncated stream is eventually constant.
* `not_periodic5`: at depth 5 it is not eventually periodic.  The round's incoming rotating entry `E1 0 m` has a shape
  `τ` that no entry `E1 i _`, `E2 _ _ i` with `i ≥ 1` has: `τ` appears once per round (`tau_often`), and round `r`
  holds `2 (r + 3)` consecutive teeth without it (`tau_gaps`).  The depth-5 word is `5556 (57)^(m-1)` per round (computed for the first rounds; not formalised).
* `periodicAt_iff`: `PeriodicAt (tooth cex ex) k ↔ k ≤ 4`.
So the census label PERIODIC for this term is true of the depths the classifier looks at (the script's run on this term finds `k0 = 2` and tests depths 2, 3, 4; an observation, not formalised)
and false at every depth `≥ 5`: at depth 5 the stream is a bouncer word whose runs grow by one block per round.  The
label records the observation depth, not a periodic stream.

NOT CLAIMED.  Nothing about the census label of any other term, and no theorem that `classify_stream` outputs
PERIODIC (the script's finite windows and its choice of `k0` are not formalised).  The generic theorems describe
the stream only for runs a certificate covers; whether the truncations are periodic is decided here for the one
example only.  The stream is the root's (the run of `t` itself); ω-spines at other nodes of the skeleton are not
treated.
-/

namespace SpineStream
open ParityStack (Hd)
open SteeredLoop (on)
open StallLaw (Tm inst cl)
open RoundCert (env3 check)

/-! ## The observable -/

/-- The spine arguments of a term, outermost first (the reverse of `s_sweep.py`'s `spine_args`). -/
def outer : Term → List Term
  | .app f a => a :: outer f
  | _ => []

theorem outer_on (v : Term) : ∀ rs : List Term, outer (on v rs) = rs.reverse ++ outer v
  | [] => rfl
  | a :: rs => by
    show outer (on (v ⬝ a) rs) = _
    rw [outer_on (v ⬝ a) rs]
    simp [outer]

/-- `Tooth t j a`: from some step on, the head run of `t` exists and its `j`-th spine argument, counted from the
outside, is `a`. -/
def Tooth (t : Term) (j : Nat) (a : Term) : Prop :=
  ∃ N, ∀ n, N ≤ n → ∃ u, _root_.iter n t = some u ∧ (outer u)[j]? = some a

/-- `IsStream t w`: `w` is the argument stream of the head run of `t`: every position `j` holds a tooth, `w j`. -/
def IsStream (t : Term) (w : Nat → Term) : Prop := ∀ j, Tooth t j (w j)

theorem Tooth.unique {t : Term} {j : Nat} {a b : Term} (ha : Tooth t j a) (hb : Tooth t j b) : a = b := by
  obtain ⟨N, hN⟩ := ha
  obtain ⟨M, hM⟩ := hb
  obtain ⟨u, hu, hua⟩ := hN (N + M) (Nat.le_add_right _ _)
  obtain ⟨u', hu', hub⟩ := hM (N + M) (Nat.le_add_left _ _)
  have e : u = u' := Option.some.inj (hu.symm.trans hu')
  subst e
  exact Option.some.inj (hua.symm.trans hub)

/-- The stream is a function of the run. -/
theorem IsStream.unique {t : Term} {w w' : Nat → Term} (h : IsStream t w) (h' : IsStream t w') : w = w' :=
  funext fun j => (h j).unique (h' j)

/-! ## Truncation and periodicity -/

/-- Shapes: a term cut at some depth (`cut` marks the cut). -/
inductive Shape
  | cut
  | leaf (a : Term)
  | node (f a : Shape)
  deriving DecidableEq

/-- `trunc k t`: the tree of `t` down to depth `k` (`s_sweep.py`'s `trunc`, without the relabelling). -/
def trunc : Nat → Term → Shape
  | 0, _ => .cut
  | _ + 1, .S => .leaf .S
  | _ + 1, .K => .leaf .K
  | _ + 1, .I => .leaf .I
  | k + 1, .app f a => .node (trunc k f) (trunc k a)

/-- A shape cut at depth `k`. -/
def Shape.cutAt : Nat → Shape → Shape
  | 0, _ => .cut
  | _ + 1, .cut => .cut
  | _ + 1, .leaf a => .leaf a
  | k + 1, .node f a => .node (f.cutAt k) (a.cutAt k)

theorem trunc_cutAt : ∀ (k n : Nat) (a : Term), (trunc (k + n) a).cutAt k = trunc k a
  | 0, _, _ => rfl
  | k + 1, n, a => by
    rw [Nat.add_right_comm]
    cases a with
    | S => rfl
    | K => rfl
    | I => rfl
    | app f a => simp only [trunc, Shape.cutAt, trunc_cutAt k n]

theorem trunc_le {j k : Nat} (hjk : j ≤ k) {a b : Term} (h : trunc k a = trunc k b) : trunc j a = trunc j b := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hjk
  rw [← trunc_cutAt j n a, ← trunc_cutAt j n b, h]

/-- The truncation of an instance depends only on the truncations of the values of the variables. -/
theorem trunc_inst : ∀ (t : Tm) (k : Nat) {e e' : Nat → Term}, (∀ i, trunc k (e i) = trunc k (e' i)) →
    trunc k (inst e t) = trunc k (inst e' t)
  | .S, _, _, _, _ => rfl
  | .K, _, _, _, _ => rfl
  | .I, _, _, _, _ => rfl
  | .x i, _, _, _, h => h i
  | .app _ _, 0, _, _, _ => rfl
  | .app f a, k + 1, _, _, h => by
    have h' := fun i => trunc_le (Nat.le_succ k) (h i)
    simp only [inst, trunc, trunc_inst f k h', trunc_inst a k h']

/-- Eventually periodic. -/
def EvPeriodic {α : Type} (w : Nat → α) : Prop := ∃ N p, 0 < p ∧ ∀ n, N ≤ n → w (n + p) = w n

/-- The stream `w` cut at depth `k` is eventually periodic. -/
def PeriodicAt (w : Nat → Term) (k : Nat) : Prop := EvPeriodic fun j => trunc k (w j)

theorem evPeriodic_of_const {α : Type} {w : Nat → α} {N : Nat} {c : α} (h : ∀ n, N ≤ n → w n = c) :
    EvPeriodic w :=
  ⟨N, 1, Nat.one_pos, fun n hn => by rw [h n hn, h (n + 1) (by omega)]⟩

theorem PeriodicAt.mono {w : Nat → Term} {j k : Nat} (hjk : j ≤ k) (h : PeriodicAt w k) : PeriodicAt w j := by
  obtain ⟨N, p, hp, hw⟩ := h
  exact ⟨N, p, hp, fun n hn => trunc_le hjk (hw n hn)⟩

/-- A value seen infinitely often, and windows of every length that avoid it, rule out eventual periodicity. -/
theorem not_evPeriodic {α : Type} {w : Nat → α} {c : α} (hc : ∀ N, ∃ n, N ≤ n ∧ w n = c)
    (hgap : ∀ L N, ∃ n, N ≤ n ∧ ∀ i, i < L → w (n + i) ≠ c) : ¬ EvPeriodic w := by
  rintro ⟨N, p, hp, hw⟩
  obtain ⟨n0, hn0, hw0⟩ := hc N
  -- every window of length `p` from `n0` on contains `c`
  have win : ∀ d, ∃ i, i < p ∧ w (n0 + d + i) = c := by
    intro d
    induction d with
    | zero => exact ⟨0, hp, by simpa using hw0⟩
    | succ d ih =>
      obtain ⟨i, hi, hwi⟩ := ih
      cases i with
      | zero =>
        refine ⟨p - 1, by omega, ?_⟩
        have := hw (n0 + d) (by omega)
        rw [show n0 + (d + 1) + (p - 1) = n0 + d + p by omega, this]
        simpa using hwi
      | succ i =>
        exact ⟨i, by omega, by rw [show n0 + (d + 1) + i = n0 + d + (i + 1) by omega]; exact hwi⟩
  obtain ⟨n, hn, hgn⟩ := hgap p n0
  obtain ⟨i, hi, hwi⟩ := win (n - n0)
  exact hgn i hi (by rw [show n + i = n0 + (n - n0) + i by omega]; exact hwi)

/-! ## Runs carry their outer arguments -/

theorem iter_on : ∀ (n : Nat) {v v' : Term}, _root_.iter n v = some v' → ∀ rs : List Term,
    _root_.iter n (on v rs) = some (on v' rs)
  | 0, v, v', h, rs => by simp only [_root_.iter, Option.some.injEq] at h ⊢; rw [h]
  | n + 1, v, v', h, rs => by
    simp only [_root_.iter] at h ⊢
    cases hs : step? v with
    | none => simp [hs] at h
    | some v₁ =>
      rw [hs, Option.bind_some] at h
      rw [S10.step?_foldl hs rs, Option.bind_some]
      exact iter_on n h rs

theorem iter_le {n i : Nat} {t u : Term} (h : _root_.iter n t = some u) (hi : i ≤ n) :
    ∃ v, _root_.iter i t = some v := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [ParityReader.iter_add] at h
  cases hv : _root_.iter i t with
  | none => simp [hv] at h
  | some v => exact ⟨v, rfl⟩

/-! ## The stream of a round certificate -/

namespace Cert
open RoundCert.Cert
variable (c : RoundCert.Cert)

/-- The rest (the arguments below the live part) at the start of round `r`. -/
def rest (t : Term) (r : Nat) : List Term := (c.stateAt t r).2

/-- The layer pushed by round `r`. -/
def layer (t : Term) (r : Nat) : List Term := (c.roundOut (c.m0 + r) (c.stateAt t r).1 []).2

theorem roundOut_snd (m : Nat) (Z : Term) (rs : List Term) :
    (c.roundOut m Z rs).2 = (c.roundOut m Z []).2 ++ rs := by
  simp only [roundOut, List.append_nil, List.append_assoc]

theorem rest_succ (t : Term) (r : Nat) : rest c t (r + 1) = layer c t r ++ rest c t r :=
  roundOut_snd c _ _ _

theorem fpush_le_layer (t : Term) (r : Nat) : c.fpush.length ≤ (layer c t r).length := by
  simp only [layer, roundOut, List.append_nil, List.length_append, List.length_map]
  omega

theorem rest_length (hp : c.fpush ≠ []) (t : Term) : ∀ r, r ≤ (rest c t r).length
  | 0 => Nat.zero_le _
  | r + 1 => by
    have h1 := rest_length hp t r
    have h2 := fpush_le_layer c t r
    have h3 : 0 < c.fpush.length := List.length_pos_iff.mpr hp
    rw [rest_succ, List.length_append]
    omega

/-- Later rests extend earlier ones at the inside: the old rest is never rewritten. -/
theorem rest_add (t : Term) (r : Nat) : ∀ d, ∃ M, rest c t (r + d) = M ++ rest c t r
  | 0 => ⟨[], rfl⟩
  | d + 1 => by
    obtain ⟨M, hM⟩ := rest_add t r d
    exact ⟨layer c t (r + d) ++ M, by rw [← Nat.add_assoc, rest_succ, hM, List.append_assoc]⟩

/-- The `j`-th tooth: position `j` (from the outside) of the rest at round `j + 1`. -/
def tooth (t : Term) (j : Nat) : Term := ((rest c t (j + 1)).reverse[j]?).getD .S

theorem getElem?_rest {t : Term} {r s j : Nat} (hrs : r ≤ s) (hj : j < (rest c t r).length) :
    (rest c t s).reverse[j]? = (rest c t r).reverse[j]? := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hrs
  obtain ⟨M, hM⟩ := rest_add c t r d
  rw [hM, List.reverse_append, List.getElem?_append_left (by simpa using hj)]

theorem tooth_eq (hp : c.fpush ≠ []) {t : Term} {s j : Nat} (hj : j < (rest c t s).length) :
    (rest c t s).reverse[j]? = some (tooth c t j) := by
  have h1 : j < (rest c t (j + 1)).length := Nat.lt_of_lt_of_le (Nat.lt_succ_self j) (rest_length c hp t (j + 1))
  have e1 := getElem?_rest c (s := s + j + 1) (by omega) hj
  have e2 := getElem?_rest c (s := s + j + 1) (by omega) h1
  rw [← e1, e2, tooth]
  have : j < (rest c t (j + 1)).reverse.length := by simpa using h1
  rw [List.getElem?_eq_getElem this, Option.getD_some]

/-- Round `r` puts its layer, reversed, at positions `|rest r|, …` of the stream. -/
theorem tooth_layer (hp : c.fpush ≠ []) {t : Term} {r i : Nat} (hi : i < (layer c t r).length) :
    some (tooth c t ((rest c t r).length + i)) = (layer c t r).reverse[i]? := by
  have hj : (rest c t r).length + i < (rest c t (r + 1)).length := by
    rw [rest_succ, List.length_append]; omega
  rw [← tooth_eq c hp hj, rest_succ, List.reverse_append,
    List.getElem?_append_right (by simp), List.length_reverse, Nat.add_sub_cancel_left]

/-- The live part runs on: from any round state, `s` rounds take at least `s` steps. -/
theorem live (hb : StallLaw.trun c.blockLen c.blockStart = some c.blockEnd)
    (hf : StallLaw.trun c.frameLen c.frameStart = some c.frameEnd) (hpos : 0 < c.frameLen) :
    ∀ (s m : Nat) (Z : Term) (rs : List Term), ∃ n Z' L, s ≤ n ∧ Hd n (c.R m Z rs) (c.R (m + s) Z' L)
  | 0, _, Z, rs => ⟨0, Z, rs, Nat.le_refl 0, .refl _⟩
  | s + 1, m, Z, rs => by
    obtain ⟨n, Z', L, hn, h⟩ := live hb hf hpos s (m + 1) (c.roundOut m Z rs).1 (c.roundOut m Z rs).2
    rw [show m + 1 + s = m + (s + 1) by omega] at h
    exact ⟨_, Z', L, by omega, (c.round hb hf m Z rs).trans h⟩

/-- **The rest is frozen**: from the start of round `r` on, every state of the head run of `t` has the rest of round `r`,
reversed, as the outermost part of its spine. -/
theorem outer_prefix {t : Term} (h : check c t = true) (r : Nat) :
    ∀ n, c.steps r ≤ n → ∃ u, _root_.iter n t = some u ∧ (rest c t r).reverse <+: outer u := by
  have h' := h
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h'
  obtain ⟨⟨⟨hb, hf⟩, hpos⟩, _⟩ := h'
  intro n hn
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h0 := (RoundCert.run h r).iter.1
  obtain ⟨n', Z', L, hn', hl⟩ := live c hb hf hpos i (c.m0 + r) (c.stateAt t r).1 []
  obtain ⟨v, hv⟩ := iter_le hl.iter.1 hn'
  have e := iter_on i hv (rest c t r)
  refine ⟨on v (rest c t r), ?_, ?_⟩
  · rw [ParityReader.iter_add, h0, Option.bind_some]; exact e
  · rw [outer_on]; exact List.prefix_append _ _

/-- **The argument stream of a checked certificate**: the teeth `tooth c t j` form the stream of `t`'s head run. -/
theorem stream {t : Term} (h : check c t = true) (hp : c.fpush ≠ []) : IsStream t (tooth c t) := by
  intro j
  refine ⟨c.steps (j + 1), fun n hn => ?_⟩
  obtain ⟨u, hu, hpre⟩ := outer_prefix c h (j + 1) n hn
  refine ⟨u, hu, ?_⟩
  have hj : j < (rest c t (j + 1)).length := Nat.lt_of_lt_of_le (Nat.lt_succ_self j) (rest_length c hp t (j + 1))
  have hj' : j < (rest c t (j + 1)).reverse.length := by simpa using hj
  obtain ⟨M, hM⟩ := hpre
  rw [← tooth_eq c hp hj, ← hM, List.getElem?_append_left hj']

/-- **Eventually constant** at depth `k` if, from some round on, every pushed entry has one shape at depth `k`. -/
theorem evConst_of_layers (hp : c.fpush ≠ []) {t : Term} {k R : Nat} {σ : Shape}
    (hl : ∀ r, R ≤ r → ∀ x ∈ layer c t r, trunc k x = σ) :
    ∀ j, (rest c t R).length ≤ j → trunc k (tooth c t j) = σ := by
  have hM : ∀ d, ∃ M, rest c t (R + d) = M ++ rest c t R ∧ ∀ x ∈ M, trunc k x = σ := by
    intro d
    induction d with
    | zero => exact ⟨[], rfl, by simp⟩
    | succ d ih =>
      obtain ⟨M, hM, hx⟩ := ih
      refine ⟨layer c t (R + d) ++ M, by rw [← Nat.add_assoc, rest_succ, hM, List.append_assoc], ?_⟩
      intro x hx'
      rcases List.mem_append.mp hx' with h1 | h1
      · exact hl (R + d) (by omega) x h1
      · exact hx x h1
  intro j hj
  obtain ⟨M, hM, hx⟩ := hM (j + 1)
  have hlen : j < (rest c t (R + (j + 1))).length :=
    Nat.lt_of_lt_of_le (by omega) (rest_length c hp t (R + (j + 1)))
  have e := tooth_eq c hp hlen
  rw [hM, List.reverse_append, List.getElem?_append_right (by simpa using hj)] at e
  exact hx _ (List.mem_reverse.mp (List.mem_of_getElem? e))

theorem periodicAt_of_layers (hp : c.fpush ≠ []) {t : Term} {k R : Nat} {σ : Shape}
    (hl : ∀ r, R ≤ r → ∀ x ∈ layer c t r, trunc k x = σ) : PeriodicAt (tooth c t) k :=
  evPeriodic_of_const (evConst_of_layers c hp hl)

end Cert


/-! ## The instance: `S(S(S(S(SS)S))S)SS` -/
namespace Ex
open Cert
open RoundCert.Ex (cex ex A D T1 s check_ex)

theorem hp : cex.fpush ≠ [] := List.cons_ne_nil _ _

/-- **The argument stream of `S(S(S(S(SS)S))S)SS`** is `tooth cex ex`. -/
theorem stream_ex : IsStream ex (tooth cex ex) := stream cex check_ex hp

/-- The counter `X m = D^m A`. -/
abbrev X (m : Nat) : Term := cex.X m

/-- At depth `k` the counter is frozen from `X k` on. -/
theorem X_cut : ∀ k j, k ≤ j → trunc k (X j) = trunc k (X k)
  | 0, _, _ => rfl
  | k + 1, 0, h => absurd h (by omega)
  | k + 1, j + 1, h => by
    show trunc (k + 1) (cex.X (j + 1)) = trunc (k + 1) (cex.X (k + 1))
    rw [RoundCert.Ex.X_ex, RoundCert.Ex.X_ex]
    simp only [trunc, X_cut k j (by omega)]

theorem X_min (k j : Nat) : trunc k (X j) = trunc k (X (min j k)) := by
  by_cases h : k ≤ j
  · rw [Nat.min_eq_right h, X_cut k j h]
  · rw [Nat.min_eq_left (by omega)]

theorem cut3 (k a b d : Nat) (T : Tm) :
    trunc k (inst (env3 (X a) (X b) (X d)) T) = trunc k (inst (env3 (X (min a k)) (X (min b k)) (X (min d k))) T) :=
  trunc_inst T k fun i => match i with
    | 0 => X_min k a
    | 1 => X_min k b
    | 2 => X_min k d
    | _ + 3 => rfl

/-! The entries of the layers, as terms and as open templates in `x 0 = a`, `x 1 = b`, `x 2 = d`. -/

/-- `X i (S s (X i)) (X y)`: the rotating entry. -/
def E1 (i y : Nat) : Term := X i ⬝ (S ⬝ s ⬝ X i) ⬝ X y
/-- `X y (D (X g) (X y)) (E1 i y)`: a block's second entry. -/
def E2 (g y i : Nat) : Term := X y ⬝ (D ⬝ X g ⬝ X y) ⬝ E1 i y
/-- The first block's second entry. -/
def G (a b d : Nat) : Term := X b ⬝ (D ⬝ X a ⬝ X b) ⬝ E1 0 d
/-- The frame's entries. -/
def F1 (x : Nat) : Term := X x ⬝ (T1 ⬝ X x) ⬝ E1 0 x
def F2 (x : Nat) : Term := X x ⬝ (A ⬝ X x) ⬝ E1 0 x

def va : Tm := .x 0
def vb : Tm := .x 1
def vd : Tm := .x 2
def ss : Tm := cl (S ⬝ s)
def tE1 : Tm := .app (.app va (.app ss va)) vb
def tE2 : Tm := .app (.app vb (.app (.app (cl D) va) vb)) (.app (.app vd (.app ss vd)) vb)
def tZ0 (v : Tm) : Tm := .app (.app (cl A) (.app ss (cl A))) v
def tG : Tm := .app (.app vb (.app (.app (cl D) va) vb)) (tZ0 vd)
def tF1 : Tm := .app (.app va (.app (cl T1) va)) (tZ0 va)
def tF2 : Tm := .app (.app va (.app (cl A) va)) (tZ0 va)

theorem E1_inst (i y d : Nat) : E1 i y = inst (env3 (X i) (X y) (X d)) tE1 := rfl
theorem E2_inst (g y i : Nat) : E2 g y i = inst (env3 (X g) (X y) (X i)) tE2 := rfl
theorem G_inst (a b d : Nat) : G a b d = inst (env3 (X a) (X b) (X d)) tG := rfl
theorem F1_inst (x : Nat) : F1 x = inst (env3 (X x) (X x) (X x)) tF1 := rfl
theorem F2_inst (x : Nat) : F2 x = inst (env3 (X x) (X x) (X x)) tF2 := rfl

/-- The depth-4 shape of every pushed entry. -/
def σ : Shape := trunc 4 (E1 0 4)
/-- The depth-5 shape of the rotating entry at the start of a round. -/
def τ : Shape := trunc 5 (E1 0 4)

/-! Finite checks, by `decide` (the counters are frozen past index `k`, so indices `≤ k` suffice). -/
theorem f4E1 : ∀ a, a < 5 → ∀ d, d < 5 → trunc 4 (inst (env3 (X a) (X 4) (X d)) tE1) = σ := by decide +kernel
theorem f4E2 : ∀ a, a < 5 → ∀ d, d < 5 → trunc 4 (inst (env3 (X a) (X 4) (X d)) tE2) = σ := by decide +kernel
theorem f4G : ∀ a, a < 5 → trunc 4 (inst (env3 (X a) (X 4) (X 4)) tG) = σ := by decide +kernel
theorem f4F : trunc 4 (inst (env3 (X 4) (X 4) (X 4)) tF1) = σ ∧ trunc 4 (inst (env3 (X 4) (X 4) (X 4)) tF2) = σ := by
  decide +kernel
theorem f5Z : ∀ y, y < 6 → 4 ≤ y → trunc 5 (inst (env3 (X 0) (X y) (X 0)) tE1) = τ := by decide +kernel
theorem f5E1 : ∀ a, a < 6 → 1 ≤ a → ∀ d, d < 6 → trunc 5 (inst (env3 (X a) (X 5) (X d)) tE1) ≠ τ := by decide +kernel
theorem f5E2 : ∀ a, a < 6 → ∀ d, d < 6 → 1 ≤ d → trunc 5 (inst (env3 (X a) (X 5) (X d)) tE2) ≠ τ := by decide +kernel

theorem t4E1 (i y : Nat) (hy : 4 ≤ y) : trunc 4 (E1 i y) = σ := by
  rw [E1_inst i y 0, cut3, Nat.min_eq_right hy]
  exact f4E1 _ (by omega) _ (by omega)

theorem t4E2 (g y i : Nat) (hy : 4 ≤ y) : trunc 4 (E2 g y i) = σ := by
  rw [E2_inst, cut3, Nat.min_eq_right hy]
  exact f4E2 _ (by omega) _ (by omega)

theorem t4G (a b d : Nat) (hb : 4 ≤ b) (hd : 4 ≤ d) : trunc 4 (G a b d) = σ := by
  rw [G_inst, cut3, Nat.min_eq_right hb, Nat.min_eq_right hd]
  exact f4G _ (by omega)

theorem t4F (x : Nat) (hx : 4 ≤ x) : trunc 4 (F1 x) = σ ∧ trunc 4 (F2 x) = σ := by
  rw [F1_inst, F2_inst, cut3, cut3 4 x, Nat.min_eq_right hx]
  exact f4F

theorem t5Z (y : Nat) (hy : 4 ≤ y) : trunc 5 (E1 0 y) = τ := by
  rw [E1_inst 0 y 0, cut3]
  exact f5Z _ (by omega) (by omega)

theorem t5E1 (i y : Nat) (hi : 1 ≤ i) (hy : 5 ≤ y) : trunc 5 (E1 i y) ≠ τ := by
  rw [E1_inst i y 0, cut3, Nat.min_eq_right hy]
  exact f5E1 _ (by omega) (by omega) _ (by omega)

theorem t5E2 (g y i : Nat) (hi : 1 ≤ i) (hy : 5 ≤ y) : trunc 5 (E2 g y i) ≠ τ := by
  rw [E2_inst, cut3, Nat.min_eq_right hy]
  exact f5E2 _ (by omega) _ (by omega) (by omega)

/-! The layers. -/

theorem lo_succ (b Y : Term) (j : Nat) (Z : Term) :
    (cex.lo b Y (j + 1) Z).2 =
      (cex.lo b Y j (cex.itr b j ⬝ (S ⬝ s ⬝ cex.itr b j) ⬝ Y)).2 ++ [Z, Y ⬝ (D ⬝ cex.itr b j ⬝ Y) ⬝ Z] :=
  rfl

theorem lo_fst (b Y : Term) : ∀ j Z, (cex.lo b Y (j + 1) Z).1 = b ⬝ (S ⬝ s ⬝ b) ⬝ Y
  | 0, _ => rfl
  | j + 1, _ => lo_fst b Y j _

theorem lo_len (b Y : Term) : ∀ j Z, (cex.lo b Y j Z).2.length = 2 * j
  | 0, _ => rfl
  | j + 1, Z => by rw [lo_succ, List.length_append, lo_len b Y j]; simp; omega

/-- The entries pushed by the blocks after the first are `E1 i y` and `E2 g y i` with `i ≥ 1`. -/
theorem lo_mem (y : Nat) :
    ∀ j, ∀ x ∈ (cex.lo cex.base (X y) j (E1 j y)).2, ∃ i, 1 ≤ i ∧ (x = E1 i y ∨ ∃ g, x = E2 g y i)
  | 0 => by intro x hx; simp [RoundCert.Cert.lo] at hx
  | j + 1 => by
    intro x hx
    rw [lo_succ] at hx
    rcases List.mem_append.mp hx with h | h
    · exact lo_mem y j x h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h
      · exact ⟨j + 1, by omega, .inl h⟩
      · exact ⟨j + 1, by omega, .inr ⟨j, h⟩⟩

/-- The rotating entry at the start of round `r` is `A (S s A) (X (4 + r))`. -/
theorem z_ex : ∀ r, (cex.stateAt ex r).1 = E1 0 (4 + r)
  | 0 => rfl
  | r + 1 => by
    show (cex.lo cex.base (cex.X (4 + r + 1)) (4 + r) _).1 = _
    rw [show 4 + r = 3 + r + 1 by omega, lo_fst, show 3 + r + 1 + 1 = 4 + (r + 1) by omega]
    rfl

/-- **The layer of round `r`** (counter `m = r + 4`): the blocks after the first, then the first block's
`E1 0 m` and `G`, then the frame's `F1 m`, `F2 m`. -/
theorem layer_ex (r : Nat) : layer cex ex r =
    (cex.lo cex.base (X (r + 5)) (r + 3) (E1 (r + 3) (r + 5))).2 ++ [E1 0 (r + 4), G (r + 3) (r + 5) (r + 4)] ++
      [F1 (r + 4), F2 (r + 4)] ++ [] := by
  unfold layer
  rw [z_ex]
  show (cex.roundOut (4 + r) (E1 0 (4 + r)) []).2 = _
  rw [show 4 + r = r + 3 + 1 by omega]
  rfl

theorem layer_rev (r : Nat) : (layer cex ex r).reverse =
    F2 (r + 4) :: F1 (r + 4) :: G (r + 3) (r + 5) (r + 4) :: E1 0 (r + 4) ::
      (cex.lo cex.base (X (r + 5)) (r + 3) (E1 (r + 3) (r + 5))).2.reverse := by
  rw [layer_ex]; simp

theorem layer_len (r : Nat) : (layer cex ex r).length = 2 * r + 10 := by
  rw [← List.length_reverse, layer_rev]; simp [lo_len]; omega

/-! Depth `≤ 4`: eventually constant. -/

theorem layer4 (r : Nat) : ∀ x ∈ layer cex ex r, trunc 4 x = σ := by
  intro x hx
  rw [layer_ex] at hx
  simp only [List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with ((h | h | h) | h | h)
  · obtain ⟨i, _, h | ⟨g, h⟩⟩ := lo_mem (r + 5) (r + 3) x h
    · rw [h]; exact t4E1 _ _ (by omega)
    · rw [h]; exact t4E2 _ _ _ (by omega)
  · rw [h]; exact t4E1 _ _ (by omega)
  · rw [h]; exact t4G _ _ _ (by omega) (by omega)
  · rw [h]; exact (t4F _ (by omega)).1
  · rw [h]; exact (t4F _ (by omega)).2

/-- **At depth 4 the stream is eventually constant**: from the end of the transient's rest on, every tooth has
shape `σ`. -/
theorem const4 : ∀ j, (rest cex ex 0).length ≤ j → trunc 4 (tooth cex ex j) = σ :=
  evConst_of_layers cex hp (R := 0) fun r _ => layer4 r

/-- **At every depth `k ≤ 4` the truncated stream is eventually periodic** (indeed constant). -/
theorem periodic_le4 {k : Nat} (hk : k ≤ 4) : PeriodicAt (tooth cex ex) k :=
  (periodicAt_of_layers cex hp (R := 0) fun r _ => layer4 r).mono hk

/-! Depth `≥ 5`: not eventually periodic. -/

theorem tooth_ex {r i : Nat} {x : Term} (h : (layer cex ex r).reverse[i]? = some x) :
    tooth cex ex ((rest cex ex r).length + i) = x := by
  have hi : i < (layer cex ex r).length := by
    have := (List.getElem?_eq_some_iff.mp h).1; simpa using this
  have e := tooth_layer cex hp hi
  rw [h] at e
  exact Option.some.inj e

/-- Each round puts the shape `τ` into the stream (the round's incoming rotating entry). -/
theorem tau_often : ∀ N, ∃ n, N ≤ n ∧ trunc 5 (tooth cex ex n) = τ := by
  intro N
  refine ⟨(rest cex ex N).length + 3, by have := rest_length cex hp ex N; omega, ?_⟩
  rw [tooth_ex (x := E1 0 (N + 4)) (by rw [layer_rev]; rfl)]
  exact t5Z _ (by omega)

/-- Round `r` holds a window of `2 (r + 3)` teeth without the shape `τ`. -/
theorem tau_gaps : ∀ L N, ∃ n, N ≤ n ∧ ∀ i, i < L → trunc 5 (tooth cex ex (n + i)) ≠ τ := by
  intro L N
  refine ⟨(rest cex ex (L + N)).length + 4, by have := rest_length cex hp ex (L + N); omega, ?_⟩
  intro i hi
  have hlen : i < (cex.lo cex.base (X (L + N + 5)) (L + N + 3) (E1 (L + N + 3) (L + N + 5))).2.reverse.length := by
    simp [lo_len]; omega
  obtain ⟨x, hx⟩ : ∃ x, (cex.lo cex.base (X (L + N + 5)) (L + N + 3) (E1 (L + N + 3) (L + N + 5))).2.reverse[i]? = some x :=
    ⟨_, List.getElem?_eq_getElem hlen⟩
  have hmem := List.mem_reverse.mp (List.mem_of_getElem? hx)
  have e : (layer cex ex (L + N)).reverse[i + 4]? = some x := by rw [layer_rev]; exact hx
  rw [show (rest cex ex (L + N)).length + 4 + i = (rest cex ex (L + N)).length + (i + 4) by omega, tooth_ex e]
  obtain ⟨i', hi', h | ⟨g, h⟩⟩ := lo_mem _ _ _ hmem
  · rw [h]; exact t5E1 _ _ hi' (by omega)
  · rw [h]; exact t5E2 _ _ _ hi' (by omega)

/-- **At depth 5 the truncated stream is not eventually periodic.** -/
theorem not_periodic5 : ¬ PeriodicAt (tooth cex ex) 5 := not_evPeriodic tau_often tau_gaps

/-- **Exactly the depths `k ≤ 4` see an eventually periodic stream.** -/
theorem periodicAt_iff {k : Nat} : PeriodicAt (tooth cex ex) k ↔ k ≤ 4 := by
  constructor
  · intro h
    by_cases hk : k ≤ 4
    · exact hk
    · exact absurd (h.mono (by omega)) not_periodic5
  · exact periodic_le4

end Ex

end SpineStream
