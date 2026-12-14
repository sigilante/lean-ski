import Ski.SpineStream
open Term

/-!
# PeriodicLabel: a decidable criterion for periodic truncations of a certified stream

`SpineStream` defines the argument stream of an endless head run (`IsStream`, `Cert.tooth`) and its depth-`k`
truncations (`PeriodicAt`).  A passing round certificate (`RoundCert.check`) does NOT by itself make a truncation
eventually periodic: for `S(S(S(S(SS)S))S)SS`, `SpineStream.Ex.periodicAt_iff` says the depth-`k` stream is eventually
periodic exactly when `k ≤ 4` (restated here as `check_not_sufficient`).  This module gives a sufficient condition that
is checked on finite data.

THE CRITERION (`periodicCheck c t k R M`, a `Bool`).  The depth-`k` shape of an instance of an open template depends
only on the depth-`k` shapes of the values of its variables (`shI_eq`).  So the truncated layers can be computed on
shapes: the counter's shapes `sX` (`sX_eq`), the blocks `alo` (`alo_eq`), a round `aRound` (`aRound_eq`), the rotating
entry's shape at the start of each round `aZ` (`aZ_eq`); the truncated layer of round `r` is
`(aRound (m0 + r) (aZ r)).2` (`layer_eq`).  The criterion asks:
* the rest grows by at least one entry per round (`Stream.lenOK`: the frame pushes, or the blocks push and round 1
  starts with a nonempty rest);
* FREEZING: the counter's depth-`k` shapes at indices `M` and `M + 1` agree; then they agree from `M` on (`sX_freeze`;
  this generalises `SpineStream.Ex.X_cut` from one counter to any `ctx`, with the stabilising index
  checked rather than assumed);
* round `R` has counter `m0 + R ≥ M + 1`;
* with `φ` the frozen shape and `z` the rotating entry's shape at round `R`: the shape `ζ` after the first block on
  the frozen counter is a fixed point of that block, and the blocks on the unfrozen counter (indices `< M`) bring
  `ζ` back to `z`;
* the round word is then `P Q^n T` (`words`; `P` = the frame and the first block, `Q` = one frozen block, `T` = the
  blocks on the unfrozen counter, `n = m0 + r − (M + 1)`), and the check asks that `Q` and `T P` be powers of one
  word `w` (searched among the prefixes of `Q T P`).

SOUNDNESS (`periodic_of_check`).  `check c t = true → periodicCheck c t k R M = true →
IsStream t (tooth c t) ∧ PeriodicAt (tooth c t) k`: the teeth are THE stream of `t`'s head run, and from position
`|rest R| + |P|` on, its depth-`k` truncation is periodic with period `|w|`.  Every round from `R` on is covered by
induction (`words`), not by inspection; the finitely many shapes are compared by the checker.  `PeriodicAt` is
monotone in `k` (`SpineStream.PeriodicAt.mono`), so a pass at depth `k` gives every depth `≤ k`.

GENERIC PIECES.  `evPeriodic_of_blocks`: a sequence cut, from some point on, into consecutive blocks that are each a
power of one nonempty word is eventually periodic.  `Stream.stream`: `SpineStream.Cert.stream` with the hypothesis
`fpush ≠ []` weakened to `∀ r, r ≤ |rest r|` (needed when only the blocks push).

NOT CLAIMED.  The criterion is sufficient, not necessary: it covers a rotating entry whose shape settles after one
frozen block, and round words of the form `P Q^n T` with `Q`, `T P` powers of one word.  A failing check says
nothing about the stream.  `check_not_sufficient` shows that some condition beyond `check` is necessary.
-/

namespace PeriodicLabel
open StallLaw (Tm inst)
open RoundCert (Cert check env3)
open SpineStream (Shape trunc)

/-- The depth-`k` shape of an instance, from shapes of the values of the variables. -/
def shI (σ : Nat → Shape) : Nat → Tm → Shape
  | 0, _ => .cut
  | _ + 1, .S => .leaf .S
  | _ + 1, .K => .leaf .K
  | _ + 1, .I => .leaf .I
  | k + 1, .x i => (σ i).cutAt (k + 1)
  | k + 1, .app f a => .node (shI σ k f) (shI σ k a)

/-- The abstract environment: `x 0`, `x 1`, `x 2` and `S` elsewhere, at depth `k`. -/
def senv (k : Nat) (gs ys zs : Shape) : Nat → Shape
  | 0 => gs
  | 1 => ys
  | 2 => zs
  | _ => trunc k .S

/-- `w` repeated `n` times. -/
def pw {α : Type} (w : List α) : Nat → List α
  | 0 => []
  | n + 1 => pw w n ++ w

/-- `isPow w x`: `x` is a power of `w`. -/
def isPow {α : Type} [DecidableEq α] (w : List α) : Nat → List α → Bool
  | 0, x => x.isEmpty
  | f + 1, x => x.isEmpty || (!w.isEmpty && w.isPrefixOf x && isPow w f (x.drop w.length))

namespace Abs
variable (c : Cert) (k : Nat)

/-- The counter's depth-`k` shapes. -/
def sX : Nat → Shape
  | 0 => trunc k c.base
  | j + 1 => shI (fun _ => sX j) k c.ctx

/-- The blocks, on shapes (mirrors `Cert.lo`). -/
def alo (ys : Shape) : Nat → Shape → Shape × List Shape
  | 0, z => (z, [])
  | j + 1, z =>
    let e := senv k (sX c k j) ys z
    let r := alo ys j (shI e k c.zn)
    (r.1, r.2 ++ c.push.map (shI e k))

/-- A round, on shapes (mirrors `Cert.roundOut`). -/
def aRound (m : Nat) (z : Shape) : Shape × List Shape :=
  let e := senv k (sX c k m) (trunc k .S) z
  let p := alo c k (sX c k (m + 1)) m (shI e k c.fz)
  (p.1, p.2 ++ c.fpush.map (shI e k))

/-- The rotating entry's shape at the start of round `r`. -/
def aZ : Nat → Shape
  | 0 => trunc k c.z0
  | r + 1 => (aRound c k (c.m0 + r) (aZ r)).1

/-! The frozen round, from round `R` on, with the counter frozen from index `M` on. -/

/-- The frozen counter shape. -/
def phi (M : Nat) : Shape := sX c k M
/-- The frame's environment at the frozen round start. -/
def ef (R M : Nat) : Nat → Shape := senv k (phi c k M) (trunc k .S) (aZ c k R)
/-- The rotating entry after the frame. -/
def zf (R M : Nat) : Shape := shI (ef c k R M) k c.fz
/-- The rotating entry after the first frozen block. -/
def zeta (R M : Nat) : Shape := shI (senv k (phi c k M) (phi c k M) (zf c k R M)) k c.zn
/-- The head of the round word: the frame, then the first block on the frozen counter. -/
def wP (R M : Nat) : List Shape :=
  (c.fpush.map (shI (ef c k R M) k)).reverse ++ (c.push.map (shI (senv k (phi c k M) (phi c k M) (zf c k R M)) k)).reverse
/-- The pumped block: one block on the frozen counter at the fixed rotating entry `zeta`. -/
def wQ (R M : Nat) : List Shape := (c.push.map (shI (senv k (phi c k M) (phi c k M) (zeta c k R M)) k)).reverse
/-- The blocks on the unfrozen counter (indices `< M`), from `zeta`. -/
def wT (R M : Nat) : List Shape := (alo c k (phi c k M) M (zeta c k R M)).2.reverse

end Abs

/-! ## Proofs: shapes of instances -/

theorem shI_trunc (e : Nat → Term) : ∀ (t : Tm) (k n : Nat), k ≤ n →
    shI (fun i => trunc n (e i)) k t = trunc k (inst e t)
  | _, 0, _, _ => by cases ‹Tm› <;> rfl
  | .S, _ + 1, _, _ => rfl
  | .K, _ + 1, _, _ => rfl
  | .I, _ + 1, _, _ => rfl
  | .x i, k + 1, n, h => by
    show (trunc n (e i)).cutAt (k + 1) = trunc (k + 1) (e i)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    exact SpineStream.trunc_cutAt (k + 1) d (e i)
  | .app f a, k + 1, n, h => by
    show Shape.node _ _ = Shape.node _ _
    rw [shI_trunc e f k n (by omega), shI_trunc e a k n (by omega)]

theorem shI_eq (e : Nat → Term) (t : Tm) (k : Nat) : shI (fun i => trunc k (e i)) k t = trunc k (inst e t) :=
  shI_trunc e t k k (Nat.le_refl k)

theorem senv_eq (k : Nat) (g Y Z : Term) :
    senv k (trunc k g) (trunc k Y) (trunc k Z) = fun i => trunc k (env3 g Y Z i) := by
  funext i
  match i with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | _ + 3 => rfl

theorem shI_env (k : Nat) (g Y Z : Term) (t : Tm) :
    shI (senv k (trunc k g) (trunc k Y) (trunc k Z)) k t = trunc k (inst (env3 g Y Z) t) := by
  rw [senv_eq]; exact shI_eq _ t k

theorem shI_env_fun (k : Nat) (g Y Z : Term) :
    shI (senv k (trunc k g) (trunc k Y) (trunc k Z)) k = fun t => trunc k (inst (env3 g Y Z) t) :=
  funext (shI_env k g Y Z)

/-! ## Powers of words -/

section Pow
variable {α : Type}

theorem pw_comm (w : List α) : ∀ n, w ++ pw w n = pw w n ++ w
  | 0 => by simp [pw]
  | n + 1 => by simp only [pw, ← List.append_assoc, pw_comm w n]

theorem pw_add (w : List α) (a : Nat) : ∀ b, pw w (a + b) = pw w a ++ pw w b
  | 0 => by simp [pw]
  | b + 1 => by rw [← Nat.add_assoc, pw, pw, pw_add w a b, List.append_assoc]

theorem pw_mul (w : List α) (a : Nat) : ∀ n, pw (pw w a) n = pw w (a * n)
  | 0 => rfl
  | n + 1 => by rw [pw, pw_mul w a n, Nat.mul_succ, pw_add]

theorem pw_reverse (w : List α) : ∀ n, (pw w n).reverse = pw w.reverse n
  | 0 => rfl
  | n + 1 => by rw [pw, List.reverse_append, pw_reverse w n, pw, pw_comm]

theorem pw_length (w : List α) : ∀ n, (pw w n).length = w.length * n
  | 0 => rfl
  | n + 1 => by rw [pw, List.length_append, pw_length w n, Nat.mul_succ]

theorem pw_get (w : List α) (hw : 0 < w.length) : ∀ (N o : Nat), o < w.length * N →
    (pw w N)[o]? = w[o % w.length]?
  | 0, o, h => absurd h (by simp)
  | N + 1, o, h => by
    rw [pw]
    by_cases ho : o < w.length * N
    · rw [List.getElem?_append_left (by rw [pw_length]; exact ho), pw_get w hw N o ho]
    · rw [List.getElem?_append_right (by rw [pw_length]; omega), pw_length]
      have h1 : o - w.length * N < w.length := by rw [Nat.mul_succ] at h; omega
      have h2 : o % w.length = o - w.length * N := by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt ho)
        rw [Nat.add_sub_cancel_left, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      rw [h2]

theorem isPow_sound [DecidableEq α] (w : List α) : ∀ (f : Nat) (x : List α), isPow w f x = true → ∃ n, x = pw w n
  | 0, x, h => ⟨0, by simpa [isPow, pw] using h⟩
  | f + 1, x, h => by
    simp only [isPow, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases h with h | ⟨⟨_, hpre⟩, hrest⟩
    · exact ⟨0, by simpa [pw] using h⟩
    · obtain ⟨n, hn⟩ := isPow_sound w f _ hrest
      refine ⟨n + 1, ?_⟩
      have hp := List.prefix_iff_eq_take.mp (List.isPrefixOf_iff_prefix.mp hpre)
      rw [pw, ← pw_comm, ← hn]
      calc x = List.take w.length x ++ List.drop w.length x := (List.take_append_drop _ _).symm
        _ = w ++ List.drop w.length x := by rw [← hp]
end Pow

/-! ## The abstract run is the truncation of the run -/

namespace Abs
open SpineStream.Cert (rest layer tooth)
variable (c : Cert) (k : Nat)

theorem sX_eq : ∀ j, sX c k j = trunc k (c.X j)
  | 0 => rfl
  | j + 1 => by
    show shI (fun _ => sX c k j) k c.ctx = trunc k (inst (fun _ => c.X j) c.ctx)
    rw [sX_eq j]; exact shI_eq (fun _ => c.X j) c.ctx k

theorem alo_eq (Y : Term) : ∀ j Z, alo c k (trunc k Y) j (trunc k Z) =
    (trunc k (c.lo c.base Y j Z).1, (c.lo c.base Y j Z).2.map (trunc k))
  | 0, _ => rfl
  | j + 1, Z => by
    have e : senv k (sX c k j) (trunc k Y) (trunc k Z) = senv k (trunc k (c.X j)) (trunc k Y) (trunc k Z) := by
      rw [sX_eq]
    simp only [alo, RoundCert.Cert.lo, e, shI_env]
    rw [show trunc k (inst (env3 (c.X j) Y Z) c.zn) = trunc k (inst (env3 (c.itr c.base j) Y Z) c.zn) from rfl,
      alo_eq Y j]
    simp only [List.map_append, List.map_map, shI_env_fun]
    rfl

theorem aRound_eq (m : Nat) (Z : Term) : aRound c k m (trunc k Z) =
    (trunc k (c.roundOut m Z []).1, (c.roundOut m Z []).2.map (trunc k)) := by
  simp only [aRound, shI_env, sX_eq, alo_eq, RoundCert.Cert.roundOut, List.append_nil, List.map_append,
    List.map_map, shI_env_fun]
  rfl

theorem roundOut_fst (m : Nat) (Z : Term) (rs : List Term) : (c.roundOut m Z rs).1 = (c.roundOut m Z []).1 := rfl

theorem aZ_eq (t : Term) : ∀ r, aZ c k r = trunc k (c.stateAt t r).1
  | 0 => rfl
  | r + 1 => by
    show (aRound c k (c.m0 + r) (aZ c k r)).1 = trunc k (c.roundOut (c.m0 + r) (c.stateAt t r).1 (c.stateAt t r).2).1
    rw [aZ_eq t r, aRound_eq, roundOut_fst c _ _ (c.stateAt t r).2]

theorem layer_eq (t : Term) (r : Nat) : (layer c t r).map (trunc k) = (aRound c k (c.m0 + r) (aZ c k r)).2 := by
  rw [aZ_eq c k t, aRound_eq]; rfl

end Abs

/-! ## The frozen round -/

namespace Abs
variable {c : Cert} {k : Nat}

/-- **Freezing**: one equal step of the counter's shapes makes them constant from there on (`X_cut`, generalised). -/
theorem sX_freeze {M : Nat} (h : sX c k (M + 1) = sX c k M) : ∀ d, sX c k (M + d) = sX c k M
  | 0 => rfl
  | d + 1 => by
    show shI (fun _ => sX c k (M + d)) k c.ctx = _
    rw [sX_freeze h d]; exact h

/-- The blocks on the frozen counter, at a fixed rotating entry, repeat one word. -/
theorem alo_mid {M : Nat} {φ ζ : Shape} (hφ : ∀ d, sX c k (M + d) = φ) (hζ : shI (senv k φ φ ζ) k c.zn = ζ) :
    ∀ n, alo c k φ (M + n) ζ =
      ((alo c k φ M ζ).1, (alo c k φ M ζ).2 ++ pw (c.push.map (shI (senv k φ φ ζ) k)) n)
  | 0 => by simp [pw]
  | n + 1 => by
    show alo c k φ (M + n + 1) ζ = _
    simp only [alo, hφ n, hζ]
    rw [alo_mid hφ hζ n]
    simp [pw, List.append_assoc]

/-- A round on the frozen counter (`m = M + n + 1`). -/
theorem aRound_mid {R M : Nat} (hφ : ∀ d, sX c k (M + d) = phi c k M)
    (hζ : shI (senv k (phi c k M) (phi c k M) (zeta c k R M)) k c.zn = zeta c k R M) (n : Nat) :
    aRound c k (M + n + 1) (aZ c k R) =
      ((alo c k (phi c k M) M (zeta c k R M)).1,
        (alo c k (phi c k M) M (zeta c k R M)).2 ++ pw (c.push.map (shI (senv k (phi c k M) (phi c k M) (zeta c k R M)) k)) n
          ++ c.push.map (shI (senv k (phi c k M) (phi c k M) (zf c k R M)) k) ++ c.fpush.map (shI (ef c k R M) k)) := by
  have h1 : sX c k (M + n + 1) = phi c k M := hφ (n + 1)
  have h2 : sX c k (M + n + 1 + 1) = phi c k M := hφ (n + 2)
  have h0 : sX c k (M + n) = phi c k M := hφ n
  rw [show aRound c k (M + n + 1) (aZ c k R) = ((alo c k (phi c k M) (M + n + 1) (zf c k R M)).1,
      (alo c k (phi c k M) (M + n + 1) (zf c k R M)).2 ++ c.fpush.map (shI (ef c k R M) k)) by
    simp only [aRound, h1, h2]; rfl]
  rw [show alo c k (phi c k M) (M + n + 1) (zf c k R M) = ((alo c k (phi c k M) (M + n) (zeta c k R M)).1,
      (alo c k (phi c k M) (M + n) (zeta c k R M)).2 ++ c.push.map (shI (senv k (phi c k M) (phi c k M) (zf c k R M)) k)) by
    simp only [alo, h0]; rfl]
  rw [alo_mid hφ hζ n]

end Abs

namespace Abs
open SpineStream.Cert (rest layer)
variable {c : Cert} {k : Nat}

/-- **The round words from round `R` on**: `P Q^n T`, the rotating entry's shape unchanged. -/
theorem words {R M : Nat} (t : Term) (hφ : ∀ d, sX c k (M + d) = phi c k M)
    (hζ : shI (senv k (phi c k M) (phi c k M) (zeta c k R M)) k c.zn = zeta c k R M)
    (hz : (alo c k (phi c k M) M (zeta c k R M)).1 = aZ c k R) (hm : M + 1 ≤ c.m0 + R) :
    ∀ d, aZ c k (R + d) = aZ c k R ∧
      ((layer c t (R + d)).map (trunc k)).reverse = wP c k R M ++ pw (wQ c k R M) (c.m0 + R + d - (M + 1)) ++ wT c k R M := by
  have key : ∀ d, aRound c k (c.m0 + (R + d)) (aZ c k R) = aRound c k (M + (c.m0 + R + d - (M + 1)) + 1) (aZ c k R) :=
    fun d => by rw [show c.m0 + (R + d) = M + (c.m0 + R + d - (M + 1)) + 1 by omega]
  have hz' : ∀ d, aZ c k (R + d) = aZ c k R := by
    intro d
    induction d with
    | zero => rfl
    | succ d ih =>
      show (aRound c k (c.m0 + (R + d)) (aZ c k (R + d))).1 = _
      rw [ih, key d, aRound_mid hφ hζ]
      exact hz
  intro d
  refine ⟨hz' d, ?_⟩
  rw [layer_eq, hz' d, key d, aRound_mid hφ hζ]
  simp only [List.reverse_append, pw_reverse, wP, wQ, wT, List.append_assoc]

end Abs

/-! ## The stream, when the rest grows -/

namespace Stream
open SpineStream (IsStream)
open SpineStream.Cert (rest layer tooth rest_succ getElem?_rest outer_prefix)
variable (c : Cert) {t : Term}

theorem tooth_eq (hlen : ∀ r, r ≤ (rest c t r).length) {s j : Nat} (hj : j < (rest c t s).length) :
    (rest c t s).reverse[j]? = some (tooth c t j) := by
  have h1 : j < (rest c t (j + 1)).length := Nat.lt_of_lt_of_le (Nat.lt_succ_self j) (hlen (j + 1))
  have e1 := getElem?_rest c (s := s + j + 1) (by omega) hj
  have e2 := getElem?_rest c (s := s + j + 1) (by omega) h1
  rw [← e1, e2, tooth]
  have : j < (rest c t (j + 1)).reverse.length := by simpa using h1
  rw [List.getElem?_eq_getElem this, Option.getD_some]

theorem tooth_layer (hlen : ∀ r, r ≤ (rest c t r).length) {r i : Nat} (hi : i < (layer c t r).length) :
    some (tooth c t ((rest c t r).length + i)) = (layer c t r).reverse[i]? := by
  have hj : (rest c t r).length + i < (rest c t (r + 1)).length := by
    rw [rest_succ, List.length_append]; omega
  rw [← tooth_eq c hlen hj, rest_succ, List.reverse_append,
    List.getElem?_append_right (by simp), List.length_reverse, Nat.add_sub_cancel_left]

/-- The stream of a checked certificate whose rest grows at least one entry a round. -/
theorem stream (h : check c t = true) (hlen : ∀ r, r ≤ (rest c t r).length) : IsStream t (tooth c t) := by
  intro j
  refine ⟨c.steps (j + 1), fun n hn => ?_⟩
  obtain ⟨u, hu, hpre⟩ := outer_prefix c h (j + 1) n hn
  refine ⟨u, hu, ?_⟩
  have hj : j < (rest c t (j + 1)).length := Nat.lt_of_lt_of_le (Nat.lt_succ_self j) (hlen (j + 1))
  have hj' : j < (rest c t (j + 1)).reverse.length := by simpa using hj
  obtain ⟨M, hM⟩ := hpre
  rw [← tooth_eq c hlen hj, ← hM, List.getElem?_append_left hj']

theorem lo_len (b Y : Term) : ∀ j Z, (c.lo b Y j Z).2.length = c.push.length * j
  | 0, _ => rfl
  | j + 1, Z => by
    simp only [RoundCert.Cert.lo, List.length_append, List.length_map, lo_len b Y j, Nat.mul_succ]

theorem layer_len (r : Nat) : (layer c t r).length = c.push.length * (c.m0 + r) + c.fpush.length := by
  simp only [layer, RoundCert.Cert.roundOut, List.append_nil, List.length_append, List.length_map, lo_len]

/-- The rest grows: a frame that pushes, or blocks that push and a first round that leaves a rest. -/
def lenOK (c : Cert) (t : Term) : Bool :=
  !c.fpush.isEmpty || (!c.push.isEmpty && (decide (1 ≤ c.m0) || !(rest c t 1).isEmpty))

theorem rest_length (h : lenOK c t = true) : ∀ r, r ≤ (rest c t r).length := by
  simp only [lenOK, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    decide_eq_true_eq] at h
  rcases h with hf | ⟨hp, h1⟩
  · exact SpineStream.Cert.rest_length c hf t
  · have hp' : 0 < c.push.length := List.length_pos_iff.mpr hp
    intro r
    induction r with
    | zero => exact Nat.zero_le _
    | succ r ih =>
      rw [rest_succ, List.length_append, layer_len]
      cases r with
      | zero =>
        rcases h1 with h1 | h1
        · have := Nat.mul_le_mul hp' h1; simp at this ⊢; omega
        · have := List.length_pos_iff.mpr h1
          rw [rest_succ, List.length_append, layer_len] at this
          simp at this ⊢; omega
      | succ r =>
        have := Nat.mul_le_mul hp' (show 1 ≤ c.m0 + (r + 1) by omega)
        omega

end Stream

/-! ## Blocks that are powers of one word -/

/-- A sequence cut, from position `B R` on, into consecutive blocks `V r` (at `B r`), each a power of one nonempty
word `w`, is eventually periodic with period `|w|`. -/
theorem evPeriodic_of_blocks {α : Type} (g : Nat → α) (w : List α) (hw : 0 < w.length) (B : Nat → Nat)
    (V : Nat → List α) (R : Nat) (hB : ∀ d, B (R + d + 1) = B (R + d) + (V (R + d)).length) (hBr : ∀ r, r ≤ B r)
    (hV : ∀ d, ∃ N, V (R + d) = pw w N)
    (hg : ∀ d o, o < (V (R + d)).length → some (g (B (R + d) + o)) = (V (R + d))[o]?) :
    SpineStream.EvPeriodic g := by
  have off : ∀ d, ∃ q, B (R + d) = B R + w.length * q := by
    intro d
    induction d with
    | zero => exact ⟨0, by simp⟩
    | succ d ih =>
      obtain ⟨q, hq⟩ := ih
      obtain ⟨N, hN⟩ := hV d
      refine ⟨q + N, ?_⟩
      rw [← Nat.add_assoc, hB, hq, hN, pw_length, Nat.mul_add, Nat.add_assoc]
  have cover : ∀ e n, B R ≤ n → n < B (R + e) → ∃ d o, o < (V (R + d)).length ∧ n = B (R + d) + o := by
    intro e
    induction e with
    | zero => intro n h1 h2; exact absurd h2 (by simpa using h1)
    | succ e ih =>
      intro n h1 h2
      by_cases h3 : n < B (R + e)
      · exact ih n h1 h3
      · rw [← Nat.add_assoc, hB] at h2
        exact ⟨e, n - B (R + e), by omega, by omega⟩
  have val : ∀ n, B R ≤ n → some (g n) = w[(n - B R) % w.length]? := by
    intro n hn
    obtain ⟨d, o, ho, rfl⟩ := cover (n + 1) n hn (by have := hBr (R + (n + 1)); omega)
    obtain ⟨q, hq⟩ := off d
    obtain ⟨N, hN⟩ := hV d
    rw [hg d o ho, hN, pw_get w hw N o (by rw [hN, pw_length] at ho; exact ho), hq,
      show B R + w.length * q + o - B R = o + w.length * q by omega, Nat.add_mul_mod_self_left]
  refine ⟨B R, w.length, hw, fun n hn => Option.some.inj ?_⟩
  rw [val (n + w.length) (by omega), val n hn, show n + w.length - B R = n - B R + w.length by omega,
    Nat.add_mod_right]

/-! ## The criterion and its soundness -/

open Abs in
/-- **The criterion** at depth `k`, from round `R`, with the counter frozen from index `M`: the rest grows
(`lenOK`); the counter's depth-`k` shapes agree at `M` and `M + 1`; round `R` has counter `≥ M + 1`; the rotating
entry's shape after the first frozen block is a fixed point of the block, and the blocks on the unfrozen counter
bring it back to its shape at round `R`; and the pumped block `Q` and the word `T P` are powers of one word. -/
def periodicCheck (c : Cert) (t : Term) (k R M : Nat) : Bool :=
  Stream.lenOK c t &&
  decide (sX c k (M + 1) = sX c k M) &&
  decide (M + 1 ≤ c.m0 + R) &&
  decide (shI (senv k (phi c k M) (phi c k M) (zeta c k R M)) k c.zn = zeta c k R M) &&
  decide ((alo c k (phi c k M) M (zeta c k R M)).1 = aZ c k R) &&
  (List.range (wQ c k R M ++ wT c k R M ++ wP c k R M).length).any fun d =>
    isPow ((wQ c k R M ++ wT c k R M ++ wP c k R M).take (d + 1)) (wQ c k R M).length (wQ c k R M) &&
    isPow ((wQ c k R M ++ wT c k R M ++ wP c k R M).take (d + 1)) (wT c k R M ++ wP c k R M).length
      (wT c k R M ++ wP c k R M)

open SpineStream (IsStream PeriodicAt) in
open SpineStream.Cert (rest layer tooth rest_succ) in
open Abs in
/-- **Soundness.**  A checked round certificate whose criterion passes at depth `k` gives the argument stream of
`t`'s head run, and that stream cut at depth `k` is eventually periodic. -/
theorem periodic_of_check {c : Cert} {t : Term} {k R M : Nat} (h : check c t = true)
    (hc : periodicCheck c t k R M = true) : IsStream t (tooth c t) ∧ PeriodicAt (tooth c t) k := by
  simp only [periodicCheck, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range] at hc
  obtain ⟨⟨⟨⟨⟨hlen, hfr⟩, hm⟩, hζ⟩, hz⟩, d0, hd0, hQ, hTP⟩ := hc
  have hlen' := Stream.rest_length c hlen
  refine ⟨Stream.stream c h hlen', ?_⟩
  have hφ : ∀ d, sX c k (M + d) = phi c k M := sX_freeze hfr
  have hw := words t hφ hζ hz hm
  obtain ⟨a, ha⟩ := isPow_sound _ _ _ hQ
  obtain ⟨b, hb⟩ := isPow_sound _ _ _ hTP
  have hwl : 0 < ((wQ c k R M ++ wT c k R M ++ wP c k R M).take (d0 + 1)).length := by
    rw [List.length_take]; omega
  generalize (wQ c k R M ++ wT c k R M ++ wP c k R M).take (d0 + 1) = w at ha hb hwl
  have tl : ∀ r i, i < (layer c t r).length →
      some (trunc k (tooth c t ((rest c t r).length + i))) = ((layer c t r).map (trunc k)).reverse[i]? := by
    intro r i hi
    rw [← List.map_reverse, List.getElem?_map, ← Stream.tooth_layer c hlen' hi]
    rfl
  have hlay : ∀ d, (layer c t (R + d)).length =
      (wP c k R M).length + (pw (wQ c k R M) (c.m0 + R + d - (M + 1))).length + (wT c k R M).length := by
    intro d
    have := congrArg List.length (hw d).2
    simp only [List.length_reverse, List.length_map, List.length_append] at this
    exact this
  have hn : ∀ d, c.m0 + (R + d) - (M + 1) = c.m0 + R + d - (M + 1) := fun d => by omega
  refine evPeriodic_of_blocks (fun j => trunc k (tooth c t j)) w hwl (fun r => (rest c t r).length + (wP c k R M).length)
    (fun r => pw (wQ c k R M) (c.m0 + r - (M + 1)) ++ wT c k R M ++ wP c k R M) R ?_ ?_ ?_ ?_
  · intro d
    show (rest c t (R + d + 1)).length + (wP c k R M).length = (rest c t (R + d)).length + (wP c k R M).length +
      (pw (wQ c k R M) (c.m0 + (R + d) - (M + 1)) ++ wT c k R M ++ wP c k R M).length
    rw [rest_succ, List.length_append, hlay, hn]
    simp only [List.length_append]
    omega
  · intro r; have := hlen' r; omega
  · intro d
    refine ⟨a * (c.m0 + R + d - (M + 1)) + b, ?_⟩
    show pw (wQ c k R M) (c.m0 + (R + d) - (M + 1)) ++ wT c k R M ++ wP c k R M = _
    rw [hn, List.append_assoc, hb, ha, pw_mul, ← pw_add]
  · intro d o ho
    show some (trunc k (tooth c t ((rest c t (R + d)).length + (wP c k R M).length + o))) =
      (pw (wQ c k R M) (c.m0 + (R + d) - (M + 1)) ++ wT c k R M ++ wP c k R M)[o]?
    rw [hn] at ho ⊢
    by_cases h1 : o < (pw (wQ c k R M) (c.m0 + R + d - (M + 1)) ++ wT c k R M).length
    · rw [Nat.add_assoc, tl (R + d) _ (by rw [hlay]; simp only [List.length_append] at h1; omega), (hw d).2,
        List.getElem?_append_left h1, List.append_assoc, List.getElem?_append_right (by simp),
        show (wP c k R M).length + o - (wP c k R M).length = o by omega]
    · have h2 : (rest c t (R + d)).length + (wP c k R M).length + o =
          (rest c t (R + d + 1)).length + (o - (pw (wQ c k R M) (c.m0 + R + d - (M + 1)) ++ wT c k R M).length) := by
        rw [rest_succ, List.length_append, hlay]; simp only [List.length_append] at h1 ⊢; omega
      have h3 : o - (pw (wQ c k R M) (c.m0 + R + d - (M + 1)) ++ wT c k R M).length < (wP c k R M).length := by
        simp only [List.length_append] at ho h1 ⊢; omega
      have h4 := hlay (d + 1)
      have h5 := h3
      simp only [List.length_append] at h5 h4
      rw [h2, show R + d + 1 = R + (d + 1) from rfl, tl (R + (d + 1)) _ (by simp only [List.length_append]; omega), (hw (d + 1)).2, List.append_assoc,
        List.getElem?_append_left h3, List.getElem?_append_right (by omega)]

/-- **A round certificate alone does not make the truncated stream periodic**: `S(S(S(S(SS)S))S)SS` has a checked
certificate, and its depth-5 stream is not eventually periodic (`SpineStream.Ex.not_periodic5`; that `tooth cex ex` is the stream of the term is `SpineStream.Ex.stream_ex`). -/
theorem check_not_sufficient : ∃ (c : Cert) (t : Term), check c t = true ∧ ¬ SpineStream.PeriodicAt (SpineStream.Cert.tooth c t) 5 :=
  ⟨RoundCert.Ex.cex, RoundCert.Ex.ex, RoundCert.Ex.check_ex, SpineStream.Ex.not_periodic5⟩

end PeriodicLabel
