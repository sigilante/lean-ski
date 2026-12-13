import Ski.TwoMark
import Ski.Routes
import Ski.Adjacency
import Ski.PausedCounter
open Term
open SteeredLoop (on)

/-!
# OneStone: places that fire on the partner first

Head reduction only (`ParityStack.Hd`).  Marks: `K` (opaque: the rest, or a stale partner), `I` (the partner, or the
fresh partner).  Every fixed part is a pure `S`-term.  No enumeration and no search: every result is a law over all
runs, a composition of library pins, or a pin of one run checked by `.of_runH rfl` or `decide`.

1. SIMULATION AND THE BAKED STATE (parts 0, 1).  `img_hd`: a marked run is matched step for step by a run of every
   image; `fill X Y` puts `X` at every `K` and `Y` at every `I`, and `fill_hd` is the substitution form.
   `baked_law`: for EVERY pure place `L`, ANY rest `W`, ANY nonempty list `ss` of stale entries, ANY fresh `f` and
   tail: no fresh or tail POSITION reaches the head before a position filled by the rest or a stale entry is called
   (`TwoMark.real_two_stones` at the start `L K Kᵏ I Iʳ`).  The reading is positional, as in TwoMark; nothing is said
   after that call.  `no_return_marked`: before that call the marked run never has the shape `L' K I …`.
   `rest_first`: the place `S` calls the rest first, on the fresh partner, so "the stale partner is called first"
   is not a law for all pure places.

2. THE CLASS `Fires` (part 2).  `Fires L n o lm := Hd n (L K I) (on I (o :: lm))`: L calls the partner before the
   rest, using only those two arguments; `o` is the HAND-OVER.  Uniformity in the rest, the partner and the tail is a
   consequence (`fires_real`), not a hypothesis.  Places that need three or more arguments are not in the class.
   What the hand-over head decides:
   * the hand-over contains the partner (`handover_has_partner`, from `FirstCall.first_call_last`); a bare rest is
     excluded (`no_bare_rest`); its head is `S`, `K` or `I` (`head_cases`);
   * `K`-headed `K a₀ …`: the next firings run on old data (`two_firings`, `third_call`); for `K I …` the
     REFLECTOR (`reflector`), the stale-replay law: from `L^a W ⬝ L V ⬝ r`, after exactly `2 n a` steps the base
     `W` is at the head on the ORIGINAL `L V` (only this endpoint is stated); `TwoStones.orbit` is an instance
     (`p_fires`, `orbit_again`);
   * `I`-headed: REPLAY (`replay`): the original partner `L V` is at the head again at time `2 n`;
   * `S`-headed (a handle): the rest is called first on the fresh partner (`handle_escape`); the zip of
     `Routes.zip` hands over `S K I` under a caller and is outside the class (`zip_handover`).

3. THE CONDITIONAL COMPARISON (part 4).  If some pure `L` has `Fires L n (S ⬝ K ⬝ I) lm`, towers of `L` compare with
   free exits (`half`, `cmp_le`, `cmp_gt`): the base of the shorter tower is called on a handle on the remainder of
   the longer.  This is vacuous if no such `L` exists; none is known, and none is claimed to exist.

4. PREPAID PING-PONG (part 5, `OneStone.Prepaid`).  The protocol of `PausedCounter.cancel` (two prepaid towers fired
   directly on each other, without a caller), with a unit `S (S S S)` that fires on ONE argument: 8 steps a pair
   (10 in `PausedCounter.cancel`, 18 in `Routes.zip`).  What is new is only the unit.  Every rest is stored inside
   one `S`, so this is NOT the applied format of `TwoStones`.  `fire3 K I` is the hand-over `S K I` in 3 steps for
   the prepaid pseudo-place `X ↦ unit (S X)`, which is not of the form `L ⬝ X` with `L` pure.

5. THE LAST MILE (part 6, `OneStone.LastMile`).  States `stateA`, `stateB`, `stateC` from which the hand-over
   `S r i` follows: SUFFICIENT, not necessary (`birth_gives`, `armed_gives` reach `I (S K I) …` without the wrap).
   Nothing here reaches them from `L K I`.  `delivered_wrap`: the delivered handle of `Routes.handle_delivered`
   builds the wrap with two entries between it and the partner, where State B needs one.

6. THE WRAP HAND-OVER LAW, CONDITIONAL (part 7).  `Bad x`: `x` contains a node `u ⬝ I` with `u` containing `K` and
   not `K`-headed (`S K I` is bad).  `Inv`: no argument contains a bad node, and (when `S`-headed) every segment of
   arguments ending at a bare `I` contains a `K`-headed entry or is `K`-free (the automaton `St`, `stp`, `run`, `Xi`).
   `Armed`: `S e₁ e₂ I R` with `e₁` `S`-headed and `args e₁` of dirty status.  `inv_step`: one step from an `Inv`,
   non-armed state gives an `Inv` state or a `K` head; `inv_start`: `L K I` with `L` pure is `Inv`.
   `no_bad_handover_of_unarmed`, `no_wrap_handover_of_unarmed`, `not_fires_SKI_of_unarmed`: for pure `L`, if no
   Armed state occurs on the head run from `L K I` before time `n`, the state at time `n` is not `I` applied to a
   first argument with a bad node (in particular not `I (S K I) …`).  The exception is real: `armed_gives` with
   `armed_example`, `armed_example_inv`.
   OPEN: whether an Armed state is reachable from `L K I` for a pure `L`.  NOT COVERED: hand-overs that hold `K`
   without a bad node (for instance `S K K`, `S (S K)`, `K`-headed ones).  The order invariant `Z` ("no `K`-containing,
   `I`-free entry behind an `I`-containing one, in any `S`-headed spine") excludes `armed_example`
   (`z_armed_example`); its invariance under every step is a hand argument, NOT proved here, and it leaves armed
   states: `zE` is Armed, `Inv` and `Z` (`zE_*`).  The pins `beta_*`, `gamma_*` show that the first proposal (the
   front before the first bare `I`, `xiFront`) is broken by non-armed steps, while `Inv` is not at issue there.

No claim about universality.

AFTER REVIEW (statement fidelity; mechanical check; hand recount; merged from two reviews).  Every result elaborates
with no `sorry`, no `native_decide`, no axiom declaration and no `set_option`; `#print axioms` gives `propext` and
`Quot.sound` only (several use fewer).  `fire3` (3), `round` (4), `two_rounds` (8 on 4 arguments), `stateA` (5),
`stateB` (4), `stateC` (6), `delivered_wrap` (4), `half` (n + 1) and `armed_gives` (3) were recounted by hand.
`baked_law` is POSITIONAL, as in `TwoMark.real_two_stones`.  `Fires L n o lm` holds for unique `n`, `o`, `lm` exactly
when the marked run of `L K I` calls the partner before the rest with these two arguments only.  `reflector` states
only the endpoint and covers the hand-over `K I …` exactly, with the second count of the form `L V`.  `rest_first`
is a one-step pin for the place `S` (not in `Fires`); the reading that calling the rest first is progress rather than
a second pop is commentary.  Part 4 is conditional and vacuous if no pure place fires with the hand-over `S K I`.
The prepaid ping-pong is the protocol of `PausedCounter.cancel` with a cheaper unit; it is not the applied format.
The last-mile states are sufficient, not necessary.  `Bad`, the automaton and `Inv` formalise the stated invariant;
`abs_step`, decided over all cases, is exactly the inequality used in `inv_step`; `sk_born_step` is
`Routes.born_atomic_step` for the non-atomic function part `S K`.  `Armed` was narrowed by `hdS e₁` as the review
recommended (a local change; `not_armed_Ihead`, `not_armed_Khead` show what it excludes); the law is conditional and
the reachability of an armed state is open.  The narrowing, `not_fires_SKI_of_unarmed` in the notation of part 2,
`not_armed_*`, `gamma_not_armed`, `xiFront` and the `beta_front_*`/`gamma_front_*` pins come from the integration
of the reviews and have had no second reading.
-/

namespace OneStone
open ParityStack (Hd)
open ParityReader (hdS hdK)
open Routes (hasI)
open TwoMark (Img ImgL)

/-! ## 0. Forward simulation; the two-colour fill -/

/-- fill the marks: `K ↦ X`, `I ↦ Y` -/
def fill (X Y : Term) : Term → Term
  | .S => S
  | .K => X
  | .I => Y
  | .app f x => fill X Y f ⬝ fill X Y x

theorem img_fill (X Y : Term) : ∀ m : Term, Img (· = X) (· = Y) m (fill X Y m)
  | .S => rfl
  | .K => rfl
  | .I => rfl
  | .app f x => ⟨_, _, rfl, img_fill X Y f, img_fill X Y x⟩

theorem img_fill_eq {X Y : Term} : ∀ {m p : Term}, Img (· = X) (· = Y) m p → p = fill X Y m
  | .S, _, h => h
  | .K, _, h => h
  | .I, _, h => h
  | .app f x, _, h => by
    obtain ⟨f', x', rfl, hf, hx⟩ := h
    rw [img_fill_eq hf, img_fill_eq hx]; rfl

/-- **Forward simulation.**  A marked head run is matched, step for step, by a head run of every image. -/
theorem img_hd {P Q : Term → Prop} {n : Nat} {m m' : Term} (h : Hd n m m') :
    ∀ {p : Term}, Img P Q m p → ∃ q, Hd n p q ∧ Img P Q m' q := by
  induction h with
  | refl _ => intro p hi; exact ⟨p, .refl _, hi⟩
  | step h1 hs _ ih =>
    intro p hi
    obtain ⟨p1, e1, i1⟩ := TwoMark.img_step hi hs h1
    obtain ⟨q, hq, iq⟩ := ih i1
    obtain ⟨l, rfl⟩ := TwoMark.img_hdS_on hi hs
    exact ⟨q, .step e1 (by rw [SealClosed.hdS_on]; rfl) hq, iq⟩

theorem fill_hd {n : Nat} {m m' : Term} (X Y : Term) (h : Hd n m m') : Hd n (fill X Y m) (fill X Y m') := by
  obtain ⟨q, hq, iq⟩ := img_hd h (img_fill X Y m)
  rw [img_fill_eq iq] at hq; exact hq

theorem fill_pure (X Y : Term) : ∀ {t : Term}, HnfS.PureS t → fill X Y t = t
  | _, .S => rfl
  | _, .app h1 h2 => by rw [fill, fill_pure X Y h1, fill_pure X Y h2]

theorem fill_on (X Y : Term) : ∀ (l : List Term) (h : Term),
    fill X Y (on h l) = on (fill X Y h) (l.map (fill X Y))
  | [], _ => rfl
  | x :: l, h => by
    show fill X Y (on (h ⬝ x) l) = _
    rw [fill_on X Y l (h ⬝ x)]; rfl

theorem on_append (h : Term) (l m : List Term) : on h (l ++ m) = on (on h l) m := by
  simp [List.foldl_append]

theorem on_on_cons (X a : Term) (ms t : List Term) : on (on X (a :: ms)) t = on X (a :: (ms ++ t)) := by
  rw [← on_append]; rfl

theorem hasK_fill_IK : ∀ o : Term, FreeRound.hasK (fill I K o) = hasI o
  | .S => rfl
  | .K => rfl
  | .I => rfl
  | .app f x => by
    show (FreeRound.hasK (fill I K f) || FreeRound.hasK (fill I K x)) = (hasI f || hasI x)
    rw [hasK_fill_IK f, hasK_fill_IK x]

/-! ## 1. The baked state, for EVERY pure place: one rest, `k ≥ 1` stale entries, then the fresh partner -/

open TwoStones (stones)

/-- the marked baked state: place `Lm`, the rest `K`, `k` stale entries `K`, the fresh `I`, the tail (all `I`) -/
def bstart (Lm : Term) (k : Nat) (r : List Term) : Term :=
  on (Lm ⬝ K) (List.replicate k K ++ I :: r.map fun _ => I)

theorem stones_rep : ∀ (k : Nat) (m : List Term), stones (List.replicate k K ++ m) = k + stones m
  | 0, m => by simp
  | k + 1, m => by
    show stones (K :: (List.replicate k K ++ m)) = _
    have hK : hasI K = false := rfl
    simp only [stones, hK, Bool.false_eq_true, if_false, stones_rep k m]
    show 1 + (k + stones m) = k + 1 + stones m
    omega

theorem bstart_stones {Lm : Term} (hI : hasI Lm = false) (k : Nat) (hk : 1 ≤ k) (r : List Term) :
    2 ≤ stones (GrowthWall.args (bstart Lm k r)) := by
  have e : GrowthWall.args (bstart Lm k r) = GrowthWall.args Lm ++ (K :: (List.replicate k K ++ I :: r.map fun _ => I)) := by
    unfold bstart; rw [GrowthWall.args_on]; simp [GrowthWall.args]
  rw [e, TwoStones.stones_append_free _ _ (TwoStones.args_noI hI)]
  have hK : hasI K = false := rfl
  have h2 : stones (K :: (List.replicate k K ++ I :: r.map fun _ => I)) =
      1 + stones (List.replicate k K ++ I :: r.map fun _ => I) := by
    simp only [stones, hK, Bool.false_eq_true, if_false]; rfl
  rw [h2, stones_rep]
  omega

/-- the fillings: `K` ↦ the rest `W` or a stale entry; `I` ↦ the fresh `f` or a tail entry -/
def PW (W : Term) (ss : List Term) (c : Term) : Prop := c = W ∨ c ∈ ss

theorem img_on {P Q : Term → Prop} : ∀ (lm l : List Term) {a b : Term}, Img P Q a b → ImgL P Q lm l →
    Img P Q (on a lm) (on b l)
  | [], [], _, _, h, _ => h
  | _ :: lm, y :: l, _, b, h, hl => img_on lm l (b := b ⬝ y) ⟨b, y, rfl, h, hl.1⟩ hl.2
  | [], _ :: _, _, _, _, hl => hl.elim
  | _ :: _, [], _, _, _, hl => hl.elim

theorem imgL_append {P Q : Term → Prop} : ∀ {a b c d : List Term}, ImgL P Q a b → ImgL P Q c d →
    ImgL P Q (a ++ c) (b ++ d)
  | [], [], _, _, _, h => h
  | _ :: _, _ :: _, _, _, h, h' => ⟨h.1, imgL_append h.2 h'⟩
  | [], _ :: _, _, _, h, _ => h.elim
  | _ :: _, [], _, _, h, _ => h.elim

theorem imgL_rep {P Q : Term → Prop} : ∀ (ss : List Term), (∀ c ∈ ss, P c) →
    ImgL P Q (List.replicate ss.length K) ss
  | [], _ => trivial
  | s :: ss, h => ⟨h s (by simp), imgL_rep ss (fun c hc => h c (by simp [hc]))⟩

theorem imgL_tail {P Q : Term → Prop} : ∀ (r : List Term), (∀ c ∈ r, Q c) →
    ImgL P Q (r.map fun _ => I) r
  | [], _ => trivial
  | x :: r, h => ⟨h x (by simp), imgL_tail r (fun c hc => h c (by simp [hc]))⟩

theorem img_bstart {L : Term} (hL : HnfS.PureS L) (W f : Term) (ss r : List Term) :
    Img (PW W ss) (TwoMark.QF f r) (bstart L ss.length r) (on (L ⬝ W) (ss ++ f :: r)) := by
  unfold bstart
  refine img_on _ _ ⟨L, W, rfl, TwoMark.img_pure hL, .inl rfl⟩ ?_
  refine imgL_append (imgL_rep ss (fun c hc => .inr hc)) ⟨.inl rfl, imgL_tail r (fun c hc => .inr hc)⟩

/-- **THE BAKED-STATE LAW (every pure place).**  Let `L` be ANY pure place, `W` the rest, `ss` a NONEMPTY list of stale
entries, `f` the fresh partner, `r` a tail (all of them ANY terms).  Every head run from `L W ss f r` either (A) is,
at its end, the image of the marked run, which is `S`- or `K`-headed and never `I`-headed (no fresh or tail position
at the head), or (B) has CALLED the rest `W` or a stale entry (positionally: a `K` position filled by it) at a time
`j < n`. -/
theorem baked_law {L : Term} (hL : HnfS.PureS L) (W f : Term) (ss r : List Term) (hss : ss ≠ [])
    {n : Nat} {q : Term} (h : Hd n (on (L ⬝ W) (ss ++ f :: r)) q) :
    (∃ m', Hd n (bstart L ss.length r) m' ∧ Img (PW W ss) (TwoMark.QF f r) m' q ∧
      (hdS m' = true ∨ hdK m' = true) ∧ ∀ l, m' ≠ on I l) ∨
    (∃ j c l lm, j < n ∧ (c = W ∨ c ∈ ss) ∧ Hd j (on (L ⬝ W) (ss ++ f :: r)) (on c l) ∧
      Hd j (bstart L ss.length r) (on K lm) ∧ ImgL (PW W ss) (TwoMark.QF f r) lm l) := by
  have hp := (SealClosed.pure_iff L).2 hL
  have hI : hasI L = false := by
    cases e : hasI L with
    | false => rfl
    | true => exact absurd e hp.2
  have hs : hdS (bstart L ss.length r) = true := by
    unfold bstart; rw [SealClosed.hdS_on]; exact SealClosed.pure_hdS (t := L) hp.1 hp.2
  have hk : 1 ≤ ss.length := by
    cases ss with
    | nil => exact absurd rfl hss
    | cons _ _ => simp
  exact TwoMark.real_two_stones hs (bstart_stones hI _ hk r) (img_bstart hL W f ss r) h

/-- **No return before a call (marked).**  Before a rest or stale position is called, the marked run of the baked
state never takes the one-smaller shape `L' K I …` (a place `L'` free of `I`, with no `K`-headed top argument, `S`-headed,
followed by a rest position and directly a fresh position). -/
theorem no_return_marked {L L' : Term} (hL : HnfS.PureS L) (k : Nat) (hk : 1 ≤ k) (r : List Term)
    (hI' : hasI L' = false) (hS' : hdS L' = true) (h0 : stones (GrowthWall.args L') = 0) (lm : List Term) {n : Nat}
    (h : Hd n (bstart L k r) (on L' (K :: I :: lm))) : False := by
  have hp := (SealClosed.pure_iff L).2 hL
  have hI : hasI L = false := by
    cases e : hasI L with
    | false => rfl
    | true => exact absurd e hp.2
  have hs : hdS (bstart L k r) = true := by
    unfold bstart; rw [SealClosed.hdS_on]; exact SealClosed.pure_hdS (t := L) hp.1 hp.2
  have st := TwoStones.stn_hd h (.inl ⟨hs, bstart_stones hI k hk r⟩)
  rcases st with ⟨_, g⟩ | g
  · rw [GrowthWall.args_on, TwoStones.stones_append_free _ _ (TwoStones.args_noI hI')] at g
    have hK : hasI K = false := rfl
    have hKk : hdK K = true := rfl
    have hIt : hasI I = true := rfl
    simp only [stones, hK, hKk, hIt, Bool.false_eq_true, if_false, if_true, SealClosed.bn, h0] at g
    omega
  · rw [ForLoop.hdK_on, ParityReader.hdK_of_hdS hS'] at g
    cases g

/-- **The law is sharp in the order of the calls**: the place `S` calls the REST first, on the fresh partner, with the
stale one buried under the fresh (one step).  So "the stale partner is called first" is not a law for all pure places. -/
theorem rest_first (W s f : Term) (r : List Term) :
    Hd 1 (on (S ⬝ W) (s :: f :: r)) (on W (f :: (s ⬝ f) :: r)) :=
  (show Hd 1 (S ⬝ W ⬝ s ⬝ f) (W ⬝ f ⬝ (s ⬝ f)) from .of_runH rfl).apps r

/-! ## 2. The class FIRES: the count fires on its first argument, with one argument, uniformly -/

/-- **`Fires L n o lm`**: the marked count `L K` (rest `K`) on the partner `I` (one argument, nothing behind) reaches,
after exactly `n` steps, the partner at the head; `o` (the HAND-OVER) is its first argument, `lm` the others. -/
def Fires (L : Term) (n : Nat) (o : Term) (lm : List Term) : Prop := Hd n (L ⬝ K ⬝ I) (on I (o :: lm))

/-- the real firing: for ANY rest `X`, ANY partner `Y`, ANY tail `r` -/
theorem fires_real {L : Term} (hL : HnfS.PureS L) {n : Nat} {o : Term} {lm : List Term} (hF : Fires L n o lm)
    (X Y : Term) (r : List Term) :
    Hd n (on (L ⬝ X ⬝ Y) r) (on Y (fill X Y o :: (lm.map (fill X Y) ++ r))) := by
  have h := fill_hd X Y hF
  have e0 : fill X Y (L ⬝ K ⬝ I) = L ⬝ X ⬝ Y := by
    show fill X Y L ⬝ X ⬝ Y = _; rw [fill_pure X Y hL]
  rw [e0, fill_on] at h
  have h2 := h.apps r
  rw [show List.foldl Term.app (on (fill X Y I) (List.map (fill X Y) (o :: lm))) r =
      on Y (fill X Y o :: (lm.map (fill X Y) ++ r)) by
    rw [show (fill X Y o :: (lm.map (fill X Y) ++ r)) = (fill X Y o :: lm.map (fill X Y)) ++ r from rfl, on_append]
    rfl] at h2
  exact h2

/-- **The hand-over contains the partner** (the first-call law, `FirstCall.first_call_last`, read in this class). -/
theorem handover_has_partner {L : Term} (hL : HnfS.PureS L) {n : Nat} {o : Term} {lm : List Term}
    (hF : Fires L n o lm) : hasI o = true := by
  have h := fill_hd I K hF
  have e0 : fill I K (L ⬝ K ⬝ I) = L ⬝ I ⬝ K := by
    show fill I K L ⬝ I ⬝ K = _; rw [fill_pure I K hL]
  rw [e0, fill_on] at h
  have hp := (SealClosed.pure_iff L).2 hL
  have hu : FreeRound.hasK (L ⬝ I) = false := by
    show (FreeRound.hasK L || FreeRound.hasK I) = false; rw [hp.1]; rfl
  have := FirstCall.first_call_last (e' := fill I K o) (l := lm.map (fill I K)) hu h
  rwa [hasK_fill_IK] at this

/-- so the bare rest is never the hand-over -/
theorem no_bare_rest {L : Term} (hL : HnfS.PureS L) {n : Nat} {lm : List Term} : ¬ Fires L n K lm :=
  fun hF => by have := handover_has_partner hL hF; cases this

/-! ### The hand-over is `K`-headed: the count's next firing is on old data -/

/-- **Two firings with a `K`-headed hand-over `K a₀ ms`.**  From `L X ⬝ L V ⬝ r` (ANY `X`, `V`, `r`): the count fires on
the partner (`n` steps), the partner `L V` fires on the hand-over (`n` steps), and the rest `X` is at the head with first
argument `a₀` filled by `X` and the ORIGINAL partner `L V`. -/
theorem two_firings {L : Term} (hL : HnfS.PureS L) {n : Nat} {a0 : Term} {ms lm : List Term}
    (hF : Fires L n (on K (a0 :: ms)) lm) (X V : Term) (r : List Term) :
    ∃ l, Hd (n + n) (on (L ⬝ X) (L ⬝ V :: r)) (on X (fill X (L ⬝ V) a0 :: l)) := by
  have h1 := fires_real hL hF X (L ⬝ V) r
  have eo : fill X (L ⬝ V) (on K (a0 :: ms)) = on X (fill X (L ⬝ V) a0 :: ms.map (fill X (L ⬝ V))) := by
    rw [fill_on]; rfl
  rw [eo] at h1
  have h2 := fires_real hL hF V (on X (fill X (L ⬝ V) a0 :: ms.map (fill X (L ⬝ V))))
    (lm.map (fill X (L ⬝ V)) ++ r)
  rw [on_on_cons] at h2
  exact ⟨_, h1.trans h2⟩

/-- **The third firing is on old data.**  With `X = L W'`: after `3 n` steps the head is `a₀` filled by `L W'` (the
first count, one smaller) and the ORIGINAL partner `L V`: a fixed marked term of the format over these two values;
the partner's products of the second firing are behind it. -/
theorem third_call {L : Term} (hL : HnfS.PureS L) {n : Nat} {a0 : Term} {ms lm : List Term}
    (hF : Fires L n (on K (a0 :: ms)) lm) (W' V : Term) (r : List Term) :
    ∃ l, Hd (n + n + n) (on (L ⬝ (L ⬝ W')) (L ⬝ V :: r)) (on (fill (L ⬝ W') (L ⬝ V) a0) l) := by
  obtain ⟨l, h⟩ := two_firings hL hF (L ⬝ W') V r
  exact ⟨_, h.trans (fires_real hL hF W' (fill (L ⬝ W') (L ⬝ V) a0) l)⟩

/-- the place's count tower `L^a W` -/
def tower (L W : Term) : Nat → Term
  | 0 => W
  | a + 1 => L ⬝ tower L W a

/-- **THE REFLECTOR LAW (applied hand-over `K I ms`).**  For EVERY pure place that fires on its first argument with
the hand-over `K I …` (the rest applied to the partner first), for ALL `a`, `W`, `V`, `r`: from `L^a W ⬝ L V ⬝ r`, after
exactly `2 n a` steps the base `W` is at the head with the ORIGINAL partner `L V` as its first argument: the stale
replay.  Only this endpoint is stated (the intermediate firings are not).  It covers the hand-over `K I …` exactly,
with the second count of the form `L V`. -/
theorem reflector {L : Term} (hL : HnfS.PureS L) {n : Nat} {ms lm : List Term}
    (hF : Fires L n (on K (I :: ms)) lm) (W V : Term) :
    ∀ (a : Nat) (r : List Term), ∃ l, Hd (2 * n * a) (on (tower L W a) (L ⬝ V :: r)) (on W (L ⬝ V :: l))
  | 0, r => ⟨r, .refl _⟩
  | a + 1, r => by
    obtain ⟨l1, h1⟩ := two_firings hL hF (tower L W a) V r
    obtain ⟨l2, h2⟩ := reflector hL hF W V a l1
    exact ⟨l2, (h1.trans h2).cast (by rw [Nat.mul_succ]; omega)⟩

/-! ### The hand-over is `I`-headed: the partner is replayed at once -/

/-- **Replay.**  With an `I`-headed hand-over `I ms` (the partner applied to data), after `2 n` steps the ORIGINAL
partner `L V` is at the head again (ANY `X`, `V`, `r`). -/
theorem replay {L : Term} (hL : HnfS.PureS L) {n : Nat} {ms lm : List Term}
    (hF : Fires L n (on I ms) lm) (X V : Term) (r : List Term) :
    ∃ l, Hd (n + n) (on (L ⬝ X) (L ⬝ V :: r)) (on (L ⬝ V) l) := by
  have h1 := fires_real hL hF X (L ⬝ V) r
  have h2 := fires_real hL hF V (fill X (L ⬝ V) (on I ms)) (lm.map (fill X (L ⬝ V)) ++ r)
  have eo : fill X (L ⬝ V) (on I ms) = on (L ⬝ V) (ms.map (fill X (L ⬝ V))) := by rw [fill_on]; rfl
  rw [eo, ← on_append] at h2
  rw [eo] at h1
  exact ⟨_, h1.trans h2⟩

/-- **The head of a hand-over is `S`, `K` or `I`**: the three cases above are exhaustive (`K` bare excluded by
`no_bare_rest`; `S`-headed: the escape, part 3). -/
theorem head_cases : ∀ o : Term, (∃ l, o = on S l) ∨ (∃ l, o = on K l) ∨ (∃ l, o = on I l)
  | .S => .inl ⟨[], rfl⟩
  | .K => .inr (.inl ⟨[], rfl⟩)
  | .I => .inr (.inr ⟨[], rfl⟩)
  | .app f x => by
    rcases head_cases f with ⟨l, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩
    · exact .inl ⟨l ++ [x], (TwoMark.on_snoc _ _ _).symm⟩
    · exact .inr (.inl ⟨l ++ [x], (TwoMark.on_snoc _ _ _).symm⟩)
    · exact .inr (.inr ⟨l ++ [x], (TwoMark.on_snoc _ _ _).symm⟩)

/-! ## 3. Instances and the escape -/

/-- the borrow counter's unary place over `S S` is in the class, with the applied hand-over `K I`
(`TwoStones.fire7` at `U = K`, `a = I`) -/
theorem p_fires : Fires (BorrowCounter.pdg TwoStones.ρ 0) 7 (on K [I])
    [K ⬝ TwoStones.H K ⬝ I, TwoStones.J K I] := TwoStones.fire7 K I

theorem pure_p : HnfS.PureS (BorrowCounter.pdg TwoStones.ρ 0) := TwoMark.pure_pdg TwoMark.pure_ρ

/-- `TwoStones.orbit` is the instance (`2 · 7 = 14`) -/
theorem orbit_again (W V : Term) (a : Nat) (r : List Term) :
    ∃ l, Hd (2 * 7 * a) (on (tower (BorrowCounter.pdg TwoStones.ρ 0) W a)
      (BorrowCounter.pdg TwoStones.ρ 0 ⬝ V :: r)) (on W (BorrowCounter.pdg TwoStones.ρ 0 ⬝ V :: l)) :=
  reflector pure_p p_fires W V a r

/-- **The escape: an `S`-headed hand-over (a handle `S X B`).**  Called on the fresh `f`, the rest `X` is called
FIRST, on the fresh, and the stale `B` is buried under it (one step). -/
theorem handle_escape (X B f : Term) (r : List Term) :
    Hd 1 (on (S ⬝ X ⬝ B) (f :: r)) (on X (f :: (B ⬝ f) :: r)) :=
  (show Hd 1 (S ⬝ X ⬝ B ⬝ f) (X ⬝ f ⬝ (B ⬝ f)) from .of_runH rfl).apps r

/-- the zip's round, marked (rest `K`, partner `I`): the partner is called (under the caller `Y`) on the handle
`S K I`: the `S`-headed case (`Routes.zip_round` at `A = K`, `v = I`) -/
theorem zip_handover (y : Term) :
    Hd 9 (BorrowCounter.Y ⬝ (S ⬝ (Routes.cu ⬝ (S ⬝ K)) ⬝ y ⬝ I))
      (on (BorrowCounter.Y ⬝ (I ⬝ (S ⬝ K ⬝ I)))
        [S ⬝ K ⬝ I ⬝ (I ⬝ (S ⬝ K ⬝ I)), y ⬝ I, BorrowCounter.a1 (S ⬝ (Routes.cu ⬝ (S ⬝ K)) ⬝ y ⬝ I),
          BorrowCounter.a2 (S ⬝ (Routes.cu ⬝ (S ⬝ K)) ⬝ y ⬝ I), BorrowCounter.a3 (S ⬝ (Routes.cu ⬝ (S ⬝ K)) ⬝ y ⬝ I)]) :=
  Routes.zip_round K y I

/-! ## 4. The class where the round progresses: the handle hand-over `S K I` (conditional) -/

/-- **Half round with the handle hand-over.**  If the place fires on its first argument with the hand-over `S K I`,
then from `L X ⬝ S V g ⬝ r` (ANY `X`, `V`, `g`, `r`), after `n + 1` steps the OTHER rest `V` is at the head, on a handle
`S X (S V g)` on the first count's rest. -/
theorem half {L : Term} (hL : HnfS.PureS L) {n : Nat} {lm : List Term} (hF : Fires L n (S ⬝ K ⬝ I) lm)
    (X V g : Term) (r : List Term) :
    ∃ l, Hd (n + 1) (on (L ⬝ X) (S ⬝ V ⬝ g :: r)) (on V (S ⬝ X ⬝ (S ⬝ V ⬝ g) :: l)) := by
  have h1 := fires_real hL hF X (S ⬝ V ⬝ g) r
  exact ⟨_, h1.trans (handle_escape V g (S ⬝ X ⬝ (S ⬝ V ⬝ g)) _)⟩

/-- **Comparison, first tower not longer** (conditional on the class). -/
theorem cmp_le {L : Term} (hL : HnfS.PureS L) {n : Nat} {lm : List Term} (hF : Fires L n (S ⬝ K ⬝ I) lm)
    (e1 e2 : Term) : ∀ (a b : Nat) (g : Term) (r : List Term), a ≤ b → ∃ g' l,
      Hd (2 * (n + 1) * a) (on (tower L e1 a) (S ⬝ tower L e2 b ⬝ g :: r))
        (on e1 (S ⬝ tower L e2 (b - a) ⬝ g' :: l))
  | 0, b, g, r, _ => ⟨g, r, .refl _⟩
  | a + 1, 0, _, _, h => absurd h (by omega)
  | a + 1, b + 1, g, r, h => by
    obtain ⟨l1, h1⟩ := half hL hF (tower L e1 a) (tower L e2 (b + 1)) g r
    obtain ⟨l2, h2⟩ := half hL hF (tower L e2 b) (tower L e1 a) (S ⬝ tower L e2 (b + 1) ⬝ g) l1
    obtain ⟨g', l3, h3⟩ := cmp_le hL hF e1 e2 a b _ l2 (by omega)
    refine ⟨g', l3, ?_⟩
    rw [show b + 1 - (a + 1) = b - a by omega]
    exact ((h1.trans h2).trans h3).cast (by simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_assoc]; omega)

/-- **Comparison, first tower longer** (conditional on the class). -/
theorem cmp_gt {L : Term} (hL : HnfS.PureS L) {n : Nat} {lm : List Term} (hF : Fires L n (S ⬝ K ⬝ I) lm)
    (e1 e2 : Term) : ∀ (a b : Nat) (g : Term) (r : List Term), b < a → ∃ g' l,
      Hd (2 * (n + 1) * b + (n + 1)) (on (tower L e1 a) (S ⬝ tower L e2 b ⬝ g :: r))
        (on e2 (S ⬝ tower L e1 (a - b - 1) ⬝ g' :: l))
  | 0, _, _, _, h => absurd h (by omega)
  | a + 1, 0, g, r, _ => by
    obtain ⟨l1, h1⟩ := half hL hF (tower L e1 a) e2 g r
    exact ⟨_, l1, h1.cast (by omega)⟩
  | a + 1, b + 1, g, r, h => by
    obtain ⟨l1, h1⟩ := half hL hF (tower L e1 a) (tower L e2 (b + 1)) g r
    obtain ⟨l2, h2⟩ := half hL hF (tower L e2 b) (tower L e1 a) (S ⬝ tower L e2 (b + 1) ⬝ g) l1
    obtain ⟨g', l3, h3⟩ := cmp_gt hL hF e1 e2 a b _ l2 (by omega)
    refine ⟨g', l3, ?_⟩
    rw [show a + 1 - (b + 1) - 1 = a - b - 1 by omega]
    exact ((h1.trans h2).trans h3).cast (by simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_assoc]; omega)

/-! ## 5. Prepaid ping-pong: the protocol of `PausedCounter.cancel` with a one-argument unit -/

namespace Prepaid
open BorrowCounter (To)

/-- the unit `S (S S S)` -/
def unit : Term := S ⬝ (S ⬝ S ⬝ S)

/-- a prepaid count of `n` units on the base `e`; every rest stands inside ONE `S` -/
def ptower (e : Term) : Nat → Term
  | 0 => e
  | n + 1 => unit ⬝ (S ⬝ ptower e n)

theorem unit_leaves : PureSBasics.leaves unit = 4 := by decide

/-- **One firing (3 steps).**  `S (SSS) (S R) a → S S S a (S R a) → S a (S a) (S R a) → a (S R a) (S a (S R a))`. -/
theorem fire3 (R a : Term) :
    Hd 3 (unit ⬝ (S ⬝ R) ⬝ a) (a ⬝ (S ⬝ R ⬝ a) ⬝ (S ⬝ a ⬝ (S ⬝ R ⬝ a))) := .of_runH rfl

/-- **One round (4 steps).**  The count on `R₀` fires on the handle `Z = S R' X` of the other count; the handle calls
`R'` on `N = S R₀ Z`, a handle on the popped rest `R₀`. -/
theorem round (R₀ R' X : Term) :
    Hd 4 (unit ⬝ (S ⬝ R₀) ⬝ (S ⬝ R' ⬝ X))
      (R' ⬝ (S ⬝ R₀ ⬝ (S ⬝ R' ⬝ X)) ⬝ (X ⬝ (S ⬝ R₀ ⬝ (S ⬝ R' ⬝ X)))
        ⬝ (S ⬝ (S ⬝ R' ⬝ X) ⬝ (S ⬝ R₀ ⬝ (S ⬝ R' ⬝ X)))) := .of_runH rfl

theorem round_to (R₀ R' X : Term) :
    To 4 2 (unit ⬝ (S ⬝ R₀) ⬝ (S ⬝ R' ⬝ X)) (R' ⬝ (S ⬝ R₀ ⬝ (S ⬝ R' ⬝ X))) :=
  ⟨[X ⬝ (S ⬝ R₀ ⬝ (S ⬝ R' ⬝ X)), S ⬝ (S ⬝ R' ⬝ X) ⬝ (S ⬝ R₀ ⬝ (S ⬝ R' ⬝ X))], rfl, round R₀ R' X⟩

/-- **Two rounds**: one unit of each count; the state has the same form again. -/
theorem two_rounds (A B X : Term) :
    To 8 4 (unit ⬝ (S ⬝ A) ⬝ (S ⬝ (unit ⬝ (S ⬝ B)) ⬝ X))
      (A ⬝ (S ⬝ B ⬝ (S ⬝ A ⬝ (S ⬝ (unit ⬝ (S ⬝ B)) ⬝ X)))) :=
  (round_to A (unit ⬝ (S ⬝ B)) X).trans (round_to B A (S ⬝ (unit ⬝ (S ⬝ B)) ⬝ X))

/-- first count not longer: its base `e₁` is called on a handle on the `b − a` units left of the second -/
theorem ping_le (e1 e2 : Term) : ∀ (a b : Nat) (X : Term), a ≤ b → ∃ w,
    To (8 * a) (4 * a) (ptower e1 a ⬝ (S ⬝ ptower e2 b ⬝ X)) (e1 ⬝ (S ⬝ ptower e2 (b - a) ⬝ w))
  | 0, b, X, _ => ⟨X, [], rfl, by rw [Nat.sub_zero]; exact Hd.refl _⟩
  | a + 1, 0, _, h => absurd h (by omega)
  | a + 1, b + 1, X, h => by
    obtain ⟨w, hw⟩ := ping_le e1 e2 a b (S ⬝ ptower e1 a ⬝ (S ⬝ (unit ⬝ (S ⬝ ptower e2 b)) ⬝ X)) (by omega)
    refine ⟨w, ?_⟩
    rw [show b + 1 - (a + 1) = b - a by omega]
    exact ((two_rounds (ptower e1 a) (ptower e2 b) X).trans hw).cast (by omega) (by omega)

/-- first count longer: the base `e₂` is called on a handle on the `a − b − 1` units left of the first -/
theorem ping_gt (e1 e2 : Term) : ∀ (a b : Nat) (X : Term), b < a → ∃ w,
    To (8 * b + 4) (4 * b + 2) (ptower e1 a ⬝ (S ⬝ ptower e2 b ⬝ X)) (e2 ⬝ (S ⬝ ptower e1 (a - b - 1) ⬝ w))
  | 0, _, _, h => absurd h (by omega)
  | a + 1, 0, X, _ => ⟨S ⬝ e2 ⬝ X, by
      rw [show a + 1 - 0 - 1 = a by omega]
      exact round_to (ptower e1 a) e2 X⟩
  | a + 1, b + 1, X, h => by
    obtain ⟨w, hw⟩ := ping_gt e1 e2 a b (S ⬝ ptower e1 a ⬝ (S ⬝ (unit ⬝ (S ⬝ ptower e2 b)) ⬝ X)) (by omega)
    refine ⟨w, ?_⟩
    rw [show a + 1 - (b + 1) - 1 = a - b - 1 by omega]
    exact ((two_rounds (ptower e1 a) (ptower e2 b) X).trans hw).cast (by omega) (by omega)

/-- **THE PREPAID PING-PONG.**  Two prepaid counts of `a` and `b` units over ANY bases `e₁`, `e₂`, fired on each
other with no caller: state `ptower e₁ a ⬝ (S (ptower e₂ b) X)`, ANY `X`.  Each firing pops the firing count and hands
the other a handle on the popped rest; the counts alternate (first count first).  `a ≤ b`: `e₁` is at the head after
exactly `8 a` steps, on a handle on the `b − a` units left of the second count, with `4 a` further arguments; `b < a`:
`e₂` after exactly `8 b + 4` steps, on a handle on the `a − b − 1` units left of the first, with `4 b + 2` further
arguments.  The second part `w` of the handle is only given existentially.  The protocol is that of
`PausedCounter.cancel`; the unit is cheaper (one argument, 8 steps a pair). -/
theorem ping (e1 e2 X : Term) (a b : Nat) :
    (a ≤ b → ∃ w, To (8 * a) (4 * a) (ptower e1 a ⬝ (S ⬝ ptower e2 b ⬝ X)) (e1 ⬝ (S ⬝ ptower e2 (b - a) ⬝ w))) ∧
    (b < a → ∃ w, To (8 * b + 4) (4 * b + 2) (ptower e1 a ⬝ (S ⬝ ptower e2 b ⬝ X))
      (e2 ⬝ (S ⬝ ptower e1 (a - b - 1) ⬝ w))) :=
  ⟨ping_le e1 e2 a b X, ping_gt e1 e2 a b X⟩

/-- in the marked firing state (rest `K` wrapped, the other's rest `I` in the handle, stale `K` in the handle) there
is no stone in front of the first `I`-carrier -/
theorem marked_no_stone : stones (GrowthWall.args (unit ⬝ (S ⬝ K) ⬝ (S ⬝ I ⬝ K))) = 0 := by decide

/-- and the fresh mark reaches the head in 4 steps without any `K` being called -/
theorem marked_round :
    Hd 4 (unit ⬝ (S ⬝ K) ⬝ (S ⬝ I ⬝ K))
      (I ⬝ (S ⬝ K ⬝ (S ⬝ I ⬝ K)) ⬝ (K ⬝ (S ⬝ K ⬝ (S ⬝ I ⬝ K))) ⬝ (S ⬝ (S ⬝ I ⬝ K) ⬝ (S ⬝ K ⬝ (S ⬝ I ⬝ K)))) :=
  round K I K

end Prepaid

/-! ## 6. The last mile: states from which the hand-over `S r i` follows (sufficient, not necessary) -/

namespace LastMile

/-- the wrap that turns `i` into the hand-over: `wrap r i ⇒ S S S i (S r i) ⇒ … ⇒ i (S r i) …` -/
def wrap (r : Term) : Term := S ⬝ (S ⬝ S ⬝ S) ⬝ (S ⬝ r)

/-- **State A**: `[S, X, wrap r, i]` (any `X`): `S S X (wrap r) i ⇒⁵ i (S r i) …`. -/
theorem stateA (X r i : Term) :
    Hd 5 (S ⬝ S ⬝ X ⬝ wrap r ⬝ i) (i ⬝ (S ⬝ r ⬝ i) ⬝ (S ⬝ i ⬝ (S ⬝ r ⬝ i)) ⬝ (X ⬝ wrap r ⬝ i)) := .of_runH rfl

/-- **State B**: `[wrap r, w, i]` (any `w`): `S (wrap r) w i ⇒⁴ i (S r i) …`. -/
theorem stateB (w r i : Term) :
    Hd 4 (S ⬝ wrap r ⬝ w ⬝ i) (i ⬝ (S ⬝ r ⬝ i) ⬝ (S ⬝ i ⬝ (S ⬝ r ⬝ i)) ⬝ (w ⬝ i)) := .of_runH rfl

/-- **State C**: `[S S, S (S S S), S r, i]`: one step to State A with `X = S r`. -/
theorem stateC (r i : Term) :
    Hd 6 (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ r) ⬝ i)
      (i ⬝ (S ⬝ r ⬝ i) ⬝ (S ⬝ i ⬝ (S ⬝ r ⬝ i)) ⬝ (S ⬝ r ⬝ wrap r ⬝ i)) := .of_runH rfl

/-- marked State C: the fresh `I` comes to the head on the handle `S K I` with no `K` called -/
theorem lastmile_marked :
    Hd 6 (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ (S ⬝ K) ⬝ I)
      (I ⬝ (S ⬝ K ⬝ I) ⬝ (S ⬝ I ⬝ (S ⬝ K ⬝ I)) ⬝ (S ⬝ K ⬝ wrap K ⬝ I)) := stateC K I

/-- `Routes.handle_delivered` at `x = S (S S) (S (S S S))`, two steps further: the wrap `wrap r` is built, but TWO
entries (`S r (wrap r)` and `r (S r)`) stand between it and `i`; State B needs one. -/
theorem delivered_wrap (r i : Term) :
    Hd 4 (S ⬝ (S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ S)))) ⬝ S ⬝ r ⬝ i)
      (S ⬝ (wrap r) ⬝ (S ⬝ r ⬝ wrap r) ⬝ (r ⬝ (S ⬝ r)) ⬝ i) := .of_runH rfl

/-- **The states are not necessary (1)**: `[S I, S K, I]` reaches `I (S K I) …` in 2 steps, with no wrap. -/
theorem birth_gives : Hd 2 (S ⬝ (S ⬝ I) ⬝ (S ⬝ K) ⬝ I) (I ⬝ (S ⬝ K ⬝ I) ⬝ (I ⬝ (S ⬝ K ⬝ I))) := .of_runH rfl

/-- **The states are not necessary (2)**: the armed state `[S (S I) (S K), K, I]` (part 7) reaches `I (S K I) …` in 3
steps. -/
theorem armed_gives :
    Hd 3 (S ⬝ (S ⬝ (S ⬝ I) ⬝ (S ⬝ K)) ⬝ K ⬝ I) (I ⬝ (S ⬝ K ⬝ I) ⬝ (I ⬝ (S ⬝ K ⬝ I)) ⬝ (K ⬝ I)) := .of_runH rfl

end LastMile

/-! ## 7. The wrap hand-over law, conditional on no armed state -/

section HandOver
open ParityStack (Hd)
open ParityReader (hdS hdK)
open FreeRound (hasK)
open WriteCompare (Occ)

/-! ### Definitions -/

/-- a node `u ⬝ I` with `u` K-containing and not K-headed, anywhere in the term -/
def Bad : Term → Prop
  | .app u x => (x = I ∧ hasK u = true ∧ hdK u = false) ∨ Bad u ∨ Bad x
  | _ => False

inductive St | fail | dirty | free | stone
  deriving DecidableEq

def rk : St → Nat
  | .fail => 0
  | .dirty => 1
  | .free => 2
  | .stone => 3

/-- add an entry with K-head bit `hk` and K-content bit `hs` to the current segment status -/
def addB : St → Bool → Bool → St
  | .fail, _, _ => .fail
  | .stone, _, _ => .stone
  | .free, hk, hs => if hk then .stone else if hs then .dirty else .free
  | .dirty, hk, _ => if hk then .stone else .dirty

/-- a bare `I` closes the segment: fail if it was dirty -/
def stpI : St → St
  | .fail => .fail
  | .dirty => .fail
  | _ => .free

def stp (s : St) (e : Term) : St := if e = I then stpI s else addB s (hdK e) (hasK e)

def run (s : St) (l : List Term) : St := l.foldl stp s

def Xi (l : List Term) : Prop := run .free l ≠ .fail

def Inv (t : Term) : Prop :=
  (∀ x ∈ GrowthWall.args t, ¬ Bad x) ∧ (hdS t = true → Xi (GrowthWall.args t))

/-- an ARMED state: `S e₁ e₂ I R` with `e₁` `S`-headed and the segment status of `args e₁` dirty (a stone-free,
`K`-containing tail of `args e₁` would be put directly in front of the bare `I`) -/
def Armed (t : Term) : Prop :=
  ∃ e₁ e₂ R, t = on S (e₁ :: e₂ :: I :: R) ∧ hdS e₁ = true ∧ run .free (GrowthWall.args e₁) = .dirty

/-! ### The automaton -/

theorem addB_mono {s s' : St} (hk hs : Bool) (h : rk s ≤ rk s') : rk (addB s hk hs) ≤ rk (addB s' hk hs) := by
  cases s <;> cases s' <;> cases hk <;> cases hs <;> simp [rk, addB] at h ⊢

theorem stpI_mono {s s' : St} (h : rk s ≤ rk s') : rk (stpI s) ≤ rk (stpI s') := by
  cases s <;> cases s' <;> simp [rk, stpI] at h ⊢

theorem stp_mono {s s' : St} (e : Term) (h : rk s ≤ rk s') : rk (stp s e) ≤ rk (stp s' e) := by
  unfold stp
  split
  · exact stpI_mono h
  · exact addB_mono _ _ h

theorem run_mono : ∀ (l : List Term) {s s' : St}, rk s ≤ rk s' → rk (run s l) ≤ rk (run s' l)
  | [], _, _, h => h
  | e :: l, _, _, h => run_mono l (stp_mono e h)

theorem run_cons (s : St) (e : Term) (l : List Term) : run s (e :: l) = run (stp s e) l := rfl

theorem run_append (s : St) (l m : List Term) : run s (l ++ m) = run (run s l) m := by
  unfold run; rw [List.foldl_append]

theorem run_fail : ∀ l : List Term, run .fail l = .fail
  | [] => rfl
  | e :: l => by
    rw [run_cons]
    have : stp .fail e = .fail := by unfold stp; split <;> rfl
    rw [this]; exact run_fail l

theorem ne_fail_of_rk {s : St} (h : 1 ≤ rk s) : s ≠ .fail := by
  intro e; subst e; simp [rk] at h

theorem rk_of_ne_fail {s : St} (h : s ≠ .fail) : 1 ≤ rk s := by
  cases s <;> simp [rk] at h ⊢

theorem stp_I (s : St) : stp s I = stpI s := by unfold stp; simp

theorem stp_ne (s : St) {e : Term} (h : e ≠ I) : stp s e = addB s (hdK e) (hasK e) := by
  unfold stp; simp [h]

/-! ### Arguments of a term with no bad node -/

theorem hasK_app' (a b : Term) : hasK (a ⬝ b) = (hasK a || hasK b) := rfl
theorem hdK_app' (a b : Term) : hdK (a ⬝ b) = hdK a := rfl

/-- the segment status of `args x` is at least the status of `x` as one entry (`x` not K-headed, no bad node) -/
theorem args_run : ∀ x : Term, ¬ Bad x → hdK x = false →
    rk (if hasK x then St.dirty else St.free) ≤ rk (run .free (GrowthWall.args x))
  | .S, _, _ => by simp [rk, run, GrowthWall.args, hasK]
  | .K, _, h => by cases h
  | .I, _, _ => by simp [rk, run, GrowthWall.args, hasK]
  | .app f y, hb, hk => by
    have hb' : ¬ ((y = I ∧ hasK f = true ∧ hdK f = false) ∨ Bad f ∨ Bad y) := hb
    have ih := args_run f (fun c => hb' (.inr (.inl c))) hk
    rw [GrowthWall.args_app, run_append]
    show _ ≤ rk (stp (run .free (GrowthWall.args f)) y)
    rw [hasK_app']
    generalize run .free (GrowthWall.args f) = r at ih
    by_cases hy : y = I
    · subst hy
      rw [stp_I]
      have hf : hasK f = false := by
        cases e : hasK f with
        | false => rfl
        | true => exact absurd (.inl ⟨rfl, e, hk⟩) hb'
      rw [hf] at ih ⊢
      cases r <;> simp [rk, stpI, hasK] at ih ⊢
    · rw [stp_ne _ hy]
      cases e : hasK f <;> rw [e] at ih <;> cases r <;> cases hdK y <;> cases hasK y <;> simp [rk, addB] at ih ⊢

theorem bad_args : ∀ {x : Term}, ¬ Bad x → ∀ y ∈ GrowthWall.args x, ¬ Bad y
  | .S, _, _, h => by simp [GrowthWall.args] at h
  | .K, _, _, h => by simp [GrowthWall.args] at h
  | .I, _, _, h => by simp [GrowthWall.args] at h
  | .app f z, hb, y, hy => by
    have hb' : ¬ ((z = I ∧ hasK f = true ∧ hdK f = false) ∨ Bad f ∨ Bad z) := hb
    rw [GrowthWall.args_app] at hy
    rcases List.mem_append.1 hy with h | h
    · exact bad_args (fun c => hb' (.inr (.inl c))) y h
    · simp at h; subst h; exact fun c => hb' (.inr (.inr c))

/-! ### The abstract step inequality -/

/-- one step on segment statuses.  `s1`: status of `e₁` as an entry (dirty or free); `f`: status after `args e₁`;
bits of `e₂`, `e₃`.  Old: `s1, e₂, e₃`; new: `f, e₃, e₂ e₃`. -/
theorem abs_step : ∀ (s1 f : St) (bI cI hkb hsb hkc hsc : Bool),
    (s1 = .dirty ∨ s1 = .free) → rk s1 ≤ rk f → (cI = true → f ≠ .dirty) →
    (bI = true → hkb = false ∧ hsb = false) → (cI = true → hkc = false ∧ hsc = false) →
    (hkb = true → hsb = true) → (hkc = true → hsc = true) →
    rk (let s2 := if bI then stpI s1 else addB s1 hkb hsb
        if cI then stpI s2 else addB s2 hkc hsc) ≤
    rk (addB (if cI then stpI f else addB f hkc hsc) hkb (hsb || hsc)) := by
  intro s1 f bI cI hkb hsb hkc hsc
  cases s1 <;> cases f <;> cases bI <;> cases cI <;> cases hkb <;> cases hsb <;> cases hkc <;> cases hsc <;>
    decide

theorem stp_gen (s : St) (e : Term) :
    stp s e = if decide (e = I) then stpI s else addB s (hdK e) (hasK e) := by
  by_cases h : e = I
  · subst h; simp [stp_I]
  · simp [stp_ne s h, h]

theorem bits_I {e : Term} (h : decide (e = I) = true) : hdK e = false ∧ hasK e = false := by
  have : e = I := of_decide_eq_true h
  subst this; exact ⟨rfl, rfl⟩

theorem hk_hs : ∀ {e : Term}, hdK e = true → hasK e = true := fun h => SealClosed.hasK_of_hdK h

/-! ### Preservation -/

/-- **ONE STEP.**  From an `Inv` state that is not armed, a head step gives an `Inv` state or a `K`-headed term. -/
theorem inv_step {t u : Term} (hs : hdS t = true) (h : step? t = some u) (g : Inv t) (na : ¬ Armed t) :
    Inv u ∨ hdK u = true := by
  obtain ⟨a, b, c, r, ht, hu, -, hargs⟩ := Adjacency.step_entries hs h
  have gt := g
  rw [ht] at gt
  obtain ⟨gP, gX⟩ := gt
  rw [Adjacency.args_onS] at gP gX
  have gX := gX (by rw [SealClosed.hdS_on]; rfl)
  cases hka : hdK a with
  | true => exact .inr (by rw [hu, ForLoop.hdK_on]; exact hka)
  | false =>
  have hbA : ¬ Bad a := gP a (by simp)
  have hbB : ¬ Bad b := gP b (by simp)
  have hbC : ¬ Bad c := gP c (by simp)
  -- the status of `a` as an entry
  have s1e : stp .free a = if hasK a then St.dirty else St.free := by
    by_cases haI : a = I
    · subst haI; rfl
    · rw [stp_ne _ haI, hka]; cases hasK a <;> rfl
  have gX' : run (stp (stp (stp .free a) b) c) r ≠ .fail := gX
  refine .inl ⟨?_, ?_⟩
  · -- Ψ
    rw [hargs]
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact bad_args hbA x hx
    · simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | hx
      · exact hbC
      · intro hb
        rcases hb with ⟨hcI, hkB, hdB⟩ | hb | hb
        · subst hcI
          apply gX'
          have hbI : b ≠ I := by intro e; subst e; cases hkB
          rw [stp_ne _ hbI, hkB, hdB, s1e, stp_I]
          cases hasK a <;> simp [addB, stpI, run_fail]
        · exact hbB hb
        · exact hbC hb
      · exact gP x (by simp [hx])
  · -- Ξs
    intro hsu
    have hsa : hdS a = true := by rw [hu, SealClosed.hdS_on] at hsu; exact hsu
    have haI : a ≠ I := by intro e; subst e; cases hsa
    rw [hargs]
    show run .free (GrowthWall.args a ++ c :: b ⬝ c :: r) ≠ .fail
    rw [run_append, run_cons, run_cons]
    have hP1 := args_run a hbA hka
    have hna : c = I → run .free (GrowthWall.args a) ≠ .dirty := by
      intro hc e; subst hc; exact na ⟨a, b, r, ht, hsa, e⟩
    apply ne_fail_of_rk
    refine Nat.le_trans (rk_of_ne_fail gX') (run_mono r ?_)
    rw [s1e] at gX' ⊢
    rw [stp_gen (stp _ b) c, stp_gen _ b, stp_gen (stp _ c) (b ⬝ c), stp_gen _ c]
    have hbc : decide (b ⬝ c = I) = false := by simp
    rw [hbc, hdK_app', hasK_app']
    simp only [Bool.false_eq_true, if_false]
    have key := abs_step (if hasK a then St.dirty else St.free) (run .free (GrowthWall.args a))
      (decide (b = I)) (decide (c = I)) (hdK b) (hasK b) (hdK c) (hasK c)
      (by cases hasK a <;> simp) hP1
      (fun h => hna (of_decide_eq_true h))
      (fun h => ⟨(bits_I h).1, (bits_I h).2⟩) (fun h => ⟨(bits_I h).1, (bits_I h).2⟩) hk_hs hk_hs
    simpa using key

/-- **ALONG A RUN.**  If no term of the run strictly before its end is armed, `Inv` holds at the end or the end is
`K`-headed. -/
theorem inv_hd {n : Nat} {t v : Term} (h : Hd n t v) :
    Inv t → (∀ j w, j < n → Hd j t w → ¬ Armed w) → Inv v ∨ hdK v = true := by
  induction h with
  | refl _ => exact fun g _ => .inl g
  | @step n t t₁ t' h1 h2 hr ih =>
    intro g na
    rcases inv_step h2 h1 g (na 0 t (by omega) (.refl _)) with g1 | k1
    · exact ih g1 (fun j w hj hw => na (j + 1) w (by omega) (.step h1 h2 hw))
    · -- a K-headed term does not step
      cases hr with
      | refl _ => exact .inr k1
      | step _ h3 _ => exact absurd h3 (by rw [SealClosed.hdS_false_of_hdK k1]; decide)

/-! ### Start and end -/

theorem not_bad_of_noK : ∀ {x : Term}, hasK x = false → ¬ Bad x
  | .S, _ => fun c => c
  | .K, h => by cases h
  | .I, _ => fun c => c
  | .app u y, h => by
    rw [hasK_app', Bool.or_eq_false_iff] at h
    rintro (⟨-, hk, -⟩ | c | c)
    · rw [h.1] at hk; cases hk
    · exact not_bad_of_noK h.1 c
    · exact not_bad_of_noK h.2 c

theorem run_clean : ∀ (l : List Term), (∀ x ∈ l, hasK x = false ∧ x ≠ I) → run .free l = .free
  | [], _ => rfl
  | e :: l, h => by
    rw [run_cons, stp_ne _ (h e (by simp)).2, (h e (by simp)).1, SealClosed.hdK_false_of_noK (h e (by simp)).1]
    exact run_clean l (fun x hx => h x (by simp [hx]))

/-- **START.**  `L K I` with `L` pure satisfies `Inv`. -/
theorem inv_start {L : Term} (hL : HnfS.PureS L) : Inv (L ⬝ K ⬝ I) := by
  have hp := (SealClosed.pure_iff L).2 hL
  have ea : GrowthWall.args (L ⬝ K ⬝ I) = GrowthWall.args L ++ [K, I] := by simp [GrowthWall.args]
  have cl : ∀ x ∈ GrowthWall.args L, hasK x = false ∧ x ≠ I := by
    intro x hx
    refine ⟨SealClosed.args_noK hp.1 x hx, ?_⟩
    rintro rfl
    have hI : Routes.hasI L = false := by
      cases e : Routes.hasI L with
      | false => rfl
      | true => exact absurd e hp.2
    have := TwoStones.args_noI hI I hx
    cases this
  unfold Inv
  rw [ea]
  refine ⟨?_, fun _ => ?_⟩
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact not_bad_of_noK (cl x hx).1
    · simp at hx; rcases hx with rfl | rfl <;> exact fun c => c
  · show run .free (GrowthWall.args L ++ [K, I]) ≠ .fail
    rw [run_append, run_clean _ cl]
    decide

theorem bad_SKI : Bad (S ⬝ K ⬝ I) := .inl ⟨rfl, rfl, rfl⟩

/-- **END.**  An `Inv` term is never `I` at the head on a first argument containing a bad node. -/
theorem not_inv_bad {o : Term} (ho : Bad o) (lm : List Term) : ¬ Inv (on I (o :: lm)) := by
  intro g
  have e : GrowthWall.args (on I (o :: lm)) = o :: lm := by rw [GrowthWall.args_on]; rfl
  unfold Inv at g
  rw [e] at g
  exact g.1 o (by simp) ho

/-- **THE CONDITIONAL LAW.**  For a pure `L`: if no term of the run from `L K I` strictly before step `n` is armed,
then the run does not end at `I` on a first argument that contains a bad node; in particular not at
`I (S K I) …`. -/
theorem no_bad_handover_of_unarmed {L : Term} (hL : HnfS.PureS L) {n : Nat} {o : Term} {lm : List Term}
    (ho : Bad o) (hA : ∀ j w, j < n → Hd j (L ⬝ K ⬝ I) w → ¬ Armed w) :
    ¬ Hd n (L ⬝ K ⬝ I) (on I (o :: lm)) := by
  intro h
  rcases inv_hd h (inv_start hL) hA with g | g
  · exact not_inv_bad ho lm g
  · rw [ForLoop.hdK_on] at g; cases g

theorem no_wrap_handover_of_unarmed {L : Term} (hL : HnfS.PureS L) {n : Nat} {lm : List Term}
    (hA : ∀ j w, j < n → Hd j (L ⬝ K ⬝ I) w → ¬ Armed w) :
    ¬ Hd n (L ⬝ K ⬝ I) (on I (S ⬝ K ⬝ I :: lm)) :=
  no_bad_handover_of_unarmed hL bad_SKI hA


/-- the same in the notation of part 2: no `Fires L n (S K I) lm` unless an armed state occurs before time `n` -/
theorem not_fires_SKI_of_unarmed {L : Term} (hL : HnfS.PureS L) {n : Nat} {lm : List Term}
    (hA : ∀ j w, j < n → Hd j (L ⬝ K ⬝ I) w → ¬ Armed w) :
    ¬ Fires L n (S ⬝ K ⬝ I) lm := no_wrap_handover_of_unarmed hL hA

/-! ### Birth of the node `(S K) ⬝ I` -/

/-- **Birth, one step.**  If `(S K) ⬝ I` occurs after a head step, it occurred before, or the step was
`S a (S K) I r → a I (S K I) r` (the wrap second entry, the bare `I` third), or `S (S K) b I r → S K I (b I) r`
(the wrap first entry: `K` is at the head after the next step). -/
theorem sk_born_step {t u : Term} (hs : hdS t = true) (h : step? t = some u) (ho : Occ (S ⬝ K ⬝ I) u) :
    Occ (S ⬝ K ⬝ I) t ∨ (∃ a r, t = on S (a :: S ⬝ K :: I :: r)) ∨ (∃ b r, t = on S (S ⬝ K :: b :: I :: r)) := by
  obtain ⟨a, b, c, r, ht, hu, -, -⟩ := Adjacency.step_entries hs h
  have hu2 : u = on (a ⬝ c ⬝ (b ⬝ c)) r := hu
  have ia : Occ a t := by rw [ht]; exact Adjacency.occ_mem S (List.mem_cons_self ..)
  have ib : Occ b t := by
    rw [ht]; exact Adjacency.occ_mem S (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have ic : Occ c t := by
    rw [ht]; exact Adjacency.occ_mem S (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  rw [hu2] at ho
  rcases Routes.occ_on r _ ho with h1 | ⟨z, hz, h2⟩ | ⟨pre, y, e⟩
  · rcases Routes.occ_inv h1 with e | h3 | h3
    · injection e with _ e2; cases e2
    · rcases Routes.occ_inv h3 with e | h4 | h4
      · injection e with e1 e2
        subst e1 e2
        exact .inr (.inr ⟨b, r, ht⟩)
      · exact .inl (h4.trans ia)
      · exact .inl (h4.trans ic)
    · rcases Routes.occ_inv h3 with e | h4 | h4
      · injection e with e1 e2
        subst e1 e2
        exact .inr (.inl ⟨a, r, ht⟩)
      · exact .inl (h4.trans ib)
      · exact .inl (h4.trans ic)
  · refine .inl (h2.trans ?_)
    rw [ht]
    exact Adjacency.occ_mem S
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)))
  · injection e with e1 _
    have h0 := congrArg (fun t => (GrowthWall.args t).length) e1
    have h1 : (GrowthWall.args (S ⬝ K)).length = 1 := rfl
    have h2 : (GrowthWall.args (on (a ⬝ c ⬝ (b ⬝ c)) pre)).length = (GrowthWall.args a).length + 2 + pre.length := by
      rw [GrowthWall.args_on, List.length_append, GrowthWall.args_app, GrowthWall.args_app, List.length_append,
        List.length_append]; rfl
    have h3 : 1 = (GrowthWall.args a).length + 2 + pre.length := h1.symm.trans (h0.trans h2)
    exact absurd h3 (by omega)

/-- **Birth along a run.**  A node `(S K) ⬝ I` present at the end and absent at the start: the run passes, strictly
before the end, `S a (S K) I r` or `S (S K) b I r`. -/
theorem sk_born {n : Nat} {t v : Term} (h : Hd n t v) (hv : Occ (S ⬝ K ⬝ I) v) (ht : ¬ Occ (S ⬝ K ⬝ I) t) :
    ∃ j w, j < n ∧ Hd j t w ∧
      ((∃ a r, w = on S (a :: S ⬝ K :: I :: r)) ∨ (∃ b r, w = on S (S ⬝ K :: b :: I :: r))) := by
  rcases Adjacency.back (P := fun t => Occ (S ⬝ K ⬝ I) t)
      (R := fun w => (∃ a r, w = on S (a :: S ⬝ K :: I :: r)) ∨ (∃ b r, w = on S (S ⬝ K :: b :: I :: r)))
      (fun t u hs h1 hu => sk_born_step hs h1 hu) h hv with h0 | h1
  · exact absurd h0 ht
  · exact h1

/-- the birth state `[a, S K, I]` is excluded by `Inv` (the segment `[a, S K]` ends at the bare `I`) -/
theorem birth_not_inv (a : Term) (r : List Term) (ha : hdK a = false) : ¬ Inv (on S (a :: S ⬝ K :: I :: r)) := by
  intro g
  unfold Inv at g
  rw [Adjacency.args_onS] at g
  apply g.2 (by rw [SealClosed.hdS_on]; rfl)
  show run (stp (stp (stp .free a) (S ⬝ K)) I) r = .fail
  have s1 : rk (stp .free a) ≤ 2 := by
    unfold stp; split
    · simp [stpI, rk]
    · rw [ha]; cases hasK a <;> simp [addB, rk]
  have : stp (stp .free a) (S ⬝ K) = .dirty ∨ stp (stp .free a) (S ⬝ K) = .fail := by
    rw [stp_ne _ (by intro e; cases e)]
    revert s1; cases stp .free a <;> simp [addB, rk, hdK, hasK]
  rcases this with e | e <;> rw [e, stp_I] <;> exact run_fail r


/-! ### Pins: the exception is real; the narrowing; the first proposal; the order invariant `Z` -/

/-- the productive armed state of `LastMile.armed_gives` is `Armed` -/
theorem armed_example : Armed (S ⬝ (S ⬝ (S ⬝ I) ⬝ (S ⬝ K)) ⬝ K ⬝ I) :=
  ⟨S ⬝ (S ⬝ I) ⬝ (S ⬝ K), K, [], rfl, rfl, by decide⟩

/-- and satisfies `Inv`: the hypothesis of the law is not idle (this state produces `I (S K I) …`) -/
theorem armed_example_inv : Inv (S ⬝ (S ⬝ (S ⬝ I) ⬝ (S ⬝ K)) ⬝ K ⬝ I) := by
  refine ⟨?_, fun _ => ?_⟩
  · intro x hx
    simp [GrowthWall.args] at hx
    rcases hx with rfl | rfl | rfl <;> simp [Bad, hasK, hdK]
  · show run .free [S ⬝ (S ⬝ I) ⬝ (S ⬝ K), K, I] ≠ .fail
    decide

/-- the narrowing (`hdS e₁`) excludes an `I`-headed first entry -/
theorem not_armed_Ihead : ¬ Armed (S ⬝ (I ⬝ (S ⬝ K)) ⬝ K ⬝ I) := by
  rintro ⟨e₁, e₂, R, h, hs, -⟩
  have h' := congrArg GrowthWall.args h
  rw [Adjacency.args_onS] at h'
  have e : e₁ = I ⬝ (S ⬝ K) := by injection h' with h1; exact h1.symm
  subst e; cases hs

/-- and a `K`-headed first entry -/
theorem not_armed_Khead : ¬ Armed (S ⬝ (K ⬝ (S ⬝ K)) ⬝ K ⬝ I) := by
  rintro ⟨e₁, e₂, R, h, hs, -⟩
  have h' := congrArg GrowthWall.args h
  rw [Adjacency.args_onS] at h'
  have e : e₁ = K ⬝ (S ⬝ K) := by injection h' with h1; exact h1.symm
  subst e; cases hs

/-- the first proposal: the entries in front of the first bare `I` have a `K`-headed entry or are `K`-free -/
def xiFront (l : List Term) : Bool :=
  let f := l.takeWhile (fun e => !(decide (e = I)))
  f.any hdK || !(f.any hasK)

/-- β: a non-armed step breaks the first proposal (a first entry releases a bare `I` behind `K`-containing
arguments) -/
theorem beta_step : Hd 1 (on S [S ⬝ (S ⬝ K) ⬝ I, S, S, K, I]) (on S [S ⬝ K, I, S, S ⬝ S, K, I]) := .of_runH rfl
theorem beta_front_before : xiFront [S ⬝ (S ⬝ K) ⬝ I, S, S, K, I] = true := by decide
theorem beta_front_after : xiFront [S ⬝ K, I, S, S ⬝ S, K, I] = false := by decide
/-- β's first entry is a bad node -/
theorem beta_bad : Bad (S ⬝ (S ⬝ K) ⬝ I) := .inl ⟨rfl, rfl, rfl⟩
/-- β's start violates `Inv` (its first entry is a bad node), so `inv_step` has no obligation there -/
theorem beta_not_inv : ¬ Inv (on S [S ⬝ (S ⬝ K) ⬝ I, S, S, K, I]) :=
  fun g => g.1 _ (by simp [GrowthWall.args]) beta_bad

/-- γ: absorption of the only bare `I` breaks the first proposal, not `Xi` -/
theorem gamma_step : Hd 1 (on S [S, I, S, S ⬝ K]) (on S [S, I ⬝ S, S ⬝ K]) := .of_runH rfl
theorem gamma_front_before : xiFront [S, I, S, S ⬝ K] = true := by decide
theorem gamma_front_after : xiFront [S, I ⬝ S, S ⬝ K] = false := by decide
theorem gamma_xi_before : run .free [S, I, S, S ⬝ K] ≠ .fail := by decide
theorem gamma_xi_after : run .free [S, I ⬝ S, S ⬝ K] ≠ .fail := by decide
theorem gamma_not_armed : ¬ Armed (on S [S, I, S, S ⬝ K]) := by
  rintro ⟨e₁, e₂, R, h, -, -⟩
  have h' := congrArg GrowthWall.args h
  rw [Adjacency.args_onS, Adjacency.args_onS] at h'
  injection h' with _ h2; injection h2 with _ h3; injection h3 with h4; cases h4

/-- the order condition on an entry list: no entry with `K` and without `I` behind an entry containing `I` -/
def okL : Bool → List Term → Bool
  | _, [] => true
  | s, e :: l => !(s && hasK e && !hasI e) && okL (s || hasI e) l
def spineOK (t : Term) : Bool := !hdS t || okL false (GrowthWall.args t)
/-- the order invariant `Z`: every `S`-headed spine satisfies the order condition (its invariance is NOT proved) -/
def Z : Term → Bool
  | .app f x => spineOK (f ⬝ x) && Z f && Z x
  | _ => true

/-- `Z` excludes the productive armed state -/
theorem z_armed_example : Z (S ⬝ (S ⬝ (S ⬝ I) ⬝ (S ⬝ K)) ⬝ K ⬝ I) = false := rfl
/-- but not every armed state: `[zE, K I, I]` is `Armed`, `Inv` and `Z`, and its opened entry contains `I` -/
def zE : Term := S ⬝ (S ⬝ K ⬝ (S ⬝ I))
theorem zE_Z : Z (S ⬝ zE ⬝ (K ⬝ I) ⬝ I) = true := rfl
theorem zE_armed : Armed (S ⬝ zE ⬝ (K ⬝ I) ⬝ I) := ⟨zE, K ⬝ I, [], rfl, rfl, by decide⟩
theorem zE_inv : Inv (S ⬝ zE ⬝ (K ⬝ I) ⬝ I) := by
  refine ⟨?_, fun _ => ?_⟩
  · intro x hx
    simp [GrowthWall.args] at hx
    rcases hx with rfl | rfl | rfl <;> simp [zE, Bad, hasK, hdK]
  · show run .free [zE, K ⬝ I, I] ≠ .fail
    decide
/-- this one calls `K` at step 3 -/
theorem zE_run : Hd 3 (S ⬝ zE ⬝ (K ⬝ I) ⬝ I) (K ⬝ (K ⬝ I ⬝ I) ⬝ (S ⬝ I ⬝ (K ⬝ I ⬝ I)) ⬝ (I ⬝ (K ⬝ I ⬝ I))) :=
  .of_runH rfl
/-- an armed step that keeps `Z` -/
theorem z_step_before : Z (S ⬝ (S ⬝ S ⬝ (S ⬝ K)) ⬝ K ⬝ I) = true := rfl
theorem z_step : Hd 1 (S ⬝ (S ⬝ S ⬝ (S ⬝ K)) ⬝ K ⬝ I) (S ⬝ S ⬝ (S ⬝ K) ⬝ I ⬝ (K ⬝ I)) := .of_runH rfl
theorem z_step_after : Z (S ⬝ S ⬝ (S ⬝ K) ⬝ I ⬝ (K ⬝ I)) = true := rfl

end HandOver
end OneStone
