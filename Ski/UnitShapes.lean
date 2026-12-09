import Ski.GrowthWall
open Term HnfS

/-!
# Unit shapes: which units that carry the way back the run of `X K I` can hold (UNIV-P4-FEEDBACK §212, §215)

Notes: `notes/UNIV-P4-FEEDBACK.md` §212; review §215.  From the probe `notes/checks/univ/probes/wzadd_WzAdd.lean`.

SCOPE OF THE EXCLUSIONS (Part 1 and Part 3): the head run of the start that is EXACTLY `X K I`, `X` over `S`, with NO further arguments, up to and including the first term headed by a mark.  What is excluded is a unit `S (T3 Y) (S Q)` with the way back IN `Y` and `Q` FREE of it; a unit that holds the way back nowhere, or in `Q` as well, is not excluded.  "Occurs" means `MonoRank.Occ`: as a subterm of a term of that run.  Both orders of the two marks are treated: (A, H) = (K, I), the way back first and the counter second; and (H, A) = (K, I).

PART 1, unit shapes.  A unit of the countdown's kind is `S (T3 Y) (S Q)` (`PausedCounter.uz` with `Y = S Z`).
* `holder_arg`, order (A, H) = (K, I): in every subterm `f e` in which `f` holds `K` and `e` does not, `e` ends in `I` and holds no closed prefix on an `I`-ending term.  `no_unit`: so no subterm `S (T3 Y) (S Q)` has `K` in `Y` and `Q` free of `K`; `no_naive_unit`: never `S (T3 (S K)) (S I)`.
* `holder_arg_rev`, `no_unit_rev`, `no_naive_unit_rev`: the order (H, A) = (K, I): no subterm `S (T3 Y) (S Q)` has `I` in `Y` and `Q` free of `I`.
* `mixed_arrival`: a first argument that holds both marks is not excluded.  `sss_hands`: `S S S A H` is `A H (S A H)` in 2 steps.

PART 2, the candidate `N* = ns A H = uz (S A H) (S S A H)`, for ALL terms: `x1_rule`, `w1_rule`, `ns_rule`; `ns_calls`: with `A = S Z V0` literally, `N*` fired by any `S S w` brings `Z` to the head on the handle `S W1 (S S w)` in 10 steps; `w1_handle`: that handle, fired by any `v`, brings `H` to the head with `v` first, in 3 steps.

PART 3, `N*` in the inert phase.  `N*` is NOT excluded by `no_unit` (its rest `W1` holds the way back).  But:
* order (A, H) = (K, I): `ns K I` is never FIRED (`ns_never_head`: no term of the run is `ns K I` on arguments) and is never an ENTRY of a term with head `S` (`ns_never_entry`);
* order (H, A) = (K, I): `ns I K` never occurs at all (`ns_rev_never`: it holds `S I K`, which is not `Mono`).
NO THEOREM SAYS THAT ANY RUN MAKES `N*`.  What is open is after a call of a mark; nothing here speaks of that.

PART 4, the class `Cnt`, WITH A WARNING.  `Cnt Z M c T` is EXISTENTIAL AND BEHAVIOURAL: it says what `T` does when fired by a visitor of the form `S S w`, and by no other visitor; it is not a form of terms.
* IT GIVES NO UNIQUE COUNT when `Z` or `M` has head `S`: the term `S` has counts 0 and 1 for `Z = M = S` (`cnt_not_unique`).
* `cnt_ns` is ONE direction (if `H` has count `c` then `N*` has count `c + 1`), and it needs `A` to be LITERALLY `S Z V0`.  That is not the inert `A = K` of Part 3: the counter facts (Part 4) and the exclusion facts (Parts 1, 3) are about DIFFERENT instances of `N*`.  "`N*` is exactly one unit on top of `H`" is not what is proved.
* `cnt_tz`, `cnt_w1`, `cnt_nsT`: handles on the towers of the countdown, handles on `W1`, and towers of `N*` units are in the class.
-/

namespace UnitShapes
open MonoRank GrowthWall PausedCounter
open ParityStack (Hd)
open SteeredLoop (on)
open Launch (T3)
open SameCopy (over)

/-! ## Part 1: unit shapes in the run of `X K I` -/

/-- Under Mono the rightmost leaf has the highest rank of all leaves. -/
theorem rk_le_rl {t x : Term} (hm : Mono t) (h : Occ x t) (hx : x = S ∨ x = K ∨ x = I) : rk x ≤ rk (rl t) := by
  induction h with
  | refl => rcases hx with e | e | e <;> subst e <;> exact Nat.le_refl _
  | left _ ih => exact Nat.le_trans (ih hm.2.1) hm.1
  | right _ ih => exact ih hm.2.2

theorem rl_occ : ∀ t : Term, Occ (rl t) t
  | S => .refl
  | K => .refl
  | I => .refl
  | app _ g => .right (rl_occ g)

theorem rl_K_occ {t : Term} (h : rl t = K) : Occ K t := h ▸ rl_occ t
theorem rl_I_occ {t : Term} (h : rl t = I) : Occ I t := h ▸ rl_occ t

/-- **Order (A, H) = (K, I).**  In the run of `X K I` (up to the first arrival of a mark), in every
subterm `f e` in which `f` holds the way back `K` and `e` does not: `e` ends in `I` and holds no closed
prefix on an `I`-ending term.  (So anything holding `K` is applied only to terms that hold `K`, or to
`K`-free terms that end in `I` and hold no closed prefix on an `I`-ending term, such as `I` itself.) -/
theorem holder_arg {X : Term} (hX : PureS X) {n : Nat} {v : Term} (h : Hd n (X ⬝ K ⬝ I) v)
    {f e : Term} (hw : Occ (f ⬝ e) v) (hf : Occ K f) (hk : KF e) : rl e = I ∧ ¬ Gr e := by
  have hm : Mono (f ⬝ e) := mono_occ hw (mono_of_run hX h)
  have h1 : 1 ≤ rk (rl f) := rk_le_rl hm.2.1 hf (.inr (.inl rfl))
  have h2 := Nat.le_trans h1 hm.1
  have he : rl e = I := by
    rcases rl_leaf e with e' | e' | e'
    · rw [e'] at h2; simp [rk] at h2
    · exact absurd (rl_K_occ e') hk
    · exact e'
  refine ⟨he, fun hg => ?_⟩
  have hl : args (f ⬝ e) = args f ++ e :: [] := rfl
  have := left_of_growth hX h hw hl hk hg
  have hkf : KF f := by
    rw [← on_hd_args f, kf_on]; exact ⟨this.1, this.2⟩
  exact hkf hf

/-- **No unit over a `K`-free counter carries the way back** (order (A, H) = (K, I)): no subterm
`S (T3 Y) (S Q)` of the run of `X K I` has `K` in `Y` and `Q` free of `K`.  In particular the naive
new unit `S (T3 (S K)) (S I)` never occurs. -/
theorem no_unit {X : Term} (hX : PureS X) {n : Nat} {v : Term} (h : Hd n (X ⬝ K ⬝ I) v)
    {Y Q : Term} (hw : Occ (S ⬝ (T3 ⬝ Y) ⬝ (S ⬝ Q)) v) (hY : Occ K Y) (hQ : KF Q) : False := by
  have hk : KF (S ⬝ Q) := fun h1 => by
    cases h1 with
    | left h1 => cases h1
    | right h1 => exact hQ h1
  obtain ⟨h2, h3⟩ := holder_arg hX h hw (.right (.right hY)) hk
  exact h3 ⟨S ⬝ Q, .refl, S, Q, rfl, .S, h2⟩

theorem no_naive_unit {X : Term} (hX : PureS X) {n : Nat} {v : Term} (h : Hd n (X ⬝ K ⬝ I) v) :
    ¬ Occ (S ⬝ (T3 ⬝ (S ⬝ K)) ⬝ (S ⬝ I)) v :=
  fun hw => no_unit hX h hw (.right .refl) (fun h' => by cases h')

/-- **Order (H, A) = (K, I)**: `I` is the way back, `K` the counter.  In every subterm `f e` of the
run of `X K I` in which `f` holds `I`, `e` ends in `I`. -/
theorem holder_arg_rev {X : Term} (hX : PureS X) {n : Nat} {v : Term} (h : Hd n (X ⬝ K ⬝ I) v)
    {f e : Term} (hw : Occ (f ⬝ e) v) (hf : Occ I f) : rl e = I := by
  have hm : Mono (f ⬝ e) := mono_occ hw (mono_of_run hX h)
  have h1 : 2 ≤ rk (rl f) := rk_le_rl hm.2.1 hf (.inr (.inr rfl))
  exact rank2 (Nat.le_trans h1 hm.1)

/-- **No unit over an `I`-free counter carries the way back** (order (H, A) = (K, I)): no subterm
`S (T3 Y) (S Q)` has `I` in `Y` and `Q` free of `I`; in particular never `S (T3 (S I)) (S K)`. -/
theorem no_unit_rev {X : Term} (hX : PureS X) {n : Nat} {v : Term} (h : Hd n (X ⬝ K ⬝ I) v)
    {Y Q : Term} (hw : Occ (S ⬝ (T3 ⬝ Y) ⬝ (S ⬝ Q)) v) (hY : Occ I Y) (hQ : ¬ Occ I Q) : False := by
  have := holder_arg_rev hX h hw (.right (.right hY))
  exact hQ (rl_I_occ (by simpa [rl] using this))

theorem no_naive_unit_rev {X : Term} (hX : PureS X) {n : Nat} {v : Term} (h : Hd n (X ⬝ K ⬝ I) v) :
    ¬ Occ (S ⬝ (T3 ⬝ (S ⬝ I)) ⬝ (S ⬝ K)) v :=
  fun hw => no_unit_rev hX h hw (.right .refl) (fun h' => by cases h')

/-- The wall does not exclude a mixed first argument: from `S (S S) S K I` the mark `K` arrives at
step 4 with first argument `K (S K) I`, which holds both marks. -/
theorem mixed_arrival : Hd 4 (S ⬝ (S ⬝ S) ⬝ S ⬝ K ⬝ I)
    (K ⬝ (K ⬝ (S ⬝ K) ⬝ I) ⬝ (I ⬝ (K ⬝ (S ⬝ K) ⬝ I))) := .of_runH rfl

/-- `S S S` hands the bottom the counter and, as second argument, `S A H`: for all `A`, `H`. -/
theorem sss_hands (A H : Term) (r : List Term) : Hd 2 (on (S ⬝ S ⬝ S ⬝ A ⬝ H) r) (on (A ⬝ H ⬝ (S ⬝ A ⬝ H)) r) :=
  (Hd.of_runH rfl : Hd 2 (S ⬝ S ⬝ S ⬝ A ⬝ H) _).apps r

/-! ## Part 2: the candidate unit `N*` of §212, for all terms -/

/-- The way back that ends in the counter. -/
def x1 (A H : Term) : Term := S ⬝ A ⬝ H
/-- The counter in a wrapper that holds the way back. -/
def w1 (A H : Term) : Term := S ⬝ S ⬝ A ⬝ H
/-- The candidate new unit `N* = S (T3 (S X1)) (S W1)`, that is `uz X1 W1`. -/
def ns (A H : Term) : Term := uz (x1 A H) (w1 A H)

theorem x1_rule (A H h : Term) (r : List Term) : Hd 1 (on (x1 A H ⬝ h) r) (on (A ⬝ h ⬝ (H ⬝ h)) r) :=
  (Hd.of_runH rfl : Hd 1 (x1 A H ⬝ h) _).apps r
theorem w1_rule (A H v : Term) (r : List Term) : Hd 2 (on (w1 A H ⬝ v) r) (on (H ⬝ v ⬝ (A ⬝ H ⬝ v)) r) :=
  (Hd.of_runH rfl : Hd 2 (w1 A H ⬝ v) _).apps r
/-- **What `N* V` reaches**, for all `A`, `H`, `V`: the visitor gets the way back `S X1 V` and then the handle `S W1 V`. -/
theorem ns_rule (A H V : Term) (r : List Term) : Hd 5 (on (ns A H ⬝ V) r)
    (on (V ⬝ (S ⬝ x1 A H ⬝ V) ⬝ (S ⬝ w1 A H ⬝ V) ⬝ (S ⬝ x1 A H ⬝ V ⬝ (V ⬝ (S ⬝ x1 A H ⬝ V)) ⬝ (S ⬝ w1 A H ⬝ V))) r) :=
  uz_rule _ _ V r
/-- **`N*` calls the text on its handle**: with `A = S Z V0` (a way back to `Z` that holds the text), fired by any
`S S w`, `N*` brings `Z` to the head on the handle `S W1 (S S w)`, in exactly 10 steps, for all `Z`, `V0`, `H`, `w`. -/
theorem ns_calls (Z V0 H w : Term) : ∃ l, ∀ r, Hd 10 (on (ns (S ⬝ Z ⬝ V0) H ⬝ (S ⬝ S ⬝ w)) r)
    (on (Z ⬝ (S ⬝ w1 (S ⬝ Z ⬝ V0) H ⬝ (S ⬝ S ⬝ w))) (l ++ r)) := by
  have h : ∃ l, Hd 10 (ns (S ⬝ Z ⬝ V0) H ⬝ (S ⬝ S ⬝ w)) (on (Z ⬝ (S ⬝ w1 (S ⬝ Z ⬝ V0) H ⬝ (S ⬝ S ⬝ w))) l) :=
    ⟨[_, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun l h => ⟨l, fun r => over h r⟩
/-- **The handle on `W1` behaves as `H`**: fired by any `v` it brings `H` to the head with `v` as first argument, in 3 steps. -/
theorem w1_handle (A H V v : Term) (r : List Term) :
    Hd 3 (on (S ⬝ w1 A H ⬝ V ⬝ v) r) (on (H ⬝ v ⬝ (A ⬝ H ⬝ v) ⬝ (V ⬝ v)) r) :=
  (Hd.of_runH rfl : Hd 3 (S ⬝ w1 A H ⬝ V ⬝ v) _).apps r

/-! ## Part 4: counters by what they do (see the warning in the header) -/

/-- `Cnt Z M c T`: fired by any first-picker `S S w`, under any further arguments, `T` brings `Z` to the head on a
counter of count `c - 1` (for `c ≥ 1`), or `M` to the head (for `c = 0`).  A class by behaviour, not by form. -/
def Cnt (Z M : Term) : Nat → Term → Prop
  | 0, T => ∀ w r, ∃ n l, Hd n (on (T ⬝ (S ⬝ S ⬝ w)) r) (on M l)
  | c + 1, T => ∀ w r, ∃ n T' l, Cnt Z M c T' ∧ Hd n (on (T ⬝ (S ⬝ S ⬝ w)) r) (on Z (T' :: l))

theorem on_cons (t a : Term) (l : List Term) : on t (a :: l) = on (t ⬝ a) l := rfl

/-- Handles on the towers of the countdown are counters: `S (tz Z M c) a` has count `c`, for every `a`. -/
theorem cnt_tz (Z M : Term) : ∀ c a, Cnt Z M c (S ⬝ tz Z M c ⬝ a)
  | 0, a => fun w r => ⟨1, (S ⬝ S ⬝ w) :: (a ⬝ (S ⬝ S ⬝ w)) :: r, (tz_handle Z M a w 0).2 (S ⬝ S ⬝ w) r⟩
  | c + 1, a => fun w r => by
    obtain ⟨l, h⟩ := (tz_handle Z M a w c).1
    exact ⟨9, _, l ++ r, cnt_tz Z M c _, by rw [← on_cons]; exact h r⟩

/-- **The handle on `W1` has the count of `H`**, for every `A` and every data `V`. -/
theorem cnt_w1 (Z M A H V : Term) : ∀ c, Cnt Z M c H → Cnt Z M c (S ⬝ w1 A H ⬝ V)
  | 0, hH => fun w r => by
    obtain ⟨n, l, h⟩ := hH w ((A ⬝ H ⬝ (S ⬝ S ⬝ w)) :: (V ⬝ (S ⬝ S ⬝ w)) :: r)
    exact ⟨3 + n, l, (w1_handle A H V _ r).trans h⟩
  | c + 1, hH => fun w r => by
    obtain ⟨n, T', l, hT, h⟩ := hH w ((A ⬝ H ⬝ (S ⬝ S ⬝ w)) :: (V ⬝ (S ⬝ S ⬝ w)) :: r)
    exact ⟨3 + n, T', l, hT, (w1_handle A H V _ r).trans h⟩

/-- One direction, for `A` literally `S Z V0`: if `H` is in the class with count `c` on the text `Z`, then `N*` with the way back
`A = S Z V0` is in the class with count `c + 1`, for every `V0`.  Counts in `Cnt` are not unique (`cnt_not_unique`). -/
theorem cnt_ns (Z M V0 H : Term) (c : Nat) (hH : Cnt Z M c H) : Cnt Z M (c + 1) (ns (S ⬝ Z ⬝ V0) H) := by
  intro w r
  obtain ⟨l, h⟩ := ns_calls Z V0 H w
  exact ⟨10, _, l ++ r, cnt_w1 Z M _ H _ c hH, by rw [← on_cons]; exact h r⟩

/-- Any number of such units, each with its own way back, on a counter. -/
def nsT (Z : Term) (V0 : Nat → Term) (H : Term) : Nat → Term
  | 0 => H
  | k + 1 => ns (S ⬝ Z ⬝ V0 k) (nsT Z V0 H k)
theorem cnt_nsT (Z M : Term) (V0 : Nat → Term) (H : Term) (c : Nat) (hH : Cnt Z M c H) :
    ∀ k, Cnt Z M (c + k) (nsT Z V0 H k)
  | 0 => hH
  | k + 1 => cnt_ns Z M (V0 k) _ (c + k) (cnt_nsT Z M V0 H c hH k)


/-- The class gives no unique count: for `Z = M = S` the term `S` has the counts 0 and 1. -/
theorem cnt_not_unique : Cnt S S 0 S ∧ Cnt S S 1 S :=
  ⟨fun w r => ⟨0, (S ⬝ S ⬝ w) :: r, .refl _⟩,
   fun w r => ⟨0, S ⬝ S ⬝ w, r, fun w' r' => ⟨0, S :: w :: (S ⬝ S ⬝ w') :: r', .refl _⟩, .refl _⟩⟩

/-! ## Part 3: `N*` in the inert phase of the run of `X K I` -/

theorem not_bg_x1 : ¬ BG (x1 K I) := by
  intro h
  cases h with
  | hk h => cases h
  | hi h => cases h
  | sh _ h2 _ => simp [x1, args, Ab, rl] at h2
theorem not_bg_sx1 : ¬ BG (S ⬝ x1 K I) := fun h =>
  not_bg_x1 ((bg_inv_S h rfl).2 (x1 K I) (by simp [x1, args, Bb, rl]))
theorem not_bg_t3 : ¬ BG (T3 ⬝ (S ⬝ x1 K I)) := fun h =>
  not_bg_sx1 ((bg_inv_S h rfl).2 (S ⬝ x1 K I) (by simp [T3, x1, args, Bb, rl]))

/-- **Order (A, H) = (K, I): `N*` is never fired** in the inert phase: no term of the run of `X K I` is `ns K I` on arguments. -/
theorem ns_never_head {X : Term} (hX : PureS X) {n : Nat} {v : Term} (h : Hd n (X ⬝ K ⬝ I) v) (r : List Term) : v ≠ on (ns K I) r := by
  intro e
  have hv : hd v = S := by rw [e, hd_on]; rfl
  have hi := ((inv_of_start hX h).2.1 hv).2.1
  apply not_bg_t3
  apply hi
  rw [mem_Bb, e, args_on]
  exact ⟨by simp [ns, uz, args], by simp [x1, rl]⟩
/-- **Order (A, H) = (K, I): `N*` is never an entry** of a term of the run with head `S`. -/
theorem ns_never_entry {X : Term} (hX : PureS X) {n : Nat} {v : Term} (h : Hd n (X ⬝ K ⬝ I) v) (hv : hd v = S) : ns K I ∉ args v := by
  intro hm
  have hi := ((inv_of_start hX h).2.1 hv).2.1
  have hb := hi (ns K I) (mem_Bb.2 ⟨hm, by simp [ns, uz, w1, rl]⟩)
  exact not_bg_t3 ((bg_inv_S hb rfl).2 (T3 ⬝ (S ⬝ x1 K I)) (by simp [ns, uz, args, Bb, T3, x1, w1, rl]))
/-- **Order (H, A) = (K, I): `N*` never occurs at all** in the run of `X K I`: it holds `S I K`, which is not `Mono`. -/
theorem ns_rev_never {X : Term} (hX : PureS X) {n : Nat} {v : Term} (h : Hd n (X ⬝ K ⬝ I) v) : ¬ Occ (ns I K) v := by
  intro hw
  have hm := mono_occ hw (mono_of_run hX h)
  simp [ns, uz, x1, w1, T3, Mono, rl, rk] at hm

end UnitShapes
