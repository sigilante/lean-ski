import Ski.GateLaw
open Term HnfS

/-!
# The order law: a tower that stands behind every mark-holder is never handed to the mark again (route 1, §246)

No script (no candidate was run: this is an exclusion, proved; see UNIV-P4-FEEDBACK §246 and the report).

THE LAW IN WORDS.  Let `G` be a set of terms with `G (b c) → G c` (`Closed G`) and the side condition `h0`: a member `b c`
whose argument `c` is ordered has a mark-free `c` (for `Tw B` this follows from `¬ G σ`, `tw_h0`; for `G = {σ}` it is empty,
`bare_h0`).  A term is ORDERED for `G` (`Ord G t`) when in every node `f X` of `t` with `G X` the function part `f` holds no
mark.  Then one head step (`step_ord`: the `S`, `K`, `I` rules under further arguments), every head run (`hd_ord`) and the
marked run `Run C` for a MARK-FREE text `C` (`run_ord`; the call replaces the head mark by `C`, `unl_ord`) keep a term ordered.
Consequences in an ordered term: a function part applied to a `G`-member holds no mark (`ord_node`); when the mark (or any
mark-holder `h`) is at the head of `on h l`, no entry in `l` is in `G` (`on_free`).
WHY.  `S a b c → a c (b c)`: the new nodes with argument `c` have function parts `a`, `b`, both before `c` in the old node
`S a b c`; the new node `(a c) (b c)` has argument `b c` only if `G (b c)`, hence `G c`, and `a c` is then mark-free.  So an
argument never comes to stand after a mark-holder it did not already stand after: S does not permute.
THE INSTANCE.  `Tw B X` (`X` carries `B` on its right spine, or is on `B`'s right spine): closed, and `σ ∉ Tw B` when `B` is
mark-free.  Every tower `wt d' B k` (`k` layers `S d' ·` on `B`; `wt sg B k = mt B k`) is in `Tw B`.
* `gu_use`: the generic unit `gu d = S (S σ) (S d)` (one mark) on the accumulator `C`: one call, two steps, to the text on
  `[B, C B, r…]`, `B = S d C`.
* `after_write`: for a mark-free head `A` (the text after that call, or a mark-free receiver of a unit `S (S A) (S d)`), a
  mark-free text and a mark-free written layer `B`, and further arguments that are ordered and not in `Tw B`: every term of the
  marked run from `A` on `[B, C B, r…]` is ordered.  So (`never_called`) the mark is never again called with `B` or any tower on
  `B` as an argument (any position), and (`never_fed`) no mark-holder is ever applied to one.
* `round_never_called`, `round_never_fed`: the same with a COPY OF THE UNIT carried behind (`r = gu d :: l`), for any `d`, `C`
  with `S d C` mark-free and `S d` not on `C`'s right spine (`gu_fits`).  `mt_round`: concretely for the countdown's towers
  (bottom `I`, layers `S sg ·`): from `gu sg (mt I n)` with `gu sg` behind, for EVERY mark-free text, the mark is never called
  on `mt I (n + 1 + k)` and no mark-holder is applied to it, for any `k`.  [A reading, corrected after review: the law excludes only the tower being passed to the mark or fed to a mark-holder; the tower can still be read by being APPLIED to a marked visitor, e.g. to the carried unit itself.]  In the sense of passing: the carried copy
  can never be used on the tower the first copy made.
* `bare_never_doubled`, `bare_no_KK` (`G = {σ}`): from the text on `[σ, a, r…]` (`a` mark-free, `r` ordered for `{σ}` and not
  `σ`), no node `f σ` with `f` holding the mark is ever made; in particular `σ σ` never occurs, so the receiver `σ σ` (the unit
  `S (S (σ σ)) W`, whose use leads exactly to such a call) is never rebuilt in that run.
ESCAPES (the hypotheses fail; nothing is said).  (E1) A MARK AHEAD of the tower in the call: a unit whose receiver holds more
than the head mark, e.g. `S (S (σ σ)) W` gives the call on `[σ, B, …]` (`escape_ahead`); with the bare mark ahead it can not be
doubled again (`bare_never_doubled`), so the remaining form is a receiver `σ (y σ)` with a non-bare mark-holder `y σ`.
(E2) A LAZY USE ON AN OLDER SUFFIX in the junk, `S U C` with `U` holding the mark (`escape_packet`): it can make `S d C` again.
(E3) Non-literal towers (lazy redexes that act as the tower when fired) are not members of `Tw B`.  (E4) Further arguments that
are in `Tw B`, or that hold a node "mark-holder applied to a member", are excluded by hypothesis.
WHAT THIS IS NOT.  Not an impossibility of every increment loop: it excludes the class in which, after a write, every holder of
the mark stands behind the written tower (route 1 as posed: the unit carried as an entry behind the accumulator, used with a
mark-free receiver or with the bare mark as receiver).  The step from (E1) to "the unit must then be rebuilt each round" is a
reading by hand, not a theorem here.  The statements are about the marked run `Run T` with a mark-free text; the pure run (the
text for the mark) has no marks and is not addressed.  Nothing about machines or universality.
-/

namespace OrderLaw
open MonoRank (Occ)
open ParityStack (Hd)
open ParityReader (hdS hdK)
open SteeredLoop (on)
open SameCopy (over)
open SelfStop (Run unl)
open PausedCounter (sg)
open UpThenDown (mt)
open GateLaw (Closed RSuf occ_app)
open Race (nK)

/-- **Ordered**: in every node `f X` of the term with `G X`, the function part `f` holds no mark. -/
def Ord (G : Term → Prop) : Term → Prop
  | .app f X => Ord G f ∧ Ord G X ∧ (G X → nK f = 0)
  | _ => True

theorem nK_app (f x : Term) : nK (f ⬝ x) = nK f + nK x := rfl

/-- A mark-free term is ordered for every `G`. -/
theorem ord_free {G : Term → Prop} : ∀ {t : Term}, nK t = 0 → Ord G t
  | .app f X, h => by
    rw [nK_app] at h
    exact ⟨ord_free (Nat.eq_zero_of_add_eq_zero_right h), ord_free (Nat.eq_zero_of_add_eq_zero_left h),
      fun _ => Nat.eq_zero_of_add_eq_zero_right h⟩
  | .S, _ => trivial
  | .K, _ => trivial
  | .I, _ => trivial

section
variable {G : Term → Prop}

/-- In an ordered term every `G`-member is mark-free (for closed `G` without the mark). -/
theorem ord_mfree (hG : Closed G) (hK : ¬ G K) : ∀ {X : Term}, Ord G X → G X → nK X = 0
  | .K, _, h => absurd h hK
  | .S, _, _ => rfl
  | .I, _, _ => rfl
  | .app f Y, ⟨_, oY, hn⟩, h => by
    have hY := hG _ _ h
    rw [nK_app, hn hY, ord_mfree hG hK oY hY]

/-- A head step never makes a mark. -/
theorem step_nK0 {t u : Term} (h : Step t u) : nK t = 0 → nK u = 0 := by
  induction h with
  | S a b c => intro e; simp only [nK_app] at e ⊢; omega
  | K x y => intro e; simp only [nK_app] at e; omega
  | I x => intro e; simp only [nK_app] at e; omega
  | left x _ ih => intro e; rw [nK_app] at e ⊢; have := ih (by omega); omega

/-- **THE ORDER LAW, one head step.** -/
theorem step_ord (hG : Closed G) (h0 : ∀ b c, G (b ⬝ c) → Ord G c → nK c = 0) {t u : Term} (h : Step t u) : Ord G t → Ord G u := by
  induction h with
  | S a b c =>
    intro ⟨⟨⟨_, oa, _⟩, ob, hb⟩, oc, hc⟩
    refine ⟨⟨oa, oc, fun g => ?_⟩, ⟨ob, oc, fun g => ?_⟩, fun g => ?_⟩
    · have := hc g; simp only [nK_app] at this; omega
    · have := hc g; simp only [nK_app] at this; omega
    · have g' := hG _ _ g
      have h1 := hc g'
      have h2 := h0 _ _ g oc
      simp only [nK_app] at h1 ⊢; omega
  | K x y => intro o; exact o.1.2.1
  | I x => intro o; exact o.2.1
  | left x hf ih =>
    intro ⟨of, ox, hx⟩
    exact ⟨ih of, ox, fun g => step_nK0 hf (hx g)⟩

theorem hd_ord (hG : Closed G) (h0 : ∀ b c, G (b ⬝ c) → Ord G c → nK c = 0) {n : Nat} {t v : Term} (h : Hd n t v) : Ord G t → Ord G v := by
  induction h with
  | refl _ => exact id
  | step hs _ _ ih => exact fun o => ih (step_ord hG h0 (step?_sound hs) o)

theorem unl_free {C : Term} : ∀ {f : Term}, nK f = 0 → unl C f = f
  | .K, h => nomatch h
  | .S, _ => rfl
  | .I, _ => rfl
  | .app f x, h => by
    rw [nK_app] at h
    show unl C f ⬝ x = f ⬝ x
    rw [unl_free (Nat.eq_zero_of_add_eq_zero_right h)]

/-- The call step (the mark at the head replaced by a mark-free text) keeps a term ordered. -/
theorem unl_ord {C : Term} (hC : nK C = 0) : ∀ {v : Term}, Ord G v → Ord G (unl C v)
  | .K, _ => ord_free hC
  | .S, o => o
  | .I, o => o
  | .app f x, ⟨of, ox, h⟩ => ⟨unl_ord hC of, ox, fun g => by
      show nK (unl C f) = 0
      rw [unl_free (h g)]; exact h g⟩

/-- **THE ORDER LAW along the marked run**, for a mark-free text. -/
theorem run_ord (hG : Closed G) (h0 : ∀ b c, G (b ⬝ c) → Ord G c → nK c = 0) {C : Term} (hC : nK C = 0) {q n : Nat} {t v : Term} (h : Run C q n t v) :
    Ord G t → Ord G v := by
  induction h with
  | hd h => exact hd_ord hG h0 h
  | call h _ _ ih => exact fun o => ih (unl_ord hC (hd_ord hG h0 h o))

theorem ord_occ {s : Term} : ∀ {t : Term}, Occ s t → Ord G t → Ord G s := by
  intro t h
  induction h with
  | refl => exact id
  | left _ ih => exact fun o => ih o.1
  | right _ ih => exact fun o => ih o.2.1

/-- In an ordered term, a function part applied to a `G`-member holds no mark. -/
theorem ord_node {t f X : Term} (ht : Ord G t) (o : Occ (f ⬝ X) t) (hX : G X) : nK f = 0 :=
  (ord_occ o ht).2.2 hX

theorem ord_on {h : Term} (oh : Ord G h) : ∀ {l : List Term}, (∀ x ∈ l, Ord G x ∧ ¬ G x) → Ord G (on h l)
  | [], _ => oh
  | x :: l, hl => by
    have hx := hl x (List.mem_cons_self ..)
    exact ord_on (h := h ⬝ x) ⟨oh, hx.1, fun g => (hx.2 g).elim⟩ fun y hy => hl y (List.mem_cons_of_mem _ hy)

theorem ord_on_head {h : Term} : ∀ {l : List Term}, Ord G (on h l) → Ord G h
  | [], o => o
  | x :: l, o => (ord_on_head (h := h ⬝ x) (l := l) o).1

/-- **No entry in `G` behind a mark-holder**: in an ordered `on h l` whose head part `h` holds a mark, no entry is in `G`.
In particular when the mark is at the head (a call), no argument of the call is in `G`. -/
theorem on_free {h : Term} (hp : 0 < nK h) : ∀ {l : List Term}, Ord G (on h l) → ∀ x ∈ l, ¬ G x
  | [], _, _, hx, _ => nomatch hx
  | y :: l, o, x, hx, g => by
    rcases List.mem_cons.mp hx with e | hx
    · subst e
      have o1 := ord_on_head (h := h ⬝ x) (l := l) o
      have := o1.2.2 g
      omega
    · exact on_free (h := h ⬝ y) (by rw [nK_app]; omega) o x hx g
end

/-! ## The instance: the towers on a written layer -/

/-- `X` carries `B` on its right spine, or `X` is on `B`'s right spine. -/
def Tw (B X : Term) : Prop := RSuf X B ∨ RSuf B X

theorem rsuf_app_inv {T X : Term} (h : RSuf T X) : ∀ {b c : Term}, T = b ⬝ c → X = b ⬝ c ∨ RSuf c X := by
  induction h with
  | refl => exact fun e => .inl e
  | right _ ih =>
    intro b c e
    rcases ih e with e' | h'
    · cases e'; exact .inr .refl
    · exact .inr (.right h')

theorem tw_closed (B : Term) : Closed (Tw B) := by
  intro b c h
  rcases h with h | h
  · rcases rsuf_app_inv h rfl with e | h'
    · exact .inr (by rw [e]; exact .right .refl)
    · exact .inl h'
  · exact .inr (.right h)

theorem rsuf_occ {T X : Term} (h : RSuf T X) : Occ X T := by
  induction h with
  | refl => exact .refl
  | right _ ih => exact GrowthWall.occ_trans (.right .refl) ih

theorem occ_nK {s t : Term} (h : Occ s t) : nK s ≤ nK t := by
  induction h with
  | refl => exact Nat.le_refl _
  | left _ ih => rw [nK_app]; omega
  | right _ ih => rw [nK_app]; omega

theorem rsuf_K {X : Term} (h : RSuf K X) : X = K := by
  have := rsuf_occ h
  cases this with
  | refl => rfl

theorem tw_K {B : Term} (hB : nK B = 0) : ¬ Tw B K := by
  intro h
  rcases h with h | h
  · rw [rsuf_K h] at hB; exact nomatch hB
  · have := occ_nK (rsuf_occ h); rw [hB] at this; exact nomatch this

/-- The side condition of the law for `Tw B`, `B` mark-free. -/
theorem tw_h0 {B : Term} (hB : nK B = 0) : ∀ b c, Tw B (b ⬝ c) → Ord (Tw B) c → nK c = 0 :=
  fun _ _ g oc => ord_mfree (tw_closed B) (tw_K hB) oc (tw_closed B _ _ g)

/-- Every tower `mt B k` built on `B` (layers `S sg ·`) is in `Tw B`. -/
theorem tw_mt (B : Term) (k : Nat) : Tw B (mt B k) := .inl (GateLaw.rsuf_M .refl k)


/-- The towers on `B` with layer head `d`: `k` layers `S d ·` on `B`. -/
def wt (d B : Term) : Nat → Term
  | 0 => B
  | k + 1 => S ⬝ d ⬝ wt d B k

theorem tw_wt (d B : Term) (k : Nat) : Tw B (wt d B k) := by
  refine .inl ?_
  induction k with
  | zero => exact .refl
  | succ k ih => exact GateLaw.rsuf_cons _ ih

theorem wt_sg (B : Term) : ∀ k, wt sg B k = mt B k
  | 0 => rfl
  | k + 1 => by show S ⬝ sg ⬝ wt sg B k = S ⬝ sg ⬝ mt B k; rw [wt_sg B k]

/-- The generic write unit with the bare mark as receiver: `S (S σ) (S d)`. -/
def gu (d : Term) : Term := S ⬝ (S ⬝ K) ⬝ (S ⬝ d)

/-- Its use: on the accumulator `C` it makes `B = S d C` and calls the text on `[B, C B, …]`: one call, two steps. -/
theorem gu_use (T d C : Term) (r : List Term) :
    Run T 1 2 (on (gu d ⬝ C) r) (on T ((S ⬝ d ⬝ C) :: (C ⬝ (S ⬝ d ⬝ C)) :: r)) := by
  have h : Hd 2 (gu d ⬝ C) (on K [S ⬝ d ⬝ C, C ⬝ (S ⬝ d ⬝ C)]) := .of_runH rfl
  have h1 := over h r
  have h2 : Run T 0 0 (unl T (on K ([S ⬝ d ⬝ C, C ⬝ (S ⬝ d ⬝ C)] ++ r))) (on T ((S ⬝ d ⬝ C) :: (C ⬝ (S ⬝ d ⬝ C)) :: r)) := by
    rw [SelfStop.unl_on]; exact .hd (.refl _)
  exact .call h1 (by rw [ReturnBase.hdK_eq]; rfl) h2

section
variable {A T d C : Term} {r : List Term}

/-- **AFTER A WRITE WITH A MARK-FREE RECEIVER.**  Let the head `A` (a receiver, or the text after the call) be mark-free, the
text `T` mark-free, the written layer `B = S d C` mark-free, and let every further argument be ordered for `Tw B` and not in it.
Then every term of the marked run from `A` on `[B, C B, r…]` is ordered for `Tw B`. -/
theorem after_write (hA : nK A = 0) (hT : nK T = 0) (hB : nK (S ⬝ d ⬝ C) = 0)
    (hr : ∀ x ∈ r, Ord (Tw (S ⬝ d ⬝ C)) x ∧ ¬ Tw (S ⬝ d ⬝ C) x) {q n : Nat} {v : Term}
    (h : Run T q n (on A ((S ⬝ d ⬝ C) :: (C ⬝ (S ⬝ d ⬝ C)) :: r)) v) : Ord (Tw (S ⬝ d ⬝ C)) v := by
  refine run_ord (tw_closed _) (tw_h0 hB) hT h (ord_on (h := A ⬝ (S ⬝ d ⬝ C) ⬝ (C ⬝ (S ⬝ d ⬝ C))) (ord_free ?_) hr)
  have hB' := hB
  simp only [nK_app] at hB' ⊢
  rw [hA]; omega

/-- **THE MARK IS NEVER CALLED ON THE WRITTEN TOWER AGAIN**, nor on any tower built on it: in the same run, whenever the mark
is at the head, no argument is `wt d' B k` for any layer head `d'` and any `k` (in particular not `B`, not `S d B`). -/
theorem never_called (hA : nK A = 0) (hT : nK T = 0) (hB : nK (S ⬝ d ⬝ C) = 0)
    (hr : ∀ x ∈ r, Ord (Tw (S ⬝ d ⬝ C)) x ∧ ¬ Tw (S ⬝ d ⬝ C) x) {q n : Nat} {l : List Term}
    (h : Run T q n (on A ((S ⬝ d ⬝ C) :: (C ⬝ (S ⬝ d ⬝ C)) :: r)) (on K l)) (d' : Term) (k : Nat) :
    wt d' (S ⬝ d ⬝ C) k ∉ l :=
  fun hm => on_free (h := K) (by decide) (after_write hA hT hB hr h) _ hm (tw_wt d' _ k)

/-- **NO MARK-HOLDER IS EVER APPLIED TO IT**: in every term of the run, a function part applied to the written tower or to a
tower built on it holds no mark; so no copy of a unit that holds the mark is ever applied to it. -/
theorem never_fed (hA : nK A = 0) (hT : nK T = 0) (hB : nK (S ⬝ d ⬝ C) = 0)
    (hr : ∀ x ∈ r, Ord (Tw (S ⬝ d ⬝ C)) x ∧ ¬ Tw (S ⬝ d ⬝ C) x) {q n : Nat} {v f : Term}
    (h : Run T q n (on A ((S ⬝ d ⬝ C) :: (C ⬝ (S ⬝ d ⬝ C)) :: r)) v) (d' : Term) (k : Nat)
    (o : Occ (f ⬝ wt d' (S ⬝ d ⬝ C) k) v) : nK f = 0 :=
  ord_node (after_write hA hT hB hr h) o (tw_wt d' _ k)
end

/-! ## The generic unit carried behind the accumulator -/

theorem sz_occ {s t : Term} (h : Occ s t) : TransferLoop.sz s ≤ TransferLoop.sz t := GateLaw.occ_sz h

theorem sz_app (f x : Term) : TransferLoop.sz (f ⬝ x) = TransferLoop.sz f + TransferLoop.sz x := rfl

/-- The carried copy `gu d` is ordered for `Tw (S d C)` and not in it, when `S d C` is mark-free and the wrapper `S d` is not
on the right spine of `C`. -/
theorem gu_fits {d C : Term} (hB : nK (S ⬝ d ⬝ C) = 0) (hW : ¬ RSuf C (S ⬝ d)) :
    Ord (Tw (S ⬝ d ⬝ C)) (gu d) ∧ ¬ Tw (S ⬝ d ⬝ C) (gu d) := by
  have hd : nK d = 0 := by simp only [nK_app] at hB; omega
  have hC1 : 1 ≤ TransferLoop.sz C := TransferLoop.sz_pos C
  have nSd : ¬ Tw (S ⬝ d ⬝ C) (S ⬝ d) := by
    intro h
    rcases h with h | h
    · have := sz_occ (rsuf_occ h)
      simp only [sz_app] at this
      omega
    · rcases rsuf_app_inv h rfl with e | h'
      · have := congrArg TransferLoop.sz e
        simp only [sz_app] at this
        omega
      · exact hW h'
  refine ⟨⟨⟨trivial, ⟨trivial, trivial, fun _ => rfl⟩, fun _ => rfl⟩, ⟨trivial, ord_free hd, fun _ => rfl⟩,
    fun g => (nSd g).elim⟩, ?_⟩
  intro h
  rcases h with h | h
  · rcases rsuf_app_inv h rfl with e | h'
    · have h1 : 0 + (0 + 1) + (0 + nK d) = nK (S ⬝ d ⬝ C) := congrArg nK e.symm
      rw [hB] at h1; omega
    · have := sz_occ (rsuf_occ h')
      simp only [sz_app] at this
      omega
  · have h1 : 0 + (0 + 1) + (0 + nK d) ≤ nK (S ⬝ d ⬝ C) := occ_nK (rsuf_occ h)
    rw [hB] at h1; omega

/-- **THE CARRIED UNIT IS NEVER USED AGAIN ON THE TOWER (one round of route 1 cannot close).**  The generic unit `gu d`
(one mark) on the accumulator `C`, with a COPY of the same unit carried behind as the next argument and any further arguments
`l` that are ordered and not towers on `B = S d C`: one call and two steps lead to the mark-free text `T` on `[B, C B, gu d, l…]`
(`gu_use`); from there on, whatever `T` is, (a) the mark is never called with `B` or any tower `wt d' B k` as an argument
(`round_never_called`), and (b) no mark-holder, in particular no copy of the carried unit, is ever applied to such a tower
(`round_never_fed`). -/
theorem round_never_called {T d C : Term} (hT : nK T = 0) (hB : nK (S ⬝ d ⬝ C) = 0) (hW : ¬ RSuf C (S ⬝ d))
    {l : List Term} (hl : ∀ x ∈ l, Ord (Tw (S ⬝ d ⬝ C)) x ∧ ¬ Tw (S ⬝ d ⬝ C) x) {q n : Nat} {l' : List Term}
    (h : Run T q n (on T ((S ⬝ d ⬝ C) :: (C ⬝ (S ⬝ d ⬝ C)) :: gu d :: l)) (on K l')) (d' : Term) (k : Nat) :
    wt d' (S ⬝ d ⬝ C) k ∉ l' := by
  refine never_called hT hT hB ?_ h d' k
  intro x hx
  rcases List.mem_cons.mp hx with e | hx
  · subst e; exact gu_fits hB hW
  · exact hl x hx

theorem round_never_fed {T d C : Term} (hT : nK T = 0) (hB : nK (S ⬝ d ⬝ C) = 0) (hW : ¬ RSuf C (S ⬝ d))
    {l : List Term} (hl : ∀ x ∈ l, Ord (Tw (S ⬝ d ⬝ C)) x ∧ ¬ Tw (S ⬝ d ⬝ C) x) {q n : Nat} {v f : Term}
    (h : Run T q n (on T ((S ⬝ d ⬝ C) :: (C ⬝ (S ⬝ d ⬝ C)) :: gu d :: l)) v) (d' : Term) (k : Nat)
    (o : Occ (f ⬝ wt d' (S ⬝ d ⬝ C) k) v) : nK f = 0 := by
  refine never_fed hT hT hB ?_ h d' k o
  intro x hx
  rcases List.mem_cons.mp hx with e | hx
  · subst e; exact gu_fits hB hW
  · exact hl x hx

/-! ## Escapes: where the hypothesis fails -/

/-- (E1) A MARK AHEAD: if the unit's receiver holds a second mark (`S (S (σ σ)) W`), the call is on `[σ, B, …]` and the
state after the call is not ordered: the law says nothing. -/
theorem escape_ahead (T B J : Term) : ¬ Ord (Tw B) (T ⬝ K ⬝ B ⬝ J) := by
  intro o
  have := o.1.2.2 (.inl .refl)
  rw [nK_app] at this
  exact nomatch (show nK K = 0 by omega)

/-- (E2) A LAZY USE ON AN OLDER SUFFIX: a junk packet `S U C` (as `sg` leaves behind) with `U` holding the mark and `C` the
old accumulator is not ordered for `Tw (S d C)`: the law says nothing (such a packet can make `S d C` again). -/
theorem escape_packet (U d C : Term) (hU : 0 < nK U) : ¬ Ord (Tw (S ⬝ d ⬝ C)) (S ⬝ U ⬝ C) := by
  intro o
  have := o.2.2 (.inr (.right .refl))
  rw [nK_app] at this
  omega

/-! ## A concrete instance: layers `S sg ·` on the bottom `I` -/

theorem rsuf_I {X : Term} (h : RSuf I X) : X = I := by
  have := rsuf_occ h
  cases this with
  | refl => rfl

theorem mt_I_nK : ∀ n, nK (mt I n) = 0
  | 0 => rfl
  | n + 1 => by show 0 + (0 + (0 + 0)) + nK (mt I n) = 0; rw [mt_I_nK n]

theorem mt_I_no_wrap (n : Nat) : ¬ RSuf (mt I n) (S ⬝ sg) := by
  intro h
  rcases GateLaw.rsuf_mt_inv h with ⟨j, _, e⟩ | h
  · cases j with
    | zero => exact nomatch e
    | succ j =>
      have e' : S ⬝ sg = S ⬝ sg ⬝ mt I j := e
      exact nomatch (Term.app.inj e').1
  · exact nomatch rsuf_I h


theorem mt_mt (M : Term) (n : Nat) : ∀ k, mt (mt M n) k = mt M (n + k)
  | 0 => rfl
  | k + 1 => by show S ⬝ sg ⬝ mt (mt M n) k = S ⬝ sg ⬝ mt M (n + k); rw [mt_mt M n k]

/-- **CONCRETE: THE COUNTDOWN'S TOWERS.**  Bottom `I`, layers `S sg ·` (`mt I n`), the generic unit `gu sg = S (S σ) (S sg)`
used on `mt I n` with a copy carried behind it: the use is one call and two steps to the text on
`[mt I (n + 1), mt I n (mt I (n + 1)), gu sg, l…]`; from there, for EVERY mark-free text `T`, the mark is never called with
`mt I (n + 1 + k)` as an argument, and nothing holding the mark (the carried unit included) is ever applied to it, for any `k`. -/
theorem mt_round {T : Term} (hT : nK T = 0) (n : Nat) {l : List Term}
    (hl : ∀ x ∈ l, Ord (Tw (mt I (n + 1))) x ∧ ¬ Tw (mt I (n + 1)) x) :
    Run T 1 2 (on (gu sg ⬝ mt I n) (gu sg :: l)) (on T (mt I (n + 1) :: (mt I n ⬝ mt I (n + 1)) :: gu sg :: l)) ∧
    (∀ {q m : Nat} {l' : List Term}, Run T q m (on T (mt I (n + 1) :: (mt I n ⬝ mt I (n + 1)) :: gu sg :: l)) (on K l') →
      ∀ k, mt I (n + 1 + k) ∉ l') ∧
    (∀ {q m : Nat} {v f : Term}, Run T q m (on T (mt I (n + 1) :: (mt I n ⬝ mt I (n + 1)) :: gu sg :: l)) v →
      ∀ k, Occ (f ⬝ mt I (n + 1 + k)) v → nK f = 0) := by
  have hB : nK (S ⬝ sg ⬝ mt I n) = 0 := mt_I_nK (n + 1)
  refine ⟨gu_use T sg (mt I n) (gu sg :: l), fun h k => ?_, fun h k o => ?_⟩
  · have := round_never_called hT hB (mt_I_no_wrap n) hl h sg k
    rwa [wt_sg, show S ⬝ sg ⬝ mt I n = mt I (n + 1) from rfl, mt_mt] at this
  · refine round_never_fed hT hB (mt_I_no_wrap n) hl h sg k ?_
    rwa [wt_sg, show S ⬝ sg ⬝ mt I n = mt I (n + 1) from rfl, mt_mt]


/-! ## The bare mark is never doubled -/

/-- `G = {σ}`: the bare mark.  No member is an application, so the side condition is empty. -/
theorem bare_h0 : ∀ b c : Term, b ⬝ c = K → Ord (· = K) c → nK c = 0 := fun _ _ e => nomatch e

theorem bare_closed : Closed (· = K) := fun _ _ e => nomatch e

/-- **ONE BARE MARK AHEAD IS NEVER DOUBLED.**  For a mark-free text `T`, a mark-free accumulator `a`, and further arguments
that are ordered for `{σ}` and are not the bare mark: in the marked run from the text on `[σ, a, r…]`, no term ever holds a
node `f σ` with `f` holding the mark; in particular `σ σ` never occurs, so a unit whose receiver is `σ σ`
(`S (S (σ σ)) W`) is never made or held in that run. -/
theorem bare_never_doubled {T a : Term} (hT : nK T = 0) (ha : nK a = 0) {r : List Term}
    (hr : ∀ x ∈ r, Ord (· = K) x ∧ ¬ x = K) {q n : Nat} {v f : Term} (h : Run T q n (on T (K :: a :: r)) v)
    (o : Occ (f ⬝ K) v) : nK f = 0 := by
  have ha' : ¬ a = K := fun e => by rw [e] at ha; exact nomatch ha
  have o0 : Ord (· = K) (T ⬝ K ⬝ a) := ⟨⟨ord_free hT, trivial, fun _ => hT⟩, ord_free ha, fun e => (ha' e).elim⟩
  exact ord_node (run_ord bare_closed bare_h0 hT h (ord_on o0 hr)) o rfl

theorem bare_no_KK {T a : Term} (hT : nK T = 0) (ha : nK a = 0) {r : List Term}
    (hr : ∀ x ∈ r, Ord (· = K) x ∧ ¬ x = K) {q n : Nat} {v : Term} (h : Run T q n (on T (K :: a :: r)) v) :
    ¬ Occ (K ⬝ K) v := fun o => nomatch bare_never_doubled hT ha hr h o

end OrderLaw
