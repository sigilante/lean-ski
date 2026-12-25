import Ski.Step2Reload
import Ski.CounterTransfer
open Term HnfS LoopContract

/-!
# Step 2, the count a walker reads: calls of the generation pair (notes/A2-STEP1.md §10, UNIV-STEP2-LOG 182)

`Step2Reload.start m` reloads the same store `D m` for ever.  What grows is the road: every reload writes a new
*generation pair* `hl (D m) R'` above the old one, and nothing is erased.  Here the text of the half-pair,
`tx m = S (T3 (D m))`, is replaced by the mark `K` in the two places where the start writes it (the first pair and
the reloading program `A1`), and the calls of the mark are counted in the marked run `CounterTransfer.Tr`: a mark
at the head is replaced by its text, and that is one call.  `K ⬝ X` stands for the pair `hl (D m) X`, so a call of
the mark is a visit of a generation pair by some visitor.

* **The marked run is the run of `start m`** (`same_run`): with the text put for the mark, every marked run from
  `startK` is the head run of `Step2Reload.start m`, with as many steps.
* **One trip** (`trip`, `all_trips`): after `k` reloads, a loop visitor started on the first pair of pass `k`
  comes to the dispatcher with exactly `k + 1` calls (`trip`), and so does every later loop visitor of the pass and
  the zero visitor: after any number `i` of decrements the pair on top still has `k + 1` calls a trip
  (`all_trips`; `Pair2T.second_zv` for loop visitors, `Pair2T.second_wp` for the zero visitor).  A picker makes one
  call on a generation pair (`Pair2T.gen0`, `Pair2T.reload`) and none on a countdown pair (`Pair2T.nw_o`).
* **One pass** (`pass`): from the arrival of the first loop visitor of a pass to that of the next pass there are
  `(m + 2) c + 2` calls, `c` the number for one trip of this pass: one call of a picker, `m` trips of loop visitors
  and the zero visitor's trip with `c` each, and the first trip of the next pass with `c + 1`.
* **All passes** (`calls`): the run from `startK` reaches, for every `k`, the dispatcher on the first loop visitor
  of pass `k` with exactly `tot m k` calls, `tot m 0 = 1`, `tot m (k + 1) = tot m k + (m + 2) (k + 1) + 2`
  (`tot_closed`: `2 tot m k = (m + 2) k (k + 1) + 4 k + 2`).

**What this is not.**  The reloaded store does not change; a picker reads `m` letters in every pass.  The count is
of visits of generation pairs by ALL visitors (loop visitors, the zero visitor, pickers).  That a call of the mark
is a visit of a generation pair, and that the text occurs in `start m` only in the two marked places, is seen by
inspection of the definitions (every call in the proofs is `GoT.call` on `K ⬝ X ⬝ W`); it is not a theorem here.
The pairs `q` of `calls`, `trip` and `all_trips` are given by their contract `Pair2T`, not as literal terms.
The numbers of steps are left existential (they are exact in `Step2Count`).  "Exactly" for a count means: the
marked run named has this list of calls.  A marked run may stop anywhere, so other runs from the same term have
other lists; the lists of two marked runs from one term are prefix-comparable (`CounterTransfer.Tr.only`), and a
run with fewer steps has a prefix of the list.  Nothing here says that the same end term cannot occur again later
with a larger count.  The only mark is `K`; `I` does not occur.
-/

namespace Step2Calls
open OpenLetter hiding G
open OwnRacer hiding G
open S10 ParityReader ParityStack SteeredLoop RaceRound SelfStop SameCopy
open PushPop hiding rd
open Launch hiding push_rule read_top decides wd
open TruePop hiding rest_rule
open StackTable (mu fm act)
open MuPair (mus nu_mus)
open FirstReader (Pk pk_vb hl re vk)
open LastingPair (cv cv_picks hl_second)
open ReusedLoop (zv qf rd oo holder nw again)
open ReLoop (rr)
open Step2Reload
open CounterTransfer (Tr pt)

/-- The text of the mark: the half-pair of the store. `tx m ⬝ X = hl (D m) X`. -/
def tx (m : Nat) : Term := S ⬝ (T3 ⬝ D m)
/-- The reloading program with the mark in the place of the half-pair. -/
def A1K : Term := U K F1
def ZK : Term := tb_new A1K
/-- The start with the mark in both places. -/
def startK : Term := F1 ⬝ (K ⬝ ZK)

/-- A marked run with `c` calls of the mark and `n` steps, under any further arguments. -/
def GoT (T : Term) (c n : Nat) (a b : Term) : Prop :=
  ∀ r, ∃ r', Tr T (List.replicate c true) n (on a r) (on b r')

theorem rep_add : ∀ c c' : Nat, List.replicate c true ++ List.replicate c' true = List.replicate (c + c') true
  | 0, c' => by simp
  | c + 1, c' => by rw [Nat.add_right_comm]; show true :: (List.replicate c true ++ List.replicate c' true) = true :: List.replicate (c + c') true; rw [rep_add c c']
theorem GoT.of_go {T : Term} {n : Nat} {a b : Term} (h : Go n a b) : GoT T 0 n a b := fun r =>
  let ⟨r', h'⟩ := h r; ⟨r', .hd h'⟩
theorem GoT.trans {T : Term} {c c' n m : Nat} {a b d : Term} (h : GoT T c n a b) (h' : GoT T c' m b d) :
    GoT T (c + c') (n + m) a d := fun r => by
  obtain ⟨r₁, h1⟩ := h r
  obtain ⟨r₂, h2⟩ := h' r₁
  refine ⟨r₂, ?_⟩
  have := h1.trans h2
  rwa [rep_add] at this
theorem GoT.cast {T : Term} {c c' n m : Nat} {a b : Term} (h : GoT T c n a b) (e : c = c') (e' : n = m) :
    GoT T c' m a b := e ▸ e' ▸ h
/-- **One call**: the mark at the head of a pair visit is replaced by its text. -/
theorem GoT.call (T X W : Term) : GoT T 1 0 (K ⬝ X ⬝ W) (T ⬝ X ⬝ W) := fun r =>
  ⟨r, Tr.cC (T := T) (n := 0) (m := 0) (r := X :: W :: r) (.refl _) (.hd (.refl _))⟩

/-- The two-channel contract of `Step2Reload.Pair2`, with the calls: `c` on the way to the dispatcher for a loop
visitor and for the zero visitor, `cf` for a picker. -/
structure Pair2T (T Z : Term) (f s_z s_w c cf : Nat) (Y q : Term) : Prop where
  first : ∀ {κ : Nat} {V : Term}, Pk κ V → GoT T cf (f + κ) (q ⬝ V) (Y ⬝ V)
  second_zv : ∀ q', GoT T c s_z (q ⬝ zv q') (Z ⬝ zv q')
  second_wp : ∀ X, GoT T c s_w (q ⬝ wp_lin X) (Z ⬝ wp_lin X)

/-- The first generation pair: one call for every visitor. -/
theorem Pair2T.gen0 (d Z : Term) : Pair2T (S ⬝ (T3 ⬝ d)) Z 5 10 8 1 1 d (K ⬝ Z) where
  first hV := ((GoT.call _ Z _).trans (.of_go ((Pair2.hl d Z).first hV))).cast rfl (by omega)
  second_zv q' := ((GoT.call _ Z _).trans (.of_go ((Pair2.hl d Z).second_zv q'))).cast rfl (by omega)
  second_wp X := ((GoT.call _ Z _).trans (.of_go ((Pair2.hl d Z).second_wp X))).cast rfl (by omega)

/-- A countdown pair adds no call on the way and a picker on it makes none. -/
theorem Pair2T.nw_o {T Z Y₀ q o y u : Term} {f s_z s_w c cf : Nat}
    (hq : Pair2T T Z f s_z s_w c cf Y₀ q) (ho : ∀ V, Go 1 (o ⬝ V) (q ⬝ V)) :
    Pair2T T Z 10 (78 + s_z) (84 + s_w) c 0 y (nw_o o y u) where
  first hV := .of_go (((rh_shell_o o _ _).trans ((hl_holdW y u (vk qf o ⬝ nn u)).pair.first hV)).cast (by omega))
  second_zv q' := ((GoT.of_go ((nw_o_zv o y u (S ⬝ q')).trans (ho (zv q')))).trans (hq.second_zv q')).cast
    (by omega) (by omega)
  second_wp X := ((GoT.of_go ((nw_o_wp o y u X).trans (ho (wp_lin X)))).trans (hq.second_wp X)).cast
    (by omega) (by omega)

/-- **A reload adds one generation pair to the road**: one call more for every visitor that goes down. -/
theorem Pair2T.reload {Z Y₀ q o u R' d : Term} {f s_z s_w c cf : Nat}
    (hq : Pair2T (S ⬝ (T3 ⬝ d)) Z f s_z s_w c cf Y₀ q) (ho : ∀ V, Go 1 (o ⬝ V) (q ⬝ V))
    (hRz : ∀ q', Go 11 (R' ⬝ zv q') (vk qf o ⬝ nn u ⬝ zv q'))
    (hRw : ∀ X, Go 9 (R' ⬝ wp_lin X) (vk qf o ⬝ nn u ⬝ wp_lin X)) :
    Pair2T (S ⬝ (T3 ⬝ d)) Z 5 (82 + s_z) (86 + s_w) (c + 1) 1 d (K ⬝ R') where
  first hV := ((GoT.call _ R' _).trans (.of_go ((hl_hold d R').w.pair.first hV))).cast rfl (by omega)
  second_zv q' :=
    (((GoT.call _ R' _).trans (.of_go ((((Go.trans (fun r => hl_second d R' (S ⬝ q') r) (hRz q')).trans
      (fun r => again o u (S ⬝ q') r)).trans (ho (zv q')))))).trans (hq.second_zv q')).cast (by omega) (by omega)
  second_wp X :=
    (((GoT.call _ R' _).trans (.of_go ((((hl_wp d R' X).trans (hRw X)).trans (vk_wp o u X)).trans
      (ho (wp_lin X))))).trans (hq.second_wp X)).cast (by omega) (by omega)

theorem a1K_rule (R' : Term) : Go 2 (A1K ⬝ R') (F1 ⬝ (K ⬝ R')) :=
  go_of ⟨[_], .of_runH rfl⟩

/-- One decrement: the calls of one picker visit and one trip. -/
theorem dec_step {m f s_z s_w c cf w wf : Nat} {y q : Term}
    (hy : Ln (ba S C_zero) w wf y) (hq : Pair2T (tx m) ZK f s_z s_w c cf (mu y) q) :
    ∃ q' n, Pair2T (tx m) ZK 10 (78 + s_z) (84 + s_w) c 0 y q' ∧
      GoT (tx m) (cf + c) n (ZK ⬝ zv q) (ZK ⬝ zv q') := by
  obtain ⟨o, hzv, ho⟩ := tb_new_zv A1K q
  have hstore : ∃ u, Go (62 + w + wf) (mu y ⬝ vk qf o)
      (vk qf o ⬝ nn u ⬝ (fm y ⬝ nn u ⬝ (vk qf o ⬝ nn u))) := by
    obtain ⟨u, r', _, hst⟩ := letter_store hy (vk qf o) []
    exact ⟨u, go_of ⟨r', hst⟩⟩
  obtain ⟨u, hst⟩ := hstore
  exact ⟨nw_o o y u, _, hq.nw_o ho, ((((GoT.of_go hzv).trans (hq.first (pk_vb _ : Pk 4 (vk qf o)))).trans
    (.of_go ((hst.trans (back_o o y u)).trans (ho (zv (nw_o o y u)))))).trans
    (hq.second_zv (nw_o o y u))).cast (by omega) rfl⟩

/-- `k` decrements: the calls, with the calls a picker would still make on the pair reached, are `cf + k c`. -/
theorem dec_steps (m : Nat) : ∀ (k : Nat) {f s_z s_w c cf : Nat} {q : Term},
    Pair2T (tx m) ZK f s_z s_w c cf (mus (ba S C_zero) k) q →
    ∃ q' f' s_z' s_w' cf' e n, e + cf' = cf + k * c ∧ Pair2T (tx m) ZK f' s_z' s_w' c cf' (ba S C_zero) q' ∧
      GoT (tx m) e n (ZK ⬝ zv q) (ZK ⬝ zv q')
  | 0, f, s_z, s_w, c, cf, q, hq => ⟨q, f, s_z, s_w, cf, 0, 0, by omega, hq, .of_go (Go.refl _)⟩
  | k + 1, _, _, _, c, cf, _, hq => by
    obtain ⟨q₁, n₁, hq₁, h1⟩ := dec_step (nu_mus (ba S C_zero) k).ln hq
    obtain ⟨q', f', s_z', s_w', cf', e, n, he, hq', h2⟩ := dec_steps m k hq₁
    exact ⟨q', f', s_z', s_w', cf', cf + c + e, _, by rw [Nat.succ_mul]; omega, hq', h1.trans h2⟩

/-- Zero and reload: one picker visit, the zero visitor's trip, and the first trip of the new pass. -/
theorem zero_reload {m f s_z s_w c cf : Nat} {q : Term}
    (hq : Pair2T (tx m) ZK f s_z s_w c cf (ba S C_zero) q) :
    ∃ q' n, Pair2T (tx m) ZK 5 (82 + s_z) (86 + s_w) (c + 1) 1 (D m) q' ∧
      GoT (tx m) (cf + c + (c + 1)) n (ZK ⬝ zv q) (ZK ⬝ zv q') := by
  obtain ⟨o, hzv, ho⟩ := tb_new_zv A1K q
  let V := vk qf o
  let u := J C_zero ⬝ V
  let R := V ⬝ nn u
  have h2 : Go 10 (ba S C_zero ⬝ V) (V ⬝ nn u ⬝ (C_zero ⬝ nn u ⬝ R)) :=
    fun r => SameCopy.base_rule S C_zero V r
  have h3 : Go 12 (V ⬝ nn u ⬝ (C_zero ⬝ nn u ⬝ R)) (C_zero ⬝ nn u ⬝ R) :=
    fun r => EndOfPass.at_base qf o C_zero u R r
  have h4 : Go 70 (C_zero ⬝ nn u ⬝ R) (R ⬝ wp_lin R) := c_zero_rule u R
  have h5 : Go 69 (R ⬝ wp_lin R) (q ⬝ wp_lin R) := (vk_wp o u R).trans (ho (wp_lin R))
  obtain ⟨R', h7, hRz, hRw⟩ := tb_new_wp A1K R
  have h9 : Go 16 (F1 ⬝ (K ⬝ R')) (K ⬝ R' ⬝ zv (K ⬝ R')) := fun r => ReusedLoop.start (K ⬝ R') r
  have hq' : Pair2T (tx m) ZK 5 (82 + s_z) (86 + s_w) (c + 1) 1 (D m) (K ⬝ R') := hq.reload ho hRz hRw
  exact ⟨K ⬝ R', _, hq', ((((((GoT.of_go hzv).trans (hq.first (pk_vb _ : Pk 4 V))).trans
    (.of_go (((h2.trans h3).trans h4).trans h5))).trans (hq.second_wp R)).trans
    (.of_go ((h7.trans (a1K_rule R')).trans h9))).trans (hq'.second_zv (K ⬝ R'))).cast (by omega) rfl⟩

/-- **One pass**: from the first loop visitor of a pass at the dispatcher to that of the next, `(m + 2) c + 2`
calls, and the next pass has one call more a trip. -/
theorem pass (m : Nat) {f s_z s_w c : Nat} {q : Term}
    (hq : Pair2T (tx m) ZK f s_z s_w c 1 (D m) q) :
    ∃ q' s_z' s_w' n, Pair2T (tx m) ZK 5 s_z' s_w' (c + 1) 1 (D m) q' ∧
      GoT (tx m) ((m + 2) * c + 2) n (ZK ⬝ zv q) (ZK ⬝ zv q') := by
  obtain ⟨q₁, _, _, _, cf', e, n₁, he, hq₁, h1⟩ := dec_steps m m hq
  obtain ⟨q', n₂, hq', h2⟩ := zero_reload hq₁
  refine ⟨q', _, _, _, hq', (h1.trans h2).cast ?_ rfl⟩
  have : (m + 2) * c = m * c + 2 * c := Nat.add_mul m 2 c
  omega

/-- The calls up to the first loop visitor of pass `k` at the dispatcher. -/
def tot (m : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => tot m k + (m + 2) * (k + 1) + 2
theorem tot_closed (m : Nat) : ∀ k, 2 * tot m k = (m + 2) * (k * (k + 1)) + 4 * k + 2
  | 0 => by simp [tot]
  | k + 1 => by
    have ih := tot_closed m k
    have e1 : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]; omega
    have e2 : (m + 2) * (k * (k + 1) + 2 * (k + 1)) = (m + 2) * (k * (k + 1)) + 2 * ((m + 2) * (k + 1)) := by
      rw [Nat.mul_add, Nat.mul_left_comm (m + 2) 2 (k + 1)]
    show 2 * (tot m k + (m + 2) * (k + 1) + 2) = (m + 2) * ((k + 1) * (k + 1 + 1)) + 4 * (k + 1) + 2
    rw [e1, e2]; omega

/-- **THE COUNT**: for every `k` the marked run from `startK` comes to the dispatcher on the first loop visitor of
pass `k`, with exactly `tot m k` calls of the mark; the pair on top then has `k + 1` calls a trip. -/
theorem calls (m : Nat) : ∀ k : Nat,
    ∃ q f s_z s_w n r', Pair2T (tx m) ZK f s_z s_w (k + 1) 1 (D m) q ∧
      Tr (tx m) (List.replicate (tot m k) true) n startK (on (ZK ⬝ zv q) r')
  | 0 => by
    have hq0 : Pair2T (tx m) ZK 5 10 8 1 1 (D m) (K ⬝ ZK) := Pair2T.gen0 (D m) ZK
    obtain ⟨r₁, h1⟩ := ReusedLoop.start (K ⬝ ZK) []
    obtain ⟨r₂, h2⟩ := hq0.second_zv (K ⬝ ZK) r₁
    exact ⟨K ⬝ ZK, 5, 10, 8, _, r₂, hq0, h2.pre h1⟩
  | k + 1 => by
    obtain ⟨q, _, _, _, n₁, r₁, hq, h1⟩ := calls m k
    obtain ⟨q', _, _, n₂, hq', h2⟩ := pass m hq
    obtain ⟨r₂, h2'⟩ := h2 r₁
    refine ⟨q', 5, _, _, n₁ + n₂, r₂, hq', ?_⟩
    show Tr (tx m) (List.replicate (tot m k + (m + 2) * (k + 1) + 2) true) (n₁ + n₂) startK (on (ZK ⬝ zv q') r₂)
    rw [Nat.add_assoc, ← rep_add]
    exact h1.trans h2'

/-- **One trip of a loop visitor after `k` reloads: exactly `k + 1` calls.** -/
theorem trip (m k : Nat) : ∃ q s_z, (∃ n r', Tr (tx m) (List.replicate (tot m k) true) n startK (on (ZK ⬝ zv q) r')) ∧
    ∀ q', GoT (tx m) (k + 1) s_z (q ⬝ zv q') (ZK ⬝ zv q') := by
  obtain ⟨q, _, s_z, _, n, r', hq, h⟩ := calls m k
  exact ⟨q, s_z, ⟨n, r', h⟩, hq.second_zv⟩

/-- The countdown, stopped anywhere: after `i` decrements from a pair with `j + i` letters. -/
theorem dec_to (m j : Nat) : ∀ (i : Nat) {f s_z s_w c cf : Nat} {q : Term},
    Pair2T (tx m) ZK f s_z s_w c cf (mus (ba S C_zero) (j + i)) q →
    ∃ q' f' s_z' s_w' cf' e n, e + cf' = cf + i * c ∧ (0 < i → cf' = 0) ∧
      Pair2T (tx m) ZK f' s_z' s_w' c cf' (mus (ba S C_zero) j) q' ∧
      GoT (tx m) e n (ZK ⬝ zv q) (ZK ⬝ zv q')
  | 0, f, s_z, s_w, c, cf, q, hq => ⟨q, f, s_z, s_w, cf, 0, 0, by omega, by omega, hq, .of_go (Go.refl _)⟩
  | i + 1, _, _, _, c, cf, _, hq => by
    obtain ⟨q₁, n₁, hq₁, h1⟩ := dec_step (nu_mus (ba S C_zero) (j + i)).ln hq
    obtain ⟨q', f', s_z', s_w', cf', e, n, he, h0, hq', h2⟩ := dec_to m j i hq₁
    refine ⟨q', f', s_z', s_w', cf', cf + c + e, _, by rw [Nat.succ_mul]; omega, fun _ => ?_, hq', h1.trans h2⟩
    by_cases hi : 0 < i
    · exact h0 hi
    · have : i = 0 := by omega
      subst this; omega
/-- **EVERY trip of pass `k`**: after `i` decrements of pass `k` (store `j + i` letters, `j` left) the marked run is
at the dispatcher on a loop visitor of a pair `q` that still has `k + 1` calls a trip (the `Pair2T` with `k + 1`:
its `second_zv` for loop visitors, its `second_wp` for the zero visitor).  The calls so far are `tot (j+i) k + e`,
`e + cf = 1 + i (k + 1)`, `cf` the calls a picker makes on `q` (one on the generation pair, none after). -/
theorem all_trips (i j k : Nat) : ∃ q f s_z s_w cf e n r', e + cf = 1 + i * (k + 1) ∧ (0 < i → cf = 0) ∧
    Pair2T (tx (j + i)) ZK f s_z s_w (k + 1) cf (mus (ba S C_zero) j) q ∧
    Tr (tx (j + i)) (List.replicate (tot (j + i) k + e) true) n startK (on (ZK ⬝ zv q) r') := by
  obtain ⟨q, _, _, _, _, r, hq, h⟩ := calls (j + i) k
  obtain ⟨q', _, _, _, cf, e, _, he, h0, hq', h2⟩ := dec_to (j + i) j i hq
  obtain ⟨r', h2⟩ := h2 r
  exact ⟨q', _, _, _, cf, e, _, r', he, h0, hq', by rw [← rep_add]; exact h.trans h2⟩

/-! ### The marked run is the run of `Step2Reload.start m` -/
theorem tx_pure (m : Nat) : PureS (tx m) := .app .S (.app (by repeat constructor) (d_pure m))
theorem er_startK (m : Nat) : er (tx m) pt startK = start m := rfl
theorem erase {T : Term} (hT : PureS T) {l n t v} (h : Tr T l n t v) : Hd n (er T pt t) (er T pt v) := by
  induction h with
  | hd h => exact er_hd pt h
  | cC h _ ih =>
    have h1 := er_hd (C := T) pt h
    rw [CounterTransfer.er_on] at h1 ih; rw [er_pure pt hT] at ih; exact h1.trans ih
  | cP h _ ih =>
    have h1 := er_hd (C := T) pt h
    rw [CounterTransfer.er_on] at h1 ih; rw [er_pure pt CounterTransfer.pt_pure] at ih; exact h1.trans ih
/-- **Every marked run from `startK` is the head run of `start m`**, with the text put for the mark. -/
theorem same_run (m : Nat) {l n v} (h : Tr (tx m) l n startK v) : Hd n (start m) (er (tx m) pt v) := by
  have := erase (tx_pure m) h; rwa [er_startK] at this

end Step2Calls
