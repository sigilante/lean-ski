import Ski.ReReadText
import Ski.WriteLaw
import Ski.GrowthWall
open Term HnfS

/-!
# The gate law: a register that stands only where `S` can hold it is never written (UNIV-P4-FEEDBACK §240)

Notes: `notes/UNIV-P4-FEEDBACK.md` §240 (the Poet's law and the hand check of one step).  Tested before proving by a
throw-away `#eval` (not in the library): the countdown (`M = I`, `n = 0..4`, 300 steps) and the re-read (`M = sg`, `d = S S`,
marked and pure, 400 steps) stayed gated and made no new node with a suffix as argument; `UpThenDown`'s start was not gated.

THE LAW IN WORDS.  Let `G` be a set of terms with `G (b c) → G c` (`Closed G`).  `G` is GATED in `t` (`Gate G t`) when in
every node `f X` of `t` with `X ∈ G` the function part `f` is `S` or `S a` (`SArg f`): a member stands only as the FIRST or
SECOND argument of an `S`, as a function part, or as the whole term.  Then:
* (L1) `step_gate`: one head step (`Step`: the `S`, `K` and `I` rules under further arguments) keeps `G` gated.
* (L2) `step_occ`: NO NEW GATE: every node `f X` with `X ∈ G` after the step was a node of the term before (literally, as a
  subterm).  `hd_gate`, `hd_occ`: the same along every head run `Hd`.  `run_gate`, `run_occ`: the same along the marked run
  `Run C`, for a text `C` that is gated; the conclusion there is "a node of the start OR OF THE TEXT" (`unl_gate`, `unl_occ`:
  the call step puts `C` at the head; the mark's arguments are not in `G` because the mark is not `S`).
* `step_gated`, `step_gated_S1`: the same for any narrower set of allowed function parts, e.g. `S a` alone (`S1`, the form first
  asked in §240).
WHAT IS ASSUMED.  Of `G`: `Closed G` and nothing else (used once: in `S a b c → a c (b c)`, `c ∉ G` because `c` is a third
argument, and `b c ∈ G` would give `c ∈ G`).  Of the text: `Gate G C` (for `run_gate`); `tx = S S (S S)` and `sg` are gated for
every `G` (`gate_tx`, `gate_sg`).  Of the start: `Gate G t`.
WHERE THE STATEMENT CHANGED FROM §240.  (1) The allowed places are the FIRST and the second argument of `S`, not the second
alone.  The proof never uses that the first argument `a` of the redex is outside `G`; and the honest instance needs it: the
re-read's bottom is `sg`, a suffix of its register, and `sg` is the first argument of `S` in every layer `S sg ·`.  The narrow
law is also proved (`step_gated_S1`), but it does not hold in the re-read's start (`reread_not_S1`).  (2) The closure is kept
as stated, with no weakening: the instance is the set of ALL right-spine suffixes `RSuf T` of the register `T = mt M n`
(`T`, its argument, the argument of that, …), closed by construction (`rsuf_closed`): `mt M j` for `j ≤ n` and the suffixes of
the bottom `M` (`rsuf_mt_inv`); for `M = sg` these are `sg` and `S`.  So for the re-read the law also says that `S` itself never
stands in a forbidden place.  (3) Along `Run C` the conclusion includes the nodes of the text (`tx` holds `S S`, with `S` in
the instance's `G`).
(L3) INSTANCE.  `start_gate`: `σ (T (S σ T)) l`, `T = mt M n`, is gated by `RSuf T` when `σ` is gated, `M` is gated by its own
suffixes, and every further argument is gated and not itself a suffix.  `countdown_gated` (the start of `countdown2'`),
`reread_gated` (the start of `reread'`, `M = sg`).  `Bot M` (`M` gated by its suffixes, `M ≠ S`, `M ≠ S S`): `bot_I`, `bot_sg`;
`Fit M n e` (gated, not a suffix, no node `S p (mt M j)` in `e`): `fit_I_S` (`d = S`), `fit_sg_SS` (`d = S S`), so the
hypotheses are met.
(L4) COROLLARIES, for every term `v` of the marked run `Run tx` from `K (mt M n (dv K M n)) d r` (`cd_*`; `reread_*` the same
at `M = sg`), and for the pure head run from `tx (mt M n (dv tx M n)) d r` (`pure_*`):
* `cd_occ`: every node `f X` in `v` with `X` a suffix is a node of the start or of `tx`.
* `cd_nodes`, `pure_nodes`, `reread_nodes`: the nodes `S p (mt M j)`, `j ≤ n`, in `v` are only of the start's two kinds: the
  layers (`j < n`, `p = sg`) and the visitor (`j = n`, `p = K`, resp. `tx`).
* (a) `cd_no_new_layer`, `pure_no_new_layer`, `reread_no_new_layer`: `S sg (mt M n)`, the register with one layer more, is in
  no `v`.  (b) `cd_no_new_visitor`, `reread_no_new_visitor`: for `j < n` no `S p (mt M j)` with `p ≠ sg`; in particular no
  `S K (mt M j)`.
* (c) `cd_no_suffix_entry`, `reread_no_suffix_entry`, `pure_no_suffix_entry`: when the mark (resp. `tx`) is at the head of `v`,
  no argument of the head is a suffix.  `cd_head_S` (from `head_S_args`): at an `S` head a suffix is only a first or second
  argument.  (`args_not`: the arguments of a head that is neither `S` nor `S a` are never in a gated `G`.)
* `M ≠ S` and `M ≠ S S` are needed for the wording of (a), (b), not for the law: for `M = S` the layer head `sg = S S S` is itself
  a node `S S (mt S 0)`; for `M = S S` the text `tx = S S (S S)` is a node `S S (mt (S S) 0)`.
(L5) CONSISTENCY: the law does not forbid the existing writes, because their starts are not gated.  `not_gated_of_new`: a run that
makes a node with a `G`-argument found neither in the start nor in the text has an ungated start.
* `UpThenDown`: the made tower's bottom `M` is the SECOND argument of the mark in `K (inp K n) M d` (`upthendown_ungated`);
  `upthendown_writes`: after one call the made layer `S sg I` is there; `upthendown_no_gate`: no closed `G ∋ I` is gated in `K (inp K 1) I S`.
* `ReRead2.increment`: the visitor `V` is the argument of the layer `T`, i.e. the THIRD argument of the layer's redex
  `S sg x V` (`increment_ungated`); `increment_writes` (`S K V` made, `n = 0`, `d = S`); `increment_no_gate`.
* The escape of §238, `e0 = sg (S (K sg)) (S sg)`: `escape_run` (`Run tx 1 9`, `B0 = S S sg (uu K sg)` wrapped by `S sg`),
  `escape_no_gate`: no closed `G ∋ B0` is gated in `e0`; `escape_places`: `S sg` stands as the second argument of `sg` (an
  ENTRY of a call) and `sg` as the argument of the mark, both suffixes of `B0`.
THE ESCAPES (what the law does not cover).  (E1) a register standing in an argument place that is not "first or second of
`S`": the third place of a redex (`UpThenDown`'s `M`, `ReRead2`'s visitor), an entry of a call (the escape's `S sg`), an argument
of the mark; any such start is simply not gated and nothing is said.  (E2) terms that ACT like the tower when fired without
being it: `G` is a set of literal terms, so lazy redexes (e.g. `S (S S) g T`), closures, the visitor's depth (`vs k`), or any
term that reduces to a suffix are not members and are not constrained.  (E3) the further arguments: `Fit` asks that they hold no
node `S p (mt M j)` and no suffix in a forbidden place; nothing is said otherwise.  (E4) "a node of the start or of the text":
copies are allowed; the law counts kinds of nodes, not copies.
WHAT THIS IS NOT.  An exclusion of a CLASS: a literal register in a gated start is never written (no new layer, no new
visitor on it, never an entry).  It is not an impossibility of writing: starts that keep the register in a third place or as an
entry are outside it (L5).  The runs are the marked `Run tx` and the pure `Hd` as defined (`Hd` stops at the first head that is
not `S`); `Step`-level statements hold for every head step.  Nothing about machines or universality.
-/

namespace GateLaw
open MonoRank (Occ)
open ParityStack (Hd)
open ParityReader (hdS hdK)
open SteeredLoop (on)
open SelfStop (Run unl)
open PausedCounter (sg)
open UpThenDown (mt dv inp uu)
open ReReadText (tx)
open TransferLoop (sz)
open GrowthWall (occ_trans)

/-! ## The places -/

/-- The function parts after which an argument is a FIRST or SECOND argument of `S`: `S` and `S a`. -/
inductive SArg : Term → Prop
  | s : SArg S
  | s1 (a : Term) : SArg (S ⬝ a)

/-- **Gated**: in every node `f X` of the term with `G X`, `f` is `S` or `S a`. -/
def Gate (G : Term → Prop) : Term → Prop
  | .app f X => Gate G f ∧ Gate G X ∧ (G X → SArg f)
  | _ => True

/-- The closure property of the law. -/
def Closed (G : Term → Prop) : Prop := ∀ b c, G (b ⬝ c) → G c

/-- The same, for any set `P` of allowed function parts, stated through subterms. -/
def Gated (P G : Term → Prop) (t : Term) : Prop := ∀ f X, Occ (f ⬝ X) t → G X → P f

theorem occ_app {s f x : Term} (h : Occ s (f ⬝ x)) : s = f ⬝ x ∨ Occ s f ∨ Occ s x := by
  cases h with
  | refl => exact .inl rfl
  | left h => exact .inr (.inl h)
  | right h => exact .inr (.inr h)

theorem occ_atom {s : Term} : ∀ {t : Term}, Occ s t → (∀ f x, t ≠ f ⬝ x) → s = t
  | _, .refl, _ => rfl
  | _, .left _, h => (h _ _ rfl).elim
  | _, .right _, h => (h _ _ rfl).elim

theorem gate_iff {G : Term → Prop} : ∀ {t : Term}, Gate G t ↔ Gated SArg G t
  | .app f x => by
    constructor
    · intro ⟨gf, gx, h⟩ g X ho hX
      rcases occ_app ho with e | o | o
      · cases e; exact h hX
      · exact (gate_iff.mp gf) g X o hX
      · exact (gate_iff.mp gx) g X o hX
    · intro h
      exact ⟨gate_iff.mpr fun g X o => h g X (.left o), gate_iff.mpr fun g X o => h g X (.right o), h f x .refl⟩
  | .S => ⟨fun _ g X o => (nomatch occ_atom o (fun _ _ e => nomatch e)), fun _ => trivial⟩
  | .K => ⟨fun _ g X o => (nomatch occ_atom o (fun _ _ e => nomatch e)), fun _ => trivial⟩
  | .I => ⟨fun _ g X o => (nomatch occ_atom o (fun _ _ e => nomatch e)), fun _ => trivial⟩

/-- A function part `S` or `S a` makes no head step. -/
theorem sarg_no_step {f f' : Term} (h : SArg f) (hs : Step f f') : False := by
  cases h with
  | s => cases hs
  | s1 a => cases hs with | left _ h' => cases h'

theorem not_sarg3 (a b : Term) : ¬ SArg (S ⬝ a ⬝ b) := fun h => nomatch h

/-! ## THE LAW, one head step -/

section
variable {G : Term → Prop}

/-- **(L1) One head step keeps `G` gated** (every head step: `S`, `K`, `I`, under further arguments). -/
theorem step_gate (hG : Closed G) {t u : Term} (h : Step t u) : Gate G t → Gate G u := by
  induction h with
  | S a b c =>
    intro ⟨⟨⟨_, ga, _⟩, gb, _⟩, gc, hc⟩
    have nc : ¬ G c := fun e => not_sarg3 a b (hc e)
    exact ⟨⟨ga, gc, fun e => (nc e).elim⟩, ⟨gb, gc, fun e => (nc e).elim⟩, fun e => (nc (hG _ _ e)).elim⟩
  | K x y => intro g; exact g.1.2.1
  | I x => intro g; exact g.2.1
  | left x hf ih =>
    intro ⟨gf, gx, h⟩
    exact ⟨ih gf, gx, fun e => (sarg_no_step (h e) hf).elim⟩

/-- **(L2) No new gate.**  Every node `f X` with `G X` after a head step is a node of the term before. -/
theorem step_occ (hG : Closed G) {t u : Term} (h : Step t u) (ht : Gate G t) {f X : Term} :
    Occ (f ⬝ X) u → G X → Occ (f ⬝ X) t := by
  induction h with
  | S a b c =>
    obtain ⟨⟨⟨_, _, _⟩, _, _⟩, _, hc⟩ := ht
    have nc : ¬ G c := fun e => not_sarg3 a b (hc e)
    intro ho hX
    rcases occ_app ho with e | o | o
    · cases e; exact (nc (hG _ _ hX)).elim
    · rcases occ_app o with e | o | o
      · cases e; exact (nc hX).elim
      · exact .left (.left (.right o))
      · exact .right o
    · rcases occ_app o with e | o | o
      · cases e; exact (nc hX).elim
      · exact .left (.right o)
      · exact .right o
  | K x y => intro ho _; exact .left (.right ho)
  | I x => intro ho _; exact .right ho
  | left x hf ih =>
    obtain ⟨gf, _, h⟩ := ht
    intro ho hX
    rcases occ_app ho with e | o | o
    · cases e; exact (sarg_no_step (h hX) hf).elim
    · exact .left (ih gf o hX)
    · exact .right o

/-- The law for any narrower set of places `P` (e.g. "second argument of `S`" alone): kept by every head step. -/
theorem step_gated {P : Term → Prop} (hP : ∀ f, P f → SArg f) (hG : Closed G) {t u : Term} (h : Step t u)
    (ht : Gated P G t) : Gated P G u := fun f X o hX =>
  ht f X (step_occ hG h (gate_iff.mpr fun f X o hX => hP f (ht f X o hX)) o hX) hX

/-! ## Along head runs, and along the marked run -/

theorem hd_gate (hG : Closed G) {n : Nat} {t v : Term} (h : Hd n t v) : Gate G t → Gate G v := by
  induction h with
  | refl _ => exact id
  | step hs _ _ ih => exact fun g => ih (step_gate hG (step?_sound hs) g)

/-- **(L2) along a head run.** -/
theorem hd_occ (hG : Closed G) {n : Nat} {t v : Term} (h : Hd n t v) (ht : Gate G t) {f X : Term} :
    Occ (f ⬝ X) v → G X → Occ (f ⬝ X) t := by
  induction h with
  | refl _ => exact fun o _ => o
  | step hs _ _ ih =>
    exact fun o hX => step_occ hG (step?_sound hs) ht (ih (step_gate hG (step?_sound hs) ht) o hX) hX

theorem sarg_unl (C : Term) {f : Term} (h : SArg f) : unl C f = f := by
  cases h with
  | s => rfl
  | s1 a => rfl

/-- The call step (the mark at the head replaced by the text `C`) keeps `G` gated if `C` is gated. -/
theorem unl_gate {C : Term} (hC : Gate G C) : ∀ {v : Term}, Gate G v → Gate G (unl C v)
  | .K, _ => hC
  | .S, g => g
  | .I, g => g
  | .app f x, ⟨gf, gx, h⟩ => ⟨unl_gate hC gf, gx, fun e => by rw [sarg_unl C (h e)]; exact h e⟩

/-- A node with a `G`-argument after the call step is a node of the term before or of the text. -/
theorem unl_occ {C : Term} {f X : Term} : ∀ {v : Term}, Gate G v → Occ (f ⬝ X) (unl C v) → G X →
    Occ (f ⬝ X) v ∨ Occ (f ⬝ X) C
  | .K, _, o, _ => .inr o
  | .S, _, o, _ => .inl o
  | .I, _, o, _ => .inl o
  | .app g x, ⟨gg, _, h⟩, o, hX => by
    rcases occ_app o with e | o | o
    · cases e
      have e2 := sarg_unl C (h hX)
      exact .inl (by rw [e2]; exact .refl)
    · exact (unl_occ gg o hX).imp .left id
    · exact .inl (.right o)

theorem run_gate (hG : Closed G) {C : Term} (hC : Gate G C) {q n : Nat} {t v : Term} (h : Run C q n t v) :
    Gate G t → Gate G v := by
  induction h with
  | hd h => exact hd_gate hG h
  | call h _ _ ih => exact fun g => ih (unl_gate hC (hd_gate hG h g))

/-- **(L2) along the marked run**: every node `f X` with `G X` in a term of the run is a node of the start or of the text. -/
theorem run_occ (hG : Closed G) {C : Term} (hC : Gate G C) {q n : Nat} {t v : Term} (h : Run C q n t v) (ht : Gate G t)
    {f X : Term} : Occ (f ⬝ X) v → G X → Occ (f ⬝ X) t ∨ Occ (f ⬝ X) C := by
  induction h with
  | hd h => exact fun o hX => .inl (hd_occ hG h ht o hX)
  | call h _ _ ih =>
    intro o hX
    have g1 := hd_gate hG h ht
    rcases ih (unl_gate hC g1) o hX with o | o
    · rcases unl_occ g1 o hX with o | o
      · exact .inl (hd_occ hG h ht o hX)
      · exact .inr o
    · exact .inr o
end

/-! ## The instance: the right-spine suffixes of a register -/

/-- `X` is reached from `T` by taking argument parts: `T`, the argument of `T`, the argument of that, … -/
inductive RSuf (T : Term) : Term → Prop
  | refl : RSuf T T
  | right {b c : Term} : RSuf T (b ⬝ c) → RSuf T c

/-- The suffixes of any term are closed: no hypothesis is needed. -/
theorem rsuf_closed (T : Term) : Closed (RSuf T) := fun _ _ h => .right h

theorem rsuf_sz {T X : Term} (h : RSuf T X) : sz X ≤ sz T := by
  induction h with
  | refl => exact Nat.le_refl _
  | @right b c _ ih => exact Nat.le_trans (show sz c ≤ sz b + sz c from Nat.le_add_left _ _) ih

theorem rsuf_big {T X : Term} (h : sz T < sz X) : ¬ RSuf T X := fun r => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h (rsuf_sz r))

theorem rsuf_cons {c X : Term} (b : Term) (h : RSuf c X) : RSuf (b ⬝ c) X := by
  induction h with
  | refl => exact .right .refl
  | right _ ih => exact .right ih

theorem rsuf_M {M X : Term} (h : RSuf M X) : ∀ n, RSuf (mt M n) X
  | 0 => h
  | n + 1 => rsuf_cons _ (rsuf_M h n)

/-- `mt M j` is a suffix of `mt M n` for `j ≤ n`. -/
theorem rsuf_mt (M : Term) {j : Nat} : ∀ {n : Nat}, j ≤ n → RSuf (mt M n) (mt M j)
  | 0, h => by rw [Nat.le_zero.mp h]; exact .refl
  | n + 1, h => by
    rcases Nat.eq_or_lt_of_le h with e | h
    · rw [e]; exact .refl
    · exact rsuf_cons _ (rsuf_mt M (Nat.le_of_lt_succ h))

/-- The suffixes of the tower: `mt M j` for `j ≤ n`, and the suffixes of the bottom. -/
theorem rsuf_mt_inv {M X : Term} {n : Nat} (h : RSuf (mt M n) X) : (∃ j, j ≤ n ∧ X = mt M j) ∨ RSuf M X := by
  induction h with
  | refl => exact .inl ⟨n, Nat.le_refl _, rfl⟩
  | @right b c _ ih =>
    rcases ih with ⟨j, hj, e⟩ | h'
    · cases j with
      | zero =>
        have e' : b ⬝ c = M := e
        exact .inr (.right (by rw [e']; exact .refl))
      | succ j =>
        have e' : b ⬝ c = S ⬝ sg ⬝ mt M j := e
        exact .inl ⟨j, Nat.le_of_succ_le hj, (Term.app.inj e').2⟩
    · exact .inr (.right h')

theorem occ_sz {s t : Term} (h : Occ s t) : sz s ≤ sz t := by
  induction h with
  | refl => exact Nat.le_refl _
  | @left f g _ ih => exact Nat.le_trans ih (Nat.le_add_right (sz f) (sz g))
  | @right f g _ ih => exact Nat.le_trans ih (Nat.le_add_left (sz g) (sz f))

theorem sz_mt (M : Term) (j : Nat) : sz (mt M j) = 4 * j + sz M := UpThenDown.mt_size M j

theorem mt_inj {M : Term} {i j : Nat} (e : mt M i = mt M j) : i = j := by
  have := congrArg sz e
  rw [sz_mt, sz_mt] at this
  omega

/-! ## Gated terms -/

section
variable {G : Term → Prop}

theorem gate_sg (G : Term → Prop) : Gate G sg := ⟨⟨trivial, trivial, fun _ => .s⟩, trivial, fun _ => .s1 S⟩
theorem gate_tx (G : Term → Prop) : Gate G tx := ⟨⟨trivial, trivial, fun _ => .s⟩, ⟨trivial, trivial, fun _ => .s⟩, fun _ => .s1 S⟩

/-- A tower is gated, for every `G`, when its bottom is: every node of a layer `S sg ·` has `S` or `S sg` as function part. -/
theorem gate_mt {M : Term} (hM : Gate G M) : ∀ j, Gate G (mt M j)
  | 0 => hM
  | j + 1 => ⟨⟨trivial, gate_sg G, fun _ => .s⟩, gate_mt hM j, fun _ => .s1 sg⟩

theorem gate_sub {G' : Term → Prop} {t : Term} (h : Gate G t) (hs : ∀ X, Occ X t → G' X → G X) : Gate G' t :=
  gate_iff.mpr fun f X o hX => gate_iff.mp h f X o (hs X (occ_trans (.right .refl) o) hX)

theorem gate_on {h : Term} (gh : Gate G h) : ∀ {l : List Term}, (∀ e ∈ l, Gate G e ∧ ¬ G e) → Gate G (on h l)
  | [], _ => gh
  | a :: l, hl =>
    have ha := hl a (List.mem_cons_self ..)
    gate_on (h := h ⬝ a) (l := l) ⟨gh, ha.1, fun e => (ha.2 e).elim⟩ fun e he => hl e (List.mem_cons_of_mem _ he)

theorem gate_front : ∀ (l : List Term) {t : Term}, Gate G (on t l) → Gate G t
  | [], _, g => g
  | a :: l, t, g => (gate_front l (t := t ⬝ a) g).1

/-- **The arguments of a head that is neither `S` nor `S a`** (e.g. the mark, the text, or `S a b`) are not in `G`. -/
theorem args_not : ∀ (l : List Term) {h : Term}, h ≠ S → ¬ SArg h → Gate G (on h l) → ∀ e ∈ l, ¬ G e
  | [], _, _, _, _, e, he => nomatch he
  | a :: l, h, h1, h2, g, e, he => by
    have g' : Gate G (h ⬝ a) := gate_front l g
    rcases List.mem_cons.1 he with rfl | he
    · exact fun ge => h2 (g'.2.2 ge)
    · refine args_not l (h := h ⬝ a) (fun e => Term.noConfusion e) (fun hs => ?_) g e he
      cases hs with | s1 _ => ?_
      exact h1 rfl

/-- **A member of `G` at the head spine is only a first or second argument of `S`**: never a third or later one. -/
theorem head_S_args {a b c : Term} {l : List Term} (g : Gate G (on (S ⬝ a ⬝ b ⬝ c) l)) : ¬ G c ∧ ∀ e ∈ l, ¬ G e := by
  have h := args_not (G := G) (c :: l) (h := S ⬝ a ⬝ b) (fun e => nomatch e) (not_sarg3 a b) g
  exact ⟨h c (List.mem_cons_self ..), fun e he => h e (List.mem_cons_of_mem _ he)⟩
end

/-! ## The starts are gated -/

/-- The bottom `M` is gated by its own suffixes; then it is gated by the suffixes of the whole tower. -/
theorem gate_M {M : Term} (hM : Gate (RSuf M) M) (n : Nat) : Gate (RSuf (mt M n)) M := by
  refine gate_sub hM fun X o hX => ?_
  rcases rsuf_mt_inv hX with ⟨j, _, rfl⟩ | h
  · cases j with
    | zero => exact .refl
    | succ j =>
      have h1 := occ_sz o
      rw [sz_mt] at h1
      exact absurd h1 (by omega)
  · exact h

/-- **(L3) THE READ STARTS ARE GATED** by the suffixes of their register `T = mt M n`: `σ (T (S σ T))` on further arguments,
for `σ` gated, `M` gated by its own suffixes, and further arguments that are gated and not themselves suffixes. -/
theorem start_gate {σ M : Term} {n : Nat} (hσ : Gate (RSuf (mt M n)) σ) (hM : Gate (RSuf M) M) {l : List Term}
    (hl : ∀ e ∈ l, Gate (RSuf (mt M n)) e ∧ ¬ RSuf (mt M n) e) :
    Gate (RSuf (mt M n)) (on (σ ⬝ (mt M n ⬝ (S ⬝ σ ⬝ mt M n))) l) := by
  have gT := gate_mt (gate_M hM n) n
  have hV : ¬ RSuf (mt M n) (S ⬝ σ ⬝ mt M n) := rsuf_big (show sz (mt M n) < 1 + sz σ + sz (mt M n) by
    have := TransferLoop.sz_pos σ; omega)
  have hTV : ¬ RSuf (mt M n) (mt M n ⬝ (S ⬝ σ ⬝ mt M n)) := rsuf_big (show sz (mt M n) < sz (mt M n) + (1 + sz σ + sz (mt M n)) by
    omega)
  exact gate_on (h := σ ⬝ (mt M n ⬝ (S ⬝ σ ⬝ mt M n))) ⟨hσ, ⟨gT, ⟨⟨trivial, hσ, fun _ => .s⟩, gT, fun _ => .s1 σ⟩, fun e => (hV e).elim⟩, fun e => (hTV e).elim⟩ hl

/-! ## (L4) What the law says about the read runs -/

theorem occ_S {s : Term} (o : Occ s S) : s = S := occ_atom o (fun _ _ e => nomatch e)
theorem occ_K {s : Term} (o : Occ s K) : s = K := occ_atom o (fun _ _ e => nomatch e)

theorem rsuf_app_inv {b c X : Term} (h : RSuf (b ⬝ c) X) : X = b ⬝ c ∨ RSuf c X := by
  induction h with
  | refl => exact .inl rfl
  | right _ ih =>
    rcases ih with e | h
    · cases e; exact .inr .refl
    · exact .inr (.right h)

theorem rsuf_atom {A X : Term} (hA : ∀ f x, A ≠ f ⬝ x) (h : RSuf A X) : X = A := by
  induction h with
  | refl => rfl
  | right _ ih => exact (hA _ _ ih.symm).elim

theorem mt_ne_S {M : Term} (hM : M ≠ S) : ∀ j, mt M j ≠ S
  | 0 => hM
  | _ + 1 => fun e => nomatch e

theorem mt_ne_SS {M : Term} (hM : M ≠ S ⬝ S) : ∀ j, mt M j ≠ S ⬝ S
  | 0 => hM
  | _ + 1 => fun e => nomatch e

theorem not_in_SS {p x : Term} (o : Occ (S ⬝ p ⬝ x) (S ⬝ S)) : False := by
  rcases occ_app o with e | o | o
  · exact nomatch e
  · exact nomatch occ_S o
  · exact nomatch occ_S o

theorem sg_nodes {M p : Term} (hM : M ≠ S) {j : Nat} (o : Occ (S ⬝ p ⬝ mt M j) sg) : False := by
  rcases occ_app o with e | o | o
  · exact mt_ne_S hM j (Term.app.inj e).2
  · exact not_in_SS o
  · exact nomatch occ_S o

/-- The text holds no node `S p (mt M j)` unless `M = S S`. -/
theorem tx_nodes {M p : Term} (hM : M ≠ S ⬝ S) {j : Nat} (o : Occ (S ⬝ p ⬝ mt M j) tx) : False := by
  rcases occ_app o with e | o | o
  · exact mt_ne_SS hM j (Term.app.inj e).2
  · exact not_in_SS o
  · exact not_in_SS o

/-- In a tower the nodes `S p (mt M j)` are its layers: `p = sg`, `j < n`. -/
theorem occ_layer {M p : Term} (hM : M ≠ S) {j : Nat} : ∀ {n : Nat}, Occ (S ⬝ p ⬝ mt M j) (mt M n) → j < n ∧ p = sg
  | 0, o => by
    have h1 := occ_sz o
    change 1 + sz p + sz (mt M j) ≤ sz M at h1
    rw [sz_mt] at h1
    have := TransferLoop.sz_pos p
    exact absurd h1 (by omega)
  | n + 1, o => by
    rcases occ_app o with e | o | o
    · have e1 := Term.app.inj e
      exact ⟨Nat.lt_succ_of_le (Nat.le_of_eq (mt_inj e1.2)), (Term.app.inj e1.1).2⟩
    · rcases occ_app o with e | o | o
      · exact nomatch (Term.app.inj e).1
      · exact nomatch occ_S o
      · exact (sg_nodes hM o).elim
    · exact (occ_layer hM o).imp Nat.lt_succ_of_lt id

/-- The nodes `S p (mt M j)`, `j ≤ n`, of a read start `σ (T (S σ T)) l`, `T = mt M n`: the layers and the visitor. -/
theorem start_nodes {σ M p : Term} {n j : Nat} (hM : M ≠ S) (hσ : ∀ p j, ¬ Occ (S ⬝ p ⬝ mt M j) σ) {l : List Term}
    (hl : ∀ e ∈ l, ¬ RSuf (mt M n) e ∧ ∀ p j, ¬ Occ (S ⬝ p ⬝ mt M j) e) (hj : j ≤ n)
    (o : Occ (S ⬝ p ⬝ mt M j) (on (σ ⬝ (mt M n ⬝ (S ⬝ σ ⬝ mt M n))) l)) : (j < n ∧ p = sg) ∨ (j = n ∧ p = σ) := by
  have szj : sz (mt M j) ≤ sz (mt M n) := by rw [sz_mt, sz_mt]; omega
  have hσp := TransferLoop.sz_pos σ
  rcases GrowthWall.occ_on l o with o | ⟨e, he, o⟩ | ⟨l1, l2, e, rfl, e2⟩
  · rcases occ_app o with e | o | o
    · have e1 := congrArg sz (Term.app.inj e).2
      change sz (mt M j) = sz (mt M n) + (1 + sz σ + sz (mt M n)) at e1
      rw [sz_mt] at e1 szj
      exact absurd e1 (by omega)
    · exact (hσ _ _ o).elim
    · rcases occ_app o with e | o | o
      · have e1 := congrArg sz (Term.app.inj e).2
        change sz (mt M j) = 1 + sz σ + sz (mt M n) at e1
        exact absurd e1 (by omega)
      · exact .inl (occ_layer hM o)
      · rcases occ_app o with e | o | o
        · have e1 := Term.app.inj e
          exact .inr ⟨mt_inj e1.2, (Term.app.inj e1.1).2⟩
        · rcases occ_app o with e | o | o
          · exact nomatch (Term.app.inj e).1
          · exact nomatch occ_S o
          · exact (hσ _ _ o).elim
        · exact .inl (occ_layer hM o)
  · exact ((hl e he).2 _ _ o).elim
  · have e3 : mt M j = e := (Term.app.inj e2).2
    exact ((hl e (List.mem_append_right _ (List.mem_cons_self ..))).1 (e3 ▸ rsuf_mt M hj)).elim

/-- What is asked of the bottom `M`: gated by its own suffixes, neither `S` nor `S S`. -/
def Bot (M : Term) : Prop := Gate (RSuf M) M ∧ M ≠ S ∧ M ≠ S ⬝ S

/-- What is asked of a further argument `e` of the start: gated, not itself a suffix, no node `S p (mt M j)` in it. -/
def Fit (M : Term) (n : Nat) (e : Term) : Prop :=
  Gate (RSuf (mt M n)) e ∧ ¬ RSuf (mt M n) e ∧ ∀ p j, ¬ Occ (S ⬝ p ⬝ mt M j) e

theorem bot_I : Bot I := ⟨trivial, ⟨(fun e => nomatch e), (fun e => nomatch e)⟩⟩
theorem bot_sg : Bot sg := ⟨gate_sg _, ⟨(fun e => nomatch e), (fun e => nomatch e)⟩⟩

theorem fit_I_S (n : Nat) : Fit I n S := by
  refine ⟨trivial, fun h => ?_, fun p j o => nomatch occ_S o⟩
  rcases rsuf_mt_inv h with ⟨j, _, e⟩ | h
  · exact mt_ne_S (M := I) (fun e => nomatch e) j e.symm
  · exact nomatch rsuf_atom (A := I) (fun _ _ e => nomatch e) h

theorem fit_sg_SS (n : Nat) : Fit sg n (S ⬝ S) := by
  refine ⟨⟨trivial, trivial, fun _ => .s⟩, fun h => ?_, fun p j o => not_in_SS o⟩
  rcases rsuf_mt_inv h with ⟨j, _, e⟩ | h
  · exact mt_ne_SS (M := sg) (fun e => nomatch e) j e.symm
  · rcases rsuf_app_inv h with e | h
    · exact nomatch e
    · exact nomatch rsuf_atom (A := S) (fun _ _ e => nomatch e) h

section
variable {M d : Term} {n : Nat} (hM : Bot M) {r : List Term} (hd : ∀ e ∈ d :: r, Fit M n e)
include hM hd

theorem cd_gate (σ : Term) (hσ : Gate (RSuf (mt M n)) σ) : Gate (RSuf (mt M n)) (on (σ ⬝ (mt M n ⬝ dv σ M n) ⬝ d) r) :=
  start_gate (l := d :: r) hσ hM.1 fun e he => ⟨(hd e he).1, (hd e he).2.1⟩

/-- **(L4) Every node with a suffix as argument**, in every term of the marked run (text `tx`) of the countdown start, is a
node of the start or of the text. -/
theorem cd_occ {q m : Nat} {v : Term} (h : Run tx q m (on (K ⬝ (mt M n ⬝ dv K M n) ⬝ d) r) v) {f X : Term}
    (o : Occ (f ⬝ X) v) (hX : RSuf (mt M n) X) :
    Occ (f ⬝ X) (on (K ⬝ (mt M n ⬝ dv K M n) ⬝ d) r) ∨ Occ (f ⬝ X) tx :=
  run_occ (rsuf_closed _) (gate_tx _) h (cd_gate hM hd K trivial) o hX

/-- **(L4 a, b) THE NODES `S p (mt M j)`, `j ≤ n`**, in every term of the marked run: the start's layers (`j < n`, `p = sg`)
and the start's visitor (`j = n`, `p = K`).  Nothing else. -/
theorem cd_nodes {q m : Nat} {v : Term} (h : Run tx q m (on (K ⬝ (mt M n ⬝ dv K M n) ⬝ d) r) v) {p : Term} {j : Nat}
    (hj : j ≤ n) (o : Occ (S ⬝ p ⬝ mt M j) v) : (j < n ∧ p = sg) ∨ (j = n ∧ p = K) := by
  rcases cd_occ hM hd h o (rsuf_mt M hj) with o | o
  · exact start_nodes (l := d :: r) hM.2.1 (fun _ _ o => nomatch occ_K o)
      (fun e he => ⟨(hd e he).2.1, (hd e he).2.2⟩) hj o
  · exact (tx_nodes hM.2.2 o).elim

/-- **(L4 a) NO NEW LAYER**: the register with one layer more, `S sg (mt M n)`, is in no term of the marked run. -/
theorem cd_no_new_layer {q m : Nat} {v : Term} (h : Run tx q m (on (K ⬝ (mt M n ⬝ dv K M n) ⬝ d) r) v) :
    ¬ Occ (S ⬝ sg ⬝ mt M n) v := fun o => by
  rcases cd_nodes hM hd h (Nat.le_refl n) o with ⟨h1, _⟩ | ⟨_, e⟩
  · exact Nat.lt_irrefl n h1
  · exact nomatch e

/-- **(L4 b) NO NEW VISITOR ON A SHORTER REGISTER**: for `j < n`, a node `S p (mt M j)` in the run is a layer, `p = sg`;
in particular `S K (mt M j)` is in no term of the run. -/
theorem cd_no_new_visitor {q m : Nat} {v : Term} (h : Run tx q m (on (K ⬝ (mt M n ⬝ dv K M n) ⬝ d) r) v) {p : Term} {j : Nat}
    (hj : j < n) (o : Occ (S ⬝ p ⬝ mt M j) v) : p = sg := by
  rcases cd_nodes hM hd h (Nat.le_of_lt hj) o with ⟨_, e⟩ | ⟨e, _⟩
  · exact e
  · exact absurd hj (by rw [e]; exact Nat.lt_irrefl n)

/-- **(L4 c) NO SUFFIX AS AN ENTRY**: whenever the mark is at the head, `K` on `l`, no entry of `l` is a suffix. -/
theorem cd_no_suffix_entry {q m : Nat} {l : List Term} (h : Run tx q m (on (K ⬝ (mt M n ⬝ dv K M n) ⬝ d) r) (on K l)) :
    ∀ e ∈ l, ¬ RSuf (mt M n) e :=
  args_not l (h := K) (fun e => nomatch e) (fun hs => nomatch hs) (run_gate (rsuf_closed _) (gate_tx _) h (cd_gate hM hd K trivial))

/-- **(L4 c, at an `S` head)**: in every term of the run, a suffix at the head spine is only a first or second argument of `S`. -/
theorem cd_head_S {q m : Nat} {a b c : Term} {l : List Term}
    (h : Run tx q m (on (K ⬝ (mt M n ⬝ dv K M n) ⬝ d) r) (on (S ⬝ a ⬝ b ⬝ c) l)) :
    ¬ RSuf (mt M n) c ∧ ∀ e ∈ l, ¬ RSuf (mt M n) e :=
  head_S_args (run_gate (rsuf_closed _) (gate_tx _) h (cd_gate hM hd K trivial))

/-- **The pure run** (`tx` at the head and in the visitor): the nodes `S p (mt M j)`, `j ≤ n`, are the layers and the visitor
`S tx (mt M n)`. -/
theorem pure_nodes {N : Nat} {v : Term} (h : Hd N (on (tx ⬝ (mt M n ⬝ dv tx M n) ⬝ d) r) v) {p : Term} {j : Nat}
    (hj : j ≤ n) (o : Occ (S ⬝ p ⬝ mt M j) v) : (j < n ∧ p = sg) ∨ (j = n ∧ p = tx) :=
  start_nodes (l := d :: r) hM.2.1 (fun _ _ o => tx_nodes hM.2.2 o) (fun e he => ⟨(hd e he).2.1, (hd e he).2.2⟩) hj
    (hd_occ (rsuf_closed _) h (cd_gate hM hd tx (gate_tx _)) o (rsuf_mt M hj))

theorem pure_no_new_layer {N : Nat} {v : Term} (h : Hd N (on (tx ⬝ (mt M n ⬝ dv tx M n) ⬝ d) r) v) :
    ¬ Occ (S ⬝ sg ⬝ mt M n) v := fun o => by
  rcases pure_nodes hM hd h (Nat.le_refl n) o with ⟨h1, _⟩ | ⟨_, e⟩
  · exact Nat.lt_irrefl n h1
  · exact nomatch e

/-- The pure run: whenever `tx` is at the head on `l`, no entry of `l` is a suffix. -/
theorem pure_no_suffix_entry {N : Nat} {l : List Term} (h : Hd N (on (tx ⬝ (mt M n ⬝ dv tx M n) ⬝ d) r) (on tx l)) :
    ∀ e ∈ l, ¬ RSuf (mt M n) e :=
  args_not l (h := tx) (fun e => nomatch e) (fun hs => nomatch hs) (hd_gate (rsuf_closed _) h (cd_gate hM hd tx (gate_tx _)))
end

/-! ## (L3, L4) The two read starts of `ReReadText`, by name -/

open ReRead (vs)

/-- **(L3) The countdown's start** `K (mt M n (dv K M n)) d r` (`countdown2'`) is gated by the suffixes of `mt M n`. -/
theorem countdown_gated {M d : Term} {n : Nat} (hM : Bot M) {r : List Term} (hd : ∀ e ∈ d :: r, Fit M n e) :
    Gate (RSuf (mt M n)) (on (K ⬝ (mt M n ⬝ dv K M n) ⬝ d) r) := cd_gate hM hd K trivial

/-- **(L3) The re-read's start** `K (mt sg n (vs K (mt sg n) 0)) d r` (`reread'`) is gated by the suffixes of `mt sg n`. -/
theorem reread_gated {d : Term} {n : Nat} {r : List Term} (hd : ∀ e ∈ d :: r, Fit sg n e) :
    Gate (RSuf (mt sg n)) (on (K ⬝ (mt sg n ⬝ vs K (mt sg n) 0) ⬝ d) r) := cd_gate bot_sg hd K trivial

/-- **(L4 a, b) for the re-read**: in every term of the marked run, the nodes `S p (mt sg j)`, `j ≤ n`, are the layers and the
visitor `S K (mt sg n)`. -/
theorem reread_nodes {d : Term} {n : Nat} {r : List Term} (hd : ∀ e ∈ d :: r, Fit sg n e) {q m : Nat} {v : Term}
    (h : Run tx q m (on (K ⬝ (mt sg n ⬝ vs K (mt sg n) 0) ⬝ d) r) v) {p : Term} {j : Nat} (hj : j ≤ n)
    (o : Occ (S ⬝ p ⬝ mt sg j) v) : (j < n ∧ p = sg) ∨ (j = n ∧ p = K) := cd_nodes bot_sg hd h hj o

theorem reread_no_new_layer {d : Term} {n : Nat} {r : List Term} (hd : ∀ e ∈ d :: r, Fit sg n e) {q m : Nat} {v : Term}
    (h : Run tx q m (on (K ⬝ (mt sg n ⬝ vs K (mt sg n) 0) ⬝ d) r) v) : ¬ Occ (S ⬝ sg ⬝ mt sg n) v :=
  cd_no_new_layer bot_sg hd h

theorem reread_no_new_visitor {d : Term} {n : Nat} {r : List Term} (hd : ∀ e ∈ d :: r, Fit sg n e) {q m : Nat} {v : Term}
    (h : Run tx q m (on (K ⬝ (mt sg n ⬝ vs K (mt sg n) 0) ⬝ d) r) v) {j : Nat} (hj : j < n) : ¬ Occ (S ⬝ K ⬝ mt sg j) v :=
  fun o => nomatch cd_no_new_visitor bot_sg hd h hj o

theorem reread_no_suffix_entry {d : Term} {n : Nat} {r : List Term} (hd : ∀ e ∈ d :: r, Fit sg n e) {q m : Nat}
    {l : List Term} (h : Run tx q m (on (K ⬝ (mt sg n ⬝ vs K (mt sg n) 0) ⬝ d) r) (on K l)) : ∀ e ∈ l, ¬ RSuf (mt sg n) e :=
  cd_no_suffix_entry bot_sg hd h

/-- The hypotheses are met: `d = S S`, no further argument (re-read); `M = I`, `d = S` (countdown). -/
theorem reread_fit (n : Nat) : ∀ e ∈ [S ⬝ S], Fit sg n e := fun e he => by
  rcases List.mem_singleton.1 he with rfl; exact fit_sg_SS n
theorem countdown_fit (n : Nat) : ∀ e ∈ [S], Fit I n e := fun e he => by
  rcases List.mem_singleton.1 he with rfl; exact fit_I_S n

/-! ## (L5) Consistency: the existing writes are not gated -/

section
variable {G : Term → Prop}

/-- If a run (text `C`, gated) makes a node `f X` with `G X` that is neither in the start nor in the text, the start is not gated. -/
theorem not_gated_of_new (hG : Closed G) {C : Term} (hC : Gate G C) {q m : Nat} {t v f X : Term} (h : Run C q m t v)
    (o : Occ (f ⬝ X) v) (hX : G X) (ht : ¬ Occ (f ⬝ X) t) (hc : ¬ Occ (f ⬝ X) C) : ¬ Gate G t := fun g =>
  (run_occ hG hC h g o hX).elim ht hc
end

open ReReadText (nO_eq_zero_iff)

/-- **`UpThenDown`**: the bottom `M` of the made tower is the SECOND argument of the mark in the start `K (inp K n) M d`: a
forbidden place.  So the suffixes of the made tower are not gated in that start, for every `M`, `n`, `d`. -/
theorem upthendown_ungated (M d : Term) (n : Nat) : ¬ Gate (RSuf (mt M n)) (K ⬝ inp K n ⬝ M ⬝ d) :=
  fun g => nomatch g.1.2.2 (rsuf_M .refl n)

/-- `UpThenDown` writes: after one call and 4 steps from `K (inp K 1) I S` the made layer `S sg I` is there; it is not in the
start. -/
theorem upthendown_writes : ∃ v, Run sg 1 4 (K ⬝ inp K 1 ⬝ I ⬝ S) v ∧ Occ (S ⬝ sg ⬝ I) v ∧ ¬ Occ (S ⬝ sg ⬝ I) (K ⬝ inp K 1 ⬝ I ⬝ S) := by
  obtain ⟨l, h⟩ := UpThenDown.exit_at_up I S (n := 1) (j := 1) (Nat.le_refl 1)
  exact ⟨_, h [], occ_trans (.right .refl) (GrowthWall.occ_base _ _), nO_eq_zero_iff.mp rfl⟩

/-- So, by the law, NO closed `G` containing the bottom `I` is gated in `UpThenDown`'s start `K (inp K 1) I S`. -/
theorem upthendown_no_gate (hG : Closed G) (hI : G I) : ¬ Gate G (K ⬝ inp K 1 ⬝ I ⬝ S) := by
  obtain ⟨v, h, o, ht⟩ := upthendown_writes
  exact not_gated_of_new hG (gate_sg G) h o hI ht (nO_eq_zero_iff.mp rfl)

open ReRead2 (ib cc increment)

theorem mt_ib_not_sarg : ∀ n, ¬ SArg (mt (ib K) n)
  | 0 => fun hs => nomatch hs
  | _ + 1 => fun hs => nomatch hs

/-- **`ReRead2.increment`**: the visitor `V = cc K T 1` is the argument of the layer `T` (the THIRD argument of the layer's
redex `S sg x V`): a forbidden place.  So the suffixes of the visitor are not gated in the increment's start. -/
theorem increment_ungated (n : Nat) (d : Term) :
    ¬ Gate (RSuf (cc K (mt (ib K) n) 1)) (K ⬝ (mt (ib K) n ⬝ cc K (mt (ib K) n) 1) ⬝ d) :=
  fun g => mt_ib_not_sarg n (g.1.2.1.2.2 .refl)

/-- The increment writes: `n = 0`, `d = S`, one call and 6 steps: the wrapped visitor `S K V` is there, not in the start. -/
theorem increment_writes : ∃ v, Run sg 1 6 (K ⬝ (mt (ib K) 0 ⬝ cc K (mt (ib K) 0) 1) ⬝ S) v ∧
    Occ (S ⬝ K ⬝ cc K (mt (ib K) 0) 1) v ∧ ¬ Occ (S ⬝ K ⬝ cc K (mt (ib K) 0) 1) (K ⬝ (mt (ib K) 0 ⬝ cc K (mt (ib K) 0) 1) ⬝ S) := by
  obtain ⟨l, h⟩ := increment 0 S 0
  exact ⟨_, h [], occ_trans (.left (.right .refl)) (GrowthWall.occ_base _ _), nO_eq_zero_iff.mp rfl⟩

theorem increment_no_gate (hG : Closed G) (hV : G (cc K (mt (ib K) 0) 1)) :
    ¬ Gate G (K ⬝ (mt (ib K) 0 ⬝ cc K (mt (ib K) 0) 1) ⬝ S) := by
  obtain ⟨v, h, o, ht⟩ := increment_writes
  exact not_gated_of_new hG (gate_sg G) h o hV ht (nO_eq_zero_iff.mp rfl)

/-! ### The escape of §238 -/

/-- The start of the escape: `sg (S (K sg)) (S sg)`. -/
def e0 : Term := sg ⬝ (S ⬝ (K ⬝ sg)) ⬝ (S ⬝ sg)
/-- The unit made in the run, `uu K sg = S (S (K sg)) (S sg)`, and the accumulator `B0 = S S sg U`. -/
def U0 : Term := uu K sg
def B0 : Term := S ⬝ S ⬝ sg ⬝ U0

/-- One call and 9 steps (text `tx`): the mark at the head on `[sg, S sg B0, …]`: `B0` WRAPPED by `S sg`. -/
theorem escape_run : Run tx 1 9 e0 (K ⬝ sg ⬝ (S ⬝ sg ⬝ B0) ⬝ (B0 ⬝ (S ⬝ sg ⬝ B0)) ⬝ (S ⬝ U0 ⬝ B0) ⬝ (S ⬝ sg ⬝ U0)) :=
  .call (n := 3) (m := 6) (.of_runH rfl) rfl (.hd (.of_runH rfl))

theorem escape_writes : Occ (S ⬝ sg ⬝ B0) (K ⬝ sg ⬝ (S ⬝ sg ⬝ B0) ⬝ (B0 ⬝ (S ⬝ sg ⬝ B0)) ⬝ (S ⬝ U0 ⬝ B0) ⬝ (S ⬝ sg ⬝ U0)) ∧
    ¬ Occ (S ⬝ sg ⬝ B0) e0 ∧ ¬ Occ (S ⬝ sg ⬝ B0) tx :=
  ⟨.left (.left (.left (.right .refl))), nO_eq_zero_iff.mp rfl, nO_eq_zero_iff.mp rfl⟩

/-- **The escape is not gated**, by the law: no closed `G` containing the written content `B0` is gated in `e0`. -/
theorem escape_no_gate (hG : Closed G) (hB : G B0) : ¬ Gate G e0 :=
  not_gated_of_new hG (gate_tx G) escape_run escape_writes.1 hB escape_writes.2.1 escape_writes.2.2

/-- The places, for the least closed `G ∋ B0` (the suffixes of `B0`): `S sg` is the SECOND ARGUMENT OF `sg`, an entry of a call
(the node `sg (S (K sg)) · (S sg)`), and `sg` is the ARGUMENT OF THE MARK (`K sg`); both are suffixes of `B0`. -/
theorem escape_places : RSuf B0 (S ⬝ sg) ∧ RSuf B0 sg ∧ ¬ SArg (sg ⬝ (S ⬝ (K ⬝ sg))) ∧ ¬ SArg K ∧
    ¬ Gate (RSuf B0) e0 :=
  have h1 : RSuf B0 (S ⬝ sg) := .right (.right .refl)
  ⟨h1, .right h1, (fun hs => nomatch hs), (fun hs => nomatch hs), escape_no_gate (rsuf_closed B0) .refl⟩

/-! ## The narrower law: "second argument of `S`" alone -/

/-- The task's place predicate: `f = S a`. -/
def S1 (f : Term) : Prop := ∃ a, f = S ⬝ a

/-- **(L1, as first asked)** gating with `S a` alone as allowed function part is kept by every head step. -/
theorem step_gated_S1 (hG : Closed G) {t u : Term} (h : Step t u) (ht : Gated S1 G t) : Gated S1 G u :=
  step_gated (fun _ ⟨a, e⟩ => e ▸ .s1 a) hG h ht

/-- But it does not hold in the re-read's start for the suffixes of `mt sg n`: the layer head `sg` (= the bottom) is the first
argument of `S` in every layer.  Here `n = 1`. -/
theorem reread_not_S1 (d : Term) : ¬ Gated S1 (RSuf (mt sg 1)) (K ⬝ (mt sg 1 ⬝ vs K (mt sg 1) 0) ⬝ d) := fun g => by
  obtain ⟨a, e⟩ := g S sg (.left (.right (.left (.left .refl)))) (rsuf_M .refl 1)
  exact nomatch e

end GateLaw
