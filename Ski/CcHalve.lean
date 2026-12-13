import Ski.CompactCounter
import Ski.FirstCall
open Term
open SteeredLoop (on)

/-!
# CcHalve: no fixed pure-S caller reads the parity of a compact count whose base it does not control

SCOPE.  For the compact borrow counter of format 1 (`Cc ds W`, places over `S R`), no fixed pure-S caller (a context
with any number of copies of the count and of two continuations) can bring a continuation to the head according to
the parity of the count, if the caller must work for a base `W` it does not control.  The base `T0` (pure S,
endless) or `K` is enough, and the quotient plays no part.  The law behind this (`sealed`): if the count, once at the
head, never brings an inert-headed term to the head (`NoReturn`), then every inert-headed outcome is reached before
the count first comes to the head, and is the same marked term at the same time for every such count (`blind`).  The
hypothesis a design must break is `NoReturn`: the count, once fired, must give control back, which for this counter
means choosing a base that returns to the caller.

CONTEXTS.  `Ctx` is a pure-S context with three holes: the count, the even continuation, the odd continuation.  The
state `G (Y (Q X)) E0 E1` of a pure caller `G` is a filled context (`state_is_fill`, with `pure_Y`, `pure_Q`); the
caller may also hold free copies of the bare count.

THE LAW.  `sealed`: `K` marks the copies of a count `t` with `NoReturn t` in ANY term `m` (the context may contain `I`
and arbitrary terms; only `K` is reserved as the mark).  Every `I`-headed term that the head run of `m[t]` reaches is
the image of the term the run of `m` reaches at the same time: the count was never at the head.  `NoReturn` is
necessary (`sealed_needs_noReturn`, with the count `S I`).  `blind`: with any other count `t₂` in place of `t`, the run
is at the image of the same marked term at the same time.  `NoReturn (Cc ds K)` and `NoReturn (Cc ds T0)` for every
non-empty `ds` (`noReturn_K`, `noReturn_T0`): a compact count at the head runs, through `S`-headed terms only, to its
base (`fired_to_base`); the base `I` breaks it (`not_noReturn_base_I`).

THE REFUTATION.  `core`: no context tells two `S`-headed counts with `NoReturn` apart by bringing the odd continuation
`F1 = I (S S)` to the head for one and the even continuation `F0 = I S S` for the other.  Hence `no_branch_K`,
`no_branch_pure`, `no_parity_branch` (for all `ds`, `W`, `E0`, `E1`), `no_halve_branch` (the quotient's context among
the arguments; a corollary of `no_parity_branch`), `no_branch_any_lists` and `no_branch_rep` (a design that fixes its
own representative of each `n ≥ 1` is refuted too).

SIBLING RESULT.  `Opaque.opaque_lemma`: for a closed pure-S term `t` with no head normal form, a normal pure-S marker
`M` and any pure-S context `C`, whether `M` fires from `C[t]` depends on `t` only through whether `M` fires from `t`.

NOT COVERED.  A base chosen by the design (whether a returning base can read the parity from the count-dependent
trailing arguments is open); pure-S-only continuations (the reached-at-some-time target degenerates:
`weak_target_S`); format 2 (`Y (Q (M X))`).  Doubling and tripling: answered, for the stuck base K, in
`ValueLaw` (`no_double`, `no_triple`, `conserve`).
No claim about universality.

AFTER REVIEW (statement fidelity, mechanical check, hand check of every proof).  Every declaration elaborates with no
`sorry` and no `native_decide`; axioms are `propext` and `Quot.sound` at most (`er_fill`, `fill`, `F0`, `F1` need
none); no `Classical.choice`.  Negative controls reject: `sealed` without `NoReturn` does not elaborate, and it is
false (the count `S I` and the marked term `K S S` reach the I-headed `I S (S S)` in one step while `K S S` takes
none).  `core`'s former hypothesis `t₂ ≠ S` follows from `NoReturn t₂` (`noReturn_ne_S`) and has been dropped.  The
refutation does not depend on the representation: any two non-empty place lists over `T0` are indistinguishable, so a
design that fixes its own representative of each n is refuted too.  The state is covered: for any pure `G`,
`G (Y (Q X)) E0 E1` is a filled context.  SCOPE: the theorems refute a caller that must work for a base `W` it does
not control (`T0` or `K` is enough).  A caller that chooses its own base, for example one that holds the
continuations and gives control back after the count fires, is not covered.  For such a base `NoReturn` fails, and
what remains of the law is that the outcome is independent of the count until the count first reaches the head
(`FirstCall.lockstep`).  Under `NoReturn`, firing never returns, so the law says the remainder cannot be tested at
all for uncontrolled bases.  The case of firing one copy and keeping another is excluded by that hypothesis, not
analysed.  Only format 1 (`Y (Q X)`, places over `S R`) is covered.  The continuations range over all terms.  For
pure-S continuations the reached-at-some-time target is degenerate (with `E0 = E1 = S` it holds at time 0), and the
transfer to a labelled-hole specification is by hand.  `sealed` says nothing about doubling, whose target is
`S`-headed.  A value bound (reachable doubled values at most n + P for a fixed P, uncontrolled base) is a hand
sketch that relies on the by-inspection claim that no other `Y (Q _)` term is at the head inside a chain segment.
`state_is_fill`, `pure_Y`, `pure_Q`, `no_branch_any_lists`, `no_branch_rep`, `noReturn_ne_S`,
`sealed_needs_noReturn`, `not_noReturn_SI`, `not_noReturn_base_I` and `weak_target_S` were contributed by the review
and have had no second reading.
-/

namespace CcHalve
open ParityStack (Hd)
open ParityReader (hdS hdK)
open BorrowCounter
open CompactCounter
open SelfStop (er)
open FirstCall (lockstep hd_det hd_mid)

/-! ## Contexts with three holes -/

/-- a pure-S context with three holes: the count, the even continuation, the odd continuation -/
inductive Ctx
  | S | h0 | h1 | h2
  | app (f x : Ctx)

/-- fill the holes -/
def fill (X E0 E1 : Term) : Ctx → Term
  | .S => Term.S
  | .h0 => X
  | .h1 => E0
  | .h2 => E1
  | .app f x => fill X E0 E1 f ⬝ fill X E0 E1 x

/-- marking the count by `K` and substituting it back gives the filled context -/
theorem er_fill (X E0 E1 : Term) (h0 : er X I E0 = E0) (h1 : er X I E1 = E1) :
    ∀ C : Ctx, er X I (fill K E0 E1 C) = fill X E0 E1 C
  | .S => rfl
  | .h0 => rfl
  | .h1 => h0
  | .h2 => h1
  | .app f x => by
    show er X I (fill K E0 E1 f) ⬝ er X I (fill K E0 E1 x) = _
    rw [er_fill X E0 E1 h0 h1 f, er_fill X E0 E1 h0 h1 x]; rfl

/-- embed a pure-S term as a hole-free context -/
def emb : Term → Ctx
  | .app f x => .app (emb f) (emb x)
  | _ => .S

theorem fill_emb (X E0 E1 : Term) : ∀ {t : Term}, HnfS.PureS t → fill X E0 E1 (emb t) = t
  | _, .S => rfl
  | _, .app hf hx => by
    show fill X E0 E1 (emb _) ⬝ fill X E0 E1 (emb _) = _
    rw [fill_emb X E0 E1 hf, fill_emb X E0 E1 hx]

/-- **The state is a filled context**: a pure caller `G` applied to the state `Y (Q X)` and to the two continuations
is `fill X E0 E1 C` for an explicit `C`, provided `Y`, `Q`, `G` are pure. -/
theorem state_is_fill (G X E0 E1 : Term) (hG : HnfS.PureS G) (hY : HnfS.PureS Y) (hQ : HnfS.PureS Q) :
    fill X E0 E1 (.app (.app (.app (emb G) (.app (emb Y) (.app (emb Q) .h0))) .h1) .h2) =
      G ⬝ (Y ⬝ (Q ⬝ X)) ⬝ E0 ⬝ E1 := by
  show fill X E0 E1 (emb G) ⬝ (fill X E0 E1 (emb Y) ⬝ (fill X E0 E1 (emb Q) ⬝ X)) ⬝ E0 ⬝ E1 = _
  rw [fill_emb X E0 E1 hG, fill_emb X E0 E1 hY, fill_emb X E0 E1 hQ]

/-- a Boolean purity test -/
def isPure : Term → Bool
  | .S => true
  | .app f x => isPure f && isPure x
  | _ => false

theorem pure_of : ∀ {t : Term}, isPure t = true → HnfS.PureS t
  | .S, _ => .S
  | .app f x, h => by
    have h' : isPure f = true ∧ isPure x = true := by
      simp only [isPure, Bool.and_eq_true] at h; exact h
    exact .app (pure_of h'.1) (pure_of h'.2)
  | .K, h => by cases h
  | .I, h => by cases h

theorem pure_Y : HnfS.PureS Y := pure_of (by decide)
theorem pure_Q : HnfS.PureS Q := pure_of (by decide)

/-! ## Heads -/

/-- the leftmost atom -/
def hd : Term → Term
  | .app f _ => hd f
  | t => t

theorem hd_on : ∀ (l : List Term) (h : Term), hd (on h l) = hd h
  | [], _ => rfl
  | x :: l, h => (hd_on l (h ⬝ x)).trans rfl

theorem hdS_on : ∀ (l : List Term) (h : Term), hdS (on h l) = hdS h
  | [], _ => rfl
  | x :: l, h => (hdS_on l (h ⬝ x)).trans rfl

theorem hdS_of_hd : ∀ {t : Term}, hd t = I → hdS t = false
  | .I, _ => rfl
  | .app f _, h => hdS_of_hd (t := f) h

theorem hdK_on : ∀ {m : Term}, hdK m = true → ∃ ms : List Term, m = on K ms
  | .K, _ => ⟨[], rfl⟩
  | .app f x, h => by
    obtain ⟨ms, e⟩ := hdK_on (m := f) h
    exact ⟨ms ++ [x], by rw [e]; simp only [on, List.foldl_append, List.foldl_cons, List.foldl_nil]⟩

/-- for an `S`-headed count: the image is `S`-headed iff the marked term is `S`- or `K`-headed -/
theorem hdS_er {t : Term} (ht : hdS t = true) : ∀ m : Term, hdS (er t I m) = (hdS m || hdK m)
  | .S => rfl
  | .K => ht
  | .I => rfl
  | .app f _ => hdS_er ht f

/-! ## Head runs: splitting and comparing -/

theorem hd_split : ∀ {n : Nat} {t v : Term} (k : Nat), Hd n t v → k ≤ n → ∃ u, Hd k t u ∧ Hd (n - k) u v
  | _, t, _, 0, h, _ => ⟨t, .refl _, by simpa using h⟩
  | 0, _, _, _ + 1, _, hk => absurd hk (by omega)
  | n + 1, _, _, k + 1, .step h1 hs h', hk => by
    obtain ⟨u, hu, hu'⟩ := hd_split k h' (by omega)
    exact ⟨u, .step h1 hs hu, by simpa using hu'⟩

/-- two runs from the same term that both end at a term not headed by `S` end at the same term, at the same time -/
theorem hd_cmp {a b : Nat} {t u v : Term} (hu : Hd a t u) (hv : Hd b t v) (su : hdS u = false)
    (sv : hdS v = false) : a = b ∧ u = v := by
  rcases Nat.lt_trichotomy a b with h | h | h
  · obtain ⟨c, hc, hs⟩ := hd_mid hv h
    rw [hd_det hc hu] at hs; rw [hs] at su; cases su
  · subst h; exact ⟨rfl, hd_det hu hv⟩
  · obtain ⟨c, hc, hs⟩ := hd_mid hu h
    rw [hd_det hc hv] at hs; rw [hs] at sv; cases sv

/-! ## A fired count is forced to its base -/

/-- **A compact count at the head runs to its base**, through `S`-headed terms, whatever stands behind it. -/
theorem fired_to_base (k : Nat) (ds : List Nat) (W : Term) (r : List Term) :
    ∃ n l, Hd n (on (Cc (k :: ds) W) r) (on W l) := by
  have h1 : To (7 * k + 3) (2 * k + 2) (Cc (k :: ds) W) (Y ⬝ (Q ⬝ Cc (below k ++ ds) W)) := by
    have := descend_c k (V ⬝ Kc k) (Cc ds W)
    rw [fullc_eq] at this
    show To _ _ _ (Y ⬝ (Q ⬝ Cd (S ⬝ R) (below k ++ ds) W))
    rw [Cd_append]; exact this
  obtain ⟨ks, -, -, -, -, h2⟩ := chain_c (below k ++ ds) W
  obtain ⟨l, -, h⟩ := ((h1.trans h2).trans (zero_calls W)).under r
  exact ⟨_, _, h⟩

/-- `NoReturn t`: once at the head, whatever stands behind it, `t` never brings an `I`-headed term to the head -/
def NoReturn (t : Term) : Prop := ∀ (r : List Term) (n : Nat) (v : Term), Hd n (on t r) v → hd v ≠ I

/-- with the inert base `K`: the first term not headed by `S` is the base, headed by `K` -/
theorem noReturn_K (k : Nat) (ds : List Nat) : NoReturn (Cc (k :: ds) K) := by
  intro r n v h hv
  obtain ⟨n', l, h'⟩ := fired_to_base k ds K r
  have := (hd_cmp h h' (hdS_of_hd hv) (by rw [hdS_on]; rfl)).2
  rw [this, hd_on] at hv; cases hv

/-- the endless orbit `T0` with any arguments behind it: every head run stays `S`-headed -/
theorem T0_endless (l : List Term) : ∀ (n : Nat) (v : Term), Hd n (on T0 l) v → hdS v = true := by
  intro n v h
  have hT : Hd n T0 ((_root_.iter n T0).getD T0) := by
    obtain ⟨w, hw, -⟩ := endless n
    refine Hd.of_iter (by rw [hw]; rfl) (fun k _ => endless k)
  obtain ⟨w, hw, hs⟩ := endless n
  rw [hw] at hT
  have := hd_det h (hT.apps l)
  rw [this]; exact ParityReader.hdS_foldl l hs

/-- with the pure-S base `T0`: nothing but `S`-headed terms ever comes to the head -/
theorem noReturn_T0 (k : Nat) (ds : List Nat) : NoReturn (Cc (k :: ds) T0) := by
  intro r n v h hv
  obtain ⟨n', l, h'⟩ := fired_to_base k ds T0 r
  rcases Nat.lt_or_ge n n' with hn | hn
  · obtain ⟨c, hc, hs⟩ := hd_mid h' hn
    rw [hd_det hc h, hdS_of_hd hv] at hs; cases hs
  · obtain ⟨u, hu, hu'⟩ := hd_split n' h hn
    rw [hd_det hu h'] at hu'
    have := T0_endless l _ _ hu'
    rw [hdS_of_hd hv] at this; cases this

/-- `NoReturn t` excludes `t = S` -/
theorem noReturn_ne_S {t : Term} (h : NoReturn t) : t ≠ S := by
  rintro rfl
  exact h [I, S, S] 1 _ (.step rfl rfl (.refl (I ⬝ S ⬝ (S ⬝ S)))) rfl

/-- the base `I` breaks `NoReturn`: `Cc [0] I` fired reaches `I` at the head -/
theorem not_noReturn_base_I : ¬ NoReturn (Cc [0] I) := fun h => by
  obtain ⟨n, l, hn⟩ := fired_to_base 0 [] I []
  exact h [] n _ hn (hd_on l I)

theorem not_noReturn_SI : ¬ NoReturn (S ⬝ I) := fun h =>
  h [S, S] 1 _ (.step rfl rfl (.refl (I ⬝ S ⬝ (S ⬝ S)))) rfl

/-! ## The law: before the count fires it is sealed; once fired it never comes back -/

/-- **Sealed.**  `K` marks the copies of a count `t` with `NoReturn t` in ANY term `m`.  Every `I`-headed term that
the head run of `m[t]` reaches is the image of the term that the run of `m` reaches at the same time: the count was
never at the head. -/
theorem sealed {t : Term} (ht : NoReturn t) {m p : Term} {c : Nat} (h : Hd c (er t I m) p) (hp : hd p = I) :
    ∃ m', Hd c m m' ∧ er t I m' = p := by
  rcases lockstep t c m p h with h' | ⟨j, m', hj, hm', hK⟩
  · exact h'
  · obtain ⟨ms, rfl⟩ := hdK_on hK
    have hr : Hd j (er t I m) (on t (ms.map (er t I))) := by
      have := SelfStop.er_hd (C := t) I hm'
      rwa [ForLoop.er_on] at this
    obtain ⟨u, hu, hu'⟩ := hd_split j h (Nat.le_of_lt hj)
    rw [hd_det hu hr] at hu'
    exact absurd hp (ht _ _ _ hu')

/-- `NoReturn` is necessary in `sealed`: for the count `S I` (`not_noReturn_SI`) and the marked term `K S S`, the
image `S I S S` reaches the `I`-headed `I S (S S)` in one step, while the marked term takes no step. -/
theorem sealed_needs_noReturn :
    Hd 1 (er (S ⬝ I) I (K ⬝ S ⬝ S)) (I ⬝ S ⬝ (S ⬝ S)) ∧ ¬ ∃ m', Hd 1 (K ⬝ S ⬝ S) m' := by
  refine ⟨.step rfl rfl (.refl _), ?_⟩
  rintro ⟨m', h⟩
  cases h with
  | step _ hs _ => cases hs

/-- **Blind.**  The same context with a count `t₁` satisfying `NoReturn` and any other term `t₂`: an `I`-headed
outcome for `t₁` at time `c` is the image of a term `m'` of the marked run, and with `t₂` the run is at the image of
the same `m'` at the same time `c`. -/
theorem blind {t₁ t₂ : Term} (h₁ : NoReturn t₁) {m p : Term} {c : Nat} (h : Hd c (er t₁ I m) p) (hp : hd p = I) :
    ∃ m', Hd c m m' ∧ er t₁ I m' = p ∧ Hd c (er t₂ I m) (er t₂ I m') := by
  obtain ⟨m', hm, e⟩ := sealed h₁ h hp
  exact ⟨m', hm, e, SelfStop.er_hd (C := t₂) I hm⟩

/-! ## The refutation -/

/-- the first argument of a spine -/
def fa : Term → Option Term
  | .app f x => match fa f with
    | some a => some a
    | none => some x
  | _ => none

theorem fa_on : ∀ (l : List Term) {h a : Term}, fa h = some a → fa (on h l) = some a
  | [], _, _, e => e
  | x :: l, h, a, e => fa_on l (h := h ⬝ x) (by show (match fa h with | some a => some a | none => some x) = _; rw [e])

theorem fa_er (t : Term) : ∀ {m : Term}, hdK m = false → fa (er t I m) = (fa m).map (er t I)
  | .S, _ => rfl
  | .I, _ => rfl
  | .app f x, h => by
    have ih := fa_er t (m := f) h
    show (match fa (er t I f) with | some a => some a | none => some (er t I x)) =
      (match fa f with | some a => some a | none => some x).map (er t I)
    rw [ih]; cases fa f <;> rfl

/-- the even continuation of the refutation -/
def F0 : Term := I ⬝ S ⬝ S
/-- the odd continuation of the refutation -/
def F1 : Term := I ⬝ (S ⬝ S)

/-- **The core.**  For ANY context `C` and any two `S`-headed counts `t₁`, `t₂` with `NoReturn`: the run of
`C[t₁, F0, F1]` reaching `F1` at the head and the run of `C[t₂, F0, F1]` reaching `F0` at the head cannot both hold. -/
theorem core {t₁ t₂ : Term} (f₁ : NoReturn t₁) (f₂ : NoReturn t₂) (s₁ : hdS t₁ = true) (s₂ : hdS t₂ = true)
    (C : Ctx) {c₁ c₂ : Nat} {l₁ l₂ : List Term}
    (h₁ : Hd c₁ (fill t₁ F0 F1 C) (on F1 l₁)) (h₂ : Hd c₂ (fill t₂ F0 F1 C) (on F0 l₂)) : False := by
  let m := fill K F0 F1 C
  have e₁ : er t₁ I m = fill t₁ F0 F1 C := er_fill t₁ F0 F1 rfl rfl C
  have e₂ : er t₂ I m = fill t₂ F0 F1 C := er_fill t₂ F0 F1 rfl rfl C
  rw [← e₁] at h₁; rw [← e₂] at h₂
  obtain ⟨m₁, hm₁, q₁⟩ := sealed f₁ h₁ (by rw [hd_on]; rfl)
  obtain ⟨m₂, hm₂, q₂⟩ := sealed f₂ h₂ (by rw [hd_on]; rfl)
  -- both marked terms are neither `S`- nor `K`-headed
  have z₁ : (hdS m₁ || hdK m₁) = false := by rw [← hdS_er s₁, q₁, hdS_on]; rfl
  have z₂ : (hdS m₂ || hdK m₂) = false := by rw [← hdS_er s₂, q₂, hdS_on]; rfl
  obtain ⟨a₁, b₁⟩ := FirstCall.or_false_split z₁
  obtain ⟨a₂, -⟩ := FirstCall.or_false_split z₂
  obtain ⟨-, rfl⟩ := hd_cmp hm₁ hm₂ a₁ a₂
  -- first arguments: `S S` for `t₁`, `S` for `t₂`, from the same marked first argument
  have g₁ : fa (er t₁ I m₁) = some (S ⬝ S) := by rw [q₁]; exact fa_on l₁ rfl
  have g₂ : fa (er t₂ I m₁) = some S := by rw [q₂]; exact fa_on (S :: l₂) rfl
  rw [fa_er t₁ b₁] at g₁; rw [fa_er t₂ b₁] at g₂
  cases hf : fa m₁ with
  | none => rw [hf] at g₁; cases g₁
  | some a =>
    rw [hf] at g₁ g₂
    have u₁ : er t₁ I a = S ⬝ S := Option.some.inj g₁
    have u₂ : er t₂ I a = S := Option.some.inj g₂
    cases a with
    | S => cases u₁
    | K => exact noReturn_ne_S f₂ u₂
    | I => cases u₂
    | app _ _ => cases u₂

theorem Cc_hdS (k : Nat) (ds : List Nat) (W : Term) : hdS (Cc (k :: ds) W) = true := by
  show hdS (Kc k ⬝ (V ⬝ Kc k) ⬝ Cc ds W) = true
  cases k <;> rfl

/-- **No parity branch, inert base.**  No context `C` brings `F1` to the head for `Cc [0] K` (n = 1) and `F0` for
`Cc [1] K` (n = 2). -/
theorem no_branch_K (C : Ctx) {c₁ c₂ : Nat} {l₁ l₂ : List Term}
    (h₁ : Hd c₁ (fill (Cc [0] K) F0 F1 C) (on F1 l₁)) (h₂ : Hd c₂ (fill (Cc [1] K) F0 F1 C) (on F0 l₂)) : False :=
  core (noReturn_K 0 []) (noReturn_K 1 []) (Cc_hdS 0 [] K) (Cc_hdS 1 [] K) C h₁ h₂

/-- **No parity branch, pure-S base.**  The same with the base `T0` (pure S, endless). -/
theorem no_branch_pure (C : Ctx) {c₁ c₂ : Nat} {l₁ l₂ : List Term}
    (h₁ : Hd c₁ (fill (Cc [0] T0) F0 F1 C) (on F1 l₁)) (h₂ : Hd c₂ (fill (Cc [1] T0) F0 F1 C) (on F0 l₂)) :
    False :=
  core (noReturn_T0 0 []) (noReturn_T0 1 []) (Cc_hdS 0 [] T0) (Cc_hdS 1 [] T0) C h₁ h₂

/-- **The branch alone is refuted, for uncontrolled bases.**  No fixed pure-S three-hole context brings the
continuation of `n % 2` to the head for all compact counts of value `n ≥ 1`, all bases `W` and all continuations;
already the base `T0` alone refutes it. -/
theorem no_parity_branch : ¬ ∃ C : Ctx, ∀ (ds : List Nat) (W E0 E1 : Term), 1 ≤ val ds →
    ∃ c l, Hd c (fill (Cc ds W) E0 E1 C) (on (if val ds % 2 = 0 then E0 else E1) l) := by
  rintro ⟨C, hC⟩
  obtain ⟨c₁, l₁, h₁⟩ := hC [0] T0 F0 F1 (by decide)
  obtain ⟨c₂, l₂, h₂⟩ := hC [1] T0 F0 F1 (by decide)
  exact no_branch_pure C h₁ h₂

/-- **Halve-and-branch is refuted, for uncontrolled bases**: the branch on `Cc ds W` with the quotient's context
`C[Cc ds' W, E0, E1]` among the arguments (any position, any other arguments).  A corollary of `no_parity_branch`:
the quotient plays no part. -/
theorem no_halve_branch : ¬ ∃ C : Ctx, ∀ (ds : List Nat) (W E0 E1 : Term), 1 ≤ val ds →
    ∃ c l l' ds', val ds' = val ds / 2 ∧
      Hd c (fill (Cc ds W) E0 E1 C) (on (if val ds % 2 = 0 then E0 else E1) (l ++ fill (Cc ds' W) E0 E1 C :: l')) := by
  rintro ⟨C, hC⟩
  exact no_parity_branch ⟨C, fun ds W E0 E1 hv => by
    obtain ⟨c, l, l', ds', _, hr⟩ := hC ds W E0 E1 hv
    exact ⟨c, _, hr⟩⟩

/-- the refutation does not depend on which place list represents `n`: ANY two non-empty place lists over `T0`, ANY
context -/
theorem no_branch_any_lists (C : Ctx) (ds₁ ds₂ : List Nat) (h₁n : ds₁ ≠ []) (h₂n : ds₂ ≠ []) {c₁ c₂ : Nat}
    {l₁ l₂ : List Term}
    (h₁ : Hd c₁ (fill (Cc ds₁ T0) F0 F1 C) (on F1 l₁)) (h₂ : Hd c₂ (fill (Cc ds₂ T0) F0 F1 C) (on F0 l₂)) : False := by
  obtain ⟨k₁, e₁, rfl⟩ : ∃ k e, ds₁ = k :: e := by
    cases ds₁ with | nil => exact absurd rfl h₁n | cons k e => exact ⟨k, e, rfl⟩
  obtain ⟨k₂, e₂, rfl⟩ : ∃ k e, ds₂ = k :: e := by
    cases ds₂ with | nil => exact absurd rfl h₂n | cons k e => exact ⟨k, e, rfl⟩
  exact core (noReturn_T0 _ _) (noReturn_T0 _ _) (Cc_hdS _ _ _) (Cc_hdS _ _ _) C h₁ h₂

/-- a design that fixes a representation `rep n` of each `n ≥ 1` (any lists of value `n`) and promises the branch
only for the base `T0` is refuted -/
theorem no_branch_rep : ¬ ∃ (C : Ctx) (rep : Nat → List Nat), (∀ n, 1 ≤ n → val (rep n) = n) ∧
    ∀ n, 1 ≤ n → ∃ c l, Hd c (fill (Cc (rep n) T0) F0 F1 C) (on (if n % 2 = 0 then F0 else F1) l) := by
  rintro ⟨C, rep, hv, hC⟩
  have ne : ∀ n, 1 ≤ n → rep n ≠ [] := fun n hn h => by
    have := hv n hn; rw [h] at this; simp [val] at this; omega
  obtain ⟨c₁, l₁, h₁⟩ := hC 1 (by decide)
  obtain ⟨c₂, l₂, h₂⟩ := hC 2 (by decide)
  exact no_branch_any_lists C _ _ (ne 1 (by decide)) (ne 2 (by decide)) h₁ h₂

/-- with `S`-headed continuations the reached-at-some-time target is degenerate: for `E0 = E1 = S` and an
`S`-headed context it holds at time 0 for EVERY count, both parities at once -/
theorem weak_target_S (X : Term) :
    ∃ l, Hd 0 (fill X S S (.app (.app .h1 .h0) .h2)) (on S l) :=
  ⟨[X, S], .refl _⟩

end CcHalve
