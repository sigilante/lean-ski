import Ski.SpecBound
import Ski.UnitProtocol
open Term

/-!
# FifthArg: the last argument is never used (Goal F, target (L))

Start `f ⋆ su ⋆ a ⋆ m`, pure `S` head steps (`StallLaw.trun`; `K`, `I` and the variables are inert atoms).
A *chain* is one of `S`, `S S`, `S (S S)`, `S (S (S S))`, … (`chain`).

PROVED.  Let `m` be a leaf that occurs in none of `f`, `su`, `a`, and let none of `f`, `su`, `a` be a chain
(`Start`).  Then every term reached from `f ⋆ su ⋆ a ⋆ m` has the argument list `F ++ [N, m]`, and `m` occurs
in neither `F` nor `N` (`Inv`, `run_inv`, `last_kept`).  So the last argument is never the third argument of a
step: it is never copied and never moved.  Hence
* `first_ne`: the first argument of a reached term is never `m`;
* `no_route` (`a = A = x 3`, `m = B = x 4`): no reached term has `A` at the head and first argument `B`;
* `law_L`: the same for every `f` in which some variable occurs and the input `x 2`.  This is target (L) of
  Goal F for atoms, for every such prefix (`σ` anywhere in it).

The invariant behind it.  Suppose the head is `S`.  A step needs three items, so `m` is used exactly when `F`
has one item.  With head `S`, `F` has one item after a step only if the step's first item was `S`.  `Front`
says: if `F` has two items `p, q`, then `p` is not a chain; if it has three or more, its last item is not a
chain.  A step on three items of `F` puts the old last item first, or leaves a wrap `q x` of it last; a step on
two items `p, q` leaves `targs p ++ [N]`, and `p = S u` gives `[u, N]` with `u` not a chain because `p` is not.
A wrap `q x` is a chain only if `x` is (`chain_arg`), so `N` (first `a`, then wraps of it) is never a chain.

THE HYPOTHESES ARE NEEDED:
* `f` a chain: `RoutingQ.ce_SS` (`S S su A B` reaches `A B (su A B)`);
* `su` a chain: `ce_leaf` (`f = S S S`, not a chain, `su = S`: `S S S S A B` reaches `A B (S S A B)`, 3 steps).
Not mechanized (by hand, reviewer's induction): for an atom `su ≠ A` the only chain `f` that routes is `S S`.
For other inputs chains do route: `S A A B` reaches `A B (A B)`.

CLOSED TERMS.  `trun_cl`: a head run `Hd` of closed terms is a `trun` run of the same terms.  `K` and `I` are
inert in `Hd`, so they serve as `a` and `m`:
* `closed_first_ne`: for closed `f`, `su` without `I`, not chains, no `Hd` run of `f su K I` reaches `K I ν …`;
* `no_spec`: `UnitProtocol.Spec b σ su ν` is FALSE whenever `b σ` and `su` hold no `I` and are not chains;
* `no_round_spec`: the instance in the hypothesis of `UnitProtocol.round_of_spec` is false for every `b`, `P`
  without `I`, every `ν`, `k`, and every input tower of height at least 1.  So that theorem is vacuous there.

WHAT THIS DOES NOT SAY.  `Spec` is refuted at ONE instance: `A = K`, `B = I`, rest `r = []`.
* With a further argument behind (`f su a m j`, as `UnitProtocol.entry1` in fact produces) the law says only
  that `j` is never used; `m` may then be used, and routing with something behind is not excluded.
* For the two closed pairs `A`, `B` that the proof of `round_of_spec` uses (`B = su a` is not a fresh leaf, and
  both may fire) nothing is proved.
* `RoutingLaw.routing_law_trun` is incomparable: it covers fewer prefixes and concludes more (`A` never at the head).

Control: with the rule of `K` the law fails (`RoutingLaw.routing_fails_K`: the prefix `K (K (S S S)) (x 1)`
holds a variable, is not a chain, and routes in 4 steps under `krun`; under `trun` that term does not move).
-/

namespace FifthArg
open StallLaw (Tm trun tstep thdS ton thd targs cl)
open OrbitImage.VarLaw (occ)
open ParityStack (Hd)
open ParityReader (hdS)
open SteeredLoop (on)
open PausedCounter (un tw)
open SpecBound (A B)

local infixl:100 " ⋆ " => Tm.app

/-- `S`, `S S`, `S (S S)`, …. -/
def chain : Tm → Bool
  | .S => true
  | .app .S c => chain c
  | _ => false

theorem chain_arg : ∀ {q x : Tm}, chain (q ⋆ x) = true → chain x = true
  | .S, _, h => h
  | .app _ _, _, h | .K, _, h | .I, _, h | .x _, _, h => by cases h

theorem chain_closed (j : Nat) : ∀ {t : Tm}, chain t = true → occ j t = false
  | .S, _ => rfl
  | .app .S c, h => by
    show (occ j .S || occ j c) = false
    rw [chain_closed j (t := c) h]; rfl
  | .app (.app _ _) _, h | .app .K _, h | .app .I _, h | .app (.x _) _, h => by cases h
  | .K, h | .I, h | .x _, h => by cases h

/-- The leaf `m` occurs in the term. -/
def lf (m : Tm) : Tm → Bool
  | .app f a => lf m f || lf m a
  | t => decide (t = m)

theorem lf_targs (m : Tm) : ∀ (t : Tm), lf m t = false → ∀ x ∈ targs t, lf m x = false
  | .app f a, h, x, hx => by
    have h' : (lf m f || lf m a) = false := h
    rw [Bool.or_eq_false_iff] at h'
    have hx' : x ∈ targs f ++ [a] := hx
    rcases List.mem_append.1 hx' with h1 | h1
    · exact lf_targs m f h'.1 x h1
    · rw [List.mem_singleton.1 h1]; exact h'.2
  | .S, _, _, hx | .K, _, _, hx | .I, _, _, hx | .x _, _, _, hx => by cases hx

/-- The condition on the front part `F` of the list when the head is `S`. -/
def Front (F : List Tm) : Prop :=
  (∃ p q, F = [p, q] ∧ chain p = false) ∨ (∃ pre L, F = pre ++ [L] ∧ 2 ≤ pre.length ∧ chain L = false)

/-- The argument list is `F ++ [N, m]`, the leaf `m` occurs in neither `F` nor `N`, `N` is not a chain, and `F`
satisfies `Front` when the head is `S`. -/
def Inv (m : Tm) (t : Tm) : Prop :=
  ∃ F N, targs t = F ++ [N, m] ∧ (∀ y ∈ F, lf m y = false) ∧ lf m N = false ∧ chain N = false ∧
    (thd t = .S → Front F)

theorem front_of (a : Tm) (ha : thd a = .S) (hc : chain a = false) (N : Tm) (hN : chain N = false) :
    Front (targs a ++ [N]) := by
  have e := TwinLaw.eq_ton a
  rw [ha] at e
  match hl : targs a with
  | [] => rw [hl] at e; rw [e] at hc; cases hc
  | [u] =>
    rw [hl] at e
    refine Or.inl ⟨u, N, rfl, ?_⟩
    rw [e] at hc; exact hc
  | u :: v :: w => exact Or.inr ⟨u :: v :: w, N, rfl, by simp, hN⟩

theorem not_chain_app {q x : Tm} (h : chain x = false) : chain (q ⋆ x) = false := by
  cases hc : chain (q ⋆ x) with
  | false => rfl
  | true => rw [chain_arg hc] at h; cases h

/-- **One head step keeps the invariant.** -/
theorem step_inv {m t t' : Tm} (hs : thdS t = true) (h : tstep t = some t') (hp : Inv m t) : Inv m t' := by
  obtain ⟨a, b, c, R, ht⟩ := UnitLaw.three_items hs h
  obtain ⟨hd', hst⟩ := TwinLaw.step_items hs ht h
  obtain ⟨F, N, e, hF, hN, hrl, hfr⟩ := hp
  rw [ht] at e
  rcases hfr (FirstArrival.thd_S hs) with ⟨p, q, rfl, hch⟩ | ⟨pre, L, rfl, hlen, hL⟩
  · simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
    obtain ⟨rfl, rfl, rfl, rfl⟩ := e
    have hp4 := hF a (List.mem_cons_self ..)
    have hq4 := hF b (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    refine ⟨targs a ++ [c], b ⋆ c, ?_, ?_, ?_, not_chain_app hrl, ?_⟩
    · rw [hst, List.append_assoc]; rfl
    · intro y hy
      rcases List.mem_append.1 hy with h1 | h1
      · exact lf_targs m a hp4 y h1
      · rw [List.mem_singleton.1 h1]; exact hN
    · show (lf m b || lf m c) = false
      rw [hq4, hN]; rfl
    · intro hh
      rw [hd'] at hh
      exact front_of a hh hch c hrl
  · match pre, hlen, e, hF with
    | [p, q], _, e, hF =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
      obtain ⟨rfl, rfl, rfl, rfl⟩ := e
      have hp4 := hF a (List.mem_cons_self ..)
      have hq4 := hF b (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have hc4 := hF c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      refine ⟨targs a ++ [c, b ⋆ c], N, ?_, ?_, hN, hrl, ?_⟩
      · rw [hst, List.append_assoc]; rfl
      · intro y hy
        rcases List.mem_append.1 hy with h1 | h1
        · exact lf_targs m a hp4 y h1
        · rcases List.mem_cons.1 h1 with h2 | h2
          · rw [h2]; exact hc4
          · rw [List.mem_singleton.1 h2]
            show (lf m b || lf m c) = false
            rw [hq4, hc4]; rfl
      · intro _
        match hl : targs a with
        | [] => exact Or.inl ⟨c, b ⋆ c, rfl, hL⟩
        | u :: w =>
          refine Or.inr ⟨u :: w ++ [c], b ⋆ c, by simp, by simp, not_chain_app hL⟩
    | p :: q :: r :: s, _, e, hF =>
      simp only [List.cons_append, List.cons.injEq] at e
      obtain ⟨rfl, rfl, rfl, rfl⟩ := e
      have hp4 := hF a (List.mem_cons_self ..)
      have hq4 := hF b (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have hc4 := hF c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      refine ⟨targs a ++ c :: (b ⋆ c) :: s ++ [L], N, ?_, ?_, hN, hrl, ?_⟩
      · rw [hst]; simp
      · intro y hy
        simp only [List.append_assoc, List.cons_append, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false] at hy
        rcases hy with h1 | h1 | h1 | h1 | h1
        · exact lf_targs m a hp4 y h1
        · rw [h1]; exact hc4
        · rw [h1]; show (lf m b || lf m c) = false; rw [hq4, hc4]; rfl
        · exact hF y (by simp [h1])
        · exact hF y (by simp [h1])
      · intro _
        exact Or.inr ⟨targs a ++ c :: (b ⋆ c) :: s, L, by simp, by simp; omega, hL⟩

theorem run_inv {m : Tm} : ∀ {n : Nat} {t u : Tm}, trun n t = some u → Inv m t → Inv m u
  | 0, t, u, h, hp => by simp only [trun, Option.some.injEq] at h; subst h; exact hp
  | n + 1, t, u, h, hp => by
    cases hs : thdS t with
    | false => simp [trun, hs] at h
    | true =>
      cases h1 : tstep t with
      | none => simp [trun, hs, h1] at h
      | some t₁ =>
        simp only [trun, hs, h1, if_true, Option.bind_some] at h
        exact run_inv h (step_inv hs h1 hp)

/-- The hypotheses on a start `f ⋆ su ⋆ a ⋆ m`: the leaf `m` occurs in none of `f`, `su`, `a`, and none of the
three is a chain. -/
structure Start (f su a m : Tm) : Prop where
  hf : lf m f = false
  hsu : lf m su = false
  ha : lf m a = false
  cf : chain f = false
  csu : chain su = false
  ca : chain a = false

theorem start_inv {f su a m : Tm} (h : Start f su a m) : Inv m (f ⋆ su ⋆ a ⋆ m) := by
  refine ⟨targs f ++ [su], a, ?_, ?_, h.ha, h.ca, ?_⟩
  · show targs f ++ [su] ++ [a] ++ [m] = targs f ++ [su] ++ [a, m]
    simp
  · intro y hy
    rcases List.mem_append.1 hy with h1 | h1
    · exact lf_targs m f h.hf y h1
    · rw [List.mem_singleton.1 h1]; exact h.hsu
  · intro hh
    exact front_of f hh h.cf su h.csu

/-- **The last argument is never used.** -/
theorem last_kept {f su a m : Tm} (hst : Start f su a m) {n : Nat} {u : Tm}
    (h : trun n (f ⋆ su ⋆ a ⋆ m) = some u) :
    ∃ F N, targs u = F ++ [N, m] ∧ (∀ y ∈ F, lf m y = false) ∧ lf m N = false := by
  obtain ⟨F, N, e, hF, hN, _, _⟩ := run_inv h (start_inv hst)
  exact ⟨F, N, e, hF, hN⟩

/-- The first argument of a reached term is never the leaf `m`. -/
theorem first_ne {f su a m : Tm} (hst : Start f su a m) (hm : lf m m = true) {n : Nat} {u : Tm}
    (h : trun n (f ⋆ su ⋆ a ⋆ m) = some u) (rest : List Tm) : targs u ≠ m :: rest := by
  intro e
  obtain ⟨F, N, e', hF, hN⟩ := last_kept hst h
  rw [e] at e'
  match F, e', hF with
  | [], e', _ =>
    simp only [List.nil_append, List.cons.injEq] at e'
    rw [← e'.1, hm] at hN; cases hN
  | p :: s, e', hF =>
    simp only [List.cons_append, List.cons.injEq] at e'
    have := hF p (List.mem_cons_self ..)
    rw [← e'.1, hm] at this; cases this

/-- **No route**: with `B = x 4` in neither `f` nor `su`, neither of them a chain, no reached term has `A` at the
head and first argument `B`. -/
theorem no_route {f su : Tm} (hf : lf B f = false) (hsu : lf B su = false) (cf : chain f = false)
    (csu : chain su = false) {n : Nat} {u : Tm} (h : trun n (f ⋆ su ⋆ A ⋆ B) = some u) :
    ¬ (thd u = A ∧ ∃ rest, targs u = B :: rest) :=
  fun ⟨_, rest, e⟩ => first_ne ⟨hf, hsu, rfl, cf, csu, rfl⟩ rfl h rest e

/-- **Target (L) for atoms.**  If some variable `x j` occurs in `f` and `B` does not, then no head run of
`f ⋆ x 2 ⋆ A ⋆ B` reaches a term with `A` at the head and first argument `B`. -/
theorem law_L {f : Tm} (j : Nat) (hj : occ j f = true) (hf : lf B f = false) {n : Nat} {u : Tm}
    (h : trun n (f ⋆ .x 2 ⋆ A ⋆ B) = some u) : ¬ (thd u = A ∧ ∃ rest, targs u = B :: rest) := by
  have hc : chain f = false := by
    cases hc : chain f with
    | false => rfl
    | true => rw [chain_closed j hc] at hj; cases hj
  exact no_route hf rfl hc rfl h

/-- The hypothesis on the input is needed: `f = S S S` is not a chain, the input `S` is, and the term routes. -/
theorem ce_leaf : chain (.S ⋆ .S ⋆ .S) = false ∧
    trun 3 (.S ⋆ .S ⋆ .S ⋆ .S ⋆ A ⋆ B) = some (A ⋆ B ⋆ (.S ⋆ .S ⋆ A ⋆ B)) := ⟨rfl, rfl⟩

/-! ## Closed terms -/

theorem thdS_cl : ∀ {a : Term}, hdS a = true → thdS (cl a) = true
  | .S, _ => rfl
  | .app f _, h => thdS_cl (a := f) h
  | .K, h | .I, h => by cases h

theorem tstep_cl : ∀ {a a₁ : Term}, hdS a = true → step? a = some a₁ → tstep (cl a) = some (cl a₁)
  | .S, _, _, h | .K, _, _, h | .I, _, _, h => by cases h
  | .app f x, a₁, hs, h => by
    have hs' : hdS f = true := hs
    cases hf : step? f with
    | some f' =>
      have ih := tstep_cl hs' hf
      rw [step?.eq_def] at h; simp only [hf] at h
      cases h
      simp only [cl, tstep, ih]
    | none =>
      match f, hs', hf, h with
      | .S, _, _, h => simp [step?] at h
      | .app .S b, _, _, h => simp [step?] at h
      | .I, hs, _, _ => cases hs
      | .K, hs, _, _ => cases hs
      | .app .K _, hs, _, _ => cases hs
      | .app .I _, hs, _, _ => cases hs
      | .app (.app .S c) b, _, _, h =>
        simp [step?] at h; subst h; rfl
      | .app (.app .K c) b, hs, _, _ => cases hs
      | .app (.app .I c) b, hs, _, _ => cases hs
      | .app (.app (.app g p) q) b, _, hf, h =>
        rw [step?.eq_def] at h; simp only [hf] at h; cases h

/-- A head run of closed terms is a head run of the same terms read as open terms. -/
theorem trun_cl : ∀ {n : Nat} {a b : Term}, Hd n a b → trun n (cl a) = some (cl b)
  | _, _, _, .refl _ => rfl
  | _, _, _, .step h1 hs h => by
    simp only [trun, thdS_cl hs, tstep_cl hs h1, if_true, Option.bind_some]
    exact trun_cl h

theorem cl_on : ∀ (l : List Term) (t : Term), cl (on t l) = ton (cl t) (l.map cl)
  | [], _ => rfl
  | a :: l, t => cl_on l (t ⬝ a)

/-- **The closed form.**  Let `f`, `su`, `a` be closed terms without `I`, none of them a chain.  Then no head run
of `f su a I` reaches a term `h I ν …` with `h` an atom. -/
theorem closed_first_ne {f su a : Term} (hst : Start (cl f) (cl su) (cl a) .I) {n : Nat} {h ν : Term}
    (hh : targs (cl h) = []) {l : List Term} : ¬ Hd n (f ⬝ su ⬝ a ⬝ I) (on (h ⬝ I ⬝ ν) l) := by
  intro hd
  have h1 := trun_cl hd
  rw [cl_on] at h1
  refine first_ne hst rfl h1 (cl ν :: l.map cl) ?_
  rw [StallLaw.targs_ton]
  show targs (cl h) ++ [Tm.I] ++ [cl ν] ++ l.map cl = _
  rw [hh]; rfl

/-- **`UnitProtocol.Spec` has no solution** when `b σ` and `su` are not chains and hold no `I`: at `A = K`,
`B = I` and the empty rest, the fifth argument `I` is never used, so it never stands first. -/
theorem no_spec {b σ su ν : Term} (hf : lf .I (cl (b ⬝ σ)) = false) (hsu : lf .I (cl su) = false)
    (cf : chain (cl (b ⬝ σ)) = false) (csu : chain (cl su) = false) : ¬ UnitProtocol.Spec b σ su ν := by
  intro spec
  obtain ⟨c, l, hd⟩ := spec K I []
  exact closed_first_ne (f := b ⬝ σ) (su := su) (a := K) ⟨hf, hsu, rfl, cf, csu, rfl⟩ (h := K) rfl hd

theorem lf_tw {P : Term} (hP : lf .I (cl P) = false) : ∀ n, lf .I (cl (tw P n)) = false
  | 0 => hP
  | n + 1 => by
    show (lf .I (cl Launch.T3) || (lf .I Tm.S || lf .I (cl (tw P n)))) = false
    rw [lf_tw hP n]; rfl

/-- **The instance used by `UnitProtocol.round_of_spec` has no solution**: for every `b`, `P` without `I`,
every `ν`, `k` and `n ≥ 1`, the hypothesis `Spec b (S (tw S (k+1))) (S (tw P n)) ν` is false. -/
theorem no_round_spec {b P ν : Term} (hb : lf .I (cl b) = false) (hP : lf .I (cl P) = false) (k n : Nat) :
    ¬ UnitProtocol.Spec b (S ⬝ tw S (k + 1)) (S ⬝ tw P (n + 1)) ν := by
  apply no_spec
  · show (lf .I (cl b) || (lf .I Tm.S || lf .I (cl (tw S (k + 1))))) = false
    rw [hb, lf_tw (P := S) rfl (k + 1)]; rfl
  · show (lf .I Tm.S || lf .I (cl (tw P (n + 1)))) = false
    rw [lf_tw hP (n + 1)]; rfl
  · exact not_chain_app (not_chain_app rfl)
  · exact not_chain_app rfl

end FifthArg
