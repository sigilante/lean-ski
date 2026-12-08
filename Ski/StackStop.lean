import Ski.TruePop
open Term HnfS

/-!
# The stack of `TruePop`: a countdown that stops, what a popped letter can still do, and other readers (UNIV-P4-FEEDBACK §144)

Notes: `notes/UNIV-P4-FEEDBACK.md` §144; `notes/checks/univ/fb186_stop.py`.  Most of these results come from the independent review of `Launch` and `TruePop`.

* **A countdown that notices its end** (`exits`, `stops`, `stx_closed`).  `rx E = S (T3 E) (S S)`, `7` leaves besides `E`, as program in the base: it reads a packet, and on the empty stack it calls `E`.  From `F2` on a stack of `k` letters with the code `d0`, for every `e`, `E`, `k`, the exit `E` is at the head at step `82 + 128 k + 43 k²`.
  With the label in the base and the atom `I` as exit, the one written occurrence of the program is called exactly `k + 2` times.  (That these are `k + 1` packets and one term `S S v` is seen from `roundx` and `emptyx`; `stops` only counts.)  `TableStrength.down_run` and `down_calls` carry this run over to the machine with any exit, so to `Down` with `K`.
  `down_stops`, `down_at`: with `K` as `E` a family over S and one `K` that stops for every `k`, `K` inert, at exactly this step.  It decides nothing: only the time depends on `k`.
* **The popped letter is gone** (`below`, `rest_blind`).  In the rest `S N n` that a code gets, only `n` holds the popped letter.  For every stack `N` on a base `ba e C`, and every visitor `V` that is no tower and that the wrappers hand on (`Kd`: readers `S S b`, layers, bottoms `bt2 κ`), whether `K` comes to the head from `S N n V ⋯` does not depend on `n` or on what lies below.
* **What `Stk` says and does not say** (`Stk_det`, `Stk_two`, `same_codes`, `told_apart`).  On a base `ba e C` the term determines its codes and all counts; on an arbitrary base it does not.  But the codes do not determine the behaviour: `told_apart` has two stacks on the same base `ba S rdt` with the same codes, one with a wrapper `hq` between its two letters, such that `K` comes to the head from one and never from the other (`K` and `I` are inert; the run from the first ends at `I`).
  The difference comes from a code that gives its rest a visitor outside `Kd`.
* **A code that replaces itself** (`replace_run`).  `rp c` takes its letter off, puts one with the code `c` on, and calls the program of the base.  It contains `c`, so no such code writes itself.
* **Another program reads from the other end** (`oldest`, `oldest_st`).  With the program `mo = S (S S) S`, `4` leaves, in the base, the code of the OLDEST letter is called, for any number of letters above it, at step `181 + 86 k` for `k` letters, with `S (S S (J mo v))` and with the base under a wrapper.  So "newest first" in `TruePop` is about the reader `rdt` (and `rx`), not about every program.
* **The rest in an answer of `Launch`** (`eps_S`, `eps_reads`).  `hh y n` on the visitor `S`, with an entry below, does let the next letter of `y` be read.

**The milestone "a loop that stops by itself after a number of rounds set by a second number"** is met by `stops` in the reviewer's sense: for a given unary stack, counting down.  The control program is bounded, stands there once and is reused, the number sets the rounds, and the run notices the end.  Weak about it: each letter carries its own `d0`, `21` leaves, used once; the only number is given, and it is used up.
It is not "bounded code reused while a number grows, with a stop".  `Travel.dec_base` already counts a given number down and then calls its base; new here are the arbitrary program in the base, the arbitrary codes and the exact count of calls.

**What this is not.**  No table: the code `d0` always returns a packet of the same form, no state reaches the next code, and symbols that recur have to be written by the program in the base.  `StackTable` has a second code with another packet, and such a program.  One stack.  Nothing is said about Collatz or universality.
-/

namespace StackStop
open S10 ParityReader ParityStack SteeredLoop RaceRound SelfStop SameCopy PushPop
open Launch hiding push_rule read_top decides wd
open TruePop
open HeadTypes (Hits)
open SlotToll (Tower)

/-! ## A countdown that stops -/

/-- Reads a packet, and calls `E` on the empty stack. -/
def rx (E : Term) : Term := S ⬝ (T3 ⬝ E) ⬝ (S ⬝ S)
theorem rx_size (E : Term) : TransferLoop.sz (rx E) = 7 + TransferLoop.sz E := by show 1 + (4 + TransferLoop.sz E) + 2 = _; omega
theorem rx_packet (E a : Term) (r : List Term) : ∃ b r', Hd 6 (on (rx E ⬝ (S ⬝ a)) r) (on (a ⬝ nn b) r') := by
  have h : ∃ b l, Hd 6 (rx E ⬝ (S ⬝ a)) (on (a ⬝ nn b) l) := ⟨_, [_, _], .of_runH rfl⟩
  exact h.elim fun b h => h.elim fun _ h => ⟨b, _, over h r⟩
theorem rx_empty (E v : Term) (r : List Term) : ∃ r', Hd 7 (on (rx E ⬝ nn v) r) (on (E ⬝ nn v) r') := by
  have h : ∃ l, Hd 7 (rx E ⬝ nn v) (on (E ⬝ nn v) l) := ⟨[_, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩

/-- One round, for any program in the base and any stack with `d0` on top. -/
theorem roundx {e C N : Term} {cs : List Term} {m o : Nat} (E : Term) (hm : cs.length = m) (h : Stk (ba e C) (d0 :: cs) (37 * (m + 1)) (6 * (m + 1)) 0 o N) (u : Term) (r : List Term) :
    ∃ N' u' r', Stk (ba e C) cs (37 * m) (6 * m) 0 1 N' ∧ Hd (127 + 86 * m + o) (on (rx E ⬝ pk2 N u) r) (on (C ⬝ pk2 N' u') r') := by
  obtain ⟨N', w', f', a', o', h1, h2, h3, h4⟩ := h.top rfl
  have hc := h1.count
  rw [hm] at hc
  obtain rfl : a' = 0 := by omega
  obtain rfl : o' = 0 := by omega
  obtain rfl : w' = 37 * m := by omega
  obtain rfl : f' = 6 * m := by omega
  obtain ⟨b, r₁, e1⟩ := rx_packet E (hq N u) r
  obtain ⟨r₂, e2⟩ := hq_nn b N u r₁
  obtain ⟨v, r₃, e3⟩ := h4 b r₂
  obtain ⟨u', r', h6, h7⟩ := pop_run h1 (nn v) r₃
  exact ⟨_, u', r', h6, (((e1.trans e2).trans e3).trans h7).cast (by omega)⟩
/-- On the empty stack the program is called once more, on `S S v`. -/
theorem emptyx {e C N : Term} {w f a o : Nat} (E : Term) (h : Stk (ba e C) [] w f a o N) (u : Term) (r : List Term) : ∃ v r',
    Hd (27 + 7 * a + o) (on (rx E ⬝ pk2 N u) r) (on (C ⬝ nn v) r') := by
  obtain ⟨_, _, h4⟩ := h.bare rfl
  obtain ⟨b, r₁, h5⟩ := rx_packet E (hq N u) r
  obtain ⟨r₂, h6⟩ := hq_nn b N u r₁
  obtain ⟨r₃, h7⟩ := h4 b r₂
  obtain ⟨r₄, h8⟩ := base_rule e C (nn b) r₃
  obtain ⟨r', h9⟩ := empty_rule b (J C ⬝ nn b) C _ r₄
  exact ⟨_, r', ((((h5.trans h6).trans h7).trans h8).trans h9).cast (by omega)⟩

/-- Steps from the packet with `k` codes to the exit. -/
def tx : Nat → Nat → Nat
  | 0, o => 34 + o
  | k + 1, o => 127 + 86 * k + o + tx k 1
theorem tx_closed : ∀ k o, tx k o = 34 + o + 85 * k + 43 * (k * k)
  | 0, o => by show 34 + o = _; omega
  | k + 1, o => by
    show 127 + 86 * k + o + tx k 1 = _
    have e1 : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by rw [Nat.succ_mul, Nat.mul_succ]; omega
    rw [tx_closed k 1, e1]; omega
/-- The step of the exit from the start with `k` letters. -/
def stx (k : Nat) : Nat := 48 + 43 * k + tx k 0
theorem stx_closed (k : Nat) : stx k = 82 + 128 * k + 43 * (k * k) := by unfold stx; rw [tx_closed]; omega

/-- With the label `K` in the base, the exit `I` is reached after `k + 1` further calls. -/
theorem down (e : Term) : ∀ (k o : Nat) (N u : Term) (r : List Term), Stk (ba e K) (List.replicate k d0) (37 * k) (6 * k) 0 o N →
    ∃ v r', Run (rx I) (k + 1) (tx k o) (on (rx I ⬝ pk2 N u) r) (on (I ⬝ nn v) r')
  | 0, o, N, u, r, h => by
    obtain ⟨v, r₁, h1⟩ := emptyx I h u r
    have h2 := (Run.hd (C := rx I) h1).next (ReturnBase.hdK_eq r₁ _)
    rw [unl_on] at h2
    obtain ⟨r', h3⟩ := rx_empty I v r₁
    refine ⟨v, r', ?_⟩
    have := h2.snoc h3
    rwa [show 27 + 7 * 0 + o + 7 = tx 0 o by show _ = 34 + o; omega] at this
  | k + 1, o, N, u, r, h => by
    obtain ⟨N', u', r₁, h1, h2⟩ := roundx I (m := k) (cs := List.replicate k d0) (by simp) h u r
    obtain ⟨v, r', h3⟩ := down e k 1 N' u' r₁ h1
    exact ⟨v, r', .call h2 (ReturnBase.hdK_eq r₁ _) (by rw [unl_on]; exact h3)⟩
/-- **The run stops by itself**: one program in the base, called exactly `k + 2` times, then the exit. -/
theorem stops (e : Term) (k : Nat) : (∃ v r, Run (rx I) (k + 2) (stx k) (F2 ⬝ st (ba e K) (List.replicate k d0)) (on (I ⬝ nn v) r)) ∧
    ∀ {q n v}, Run (rx I) q n (F2 ⬝ st (ba e K) (List.replicate k d0)) v → q ≤ k + 2 ∧ n ≤ stx k := by
  have hs := stk_st (ba e K) (List.replicate k d0)
  rw [List.length_replicate] at hs
  obtain ⟨u, r₁, h1⟩ := launchS hs []
  obtain ⟨v, r', h2⟩ := down e k 0 _ u r₁ hs
  have h3 : Run (rx I) (k + 2) (48 + 37 * k + 6 * k + 13 * 0 + 0 + tx k 0) _ _ := .call h1 (ReturnBase.hdK_eq r₁ _) (by rw [unl_on]; exact h2)
  rw [show 48 + 37 * k + 6 * k + 13 * 0 + 0 + tx k 0 = stx k by unfold stx; omega] at h3
  exact ⟨⟨v, r', h3⟩, fun h => h3.stuck (ReturnBase.hdS_eq r' (I ⬝ nn v)) (ReturnBase.hdK_eq r' (I ⬝ nn v)) h⟩

theorem plain (e E : Term) : ∀ (k o : Nat) (N u : Term) (r : List Term), Stk (ba e (rx E)) (List.replicate k d0) (37 * k) (6 * k) 0 o N →
    ∃ v r', Hd (tx k o) (on (rx E ⬝ pk2 N u) r) (on (E ⬝ nn v) r')
  | 0, o, N, u, r, h => by
    obtain ⟨v, r₁, h1⟩ := emptyx E h u r
    obtain ⟨r', h3⟩ := rx_empty E v r₁
    exact ⟨v, r', (h1.trans h3).cast (by show _ = 34 + o; omega)⟩
  | k + 1, o, N, u, r, h => by
    obtain ⟨N', u', r₁, h1, h2⟩ := roundx E (m := k) (cs := List.replicate k d0) (by simp) h u r
    obtain ⟨v, r', h3⟩ := plain e E k 1 N' u' r₁ h1
    exact ⟨v, r', h2.trans h3⟩
/-- **The exit comes by itself**, for any `E`: a plain head run. -/
theorem exits (e E : Term) (k : Nat) : ∃ v r, Hd (82 + 128 * k + 43 * (k * k)) (F2 ⬝ st (ba e (rx E)) (List.replicate k d0)) (on (E ⬝ nn v) r) := by
  have hs := stk_st (ba e (rx E)) (List.replicate k d0)
  rw [List.length_replicate] at hs
  obtain ⟨u, r₁, h1⟩ := launchS hs []
  obtain ⟨v, r', h2⟩ := plain e E k 0 _ u r₁ hs
  exact ⟨v, r', (h1.trans h2).cast (by rw [← stx_closed]; unfold stx; omega)⟩

/-- The countdown from `k` with `K` as exit. -/
def Down (k : Nat) : Term := F2 ⬝ st (ba S (rx K)) (List.replicate k d0)
theorem down_stops (k : Nat) : Race.Stops (Down k) := let ⟨_, r, h⟩ := exits S K k; ⟨_, _, h, .inl (ReturnBase.hdK_eq r _)⟩
theorem down_at (k n : Nat) : (∃ v, Hd n (Down k) v ∧ hdK v = true) ↔ n = 82 + 128 * k + 43 * (k * k) := by
  obtain ⟨x, r', h⟩ := exits S K k
  constructor
  · rintro ⟨v, e, hv⟩
    have hs : hdS v = false := Bool.eq_false_iff.mpr fun hs => by rw [ParityReader.hdK_of_hdS hs] at hv; cases hv
    exact Nat.le_antisymm (hd_le e h (ReturnBase.hdS_eq r' _)) (hd_le h e hs)
  · rintro rfl
    exact ⟨_, h, ReturnBase.hdK_eq r' _⟩
theorem st_SK {b : Term} (hb : Race.SK b) : ∀ k, Race.SK (st b (List.replicate k d0))
  | 0 => hb
  | k + 1 => by
    have h := st_SK hb k
    show Race.SK (lam d0 (st b (List.replicate k d0)))
    repeat first | exact h | constructor
theorem down_SK (k : Nat) : Race.SK (Down k) := by
  have h : Race.SK (st (ba S (rx K)) (List.replicate k d0)) := st_SK (by repeat constructor) k
  unfold Down
  repeat first | exact h | constructor
theorem down_oneK (k : Nat) : Race.nK (Down k) = 1 := by
  have h : ∀ k, Race.nK (st (ba S (rx K)) (List.replicate k d0)) = 1 := fun k => by
    induction k with
    | zero => rfl
    | succ k ih =>
      show 0 + (0 + (0 + (0 + (0 + Race.nK (st (ba S (rx K)) (List.replicate k d0)))))) = 1
      omega
  show 0 + Race.nK (st (ba S (rx K)) (List.replicate k d0)) = 1
  rw [h]

/-! ## The popped letter is gone -/

theorem nt_app {f a : Term} (h : ¬ Tower a) : ¬ Tower (f ⬝ a) := fun h' => by cases h' with | app h' => exact h h'
theorem nt_two (f a b : Term) : ¬ Tower (f ⬝ a ⬝ b) := fun h => by cases h
/-- As `Stk.visit`, with what is written independent of the entries below, and no tower if the visitor is none. -/
theorem visit_nt {b N : Term} {cs : List Term} {w f a o : Nat} (h : Stk b cs w f a o N) : ∀ {κ : Nat} {V : Term}, Kd κ V → ¬ Tower V → ∃ G, ¬ Tower G ∧
    ∀ r, ∃ r', Hd (w + κ * a + o) (on (N ⬝ V) r) (on (b ⬝ G) r') := by
  induction h with
  | base => exact fun _ hV => ⟨_, hV, fun r => ⟨r, .refl _⟩⟩
  | push c _ ih =>
    intro κ V _ _
    obtain ⟨G, hG, h2⟩ := ih (hq_ly _ _ _) (nt_two _ _ _)
    refine ⟨G, hG, fun r => ?_⟩
    obtain ⟨r₁, h1⟩ := lam_rule c _ V r
    obtain ⟨r', h3⟩ := h2 r₁
    exact ⟨r', (h1.trans h3).cast (by rw [Nat.mul_zero]; omega)⟩
  | pack u _ ih =>
    intro κ V hV hT
    obtain ⟨G, hG, h2⟩ := ih hV hT
    refine ⟨G, hG, fun r => ?_⟩
    obtain ⟨r₁, h1⟩ := hV _ u r
    obtain ⟨r', h3⟩ := h2 r₁
    exact ⟨r', (h1.trans h3).cast (by rw [Nat.mul_succ]; omega)⟩
  | rest n _ ih =>
    intro κ V hV hT
    obtain ⟨G, hG, h2⟩ := ih hV hT
    refine ⟨G, hG, fun r => ?_⟩
    obtain ⟨r', h3⟩ := h2 ((n ⬝ V) :: r)
    exact ⟨r', (((TruePop.rest_rule _ n V).apps r).trans h3).cast (by omega)⟩
/-- **What lies below a visited stack never matters.** -/
theorem below {e C N V : Term} {cs : List Term} {w f a o κ : Nat} (h : Stk (ba e C) cs w f a o N) (hV : Kd κ V) (hT : ¬ Tower V) (r r' : List Term) :
    Hits (on (N ⬝ V) r) ↔ Hits (on (N ⬝ V) r') := by
  obtain ⟨G, hG, h1⟩ := visit_nt h hV hT
  obtain ⟨r₁, a1⟩ := h1 r
  obtain ⟨r₂, a2⟩ := h1 r'
  obtain ⟨s₁, b1⟩ := base_rule e C G r₁
  obtain ⟨s₂, b2⟩ := base_rule e C G r₂
  exact (Forget.hits_hd (a1.trans b1)).trans ((Travel.two_hits hG (nn_nt _) (nt_app (nt_app (nn_nt _))) s₁ s₂).trans (Forget.hits_hd (a2.trans b2)).symm)
/-- **The popped letter is gone** for these visitors: in the rest `S N n` the term `n`, which alone holds it, never matters. -/
theorem rest_blind {e C N V : Term} {cs : List Term} {w f a o κ : Nat} (h : Stk (ba e C) cs w f a o N) (hV : Kd κ V) (hT : ¬ Tower V) (n n' : Term) (r r' : List Term) :
    Hits (on (S ⬝ N ⬝ n ⬝ V) r) ↔ Hits (on (S ⬝ N ⬝ n' ⬝ V) r') :=
  (Forget.hits_hd ((TruePop.rest_rule N n V).apps r)).trans ((below h hV hT (n ⬝ V :: r) (n' ⬝ V :: r')).trans (Forget.hits_hd ((TruePop.rest_rule N n' V).apps r')).symm)

/-! ## What `Stk` says -/

/-- **On a base `ba e C` the term determines the codes and all counts.** -/
theorem Stk_det {e C N : Term} {cs : List Term} {w f a o : Nat} (h : Stk (ba e C) cs w f a o N) :
    ∀ {cs' w' f' a' o'}, Stk (ba e C) cs' w' f' a' o' N → cs = cs' ∧ w = w' ∧ f = f' ∧ a = a' ∧ o = o' := by
  have key : ∀ {cs w f a o x}, ¬ Stk (ba e C) cs w f a o (S ⬝ x) := fun h => by
    generalize hN : S ⬝ _ = N at h
    cases h <;> exact nomatch hN
  induction h with
  | base =>
    intro _ _ _ _ _ h'
    generalize hN : ba e C = N at h'
    cases h' with
    | base => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | push => exact nomatch hN
    | pack => exact nomatch hN
    | rest n h => cases hN; exact absurd h key
  | push c h ih =>
    intro _ _ _ _ _ h'
    generalize hN : lam c _ = N at h'
    cases h' with
    | base => exact nomatch hN
    | push c' h2 => cases hN; obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := ih h2; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | pack => exact nomatch hN
    | rest n h2 => cases hN; exact absurd h2 key
  | pack u h ih =>
    intro _ _ _ _ _ h'
    generalize hN : hq _ u = N at h'
    cases h' with
    | base => exact nomatch hN
    | push => exact nomatch hN
    | pack u' h2 => cases hN; obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := ih h2; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | rest n h2 => exact nomatch hN
  | rest n h ih =>
    intro _ _ _ _ _ h'
    generalize hN : S ⬝ _ ⬝ n = N at h'
    cases h' with
    | base => cases hN; exact absurd h key
    | push c h2 => cases hN; exact absurd h key
    | pack => exact nomatch hN
    | rest n' h2 => cases hN; obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := ih h2; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
/-- On other bases it does not: one term, the codes `[c]` and `[]`. -/
theorem Stk_two (c : Term) : ∃ N w f w' f', Stk (S ⬝ F1) [c] w f 0 0 N ∧ Stk (S ⬝ F1) [] w' f' 0 1 N :=
  ⟨lam c (S ⬝ F1), _, _, _, _, .push c .base, .rest _ .base⟩

/-- A code that tells a stack from the same stack under a wrapper `hq`. -/
def tl (E : Term) : Term := S ⬝ U (S ⬝ (T3 ⬝ E)) OpenLetter.g
/-- Two stacks with the codes `tl K`, `I`; the second has a wrapper between the letters. -/
def n1 : Term := lam (tl K) (lam I (ba S rdt))
def n2 : Term := lam (tl K) (hq (lam I (ba S rdt)) (J rdt ⬝ (S ⬝ S)))
theorem same_codes : (∃ w f a o, Stk (ba S rdt) [tl K, I] w f a o n1) ∧ ∃ w f a o, Stk (ba S rdt) [tl K, I] w f a o n2 :=
  ⟨⟨_, _, _, _, .push _ (.push _ .base)⟩, ⟨_, _, _, _, .push _ (.pack _ (.push _ .base))⟩⟩
def hdI : Term → Bool
  | .I => true
  | .app f _ => hdI f
  | _ => false
theorem hdI_not : ∀ {t : Term}, hdI t = true → hdS t = false ∧ hdK t = false
  | .I, _ => ⟨rfl, rfl⟩
  | .app f _, h => hdI_not (t := f) h
  | .S, h => nomatch h
  | .K, h => nomatch h
theorem any_hd {p : Term → Bool} {n : Nat} {t : Term} (h : (runH n t).any p = true) : ∃ v, Hd n t v ∧ p v = true := by
  cases e : runH n t with
  | none => rw [e] at h; exact nomatch h
  | some v => rw [e] at h; exact ⟨v, .of_runH e, h⟩
set_option maxRecDepth 100000 in
theorem run1 : (runH 340 (F2 ⬝ n1)).any hdI = true := by rfl
set_option maxRecDepth 100000 in
theorem run2 : (runH 325 (F2 ⬝ n2)).any hdK = true := by rfl
/-- **The same base, the same program, the same codes, two verdicts.** -/
theorem told_apart : ¬ Hits (F2 ⬝ n1) ∧ Hits (F2 ⬝ n2) := by
  obtain ⟨v, h1, h2⟩ := any_hd run1
  obtain ⟨w, h3, h4⟩ := any_hd run2
  refine ⟨fun hh => ?_, _, w, h3, h4⟩
  obtain ⟨N, x, e, hx⟩ := (Forget.hits_hd h1).1 hh
  have h0 : N = 0 := Nat.le_zero.1 (hd_le e (.refl v) (hdI_not h2).1)
  subst h0
  cases e
  rw [(hdI_not h2).2] at hx
  cases hx

/-! ## A code that replaces itself -/

/-- Takes its letter off, puts one with the code `c` on, and returns. -/
def rp (c : Term) : Term := S ⬝ U S (pw c F2)
theorem replace_run {e C N : Term} {cs : List Term} {w f a o : Nat} (h : Stk (ba e C) cs w f a o N) (c n : Term) (r : List Term) : ∃ u r',
    Stk (ba e C) (c :: cs) (w + 9 * a + (o + 1) + 37) (f + 6) 0 0 (lam c (S ⬝ N ⬝ n)) ∧
    Hd (103 + w + f + 9 * a + o) (on (rp c ⬝ n ⬝ (S ⬝ N ⬝ n)) r) (on (C ⬝ pk2 (lam c (S ⬝ N ⬝ n)) u) r') := by
  have h1 : Hd 1 (rp c ⬝ n ⬝ (S ⬝ N ⬝ n)) (U S (pw c F2) ⬝ (S ⬝ N ⬝ n) ⬝ (n ⬝ (S ⬝ N ⬝ n))) := .of_runH rfl
  obtain ⟨r₁, h2⟩ := push_any c F2 (S ⬝ N ⬝ n) ((n ⬝ (S ⬝ N ⬝ n)) :: r)
  have hs := (h.rest n).push c
  obtain ⟨u, r', h3⟩ := launchS hs r₁
  exact ⟨u, r', hs, (((h1.apps r).trans h2).trans h3).cast (by omega)⟩

/-! ## Another program reads the oldest letter -/

def mo : Term := S ⬝ (S ⬝ S) ⬝ S
/-- From its first call the program starts the number on the rest of the oldest letter. -/
theorem mo_in (e d y A q : Term) (r : List Term) : ∃ r',
    Hd 40 (on (mo ⬝ pk2 y (J mo ⬝ ly (ph d (ba e mo)) A q) ⬝ (ly (ph d (ba e mo)) A q ⬝ pk2 y (J mo ⬝ ly (ph d (ba e mo)) A q))) r)
      (on (y ⬝ (S ⬝ ba e mo ⬝ pk2 y (J mo ⬝ ly (ph d (ba e mo)) A q))) r') := by
  have h : ∃ l, Hd 40 (mo ⬝ pk2 y (J mo ⬝ ly (ph d (ba e mo)) A q) ⬝ (ly (ph d (ba e mo)) A q ⬝ pk2 y (J mo ⬝ ly (ph d (ba e mo)) A q)))
      (on (y ⬝ (S ⬝ ba e mo ⬝ pk2 y (J mo ⬝ ly (ph d (ba e mo)) A q))) l) := ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
/-- What the oldest code gets: the visitor, and the base under a wrapper. -/
def wk (H : Term) : Term := S ⬝ nn (J mo ⬝ nn (J mo ⬝ H))
set_option maxRecDepth 4000 in
theorem mo_out (e d P A q w : Term) (r : List Term) : ∃ r',
    Hd 83 (on (S ⬝ ba e mo ⬝ P ⬝ nn (J mo ⬝ ly (ph d (ba e mo)) A q) ⬝ w) r)
      (on (d ⬝ wk (ly (ph d (ba e mo)) A q) ⬝ (S ⬝ ba e mo ⬝ wk (ly (ph d (ba e mo)) A q))) r') := by
  have h : ∃ l, Hd 83 (S ⬝ ba e mo ⬝ P ⬝ nn (J mo ⬝ ly (ph d (ba e mo)) A q) ⬝ w)
      (on (d ⬝ wk (ly (ph d (ba e mo)) A q) ⬝ (S ⬝ ba e mo ⬝ wk (ly (ph d (ba e mo)) A q))) l) := ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
/-- **The OLDEST code is called**, whatever number stands on its letter. -/
theorem oldest {e d y : Term} {w f : Nat} (h : Nu (lam d (ba e mo)) w f y) (r : List Term) : ∃ H r',
    Hd (267 + 2 * (w + f)) (on (F2 ⬝ y) r) (on (d ⬝ wk H ⬝ (S ⬝ ba e mo ⬝ wk H)) r') := by
  obtain ⟨r₁, h1⟩ := Launch.start y r
  obtain ⟨G, r₂, hG, h2⟩ := h (bt2 y) r₁
  obtain ⟨r₃, h3⟩ := lam_rule d (ba e mo) G r₂
  obtain ⟨r₄, h4⟩ := base_rule e mo (zl d (ba e mo) G) r₃
  obtain ⟨q, r₅, h5⟩ := ((fall_ly _ G _).trans hG) (J mo ⬝ zl d (ba e mo) G) _ r₄
  obtain ⟨r₆, h6⟩ := bottom y mo (zl d (ba e mo) G) (q :: r₅)
  obtain ⟨r₇, h7⟩ := mo_in e d y G _ r₆
  obtain ⟨G', r₈, hG', h8⟩ := h _ r₇
  obtain ⟨r₉, h9⟩ := lam_rule d (ba e mo) G' r₈
  obtain ⟨s₁, k1⟩ := base_rule e mo (zl d (ba e mo) G') r₉
  obtain ⟨q', s₂, k2⟩ := ((fall_ly _ G' _).trans hG') (J mo ⬝ zl d (ba e mo) G') _ s₁
  obtain ⟨r', k3⟩ := mo_out e d _ G' _ q' s₂
  exact ⟨_, r', ((((((((((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans h7).trans h8).trans h9).trans k1).trans k2).trans k3)).cast (by omega)⟩
theorem nu_st (b d : Term) : ∀ cs : List Term, Nu (lam d b) (37 * cs.length) (6 * cs.length) (st b (cs ++ [d]))
  | [] => .zero _
  | c :: cs => nu_lam (nu_st b d cs) c
/-- **On a literal stack** with the codes `cs` above the oldest one, `d`: for `k = cs.length + 1` letters at step `181 + 86 k`. -/
theorem oldest_st (e d : Term) (cs : List Term) (r : List Term) : ∃ H r',
    Hd (181 + 86 * (cs.length + 1)) (on (F2 ⬝ st (ba e mo) (cs ++ [d])) r) (on (d ⬝ wk H ⬝ (S ⬝ ba e mo ⬝ wk H)) r') :=
  let ⟨H, r', h⟩ := oldest (nu_st (ba e mo) d cs) r
  ⟨H, r', h.cast (by omega)⟩

/-! ## The rest in an answer of `Launch` -/

/-- The rest in an answer on the visitor `S`, with one entry below: `y` gets `S S u S`. -/
theorem eps_S (y u z : Term) : ∃ l, Hd 7 (hh y ⬝ nn u ⬝ S ⬝ z) (on (y ⬝ (nn u ⬝ S)) l) := ⟨[_, _, _], .of_runH rfl⟩
theorem eps_call (x y u v a b : Term) (r : List Term) : ∃ r',
    Hd 12 (on (nn u ⬝ S ⬝ nn v ⬝ (Launch.tx x y ⬝ nn v ⬝ (nn u ⬝ S ⬝ nn v)) ⬝ a ⬝ b) r) (on (x ⬝ nn v ⬝ (hh y ⬝ nn v)) r') := by
  have h : ∃ l, Hd 12 (nn u ⬝ S ⬝ nn v ⬝ (Launch.tx x y ⬝ nn v ⬝ (nn u ⬝ S ⬝ nn v)) ⬝ a ⬝ b) (on (x ⬝ nn v ⬝ (hh y ⬝ nn v)) l) := by
    first | exact ⟨[_, _, _, _, _, _, _], .of_runH rfl⟩ | exact ⟨[_, _, _, _, _, _, _, _], .of_runH rfl⟩ | exact ⟨[_, _, _, _, _, _], .of_runH rfl⟩ | exact ⟨[_, _, _, _, _], .of_runH rfl⟩ | exact ⟨[_, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
/-- **So the next letter is read**, with its rest. -/
theorem eps_reads {e C y : Term} {w f : Nat} (h : Nu (ba e C) w f y) (x u z : Term) (r : List Term) : ∃ G r',
    Hd (58 + w + f) (on (hh (xi x y) ⬝ nn u ⬝ S ⬝ z) r) (on (x ⬝ nn (J C ⬝ G) ⬝ (hh y ⬝ nn (J C ⬝ G))) r') := by
  obtain ⟨l, h0⟩ := eps_S (xi x y) u z
  obtain ⟨r₂, h2⟩ := xi_rule x y (nn u ⬝ S) (l ++ r)
  obtain ⟨G, r₃, hG, h3⟩ := h (gx x y (nn u ⬝ S)) r₂
  obtain ⟨r₄, h4⟩ := base_rule e C G r₃
  obtain ⟨q, r₅, h5⟩ := hG (J C ⬝ G) _ r₄
  obtain ⟨a, b, h6⟩ := xi_fall x y (nn u ⬝ S) (J C ⬝ G)
  obtain ⟨r', h7⟩ := eps_call x y u (J C ⬝ G) a b (q :: r₅)
  exact ⟨G, r', (((((((over h0 r).trans h2).trans h3).trans h4).trans h5).trans (h6.apps (q :: r₅))).trans h7).cast (by omega)⟩

end StackStop
