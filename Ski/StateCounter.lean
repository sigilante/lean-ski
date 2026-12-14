import Ski.FirstReader
import Ski.TableStrength
open Term HnfS

/-!
# One counter with two states that also writes (UNIV-P4-FEEDBACK §155, review)

Notes: `notes/UNIV-P4-FEEDBACK.md` §155 with its review; the round is the reviewer's.

The automata of `FirstReader` only take letters off.  Their actions can also push, with `StackTable.mu_push`, and the pushed letters are of the same kind.

* **The table** `tw t c E`: in the state `s` one letter `mu` is taken off, `c s` letters are put on, and the next state is `t s`.  `t` and `c` are any functions of the two states, `E` is the exit.  It is one program, in the base.
* **A round** (`round_w`) and **any number of rounds** (`Goes`, `runs`): as long as the stack is not empty, the run follows the table, for every number of rounds.
* **The exit** (`exits`): if the table empties the stack after `k` rounds, the run comes to `E`, for every `E`.
* **The program is written once** (`calls`, `exit_calls`).  With a label in the place of the program in the base there is one call for each round; if the stack gets empty after `k` rounds, there are `k + 2` calls in all, one for the action on the empty stack and one for the exit.
  The labelled run has the atom `I` as exit.  `exit_calls` carries the steps over to the machine with any exit `u`.  For `c = 0` this is the machine of `FirstReader` (`tw_zero`, `machine_calls`).

**What this is not.**  There is one counter and no symbol: the letters are all equal.  On the empty stack the table is left; nothing here lets it go on from there, and `E` is not shown to learn the last state.  That such a machine stops iff its table empties the stack is not stated.
There is no second store, and nothing is said about universality.
-/

namespace StateCounter
open OpenLetter hiding G
open OwnRacer hiding G
open S10 ParityReader ParityStack SteeredLoop RaceRound SelfStop PushPop
open SameCopy hiding pr
open Launch hiding push_rule read_top decides wd er
open TruePop hiding rest_rule
open StackTable (mu tb pmu mu_push on_empty pre)
open MuPair (mus)
open TableStrength (run_erD er_on)
open FirstReader hiding round rounds machine calls calls_all

/-- Pushes `k` letters, then `M`. -/
def pus (M : Term) : Nat → Term
  | 0 => M
  | k + 1 => pmu (pus M k)
theorem pus_run {b : Term} (M : Term) : ∀ (k : Nat) {m w f j o : Nat} {N : Term}, Ms b m w f j o N → ∀ r, ∃ w' f' j' o' N' r', Ms b (m + k) w' f' j' o' N' ∧ Hd (16 * k) (on (pus M k ⬝ N) r) (on (M ⬝ N') r')
  | 0, _, _, _, _, _, N, h, r => ⟨_, _, _, _, N, r, h, .refl _⟩
  | k + 1, m, _, _, _, _, N, h, r => by
    obtain ⟨r₁, h1⟩ := mu_push (pus M k) N r
    obtain ⟨w', f', j', o', N', r', h2, h3⟩ := pus_run M k (.push h) r₁
    exact ⟨w', f', j', o', N', r', by rw [show m + (k + 1) = m + 1 + k by omega]; exact h2, (h1.trans h3).cast (by omega)⟩
/-- What follows the pop in the state `s`. -/
def nx (t : Bool → Bool) (c : Bool → Nat) (s : Bool) : Term := pus (Fs (t s)) (c s)
/-- **The table with writes**: in the state `s` one letter off, `c s` letters on, next state `t s`. -/
def tw (t : Bool → Bool) (c : Bool → Nat) (E : Term) : Term := tb (LQ (nx t c false)) (LQ (nx t c true)) E
theorem tw_act (t : Bool → Bool) (c : Bool → Nat) (s : Bool) : (if s then LQ (nx t c true) else LQ (nx t c false)) = LQ (nx t c s) := by cases s <;> rfl
/-- Without writes it is the table of `FirstReader`. -/
theorem tw_zero (t : Bool → Bool) (E : Term) : tw t (fun _ => 0) E = ta t E := rfl

/-- **One round**, on every stack of the class with a letter. -/
theorem round_w {e E b N : Term} {m w f j o wb fb : Nat} {t : Bool → Bool} {c : Bool → Nat} (hb : Nu (ba e (tw t c E)) wb fb b) (s : Bool) (h : Ms b (m + 1) w f j o N) (r : List Term) :
    ∃ n w' f' j' o' N' r', 0 < n ∧ Ms b (m + c s) w' f' j' o' N' ∧ Hd n (on (Fs s ⬝ N) r) (on (Fs (t s) ⬝ N') r') := by
  obtain ⟨h', r₁, hh, h1⟩ := call hb s h r
  rw [tw_act] at h1
  obtain ⟨_, _, _, _, _, _, h2⟩ := pop hb hh
  obtain ⟨N₁, r₂, hN, h3⟩ := h2 (nx t c s) r₁
  obtain ⟨w', f', j', o', N', r', h4, h5⟩ := pus_run (Fs (t s)) (c s) hN r₂
  exact ⟨_, w', f', j', o', N', r', by omega, h4, (h1.trans h3).trans h5⟩

/-- `Goes t c k s m s' m'`: from the state `s` and the number `m` the table comes to `s'` and `m'` in `k` rounds, and the number is not `0` at the start of any of them. -/
inductive Goes (t : Bool → Bool) (c : Bool → Nat) : Nat → Bool → Nat → Bool → Nat → Prop
  | zero (s m) : Goes t c 0 s m s m
  | succ {k s m s' m'} : Goes t c k (t s) (m + c s) s' m' → Goes t c (k + 1) s (m + 1) s' m'
/-- **Any number of rounds.** -/
theorem runs {e E b : Term} {wb fb : Nat} {t : Bool → Bool} {c : Bool → Nat} (hb : Nu (ba e (tw t c E)) wb fb b) {k m m' : Nat} {s s' : Bool} (g : Goes t c k s m s' m') :
    ∀ {w f j o : Nat} {N : Term}, Ms b m w f j o N → ∀ r, ∃ n w' f' j' o' N' r', k ≤ n ∧ Ms b m' w' f' j' o' N' ∧ Hd n (on (Fs s ⬝ N) r) (on (Fs s' ⬝ N') r') := by
  induction g with
  | zero => exact fun h r => ⟨0, _, _, _, _, _, r, Nat.le_refl _, h, .refl _⟩
  | succ _ ih =>
    intro w f j o N h r
    obtain ⟨_, _, _, _, _, _, r₁, h0, h1, h2⟩ := round_w hb _ h r
    obtain ⟨_, w', f', j', o', N', r', hn, h3, h4⟩ := ih h1 r₁
    exact ⟨_, w', f', j', o', N', r', by omega, h3, h2.trans h4⟩
/-- **The exit**: if the table empties the stack, the run from the literal stack comes to `E`, any term. -/
theorem exits (e E : Term) {t : Bool → Bool} {c : Bool → Nat} {k m : Nat} {s s' : Bool} (g : Goes t c k s m s' 0) (r : List Term) :
    ∃ n v r', k ≤ n ∧ Hd n (on (Fs s ⬝ mus (ba e (tw t c E)) m) r) (on (E ⬝ nn v) r') := by
  obtain ⟨_, _, _, _, _, _, r₁, hn, h1, h2⟩ := runs (Nu.zero _) g (ms_mus _ m) r
  obtain ⟨h', r₂, hh, h3⟩ := call (Nu.zero _) s' h1 r₁
  rw [tw_act] at h3
  obtain ⟨v, r₃, h4⟩ := pop_empty hh _ r₂
  obtain ⟨r', h5⟩ := on_empty _ _ E v (_ :: r₃)
  exact ⟨_, v, r', by omega, ((h2.trans h3).trans h4).trans h5⟩

/-! ## The calls of the one written program -/

/-- **One call for each round**, and one for the action after the last.  The label `K` stands for the program in the base. -/
theorem calls (e E : Term) {t : Bool → Bool} {c : Bool → Nat} {k m m' : Nat} {s s' : Bool} (g : Goes t c k s m s' m') : ∀ {w f j o : Nat} {N : Term}, Ms (ba e K) m w f j o N → ∀ r, ∃ n w' f' j' o' h' r',
    Ms (ba e K) m' w' f' j' o' h' ∧ Run (tw t c E) (k + 1) n (on (Fs s ⬝ N) r) (on (LQ (nx t c s') ⬝ h') r') := by
  induction g with
  | zero s m =>
    intro w f j o N h r
    obtain ⟨u, r₁, h1⟩ := report (Nu.zero _) s h r
    obtain ⟨h', r₂, hh, h2⟩ := answer (Nu.zero _) (LQ (nx t c false)) (LQ (nx t c true)) E s h u r₁
    rw [tw_act] at h2
    exact ⟨_, _, _, _, _, h', r₂, hh, .call h1 (ReturnBase.hdK_eq r₁ _) (by rw [unl_on]; exact .hd h2)⟩
  | @succ k s m s' m' _ ih =>
    intro w f j o N h r
    obtain ⟨u, r₁, h1⟩ := report (Nu.zero _) s h r
    obtain ⟨h', r₂, hh, h2⟩ := answer (Nu.zero _) (LQ (nx t c false)) (LQ (nx t c true)) E s h u r₁
    rw [tw_act] at h2
    obtain ⟨_, _, _, _, _, _, h3⟩ := pop (Nu.zero _) hh
    obtain ⟨N₁, r₃, hN, h4⟩ := h3 (nx t c s) r₂
    obtain ⟨_, _, _, _, N₂, r₄, hN', h5⟩ := pus_run (Fs (t s)) (c s) hN r₃
    obtain ⟨n, w', f', j', o', h'', r', h6, h7⟩ := ih hN' r₄
    exact ⟨_, w', f', j', o', h'', r', h6, .call h1 (ReturnBase.hdK_eq r₁ _) (by rw [unl_on]; exact pre ((h2.trans h4).trans h5) h7)⟩

theorem pus_pure {M : Term} (h : PureS M) : ∀ k, PureS (pus M k)
  | 0 => h
  | k + 1 => by
    have := pus_pure h k
    show PureS (pmu (pus M k))
    repeat first | exact this | constructor
theorem nx_pure (t : Bool → Bool) (c : Bool → Nat) (s : Bool) : PureS (LQ (nx t c s)) := by
  have h : PureS (nx t c s) := pus_pure (by cases t s <;> repeat constructor) _
  show PureS (LQ _)
  repeat first | exact h | constructor
theorem er_tw (t : Bool → Bool) (c : Bool → Nat) (D u : Term) : er D u (tw t c I) = tw t c u := by
  show tb (er D u (LQ (nx t c false))) (er D u (LQ (nx t c true))) u = _
  rw [er_pure u (nx_pure t c false), er_pure u (nx_pure t c true)]; rfl
theorem er_start (s : Bool) (m : Nat) (D u : Term) : er D u (Fs s ⬝ mus (ba S K) m) = Fs s ⬝ mus (ba S D) m := by
  have h : er D u (mus (ba S K) m) = mus (ba S D) m := by
    induction m with
    | zero => rfl
    | succ m ih => show mu (er D u (mus (ba S K) m)) = _; rw [ih]; rfl
  show er D u (Fs s) ⬝ _ = _
  rw [h]; cases s <;> rfl
/-- **The calls and the exit.**  If the table empties the stack after `k` rounds, the labelled run makes `k + 2` calls, comes to its exit `I` and makes no more; and the machine with any exit `u` comes to `u` in the same number of steps. -/
theorem exit_calls {t : Bool → Bool} {c : Bool → Nat} {k m : Nat} {s s' : Bool} (g : Goes t c k s m s' 0) (u : Term) : ∃ n,
    (∃ v r, Run (tw t c I) (k + 2) n (Fs s ⬝ mus (ba S K) m) (on (I ⬝ nn v) r)) ∧
    (∀ {q n' v}, Run (tw t c I) q n' (Fs s ⬝ mus (ba S K) m) v → q ≤ k + 2 ∧ n' ≤ n) ∧
    ∃ v r, Hd n (Fs s ⬝ mus (ba S (tw t c u)) m) (on (u ⬝ nn v) r) := by
  obtain ⟨_, _, _, _, _, h', r₁, hh, h1⟩ := calls S I g (ms_mus _ m) []
  obtain ⟨v, r₂, h2⟩ := pop_empty hh _ r₁
  have h3 := (h1.snoc h2).next (ReturnBase.hdK_eq _ _)
  rw [unl_on] at h3
  obtain ⟨r₃, h4⟩ := on_empty _ _ I v _
  have h5 := h3.snoc h4
  have h6 := run_erD u (er_tw t c (tw t c u) u) h5
  rw [show on (Fs s ⬝ mus (ba S K) m) [] = Fs s ⬝ mus (ba S K) m from rfl, er_start, er_on] at h6
  exact ⟨_, ⟨v, r₃, h5⟩, fun h => h5.stuck (ReturnBase.hdS_eq r₃ (I ⬝ nn v)) (ReturnBase.hdK_eq r₃ (I ⬝ nn v)) h, _, _, h6⟩

theorem goes_down (t : Bool → Bool) : ∀ (m : Nat) (s : Bool), Goes t (fun _ => 0) m s m (go t m s) 0
  | 0, s => .zero s 0
  | m + 1, s => .succ (goes_down t m (t s))
/-- **The machine of `FirstReader` with any exit**: `m + 2` calls in the labelled run, and the same number of steps to the exit `u`. -/
theorem machine_calls (t : Bool → Bool) (m : Nat) (s : Bool) (u : Term) : ∃ n,
    (∃ v r, Run (ta t I) (m + 2) n (Fs s ⬝ mus (ba S K) m) (on (I ⬝ nn v) r)) ∧
    (∀ {q n' v}, Run (ta t I) q n' (Fs s ⬝ mus (ba S K) m) v → q ≤ m + 2 ∧ n' ≤ n) ∧
    ∃ v r, Hd n (Fs s ⬝ mus (ba S (ta t u)) m) (on (u ⬝ nn v) r) := exit_calls (goes_down t m s) u
end StateCounter
