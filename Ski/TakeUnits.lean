import Ski.CounterTransfer
open Term HnfS

/-!
# Units that can be taken one by one (UNIV-P4-FEEDBACK §175, §176)

Notes: `notes/UNIV-P4-FEEDBACK.md` §175 (TAKE FROM B), §176.

In `CounterTransfer` one visitor walks through the second store and calls the same text at every unit.  Here a text is called at a unit and starts a NEW visitor, with another text, on what is below.

* **The written unit** `kc N`, 8 leaves on any `N`.  A closed program writes it on any term in 6 steps (`put_kc`).  The text `tp M` (27 leaves on `M`), brought by a visitor, takes it and sends a new visitor with `M` to `N`, in 71 steps (`take_kc`).
* **The unit of a pop** `tk bt N y u`.  The reader `vt G h` leaves it: at a letter `mu y` it calls `G` on it (`pop`).  It is a pair: visitors that call their first argument go to `y` (`first`).  The text `tp M` takes it in 152 steps (`take`).
* **AGAIN AND AGAIN** (`takes`): from any store of `m` units of both kinds, in any order, one run: `m` texts take one unit each, and then `q` gets a visitor with the text that is left.  So with `tps M (m + k)` against `m` units, `k` texts are left.  For the bottom `I` the number `m` is determined by the store (`un_unique`).

**What this is not.**
* The units are given, or written one by one by programs.  No loop makes them: no closed program is known that starts the reader `vt` on a pair that holds it, and `kc` in the place of the unit `en` of `CounterTransfer` is not shown to work (by hand it does not, §176).
* The store of `takes` is given to the run.  Nothing here transfers a number and then takes from it.
* The program `tps M m` is `m` texts, one inside the other.  It is used up, and no program is fetched again.
* With fewer texts than units the rest of the store gets the visitor with `M` (`un_more`); nothing is said about what `M` does there.
* Nothing is said about universality.
-/

namespace TakeUnits
open OpenLetter hiding G
open OwnRacer hiding G
open S10 ParityReader ParityStack SteeredLoop RaceRound SelfStop SameCopy PushPop
open Launch hiding push_rule read_top decides wd
open TruePop hiding rest_rule
open StackTable (mu fm)
open FirstReader (Pk hl re at_letter)
open LastingPair (cv wk ck hl_second)
open CounterTransfer (bt hdm_S hdm_on on_inj)

/-- The reader; `G` is what it calls on the new pair. -/
def vt (G h : Term) : Term := FirstReader.vb (S ⬝ (S ⬝ (S ⬝ G)) ⬝ (S ⬝ h))
/-- The rest of a read by `vt`. -/
def bb (G N y u : Term) : Term := S ⬝ re y (vt G N) u
/-- **The unit that a pop leaves** on `N`; it is a pair with first side `y`. -/
def tk (G N y u : Term) : Term := bb G N y u ⬝ (S ⬝ N ⬝ bb G N y u)
/-- **The unit that a program writes** on `N`: closed prefixes, 8 leaves. -/
def kc (N : Term) : Term := S ⬝ S ⬝ S ⬝ (T3 ⬝ (S ⬝ N))
/-- The text that takes one unit and goes on with `M`. -/
def tp (M : Term) : Term := cv (S ⬝ ck M)
set_option maxRecDepth 16000
/-- The read at a letter. -/
theorem read (G h y u : Term) (r : List Term) : ∃ r', Hd 66 (on (vt G h ⬝ nn u ⬝ (fm y ⬝ nn u ⬝ (vt G h ⬝ nn u))) r) (on (G ⬝ tk G h y u) r') := by
  have h : ∃ l, Hd 66 (vt G h ⬝ nn u ⬝ (fm y ⬝ nn u ⬝ (vt G h ⬝ nn u))) (on (G ⬝ tk G h y u) l) := ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
/-- **The pop**: at a letter the reader calls `G` on the new pair, for every `G` and every old pair `h`. -/
theorem pop {e c y : Term} {w f : Nat} (hy : Ln (ba e c) w f y) (G h : Term) (r : List Term) : ∃ n u r', Hd n (on (mu y ⬝ vt G h) r) (on (G ⬝ tk G h y u) r') := by
  obtain ⟨u, r₁, h1⟩ := at_letter hy (vt G h) r
  obtain ⟨r₂, h2⟩ := read G h y u r₁
  exact ⟨_, u, r₂, h1.trans h2⟩
/-- Visitors of the first kind go to the first store. -/
theorem first {κ : Nat} {V : Term} (hV : Pk κ V) (G N y u : Term) (r : List Term) : ∃ r', Hd (6 + κ) (on (tk G N y u ⬝ V) r) (on (y ⬝ V) r') := by
  have h1 : Hd 1 (tk G N y u ⬝ V) (re y (vt G N) u ⬝ V ⬝ (S ⬝ N ⬝ bb G N y u ⬝ V)) := .of_runH rfl
  obtain ⟨r₂, h2⟩ := hV.hold y (nn u ⬝ (vt G N ⬝ nn u)) (_ :: r)
  exact ⟨r₂, ((h1.apps r).trans h2).cast (by omega)⟩
/-- **ONE UNIT TAKEN**, from a unit of a pop, with the loader `CounterTransfer.bt` in it: the text is called once, after 94 steps (`take_once`), and starts a NEW visitor, with the text `M` and a holder `e`, on `N`. -/
theorem take (N y u M i : Term) (r : List Term) : ∃ e r', Hd 152 (on (tk bt N y u ⬝ cv (wk (tp M) i)) r) (on (N ⬝ cv (wk M e)) r') := by
  have h : ∃ e l, Hd 152 (tk bt N y u ⬝ cv (wk (tp M) i)) (on (N ⬝ cv (wk M e)) l) := ⟨_, [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  obtain ⟨e, l, h⟩ := h
  exact ⟨e, _, over h r⟩
/-- The call itself, for every text `P`. -/
theorem take_call (N y u P i : Term) (r : List Term) : ∃ r', Hd 94 (on (tk bt N y u ⬝ cv (wk P i)) r) (on P r') := by
  have h : ∃ l, Hd 94 (tk bt N y u ⬝ cv (wk P i)) (on P l) := ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
/-- In the whole take the text is called exactly once: a run with the mark `K` in its place. -/
theorem take_once (N y u M i : Term) : ∃ e r', Run (tp M) 1 152 (tk bt N y u ⬝ cv (wk K i)) (on (N ⬝ cv (wk M e)) r') := by
  have h : ∃ l e l', Hd 94 (tk bt N y u ⬝ cv (wk K i)) (on K l) ∧ Hd 58 (on (tp M) l) (on (N ⬝ cv (wk M e)) l') :=
    ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _, [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl, .of_runH rfl⟩
  obtain ⟨l, e, l', h1, h2⟩ := h
  exact ⟨e, l', .call h1 (ReturnBase.hdK_eq l K) (by rw [unl_on]; exact .hd h2)⟩
/-- The same from a written unit. -/
theorem take_kc (N M i : Term) (r : List Term) : ∃ e r', Hd 71 (on (kc N ⬝ cv (wk (tp M) i)) r) (on (N ⬝ cv (wk M e)) r') := by
  have h : ∃ e l, Hd 71 (kc N ⬝ cv (wk (tp M) i)) (on (N ⬝ cv (wk M e)) l) := ⟨_, [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  obtain ⟨e, l, h⟩ := h
  exact ⟨e, _, over h r⟩
/-- `q` under `m` units, of both kinds in any order; under the units of pops there may be terms `S N n` that pass every visitor, as the loop makes them, and the holder `hl` of the first pair. -/
inductive Un (q : Term) : Nat → Term → Prop
  | nil : Un q 0 q
  | pop {m N} (y u : Term) : Un q m N → Un q (m + 1) (tk bt N y u)
  | put {m N} : Un q m N → Un q (m + 1) (kc N)
  | rest {m N} (n : Term) : Un q m N → Un q m (S ⬝ N ⬝ n)
  | hold {m N} (Y : Term) : Un q m N → Un q m (hl Y N)
/-- The program that takes `m` units and goes on with `M`; its texts are all different, as in `nu^m (M)`. -/
def tps (M : Term) : Nat → Term
  | 0 => M
  | m + 1 => tp (tps M m)
/-- **AGAIN AND AGAIN**: one run, one visitor started; each unit is taken by its own text, which starts the next visitor.  After `m` units `q` gets a visitor with `M`. -/
theorem takes {q B : Term} {m : Nat} (h : Un q m B) (M : Term) : ∀ (k : Nat) (i : Term) (r : List Term), ∃ n e r', Hd n (on (B ⬝ cv (wk (tps M (m + k)) i)) r) (on (q ⬝ cv (wk (tps M k) e)) r') := by
  induction h with
  | nil => intro k i r; exact ⟨0, i, r, by rw [Nat.zero_add]; exact .refl _⟩
  | @pop m N y u _ ih =>
    intro k i r
    rw [show m + 1 + k = m + k + 1 by omega]
    obtain ⟨e, r₁, h1⟩ := take N y u (tps M (m + k)) i r
    obtain ⟨n, e', r₂, h2⟩ := ih k e r₁
    exact ⟨_, e', r₂, h1.trans h2⟩
  | @put m N _ ih =>
    intro k i r
    rw [show m + 1 + k = m + k + 1 by omega]
    obtain ⟨e, r₁, h1⟩ := take_kc N (tps M (m + k)) i r
    obtain ⟨n, e', r₂, h2⟩ := ih k e r₁
    exact ⟨_, e', r₂, h1.trans h2⟩
  | rest n _ ih =>
    intro k i r
    obtain ⟨n', e', r₂, h2⟩ := ih k i (_ :: r)
    exact ⟨_, e', r₂, ((TruePop.rest_rule _ n _).apps r).trans h2⟩
  | hold Y _ ih =>
    intro k i r
    obtain ⟨r₁, h1⟩ := hl_second Y _ _ r
    obtain ⟨n', e', r₂, h2⟩ := ih k i r₁
    exact ⟨_, e', r₂, h1.trans h2⟩
/-- Fewer texts than units: what is left of the store gets the visitor with `M`. -/
theorem un_more {C B : Term} {m' : Nat} (h : Un C m' B) (M i : Term) (r : List Term) : ∃ n e r', Hd n (on (B ⬝ cv (wk (tps M m') i)) r) (on (C ⬝ cv (wk M e)) r') := takes h M 0 i r
/-- A program writes the unit on any term. -/
theorem put_kc (M q : Term) (r : List Term) : ∃ r', Hd 6 (on (U S (U T3 (U (S ⬝ S ⬝ S) M)) ⬝ q) r) (on (M ⬝ kc q) r') := by
  have h : ∃ l, Hd 6 (U S (U T3 (U (S ⬝ S ⬝ S) M)) ⬝ q) (on (M ⬝ kc q) l) := ⟨[_, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
theorem sizes (M q : Term) : TransferLoop.sz (tp M) = 27 + TransferLoop.sz M ∧ TransferLoop.sz (kc q) = 8 + TransferLoop.sz q := by
  constructor
  · simp only [tp, cv, ck, U, T3, g, TransferLoop.sz]; omega
  · simp only [kc, T3, TransferLoop.sz]; omega
theorem tps_size (m : Nat) : TransferLoop.sz (tps S m) = 27 * m + 1 := by
  induction m with
  | zero => rfl
  | succ m ih => show TransferLoop.sz (tp (tps S m)) = _; rw [(sizes _ S).1, ih]; omega
/-- For the bottom `I` the number of units is determined by the store. -/
theorem un_unique {B : Term} {m m' : Nat} (h : Un I m B) (h' : Un I m' B) : m = m' := by
  obtain ⟨n, e, r, h1⟩ := takes h S m' S []
  obtain ⟨n', e', r', h2⟩ := takes h' S m S []
  rw [Nat.add_comm m' m] at h2
  obtain rfl := Nat.le_antisymm (hd_le h1 h2 (hdm_S ((hdm_on r' (I ⬝ _)).trans rfl))) (hd_le h2 h1 (hdm_S ((hdm_on r (I ⬝ _)).trans rfl)))
  have h3 := on_inj (d := I) (fun _ _ h => nomatch h) (cv (wk (tps S m') e) :: r) (cv (wk (tps S m) e') :: r') (hd_same h1 h2)
  have h4 := (List.cons.inj h3).1
  simp only [cv, wk, Term.app.injEq, true_and] at h4
  have := congrArg TransferLoop.sz h4.1
  rw [tps_size, tps_size] at this; omega
end TakeUnits
