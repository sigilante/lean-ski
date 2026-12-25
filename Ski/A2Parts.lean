import Ski.Step2Reload
open Term HnfS LoopContract

/-!
# A2, step one: the parts of a reload that changes (notes/UNIV-STEP2-LOG.md, entries 162-172)

Notes: `notes/A2-STEP1.md`; tracer scripts `notes/checks/p6/a2/v03a.py`, `v04.py`, `v05.py`, `x01.py`.

A *generation pair* is `hl A X`: a first-picker gets the store `A`, a second-picker (a `cv` visitor) gets the second
side `X`.  Every statement below is ONE head run of a fixed number of steps, for ALL terms in the places of the
variables (`A`, `q`, `y`, `X`, `z`, `k`, `o`, `J`), except `hf_pair` (an equality) and `closed` (purity); `on t l` is
`t` applied to the items `l`, which the run leaves behind the named ones.  Each proof is the run itself
(`.of_runH rfl`); there is no induction here and no claim about a whole machine.

* `Delta = hl rd (S rd)` is a closed term that tells a pair from a loop visitor:
  `delta_pair` launches a pair on a picker, `delta_zv` restarts the loop visitor `zv q`.
* The LAZY second side `S Delta (Fac A)`: `lazy_create` builds the pair from the factory and launches it,
  `lazy_zv` restarts the loop.  (That such a pair then counts itself down is traced, not proved here.)
* The HALF-PAIR second side `hl rd (hf A)`, `hf A = S (T3 A)`: `half_create` builds and launches the pair from ONE
  occurrence of `hf A`; `half_delivers` hands the payload of ANY `cv` visitor an unapplied holder `hl A _` of the
  whole store as its first argument.
* The conflict, as two ARRIVALS (not impossibilities): on the half-pair side the payload of the loop visitor
  launches `q` on `A ⬝ (…)`, the store applied to a proxy, which is not syntactically a picker
  (`half_zv_lands`); on `S Delta (hf A)` the loop is restarted (`sdelta_zv`), a pair is launched
  (`sdelta_launch`), and the first two arguments of a `cv` payload are a launcher and a picker, while the
  unapplied holder is the LAST of its 22 arguments (`sdelta_cv`, `sdelta_cv_last`).
* `beta_delivers`: the side `S S S (Fac A)` hands a `cv` payload an item and then the holder.
* `rd_proxy`: the second stage of `rd` launches the proxy `o` on its own picker whatever the next item is.

**What this is not.**  No statement says that a closed term reloads a longer store: no such term is known.  That no
side of a given shape serves both the loop and the delivery is a finding of bounded searches (`notes/A2-STEP1.md`),
not a theorem.  `half_zv_lands` and `sdelta_cv` say where two particular runs arrive, not that nothing better
exists.  The step numbers are exact for these runs by determinism of head reduction (`FirstCall.hd_det`); no
minimality over other terms is claimed.
-/

namespace A2Parts
open OpenLetter hiding G
open OwnRacer hiding G
open S10 ParityReader ParityStack SteeredLoop RaceRound SelfStop SameCopy
open PushPop hiding rd
open Launch hiding push_rule read_top decides wd
open TruePop hiding rest_rule
open FirstReader (hl vk fin)
open LastingPair (cv)
open ReusedLoop (zv qf rd)

set_option maxRecDepth 16000

/-- The half-pair of a store: `hf A ⬝ X` is the pair `hl A X`. -/
def hf (A : Term) : Term := S ⬝ (T3 ⬝ A)
/-- The factory of a store. -/
def Fac (A : Term) : Term := T3 ⬝ hf A
/-- The pair-or-visitor dispatcher, a closed term. -/
def Delta : Term := hl rd (S ⬝ rd)
/-- The proxy the dispatcher makes for the loop visitor `zv q`. -/
def px (q : Term) : Term := S ⬝ q ⬝ (S ⬝ rd ⬝ zv q)

theorem hf_pair (A X : Term) : hf A ⬝ X = hl A X := rfl

/-- The factory hands the next item the pair it is the second side of. -/
theorem fac_rule (A y k : Term) : ∃ l, Hd 4 (Fac A ⬝ y ⬝ k) (on (y ⬝ hl A y ⬝ k) l) :=
  ⟨[_], .of_runH rfl⟩

/-- **The dispatcher restarts a loop visitor**: `q` on a picker whose proxy launches `q`. -/
theorem delta_zv (q : Term) : ∃ l, Hd 50 (Delta ⬝ zv q) (on (q ⬝ vk qf (px q)) l) :=
  ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
theorem px_launches (q V : Term) : Hd 1 (px q ⬝ V) (q ⬝ V ⬝ (S ⬝ rd ⬝ zv q ⬝ V)) := .of_runH rfl

/-- **The dispatcher launches a pair**: its first side on a picker whose proxy is the pair. -/
theorem delta_pair (y X : Term) : ∃ l, Hd 57 (Delta ⬝ hl y X) (on (y ⬝ vk qf (hl y X)) l) :=
  ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩

/-- **The lazy second side creates and launches its pair** from the factory. -/
theorem lazy_create (A k : Term) :
    ∃ l, Hd 66 (T3 ⬝ (S ⬝ Delta) ⬝ Fac A ⬝ k) (on (A ⬝ vk qf (hl A (S ⬝ Delta ⬝ Fac A))) l) :=
  ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
theorem lazy_zv (A q : Term) : ∃ l, Hd 51 (S ⬝ Delta ⬝ Fac A ⬝ zv q) (on (q ⬝ vk qf (px q)) l) :=
  ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩

/-- **The half-pair side, built and launched from ONE occurrence of `hf A`.** -/
theorem half_create (A : Term) :
    ∃ l, Hd 61 (U (S ⬝ (T3 ⬝ rd)) (nn S) ⬝ hf A) (on (A ⬝ vk qf (hl A (hl rd (hf A)))) l) :=
  ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
theorem half_launch (A y X : Term) : ∃ l, Hd 57 (hl rd (hf A) ⬝ hl y X) (on (y ⬝ vk qf (hl y X)) l) :=
  ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
/-- **Delivery**: the payload of any `cv` visitor heads with an unapplied holder of the whole store. -/
theorem half_delivers (A z : Term) : ∃ l, Hd 15 (hl rd (hf A) ⬝ cv z) (on (z ⬝ hl A (cv z)) l) :=
  ⟨[_, _, _, _, _, _], .of_runH rfl⟩
/-- Where the loop visitor arrives on the half-pair side: `q` on the store applied to a proxy, not on a picker. -/
theorem half_zv_lands (A q : Term) :
    ∃ l, Hd 16 (hl rd (hf A) ⬝ zv q) (on (q ⬝ (A ⬝ (S ⬝ q ⬝ hl A (zv q)))) l) :=
  ⟨[_, _, _, _, _, _], .of_runH rfl⟩

/-- The dispatcher over the half-pair restarts the loop … -/
theorem sdelta_zv (A q : Term) : ∃ l, Hd 51 (S ⬝ Delta ⬝ hf A ⬝ zv q) (on (q ⬝ vk qf (px q)) l) :=
  ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
/-- … and gives a `cv` payload a launcher and a picker. -/
theorem sdelta_cv (A z : Term) :
    ∃ l, Hd 50 (S ⬝ Delta ⬝ hf A ⬝ cv z) (on (z ⬝ (S ⬝ rd ⬝ cv z) ⬝ vk qf (z ⬝ (S ⬝ rd ⬝ cv z))) l) :=
  ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩

/-- The holder is there, as the last of the payload's 22 arguments. -/
theorem sdelta_cv_last (A z : Term) :
    ∃ l, Hd 50 (S ⬝ Delta ⬝ hf A ⬝ cv z)
      (on (z ⬝ (S ⬝ rd ⬝ cv z) ⬝ vk qf (z ⬝ (S ⬝ rd ⬝ cv z))) l ⬝ hl A (cv z)) ∧ l.length = 19 :=
  ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl, rfl⟩
/-- The dispatcher over the half-pair, and over the factory, launches a pair. -/
theorem sdelta_launch (A y X : Term) : ∃ l, Hd 58 (S ⬝ Delta ⬝ hf A ⬝ hl y X) (on (y ⬝ vk qf (hl y X)) l) :=
  ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
theorem lazy_launch (A y X : Term) : ∃ l, Hd 58 (S ⬝ Delta ⬝ Fac A ⬝ hl y X) (on (y ⬝ vk qf (hl y X)) l) :=
  ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩

/-- The side `S S S (Fac A)`: the payload gets one item and then the holder. -/
theorem beta_delivers (A z : Term) :
    ∃ l, Hd 16 (S ⬝ S ⬝ S ⬝ Fac A ⬝ cv z)
      (on (z ⬝ (S ⬝ Fac A ⬝ cv z) ⬝ hl A (z ⬝ (S ⬝ Fac A ⬝ cv z))) l) :=
  ⟨[_, _, _, _, _], .of_runH rfl⟩

/-- The second stage of `rd` launches the proxy on its own picker, whatever the next item is. -/
theorem rd_proxy (o J : Term) : ∃ l, Hd 36 (U (S ⬝ S ⬝ qf) fin ⬝ (T3 ⬝ o) ⬝ J) (on (o ⬝ vk qf o) l) :=
  ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩

/-- `Delta` and the two creating programs are closed terms over `S`. -/
theorem closed : PureS Delta ∧ PureS (T3 ⬝ (S ⬝ Delta)) ∧ PureS (U (S ⬝ (T3 ⬝ rd)) (nn S)) := by
  refine ⟨?_, ?_, ?_⟩ <;> repeat constructor

end A2Parts
