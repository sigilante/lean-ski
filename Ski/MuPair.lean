import Ski.StateRead
open Term HnfS

/-!
# The rest of a read of `mu` holds two terms (UNIV-P4-FEEDBACK §151)

Notes: `notes/UNIV-P4-FEEDBACK.md` §151; the observation is the Poet's.  The letter `mu` and its code `fm` are those of `StackTable`, the reader `rq Q` and its visitor `vq Q D` those of `StateRead`.

* **The pair** `pr y D Q n = S (T3 y) (n (vq Q D n))`, for all terms.
  A reader `S S b` on it comes to `y` in 7 steps (`first`), and so do layers (9, `first_ly`) and the two bottoms `bt2` (13) and `bt1` (46).
  A visitor `S (S τ r)` on it comes to `D` in 21 steps (`second`).  In both cases the visitor is handed on literally.
* **A read makes it** (`pair_read`, `pair_top`, `pair_run`).  `rq Q` started on `D = mu y`, for `y` a number on a base with any program, calls `Q` on `pr y (mu y) Q n`: so `Q` gets one term from which both the rest `y` and the number `D` before the read can be started.
* **Both at once, from a run** (`both`): after that read a reader on what `Q` gets is handed to `y`, and a visitor `S (S τ r)` to `mu y`.

**What this is not.**  These are not two independent stores.  In a pair that a read has made, `D` is the number from which the reader was started, so it holds `y`.  Which of the two terms is started depends on the kind of the visitor: one that calls its first argument goes to `y`, and the visitors `S (S τ r)`, which call their second, go to `D`.
Nothing here exchanges the two, takes a letter off `D` and keeps `y`, or puts a letter on one of them alone; only the visitors named above are treated.  Nothing is said about universality.
-/

namespace MuPair
open OpenLetter hiding G
open OwnRacer hiding G
open S10 ParityReader ParityStack SteeredLoop RaceRound SelfStop SameCopy PushPop
open Launch hiding push_rule read_top decides wd
open TruePop StateRead
open StackTable (mu fm mu_write bt1)

/-- The rest of a read: it holds `y` and `D`. -/
def pr (y D Q n : Term) : Term := S ⬝ (T3 ⬝ y) ⬝ (n ⬝ (vq Q D ⬝ n))
/-- **A reader is handed to `y`.** -/
theorem first (y D Q u b : Term) (r : List Term) : ∃ r', Hd 7 (on (pr y D Q (nn u) ⬝ nn b) r) (on (y ⬝ nn b) r') := by
  have h : ∃ l, Hd 7 (pr y D Q (nn u) ⬝ nn b) (on (y ⬝ nn b) l) := ⟨[_, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
theorem first_ly (y D Q u k A q : Term) (r : List Term) : ∃ r', Hd 9 (on (pr y D Q (nn u) ⬝ ly k A q) r) (on (y ⬝ ly k A q) r') := by
  have h : ∃ l, Hd 9 (pr y D Q (nn u) ⬝ ly k A q) (on (y ⬝ ly k A q) l) := ⟨[_, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
theorem first_bt (y D Q u z : Term) (r : List Term) : ∃ r', Hd 13 (on (pr y D Q (nn u) ⬝ bt2 z) r) (on (y ⬝ bt2 z) r') := by
  have h : ∃ l, Hd 13 (pr y D Q (nn u) ⬝ bt2 z) (on (y ⬝ bt2 z) l) := ⟨[_, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
theorem first_bt1 (y D Q u z : Term) (r : List Term) : ∃ r', Hd 46 (on (pr y D Q (nn u) ⬝ bt1 z) r) (on (y ⬝ bt1 z) r') := by
  have h : ∃ l, Hd 46 (pr y D Q (nn u) ⬝ bt1 z) (on (y ⬝ bt1 z) l) := ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
/-- **A visitor `S (S τ r)` is handed to `D`.** -/
theorem second (y D Q u t : Term) (r : List Term) : ∃ r', Hd 21 (on (pr y D Q (nn u) ⬝ (S ⬝ (S ⬝ tau ⬝ t))) r) (on (D ⬝ (S ⬝ (S ⬝ tau ⬝ t))) r') := by
  have h : ∃ l, Hd 21 (pr y D Q (nn u) ⬝ (S ⬝ (S ⬝ tau ⬝ t))) (on (D ⬝ (S ⬝ (S ⬝ tau ⬝ t))) l) := ⟨[_, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩

/-- **The read**: the visitor that carries `Q` and was started from `D` calls `Q` on the pair. -/
theorem pair_read (y D Q u : Term) (r : List Term) : ∃ r',
    Hd 25 (on (vq Q D ⬝ nn u ⬝ (fm y ⬝ nn u ⬝ (vq Q D ⬝ nn u))) r) (on (Q ⬝ pr y D Q (nn u)) r') := by
  have h : ∃ l, Hd 25 (vq Q D ⬝ nn u ⬝ (fm y ⬝ nn u ⬝ (vq Q D ⬝ nn u))) (on (Q ⬝ pr y D Q (nn u)) l) := ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
/-- The same on a number with the letter on top. -/
theorem pair_top {e C y : Term} {w f : Nat} (h : Ln (ba e C) w f y) (D Q : Term) (r : List Term) : ∃ u r',
    Hd (87 + w + f) (on (mu y ⬝ vq Q D) r) (on (Q ⬝ pr y D Q (nn u)) r') := by
  obtain ⟨q, r₁, h1⟩ := mu_write y (vq Q D) r
  obtain ⟨G, r₂, hG, h2⟩ := h _ (vq Q D) q r₁
  obtain ⟨r₃, h3⟩ := base_rule e C G r₂
  obtain ⟨x, r₄, h4⟩ := hG (J C ⬝ G) _ r₃
  obtain ⟨x1, x2, h5⟩ := ly_rule (fm y) (vq Q D) q (J C ⬝ G)
  obtain ⟨r', h6⟩ := pair_read y D Q (J C ⬝ G) (x1 :: x2 :: x :: r₄)
  exact ⟨_, r', (((((h1.trans h2).trans h3).trans h4).trans (h5.apps (x :: r₄))).trans h6).cast (by omega)⟩
/-- **The reader started on `mu y`** calls `Q` on a term that holds `y` and `mu y`. -/
theorem pair_run {e C y : Term} {w f : Nat} (h : Ln (ba e C) w f y) (Q : Term) (r : List Term) : ∃ u r',
    Hd (104 + w + f) (on (rq Q ⬝ mu y) r) (on (Q ⬝ pr y (mu y) Q (nn u)) r') := by
  obtain ⟨r₁, h1⟩ := rq_rule Q (mu y) r
  obtain ⟨u, r', h2⟩ := pair_top h (mu y) Q r₁
  exact ⟨u, r', (h1.trans h2).cast (by omega)⟩
/-- What `Q` gets there hands a reader to `y` and a visitor `S (S τ t)` to the number before the read. -/
theorem both {e C y : Term} {w f : Nat} (h : Ln (ba e C) w f y) (Q : Term) (r : List Term) : ∃ p r', Hd (104 + w + f) (on (rq Q ⬝ mu y) r) (on (Q ⬝ p) r') ∧
    (∀ b q, ∃ q', Hd 7 (on (p ⬝ nn b) q) (on (y ⬝ nn b) q')) ∧ ∀ t q, ∃ q', Hd 21 (on (p ⬝ (S ⬝ (S ⬝ tau ⬝ t))) q) (on (mu y ⬝ (S ⬝ (S ⬝ tau ⬝ t))) q') := by
  obtain ⟨u, r', h1⟩ := pair_run h Q r
  exact ⟨_, r', h1, fun b q => first y (mu y) Q u b q, fun t q => second y (mu y) Q u t q⟩
end MuPair
