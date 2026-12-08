import Ski.StateRead
open Term HnfS

/-!
# The rest of a read of `mu` holds two terms (UNIV-P4-FEEDBACK §151, §152)

Notes: `notes/UNIV-P4-FEEDBACK.md` §151, §152; the observation is the Poet's, the pair with any second store the Wizard's.  The letter `mu` and its code `fm` are those of `StackTable`, the reader `rq Q` and its visitor `vq Q D` those of `StateRead`.

* **The pair** `pr y D Q n = S (T3 y) (n (vq Q D n))` is defined for all terms; every rule here needs `n = S S u`.  `y`, `D`, `Q`, `u` are any terms.
  A reader `S S b` on it comes to `y` in 7 steps (`first`), and so do layers (9, `first_ly`) and the two bottoms `bt2` (13) and `bt1` (46).
  A visitor `S (S τ t)` on it comes to `D` in 21 steps (`second`), and a visitor `vq P M` in 25 (`second_vq`).  In all these cases the visitor is handed on literally.
* **A read makes it** (`brought`, `pair_top`, `pair_run`).  At the letter `mu y` the visitor `vq Q D` calls `Q` on `pr y D Q n` in 25 steps, for every `D`.
  `rq Q` started on `mu y`, for `y` a number on a base with any program, is the case `D = mu y`: `Q` gets one term from which both the rest `y` and the number before the read can be started (`both`).
* **Any second store** (`mus`, `two_stores`).  `vq Q N` is the store `N` in reader form.  If it visits a stack of `m + 1` letters `mu` on a base with any program, `Q` gets the pair of the stack of `m` letters and `N`, in `87 + 52 m` steps, for every `m` and every term `N`.
* **The older store** (`older`): `po D N` starts `D` on a visitor that holds `N`, in 13 steps, for all terms.

**What this is not.**  "Holds two" means: from the same term there are two separate runs, one to each side.  The kind of the visitor chooses the side: one that calls its first argument goes to `y`, and the visitors `S (S τ t)` and `vq P M`, which call their second, go to the other.  Only the visitors named above are treated.
In the pair of `pair_run` the two are not independent, since `D = mu y` holds `y`.  In `two_stores` `N` is arbitrary.
Nothing here exchanges the two sides, or takes a letter off the first and keeps the second: for that the first side would have to be visited by the second store in reader form, and the pair sends reader forms to the second side.  That no exchange is possible for pairs of this form has a hand proof only (§152).  So this is no machine with two stacks, and nothing is said about universality.
-/

namespace MuPair
open OpenLetter hiding G
open OwnRacer hiding G
open S10 ParityReader ParityStack SteeredLoop RaceRound SelfStop SameCopy PushPop
open Launch hiding push_rule read_top decides wd
open TruePop StateRead
open StackTable (mu fm mu_write nu_mu bt1)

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
/-- **So is a visitor that carries a program**, `vq P M`: a store `M` in reader form. -/
theorem second_vq (y D Q u P M : Term) (r : List Term) : ∃ r', Hd 25 (on (pr y D Q (nn u) ⬝ vq P M) r) (on (D ⬝ vq P M) r') := by
  have h : ∃ l, Hd 25 (pr y D Q (nn u) ⬝ vq P M) (on (D ⬝ vq P M) l) := ⟨[_, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩

/-- **The read** at the letter: the visitor that carries `Q` and any term `D` calls `Q` on the pair. -/
theorem brought (y D Q u : Term) (r : List Term) : ∃ r',
    Hd 25 (on (vq Q D ⬝ nn u ⬝ (fm y ⬝ nn u ⬝ (vq Q D ⬝ nn u))) r) (on (Q ⬝ pr y D Q (nn u)) r') := by
  have h : ∃ l, Hd 25 (vq Q D ⬝ nn u ⬝ (fm y ⬝ nn u ⬝ (vq Q D ⬝ nn u))) (on (Q ⬝ pr y D Q (nn u)) l) := ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
/-- The same on a number with the letter on top, for every `D`. -/
theorem pair_top {e C y : Term} {w f : Nat} (h : Ln (ba e C) w f y) (D Q : Term) (r : List Term) : ∃ u r',
    Hd (87 + w + f) (on (mu y ⬝ vq Q D) r) (on (Q ⬝ pr y D Q (nn u)) r') := by
  obtain ⟨q, r₁, h1⟩ := mu_write y (vq Q D) r
  obtain ⟨G, r₂, hG, h2⟩ := h _ (vq Q D) q r₁
  obtain ⟨r₃, h3⟩ := base_rule e C G r₂
  obtain ⟨x, r₄, h4⟩ := hG (J C ⬝ G) _ r₃
  obtain ⟨x1, x2, h5⟩ := ly_rule (fm y) (vq Q D) q (J C ⬝ G)
  obtain ⟨r', h6⟩ := brought y D Q (J C ⬝ G) (x1 :: x2 :: x :: r₄)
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

/-! ## Any second store (§152) -/

/-- `m` letters `mu` on `b`. -/
def mus (b : Term) : Nat → Term
  | 0 => b
  | m + 1 => mu (mus b m)
theorem nu_mus (b : Term) : ∀ m, Nu b (46 * m) (6 * m) (mus b m)
  | 0 => .zero b
  | m + 1 => nu_mu (nu_mus b m).ln
/-- **Two stores.**  A stack of `m + 1` letters, visited by any store `N` in reader form, gives `Q` the pair of the stack of `m` letters and `N`, both literal.  From this pair a reader `S S b` is handed to the first, and a store in reader form to the second: two runs, each from the same term. -/
theorem two_stores (e C Q N : Term) (m : Nat) (r : List Term) : ∃ p r', Hd (87 + 52 * m) (on (mus (ba e C) (m + 1) ⬝ vq Q N) r) (on (Q ⬝ p) r') ∧
    (∃ u, p = pr (mus (ba e C) m) N Q (nn u)) ∧
    (∀ b q, ∃ q', Hd 7 (on (p ⬝ nn b) q) (on (mus (ba e C) m ⬝ nn b) q')) ∧ ∀ P M q, ∃ q', Hd 25 (on (p ⬝ vq P M) q) (on (N ⬝ vq P M) q') := by
  obtain ⟨u, r', h⟩ := pair_top (nu_mus (ba e C) m).ln N Q r
  exact ⟨_, r', h.cast (by omega), ⟨u, rfl⟩, fun b q => first _ N Q u b q, fun P M q => second_vq _ N Q u P M q⟩
/-- Reads the store `D` with a visitor that holds its argument. -/
def po (D : Term) : Term := S ⬝ (S ⬝ g) ⬝ (S ⬝ (S ⬝ S ⬝ D))
/-- **The older store is read while the younger is held**: `po D N` starts `D` on a visitor that holds `N`, for all terms. -/
theorem older (D N : Term) (r : List Term) : ∃ r', Hd 13 (on (po D ⬝ N) r) (on (D ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ D) ⬝ N))) r') := by
  have h : ∃ l, Hd 13 (po D ⬝ N) (on (D ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ D) ⬝ N))) l) := ⟨[_, _, _, _, _, _], .of_runH rfl⟩
  exact h.elim fun _ h => ⟨_, over h r⟩
end MuPair
