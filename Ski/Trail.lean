import Ski.DoubleLetter
import Ski.RaceRound
import Ski.Invisible
import Ski.HeadRec
open Term HnfS

/-!
# Words of the letters `P` and `J` on a visitor `P M`, `J c M` or `mu`; a half layer loses what it holds (UNIV-P4-FEEDBACK §116)

Notes: `notes/checks/univ/fb140_pwords.py`, `fb141_pblind.py` (2026-12-09).

**Setting.**  Head runs in which only `S` is contracted, `K` and `I` are inert, as in `Invisible`.  `P N = S (S (S S)) N` (`DoubleLetter`), `J e N = S (S S e) N`.  `Hits`: `K`
comes to the head; `Ends`: the run stops with head `S`.  "Verdict" means `Hits` in this file; a run that comes to the head `I` is neither.  A tower is one of `S`, `S S`, `S (S S)`, ….

**The trail.**  A letter `P` lets a visitor `v = P M` pass whole and leaves new entries on the stack (`step_PP`, `step_JP`, `step_PJ`, `step_JJ`: exact terms, for letters and visitors
`P` and `J`).  After `k` letters there are many entries, but only three count:
* `bury_hits`, `no_end`: under ANY head with three arguments that are not towers, what lies below does not change whether `K` comes to the head, and the run never stops with head `S`.
* `reach`: a word with at least two letters, each `P` or `J e`, on the visitor `v = P M` or `v = J c M` brings the base `X` to the head on the three entries
  `v`, `M (X v)`, `third`.  If `v = J c M`, `third = c (X v) (M (X v))`; if `v = P M`, it is `e v (X v)` for the last letter `J e`, and `M (P X v)` for the last letter `P`.
* `blind_letters`: so, for a visitor `P M` or `J c M`, the verdict depends on `X`, `v` and the last letter only, not on the other letters, their number, or the entries after
  `v`, of which there must be at least one.
  `blind_J`: for `v = J c M` it does not even depend on the last letter, and one letter is enough.  `blind_P`: the case of counts `Pᵏ(X)`, `k ≥ 2`, on `P M`.
* The conditions: `one_seen` (one letter `P` can be told from two), `last_seen` (the last letter can be seen), `tail_needed`.

**Other fixed visitors.**  For other fixed visitors it can fail that only the last letter counts: `first_seen`, with the visitor `S (S S S)`, which is no tower.
* `mu = S (S S) S` is settled for counts of `P`.  `mu_word`: each letter `P` wraps the next entry `t` once more, so that the base gets an entry with `k` layers.  Can a verdict depend on `k`
  in this way?  For `mu` it cannot: one verdict from `k = 1` on, except for the bases `S`, `S S`, `S (S S)`, `S (S (S S))`, where it is from `k = 2` on.
  `mu_blind`: for EVERY base the verdict is the same for all counts from `2` on, whatever the entries after `mu` are; there must be at least one.  `mu_blind_one`: for a base that is no tower, from `1` on; `mu_blind_five`: also for a tower with five leaves or more.  `four_see`: the four towers with at most four leaves do tell `1` from `2`; `mu_one` is an instance with a
  further entry.  `zero_mu`: `0` can be told from `1`.  `mu_no_end`: from one letter on the run never stops with head `S`.
* `exchange`, the lemma used: a part whose verdict at the head does not depend on what lies below may be replaced by another such part with the same verdict.  `bury_two`: below a head that is no
  tower and two arguments that are no towers nothing matters.  `step_nt`: a term made by a head step is never a tower, so a head that is no tower does not become one.
* OPEN: counts of `P` on the remaining fixed visitors, and words of `P` and `J` on `mu`.

**Visitors that change with the word**, such as its own successor: OPEN.  `word_hits` holds at each word separately, so for a visitor `P M` or `J c M` the verdict is that of `seen`, with the `M` of
that word; whether it changes with the word is not known.  The simulation of `Invisible` needs that a letter cuts off what lies below the visitor, whatever the visitor is; for `P` this is false.

**A half layer loses what it holds.**  OPEN, `g y t → y (S y) t ⋯` in 4 steps (`opn_rule`), `g = S (S (S S)) S`, reads a race letter and leaves the rest as a half layer `S N w`, with the old state in `w`.  If `N` is
again a letter, `N = J c M`, the half layer `S (J c M) w` is literally the race letter `L c M` with `w` in its slot, so the laws of `Forget` apply.
* `open_half`: OPEN on it is at `half c M w` after `8` steps.
* `lost_never`: there an unknown in the place of `w` never comes to the head, however long the run is.  `lost`: so the run has the same length and the same head atoms for all `w`, and for all
  entries below.  `c` and `M` are any terms.
* `countdown_loses`: from two letters on, COUNTDOWN is in such a state after `20` steps, with the whole original number in `w`: it never runs that copy again, whatever the base.
  This is for the code `S g` of COUNTDOWN.  The rest of the number does run; that is how the base is reached.  After that the base can get parts of it
  back: in review tests (550 bases, up to 4 letters) leaves of the last letter and, for some bases, one leaf of the letter before it; no earlier letter.  This is not proved.
* If the front is not a letter this fails: `front_any`: with the base `S` in front, any `w` comes to the head; `one_letter`: so COUNTDOWN of ONE letter on the base `S` brings `S` on the whole
  number to the head.  `base_front` is a closed instance.

**What this is not.**  The first part is about the letters `P` and `J` and the visitors named; nothing is said about all letters `S a`.  The second part is about what a half layer HOLDS:
other copies of parts of the number, in `c` and `M`, are still run, and a code that does not go on with the half layer is not covered.  No machine is excluded, and nothing is said about universality.
-/

namespace Trail
open S10 ParityReader ParityStack SteeredLoop SlotToll Forget Invisible
open HeadTypes (Hits)
open DoubleLetter (P pn)
open RaceRound (ls l)

local infixl:70 " ∙ " => LT.app

/-! ## Three entries -/

theorem nt_app {f a : Term} (h : ¬ Tower a) : ¬ Tower (f ⬝ a) := fun h' => by cases h' with | app h' => exact h h'
theorem nt_two (f a b : Term) : ¬ Tower (f ⬝ a ⬝ b) := fun h => by cases h

theorem tm_three (u a b c : Term) (r : List Term) : tm (st (lb u) (lb a :: lb b :: lb c :: r.map lb)) = on (u ⬝ a ⬝ b ⬝ c) r := by
  rw [tm_st]; simp only [List.map_cons, map_lb, er_lb]; rfl

theorem three_dead {u a b c : LT} (ha : ¬ Sig a) (hb : ¬ Sig b) (hc : ¬ Sig c) (β : List LT) : Dead β (st (u ∙ a ∙ b ∙ c) β) := by
  rw [st_app, st_app, st_app]; exact three_bury ha hb hc u [] β

/-- **What lies below three arguments that are not towers** does not change the verdict, whatever the head is. -/
theorem bury_hits (u : Term) {a b c : Term} (ha : ¬ Tower a) (hb : ¬ Tower b) (hc : ¬ Tower c) (r r' : List Term) :
    Hits (on (u ⬝ a ⬝ b ⬝ c) r) ↔ Hits (on (u ⬝ a ⬝ b ⬝ c) r') := by
  have key : ∀ r r' : List LT, (∃ m, Rch m (st (lb u) (lb a :: lb b :: lb c :: r)) 0) → ∃ m, Rch m (st (lb u) (lb a :: lb b :: lb c :: r')) 0 := by
    rintro r r' ⟨m, h⟩
    have e : ∀ r, st (lb u) (lb a :: lb b :: lb c :: r) = st (lb u ∙ lb a ∙ lb b ∙ lb c) r := fun r => by rw [st_app, st_app, st_app]
    rw [e] at h ⊢
    exact ⟨m, swap (three_dead (not_sig_lb ha) (not_sig_lb hb) (not_sig_lb hc)) r r' h⟩
  rw [← tm_three, ← tm_three, hits_tm, hits_tm]
  exact ⟨key _ _, key _ _⟩

/-- **Such a run never stops with head `S`.** -/
theorem no_end (u : Term) {a b c : Term} (ha : ¬ Tower a) (hb : ¬ Tower b) (hc : ¬ Tower c) (r : List Term) : ¬ Ends (on (u ⬝ a ⬝ b ⬝ c) r) := by
  rintro ⟨n, v, h, h1, h2⟩
  have e : ∀ r, st (lb u) (lb a :: lb b :: lb c :: r) = st (lb u ∙ lb a ∙ lb b ∙ lb c) r := fun r => by rw [st_app, st_app, st_app]
  have D := fun β => three_dead (u := lb u) (not_sig_lb ha) (not_sig_lb hb) (not_sig_lb hc) β
  obtain ⟨hs, ⟨⟨q, m⟩, w⟩, _, hr, rfl⟩ := lift h _ (tm_three u a b c r)
  obtain ⟨hq, hl⟩ := (nf_tm _).mpr ⟨h1, h2⟩
  cases hq
  rw [e] at hr
  obtain ⟨V, h3, h4⟩ := twin (β' := [o, o, o]) hr (args _) rfl (D _) (D _)
  rw [show w = V ++ r.map lb from h3, List.length_append] at hl
  have d : Dead [o, o, o] ((none, m), V ++ [o, o, o]) := fun _ _ h => D _ _ _ (h4.trans h)
  obtain ⟨x, y, z, E, h5⟩ := three (W := V ++ [o, o, o]) (by simp)
  rw [h5] at d
  obtain ⟨E', rfl, _⟩ := three_above (l := m) h5.symm d
  simp at hl; omega

theorem ends_hd {n : Nat} {t t' : Term} (h : Hd n t t') : Ends t → Ends t' := by
  induction h with
  | refl _ => exact id
  | step h1 _ _ ih =>
    rintro ⟨k, v, h3, h4, h5⟩
    cases h3 with
    | refl _ => rw [h5] at h1; cases h1
    | step h6 _ h7 => rw [h1] at h6; cases h6; exact ih ⟨_, v, h7, h4, h5⟩

/-! ## Letters and visitors -/

/-- The letters: `P`, and `J e` for any code `e`. -/
inductive Lr
  | P
  | J (e : Term)

def Lr.op : Lr → Term
  | .P => DoubleLetter.P
  | .J e => SteeredLoop.J e

def Lr.cost : Lr → Nat
  | .P => 4
  | .J _ => 3

/-- `P` on `P`: the trail is `M W`, the old `t`, and two new entries; `v = P M`, `W = N v`. -/
theorem step_PP (N M t : Term) : Hd 8 (P ⬝ N ⬝ (P ⬝ M) ⬝ t) (N ⬝ (P ⬝ M) ⬝ (M ⬝ (N ⬝ (P ⬝ M))) ⬝ t ⬝
    (M ⬝ (N ⬝ (P ⬝ M)) ⬝ (N ⬝ (P ⬝ M) ⬝ (M ⬝ (N ⬝ (P ⬝ M)))) ⬝ t) ⬝ (N ⬝ (P ⬝ M) ⬝ (P ⬝ M ⬝ (N ⬝ (P ⬝ M))) ⬝ t)) := .of_runH rfl

/-- `J e` on `P M`; `j = e v W`. -/
theorem step_JP (e N M t : Term) : Hd 7 (J e ⬝ N ⬝ (P ⬝ M) ⬝ t) (N ⬝ (P ⬝ M) ⬝ (M ⬝ (N ⬝ (P ⬝ M))) ⬝ (e ⬝ (P ⬝ M) ⬝ (N ⬝ (P ⬝ M))) ⬝
    (M ⬝ (N ⬝ (P ⬝ M)) ⬝ (N ⬝ (P ⬝ M) ⬝ (M ⬝ (N ⬝ (P ⬝ M)))) ⬝ (e ⬝ (P ⬝ M) ⬝ (N ⬝ (P ⬝ M)))) ⬝ t) := .of_runH rfl

/-- `P` on `J c M`. -/
theorem step_PJ (c N M t : Term) : Hd 7 (P ⬝ N ⬝ (J c ⬝ M) ⬝ t) (N ⬝ (J c ⬝ M) ⬝ (M ⬝ (N ⬝ (J c ⬝ M))) ⬝
    (c ⬝ (N ⬝ (J c ⬝ M)) ⬝ (M ⬝ (N ⬝ (J c ⬝ M)))) ⬝ t ⬝ (N ⬝ (J c ⬝ M) ⬝ (J c ⬝ M ⬝ (N ⬝ (J c ⬝ M))) ⬝ t)) := .of_runH rfl

/-- `J e` on `J c M`. -/
theorem step_JJ (e c N M t : Term) : Hd 6 (J e ⬝ N ⬝ (J c ⬝ M) ⬝ t) (N ⬝ (J c ⬝ M) ⬝ (M ⬝ (N ⬝ (J c ⬝ M))) ⬝
    (c ⬝ (N ⬝ (J c ⬝ M)) ⬝ (M ⬝ (N ⬝ (J c ⬝ M)))) ⬝ (e ⬝ (J c ⬝ M) ⬝ (N ⬝ (J c ⬝ M))) ⬝ t) := .of_runH rfl

/-- The third entry after the letter `a` with the rest `N`, on the visitor `c M` and the next entry `t`. -/
def third (a c : Lr) (N M t : Term) : Term :=
  match c, a with
  | .J c, _ => c ⬝ (N ⬝ (J c ⬝ M)) ⬝ (M ⬝ (N ⬝ (J c ⬝ M)))
  | .P, .J e => e ⬝ (P ⬝ M) ⬝ (N ⬝ (P ⬝ M))
  | .P, .P => t

theorem step_any (a c : Lr) (N M t : Term) (r : List Term) : ∃ r', Hd (a.cost + c.cost) (on (a.op ⬝ N ⬝ (c.op ⬝ M) ⬝ t) r)
    (on (N ⬝ (c.op ⬝ M) ⬝ (M ⬝ (N ⬝ (c.op ⬝ M))) ⬝ third a c N M t) r') :=
  match a, c with
  | .P, .P => ⟨_ :: _ :: r, (step_PP N M t).apps r⟩
  | .J e, .P => ⟨_ :: _ :: r, (step_JP e N M t).apps r⟩
  | .P, .J c => ⟨_ :: _ :: r, (step_PJ c N M t).apps r⟩
  | .J e, .J c => ⟨_ :: _ :: r, (step_JJ e c N M t).apps r⟩

/-- A word of letters on the base `X`. -/
def wdl (X : Term) : List Lr → Term
  | [] => X
  | a :: w => a.op ⬝ wdl X w

/-- The steps of a word on a visitor `c M`. -/
def steps (c : Lr) : List Lr → Nat
  | [] => 0
  | a :: w => a.cost + c.cost + steps c w

/-- What the base gets from a word with the last letter `a`. -/
def seen (X : Term) (c : Lr) (M : Term) (a : Lr) : Term :=
  X ⬝ (c.op ⬝ M) ⬝ (M ⬝ (X ⬝ (c.op ⬝ M))) ⬝ third a c X M (M ⬝ (a.op ⬝ X ⬝ (c.op ⬝ M)))

/-- **The arrival at the base**, from two letters on. -/
theorem reach (X M : Term) (a c : Lr) : ∀ (w : List Lr) (b : Lr) (t : Term) (r : List Term), ∃ r',
    Hd (steps c (b :: w ++ [a])) (on (wdl X (b :: w ++ [a]) ⬝ (c.op ⬝ M) ⬝ t) r) (on (seen X c M a) r')
  | [], b, t, r => by
    obtain ⟨r₁, h1⟩ := step_any b c (a.op ⬝ X) M t r
    obtain ⟨r₂, h2⟩ := step_any a c X M (M ⬝ (a.op ⬝ X ⬝ (c.op ⬝ M))) (third b c (a.op ⬝ X) M t :: r₁)
    exact ⟨r₂, (h1.trans h2).cast (by simp [steps])⟩
  | b' :: w, b, t, r => by
    obtain ⟨r₁, h1⟩ := step_any b c (wdl X (b' :: w ++ [a])) M t r
    obtain ⟨r₂, h2⟩ := reach X M a c w b' (M ⬝ (wdl X (b' :: w ++ [a]) ⬝ (c.op ⬝ M))) (third b c (wdl X (b' :: w ++ [a])) M t :: r₁)
    exact ⟨r₂, h1.trans h2⟩

theorem op_nt : ∀ (c : Lr) (M : Term), ¬ Tower (c.op ⬝ M)
  | .P, _ => nt_two _ _ _
  | .J _, _ => nt_two _ _ _

theorem third_nt (a c : Lr) (N M : Term) {t : Term} (ht : ¬ Tower t) : ¬ Tower (third a c N M t) :=
  match a, c with
  | .P, .P => ht
  | .J _, .P => nt_two _ _ _
  | .P, .J _ => nt_two _ _ _
  | .J _, .J _ => nt_two _ _ _

theorem seen_hits (X M : Term) (a c : Lr) (r r' : List Term) : Hits (on (seen X c M a) r) ↔ Hits (on (seen X c M a) r') :=
  bury_hits X (op_nt c M) (nt_app (nt_app (op_nt c M))) (third_nt a c X M (nt_app (nt_app (op_nt c M)))) r r'

/-- **The verdict of a word** with at least two letters is that of its base on the three entries `seen`. -/
theorem word_hits (X M : Term) (a c : Lr) {w : List Lr} (hw : w ≠ []) (t : Term) (r : List Term) :
    Hits (on (wdl X (w ++ [a]) ⬝ (c.op ⬝ M) ⬝ t) r) ↔ Hits (seen X c M a) := by
  match w, hw with
  | b :: w, _ =>
    obtain ⟨r', h⟩ := reach X M a c w b t r
    exact (hits_hd h).trans (seen_hits X M a c r' [])

/-- **Only the last letter counts, on a visitor `P M` or `J c M`.**  The words `w a` and `w' a`, with `w` and `w'` not empty, have the same verdict on the visitor `P M` or `J c M`, whatever the further entries
are, if there is at least one. -/
theorem blind_letters (X M : Term) (a c : Lr) {w w' : List Lr} (hw : w ≠ []) (hw' : w' ≠ []) (t t' : Term) (r r' : List Term) :
    Hits (on (wdl X (w ++ [a]) ⬝ (c.op ⬝ M) ⬝ t) r) ↔ Hits (on (wdl X (w' ++ [a]) ⬝ (c.op ⬝ M) ⬝ t') r') :=
  (word_hits X M a c hw t r).trans (word_hits X M a c hw' t' r').symm

/-- The run of such a word never stops with head `S`. -/
theorem word_no_end (X M : Term) (a c : Lr) {w : List Lr} (hw : w ≠ []) (t : Term) (r : List Term) :
    ¬ Ends (on (wdl X (w ++ [a]) ⬝ (c.op ⬝ M) ⬝ t) r) := by
  match w, hw with
  | b :: w, _ =>
    obtain ⟨r', h⟩ := reach X M a c w b t r
    exact fun h' => no_end X (op_nt c M) (nt_app (nt_app (op_nt c M))) (third_nt a c X M (nt_app (nt_app (op_nt c M)))) r' (ends_hd h h')

/-- **On a visitor `J c M`** all words with at least one letter, `P` or `J`, have the same verdict. -/
theorem blind_J (X M c : Term) {w w' : List Lr} (hw : w ≠ []) (hw' : w' ≠ []) (t t' : Term) (r r' : List Term) :
    Hits (on (wdl X w ⬝ (J c ⬝ M) ⬝ t) r) ↔ Hits (on (wdl X w' ⬝ (J c ⬝ M) ⬝ t') r') := by
  have key : ∀ (w : List Lr), w ≠ [] → ∀ (t : Term) (r : List Term),
      (Hits (on (wdl X w ⬝ (J c ⬝ M) ⬝ t) r) ↔ Hits (seen X (.J c) M .P)) := by
    intro w
    induction w with
    | nil => exact fun h => absurd rfl h
    | cons a w ih =>
      intro _ t r
      obtain ⟨r', h⟩ := step_any a (.J c) (wdl X w) M t r
      match w, ih, h with
      | [], _, h => exact (hits_hd h).trans (seen_hits X M .P (.J c) r' [])
      | b :: w, ih, h => exact (hits_hd h).trans (ih (List.cons_ne_nil _ _) _ (_ :: r'))
  exact (key w hw t r).trans (key w' hw' t' r').symm

theorem wdl_P (X : Term) : ∀ k, pn X (k + 1) = wdl X (List.replicate k .P ++ [.P])
  | 0 => rfl
  | k + 1 => congrArg (P ⬝ ·) (wdl_P X k)

/-- The count `Pᵏ(X)`, `k ≥ 2`, on `P M`: the base at step `8 k`, on three entries that do not depend on `k`. -/
theorem reach_P (X M t : Term) (k : Nat) (r : List Term) : ∃ r', Hd (8 * (k + 2)) (on (pn X (k + 2) ⬝ (P ⬝ M) ⬝ t) r)
    (on (X ⬝ (P ⬝ M) ⬝ (M ⬝ (X ⬝ (P ⬝ M))) ⬝ (M ⬝ (P ⬝ X ⬝ (P ⬝ M)))) r') := by
  have hs : ∀ k, steps .P (List.replicate k .P ++ [.P]) = 8 * (k + 1) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => show 4 + 4 + steps .P (List.replicate k .P ++ [.P]) = _; rw [ih]; omega
  obtain ⟨r', h⟩ := reach X M .P .P (List.replicate k .P) .P t r
  rw [wdl_P]
  exact ⟨r', h.cast (hs (k + 1))⟩

/-- **The trail of the letters `P` cannot be read by a base** on a fixed visitor `P M`: all counts from `2` on have the same verdict. -/
theorem blind_P (X M t t' : Term) (i j : Nat) (r r' : List Term) :
    Hits (on (pn X (i + 2) ⬝ (P ⬝ M) ⬝ t) r) ↔ Hits (on (pn X (j + 2) ⬝ (P ⬝ M) ⬝ t') r') := by
  rw [wdl_P, wdl_P]; exact blind_letters X M .P .P (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) t t' r r'

/-- One letter `P` can be told from two. -/
theorem one_seen : Hits (pn S 1 ⬝ (P ⬝ I) ⬝ K ⬝ S) ∧ ¬ Hits (pn S 2 ⬝ (P ⬝ I) ⬝ K ⬝ S) :=
  ⟨⟨_, _, .of_runH (n := 13) rfl, rfl⟩, no_hit (.of_runH (n := 21) rfl) (.inr rfl) rfl⟩

/-- The last letter can be seen. -/
theorem last_seen : Hits (wdl S [.P, .J K] ⬝ (P ⬝ I) ⬝ S ⬝ S) ∧ ¬ Hits (wdl S [.P, .P] ⬝ (P ⬝ I) ⬝ S ⬝ S) :=
  ⟨⟨_, _, .of_runH (n := 20) rfl, rfl⟩, no_hit (.of_runH (n := 21) rfl) (.inr rfl) rfl⟩

/-- One entry after the visitor is needed. -/
theorem tail_needed : ¬ Hits (pn K 2 ⬝ (P ⬝ S)) ∧ Hits (pn K 2 ⬝ (P ⬝ S) ⬝ S) :=
  ⟨no_hit (.of_runH (n := 3) rfl) (.inl rfl) rfl, ⟨_, _, .of_runH (n := 16) rfl, rfl⟩⟩

/-- For other fixed visitors the last letter is NOT all that counts: the same last letter, at least two letters, one further entry; the visitor is no tower. -/
theorem first_seen : Hits (on (wdl S ([.J K, .J I] ++ [.J K]) ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ S) []) ∧
    ¬ Hits (on (wdl S ([.J I] ++ [.J K]) ⬝ (S ⬝ (S ⬝ S ⬝ S)) ⬝ S) []) :=
  ⟨⟨_, _, .of_runH (n := 6) rfl, rfl⟩, no_hit (.of_runH (n := 6) rfl) (.inr rfl) rfl⟩

/-! ## A visitor for which the next entry grows -/

/-- The visitor `S (S S) S`. -/
def mu : Term := S ⬝ (S ⬝ S) ⬝ S

/-- The next entry after `k` letters `P` on the base `b`. -/
def nest (b : Term) : Nat → Term → Term
  | 0, t => t
  | k + 1, t => nest b k (pn b k ⬝ mu ⬝ (S ⬝ (pn b k ⬝ mu)) ⬝ t)

/-- One letter `P` on `mu`. -/
theorem mu_step (N t : Term) : ∃ y, Hd 8 (P ⬝ N ⬝ mu ⬝ t)
    (N ⬝ mu ⬝ (N ⬝ mu ⬝ (S ⬝ (N ⬝ mu)) ⬝ t) ⬝ (t ⬝ (N ⬝ mu ⬝ (S ⬝ (N ⬝ mu)) ⬝ t)) ⬝ y) := ⟨_, .of_runH rfl⟩

/-- **Each letter adds a layer to the next entry**; the visitor `mu` arrives whole. -/
theorem mu_word (b : Term) : ∀ (k : Nat) (t : Term) (r : List Term), ∃ r', Hd (8 * k) (on (pn b k ⬝ mu ⬝ t) r) (on (b ⬝ mu ⬝ nest b k t) r')
  | 0, _, r => ⟨r, .refl _⟩
  | k + 1, t, r => by
    obtain ⟨y, h⟩ := mu_step (pn b k) t
    obtain ⟨r', h'⟩ := mu_word b k (pn b k ⬝ mu ⬝ (S ⬝ (pn b k ⬝ mu)) ⬝ t) (_ :: y :: r)
    exact ⟨r', ((h.apps r).trans h').cast (by omega)⟩

/-! ## The layers made by `mu` cannot be counted -/

theorem free_lb : ∀ t : Term, has (mk 2) (lb t) = false
  | .S => rfl
  | .K => rfl
  | .I => rfl
  | .app f a => has_app.mpr ⟨free_lb f, free_lb a⟩

/-- A part whose verdict, once at the head, does not depend on what lies below may be exchanged for another such part with the same verdict. -/
theorem exchange (t : LT) (Z Z' : Term) (hZ : ∀ E E' : List Term, Hits (on Z E) → Hits (on Z' E')) :
    Hits (er (put 2 (lb Z) t)) → Hits (er (put 2 (lb Z') t)) := by
  have e : ∀ s : LT, er s = tm (st s []) := fun s => by rw [tm_st]; rfl
  rw [e, e, hits_tm]
  rintro ⟨m, hs, s, h1, h2, _⟩
  rcases lift_or (x := 2) h1 (st t []) (by rw [pt_st]; rfl) h2 with ⟨s', h3, h4⟩ | ⟨hs₁, hs₂, s₁, _, h3, h4, h5⟩
  · have h6 := pt_run 2 (lb Z') h3
    rw [pt_st, pt_ne (decide_eq_false (by rw [h4]; exact fun h => nomatch h))] at h6
    rw [hits_tm]
    exact ⟨_, _, _, h6, h4, Nat.le_refl _⟩
  · have e1 : ∀ Z, pt 2 (lb Z) s₁ = st (lb Z) (s₁.2.map (put 2 (lb Z))) := fun Z => by
      rw [pt, show put 2 (lb Z) (.leaf s₁.1) = lb Z from if_pos (decide_eq_true h4)]
    have h6 := pt_run 2 (lb Z') h3
    rw [pt_st, e1] at h6
    have h7 : Hits (tm (pt 2 (lb Z) s₁)) := (hits_tm _).mpr ⟨_, _, _, h5, h2, Nat.le_refl _⟩
    rw [e1, tm_st, er_lb] at h7
    refine (hits_hd h6.toHd).mpr ?_
    rw [tm_st, er_lb]
    exact hZ _ _ h7

/-- The base on `mu`, the layer over `z`, and `z` on that layer. -/
def arr (b z : Term) : Term := b ⬝ mu ⬝ (b ⬝ mu ⬝ (S ⬝ (b ⬝ mu)) ⬝ z) ⬝ (z ⬝ (b ⬝ mu ⬝ (S ⬝ (b ⬝ mu)) ⬝ z))

/-- The second layer, over `u`. -/
def lay2 (b u : Term) : Term := P ⬝ b ⬝ mu ⬝ (S ⬝ (P ⬝ b ⬝ mu)) ⬝ u

theorem mu_nt : ¬ Tower mu := nt_two _ _ _

theorem arr_hits (b z : Term) (r r' : List Term) : Hits (on (arr b z) r) ↔ Hits (on (arr b z) r') :=
  bury_hits b mu_nt (nt_two _ _ _) (nt_app (nt_two _ _ _)) r r'

theorem one_arr (b z : Term) (r : List Term) : ∃ r', Hd 8 (on (P ⬝ b ⬝ mu ⬝ z) r) (on (arr b z) r') := by
  obtain ⟨y, h⟩ := mu_step b z
  exact ⟨y :: r, h.apps r⟩

/-- When the second layer comes to the head, what it holds and what lies below do not matter. -/
theorem lay2_hits (b u : Term) (E : List Term) : Hits (on (lay2 b u) E) ↔ Hits (arr b (S ⬝ (P ⬝ b ⬝ mu))) := by
  obtain ⟨r', h⟩ := one_arr b (S ⬝ (P ⬝ b ⬝ mu)) (u :: E)
  exact (hits_hd h).trans (arr_hits _ _ r' [])

theorem arr_lay (b u u' : Term) : Hits (arr b (lay2 b u)) → Hits (arr b (lay2 b u')) := by
  let bm := lb b ∙ lb mu
  let x : LT := .leaf (some 2, 0)
  let T := bm ∙ (o ∙ bm) ∙ x
  have e : ∀ Z, er (put 2 (lb Z) (bm ∙ T ∙ (x ∙ T))) = arr b Z := fun Z => by
    simp only [T, bm, x, o, put_app, put_S, put_un, put_free (free_lb _), er, er_lb]; rfl
  have h := exchange (bm ∙ T ∙ (x ∙ T)) (lay2 b u) (lay2 b u') fun E E' h => (lay2_hits b u' E').mpr ((lay2_hits b u E).mp h)
  rwa [e, e] at h

/-- From two letters on the base gets two layers, over some `u`. -/
theorem mu_arr (b : Term) : ∀ (k : Nat) (t : Term) (r : List Term), ∃ u r', Hd (8 * (k + 2)) (on (pn b (k + 2) ⬝ mu ⬝ t) r) (on (arr b (lay2 b u)) r')
  | 0, t, r => by
    obtain ⟨y, h⟩ := mu_step (P ⬝ b) t
    obtain ⟨r', h'⟩ := one_arr b (lay2 b t) (_ :: y :: r)
    exact ⟨t, r', (h.apps r).trans h'⟩
  | k + 1, t, r => by
    obtain ⟨y, h⟩ := mu_step (pn b (k + 2)) t
    obtain ⟨u, r', h'⟩ := mu_arr b k _ (_ :: y :: r)
    exact ⟨u, r', ((h.apps r).trans h').cast (by omega)⟩

/-- **`mu` is blind as well**: all counts of letters `P` from `2` on have the same verdict, for every base, whatever the entries after `mu` are. -/
theorem mu_blind (b t t' : Term) (i j : Nat) (r r' : List Term) :
    Hits (on (pn b (i + 2) ⬝ mu ⬝ t) r) ↔ Hits (on (pn b (j + 2) ⬝ mu ⬝ t') r') := by
  obtain ⟨u, s, h⟩ := mu_arr b i t r
  obtain ⟨u', s', h'⟩ := mu_arr b j t' r'
  exact (hits_hd h).trans ((arr_hits _ _ s []).trans (Iff.trans ⟨arr_lay b u u', arr_lay b u' u⟩ ((arr_hits _ _ [] s').trans (hits_hd h').symm)))

/-- From one letter on such a run never stops with head `S`. -/
theorem mu_no_end (b : Term) : ∀ (k : Nat) (t : Term) (r : List Term), ¬ Ends (on (pn b (k + 1) ⬝ mu ⬝ t) r)
  | 0, t, r => by
    obtain ⟨r', h⟩ := one_arr b t r
    exact fun h' => no_end b mu_nt (nt_two _ _ _) (nt_app (nt_two _ _ _)) r' (ends_hd h h')
  | k + 1, t, r => by
    obtain ⟨y, h⟩ := mu_step (pn b (k + 1)) t
    exact fun h' => mu_no_end b k _ (_ :: y :: r) (ends_hd (h.apps r) h')

/-- `K` never comes to the head of a pure `S`-term. -/
theorem pure_no {t : Term} (ht : PureS t) : ¬ Hits t := by
  rintro ⟨n, v, h, hv⟩
  have p : PureS v := by
    clear hv
    induction h with
    | refl _ => exact ht
    | step h1 _ _ ih => exact ih (HeadRec.steps_pure ht (.single (step?_sound h1)))
  have : ∀ {v : Term}, PureS v → hdK v = false := by
    intro v h
    induction h with
    | S => rfl
    | app _ _ ih _ => exact ih
  rw [this p] at hv; cases hv

/-- The bound `2` in `mu_blind` is needed: base `S`, next entry `K`. -/
theorem mu_one : Hits (pn S 1 ⬝ mu ⬝ K ⬝ S) ∧ ¬ Hits (pn S 2 ⬝ mu ⬝ K ⬝ S) := by
  refine ⟨⟨_, _, .of_runH (n := 13) rfl, rfl⟩, fun h => ?_⟩
  refine pure_no ?_ ((mu_blind S K S 0 0 [S] [S]).mp h)
  show PureS (P ⬝ (P ⬝ S) ⬝ mu ⬝ S ⬝ S)
  simp only [DoubleLetter.P, mu]; repeat constructor

/-- The two-entry law for terms: below a head that is literally no tower, on two entries that are no towers, nothing matters. -/
theorem bury_two {w a b : Term} (hw : ¬ Tower w) (ha : ¬ Tower a) (hb : ¬ Tower b) (r r' : List Term) :
    Hits (on (w ⬝ a ⬝ b) r) ↔ Hits (on (w ⬝ a ⬝ b) r') := by
  have e : ∀ r : List Term, on (w ⬝ a ⬝ b) r = tm (st (lb w ∙ lb a ∙ lb b) (r.map lb)) := fun r => by
    rw [tm_st, map_lb]; simp only [er, er_lb]
  have key : ∀ r r' : List LT, (∃ m, Rch m (st (lb w ∙ lb a ∙ lb b) r) 0) → ∃ m, Rch m (st (lb w ∙ lb a ∙ lb b) r') 0 :=
    fun r r' ⟨m, h⟩ => ⟨m, swap (dead_two (not_sig_lb hw) (not_sig_lb ha) (not_sig_lb hb)) r r' h⟩
  rw [e, e, hits_tm, hits_tm]
  exact ⟨key _ _, key _ _⟩

/-- A contractum has two arguments or more at its head, so it is no tower: "tower-like up to head steps" is "tower". -/
theorem step_nt {t v : Term} (h : step? t = some v) (hs : hdS t = true) : ¬ Tower v := by
  have h1 : ∃ n, Hd (n + 1) t v := ⟨0, .step h hs (.refl _)⟩
  obtain ⟨n, h1⟩ := h1
  obtain ⟨gs, s', hl, h2, rfl⟩ := lift h1 (st (lb t) []) (tm_lb t)
  have : ∀ {gs : List Lf} {a s : St}, SlotToll.Run gs a s → gs ≠ [] → 2 ≤ s.2.length := by
    intro gs a s h
    induction h with
    | nil _ => exact fun h => absurd rfl h
    | @cons s s₁ s₂ hs h1 h2 ih =>
      intro _
      cases h2 with
      | nil _ => obtain ⟨l, x, y, z, r, rfl, rfl⟩ := stp_S h1; simp [st]; omega
      | cons h3 h4 => exact ih (List.cons_ne_nil _ _)
  have h3 := this h2 (by intro e; rw [e] at hl; cases hl)
  obtain ⟨q, w⟩ := s'
  match w, h3 with
  | a :: b :: w, _ =>
    have k : ∀ (w : List Term) (f a b : Term), ¬ Tower (on (f ⬝ a ⬝ b) w) := by
      intro w
      induction w with
      | nil => exact fun f a b => nt_two f a b
      | cons c w ih => exact fun f a b => ih (f ⬝ a) b c
    exact k _ _ _ _

theorem mu_arr1 (b : Term) : ∀ (k : Nat) (t : Term) (r : List Term), ∃ z r', Hd (8 * (k + 1)) (on (pn b (k + 1) ⬝ mu ⬝ t) r) (on (arr b z) r')
  | 0, t, r => let ⟨r', h⟩ := one_arr b t r; ⟨t, r', h⟩
  | k + 1, t, r => by
    obtain ⟨y, h⟩ := mu_step (pn b (k + 1)) t
    obtain ⟨z, r', h'⟩ := mu_arr1 b k _ (_ :: y :: r)
    exact ⟨z, r', ((h.apps r).trans h').cast (by omega)⟩

/-- **A base that is no tower** has one verdict for all `k ≥ 1`, all `t` and all entries below. -/
theorem mu_blind_one {b : Term} (hb : ¬ Tower b) (t t' : Term) (i j : Nat) (r r' : List Term) :
    Hits (on (pn b (i + 1) ⬝ mu ⬝ t) r) ↔ Hits (on (pn b (j + 1) ⬝ mu ⬝ t') r') := by
  let Y := fun z : Term => b ⬝ mu ⬝ (S ⬝ (b ⬝ mu)) ⬝ z
  have nS : ¬ Tower (S ⬝ (b ⬝ mu)) := nt_app (nt_app mu_nt)
  have hY : ∀ z E, Hits (on (Y z) E) ↔ Hits (b ⬝ mu ⬝ (S ⬝ (b ⬝ mu))) := fun z E => bury_two hb mu_nt nS (z :: E) []
  have e : ∀ Z, er (put 2 (lb Z) (lb b ∙ lb mu ∙ .leaf (some 2, 0))) = b ⬝ mu ⬝ Z := fun Z => by
    simp only [put_app, put_un, put_free (free_lb _), er, er_lb]
  have ex : ∀ z z', Hits (b ⬝ mu ⬝ Y z) → Hits (b ⬝ mu ⬝ Y z') := fun z z' h => by
    have := exchange (lb b ∙ lb mu ∙ .leaf (some 2, 0)) (Y z) (Y z') fun E E' h => (hY z' E').mpr ((hY z E).mp h)
    rw [e, e] at this; exact this h
  have a : ∀ z r, Hits (on (arr b z) r) ↔ Hits (b ⬝ mu ⬝ Y z) := fun z r => bury_two hb mu_nt (nt_two _ _ _) ((z ⬝ Y z) :: r) []
  obtain ⟨z, s, h⟩ := mu_arr1 b i t r
  obtain ⟨z', s', h'⟩ := mu_arr1 b j t' r'
  exact (hits_hd h).trans ((a z s).trans (Iff.trans ⟨ex z z', ex z' z⟩ ((a z' s').symm.trans (hits_hd h').symm)))

/-- `k = 0` is not covered, also for a base that is no tower. -/
theorem zero_mu : Hits (pn (S ⬝ S ⬝ S) 0 ⬝ mu ⬝ K ⬝ S ⬝ S) ∧ ¬ Hits (pn (S ⬝ S ⬝ S) 1 ⬝ mu ⬝ K ⬝ S ⬝ S) := by
  refine ⟨⟨_, _, .of_runH (n := 6) rfl, rfl⟩, fun h => ?_⟩
  refine pure_no ?_ ((mu_blind_one (nt_two S S S) K S 0 0 [S, S] [S, S]).mp h)
  show PureS (DoubleLetter.P ⬝ (S ⬝ S ⬝ S) ⬝ mu ⬝ S ⬝ S ⬝ S)
  simp only [DoubleLetter.P, mu]; repeat constructor

/-- A term that is no tower, on two entries that are no towers. -/
def Fm (p : Term) : Prop := ∃ w a x, p = w ⬝ a ⬝ x ∧ ¬ Tower w ∧ ¬ Tower a ∧ ¬ Tower x

theorem Fm.nt {p : Term} (h : Fm p) : ¬ Tower p := by obtain ⟨w, a, x, rfl, _⟩ := h; exact nt_two _ _ _

/-- What lies below the two entries `p`, `q` of `c` does not matter, if there is at least one entry there. -/
def Cut (c p q : Term) : Prop := ∀ (z z' : Term) (E E' : List Term), Hits (on (c ⬝ p ⬝ q) (z :: E)) ↔ Hits (on (c ⬝ p ⬝ q) (z' :: E'))

theorem Cut.up {c p q : Term} (h : Cut c q (p ⬝ q)) : Cut (S ⬝ c) p q := fun z z' E E' => by
  have e : Hd 1 (S ⬝ c ⬝ p ⬝ q) (c ⬝ q ⬝ (p ⬝ q)) := .of_runH rfl
  exact (hits_hd (e.apps (z :: E))).trans ((h z z' E E').trans (hits_hd (e.apps (z' :: E'))).symm)

theorem tower_cut {c : Term} (hc : Tower c) : ∀ {p q : Term}, Fm p → Fm q → Cut c p q := by
  induction hc with
  | S =>
    rintro p q ⟨w, a, x, rfl, hw, ha, hx⟩ _ z z' E E'
    have e : ∀ z, Hd 1 (S ⬝ (w ⬝ a ⬝ x) ⬝ q ⬝ z) (w ⬝ a ⬝ x ⬝ z ⬝ (q ⬝ z)) := fun _ => .of_runH rfl
    exact (hits_hd ((e z).apps E)).trans ((bury_two hw ha hx (z :: (q ⬝ z) :: E) (z' :: (q ⬝ z') :: E')).trans (hits_hd ((e z').apps E')).symm)
  | app _ ih =>
    intro p q hp hq
    refine .up (ih hq ?_)
    obtain ⟨w, a, x, rfl, _, ha, hx⟩ := hp
    exact ⟨w ⬝ a, x, q, rfl, nt_app ha, hx, hq.nt⟩

/-- Five leaves or more. -/
theorem five_cut {c : Term} (hc : Tower c) {p q : Term} (hp : ¬ Tower p) (hq : ¬ Tower q) : Cut (S ⬝ (S ⬝ (S ⬝ (S ⬝ c)))) p q :=
  .up (.up (.up (.up (tower_cut hc ⟨p, q, _, rfl, hp, hq, nt_app (nt_app hq)⟩
    ⟨q, p ⬝ q, _, rfl, hq, nt_app hq, nt_app (nt_app (nt_app hq))⟩))))

/-- If nothing below two entries of `b` matters, then `b` has one verdict for all `k ≥ 1`. -/
theorem mu_blind_cut {b : Term} (hb : ∀ p q, ¬ Tower p → ¬ Tower q → Cut b p q) (t t' : Term) (i j : Nat) (r r' : List Term) :
    Hits (on (pn b (i + 1) ⬝ mu ⬝ t) r) ↔ Hits (on (pn b (j + 1) ⬝ mu ⬝ t') r') := by
  let Y := fun z : Term => b ⬝ mu ⬝ (S ⬝ (b ⬝ mu)) ⬝ z
  have nS : ¬ Tower (S ⬝ (b ⬝ mu)) := nt_app (nt_app mu_nt)
  have e : ∀ Z, er (put 2 (lb Z) (lb b ∙ lb mu ∙ .leaf (some 2, 0) ∙ o)) = b ⬝ mu ⬝ Z ⬝ S := fun Z => by
    simp only [o, put_app, put_un, put_S, put_free (free_lb _), er, er_lb]
  have ex : ∀ z z', Hits (b ⬝ mu ⬝ Y z ⬝ S) → Hits (b ⬝ mu ⬝ Y z' ⬝ S) := fun z z' h => by
    have := exchange (lb b ∙ lb mu ∙ .leaf (some 2, 0) ∙ o) (Y z) (Y z') fun E E' h => (hb _ _ mu_nt nS z z' E E').mp h
    rw [e, e] at this; exact this h
  have a : ∀ z r, Hits (on (arr b z) r) ↔ Hits (b ⬝ mu ⬝ Y z ⬝ S) := fun z r => hb _ _ mu_nt (nt_two _ _ _) (z ⬝ Y z) S r []
  obtain ⟨z, s, h⟩ := mu_arr1 b i t r
  obtain ⟨z', s', h'⟩ := mu_arr1 b j t' r'
  exact (hits_hd h).trans ((a z s).trans (Iff.trans ⟨ex z z', ex z' z⟩ ((a z' s').symm.trans (hits_hd h').symm)))

/-- **Towers with five leaves or more**: one verdict for all `k ≥ 1`. -/
theorem mu_blind_five {c : Term} (hc : Tower c) (t t' : Term) (i j : Nat) (r r' : List Term) :
    Hits (on (pn (S ⬝ (S ⬝ (S ⬝ (S ⬝ c)))) (i + 1) ⬝ mu ⬝ t) r) ↔ Hits (on (pn (S ⬝ (S ⬝ (S ⬝ (S ⬝ c)))) (j + 1) ⬝ mu ⬝ t') r') :=
  mu_blind_cut (fun _ _ => five_cut hc) t t' i j r r'

theorem two_no {b : Term} (hb : PureS b) : ¬ Hits (pn b 2 ⬝ mu ⬝ K) := fun h => by
  refine pure_no ?_ ((mu_blind b K S 0 0 [] []).mp h)
  show PureS (DoubleLetter.P ⬝ (DoubleLetter.P ⬝ b) ⬝ mu ⬝ S)
  have hP : PureS DoubleLetter.P := by simp only [DoubleLetter.P]; repeat constructor
  have hm : PureS mu := by simp only [mu]; repeat constructor
  exact .app (.app (.app hP (.app hP hb)) hm) .S

/-- **The four small towers** tell one letter from two. -/
theorem four_see : ∀ b ∈ [S, S ⬝ S, S ⬝ (S ⬝ S), S ⬝ (S ⬝ (S ⬝ S))], Hits (pn b 1 ⬝ mu ⬝ K) ∧ ¬ Hits (pn b 2 ⬝ mu ⬝ K) := by
  intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl
  · exact ⟨⟨_, _, .of_runH (n := 13) rfl, rfl⟩, two_no (by repeat constructor)⟩
  · exact ⟨⟨_, _, .of_runH (n := 22) rfl, rfl⟩, two_no (by repeat constructor)⟩
  · exact ⟨⟨_, _, .of_runH (n := 30) rfl, rfl⟩, two_no (by repeat constructor)⟩
  · exact ⟨⟨_, _, .of_runH (n := 21) rfl, rfl⟩, two_no (by repeat constructor)⟩

/-! ## A half layer with a letter in front -/

/-- OPEN, `g` in the notes. -/
def opn : Term := S ⬝ (S ⬝ (S ⬝ S)) ⬝ S

theorem opn_rule (y t : Term) : ∃ x, Hd 4 (opn ⬝ y ⬝ t) (y ⬝ (S ⬝ y) ⬝ t ⬝ x) := ⟨_, .of_runH rfl⟩

/-- The half layer `S (J c M) w` is the race letter `L c M` with `w` in its slot. -/
theorem half_is_letter (c M w : Term) : S ⬝ (J c ⬝ M) ⬝ w = Race.L c M ⬝ w := rfl

/-- What OPEN makes of a half layer with a letter in front: `v (M v) (c v (M v))`, `v = S (S (J c M) w)`. -/
def half (c M w : Term) : Term :=
  S ⬝ (S ⬝ (J c ⬝ M) ⬝ w) ⬝ (M ⬝ (S ⬝ (S ⬝ (J c ⬝ M) ⬝ w))) ⬝ (c ⬝ (S ⬝ (S ⬝ (J c ⬝ M) ⬝ w)) ⬝ (M ⬝ (S ⬝ (S ⬝ (J c ⬝ M) ⬝ w))))

theorem open_half (c M w t : Term) (r : List Term) : ∃ r', Hd 8 (on (opn ⬝ (S ⬝ (J c ⬝ M) ⬝ w) ⬝ t) r) (on (half c M w) r') := by
  have h : ∃ x y z, Hd 8 (opn ⬝ (S ⬝ (J c ⬝ M) ⬝ w) ⬝ t) (half c M w ⬝ x ⬝ y ⬝ z) := ⟨_, _, _, .of_runH rfl⟩
  obtain ⟨x, y, z, h⟩ := h
  exact ⟨x :: y :: z :: r, h.apps r⟩

/-- `half`, with labelled leaves. -/
def halfL (c M w : LT) : LT := core c M (o ∙ (Lt 0 0 0 0 c M ∙ w))

theorem half_nt (c M w : LT) : ¬ Sig (o ∙ (Lt 0 0 0 0 c M ∙ w)) := not_sig_app (half_not_sig _ _ _ _ _ _ _)

theorem half_dead (c M w : LT) (β : List LT) : Dead β (st (halfL c M w) β) := core_dead c M (half_nt c M w) β

theorem half_good {m : Nat} {c M : LT} (hc : has (mk m) c = false) (hM : has (mk m) M = false) (k : Nat) : Good m (halfL c M (.leaf (some m, k))) := by
  have nv := half_nt c M (.leaf (some m, k))
  have gv : Good m (o ∙ (Lt 0 0 0 0 c M ∙ .leaf (some m, k))) := .app (.free rfl) (.slot _ _ _ _ _ hc hM) (.inr rfl)
  have gM : Good m (M ∙ (o ∙ (Lt 0 0 0 0 c M ∙ .leaf (some m, k)))) := .app (.free hM) gv (.inr hM)
  exact .app (.app gv gM (.inl (not_sig_app nv))) (.app (.app (.free hc) gv (.inr hc)) gM (.inl (not_sig_app nv))) (.inl (not_sig_app (not_sig_app nv)))

/-- **What the half layer holds never comes to the head**: let `w` be the unknown `m`, and let `c` and `M` not hold it.  In every run, of any length, `m` is not at the head, and nothing
below is touched. -/
theorem lost_never {m : Nat} {c M : LT} (hc : has (mk m) c = false) (hM : has (mk m) M = false) (k : Nat) (β : List LT) {hs : List Lf} {s : St}
    (h : Run hs (st (halfL c M (.leaf (some m, k))) β) s) : mk m s.1 = false ∧ ∃ W, s.2 = W ++ β :=
  ⟨never hs.length _ β (half_good hc hM k) (half_dead _ _ _ _) hs s (Nat.le_refl _) h, half_dead _ _ _ _ _ _ h⟩

/-- **The run does not depend on what the half layer holds**, nor on what lies below: the same number of steps, and the same head atom at every step. -/
theorem lost (c M w w' : Term) (r r' : List Term) {n : Nat} {v : Term} (h : Hd n (on (half c M w) r) v) :
    ∃ v', Hd n (on (half c M w') r') v' ∧ atom v' = atom v := by
  have et : ∀ w r, on (er (put 2 (lab 0 w) (halfL (lab 0 c) (lab 0 M) (.leaf (some 2, 0))))) r = on (half c M w) r := fun w r => by
    simp only [halfL, core, o, Lt, put_app, put_S, put_un, put_lab, er, er_lab]; rfl
  rw [← et] at h
  obtain ⟨v', h1, e⟩ := heads_gen (half_good (free_lab c 0) (free_lab M 0) 0) (half_dead _ _ _) w w' r r' h
  rw [et] at h1
  exact ⟨v', h1, e⟩

/-! ## COUNTDOWN -/

/-- The code of COUNTDOWN: it reads the rest. -/
def cnt₀ : Term := S ⬝ opn

/-- **COUNTDOWN loses its copy of the whole number**: from two letters on, it is after `20` steps at a half layer that holds the whole number, with a letter in front.  So `lost_never` and `lost` apply with
`w = S (ls cnt₀ b (m + 2))`, for every base `b`. -/
theorem countdown_loses (b t : Term) (m : Nat) (r : List Term) : ∃ r', Hd 20 (on (opn ⬝ ls cnt₀ b (m + 2) ⬝ t) r)
    (on (half cnt₀ (S ⬝ ls cnt₀ b m) (S ⬝ ls cnt₀ b (m + 2))) r') := by
  have h : ∀ B, ∃ t' r₁, Hd 12 (opn ⬝ l cnt₀ (l cnt₀ B) ⬝ t)
      (on (opn ⬝ (S ⬝ (J cnt₀ ⬝ (S ⬝ B)) ⬝ (S ⬝ l cnt₀ (l cnt₀ B))) ⬝ t') r₁) := fun B => ⟨_, [_, _, _, _, _], .of_runH rfl⟩
  obtain ⟨t', r₁, h⟩ := h (ls cnt₀ b m)
  obtain ⟨r', h'⟩ := open_half cnt₀ (S ⬝ ls cnt₀ b m) (S ⬝ ls cnt₀ b (m + 2)) t' (r₁ ++ r)
  have e : ∀ u, on (on u r₁) r = on u (r₁ ++ r) := fun u => (List.foldl_append ..).symm
  have h1 := h.apps r
  rw [show List.foldl Term.app (on (opn ⬝ (S ⬝ (J cnt₀ ⬝ (S ⬝ ls cnt₀ b m)) ⬝ (S ⬝ l cnt₀ (l cnt₀ (ls cnt₀ b m)))) ⬝ t') r₁) r = _ from e _] at h1
  exact ⟨r', (h1.trans h').cast rfl⟩

/-- If the front is a base, what the half layer holds can come to the head. -/
theorem base_front : Hits (opn ⬝ (S ⬝ S ⬝ K) ⬝ S) := ⟨_, _, .of_runH (n := 9) rfl, rfl⟩

/-- With the base `S` in front, what the half layer holds comes to the head, whatever it is. -/
theorem front_any (w t : Term) (r : List Term) : ∃ r', Hd 9 (on (opn ⬝ (S ⬝ S ⬝ w) ⬝ t) r) (on w r') := by
  have h : ∃ a b c d e, Hd 9 (opn ⬝ (S ⬝ S ⬝ w) ⬝ t) (w ⬝ a ⬝ b ⬝ c ⬝ d ⬝ e) := ⟨_, _, _, _, _, .of_runH rfl⟩
  obtain ⟨a, b, c, d, e, h⟩ := h
  exact ⟨a :: b :: c :: d :: e :: r, h.apps r⟩

/-- **One letter on the base `S`**: the copy of the whole number does come back. -/
theorem one_letter (t : Term) (r : List Term) : ∃ r', Hd 21 (on (opn ⬝ ls cnt₀ S 1 ⬝ t) r) (on (S ⬝ ls cnt₀ S 1) r') := by
  have h : ∃ t' a b c d e, Hd 12 (opn ⬝ ls cnt₀ S 1 ⬝ t) (opn ⬝ (S ⬝ S ⬝ (S ⬝ ls cnt₀ S 1)) ⬝ t' ⬝ a ⬝ b ⬝ c ⬝ d ⬝ e) :=
    ⟨_, _, _, _, _, _, .of_runH rfl⟩
  obtain ⟨t', a, b, c, d, e, h⟩ := h
  obtain ⟨r', h'⟩ := front_any (S ⬝ ls cnt₀ S 1) t' (a :: b :: c :: d :: e :: r)
  exact ⟨r', (h.apps r).trans h'⟩

end Trail
