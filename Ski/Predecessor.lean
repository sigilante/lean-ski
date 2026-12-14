import Ski.SlotRound
import Ski.Adjacency
import Ski.HeadRec
import Ski.Rebase
open Term HnfS

/-!
# Predecessor: the backward calculus of head steps, the self-order law, and two regress lemmas

Notes: `notes/UNIV-P4-FEEDBACK.md` §302–§311 (here §305, §309).  Integrated from kernel-checked drafts
(`Calc.lean`, `Order.lean`, `Ax.lean`, `Reassemble.lean`, `Gadget.lean`, `Skel.lean`, `Regress.lean`, `Front2.lean`;
namespaces `QuineT` … `QuineT7`, all now `Predecessor`).  No script, no search, no enumeration; every run is a hand
prediction checked by `rfl`, or a proof.  Statements are unchanged from the drafts.  The unnamed `example` of `Ax.lean`
is kept as `reassembly_example`.

PROVED (pure head steps; `Hd n t u` = `n` head `S`-steps from `t` to `u`; every term named is arbitrary).
* `pred_iff` (the predecessor rule): `hdS t = true ∧ step? t = some u` iff
  `∃ A b c r, args u = A ++ c :: (b ⬝ c) :: r ∧ t = on S (on (hd u) A :: b :: c :: r)`.  So `u` has a one-step
  predecessor splitting at index `i` exactly when entry `i + 1` of `u` is an application whose argument is entry `i`,
  and the predecessor is then fixed by `i` and that application's function part.
* `zl_pred`: for `T ≠ T3`, every one-step predecessor of `Zl U w` on `S T :: J` is `S` on `[on (Zl U w) P, b, c, …]`
  with `S T :: J = P ++ c :: (b ⬝ c) :: r` (the lead already assembled in the first entry).
* THE SELF-ORDER LAW.  `Lsp D g`: `D` occurs in an argument on the left spine of `g`; `Bad D t`: `t` has a subterm
  `g ⬝ D` with `Lsp D g`.  `bad_step`: if a head step `t → u` gives a `Bad D` term, then `t` is `Bad D` or the step is
  `S a b c r` with `b ⬝ c = D`.  `bad_run`: along `Hd n t v` with `t` not `Bad D` and `v` `Bad D`, some step `j < n`
  is `S a b c r` with `b ⬝ c = D`.  `self_app_needs_reassembly`: if `Hd n t (S a D D r)` and `t` is not `Bad D`, then
  some earlier step `j < n` (from the term reached after `j` steps, of the form `S a b c r`) has `b ⬝ c = D`: `D ⬝ D`
  is born from a start that is not `Bad D` only after a step whose new node IS `D` (a re-assembly of `D`).
* THE EXCEPTION OCCURS: `reassembly_example`: `S S S d (S d) x` reaches `d (S d) ((S d) (S d)) x` in 2 steps (`D = S d`
  is re-assembled in front of a bare `D`, then `D ⬝ D` is born).  `reassemble`: with `D = D' ⬝ (X ⬝ D')`,
  `S (S S) X D' D r` reaches `X D' D (D ⬝ D) r` in 3 steps.
* `fn_not_entry`: `g ∈ args (g ⬝ v) → v = g` (opening a term never yields its own function part, unless it is a
  self-application).  `prefix_was_arg`: if `on p l` is an argument (`AOcc`) of a term reached by `Hd n t v`, and no
  `on p (l₁ ++ [x])` with `l = l₁ ++ x :: l₂` is an argument of `t`, then `p` is an argument of some term reached after
  `j ≤ n` steps.
* `gadget` (6 steps: `S S (S A) T3 (S T) x` reaches the lead `Zl U w` on `[S T, …]`), `skel` (3 steps: the closed form of
  the coordinator's skeleton), `alpha_open` (2 steps), `alpha_birth` (3 steps).  Helpers: `on_append`, `lsp_occ`,
  `lsp_on`, `lsp_on_of_mem`, `lsp_of_occ_head`.

BY HAND, NOT PROVED HERE (§305, §309, §311): the regress ("a term's function part is never among the
entries its own opening yields; grouping level `j` needs level `j + 1`": `fn_not_entry` and `prefix_was_arg` are the
only parts in Lean, and `prefix_was_arg` does not say that the earlier birth of `p` is impossible); the claim C(m);
the 2-front law; the backward lists of depth 4 from the two round starts; and that the start `w σ x` with `w = D ⬝ D`
is not `Bad D` (the hypothesis `ht` of `self_app_needs_reassembly` is not discharged for any concrete start here).

WHAT THIS IS NOT.  Not an impossibility result: there is no "no quine" theorem here, and the exception above shows that
`D ⬝ D` CAN be born.  No claim of universality.  The self-reproducing continuation (SlotRound's open piece) is neither
built nor excluded.  [SUPERSEDED: see AFTER REVIEW below: as stated for every `σ = S T` and every `x` it is impossible
for pure-S `w` (`NoQuine.no_open_piece`); "neither built nor excluded" holds only for pure-S arguments that may be
fired.]
Source: notes §303–§311 (here §305, §309).
AFTER REVIEW (§313; this block corrects the prose above where they differ).  `pred_iff` is about one head S-STEP
(with the K and I rules every term has predecessors); places count from 0; the predecessor per split is unique.
`prefix_was_arg` is trivially true when `p` is already an argument of the start (`j = 0`); "born in increasing order,
each at place 2" is in its proof, not its statement.  `reassembly_example` supplies `D`'s parts (`d` and `S d`) as
separate entries: it is not the generic start of `D`.  LATER: `NoQuine.never_arg` proves that a pure-S program run on
opaque arguments is never re-born as an argument; so "neither built nor excluded" above holds only for the piece
with pure-S arguments that may be fired.  The regress by itself excluded nothing (it bottoms out at `S`).
-/


namespace Predecessor
open GrowthWall (hd args hd_on args_on on_hd_args)
open ParityReader (hdS)
open ParityStack (Hd runH)
open SteeredLoop (on)
open SlotRound (Zl Yw T3)

/-- on over an appended list. -/
theorem on_append (t : Term) (l₁ l₂ : List Term) : on t (l₁ ++ l₂) = on (on t l₁) l₂ := List.foldl_append

/-- **PRED (the predecessor rule).**  `t` is a one-step head predecessor of `u` (head `S`, `step? t = some u`)
iff the entry list of `u` splits as `A ++ c :: (b ⬝ c) :: r` and `t = S (on (hd u) A) b c r`.
So a predecessor exists only at an index `i` where entry `i + 1` is an application whose ARGUMENT is entry `i`;
the predecessor is then determined by `i` and by the function part `b` of entry `i + 1`. -/
theorem pred_iff (t u : Term) :
    (hdS t = true ∧ step? t = some u) ↔
      ∃ A b c r, args u = A ++ c :: (b ⬝ c) :: r ∧ t = on S (on (hd u) A :: b :: c :: r) := by
  constructor
  · rintro ⟨hs, h⟩
    obtain ⟨a, b, c, r, ht, hu, hh, ha⟩ := Adjacency.step_entries hs h
    refine ⟨args a, b, c, r, ha, ?_⟩
    rw [ht, hh, on_hd_args]
  · rintro ⟨A, b, c, r, hl, rfl⟩
    refine ⟨ParityReader.hdS_foldl _ rfl, ?_⟩
    have := Adjacency.step_of (on (hd u) A) b c r
    rw [this, ← on_append, ← hl, on_hd_args]

/-- The lead's start `Zl U w` on `σ :: J` has, for `σ = S T` with `T ≠ T3`, only predecessors whose
first entry is `on (Zl U w) (σ :: J₀)` for a prefix `J₀` of `J` minus its last split point, or `Zl U w` itself:
precisely, every predecessor is `S (on (Zl U w) P) b c r` with `P` a prefix of `σ :: J`. -/
theorem zl_pred (U w T : Term) (J : List Term) (hT : T ≠ T3) (t : Term)
    (hs : hdS t = true) (h : step? t = some (on (Zl U w) (S ⬝ T :: J))) :
    ∃ P b c r, t = on S (on (Zl U w) P :: b :: c :: r) ∧ S ⬝ T :: J = P ++ c :: (b ⬝ c) :: r := by
  obtain ⟨A, b, c, r, hl, rfl⟩ := (pred_iff t _).1 ⟨hs, h⟩
  have e1 : on (Zl U w) (S ⬝ T :: J) = on S
      ((S ⬝ (S ⬝ (S ⬝ Yw U w) ⬝ S)) :: T3 :: S ⬝ T :: J) := rfl
  rw [e1, Adjacency.args_onS] at hl
  have eh : hd (on (Zl U w) (S ⬝ T :: J)) = S := by rw [hd_on]; rfl
  rw [eh]
  match A, hl with
  | [], hl =>
    simp only [List.nil_append, List.cons.injEq] at hl
    obtain ⟨rfl, h2, -⟩ := hl
    simp [T3, KeepWalk.cc] at h2
  | [_], hl =>
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at hl
    obtain ⟨-, rfl, h2, -⟩ := hl
    exact absurd (Term.app.inj h2).2 hT
  | x :: y :: P, hl =>
    simp only [List.cons_append, List.cons.injEq] at hl
    obtain ⟨rfl, rfl, hl⟩ := hl
    exact ⟨P, b, c, r, by simp; rfl, hl⟩

end Predecessor


/-!
## The self-order law (T): self-data never stands behind a copy of itself, unless it is RE-ASSEMBLED

`Lsp D g`: `D` occurs inside some ARGUMENT on the left spine of `g` (g = f ⬝ X with D in X, or recursively in f).
`Bad D t`: some subterm of `t` is `g ⬝ D` with `Lsp D g`, i.e. some spine of `t` has an entry containing `D` IN FRONT OF an
entry equal to `D`.  LAW: a head step from a term that is not `Bad D` gives a term that is not `Bad D`, unless the step
RE-ASSEMBLES `D` (its new node `b ⬝ c` equals `D`).  So the birth of `D ⬝ D` as an argument (step `S a D D r`) needs an
earlier re-assembly of `D` from its own last-argument split (b = D minus its last argument at place 2, c = that last
argument at place 3).  Real terms: no atoms.
-/

namespace Predecessor
open GrowthWall (hd args)
open ParityReader (hdS)
open ParityStack (Hd)
open SteeredLoop (on)
open WriteCompare (Occ)

def Lsp (D : Term) : Term → Prop
  | f ⬝ X => Occ D X ∨ Lsp D f
  | _ => False

def Bad (D t : Term) : Prop := ∃ g, Occ (g ⬝ D) t ∧ Lsp D g

theorem lsp_occ {D : Term} : ∀ {g : Term}, Lsp D g → Occ D g
  | _ ⬝ _, .inl h => .right _ h
  | _ ⬝ _, .inr h => .left _ (lsp_occ h)

/-- `Lsp` of a spine `on Q l`: from `Q` or from an entry of `l`. -/
theorem lsp_on {D : Term} : ∀ (Q : Term) (l : List Term), Lsp D (on Q l) → Lsp D Q ∨ ∃ z ∈ l, Occ D z
  | Q, [], h => .inl h
  | Q, x :: l, h => by
    rcases lsp_on (Q ⬝ x) l h with h | ⟨z, hz, h⟩
    · rcases h with h | h
      · exact .inr ⟨x, List.mem_cons_self .., h⟩
      · exact .inl h
    · exact .inr ⟨z, List.mem_cons_of_mem _ hz, h⟩

theorem lsp_on_of_mem {D : Term} (Q : Term) : ∀ (l : List Term) {z : Term}, z ∈ l → Occ D z → Lsp D (on Q l)
  | x :: l, z, hz, h => by
    rcases List.mem_cons.1 hz with rfl | hz
    · -- `on (Q ⬝ z) l` has `Q ⬝ z` on its left spine
      have : ∀ (l : List Term) (P : Term), Lsp D P → Lsp D (on P l) := by
        intro l; induction l with
        | nil => intro P h; exact h
        | cons y l ih => intro P h; exact ih (P ⬝ y) (.inr h)
      exact this l _ (.inl h)
    · exact lsp_on_of_mem (Q ⬝ x) l hz h

theorem lsp_of_occ_head {D : Term} : ∀ (l : List Term) (P : Term), Lsp D P → Lsp D (on P l)
  | [], _, h => h
  | y :: l, P, h => lsp_of_occ_head l (P ⬝ y) (.inr h)

/-- **THE ONE-STEP LAW.** -/
theorem bad_step {D t u : Term} (hs : hdS t = true) (h : step? t = some u) (hb : Bad D u) :
    Bad D t ∨ ∃ a b c r, t = on S (a :: b :: c :: r) ∧ b ⬝ c = D := by
  obtain ⟨g, hg, hl⟩ := hb
  obtain ⟨a, b, c, r, ht, hc⟩ := Adjacency.occ_step hs h hg
  have ht2 : t = on (S ⬝ a ⬝ b ⬝ c) r := ht
  have hQ : Occ (S ⬝ a ⬝ b ⬝ c) t := by rw [ht2]; exact Adjacency.occ_self_on _ _
  rcases hc with hc | hc | hc | ⟨r₁, r₂, er, hc⟩
  · exact .inl ⟨g, hc, hl⟩
  · -- g ⬝ D = b ⬝ c : the old node (S a b) ⬝ D
    obtain ⟨rfl, rfl⟩ := Term.app.inj hc
    exact .inl ⟨S ⬝ a ⬝ g, hQ, .inl (lsp_occ hl)⟩
  · -- g ⬝ D = a ⬝ c : the old node (S a b) ⬝ D
    obtain ⟨rfl, rfl⟩ := Term.app.inj hc
    exact .inl ⟨S ⬝ g ⬝ b, hQ, .inr (.inl (lsp_occ hl))⟩
  · -- a spine node of the new main spine
    rcases List.eq_nil_or_concat r₁ with rfl | ⟨r₀, z, rfl⟩
    · -- g ⬝ D = a c (b c): re-assembly
      obtain ⟨-, rfl⟩ := Term.app.inj hc
      exact .inr ⟨a, b, c, r, ht, rfl⟩
    · have hc' : g ⬝ D = on (a ⬝ c ⬝ (b ⬝ c)) r₀ ⬝ z := by
        rw [hc, List.concat_eq_append]; exact List.foldl_append
      obtain ⟨rfl, rfl⟩ := Term.app.inj hc'
      -- the old node on (S a b c) r₀ ⬝ D occurs in t
      have hocc : Occ (on (S ⬝ a ⬝ b ⬝ c) r₀ ⬝ D) t := by
        rw [ht2, er, List.concat_eq_append, List.append_assoc]
        have := Adjacency.occ_prefix (S ⬝ a ⬝ b ⬝ c) (r₀ ++ [D]) r₂
        rw [List.append_assoc] at this
        rw [show on (S ⬝ a ⬝ b ⬝ c) (r₀ ++ [D]) = on (S ⬝ a ⬝ b ⬝ c) r₀ ⬝ D from List.foldl_append] at this
        exact this
      rcases lsp_on _ r₀ hl with h1 | ⟨z, hz, h1⟩
      · -- D inside an argument of a c (b c): in a, in c, or in b c
        rcases h1 with h1 | h1
        · rcases WriteCompare.Occ.app_inv h1 with e | h1 | h1
          · exact .inr ⟨a, b, c, r, ht, e.symm⟩
          · exact .inl ⟨_, hocc, lsp_of_occ_head r₀ _ (.inr (.inl h1))⟩
          · exact .inl ⟨_, hocc, lsp_of_occ_head r₀ _ (.inl h1)⟩
        · rcases h1 with h1 | h1
          · exact .inl ⟨_, hocc, lsp_of_occ_head r₀ _ (.inl h1)⟩
          · -- Lsp D a
            exact .inl ⟨_, hocc, lsp_of_occ_head r₀ _ (.inr (.inr (.inl (lsp_occ h1))))⟩
      · exact .inl ⟨_, hocc, lsp_on_of_mem _ r₀ hz h1⟩

/-- **THE RUN LAW.** Along a head run from a term that is not `Bad D` to a `Bad D` term, some step re-assembles `D`. -/
theorem bad_run {D : Term} {n : Nat} {t v : Term} (h : Hd n t v) (ht : ¬ Bad D t) (hv : Bad D v) :
    ∃ j a b c r, j < n ∧ Hd j t (on S (a :: b :: c :: r)) ∧ b ⬝ c = D := by
  have hstep : ∀ t u, hdS t = true → step? t = some u → Bad D u →
      Bad D t ∨ ∃ a b c r, t = on S (a :: b :: c :: r) ∧ b ⬝ c = D :=
    fun _ _ hs h1 hb => bad_step hs h1 hb
  rcases Adjacency.back hstep h hv with h0 | ⟨j, x, hj, hx, a, b, c, r, rfl, e⟩
  · exact absurd h0 ht
  · exact ⟨j, a, b, c, r, hj, hx, e⟩

/-- **NO SELF-APPLICATION WITHOUT RE-ASSEMBLY.** If `D ⬝ D` is born (a step `S a D D r` is reached) from a start that
is not `Bad D`, then an earlier step re-assembled `D`. -/
theorem self_app_needs_reassembly {D : Term} {n : Nat} {t a : Term} {r : List Term}
    (h : Hd n t (on S (a :: D :: D :: r))) (ht : ¬ Bad D t) :
    ∃ j a b c r, j < n ∧ Hd j t (on S (a :: b :: c :: r)) ∧ b ⬝ c = D := by
  refine bad_run h ht ⟨S ⬝ a ⬝ D, ?_, .inl .refl⟩
  exact Adjacency.occ_prefix S [a, D, D] r

end Predecessor

namespace Predecessor
open ParityStack (Hd)

/-- The re-assembly loophole is real: D = S d re-assembled in front of a bare D, then D ⬝ D is born (step 2). -/
theorem reassembly_example (d x : Term) : Hd 2 (S ⬝ S ⬝ S ⬝ d ⬝ (S ⬝ d) ⬝ x) (d ⬝ (S ⬝ d) ⬝ ((S ⬝ d) ⬝ (S ⬝ d)) ⬝ x) := .of_runH rfl
end Predecessor


namespace Predecessor
open ParityStack (Hd)
/-- Re-assembly gadget: with D = D' ⬝ (X ⬝ D'), the state S (S S) X D' D reaches X D' D (D ⬝ D) in 3 steps:
step 1 writes X D' DIRECTLY BEHIND D' (the step's own (c, b c) pair), step 2 re-assembles D = D' ⬝ (X D') in front of
the bare D, step 3 is the self-application D ⬝ D.  All symbolic. -/
theorem reassemble (X D' r : Term) :
    Hd 3 (S ⬝ (S ⬝ S) ⬝ X ⬝ D' ⬝ (D' ⬝ (X ⬝ D')) ⬝ r)
      (X ⬝ D' ⬝ (D' ⬝ (X ⬝ D')) ⬝ ((D' ⬝ (X ⬝ D')) ⬝ (D' ⬝ (X ⬝ D'))) ⬝ r) := .of_runH rfl
end Predecessor


namespace Predecessor
open ParityStack (Hd)
open SteeredLoop (on)
open SlotRound (Zl Yw T3)

/-- Entry gadget: `S S (S A) T3` behaves on `σ` as the lead `Zl U w = S A T3` after 6 steps
(A = S (S (S (Yw U w)) S)).  Every input symbolic. -/
theorem gadget (U w T x : Term) :
    Hd 6 (S ⬝ S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ Yw U w) ⬝ S))) ⬝ T3 ⬝ (S ⬝ T) ⬝ x)
      (on (Zl U w) [S ⬝ T, (S ⬝ T) ⬝ (Zl U w ⬝ (S ⬝ T)), x,
        ((S ⬝ T) ⬝ (Zl U w ⬝ (S ⬝ T)) ⬝ ((Zl U w ⬝ (S ⬝ T)) ⬝ ((S ⬝ T) ⬝ (Zl U w ⬝ (S ⬝ T))))) ⬝ x]) :=
  .of_runH rfl

end Predecessor

namespace Predecessor
open ParityStack (Hd)
open SlotRound (Yw)

/-- Coordinator's skeleton, closed form: q = S (S p), L = S p q, w = L ⬝ K, K = S (S (S U)) (K ⬝ w = Yw U w).
The state S (S (q ⬝ K)) L K r reaches S on [p, w, Yw U w, Yw U w, r] in 3 steps (w born at step 1). -/
theorem skel (p U r : Term) :
    Hd 3 (S ⬝ (S ⬝ (S ⬝ (S ⬝ p) ⬝ (S ⬝ (S ⬝ (S ⬝ U))))) ⬝ (S ⬝ p ⬝ (S ⬝ (S ⬝ p))) ⬝ (S ⬝ (S ⬝ (S ⬝ U))) ⬝ r)
      (S ⬝ p ⬝ (S ⬝ p ⬝ (S ⬝ (S ⬝ p)) ⬝ (S ⬝ (S ⬝ (S ⬝ U))))
         ⬝ Yw U (S ⬝ p ⬝ (S ⬝ (S ⬝ p)) ⬝ (S ⬝ (S ⬝ (S ⬝ U))))
         ⬝ Yw U (S ⬝ p ⬝ (S ⬝ (S ⬝ p)) ⬝ (S ⬝ (S ⬝ (S ⬝ U)))) ⬝ r) := .of_runH rfl
end Predecessor


namespace Predecessor
open GrowthWall (hd args)
open ParityStack (Hd)
open SteeredLoop (on)
open WriteCompare (Occ)
open Adjacency (AOcc)
open HeadRec (sz sz_pos)

/-- A term's function part is never among the entries its own opening yields, unless the term is a self-application. -/
theorem fn_not_entry (g v : Term) (h : g ∈ args (g ⬝ v)) : v = g := by
  rw [GrowthWall.args_app] at h
  rcases List.mem_append.1 h with h | h
  · -- g would be an argument of itself: size
    exfalso
    have hs : Occ g g := .refl
    have h1 : Occ (g) (on (hd g) (args g)) := by rw [GrowthWall.on_hd_args]; exact .refl
    have h2 := Adjacency.occ_mem (hd g) h
    rw [GrowthWall.on_hd_args] at h2
    -- g ∈ args g gives a proper subterm equal to g
    have : ∀ t : Term, t ∈ args t → False := by
      intro t
      induction t with
      | app f x ihf ihx =>
        intro ht
        rw [GrowthWall.args_app] at ht
        rcases List.mem_append.1 ht with ht | ht
        · have := Adjacency.occ_mem (hd f) ht
          rw [GrowthWall.on_hd_args] at this
          have h1 := this.sz_le
          revert h1; show _ ≤ _ → False; intro h1
          first | (have h2 := sz_pos x; simp only [sz] at h1; omega) | (have h2 := TransferLoop.sz_pos x; simp only [TransferLoop.sz] at h1; omega)
        · simp at ht
          have h1 := congrArg sz ht
          have h2 := sz_pos f; simp only [sz] at h1; omega
      | _ => intro ht; simp [args] at ht
    exact this g h
  · simp at h; exact h.symm

/-- **THE SPINE-BIRTH REGRESS (formal form).**  If `on p l` is an argument of a later term, and no `on p l₁` with `l₁` a
NON-EMPTY prefix of `l` is an argument of the start, then `p` itself is an argument (an entry of some spine) of some term of
the run; iterating `born`, the prefixes `on p l₁` are born in increasing order, each at place 2 of a step... (here: the
conclusion kept to `p`). -/
theorem prefix_was_arg (p : Term) : ∀ (l : List Term) {n : Nat} {t v : Term}, Hd n t v → AOcc (on p l) v →
    (∀ l₁ x l₂, l = l₁ ++ x :: l₂ → ¬ AOcc (on p (l₁ ++ [x])) t) →
    ∃ j u, j ≤ n ∧ Hd j t u ∧ AOcc p u := by
  intro l
  suffices H : ∀ m (l : List Term), l.length = m → ∀ {n : Nat} {t v : Term}, Hd n t v → AOcc (on p l) v →
      (∀ l₁ x l₂, l = l₁ ++ x :: l₂ → ¬ AOcc (on p (l₁ ++ [x])) t) → ∃ j u, j ≤ n ∧ Hd j t u ∧ AOcc p u from fun {n t v} => H _ l rfl (n := n) (t := t) (v := v)
  intro m
  induction m with
  | zero =>
    intro l hl n t v h hv _
    rw [List.length_eq_zero_iff.1 hl] at hv; exact ⟨n, v, Nat.le_refl _, h, hv⟩
  | succ m ihm =>
    intro l hl n t v h hv hno
    rcases List.eq_nil_or_concat l with rfl | ⟨l', x, rfl⟩
    · exact absurd hl (by rw [List.length_nil]; exact Nat.noConfusion)
    have hl' : l'.length = m := by rw [List.length_concat] at hl; exact Nat.succ.inj hl
    rw [List.concat_eq_append] at hv hno
    have ht : ¬ AOcc (on p (l' ++ [x])) t := hno l' x [] rfl
    obtain ⟨j, a, b, c, r, hj, hs, hw, -⟩ := Adjacency.born h hv ht
    have e : on p (l' ++ [x]) = on p l' ⬝ x := List.foldl_append
    rw [e] at hw
    obtain ⟨rfl, rfl⟩ := Term.app.inj hw
    have hb : AOcc (on p l') (on S (a :: on p l' :: x :: r)) := Adjacency.aocc_mem S (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hno' : ∀ l₁ y l₂, l' = l₁ ++ y :: l₂ → ¬ AOcc (on p (l₁ ++ [y])) t := by
      intro l₁ y l₂ e'
      exact hno l₁ y (l₂ ++ [x]) (by rw [e', List.append_assoc]; rfl)
    obtain ⟨j', u, hj', hu, hp⟩ := ihm l' hl' hs hb hno'
    exact ⟨j', u, Nat.le_trans hj' (Nat.le_of_lt hj), hu, hp⟩

end Predecessor


namespace Predecessor
open ParityStack (Hd)
open Rebase (ul al)
/-- (α) route: an opener `S (ul B) x` at place 1 with `y` bare at place 3 starts the rebase round on `y` (2 steps). -/
theorem alpha_open (B x x' y r : Term) :
    Hd 2 (S ⬝ (S ⬝ ul B ⬝ x) ⬝ x' ⬝ y ⬝ r) (ul B ⬝ y ⬝ (x ⬝ y) ⬝ (x' ⬝ y) ⬝ r) := .of_runH rfl
/-- (α) birth of `ul B` = (S (S n)) ⬝ S two places in front of a bare `y` (n = al T3 B), then the round on `y` (3 steps). -/
theorem alpha_birth (B y r : Term) :
    Hd 3 (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ al Launch.T3 B)) ⬝ S ⬝ y ⬝ r) (ul B ⬝ y ⬝ (S ⬝ ul B ⬝ y) ⬝ r) := .of_runH rfl
end Predecessor
