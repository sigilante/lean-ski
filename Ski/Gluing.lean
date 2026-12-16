import Ski.Dilemma
open Term

/-!
# Gluing: the jump glues `x j` to `x h`

Head runs of pure-`S` open terms (`StallLaw.Tm`, `S` rule only), read as `S` applied to a list of *items*:
a step on items `a :: b :: c :: R` gives the items `targs a ++ c :: (b ⋆ c) :: R` under the head `thd a`
(`TwinLaw.step_items`).  Two variables `x j` and `x h`.

* `glue` (**the jump glues**): start from `S` applied to items `L ++ M` where no item of `L` holds `x h` and no
  item of `M` holds `x j` (so no item holding `x h` stands ahead of an item holding `x j`; the
  head `S` holds neither).  If the run ends with `x h` at the head, `trun n t = some u`, `thd u = x h`, then
  EVERY item of `u` that holds `x j` also holds `x h`.  No exception is needed for the pieces (`targs a`) of
  the last consumed item `a`: the invariant used is `TwinLaw.ordOK`, the node-level order law (every node
  `u v` whose right part holds `x j` and not `x h` has a left part without `x h`), which is preserved by each
  step (`TwinLaw.ord_step`) and applies inside items, so it survives the unfolding of `a`.
* `glue_ord`: the same conclusion from the hypothesis `ordOK (isv h) (isv j) t` alone (the general form).
* `glue_idx`: the hypothesis in index form, with a cut `q` (`x h` in no item of index `< q`, `x j` in no item
  of index `≥ q`).
* `jump_glues`: an atom-headed step (`targs a = []`) on `a :: b :: c :: R` gives head `a` and items
  `c :: (b ⋆ c) :: R` (from `Dilemma.atom_step`, `Dilemma.head_of_step`).  `jump_glues_next`: if the run goes on
  (so `a = S`) with `R = d :: R'`, the next step consumes `c`: head `thd c`, items `targs c ++ d :: (b ⋆ c ⋆ d) :: R'`
  (`jump_glues_idx`: indices `|targs c|`, `|targs c| + 1`).  So when `thd c = x h` the head is then `x h`, no further step is possible, and the
  glued `b ⋆ c` sits, wrapped over `d`, right behind `d` after the head's arguments.
* Instances (`decide`/`rfl`): `ex4 = S S x0 x1 S` (`L = [S, x0]`, `M = [x1, S]`) runs in two steps to
  `x1 S (x0 x1 S)`; `ex5 = S S (S x0) x1 S S` runs to `x1 S (S x0 x1 S) S`.  In both the only item with `x0`
  also holds `x1`, as `glue` says (`ex4_glue`, `ex5_glue`).

Hypotheses needed, all stated explicitly: `S`-headed start with the items split as `L ++ M` as above (nothing
about the run's length, about atoms, or about unfolding).  Nothing is claimed about runs that end with a
head other than `x h`, nor about which item of `u` holds `x j`.
-/

namespace Gluing
open StallLaw (Tm cl trun tstep thdS ton thd targs)
open OrbitImage.VarLaw (occ)
open TwinLaw (ordOK ord_run ord_ton_left eq_ton ton_append)

local infixl:100 " ⋆ " => Tm.app

/-! ## The class of one variable -/

/-- The class `{i}` as a `TwinLaw` class of variables. -/
def isv (i : Nat) : Nat → Bool := fun k => decide (k = i)

theorem occ_isv (i : Nat) : ∀ t : Tm, TwinLaw.occ (isv i) t = occ i t
  | .S => rfl | .K => rfl | .I => rfl | .x _ => rfl
  | .app f a => by simp only [TwinLaw.occ, occ, occ_isv i f, occ_isv i a]

/-! ## The order law at the start -/

/-- A term without a `P`-variable satisfies `ordOK P Q`. -/
theorem ord_of_noP (P Q : Nat → Bool) : ∀ {t : Tm}, TwinLaw.occ P t = false → ordOK P Q t = true
  | .app f a, h => by
    have h' : (TwinLaw.occ P f || TwinLaw.occ P a) = false := h
    rcases Bool.or_eq_false_iff.1 h' with ⟨hf, ha⟩
    simp [ordOK, hf, ord_of_noP P Q hf, ord_of_noP P Q ha]
  | .S, _ => rfl | .K, _ => rfl | .I, _ => rfl | .x _, _ => rfl

/-- A term without a `Q`-variable satisfies `ordOK P Q`. -/
theorem ord_of_noQ (P Q : Nat → Bool) : ∀ {t : Tm}, TwinLaw.occ Q t = false → ordOK P Q t = true
  | .app f a, h => by
    have h' : (TwinLaw.occ Q f || TwinLaw.occ Q a) = false := h
    rcases Bool.or_eq_false_iff.1 h' with ⟨hf, ha⟩
    simp [ordOK, ha, ord_of_noQ P Q hf, ord_of_noQ P Q ha]
  | .S, _ => rfl | .K, _ => rfl | .I, _ => rfl | .x _, _ => rfl

/-- Items without a `Q`-variable may stand behind any `ordOK` head. -/
theorem ord_ton_noQ (P Q : Nat → Bool) : ∀ (M : List Tm) (hd : Tm), ordOK P Q hd = true →
    (∀ s ∈ M, TwinLaw.occ Q s = false) → ordOK P Q (ton hd M) = true
  | [], _, hh, _ => hh
  | a :: M, hd, hh, hM => by
    show ordOK P Q (ton (hd ⋆ a) M) = true
    apply ord_ton_noQ P Q M (hd ⋆ a) _ (fun s hs => hM s (List.mem_cons_of_mem a hs))
    have ha := hM a (by simp)
    simp [ordOK, ha, hh, ord_of_noQ P Q ha]

/-- **The start condition.**  `P`-free items `L` ahead of `Q`-free items `M`, under a `P`-free head, satisfy the
order law `ordOK P Q`. -/
theorem ord_ton_split (P Q : Nat → Bool) : ∀ (L M : List Tm) (hd : Tm), TwinLaw.occ P hd = false →
    (∀ s ∈ L, TwinLaw.occ P s = false) → (∀ s ∈ M, TwinLaw.occ Q s = false) →
    ordOK P Q (ton hd (L ++ M)) = true
  | [], M, hd, hh, _, hM => ord_ton_noQ P Q M hd (ord_of_noP P Q hh) hM
  | a :: L, M, hd, hh, hL, hM => by
    show ordOK P Q (ton (hd ⋆ a) (L ++ M)) = true
    apply ord_ton_split P Q L M (hd ⋆ a) _ (fun s hs => hL s (List.mem_cons_of_mem a hs)) hM
    simp [TwinLaw.occ, hh, hL a (by simp)]

/-! ## The order law at the end -/

/-- **Order law, head.**  In a term `ordOK P Q` whose head holds a `P`-variable, every item holding a
`Q`-variable holds a `P`-variable. -/
theorem ord_head (P Q : Nat → Bool) : ∀ (l : List Tm) (hd : Tm), ordOK P Q (ton hd l) = true →
    TwinLaw.occ P hd = true → ∀ s ∈ l, TwinLaw.occ Q s = true → TwinLaw.occ P s = true
  | [], _, _, _, _, hs, _ => by simp at hs
  | a :: l, hd, hI, hh, s, hs, hq => by
    have hI' : ordOK P Q (ton (hd ⋆ a) l) = true := hI
    have hha : TwinLaw.occ P (hd ⋆ a) = true := by simp [TwinLaw.occ, hh]
    rcases List.mem_cons.1 hs with rfl | hs
    · have h1 := ord_ton_left P Q l (hd ⋆ s) hI'
      simp only [ordOK, Bool.and_eq_true] at h1
      have hc := h1.1.1
      rw [hh, hq] at hc
      revert hc; cases TwinLaw.occ P s <;> simp
    · exact ord_head P Q l (hd ⋆ a) hI' hha s hs hq

/-! ## The jump glues -/

/-- **Gluing, general form.**  If `t` satisfies the order law for the classes `{h}` (`P`) and `{j}` (`Q`) and a
head run of `t` ends with `x h` at the head, every item of the end holding `x j` holds `x h`. -/
theorem glue_ord {h j : Nat} {t : Tm} (hI : ordOK (isv h) (isv j) t = true) {n : Nat} {u : Tm}
    (hr : trun n t = some u) (hu : thd u = .x h) : ∀ s ∈ targs u, occ j s = true → occ h s = true := by
  intro s hs hq
  have hu' := ord_run (isv h) (isv j) n hI hr
  rw [eq_ton u, hu] at hu'
  rw [← occ_isv] at hq ⊢
  exact ord_head _ _ _ _ hu' (by simp [TwinLaw.occ, isv]) s hs hq

/-- **THE JUMP GLUES.**  Start from `S` applied to the items `L ++ M`, no item of `L` holding `x h` and no item
of `M` holding `x j` (so no item holding `x h` stands ahead of an item holding `x j`).  If a head run
ends with `x h` at the head, then every item of the end that holds `x j` also holds `x h` — the pieces of the
last consumed item included (the order law `ordOK` is node-level, so it survives the unfolding). -/
theorem glue {h j : Nat} {L M : List Tm} (hL : ∀ s ∈ L, occ h s = false) (hM : ∀ s ∈ M, occ j s = false)
    {n : Nat} {u : Tm} (hr : trun n (ton .S (L ++ M)) = some u) (hu : thd u = .x h) :
    ∀ s ∈ targs u, occ j s = true → occ h s = true :=
  glue_ord (ord_ton_split (isv h) (isv j) L M .S rfl (fun s hs => by rw [occ_isv]; exact hL s hs)
    (fun s hs => by rw [occ_isv]; exact hM s hs)) hr hu

/-- The same with the start condition in index form: an `S`-headed `t` and a cut `q` such that `x h` occurs in
no item of index `< q` and `x j` in no item of index `≥ q`. -/
theorem glue_idx {h j : Nat} {t : Tm} (hs : thdS t = true) {q : Nat}
    (hq1 : ∀ i < q, ∀ s, (targs t)[i]? = some s → occ h s = false)
    (hq2 : ∀ i, q ≤ i → ∀ s, (targs t)[i]? = some s → occ j s = false)
    {n : Nat} {u : Tm} (hr : trun n t = some u) (hu : thd u = .x h) :
    ∀ s ∈ targs u, occ j s = true → occ h s = true := by
  have e0 : t = ton .S ((targs t).take q ++ (targs t).drop q) := by
    rw [List.take_append_drop, ← FirstArrival.thd_S hs]; exact eq_ton t
  rw [e0] at hr
  refine glue (fun s hs => ?_) (fun s hs => ?_) hr hu
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hs
    rw [List.getElem?_take] at hi
    split at hi
    · exact hq1 i (by assumption) s hi
    · cases hi
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hs
    rw [List.getElem?_drop] at hi
    exact hq2 (q + i) (Nat.le_add_right q i) s hi

/-! ## The atom step and the jump -/

/-- An atom (`targs a = []`) is its own head. -/
theorem thd_of_atom {a : Tm} (ha : targs a = []) : thd a = a := by
  rcases (Dilemma.targs_nil_iff a).1 ha with rfl | rfl | rfl | ⟨i, rfl⟩ <;> rfl

/-- **Atom step.**  A step whose first item `a` is an atom gives head `a` and items `c :: (b ⋆ c) :: R`: `b` and `c`
are glued into one item, right behind `c`. -/
theorem jump_glues {t t₁ a b c : Tm} {R : List Tm} (hs : thdS t = true) (ht : targs t = a :: b :: c :: R)
    (h : tstep t = some t₁) (ha : targs a = []) : thd t₁ = a ∧ targs t₁ = c :: (b ⋆ c) :: R :=
  ⟨(Dilemma.head_of_step hs ht h).trans (thd_of_atom ha), Dilemma.atom_step hs ht h ha⟩

/-- **The jump after an atom step.**  If after the atom step the run goes on (so `a = S`) and there is a fourth
item `d`, the next step consumes `c`: head `thd c`, items `targs c ++ d :: (b ⋆ c ⋆ d) :: R`.  When `thd c = x h`
this is the jump: the run ends with `x h` at the head and the glued `b ⋆ c`, wrapped over `d`, is the second item
after the head's arguments. -/
theorem jump_glues_next {t t₁ t₂ a b c d : Tm} {R : List Tm} (hs : thdS t = true)
    (ht : targs t = a :: b :: c :: d :: R) (h : tstep t = some t₁) (ha : targs a = []) (hs₁ : thdS t₁ = true)
    (h₁ : tstep t₁ = some t₂) : thd t₂ = thd c ∧ targs t₂ = targs c ++ d :: (b ⋆ c ⋆ d) :: R :=
  TwinLaw.step_items hs₁ (Dilemma.atom_step hs ht h ha) h₁

theorem jump_glues_idx {t t₁ t₂ a b c d : Tm} {R : List Tm} (hs : thdS t = true)
    (ht : targs t = a :: b :: c :: d :: R) (h : tstep t = some t₁) (ha : targs a = []) (hs₁ : thdS t₁ = true)
    (h₁ : tstep t₁ = some t₂) :
    (targs t₂)[(targs c).length]? = some d ∧ (targs t₂)[(targs c).length + 1]? = some (b ⋆ c ⋆ d) := by
  rw [(jump_glues_next hs ht h ha hs₁ h₁).2]
  constructor
  · rw [List.getElem?_append_right (Nat.le_refl _)]; simp
  · rw [List.getElem?_append_right (Nat.le_add_right _ _)]; simp

/-! ## Instances -/

/-- `S S x0 x1 S`: items `L = [S, x0]` (no `x1`), `M = [x1, S]` (no `x0`). -/
def ex4 : Tm := ton .S [.S, .x 0, .x 1, .S]
/-- `S S (S x0) x1 S S`: items `L = [S, S x0]`, `M = [x1, S, S]`. -/
def ex5 : Tm := ton .S [.S, .S ⋆ .x 0, .x 1, .S, .S]

theorem ex4_run : trun 2 ex4 = some (.x 1 ⋆ .S ⋆ (.x 0 ⋆ .x 1 ⋆ .S)) := rfl
theorem ex5_run : trun 2 ex5 = some (.x 1 ⋆ .S ⋆ (.S ⋆ .x 0 ⋆ .x 1 ⋆ .S) ⋆ .S) := rfl

/-- The hypotheses of `glue` hold for `ex4` and `ex5`. -/
theorem ex4_hyp : (∀ s ∈ [Tm.S, .x 0], occ 1 s = false) ∧ (∀ s ∈ [Tm.x 1, .S], occ 0 s = false) := by decide
theorem ex5_hyp : (∀ s ∈ [Tm.S, .S ⋆ .x 0], occ 1 s = false) ∧ (∀ s ∈ [Tm.x 1, .S, .S], occ 0 s = false) := by
  decide

/-- `glue` applied: at the end `x1 S (x0 x1 S)` the only item with `x0` holds `x1`. -/
theorem ex4_glue : ∀ s ∈ targs (Tm.x 1 ⋆ .S ⋆ (.x 0 ⋆ .x 1 ⋆ .S)), occ 0 s = true → occ 1 s = true :=
  glue (L := [.S, .x 0]) (M := [.x 1, .S]) ex4_hyp.1 ex4_hyp.2 ex4_run rfl

theorem ex5_glue : ∀ s ∈ targs (Tm.x 1 ⋆ .S ⋆ (.S ⋆ .x 0 ⋆ .x 1 ⋆ .S) ⋆ .S), occ 0 s = true → occ 1 s = true :=
  glue (L := [.S, .S ⋆ .x 0]) (M := [.x 1, .S, .S]) ex5_hyp.1 ex5_hyp.2 ex5_run rfl

/-- The same two facts checked directly. -/
theorem ex4_check : (targs (Tm.x 1 ⋆ .S ⋆ (.x 0 ⋆ .x 1 ⋆ .S))).map (fun s => (occ 0 s, occ 1 s)) =
    [(false, false), (true, true)] := by decide
theorem ex5_check : (targs (Tm.x 1 ⋆ .S ⋆ (.S ⋆ .x 0 ⋆ .x 1 ⋆ .S) ⋆ .S)).map (fun s => (occ 0 s, occ 1 s)) =
    [(false, false), (true, true), (false, false)] := by decide

end Gluing
