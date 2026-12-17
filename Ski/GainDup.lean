import Ski.FrontHeight
open Term

/-!
# JunkUnread: the reader consumes the template in order; what is buried is carried whole until exposed (Goal J, lemma 1 is NOT established in its run-level form)

Setting: the reader machine of `Ski/FrontHeight.lean` for the head run of `ton D items` (`St`, `rstep`, `rrun`,
`start`, `run_tm`).  A state `⟨hd, front, r⟩` denotes `ton hd (front ++ items.drop r)`; `L = |front|` is the
front height; a step on the first three items `a b c` (front items, then template items `items[r]`, `items[r+1]`,
… when the front is shorter) gives head `thd a` and front `targs a ++ c :: (b ⋆ c) :: F`.

PROVED (over an arbitrary start; nothing about certificates).

1. THE RUN.  `rrun_snoc` (the last step split off), `rrun_add` (runs compose), `rrun_prefix` (a run has every
   prefix).

2. THE READ COUNTER (`r`).  `r_step_eq`: at every step `r' = r + (3 - L)` (so `r' ≤ r + 3`, and `r' ≤ r + 1`
   when `L ≥ 2`: `r_step_le`, `r_step_le_one`; after the first step `L ≥ 2` always holds, `height_floor`, so from
   the second step on `r` grows by at most one: `r_second_step`).  `r_mono`: `r` never falls along a run;
   `r_mono_between`: between two times of one run.

3. READS IN ORDER.  `ReadAt items s₀ q m`: template item `q` is read at step `m` of the run from `s₀` (`r ≤ q`
   before the step, `q < r` after it).  `read_exists`: every `q` with `s₀.r ≤ q < s.r` at the end of a run of
   `n` steps is read at some `m < n`; `read_unique`: at exactly one `m`; `read_order`: a smaller index is read no
   later (`q₁ < q₂ → m₁ ≤ m₂`); `read_low`: a read happens at height `L ≤ 2`; `read_iff`: from `start D`, `q` is
   read within `n` steps iff `q < s.r` at the end.  `read_item`: the item read enters the step as `a`, `b` or `c`
   (the template item `items[q]` is a source of the step, `FrontHeight.Src`).

4. WHAT THE FRONT IS BUILT FROM (the structural form of `front_known`).  `Built D items r y`: `y` is `D`, a
   template item `items[k]` with `k < r`, an argument (`targs`) of a built term, or a wrap `b ⋆ c` of two built
   terms.  `front_built`: along the run from `start D`, every front item is `Built D items s.r`, and the head is
   `thd` of a built term.  `built_occ`, `known_of_built`: this implies `FrontHeight.Known` (so `front_known` is
   recovered).  The read index bound `k < s.r` is sufficient (tightness not proved): `unread_absent`: a variable that occurs in no template
   item of index `< s.r` and not in `D` occurs nowhere in the head or the front (the unread template items,
   `items.drop s.r`, stand behind the front untouched, `St.tm`).

5. BURIED ITEMS ARE CARRIED WHOLE UNTIL EXPOSED (the stack law; not "never read": `C6_exposed` shows a buried item exposed, then copied and wrapped).  A step inspects only the first item `a` (`head_source`: the new head is
   `thd a`, with `a` the first front item, or `items[r]` when `L = 0`); the items `b`, `c` are moved whole (wrapped,
   copied), and the items at positions `≥ 3` are untouched (`deep_untouched`).  `buried_step`: if the front is
   `G ++ F` with `|G| ≥ 3`, a step reads nothing, takes its head from `G[0]`, and leaves `F` as the suffix of the
   new front under some `G'` with `|G'| + 1 = |G| + |targs G[0]|`.  `buried_run`: along a run from such a state,
   either `F` is a suffix of the front at every time, under at least three items, and nothing is read; or at some
   time `m ≤ n` the front is `G_m ++ F` with `|G_m| ≤ 2` ("`F` is exposed") and nothing was read before `m`.
   So an item of the front at index `≥ 3` ("depth" below means the 0-based front index) is neither read, unfolded, wrapped nor copied before the FIRST time (take the least `m` in `buried_run`) the stack above it
   has been consumed down to two items.  `item_source`: every item of the new front is an old front item, a
   template item read at this step, an argument of the first item, or the wrap of the step.

6. THE WRAP'S POSITION.  `wrap_index`: the wrap `b ⋆ c` of every step is at index `|targs a| + 1 ≥ 1` of the new
   front.  `cross_birth_index`: the cross item of `FrontHeight.cross_birth` (a step at `L ≤ 1`) is the LAST item
   of the new front, at index `L' - 1 ≥ 1`: never at the first position.

7. INSTANCES (`decide`; template `ys = [y1, y2, y3]`, driver variable `x 0`, contexts of `FrontHeight`).
   `C5`: `y3` is unread (`r` ends at `2`) and no variable of `y3` occurs in the end state; `y1` is read at step 0,
   `y2` at step 2 (`ReadAt`), the two reads in order.  `C3`: the item `S y1` at depth 3 after step 1 stays the
   suffix of the front, untouched, through steps 2 and 3.  `C6 = S (S S S) S (S [·])`: the item `S (S x0)` is at
   depth 3 after step 1 (buried), at depth 2 after step 2 (exposed), and step 3 copies and wraps it; no template
   item is read (`r = 0` throughout) and no template variable occurs in the end state: the whole template is junk.

NOT PROVED.  Nothing about a later phase, certificates, slots or `Uncoupled`.  The informal statement "an argument
`u` of a buried front item never occurs in the head" is not stated: the head is always an atom, so for compound
`u` it is empty, and for atomic `u` false in general (the same atom can reach the head from another item); the
stack law `buried_run` is the sharp form (the buried item is moved whole, so its arguments enter the front only
when it, or a wrap holding it, is unfolded at the first position).  `buried_run`'s second branch says when `F`
is exposed, not what happens after.
-/

namespace JunkUnread
open StallLaw (Tm cl trun tstep thdS ton thd targs)
open OrbitImage.VarLaw (occ occ_app)
open FrontHeight

local infixl:100 " ⋆ " => Tm.app

/-! ## The run -/

theorem rrun_snoc (items : List Tm) : ∀ (m : Nat) (s : St),
    rrun items (m + 1) s = (rrun items m s).bind (rstep items)
  | 0, s => by
    show (rstep items s).bind (fun s => some s) = rstep items s
    cases rstep items s <;> rfl
  | m + 1, s => by
    show (rstep items s).bind (rrun items (m + 1)) = ((rstep items s).bind (rrun items m)).bind (rstep items)
    cases rstep items s with
    | none => rfl
    | some s₁ => exact rrun_snoc items m s₁

theorem rrun_add (items : List Tm) : ∀ (m n : Nat) (s : St),
    rrun items (m + n) s = (rrun items m s).bind (rrun items n)
  | 0, n, s => by rw [Nat.zero_add]; rfl
  | m + 1, n, s => by
    rw [show m + 1 + n = (m + n) + 1 by omega]
    show (rstep items s).bind (rrun items (m + n)) = ((rstep items s).bind (rrun items m)).bind (rrun items n)
    cases rstep items s with
    | none => rfl
    | some s₁ => exact rrun_add items m n s₁

theorem rrun_prefix {items : List Tm} {n : Nat} {s s' : St} (h : rrun items n s = some s') {m : Nat} (hm : m ≤ n) :
    ∃ v, rrun items m s = some v ∧ rrun items (n - m) v = some s' := by
  rw [show n = m + (n - m) by omega, rrun_add] at h
  cases e : rrun items m s with
  | none => rw [e] at h; exact nomatch h
  | some v => rw [e] at h; exact ⟨v, rfl, h⟩

/-! ## The read counter -/

/-- At every step `r' = r + (3 - L)`: three items are needed, the front supplies `L` of them. -/
theorem r_step_eq {items : List Tm} {s s' : St} (h : rstep items s = some s') : s'.r = s.r + (3 - s.L) := by
  rcases (show 3 ≤ s.L ∨ s.L ≤ 2 by omega) with h3 | h2
  · rw [(height_step h h3).1]; omega
  · exact (height_read h h2).1

theorem r_step_le {items : List Tm} {s s' : St} (h : rstep items s = some s') : s.r ≤ s'.r ∧ s'.r ≤ s.r + 3 := by
  rw [r_step_eq h]
  exact ⟨Nat.le_add_right _ _, Nat.add_le_add_left (Nat.sub_le 3 s.L) s.r⟩

theorem r_step_le_one {items : List Tm} {s s' : St} (h : rstep items s = some s') (h2 : 2 ≤ s.L) :
    s'.r ≤ s.r + 1 := by
  rw [r_step_eq h]; omega

/-- From the second step on, `r` grows by at most one per step. -/
theorem r_second_step {items : List Tm} {s₀ s s' : St} (h₀ : rstep items s₀ = some s) (h : rstep items s = some s') :
    s'.r ≤ s.r + 1 := r_step_le_one h (height_floor h₀)

theorem r_mono {items : List Tm} : ∀ (n : Nat) {s s' : St}, rrun items n s = some s' → s.r ≤ s'.r
  | 0, s, s', h => by simp only [rrun, Option.some.injEq] at h; subst h; exact Nat.le_refl _
  | n + 1, s, s', h => by
    simp only [rrun] at h
    cases e : rstep items s with
    | none => rw [e] at h; exact nomatch h
    | some s₁ => rw [e] at h; exact Nat.le_trans (r_step_le e).1 (r_mono n h)

theorem r_mono_between {items : List Tm} {s₀ u w : St} {i j : Nat} (hu : rrun items i s₀ = some u)
    (hw : rrun items j s₀ = some w) (hij : i ≤ j) : u.r ≤ w.r := by
  rw [show j = i + (j - i) by omega, rrun_add, hu] at hw
  exact r_mono (j - i) hw

/-! ## Reads in order -/

/-- Template item `q` is read at step `m` of the run from `s₀`: `r ≤ q` before the step, `q < r` after it. -/
def ReadAt (items : List Tm) (s₀ : St) (q m : Nat) : Prop :=
  ∃ v v', rrun items m s₀ = some v ∧ rstep items v = some v' ∧ v.r ≤ q ∧ q < v'.r

/-- Every template index between the read counts at the two ends of a run is read at some step of it. -/
theorem read_exists {items : List Tm} : ∀ (n : Nat) {s₀ s : St}, rrun items n s₀ = some s → ∀ q, s₀.r ≤ q → q < s.r →
    ∃ m, m < n ∧ ReadAt items s₀ q m
  | 0, s₀, s, h, q, h1, h2 => by
    simp only [rrun, Option.some.injEq] at h; subst h; exact absurd h2 (Nat.not_lt.2 h1)
  | n + 1, s₀, s, h, q, h1, h2 => by
    rw [rrun_snoc] at h
    cases e : rrun items n s₀ with
    | none => rw [e] at h; exact nomatch h
    | some v =>
      rw [e] at h
      rcases Nat.lt_or_ge q v.r with hq | hq
      · obtain ⟨m, hm, hr⟩ := read_exists n e q h1 hq
        exact ⟨m, by omega, hr⟩
      · exact ⟨n, Nat.lt_succ_self n, v, s, e, h, hq, h2⟩

/-- A template item is read at most once. -/
theorem read_unique {items : List Tm} {s₀ : St} {q m₁ m₂ : Nat} (h₁ : ReadAt items s₀ q m₁)
    (h₂ : ReadAt items s₀ q m₂) : m₁ = m₂ := by
  obtain ⟨v₁, v₁', hv₁, hs₁, hl₁, hu₁⟩ := h₁
  obtain ⟨v₂, v₂', hv₂, hs₂, hl₂, hu₂⟩ := h₂
  have step₁ : rrun items (m₁ + 1) s₀ = some v₁' := by rw [rrun_snoc, hv₁]; exact hs₁
  have step₂ : rrun items (m₂ + 1) s₀ = some v₂' := by rw [rrun_snoc, hv₂]; exact hs₂
  rcases Nat.lt_trichotomy m₁ m₂ with hlt | heq | hgt
  · have := r_mono_between step₁ hv₂ hlt; omega
  · exact heq
  · have := r_mono_between step₂ hv₁ hgt; omega

/-- Reads happen in index order: a smaller template index is read no later. -/
theorem read_order {items : List Tm} {s₀ : St} {q₁ q₂ m₁ m₂ : Nat} (h₁ : ReadAt items s₀ q₁ m₁)
    (h₂ : ReadAt items s₀ q₂ m₂) (hq : q₁ < q₂) : m₁ ≤ m₂ := by
  obtain ⟨v₁, v₁', hv₁, hs₁, hl₁, hu₁⟩ := h₁
  obtain ⟨v₂, v₂', hv₂, hs₂, hl₂, hu₂⟩ := h₂
  rcases Nat.lt_or_ge m₂ m₁ with hgt | hle
  · have step₂ : rrun items (m₂ + 1) s₀ = some v₂' := by rw [rrun_snoc, hv₂]; exact hs₂
    have := r_mono_between step₂ hv₁ hgt; omega
  · exact hle

/-- A read happens at height `L ≤ 2`. -/
theorem read_low {items : List Tm} {s₀ : St} {q m : Nat} (h : ReadAt items s₀ q m) :
    ∃ v, rrun items m s₀ = some v ∧ v.L ≤ 2 := by
  obtain ⟨v, v', hv, hs, hl, hu⟩ := h
  exact ⟨v, hv, (read_iff_low hs).1 (by omega)⟩

/-- From `start D`, the template item `q` is read within `n` steps iff `q < s.r` at the end. -/
theorem read_iff {D : Tm} {items : List Tm} {n : Nat} {s : St} (h : rrun items n (start D) = some s) (q : Nat) :
    (∃ m, m < n ∧ ReadAt items (start D) q m) ↔ q < s.r := by
  constructor
  · rintro ⟨m, hm, v, v', hv, hs, hl, hu⟩
    have step : rrun items (m + 1) (start D) = some v' := by rw [rrun_snoc, hv]; exact hs
    exact Nat.lt_of_lt_of_le hu (r_mono_between step h hm)
  · intro hq; exact read_exists n h q (Nat.zero_le _) hq

/-- The item read at a step is a source of the step (`FrontHeight.Src`): it enters as `a`, `b` or `c`. -/
theorem read_item {items : List Tm} {s₀ : St} {q m : Nat} (h : ReadAt items s₀ q m) :
    ∃ v v' y, rrun items m s₀ = some v ∧ rstep items v = some v' ∧ items[q]? = some y ∧ Src items v v' y := by
  obtain ⟨v, v', hv, hs, hl, hu⟩ := h
  have hr := r_step_eq hs
  have h2 : v.L ≤ 2 := (read_iff_low hs).1 (by omega)
  rcases (show v.L = 2 ∨ v.L = 1 ∨ v.L = 0 by omega) with e | e | e
  · obtain ⟨_, a, b, c, _, hc, rfl⟩ := step_two hs e
    have : q = v.r := by show q = v.r; have : v.r + 1 = _ := rfl; omega
    exact ⟨v, _, c, hv, hs, by rw [this]; exact hc, Or.inr ⟨v.r, Nat.le_refl _, Nat.lt_succ_self _, hc⟩⟩
  · obtain ⟨_, a, b, c, _, hb, hc, rfl⟩ := step_one hs e
    rcases (show q = v.r ∨ q = v.r + 1 by show _ ∨ _; have : (mk a b c [] (v.r + 2)).r = v.r + 2 := rfl; omega)
      with rfl | rfl
    · exact ⟨v, _, b, hv, hs, hb, Or.inr ⟨v.r, Nat.le_refl _, by show v.r < v.r + 2; omega, hb⟩⟩
    · exact ⟨v, _, c, hv, hs, hc, Or.inr ⟨v.r + 1, by omega, by show v.r + 1 < v.r + 2; omega, hc⟩⟩
  · obtain ⟨_, a, b, c, _, ha, hb, hc, rfl⟩ := step_zero hs e
    rcases (show q = v.r ∨ q = v.r + 1 ∨ q = v.r + 2 by
        have : (mk a b c [] (v.r + 3)).r = v.r + 3 := rfl; omega) with rfl | rfl | rfl
    · exact ⟨v, _, a, hv, hs, ha, Or.inr ⟨v.r, Nat.le_refl _, by show v.r < v.r + 3; omega, ha⟩⟩
    · exact ⟨v, _, b, hv, hs, hb, Or.inr ⟨v.r + 1, by omega, by show v.r + 1 < v.r + 3; omega, hb⟩⟩
    · exact ⟨v, _, c, hv, hs, hc, Or.inr ⟨v.r + 2, by omega, by show v.r + 2 < v.r + 3; omega, hc⟩⟩

/-! ## What the front is built from -/

/-- `y` is built from `D` and the template items of index `< r`: `D` itself, such an item, an argument of a built
term, or the wrap of two built terms. -/
inductive Built (D : Tm) (items : List Tm) (r : Nat) : Tm → Prop
  | drv : Built D items r D
  | tmpl {k : Nat} {y : Tm} : k < r → items[k]? = some y → Built D items r y
  | arg {y z : Tm} : Built D items r y → z ∈ targs y → Built D items r z
  | wrap {b c : Tm} : Built D items r b → Built D items r c → Built D items r (b ⋆ c)

/-- Every front item is built, and the head is the head of a built term. -/
def BuiltSt (D : Tm) (items : List Tm) (s : St) : Prop :=
  (∃ y, Built D items s.r y ∧ s.hd = thd y) ∧ ∀ y ∈ s.front, Built D items s.r y

theorem built_mono {D : Tm} {items : List Tm} {r r' : Nat} (hr : r ≤ r') {y : Tm} (h : Built D items r y) :
    Built D items r' y := by
  induction h with
  | drv => exact .drv
  | tmpl hk hy => exact .tmpl (Nat.lt_of_lt_of_le hk hr) hy
  | arg _ hz ih => exact .arg ih hz
  | wrap _ _ ihb ihc => exact .wrap ihb ihc

theorem built_start (D : Tm) (items : List Tm) : BuiltSt D items (start D) :=
  ⟨⟨D, .drv, rfl⟩, fun _ hy => .arg .drv hy⟩

theorem built_step {D : Tm} {items : List Tm} {s s' : St} (hb : BuiltSt D items s) (h : rstep items s = some s') :
    BuiltSt D items s' := by
  obtain ⟨hr, a, b, c, F, hs', ha, hb', hc, hF⟩ := rstep_sources h
  have src : ∀ y, Src items s s' y → Built D items s'.r y := by
    intro y hy
    rcases hy with hy | ⟨k, _, hk, hz⟩
    · exact built_mono hr (hb.2 y hy)
    · exact .tmpl hk hz
  rw [hs']
  refine ⟨⟨a, src a ha, rfl⟩, ?_⟩
  intro y hy
  simp only [mk, List.mem_append, List.mem_cons] at hy
  rcases hy with hy | hy | hy | hy
  · exact .arg (src a ha) hy
  · rw [hy]; exact src c hc
  · rw [hy]; exact .wrap (src b hb') (src c hc)
  · exact built_mono hr (hb.2 y (hF y hy))

theorem built_run {D : Tm} {items : List Tm} : ∀ (n : Nat) {s s' : St}, BuiltSt D items s →
    rrun items n s = some s' → BuiltSt D items s'
  | 0, s, s', hb, h => by simp only [rrun, Option.some.injEq] at h; subst h; exact hb
  | n + 1, s, s', hb, h => by
    simp only [rrun] at h
    cases e : rstep items s with
    | none => rw [e] at h; exact nomatch h
    | some s₁ => rw [e] at h; exact built_run n (built_step hb e) h

/-- **The front is built from the items read.**  Along the run of `ton D items`, every front item is built from `D`
and the template items `items[k]`, `k < r`, by taking arguments and wrapping; the head is the head of such a term. -/
theorem front_built {D : Tm} {items : List Tm} {n : Nat} {s : St} (h : rrun items n (start D) = some s) :
    BuiltSt D items s := built_run n (built_start D items) h

theorem built_occ {D : Tm} {items : List Tm} {r : Nat} {y : Tm} (h : Built D items r y) {i : Nat}
    (hi : occ i y = true) : occ i D = true ∨ ∃ k, k < r ∧ ∃ z, items[k]? = some z ∧ occ i z = true := by
  induction h with
  | drv => exact Or.inl hi
  | tmpl hk hy => exact Or.inr ⟨_, hk, _, hy, hi⟩
  | arg _ hz ih => exact ih (Dilemma.occ_of_mem_targs hz hi)
  | wrap _ _ ihb ihc =>
    rcases occ_app.1 hi with h1 | h1
    · exact ihb h1
    · exact ihc h1

/-- `BuiltSt` implies `FrontHeight.Known`: `front_known` is the variable shadow of `front_built`. -/
theorem known_of_built {D : Tm} {items : List Tm} {s : St} (hb : BuiltSt D items s) : Known D items s := by
  intro y hy i hi
  rcases hy with rfl | hy
  · obtain ⟨z, hz, e⟩ := hb.1
    rw [e] at hi
    exact built_occ hz (occ_thd z hi)
  · exact built_occ (hb.2 y hy) hi

/-- **An unread variable is absent.**  A variable not in `D` whose every template occurrence has index `≥ s.r`
occurs neither in the head nor in any front item of a reachable state. -/
theorem unread_absent {D : Tm} {items : List Tm} {n : Nat} {s : St} (h : rrun items n (start D) = some s) {i : Nat}
    (hD : occ i D = false) (hi : ∀ k z, items[k]? = some z → occ i z = true → s.r ≤ k) :
    occ i s.hd = false ∧ ∀ y ∈ s.front, occ i y = false := by
  have hk := front_known h
  have abs : ∀ y, (y = s.hd ∨ y ∈ s.front) → occ i y = false := by
    intro y hy
    cases e : occ i y
    · rfl
    · rcases hk y hy i e with h1 | ⟨k, hkr, z, hz, ho⟩
      · rw [hD] at h1; exact nomatch h1
      · exact absurd (hi k z hz ho) (Nat.not_le.2 hkr)
  exact ⟨abs _ (Or.inl rfl), fun y hy => abs y (Or.inr hy)⟩

/-! ## Junk is unread: the stack law -/

/-- **The head comes from the first item.**  The new head is `thd a` with `a` the first item of the term: a front
item if `L ≥ 1`, else the template item `items[r]`. -/
theorem head_source {items : List Tm} {s s' : St} (h : rstep items s = some s') :
    ∃ a, (s.front ++ items.drop s.r)[0]? = some a ∧ s'.hd = thd a ∧
      (s.front[0]? = some a ∨ (s.L = 0 ∧ items[s.r]? = some a)) := by
  rcases (show 3 ≤ s.L ∨ s.L = 2 ∨ s.L = 1 ∨ s.L = 0 by omega) with h3 | h2 | h1 | h0
  · obtain ⟨_, a, b, c, F, hf, rfl⟩ := step_high h h3
    exact ⟨a, by rw [hf]; rfl, rfl, Or.inl (by rw [hf]; rfl)⟩
  · obtain ⟨_, a, b, c, hf, _, rfl⟩ := step_two h h2
    exact ⟨a, by rw [hf]; rfl, rfl, Or.inl (by rw [hf]; rfl)⟩
  · obtain ⟨_, a, b, c, hf, _, _, rfl⟩ := step_one h h1
    exact ⟨a, by rw [hf]; rfl, rfl, Or.inl (by rw [hf]; rfl)⟩
  · obtain ⟨_, a, b, c, hf, ha, _, _, rfl⟩ := step_zero h h0
    refine ⟨a, ?_, rfl, Or.inr ⟨h0, ha⟩⟩
    rw [hf, List.nil_append, List.getElem?_drop, Nat.add_zero]; exact ha

theorem drop_length_add : ∀ (l m : List Tm) (k : Nat), (l ++ m).drop (l.length + k) = m.drop k
  | [], m, k => by rw [List.nil_append, List.length_nil, Nat.zero_add]
  | a :: l, m, k => by
    rw [List.cons_append, List.length_cons, show l.length + 1 + k = (l.length + k) + 1 by omega, List.drop_succ_cons]
    exact drop_length_add l m k

/-- **Deep items are untouched.**  The front items at positions `≥ 3` are, unchanged and in order, the suffix of the
new front beyond its first `L' + 3 - L` items. -/
theorem deep_untouched {items : List Tm} {s s' : St} (h : rstep items s = some s') :
    s'.front.drop (s'.L + 3 - s.L) = s.front.drop 3 := by
  rcases (show 3 ≤ s.L ∨ s.L ≤ 2 by omega) with h3 | h2
  · obtain ⟨_, a, b, c, F, hf, rfl⟩ := step_high h h3
    have hL : (mk a b c F s.r).L + 3 - s.L = (targs a).length + 2 := by
      rw [mk_L]; unfold St.L; rw [hf]; simp only [List.length_cons]; omega
    rw [hL, hf]
    show (targs a ++ c :: (b ⋆ c) :: F).drop ((targs a).length + 2) = F
    rw [drop_length_add]
    rfl
  · have hl : s.front.length ≤ 2 := h2
    have h1 : s.front.drop 3 = [] := List.drop_eq_nil_of_le (by omega)
    have h2' : s'.front.drop (s'.L + 3 - s.L) = [] := List.drop_eq_nil_of_le (by
      show s'.front.length ≤ s'.front.length + 3 - s.front.length; omega)
    rw [h1, h2']

/-- **A buried suffix is carried whole.**  If the front is `G ++ F` with `|G| ≥ 3`, a step reads nothing, takes its
head from `G[0]`, and leaves `F` as the suffix of the new front under `G'` with `|G'| + 1 = |G| + |targs G[0]|`. -/
theorem buried_step {items : List Tm} {s s' : St} {G F : List Tm} (hf : s.front = G ++ F) (h3 : 3 ≤ G.length)
    (h : rstep items s = some s') :
    s'.r = s.r ∧ ∃ a G', G[0]? = some a ∧ s'.hd = thd a ∧ s'.front = G' ++ F ∧
      G'.length + 1 = G.length + (targs a).length := by
  obtain ⟨a, b, c, G₃, rfl⟩ := list_three G h3
  have hL : 3 ≤ s.L := by unfold St.L; rw [hf]; simp only [List.cons_append, List.length_cons]; omega
  obtain ⟨_, a', b', c', F', hf', rfl⟩ := step_high h hL
  rw [hf] at hf'
  simp only [List.cons_append, List.cons.injEq] at hf'
  obtain ⟨rfl, rfl, rfl, hF⟩ := hf'
  refine ⟨rfl, a, targs a ++ c :: (b ⋆ c) :: G₃, rfl, rfl, ?_, ?_⟩
  · show targs a ++ c :: (b ⋆ c) :: F' = (targs a ++ c :: (b ⋆ c) :: G₃) ++ F
    rw [← hF]; simp
  · simp only [List.length_append, List.length_cons]; omega

/-- **The stack law.**  From a front `G ++ F` with `|G| ≥ 3`, along a run of `n` steps: either `F` is a suffix of the
front at every time `m ≤ n`, under at least three items, and nothing is read; or at some time `m ≤ n` the front is
`G_m ++ F` with `|G_m| ≤ 2` (`F` is exposed) and nothing was read before `m`. -/
theorem buried_run {items : List Tm} {F : List Tm} : ∀ (n : Nat) {s s' : St} {G : List Tm},
    rrun items n s = some s' → s.front = G ++ F → 3 ≤ G.length →
    (∀ m, m ≤ n → ∃ v G', rrun items m s = some v ∧ v.front = G' ++ F ∧ 3 ≤ G'.length ∧ v.r = s.r) ∨
    (∃ m, m ≤ n ∧ ∃ v G', rrun items m s = some v ∧ v.front = G' ++ F ∧ G'.length ≤ 2 ∧ v.r = s.r)
  | 0, s, s', G, h, hf, h3 => by
    left
    intro m hm
    have : m = 0 := Nat.le_zero.1 hm
    subst this
    exact ⟨s, G, rfl, hf, h3, rfl⟩
  | n + 1, s, s', G, h, hf, h3 => by
    simp only [rrun] at h
    cases e : rstep items s with
    | none => rw [e] at h; exact nomatch h
    | some s₁ =>
      rw [e] at h
      obtain ⟨hr, a, G₁, _, _, hf₁, _⟩ := buried_step hf h3 e
      rcases Nat.lt_or_ge G₁.length 3 with hlt | hge
      · right
        exact ⟨1, by omega, s₁, G₁, by simp only [rrun]; rw [e]; rfl, hf₁, by omega, hr⟩
      · rcases buried_run n h hf₁ hge with hl | ⟨m, hm, v, G', hv, hvf, hG', hvr⟩
        · left
          intro m hm
          cases m with
          | zero => exact ⟨s, G, rfl, hf, h3, rfl⟩
          | succ m =>
            obtain ⟨v, G', hv, hvf, hG', hvr⟩ := hl m (by omega)
            exact ⟨v, G', by simp only [rrun]; rw [e]; exact hv, hvf, hG', by rw [hvr, hr]⟩
        · right
          exact ⟨m + 1, by omega, v, G', by simp only [rrun]; rw [e]; exact hv, hvf, hG', by rw [hvr, hr]⟩

/-- **Where a new item comes from.**  Every item of the new front is an old front item, a template item read at
this step, an argument of the first item `a`, or the wrap `b ⋆ c` of the step. -/
theorem item_source {items : List Tm} {s s' : St} (h : rstep items s = some s') :
    ∃ a b c, Src items s s' a ∧ Src items s s' b ∧ Src items s s' c ∧ s'.hd = thd a ∧
      ∀ y ∈ s'.front, y ∈ s.front ∨ (∃ k, s.r ≤ k ∧ k < s'.r ∧ items[k]? = some y) ∨ y ∈ targs a ∨
        y = c ∨ y = b ⋆ c := by
  obtain ⟨_, a, b, c, F, hs', ha, hb, hc, hF⟩ := rstep_sources h
  refine ⟨a, b, c, ha, hb, hc, by rw [hs']; rfl, ?_⟩
  intro y hy
  rw [hs'] at hy
  simp only [mk, List.mem_append, List.mem_cons] at hy
  rcases hy with hy | hy | hy | hy
  · exact Or.inr (Or.inr (Or.inl hy))
  · exact Or.inr (Or.inr (Or.inr (Or.inl hy)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr hy)))
  · exact Or.inl (hF y hy)

/-! ## The wrap's position -/

theorem mk_front (a b c : Tm) (F : List Tm) (r' : Nat) : (mk a b c F r').front = targs a ++ c :: (b ⋆ c) :: F := rfl

/-- **The wrap is never first.**  The wrap `b ⋆ c` of a step is at index `|targs a| + 1 ≥ 1` of the new front. -/
theorem wrap_index {items : List Tm} {s s' : St} (h : rstep items s = some s') :
    ∃ a b c, Src items s s' a ∧ Src items s s' b ∧ Src items s s' c ∧
      s'.front[(targs a).length + 1]? = some (b ⋆ c) := by
  obtain ⟨_, a, b, c, F, hs', ha, hb, hc, _⟩ := rstep_sources h
  refine ⟨a, b, c, ha, hb, hc, ?_⟩
  rw [hs', mk_front, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
  rfl

/-- **The cross item is last.**  At a step with `L ≤ 1` the cross item `b ⋆ c` of `FrontHeight.cross_birth`
(`b = items[r' - 2]`, `c = items[r' - 1]`) is the last item of the new front, at index `L' - 1 ≥ 1`. -/
theorem cross_birth_index {items : List Tm} {s s' : St} (h : rstep items s = some s') (h1 : s.L ≤ 1) :
    ∃ b c, items[s'.r - 2]? = some b ∧ items[s'.r - 1]? = some c ∧ s'.front[s'.L - 1]? = some (b ⋆ c) ∧
      1 ≤ s'.L - 1 := by
  rcases (show s.L = 1 ∨ s.L = 0 by omega) with h1 | h0
  · obtain ⟨_, a, b, c, _, hb, hc, rfl⟩ := step_one h h1
    refine ⟨b, c, ?_, ?_, ?_, ?_⟩
    · show items[s.r + 2 - 2]? = some b
      rw [show s.r + 2 - 2 = s.r by omega]; exact hb
    · show items[s.r + 2 - 1]? = some c
      rw [show s.r + 2 - 1 = s.r + 1 by omega]; exact hc
    · rw [mk_L, mk_front, List.length_nil, show (targs a).length + 2 + 0 - 1 = (targs a).length + 1 by omega,
        List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
      rfl
    · rw [mk_L]; omega
  · obtain ⟨_, a, b, c, _, _, hb, hc, rfl⟩ := step_zero h h0
    refine ⟨b, c, ?_, ?_, ?_, ?_⟩
    · show items[s.r + 3 - 2]? = some b
      rw [show s.r + 3 - 2 = s.r + 1 by omega]; exact hb
    · show items[s.r + 3 - 1]? = some c
      rw [show s.r + 3 - 1 = s.r + 2 by omega]; exact hc
    · rw [mk_L, mk_front, List.length_nil, show (targs a).length + 2 + 0 - 1 = (targs a).length + 1 by omega,
        List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
      rfl
    · rw [mk_L]; omega

/-! ## Instances -/

/-- `C6 = S (S S S) S (S [·])`: `L₀ = 3`. -/
def C6 : Tm := .S ⋆ (.S ⋆ .S ⋆ .S) ⋆ .S ⋆ (.S ⋆ .x 0)

/-- `C5`: `y3` is unread: `r` ends at `2`, and `x 13` occurs nowhere in the end state. -/
theorem C5_y3_unread : (rrun ys 4 (start C5)).map (fun s => s.r) = some 2 ∧
    (rrun ys 4 (start C5)).map (fun s => !occ 13 s.hd && s.front.all (fun y => !occ 13 y)) = some true := by
  decide

/-- `C5`: `y1` (index 0) is read at step 0, `y2` (index 1) at step 2. -/
theorem C5_read0 : ReadAt ys (start C5) 0 0 :=
  ⟨start C5, ⟨.S, [.S, y1, (.S ⋆ .x 0) ⋆ y1], 1⟩, rfl, by decide, by decide, by decide⟩
theorem C5_read1 : ReadAt ys (start C5) 1 2 :=
  ⟨⟨.S, [.S ⋆ .x 0 ⋆ y1, y1 ⋆ (.S ⋆ .x 0 ⋆ y1)], 1⟩, ⟨.S, [.x 0, y1, y2, y1 ⋆ (.S ⋆ .x 0 ⋆ y1) ⋆ y2], 2⟩,
    by decide, by decide, by decide, by decide⟩
/-- The two reads of `C5` are in order (`read_order`), and `y3` is read at no step `< 4` (`read_iff`). -/
theorem C5_reads_ordered : (0 : Nat) ≤ 2 := read_order C5_read0 C5_read1 (by decide)
theorem C5_y3_never : ¬ ∃ m, m < 4 ∧ ReadAt ys (start C5) 2 m := by
  intro h
  have e : rrun ys 4 (start C5) = some ⟨.x 0, [y2, y1 ⋆ y2, y1 ⋆ (.S ⋆ .x 0 ⋆ y1) ⋆ y2], 2⟩ := by decide
  exact absurd ((read_iff e 2).1 h) (by decide)

/-- `C3`: after step 1 the item `S y1` sits at depth 3, the suffix of `[S x0, S, y1]`; it is carried whole through
steps 2 and 3 (depth 3, then 2), and `r` stays `1`. -/
theorem C3_buried :
    rrun ys 1 (start C3) = some ⟨.S, [.S ⋆ .x 0, .S, y1] ++ [.S ⋆ y1], 1⟩ ∧
    rrun ys 2 (start C3) = some ⟨.S, [.x 0, y1, .S ⋆ y1] ++ [.S ⋆ y1], 1⟩ ∧
    rrun ys 3 (start C3) = some ⟨.x 0, [.S ⋆ y1, y1 ⋆ (.S ⋆ y1)] ++ [.S ⋆ y1], 1⟩ := by decide

/-- `C6`: heights `[3, 4, 3, 3, 2]`, no read. -/
theorem C6_heights : heights ys 4 (start C6) = [3, 4, 3, 3, 2] ∧ reads ys 4 (start C6) = [0, 0, 0, 0, 0] := by
  decide

/-- `C6`: `S (S x0)` is buried at depth 3 after step 1, exposed at depth 2 after step 2, and copied and wrapped by
step 3 (it becomes the item `c` and enters the wrap `b ⋆ c`). -/
theorem C6_exposed :
    rrun ys 1 (start C6) = some ⟨.S, [.S, .S, .S ⋆ .x 0] ++ [.S ⋆ (.S ⋆ .x 0)], 0⟩ ∧
    rrun ys 2 (start C6) = some ⟨.S, [.S ⋆ .x 0, .S ⋆ (.S ⋆ .x 0)] ++ [.S ⋆ (.S ⋆ .x 0)], 0⟩ ∧
    rrun ys 3 (start C6) =
      some ⟨.S, [.x 0, .S ⋆ (.S ⋆ .x 0), (.S ⋆ (.S ⋆ .x 0)) ⋆ (.S ⋆ (.S ⋆ .x 0))], 0⟩ := by decide

/-- `C6`: the whole template is junk: `r = 0` at the end and no template variable occurs in the end state; the
reader stops after step 4 with `x 0` at the head. -/
theorem C6_junk : (rrun ys 4 (start C6)).map (fun s => s.r) = some 0 ∧
    (rrun ys 4 (start C6)).map (fun s => s.hd) = some (.x 0) ∧
    (rrun ys 4 (start C6)).map (fun s => s.front.all (fun y => !occ 11 y && !occ 12 y && !occ 13 y)) = some true ∧
    rrun ys 5 (start C6) = none := by decide

end JunkUnread

/-!
## GainDup: the S step duplicates only `c`; the occurrence count of a variable grows by exactly `cnt c`

Setting: the open head run `StallLaw.trun` on `Tm` (`tstep`, `targs`, `thd`).  A step fires only with `S` at the
head (`thdS`), so no variable is ever unfolded (made the head) during a run: `x j` can reach the head only at the
last term, where the run stops.  The step `S a b c R… → a c (b c) R…` uses `a` once (unfolded), `b` once (in the
wrap), `c` twice (the bare copy and the wrap), `R` once.

PROVED.  `cnt j t`: the number of occurrences of `x j` in `t`.  `cnt_step`: at a step with items `a b c R`,
`cnt j t' = cnt j t + cnt j c` (an identity, not a bound).  `gain j n t`: the sum of `cnt j c` over the `n` steps
of the run from `t`; `cnt_run`: `trun n t = some u → cnt j u = cnt j t + gain j n t`; `cnt_mono`: the count never
falls; `gain_zero`: the count is constant iff no step's `c` holds `x j`.  `dup_adjacent`: after the step the
bare copy `c` stands at index `|targs a|` of the argument list and the wrap `b ⋆ c` immediately after it, at
`|targs a| + 1`, with `R` behind; `dup_carries`: both carry every variable of `c`.  Instance `CBlock`
(`OrbitImage.CBlock`, `S (S g') S Y Z → S g' Y (S Y) Z → g' (S Y) (Y (S Y)) Z`, `g' = x 0`, `Y = x 1`, `Z = x 2`):
`cnt 1` goes `1 → 2 → 3`, `gain 1 2 = 2`, and the gained layer `S Y` (index 0) stands immediately before the junk
`Y (S Y)` (index 1).  `two_in_c`: a `c` with two occurrences gains two in one step (`S S S (x1 x1)`), so the
bound "count ≤ count + number of duplicating steps" is false; `cnt_run` is the exact form.

NOT PROVED.  No positional tracking across several steps (where the copies of `c` go later); the exact identity
`cnt_run` is the multi-step content.
-/

namespace GainDup
open StallLaw (Tm trun tstep thdS ton thd targs)
open OrbitImage.VarLaw (occ occ_app)
open TwinLaw (step_items eq_ton)

local infixl:100 " ⋆ " => Tm.app

/-- The number of occurrences of `x j` in `t`. -/
def cnt (j : Nat) : Tm → Nat
  | .x i => if i = j then 1 else 0
  | .app f a => cnt j f + cnt j a
  | _ => 0

/-- The sum of `cnt j` over a list. -/
def csum (j : Nat) : List Tm → Nat
  | [] => 0
  | a :: l => cnt j a + csum j l

theorem csum_append (j : Nat) : ∀ (l m : List Tm), csum j (l ++ m) = csum j l + csum j m
  | [], m => by show csum j m = 0 + csum j m; omega
  | a :: l, m => by show cnt j a + csum j (l ++ m) = cnt j a + csum j l + csum j m; rw [csum_append j l m]; omega

theorem cnt_ton (j : Nat) : ∀ (l : List Tm) (h : Tm), cnt j (ton h l) = cnt j h + csum j l
  | [], h => rfl
  | a :: l, h => by
    show cnt j (ton (h ⋆ a) l) = cnt j h + (cnt j a + csum j l)
    rw [cnt_ton j l (h ⋆ a)]; show cnt j h + cnt j a + csum j l = _; omega

/-- `cnt` of a term is `cnt` of its head plus the sum over its items. -/
theorem cnt_eq (j : Nat) (t : Tm) : cnt j t = cnt j (thd t) + csum j (targs t) := by
  have h := cnt_ton j (targs t) (thd t)
  rw [← eq_ton t] at h
  exact h

theorem thd_of_thdS : ∀ (t : Tm), thdS t = true → thd t = .S
  | .S, _ => rfl
  | .app f _, h => thd_of_thdS f h
  | .K, h | .I, h | .x _, h => nomatch h

/-- **One step gains exactly `cnt j c`.**  The step `S a b c R → a c (b c) R` uses `a`, `b`, `R` once and `c` twice. -/
theorem cnt_step {j : Nat} {t t₁ a b c : Tm} {R : List Tm} (hs : thdS t = true) (ht : targs t = a :: b :: c :: R)
    (h : tstep t = some t₁) : cnt j t₁ = cnt j t + cnt j c := by
  obtain ⟨h1, h2⟩ := step_items hs ht h
  rw [cnt_eq j t₁, cnt_eq j t, h1, h2, ht, thd_of_thdS t hs, csum_append]
  show cnt j (thd a) + (csum j (targs a) + (cnt j c + ((cnt j b + cnt j c) + csum j R))) =
    0 + (cnt j a + (cnt j b + (cnt j c + csum j R))) + cnt j c
  rw [cnt_eq j a]; omega

/-- The sum of `cnt j c` over the steps of the run of `n` steps from `t` (`c` the third item of each term stepped;
`0` once the run stops). -/
def gain (j : Nat) : Nat → Tm → Nat
  | 0, _ => 0
  | n + 1, t =>
    match trun 1 t with
    | some t₁ => (match (targs t)[2]? with | some c => cnt j c | none => 0) + gain j n t₁
    | none => 0

/-- **The count along a run.**  `cnt j u = cnt j t + gain j n t`: every occurrence of `x j` gained along the run is
a copy of an occurrence in the third item `c` of some step. -/
theorem cnt_run {j : Nat} : ∀ (n : Nat) {t u : Tm}, trun n t = some u → cnt j u = cnt j t + gain j n t
  | 0, t, u, h => by simp only [StallLaw.trun, Option.some.injEq] at h; subst h; rfl
  | n + 1, t, u, h => by
    rw [FrontHeight.trun_succ'] at h
    cases e : trun 1 t with
    | none => rw [e] at h; exact nomatch h
    | some t₁ =>
      rw [e] at h
      have e' := e
      rw [FrontHeight.trun_one] at e'
      have hs : thdS t = true := by
        cases hs : thdS t
        · rw [hs] at e'; exact nomatch e'
        · rfl
      rw [hs, if_pos rfl] at e'
      obtain ⟨a, b, c, R, ht⟩ := UnitLaw.three_items hs e'
      have hc : (targs t)[2]? = some c := by rw [ht]; rfl
      show cnt j u = cnt j t + (match trun 1 t with
        | some t₁ => (match (targs t)[2]? with | some c => cnt j c | none => 0) + gain j n t₁
        | none => 0)
      rw [e, hc]
      show cnt j u = cnt j t + (cnt j c + gain j n t₁)
      rw [cnt_run n h, cnt_step (j := j) hs ht e']; omega

/-- The count never falls along a run. -/
theorem cnt_mono {j : Nat} {n : Nat} {t u : Tm} (h : trun n t = some u) : cnt j t ≤ cnt j u := by
  rw [cnt_run n h]; exact Nat.le_add_right _ _

/-- `occ j c = true ↔ 1 ≤ cnt j c`. -/
theorem occ_iff_cnt (j : Nat) : ∀ (t : Tm), occ j t = true ↔ 1 ≤ cnt j t
  | .x i => by
    show decide (i = j) = true ↔ 1 ≤ (if i = j then 1 else 0)
    by_cases e : i = j
    · rw [if_pos e, decide_eq_true e]; exact ⟨fun _ => Nat.le_refl 1, fun _ => rfl⟩
    · rw [if_neg e, decide_eq_false e]; exact ⟨fun h => (nomatch h), fun h => absurd h (by decide)⟩
  | .app f a => by
    rw [occ_app, occ_iff_cnt j f, occ_iff_cnt j a]
    show _ ↔ 1 ≤ cnt j f + cnt j a
    constructor
    · rintro (h | h)
      · exact Nat.le_trans h (Nat.le_add_right _ _)
      · exact Nat.le_trans h (Nat.le_add_left _ _)
    · intro h
      rcases Nat.eq_zero_or_pos (cnt j f) with hf | hf
      · rw [hf, Nat.zero_add] at h; exact Or.inr h
      · exact Or.inl hf
  | .S => by show false = true ↔ 1 ≤ 0; exact ⟨fun h => (nomatch h), fun h => absurd h (by decide)⟩
  | .K => by show false = true ↔ 1 ≤ 0; exact ⟨fun h => (nomatch h), fun h => absurd h (by decide)⟩
  | .I => by show false = true ↔ 1 ≤ 0; exact ⟨fun h => (nomatch h), fun h => absurd h (by decide)⟩

/-- **No gain without a carrying `c`.**  The count is constant along a step iff the duplicated item `c` is free of
`x j`. -/
theorem gain_zero {j : Nat} {t t₁ a b c : Tm} {R : List Tm} (hs : thdS t = true) (ht : targs t = a :: b :: c :: R)
    (h : tstep t = some t₁) : cnt j t₁ = cnt j t ↔ occ j c = false := by
  rw [cnt_step hs ht h]
  constructor
  · intro e
    cases hc : occ j c
    · rfl
    · have := (occ_iff_cnt j c).1 hc; omega
  · intro hc
    have h1 : ¬ 1 ≤ cnt j c := fun h1 => by rw [(occ_iff_cnt j c).2 h1] at hc; exact nomatch hc
    omega

/-- **Adjacency.**  After the step `S a b c R → a c (b c) R`, the arguments are `targs a ++ c :: (b ⋆ c) :: R`: the
bare copy `c` is at index `|targs a|` and the wrap `b ⋆ c` immediately after it, at `|targs a| + 1`; `R` follows. -/
theorem dup_adjacent {t t₁ a b c : Tm} {R : List Tm} (hs : thdS t = true) (ht : targs t = a :: b :: c :: R)
    (h : tstep t = some t₁) :
    thd t₁ = thd a ∧ (targs t₁)[(targs a).length]? = some c ∧ (targs t₁)[(targs a).length + 1]? = some (b ⋆ c) ∧
      (targs t₁).drop ((targs a).length + 2) = R := by
  obtain ⟨h1, h2⟩ := step_items hs ht h
  refine ⟨h1, ?_, ?_, ?_⟩
  · rw [h2, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  · rw [h2, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; rfl
  · rw [h2, JunkUnread.drop_length_add]; rfl

/-- Both copies carry every variable of `c`. -/
theorem dup_carries {j : Nat} {b c : Tm} (hc : occ j c = true) : occ j c = true ∧ occ j (b ⋆ c) = true :=
  ⟨hc, occ_app.2 (Or.inr hc)⟩

/-! ### Instances -/

/-- The `CBlock` block start `S (S g') S Y Z` with `g' = x 0`, `Y = x 1`, `Z = x 2`. -/
def cbT : Tm := .S ⋆ (.S ⋆ .x 0) ⋆ .S ⋆ .x 1 ⋆ .x 2
/-- After one step: `S g' Y (S Y) Z`. -/
def cbM : Tm := .S ⋆ .x 0 ⋆ .x 1 ⋆ (.S ⋆ .x 1) ⋆ .x 2
/-- After two steps: `g' (S Y) (Y (S Y)) Z`. -/
def cbU : Tm := .x 0 ⋆ (.S ⋆ .x 1) ⋆ (.x 1 ⋆ (.S ⋆ .x 1)) ⋆ .x 2

theorem cb_run : trun 1 cbT = some cbM ∧ trun 2 cbT = some cbU := by decide
/-- `Y` is counted `1, 2, 3` along the block; the gain is `2`, one per step (each step's `c` holds `Y` once). -/
theorem cb_cnt : cnt 1 cbT = 1 ∧ cnt 1 cbM = 2 ∧ cnt 1 cbU = 3 ∧ gain 1 2 cbT = 2 ∧ gain 1 1 cbT = 1 := by decide
/-- Step 1 (`a = S g'`, `c = Y`): the copy `Y` at index 1, the wrap `S Y` at index 2.  Step 2 (`a = g'`, `c = S Y`):
the gained layer `S Y` at index 0, the adjacent junk `Y (S Y)` at index 1; both carry `Y`. -/
theorem cb_adjacent : targs cbM = [.x 0, .x 1, .S ⋆ .x 1, .x 2] ∧
    targs cbU = [.S ⋆ .x 1, .x 1 ⋆ (.S ⋆ .x 1), .x 2] ∧
    occ 1 (.S ⋆ .x 1) = true ∧ occ 1 (.x 1 ⋆ (.S ⋆ .x 1)) = true := by decide

/-- A `c` with two occurrences gains two in one step: `S S S (x1 x1) → S (x1 x1) (S (x1 x1))`, count `2 → 4`. -/
theorem two_in_c : tstep (.S ⋆ .S ⋆ .S ⋆ (.x 1 ⋆ .x 1)) = some (.S ⋆ (.x 1 ⋆ .x 1) ⋆ (.S ⋆ (.x 1 ⋆ .x 1))) ∧
    cnt 1 (.S ⋆ .S ⋆ .S ⋆ (.x 1 ⋆ .x 1)) = 2 ∧ cnt 1 (.S ⋆ (.x 1 ⋆ .x 1) ⋆ (.S ⋆ (.x 1 ⋆ .x 1))) = 4 := by decide

end GainDup
