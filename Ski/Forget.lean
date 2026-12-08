import Ski.SlotToll
import Ski.HeadTypes
open Term HnfS

/-!
# What a race forgets (UNIV-P4-FEEDBACK §107)

Notes: `notes/UNIV-P4-FEEDBACK.md` §106 and §107 (2026-12-08); `notes/checks/univ/fb129_closed.py`.

**Setting.**  Head runs on a stack, for terms with unknowns, as in `SlotToll`; only `S` is contracted, `K` and `I` are inert.  A tower
is one of `S`, `S S`, `S (S S)`, … (`Sig`).  `Hits t` (`HeadTypes`): `K` comes to the head of `t` in a run through heads `S`.

**The rule.**  `three_bury`: three consecutive entries that are not towers keep everything below them for ever, whatever the head is
and however long the run.  It is a case of `SlotToll.never_run`.

**One round of a race.**  `round_hits`: whether `K` comes to the head of `L c N B (L d M X) ⋯` depends on the rests `N`, `M` and the code `d` only.
The slots `B` and `X`, the code `c` and the further arguments are forgotten, for all terms.

**Only the difference counts.**  `nn c P a` is the number `a`: `a` letters `L c` on any base `P`.
* `race_diff`: for two numbers with equal codes that race, at least one letter each, `k` more letters on both sides change nothing.
* `diff_any`: the same for the term `Tl c P Q a l r = S τ Q_l P_a r`, `τ = S S (S S)`, in which each number is written once, if `a ≥ 2` and
  `l ≥ 1`.  The codes and bases may be tapes, numbers or markers, but must not depend on `a` and `l`.
* `not_dvd`, `not_ndvd`: so for no `c`, `P`, `Q` and further arguments is it true that `K` comes to the head exactly when `a` divides `l`, nor
  exactly when it does not.
Not covered: `a ≤ 1` and `l = 0`.  For `l = 0` the law is false (`zero_fails`).

**The exit of a race**, if the number that is used up has a base `S u`.  The run enters `u` in the form
`Exit u c N X β = u H (Y H) (c (S u Y) H) β`, with `Y = L c N X` and `H = N (S u Y)`; `N` is what is left of the other number
(`to_exit_le`, `to_exit_lt`, with exact steps; any codes, slots and further arguments, and at least one letter on each side; `exit_le`,
`exit_gt` for `Tl`).  All that is older than the last round is in the slot `X` or in `β`.
* `after_race`: with an unknown for `X`, it never comes to the head, and nothing in `β` is ever touched.
* `never_tower`: no term that holds the unknown, `H` among them, is ever applied to a tower.
* `forget`, `exit_heads`: so the run from the exit has the same length and the same head atoms for all `X` and `β`.

**What this is not.**  It is about letters `L c`.  `round_hits`, `race_diff` and the exit lemmas hold whenever a run is in such a state,
however it got there, and slots and further arguments may depend on anything; `diff_any` and `not_dvd` are about the one term `Tl`.
Nothing is said about a race that is never reached in this form, about codes or bases that vary with the numbers (data in the bases
and in the codes of the letters that are left is kept; `Divide` uses codes in this way), about other letters, or about one number
in a fixed context: what `K` does as a function of the difference is open.  No machine is excluded, and nothing here says anything about
universality.
-/

namespace Forget
open ParityStack SlotToll
open ParityReader (hdK hdK_of_hdS hdS)
open SteeredLoop (on)
open Race (num)
open HeadTypes (Hits)

local infixl:70 " ∙ " => LT.app

/-! ## An unknown in the slots of letters -/

/-- The mark of the unknown `m`. -/
def mk (m : Nat) : Lf → Bool := fun q => decide (q.1 = some m)

theorem sig_un {m : Nat} {t : LT} (h : Sig t) : has (mk m) t = false := by
  induction h with
  | S l => simp [has, mk]
  | app l _ ih => rw [has, ih]; simp [has, mk]

/-- **The invariant.**  The unknown `m` stands only in the slots of letters `L c N` without `m` in `c` and `N`, and nothing that holds
it is applied to a tower. -/
inductive Good (m : Nat) : LT → Prop
  | free {t : LT} : has (mk m) t = false → Good m t
  | slot (l₁ l₂ l₃ l₄ l : Nat) {c N : LT} : has (mk m) c = false → has (mk m) N = false → Good m (Lt l₁ l₂ l₃ l₄ c N ∙ .leaf (some m, l))
  | app {f a : LT} : Good m f → Good m a → (¬ Sig a ∨ has (mk m) f = false) → Good m (f ∙ a)

theorem Good.hd {m : Nat} {t : LT} (h : Good m t) : mk m (SlotToll.hd t) = false := by
  induction h with
  | @free t h =>
    induction t with
    | leaf q => exact h
    | app f a ih _ => rw [has, Bool.or_eq_false_iff] at h; exact ih h.1
  | slot => simp [Lt, SlotToll.hd, mk]
  | app _ _ _ ih _ => exact ih

theorem has_app {p : Lf → Bool} {f a : LT} : has p (f ∙ a) = false ↔ has p f = false ∧ has p a = false := by rw [has, Bool.or_eq_false_iff]

/-- The part at the head may be replaced, if no occurrence of `m` is new. -/
theorem repl {m : Nat} : ∀ (E : List LT) (r : LT), 2 ≤ (args r).length → Good m (ons r E) →
    Good m r ∧ ∀ r', Good m r' → (has (mk m) r = false → has (mk m) r' = false) → Good m (ons r' E)
  | [], r, _, h => ⟨h, fun _ h' _ => h'⟩
  | e :: E, r, hr, h => by
    obtain ⟨h1, h2⟩ := repl E (r ∙ e) (by simp [args]; omega) h
    have key : Good m r ∧ Good m e ∧ (¬ Sig e ∨ has (mk m) r = false) := by
      cases h1 with
      | free h => exact ⟨.free (has_app.mp h).1, .free (has_app.mp h).2, .inr (has_app.mp h).1⟩
      | slot => simp [Lt, args] at hr
      | app a b c => exact ⟨a, b, c⟩
    refine ⟨key.1, fun r' hg hm => h2 (r' ∙ e) (.app hg key.2.1 (key.2.2.imp id hm)) fun h => ?_⟩
    exact has_app.mpr ⟨hm (has_app.mp h).1, (has_app.mp h).2⟩

theorem not_sig_app {y z : LT} (h : ¬ Sig z) : ¬ Sig (y ∙ z) := fun h' => h h'.arg

/-- The redex: its contractum keeps the invariant, or the redex is a letter with the unknown in its slot, on a visitor that is no tower. -/
theorem redex {m l : Nat} {x y z : LT} (h : Good m (.leaf (none, l) ∙ x ∙ y ∙ z)) : Good m (x ∙ z ∙ (y ∙ z)) ∨
    ∃ l₁ l₂ l₃ l₄ l' c N, .leaf (none, l) ∙ x = Lt l₁ l₂ l₃ l₄ c N ∧ y = .leaf (some m, l') ∧ has (mk m) c = false ∧
      has (mk m) N = false ∧ Good m z ∧ ¬ Sig z := by
  have fin : Good m x → Good m y → Good m z → (¬ Sig z ∨ (has (mk m) x = false ∧ has (mk m) y = false)) → Good m (x ∙ z ∙ (y ∙ z)) := by
    intro hx hy hz hc
    refine .app (.app hx hz (hc.imp id And.left)) (.app hy hz (hc.imp id And.right)) ?_
    rcases hc with hc | hc
    · exact .inl (not_sig_app hc)
    · cases hh : has (mk m) z with
      | false => exact .inr (has_app.mpr ⟨hc.1, hh⟩)
      | true => exact .inl (not_sig_app fun hs => by rw [sig_un hs] at hh; cases hh)
  generalize e : LT.leaf (none, l) ∙ x ∙ y ∙ z = t at h
  cases h with
  | free h => subst e; simp only [has_app] at h; exact .inl (.free (by simp only [has_app]; exact ⟨⟨h.1.1.2, h.2⟩, h.1.2, h.2⟩))
  | slot => simp [Lt] at e
  | @app f a h1 hz hc =>
    injection e with e1 e2; subst e2
    generalize ef : f = f' at h1
    cases h1 with
    | free h => subst ef; subst e1; simp only [has_app] at h; exact .inl (fin (.free h.1.2) (.free h.2) hz (.inr ⟨h.1.2, h.2⟩))
    | slot l₁ l₂ l₃ l₄ l' h3 h4 =>
      rw [ef] at e1; injection e1 with e3 e4
      refine .inr ⟨l₁, l₂, l₃, l₄, l', _, _, e3, e4, h3, h4, hz, ?_⟩
      rcases hc with hc | hc
      · exact hc
      · rw [ef] at hc; simp [has, mk] at hc
    | @app f1 a1 h3 hy hd =>
      rw [ef] at e1; injection e1 with e3 e4; subst e4
      have hx : Good m x := by
        generalize eg : f1 = g at h3
        cases h3 with
        | free h => subst eg; subst e3; exact .free (has_app.mp h).2
        | slot => rw [eg] at e3; simp [Lt] at e3
        | app _ h _ => rw [eg] at e3; injection e3 with _ e5; subst e5; exact h
      refine .inl (fin hx hy hz (hc.imp id fun hc => ?_))
      rw [ef, ← e3] at hc; simp only [has_app] at hc; exact ⟨hc.1.2, hc.2⟩

/-! ## The run never uses the unknown -/

/-- From the state `s` on, the part `β` at the bottom of the stack is never touched. -/
def Dead (β : List LT) (s : St) : Prop := ∀ hs s', Run hs s s' → ∃ W, s'.2 = W ++ β

/-- Two runs from one state: the second goes at least as far as the first, or ends inside it. -/
theorem split {hs gs : List Lf} {a b c : St} (h : Run hs a b) (h' : Run gs a c) :
    (∃ ks, gs = hs ++ ks ∧ Run ks b c) ∨ c.1 ∈ hs := by
  induction h generalizing gs with
  | nil _ => exact .inl ⟨gs, rfl, h'⟩
  | cons h1 _ ih =>
    cases h' with
    | nil _ => exact .inr (List.mem_cons_self ..)
    | cons h2 h3 =>
      rw [h1] at h2; cases h2
      rcases ih h3 with ⟨ks, e, h⟩ | h
      · exact .inl ⟨ks, by rw [e]; rfl, h⟩
      · exact .inr (List.mem_cons_of_mem _ h)

/-- If `β` is dead, a step uses three entries above it. -/
theorem three_above {W β r : List LT} {l : Nat} {x y z : LT} (e2 : x :: y :: z :: r = W ++ β)
    (hd : Dead β ((none, l), x :: y :: z :: r)) : ∃ E, W = x :: y :: z :: E ∧ r = E ++ β := by
  obtain ⟨V, hV⟩ := hd _ _ (one l x y z r)
  have hV : args x ++ z :: (y ∙ z) :: r = V ++ β := hV
  have key : ∀ B, β = B ++ z :: r → False := by
    rintro B rfl
    have h3 : (args x ++ [z]) ++ (y ∙ z) :: r = (V ++ B) ++ z :: r := by simpa using hV
    have h4 := List.append_inj_right' h3 rfl
    injection h4 with h5 _; exact app_ne y z h5
  match W, e2 with
  | [], e2 => exact (key [x, y] e2.symm).elim
  | [_], e2 => injection e2 with _ e3; exact (key [y] e3.symm).elim
  | [_, _], e2 => injection e2 with _ e3; injection e3 with _ e4; exact (key [] e4.symm).elim
  | _ :: _ :: _ :: E, e2 =>
    simp only [List.cons_append, List.cons.injEq] at e2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := e2; exact ⟨E, rfl, rfl⟩

theorem args_of_dead {t : LT} {β r : List LT} {l : Nat} {x y z : LT} (e : st t β = ((none, l), x :: y :: z :: r))
    (hd : Dead β (st t β)) : ∃ E, args t = x :: y :: z :: E ∧ r = E ++ β :=
  three_above (l := l) (congrArg Prod.snd e).symm (e ▸ hd)

/-- **The unknown never comes to the head**, whatever the length of the run. -/
theorem never {m : Nat} : ∀ (n : Nat) (t : LT) (β : List LT), Good m t → Dead β (st t β) → ∀ hs s, hs.length ≤ n →
    Run hs (st t β) s → mk m s.1 = false := by
  intro n
  induction n with
  | zero =>
    intro t β hg _ hs s hl h
    cases h with
    | nil _ => exact hg.hd
    | cons _ _ => simp at hl
  | succ n ih =>
    intro t β hg hdead hs s hl h
    generalize ea : st t β = a at h
    cases h with
    | nil _ => subst ea; exact hg.hd
    | @cons _ s₁ _ hs' h1 h2 =>
      have h2' := h2
      obtain ⟨l, x, y, z, r, e, rfl⟩ := stp_S h1
      have e0 := ea.trans e
      obtain ⟨E, hE, rfl⟩ := args_of_dead e0 hdead
      have hh : hd t = (none, l) := congrArg Prod.fst e0
      have et : t = ons (.leaf (none, l) ∙ x ∙ y ∙ z) E := by
        have := ons_args t []; rw [List.append_nil, hh, hE] at this; exact this.symm
      obtain ⟨g1, g2⟩ := repl E _ (by simp [args]) (et ▸ hg)
      have step1 : Run [(none, l)] (st t β) (st x (z :: (y ∙ z) :: (E ++ β))) := by rw [e0]; exact one l x y z _
      rcases redex g1 with g | ⟨l₁, l₂, l₃, l₄, l', c, N, ex, rfl, hc, hN, hz, hs0⟩
      · have st_ons : ∀ (E : List LT) (r : LT), st (ons r E) β = st r (E ++ β) := by
          intro E; induction E with
          | nil => intro r; rfl
          | cons a E ih => intro r; show st (ons (r ∙ a) E) β = _; rw [ih, st_app]; rfl
        have e3 : st (ons (x ∙ z ∙ (y ∙ z)) E) β = st x (z :: (y ∙ z) :: (E ++ β)) := by rw [st_ons, st_app, st_app]
        refine ih _ β (g2 _ g ?_) ?_ hs' s (by simp at hl; omega) (by rw [e3]; exact h2)
        · intro h; simp only [has_app] at h ⊢; exact ⟨⟨h.1.1.2, h.2⟩, h.1.2, h.2⟩
        · intro gs s' h; rw [e3] at h; exact hdead _ _ (step1.trans h)
      · have L := letter l₁ l₂ l₃ l₄ c N (.leaf (some m, l')) z (E ++ β)
        have e4 : st (Lt l₁ l₂ l₃ l₄ c N) (.leaf (some m, l') :: z :: (E ++ β)) = st t β := by
          rw [← ex, e0, st_app]; rfl
        have whole : Run ((none, l) :: hs') (st t β) s := step1.trans h2
        rw [e4] at L
        rcases split L whole with ⟨ks, ek, hk⟩ | hin
        · have e5 : after c N (.leaf (some m, l')) z (E ++ β) =
              st (z ∙ (N ∙ z) ∙ (c ∙ z ∙ (N ∙ z))) ((.leaf (some m, l') ∙ z) :: (E ++ β)) := by rw [st_app, st_app]; rfl
          have hlen := congrArg List.length ek
          simp at hlen hl
          have nN : ¬ Sig (N ∙ z) := not_sig_app hs0
          refine ih _ _ ?_ ?_ ks s (by omega) (e5 ▸ hk)
          · exact .app (.app hz (.app (.free hN) hz (.inl hs0)) (.inl nN))
              (.app (.app (.free hc) hz (.inl hs0)) (.app (.free hN) hz (.inl hs0)) (.inl nN)) (.inl (not_sig_app nN))
          · intro gs s' h; rw [← e5] at h; exact slot_never c N _ z _ hs0 h
        · have := L.heads _ hin
          simp [mk, this]

/-- **Three entries that are not towers** keep everything below them for ever, whatever the head is (a case of `never_run`). -/
theorem three_bury {a b c : LT} (ha : ¬ Sig a) (hb : ¬ Sig b) (hc : ¬ Sig c) (u : LT) (E β : List LT) :
    Dead β (st u (E ++ a :: b :: c :: β)) := by
  intro hs s h
  refine never_run h (args u ++ E) [a, b, c] (by simp [st]) ?_ (.inl (by simp))
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl <;> assumption

/-- The half number `Y = L c N X`, the entry `H = Q (C₀ Y)`, and the state after a race: `u H (Y H) (c' (C₀ Y) H) β`. -/
def Yy (c N X : LT) : LT := Lt 0 0 0 0 c N ∙ X
def Hh (c N Q C₀ X : LT) : LT := Q ∙ (C₀ ∙ Yy c N X)
def top3 (c N Q c' C₀ u X : LT) : LT :=
  u ∙ Hh c N Q C₀ X ∙ (Yy c N X ∙ Hh c N Q C₀ X) ∙ (c' ∙ (C₀ ∙ Yy c N X) ∙ Hh c N Q C₀ X)

theorem Hh_not_sig (c N Q C₀ X : LT) : ¬ Sig (Hh c N Q C₀ X) := not_sig_app (not_sig_app (half_not_sig _ _ _ _ _ _ _))

/-- Nothing below the third entry is ever touched; this needs no condition on the parts. -/
theorem exit_dead (c N Q c' C₀ u X : LT) (β : List LT) : Dead β (st (top3 c N Q c' C₀ u X) β) := by
  have nH := Hh_not_sig c N Q C₀ X
  have h := three_bury nH (not_sig_app (y := Yy c N X) nH) (not_sig_app (y := c' ∙ (C₀ ∙ Yy c N X)) nH) u [] β
  rw [top3, st_app, st_app, st_app]; exact h

/-- The parts of the state, all without the unknown `m`. -/
structure Parts (m : Nat) (c N Q c' C₀ u : LT) : Prop where
  c : has (mk m) c = false
  N : has (mk m) N = false
  Q : has (mk m) Q = false
  c' : has (mk m) c' = false
  C₀ : has (mk m) C₀ = false
  u : has (mk m) u = false

theorem exit_good {m : Nat} {c N Q c' C₀ u : LT} (p : Parts m c N Q c' C₀ u) (l : Nat) : Good m (top3 c N Q c' C₀ u (.leaf (some m, l))) := by
  have nY : ¬ Sig (Yy c N (.leaf (some m, l))) := half_not_sig _ _ _ _ _ _ _
  have nH := Hh_not_sig c N Q C₀ (.leaf (some m, l))
  have gY : Good m (Yy c N (.leaf (some m, l))) := .slot _ _ _ _ _ p.c p.N
  have gC : Good m (C₀ ∙ Yy c N (.leaf (some m, l))) := .app (.free p.C₀) gY (.inl nY)
  have gH : Good m (Hh c N Q C₀ (.leaf (some m, l))) := .app (.free p.Q) gC (.inl (not_sig_app nY))
  exact .app (.app (.app (.free p.u) gH (.inl nH)) (.app gY gH (.inl nH)) (.inl (not_sig_app nH)))
    (.app (.app (.free p.c') gC (.inl (not_sig_app nY))) gH (.inl nH)) (.inl (not_sig_app nH))

/-- **After a race.**  Let the slot of `Y` be the unknown `m`, and let no other part hold it.  In every run from this state, of any
length, `m` is not at the head, and nothing below the third entry is touched. -/
theorem after_race {m : Nat} {c N Q c' C₀ u : LT} (p : Parts m c N Q c' C₀ u) (l : Nat) (β : List LT) {hs : List Lf} {s : St}
    (h : Run hs (st (top3 c N Q c' C₀ u (.leaf (some m, l))) β) s) : mk m s.1 = false ∧ ∃ W, s.2 = W ++ β :=
  ⟨never hs.length _ β (exit_good p l) (exit_dead _ _ _ _ _ _ _ _) hs s (Nat.le_refl _) h, exit_dead _ _ _ _ _ _ _ _ _ _ h⟩

/-! ## Nothing that holds the unknown gets a tower -/

/-- In no application `f a` inside the term with `m` in `f` is `a` a tower. -/
def NT (m : Nat) : LT → Prop
  | .leaf _ => True
  | .app f a => NT m f ∧ NT m a ∧ (has (mk m) f = true → ¬ Sig a)

theorem NT_good {m : Nat} {t : LT} (h : Good m t) : NT m t := by
  have fr : ∀ {t : LT}, has (mk m) t = false → NT m t := by
    intro t
    induction t with
    | leaf _ => exact fun _ => trivial
    | app f a ihf iha => exact fun h => ⟨ihf (has_app.mp h).1, iha (has_app.mp h).2, fun h' => by rw [(has_app.mp h).1] at h'; cases h'⟩
  induction h with
  | free h => exact fr h
  | slot l₁ l₂ l₃ l₄ l hc hN => exact ⟨fr (by simp [Lt, has, mk, hc, hN]), trivial, fun _ h => nomatch h⟩
  | app _ _ hc ihf iha => exact ⟨ihf, iha, fun h => hc.elim id fun h' => by rw [h'] at h; cases h⟩

/-- The step `S x y z → x z (y z)` keeps `NT` (and this holds at any position). -/
theorem NT_redex {m l : Nat} {x y z : LT} (h : NT m (.leaf (none, l) ∙ x ∙ y ∙ z)) : NT m (x ∙ z ∙ (y ∙ z)) := by
  obtain ⟨⟨⟨_, hx, _⟩, hy, _⟩, hz, hc⟩ := h
  have hxz : has (mk m) x = true → ¬ Sig z := fun h => hc (by simp only [has, h, Bool.or_true, Bool.true_or])
  have hyz : has (mk m) y = true → ¬ Sig z := fun h => hc (by simp only [has, h, Bool.or_true])
  refine ⟨⟨hx, hz, hxz⟩, ⟨hy, hz, hyz⟩, fun h => ?_⟩
  rw [has, Bool.or_eq_true] at h
  rcases h with h | h
  · exact not_sig_app (hxz h)
  · exact not_sig_app fun hs => by rw [sig_un hs] at h; cases h

theorem NT_repl {m : Nat} : ∀ (E : List LT) {r r' : LT}, (NT m r → NT m r') → (has (mk m) r' = true → has (mk m) r = true) →
    NT m (ons r E) → NT m (ons r' E)
  | [], _, _, h, _, h' => h h'
  | e :: E, r, r', h, hm, h' => by
    refine NT_repl E (r := r ∙ e) (r' := r' ∙ e) (fun ⟨a, b, c⟩ => ⟨h a, b, fun h2 => c (hm h2)⟩) (fun h2 => ?_) h'
    rw [has, Bool.or_eq_true] at h2 ⊢
    exact h2.imp hm id

theorem NT_run {m : Nat} {hs : List Lf} {s s' : St} (h : Run hs s s') : NT m (ons (.leaf s.1) s.2) → NT m (ons (.leaf s'.1) s'.2) := by
  induction h with
  | nil _ => exact id
  | @cons s s₁ s₂ hs h1 _ ih =>
    intro h
    obtain ⟨l, x, y, z, r, rfl, rfl⟩ := stp_S h1
    refine ih ?_
    show NT m (ons (.leaf (hd x)) (args x ++ z :: (y ∙ z) :: r))
    rw [ons_args]
    exact NT_repl r (r := .leaf (none, l) ∙ x ∙ y ∙ z) (r' := x ∙ z ∙ (y ∙ z)) NT_redex (fun h => by
      simp only [has, Bool.or_eq_true] at h ⊢
      rcases h with (h | h) | (h | h)
      · exact .inl (.inl (.inr h))
      · exact .inr h
      · exact .inl (.inr h)
      · exact .inr h) h

/-! ## What lies below does not matter -/

/-- Two dead tails: the same heads, and the same entries above them. -/
theorem twin {β β' : List LT} {hs : List Lf} {a b : St} (h : Run hs a b) : ∀ W, a.2 = W ++ β → Dead β a → Dead β' (a.1, W ++ β') →
    ∃ V, b.2 = V ++ β ∧ Run hs (a.1, W ++ β') (b.1, V ++ β') := by
  induction h with
  | nil s => exact fun W e _ _ => ⟨W, e, .nil _⟩
  | @cons s s₁ s₂ hs h1 h2 ih =>
    intro W e hd hd'
    obtain ⟨l, x, y, z, r, rfl, rfl⟩ := stp_S h1
    obtain ⟨E, rfl, rfl⟩ := three_above (l := l) e hd
    have es : ∀ γ : List LT, st x (z :: (y ∙ z) :: (E ++ γ)) = (SlotToll.hd x, (args x ++ z :: (y ∙ z) :: E) ++ γ) := fun γ => by
      simp only [st, List.append_assoc, List.cons_append]
    have h1' : Run [(none, l)] ((none, l), (x :: y :: z :: E) ++ β') (SlotToll.hd x, (args x ++ z :: (y ∙ z) :: E) ++ β') := by
      rw [← es]; exact one l x y z _
    obtain ⟨V, hV, hr⟩ := ih (args x ++ z :: (y ∙ z) :: E) (by rw [es]) (fun gs s' h => hd _ _ ((one l x y z _).trans h))
      (fun gs s' h => hd' _ _ (h1'.trans (by rw [es] at h; exact h)))
    rw [es] at hr
    exact ⟨V, hV, h1'.trans hr⟩

/-- **A term that holds `m` never gets a tower**, in all states after a race, in what lies above `β`.  `H` holds `m`. -/
theorem never_tower {m : Nat} {c N Q c' C₀ u : LT} (p : Parts m c N Q c' C₀ u) (l : Nat) (β : List LT) {hs : List Lf} {s : St}
    (h : Run hs (st (top3 c N Q c' C₀ u (.leaf (some m, l))) β) s) : ∃ W, s.2 = W ++ β ∧ NT m (ons (.leaf s.1) W) := by
  obtain ⟨V, hV, hr⟩ := twin (β' := []) h (args _) rfl (exit_dead _ _ _ _ _ _ _ _) fun _ s' _ => ⟨s'.2, (List.append_nil _).symm⟩
  refine ⟨V, hV, ?_⟩
  have := NT_run (m := m) hr (by
    show NT m (ons (.leaf (SlotToll.hd _)) (args _ ++ []))
    rw [ons_args]; exact NT_good (exit_good p l))
  rw [List.append_nil] at this; exact this

/-! ## What the slot holds does not matter -/

/-- `X` for the unknown `m`. -/
def put (m : Nat) (X : LT) : LT → LT
  | .leaf q => if mk m q = true then X else .leaf q
  | .app f a => put m X f ∙ put m X a

theorem put_free {m : Nat} {X : LT} : ∀ {t : LT}, has (mk m) t = false → put m X t = t
  | .leaf q, h => if_neg (by rw [show mk m q = false from h]; exact Bool.false_ne_true)
  | .app f a, h => by rw [put, put_free (has_app.mp h).1, put_free (has_app.mp h).2]

theorem put_map {m : Nat} {X : LT} : ∀ {r : List LT}, (∀ v ∈ r, has (mk m) v = false) → r.map (put m X) = r
  | [], _ => rfl
  | a :: r, h => by rw [List.map_cons, put_free (h a (List.mem_cons_self ..)), put_map fun v hv => h v (List.mem_cons_of_mem _ hv)]

/-- The state with `X` for `m`, if `m` is not at the head. -/
def pst (m : Nat) (X : LT) (s : St) : St := (s.1, s.2.map (put m X))

theorem put_st {m : Nat} {X : LT} : ∀ {t : LT} (r : List LT), mk m (SlotToll.hd t) = false → st (put m X t) (r.map (put m X)) = pst m X (st t r)
  | .leaf q, r, h => by
    rw [put, if_neg (by rw [show mk m q = false from h]; exact Bool.false_ne_true)]; rfl
  | .app f a, r, h => by
    rw [put, st_app, st_app]; exact put_st (t := f) (a :: r) h

/-- A run of the terms with `X` for `m` comes from a run with `m`, if `m` never comes to the head there. -/
theorem lift_put {m : Nat} {X : LT} {hs : List Lf} {a b : St} (h : Run hs a b) : ∀ s, a = pst m X s →
    (∀ gs s', Run gs s s' → mk m s'.1 = false) → ∃ s', Run hs s s' ∧ b = pst m X s' := by
  induction h with
  | nil _ => exact fun s e _ => ⟨s, .nil s, e⟩
  | @cons a a₁ b hs h1 _ ih =>
    rintro ⟨q, w⟩ rfl hn
    obtain ⟨l, x, y, z, r, e, rfl⟩ := stp_S h1
    have e1 : q = (none, l) := congrArg Prod.fst e
    have e2 : w.map (put m X) = x :: y :: z :: r := congrArg Prod.snd e
    subst e1
    match w, e2 with
    | x₀ :: y₀ :: z₀ :: r₀, e2 =>
      simp only [List.map_cons, List.cons.injEq] at e2
      obtain ⟨rfl, rfl, rfl, rfl⟩ := e2
      have o := one l x₀ y₀ z₀ r₀
      obtain ⟨s', h3, h4⟩ := ih _ (put_st (X := X) (z₀ :: (y₀ ∙ z₀) :: r₀) (hn _ _ o)) fun gs s' h => hn _ _ (o.trans h)
      exact ⟨s', o.trans h3, h4⟩

theorem put_run {m : Nat} {X : LT} {hs : List Lf} {s s' : St} (h : Run hs s s') :
    (∀ gs s', Run gs s s' → mk m s'.1 = false) → Run hs (pst m X s) (pst m X s') := by
  induction h with
  | nil _ => exact fun _ => .nil _
  | @cons s s₁ s₂ hs h1 _ ih =>
    intro hn
    obtain ⟨l, x, y, z, r, rfl, rfl⟩ := stp_S h1
    have o := one l x y z r
    have h2 := ih fun gs s' h => hn _ _ (o.trans h)
    rw [← put_st _ (hn _ _ o)] at h2
    exact (one l (put m X x) (put m X y) (put m X z) (r.map (put m X))).trans h2

/-- **The run forgets**, general form: let `m` stand in `t` only as in `Good`, and let the part below `t` be dead.  Then the same heads
come up whatever is put for `m` and whatever lies below. -/
theorem forget_gen {m : Nat} {t : LT} (g : Good m t) (hd : ∀ β, Dead β (st t β)) (X X' : LT) {β β' : List LT}
    (hβ : ∀ v ∈ β, has (mk m) v = false) (hβ' : ∀ v ∈ β', has (mk m) v = false) {hs : List Lf} {s : St}
    (h : Run hs (st (put m X t) β) s) : ∃ s', Run hs (st (put m X' t) β') s' ∧ s'.1 = s.1 := by
  have e1 : ∀ X {β : List LT}, (∀ v ∈ β, has (mk m) v = false) → st (put m X t) β = pst m X (st t β) := fun X β hβ => by
    rw [← put_st β g.hd, put_map hβ]
  have nv : ∀ β gs s', Run gs (st t β) s' → mk m s'.1 = false := fun β gs _ h => never gs.length _ β g (hd β) gs _ (Nat.le_refl _) h
  obtain ⟨s₀, h1, rfl⟩ := lift_put h _ (e1 X hβ) (nv β)
  obtain ⟨V, _, h2⟩ := twin (β' := β') h1 (args _) rfl (hd β) (hd β')
  have h3 := put_run (X := X') h2 (nv β')
  exact ⟨pst m X' (s₀.1, V ++ β'), by rw [e1 X' hβ']; exact h3, rfl⟩

theorem put_un (m l : Nat) (X : LT) : put m X (.leaf (some m, l)) = X := if_pos (decide_eq_true rfl)
theorem put_app (m : Nat) (X f a : LT) : put m X (f ∙ a) = put m X f ∙ put m X a := rfl
theorem put_S (m l : Nat) (X : LT) : put m X (.leaf (none, l)) = .leaf (none, l) := if_neg fun h => nomatch of_decide_eq_true h

/-- After a race, the same heads come up whatever the slot of `Y` holds and whatever lies below the third entry. -/
theorem forget {m : Nat} {c N Q c' C₀ u : LT} (p : Parts m c N Q c' C₀ u) (X X' : LT) {β β' : List LT}
    (hβ : ∀ v ∈ β, has (mk m) v = false) (hβ' : ∀ v ∈ β', has (mk m) v = false) {hs : List Lf} {s : St}
    (h : Run hs (st (top3 c N Q c' C₀ u X) β) s) : ∃ s', Run hs (st (top3 c N Q c' C₀ u X') β') s' ∧ s'.1 = s.1 := by
  have et : ∀ X, put m X (top3 c N Q c' C₀ u (.leaf (some m, 0))) = top3 c N Q c' C₀ u X := fun X => by
    simp only [top3, Hh, Yy, put_app, put_un, put_free p.Q, put_free p.C₀, put_free p.c', put_free p.u,
      put_free (show has (mk m) (Lt 0 0 0 0 c N) = false by simp [Lt, has, mk, p.c, p.N])]
  rw [← et] at h ⊢
  exact forget_gen (exit_good p 0) (exit_dead _ _ _ _ _ _ _) X X' hβ hβ' h

/-! ## One round is enough -/

/-- The state after one round, for any rests `N` and `M`: `N V (M (N V)) (d (N V) (M (N V)))` with `V = L d M X`. -/
def rd3 (d N M X : LT) : LT := N ∙ Yy d M X ∙ (M ∙ (N ∙ Yy d M X)) ∙ (d ∙ (N ∙ Yy d M X) ∙ (M ∙ (N ∙ Yy d M X)))

theorem rd3_dead (d N M X : LT) (β : List LT) : Dead β (st (rd3 d N M X) β) := by
  have nV : ¬ Sig (Yy d M X) := half_not_sig _ _ _ _ _ _ _
  have nM : ¬ Sig (M ∙ (N ∙ Yy d M X)) := not_sig_app (not_sig_app nV)
  have h := three_bury nV nM (not_sig_app (y := d ∙ (N ∙ Yy d M X)) nM) N [] β
  rw [rd3, st_app, st_app, st_app]; exact h

theorem rd3_good {m : Nat} {d N M : LT} (hd : has (mk m) d = false) (hN : has (mk m) N = false) (hM : has (mk m) M = false) (l : Nat) :
    Good m (rd3 d N M (.leaf (some m, l))) := by
  have nV : ¬ Sig (Yy d M (.leaf (some m, l))) := half_not_sig _ _ _ _ _ _ _
  have nN := not_sig_app (y := N) nV
  have nM := not_sig_app (y := M) nN
  have gN : Good m (N ∙ Yy d M (.leaf (some m, l))) := .app (.free hN) (.slot _ _ _ _ _ hd hM) (.inl nV)
  have gM : Good m (M ∙ (N ∙ Yy d M (.leaf (some m, l)))) := .app (.free hM) gN (.inl nN)
  exact .app (.app gN gM (.inl nM)) (.app (.app (.free hd) gN (.inl nN)) gM (.inl nM)) (.inl (not_sig_app nM))

/-! ## Terms, and the exit of a race -/

/-- The head atom of a term. -/
def atom : Term → Term
  | .app f _ => atom f
  | t => t

theorem atom_on : ∀ (r : List Term) (t : Term), atom (on t r) = atom t
  | [], _ => rfl
  | a :: r, t => atom_on r (t ⬝ a)

theorem atom_tm : ∀ s : St, atom (tm s) = er (.leaf s.1)
  | ((none, _), _) => atom_on _ _
  | ((some 0, _), _) => atom_on _ _
  | ((some (_ + 1), _), _) => atom_on _ _

theorem free_lab : ∀ (t : Term) (k : Nat), has (mk 2) (lab k t) = false
  | .S, _ => rfl
  | .K, _ => rfl
  | .I, _ => rfl
  | .app f a, _ => has_app.mpr ⟨free_lab f _, free_lab a _⟩

/-- The term to which a race leads: `u H (Y H) (c (S u Y) H) β` with `Y = L c N X` and `H = N (S u Y)`. -/
def Exit (u c N X : Term) (β : List Term) : Term :=
  on (u ⬝ (N ⬝ (S ⬝ u ⬝ (Race.L c N ⬝ X))) ⬝ (Race.L c N ⬝ X ⬝ (N ⬝ (S ⬝ u ⬝ (Race.L c N ⬝ X)))) ⬝
    (c ⬝ (S ⬝ u ⬝ (Race.L c N ⬝ X)) ⬝ (N ⬝ (S ⬝ u ⬝ (Race.L c N ⬝ X))))) β

/-- `forget_gen` for terms. -/
theorem heads_gen {t : LT} (g : Good 2 t) (hd : ∀ β, Dead β (st t β)) (X X' : Term) (β β' : List Term) {n : Nat} {v : Term}
    (h : Hd n (on (er (put 2 (lab 0 X) t)) β) v) : ∃ v', Hd n (on (er (put 2 (lab 0 X') t)) β') v' ∧ atom v' = atom v := by
  have em : ∀ ρ : List Term, (ρ.map (lab 0)).map er = ρ := by
    intro ρ
    induction ρ with
    | nil => rfl
    | cons a ρ ih => rw [List.map_cons, List.map_cons, er_lab, ih]
  have et : ∀ X β, tm (st (put 2 (lab 0 X) t) (β.map (lab 0))) = on (er (put 2 (lab 0 X) t)) β := fun X β => by rw [tm_st, em]
  have hf : ∀ β : List Term, ∀ v ∈ β.map (lab 0), has (mk 2) v = false := fun β v hv => by
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hv; exact free_lab t 0
  obtain ⟨hs, s, e, h1, rfl⟩ := lift h _ (et X β)
  obtain ⟨s', h2, e2⟩ := forget_gen g hd (lab 0 X) (lab 0 X') (hf β) (hf β') h1
  refine ⟨tm s', ?_, by rw [atom_tm, atom_tm, e2]⟩
  have := h2.toHd
  rw [et, e] at this
  exact this

theorem put_lab (X : Term) (t : Term) : put 2 (lab 0 X) (lab 0 t) = lab 0 t := put_free (free_lab t 0)

/-- **The run from the exit depends on `u`, `c` and `N` only**: for any `X`, `β` and `X'`, `β'` it has the same number of steps and the same
head atom at every step. -/
theorem exit_heads (u c N X X' : Term) (β β' : List Term) {n : Nat} {v : Term} (h : Hd n (Exit u c N X β) v) :
    ∃ v', Hd n (Exit u c N X' β') v' ∧ atom v' = atom v := by
  have p : Parts 2 (lab 0 c) (lab 0 N) (lab 0 N) (lab 0 c) (.leaf (none, 0) ∙ lab 0 u) (lab 0 u) :=
    ⟨free_lab _ _, free_lab _ _, free_lab _ _, free_lab _ _, has_app.mpr ⟨rfl, free_lab _ _⟩, free_lab _ _⟩
  have et : ∀ X β, on (er (put 2 (lab 0 X) (top3 (lab 0 c) (lab 0 N) (lab 0 N) (lab 0 c) (.leaf (none, 0) ∙ lab 0 u) (lab 0 u)
      (.leaf (some 2, 0))))) β = Exit u c N X β := fun X β => by
    simp only [top3, Hh, Yy, Lt, put_app, put_S, put_un, put_lab, er, er_lab]; rfl
  rw [← et] at h
  obtain ⟨v', h1, e⟩ := heads_gen (exit_good p 0) (exit_dead _ _ _ _ _ _ _) X X' β β' h
  rw [et] at h1
  exact ⟨v', h1, e⟩

/-- The term after one round. -/
def After (d N M X : Term) (β : List Term) : Term :=
  on (N ⬝ (Race.L d M ⬝ X) ⬝ (M ⬝ (N ⬝ (Race.L d M ⬝ X))) ⬝ (d ⬝ (N ⬝ (Race.L d M ⬝ X)) ⬝ (M ⬝ (N ⬝ (Race.L d M ⬝ X))))) β

theorem after_heads (d N M X X' : Term) (β β' : List Term) {n : Nat} {v : Term} (h : Hd n (After d N M X β) v) :
    ∃ v', Hd n (After d N M X' β') v' ∧ atom v' = atom v := by
  have et : ∀ X β, on (er (put 2 (lab 0 X) (rd3 (lab 0 d) (lab 0 N) (lab 0 M) (.leaf (some 2, 0))))) β = After d N M X β := fun X β => by
    simp only [rd3, Yy, Lt, put_app, put_S, put_un, put_lab, er, er_lab]; rfl
  rw [← et] at h
  obtain ⟨v', h1, e⟩ := heads_gen (rd3_good (free_lab d 0) (free_lab N 0) (free_lab M 0) 0) (rd3_dead _ _ _ _) X X' β β' h
  rw [et] at h1
  exact ⟨v', h1, e⟩

theorem hdK_atom : ∀ t : Term, hdK t = hdK (atom t)
  | .S => rfl
  | .K => rfl
  | .I => rfl
  | .app f _ => hdK_atom f

/-- **The exit, first case**: the number in front has `pre.length + 1` letters and is not longer.  `c` is the code of the letter of the
other number against which it uses its last one, and `ws` are the letters left. -/
theorem to_exit_le (u Q c : Term) (ws : List Term) : ∀ (pre us : List Term), us.length = pre.length + 1 → ∀ (B X : Term) (r : List Term),
    ∃ X' β, Hd (8 * us.length + 1) (on (num us (S ⬝ u) ⬝ B ⬝ (num (pre ++ c :: ws) Q ⬝ X)) r) (Exit u c (num ws Q) X' β)
  | [], [d], _, B, X, r => by
    let Y := Race.L c (num ws Q) ⬝ X
    have h1 := (Race.letter d (S ⬝ u) B Y).apps r
    have h2 := (Race.letter c (num ws Q) X (S ⬝ u ⬝ Y)).apps ((d ⬝ Y ⬝ (S ⬝ u ⬝ Y)) :: (B ⬝ Y) :: r)
    have h3 := (Race.base u Y (num ws Q ⬝ (S ⬝ u ⬝ Y))).apps
      ((c ⬝ (S ⬝ u ⬝ Y) ⬝ (num ws Q ⬝ (S ⬝ u ⬝ Y))) :: (X ⬝ (S ⬝ u ⬝ Y)) :: (d ⬝ Y ⬝ (S ⬝ u ⬝ Y)) :: (B ⬝ Y) :: r)
    exact ⟨X, _ :: _ :: _ :: r, (h1.trans h2).trans h3⟩
  | p :: pre, d :: us, hl, B, X, r => by
    obtain ⟨r₁, h1⟩ := Race.two d p (num us (S ⬝ u)) (num (pre ++ c :: ws) Q) B X r
    obtain ⟨X', β, h2⟩ := to_exit_le u Q c ws pre us (Nat.succ.inj hl) (Race.L p (num (pre ++ c :: ws) Q) ⬝ X)
      (num us (S ⬝ u) ⬝ (Race.L p (num (pre ++ c :: ws) Q) ⬝ X)) r₁
    exact ⟨X', β, (h1.trans h2).cast (by rw [List.length_cons]; omega)⟩
  | [], [], hl, _, _, _ => by cases hl
  | [], _ :: _ :: _, hl, _, _, _ => by cases hl
  | _ :: _, [], hl, _, _, _ => by cases hl

/-- **The exit, second case**: the number in front is longer, and the other one, with base `S u`, has at least one letter. -/
theorem to_exit_lt (u P c : Term) (ws : List Term) : ∀ (pre : List Term) (d : Term) (vs : List Term), pre.length = vs.length + 1 →
    ∀ (B X : Term) (r : List Term), ∃ X' β, Hd (8 * (vs.length + 1) + 5)
      (on (num (pre ++ c :: ws) P ⬝ B ⬝ (num (d :: vs) (S ⬝ u) ⬝ X)) r) (Exit u c (num ws P) X' β)
  | [p], d, [], _, B, X, r => by
    let V := Race.L d (S ⬝ u) ⬝ X
    let Y := Race.L c (num ws P) ⬝ V
    obtain ⟨r₁, h1⟩ := Race.two p d (Race.L c (num ws P)) (S ⬝ u) B X r
    have h2 := (Race.letter c (num ws P) V (S ⬝ u ⬝ Y)).apps r₁
    have h3 := (Race.base u Y (num ws P ⬝ (S ⬝ u ⬝ Y))).apps ((c ⬝ (S ⬝ u ⬝ Y) ⬝ (num ws P ⬝ (S ⬝ u ⬝ Y))) :: (V ⬝ (S ⬝ u ⬝ Y)) :: r₁)
    exact ⟨V, _ :: r₁, (h1.trans h2).trans h3⟩
  | p :: p' :: pre, d, d' :: vs, hl, B, X, r => by
    obtain ⟨r₁, h1⟩ := Race.two p d (num (p' :: pre ++ c :: ws) P) (num (d' :: vs) (S ⬝ u)) B X r
    obtain ⟨X', β, h2⟩ := to_exit_lt u P c ws (p' :: pre) d' vs (Nat.succ.inj hl) (Race.L d (num (d' :: vs) (S ⬝ u)) ⬝ X)
      (num (p' :: pre ++ c :: ws) P ⬝ (Race.L d (num (d' :: vs) (S ⬝ u)) ⬝ X)) r₁
    exact ⟨X', β, (h1.trans h2).cast (by rw [List.length_cons]; omega)⟩
  | [], _, _, hl, _, _, _ => by cases hl
  | [_], _, _ :: _, hl, _, _, _ => by cases hl
  | _ :: _ :: _, _, [], hl, _, _, _ => by cases hl

/-! ## Only the difference counts -/

theorem hits_hd {n : Nat} {t v : Term} (h : Hd n t v) : Hits t ↔ Hits v := by
  constructor
  · rintro ⟨N, w, h1, hw⟩
    rcases Nat.le_total n N with hl | hl
    · obtain ⟨k, rfl⟩ := Nat.le.dest hl
      exact ⟨k, w, cut h h1, hw⟩
    · obtain ⟨k, rfl⟩ := Nat.le.dest hl
      have h2 := cut h1 h
      cases h2 with
      | refl _ => exact ⟨0, _, .refl _, hw⟩
      | step _ hs _ => rw [hdK_of_hdS hs] at hw; cases hw
  · rintro ⟨N, w, h1, hw⟩
    exact ⟨n + N, w, h.trans h1, hw⟩

theorem after_hits (d N M X X' : Term) (β β' : List Term) : Hits (After d N M X β) ↔ Hits (After d N M X' β') := by
  have key : ∀ X X' β β', Hits (After d N M X β) → Hits (After d N M X' β') := fun X X' β β' ⟨n, v, h, hv⟩ =>
    let ⟨v', h', e⟩ := after_heads d N M X X' β β' h
    ⟨n, v', h', by rw [hdK_atom, e, ← hdK_atom]; exact hv⟩
  exact ⟨key _ _ _ _, key _ _ _ _⟩

/-- **One round forgets.**  Whether `K` comes to the head of `L c N B (L d M X) ⋯` depends on `N`, `M` and `d` only: not on the slots `B` and
`X`, the code `c` of the letter in front, or the further arguments. -/
theorem round_hits (c c' d N M B B' X X' : Term) (r r' : List Term) :
    Hits (on (Race.L c N ⬝ B ⬝ (Race.L d M ⬝ X)) r) ↔ Hits (on (Race.L c' N ⬝ B' ⬝ (Race.L d M ⬝ X')) r') := by
  have one : ∀ c B X r, ∃ β, Hd 8 (on (Race.L c N ⬝ B ⬝ (Race.L d M ⬝ X)) r) (After d N M X β) := fun c B X r =>
    ⟨_ :: _ :: _ :: r, ((Race.letter c N B (Race.L d M ⬝ X)).apps r).trans ((Race.letter d M X (N ⬝ (Race.L d M ⬝ X))).apps (_ :: _ :: r))⟩
  obtain ⟨β, h⟩ := one c B X r
  obtain ⟨β', h'⟩ := one c' B' X' r'
  exact (hits_hd h).trans ((after_hits _ _ _ _ _ _ _).trans (hits_hd h').symm)

/-- `a` letters `L c` on any base `P`. -/
def nn (c P : Term) (a : Nat) : Term := num (List.replicate a c) P

/-- **The difference law for a race**, in whatever way it has been reached: two numbers with the same codes `c` and any bases, with at
least one letter each, and the same two with `k` more letters each; slots and further arguments are free. -/
theorem race_diff (c P Q : Term) (a l : Nat) : ∀ (k : Nat) (B B' X X' : Term) (r r' : List Term),
    Hits (on (nn c Q (l + 1) ⬝ B ⬝ (nn c P (a + 1) ⬝ X)) r) ↔ Hits (on (nn c Q (l + 1 + k) ⬝ B' ⬝ (nn c P (a + 1 + k) ⬝ X')) r')
  | 0, _, _, _, _, _, _ => round_hits _ _ _ _ _ _ _ _ _ _ _
  | k + 1, B, B', X, X', r, r' => by
    obtain ⟨r₁, h⟩ := Race.two c c (nn c Q (l + 1 + k)) (nn c P (a + 1 + k)) B' X' r'
    exact (race_diff c P Q a l k _ _ _ _ _ _).trans (hits_hd h).symm

/-! ## Two numbers, each written once -/

/-- `S τ Q C` with `τ = S S (S S)`, the number `l` on the base `Q`, the number `a` on the base `P`, and any further arguments. -/
def Tl (c P Q : Term) (a l : Nat) (r : List Term) : Term := on (S ⬝ (S ⬝ S ⬝ (S ⬝ S)) ⬝ nn c Q l ⬝ nn c P a) r

/-- The set-up: after `9` steps the two numbers race, the number `l` in front, if `a ≥ 1`. -/
theorem setup (c P Q : Term) (a l : Nat) (r : List Term) : ∃ B X r', Hd 9 (Tl c P Q (a + 1) l r) (on (nn c Q l ⬝ B ⬝ (nn c P a ⬝ X)) r') := by
  have h : ∀ Q C : Term, ∃ B X z₁ z₂ z₃, Hd 9 (S ⬝ (S ⬝ S ⬝ (S ⬝ S)) ⬝ Q ⬝ Race.L c C) (Q ⬝ B ⬝ (C ⬝ X) ⬝ z₁ ⬝ z₂ ⬝ z₃) :=
    fun _ _ => ⟨_, _, _, _, _, .of_runH rfl⟩
  obtain ⟨B, X, z₁, z₂, z₃, h⟩ := h (nn c Q l) (nn c P a)
  exact ⟨B, X, z₁ :: z₂ :: z₃ :: r, h.apps r⟩

/-- **Only the difference counts**: for `a ≥ 2`, `l ≥ 1` and any bases, whether `K` comes to the head is the same for `a`, `l` and for
`a + k`, `l + k`. -/
theorem diff_any (c P Q : Term) (a l k : Nat) (r r' : List Term) :
    Hits (Tl c P Q (a + 2) (l + 1) r) ↔ Hits (Tl c P Q (a + 2 + k) (l + 1 + k) r') := by
  obtain ⟨B, X, r₁, h1⟩ := setup c P Q (a + 1) (l + 1) r
  obtain ⟨B', X', r₂, h2⟩ := setup c P Q (a + 1 + k) (l + 1 + k) r'
  rw [show a + 1 + k + 1 = a + 2 + k by omega] at h2
  exact (hits_hd h1).trans ((race_diff c P Q a l k _ _ _ _ _ _).trans (hits_hd h2).symm)

/-- **No division in this way**: for no code, bases and further arguments is it true that `K` comes to the head exactly when `a` divides
`l`. -/
theorem not_dvd (c P Q : Term) (r : List Term) : ¬ ∀ a l, 2 ≤ a → a ≤ l → (Hits (Tl c P Q a l r) ↔ a ∣ l) := by
  intro h
  have h1 := (h 2 4 (by decide) (by decide)).2 (by decide)
  exact absurd ((h 3 5 (by decide) (by decide)).1 ((diff_any c P Q 0 3 1 r r).1 h1)) (by decide)

/-- Nor exactly when `a` does not divide `l`. -/
theorem not_ndvd (c P Q : Term) (r : List Term) : ¬ ∀ a l, 2 ≤ a → a ≤ l → (Hits (Tl c P Q a l r) ↔ ¬ a ∣ l) := by
  intro h
  have h1 := (h 3 5 (by decide) (by decide)).2 (by decide)
  exact absurd ((h 2 4 (by decide) (by decide)).1 ((diff_any c P Q 0 3 1 r r).2 h1)) (by decide)

theorem not_hits {n : Nat} {t v : Term} (h : Hd n t v) (hk : hdK v = false) (hs : hdS v = false) : ¬ Hits t := by
  rw [hits_hd h]
  rintro ⟨_, w, h1, hw⟩
  cases h1 with
  | refl _ => rw [hk] at hw; cases hw
  | step _ h2 _ => rw [hs] at h2; cases h2

/-- The code and the bases of the counterexample for `l = 0`. -/
def zc : Term := S ⬝ (S ⬝ (S ⬝ S))
def zQ : Term := S ⬝ (S ⬝ (S ⬝ (S ⬝ (S ⬝ S)) ⬝ K))

/-- **For `l = 0` the law is false**: `K` comes to the head for `a = 2`, `l = 0` and not for `a = 3`, `l = 1`, where `I` comes first. -/
theorem zero_fails : Hits (Tl zc (S ⬝ I) zQ 2 0 []) ∧ ¬ Hits (Tl zc (S ⬝ I) zQ 3 1 []) := by
  have h1 : ∃ r, Hd 19 (Tl zc (S ⬝ I) zQ 2 0 []) (on K r) := ⟨[_, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  have h2 : ∃ r, Hd 36 (Tl zc (S ⬝ I) zQ 3 1 []) (on I r) := ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  obtain ⟨r, h1⟩ := h1
  obtain ⟨r', h2⟩ := h2
  refine ⟨⟨_, _, h1, by rw [hdK_atom, atom_on]; rfl⟩, not_hits h2 (by rw [hdK_atom, atom_on]; rfl) ?_⟩
  have : ∀ (r : List Term) (t : Term), hdS (on t r) = hdS t := by
    intro r; induction r with
    | nil => exact fun _ => rfl
    | cons a r ih => exact fun t => ih (t ⬝ a)
  rw [this]; rfl

theorem rep_split (c : Term) (i j : Nat) : List.replicate (i + 1 + j) c = List.replicate i c ++ c :: List.replicate j c := by
  rw [show c :: List.replicate j c = List.replicate (j + 1) c from rfl, List.replicate_append_replicate]
  exact congrArg (List.replicate · c) (by omega)

/-- `2 ≤ a ≤ l`, the number `a` on a base `S u`: the exit at `u`; what is left of the other number is `l - a`. -/
theorem exit_le (c u Q : Term) (a d : Nat) (r : List Term) :
    ∃ X β, Hd (8 * (a + 2) + 6) (Tl c (S ⬝ u) Q (a + 2) (a + 2 + d) r) (Exit u c (nn c Q d) X β) := by
  obtain ⟨B, X, r', h1⟩ := setup c (S ⬝ u) Q (a + 1) (a + 2 + d) r
  obtain ⟨X', β, h2⟩ := to_exit_lt u Q c (List.replicate d c) (List.replicate (a + 1) c) c (List.replicate a c)
    (by rw [List.length_replicate, List.length_replicate]) B X r'
  rw [← rep_split, List.length_replicate] at h2
  exact ⟨X', β, (h1.trans h2).cast (by omega)⟩

/-- `1 ≤ l < a`, the number `l` on a base `S q`: the exit at `q`; what is left is `a - l - 1`. -/
theorem exit_gt (c P q : Term) (l d : Nat) (r : List Term) :
    ∃ X β, Hd (8 * (l + 1) + 10) (Tl c P (S ⬝ q) (l + 1 + d + 1) (l + 1) r) (Exit q c (nn c P d) X β) := by
  obtain ⟨B, X, r', h1⟩ := setup c P (S ⬝ q) (l + 1 + d) (l + 1) r
  obtain ⟨X', β, h2⟩ := to_exit_le q P c (List.replicate d c) (List.replicate l c) (List.replicate (l + 1) c)
    (by rw [List.length_replicate, List.length_replicate]) B X r'
  rw [← rep_split, List.length_replicate] at h2
  exact ⟨X', β, (h1.trans h2).cast (by omega)⟩

end Forget
