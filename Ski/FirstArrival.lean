import Ski.StallLaw
open Term

/-!
# FirstArrival: in the generic head run of a closed term on variables, the first variable at the head is the first or the second

Notes: `notes/UNIV-P4-FEEDBACK.md` §269–§271 (the conjecture, the reviewer's open case `q = 2`).  No script, no search:
the invariant was found by hand and is proved here; the module contains one kernel `rfl` instance (`w3_witness`).

THE INVARIANT (found by hand; that it holds at the start and is kept by every step is proved: `inv_init`,
`inv_step`).  Write a generic `S`-headed term as `S` on its items.  Call an item CLOSED if no variable occurs in it,
OPEN otherwise.  [Hand reading, the motivation, not a theorem: along a head run the closed items form a prefix, and
an open item at open-position `≥ 4` never moves forward again, so only the first three open items matter.]  Define on
open items, with a set `lo` of LOW variables:
* GOOD: a variable-headed item is good iff its head is low; an item headed by `K` or `I` is good; an `S`-headed item
  `S c₁ … cₚ g₁ … g_r` is good iff its closed items form a prefix, `r ≥ 1`, `g₁` and `g₂` (if present) are good, and
  if `g₃` is present then `g₃` is good or both `g₁`, `g₂` are ROBUST;
* ROBUST: for a non-`S` head, the same as good; an `S`-headed item is robust iff it is good, has `r ≥ 2` open items,
  and if `r = 2` both `g₁`, `g₂` are robust.
The invariant `invb` on the whole `S`-headed term is: closed items form a prefix; open items `n₁`, `n₂` are good; and
if `n₃` is present, `n₃` is good or `n₁`, `n₂` are robust.  It holds for `t y₁ y₂ y₃ …` (`t` closed, `y₁`, `y₂` low:
`y₃ …` are not good, `y₁`, `y₂` are robust).  It is preserved by the step `S i₁ i₂ i₃ R → i₁ i₃ (i₂ i₃) R` (four cases by
the number of leading closed items; a non-`S` closed first item stops the run).  It forbids a high variable at the head:
the head after a step is the head of `i₁`: a closed item (head `S`, `K` or `I`) or, if `i₁` is open, `n₁`, which is
good, so its head is not a high variable.  Booleans: the predicates are computed by the structural
summary `sm` (head kind, closedness, shape, and the (good, robust) pair of every open item).

PROVED (all terms of `Tm`; `K` and `I` inert, as in `StallLaw.trun`):
* `inv_step`, `inv_run`: the invariant is preserved by every generic step and run.
* `first_arrival`: for every closed `t` (`vfree t`, i.e. no variable: `S`, `K`, `I` allowed) and all `n k m i u`,
  `trun m (ton t (xs n k)) = some (ton (.x i) u) → i = n ∨ i = n + 1`.
* `gen_first`: for EVERY `B V : Term` (pure S or not), `trun m (gen B V k) = some (ton (.x i) u) → i = 2 ∨ i = 3`.
* `w45_vacuous`, `gen_ge4`: no generic run of `gen B V k` ends with `x j`, `j ≥ 4`, at the head (on any template); so the hypotheses of `StallLaw.w45`
  are never satisfied and its four statements are vacuous.
* `w3_witness` (kernel `rfl`, one hand-built instance): `B = S (S S)`, `V = S S` brings `x 3` up after 5 steps, so
  `i = 3` is attained (`StallLaw.ss_gen` attains `i = 2`).
WHAT THIS IS NOT.  Only the FIRST arrival of the GENERIC run (`trun`, `S` rule only, `K` and `I` inert, variables never
contracted) is described; nothing about what happens after it, about runs where `K` or `I` act, or about the real
visits beyond what `StallLaw.uniform` / `arrive` already transfer.  No existence of an arrival is claimed (runs may
diverge or stop at `S` with fewer than three items or at `K`, `I`).  Nothing about moves, machines or universality.
Where it stops: the escape "first arrival at entry 4 or later" of `StallLaw` is closed for the generic run (entry 1,
the visitor, is a constant there and can still come up first: `StallLaw.w1`, e.g. `B = S S S`); the escapes "everything after
the first arrival", "too few entries" and "different visitors" are untouched.
-/

namespace FirstArrival
open StallLaw

/-- No variable occurs. -/
def vfree : Tm → Bool
  | .x _ => false
  | .app f a => vfree f && vfree a
  | _ => true

/-- Head kinds: `S`, a low variable, a high variable, another constant (`K`, `I`). -/
inductive Hk
  | s | lo | hi | o
  deriving DecidableEq

/-- Summary of a term: head kind, closed, closed items form a prefix, (good, robust) of each open item. -/
structure Sm where
  h : Hk
  c : Bool
  ok : Bool
  ps : List (Bool × Bool)

/-- The condition on the first three open items. -/
def ip : List (Bool × Bool) → Bool
  | p :: q :: r :: _ => p.1 && q.1 && (r.1 || (p.2 && q.2))
  | [p, q] => p.1 && q.1
  | [p] => p.1
  | [] => true

/-- At least two open items, and if exactly two, both robust. -/
def two : List (Bool × Bool) → Bool
  | [p, q] => p.2 && q.2
  | _ :: _ :: _ :: _ => true
  | _ => false

/-- Good. -/
def gd (s : Sm) : Bool :=
  match s.h with
  | .s => s.ok && !s.ps.isEmpty && ip s.ps
  | .hi => false
  | _ => true

/-- Robust. -/
def rb (s : Sm) : Bool :=
  match s.h with
  | .s => gd s && two s.ps
  | _ => gd s

/-- The summary of an application from the summaries of its parts. -/
def cmb (s t : Sm) : Sm :=
  ⟨s.h, s.c && t.c, s.ok && (!t.c || s.ps.isEmpty), bif t.c then s.ps else s.ps ++ [(gd t, rb t)]⟩

/-- The summary of a term (`lo` the low variables). -/
def sm (lo : Nat → Bool) : Tm → Sm
  | .S => ⟨.s, true, true, []⟩
  | .K => ⟨.o, true, true, []⟩
  | .I => ⟨.o, true, true, []⟩
  | .x i => ⟨bif lo i then .lo else .hi, false, true, []⟩
  | .app f a => cmb (sm lo f) (sm lo a)

/-- The invariant of a whole term. -/
def invb (s : Sm) : Bool :=
  match s.h with
  | .s => s.ok && ip s.ps
  | .hi => false
  | _ => true

/-- The head kind of an atom. -/
def hc (lo : Nat → Bool) : Tm → Hk
  | .S => .s
  | .x i => bif lo i then .lo else .hi
  | _ => .o

/-- Folding the summary along a list of items. -/
def F (lo : Nat → Bool) (s : Sm) (l : List Tm) : Sm := l.foldl (fun s t => cmb s (sm lo t)) s

/-- The (good, robust) pairs of the open items of a list. -/
def qs (lo : Nat → Bool) : List Tm → List (Bool × Bool)
  | [] => []
  | t :: l => (bif vfree t then [] else [(gd (sm lo t), rb (sm lo t))]) ++ qs lo l

/-! ## The summary -/

theorem and_l {a b : Bool} (h : (a && b) = true) : a = true := by cases a <;> simp_all
theorem and_r {a b : Bool} (h : (a && b) = true) : b = true := by cases a <;> cases b <;> simp_all

theorem sm_c (lo : Nat → Bool) : ∀ t, (sm lo t).c = vfree t
  | .S => rfl
  | .K => rfl
  | .I => rfl
  | .x _ => rfl
  | .app f a => by
    show ((sm lo f).c && (sm lo a).c) = (vfree f && vfree a)
    rw [sm_c lo f, sm_c lo a]

theorem sm_h (lo : Nat → Bool) : ∀ t, (sm lo t).h = hc lo (thd t)
  | .S => rfl
  | .K => rfl
  | .I => rfl
  | .x _ => rfl
  | .app f _ => sm_h lo f

theorem sm_closed (lo : Nat → Bool) : ∀ t, vfree t = true →
    (sm lo t).ok = true ∧ (sm lo t).ps = [] ∧ ((sm lo t).h = .s ∨ (sm lo t).h = .o)
  | .S, _ => ⟨rfl, rfl, .inl rfl⟩
  | .K, _ => ⟨rfl, rfl, .inr rfl⟩
  | .I, _ => ⟨rfl, rfl, .inr rfl⟩
  | .x _, h => by cases h
  | .app f a, h => by
    obtain ⟨o1, p1, h1⟩ := sm_closed lo f (and_l h)
    have hc : (sm lo a).c = true := (sm_c lo a).trans (and_r h)
    refine ⟨?_, ?_, h1⟩
    · show ((sm lo f).ok && (!(sm lo a).c || (sm lo f).ps.isEmpty)) = true
      rw [o1, p1, hc]; rfl
    · show (bif (sm lo a).c then (sm lo f).ps else _) = []
      rw [hc]; exact p1

theorem cmb_cl {s t : Sm} (h : t.c = true) : cmb s t = ⟨s.h, s.c, s.ok && s.ps.isEmpty, s.ps⟩ := by
  unfold cmb; rw [h]; simp

theorem cmb_nc {s t : Sm} (h : t.c = false) : cmb s t = ⟨s.h, false, s.ok, s.ps ++ [(gd t, rb t)]⟩ := by
  unfold cmb; rw [h]; simp

theorem sm_ton (lo : Nat → Bool) : ∀ (l : List Tm) (h : Tm), sm lo (ton h l) = F lo (sm lo h) l
  | [], _ => rfl
  | a :: l, h => sm_ton lo l (.app h a)

theorem fold_h (lo : Nat → Bool) : ∀ (l : List Tm) (s : Sm), (F lo s l).h = s.h
  | [], _ => rfl
  | t :: l, s => fold_h lo l (cmb s (sm lo t))

theorem fold_ps (lo : Nat → Bool) : ∀ (l : List Tm) (s : Sm), (F lo s l).ps = s.ps ++ qs lo l
  | [], s => (List.append_nil _).symm
  | t :: l, s => by
    show (F lo (cmb s (sm lo t)) l).ps = _
    rw [fold_ps lo l]
    show (bif (sm lo t).c then s.ps else s.ps ++ [(gd (sm lo t), rb (sm lo t))]) ++ qs lo l =
      s.ps ++ ((bif vfree t then [] else [(gd (sm lo t), rb (sm lo t))]) ++ qs lo l)
    rw [sm_c]; cases vfree t <;> simp

theorem isEmpty_snoc (l : List (Bool × Bool)) (x : Bool × Bool) : (l ++ [x]).isEmpty = false := by
  cases l <;> rfl

theorem fold_ok (lo : Nat → Bool) : ∀ (l : List Tm) (s s' : Sm), s.ok = s'.ok →
    s.ps.isEmpty = s'.ps.isEmpty → (F lo s l).ok = (F lo s' l).ok
  | [], _, _, h, _ => h
  | t :: l, s, s', h1, h2 => by
    refine fold_ok lo l (cmb s (sm lo t)) (cmb s' (sm lo t)) ?_ ?_
    · show (s.ok && (!(sm lo t).c || s.ps.isEmpty)) = (s'.ok && (!(sm lo t).c || s'.ps.isEmpty))
      rw [h1, h2]
    · cases hc : (sm lo t).c
      · rw [cmb_nc hc, cmb_nc hc]; rw [isEmpty_snoc, isEmpty_snoc]
      · rw [cmb_cl hc, cmb_cl hc]; exact h2

theorem fold_bad (lo : Nat → Bool) : ∀ (l : List Tm) (s : Sm), s.ok = false → (F lo s l).ok = false
  | [], _, h => h
  | t :: l, s, h => fold_bad lo l (cmb s (sm lo t)) (by
      show (s.ok && _) = false
      rw [h]; rfl)

theorem invF (lo : Nat → Bool) (l : List Tm) (s : Sm) :
    invb (F lo s l) = (match s.h with
      | .s => (F lo s l).ok && ip (s.ps ++ qs lo l)
      | .hi => false
      | _ => true) := by
  unfold invb; rw [fold_h, fold_ps]

/-! ## Boolean facts on the first three open items -/

theorem ip_snoc : ∀ (l : List (Bool × Bool)) (x : Bool × Bool), l.isEmpty = false → ip l = true → x.1 = true →
    ip (l ++ [x]) = true
  | [], _, h, _, _ => by cases h
  | [p], x, _, h, hx => by simp_all [ip]
  | [p, q], x, _, h, hx => by simp_all [ip]
  | p :: q :: r :: l, x, _, h, _ => by simpa [ip] using h

theorem two_snoc : ∀ (l : List (Bool × Bool)) (x : Bool × Bool), two l = true → two (l ++ [x]) = true
  | [], _, h => by cases h
  | [_], _, h => by cases h
  | [_, _], _, _ => rfl
  | _ :: _ :: _ :: _, _, _ => rfl

/-- The case of no leading closed item: the first open item is expanded. -/
theorem ip_C0 (p q r s : Bool × Bool) (M G : List (Bool × Bool)) (h : ip (p :: q :: r :: M) = true)
    (hG : G.isEmpty = false) (hip : ip G = true) (h2 : p.2 = true → two G = true) (hs : r.1 = true → s.1 = true) :
    ip ((G ++ [r] ++ [s]) ++ M) = true := by
  obtain ⟨p1, p2⟩ := p
  obtain ⟨q1, q2⟩ := q
  obtain ⟨r1, r2⟩ := r
  obtain ⟨s1, s2⟩ := s
  match G, hG, hip, h2 with
  | [g], _, hip, h2 =>
    have hp2 : p2 = false := by
      cases p2
      · rfl
      · exact absurd (h2 rfl) (by simp [two])
    subst hp2
    have hr : r1 = true := by cases r1 <;> simp_all [ip]
    have := hs hr
    obtain ⟨g1, g2⟩ := g
    simp_all [ip]
  | [g, g'], _, hip, h2 =>
    obtain ⟨g1, g2⟩ := g
    obtain ⟨g1', g2'⟩ := g'
    cases p2 <;> cases r1 <;> simp_all [ip, two]
  | g :: g' :: g'' :: G', _, hip, _ => simpa [ip] using hip

/-- One leading closed item: the first two open items are swapped and the old first is applied to the old second. -/
theorem ip_C1 (p q s : Bool × Bool) (M : List (Bool × Bool)) (h : ip (p :: q :: M) = true) (hs : s.1 = true)
    (hs2 : p.2 = true → q.1 = true → s.2 = true) : ip ([q] ++ [s] ++ M) = true := by
  obtain ⟨p1, p2⟩ := p
  obtain ⟨q1, q2⟩ := q
  obtain ⟨s1, s2⟩ := s
  match M with
  | [] => simp_all [ip]
  | m :: M' =>
    obtain ⟨m1, m2⟩ := m
    cases p2 <;> cases q2 <;> cases m1 <;> simp_all [ip]

/-- Two leading closed items: the first open item is duplicated under the second closed item. -/
theorem ip_C2 (p s : Bool × Bool) (M : List (Bool × Bool)) (h : ip (p :: M) = true) (hs : s.1 = true) :
    ip ([p] ++ [s] ++ M) = true := by
  obtain ⟨p1, p2⟩ := p
  obtain ⟨s1, s2⟩ := s
  match M with
  | [] => simp_all [ip]
  | [m] => obtain ⟨m1, m2⟩ := m; simp_all [ip]
  | m :: m' :: M' => obtain ⟨m1, m2⟩ := m; obtain ⟨m1', m2'⟩ := m'; simp_all [ip]

/-! ## Good and robust are kept by applying to a good open item -/

theorem gd_cmb {s t : Sm} (hc : t.c = false) (hs : gd s = true) (ht : gd t = true) : gd (cmb s t) = true := by
  rw [cmb_nc hc]
  unfold gd at hs ⊢
  cases hh : s.h
  · rw [hh] at hs
    show (s.ok && !(s.ps ++ [(gd t, rb t)]).isEmpty && ip (s.ps ++ [(gd t, rb t)])) = true
    have h1 : s.ok = true := and_l (and_l hs)
    have h2 : (!s.ps.isEmpty) = true := and_r (and_l hs)
    have h3 : ip s.ps = true := and_r hs
    rw [h1, ip_snoc s.ps _ (by simpa using h2) h3 ht]
    simp
  · rfl
  · rw [hh] at hs; exact hs
  · rfl

theorem rb_cmb {s t : Sm} (hc : t.c = false) (hs : rb s = true) (ht : gd t = true) : rb (cmb s t) = true := by
  have hg : gd s = true := by
    unfold rb at hs; cases hh : s.h <;> rw [hh] at hs <;> first | exact and_l hs | exact hs
  have hg' := gd_cmb hc hg ht
  rw [cmb_nc hc] at hg' ⊢
  unfold rb at hs ⊢
  cases hh : s.h <;> rw [hh] at hs hg'
  · show (gd ⟨.s, false, s.ok, s.ps ++ [(gd t, rb t)]⟩ && two (s.ps ++ [(gd t, rb t)])) = true
    rw [hg', two_snoc _ _ (and_r hs)]; rfl
  all_goals exact hg'

theorem gd_cmb_cl {s t : Sm} (h0 : s.ok = true) (h1 : s.ps = []) (h2 : s.h = .s ∨ s.h = .o) (hc : t.c = false)
    (ht : gd t = true) : gd (cmb s t) = true := by
  rw [cmb_nc hc]
  unfold gd
  rcases h2 with h2 | h2
  · rw [h2]
    show (s.ok && !(s.ps ++ [(gd t, rb t)]).isEmpty && ip (s.ps ++ [(gd t, rb t)])) = true
    rw [h0, h1]; simpa [ip] using ht
  · rw [h2]

/-! ## The step -/

/-- The summary of `S` alone. -/
def sS : Sm := ⟨.s, true, true, []⟩

theorem transfer (lo : Nat → Bool) (R : List Tm) {s0 s1 : Sm} (h0 : s0.h = .s) (h1 : s1.h ≠ .hi)
    (hok : s0.ok = s1.ok) (he : s0.ps.isEmpty = s1.ps.isEmpty)
    (hip : ip (s0.ps ++ qs lo R) = true → ip (s1.ps ++ qs lo R) = true)
    (hI : invb (F lo s0 R) = true) : invb (F lo s1 R) = true := by
  rw [invF] at hI ⊢
  rw [h0] at hI
  cases hh : s1.h
  · show ((F lo s1 R).ok && ip (s1.ps ++ qs lo R)) = true
    rw [← fold_ok lo R s0 s1 hok he, and_l hI, hip (and_r hI)]; rfl
  · rfl
  · exact absurd hh h1
  · rfl

theorem no_bad (lo : Nat → Bool) (R : List Tm) {s0 : Sm} (h0 : s0.h = .s) (hb : s0.ok = false) :
    invb (F lo s0 R) = false := by
  rw [invF, h0]
  show ((F lo s0 R).ok && _) = false
  rw [fold_bad lo R s0 hb]; rfl

theorem ip1 (p : Bool × Bool) : ∀ M, ip (p :: M) = true → p.1 = true
  | [], h => h
  | [_], h => and_l h
  | _ :: _ :: _, h => and_l (and_l h)

theorem ip12 (p q : Bool × Bool) : ∀ M, ip (p :: q :: M) = true → p.1 = true ∧ q.1 = true
  | [], h => ⟨and_l h, and_r h⟩
  | _ :: _, h => ⟨and_l (and_l h), and_r (and_l h)⟩

theorem inv_triv (lo : Nat → Bool) (R : List Tm) (s : Sm) (h : s.h = .lo ∨ s.h = .o) : invb (F lo s R) = true := by
  unfold invb; rw [fold_h]; rcases h with h | h <;> rw [h]

/-- The invariant after one step, on summaries: `i₁ i₂ i₃` with summaries `a b c`, the rest `R`. -/
theorem core (lo : Nat → Bool) (a b c : Sm) (R : List Tm)
    (ha : a.c = true → a.ok = true ∧ a.ps = [] ∧ (a.h = .s ∨ a.h = .o))
    (hb : b.c = true → b.ok = true ∧ b.ps = [] ∧ (b.h = .s ∨ b.h = .o))
    (hI : invb (F lo (cmb (cmb (cmb sS a) b) c) R) = true) :
    invb (F lo (cmb (cmb a c) (cmb b c)) R) = true := by
  cases hac : a.c <;> cases hbc : b.c <;> cases hcc : c.c
  -- open, open, open: the first open item is expanded
  · have hd : (cmb b c).c = false := by rw [cmb_nc hcc]
    have e0 : cmb (cmb (cmb sS a) b) c = ⟨.s, false, true, [(gd a, rb a), (gd b, rb b), (gd c, rb c)]⟩ := by
      rw [cmb_nc hcc, cmb_nc hbc, cmb_nc hac]; rfl
    have e1 : cmb (cmb a c) (cmb b c) =
        ⟨a.h, false, a.ok, a.ps ++ [(gd c, rb c)] ++ [(gd (cmb b c), rb (cmb b c))]⟩ := by
      rw [cmb_nc (s := cmb a c) hd, cmb_nc (s := a) hcc]
    rw [e0] at hI; rw [e1]
    have hinv := hI; rw [invF] at hinv
    have hip : ip ((gd a, rb a) :: (gd b, rb b) :: (gd c, rb c) :: qs lo R) = true := and_r hinv
    have hga : gd a = true := and_l (and_l hip)
    have hgb : gd b = true := and_r (and_l hip)
    cases hah : a.h
    · have hg : (a.ok && !a.ps.isEmpty && ip a.ps) = true := by
        have := hga; unfold gd at this; rw [hah] at this; exact this
      refine transfer lo R (s0 := ⟨.s, false, true, [(gd a, rb a), (gd b, rb b), (gd c, rb c)]⟩)
        (s1 := ⟨.s, false, a.ok, a.ps ++ [(gd c, rb c)] ++ [(gd (cmb b c), rb (cmb b c))]⟩) rfl ?_ ?_ ?_ ?_ hI
      · exact fun h => Hk.noConfusion h
      · exact (and_l (and_l hg)).symm
      · show false = (a.ps ++ [(gd c, rb c)] ++ [(gd (cmb b c), rb (cmb b c))]).isEmpty
        rw [isEmpty_snoc]
      · intro _
        refine ip_C0 _ _ _ _ _ _ hip ?_ (and_r hg) ?_ ?_
        · cases hp : a.ps.isEmpty
          · rfl
          · have := and_r (and_l hg); rw [hp] at this; cases this
        · intro h2
          have h2' : rb a = true := h2
          unfold rb at h2'; rw [hah] at h2'; exact and_r h2'
        · intro h3; exact gd_cmb hcc hgb h3
    · exact inv_triv lo R _ (.inl rfl)
    · unfold gd at hga; rw [hah] at hga; cases hga
    · exact inv_triv lo R _ (.inr rfl)
  -- open, open, closed: shape broken
  · have hb0 : (cmb (cmb (cmb sS a) b) c).ok = false := by rw [cmb_cl hcc, cmb_nc hbc, cmb_nc hac]; rfl
    rw [no_bad lo R rfl hb0] at hI; cases hI
  -- open, closed, open
  · have hb0 : (cmb (cmb (cmb sS a) b) c).ok = false := by rw [cmb_nc hcc, cmb_cl hbc, cmb_nc hac]; rfl
    rw [no_bad lo R rfl hb0] at hI; cases hI
  -- open, closed, closed
  · have hb0 : (cmb (cmb (cmb sS a) b) c).ok = false := by rw [cmb_cl hcc, cmb_cl hbc, cmb_nc hac]; rfl
    rw [no_bad lo R rfl hb0] at hI; cases hI
  -- closed, open, open: swap
  · obtain ⟨ao, aps, ah⟩ := ha hac
    have hd : (cmb b c).c = false := by rw [cmb_nc hcc]
    have e0 : cmb (cmb (cmb sS a) b) c = ⟨.s, false, true, [(gd b, rb b), (gd c, rb c)]⟩ := by
      rw [cmb_nc hcc, cmb_nc hbc, cmb_cl hac]; rfl
    have e1 : cmb (cmb a c) (cmb b c) =
        ⟨a.h, false, a.ok, a.ps ++ [(gd c, rb c)] ++ [(gd (cmb b c), rb (cmb b c))]⟩ := by
      rw [cmb_nc (s := cmb a c) hd, cmb_nc (s := a) hcc]
    rw [e0] at hI; rw [e1]
    have hinv := hI; rw [invF] at hinv
    have hip : ip ((gd b, rb b) :: (gd c, rb c) :: qs lo R) = true := and_r hinv
    obtain ⟨hgb, hgc⟩ := ip12 _ _ _ hip
    refine transfer lo R (s0 := ⟨.s, false, true, [(gd b, rb b), (gd c, rb c)]⟩)
      (s1 := ⟨a.h, false, a.ok, a.ps ++ [(gd c, rb c)] ++ [(gd (cmb b c), rb (cmb b c))]⟩) rfl ?_ ?_ ?_ ?_ hI
    · show a.h ≠ .hi; rcases ah with h | h <;> rw [h] <;> exact fun h => Hk.noConfusion h
    · exact ao.symm
    · show false = (a.ps ++ [(gd c, rb c)] ++ [(gd (cmb b c), rb (cmb b c))]).isEmpty
      rw [isEmpty_snoc]
    · intro _
      show ip (a.ps ++ [(gd c, rb c)] ++ [(gd (cmb b c), rb (cmb b c))] ++ qs lo R) = true
      rw [aps]
      exact ip_C1 _ _ _ _ hip (gd_cmb hcc hgb hgc) (fun h2 h3 => rb_cmb hcc h2 h3)
  -- closed, open, closed: shape broken
  · have hb0 : (cmb (cmb (cmb sS a) b) c).ok = false := by rw [cmb_cl hcc, cmb_nc hbc, cmb_cl hac]; rfl
    rw [no_bad lo R rfl hb0] at hI; cases hI
  -- closed, closed, open: duplicate
  · obtain ⟨ao, aps, ah⟩ := ha hac
    obtain ⟨bo, bps, bh⟩ := hb hbc
    have hd : (cmb b c).c = false := by rw [cmb_nc hcc]
    have e0 : cmb (cmb (cmb sS a) b) c = ⟨.s, false, true, [(gd c, rb c)]⟩ := by
      rw [cmb_nc hcc, cmb_cl hbc, cmb_cl hac]; rfl
    have e1 : cmb (cmb a c) (cmb b c) =
        ⟨a.h, false, a.ok, a.ps ++ [(gd c, rb c)] ++ [(gd (cmb b c), rb (cmb b c))]⟩ := by
      rw [cmb_nc (s := cmb a c) hd, cmb_nc (s := a) hcc]
    rw [e0] at hI; rw [e1]
    have hinv := hI; rw [invF] at hinv
    have hip : ip ((gd c, rb c) :: qs lo R) = true := and_r hinv
    have hgc := ip1 _ _ hip
    refine transfer lo R (s0 := ⟨.s, false, true, [(gd c, rb c)]⟩)
      (s1 := ⟨a.h, false, a.ok, a.ps ++ [(gd c, rb c)] ++ [(gd (cmb b c), rb (cmb b c))]⟩) rfl ?_ ?_ ?_ ?_ hI
    · show a.h ≠ .hi; rcases ah with h | h <;> rw [h] <;> exact fun h => Hk.noConfusion h
    · exact ao.symm
    · show false = (a.ps ++ [(gd c, rb c)] ++ [(gd (cmb b c), rb (cmb b c))]).isEmpty
      rw [isEmpty_snoc]
    · intro _
      show ip (a.ps ++ [(gd c, rb c)] ++ [(gd (cmb b c), rb (cmb b c))] ++ qs lo R) = true
      rw [aps]
      exact ip_C2 _ _ _ hip (gd_cmb_cl bo bps bh hcc hgc)
  -- closed, closed, closed
  · obtain ⟨ao, aps, ah⟩ := ha hac
    have hd : (cmb b c).c = true := by rw [cmb_cl hcc]; exact hbc
    have e0 : cmb (cmb (cmb sS a) b) c = ⟨.s, true, true, []⟩ := by
      rw [cmb_cl hcc, cmb_cl hbc, cmb_cl hac]; rfl
    have e1 : cmb (cmb a c) (cmb b c) = ⟨a.h, a.c, a.ok && a.ps.isEmpty && a.ps.isEmpty, a.ps⟩ := by
      rw [cmb_cl (s := cmb a c) hd, cmb_cl (s := a) hcc]
    rw [e0] at hI; rw [e1]
    refine transfer lo R (s0 := ⟨.s, true, true, []⟩)
      (s1 := ⟨a.h, a.c, a.ok && a.ps.isEmpty && a.ps.isEmpty, a.ps⟩) rfl ?_ ?_ ?_ ?_ hI
    · show a.h ≠ .hi; rcases ah with h | h <;> rw [h] <;> exact fun h => Hk.noConfusion h
    · show true = (a.ok && a.ps.isEmpty && a.ps.isEmpty); rw [ao, aps]; rfl
    · show true = a.ps.isEmpty; rw [aps]; rfl
    · intro h; show ip (a.ps ++ qs lo R) = true; rw [aps]; exact h

/-! ## Terms -/

theorem thd_S : ∀ {t : Tm}, thdS t = true → thd t = .S
  | .S, _ => rfl
  | .app f _, h => thd_S (t := f) h
  | .K, h => by cases h
  | .I, h => by cases h
  | .x _, h => by cases h

theorem ton_snoc : ∀ (l : List Tm) (h a : Tm), ton h (l ++ [a]) = .app (ton h l) a
  | [], _, _ => rfl
  | b :: l, h, a => ton_snoc l (.app h b) a

theorem ton_thd_targs : ∀ t : Tm, ton (thd t) (targs t) = t
  | .S => rfl
  | .K => rfl
  | .I => rfl
  | .x _ => rfl
  | .app f a => by
    show ton (thd f) (targs f ++ [a]) = .app f a
    rw [ton_snoc, ton_thd_targs f]

theorem tstep_ton : ∀ (R : List Tm) {f f' : Tm}, tstep f = some f' → tstep (ton f R) = some (ton f' R)
  | [], _, _, h => h
  | r :: R, f, f', h => tstep_ton R (f := .app f r) (f' := .app f' r) (by simp only [tstep, h])

theorem inv_step (lo : Nat → Bool) {t t' : Tm} (hI : invb (sm lo t) = true) (hs : thdS t = true)
    (h : tstep t = some t') : invb (sm lo t') = true := by
  have e : t = ton .S (targs t) := by
    have := ton_thd_targs t; rw [thd_S hs] at this; exact this.symm
  generalize targs t = l at e
  subst e
  match l, h, hI with
  | [], h, _ => cases h
  | [_], h, _ => cases h
  | [_, _], h, _ => cases h
  | i1 :: i2 :: i3 :: R, h, hI =>
    have h3 : tstep (ton .S (i1 :: i2 :: i3 :: R)) = some (ton i1 (i3 :: .app i2 i3 :: R)) :=
      tstep_ton R (f := .app (.app (.app .S i1) i2) i3) rfl
    rw [h3] at h
    cases h
    rw [sm_ton] at hI ⊢
    have cl : ∀ i : Tm, (sm lo i).c = true →
        (sm lo i).ok = true ∧ (sm lo i).ps = [] ∧ ((sm lo i).h = .s ∨ (sm lo i).h = .o) :=
      fun i hc => sm_closed lo i ((sm_c lo i).symm.trans hc)
    exact core lo (sm lo i1) (sm lo i2) (sm lo i3) R (cl i1) (cl i2) hI

theorem inv_run (lo : Nat → Bool) : ∀ (m : Nat) {t v : Tm}, invb (sm lo t) = true → trun m t = some v →
    invb (sm lo v) = true
  | 0, t, v, hI, h => by
    simp only [trun, Option.some.injEq] at h
    subst h; exact hI
  | m + 1, t, v, hI, h => by
    cases hs : thdS t with
    | false => simp [trun, hs] at h
    | true =>
      cases h1 : tstep t with
      | none => simp [trun, hs, h1] at h
      | some t₁ =>
        simp only [trun, hs, h1, if_true, Option.bind_some] at h
        exact inv_run lo m (inv_step lo hI hs h1) h

/-- The invariant forbids a high variable at the head. -/
theorem lo_of_inv (lo : Nat → Bool) {i : Nat} {u : List Tm} (h : invb (sm lo (ton (.x i) u)) = true) :
    lo i = true := by
  have e := sm_h lo (ton (.x i) u)
  rw [thd_ton] at e
  cases hl : lo i
  · have e' : (sm lo (ton (.x i) u)).h = .hi := by rw [e]; show (bif lo i then Hk.lo else Hk.hi) = .hi; rw [hl]; rfl
    unfold invb at h; rw [e'] at h; cases h
  · rfl

theorem fold_xs_ok (lo : Nat → Bool) : ∀ (k n : Nat) (s : Sm), (F lo s (xs n k)).ok = s.ok
  | 0, _, _ => rfl
  | k + 1, n, s => by
    show (F lo (cmb s (sm lo (.x n))) (xs (n + 1) k)).ok = _
    rw [fold_xs_ok lo k (n + 1)]
    show (s.ok && (!false || _)) = s.ok
    simp

theorem gd_x (lo : Nat → Bool) {n : Nat} (h : lo n = true) :
    gd (sm lo (.x n)) = true ∧ rb (sm lo (.x n)) = true := by
  simp [sm, gd, rb, h]

theorem ip_xs (lo : Nat → Bool) (n k : Nat) (h2 : lo n = true) (h3 : lo (n + 1) = true) :
    ip (qs lo (xs n k)) = true := by
  match k with
  | 0 => rfl
  | 1 =>
    show ip [(gd (sm lo (.x n)), rb (sm lo (.x n)))] = true
    exact (gd_x lo h2).1
  | k + 2 =>
    show ip ((gd (sm lo (.x n)), rb (sm lo (.x n))) :: (gd (sm lo (.x (n + 1))), rb (sm lo (.x (n + 1)))) ::
      qs lo (xs (n + 2) k)) = true
    obtain ⟨g1, r1⟩ := gd_x lo h2
    obtain ⟨g2, r2⟩ := gd_x lo h3
    rw [g1, r1, g2, r2]
    cases qs lo (xs (n + 2) k) with
    | nil => rfl
    | cons p _ => simp [ip]

theorem inv_init (lo : Nat → Bool) {t : Tm} (ht : vfree t = true) (n k : Nat) (h2 : lo n = true)
    (h3 : lo (n + 1) = true) : invb (sm lo (ton t (xs n k))) = true := by
  rw [sm_ton, invF]
  obtain ⟨o, p, hh⟩ := sm_closed lo t ht
  rcases hh with hh | hh
  · rw [hh]
    show ((F lo (sm lo t) (xs n k)).ok && ip ((sm lo t).ps ++ qs lo (xs n k))) = true
    rw [fold_xs_ok, o, p, List.nil_append, ip_xs lo n k h2 h3]; rfl
  · rw [hh]

/-! ## The theorem and the corollaries for `StallLaw` -/

/-- **FIRST ARRIVAL.**  A closed term (no variable; `S`, `K`, `I` allowed, `K` and `I` inert) applied to the variables
`x n, x (n + 1), …, x (n + k - 1)`: if the generic head run ends with a variable at the head, that variable is the
first or the second argument. -/
theorem first_arrival {t : Tm} (ht : vfree t = true) {n k m i : Nat} {u : List Tm}
    (h : trun m (ton t (xs n k)) = some (ton (.x i) u)) : i = n ∨ i = n + 1 := by
  let lo : Nat → Bool := fun j => decide (j = n) || decide (j = n + 1)
  have h2 : lo n = true := by
    show (decide (n = n) || decide (n = n + 1)) = true
    rw [decide_eq_true (rfl : n = n)]; rfl
  have h3 : lo (n + 1) = true := by
    show (decide (n + 1 = n) || decide (n + 1 = n + 1)) = true
    rw [decide_eq_true (rfl : n + 1 = n + 1), Bool.or_true]
  have hl : (decide (i = n) || decide (i = n + 1)) = true := lo_of_inv lo (inv_run lo m (inv_init lo ht n k h2 h3) h)
  cases hd : decide (i = n)
  · rw [hd] at hl; exact .inr (of_decide_eq_true hl)
  · exact .inl (of_decide_eq_true hd)

theorem vfree_cl : ∀ t : Term, vfree (cl t) = true
  | .S => rfl
  | .K => rfl
  | .I => rfl
  | .app f a => by
    show (vfree (cl f) && vfree (cl a)) = true
    rw [vfree_cl f, vfree_cl a]; rfl

/-- **For `StallLaw`.**  For EVERY bottom `B` and visitor `V` (any `Term`), the generic first arrival of
`gen B V k` (`B` on `[V, x 2, …, x (k + 1)]`) is entry 2 or entry 3. -/
theorem gen_first {B V : Term} {k m i : Nat} {u : List Tm}
    (h : trun m (gen B V k) = some (ton (.x i) u)) : i = 2 ∨ i = 3 :=
  first_arrival (t := cl (B ⬝ V)) (n := 2) (vfree_cl (B ⬝ V)) h

/-- No generic run of `gen B V k` ends with entry `j ≥ 4` at the head. -/
theorem gen_ge4 {B V : Term} {k m j : Nat} {u : List Tm} (hj : 4 ≤ j) :
    trun m (gen B V k) ≠ some (ton (.x j) u) := fun h => by
  rcases gen_first h with e | e <;> subst e <;> exact absurd hj (by decide)

/-- The hypotheses of `StallLaw.w45` are never satisfied: `w45` is vacuous. -/
theorem w45_vacuous {B V : Term} {k m : Nat} {u : List Tm} :
    trun m (gen B V k) ≠ some (ton (.x 4) u) ∧ trun m (gen B V k) ≠ some (ton (.x 5) u) :=
  ⟨gen_ge4 (by decide), gen_ge4 (by decide)⟩

/-- Entry 3 is attained (kernel `rfl`, one hand-built instance): `B = S (S S)`, `V = S S`, 5 steps. -/
theorem w3_witness :
    let g : Tm := .x 2
    let Q : Tm := .app (.app g (.app (.app .S .S) g)) (.x 3)
    trun 5 (gen (S ⬝ (S ⬝ S)) (S ⬝ S) 3) = some (ton (.x 3) [Q, .app (.app g (.x 3)) Q, .x 4]) := rfl

end FirstArrival
