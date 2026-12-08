import Ski.RaceRound
import Ski.NoLetter
import Ski.DoubleLetter
open Term HnfS

/-!
# A letter that is opened: a countdown to any base, a closed loop, a switch over any store, search and return, which codes can be written (UNIV-P4-FEEDBACK §114, §115)

Notes: `notes/UNIV-P4-FEEDBACK.md` §114, §115; `notes/checks/univ/fb137_open.py`, `fb138_reads.py`, `fb139_fullcode.py`.

**Setting.**  Plain head reduction; `Hd n t t'`: `n` head steps from `t` to `t'`; `on t r` is `t` applied to the list `r`.  `J e = S (S S e)`,
`l c N = J c (S N)`, `ls c b m` is `m` letters `l c` on `b`, `U A M = S (S M) A` (`RaceRound`).  `g = S (S (S S)) S` is the opener.  A half layer on `y` is
`S y w`; `Lay h y s` says that `y` is `s` under `h` half layers.  Parts written as variables are arbitrary terms.

* **OPEN** (`opens`): `g s t`, with `s = l c N`, leads in `11` steps to `c (S s) (S N (S s)) ⋯`.  `rest_acts`: the second entry on a visitor `x` is `N x (S s x) ⋯`
  after one step.  So it acts as `N`, but with a further entry `S s x` under the visitor.  A base that uses its second entry sees the difference (`layer_seen`).
  By hand: if `N` is a letter and the visitor is no tower, nothing below is ever used (`Invisible.core_dead`); in the loops here the visitors are `S y`, `y` no tower.
  `opens_lay`: if `s` is under `h` half layers, `11 + 2 h` steps, and the top entry is `S` on the layered term.
* **COUNTDOWN** (`countdown`): `g (ls c₀ b m) t` with `c₀ = S g`, `m ≥ 1`, has `b` at the head at step `14 m + 3`, with the top entry `S (S b (S ⋯))`.
  `countdown_data`: for `b = β D` this is `β D s ⋯`.
* **RESET** (`reset`): `H n (S G)` leads in `4 n - 2` steps to `g (ls c₀ G n) ⋯`, for `n ≥ 1`.
* **The loop** (`loop`): from `H n (S (H n))`, for `n ≥ 1` and every `k`, the state `H n (S (G n k)) ⋯` is reached at step `k (18 n + 1) + k (k - 1) / 2`, after `k n` reads.
  `G n k` is an explicit term, `H n` under `k` half layers (`G_lay`).  `cycle`: one cycle, `n` reads.  `size`: `28 n + 5` leaves; `pure_start`; `loop_endless`.
* **FLIP** (`flip`): `g (l cf N) t` with `cf = U (J c₀) g`: the codes `cf, c₀, cf, c₀, …` are read in turn, for every `N`; `cf` at the steps `11 + k (26 + k)`, so the gaps are
  `27 + 2 k` (`flip_gap`), and `c₀` is at the head `13` steps after `cf` (`flip_d`).  It is a closed loop if `N` and `t` are closed; `flip_closed`: a pure S-term with `27` leaves.
* **SEARCH** (`blank`, `mark`, `blanks`, `search`): the visitor `S z`, `z` any term that begins with a letter `J e₀`, passes a letter `J (S S)` in `9` steps and
  gets the code `d` of a letter `J d` to the head in `7`; the code has `S z` whole on top.
* **RETURN** (`return_wd`): with the code `d = ret α b`, the base `B` of the word `z`, of any letters `J e`, is at the head after `6 |z| + 6` steps with `l b z = J b (S z)`
  on top, so the old word is literally in the new letter.  `search_return`: both together.
  `self_search`: a word `z` that is searched by its own `S z`.  The result `B (l b z)` has the *kind* of the mark that was found, by the `b` in its code.
  The place of the mark is still in `z`, but is not read out.  The visitor is `S z`.
* **Codes descend** (`descend`): a closed *normal* code `c` is applied to unknowns.  After one or more steps, at any places in the term, every closed
  subterm is a proper subterm of `c`.  `descend_letter`: so a letter `J e M` with a closed `e`, on any `M`, has a proper subterm of `c` as its code `e`.
  For codes that are not normal both are false: `bad_writes`, and for letters `letter_fails` (a code with `7` leaves, one step inside the code) and `head_fails`,
  `he_new` (a term with `14` leaves, plain head steps; here `M` does not depend on the unknown, which is not used at all).
* **A code that holds the state** is not closed in the sense of `descend`, which puts no limit on it.  `writes_letter`: the normal term `w₀ S`, `15` leaves, on any `X`
  is at the letter `J (g X) ⋯` after `7` steps.  `open_new`: for `X = S s`, `s = l c N`, a letter `l (g (S s)) M` that is opened calls the *old* code `c`
  on the *new* state, at step `23`; the rest that `c` gets is the old `N`.  `open_nest`: the same for `d` codes one in the other, at step `11 + 12 d`.

**Reads.**  `Reads cs n t t'` is a run put together from four laws, and `cs` lists the codes that OPEN has brought to the head.  Equal terms are not reads: in every cycle
the writer passes through the term `S g`, which is also the code `c₀`, and this is no use of OPEN.  That every way to put a given run together from
the four laws has the same list is not claimed.

**What this is not.**  The loops are periodic by construction: `loop` reads the same `n` letters, which it has written itself, in every cycle, and FLIP alternates
for ever.  The number `k` is in the half layers of the base and changes only the number of steps.  No unbounded count is read, and nothing is
decided that depends on `k`.  SEARCH needs the visitor to begin with a letter, and RETURN is one way only: no tape machine is closed here.  In `descend` the
state is an unknown: a code that runs a part of the state is not covered, nor is a letter `J e M` whose code `e` holds a part of the state (`open_new`).  So `descend` does
not show that a machine of such letters must be periodic, and `open_nest` is a law for given terms: no machine is built from it here (`SelfWrite` has a loop).  Open here: a plain head run of a
code that is not normal to a letter `J e M`, with a new closed `e` and the unknown in `M`.  Nothing is said about universality.
-/

namespace OpenLetter
open S10 ParityReader ParityStack SteeredLoop RaceRound
open SelfCount (nm)

/-! ## The opener and half layers -/

/-- The opener. -/
def g : Term := S ⬝ (S ⬝ (S ⬝ S)) ⬝ S

theorem g_rule (y t : Term) : Hd 4 (g ⬝ y ⬝ t) (y ⬝ (S ⬝ y) ⬝ t ⬝ (S ⬝ y ⬝ (y ⬝ (S ⬝ y)) ⬝ t)) := .of_runH rfl
theorem half_rule (y w x : Term) : Hd 1 (S ⬝ y ⬝ w ⬝ x) (y ⬝ x ⬝ (w ⬝ x)) := .of_runH rfl

/-- `Lay h y s`: `y` is `s` under `h` half layers, `y = S (⋯ (S s w₁) ⋯) w_h`. -/
inductive Lay : Nat → Term → Term → Prop
  | zero (s : Term) : Lay 0 s s
  | succ {h : Nat} {y s : Term} (w : Term) : Lay h y s → Lay (h + 1) (S ⬝ y ⬝ w) s

/-- A term under `h` half layers acts as the term itself, after `h` steps. -/
theorem Lay.run {h : Nat} {y s : Term} (l : Lay h y s) (x : Term) : ∀ r, ∃ r', Hd h (on (y ⬝ x) r) (on (s ⬝ x) (r' ++ r)) := by
  induction l with
  | zero s => exact fun r => ⟨[], .refl _⟩
  | @succ h y s w _ ih =>
    intro r
    obtain ⟨r', h'⟩ := ih ((w ⬝ x) :: r)
    refine ⟨r' ++ [w ⬝ x], ?_⟩
    rw [List.append_assoc]
    exact (((half_rule y w x).apps r).trans h').cast (by omega)

/-! ## OPEN -/

/-- **OPEN**, all entries explicit: the code comes to the head, the top entry is `S s` with the whole letter `s = l c N`, the second is `S N (S s)`. -/
theorem opens (c N t : Term) : ∃ j x y, Hd 11 (g ⬝ l c N ⬝ t)
    (c ⬝ (S ⬝ l c N) ⬝ (S ⬝ N ⬝ (S ⬝ l c N)) ⬝ (S ⬝ N ⬝ j) ⬝ (c ⬝ j ⬝ (S ⬝ N ⬝ j)) ⬝ (S ⬝ N ⬝ (S ⬝ l c N) ⬝ j) ⬝ x ⬝ y) :=
  ⟨c ⬝ (S ⬝ l c N) ⬝ (S ⬝ N ⬝ (S ⬝ l c N)), _, _, .of_runH rfl⟩

/-- The second entry on `x` runs `N` on `x`, with the further entry `v x` below. -/
theorem rest_acts (N v x : Term) : Hd 1 (S ⬝ N ⬝ v ⬝ x) (N ⬝ x ⬝ (v ⬝ x)) := half_rule N v x

/-- The further entry can be seen: the base `S` on `S s, t, u, w` has `t` at the head at step `5`; under the half layer `S S a` it has `a` there, at step `6`. -/
theorem layer_seen (c N a t u w : Term) : (∃ x y z, Hd 5 (S ⬝ (S ⬝ l c N) ⬝ t ⬝ u ⬝ w) (t ⬝ u ⬝ x ⬝ y ⬝ z ⬝ w)) ∧
    ∃ x y z, Hd 6 (S ⬝ S ⬝ a ⬝ (S ⬝ l c N) ⬝ t ⬝ u ⬝ w) (a ⬝ (S ⬝ l c N) ⬝ t ⬝ x ⬝ y ⬝ z ⬝ u ⬝ w) := ⟨⟨_, _, _, .of_runH rfl⟩, _, _, _, .of_runH rfl⟩

/-- **OPEN under `h` half layers.** -/
theorem opens_lay {h : Nat} {y c N : Term} (l : Lay h y (l c N)) (t : Term) (r : List Term) : ∃ r',
    Hd (11 + 2 * h) (on (g ⬝ y ⬝ t) r) (on (c ⬝ (S ⬝ y) ⬝ (S ⬝ N ⬝ (S ⬝ y))) r') := by
  have h1 := (g_rule y t).apps r
  obtain ⟨r₁, h2⟩ := l.run (S ⬝ y) (t :: (S ⬝ y ⬝ (y ⬝ (S ⬝ y)) ⬝ t) :: r)
  have h3 := (l_rule c N (S ⬝ y)).apps (r₁ ++ t :: (S ⬝ y ⬝ (y ⬝ (S ⬝ y)) ⬝ t) :: r)
  have h4 := (half_rule y (S ⬝ N ⬝ (S ⬝ y)) (c ⬝ (S ⬝ y) ⬝ (S ⬝ N ⬝ (S ⬝ y)))).apps (r₁ ++ t :: (S ⬝ y ⬝ (y ⬝ (S ⬝ y)) ⬝ t) :: r)
  obtain ⟨r₂, h5⟩ := l.run (c ⬝ (S ⬝ y) ⬝ (S ⬝ N ⬝ (S ⬝ y))) ((S ⬝ N ⬝ (S ⬝ y) ⬝ (c ⬝ (S ⬝ y) ⬝ (S ⬝ N ⬝ (S ⬝ y)))) ::
    (r₁ ++ t :: (S ⬝ y ⬝ (y ⬝ (S ⬝ y)) ⬝ t) :: r))
  have h6 := (l_rule c N (c ⬝ (S ⬝ y) ⬝ (S ⬝ N ⬝ (S ⬝ y)))).apps (r₂ ++ (S ⬝ N ⬝ (S ⬝ y) ⬝ (c ⬝ (S ⬝ y) ⬝ (S ⬝ N ⬝ (S ⬝ y)))) ::
    (r₁ ++ t :: (S ⬝ y ⬝ (y ⬝ (S ⬝ y)) ⬝ t) :: r))
  exact ⟨_ :: _ :: _, (((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).cast (by omega)⟩

/-- The opener on a term `b` under `h` half layers: `b` comes to the head. -/
theorem home_lay {h : Nat} {y b : Term} (l : Lay h y b) (t : Term) (r : List Term) : ∃ r',
    Hd (4 + h) (on (g ⬝ y ⬝ t) r) (on (b ⬝ (S ⬝ y)) r') := by
  obtain ⟨r₁, h2⟩ := l.run (S ⬝ y) (t :: (S ⬝ y ⬝ (y ⬝ (S ⬝ y)) ⬝ t) :: r)
  exact ⟨_, ((g_rule y t).apps r).trans h2⟩

/-! ## Runs with their reads -/

/-- Runs put together from four laws, with the list of the codes read.  Only a use of OPEN is a read.  In `home` the term `b` under
the layers is itself no letter; the whole term `y` may be one (`letter_goes_home`), and then the trace stops inside an OPEN and does not list it. -/
inductive Reads : List Term → Nat → Term → Term → Prop
  | refl (t : Term) : Reads [] 0 t t
  | put {cs : List Term} {n : Nat} {A M x t' : Term} {r : List Term} :
      Reads cs n (on (M ⬝ (A ⬝ x) ⬝ (x ⬝ (A ⬝ x))) r) t' → Reads cs (n + 2) (on (U A M ⬝ x) r) t'
  | code {cs : List Term} {n : Nat} {v G t' : Term} {r : List Term} :
      Reads cs n (on (g ⬝ G ⬝ (v ⬝ G)) r) t' → Reads cs (n + 1) (on (S ⬝ g ⬝ v ⬝ G) r) t'
  | read {cs : List Term} {n h : Nat} {y c N t t' : Term} {r r' : List Term} : Lay h y (l c N) →
      Hd (11 + 2 * h) (on (g ⬝ y ⬝ t) r) (on (c ⬝ (S ⬝ y) ⬝ (S ⬝ N ⬝ (S ⬝ y))) r') →
      Reads cs n (on (c ⬝ (S ⬝ y) ⬝ (S ⬝ N ⬝ (S ⬝ y))) r') t' → Reads (c :: cs) (n + (11 + 2 * h)) (on (g ⬝ y ⬝ t) r) t'
  | home {cs : List Term} {n h : Nat} {y b t t' : Term} {r r' : List Term} : Lay h y b → (∀ c N, b ≠ l c N) →
      Hd (4 + h) (on (g ⬝ y ⬝ t) r) (on (b ⬝ (S ⬝ y)) r') →
      Reads cs n (on (b ⬝ (S ⬝ y)) r') t' → Reads cs (n + (4 + h)) (on (g ⬝ y ⬝ t) r) t'

theorem Reads.hd {cs : List Term} {n : Nat} {t t' : Term} (h : Reads cs n t t') : Hd n t t' := by
  induction h with
  | refl t => exact .refl t
  | put _ ih => exact (((U_rule _ _ _).apps _).trans ih).cast (Nat.add_comm ..)
  | code _ ih => exact (((half_rule g _ _).apps _).trans ih).cast (Nat.add_comm ..)
  | read _ h _ ih => exact (h.trans ih).cast (Nat.add_comm ..)
  | home _ _ h _ ih => exact (h.trans ih).cast (Nat.add_comm ..)

theorem Reads.cast {cs cs' : List Term} {n n' : Nat} {t t' : Term} (h : Reads cs n t t') (hc : cs = cs') (hn : n = n') :
    Reads cs' n' t t' := hc ▸ hn ▸ h

theorem Reads.trans {cs cs' : List Term} {n n' : Nat} {t t' t'' : Term} (h : Reads cs n t t') (h' : Reads cs' n' t' t'') :
    Reads (cs ++ cs') (n' + n) t t'' := by
  induction h with
  | refl t => exact h'
  | put _ ih => exact .put (ih h')
  | code _ ih => exact .code (ih h')
  | read l h _ ih => exact (Reads.read l h (ih h')).cast rfl (Nat.add_assoc ..)
  | home l hb h _ ih => exact (Reads.home l hb h (ih h')).cast rfl (Nat.add_assoc ..)

theorem Reads.one {h : Nat} {y c N : Term} (l : Lay h y (l c N)) (t : Term) (r : List Term) : ∃ r',
    Reads [c] (11 + 2 * h) (on (g ⬝ y ⬝ t) r) (on (c ⬝ (S ⬝ y) ⬝ (S ⬝ N ⬝ (S ⬝ y))) r') := by
  obtain ⟨r', h'⟩ := opens_lay l t r
  exact ⟨r', (Reads.read l h' (.refl _)).cast rfl (Nat.zero_add _)⟩

/-- A letter `l c N` is also the term `S S c` under one half layer, so `home` applies to it: `5` steps into its OPEN, with nothing listed. -/
theorem letter_goes_home (c N t : Term) : ∃ r', Reads [] 5 (g ⬝ l c N ⬝ t) (on (S ⬝ S ⬝ c ⬝ (S ⬝ l c N)) r') := by
  obtain ⟨r', h⟩ := home_lay (h := 1) (y := l c N) (b := S ⬝ S ⬝ c) (.succ _ (.zero _)) t []
  exact ⟨r', Reads.home (r := []) (.succ _ (.zero _)) (by intro c' N' h; simp [l, J] at h) h (.refl _)⟩

/-! ## COUNTDOWN -/

/-- The code of the countdown. -/
def c₀ : Term := S ⬝ g

/-- The term opened last, when `m + 1` letters on `b` are counted down from `y`. -/
def last (b : Term) : Nat → Term → Term
  | 0, y => y
  | m + 1, y => last b m (S ⬝ ls c₀ b (m + 1) ⬝ (S ⬝ y))

/-- All `m + 1` letters are read; what is left is the opener on the base under one half layer. -/
theorem count_reads (b : Term) : ∀ (m h : Nat) (y t : Term) (r : List Term), Lay h y (ls c₀ b (m + 1)) → ∃ t' r',
    Reads (List.replicate (m + 1) c₀) (14 * m + 12 + 2 * h) (on (g ⬝ y ⬝ t) r) (on (g ⬝ (S ⬝ b ⬝ (S ⬝ last b m y)) ⬝ t') r')
  | 0, h, y, t, r, l => by
    obtain ⟨r', h'⟩ := Reads.one l t r
    exact ⟨_, r', (h'.trans (.code (.refl _))).cast rfl (by omega)⟩
  | m + 1, h, y, t, r, l => by
    obtain ⟨r₁, h1⟩ := Reads.one l t r
    obtain ⟨t', r', h2⟩ := count_reads b m 1 (S ⬝ ls c₀ b (m + 1) ⬝ (S ⬝ y)) (S ⬝ y ⬝ (S ⬝ ls c₀ b (m + 1) ⬝ (S ⬝ y))) r₁ (.succ _ (.zero _))
    exact ⟨t', r', (h1.trans (.code h2)).cast rfl (by omega)⟩

/-- **COUNTDOWN**, for every `m ≥ 1` and every base `b`. -/
theorem countdown (b t : Term) {m : Nat} (hm : 1 ≤ m) (r : List Term) : ∃ r',
    Hd (14 * m + 3) (on (g ⬝ ls c₀ b m ⬝ t) r) (on (b ⬝ (S ⬝ (S ⬝ b ⬝ (S ⬝ last b (m - 1) (ls c₀ b m))))) r') := by
  obtain ⟨i, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by omega⟩
  obtain ⟨t', r₁, h1⟩ := count_reads b i 0 _ t r (.zero _)
  obtain ⟨r', h2⟩ := home_lay (.succ (S ⬝ last b i (ls c₀ b (i + 1))) (.zero b)) t' r₁
  exact ⟨r', (h1.hd.trans h2).cast (by omega)⟩

/-- With the base `β D`, the data `D` come out whole, as the first argument of `β`. -/
theorem countdown_data (β D t : Term) {m : Nat} (hm : 1 ≤ m) (r : List Term) : ∃ s r',
    Hd (14 * m + 3) (on (g ⬝ ls c₀ (β ⬝ D) m ⬝ t) r) (on (β ⬝ D ⬝ s) r') :=
  let ⟨r', h⟩ := countdown (β ⬝ D) t hm r
  ⟨_, r', h⟩

/-! ## RESET -/

/-- The writer of `m` letters, as a run with no read; an entry below stays. -/
theorem write_reads (B : Term) : ∀ (m : Nat) (x t : Term) (r : List Term), ∃ t' r',
    Reads [] (4 * m) (on (wr c₀ B m ⬝ x ⬝ t) r) (on (B ⬝ ls c₀ x m ⬝ t') r')
  | 0, _, t, r => ⟨t, r, .refl _⟩
  | m + 1, x, t, r => by
    obtain ⟨t', r', h⟩ := write_reads B m (l c₀ x) (S ⬝ x ⬝ (J c₀ ⬝ (S ⬝ x))) ((x ⬝ (S ⬝ x)) :: t :: r)
    rw [ls_shift] at h
    exact ⟨t', r', Reads.put (r := t :: r) (Reads.put (r := (x ⬝ (S ⬝ x)) :: t :: r) h)⟩

/-- The program `H` of the loop with `n` letters (`n ≥ 1`). -/
def H (n : Nat) : Term := U (J c₀) (wr c₀ g (n - 1))

theorem reset_reads {n : Nat} (hn : 1 ≤ n) (G : Term) (r : List Term) : ∃ t r',
    Reads [] (4 * n - 2) (on (H n ⬝ (S ⬝ G)) r) (on (g ⬝ ls c₀ G n ⬝ t) r') := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨t, r', h⟩ := write_reads g m (l c₀ G) (S ⬝ G ⬝ (J c₀ ⬝ (S ⬝ G))) r
  rw [ls_shift] at h
  exact ⟨t, r', (Reads.put h).cast rfl (by omega)⟩

/-- **RESET**, for every `n ≥ 1` and every `G`. -/
theorem reset {n : Nat} (hn : 1 ≤ n) (G : Term) (r : List Term) : ∃ t r',
    Hd (4 * n - 2) (on (H n ⬝ (S ⬝ G)) r) (on (g ⬝ ls c₀ G n ⬝ t) r') :=
  let ⟨t, r', h⟩ := reset_reads hn G r
  ⟨t, r', h.hd⟩

/-! ## The closed loop -/

/-- The base in cycle `k`: `H` under `k` half layers. -/
def G (n : Nat) : Nat → Term
  | 0 => H n
  | k + 1 => S ⬝ G n k ⬝ (S ⬝ last (G n k) (n - 1) (ls c₀ (G n k) n))

theorem G_lay (n : Nat) : ∀ k, Lay k (G n k) (H n)
  | 0 => .zero _
  | k + 1 => .succ _ (G_lay n k)

/-- `H` is no letter. -/
theorem H_ne (n : Nat) (c N : Term) : H n ≠ l c N := by
  intro h
  simp only [H, U, l, J, Term.app.injEq] at h
  exact nomatch h.1.2.1

/-- **One cycle**: exactly `n` reads. -/
theorem cycle {n : Nat} (hn : 1 ≤ n) (k : Nat) (r : List Term) : ∃ r',
    Reads (List.replicate n c₀) (18 * n + 1 + k) (on (H n ⬝ (S ⬝ G n k)) r) (on (H n ⬝ (S ⬝ G n (k + 1))) r') := by
  obtain ⟨t, r₁, h1⟩ := reset_reads hn (G n k) r
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨t', r₂, h2⟩ := count_reads (G (m + 1) k) m 0 _ t r₁ (.zero _)
  obtain ⟨r', h3⟩ := home_lay (G_lay (m + 1) (k + 1)) t' r₂
  exact ⟨r', ((h1.trans h2).trans (.home (G_lay (m + 1) (k + 1)) (H_ne _) h3 (.refl _))).cast
    (List.append_nil _) (by omega)⟩

theorem tri (k : Nat) : (k + 1) * (k + 1 - 1) / 2 = k * (k - 1) / 2 + k := by
  have e : (k + 1) * (k + 1 - 1) = k * (k - 1) + k * 2 := by
    cases k with
    | zero => rfl
    | succ j =>
      show (j + 1 + 1) * (j + 1) = (j + 1) * j + (j + 1) * 2
      rw [← Nat.mul_add, Nat.mul_comm]
  rw [e, Nat.add_mul_div_right _ _ (by decide)]

/-- **The loop** from `H (S H)`: cycle `k` begins at step `k (18 n + 1) + k (k - 1) / 2`, after exactly `k n` reads. -/
theorem loop {n : Nat} (hn : 1 ≤ n) : ∀ k : Nat, ∃ r,
    Reads (List.replicate (k * n) c₀) (k * (18 * n + 1) + k * (k - 1) / 2) (H n ⬝ (S ⬝ H n)) (on (H n ⬝ (S ⬝ G n k)) r)
  | 0 => ⟨[], (Reads.refl _).cast (by rw [Nat.zero_mul]; rfl) (by rw [Nat.zero_mul, Nat.zero_mul])⟩
  | k + 1 => by
    obtain ⟨r, h1⟩ := loop hn k
    obtain ⟨r', h2⟩ := cycle hn k r
    refine ⟨r', (h1.trans h2).cast ?_ ?_⟩
    · rw [List.replicate_append_replicate, Nat.succ_mul]
    · rw [tri, Nat.add_mul k 1, Nat.one_mul]; omega

theorem loop_endless {n : Nat} (hn : 1 ≤ n) : Race.Endless (H n ⬝ (S ⬝ H n)) := by
  intro j
  obtain ⟨r, h⟩ := loop hn (j + 1)
  refine h.hd.iter.2 j (Nat.lt_of_lt_of_le (Nat.lt_succ_self j) (Nat.le_trans (Nat.le_mul_of_pos_right _ ?_) (Nat.le_add_right _ _)))
  omega

theorem sz_wr : ∀ m, TransferLoop.sz (wr c₀ g m) = 14 * m + 5
  | 0 => rfl
  | m + 1 => by
    have h := sz_wr m
    show 1 + (1 + (1 + (1 + TransferLoop.sz (wr c₀ g m)) + 9)) + 1 = _
    omega

/-- The start has `28 n + 5` leaves. -/
theorem size {n : Nat} (hn : 1 ≤ n) : TransferLoop.sz (H n ⬝ (S ⬝ H n)) = 28 * n + 5 := by
  have h := sz_wr (n - 1)
  show (1 + (1 + TransferLoop.sz (wr c₀ g (n - 1))) + 9) + (1 + (1 + (1 + TransferLoop.sz (wr c₀ g (n - 1))) + 9)) = _
  omega

theorem pure_g : PureS g := .app (.app .S (.app .S (.app .S .S))) .S
theorem pure_J : PureS (J c₀) := .app .S (.app (.app .S .S) (.app .S pure_g))

theorem pure_wr : ∀ m, PureS (wr c₀ g m)
  | 0 => pure_g
  | m + 1 => .app (.app .S (.app .S (.app (.app .S (.app .S (pure_wr m))) pure_J))) .S

/-- The start is a pure S-term. -/
theorem pure_start (n : Nat) : PureS (H n ⬝ (S ⬝ H n)) :=
  have h : PureS (H n) := .app (.app .S (.app .S (pure_wr (n - 1)))) pure_J
  .app h (.app .S h)

/-! ## FLIP -/

/-- The code that writes a letter `c₀` and opens it. -/
def cf : Term := U (J c₀) g

/-- The term opened before the `k`-th arrival of `cf`: the letter `l cf N` under `k` half layers. -/
def Y (N : Term) : Nat → Term
  | 0 => l cf N
  | k + 1 => S ⬝ Y N k ⬝ (S ⬝ l c₀ (Y N k))

theorem Y_lay (N : Term) : ∀ k, Lay k (Y N k) (l cf N)
  | 0 => .zero _
  | k + 1 => .succ _ (Y_lay N k)

/-- From `cf` to `c₀`, in `13` steps. -/
theorem flip_d (y w : Term) (r : List Term) : ∃ r',
    Reads [c₀] 13 (on (cf ⬝ (S ⬝ y) ⬝ w) r) (on (c₀ ⬝ (S ⬝ l c₀ y) ⬝ (S ⬝ y ⬝ (S ⬝ l c₀ y))) r') := by
  obtain ⟨r', h⟩ := Reads.one (.zero (l c₀ y)) (S ⬝ y ⬝ (J c₀ ⬝ (S ⬝ y))) (w :: r)
  exact ⟨r', Reads.put (r := w :: r) h⟩

/-- From `c₀` back to `cf`, in `14 + 2 k` steps. -/
theorem flip_c (N : Term) (k : Nat) (r : List Term) : ∃ r',
    Reads [cf] (14 + 2 * k) (on (c₀ ⬝ (S ⬝ l c₀ (Y N k)) ⬝ Y N (k + 1)) r) (on (cf ⬝ (S ⬝ Y N (k + 1)) ⬝ (S ⬝ N ⬝ (S ⬝ Y N (k + 1)))) r') := by
  obtain ⟨r', h⟩ := Reads.one (Y_lay N (k + 1)) (S ⬝ l c₀ (Y N k) ⬝ Y N (k + 1)) r
  exact ⟨r', (Reads.code h).cast rfl (by omega)⟩

/-- The gap number `k` between two arrivals of `cf` is `27 + 2 k`, with `c₀` read in between. -/
theorem flip_gap (N : Term) (k : Nat) (r : List Term) : ∃ r', Reads [c₀, cf] (27 + 2 * k)
    (on (cf ⬝ (S ⬝ Y N k) ⬝ (S ⬝ N ⬝ (S ⬝ Y N k))) r) (on (cf ⬝ (S ⬝ Y N (k + 1)) ⬝ (S ⬝ N ⬝ (S ⬝ Y N (k + 1)))) r') := by
  obtain ⟨r₁, h1⟩ := flip_d (Y N k) (S ⬝ N ⬝ (S ⬝ Y N k)) r
  obtain ⟨r', h2⟩ := flip_c N k r₁
  exact ⟨r', (h1.trans h2).cast rfl (by omega)⟩

/-- The codes read up to the `k`-th return of `cf`: `cf, c₀, cf, c₀, …, cf`. -/
def alt : Nat → List Term
  | 0 => [cf]
  | k + 1 => alt k ++ [c₀, cf]

/-- **FLIP**: the arrivals of `cf` at the steps `11 + k (26 + k)`. -/
theorem flip (N t : Term) (r : List Term) : ∀ k : Nat, ∃ r', Reads (alt k) (11 + k * (26 + k)) (on (g ⬝ l cf N ⬝ t) r)
    (on (cf ⬝ (S ⬝ Y N k) ⬝ (S ⬝ N ⬝ (S ⬝ Y N k))) r')
  | 0 => by
    obtain ⟨r', h⟩ := Reads.one (.zero (l cf N)) t r
    exact ⟨r', h.cast rfl (by rw [Nat.zero_mul])⟩
  | k + 1 => by
    obtain ⟨r₁, h1⟩ := flip N t r k
    obtain ⟨r', h2⟩ := flip_gap N k r₁
    refine ⟨r', (h1.trans h2).cast rfl ?_⟩
    rw [show 26 + (k + 1) = (26 + k) + 1 by omega, Nat.add_mul k 1, Nat.one_mul, Nat.mul_add k (26 + k) 1]
    omega

/-- FLIP runs for ever. -/
theorem flip_endless (N t : Term) (r : List Term) : Race.Endless (on (g ⬝ l cf N ⬝ t) r) := by
  intro j
  obtain ⟨r', h⟩ := flip N t r (j + 1)
  refine h.hd.iter.2 j (Nat.lt_of_lt_of_le (Nat.lt_succ_self j) (Nat.le_trans (Nat.le_mul_of_pos_right _ ?_) (Nat.le_add_left _ _)))
  omega

/-- **A closed instance**: a pure S-term with `27` leaves that reads `cf, c₀, cf, c₀, …` for ever. -/
theorem flip_closed : PureS (g ⬝ l cf S ⬝ S) ∧ TransferLoop.sz (g ⬝ l cf S ⬝ S) = 27 ∧ Race.Endless (g ⬝ l cf S ⬝ S) ∧
    ∀ k : Nat, ∃ r', Reads (alt k) (11 + k * (26 + k)) (g ⬝ l cf S ⬝ S) (on (cf ⬝ (S ⬝ Y S k) ⬝ (S ⬝ S ⬝ (S ⬝ Y S k))) r') :=
  ⟨.app (.app pure_g (.app (.app .S (.app (.app .S .S) (.app (.app .S (.app .S pure_g)) pure_J))) (.app .S .S))) .S, rfl,
    flip_endless S S [], flip S S []⟩

/-! ## SEARCH and RETURN -/

/-- The word with the codes `es` on the base `B`: plain letters `J e`. -/
def wd (B : Term) : List Term → Term
  | [] => B
  | e :: es => J e ⬝ wd B es

/-- **Blank.**  The visitor is `S z`, where `z` is any term that begins with a letter. -/
theorem blank (N e₀ z' : Term) (r : List Term) : ∃ r',
    Hd 9 (on (J (S ⬝ S) ⬝ N ⬝ (S ⬝ (J e₀ ⬝ z'))) r) (on (N ⬝ (S ⬝ (J e₀ ⬝ z'))) r') := by
  have h : ∃ x y w u, Hd 9 (J (S ⬝ S) ⬝ N ⬝ (S ⬝ (J e₀ ⬝ z'))) (N ⬝ (S ⬝ (J e₀ ⬝ z')) ⬝ x ⬝ y ⬝ w ⬝ u) := ⟨_, _, _, _, .of_runH rfl⟩
  obtain ⟨x, y, w, u, h⟩ := h
  exact ⟨x :: y :: w :: u :: r, h.apps r⟩

/-- **Mark.**  Its code `d` comes to the head, with the visitor whole on top and the rest of the word on the visitor second. -/
theorem mark (d N e₀ z' : Term) (r : List Term) : ∃ r',
    Hd 7 (on (J d ⬝ N ⬝ (S ⬝ (J e₀ ⬝ z'))) r) (on (d ⬝ (S ⬝ (J e₀ ⬝ z')) ⬝ (N ⬝ (S ⬝ (J e₀ ⬝ z')))) r') := by
  have h : ∃ x y w, Hd 7 (J d ⬝ N ⬝ (S ⬝ (J e₀ ⬝ z'))) (d ⬝ (S ⬝ (J e₀ ⬝ z')) ⬝ (N ⬝ (S ⬝ (J e₀ ⬝ z'))) ⬝ x ⬝ y ⬝ w) :=
    ⟨_, _, _, .of_runH rfl⟩
  obtain ⟨x, y, w, h⟩ := h
  exact ⟨x :: y :: w :: r, h.apps r⟩

/-- Blanks down to the base. -/
theorem blanks (b e₀ z' : Term) : ∀ (i : Nat) (r : List Term), ∃ r',
    Hd (9 * i) (on (nm (S ⬝ S) b i ⬝ (S ⬝ (J e₀ ⬝ z'))) r) (on (b ⬝ (S ⬝ (J e₀ ⬝ z'))) r')
  | 0, r => ⟨r, .refl _⟩
  | i + 1, r => by
    obtain ⟨r₁, h1⟩ := blank (nm (S ⬝ S) b i) e₀ z' r
    obtain ⟨r', h2⟩ := blanks b e₀ z' i r₁
    exact ⟨r', (h1.trans h2).cast (by omega)⟩

/-- **SEARCH**: the first mark, after `i` blanks. -/
theorem search (d N e₀ z' : Term) (i : Nat) (r : List Term) : ∃ r', Hd (9 * i + 7)
    (on (nm (S ⬝ S) (J d ⬝ N) i ⬝ (S ⬝ (J e₀ ⬝ z'))) r) (on (d ⬝ (S ⬝ (J e₀ ⬝ z')) ⬝ (N ⬝ (S ⬝ (J e₀ ⬝ z')))) r') := by
  obtain ⟨r₁, h1⟩ := blanks (J d ⬝ N) e₀ z' i r
  obtain ⟨r', h2⟩ := mark d N e₀ z' r₁
  exact ⟨r', h1.trans h2⟩

/-- A visitor that is itself a letter goes through a word with any codes. -/
theorem pass_wd (B e D : Term) : ∀ (es : List Term) (r : List Term), ∃ r',
    Hd (6 * es.length) (on (wd B es ⬝ (J e ⬝ D)) r) (on (B ⬝ (J e ⬝ D)) r')
  | [], r => ⟨r, .refl _⟩
  | e' :: es, r => by
    have h : ∃ x y w, Hd 6 (J e' ⬝ wd B es ⬝ (J e ⬝ D)) (wd B es ⬝ (J e ⬝ D) ⬝ x ⬝ y ⬝ w) := ⟨_, _, _, .of_runH rfl⟩
    obtain ⟨x, y, w, h⟩ := h
    obtain ⟨r', h'⟩ := pass_wd B e D es (x :: y :: w :: r)
    exact ⟨r', ((h.apps r).trans h').cast (by rw [List.length_cons]; omega)⟩

/-- The code that goes back. -/
def ret (α b : Term) : Term := S ⬝ (DoubleLetter.P ⬝ α) ⬝ J b

/-- The turn: `z` runs on `l b z`. -/
theorem ret_turn (α b z : Term) (r : List Term) : ∃ r', Hd 6 (on (ret α b ⬝ (S ⬝ z)) r) (on (z ⬝ l b z) r') := by
  have h : ∃ x y, Hd 6 (ret α b ⬝ (S ⬝ z)) (z ⬝ l b z ⬝ x ⬝ y) := ⟨_, _, .of_runH rfl⟩
  obtain ⟨x, y, h⟩ := h
  exact ⟨x :: y :: r, h.apps r⟩

/-- **RETURN**: the base of the word `z` gets `l b z`, with `z` whole in it. -/
theorem return_wd (α b B : Term) (es r : List Term) : ∃ r',
    Hd (6 * es.length + 6) (on (ret α b ⬝ (S ⬝ wd B es)) r) (on (B ⬝ l b (wd B es)) r') := by
  obtain ⟨r₁, h1⟩ := ret_turn α b (wd B es) r
  obtain ⟨r', h2⟩ := pass_wd B b (S ⬝ wd B es) es r₁
  exact ⟨r', (h1.trans h2).cast (by omega)⟩

/-- **SEARCH and RETURN together.** -/
theorem search_return (α b B N e₀ : Term) (es : List Term) (i : Nat) (r : List Term) : ∃ r',
    Hd (9 * i + 6 * es.length + 19) (on (nm (S ⬝ S) (J (ret α b) ⬝ N) i ⬝ (S ⬝ wd B (e₀ :: es))) r) (on (B ⬝ l b (wd B (e₀ :: es))) r') := by
  obtain ⟨r₁, h1⟩ := search (ret α b) N e₀ (wd B es) i r
  obtain ⟨r', h2⟩ := return_wd α b B (e₀ :: es) ((N ⬝ (S ⬝ wd B (e₀ :: es))) :: r₁)
  exact ⟨r', (h1.trans h2).cast (by rw [List.length_cons]; omega)⟩

theorem wd_blanks (B d : Term) (es : List Term) : ∀ i, wd B (List.replicate i (S ⬝ S) ++ d :: es) = nm (S ⬝ S) (J d ⬝ wd B es) i
  | 0 => rfl
  | i + 1 => congrArg (J (S ⬝ S) ⬝ ·) (wd_blanks B d es i)

/-- **A word that searches itself**: `i` blanks, the mark `ret α b`, then any letters `es`.  Its base gets `l b z` with the whole word `z`. -/
theorem self_search (α b B : Term) (es : List Term) (i : Nat) (r : List Term) : ∃ r',
    Hd (15 * i + 6 * es.length + 19) (on (wd B (List.replicate i (S ⬝ S) ++ ret α b :: es) ⬝ (S ⬝ wd B (List.replicate i (S ⬝ S) ++ ret α b :: es))) r)
      (on (B ⬝ l b (wd B (List.replicate i (S ⬝ S) ++ ret α b :: es))) r') := by
  cases i with
  | zero =>
    obtain ⟨r', h⟩ := search_return α b B (wd B es) (ret α b) es 0 r
    exact ⟨r', h.cast (by omega)⟩
  | succ i =>
    obtain ⟨r', h⟩ := search_return α b B (wd B es) (S ⬝ S) (List.replicate i (S ⬝ S) ++ ret α b :: es) (i + 1) r
    rw [← wd_blanks] at h
    exact ⟨r', h.cast (by simp only [List.length_append, List.length_replicate, List.length_cons]; omega)⟩

/-! ## A code that holds the state -/

/-- A writer of a letter whose code holds the visitor. -/
def w₀ (B : Term) : Term := U g (U (S ⬝ S) (U S B))

theorem writes (B X : Term) : ∃ x y z, Hd 6 (w₀ B ⬝ X) (B ⬝ J (g ⬝ X) ⬝ x ⬝ y ⬝ z) := ⟨_, _, _, .of_runH rfl⟩

/-- `w₀ S` on any `X` gets to the letter `J (g X) M`. -/
theorem writes_letter (X : Term) : ∃ M x y, Hd 7 (w₀ S ⬝ X) (J (g ⬝ X) ⬝ M ⬝ x ⬝ y) := ⟨_, _, _, .of_runH rfl⟩

theorem w₀_size : TransferLoop.sz (w₀ S) = 15 := rfl

/-- The code `g (S s)`, `s = l c N`, on the state `S s'`, `s' = l c' M`, calls `c` on `S s'`, with the rest of `s`. -/
theorem acts_as_old (c N c' M G : Term) (r : List Term) : ∃ r',
    Hd 12 (on (g ⬝ (S ⬝ l c N) ⬝ (S ⬝ l c' M) ⬝ G) r) (on (c ⬝ (S ⬝ l c' M) ⬝ (S ⬝ N ⬝ (S ⬝ l c' M))) r') := by
  have h : ∃ x₁ x₂ x₃ x₄ x₅ x₆, Hd 12 (g ⬝ (S ⬝ l c N) ⬝ (S ⬝ l c' M) ⬝ G)
      (c ⬝ (S ⬝ l c' M) ⬝ (S ⬝ N ⬝ (S ⬝ l c' M)) ⬝ x₁ ⬝ x₂ ⬝ x₃ ⬝ x₄ ⬝ x₅ ⬝ x₆) := ⟨_, _, _, _, _, _, .of_runH rfl⟩
  obtain ⟨x₁, x₂, x₃, x₄, x₅, x₆, h⟩ := h
  exact ⟨x₁ :: x₂ :: x₃ :: x₄ :: x₅ :: x₆ :: r, h.apps r⟩

/-- The states `s₀` to `s_d`, each in the code of the next: `s₀ = l c N`, `s_{d+1} = l (g (S s_d)) (M d)`. -/
def nest (c N : Term) (M : Nat → Term) : Nat → Term
  | 0 => l c N
  | d + 1 => l (g ⬝ (S ⬝ nest c N M d)) (M d)

theorem nest_acts (c N : Term) (M : Nat → Term) (c' M' : Term) : ∀ (d : Nat) (G : Term) (r : List Term), ∃ r',
    Hd (12 + 12 * d) (on (g ⬝ (S ⬝ nest c N M d) ⬝ (S ⬝ l c' M') ⬝ G) r) (on (c ⬝ (S ⬝ l c' M') ⬝ (S ⬝ N ⬝ (S ⬝ l c' M'))) r')
  | 0, G, r => acts_as_old c N c' M' G r
  | d + 1, G, r => by
    obtain ⟨r₁, h1⟩ := acts_as_old (g ⬝ (S ⬝ nest c N M d)) (M d) c' M' G r
    obtain ⟨r', h2⟩ := nest_acts c N M c' M' d (S ⬝ M d ⬝ (S ⬝ l c' M')) r₁
    exact ⟨r', (h1.trans h2).cast (by omega)⟩

/-- **OPEN through `d` nested codes**: the first code `c` is called on the whole last state, with the first rest `N`. -/
theorem open_nest (c N : Term) (M : Nat → Term) (t : Term) : ∀ (d : Nat) (r : List Term), ∃ r',
    Hd (11 + 12 * d) (on (g ⬝ nest c N M d ⬝ t) r) (on (c ⬝ (S ⬝ nest c N M d) ⬝ (S ⬝ N ⬝ (S ⬝ nest c N M d))) r')
  | 0, r => opens_lay (.zero (l c N)) t r
  | d + 1, r => by
    obtain ⟨r₁, h1⟩ := opens_lay (.zero (l (g ⬝ (S ⬝ nest c N M d)) (M d))) t r
    obtain ⟨r', h2⟩ := nest_acts c N M (g ⬝ (S ⬝ nest c N M d)) (M d) d (S ⬝ M d ⬝ (S ⬝ nest c N M (d + 1))) r₁
    exact ⟨r', (h1.trans h2).cast (by omega)⟩

/-- **One new code**: a letter with the code `g (S s)`, `s = l c N`, calls `c` on the new state. -/
theorem open_new (c N M t : Term) (r : List Term) : ∃ r', Hd 23 (on (g ⬝ l (g ⬝ (S ⬝ l c N)) M ⬝ t) r)
    (on (c ⬝ (S ⬝ l (g ⬝ (S ⬝ l c N)) M) ⬝ (S ⬝ N ⬝ (S ⬝ l (g ⬝ (S ⬝ l c N)) M))) r') := open_nest c N (fun _ => M) t 1 r

/-! ## Codes descend -/

open PureSBasics.Open
local infixl:70 " ∙ " => VTerm.app

/-- No unknown occurs. -/
def Cl : VTerm → Prop
  | .S => True
  | .var _ => False
  | .app f x => Cl f ∧ Cl x

/-- `Sub u t`: `u` is a subterm of `t`. -/
inductive Sub : VTerm → VTerm → Prop
  | refl (t : VTerm) : Sub t t
  | left {u f : VTerm} (x : VTerm) : Sub u f → Sub u (f ∙ x)
  | right {u x : VTerm} (f : VTerm) : Sub u x → Sub u (f ∙ x)

/-- A proper subterm: a subterm of one of the two parts. -/
def PSub (u : VTerm) : VTerm → Prop
  | .app f x => Sub u f ∨ Sub u x
  | _ => False

/-- No step, anywhere in the term. -/
def Normal (t : VTerm) : Prop := ∀ u, ¬ VStep t u

theorem Sub.trans {u t s : VTerm} (h : Sub u t) (h' : Sub t s) : Sub u s := by
  induction h' with
  | refl => exact h
  | left x _ ih => exact .left x ih
  | right f _ ih => exact .right f ih

theorem PSub.sub {u : VTerm} : ∀ {t : VTerm}, PSub u t → Sub u t
  | .app _ _, .inl h => .left _ h
  | .app _ _, .inr h => .right _ h

theorem Sub.step {u t u' : VTerm} (h : Sub u t) (hs : VStep u u') : ∃ t', VStep t t' := by
  induction h with
  | refl => exact ⟨_, hs⟩
  | left x _ ih => obtain ⟨_, h⟩ := ih; exact ⟨_, .left x h⟩
  | right f _ ih => obtain ⟨_, h⟩ := ih; exact ⟨_, .right f h⟩

/-- The invariant: an argument of a term with an unknown has an unknown, and every closed subterm is a proper subterm of `c`. -/
def Inv (c : VTerm) : VTerm → Prop
  | .S => PSub .S c
  | .var _ => True
  | .app f x => Inv c f ∧ Inv c x ∧ (Cl x → Cl f) ∧ (Cl f → Cl x → PSub (f ∙ x) c)

theorem Inv.closed {c : VTerm} : ∀ {t : VTerm}, Inv c t → Cl t → PSub t c
  | .S, h, _ => h
  | .app _ _, h, hc => h.2.2.2 hc.1 hc.2

theorem Inv.sub {c u t : VTerm} (h : Sub u t) : Inv c t → Inv c u := by
  induction h with
  | refl => exact id
  | left x _ ih => exact fun h => ih h.1
  | right f _ ih => exact fun h => ih h.2.1

theorem Inv.of_sub {c : VTerm} : ∀ {t : VTerm}, Cl t → (∀ u, Sub u t → PSub u c) → Inv c t
  | .S, _, h => h _ (.refl _)
  | .app f x, hc, h => ⟨.of_sub hc.1 fun u hu => h u (.left x hu), .of_sub hc.2 fun u hu => h u (.right f hu), fun _ => hc.1,
      fun _ _ => h _ (.refl _)⟩

/-- Only terms with an unknown make a step, and they keep it. -/
theorem Inv.step {c t u : VTerm} (hn : Normal c) (h : VStep t u) : Inv c t → Inv c u ∧ ¬ Cl t ∧ ¬ Cl u := by
  induction h with
  | S f g x =>
    intro ht
    have hx : ¬ Cl x := fun hx => by
      obtain ⟨_, hs⟩ := (ht.2.2.2 (ht.2.2.1 hx) hx).sub.step (.S f g x)
      exact hn _ hs
    exact ⟨⟨⟨ht.1.1.2.1, ht.2.1, fun h => absurd h hx, fun _ h => absurd h hx⟩, ⟨ht.1.2.1, ht.2.1, fun h => absurd h hx, fun _ h => absurd h hx⟩,
      fun h => absurd h.2 hx, fun _ h => absurd h.2 hx⟩, fun h => hx h.2, fun h => hx h.1.2⟩
  | left x _ ih =>
    intro ht
    obtain ⟨h1, h2, h3⟩ := ih ht.1
    exact ⟨⟨h1, ht.2.1, fun h => absurd (ht.2.2.1 h) h2, fun h => absurd h h3⟩, fun h => h2 h.1, fun h => h3 h.1⟩
  | right f _ ih =>
    intro ht
    obtain ⟨h1, h2, h3⟩ := ih ht.2.1
    exact ⟨⟨ht.1, h1, fun h => absurd h h3, fun _ h => absurd h h3⟩, fun h => h2 h.2, fun h => h3 h.2⟩

/-- `c` on `k` unknowns. -/
def unk (c : VTerm) : Nat → VTerm
  | 0 => c
  | k + 1 => unk c k ∙ .var k


theorem unk_parts {c : VTerm} (hc : Cl c) : ∀ (k : Nat) {f g : VTerm}, unk c k = .S ∙ f ∙ g → Inv c f ∧ Inv c g
  | 0, f, g, h => by
    cases (show c = _ from h)
    exact ⟨.of_sub hc.1.2 fun u hu => .inl (.right _ hu), .of_sub hc.2 fun u hu => .inr hu⟩
  | 1, f, g, h => by
    injection h with h1 h2
    cases (show c = _ from h1); subst h2
    exact ⟨.of_sub hc.2 fun u hu => .inr hu, trivial⟩
  | 2, f, g, h => by
    injection h with h1 h2
    injection h1 with h3 h4
    subst h2; subst h4
    exact ⟨trivial, trivial⟩
  | k + 3, f, g, h => by
    injection h with h1 _
    injection h1 with h3 _
    cases h3

/-- After the first step the code itself is gone. -/
theorem unk_step {c : VTerm} (hc : Cl c) (hn : Normal c) : ∀ (k : Nat) {u : VTerm}, VStep (unk c k) u → Inv c u
  | 0, _, h => absurd h (hn _)
  | k + 1, u, h => by
    generalize ht : unk c (k + 1) = t at h
    cases h with
    | S f g x =>
      injection ht with h1 h2
      subst h2
      obtain ⟨hf, hg⟩ := unk_parts hc k h1
      exact ⟨⟨hf, trivial, False.elim, fun _ => False.elim⟩, ⟨hg, trivial, False.elim, fun _ => False.elim⟩, fun h => h.2.elim, fun _ h => h.2.elim⟩
    | left x h =>
      injection ht with h1 h2
      subst h1; subst h2
      exact ⟨unk_step hc hn k h, trivial, False.elim, fun _ => False.elim⟩
    | right f h =>
      injection ht with h1 h2
      subst h2
      cases h

theorem Inv.steps {c t u : VTerm} (hn : Normal c) (h : VSteps t u) : Inv c t → Inv c u := by
  induction h with
  | refl _ => exact id
  | step h _ ih => exact fun ht => ih (Inv.step hn h ht).1

/-- **Codes descend.**  A closed normal code `c` on `k` unknowns: after at least one step, at any places, every closed subterm is a proper
subterm of `c`. -/
theorem descend {c t u e : VTerm} (hc : Cl c) (hn : Normal c) {k : Nat} (h1 : VStep (unk c k) t) (h : VSteps t u) (he : Sub e u) (hce : Cl e) :
    PSub e c := ((Inv.steps hn h (unk_step hc hn k h1)).sub he).closed hce

/-- The case of a letter `J e M = S (S S e) M` with a closed code `e`, anywhere in the term, on any `M`. -/
theorem descend_letter {c t u e M : VTerm} (hc : Cl c) (hn : Normal c) {k : Nat} (h1 : VStep (unk c k) t) (h : VSteps t u)
    (he : Sub (.S ∙ (.S ∙ .S ∙ e) ∙ M) u) (hce : Cl e) : PSub e c :=
  descend hc hn h1 h ((Sub.left M (.right .S (.right (.S ∙ .S) (.refl e)))).trans he) hce

/-- A closed code that is not normal. -/
def bad : VTerm := .S ∙ .S ∙ .S ∙ (.S ∙ .S ∙ .S)

/-- **For a code that is not normal this is false**: `S S S (S S S)` on an unknown `x` writes `S (S S S) x`, and `S (S S S)` is no subterm of the code. -/
theorem bad_writes : Cl bad ∧ ∃ t u, VStep (unk bad 1) t ∧ VSteps t u ∧ Sub (.S ∙ (.S ∙ .S ∙ .S) ∙ .var 0) u ∧
    ¬ Sub (.S ∙ (.S ∙ .S ∙ .S)) bad := by
  refine ⟨by simp [bad, Cl], _, _, .left _ (.S _ _ _), .step (.S _ _ _) (.refl _), .right _ (.refl _), fun h => ?_⟩
  repeat' cases ‹Sub _ _›

/-- A closed code with `7` leaves that is not normal, `J (S S S S)`. -/
def badL : VTerm := .S ∙ (.S ∙ .S ∙ (.S ∙ .S ∙ .S ∙ .S))

/-- **`descend_letter` is false for it**: on an unknown `x`, one step inside the code gives the letter `J e x` with `e = S S (S S)`, no subterm of the code. -/
theorem letter_fails : Cl badL ∧ ∃ t e, VStep (unk badL 1) t ∧ Cl e ∧ t = .S ∙ (.S ∙ .S ∙ e) ∙ .var 0 ∧ ¬ Sub e badL := by
  refine ⟨by simp [badL, Cl], _, .S ∙ .S ∙ (.S ∙ .S), .left _ (.right _ (.right _ (.S _ _ _))), by simp [Cl], rfl, fun h => ?_⟩
  unfold badL at h
  repeat' cases ‹Sub _ _›

/-- `w₀ S` is closed and normal, so `writes_letter` is no exception to `descend`: the new code holds the visitor. -/
theorem w₀_normal : Cl (emb (w₀ S)) ∧ Normal (emb (w₀ S)) := by
  refine ⟨by simp [w₀, U, g, emb, Cl], fun u h => ?_⟩
  simp only [w₀, U, g, emb] at h
  repeat' cases ‹VStep _ _›

/-- `occ u t`: `u` is a subterm of `t`. -/
def occ (u : Term) : Term → Bool
  | .app f x => decide (u = .app f x) || occ u f || occ u x
  | t => decide (u = t)

/-- A term with `14` leaves that is not normal. -/
def badH : Term := U (S ⬝ S) (U (S ⬝ S) (U S S)) ⬝ (S ⬝ S)

/-- The code that it makes. -/
def newH : Term := S ⬝ S ⬝ (S ⬝ S)

theorem badH_size : TransferLoop.sz badH = 14 := rfl

/-- **The same by plain head steps**: `badH` on any `x` gets to a letter with the code `newH`, the same for every `x`. -/
theorem head_fails : ∃ M a b, ∀ x, Hd 7 (badH ⬝ x) (J newH ⬝ M ⬝ a ⬝ b ⬝ x) := ⟨_, _, _, fun _ => .of_runH rfl⟩

/-- `newH` is no subterm of `badH`. -/
theorem he_new : occ newH badH = false := by decide

end OpenLetter
