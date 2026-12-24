import Ski.Step2Reload
open Term HnfS LoopContract

/-!
# Step 2, design A: the count, in the statements

`Step2Reload` proves that `start m` runs without end.  Its proof passes from the `m`-letter store down to the
base and then reloads, once per pass, but its statements do not say so: `endless` says "at least `N` steps"
and `full_pass` hides the pass length behind an existential.  This module restates the same run with the
count exposed.  Write `b = ba S C_zero`.

* `decs_exact`: from a pair whose first side is `mus b (j + i + 1)` the run reaches the pair
  `nw_o o (mus b j) u`, whose first side is `mus b j`, in exactly `decT i j f s_z` steps.
* `zero_reload_exact`: the zero branch reloads `D m` in exactly `433 + f + s_z + s_w` steps.
* `pass_exact`: one full pass takes exactly `passLen m f s_z s_w` steps.
* `run_exact`: at step `passT m j` the run of `start m` is at its `j`-th milestone
  `Z (D m) ⬝ zv (hl (D m) R')` (`j = 0` is the initial load, at step 26; `j ≥ 1` follows the `j`-th reload).
* `countdown`, `order`: for each `k < m`, at step `cdT m j k` the run is at a pair whose first side is
  `mus b k`; these steps lie strictly between milestones `j` and `j + 1`, in the order `k = m - 1, …, 0`.
* `pass_len_closed`, `pass_len_lt`: the distance between milestones `j` and `j + 1` is
  `456 + 412 m + 65 m² + j (78 m² + 244 m + 168)`, strictly increasing in `m` for every `j`.
* `nw_o_inj`, `nw_o_ne_hl`: a countdown pair term determines its first side, and is not a reloaded pair; with
  `ReusedLoop.mus_inj`, countdown pairs for different `k` are different terms.

Head reduction is deterministic (`FirstCall.hd_det`), so each `Hd n (start m) t` determines `t`.

## Scope
* The reloaded store is `D m` at every reload: constant within a run.  The run is data-dependent ACROSS
  inputs (`pass_len_lt`), not within a run.
* Pass lengths also grow with the pass index `j`, so there is no period.  That growth comes from the nesting
  of wrappers (`m` per countdown, one per reload), not from any change in the stored data; its rate
  `78 m² + 244 m + 168` depends on `m`.
* "First side `mus b k`" is a statement about POSITION in the pair term.  Mere occurrence would say nothing:
  `D m` contains `mus b k` for every `k ≤ m`.
* The milestones are states the run passes through, at stated steps and in a stated order.  That no OTHER
  state of the shape `Z (D m) ⬝ zv q` occurs between them is NOT proved (a tracer run for `m ≤ 3`, three
  passes, finds none).  No "decrement event" is defined, so nothing here says that exactly `m` decrements
  occur.
* `Pair2` is a sufficient contract; the form of the pair term is stated separately from it.
-/

namespace Step2Count
open OpenLetter hiding G
open OwnRacer hiding G
open S10 ParityReader ParityStack SteeredLoop RaceRound SelfStop SameCopy
open PushPop hiding rd
open Launch hiding push_rule read_top decides wd
open TruePop hiding rest_rule
open StackTable (mu fm act)
open MuPair (mus nu_mus)
open FirstReader (Pk pk_vb hl re vk)
open LastingPair (cv cv_picks hl_second)
open ReusedLoop (zv qf rd oo holder nw again)
open ReLoop (rr)
open Step2Reload

/-! ## Step counts -/

/-- Steps from a pair with first side `mus b (j + i + 1)` to the pair with first side `mus b j`, from contract costs `f`, `s`. -/
def decT : Nat → Nat → Nat → Nat → Nat
  | 0, j, f, s => 295 + f + 52 * j + s
  | i + 1, j, f, s => 295 + f + 52 * (j + (i + 1)) + s + decT i j 10 (s + 78)

theorem decT_closed : ∀ i j f s : Nat,
    decT i j f s = f + 295 + 305 * i + 52 * ((i + 1) * j) + 65 * (i * (i + 1)) + (i + 1) * s
  | 0, j, f, s => by simp [decT]; omega
  | i + 1, j, f, s => by
    simp only [decT, decT_closed i j 10 (s + 78), Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
    omega

/-- Length of one full pass over `D m` from contract costs `f`, `s_z`, `s_w`. -/
def passLen (m f s_z s_w : Nat) : Nat := f + 433 + 402 * m + 65 * (m * m) + (m + 1) * s_z + s_w

theorem passLen_mono_m {m m' : Nat} (h : m < m') (f s_z s_w : Nat) :
    passLen m f s_z s_w < passLen m' f s_z s_w := by
  have h1 : m * m ≤ m' * m' := Nat.mul_le_mul (Nat.le_of_lt h) (Nat.le_of_lt h)
  have h2 : (m + 1) * s_z ≤ (m' + 1) * s_z := Nat.mul_le_mul_right _ (by omega)
  unfold passLen; omega

/-! ## Decrements, with the pair exposed -/

/-- `Step2Reload.dec_step`, with the new pair given literally. -/
theorem dec_step_lit {m f s_z s_w w wf : Nat} {y q : Term}
    (hy : Ln (ba S C_zero) w wf y) (hq : Pair2 (Z (D m)) f s_z s_w (mu y) q) :
    ∃ o u, Pair2 (Z (D m)) 10 (78 + s_z) (84 + s_w) y (nw_o o y u) ∧
      Go (295 + f + w + wf + s_z) (Z (D m) ⬝ zv q) (Z (D m) ⬝ zv (nw_o o y u)) := by
  obtain ⟨o, hzv, ho⟩ := tb_new_zv (A1 (D m)) q
  have hdown : Go (62 + f) (Z (D m) ⬝ zv q) (mu y ⬝ vk qf o) :=
    (hzv.trans (hq.first (pk_vb _ : Pk 4 (vk qf o)))).cast (by omega)
  have hstore : ∃ u, Go (62 + w + wf) (mu y ⬝ vk qf o)
      (vk qf o ⬝ nn u ⬝ (fm y ⬝ nn u ⬝ (vk qf o ⬝ nn u))) := by
    obtain ⟨u, r', _, hst⟩ := letter_store hy (vk qf o) []
    exact ⟨u, go_of ⟨r', hst⟩⟩
  obtain ⟨u, hst⟩ := hstore
  refine ⟨o, u, hq.nw_o ho, ?_⟩
  exact ((((hdown.trans hst).trans (back_o o y u)).trans (ho (zv (nw_o o y u)))).trans
    (hq.second_zv (nw_o o y u))).cast (by omega)

/-- **The countdown, exactly.**  From a pair whose first side is `mus b (j + i + 1)`, the run reaches the pair
`nw_o o (mus b j) u`, whose first side is `mus b j`, in exactly `decT i j f s_z` steps. -/
theorem decs_exact (m : Nat) : ∀ (i j : Nat) {f s_z s_w : Nat} {q : Term},
    Pair2 (Z (D m)) f s_z s_w (mus (ba S C_zero) (j + i + 1)) q →
    ∃ o u, Pair2 (Z (D m)) 10 (s_z + 78 * (i + 1)) (s_w + 84 * (i + 1)) (mus (ba S C_zero) j)
        (nw_o o (mus (ba S C_zero) j) u) ∧
      Go (decT i j f s_z) (Z (D m) ⬝ zv q) (Z (D m) ⬝ zv (nw_o o (mus (ba S C_zero) j) u))
  | 0, j, f, s_z, s_w, q, hq => by
    obtain ⟨o, u, hp, hg⟩ := dec_step_lit (nu_mus (ba S C_zero) j).ln hq
    have e1 : 78 + s_z = s_z + 78 * (0 + 1) := by omega
    have e2 : 84 + s_w = s_w + 84 * (0 + 1) := by omega
    rw [e1, e2] at hp
    exact ⟨o, u, hp, hg.cast (by simp [decT]; omega)⟩
  | i + 1, j, f, s_z, s_w, q, hq => by
    obtain ⟨o₁, u₁, hp₁, hg₁⟩ := dec_step_lit (nu_mus (ba S C_zero) (j + (i + 1))).ln hq
    obtain ⟨o, u, hp, hg⟩ := decs_exact m i j (q := nw_o o₁ (mus (ba S C_zero) (j + i + 1)) u₁) hp₁
    have e1 : 78 + s_z + 78 * (i + 1) = s_z + 78 * (i + 1 + 1) := by omega
    have e2 : 84 + s_w + 84 * (i + 1) = s_w + 84 * (i + 1 + 1) := by omega
    rw [e1, e2] at hp
    have e3 : decT i j 10 (78 + s_z) = decT i j 10 (s_z + 78) := by rw [Nat.add_comm]
    exact ⟨o, u, hp, (hg₁.trans hg).cast (by simp only [decT, e3]; omega)⟩

/-! ## The zero branch, exactly -/

/-- `Step2Reload.zero_reload`, with its step count and the reloaded pair given literally. -/
theorem zero_reload_exact {m f s_z s_w : Nat} {q : Term}
    (hq : Pair2 (Z (D m)) f s_z s_w (ba S C_zero) q) :
    ∃ R', Pair2 (Z (D m)) 5 (82 + s_z) (86 + s_w) (D m) (hl (D m) R') ∧
      Go (433 + f + s_z + s_w) (Z (D m) ⬝ zv q) (Z (D m) ⬝ zv (hl (D m) R')) := by
  obtain ⟨o, hzv, ho⟩ := tb_new_zv (A1 (D m)) q
  let V := vk qf o
  let u := J C_zero ⬝ V
  let R := V ⬝ nn u
  have h1 : Go (62 + f) (Z (D m) ⬝ zv q) (ba S C_zero ⬝ V) :=
    (hzv.trans (hq.first (pk_vb _ : Pk 4 V))).cast (by omega)
  have h2 : Go 10 (ba S C_zero ⬝ V) (V ⬝ nn u ⬝ (C_zero ⬝ nn u ⬝ R)) :=
    fun r => SameCopy.base_rule S C_zero V r
  have h3 : Go 12 (V ⬝ nn u ⬝ (C_zero ⬝ nn u ⬝ R)) (C_zero ⬝ nn u ⬝ R) :=
    fun r => EndOfPass.at_base qf o C_zero u R r
  have h4 : Go 70 (C_zero ⬝ nn u ⬝ R) (R ⬝ wp_lin R) := c_zero_rule u R
  have h5 : Go 69 (R ⬝ wp_lin R) (q ⬝ wp_lin R) := (vk_wp o u R).trans (ho (wp_lin R))
  have h6 : Go s_w (q ⬝ wp_lin R) (Z (D m) ⬝ wp_lin R) := hq.second_wp R
  obtain ⟨R', h7, hRz, hRw⟩ := tb_new_wp (A1 (D m)) R
  have h8 : Go 2 (A1 (D m) ⬝ R') (F1 ⬝ hl (D m) R') := a1_rule (D m) R'
  have h9 : Go 16 (F1 ⬝ hl (D m) R') (hl (D m) R' ⬝ zv (hl (D m) R')) :=
    fun r => ReusedLoop.start (hl (D m) R') r
  have hq' : Pair2 (Z (D m)) 5 (82 + s_z) (86 + s_w) (D m) (hl (D m) R') :=
    hq.reload ho hRz hRw
  have h10 : Go (82 + s_z) (hl (D m) R' ⬝ zv (hl (D m) R')) (Z (D m) ⬝ zv (hl (D m) R')) :=
    hq'.second_zv (hl (D m) R')
  exact ⟨R', hq',
    (((((((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans h7).trans h8).trans h9).trans
      h10).cast (by omega)⟩

/-! ## One pass, exactly -/

/-- **A full pass, exactly.**  From a pair with first side `D m`, the run reloads `D m` after exactly
`passLen m f s_z s_w` steps; the new pair is `hl (D m) R'`. -/
theorem pass_exact (m : Nat) {f s_z s_w : Nat} {q : Term}
    (hq : Pair2 (Z (D m)) f s_z s_w (D m) q) :
    ∃ R', Pair2 (Z (D m)) 5 (s_z + 78 * m + 82) (s_w + 84 * m + 86) (D m) (hl (D m) R') ∧
      Go (passLen m f s_z s_w) (Z (D m) ⬝ zv q) (Z (D m) ⬝ zv (hl (D m) R')) := by
  cases m with
  | zero =>
    obtain ⟨R', hp, hg⟩ := zero_reload_exact (m := 0) hq
    have e1 : 82 + s_z = s_z + 78 * 0 + 82 := by omega
    have e2 : 86 + s_w = s_w + 84 * 0 + 86 := by omega
    rw [e1, e2] at hp
    exact ⟨R', hp, hg.cast (by simp [passLen]; omega)⟩
  | succ i =>
    have e0 : D (i + 1) = mus (ba S C_zero) (0 + i + 1) := by simp [D]
    have hq1 : Pair2 (Z (D (i + 1))) f s_z s_w (mus (ba S C_zero) (0 + i + 1)) q := e0 ▸ hq
    obtain ⟨o, u, hp₁, hg₁⟩ := decs_exact (i + 1) i 0 hq1
    obtain ⟨R', hp, hg⟩ := zero_reload_exact hp₁
    have e1 : 82 + (s_z + 78 * (i + 1)) = s_z + 78 * (i + 1) + 82 := by omega
    have e2 : 86 + (s_w + 84 * (i + 1)) = s_w + 84 * (i + 1) + 86 := by omega
    rw [e1, e2] at hp
    refine ⟨R', hp, (hg₁.trans hg).cast ?_⟩
    simp only [decT_closed, passLen, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.mul_zero]
    omega

/-! ## The run from `start m` -/

/-- Contract cost on the `zv` channel at milestone `j`. -/
def szAt (m j : Nat) : Nat := 10 + j * (78 * m + 82)
/-- Contract cost on the `wp` channel at milestone `j`. -/
def swAt (m j : Nat) : Nat := 8 + j * (84 * m + 86)

/-- A step at which `start m` is at milestone `j` (`j = 0`: the initial load). -/
def passT (m : Nat) : Nat → Nat
  | 0 => 26
  | j + 1 => passT m j + passLen m 5 (szAt m j) (swAt m j)

/-- **The run, exactly.**  (`j = 0` is the initial load.)  At step `passT m j` the head run of `start m` is at `Z (D m) ⬝ zv q` with
`q = hl (D m) R'`: a pair whose first side is the full store `D m`. -/
theorem run_exact (m : Nat) : ∀ j : Nat,
    ∃ R' r', Pair2 (Z (D m)) 5 (szAt m j) (swAt m j) (D m) (hl (D m) R') ∧
      Hd (passT m j) (start m) (on (Z (D m) ⬝ zv (hl (D m) R')) r')
  | 0 => by
    have hq0 : Pair2 (Z (D m)) 5 10 8 (D m) (hl (D m) (Z (D m))) := Pair2.hl (D m) (Z (D m))
    obtain ⟨r₁, h1⟩ := ReusedLoop.start (hl (D m) (Z (D m))) []
    obtain ⟨r₂, h2⟩ := hq0.second_zv (hl (D m) (Z (D m))) r₁
    exact ⟨Z (D m), r₂, by simpa [szAt, swAt] using hq0, h1.trans h2⟩
  | j + 1 => by
    obtain ⟨R₁, r₁, hq, h1⟩ := run_exact m j
    obtain ⟨R', hp, hg⟩ := pass_exact m hq
    obtain ⟨r₂, h2⟩ := hg r₁
    have e1 : szAt m j + 78 * m + 82 = szAt m (j + 1) := by
      simp only [szAt, Nat.add_mul, Nat.one_mul]; omega
    have e2 : swAt m j + 84 * m + 86 = swAt m (j + 1) := by
      simp only [swAt, Nat.add_mul, Nat.one_mul]; omega
    rw [e1, e2] at hp
    exact ⟨R', r₂, hp, h1.trans h2⟩

/-- **The countdown inside pass `j`**, indexed by `m = k + i + 1`; `countdown` is the same with `m` free and the contract costs left existential. -/
theorem run_countdown (k i j : Nat) :
    ∃ o u r', Pair2 (Z (D (k + i + 1))) 10 (szAt (k + i + 1) j + 78 * (i + 1)) (swAt (k + i + 1) j + 84 * (i + 1))
        (mus (ba S C_zero) k) (nw_o o (mus (ba S C_zero) k) u) ∧
      Hd (passT (k + i + 1) j + decT i k 5 (szAt (k + i + 1) j)) (start (k + i + 1))
      (on (Z (D (k + i + 1)) ⬝ zv (nw_o o (mus (ba S C_zero) k) u)) r') := by
  obtain ⟨R₁, r₁, hq, h1⟩ := run_exact (k + i + 1) j
  obtain ⟨o, u, hp, hg⟩ := decs_exact (k + i + 1) i k (q := hl (D (k + i + 1)) R₁) hq
  obtain ⟨r₂, h2⟩ := hg r₁
  exact ⟨o, u, r₂, hp, h1.trans h2⟩

/-- Arithmetic behind `order`: one more letter gone costs strictly more steps. -/
theorem decT_lt (i j f s : Nat) : decT i (j + 1) f s < decT (i + 1) j f s := by
  simp only [decT_closed, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
  omega

/-- Arithmetic behind `order`: the countdown to the base is shorter than the pass. -/
theorem decT_lt_passLen (i f s_z s_w : Nat) : decT i 0 f s_z < passLen (i + 1) f s_z s_w := by
  simp only [decT_closed, passLen, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.mul_zero]
  omega

/-- **Pass `j` of `start m`, in closed form.** -/
theorem pass_len_closed (m j : Nat) :
    passT m (j + 1) = passT m j + (456 + 412 * m + 65 * (m * m) + j * (78 * (m * m) + 244 * m + 168)) := by
  simp only [passT, passLen, szAt, swAt, Nat.mul_add, Nat.add_mul, Nat.one_mul]
  have e1 : m * (j * (78 * m)) = j * (78 * (m * m)) := by
    rw [Nat.mul_left_comm m j, Nat.mul_left_comm m 78]
  have e2 : m * (j * 82) = j * (82 * m) := by rw [Nat.mul_left_comm, Nat.mul_comm m 82]
  rw [e1, e2]
  have a1 := Nat.mul_left_comm j 78 (m * m)
  have a2 := Nat.mul_left_comm j 82 m
  have a3 := Nat.mul_left_comm j 244 m
  have a4 := Nat.mul_left_comm j 78 m
  have a5 := Nat.mul_left_comm j 84 m
  omega

/-- **Data dependence across inputs.**  The distance between milestones `j` and `j + 1` of `start m'` is strictly
greater than that of `start m` when `m < m'`. -/
theorem pass_len_lt {m m' : Nat} (h : m < m') (j : Nat) :
    passT m (j + 1) - passT m j < passT m' (j + 1) - passT m' j := by
  have h1 : m * m ≤ m' * m' := Nat.mul_le_mul (Nat.le_of_lt h) (Nat.le_of_lt h)
  have h2 : j * (78 * (m * m) + 244 * m + 168) ≤ j * (78 * (m' * m') + 244 * m' + 168) :=
    Nat.mul_le_mul_left _ (by omega)
  rw [pass_len_closed, pass_len_closed]
  omega

/-! ## The countdown in order -/

/-- For `k < m`, a step at which pass `j` of `start m` is at a pair with first side `mus b k` (`countdown`); no meaning
for `k ≥ m`. -/
def cdT (m j k : Nat) : Nat := passT m j + decT (m - 1 - k) k 5 (szAt m j)

/-- **The countdown.**  For `k < m`, at step `cdT m j k` the run of `start m` is at a pair whose first side is
`mus b k`. -/
theorem countdown (m j k : Nat) (h : k < m) :
    ∃ o u r' s_z s_w, Pair2 (Z (D m)) 10 s_z s_w (mus (ba S C_zero) k) (nw_o o (mus (ba S C_zero) k) u) ∧
      Hd (cdT m j k) (start m) (on (Z (D m) ⬝ zv (nw_o o (mus (ba S C_zero) k) u)) r') := by
  obtain ⟨i, rfl⟩ : ∃ i, m = k + i + 1 := ⟨m - 1 - k, by omega⟩
  have e : k + i + 1 - 1 - k = i := by omega
  obtain ⟨o, u, r', hp, hd⟩ := run_countdown k i j
  exact ⟨o, u, r', _, _, hp, by simpa only [cdT, e] using hd⟩

/-- **The order of the milestones.**  The countdown steps of pass `j` lie strictly between milestone `j` and
milestone `j + 1`, and fewer letters come strictly later. -/
theorem order (m j k : Nat) (h : k < m) :
    passT m j < cdT m j k ∧ cdT m j k < passT m (j + 1) ∧ ∀ k', k' < k → cdT m j k < cdT m j k' := by
  have pos : passT m j < cdT m j k := by simp only [cdT, decT_closed]; omega
  have step : ∀ k, k + 1 < m → cdT m j (k + 1) < cdT m j k := by
    intro k hk
    have := decT_lt (m - 1 - (k + 1)) k 5 (szAt m j)
    have e : m - 1 - (k + 1) + 1 = m - 1 - k := by omega
    rw [e] at this
    simp only [cdT]; omega
  have mono : ∀ d k, k + d + 1 < m → cdT m j (k + d + 1) < cdT m j k := by
    intro d
    induction d with
    | zero => intro k hk; exact step k hk
    | succ d ih => intro k hk; exact Nat.lt_trans (step (k + d + 1) hk) (ih k (by omega))
  have last : cdT m j 0 < passT m (j + 1) := by
    have := decT_lt_passLen (m - 1) 5 (szAt m j) (swAt m j)
    have e : m - 1 + 1 = m := by omega
    rw [e] at this
    simp only [cdT, passT, Nat.sub_zero]; omega
  refine ⟨pos, ?_, fun k' hk' => ?_⟩
  · cases k with
    | zero => exact last
    | succ k =>
      have := mono k 0 (by omega)
      rw [Nat.zero_add] at this
      exact Nat.lt_trans this last
  · obtain ⟨d, rfl⟩ : ∃ d, k = k' + d + 1 := ⟨k - k' - 1, by omega⟩
    exact mono d k' h

/-- The pair term determines its first side. -/
theorem nw_o_inj {o y u o' y' u' : Term} (h : nw_o o y u = nw_o o' y' u') : o = o' ∧ y = y' ∧ u = u' := by
  simp [nw_o, re, hl, nn, Launch.T3] at h
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- A countdown pair is not a reloaded pair. -/
theorem nw_o_ne_hl (o y u Y R : Term) : nw_o o y u ≠ hl Y R := by
  intro h; simp [nw_o, hl, Launch.T3] at h

end Step2Count
