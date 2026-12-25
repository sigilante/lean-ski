import Ski.LoopContract
open Term HnfS LoopContract

/-!
# Step 2: Independent Pure-S Endless Data-Dependent Reload Machine

Formalization of an endless pure-S countdown-and-reload machine with a 2-channel pair contract.
-/

namespace Step2Reload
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

/-! ## Construction definitions -/

def wp_lin (R : Term) : Term := J (S ⬝ (T3 ⬝ S ⬝ (T3 ⬝ (S ⬝ hl S R))))

def mk_wp : Term :=
  U (S ⬝ (T3 ⬝ S)) (U S (U T3 (U (T3 ⬝ S) (U S (U (S ⬝ S) (S ⬝ U (S ⬝ S) (S ⬝ S) ⬝ S))))))

def C_zero : Term := S ⬝ mk_wp

def de_new (A1 : Term) : Term := S ⬝ (T3 ⬝ act A1) ⬝ (S ⬝ rd)

def tb_new (A1 : Term) : Term := J (de_new A1) ⬝ S

def D (m : Nat) : Term := mus (ba S C_zero) m

def A1 (d : Term) : Term := U (S ⬝ (T3 ⬝ d)) F1

def Z (d : Term) : Term := tb_new (A1 d)

def start (m : Nat) : Term := F1 ⬝ hl (D m) (Z (D m))

/-! ## Purity and size -/

theorem c_zero_pure : PureS C_zero ∧ TransferLoop.sz C_zero = 40 :=
  ⟨by repeat constructor, rfl⟩

theorem d_pure (m : Nat) : PureS (D m) :=
  ReusedLoop.mus_pure (by repeat constructor) m

theorem start_pure (m : Nat) : PureS (start m) := by
  have hd : PureS (D m) := d_pure m
  simp only [start, Z, tb_new, de_new, act, A1, hl, J, U, T3, g, ReusedLoop.rd, FirstReader.lk,
    FirstReader.fin, qf, F1]
  repeat first | exact hd | constructor

/-! ## Core reduction rules -/

set_option maxRecDepth 8000 in
theorem mk_wp_rule (R : Term) : Go 69 (mk_wp ⬝ R) (R ⬝ wp_lin R) :=
  go_of ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _],
    .of_runH rfl⟩

theorem c_zero_step (x R : Term) : Go 1 (C_zero ⬝ x ⬝ R) (mk_wp ⬝ R) :=
  go_of ⟨[x ⬝ R], .of_runH rfl⟩

theorem c_zero_rule (u R : Term) : Go 70 (C_zero ⬝ nn u ⬝ R) (R ⬝ wp_lin R) :=
  (c_zero_step (nn u) R).trans (mk_wp_rule R)

theorem hl_wp (Y R X : Term) : Go 8 (hl Y R ⬝ wp_lin X) (R ⬝ wp_lin X) :=
  go_of ⟨[_, _, _], .of_runH rfl⟩

set_option maxRecDepth 8000 in
theorem vk_wp (o u X : Term) : Go 68 (vk qf o ⬝ nn u ⬝ wp_lin X) (o ⬝ wp_lin X) :=
  go_of ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _],
    .of_runH rfl⟩

theorem rr_wp (q t u X : Term) : Go 69 (rr q t u ⬝ wp_lin X) (q ⬝ wp_lin X) :=
  (vk_wp (oo q t) u X).trans (fun r => holder q t (wp_lin X) r)

theorem nw_wp (q t y u X : Term) : Go 84 (nw q t y u ⬝ wp_lin X) (q ⬝ wp_lin X) :=
  ((((rh_shell q t _ _).trans (hl_wp y _ X)).trans (nn_go u _ _)).trans (rr_wp q t u X)).cast (by omega)

set_option maxRecDepth 8000 in
theorem tb_new_zv (A1 q : Term) :
    ∃ o, Go 58 (tb_new A1 ⬝ zv q) (q ⬝ vk qf o) ∧ ∀ V, Go 1 (o ⬝ V) (q ⬝ V) := by
  have h : ∃ x l, Hd 58 (tb_new A1 ⬝ zv q) (on (q ⬝ vk qf (S ⬝ q ⬝ x)) l) :=
    ⟨_, [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  obtain ⟨x, l, h⟩ := h
  exact ⟨S ⬝ q ⬝ x, go_of ⟨l, h⟩, fun V => go_of ⟨[x ⬝ V], .of_runH rfl⟩⟩

set_option maxRecDepth 16000 in
theorem tb_new_wp (A1 R : Term) :
    ∃ R', Go 110 (tb_new A1 ⬝ wp_lin R) (A1 ⬝ R') ∧
      (∀ q, Go 11 (R' ⬝ zv q) (R ⬝ zv q)) ∧
      (∀ X, Go 9 (R' ⬝ wp_lin X) (R ⬝ wp_lin X)) := by
  have h : ∃ x l, Hd 110 (tb_new A1 ⬝ wp_lin R) (on (A1 ⬝ (S ⬝ hl S R ⬝ x)) l) :=
    ⟨_, [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
         _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], .of_runH rfl⟩
  obtain ⟨x, l, h⟩ := h
  refine ⟨S ⬝ hl S R ⬝ x, go_of ⟨l, h⟩, ?_, ?_⟩
  · intro q
    have h1 : Go 1 (S ⬝ hl S R ⬝ x ⬝ zv q) (hl S R ⬝ zv q) := go_of ⟨[x ⬝ zv q], .of_runH rfl⟩
    exact h1.trans (fun r => hl_second S R (S ⬝ q) r)
  · intro X
    have h1 : Go 1 (S ⬝ hl S R ⬝ x ⬝ wp_lin X) (hl S R ⬝ wp_lin X) := go_of ⟨[x ⬝ wp_lin X], .of_runH rfl⟩
    exact h1.trans (hl_wp S R X)

theorem a1_rule (d R' : Term) : Go 2 (A1 d ⬝ R') (F1 ⬝ hl d R') :=
  go_of ⟨[_], .of_runH rfl⟩

/-! ## General `o`-parameterized pair and decrement rules -/

def nw_o (o y u : Term) : Term := T3 ⬝ o ⬝ (S ⬝ re y (vk qf o) u)

theorem rh_shell_o (o H X : Term) : Go 5 (T3 ⬝ o ⬝ (S ⬝ H) ⬝ X) (H ⬝ X) :=
  go_of ⟨[_, _], .of_runH rfl⟩

theorem nw_o_zv (o y u w : Term) : Go 77 (nw_o o y u ⬝ cv w) (o ⬝ cv w) :=
  ((((rh_shell_o o _ _).trans (fun r => hl_second y _ w r)).trans (nn_go u _ _)).trans
    (fun r => again o u w r)).cast (by omega)

theorem nw_o_wp (o y u X : Term) : Go 83 (nw_o o y u ⬝ wp_lin X) (o ⬝ wp_lin X) :=
  ((((rh_shell_o o _ _).trans (hl_wp y _ X)).trans (nn_go u _ _)).trans (vk_wp o u X)).cast (by omega)

theorem rl_o0 (o u H : Term) : Go 12 (vk qf o ⬝ nn u ⬝ H) (H ⬝ (S ⬝ H)) :=
  go_of ⟨[_, _, _, _, _], .of_runH rfl⟩

theorem rl_o2 (o u H : Term) :
    Go 13 (vk qf o ⬝ nn u ⬝ (S ⬝ H)) (H ⬝ (S ⬝ S ⬝ qf ⬝ (T3 ⬝ o) ⬝ (S ⬝ H))) :=
  go_of ⟨[_, _, _, _, _], .of_runH rfl⟩

theorem rl_o3 (o H : Term) :
    Go 7 (S ⬝ S ⬝ qf ⬝ (T3 ⬝ o) ⬝ (S ⬝ H)) (H ⬝ (qf ⬝ (T3 ⬝ o) ⬝ (S ⬝ H))) :=
  go_of ⟨[_, _], .of_runH rfl⟩

set_option maxRecDepth 8000 in
theorem rl_o4 (o H : Term) :
    Go 23 (qf ⬝ (T3 ⬝ o) ⬝ (S ⬝ H)) (H ⬝ zv (T3 ⬝ o ⬝ (S ⬝ H))) :=
  go_of ⟨[_, _, _, _, _, _, _, _, _], .of_runH rfl⟩

theorem reload_o {k i : Nat} {o u H : Term} (hH : HoldB k i (vk qf o ⬝ nn u) H) :
    Go (121 + 5 * k + 2 * i) (vk qf o ⬝ nn u ⬝ H) (o ⬝ zv (T3 ⬝ o ⬝ (S ⬝ H))) := by
  obtain ⟨A1, B1, l1, h1, g1⟩ := hH (S ⬝ H)
  obtain ⟨A2, B2, l2, h2, _⟩ := hH B1
  obtain ⟨A3, B3, l3, h3, _⟩ := hH (S ⬝ S ⬝ qf ⬝ (T3 ⬝ o) ⬝ (S ⬝ H))
  obtain ⟨A4, B4, l4, h4, _⟩ := hH (qf ⬝ (T3 ⬝ o) ⬝ (S ⬝ H))
  obtain ⟨A5, B5, l5, h5, g5⟩ := hH (zv (T3 ⬝ o ⬝ (S ⬝ H)))
  have c5 : Go 5 (zv (T3 ⬝ o ⬝ (S ⬝ H)) ⬝ A5 ⬝ B5) B5 := fun r => cv_picks _ _ _ r
  exact ((rl_o0 o u H).trans ((go_of ⟨l1, h1⟩).trans ((rl_1 H A1 B1).trans ((go_of ⟨l2, h2⟩).trans
    ((g1.two A2 B2).trans ((rl_o2 o u H).trans ((go_of ⟨l3, h3⟩).trans (((rl_o3 o H).two _ _).trans
    ((go_of ⟨l4, h4⟩).trans (((rl_o4 o H).two _ _).trans ((go_of ⟨l5, h5⟩).trans (c5.trans (g5.trans
    (fun r => again o u _ r)))))))))))))).cast (by omega)

theorem back_o (o y u : Term) :
    Go 170 (vk qf o ⬝ nn u ⬝ (fm y ⬝ nn u ⬝ (vk qf o ⬝ nn u))) (o ⬝ zv (nw_o o y u)) := by
  have h1 : Go 12 (vk qf o ⬝ nn u ⬝ (fm y ⬝ nn u ⬝ (vk qf o ⬝ nn u)))
      (fm y ⬝ nn u ⬝ (vk qf o ⬝ nn u)) := fun r => EndOfPass.at_base qf o (fm y) u _ r
  have h2 := (fm_write y u (vk qf o ⬝ nn u)).2
  have h3 := reload_o (o := o) (u := u) (hl_holdW y u (vk qf o ⬝ nn u)).b
  exact ((h1.trans h2).trans h3).cast (by omega)

/-! ## The 2-channel pair contract -/

structure Pair2 (Z : Term) (f s_z s_w : Nat) (Y q : Term) : Prop where
  first : ∀ {κ : Nat} {V : Term}, Pk κ V → Go (f + κ) (q ⬝ V) (Y ⬝ V)
  second_zv : ∀ q', Go s_z (q ⬝ zv q') (Z ⬝ zv q')
  second_wp : ∀ X, Go s_w (q ⬝ wp_lin X) (Z ⬝ wp_lin X)

theorem Pair2.hl (Y Z : Term) : Pair2 Z 5 10 8 Y (hl Y Z) where
  first hV := (hl_hold Y Z).w.pair.first hV
  second_zv q' := fun r => hl_second Y Z (S ⬝ q') r
  second_wp X := hl_wp Y Z X

theorem Pair2.nw_o {Z Y₀ q o y u : Term} {f s_z s_w : Nat}
    (hq : Pair2 Z f s_z s_w Y₀ q) (ho : ∀ V, Go 1 (o ⬝ V) (q ⬝ V)) :
    Pair2 Z 10 (78 + s_z) (84 + s_w) y (nw_o o y u) where
  first hV := ((rh_shell_o o _ _).trans ((hl_holdW y u (vk qf o ⬝ nn u)).pair.first hV)).cast (by omega)
  second_zv q' := (((nw_o_zv o y u (S ⬝ q')).trans (ho (zv q'))).trans (hq.second_zv q')).cast (by omega)
  second_wp X := (((nw_o_wp o y u X).trans (ho (wp_lin X))).trans (hq.second_wp X)).cast (by omega)

theorem Pair2.reload {Z Y₀ q o u R' d : Term} {f s_z s_w : Nat}
    (hq : Pair2 Z f s_z s_w Y₀ q) (ho : ∀ V, Go 1 (o ⬝ V) (q ⬝ V))
    (hRz : ∀ q', Go 11 (R' ⬝ zv q') (vk qf o ⬝ nn u ⬝ zv q'))
    (hRw : ∀ X, Go 9 (R' ⬝ wp_lin X) (vk qf o ⬝ nn u ⬝ wp_lin X)) :
    Pair2 Z 5 (82 + s_z) (86 + s_w) d (FirstReader.hl d R') where
  first hV := (hl_hold d R').w.pair.first hV
  second_zv q' :=
    ((((Go.trans (fun r => hl_second d R' (S ⬝ q') r) (hRz q')).trans
      (fun r => again o u (S ⬝ q') r)).trans (ho (zv q'))).trans
      (hq.second_zv q')).cast (by omega)
  second_wp X :=
    ((((hl_wp d R' X).trans (hRw X)).trans (vk_wp o u X)).trans (ho (wp_lin X)) |>.trans
      (hq.second_wp X)).cast (by omega)

/-! ## Decrement, reload, full pass, and endlessness -/

theorem dec_step {m f s_z s_w w wf : Nat} {y q : Term}
    (hy : Ln (ba S C_zero) w wf y) (hq : Pair2 (Z (D m)) f s_z s_w (mu y) q) :
    ∃ q', Pair2 (Z (D m)) 10 (78 + s_z) (84 + s_w) y q' ∧
      Go (295 + f + w + wf + s_z) (Z (D m) ⬝ zv q) (Z (D m) ⬝ zv q') := by
  obtain ⟨o, hzv, ho⟩ := tb_new_zv (A1 (D m)) q
  have hdown : Go (62 + f) (Z (D m) ⬝ zv q) (mu y ⬝ vk qf o) :=
    (hzv.trans (hq.first (pk_vb _ : Pk 4 (vk qf o)))).cast (by omega)
  -- `letter_store` produces a `u` depending on `V = vk qf o`, independent of `r`:
  -- Wait: `StoreC` quantifies over `r`, so let's construct `q'` cleanly using `mu_write` + `hy` directly,
  -- or note that `u` does not depend on `r`!
  -- Actually let's use `Go` with `u` extracted from `letter_store` on `r = []`? No, `StoreC` is existential inside `∀ r`,
  -- so let's use `mu_write`, `hy`, `SameCopy.base_rule`, `ly_rule` at `r = []` and lift via `over`!
  have hstore : ∃ u, Go (62 + w + wf) (mu y ⬝ vk qf o)
      (vk qf o ⬝ nn u ⬝ (fm y ⬝ nn u ⬝ (vk qf o ⬝ nn u))) := by
    obtain ⟨u, r', _, hst⟩ := letter_store hy (vk qf o) []
    exact ⟨u, go_of ⟨r', hst⟩⟩
  obtain ⟨u, hst⟩ := hstore
  refine ⟨nw_o o y u, hq.nw_o ho, ?_⟩
  exact ((((hdown.trans hst).trans (back_o o y u)).trans (ho (zv (nw_o o y u)))).trans
    (hq.second_zv (nw_o o y u))).cast (by omega)

theorem dec_steps (m : Nat) : ∀ (k : Nat) {f s_z s_w : Nat} {q : Term},
    Pair2 (Z (D m)) f s_z s_w (mus (ba S C_zero) k) q →
    ∃ q' f' s_z' s_w' n, Pair2 (Z (D m)) f' s_z' s_w' (ba S C_zero) q' ∧
      Go n (Z (D m) ⬝ zv q) (Z (D m) ⬝ zv q')
  | 0, f, s_z, s_w, q, hq => ⟨q, f, s_z, s_w, 0, hq, Go.refl _⟩
  | k + 1, _, _, _, _, hq => by
    obtain ⟨q₁, hq₁, h1⟩ := dec_step (nu_mus (ba S C_zero) k).ln hq
    obtain ⟨q', f', s_z', s_w', n, hq', h2⟩ := dec_steps m k hq₁
    exact ⟨q', f', s_z', s_w', _, hq', h1.trans h2⟩

theorem zero_reload {m f s_z s_w : Nat} {q : Term}
    (hq : Pair2 (Z (D m)) f s_z s_w (ba S C_zero) q) :
    ∃ q' n, 1 ≤ n ∧ Pair2 (Z (D m)) 5 (82 + s_z) (86 + s_w) (D m) q' ∧
      Go n (Z (D m) ⬝ zv q) (Z (D m) ⬝ zv q') := by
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
  exact ⟨hl (D m) R', _, by omega, hq',
    ((((((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans h7).trans h8).trans h9).trans h10⟩

/-- **Full inductive pass**: from any pair `q` satisfying the 2-channel contract with first side `D m`,
the head run performs `m` decrements and reloads `D m`, landing in a new pair `q'` satisfying the
same 2-channel contract (in at least 1 step). -/
theorem full_pass (m : Nat) {f s_z s_w : Nat} {q : Term}
    (hq : Pair2 (Z (D m)) f s_z s_w (D m) q) :
    ∃ q' s_z' s_w' n, 1 ≤ n ∧ Pair2 (Z (D m)) 5 s_z' s_w' (D m) q' ∧
      Go n (Z (D m) ⬝ zv q) (Z (D m) ⬝ zv q') := by
  obtain ⟨q₁, _, _, _, n₁, hq₁, h1⟩ := dec_steps m m hq
  obtain ⟨q', n₂, hn₂, hq', h2⟩ := zero_reload hq₁
  exact ⟨q', _, _, n₁ + n₂, by omega, hq', h1.trans h2⟩

/-- **`k` consecutive full passes** from `start m`, each performing `m` decrements and a reload. -/
theorem k_passes (m : Nat) : ∀ k : Nat,
    ∃ q f s_z s_w n r', k ≤ n ∧ Pair2 (Z (D m)) f s_z s_w (D m) q ∧
      Hd n (start m) (on (Z (D m) ⬝ zv q) r')
  | 0 => by
    let q0 := hl (D m) (Z (D m))
    have hq0 : Pair2 (Z (D m)) 5 10 8 (D m) q0 := Pair2.hl (D m) (Z (D m))
    obtain ⟨r₁, h1⟩ := ReusedLoop.start q0 []
    obtain ⟨r₂, h2⟩ := hq0.second_zv q0 r₁
    exact ⟨q0, 5, 10, 8, 26, r₂, Nat.zero_le _, hq0, h1.trans h2⟩
  | k + 1 => by
    obtain ⟨q, _, _, _, n₁, r₁, hn₁, hq, h1⟩ := k_passes m k
    obtain ⟨q', _, _, n₂, hn₂, hq', h2⟩ := full_pass m hq
    obtain ⟨r₂, h2'⟩ := h2 r₁
    exact ⟨q', 5, _, _, n₁ + n₂, r₂, by omega, hq', h1.trans h2'⟩

/-- **Endlessness theorem**: for every `m ≥ 0` and every `N : Nat`, the head reduction of the pure-S
term `start m` runs for at least `N` steps. -/
theorem endless (m N : Nat) : ∃ n t, N ≤ n ∧ Hd n (start m) t := by
  obtain ⟨q, _, _, _, n, r', hn, _, h⟩ := k_passes m N
  exact ⟨n, on (Z (D m) ⬝ zv q) r', hn, h⟩

end Step2Reload
