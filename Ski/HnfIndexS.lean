import Ski.SI4HnfIndex

/-!
# A finite algebra that decides head normal forms of pure `S` has at least 35 elements

`SI4HnfIndex.si_hnf_index_ge_43` bounds from below the size of an applicative algebra that decides
the existence of a weak head normal form on closed `{S, I}` terms.  Its 43 witnesses begin with 35
terms built from `S` alone, and its 16 separating contexts are built from `S` alone.  So the same
certificate, cut to those 35 terms, bounds the algebras for pure `S`:

* `s_hnf_index_ge_35`: every applicative algebra that decides `HasWhnf` on closed pure-`S` terms
  has at least 35 elements.

* `alg35`, `s_hnf_index_eq_35`: the 35-state automaton of Barendregt, Endrullis, Klop and
  Waldmann is such an algebra, so 35 is the least size.
-/

namespace HnfIndexS
open Term HnfS SI4HnfIndex

/-- An `N`-element applicative algebra deciding `HasWhnf` on closed pure-`S` terms. -/
structure HnfAlgS (N : Nat) where
  mul : Fin N → Fin N → Fin N
  val : Term → Fin N
  val_app : ∀ a b, val (a ⬝ b) = mul (val a) (val b)
  acc : Fin N → Bool
  decides : ∀ t, PureS t → (HasWhnf t ↔ acc (val t) = true)

theorem HnfAlgS.val_plug_congr {N : Nat} (A : HnfAlgS N) (c : SICtx) {u v : Term}
    (h : A.val u = A.val v) : A.val (c.plug u) = A.val (c.plug v) := by
  induction c with
  | hole => exact h
  | appL c r ih => simp only [SICtx.plug, A.val_app, ih]
  | appR l c ih => simp only [SICtx.plug, A.val_app, ih]

/-- The first 35 witnesses of `siClique43`: those built from `S` alone. -/
def sClique35 : List Term := siClique43.take 35

/-- The certificate: every witness in every context is a pure-`S` term, and every two witnesses
are separated by some context. -/
def sClique35CertB : Bool :=
  (sClique35.all fun t => siCtxs16.all fun c => isPureSB (c.plug t)) &&
  allPairsSepB (sClique35.map (fun t => siCtxs16.map (fun c => certWhnfB 16 60 (c.plug t))))

theorem sClique35CertB_eq : sClique35CertB = true := by decide +kernel

theorem sClique35_length : sClique35.length = 35 := by decide +kernel

/-- **Pure `S`: at least 35 elements.**  Every applicative algebra that decides the existence of
a weak head normal form on closed pure-`S` terms has at least 35 elements. -/
theorem s_hnf_index_ge_35 (N : Nat) (A : HnfAlgS N) : 35 ≤ N := by
  have hcert := sClique35CertB_eq
  simp only [sClique35CertB, Bool.and_eq_true, List.all_eq_true] at hcert
  have hPure : ∀ t ∈ sClique35, ∀ c ∈ siCtxs16, PureS (c.plug t) :=
    fun t ht c hc => pureS_of_isPureSB (hcert.1 t ht c hc)
  let xs : List Nat := sClique35.map (fun t => (A.val t).val)
  have hlen : xs.length = sClique35.length := List.length_map ..
  have hlt : ∀ x ∈ xs, x < N := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨t, _, rfl⟩
    exact (A.val t).isLt
  have hnd : xs.Nodup := by
    apply nodup_map_of_pairwise_ne (fun t => (A.val t).val) sClique35
    intro i j hi hj hltij heq
    let ss := sClique35.map (fun t => siCtxs16.map (fun c => certWhnfB 16 60 (c.plug t)))
    have hi' : i < ss.length := by simpa [ss] using hi
    have hj' : j < ss.length := by simpa [ss] using hj
    have hpair : sigsSepB ss[i] ss[j] = true :=
      allPairsSepB_getElem ss hcert.2 i j hi' hj' hltij
    simp only [ss, List.getElem_map] at hpair
    rcases exists_ctx_sep_of_sigsSepB 16 60 sClique35[i] sClique35[j] siCtxs16 hpair with
      ⟨c, hc, hsep⟩
    have hpi := hPure _ (List.getElem_mem hi) c hc
    have hpj := hPure _ (List.getElem_mem hj) c hc
    have hplug := A.val_plug_congr c (Fin.ext heq)
    have e := congrArg A.acc hplug
    have hiff : HasWhnf (c.plug sClique35[i]) ↔ HasWhnf (c.plug sClique35[j]) :=
      ⟨fun h => (A.decides _ hpj).mpr (e ▸ (A.decides _ hpi).mp h),
       fun h => (A.decides _ hpi).mpr (e.symm ▸ (A.decides _ hpj).mp h)⟩
    rcases hsep with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h2 (hiff.mp h1)
    · exact h1 (hiff.mpr h2)
  have := nodup_lt_length_le N xs hnd hlt
  have h35 := sClique35_length
  omega

/-! ## An algebra with 35 elements

The 35-state automaton of Barendregt, Endrullis, Klop and Waldmann (`HnfS.dance`, table `δ`) is
an algebra in the sense above, and it decides `HasWhnf` on pure `S` (`HnfS.dance_rejects_iff`
with the soundness of the model).  So 35 is the least size. -/

theorem isPureSB_of_pureS : ∀ {t : Term}, PureS t → isPureSB t = true
  | _, .S => rfl
  | _, .app a b => by simp [isPureSB, isPureSB_of_pureS a, isPureSB_of_pureS b]

/-- The operation of the automaton, on `Fin 35`. -/
def mul35 (a b : Fin 35) : Fin 35 := ⟨δ a.val b.val % 35, Nat.mod_lt _ (by omega)⟩

/-- The state of a term in the automaton (combinators other than `S` get the state of `S`). -/
def val35 : Term → Fin 35
  | .app a b => mul35 (val35 a) (val35 b)
  | _ => 0

theorem delta_lt_35 : ∀ a b : Fin 35, δ a.val b.val < 35 := by decide +kernel

theorem val35_dance : ∀ {t : Term}, PureS t → (val35 t).val = dance t
  | _, .S => rfl
  | _, .app (f := f) (x := x) a b => by
    have h := Nat.mod_eq_of_lt (delta_lt_35 (val35 f) (val35 x))
    simp only [val35_dance a, val35_dance b] at h
    simp only [val35, mul35, dance, val35_dance a, val35_dance b]; exact h

/-- The 35-state automaton as an algebra deciding `HasWhnf` on pure `S`. -/
def alg35 : HnfAlgS 35 where
  mul := mul35
  val := val35
  val_app := fun _ _ => rfl
  acc := fun a => decide (a.val ≠ 34)
  decides := fun t ht => by
    have hd := dance_rejects_iff ht
    rw [decide_eq_true_eq, val35_dance ht]
    constructor
    · intro h e; exact pureS_fold36_no_whnf ht (hd.1 e) h
    · intro h
      apply certWhnfB_sound_true 0 0
      have : fold t ≠ 36 := fun e => h (hd.2 e)
      simp [certWhnfB, isPureSB_of_pureS ht, this]

/-- **Pure `S`: exactly 35.**  An algebra with 35 elements decides `HasWhnf` on closed pure-`S`
terms, and none with fewer does. -/
theorem s_hnf_index_eq_35 : Nonempty (HnfAlgS 35) ∧ ∀ N, HnfAlgS N → 35 ≤ N :=
  ⟨⟨alg35⟩, fun N A => s_hnf_index_ge_35 N A⟩

end HnfIndexS
