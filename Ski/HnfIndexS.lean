import Ski.SI4HnfIndex

/-!
# A finite algebra that decides head normal forms of pure `S` has at least 35 elements

`SI4HnfIndex.si_hnf_index_ge_43` bounds from below the size of an applicative algebra that decides
the existence of a weak head normal form on closed `{S, I}` terms.  Its 43 witnesses begin with 35
terms built from `S` alone, and its 16 separating contexts are built from `S` alone.  So the same
certificate, cut to those 35 terms, bounds the algebras for pure `S`:

* `s_hnf_index_ge_35`: every applicative algebra that decides `HasWhnf` on closed pure-`S` terms
  has at least 35 elements.

The 35-state automaton of Barendregt, Endrullis, Klop and Waldmann, proved correct in
`Ski.HnfS`/`Ski.HnfSound`, is such an algebra; this module does not restate that.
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

end HnfIndexS
