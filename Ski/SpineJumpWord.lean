import Ski.SDynamicsHighGrowth

/-!
# Exact jump words of head runs

`J t n` is the list of the first `n` spine-length jumps of the head run of `t`, as integers.
A *skeleton* is a term in which `K` and `I` stand for two unknown terms; `nxt` never fires them.
`seg` says: while each of `n` head steps fires an `S`-redex of the skeleton itself (head `S` with three
arguments in the skeleton) and the last state is `S`-headed, every instance of it, with any
arguments appended, has the same jumps.  The kernel then computes jump words of parametric
phases from skeletons.
-/

open Term

namespace SpineJumpWord
open FireSemidec FireUnbounded
open HeadRec (apps)
open SDynamicsMin (headArgs apps_headArgs orb_S_apps spineLen_apps_add)
open SDynamicsGrowth (apps_append)

/-- The first `n` jumps of the head run of `t`. -/
def J : Term → Nat → List Int
  | _, 0 => []
  | t, n + 1 => ((spineLen (nxt t) : Int) - (spineLen t : Int)) :: J (nxt t) n

theorem J_length : ∀ (n : Nat) (t : Term), (J t n).length = n
  | 0, _ => rfl
  | n + 1, t => by simp [J, J_length n]

theorem J_add : ∀ (a b : Nat) (t : Term), J t (a + b) = J t a ++ J (orb a t) b
  | 0, b, t => by rw [Nat.zero_add]; rfl
  | a + 1, b, t => by
    rw [show a + 1 + b = (a + b) + 1 by omega]
    show _ :: J (nxt t) (a + b) = (_ :: J (nxt t) a) ++ J (orb a (nxt t)) b
    rw [J_add a b (nxt t)]; rfl

/-- Put `k` for the mark `K` and `i` for the mark `I`. -/
def sub (k i : Term) : Term → Term
  | .S => S
  | .K => k
  | .I => i
  | .app f x => sub k i f ⬝ sub k i x

theorem sub_apps (k i : Term) : ∀ (L : List Term) (f : Term),
    sub k i (apps f L) = apps (sub k i f) (L.map (sub k i))
  | [], _ => rfl
  | a :: L, f => by
    show sub k i (apps (f ⬝ a) L) = apps (sub k i f ⬝ sub k i a) (L.map (sub k i))
    rw [sub_apps k i L (f ⬝ a)]; rfl

/-- The head step of a skeleton, when its head is `S` with three arguments. -/
def hs? (t : Term) : Option Term :=
  match headArgs t with
  | (.S, a :: b :: c :: L) => some (apps (a ⬝ c ⬝ (b ⬝ c)) L)
  | _ => none

theorem hs?_form {t u : Term} (h : hs? t = some u) :
    ∃ a b c L, t = apps (S ⬝ a ⬝ b ⬝ c) L ∧ u = apps (a ⬝ c ⬝ (b ⬝ c)) L := by
  have e := apps_headArgs t
  unfold hs? at h
  generalize headArgs t = p at h e
  obtain ⟨hd, args⟩ := p
  match hd, args, h, e with
  | .S, a :: b :: c :: L, h, e =>
    refine ⟨a, b, c, L, e.symm, ?_⟩
    simp at h; exact h.symm

/-- The head of `t` is `S`. -/
def headS (t : Term) : Bool := (headArgs t).1 == S

theorem headS_of_hs? {t u : Term} (h : hs? t = some u) : headS t = true := by
  unfold hs? at h; unfold headS
  generalize headArgs t = p at h
  obtain ⟨hd, args⟩ := p
  match hd, args, h with
  | .S, _ :: _ :: _ :: _, _ => rfl

theorem nxt_of_hs? {t u : Term} (h : hs? t = some u) : nxt t = u := by
  obtain ⟨a, b, c, L, rfl, rfl⟩ := hs?_form h
  exact orb_S_apps a b c L

theorem nxt_inst (k i : Term) {t u : Term} (h : hs? t = some u) (M : List Term) :
    nxt (apps (sub k i t) M) = apps (sub k i u) M := by
  obtain ⟨a, b, c, L, rfl, rfl⟩ := hs?_form h
  rw [sub_apps, sub_apps, ← apps_append, ← apps_append]
  exact orb_S_apps _ _ _ _

theorem spineLen_inst (k i : Term) {t : Term} (h : headS t = true) (M : List Term) :
    spineLen (apps (sub k i t) M) = spineLen t + M.length := by
  have e := apps_headArgs t
  unfold headS at h
  generalize headArgs t = p at h e
  obtain ⟨hd, args⟩ := p
  have hd' : hd = S := by simpa using h
  subst hd'
  subst e
  rw [sub_apps, spineLen_apps_add, spineLen_apps_add, spineLen_apps_add]
  simp [sub, spineLen]

/-- Each of the first `n` head steps fires an `S`-redex of the skeleton itself, and the last state
is `S`-headed.  (Merely staying `S`-headed is not enough: the skeleton `S` alone fails `okN 1`.) -/
def okN : Nat → Term → Bool
  | 0, s => headS s
  | n + 1, s => match hs? s with
    | some u => okN n u
    | none => false

theorem headS_of_okN : ∀ (n : Nat) (s : Term), okN n s = true → headS s = true
  | 0, _, h => h
  | n + 1, s, h => by
    unfold okN at h
    cases hu : hs? s with
    | none => rw [hu] at h; exact Bool.noConfusion h
    | some u => exact headS_of_hs? hu

/-- **Segment law.**  If `okN n s` holds, then every instance of
it, with any list `M` appended, runs in parallel and has the same jumps. -/
theorem seg (k i : Term) : ∀ (n : Nat) (s : Term) (M : List Term), okN n s = true →
    orb n (apps (sub k i s) M) = apps (sub k i (orb n s)) M ∧
    J (apps (sub k i s) M) n = J s n
  | 0, _, _, _ => ⟨rfl, rfl⟩
  | n + 1, s, M, h => by
    cases hu : hs? s with
    | none => unfold okN at h; rw [hu] at h; exact Bool.noConfusion h
    | some u =>
      have hn : okN n u = true := by unfold okN at h; rw [hu] at h; exact h
      have e1 := nxt_inst k i hu M
      have e2 := nxt_of_hs? hu
      obtain ⟨ih1, ih2⟩ := seg k i n u M hn
      refine ⟨?_, ?_⟩
      · show orb n (nxt (apps (sub k i s) M)) = apps (sub k i (orb n (nxt s))) M
        rw [e1, e2]; exact ih1
      · show _ :: J (nxt (apps (sub k i s) M)) n = _ :: J (nxt s) n
        rw [e1, e2, ih2, spineLen_inst k i (headS_of_hs? hu) M,
          spineLen_inst k i (headS_of_okN n u hn) M]
        congr 1; omega

/-- `J` lists the differences of consecutive spine lengths along `orb`. -/
theorem J_eq_map : ∀ (n : Nat) (t : Term),
    J t n = (List.range n).map
      (fun j => (spineLen (orb (j + 1) t) : Int) - (spineLen (orb j t) : Int))
  | 0, _ => rfl
  | n + 1, t => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    show _ :: J (nxt t) n = _
    rw [J_eq_map n (nxt t)]; rfl

end SpineJumpWord
