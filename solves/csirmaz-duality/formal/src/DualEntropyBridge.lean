import MMRVFinite
import PolymatroidDual

/-! Apply the abstract rank stability bound to the polymatroid dual of
the normalized joint entropy of a scheme for the dual access structure. -/
namespace CsirmazAudit.Counterexample175
open Finset

def dualAccess (S : Finset Person) : Prop := rank Sᶜ ≠ 89

def liftShares {P : Type} [DecidableEq P] (S : Finset P) : Finset (Option P) := S.image some

@[simp] theorem mem_liftShares {P : Type} [DecidableEq P] (S : Finset P) (p : P) :
    some p ∈ liftShares S ↔ p ∈ S := by simp [liftShares]

@[simp] theorem none_notMem_liftShares {P : Type} [DecidableEq P] (S : Finset P) :
    none ∉ liftShares S := by simp [liftShares]

theorem liftShares_insert {P : Type} [DecidableEq P] (S : Finset P) (p : P) :
    liftShares (insert p S) = insert (some p) (liftShares S) := Finset.image_insert _ _ _

theorem liftShares_mono {P : Type} [DecidableEq P] : Monotone (liftShares (P := P)) :=
  fun _ _ incl ↦ Finset.image_subset_image incl

private theorem liftShares_compl {P : Type} [Fintype P] [DecidableEq P] (S : Finset P) :
    (liftShares S)ᶜ = insert none (liftShares Sᶜ) := by
  ext p
  cases p <;> simp

private theorem secret_liftShares_compl {P : Type} [Fintype P] [DecidableEq P] (S : Finset P) :
    (insert none (liftShares S))ᶜ = liftShares Sᶜ := by
  ext p
  cases p <;> simp

private theorem liftShares_sum {P : Type} [DecidableEq P] (h : Finset (Option P) → ℝ)
    (S : Finset P) : (∑ p ∈ liftShares S, h {p}) = ∑ p ∈ S, h {some p} := by
  exact Finset.sum_image (fun _ _ _ _ e ↦ Option.some.inj e)

private theorem blocks_compl (m : ℕ) (hm : m < 32) :
    blocks (31-m) = (blocks m)ᶜ := by
  have e : ∀ (m : Fin 32) (i : Fin 5), (31 - m.val).testBit i.val = !(m.val.testBit i.val) := by decide
  ext p
  simp only [blocks, groups, mem_filter, mem_univ, true_and, mem_compl, e ⟨m,hm⟩]
  simp

private def blockWeights (h : Finset (Option Person) → ℝ) (i : Fin 5) : ℝ :=
  ∑ p : Person, if p.1 = i then h {some p} else 0

private theorem block_sum (h : Finset (Option Person) → ℝ) (m : ℕ) :
    blockSum (blockWeights h) m = ∑ p ∈ blocks m, h {some p} := by
  have first : blockSum (blockWeights h) m = ∑ i ∈ groups m, blockWeights h i := by
    rw [groups, Finset.sum_filter]
    simp [blockSum, Fin.sum_univ_succ, add_assoc]
  rw [first]
  unfold blockWeights blocks
  rw [Finset.sum_filter, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  by_cases m : p.1 ∈ groups m
  · rw [if_pos m, Finset.sum_eq_single p.1]
    · simp
    · intro b _ e
      simp [Ne.symm e]
    · exact fun e ↦ False.elim (e m)
  · rw [if_neg m]
    apply Finset.sum_eq_zero
    intro b hb
    have ne : p.1 ≠ b := fun e ↦ m (e ▸ hb)
    rw [if_neg ne]

private theorem complementary_block (h : Finset (Option Person) → ℝ) (m : ℕ) (hm : m < 32) :
    dualProfile h (liftShares (blocks (31-m))) - dualProfile h (liftShares univ) +
        blockSum (blockWeights h) m =
      h (insert none (liftShares (blocks m))) - h {none} := by
  rw [blocks_compl m hm, block_sum]
  simp only [dualProfile, liftShares_compl, compl_compl, compl_univ, liftShares_sum]
  have empty : liftShares (∅ : Finset Person) = ∅ := rfl
  rw [empty, Finset.insert_empty]
  have sum : (∑ p ∈ (blocks m)ᶜ, h {some p}) + (∑ p ∈ blocks m, h {some p}) =
      ∑ p : Person, h {some p} := Finset.sum_compl_add_sum _ _
  linarith

open scoped Classical in
set_option maxHeartbeats 4000000 in
theorem normalized_dual_bound (h : Finset (Option Person) → ℝ) (δ : ℝ)
    (zero : h ∅ = 0) (secret : h {none} = 1) (mon : Monotone h)
    (sub : ∀ A B, h (A ∪ B) + h (A ∩ B) ≤ h A + h B)
    (access : ∀ A : Finset Person, h (insert none (liftShares A)) =
      h (liftShares A) + if dualAccess A then 0 else 1)
    (share : ∀ p, h {some p} ≤ 1 + δ)
    (entropic_mmrv : 0 ≤ mmrv (fun m ↦ h (insert none (liftShares (blocks m))) - h {none})) :
    1 + 1 / 1925 ≤ 1 + δ := by
  classical
  let d := dualProfile h
  let g (A : Finset Person) := d (liftShares A)
  let gs (A : Finset Person) := d (insert none (liftShares A))
  have dmon : Monotone d := dualProfile_mono zero mon sub
  have dsub := dualProfile_submod sub
  have ddr := diminishingReturns dmon dsub
  have gzero : g ∅ = 0 := dualProfile_empty h
  have gmon : Monotone g := dmon.comp liftShares_mono
  have secrets (A : Finset Person) : g A ≤ gs A := dmon (subset_insert _ _)
  have access' (A : Finset Person) : gs A = g A + if rank A = 89 then 0 else 1 := by
    dsimp only [gs,g,d]
    rw [dualProfile, dualProfile, liftShares_compl, secret_liftShares_compl,
      Finset.sum_insert (none_notMem_liftShares A), secret, access Aᶜ]
    by_cases state : rank A = 89
    · have bad : ¬ dualAccess Aᶜ := by simpa [dualAccess] using state
      rw [if_neg bad, if_pos state]
      ring
    · have good : dualAccess Aᶜ := by simpa [dualAccess] using state
      rw [if_pos good, if_neg state]
      ring
  have dr (A B : Finset Person) (i : Person) (incl : A ⊆ B) :
      g (insert i B) - g B ≤ g (insert i A) - g A := by
    simp only [g,liftShares_insert]
    exact ddr _ _ _ (liftShares_mono incl)
  have ds (A B : Finset Person) (i : Person) (incl : A ⊆ B) :
      gs (insert i B) - gs B ≤ gs (insert i A) - gs A := by
    simp only [gs,liftShares_insert, insert_comm none (some i)]
    exact ddr _ _ _ (Finset.insert_subset_insert _ (liftShares_mono incl))
  have gsmon : Monotone gs := fun _ _ incl ↦ dmon (Finset.insert_subset_insert _ (liftShares_mono incl))
  have step (A : Finset Person) (i : Person) : g (insert i A) ≤ g A + (1 + δ) := by
    by_cases m : i ∈ A
    · rw [insert_eq_of_mem m]
      have hn : 0 ≤ h {some i} := by
        simpa [zero] using mon (empty_subset ({some i} : Finset (Option Person)))
      linarith [share i]
    · have hstep := (dualProfile_step_le mon (liftShares A) (some i) (by simpa using m)).trans (share i)
      simp only [g,liftShares_insert]
      linarith
  apply dual_bound g gs δ gzero gmon secrets access' dr ds gsmon step (blockWeights h) (g univ)
  have identity (m : ℕ) (hm : m < 32) :
      g (blocks (31-m)) - g univ + blockSum (blockWeights h) m =
        h (insert none (liftShares (blocks m))) - h {none} := complementary_block h m hm
  simp only [mmrv,info,Nat.reduceOr] at entropic_mmrv ⊢
  rw [identity 5 (by decide), identity 6 (by decide), identity 7 (by decide),
    identity 4 (by decide), identity 3 (by decide), identity 1 (by decide),
    identity 2 (by decide), identity 10 (by decide), identity 12 (by decide),
    identity 14 (by decide), identity 8 (by decide), identity 18 (by decide),
    identity 20 (by decide), identity 22 (by decide), identity 16 (by decide),
    identity 24 (by decide), identity 0 (by decide)]
  exact entropic_mmrv

#print axioms normalized_dual_bound
end CsirmazAudit.Counterexample175
