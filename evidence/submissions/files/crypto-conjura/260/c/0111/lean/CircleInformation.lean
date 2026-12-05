import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace CircleInformation

variable {ι : Type*} [DecidableEq ι]

/-- The finite Shannon monotonicity and submodularity requirements. -/
structure IsShannon (h : Finset ι → ℝ) : Prop where
  zero : h ∅ = 0
  mono : Monotone h
  submodular : ∀ s t, h (s ∪ t) + h (s ∩ t) ≤ h s + h t

def cond (h : Finset ι → ℝ) (a t : Finset ι) : ℝ := h (a ∪ t) - h t

def cmi (h : Finset ι → ℝ) (a b t : Finset ι) : ℝ :=
  h (a ∪ t) + h (b ∪ t) - h (a ∪ b ∪ t) - h t

variable (h : Finset ι → ℝ)

theorem mutual_symm (a b t : Finset ι) : cmi h a b t = cmi h b a t := by
  unfold cmi
  rw [show a ∪ b = b ∪ a from Finset.union_comm _ _]
  ring

theorem mutual_chain (a b c t : Finset ι) :
    cmi h a (b ∪ c) t = cmi h a b t + cmi h a c (b ∪ t) := by
  simp only [cmi, Finset.union_assoc, Finset.union_left_comm, Finset.union_comm]
  ring

theorem mutual_nonneg (hh : IsShannon h) (a b t : Finset ι) : 0 ≤ cmi h a b t := by
  have hs := hh.submodular (a ∪ t) (b ∪ t)
  have ht := hh.mono (show t ⊆ (a ∪ t) ∩ (b ∪ t) from by
    intro i hi
    simp [hi])
  have hu : (a ∪ t) ∪ (b ∪ t) = a ∪ b ∪ t := by
    ext i
    simp only [Finset.mem_union]
    tauto
  rw [hu] at hs
  unfold cmi
  linarith

theorem cond_subadditive (hh : IsShannon h) (a b t : Finset ι) :
    cond h (a ∪ b) t ≤ cond h a t + cond h b t := by
  have hs := mutual_nonneg h hh a b t
  unfold cmi at hs
  unfold cond
  linarith

theorem mutual_cond (a b t : Finset ι) :
    cmi h a b t = cond h a t - cond h a (b ∪ t) := by
  simp [cmi, cond, Finset.union_assoc]
  ring

theorem mutual_add_right (hh : IsShannon h) (a b c t : Finset ι) :
    cmi h a c t ≤ cmi h a b t + cmi h a c (b ∪ t) := by
  have h1 := mutual_nonneg h hh a b (c ∪ t)
  have h2 := mutual_chain h a b c t
  have h3 := mutual_chain h a c b t
  rw [Finset.union_comm c b] at h3
  linarith

theorem mutual_add_left (hh : IsShannon h) (a b c t : Finset ι) :
    cmi h c a t ≤ cmi h b a t + cmi h c a (b ∪ t) := by
  simpa only [mutual_symm h c a t, mutual_symm h b a t, mutual_symm h c a (b ∪ t)]
    using mutual_add_right h hh a b c t

/-- A Shannon calculation for a tuple of conditional copies. The two adjoined
terms are bounded from the conditional-product law in the probabilistic proof. -/
theorem copyCorrelation (hh : IsShannon h) (a b c d e u t : Finset ι) (α β : ℝ)
    (hα : cmi h u (c ∪ e ∪ b) (a ∪ t) ≤ α)
    (hβ : cmi h u a (d ∪ (c ∪ (e ∪ t))) ≤ β) :
    cmi h u b t ≤ cmi h a c t + cmi h b e (c ∪ t) +
      cmi h a d (c ∪ (e ∪ t)) + α + β := by
  have s1 := mutual_add_right h hh u c b t
  have s2 := mutual_add_left h hh c a u t
  have s3 := mutual_add_left h hh b e u (c ∪ t)
  rw [mutual_symm h e b (c ∪ t)] at s3
  have s4 := mutual_add_right h hh u a b (c ∪ (e ∪ t))
  have s5 := mutual_add_right h hh a d u (c ∪ (e ∪ t))
  rw [mutual_symm h a u (c ∪ (e ∪ t)),
    mutual_symm h a u (d ∪ (c ∪ (e ∪ t)))] at s5
  have s6 := mutual_chain h u (c ∪ e) b (a ∪ t)
  have s7 := mutual_chain h u c e (a ∪ t)
  have sn := mutual_nonneg h hh u e (c ∪ (a ∪ t))
  simp only [Finset.union_assoc, Finset.union_left_comm, Finset.union_comm] at *
  linarith

/-- The two sample-dependent entropy bounds imply the sharpened four-sample
inequality. The separate chain argument makes each scalar premise auditable. -/
theorem fourSampleArithmetic (ab ad ρ α β joint : ℝ)
    (hl : 4 * ab - 3 * ρ - 6 * (α + β) ≤ joint)
    (hu : joint ≤ ad + 4 * β) :
    4 * ab ≤ ad + 3 * ρ + 6 * α + 10 * β := by
  linarith

#print axioms mutual_nonneg
#print axioms copyCorrelation
#print axioms fourSampleArithmetic

end CircleInformation
