import Diagonal
namespace NestedCut.Four
open MeasureTheory
noncomputable section
set_option maxHeartbeats 1500000

namespace SDP
open Finset

variable {α : Type} [DecidableEq α]


open Filter Topology
variable {β : Type} [Fintype β] [Fintype α]

def score (v : Word α → β → ℝ) (L : ℝ) :=
  (1 - ip v A D / (L * count α)) / 2

lemma witness_total : ip (witness (α:=α)) A D = (-2 * Node.t) * count α := by
  rw [← tot_const]
  unfold ip tot
  apply sum_congr rfl
  rintro ⟨i,j,k,l⟩ _
  split
  · exact edge (by assumption)
  · rfl

theorem witness_value (hn : 4 ≤ Fintype.card α) :
    score (witness (α:=α)) (4 + Node.t) = bound := by
  have hn' := count_pos hn
  have hp : 0 < 4 + Node.t := feasible (α:=α) |>.pos
  unfold score bound
  rw [witness_total]
  field_simp
  unfold Node.t
  ring_nf
  nlinarith [sqrt_sq]

lemma scale_eq : 2 * R * bound = 2 + R := by
  unfold R bound
  linear_combination (8/7) * sqrt_sq

theorem finite_bound (hn : 4 ≤ Fintype.card α)
    {v : Word α → β → ℝ} {L : ℝ} (hv : Feasible v L) :
    score v L ≤ bound + (2+s)^2 / (2 * R * (Fintype.card α - (3:ℝ))) := by
  have hL := hv.pos
  have hc := count_pos hn
  have hr := R_pos
  have hk : 0 < (Fintype.card α : ℝ) - 3 := by
    have h4 : (4:ℝ) ≤ Fintype.card α := by exact_mod_cast hn
    linarith
  have he : 2 * R * (L * count α) * ((2+s)^2 / (2 * R * (Fintype.card α - (3:ℝ)))) =
      triples α * ((2+s)^2 * L) := by
    field_simp
    rw [factor]; ring
  have hq : 2 * R * (L * count α) * score v L =
      R * (L * count α - ip v A D) := by
    unfold score
    field_simp
  apply le_of_mul_le_mul_left _ (show 0 < 2 * R * (L * count α) by positivity)
  rw [hq, mul_add, he]
  have hx := (bottom v hv).trans (top v hv)
  linear_combination hx - L * count α * scale_eq

def values (α : Type) [DecidableEq α] [Fintype α] : Set ℝ :=
  {x | ∃ (β : Type) (_ : Fintype β) (v : Word α → β → ℝ) (L : ℝ),
    Feasible v L ∧ x = score v L}

def optimum (n : ℕ) := sSup (values (Fin n))

theorem sandwich {n : ℕ} (hn : 4 ≤ n) :
    bound ≤ optimum n ∧ optimum n ≤ bound + (2+s)^2 / (2 * R * ((n:ℝ) - 3)) := by
  have hn' : 4 ≤ Fintype.card (Fin n) := by simpa
  have h : bound ∈ values (Fin n) :=
    ⟨_, inferInstanceAs (Fintype (Fin n ⊕ Finset (Fin n))), witness,
      4 + Node.t, feasible,(witness_value hn').symm⟩
  have he : ∀ x ∈ values (Fin n), x ≤ bound + (2+s)^2 / (2 * R * ((n:ℝ) - 3)) := by
    rintro _ ⟨β,i,v,L,hv,rfl⟩
    simpa using finite_bound hn' hv
  exact ⟨le_csSup ⟨_,he⟩ h,csSup_le ⟨_,h⟩ he⟩

theorem asymptotic : Tendsto optimum atTop (𝓝 ((5 + 4 * Real.sqrt 2) / 14)) := by
  have hk : Tendsto (fun n : ℕ => (n:ℝ) - 3) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (b+3))]
      with n hn
    change b+3 ≤ (n:ℝ) at hn
    linarith
  have hh := hk.const_mul_atTop (show 0 < 2 * R by linarith [R_pos])
  have ht := tendsto_const_nhds (x:=bound) (f:=atTop (α:=ℕ))
  have hu := ht.add (tendsto_const_nhds (x:=(2+s)^2) |>.div_atTop hh)
  rw [add_zero] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ht hu
    ((eventually_ge_atTop 4).mono fun _ h => (sandwich h).1)
    ((eventually_ge_atTop 4).mono fun _ h => (sandwich h).2)

#print axioms witness_value
#print axioms finite_bound
#print axioms sandwich
#print axioms asymptotic

end SDP

end
end NestedCut.Four
