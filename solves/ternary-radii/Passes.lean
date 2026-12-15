import Charges
namespace Ternary.Quad.Radii
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

variable (P : Plan) {J : Type} [Fintype J] {p q v : Point J} {u : Rows J}
variable {d D m : ℕ} {b h : ℚ}

abbrev Locks (m : ℕ) := (Fin P.r × Fin 2) ⊕ (Fin m × Fin 2)
def lock (u : Rows J) (m : ℕ) : Locks P m → Point J :=
  Sum.elim (front u P.r) (fun x => test (query u (P.s+1+x.1.val) x.2.castSucc))

def meters (u : Rows J) (x : Index P × Color) : Point J :=
  (price P x.1)⁻¹ • test (query u (row P x.1) x.2)

lemma trace (u : Rows J) (m : ℕ) (hm : m ≤ P.B-P.s) :
    TraceBound (lock P u m) (meters P u) (charge P m) := by
  intro p d hp hd
  let U (x : Index P × Color) := freePrice P m x.1 • projected p (query u (row P x.1) x.2)
  refine ⟨U,?_,?_⟩
  · unfold energy
    rw [Fintype.sum_prod_type]
    calc
      _ ≤ ∑ i, (freePrice P m i)^2 * d := by
        apply sum_le_sum
        intro i _
        simp only [U,scale_norm,← mul_sum]
        exact mul_le_mul_of_nonneg_left (row_energy u hp hd (row P i)) (sq_nonneg _)
      _ ≤ _ := by
        rw [← sum_mul,mul_comm]
        exact mul_le_mul_of_nonneg_left (total_cost P m hm) (Nat.cast_nonneg _)
  · intro v hv hz ha
    apply sum_congr rfl
    rintro ⟨i,c⟩ _
    simp only [meters,U,scale_stat,stat_on_live hv hz,freePrice]
    split
    · rename_i h
      have he : P.s+1 ≤ row P i := by
        have := P.sb
        have := P.maxB
        rcases i with j|j|j <;> simp only [row,Sum.elim_inl,Sum.elim_inr] <;> omega
      have ht : ∀ z : Fin 2, stat (test (query u (row P i) z.castSucc)) v = 0 := by
        intro z
        have hh := ha (.inr (⟨row P i-(P.s+1),by omega⟩,z))
        simp only [lock,Sum.elim_inr,show P.s+1+(row P i-(P.s+1))=row P i by omega] at hh
        exact hh
      rw [zero_test u hz _ ht c, mul_zero,mul_zero]
    · rfl


def base (u : Rows J) (p : Point J) (x : Index P × Color) := stat (meters P u x) p

structure Frame (u : Rows J) (p q : Point J) (d : ℕ) (b h : ℚ) : Prop where
  valid : Valid q
  refines : Refines q p
  first : ∀ i, 0 < i → i ≤ P.r → ∀ c, massAt u q i c = massAt u p i c
  bounds : ∀ x, |err (meters P u) (base P u p) q x| ≤ 1
  reserve : bank (meters P u) (base P u p) q b ≤ h + b*P.L
  size : Budget q d ∨ stat (loss q) q ≤ P.L

lemma start (u : Rows J) (hp : Valid p) (hs : Budget p 1260) :
    Frame P u p p 1260 0 0 := by
  refine ⟨hp,fun _ _ => id,fun _ _ _ _ => rfl,?_,?_,.inl hs⟩
  · intro x
    simp [err,base]
  · simp [bank,risk,err,base]

def Step (d D m : ℕ) (b h B H : ℚ) : Prop :=
  m ≤ P.B-P.s ∧ 0 < B ∧ b ≤ B ∧ charge P m ≤ B ∧ h ≤ H ∧
  h + (B-b)*((d:ℚ)/2-P.L) ≤ H ∧
  (D+1 : ℚ)*charge P m ≤ (D+1-(2*P.r+2*(m:ℚ))-H)*B ∧
  2*P.r+2*(m:ℚ)+H < D+1

instance (d D m : ℕ) (b h B H : ℚ) : Decidable (Step P d D m b h B H) := by
  unfold Step
  infer_instance

lemma next (hf : Frame P u p q d b h) (D m : ℕ) (B H : ℚ) (hstep : Step P d D m b h B H) :
    ∃ z, Frame P u p z D B H := by
  obtain ⟨hm,hB,hb,hs,hh,hV,h1,h2⟩ := hstep
  have hlim : bank (meters P u) (base P u p) q B ≤ H + B*P.L := by
    have hc := hf.reserve
    unfold bank at *
    rcases hf.size with sz|sz
    · linarith only [hc,hV,mul_le_mul_of_nonneg_left (total_expense hf.valid sz) (sub_nonneg.mpr hb)]
    · linarith only [hc,hh,mul_le_mul_of_nonneg_left sz (sub_nonneg.mpr hb)]
  have he : (Fintype.card (Locks P m) : ℚ) = 2*P.r+2*m := by
    simp only [Locks,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    push_cast
    ring
  obtain ⟨z,hz,hr,ha,hg,hk,hf'⟩ := phase hf.valid hf.bounds (lock P u m) hB hs (trace P u m hm)
    D H P.L hlim (by rw [he]; exact h1) (by rw [he]; exact h2)
  refine ⟨z,hz,hr.trans hf.refines,?_,hg,hk,hf'⟩
  intro i hi ht c
  exact (first_two u hf.valid hz (fun x => ha (.inl x)) i hi ht c).trans (hf.first i hi ht c)


#print axioms next
end
end Ternary.Quad.Radii
