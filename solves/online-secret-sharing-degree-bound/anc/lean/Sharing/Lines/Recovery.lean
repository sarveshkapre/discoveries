import Sharing.Lines.Code

/-! # An ordinary completion recovers the two line coefficients -/
namespace Ordinary
open Hyper Finset
noncomputable section
open scoped Classical
variable {n : ℕ} [NeZero n] {d h : ℕ} {T : Family n} {e f p : Edge n} {u v w t : Fin n}
variable {F : Type} [Field F] {z : Fin n → F}

variable {I : Edge n} {s s' : Key F h} {r r' : Seed F n d h}

theorem Same.out (a : Same z T I s s' r r') (hv : v ∈ I) (b : e ∈ back T v)
    (j : Bool) (l : Fin h) : output z T s r e j l = output z T s' r' e j l :=
  a _ hv (.inr (.inr (e,j,l))) (by simp [positions,b])

theorem Same.old (a : Same z T I s s' r r') (hv : v ∈ I) (l : Fin h) :
    anchor z T s r v l = anchor z T s' r' v l := by
  by_cases x : (back T v).Nonempty
  · have b : first T v ∈ back T v := selected x
    have q := a.out hv b false l
    simpa [anchor,output,x,(in_back.mp b).2] using q
  · simp only [anchor,if_neg x]
    exact a v hv (.inl l) (by simp [positions,x])

theorem Same.tick (a : Same z T I s s' r r') (g : Valid T d) (he : e ∈ T) (sub : e ⊆ I)
    (hu : u ∈ prev e) (l : Fin h) :
    ticket T r u e l = ticket T r' u e l :=
  a u (sub (in_prev.mp hu).1) (.inr (.inl (idx T u e,l))) (by simp [positions,g.idx_lt he hu])

theorem recover (g : Valid T d) (yes : wins T I)
    (a : Same z T I s s' r r') : s = s' := by
  obtain ⟨e,he,sub⟩ := yes
  have hv := sub (g.mem he)
  have b : e ∈ back T (last e) := in_back.mpr ⟨he,rfl⟩
  have right : s.2 = s'.2 := by
    funext l
    have q := a.out hv b true l
    have same : rightSum z T s r e l = rightSum z T s' r' e l := by
      apply sum_congr rfl
      intro i hi
      rw [a.tick g he sub hi,a.old (sub (in_prev.mp hi).1)]
    simp only [output,if_true,same] at q
    exact sub_left_inj.mp q
  refine Prod.ext ?_ right
  funext l
  have same : leftSum T r e l = leftSum T r' e l := by
    apply sum_congr rfl
    exact fun _ hi ↦ a.tick g he sub hi _
  have q := a.out hv b false l
  simpa [output,same,proj,right] using q

end
end Ordinary
