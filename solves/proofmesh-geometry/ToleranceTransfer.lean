import MovingTriangles

/- How far must a proximity query expand if the input vertices and travel change? -/
namespace ProofMesh.Spec

noncomputable def coord (m : Mesh) (i : Nat) (k : Axis) : ℝ :=
  ((m.point i).coord k : ℝ) / m.denominator

def NearVertices (m n : Mesh) (f : Face) (e : ℝ) : Prop :=
  ∀ i ∈ f.ids, ∀ k, |coord n i k - coord m i k| ≤ e

private theorem blendBound (u : Weights) (hu : u.InSimplex)
    (a b c e : ℝ) (ha : |a| ≤ e) (hb : |b| ≤ e) (hc : |c| ≤ e) :
    |mix u a b c| ≤ e := by
  have bound (w d : ℝ) (hw : 0 ≤ w) (hd : |d| ≤ e) : |w*d| ≤ w*e := by
    rw [abs_mul,abs_of_nonneg hw]
    exact mul_le_mul_of_nonneg_left hd hw
  obtain ⟨u₁,u₂,u₃,h⟩ := hu
  unfold mix
  calc
    _ ≤ (|u.a*a| + |u.b*b|) + |u.c*c| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ (u.a*e + u.b*e) + u.c*e := add_le_add
      (add_le_add (bound _ _ u₁ ha) (bound _ _ u₂ hb)) (bound _ _ u₃ hc)
    _ = e := by rw [← add_mul,← add_mul,h,one_mul]

theorem locationBound (m n : Mesh) (f : Face) (u : Weights) (hu : u.InSimplex)
    (e : ℝ) (h : NearVertices m n f e) (k : Axis) :
    |location n f u k / n.denominator - location m f u k / m.denominator| ≤ e := by
  have hb := blendBound u hu _ _ _ e (h f.a (by simp [Face.ids]) k)
    (h f.b (by simp [Face.ids]) k) (h f.c (by simp [Face.ids]) k)
  convert hb using 2
  unfold location mix coord
  ring

theorem transfer_contact (p q : Sweep) (a b : Face) (t ea eb ed : ℝ)
    (ha : NearVertices p.moving q.moving a ea)
    (hb : NearVertices p.fixed q.fixed b eb)
    (hd : ∀ k, |(q.travel.component k:ℝ) - p.travel.component k| ≤ ed)
    (he : (p.tolerance:ℝ) + ea + eb + t*ed ≤ q.tolerance)
    (hc : ContactAt p a b t) : ContactAt q a b t := by
  obtain ⟨u,v,hu,hv,h0,h1,h⟩ := hc
  refine ⟨u,v,hu,hv,h0,h1,?_⟩
  intro k
  have em := abs_le.mp (locationBound _ _ _ _ hu ea ha k)
  have ef := abs_le.mp (locationBound _ _ _ _ hv eb hb k)
  have hd' := abs_le.mp (hd k)
  have h₁ := mul_le_mul_of_nonneg_left hd'.1 h0
  have h₂ := mul_le_mul_of_nonneg_left hd'.2 h0
  have hp := abs_le.mp (h k)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- The direction is contravariant for clearance. Check the wider tube on q. -/
theorem transfer_clear (p q : Sweep) (ea eb ed : ℝ)
    (ha : ∀ a ∈ p.moving.faces, a ∈ q.moving.faces ∧ NearVertices p.moving q.moving a ea)
    (hb : ∀ b ∈ p.fixed.faces, b ∈ q.fixed.faces ∧ NearVertices p.fixed q.fixed b eb)
    (hd : ∀ k, |(q.travel.component k:ℝ) - p.travel.component k| ≤ ed)
    (he : (p.tolerance:ℝ) + ea + eb + ed ≤ q.tolerance) (hc : SweepClear q) :
    SweepClear p := by
  rintro a ha' b hb' ⟨u,v,t,hu,hv,h0,h1,h⟩
  obtain ⟨ma,nearA⟩ := ha _ ha'
  obtain ⟨mb,nearB⟩ := hb _ hb'
  have hn := (abs_nonneg _).trans (hd .x)
  have hs := mul_le_mul_of_nonneg_right h1 hn
  obtain ⟨u',v',hz⟩ := transfer_contact p q a b t ea eb ed nearA nearB hd
    (by linarith) ⟨u,v,hu,hv,h0,h1,h⟩
  exact hc a ma b mb ⟨u',v',t,hz⟩

end ProofMesh.Spec

#print axioms ProofMesh.Spec.locationBound
#print axioms ProofMesh.Spec.transfer_contact
#print axioms ProofMesh.Spec.transfer_clear
