import Sharing.Model.Network
import Sharing.Model.Policy

/-! # From a graph history to a family history -/
namespace PairBridge
open Arrival Finset CsirmazAudit
noncomputable section
open scoped Classical
variable {n d a : ℕ} [NeZero n] {E : Graph} {S : Team}

def edges (n : ℕ) (E : Graph) : Hyper.Family n :=
  univ.filter fun e ↦ ∃ u v : Fin n, E u v ∧ e = {u,v}

omit [NeZero n] in
@[simp] theorem is_edge {e : Hyper.Edge n} : e ∈ edges n E ↔
    ∃ u v : Fin n, E u v ∧ e = {u,v} := by simp [edges]

omit [NeZero n] in
theorem valid (fr : Network.Frame E n d a) : Hyper.Valid (edges n E) d := by
  have two (e : Hyper.Edge n) (he : e ∈ edges n E) : #e = 2 := by
    obtain ⟨u,v,h,rfl⟩ := is_edge.mp he
    have dif : u ≠ v := fun eq ↦ fr.loop _ (eq ▸ h)
    simp [dif]
  constructor
  · intro e he
    rw [← card_pos,two e he]; decide
  · intro e he f hf sub
    exact eq_of_subset_of_card_le sub (by rw [two e he,two f hf])
  intro u
  let lift (j : ℕ) : Fin n := if h : j < n then ⟨j,h⟩ else u
  have sub : Hyper.incident (edges n E) u ⊆
      (Network.before E u n).image (fun i ↦ ({u,lift i} : Hyper.Edge n)) := by
    intro e he
    obtain ⟨g,h⟩ := mem_filter.mp he
    obtain ⟨i,j,e,rfl⟩ := is_edge.mp g
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl
    · exact mem_image.mpr ⟨j,Network.mem_before.mpr ⟨j.isLt,e⟩,by simp [lift]⟩
    · exact mem_image.mpr ⟨i,Network.mem_before.mpr ⟨i.isLt,fr.symm _ _ e⟩,
        by simp [lift,pair_comm]⟩
  exact (card_le_card sub).trans (card_image_le.trans (fr.degree _ u.isLt))

def index (n : ℕ) [NeZero n] (i : ℕ) : Fin n := if h : i < n then ⟨i,h⟩ else 0
@[simp] theorem idx (i : ℕ) (hi : i < n) : (index n i).val = i := by simp [index,hi]
@[simp] theorem idx_fin (i : Fin n) : index n i.val = i := Fin.ext (idx i i.isLt)

def pack (n : ℕ) [NeZero n] (r : ℕ × Graph) : Hyper.Report n :=
  (edges n r.2,index n r.1)

theorem commutes (E : Graph) {i : ℕ} (hi : i < n) :
    pack n (report E i) = Hyper.report (edges n E) (index n i) := by
  refine Prod.ext ?_ rfl
  change edges n (fun x y ↦ x ≤ i ∧ y ≤ i ∧ E x y) = Hyper.past (edges n E) (index n i)
  ext e
  rw [is_edge,Hyper.in_past,is_edge]
  constructor
  · rintro ⟨u,v,⟨l,r,uv⟩,rfl⟩
    refine ⟨⟨u,v,uv,rfl⟩,?_⟩
    unfold Hyper.last
    apply Finset.sup_le
    intro x hx
    change x.val ≤ (index n i).val
    rw [idx _ hi]
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl <;> assumption
  · rintro ⟨⟨u,v,uv,rfl⟩,h⟩
    have l : u.val ≤ (index n i).val :=
      (Hyper.le_last (show u ∈ ({u,v} : Hyper.Edge n) by simp)).trans h
    have r : v.val ≤ (index n i).val :=
      (Hyper.le_last (show v ∈ ({u,v} : Hyper.Edge n) by simp)).trans h
    rw [idx _ hi] at l r
    exact ⟨u,v,⟨l,r,uv⟩,rfl⟩

def castTeam (n : ℕ) [NeZero n] (S : Team) := S.image (index n)

theorem member (sub : S ⊆ range n) (i : Fin n) :
    i ∈ castTeam n S ↔ i.val ∈ S := by
  constructor
  · intro hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    rwa [idx j (mem_range.mp (sub hj))]
  · intro h
    exact mem_image.mpr ⟨i.val,h,idx_fin i⟩

def teamEquiv (sub : S ⊆ range n) : ↥(castTeam n S) ≃ ↥S where
  toFun i := ⟨i.val.val,(member sub _).mp i.property⟩
  invFun i := ⟨index n i.val,mem_image.mpr ⟨_,i.property,rfl⟩⟩
  left_inv _ := Subtype.ext (idx_fin _)
  right_inv i := Subtype.ext (idx _ (mem_range.mp (sub i.property)))

theorem same_win (sub : S ⊆ range n) :
    Hyper.wins (edges n E) (castTeam n S) ↔ wins E S := by
  constructor
  · rintro ⟨e,he,inside⟩
    obtain ⟨i,j,ij,rfl⟩ := is_edge.mp he
    exact ⟨i,(member sub _).mp (inside (by simp)),j,(member sub _).mp (inside (by simp)),ij⟩
  · rintro ⟨i,hi,j,hj,ij⟩
    let u : Fin n := ⟨i,mem_range.mp (sub hi)⟩
    let v : Fin n := ⟨j,mem_range.mp (sub hj)⟩
    exact ⟨{u,v},is_edge.mpr ⟨u,v,ij,rfl⟩,insert_subset ((member sub u).mpr hi)
      (singleton_subset_iff.mpr ((member sub v).mpr hj))⟩

end
end PairBridge
