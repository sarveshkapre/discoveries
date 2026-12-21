import Count
open Finset
namespace Panurge
lemma H_diff {n a b r : ℕ} (h : a+b ≤ n) :
    H (a+b) (r+1) ≤ H a (r+1) + b * H n r := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc,H_step,Nat.succ_mul]
    have := H_mono (show a+b ≤ n by omega) r
    specialize ih (by omega)
    omega

lemma bound_choose {a b r : ℕ} (h : a ≤ b) (hr : 1 ≤ r) (hb : 0 < b) :
    H b r ≤ a.choose r + ((b-a)+1)*(r*b^(r-1)) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have q := H_diff (a := a) (b := b-a) (r := j) (n := b) (by omega)
  rw [Nat.add_sub_of_le h] at q
  rw [show H a (j+1) = H a j + a.choose (j+1) from sum_range_succ _ _] at q
  have bnd := H_le hb j
  have h1 := (H_mono h j).trans bnd
  have h2 := Nat.mul_le_mul_left (b-a) bnd
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, Nat.add_mul,one_mul] at *
  omega

namespace Scene
variable {r u v : ℕ} (S : Scene r u v) {R : Pt}
noncomputable def holes (R : Pt) (i : ℕ) := R.powersetCard i \ S.D
noncomputable def miss := S.holes S.U (r+1)
noncomputable def extra (R : Pt) := S.D.filter (fun A => ¬ A ⊆ R)
abbrev n := S.U.card
lemma pos : 0 < S.n := by unfold n U; have := S.room; omega

lemma defect (hr : R.card = S.k+(r+1)) :
    (S.holes R (r+1)).card + u < (S.extra R).card := by
  let F := S.D.filter (· ⊆ R)
  have hd : Disjoint F (S.holes R (r+1)) :=
    disjoint_left.mpr fun _ hf hh => (mem_sdiff.mp hh).2 (mem_filter.mp hf).1
  have hsub : F ∪ S.holes R (r+1) ⊆ R.powerset.filter fun A => A.card ≤ r+1 := by
    intro A ha
    rcases mem_union.mp ha with h|h
    · exact mem_filter.mpr ⟨mem_powerset.mpr (mem_filter.mp h).2,S.rank _ (mem_filter.mp h).1⟩
    · obtain ⟨sub,c⟩ := mem_powersetCard.mp (mem_sdiff.mp h).1
      exact mem_filter.mpr ⟨mem_powerset.mpr sub,c.le⟩
  have e := card_le_card hsub
  rw [card_union_of_disjoint hd,small_count,hr] at e
  have eq : F.card + (S.extra R).card = S.D.card := card_filter_add_card_filter_not (s := S.D) (· ⊆ R)
  have h := S.large
  change H _ _ + u < S.D.card at h
  omega

lemma global_bound : S.miss.card ≤ v * H S.n r := by
  have sub : S.D ∪ S.miss ⊆ S.U.powerset.filter fun A => A.card ≤ r+1 := by
    intro A ha
    rcases mem_union.mp ha with h|h
    · exact mem_filter.mpr ⟨mem_powerset.mpr (S.sub h),S.rank _ h⟩
    · obtain ⟨s,c⟩ := mem_powersetCard.mp (mem_sdiff.mp h).1
      exact mem_filter.mpr ⟨mem_powerset.mpr s,c.le⟩
  have e := card_le_card sub
  rw [card_union_of_disjoint (show Disjoint S.D S.miss from disjoint_sdiff_self_right),
    small_count] at e
  have g := H_diff (r := r) (n := S.n) S.room.ge
  rw [← S.room] at g
  have h := S.large
  unfold n U D at *
  omega

def C (r : ℕ) := 2^(r+1) * K (r-1)
lemma edges (hr : 1 ≤ r) (size : r+1 ≤ R.card) :
    (S.holes R 2).card * R.card^(r-1) ≤ (S.holes R (r+1)).card * C r := by
  have eq : 2+(r-1) = r+1 := by omega
  have g := many_extensions (R := R) (a := 2) (b := r-1) (F := S.holes R 2)
    (fun _ ha => mem_powersetCard.mp (mem_sdiff.mp ha).1)
    (S.holes R (r+1)) (by
      rw [eq]
      intro A ha B hb h
      exact mem_sdiff.mpr ⟨hb,fun hh => (mem_sdiff.mp ha).2 (S.m.lower h hh)⟩)
    (by rw [eq]; exact fun _ hb => (mem_powersetCard.mp (mem_sdiff.mp hb).1).2.le)
  rw [eq] at g
  have lower := bin_lower (m := R.card-2) (r := r-1) (n := R.card) (by omega) (by omega)
  calc
    _ ≤ _ := Nat.mul_le_mul_left _ lower
    _ = _ := by rw [mul_left_comm, mul_comm (K _)]
    _ ≤ _ := Nat.mul_le_mul_right _ g
    _ = _ := by rw [mul_assoc]; rfl

lemma sparse (hr : 1 ≤ r) : (S.holes S.U 2).card ≤ v*(r+1)*C r * S.n := by
  have size : r+1 ≤ S.U.card := by have := S.room; unfold U; omega
  apply Nat.le_of_mul_le_mul_right _ (pow_pos S.pos (r-1))
  calc
    _ ≤ _ := S.edges hr size
    _ ≤ (v*((r+1)*S.n^r))*C r := Nat.mul_le_mul_right _ (S.global_bound.trans
      (Nat.mul_le_mul_left _ (H_le S.pos r)))
    _ = _ := by rw [mul_assoc (v*(r+1)*C r),← pow_succ',Nat.sub_add_cancel hr]; ring

lemma degree : ∑ x ∈ S.U, (S.adj x).card ≤ (S.holes S.U 2).card * 2 := by
  let f := fun x : ℕ => (S.adj x).image (fun y => ({x,y} : Pt))
  have eq : ∀ x ∈ S.U, (S.adj x).card = (f x).card := by
    intro x _
    symm
    apply card_image_of_injOn
    intro i hi j _ e
    have hn := (mem_filter.mp hi).2.1
    dsimp at e
    have hh : i ∈ ({x,j} : Pt) := by rw [← e]; simp
    simpa [hn] using hh
  rw [sum_congr rfl eq]
  apply total_le
  · intro x hx A ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ha
    obtain ⟨yu,ne,no⟩ := mem_filter.mp hy
    exact mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨by grind,by simp [Ne.symm ne]⟩,no⟩
  · intro A ha
    have sub : (S.U.filter fun i => A ∈ f i) ⊆ A := by
      intro i hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp (mem_filter.mp hi).2
      simp
    exact (card_le_card sub).trans (mem_powersetCard.mp (mem_sdiff.mp ha).1).2.le
end Scene
end Panurge
