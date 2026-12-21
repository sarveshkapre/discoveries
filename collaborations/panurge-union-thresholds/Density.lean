import Light
open Finset
namespace Panurge

lemma ext_partition (F : Family) (R B : Pt) :
    R.card ≤ B.card + (extBad F R B).card + ((R \ B).filter fun x => insert x B ∉ F).card := by
  let T := (R \ B).filter fun x => insert x B ∉ F
  have sub : R ⊆ (B ∪ extBad F R B) ∪ T := by unfold T extBad; grind
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) le_rfl))

namespace Scene
variable {r u v : ℕ} (S : Scene r u v) {R B A : Pt}

lemma thin_charge (R : Pt) :
    (R.card-(r+(v+1))) * (S.thin R).card ≤ (S.faults R).card * 2^(r+1) := by
  apply ext_charge (R := R) (fun _ h => (mem_powersetCard.mp (mem_filter.mp h).1).2)
  intro B hb
  obtain ⟨h,low⟩ := mem_filter.mp hb
  obtain ⟨br,hc⟩ := mem_powersetCard.mp h
  let T := (R \ B).filter fun x => insert x B ∉ S.faults R
  have le : T.card ≤ v+1 := by
    by_contra! big
    have fan := S.fan (X := S.halo B (S.U \ R)) hc big (by
      intro x hx
      obtain ⟨hx',hn⟩ := mem_filter.mp hx
      obtain ⟨xr,xb⟩ := mem_sdiff.mp hx'
      have sz : (insert x B).card = r+1 := by rw [card_insert_of_notMem xb,hc]
      obtain ⟨ha,sub⟩ := S.fault_mem (insert_subset xr br) sz hn
      exact ⟨xb,ha,S.outside ha sz hc (subset_insert _ _) sub⟩) (le_of_lt low)
    exact (ne_of_lt low) fan.1
  have hpart := ext_partition (S.faults R) R B
  unfold T at le
  omega

lemma costs_le (ru : R ⊆ S.U) :
    (∑ B ∈ R.powersetCard r, S.cost R B) ≤ S.miss.card := by
  let f := fun B => (S.halo B (S.U \ R)).image (fun z => insert z B)
  have eq : ∀ B ∈ R.powersetCard r, S.cost R B = (f B).card := by
    intro B hb
    have br := (mem_powersetCard.mp hb).1
    symm
    apply card_image_of_injOn
    intro x hx y _ e
    have hn := (mem_sdiff.mp (mem_filter.mp hx).1).2
    dsimp at e
    have hh : x ∈ insert y B := by rw [← e]; simp
    exact (mem_insert.mp hh).resolve_right fun h => hn (br h)
  rw [sum_congr rfl eq]
  apply le_trans (total_le _ S.miss f 1 ?_ ?_) (by simp)
  · intro B hb A ha
    obtain ⟨br,c⟩ := mem_powersetCard.mp hb
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
    obtain ⟨hzu,i,hi,iz⟩ := mem_filter.mp hz
    obtain ⟨zu,zr⟩ := mem_sdiff.mp hzu
    have zb : z ∉ B := fun h => zr (br h)
    exact mem_sdiff.mpr ⟨mem_powersetCard.mpr
      ⟨insert_subset zu (br.trans ru),by rw [card_insert_of_notMem zb,c]⟩,
      fun h => (mem_filter.mp iz).2.2 (S.m.lower (by grind) h)⟩
  · intro A _
    have e : ∀ B ∈ R.powersetCard r, A ∈ f B → A ∩ R = B := by
      intro B hb ha
      have br := (mem_powersetCard.mp hb).1
      obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
      have zr := (mem_sdiff.mp (mem_filter.mp hz).1).2
      ext; grind
    apply card_le_one.mpr
    intro B hb C hc
    exact (e B (mem_filter.mp hb).1 (mem_filter.mp hb).2).symm.trans
      (e C (mem_filter.mp hc).1 (mem_filter.mp hc).2)

lemma rich_bound (hr : 1 ≤ r) (ru : R ⊆ S.U) :
    (S.rich R).card ≤ v*(S.thin R).card +
      v * ((S.n - R.card + 1)*(r*S.n^(r-1))) := by
  let I := R.powersetCard r
  have g : ∀ B ∈ I, v + (if v < S.cost R B then 1 else 0) ≤
      S.cost R B + (if S.cost R B < v then v else 0) := by
    intro B _
    split_ifs <;> omega
  have h := sum_le_sum g
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter] at h
  simp at h
  change I.card*v + (S.rich R).card ≤ (∑ B ∈ I, S.cost R B) + (S.thin R).card*v at h
  have hh := (S.costs_le ru).trans (S.global_bound.trans
    (Nat.mul_le_mul_left _ (bound_choose (card_le_card ru) hr S.pos)))
  rw [mul_add,mul_comm v (R.card.choose r)] at hh
  change (∑ B ∈ I, S.cost R B) ≤ _ at hh
  have c : I.card = R.card.choose r := card_powersetCard _ _
  rw [c] at h
  rw [mul_comm v (S.thin R).card]
  omega

def F1 (r v b : ℕ) := F0 r v b + v*(4*(F0 r v b * 2^(r+1)))
lemma flaw_bound (hr : 1 ≤ r) (b : ℕ)
    (sz : 2*S.n ≤ 4*((S.light b).card - (r+(v+1)))) :
    (S.flaws (S.light b)).card ≤
      (F1 r v b + v*r*(S.n-(S.light b).card+1))*S.n^r := by
  let L := S.light b
  have lu : L ⊆ S.U := filter_subset _ _
  have hl : L.card ≤ S.n := card_le_card lu
  have h1 := S.fault_bound hr b
  have h2 : S.n * (S.thin L).card ≤ 4*(F0 r v b*S.n^r*2^(r+1)) := by
    have hle : S.n ≤ 4*(L.card-(r+(v+1))) := by unfold L; omega
    apply (Nat.mul_le_mul_right _ hle).trans
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ ((S.thin_charge L).trans (Nat.mul_le_mul_right _ h1))
  have h3 := Nat.mul_le_mul_left S.n (S.rich_bound hr lu)
  rw [mul_add,mul_left_comm S.n v,mul_left_comm S.n v,mul_left_comm S.n (_+1),
      mul_left_comm S.n r,← pow_succ',Nat.sub_add_cancel hr] at h3
  have h4 := h3.trans (Nat.add_le_add (Nat.mul_le_mul_left v h2) le_rfl)
  have h5 : ((S.rich L).biUnion (fun B => L.image (fun x => insert x B))).card ≤
      S.n * (S.rich L).card := by
    rw [mul_comm]
    exact card_biUnion_le.trans (simple_sum (fun _ _ => card_image_le.trans hl))
  have hb := (card_union_le (S.faults L) _).trans (Nat.add_le_add h1 (h5.trans h4))
  apply hb.trans
  unfold F1 L
  exact le_of_eq (by ring)
end Scene
end Panurge
