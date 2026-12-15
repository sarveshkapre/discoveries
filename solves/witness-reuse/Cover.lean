import Debts
namespace Reused
open WitnessDescent WitnessDescent.Gate Finset
open Valley (outside weight rise_sum)
open scoped Classical
noncomputable section
variable {u : ℕ → ℤ} {a s t i j N : ℕ}

/-- The data of an earlier index shared by all the rises it witnesses. -/
def source (u : ℕ → ℤ) (s : ℕ) : ℤ × ℤ :=
  (u s+1, ∑ i ∈ Ico 0 s, weight u (u s+1) i)

lemma source_eq (h : UnitWalk u N) (ht : t ≤ N) (w : Witness u s t) :
    source u s = key u t := by
  have z := rise_sum h ht w
  unfold source key
  rw [← sum_Ico_consecutive _ (Nat.zero_le s) w.1.le,z,add_zero,w.2.1]

lemma equivalent (h : UnitWalk u N) (hi : i ≤ N) (hj : j ≤ N)
    (w : Witness u s i) (sj : s < j) (eq : key u i = key u j) :
    Witness u s j := by
  have e := (source_eq h hi w).trans eq
  simp only [source,key,Prod.mk.injEq] at e
  obtain ⟨hy,e⟩ := e
  rw [hy,← sum_Ico_consecutive _ (Nat.zero_le s) sj.le] at e
  have z : ∑ k ∈ Ico s j, weight u (u j) k = 0 := by omega
  have area : 2 * (∑ k ∈ Ico s j, weight u (u j) k) =
      2 * (∑ k ∈ Ico s j, (u k-u s)) + (Valley.quad (u s) (u j) - Valley.quad (u s) (u s)) := by
    rw [← sum_Ico_sub (fun k => Valley.quad (u s) (u k)) sj.le,mul_sum,mul_sum,← sum_add_distrib]
    refine sum_congr rfl ?_
    intro k hk
    unfold weight Valley.quad
    rcases h k ((mem_Ico.mp hk).2.trans_le hj) with up|dn
    · rw [if_pos up,up,← hy]; ring
    · rw [if_neg (by omega),dn]; ring
  rw [z,← hy] at area
  unfold Valley.quad at area
  ring_nf at area
  exact ⟨sj,hy.symm,by omega⟩

def Covers (u : ℕ → ℤ) (a t : ℕ) (S : Finset ℕ) : Prop :=
  S ⊆ range a ∧ ∀ j ∈ outside u a t, ∃ s ∈ S, Witness u s j

lemma lower (h : UnitWalk u N) (ht : t ≤ N) {S : Finset ℕ} (cover : Covers u a t S) :
    (needs u a t).card ≤ S.card := by
  suffices needs u a t ⊆ S.image (source u) from (card_le_card this).trans card_image_le
  intro x hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  obtain ⟨s,mem,w⟩ := cover.2 j hj
  have jt := (mem_Ico.mp (mem_filter.mp hj).1).2
  exact mem_image.mpr ⟨s,mem,source_eq h (jt.le.trans ht) w⟩

theorem minimum (h : UnitWalk u N) (ht : t ≤ N) (a : ℕ) :
    ∃ S, Covers u a t S ∧ S.card = (needs u a t).card := by
  have ex : ∀ x ∈ needs u a t, ∃ s < a, ∃ i ∈ outside u a t, key u i = x ∧ Witness u s i := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have m := (mem_filter.mp hi).2
    obtain ⟨s,w⟩ := m.1.2
    exact ⟨s,m.2 s w,i,hi,rfl,w⟩
  let pick := fun x => if h : x ∈ needs u a t then (ex x h).choose else 0
  have ok : ∀ x ∈ needs u a t, pick x < a ∧ ∃ i ∈ outside u a t,
      key u i = x ∧ Witness u (pick x) i := by
    intro x hx
    simp only [pick,dif_pos hx]
    exact (ex x hx).choose_spec
  let S := (needs u a t).image pick
  have c : Covers u a t S := by
    constructor
    · intro s hs
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
      exact mem_range.mpr (ok x hx).1
    intro j hj
    have hx : key u j ∈ needs u a t := mem_image_of_mem _ hj
    obtain ⟨sa,i,hi,eq,w⟩ := ok _ hx
    have it := (mem_Ico.mp (mem_filter.mp hi).1).2
    have jt := mem_Ico.mp (mem_filter.mp hj).1
    exact ⟨pick (key u j),mem_image_of_mem _ hx,equivalent h (by omega) (by omega) w (by omega) eq⟩
  exact ⟨S,c,le_antisymm card_image_le (lower h ht c)⟩
end
end Reused
#print axioms Reused.minimum
