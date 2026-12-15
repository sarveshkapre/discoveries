import Endpoint

namespace WitnessDescent.Gate.Tight
open Finset
open scoped Classical
noncomputable section
variable {u : ℕ → ℤ} {N a s t r : ℕ} {M : ℕ → Prop} {cs : List Cell} {w : List Bool}

lemma common (h : UnitWalk u N) (size : (downs u 0 N).card ≤ 19)
    (m : t ∈ exceptional u N 38) :
    t < N ∧ u (t+1) = u t+1 ∧ (∀ i ∈ downs u 0 N, i < t) ∧
    (∑ i ∈ downs u 0 N, u i) - 19*(u t-1) = 9 := by
  obtain ⟨rise,miss⟩ := mem_sdiff.mp m
  obtain ⟨lt,up,a,hw⟩ := mem_rises.mp rise
  have far : ¬ t ≤ a + 38 :=
    fun b => miss (mem_filter.mpr ⟨mem_range.mpr lt,up,a,hw,b⟩)
  have len := (duration h lt.le hw).1
  rw [drop_count] at len
  have sub : downs u a t ⊆ downs u 0 N := fun _ hi => extend_down lt.le hi
  have card := card_le_card sub
  have same := eq_of_subset_of_card_le sub (by omega)
  refine ⟨lt,up,?_,?_⟩
  · intro i hi
    rw [← same] at hi
    exact (mem_down.mp hi).2.1
  obtain ⟨j,hj,sm⟩ := odd_down_count h lt.le hw
  have num : (downs u a t).card = 19 := by omega
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,num,same] at sm
  have := hw.2.1
  simp only [Nat.cast_ofNat] at sm
  omega

theorem nineteen (h : UnitWalk u N) (size : (downs u 0 N).card ≤ 19) :
    (rises u N).card ≤ (downs u 0 N).card := by
  apply one_exception h
  rw [card_le_one]
  intro i hi j hj
  obtain ⟨ti,ui,si,ei⟩ := common h size hi
  obtain ⟨tj,uj,sj,ej⟩ := common h size hj
  rcases lt_trichotomy i j with e|e|e
  · obtain ⟨k,m,_⟩ := crossing h (a:=i+1) (r:=u i+1) e tj.le ui.ge (by omega)
    have := si k (extend_down tj.le m)
    have := (mem_down.mp m).1
    omega
  · exact e
  · obtain ⟨k,m,_⟩ := crossing h (a:=j+1) (r:=u j+1) e ti.le uj.ge (by omega)
    have := sj k (extend_down ti.le m)
    have := (mem_down.mp m).1
    omega
end
end WitnessDescent.Gate.Tight
#print axioms WitnessDescent.Gate.Tight.nineteen
