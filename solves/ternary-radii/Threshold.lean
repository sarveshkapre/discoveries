import Hamming

/-! The 1/3 offset leaves room above an integer loss cap.
A seven-column example forces at least 19/6 loss with a prescribed cost. -/
namespace Ternary.Threshold
open Finset
noncomputable section

lemma strict_gap {n i k : ℕ} (h : |(n : ℚ) - center k| < (i : ℚ) + 1/3) :
    |(n : ℚ) - center k| < (i : ℚ) := by
  rw [abs_lt,center] at h ⊢
  push_cast at h ⊢
  have ha : 3*(k:ℤ) < 3*(n:ℤ) + 3*(i:ℤ) := by
    exact_mod_cast (show 3*(k:ℚ) < 3*(n:ℚ) + 3*(i:ℚ) by linarith)
  have hb : 3*(n:ℤ) < 3*(k:ℤ) + 3*(i:ℤ) + 2 := by
    exact_mod_cast (show 3*(n:ℚ) < 3*(k:ℚ) + 3*(i:ℚ) + 2 by linarith)
  have hc : (k:ℚ) + 1 ≤ n + (i:ℚ) := by
    exact_mod_cast (show (k:ℤ) + 1 ≤ n + (i:ℤ) by omega)
  have hd : (n:ℚ) ≤ k + (i:ℚ) := by
    exact_mod_cast (show (n:ℤ) ≤ k + (i:ℤ) by omega)
  constructor <;> linarith

theorem third {J : Type} [Fintype J] (u : Rows J) {p : Point J} (hp : Valid p)
    {k : ℕ} (he : ∀ c, massAt u p 3 c = center k)
    (w : J → Color) (hl : stat (loss p) (test w) ≤ 19/6) (c : Color) :
    |massAt u (test w) 3 c - center k| < 3 := by
  have hd := distance hp (test_valid w) (query u 3 c)
  change |massAt u (test w) 3 c - massAt u p 3 c| ≤ _ at hd
  rw [he,count_id] at hd
  rw [count_id]
  exact strict_gap (i := 3) (by norm_num; linarith)

def rows : Rows (Fin 7)
  | 1 => ![0,0,0,0,0,0,2]
  | 2 => ![0,0,0,1,1,1,2]
  | 3 => ![0,0,1,0,1,2,1]
  | _ => fun _ => 0

def p : Point (Fin 7) :=
  ![![1/6,0,5/6],![4/6,2/6,0],![1/2,0,1/2],![1/2,1/2,0],
    ![0,1/2,1/2],![1/2,0,1/2],![1,0,0]]

def a : Point (Fin 7) := fun j c => if j=0 ∧ c ≠ 0 then 1 else 0
def witness : Fin 7 → Color := ![0,0,2,0,1,2,0]

set_option maxHeartbeats 1000000 in
lemma data : Valid p ∧ Budget p 6 ∧ ¬ Budget p 5 ∧
    (∀ i : ℕ, 0 < i → i ≤ 3 → ∀ c, massAt rows p i c = center 2) ∧
    stat a p = 5/6 := by
  refine ⟨⟨?_,?_⟩,?_,?_,?_,?_⟩
  · exact (by decide +kernel : ∀ j c, 0 ≤ p j c)
  · exact (by decide +kernel : ∀ j, ∑ c, p j c = 1)
  · unfold Budget live
    decide +kernel
  · unfold Budget live
    decide +kernel
  · intro i lo hi
    rcases (show i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl <;> decide +kernel
  · decide +kernel

lemma lower (w : Fin 7 → Color) (h : stat a (test w) ≤ stat a p) :
    19/6 ≤ stat (loss p) (test w) := by
  rw [stat_comm,stat_test,data.2.2.2.2] at h
  have h0 := single_le_sum (s := univ) (f := fun j => a j (w j))
    (fun j _ => show 0 ≤ a j (w j) by unfold a; split <;> norm_num) (mem_univ (0 : Fin 7))
  have e : w 0 = 0 := by
    by_contra ne
    have he : a 0 (w 0) = 1 := by simp [a,ne]
    linarith
  let b : Fin 7 → ℚ := ![5/6,1/3,1/2,1/2,1/2,1/2,0]
  have g : ∀ j c, (j = 0 → c = 0) → b j ≤ loss p j c := by unfold b; decide +kernel
  have hb : ∑ j, b j = 19/6 := by unfold b; decide +kernel
  rw [stat_comm,stat_test,←hb]
  exact sum_le_sum fun j _ => g j _ (by rintro rfl; exact e)

set_option maxHeartbeats 1000000 in
lemma attained : Refines (test witness) p ∧ stat a (test witness) ≤ stat a p ∧
    stat (loss p) (test witness) = 19/6 ∧
    ∀ i : ℕ, 0 < i → i ≤ 3 → ∀ c,
      |massAt rows (test witness) i c - center 2| < (i : ℚ) := by
  refine ⟨?_,?_,?_,?_⟩
  · unfold Refines
    decide +kernel
  · decide +kernel
  · decide +kernel
  · intro i lo hi
    rcases (show i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl <;> decide +kernel

#print axioms third
#print axioms data
#print axioms lower
#print axioms attained
end
end Ternary.Threshold

namespace Ternary.Threshold
open Finset
noncomputable section
variable {J : Type} [Fintype J] {u : Rows J} {p : Point J}

def Rigid (u : Rows J) (p : Point J) : Prop :=
  ¬ ∃ v : Point J, Refines v p ∧ (∀ j, ∑ c, v j c = 0) ∧
    (∀ x, stat (front u 3 x) v = 0) ∧ ∃ j c, 0 < v j c

lemma small (h : Rigid u p) : Budget p 6 := by
  by_contra hl
  apply h
  exact direction p (front u 3) (by simp [Fintype.card_prod]; unfold Budget at hl; omega)

lemma vertex {p : Point J} (a : Point J) (hp : Valid p) (u : Rows J) :
    ∃ q, Valid q ∧ Refines q p ∧ (∀ k, stat (front u 3 k) q = stat (front u 3 k) p) ∧
      stat a q ≤ stat a p ∧ Rigid u q := by
  by_cases h : Rigid u p
  · exact ⟨p,hp,fun _ _ => id,fun _ => rfl,le_rfl,h⟩
  unfold Rigid at h
  obtain ⟨v,hv,hm,hs,j,c,hl⟩ := not_not.mp h
  have step : ∃ q, Valid q ∧ Refines q p ∧ (∀ k, stat (front u 3 k) q = stat (front u 3 k) p) ∧
      stat a q ≤ stat a p ∧ (live q).card < (live p).card := by
    by_cases ha : 0 ≤ stat a v
    · exact move hp _ a v hv hm hs ⟨j,c,hl⟩ ha
    have hn : ∃ b, v j b < 0 := by
      by_contra! hc
      have ht := single_le_sum (s := univ) (fun b _ => hc b) (mem_univ c)
      rw [hm] at ht
      exact hl.not_ge ht
    obtain ⟨b,hb⟩ := hn
    apply move hp _ a (-v)
    · intro i z e
      simp [hv i z e]
    · intro i
      simp [sum_neg_distrib,hm]
    · intro k
      simpa [stat,sum_neg_distrib] using congrArg Neg.neg (hs k)
    · exact ⟨j,b,neg_pos.mpr hb⟩
    · have e : stat a (-v) = -stat a v := by simp [stat,sum_neg_distrib]
      rw [e]
      exact neg_nonneg.mpr (not_le.mp ha).le
  obtain ⟨r,hr,g,e,o,hlt⟩ := step
  obtain ⟨q,hq,f,d,b,hl⟩ := vertex a hr u
  exact ⟨q,hq,f.trans g,fun k => (d k).trans (e k),b.trans o,hl⟩
termination_by (live p).card

/-- PrefixThree.lean proves this premise. Only rows one and two
occur in the conclusion of the rounding task. -/
def VertexTask : Prop :=
  ∀ (M : Type) [Fintype M] (k : ℕ) (u : Rows M) (p : Point M), Valid p →
    Rigid u p → Budget p 6 → (∀ i, 0 < i → i ≤ 3 → ∀ c, massAt u p i c = center k) →
    ∀ a : Point M, ∃ w, Refines (test w) p ∧ stat a (test w) ≤ stat a p ∧
      stat (loss p) (test w) ≤ 19/6 ∧
      ∀ i : ℕ, 0 < i → i ≤ 2 → ∀ c, |massAt u (test w) i c - center k| < (i : ℚ)

theorem prefix_if (task : VertexTask) : PrefixObjective 3 := by
  intro M _ k u p hp he a
  obtain ⟨q,hq,hr,hs,hcost,hv⟩ := vertex a hp u
  have eq : ∀ i, 0 < i → i ≤ 3 → ∀ c, massAt u q i c = center k := by
    intro i l r c
    exact (first_two u hp hq hs i l r c).trans (he i l r c)
  obtain ⟨w,hw,ha,hl,h⟩ := task M k u q hq hv (small hv) eq a
  refine ⟨w,hw.trans hr,ha.trans hcost,?_⟩
  intro i l r c
  by_cases hi : i ≤ 2
  · exact h i l hi c
  have : i = 3 := by omega
  subst i
  simpa using third u hq (eq 3 (by decide) le_rfl) w hl c

#print axioms prefix_if
end
end Ternary.Threshold

namespace Ternary.Threshold
open Finset
set_option maxHeartbeats 1500000 in
lemma example_vertex : Rigid rows p := by
  rintro ⟨v,hp,hm,hs,i,c,hpos⟩
  have h01 := hp 0 1 (by decide +kernel)
  have h12 := hp 1 2 (by decide +kernel)
  have h21 := hp 2 1 (by decide +kernel)
  have h32 := hp 3 2 (by decide +kernel)
  have h40 := hp 4 0 (by decide +kernel)
  have h51 := hp 5 1 (by decide +kernel)
  have h61 := hp 6 1 (by decide +kernel)
  have h62 := hp 6 2 (by decide +kernel)
  simp only [Fin.sum_univ_three] at hm
  have u0 := hm 0
  have u1 := hm 1
  have u2 := hm 2
  have u3 := hm 3
  have u4 := hm 4
  have u5 := hm 5
  have u6 := hm 6
  have a0 := hs (0,0)
  have a1 := hs (0,1)
  have b0 := hs (1,0)
  have b1 := hs (1,1)
  have e0 := hs (2,0)
  have e1 := hs (2,1)
  simp only [front,stat_test,Fin.sum_univ_succ,Fin.val_zero,Fin.val_one,
    Fin.val_two,query,Finset.univ_eq_empty,Finset.sum_empty,add_zero] at a0 a1 b0 b1 e0 e1
  change v 0 0 + (v 1 0 + (v 2 0 + (v 3 0 + (v 4 0 + (v 5 0 + (v 6 2)))))) = 0 at a0
  change v 0 2 + (v 1 2 + (v 2 2 + (v 3 2 + (v 4 2 + (v 5 2 + (v 6 1)))))) = 0 at a1
  change v 0 0 + (v 1 0 + (v 2 0 + (v 3 1 + (v 4 1 + (v 5 1 + (v 6 2)))))) = 0 at b0
  change v 0 2 + (v 1 2 + (v 2 2 + (v 3 0 + (v 4 0 + (v 5 0 + (v 6 1)))))) = 0 at b1
  change v 0 0 + (v 1 0 + (v 2 1 + (v 3 0 + (v 4 1 + (v 5 2 + (v 6 1)))))) = 0 at e0
  change v 0 2 + (v 1 2 + (v 2 0 + (v 3 2 + (v 4 0 + (v 5 1 + (v 6 0)))))) = 0 at e1
  fin_cases i <;> fin_cases c <;> linarith!
#print axioms example_vertex
end Ternary.Threshold

namespace Ternary.Threshold
theorem four_if (task : VertexTask) {J : Type} [Fintype J] {k : ℕ}
    (hJ : Fintype.card J = 3*k+1) (u : Rows J) :
    ∃ w, ∀ i : ℕ, 0 < i → (i ≤ 4 ∨ 32092 ≤ i) → ∀ c,
      |(countAt u w i c : ℚ) - avg J| < (i : ℚ) :=
  prefix_and_tail (prefix_if task) (by decide) hJ u
#print axioms four_if
end Ternary.Threshold
