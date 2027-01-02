import Sharing.Scalar.AnchorShift

/-! # Privacy across the entire scalar transcript -/
namespace Extra
open Hyper Finset
noncomputable section
open scoped Classical
variable {n : ℕ} [NeZero n] {d : ℕ} {T : Family n} {e f p I : Edge n}
  {i j k v w : Fin n}
variable {F : Type} [Field F]
variable {s t β : F} {r r' : Seed F n d}

variable {f : Cell n → F}

theorem joint_moves (g : Valid T d) (hd : 2 ≤ d) (a : Remedy T I d β f)
    (h : Active T I e) (j : Joint T e) (s : F) (r : Seed F n d) :
    value T (s+β) (r+change I β f d) e = value T s r e := by
  let A := left T e ∩ right T e
  have eq : (left T e \ I) ∩ (right T e \ I) = A \ I := by
    ext
    simp [A]
    tauto
  have bill : demand T I e β = β - ∑ i ∈ A, inc I β i := by
    simp only [demand,if_pos j,eq,total]
  have change_all :
      ∑ i ∈ A, anchor T (s+β) (r+change I β f d) i =
      (∑ i ∈ A, anchor T s r i) + ∑ i ∈ A, inc I β i := by
    rw [←sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ anchor_moves g hd a s r i
  rw [value,if_pos j,value,if_pos j,mask_moves a h hd,bill,change_all]
  unfold A
  ring

theorem private_view (g : Valid T d) (hd : 2 ≤ d) (a : Remedy T I d β f)
    (s : F) (r : Seed F n d) : Same T I s (s+β) r (r+change I β f d) := by
  intro v hv l hl
  rcases l with u|⟨k,i⟩|e
  · simp only [send,anchor_moves g hd a,inc,if_pos hv,add_zero]
  · simp only [send,Prod.snd_add,change,Pi.add_apply,a.1 {v,i} v (by simp) hv,add_zero]
  · have m : e ∈ events T v := by simpa only [places,inr_mem_disjSum] using hl
    have date := (in_back.mp (stored m)).2
    have h : Active T I e := ⟨by rwa [date],.inl (by rwa [date])⟩
    by_cases j : Joint T e
    · exact (joint_moves g hd a h j s r).symm
    have eq := ordinary_moves g hd a h j s r (fun i _ ↦ anchor_moves g hd a _ _ i)
    have z : inc I β (last e) = 0 := if_pos (by rwa [date])
    rw [z,add_zero] at eq
    exact eq.symm

theorem hide (g : Valid T d) (hd : 2 ≤ d) (no : ¬wins T I) (s t : F) :
    ∃ u : Seed F n d, ∀ r, Same T I s t r (r+u) := by
  obtain ⟨f,a⟩ := repair g hd no (t-s)
  refine ⟨change I (t-s) f d,fun r ↦ ?_⟩
  simpa only [add_sub_cancel] using private_view g hd a s r

end
end Extra
