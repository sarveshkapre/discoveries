import Window
import Sweep

namespace WitnessDescent.Gate.Tight
open Finset
open scoped Classical
noncomputable section
variable {u : ℕ → ℤ} {N a s t r : ℕ} {M : ℕ → Prop} {cs : List Cell} {w : List Bool}

def Along (u : ℕ → ℤ) : ℕ → List Bool → Prop
  | _,[] => True
  | i,b::bs => u (i+1) = u i + (if b then 1 else -1) ∧ Along u (i+1) bs

def SafeAt (u : ℕ → ℤ) (a t : ℕ) :=
  let y := ∑ i ∈ Ico a t, (u i-u a)
  u a < u t ∧ 0 ≤ y ∧ (u a = u t-1 → y=0)

def Safe (u : ℕ → ℤ) (t : ℕ) := ∀ a < t, SafeAt u a t

inductive Sharp (u : ℕ → ℤ) : ℕ → Prop where
  | nil : Sharp u 0
  | step {s : ℕ} {w : List Bool} (prev : Sharp u s) (p : Along u s w) (b : block w = true) : Sharp u (s+w.length)

lemma extendSafe (h : Safe u s) (lt : s < t) (last : ∀ i, s ≤ i → i < t → SafeAt u i t) :
    Safe u t := by
  intro a ha
  by_cases he : s ≤ a
  · exact last a he ha
  have hs := last s le_rfl lt
  have hp := h a (by omega)
  unfold SafeAt at *
  dsimp only at *
  have comp : ∑ i ∈ Ico s t, (u i-u s) ≤ ∑ i ∈ Ico s t, (u i-u a) :=
    sum_le_sum (fun _ _ => by omega)
  rw [← sum_Ico_consecutive _ (by omega : a ≤ s) lt.le]
  exact ⟨by omega,by omega,by omega⟩

lemma safe_one (h : Safe u r) (p : Along u r one) : Safe u (r+1) := by
  apply extendSafe h (by omega)
  intro i lo hi
  simp [one,Along] at p
  have cases : i = r := by omega
  subst i
  unfold SafeAt
  dsimp only
  · rw [front _ (show r < r+1 by omega), Ico_self, sum_empty]
    exact ⟨by omega,by omega,by omega⟩


lemma safe_four (h : Safe u r) (p : Along u r four) : Safe u (r+4) := by
  apply extendSafe h (by omega)
  intro i lo hi
  simp [four,Along,Nat.add_assoc] at p
  have cases : i = r ∨ i = r+1 ∨ i = r+2 ∨ i = r+3 := by omega
  rcases (cases) with e|e|e|e <;> subst i <;> unfold SafeAt <;> dsimp only
  · rw [front _ (show r < r+4 by omega), front _ (show r+1 < r+4 by omega), front _ (show r+2 < r+4 by omega), front _ (show r+3 < r+4 by omega), Ico_self, sum_empty]
    exact ⟨by omega,by omega,by omega⟩
  · rw [front _ (show r+1 < r+4 by omega), front _ (show r+2 < r+4 by omega), front _ (show r+3 < r+4 by omega), Ico_self, sum_empty]
    exact ⟨by omega,by omega,by omega⟩
  · rw [front _ (show r+2 < r+4 by omega), front _ (show r+3 < r+4 by omega), Ico_self, sum_empty]
    exact ⟨by omega,by omega,by omega⟩
  · rw [front _ (show r+3 < r+4 by omega), Ico_self, sum_empty]
    exact ⟨by omega,by omega,by omega⟩


lemma safe_ten (h : Safe u r) (p : Along u r ten) : Safe u (r+10) := by
  apply extendSafe h (by omega)
  intro i lo hi
  simp [ten,Along,Nat.add_assoc] at p
  have cases : i = r ∨ i = r+1 ∨ i = r+2 ∨ i = r+3 ∨ i = r+4 ∨ i = r+5 ∨ i = r+6 ∨ i = r+7 ∨ i = r+8 ∨ i = r+9 := by omega
  rcases (cases) with e|e|e|e|e|e|e|e|e|e <;> subst i <;> unfold SafeAt <;> dsimp only
  · rw [front _ (show r < r+10 by omega), front _ (show r+1 < r+10 by omega), front _ (show r+2 < r+10 by omega), front _ (show r+3 < r+10 by omega), front _ (show r+4 < r+10 by omega), front _ (show r+5 < r+10 by omega), front _ (show r+6 < r+10 by omega), front _ (show r+7 < r+10 by omega), front _ (show r+8 < r+10 by omega), front _ (show r+9 < r+10 by omega), Ico_self, sum_empty]
    exact ⟨by omega,by omega,by omega⟩
  · rw [front _ (show r+1 < r+10 by omega), front _ (show r+2 < r+10 by omega), front _ (show r+3 < r+10 by omega), front _ (show r+4 < r+10 by omega), front _ (show r+5 < r+10 by omega), front _ (show r+6 < r+10 by omega), front _ (show r+7 < r+10 by omega), front _ (show r+8 < r+10 by omega), front _ (show r+9 < r+10 by omega), Ico_self, sum_empty]
    exact ⟨by omega,by omega,by omega⟩
  · rw [front _ (show r+2 < r+10 by omega), front _ (show r+3 < r+10 by omega), front _ (show r+4 < r+10 by omega), front _ (show r+5 < r+10 by omega), front _ (show r+6 < r+10 by omega), front _ (show r+7 < r+10 by omega), front _ (show r+8 < r+10 by omega), front _ (show r+9 < r+10 by omega), Ico_self, sum_empty]
    exact ⟨by omega,by omega,by omega⟩
  · rw [front _ (show r+3 < r+10 by omega), front _ (show r+4 < r+10 by omega), front _ (show r+5 < r+10 by omega), front _ (show r+6 < r+10 by omega), front _ (show r+7 < r+10 by omega), front _ (show r+8 < r+10 by omega), front _ (show r+9 < r+10 by omega), Ico_self, sum_empty]
    exact ⟨by omega,by omega,by omega⟩
  · rw [front _ (show r+4 < r+10 by omega), front _ (show r+5 < r+10 by omega), front _ (show r+6 < r+10 by omega), front _ (show r+7 < r+10 by omega), front _ (show r+8 < r+10 by omega), front _ (show r+9 < r+10 by omega), Ico_self, sum_empty]
    exact ⟨by omega,by omega,by omega⟩
  · rw [front _ (show r+5 < r+10 by omega), front _ (show r+6 < r+10 by omega), front _ (show r+7 < r+10 by omega), front _ (show r+8 < r+10 by omega), front _ (show r+9 < r+10 by omega), Ico_self, sum_empty]
    exact ⟨by omega,by omega,by omega⟩
  · rw [front _ (show r+6 < r+10 by omega), front _ (show r+7 < r+10 by omega), front _ (show r+8 < r+10 by omega), front _ (show r+9 < r+10 by omega), Ico_self, sum_empty]
    exact ⟨by omega,by omega,by omega⟩
  · rw [front _ (show r+7 < r+10 by omega), front _ (show r+8 < r+10 by omega), front _ (show r+9 < r+10 by omega), Ico_self, sum_empty]
    exact ⟨by omega,by omega,by omega⟩
  · rw [front _ (show r+8 < r+10 by omega), front _ (show r+9 < r+10 by omega), Ico_self, sum_empty]
    exact ⟨by omega,by omega,by omega⟩
  · rw [front _ (show r+9 < r+10 by omega), Ico_self, sum_empty]
    exact ⟨by omega,by omega,by omega⟩


theorem safe (p : Sharp u s) : Safe u s := by
  induction p with
  | nil => intro a ha;omega
  | @step r w _ hw hb ih =>
    simp only [block,decide_eq_true_eq] at hb
    rcases hb with rfl|rfl|rfl
    · exact safe_one ih hw
    · exact safe_four ih hw
    · exact safe_ten ih hw

end
end WitnessDescent.Gate.Tight
#print axioms WitnessDescent.Gate.Tight.safe
