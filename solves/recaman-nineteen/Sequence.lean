import PlayProof
import Mathlib.Data.Nat.Sqrt
namespace WitnessDescent.Sequence
open Finset Reverse.Joint
open scoped Classical
noncomputable section

/-- Recamán's sequence. A zero candidate has already occurred at time zero. -/
def a : ℕ → ℤ
  | 0 => 0
  | m+1 =>
    let x := a m - ((m:ℤ)+1)
    if x < 0 ∨ ∃ k : Fin m, a k.val = x then a m + ((m:ℤ)+1) else x
termination_by m => m
decreasing_by all_goals omega

lemma step (m : ℕ) : a (m+1) =
    if a m - ((m:ℤ)+1) < 0 ∨ ∃ k < m, a k = a m - ((m:ℤ)+1)
    then a m + ((m:ℤ)+1) else a m - ((m:ℤ)+1) := by
  rw [a]
  simp [Fin.exists_iff]

@[simp] lemma start : a 0 = 0 := by rw [a]

def walk (n : ℕ) (c : ℤ) : ℕ → ℤ
  | 0 => -c
  | t+1 => if a (n+t+1) = a (n+t) + ((n:ℤ)+t+1) then
    walk n c t + 1 else walk n c t - 1

variable {n s t L : ℕ} {c : ℤ}

lemma units (n L : ℕ) (c : ℤ) : UnitWalk (walk n c) L := by
  intro i _
  rw [walk]
  split <;> simp

lemma weighted (n i : ℕ) (c : ℤ) :
    a (n+i+1) - a (n+i) = ((n:ℤ)+i+1)*(walk n c (i+1) - walk n c i) := by
  rw [walk,step]
  push_cast
  split <;> simp
  split_ifs <;> first | ring1 | omega

lemma abel (n : ℕ) (c : ℤ) (hst : s ≤ t) :
    a (n+t) - a (n+s) = ((n:ℤ)+t)*(walk n c t - walk n c s)
      - ∑ i ∈ Ico s t, (walk n c i - walk n c s) := by
  let F := fun i : ℕ => ((n:ℤ)+i)*(walk n c i - walk n c s) - a (n+i)
  have e : ∑ i ∈ Ico s t, (walk n c i - walk n c s) = F t - F s := by
    rw [← sum_Ico_sub F hst]
    apply sum_congr rfl
    intro i _
    dsimp [F]
    have h := weighted n i c
    rw [Nat.add_succ n i]
    linarith only [h]
  rw [e]
  dsimp [F]
  ring

lemma lipschitz (n : ℕ) (c : ℤ) {i j : ℕ} (h : i ≤ j) :
    -(j:ℤ) ≤ walk n c j - walk n c i ∧ walk n c j - walk n c i ≤ (j:ℤ) := by
  induction j, h using Nat.le_induction with
  | base => omega
  | succ j _ ih => rcases units n (j+1) c j (by omega) with h | h <;> omega

lemma area_bound {f : ℕ → ℤ}
    (hf : ∀ i ∈ Ico s t, -(t:ℤ) ≤ f i ∧ f i ≤ (t:ℤ)) :
    -(t:ℤ)*t ≤ ∑ i ∈ Ico s t, f i ∧ ∑ i ∈ Ico s t, f i ≤ (t:ℤ)*t := by
  have lo := card_nsmul_le_sum (Ico s t) f (-(t:ℤ)) fun i hi => (hf i hi).1
  have hi := sum_le_card_nsmul (Ico s t) f (t:ℤ) fun i hi => (hf i hi).2
  rw [Nat.card_Ico, nsmul_eq_mul] at lo hi
  have le : ((t-s:ℕ):ℤ) ≤ t := by omega
  constructor <;> nlinarith

lemma variation (n t : ℕ) (c : ℤ) :
    -(t:ℤ)*t ≤ a (n+t) - a n - (n:ℤ)*(walk n c t+c) ∧
    a (n+t) - a n - (n:ℤ)*(walk n c t+c) ≤ (t:ℤ)*t := by
  have e : a (n+t) - a n - (n:ℤ)*(walk n c t+c) =
      ∑ i ∈ Ico 0 t, (walk n c t - walk n c i) := by
    have e := abel n c (Nat.zero_le t)
    simp only [Nat.add_zero,walk,sum_sub_distrib,sum_const,Nat.card_Ico,
      Nat.sub_zero,nsmul_eq_mul] at e ⊢
    linarith
  rw [e]
  exact area_bound (fun i hi => lipschitz n c (mem_Ico.mp hi).2.le)

/-- Within the window only Chardine's layer zero can collide. -/
lemma collision (c : ℤ) (hn : L*L < n) (ht : t < L) (hs : s < t) :
    a (n+s) = a (n+t) - ((n:ℤ)+t+1) ↔ Witness (walk n c) s t := by
  have e := abel n c hs.le
  have b := area_bound (s:=s) (t:=t) (f:=fun i => walk n c i - walk n c s)
    (fun i hi => by
      have := lipschitz n c (mem_Ico.mp hi).1
      have := (mem_Ico.mp hi).2
      omega)
  have htn : (t:ℤ)*t + 1 < (n:ℤ) + t := by
    have lt : t*t < n := (Nat.mul_le_mul ht.le ht.le).trans_lt hn
    have : (t:ℤ)*t < (n:ℤ) := by exact_mod_cast lt
    omega
  constructor
  · intro hit
    have hh : walk n c t = walk n c s + 1 := by
      rcases lt_trichotomy (walk n c t) (walk n c s+1) with h|h|h
      · have : walk n c t ≤ walk n c s := by omega
        nlinarith
      · exact h
      · have : walk n c s + 2 ≤ walk n c t := by omega
        nlinarith
    refine ⟨hs,hh,?_⟩
    rw [hh] at e
    linarith
  · rintro ⟨_,h,hh⟩
    rw [h,hh] at e
    linarith

end
end WitnessDescent.Sequence
