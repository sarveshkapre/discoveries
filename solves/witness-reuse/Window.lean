import Proof

namespace WitnessDescent.Gate
open Finset
open scoped Classical
noncomputable section

variable {w : Bool} {u : ℕ → ℤ} {N a t : ℕ} {M : ℕ → Prop}

theorem duration (h : UnitWalk u N) (ht : t ≤ N) (hw : Witness u a t) :
    (t:ℤ)-a = 2*D u a t+1 ∧ ∃ j : ℕ, D u a t = 2*(j:ℤ)+1 := by
  obtain ⟨j,je,_⟩ := odd_down_count h ht hw
  constructor
  · have eq : u t - u a = (t:ℤ)-a - 2*D u a t := by
      have count : (t:ℤ)-a = ∑ _i ∈ Ico a t, (1:ℤ) := by
        simp [Nat.cast_sub hw.1.le]
      rw [← sum_Ico_sub u hw.1.le,count,D,mul_sum,← sum_sub_distrib]
      apply sum_congr rfl
      intro i hi
      have := h i ((mem_Ico.mp hi).2.trans_le ht)
      unfold dropAt;split <;> omega
    have := hw.2.1
    omega
  · rw [drop_count,je]
    exact ⟨j,by simp⟩

def Short (u : ℕ → ℤ) (k t : ℕ) :=
  u (t+1)=u t+1 ∧ ∃ a, Witness u a t ∧ t ≤ a+k

theorem legal_short (h : UnitWalk u N) : Legal w u (Short u (if w then 38 else 34)) N := by
  refine ⟨fun _ _ m => m.1,?_⟩
  rintro t ht ⟨_,a,hw,b⟩
  obtain ⟨len,j,eq⟩ := duration h ht.le hw
  right
  refine ⟨a,hw,?_⟩
  cases w <;> simp [budget] at b ⊢ <;> split_ifs <;> omega

/-- A marked first failure has to use a forbidden step near its right endpoint. -/
theorem obstruction {fuel : ℕ} (cert : closed w fuel 0 [] = true)
    (h : UnitWalk u N) (st : Strict u M N) (hn : 0<N) :
    ∃ t, t < N ∧ N < t+fuel ∧ M t ∧ balance u M t + 1 < free w ∧
      ∀ a, Witness u a t → budget w (balance u M t+1) < D u a t := by
  by_contra no
  have all : ∀ i, N < i+fuel → i < N → Guard w u M i := by
    intro i b lt yes
    by_contra hg
    have nb : balance u M i + 1 < free w := by
      by_contra hh
      exact hg (.inl (by omega))
    exact no ⟨i,lt,b,yes,nb,fun a hw => by
      by_contra hh
      exact hg (.inr ⟨a,hw,by omega⟩)⟩
  have hx := no_prune (w:=w) h st (.nil : Good u N N N []) le_rfl hn fuel all
  rw [show credit u N N = 0 by simp [credit],cert] at hx
  contradiction

theorem window_loss (h : UnitWalk u N) (m : Marks u M N) (ht : t < N)
    (hw : Witness u a t) :
    balance u M a + L u M a t = balance u M t + 1 := by
  have x : L u M 0 a + L u M a t = L u M 0 t :=
    sum_Ico_consecutive _ (Nat.zero_le a) hw.1.le
  rw [account h m (hw.1.trans ht).le,account h m ht.le]
  have := hw.2.1
  unfold credit;omega

theorem rise_mark : Marks u (Rise u) N := fun _ _ hi => hi.1

theorem rises_eq (u : ℕ → ℤ) (N : ℕ) : rises u N = selected (Rise u) N := rfl
end
end WitnessDescent.Gate
#print axioms WitnessDescent.Gate.obstruction
