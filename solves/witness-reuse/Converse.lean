import Forward

namespace WitnessDescent.Gate.Tight
open Finset
open scoped Classical
noncomputable section
variable {u : ℕ → ℤ} {N a s t r : ℕ} {M : ℕ → Prop} {cs : List Cell} {w : List Bool}

variable {K : ℕ}
def score (u : ℕ → ℤ) (K i : ℕ) : ℤ :=
  dropAt u i - if Short u K i then 1 else 0

lemma down_bound : score u K t ≤ 1 := by
  unfold score dropAt
  split_ifs <;> omega

lemma up_bound (h : u (t+1) = u t+1) : score u K t ≤ 0 := by
  unfold score dropAt
  split_ifs <;> omega

lemma hit_bound (h : u (t+1) = u t+1) (lit : Witness u a t)
    (le : t ≤ a+K) : score u K t ≤ -1 := by
  rw [score,if_pos (show Short u K t from ⟨h,a,lit,le⟩)]
  unfold dropAt; split <;> omega

lemma by_steps (u : ℕ → ℤ) (K N : ℕ) :
    balance u (Short u K) N = ∑ i ∈ Ico 0 N, score u K i := by
  simp only [score,sum_sub_distrib]
  change _ = D u 0 N - _
  rw [drop_count, ← sum_filter, ← range_eq_Ico]
  simp [balance,selected]

set_option maxHeartbeats 1000000

lemma net_one (p : Along u r one) :
    ∑ i ∈ Ico r (r+1), score u K i ≤ 0 := by
  simp [one,Along] at p
  have h0 := up_bound (u:=u) (K:=K) (t:=r) (by omega)
  rw [front _ (show r < r+1 by omega), Ico_self, sum_empty]
  omega

lemma net_four (p : Along u r four) (hk : 7 ≤ K) :
    ∑ i ∈ Ico r (r+4), score u K i ≤ 0 := by
  simp [four,Along,Nat.add_assoc] at p
  have h0 := down_bound (u:=u) (K:=K) (t:=r)
  have h1 := up_bound (u:=u) (K:=K) (t:=(r+1)) (by change u (r+2) = u (r+1)+1; omega)
  have h2 := up_bound (u:=u) (K:=K) (t:=(r+2)) (by change u (r+3) = u (r+2)+1; omega)
  have w3 : Witness u r (r+3) := by
    refine ⟨by omega,by omega,?_⟩
    rw [front _ (show r < r+3 by omega),
      front _ (show (r+1) < r+3 by omega),
      front _ (show (r+2) < r+3 by omega), Ico_self, sum_empty]
    omega
  have h3 := hit_bound (K:=K) (by change u (r+4) = u (r+3)+1; omega) w3 (by omega)
  rw [front _ (show r < r+4 by omega),
      front _ (show (r+1) < r+4 by omega),
      front _ (show (r+2) < r+4 by omega),
      front _ (show (r+3) < r+4 by omega), Ico_self, sum_empty]
  omega

lemma net_ten (p : Along u r ten) (hk : 7 ≤ K) :
    ∑ i ∈ Ico r (r+10), score u K i ≤ 0 := by
  simp [ten,Along,Nat.add_assoc] at p
  have h0 := down_bound (u:=u) (K:=K) (t:=r)
  have h1 := down_bound (u:=u) (K:=K) (t:=(r+1))
  have h2 := up_bound (u:=u) (K:=K) (t:=(r+2)) (by change u (r+3) = u (r+2)+1; omega)
  have h3 := up_bound (u:=u) (K:=K) (t:=(r+3)) (by change u (r+4) = u (r+3)+1; omega)
  have w4 : Witness u (r+1) (r+4) := by
    refine ⟨by omega,by omega,?_⟩
    rw [front _ (show (r+1) < r+4 by omega),
      front _ (show (r+2) < r+4 by omega),
      front _ (show (r+3) < r+4 by omega), Ico_self, sum_empty]
    omega
  have h4 := hit_bound (K:=K) (by change u (r+5) = u (r+4)+1; omega) w4 (by omega)
  have h5 := up_bound (u:=u) (K:=K) (t:=(r+5)) (by change u (r+6) = u (r+5)+1; omega)
  have h6 := down_bound (u:=u) (K:=K) (t:=(r+6))
  have w7 : Witness u r (r+7) := by
    refine ⟨by omega,by omega,?_⟩
    rw [front _ (show r < r+7 by omega),
      front _ (show (r+1) < r+7 by omega),
      front _ (show (r+2) < r+7 by omega),
      front _ (show (r+3) < r+7 by omega),
      front _ (show (r+4) < r+7 by omega),
      front _ (show (r+5) < r+7 by omega),
      front _ (show (r+6) < r+7 by omega), Ico_self, sum_empty]
    omega
  have h7 := hit_bound (K:=K) (by change u (r+8) = u (r+7)+1; omega) w7 (by omega)
  have h8 := up_bound (u:=u) (K:=K) (t:=(r+8)) (by change u (r+9) = u (r+8)+1; omega)
  have w9 : Witness u (r+6) (r+9) := by
    refine ⟨by omega,by omega,?_⟩
    rw [front _ (show (r+6) < r+9 by omega),
      front _ (show (r+7) < r+9 by omega),
      front _ (show (r+8) < r+9 by omega), Ico_self, sum_empty]
    omega
  have h9 := hit_bound (K:=K) (by change u (r+10) = u (r+9)+1; omega) w9 (by omega)
  rw [front _ (show r < r+10 by omega),
      front _ (show (r+1) < r+10 by omega),
      front _ (show (r+2) < r+10 by omega),
      front _ (show (r+3) < r+10 by omega),
      front _ (show (r+4) < r+10 by omega),
      front _ (show (r+5) < r+10 by omega),
      front _ (show (r+6) < r+10 by omega),
      front _ (show (r+7) < r+10 by omega),
      front _ (show (r+8) < r+10 by omega),
      front _ (show (r+9) < r+10 by omega), Ico_self, sum_empty]
  omega

theorem enough (p : Sharp u N) (hk : 7 ≤ K) :
    balance u (Short u K) N ≤ 0 := by
  rw [by_steps]
  induction p with
  | nil => simp
  | @step r w _ hw hb ih =>
    rw [← sum_Ico_consecutive _ (Nat.zero_le r) (Nat.le_add_right _ _)]
    apply add_nonpos ih
    simp only [block,decide_eq_true_eq] at hb
    rcases hb with rfl|rfl|rfl
    · exact net_one hw
    · exact net_four hw hk
    · exact net_ten hw hk
end
end WitnessDescent.Gate.Tight
#print axioms WitnessDescent.Gate.Tight.enough
