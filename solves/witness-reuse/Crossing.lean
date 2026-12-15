import Critical
import Overlap
namespace Valley
open WitnessDescent WitnessDescent.Gate
variable {u : ℕ → ℤ} {N : ℕ}

/-- A critical rise forces a collection of other distinct rises whose
entire witness sets precede the start of the critical chord. -/
def Interference (u : ℕ → ℤ) (N : ℕ) : Prop :=
  ∃ n, n ≤ N ∧ balance u (Rise u) n = -1 ∧
    (∀ i < n, 0 ≤ balance u (Rise u) i) ∧
    ∃ t, t < n ∧ n < t+104 ∧ Rise u t ∧ balance u (Rise u) t ≤ 6 ∧
    ∀ a, Witness u a t →
      let q := balance u (Rise u) t
      39 ≤ t-a ∧ 3 ≤ (outside u a t).card ∧
        3 + balance u (Rise u) a ≤ (outside u a t).card ∧
        (if 45 ≤ t-a then (9:ℤ) else 8) - q + balance u (Rise u) a ≤ (outside u a t).card

theorem crossed (h : UnitWalk u N) (c : Critical u N) : Interference u N := by
  obtain ⟨n,nn,deficit,before,t,tn,near,hit,low,all⟩ := c
  refine ⟨n,nn,deficit,before,t,tn,near,hit,low,?_⟩
  intro a w
  have ht := tn.trans_le nn
  obtain ⟨big,lg,_⟩ := all a w
  have cnt := imports h ht.le w lg
  have ledger := window_loss h rise_mark ht w
  have nnA := before a (w.1.trans tn)
  dsimp only
  split_ifs at * <;> omega

end Valley
#print axioms Valley.crossed
namespace Valley
open WitnessDescent WitnessDescent.Gate
variable {u : ℕ → ℤ} {N : ℕ}

/-- Condition on one choice of start per marked rise. -/
def Sparse (u : ℕ → ℤ) (N : ℕ) : Prop :=
  ∀ t < N, Rise u t → ∃ a, Witness u a t ∧
    (t-a ≤ 38 ∨ ((outside u a t).card : ℤ) ≤ balance u (Rise u) a + 2)

theorem excludes (h : Sparse u N) : ¬ Interference u N := by
  rintro ⟨n,hn,_,_,t,lt,_,hit,small,all⟩
  obtain ⟨a,w,opt⟩ := h t (lt.trans_le hn) hit
  obtain ⟨long,_,many,_⟩ := all a w
  omega
end Valley
