import Window

namespace WitnessDescent.Gate
open Finset
open scoped Classical
noncomputable section

variable {u : ℕ → ℤ} {N a t : ℕ} {M : ℕ → Prop}

/-- The signed area becomes an exact budget on the balances and the later
unmarked rises. The identity needs no global inequality. -/
theorem area_ledger (h : UnitWalk u N) (m : Marks u M N) (ht : t ≤ N)
    (hw : Witness u a t) :
    ∑ i ∈ Ico a t, (balance u M i + L u M i t) =
      ((t:ℤ)-a) * (balance u M t+1) + 1 := by
  have eq : ∀ i ∈ Ico a t, balance u M i + L u M i t =
      (balance u M t+1) - (u i - u a) := by
    intro i hi
    have hi' := (mem_Ico.mp hi).2.le
    have add : L u M 0 i + L u M i t = L u M 0 t :=
      sum_Ico_consecutive _ (Nat.zero_le i) hi'
    rw [account h m (hi'.trans ht), account h m ht]
    have := hw.2.1
    unfold credit;omega
  rw [sum_congr rfl eq, sum_sub_distrib, hw.2.2]
  simp [Nat.cast_sub hw.1.le]

theorem deficit_one (h : UnitWalk u N) (m : Marks u M N)
    (st : Strict u M N) (hn : 0 < N) : balance u M N = -1 := by
  have h0 := (st 0 hn).1
  have bz : balance u M 0 = 0 := by simp [balance,downs,selected]
  have hprev := (st (N-1) (by omega)).2
  rw [account h m le_rfl]
  rw [account h m (by omega)] at hprev
  have hstep := h (N-1) (by omega)
  have add : L u M 0 (N-1) + lossAt u M (N-1) = L u M 0 N := by
    conv => rhs; arg 4; rw [← Nat.sub_add_cancel hn]
    exact (sum_Ico_succ_top (Nat.zero_le _) _).symm
  have pos : 0 ≤ lossAt u M (N-1) := by unfold lossAt; split <;> omega
  rw [Nat.sub_add_cancel hn] at hstep
  unfold credit at *
  omega

/-- Necessary conditions for a failure of the unrestricted conjecture. -/
def Critical (u : ℕ → ℤ) (N : ℕ) : Prop :=
  ∃ n, n ≤ N ∧ balance u (Rise u) n = -1 ∧
    (∀ i < n, 0 ≤ balance u (Rise u) i) ∧
    ∃ t, t < n ∧ n < t+104 ∧ Rise u t ∧ balance u (Rise u) t ≤ 6 ∧
    ∀ a, Witness u a t →
      let q := balance u (Rise u) t
      (if q ≤ 3 then 39 else if q = 4 then 43 else if q = 5 then 51 else 55) ≤ t-a ∧
      39 ≤ t-a ∧ 19 ≤ D u a t ∧ L u (Rise u) a t ≤ q+1 ∧
      4 * L u (Rise u) a t ≤ D u a t + 1 ∧
      ∑ i ∈ Ico a t, (balance u (Rise u) i + L u (Rise u) i t) =
        ((t:ℤ)-a) * (q+1) + 1

theorem locate (cert : closed true 104 0 [] = true) (h : UnitWalk u N)
    (bad : (downs u 0 N).card < (rises u N).card) : Critical u N := by
  rw [rises_eq] at bad
  obtain ⟨n,hn,hw,leg,st⟩ := first_bad h rise_mark (by unfold balance;omega)
  have hnN : n ≤ N := by
    by_contra! hh
    have := (st N hh).2
    unfold balance at this;omega
  obtain ⟨t,lt,near,hit,low,den⟩ := obstruction cert hw st hn
  simp [free] at low
  refine ⟨n,hnN,deficit_one hw leg st hn,fun i hi => (st i hi).2,
    t,lt,near,hit,by omega,?_⟩
  intro a wit
  have hb := den a wit
  have ha := (st a (wit.1.trans lt)).2
  have acc := window_loss hw leg lt wit
  obtain ⟨len,j,eq⟩ := duration hw lt.le wit
  refine ⟨?_,?_,?_,by omega,?_,area_ledger hw leg lt.le wit⟩ <;>
    simp [budget] at hb <;> split_ifs at hb ⊢ <;> omega

theorem size_of_critical (c : Critical u N) :
    40 ≤ N ∧ 19 ≤ (downs u 0 N).card := by
  obtain ⟨n,hn,_,_,t,lt,_,⟨_,a,wit⟩,_,all⟩ := c
  obtain ⟨_,len,b,_⟩ := all a wit
  have sub : downs u a t ⊆ downs u 0 N := fun _ h => extend_down (by omega) h
  have := card_le_card sub
  rw [drop_count] at b
  omega

end
end WitnessDescent.Gate
#print axioms WitnessDescent.Gate.locate
