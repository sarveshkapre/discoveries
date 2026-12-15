import LastBlock

namespace WitnessDescent.Gate.Tight
open Finset
open scoped Classical
noncomputable section
variable {u : ℕ → ℤ} {N a s t r : ℕ} {M : ℕ → Prop} {cs : List Cell} {w : List Bool}

lemma safe_nonneg {fuel : ℕ} (cert : tree fuel 0 [] [] = true)
    (h : UnitWalk u N) (mark : Marks u M N) (loc : Local u M N) :
    0 ≤ balance u M N := by
  by_contra! neg
  obtain ⟨n,hn,hw,m,st⟩ := first_bad h mark neg
  have hnN : n ≤ N := by
    by_contra! hN
    have := (st N hN).2
    omega
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have row := st t (Nat.lt_succ_self _)
  have eq : L u M t (t+1) = lossAt u M t := by simp [L]
  have step := hw t (Nat.lt_succ_self _)
  change L u M t (t+1) + balance u M t < u (t+1) - u t ∧ 0 ≤ balance u M t at row
  rw [eq] at row
  have pos : 0 ≤ lossAt u M t := by unfold lossAt;split <;> omega
  have zero : balance u M t = 0 := by omega
  have marked : M t := by
    by_contra no
    have up : u (t+1) = u t+1 := by omega
    rw [show lossAt u M t = 1 by simp [lossAt,up,no]] at row
    omega
  have prior := at_zero cert (N:=t) (fun i hi => hw i (by omega))
    (fun i hi => m i (by omega)) (fun i hi => loc i (by omega))
    (fun i hi => (st i (by omega)).2) zero
  obtain ⟨a,hit,_⟩ := loc t (by omega) marked
  have b := (safe prior a hit.1).2.1
  rw [hit.2.2] at b
  omega

theorem classify {fuel : ℕ} (cert : tree fuel 0 [] [] = true)
    (h : UnitWalk u N) (mark : Marks u M N) (loc : Local u M N)
    (eq : (downs u 0 N).card ≤ (selected M N).card) : Sharp u N := by
  have nn := safe_nonneg cert h mark loc
  apply at_zero cert h mark loc
  · intro i hi
    exact safe_nonneg cert (fun j hj => h j (hj.trans hi))
      (fun j hj => mark j (hj.trans hi)) (fun j hj => loc j (hj.trans hi))
  · unfold balance at *; omega

lemma certificate {K : ℕ} (h : UnitWalk u N) (le : K ≤ 38) :
    Local u (Short u K) N := by
  rintro i hi ⟨_,a,hw,b⟩
  obtain ⟨d,j,hj⟩ := duration h hi.le hw
  exact ⟨a,hw,by omega⟩
end
end WitnessDescent.Gate.Tight
#print axioms WitnessDescent.Gate.Tight.classify
