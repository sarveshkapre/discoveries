module

public import A380383

@[expose] public section

/-!
# Attainment at a prescribed district count

The lower estimate is in A380383 alongside the district inequalities.
The constructions here use strict wins, empty losses, and at most one tie.
-/

namespace LastEven.Fixed

private lemma make_win {d r k : ℕ} (hd : 1 ≤ d) (a b c f g : ℕ)
    (hl : a+b+c+f+g = k) (hr : b+g+c*(d%2) = r) (hw : f+g < a+b) :
    win (d*k+r) k (a*(d/2+1) + b*((d+1)/2+1) + c*((d+1)/2)) := by
  let x : District := ⟨d,d/2+1⟩
  let y : District := ⟨d+1,(d+1)/2+1⟩
  let z : District := ⟨d+d%2,(d+1)/2⟩
  let u : District := ⟨d,0⟩
  let v : District := ⟨d+1,0⟩
  refine ⟨d,List.replicate a x ++ List.replicate b y ++ List.replicate c z ++
    List.replicate f u ++ List.replicate g v,hd,?_,?_,?_,?_,?_⟩
  · intro s hs
    simp only [List.mem_append,List.mem_replicate] at hs
    rcases hs with ((((⟨_,rfl⟩|⟨_,rfl⟩)|⟨_,rfl⟩)|⟨_,rfl⟩)|⟨_,rfl⟩) <;>
      simp [admissible,x,y,z,u,v] <;> omega
  · simp only [List.map_append,List.map_replicate,List.sum_append,List.sum_replicate,
      nsmul_eq_mul,x,y,z,u,v]
    linarith only [congrArg (fun m => d*m) hl,hr]
  · simp [List.map_replicate,List.sum_replicate,x,y,z,u,v,Nat.add_assoc]
  · have hx : score x = 1 := by simp [score,x]; omega
    have hy : score y = 1 := by simp [score,y]; omega
    have hz : score z = 0 := by simp [score,z]; omega
    have hu : score u = -1 := by simp [score,u,show 0 < d by omega]
    have hv : score v = -1 := by simp [score,v]
    simp only [List.map_append,List.map_replicate,List.sum_append,List.sum_replicate,
      nsmul_eq_mul,hx,hy,hz,hu,hv,mul_zero]
    omega
  · simpa only [List.length_append,List.length_replicate] using hl

/-- For odd smaller size the extra cost is the number of larger wins.
One may tie a larger district if k is even and there is one. -/
private lemma odd_base {d k r : ℕ} (hd : 1 ≤ d) (hr : r < k) (ho : d%2=1) :
    win (d*k+r) k (row d k r) := by
  let m := k/2
  let b := r-m
  let c := if k%2=0 ∧ 0<r then 1 else 0
  let a := m+1-c-b
  let f := k-r-a
  let g := r-b-c
  have he : a+b+c=m+1 ∧ a+b+c+f+g=k ∧ b+g+c*(d%2)=r ∧ f+g<a+b := by
    rw [ho,mul_one]
    unfold f g a b m c
    split <;> omega
  have hv : row d k r = a*(d/2+1) + b*((d+1)/2+1) + c*((d+1)/2) := by
    simp only [row,ite_eq_left ho,show (d+1)/2=d/2+1 by omega]
    change (d/2+1)*(m+1)+b=_
    rw [← he.1]
    ring
  rw [hv]
  exact make_win hd a b c f g he.2.1 he.2.2.1 he.2.2.2

/-- For even smaller size all wins have the same cost. Tie one
smaller district in the even case. At least one exists because r < k. -/
private lemma even_base {d k r : ℕ} (hd : 1 ≤ d) (hr : r < k) (ho : d%2=0) :
    win (d*k+r) k (row d k r) := by
  let m := k/2
  let c := if k%2=0 then 1 else 0
  let b := min r (m+1-c)
  let a := m+1-c-b
  let f := k-r-a-c
  let g := r-b
  have he : a+b+c=m+1 ∧ a+b+c+f+g=k ∧ b+g+c*(d%2)=r ∧ f+g<a+b := by
    rw [ho,mul_zero]
    unfold f g a b m c
    split <;> omega
  have hv : row d k r = a*(d/2+1) + b*((d+1)/2+1) + c*((d+1)/2) := by
    have hp : a*(d/2+1) + b*(d/2+1) + c*(d/2) + c = (d/2+1)*(m+1) := by
      rw [← he.1]
      ring
    simp only [row,ite_eq_right (show d%2 ≠ 1 by omega),show (d+1)/2 = d/2 by omega]
    unfold m at hp
    rw [← hp]
    split
    · rename_i hk
      rw [show c=1 from ite_eq_left hk,Nat.add_sub_cancel]
    · rename_i hk
      rw [show c=0 from ite_eq_right hk,Nat.add_zero]
  rw [hv]
  exact make_win hd a b c f g he.2.1 he.2.2.1 he.2.2.2

theorem minimum {n k : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) :
    win n k (cost n k) ∧ ∀ V, win n k V → cost n k ≤ V := by
  refine ⟨?_,fun _ h => (necessary h).2.2⟩
  have hd := Nat.div_pos hn hk
  have hr := Nat.mod_lt n hk
  have he : n/k*k+n%k = n := by rw [Nat.mul_comm,Nat.div_add_mod]
  unfold cost
  by_cases ho : n/k%2=1
  · simpa only [he] using odd_base hd hr ho
  · simpa only [he] using even_base hd hr (by omega)

theorem feasible_of_win {n k V : ℕ} (h : win n k V) : feasible n V := by
  obtain ⟨d,xs,hd,hx,hn,hv,hs,_⟩ := h
  exact ⟨d,xs,hd,hx,hn,hv,hs⟩

theorem global_le {n k : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) :
    a n ≤ cost n k :=
  Nat.sInf_le (s:={V | feasible n V}) (feasible_of_win (minimum hk hn).1)

theorem best_exists {n : ℕ} (hn : 1 ≤ n) :
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ cost n k = a n := by
  obtain ⟨d,xs,hd,hx,hn',hv,hs⟩ := attained hn
  have h : win n xs.length (a n) := ⟨d,xs,hd,hx,hn',hv,hs,rfl⟩
  obtain ⟨hk,hle,hc⟩ := necessary h
  exact ⟨_,hk,hle,le_antisymm hc (global_le hk hle)⟩

end LastEven.Fixed
