module

public import GreedyPrefix

@[expose] public section

namespace A369818

private theorem collision_three_iff {h A C x : ℕ} (ha : 1 < A) (hc : A < C) (hx : C < x)
    (hp : IsBn h {0,C,A,1}) :
    IsBn h {0,x,C,A,1} ↔
    ∀ s v u j : ℤ, 1 ≤ s → SignedBudget (h : ℤ) s 0 v u j →
      s*(x : ℤ) = v*(C : ℤ)+u*(A : ℤ)+j → False := by
  have hC : C ∉ ({A,1} : Finset ℕ) := by simp; omega
  have hA : A ∉ ({1} : Finset ℕ) := by simp; omega
  have he := extension_iff_no_collision (T := {C,A,1}) (x := x)
    (by simp; omega) (by simp; omega) (by omega) hp
  rw [he]
  constructor
  · intro ht s v u j hs hb hxform
    let z : ℕ → ℤ := fun y => if y = C then v else if y = A then u else j
    apply ht s z hs
    · simpa [z, Finset.sum_insert hC, Finset.sum_insert hA,
        show A ≠ C by omega, show 1 ≠ C by omega, show 1 ≠ A by omega, add_assoc]
        using hb.1
    · simpa [z, Finset.sum_insert hC, Finset.sum_insert hA,
        show A ≠ C by omega, show 1 ≠ C by omega, show 1 ≠ A by omega, add_assoc]
        using hb.2
    · simpa [z, Finset.sum_insert hC, Finset.sum_insert hA,
        show A ≠ C by omega, show 1 ≠ C by omega, show 1 ≠ A by omega, add_assoc]
        using hxform
  · intro ht s z hs hzp hzm hzw
    apply ht s (z C) (z A) (z 1) hs
    · simp only [Finset.sum_insert hC, Finset.sum_insert hA, Finset.sum_singleton] at hzp hzm
      simpa [SignedBudget, add_assoc] using And.intro hzp hzm
    · simpa [Finset.sum_insert hC, Finset.sum_insert hA, add_assoc] using hzw

private theorem collision_four_iff {h A C D x : ℕ}
    (ha : 1 < A) (hc : A < C) (hd : C < D) (hx : D < x)
    (hp : IsBn h {0,D,C,A,1}) :
    IsBn h {0,x,D,C,A,1} ↔
    ∀ s w v u j : ℤ, 1 ≤ s → SignedBudget (h : ℤ) s w v u j →
      s*(x : ℤ) = w*(D : ℤ)+v*(C : ℤ)+u*(A : ℤ)+j → False := by
  have hD : D ∉ ({C,A,1} : Finset ℕ) := by simp; omega
  have hC : C ∉ ({A,1} : Finset ℕ) := by simp; omega
  have hA : A ∉ ({1} : Finset ℕ) := by simp; omega
  have he := extension_iff_no_collision (T := {D,C,A,1}) (x := x)
    (by simp; omega) (by simp; omega) (by omega) hp
  rw [he]
  constructor
  · intro ht s w v u j hs hb hxform
    let z : ℕ → ℤ := fun y => if y = D then w else if y = C then v else if y = A then u else j
    have hCD : C ≠ D := by omega
    have hAD : A ≠ D := by omega
    have h1D : 1 ≠ D := by omega
    have hAC : A ≠ C := by omega
    have h1C : 1 ≠ C := by omega
    have h1A : 1 ≠ A := by omega
    apply ht s z hs
    · simpa [z, Finset.sum_insert hD, Finset.sum_insert hC, Finset.sum_insert hA,
        hCD, hAD, h1D, hAC, h1C, h1A, add_assoc] using hb.1
    · simpa [z, Finset.sum_insert hD, Finset.sum_insert hC, Finset.sum_insert hA,
        hCD, hAD, h1D, hAC, h1C, h1A, add_assoc] using hb.2
    · simpa [z, Finset.sum_insert hD, Finset.sum_insert hC, Finset.sum_insert hA,
        hCD, hAD, h1D, hAC, h1C, h1A, add_assoc] using hxform
  · intro ht s z hs hzp hzm hzw
    apply ht s (z D) (z C) (z A) (z 1) hs
    · simp only [Finset.sum_insert hD, Finset.sum_insert hC, Finset.sum_insert hA,
        Finset.sum_singleton] at hzp hzm
      simpa [SignedBudget, add_assoc] using And.intro hzp hzm
    · simpa [Finset.sum_insert hD, Finset.sum_insert hC, Finset.sum_insert hA, add_assoc] using hzw

theorem greedy_four (h D : ℕ) (m odd : ℤ) (hm : 1 ≤ m) (ho : odd = 0 ∨ odd = 1)
    (hh : (h : ℤ) = 2*m-odd)
    (hd : (D : ℤ) = m*(↑(h*(h+1)+1) : ℤ)+(m-odd)*(↑(h+1) : ℤ)+(m+1-odd)) :
    greedy h 5 = [0,1,h+1,h*(h+1)+1,D] ∧ IsBn h {0,D,h*(h+1)+1,h+1,1} := by
  let A := h+1
  let C := h*A+1
  have hpos : 1 ≤ h := by omega
  obtain ⟨hgreedy, hbn⟩ := greedy_three h hpos
  have ha : 1 < A := by dsimp [A]; omega
  have hc : A < C := by
    have hh1 := Nat.mul_le_mul_right A hpos
    dsimp [C]; omega
  have hD : C < D := by
    have hmC := mul_le_mul_of_nonneg_right hm (show 0 ≤ (C : ℤ) by omega)
    have hmA := mul_nonneg (show 0 ≤ m-odd by omega) (show 0 ≤ (A : ℤ) by omega)
    simp only [one_mul] at hmC
    change (D : ℤ) = m*(C : ℤ)+(m-odd)*(A : ℤ)+(m+1-odd) at hd
    omega
  have hprefix : IsBn h {0,C,A,1} := by
    convert hbn using 1 <;> ext y <;> simp [A,C,or_comm,or_left_comm,or_assoc]
  have hvalid : IsBn h {0,D,C,A,1} := (collision_three_iff ha hc hD hprefix).2 (by
    intro s v u j hs hb heq
    exact fourth_no_signed_collision hm ho hh rfl rfl hd hs hb heq)
  refine ⟨?_, hvalid⟩
  apply greedy_step hgreedy
  · intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> omega
  · convert hvalid using 1 <;> ext y <;> simp [A,C,or_comm,or_left_comm,or_assoc]
  · intro x hx hmem hbnx
    have hxlo : C < x := hmem C (by simp [A,C])
    have hb : IsBn h {0,x,C,A,1} := by
      convert hbnx using 1 <;> ext y <;> simp [A,C,or_comm,or_left_comm,or_assoc]
    obtain ⟨v,u,j,hbudget,hform⟩ := fourth_has_signed_collision (a := (A : ℤ)) (c := (C : ℤ)) (x := (x : ℤ)) hm ho hh rfl rfl hd
      (by exact_mod_cast hxlo) (by exact_mod_cast hx)
    exact (collision_three_iff ha hc hxlo hprefix).mp hb 1 v u j le_rfl hbudget (by simpa only [one_mul] using hform)

theorem greedy_five {h A C D X : ℕ}
    (ha : 1 < A) (hc : A < C) (hd : C < D) (hx : D < X)
    (hgreedy : greedy h 5 = [0,1,A,C,D])
    (hprefix : IsBn h {0,D,C,A,1})
    (hvalid : ∀ s w v u j : ℤ, 1 ≤ s → SignedBudget (h : ℤ) s w v u j →
      s*(X : ℤ) = w*(D : ℤ)+v*(C : ℤ)+u*(A : ℤ)+j → False)
    (hinterior : ∀ x : ℤ, (D : ℤ) < x → x < (X : ℤ) →
      ∃ w v u j, SignedBudget (h : ℤ) 1 w v u j ∧
        x = w*(D : ℤ)+v*(C : ℤ)+u*(A : ℤ)+j) :
    greedy h 6 = [0,1,A,C,D,X] := by
  apply greedy_step hgreedy
  · intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl <;> omega
  · have h := (collision_four_iff ha hc hd hx hprefix).2 hvalid
    convert h using 1 <;> ext y <;> simp [or_comm,or_left_comm,or_assoc]
  · intro x hxmid hmem hbnx
    have hlow : D < x := hmem D (by simp)
    have hb : IsBn h {0,x,D,C,A,1} := by
      convert hbnx using 1 <;> ext y <;> simp [or_comm,or_left_comm,or_assoc]
    obtain ⟨w,v,u,j,hbudget,hform⟩ := hinterior x (by exact_mod_cast hlow) (by exact_mod_cast hxmid)
    exact (collision_four_iff ha hc hd hlow hprefix).mp hb 1 w v u j le_rfl hbudget (by simpa only [one_mul] using hform)

end A369818

#print axioms A369818.greedy_four
#print axioms A369818.greedy_five
