module

public import PrefixFour
public import MultisetBridge

@[expose] public section

namespace A369818

/-- The greedy list recurrence from the exact catalog statement. -/
noncomputable def greedy (n : ℕ) : ℕ → List ℕ
  | 0 => []
  | k+1 =>
    let L := greedy n k
    L ++ [sInf {x : ℕ | (∀ y ∈ L, y < x) ∧ IsBn n (insert x L.toFinset)}]

theorem greedy_step {n k x : ℕ} {L : List ℕ} (hL : greedy n k = L)
    (hx : ∀ y ∈ L, y < x) (hvalid : IsBn n (insert x L.toFinset))
    (hminimal : ∀ t < x, (∀ y ∈ L, y < t) → ¬ IsBn n (insert t L.toFinset)) :
    greedy n (k+1) = L ++ [x] := by
  let S := {y : ℕ | (∀ z ∈ L, z < y) ∧ IsBn n (insert y L.toFinset)}
  have hxS : x ∈ S := ⟨hx, hvalid⟩
  have hinf : sInf S ∈ S := Nat.sInf_mem ⟨x, hxS⟩
  have hmin : x ≤ sInf S := by
    by_contra! h
    exact hminimal _ h hinf.1 hinf.2
  have heq := (Nat.sInf_le hxS).antisymm hmin
  rw [greedy, hL, heq]

private theorem bn_zero (h : ℕ) : IsBn h {0} := by
  simpa using (multiset_iff_signed h ∅ (by simp)).2 (by simp)

private theorem bn_one (h : ℕ) : IsBn h {0, 1} := by
  have hzero : IsBn h (insert (0 : ℕ) ∅) := by simpa using bn_zero h
  apply (extension_iff_no_collision (T := ∅) (x := 1) (by simp) (by simp) (by decide) hzero).2
  intro s z hs _ _ heq
  simp at heq
  omega

private theorem bn_a (h : ℕ) (hh : 1 ≤ h) : IsBn h {0, h+1, 1} := by
  apply (extension_iff_no_collision (T := {1}) (x := h+1)
    (by simp) (by simp; omega) (by omega) (bn_one h)).2
  intro s z hs hp hn heq
  simp only [Finset.sum_singleton, Nat.cast_one, mul_one, Nat.cast_add] at hp hn heq
  have hge := mul_le_mul_of_nonneg_right hs (show (0 : ℤ) ≤ (h : ℤ)+1 by omega)
  simp only [one_mul] at hge
  omega

private theorem not_bn_before_a {h x : ℕ} (hx : 1 < x) (hhi : x < h+1) :
    ¬ IsBn h {0,x,1} := by
  intro hbad
  have solve := (extension_iff_no_collision (T := {1}) (x := x)
    (by simp) (by simp; omega) (by omega) (bn_one h)).1 hbad
  apply solve 1 (fun _ => (x : ℤ)) le_rfl
  · simp only [Finset.sum_singleton]
    omega
  · simp only [Finset.sum_singleton]
    omega
  · simp

private theorem bn_c (h : ℕ) (hh : 1 ≤ h) :
    IsBn h {0, h*(h+1)+1, h+1, 1} := by
  let A := h+1
  let C := h*A+1
  have hA : A ≠ 1 := by dsimp [A]; omega
  have hC : A < C := by
    have hh1 := Nat.mul_le_mul_right A hh
    dsimp [C]
    omega
  have hc1 : C ≠ 1 := by dsimp [A] at hC; omega
  apply (extension_iff_no_collision (T := {A,1}) (x := C)
    (by simp [A]) (by simp [ne_of_gt hC, hc1]) (by omega) (bn_a h hh)).2
  intro s z hs hp hn heq
  simp only [Finset.sum_insert (by simpa using hA : A ∉ ({1} : Finset ℕ)),
    Finset.sum_singleton, Nat.cast_one, mul_one] at hp hn heq
  have hhb : SignedBudget (h : ℤ) s 0 0 (z A) (z 1) := by
    simpa [SignedBudget, add_assoc] using And.intro hp hn
  have ha1 : (1 : ℤ) ≤ (A : ℤ) := by dsimp [A]; omega
  have hb := signed_tail_bound (d := (A : ℤ)) hhb ha1 le_rfl le_rfl
  simp only [zero_mul, zero_add] at hb
  have hge := mul_le_mul_of_nonneg_right hs (show (0 : ℤ) ≤ (C : ℤ) by omega)
  simp only [one_mul] at hge
  have hCexpr : (C : ℤ) = (h : ℤ)*(A : ℤ)+1 := rfl
  omega

private theorem not_bn_before_c {h x : ℕ} (hh : 1 ≤ h) (hx : h+1 < x)
    (hhi : x < h*(h+1)+1) : ¬ IsBn h {0,x,h+1,1} := by
  intro hbad
  let A := h+1
  have hA : A ≠ 1 := by dsimp [A]; omega
  have hxA : x ≠ A := by dsimp [A]; omega
  have hx1 : x ≠ 1 := by omega
  have solve := (extension_iff_no_collision (T := {A,1}) (x := x)
    (by simp [A]) (by simp [hxA,hx1]) (by omega) (bn_a h hh)).1 hbad
  have witness {u j : ℤ} (hp : max u 0 + max j 0 ≤ (h : ℤ))
      (hn : 1+max (-u) 0+max (-j) 0 ≤ (h : ℤ))
      (heq : (x : ℤ) = u*(A : ℤ)+j) : False := by
    let z : ℕ → ℤ := fun y => if y = A then u else j
    have expand (f : ℤ → ℤ) : ∑ y ∈ ({A,1} : Finset ℕ), f (z y) = f u + f j := by
      simp [Finset.sum_insert, z, hA, Ne.symm hA]
    apply solve 1 z le_rfl
    · rw [expand (fun k => max k 0)]
      exact hp
    · rw [expand (fun k => max (-k) 0)]
      omega
    · simp [Finset.sum_insert, z, hA, Ne.symm hA, heq]
  let q : ℤ := (x : ℤ)/(A : ℤ)
  let r : ℤ := (x : ℤ)%(A : ℤ)
  have ha0 : 0 < (A : ℤ) := by dsimp [A]; omega
  have hr : 0 ≤ r ∧ r < (A : ℤ) := ⟨Int.emod_nonneg _ ha0.ne', Int.emod_lt_of_pos _ ha0⟩
  have hq : 1 ≤ q := Int.le_ediv_of_mul_le ha0 (by dsimp [A]; simp only [one_mul]; omega)
  have hqr : q*(A : ℤ)+r = (x : ℤ) := Int.ediv_mul_add_emod _ _
  have hA' : (A : ℤ) = (h : ℤ)+1 := rfl
  have hcomp := (radix_lt_iff (p := q) (q := (h : ℤ)) ha0 hr
    (by omega : 0 ≤ (1 : ℤ) ∧ 1 < (A : ℤ))).mp (show q*(A : ℤ)+r < (h : ℤ)*(A : ℤ)+1 by
      rw [hqr]
      exact_mod_cast hhi)
  by_cases hp : q+r ≤ (h : ℤ)
  · exact witness (u := q) (j := r) (by omega) (by omega) hqr.symm
  · exact witness (u := q+1) (j := r-(A : ℤ)) (by omega) (by omega) (by linear_combination -hqr)

theorem greedy_three (h : ℕ) (hh : 1 ≤ h) :
    greedy h 4 = [0,1,h+1,h*(h+1)+1] ∧ IsBn h {0,1,h+1,h*(h+1)+1} := by
  have h₀ : greedy h 1 = [0] := greedy_step (k := 0) (L := []) rfl (by simp)
    (by simpa using bn_zero h) (by omega)
  have h₁ : greedy h 2 = [0,1] := by
    apply greedy_step h₀ (by simp)
    · convert bn_one h using 1 <;> ext y <;> simp [or_comm, or_left_comm, or_assoc]
    · simp
  have h₂ : greedy h 3 = [0,1,h+1] := by
    apply greedy_step h₁ (by simp; omega)
    · convert bn_a h hh using 1 <;> ext y <;> simp [or_comm, or_left_comm, or_assoc]
    · intro t ht hp hb
      apply not_bn_before_a (hp 1 (by simp)) ht
      convert hb using 1 <;> ext y <;> simp [or_comm, or_left_comm, or_assoc]
  constructor
  · apply greedy_step h₂
    · have hg := Nat.mul_le_mul_right (h+1) hh
      simp
      omega
    · convert bn_c h hh using 1 <;> ext y <;> simp [or_comm, or_left_comm, or_assoc]
    · intro t ht hp hb
      apply not_bn_before_c hh (hp (h+1) (by simp)) ht
      convert hb using 1 <;> ext y <;> simp [or_comm, or_left_comm, or_assoc]
  · convert bn_c h hh using 1 <;> ext y <;> simp [or_comm, or_left_comm, or_assoc]

end A369818

#print axioms A369818.greedy_three
