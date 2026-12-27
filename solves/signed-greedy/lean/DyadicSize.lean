import Rows

/-!
Lengths and spans of the dyadic word. Each of its leading rows carries
one longest gap at its end. No subsequent stage carries that gap.
-/

namespace SignedGreedy.Dyadic

theorem sumRow {L s : ℕ} (hL : 4 ≤ L) (hs : 0 < s) :
    (row L s).sum = 2*(s*L)-3 := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' hL
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ s from hs)
  simp [row]
  rw [show 2*((t+1)*(l+4)) = 2*t*l+8*t+2*l+5+3 by ring]
  rw [Nat.add_sub_cancel]
  ring

theorem lengthRow {L s : ℕ} (hL : 4 ≤ L) (hs : 0 < s) :
    (row L s).length = (s*L-2)+s := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' hL
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ s from hs)
  simp [row]
  rw [show (t+1)*(l+4) = t*l+4*t+l+2+2 by ring]
  rw [Nat.add_sub_cancel]
  ring

private theorem half_ge (k : ℕ) : 2 ≤ 2^(k+1) := by
  have := Nat.two_pow_pos k
  rw [Nat.pow_succ]
  omega

private theorem full_ge (k : ℕ) : 4 ≤ 2^(k+2) := by
  have := half_ge k
  rw [Nat.pow_succ _ (k+1)]
  omega

private theorem stages (k : ℕ) : 2^(k+2)-2 = 2^(k+1)+(2^(k+1)-2) := by
  rw [Nat.pow_succ _ (k+1)]
  have := half_ge k
  omega

private theorem double (s j : ℕ) : 2*s*2^j = s*2^(j+1) := by
  rw [Nat.pow_succ]
  ring

theorem sumRest (k s : ℕ) (hs : 0 < s) :
    (rest k s).sum = (2^(k+1)-2)*(2*(s*2^(k+1))-3)+(s*2^(k+1)-2) := by
  induction k generalizing s with
  | zero => simp [rest]; omega
  | succ k ih =>
    rw [rest, List.sum_append, sumCopies, sumRow (full_ge k) hs,
      ih (2*s) (by omega), double s (k+1), stages k]
    ring

theorem lengthRest (k s : ℕ) (hs : 0 < s) :
    (rest k s).length + 1 = (2^(k+1)-2)*(s*2^(k+1)-2) + (k+1)*(s*2^k) := by
  induction k generalizing s with
  | zero => simp [rest]; omega
  | succ k ih =>
    rw [rest, List.length_append, lengthCopies, lengthRow (full_ge k) hs, Nat.add_assoc,
      ih (2*s) (by omega), double s (k+1), double s k, stages k]
    ring

theorem sumWord (k : ℕ) :
    (rest (k+1) 1).sum = 2*(2^(k+2)-2)*(2^(k+2)-1) := by
  rw [sumRest _ _ (by decide), one_mul]
  have h := full_ge k
  rw [show 2 * 2^(k+2) - 3 = 2*(2^(k+2)-2)+1 by omega,
    show 2^(k+2)-1 = (2^(k+2)-2)+1 by omega]
  ring

theorem lengthWord (k : ℕ) :
    (rest (k+1) 1).length = (2^(k+2)-2)*(2^(k+2)-1)+k*2^(k+1)+1 := by
  have h := lengthRest (k+1) 1 (by decide)
  rw [show k+1+1 = k+2 by rfl] at h
  simp only [one_mul] at h
  have h4 := full_ge k
  have twice : 2^(k+2) = 2^(k+1)*2 := Nat.pow_succ _ (k+1)
  rw [show 2^(k+2)-1 = (2^(k+2)-2)+1 by omega, Nat.mul_add, Nat.mul_one]
  rw [show (k+1+1)*2^(k+1) = k*2^(k+1) + 2^(k+1)*2 by ring] at h
  omega

theorem longer (k : ℕ) :
    2^(k+1)*(2^(k+2)-1) < (rest (k+1) 1).length := by
  rw [lengthWord]
  have := Nat.mul_le_mul_right (2^(k+2)-1) (show 2^(k+1) ≤ 2^(k+2)-2 by
    rw [stages k]; omega)
  omega

private theorem copyMem {w : List ℕ} {n d : ℕ} (hd : d ∈ copies w n) : d ∈ w := by
  induction n with
  | zero => simp [copies] at hd
  | succ n ih =>
    rw [copies, List.mem_append] at hd
    exact hd.elim ih id

private theorem rowBounds {L s d : ℕ} (hL : 4 ≤ L) (hd : d ∈ row L s) :
    0 < d ∧ d < L := by
  simp only [row, List.mem_append, List.mem_singleton] at hd
  rcases hd with ((h|h)|h|h)
  · have h' := copyMem h
    rw [List.mem_append, List.mem_singleton] at h'
    rcases h' with h'|h'
    · have := List.mem_singleton.mp (copyMem h')
      omega
    · omega
  · have := List.mem_singleton.mp (copyMem h)
    omega
  · have := copyMem h
    simp at this
    omega
  · omega

theorem restBounds (k s d : ℕ) (hd : d ∈ rest k s) :
    0 < d ∧ d ≤ 2^(k+1) := by
  induction k generalizing s with
  | zero =>
    rw [rest] at hd
    have := List.mem_singleton.mp (copyMem hd)
    omega
  | succ k ih =>
    rw [rest, List.mem_append] at hd
    rcases hd with h|h
    · have := rowBounds (full_ge k) (copyMem h)
      exact ⟨this.1, this.2.le⟩
    · have := ih _ h
      rw [Nat.pow_succ _ (k+1)]
      omega

theorem positiveWord (k d : ℕ) (hd : d ∈ rest (k+1) 1) : 0 < d :=
  (restBounds _ _ _ hd).1

private theorem rowOne {L : ℕ} (hL : 4 ≤ L) (i : ℕ) (hi : i < (row L 1).length) :
    (row L 1)[i] = L-1 ↔ i+1 = L-1 := by
  have h : row L 1 = copies [1] (L-2) ++ [L-1] := by simp [row, copies]
  have hl : (copies [1] (L-2)).length = L-2 := by simp
  simp only [h] at hi ⊢
  rw [List.length_append, List.length_singleton] at hi
  rcases Nat.lt_or_ge i (copies [1] (L-2)).length with lt|ge
  · rw [List.getElem_append_left lt]
    have h1 := List.mem_singleton.mp (copyMem (List.getElem_mem lt))
    omega
  · rw [List.getElem_append_right ge, List.getElem_singleton]
    omega

private theorem initialRows {L : ℕ} (hL : 4 ≤ L) (n i : ℕ)
    (hi : i < (copies (row L 1) n).length) :
    (copies (row L 1) n)[i] = L-1 ↔ ∃ j < n, i+1 = (j+1)*(L-1) := by
  have len : (row L 1).length = L-1 := by
    rw [lengthRow hL (by decide), one_mul]
    omega
  have len' (m : ℕ) : (copies (row L 1) m).length = m*(L-1) := by
    rw [lengthCopies, len]
  induction n with
  | zero => simp at hi
  | succ n ih =>
    simp only [copies] at hi ⊢
    rcases Nat.lt_or_ge i (copies (row L 1) n).length with lt|ge
    · rw [List.getElem_append_left lt]
      have hi' : (copies (row L 1) n)[i] = L-1 ↔ ∃ j < n, i+1 = (j+1)*(L-1) := ih lt
      rw [hi']
      rw [len'] at lt
      constructor
      · rintro ⟨j,hj,he⟩
        exact ⟨j,by omega,he⟩
      · rintro ⟨j,hj,he⟩
        refine ⟨j,?_,he⟩
        by_contra! rev
        have := Nat.mul_le_mul_right (L-1) (show n+1 ≤ j+1 by omega)
        rw [Nat.succ_mul n] at this
        omega
    · rw [List.getElem_append_right ge, rowOne hL]
      rw [len'] at ge ⊢
      constructor
      · intro he
        exact ⟨n,by omega, by rw [Nat.add_mul, one_mul]; omega⟩
      · rintro ⟨j,hj,he⟩
        rcases Nat.lt_or_ge j n with lt|hn
        · have := Nat.mul_le_mul_right (L-1) (show j+1 ≤ n from lt)
          omega
        · rw [show j=n by omega, Nat.add_mul, one_mul] at he
          omega

theorem locationWord (k i : ℕ) (hi : i < (rest (k+1) 1).length) :
    (rest (k+1) 1)[i] = 2^(k+2)-1 ↔ ∃ j < 2^(k+1), i+1 = (j+1)*(2^(k+2)-1) := by
  simp only [rest] at hi ⊢
  rcases Nat.lt_or_ge i (copies (row (2^(k+2)) 1) (2^(k+1))).length with lt|ge
  · rw [List.getElem_append_left lt, initialRows (full_ge k)]
  · rw [List.getElem_append_right ge]
    have len : (row (2^(k+2)) 1).length = 2^(k+2)-1 := by
      rw [lengthRow (full_ge k) (by decide), one_mul]
      have := full_ge k
      omega
    rw [lengthCopies, len] at ge
    constructor
    · intro he
      have bound := restBounds k (2*1) _ (List.getElem_mem (show
          i - (copies (row (2^(k+2)) 1) (2^(k+1))).length < (rest k (2*1)).length by
        rw [List.length_append] at hi
        omega))
      rw [he] at bound
      have := half_ge k
      rw [Nat.pow_succ _ (k+1)] at bound
      omega
    · rintro ⟨j,hj,he⟩
      have := Nat.mul_le_mul_right (2^(k+2)-1) (show j+1 ≤ 2^(k+1) from hj)
      omega

end SignedGreedy.Dyadic
