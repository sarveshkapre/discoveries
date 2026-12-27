import RowLaw

namespace SignedGreedy.Dyadic

variable {L s z q m : ℕ} {f : ℕ → ℕ → Prop}

theorem singleRun {n d : ℕ} : emits f (copies [d] n) z ↔
    ∃ i < n, ∃ y, f d y ∧ z = i*d+y := by
  simp [emitCopies, emits]

/-- Terminate the left-hand run just before the first long gap. -/
def leftRun (L s : ℕ) :=
  copies (copies [1] (L-2) ++ [2]) (s-1) ++ copies [1] (L-2)
def rightRun (L s : ℕ) := copies [L-1,1] (s-1) ++ [L-1]

theorem leftSum (h : 4 ≤ L) (hs : 0 < s) :
    (leftRun L s).sum = s*L-2 := by
  simp only [leftRun, List.sum_append, sumCopies, List.sum_cons, List.sum_nil,
    Nat.add_zero, Nat.mul_one, show L-2+2=L by omega]
  rw [Nat.sub_mul,one_mul]
  have : L ≤ s*L := Nat.le_mul_of_pos_left _ hs
  omega

theorem emitLeft (h : 4 ≤ L) (hs : 0 < s) :
    emits f (leftRun L s) z ↔
    (∃ i < s, ∃ j < L-2, ∃ y, f 1 y ∧ z = i*L+j+y) ∨
    (∃ i < s-1, ∃ y, f 2 y ∧ z = i*L+(L-2)+y) := by
  unfold leftRun
  rw [emitJoin,emitCopies]
  simp only [emitJoin, singleRun, emits, List.sum_append, sumCopies, List.sum_cons,
    List.sum_nil, Nat.add_zero, Nat.mul_one, show L-2+2=L by omega, false_and,
    exists_false, or_false]
  constructor
  · rintro (⟨i,hi,x,(⟨j,hj,y,hy,rfl⟩|⟨y,hy,rfl⟩),rfl⟩|⟨x,⟨j,hj,y,hy,rfl⟩,rfl⟩)
    · exact .inl ⟨i,by omega,j,hj,y,hy,by omega⟩
    · exact .inr ⟨i,hi,y,hy,by omega⟩
    · exact .inl ⟨s-1,by omega,j,hj,y,hy,by omega⟩
  · rintro (⟨i,hi,j,hj,y,hy,rfl⟩|⟨i,hi,y,hy,rfl⟩)
    · by_cases he : i=s-1
      · subst i; exact .inr ⟨j+y,⟨j,hj,y,hy,rfl⟩,by omega⟩
      · exact .inl ⟨i,by omega,j+y,.inl ⟨j,hj,y,hy,rfl⟩,by omega⟩
    · exact .inl ⟨i,hi,L-2+y,.inr ⟨y,hy,rfl⟩,by omega⟩

theorem emitRight (h : 4 ≤ L) (hs : 0 < s) :
    emits f (rightRun L s) z ↔
    (∃ i < s, ∃ y, f (L-1) y ∧ z = i*L+y) ∨
    (∃ i < s-1, ∃ y, f 1 y ∧ z = i*L+(L-1)+y) := by
  unfold rightRun
  rw [emitJoin,emitCopies]
  simp only [emits, sumCopies, List.sum_cons, List.sum_nil, Nat.add_zero,
    show L-1+1=L by omega, false_and, exists_false, or_false]
  constructor
  · rintro (⟨i,hi,x,(hx|⟨y,hy,rfl⟩),rfl⟩|⟨x,hx,rfl⟩)
    · exact .inl ⟨i,by omega,x,hx,rfl⟩
    · exact .inr ⟨i,hi,y,hy,by omega⟩
    · exact .inl ⟨s-1,by omega,x,hx,rfl⟩
  · rintro (⟨i,hi,y,hy,rfl⟩|⟨i,hi,y,hy,rfl⟩)
    · by_cases he : i=s-1
      · subst i; exact .inr ⟨y,hy,rfl⟩
      · exact .inl ⟨i,by omega,y,.inl hy,rfl⟩
    · exact .inl ⟨i,hi,L-1+y,.inr ⟨y,hy,rfl⟩,by omega⟩

theorem rowHoles (h : 4 ≤ L) (hs : 0 < s) :
    emits skip (row L s) z ↔ P L s z ∨ Late L s z := by
  change emits skip (leftRun L s ++ rightRun L s) z ↔ _
  rw [emitJoin, emitLeft h hs, leftSum h hs]
  simp only [emitRight h hs, skip]
  have : L ≤ s*L := Nat.le_mul_of_pos_left _ hs
  constructor
  · rintro ((⟨i,hi,j,hj,y,⟨_,_⟩,_⟩|⟨i,hi,y,⟨_,_⟩,rfl⟩)|
      ⟨x,(⟨i,hi,y,⟨_,_⟩,rfl⟩|⟨i,hi,y,⟨_,_⟩,rfl⟩),rfl⟩)
    · omega
    · exact .inl ⟨i,hi,by omega⟩
    · exact .inr ⟨i,hi,y-1,by omega,by omega⟩
    · omega
  · rintro (⟨i,hi,rfl⟩|⟨i,hi,j,hj,rfl⟩)
    · exact .inl (.inr ⟨i,hi,1,by decide,by omega⟩)
    · exact .inr ⟨i*L+(j+1),.inl ⟨i,hi,j+1,by omega,rfl⟩,by omega⟩

/-- Each long mark is shifted by precisely half the stride in rows. -/
theorem delay (h : 2 ≤ m) (hb : 2*m ≤ q) :
    q-2+(q-1)*(2*m-1) = m*(2*q-3)+(m-1) := by
  have h₁ : 2*m-1 ≤ q*(2*m-1) := Nat.le_mul_of_pos_left _ (by omega)
  rw [Nat.sub_mul,one_mul,Nat.mul_sub,Nat.mul_one,Nat.mul_sub]
  rw [Nat.mul_sub, Nat.mul_one] at h₁
  have h₂ : m*3 ≤ m*(2*q) := Nat.mul_le_mul_left _ (by omega)
  rw [show q*(2*m) = m*(2*q) by ring] at *
  omega

theorem rowMarks (hm : 2 ≤ m) (hs : 0 < s) :
    emits (fire (s*(2*m)-1)) (row (2*m) s) z ↔
      Late (2*m) s z ∨
      (∃ x, P (2*m) s x ∧ z = (2*(s*(2*m))-3) + x) ∨
      ∃ x, Q m s x ∧ z = m*(2*(s*(2*m))-3) + x := by
  have h : 4 ≤ 2*m := by omega
  have hb : 2*m ≤ s*(2*m) := Nat.le_mul_of_pos_left _ hs
  have hd := delay hm hb
  change emits _ (leftRun (2*m) s ++ rightRun (2*m) s) z ↔ _
  rw [emitJoin, emitLeft h hs, leftSum h hs]
  simp only [emitRight h hs, fire, Nat.mul_one]
  constructor
  · rintro ((⟨i,hi,j,hj,y,rfl,rfl⟩|⟨i,hi,y,rfl,rfl⟩)|
      ⟨x,(⟨i,hi,y,rfl,rfl⟩|⟨i,hi,y,rfl,rfl⟩),rfl⟩)
    · exact .inl ⟨i,hi,j,hj,by omega⟩
    · exact .inr (.inl ⟨_,⟨i,hi,rfl⟩,by omega⟩)
    · exact .inr (.inr ⟨_,⟨i,hi,rfl⟩,by omega⟩)
    · exact .inr (.inl ⟨_,⟨i,hi,rfl⟩,by omega⟩)
  · rintro (⟨i,hi,j,hj,rfl⟩|⟨x,⟨i,hi,rfl⟩,rfl⟩|⟨x,⟨i,hi,rfl⟩,rfl⟩)
    · exact .inl (.inl ⟨i,hi,j,hj,_,rfl,by omega⟩)
    · exact .inl (.inr ⟨i,hi,_,rfl,by omega⟩)
    · exact .inr ⟨_,.inl ⟨i,hi,_,rfl,rfl⟩,by omega⟩
end SignedGreedy.Dyadic
