import DyadicSize
import RowTrace
import Stages
import WordMin
import Survival

namespace SignedGreedy.Dyadic

theorem rowLaws : Laws := ⟨sumRow, rowHoles, rowMarks⟩

/-- The part emitted beyond a full copy lands in first-row holes. -/
theorem wrap (k x : ℕ) (hx : P 2 (2^(k+1)) x) :
    Hole (rest (k+1) 1) (2^(k+2)-1+x) := by
  obtain ⟨i,hi,rfl⟩ := hx
  have hb : 2^(k+2) = 2^(k+1)*2 := Nat.pow_succ 2 (k+1)
  have b4 : 4 ≤ 2^(k+2) := by omega
  rw [← emitSkip,rest,emitJoin]
  refine .inl (emitCopies.mpr ⟨0,Nat.two_pow_pos _,_,(rowHoles b4 (by decide)).mpr
    (.inr ⟨0,by decide,i*2+(2-1),by omega,rfl⟩),?_⟩)
  simp

theorem exactMarks (k z : ℕ) :
    (∃ x d, Graph (rest (k+1) 1) x d ∧ x+(2^(k+2)-1)*d=z) ↔
      Hole (rest (k+1) 1) z ∨
      ∃ x, P 2 (2^(k+1)) x ∧ z = (rest (k+1) 1).sum + (2^(k+2)-1+x) := by
  have e := balance rowLaws (k+1) 1 (by decide) z
  simpa only [one_mul,show k+1+1 = k+2 by rfl,emitFire,emitSkip,show
    ¬ P (2^(k+2)) 1 z by simp [P],or_false] using e


private theorem rotate (d n : ℕ) :
    copies [d,1] n ++ [d] = [d] ++ copies [1,d] n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [copies,copies, List.append_assoc]
    change copies [d,1] n ++ ([d] ++ [1,d]) = _
    rw [← List.append_assoc,ih,List.append_assoc]

/-- The row in the order printed in Section 6.6. -/
theorem rowForm (L s : ℕ) :
    row L s = (copies (copies [1] (L-2) ++ [2]) (s-1) ++ copies [1] (L-2)) ++
        ([L-1] ++ copies [1,L-1] (s-1)) := by
  rw [row,rotate]

theorem four (k : ℕ) : 4 ≤ 2^(k+2) := by
  rw [Nat.pow_succ _ (k+1),Nat.pow_succ]
  have := Nat.two_pow_pos k
  omega

/-- In this parametrisation e = k+2, so t = 2^(k+2)-2. -/
def dyadicRule (k : ℕ) : Rule :=
  pair ((2^(k+2)-1:ℕ) : ℤ) (by have := four k; omega)

theorem coefficients (k : ℕ) :
    (dyadicRule k).h = 1 ∧ (dyadicRule k).c 0 = -((2^(k+2)-2:ℕ) : ℤ) ∧
    (dyadicRule k).u = ((2^(k+2)-2:ℕ) : ℤ) + 1 := by
  have := four k
  simp only [dyadicRule, pair]
  exact ⟨trivial,by omega,by omega⟩

theorem survives (k : ℕ) : ∃ a, Greedy (dyadicRule k) a := by
  apply exists_greedy
  rw [(coefficients k).2.2]
  have := four k
  omega

theorem nonempty (k : ℕ) : 0 < (rest (k+1) 1).length :=
  lt_of_le_of_lt (Nat.zero_le _) (longer k)

/-- Thanh, Conjecture 6.11. The word starts at gap zero, with least
positive period equal to its length. No periodicity hypothesis. -/
theorem conjecture611 (k : ℕ) {a : ℕ → ℤ} (g : Greedy (dyadicRule k) a) :
    (∀ n, gap a n =
      ((rest (k+1) 1)[n % (rest (k+1) 1).length]'(Nat.mod_lt n (nonempty k)) : ℤ)) ∧
    (rest (k+1) 1).length = (2^(k+2)-2)*(2^(k+2)-1) + k*2^(k+1) + 1 ∧
    (rest (k+1) 1).sum = 2*(2^(k+2)-2)*(2^(k+2)-1) ∧
    IsLeast {p : ℕ | 0 < p ∧ ∀ n, gap a (n+p) = gap a n} (rest (k+1) 1).length := by
  have hb := four k
  unfold dyadicRule at g
  have letter := word_greedy (by omega) g (nonempty k) (positiveWord k)
    (by
      intro x d hx
      rcases (exactMarks k _).mp ⟨x,d,hx,rfl⟩ with h|⟨i,hi,he⟩
      · exact .inl h
      · exact .inr ⟨_,he,wrap k i hi⟩)
    (fun y hy => (exactMarks k y).mpr (.inl hy))
  exact ⟨letter,lengthWord k,sumWord k,
    word_min (nonempty k) letter (locationWord k) (Nat.two_pow_pos _) (by omega) (longer k)⟩
end SignedGreedy.Dyadic
