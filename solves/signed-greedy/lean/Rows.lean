import WordDefs
namespace SignedGreedy.Dyadic

def copies (w : List ℕ) : ℕ → List ℕ
  | 0 => []
  | i+1 => copies w i ++ w

/-- At a departure x with gap d, emit each x+y satisfying f d y. -/
def emits (f : ℕ → ℕ → Prop) : List ℕ → ℕ → Prop
  | [], _ => False
  | d::v, z => f d z ∨ ∃ y, emits f v y ∧ z = d+y

def skip (d y : ℕ) := 0 < y ∧ y < d
def fire (q d y : ℕ) := y = q*d

variable {d x y z n : ℕ} {w v : List ℕ} {f : ℕ → ℕ → Prop}

theorem graphHead : Graph (d::w) x y ↔ (x=0 ∧ y=d) ∨ ∃ i, Graph w i y ∧ x=d+i := by
  constructor
  · rintro ⟨_|⟨a,u⟩,v,h,hx⟩
    · simp at h hx
      exact .inl ⟨hx,h.1.symm⟩
    · simp at h hx
      exact .inr ⟨u.sum, ⟨u,v,h.2,rfl⟩, by rw [h.1,hx]⟩
  · rintro (⟨rfl,rfl⟩|⟨i,⟨u,v,rfl,rfl⟩,rfl⟩)
    · exact ⟨[],w,rfl,rfl⟩
    · exact ⟨d::u,v,rfl,by simp⟩

theorem emitFire (q : ℕ) : emits (fire q) w z ↔ ∃ x d, Graph w x d ∧ x+q*d=z := by
  induction w generalizing z with
  | nil => simp [emits, Graph]
  | cons a w ih =>
    simp only [emits, fire, ih, graphHead]
    constructor
    · rintro (rfl|⟨y,⟨x,d,h,rfl⟩,rfl⟩)
      · exact ⟨0,a,.inl ⟨rfl,rfl⟩,by simp⟩
      · exact ⟨a+x,d,.inr ⟨x,h,rfl⟩,by omega⟩
    · rintro ⟨x,d,(⟨rfl,rfl⟩|⟨i,h,rfl⟩),rfl⟩
      · exact .inl (by simp)
      · exact .inr ⟨i+q*d,⟨i,d,h,rfl⟩,by omega⟩

@[simp] theorem sumCopies : (copies w n).sum = n*w.sum := by
  induction n <;> simp_all [copies,Nat.succ_mul]

@[simp] theorem lengthCopies : (copies w n).length = n*w.length := by
  induction n <;> simp_all [copies,Nat.succ_mul]

/-- L is the stride, s the number of blocks. -/
def row (L s : ℕ) :=
  (copies (copies [1] (L-2) ++ [2]) (s-1) ++ copies [1] (L-2)) ++
    (copies [L-1,1] (s-1) ++ [L-1])

def rest : ℕ → ℕ → List ℕ
  | 0,s => copies [2] (s-1)
  | k+1,s => copies (row (2^(k+2)) s) (2^(k+1)) ++ rest k (2*s)

end SignedGreedy.Dyadic
