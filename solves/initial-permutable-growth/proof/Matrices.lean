import Column
namespace InitialPermutable.Swap
open scoped Classical
noncomputable section
variable {h k : ℕ}

def unitVec (q : State h) : Vec h := fun p => if p = q then 1 else 0
def single (h : ℕ) (d : Bit) : Matrix (State h) (State h) ℕ :=
  Matrix.of fun p q => T h d (unitVec q) p
def B (h : ℕ) := single h 1

theorem matrix_T (h : ℕ) (d : Bit) (v : Vec h) (p : State h) :
    T h d v p = ∑ q, single h d p q * v q := by
  simp only [single, Matrix.of_apply, T, Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ (α := State h))]
  apply Finset.sum_congr rfl
  intro g _
  by_cases he : p = left g ∧ (d = 0 → clearFirst g)
  · simp [he, unitVec,ite_mul]
  · simp [he]

theorem matrix_step (h : ℕ) (d b q : Bit) (p s : State h) :
    single (h+1) d (b,p) (q,s) =
      if d = 0 → q = 0 then (single h (b-q) * single h d) p s else 0 := by
  change T (h+1) d (unitVec (q,s)) (b,p) = _
  rw [Tstep, Finset.sum_eq_single_of_mem q (Finset.mem_univ _)]
  · have he : (fun u => unitVec (h := h+1) (q,s) (q,u)) = unitVec (h := h) s := by
      funext u
      simp [unitVec]
    rw [he, matrix_T h (b-q),Matrix.mul_apply]
    rfl
  · intro x _ hx
    have he : (fun u => unitVec (h := h+1) (q,s) (x,u)) = fun _ => 0 := by
      funext u
      simp [unitVec,hx]
    rw [he]
    simp [T]

theorem state_size (h : ℕ) : Fintype.card (State h) = 2^h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    change Fintype.card (Bit × State h) = _
    rw [Fintype.card_prod,ih,pow_succ,mul_comm]
    simp [Bit]

theorem positive_blocks (h : ℕ) :
    (∀ p q : State h, 0 < B h p q) ∧
    ∀ p : State h, ∃ q, 0 < single h 0 p q := by
  induction h with
  | zero =>
    have hp (p q : State 0) (d : Bit) : 0 < single 0 d p q := by
      change 0 < T 0 d _ _
      rw [Tzero]
      simp [unitVec, Subsingleton.elim p q]
    exact ⟨fun p q => hp p q 1,fun p => ⟨p,hp p p 0⟩⟩
  | succ h ih =>
    have aux (d : Bit) (p : State h) : ∃ q, 0 < single h d p q := by
      fin_cases d
      · exact ih.2 p
      · exact ⟨p,ih.1 p p⟩
    have prodPos (b q d : Bit) (p r s : State h)
        (ha : 0 < single h (b-q) p r) (hb : 0 < single h d r s) (hc : d = 0 → q = 0) :
        0 < single (h+1) d (b,p) (q,s) := by
      rw [matrix_step,if_pos hc, Matrix.mul_apply]
      exact lt_of_lt_of_le (Nat.mul_pos ha hb)
        (Finset.single_le_sum (f := fun j => single h (b-q) p j * single h d j s)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ r))
    constructor
    · rintro ⟨b,p⟩ ⟨q,s⟩
      obtain ⟨r,hr⟩ := aux (b-q) p
      exact prodPos b q 1 p r s hr (ih.1 r s) (by simp)
    · rintro ⟨b,p⟩
      obtain ⟨r,hr⟩ := aux (b-0) p
      obtain ⟨s,hs⟩ := ih.2 r
      exact ⟨(0,s),prodPos b 0 0 p r s hr hs (by simp)⟩

theorem total_zero (v : Vec h) : total 0 v = ∑ p, v p := by
  have inj : Function.Injective (fun g : Diagram h 0 => right g) := by
    intro a b he
    apply grid_ext
    intro r j hr hj
    have h0 : j = 0 := by simpa using hj
    simpa only [h0,mul_zero] using (packed _).mp he r hr
  have surj (p : State h) : ∃ f : Seq, pack h f = p := by
    clear inj v
    induction h with
    | zero => exact ⟨fun _ => 0,Subsingleton.elim _ _⟩
    | succ h ih =>
      obtain ⟨b,p⟩ := p
      obtain ⟨f,hf⟩ := ih p
      exact ⟨fun i => Nat.casesOn i b f,by rw [pack]; exact congrArg (Prod.mk b) hf⟩
  apply Fintype.sum_of_injective _ inj
  · intro p hp
    obtain ⟨f,hf⟩ := surj p
    let g : Diagram h 0 := ⟨clip h 0 (fun i _ => f i),
      clipped _ _ (by intro r t j _ hj; simp at hj)⟩
    exfalso
    refine hp ⟨g,Eq.trans ?_ hf⟩
    apply (packed h).mpr
    intro i hi
    simp [g,clip,hi]
  · intro i; rfl

theorem total_power (k : ℕ) (v : Vec h) :
    total k v = ∑ p, ∑ q, (B h ^ k) p q * v q := by
  induction k generalizing v with
  | zero => simp [total_zero, Matrix.one_apply,ite_mul]
  | succ k ih =>
    rw [total_step,ih,pow_succ]
    apply Finset.sum_congr rfl
    intro p _
    simp only [matrix_T h 1, Matrix.mul_apply,Finset.sum_mul,Finset.mul_sum,mul_assoc]
    rw [Finset.sum_comm]
    rfl

theorem W_power (h k : ℕ) : W h k = ∑ p, ∑ q, (B h ^ k) p q := by
  simpa [total,W,Nat.card_eq_fintype_card] using total_power k (fun _ : State h => 1)
end
end InitialPermutable.Swap
