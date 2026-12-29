import QuintRestart

/-! An infinite family of ordinary five-coefficient counterexamples. -/
namespace SignedGreedy.Quint

def width (r : ℕ) : ℕ → ℤ
  | 0 => initialG r
  | j+1 => nextG r (width r j)

def right (r : ℕ) : ℕ → ℤ
  | 0 => initialX r
  | j+1 => nextX r (right r j) (width r j)

/-- Number of choices through the right endpoint of each large gap. -/
def rank (r : ℕ) : ℕ → ℤ
  | 0 => initialC r
  | j+1 => rank r j+4*width r (j+1)+more r

def idx (r j : ℕ) := (rank r j-4).toNat

variable {r : ℕ} {a : ℕ → ℤ}

theorem stages (g : Greedy (rule (coef r)) a) (j : ℕ) :
    ∃ n : ℕ, (n:ℤ)+4=rank r j ∧ Launch r a n (right r j) (width r j) := by
  induction j with
  | zero =>
    obtain ⟨n,w,num⟩ := base g
    exact ⟨n,num,w⟩
  | succ j ih =>
    obtain ⟨n,e,w⟩ := ih
    obtain ⟨k,h,b⟩ := w.advance g
    refine ⟨k,?_,b⟩
    rw [rank,width]
    omega

theorem indexed (g : Greedy (rule (coef r)) a) (j : ℕ) :
    Launch r a (idx r j) (right r j) (width r j) ∧ (idx r j:ℤ)+4=rank r j := by
  obtain ⟨n,e,w⟩ := stages g j
  rw [show idx r j=n by unfold idx;omega]
  exact ⟨w,e⟩

theorem width_growth (r j : ℕ) : initialG r + j ≤ width r j := by
  induction j with
  | zero => simp [width]
  | succ j ih =>
    have := sizeG r
    have := (advances (r:=r) (G:=width r j) (by omega)).2.1
    rw [width];omega

theorem exact_jumps (g : Greedy (rule (coef r)) a) (j : ℕ) :
    a (idx r j+3)=right r j+1 ∧ a (idx r j+2)=right r j-width r j+1 ∧
    gap a (idx r j+2)=width r j ∧ (idx r j:ℤ)+4=rank r j := by
  obtain ⟨b,e⟩ := indexed g j
  have w := b.jump
  unfold Jump at w
  exact ⟨w.h3,w.h2,by unfold gap;rw [w.h2,w.h3];omega,e⟩

theorem unbounded (g : Greedy (rule (coef r)) a) (B : ℤ) : ∃ i, B < gap a i := by
  obtain ⟨_,_,e,_⟩ := exact_jumps g B.toNat
  have := width_growth r B.toNat
  have := sizeG r
  exact ⟨_,lt_of_lt_of_eq (b:=width r B.toNat) (by omega) e.symm⟩

theorem bounded_if_periodic (hp : PeriodicGaps a) :
    ∃ B : ℤ, ∀ i, gap a i ≤ B := by
  obtain ⟨N,p,pos,rep⟩ := hp
  have finite (m : ℕ) : ∃ B : ℤ, ∀ i < m, gap a i ≤ B := by
    induction m with
    | zero => exact ⟨0,by intros; omega⟩
    | succ m ih =>
      obtain ⟨B,h⟩ := ih
      refine ⟨max B (gap a m),?_⟩
      intro i hi
      rcases Nat.lt_or_ge i m with lt|ge
      · exact (h i lt).trans (le_max_left _ _)
      · rw [show i=m by omega]; exact le_max_right _ _
  obtain ⟨B,h⟩ := finite (N+p)
  refine ⟨B,fun i => ?_⟩
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rcases Nat.lt_or_ge i (N+p) with lt|ge
    · exact h i lt
    · have e := rep (i-p) (by omega)
      rw [Nat.sub_add_cancel (by omega : p ≤ i)] at e
      rw [e]
      exact ih _ (by omega)

theorem not_periodic (g : Greedy (rule (coef r)) a) : ¬ PeriodicGaps a := by
  intro hp
  obtain ⟨B,h⟩ := bounded_if_periodic hp
  obtain ⟨i,hi⟩ := unbounded g B
  exact (not_lt_of_ge (h i)) hi


/-- For every r, the ordinary run starts at 1 and has no
eventual gap period. Its five coefficients are all nonzero. -/
theorem result (r : ℕ) :
    let v := rule (coef r)
    v.h + 1 = 5 ∧ v.c 0 ≠ 0 ∧ v.c 1 ≠ 0 ∧ v.c 2 ≠ 0 ∧ v.c 3 ≠ 0 ∧
    v.u ≠ 0 ∧ v.total = 1 ∧
    ∃ a, Greedy v a ∧ (∀ B : ℤ, ∃ i, B < gap a i) ∧ ¬PeriodicGaps a := by
  obtain ⟨a,g⟩ := exists_greedy (r:=rule (coef r)) (by change (-6:ℤ)≠1;decide)
  have := size r
  refine ⟨rfl,?_,?_,?_,?_,by change (-6:ℤ)≠0;decide,sum_one _,a,g,unbounded g,not_periodic g⟩
  all_goals simp only [rule]; omega

theorem arbitrarily_high (H : ℤ) :
    ∃ m : ℤ, H < m ∧ (rule m).h+1=5 ∧ (rule m).total=1 ∧
      ∃ a, Greedy (rule m) a ∧ ¬PeriodicGaps a := by
  let r := H.toNat
  obtain ⟨a,g⟩ := exists_greedy (r:=rule (coef r)) (by change (-6:ℤ)≠1;decide)
  exact ⟨coef r,by unfold coef r;omega,rfl,sum_one _,a,g,not_periodic g⟩

end SignedGreedy.Quint
