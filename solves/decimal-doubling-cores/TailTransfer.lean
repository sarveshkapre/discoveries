import CyclicDecimal

/- No periodicity assumption is made about the initial digits here.
   To use a map coming from the next decimal position, discard one
   position at the left boundary of the tail. -/
namespace DecimalGrid

variable {a q j t z : Nat}

theorem reindex (a q j t : Nat) {x : Nat} (h : Layer (10^j*a) q t x) :
    Layer a q t x := by
  obtain ⟨i,rfl⟩ := h
  refine ⟨i+j,?_⟩
  rw [Nat.pow_add]
  congr 1
  ring

theorem later {i j : Nat} (le : i ≤ j) (h : Holds (10^i*a) q t z) :
    Holds (10^j*a) q t z := by
  have e : 10^j*a = 10^(j-i)*(10^i*a) := by
    rw [← Nat.mul_assoc,← Nat.pow_add,Nat.sub_add_cancel le]
  rw [e]
  exact fun x hx => h x (reindex _ _ _ _ hx)

theorem down_tail (pos : 0 < q) (h : Holds a q (t+1) z) : Holds (10*a) q t (down z) := by
  intro b hb
  have b0 : Layer a q t b := reindex a q 1 t hb
  have pre : ∃ c, Layer a q (t+1) c ∧ 5*c%q = b := by
    obtain ⟨i,rfl⟩ := hb
    refine ⟨_,⟨i,rfl⟩,?_⟩
    rw [Nat.mul_mod_mod,Nat.pow_succ]
    congr 1
    ring
  obtain ⟨c,hc,hcb⟩ := pre
  have right := step_point c q (m:=5) (w:=163840) (by decide) (by decide)
  rw [hcb] at right
  exact both (pull_on (by decide) (by decide) (by decide) (cell_lt (layer_bound pos hb))
      (h _ (layer_two b0)) (step_point b q (by decide) (by decide)))
    (push_on (by decide) (by decide) (by decide) (cell_lt (layer_bound pos hc)) (h c hc) right)

theorem sweep_tail {f : Nat → Nat} (pos : 0 < q) (h : Bounds (10^j*a) q f) :
    Bounds (10^(j+37)*a) q (sweep f) := by
  have right : ∀ k ≤ 37, Holds (10^(j+k)*a) q (37-k) (rightToLeft f k) := by
    intro k hk
    induction k with
    | zero => exact h 37 (by decide)
    | succ k ih =>
      have u := ih (by omega)
      rw [show 37-k = 37-(k+1)+1 by omega] at u
      have v := down_tail pos u
      rw [← Nat.mul_assoc,← Nat.pow_succ'] at v
      have w := later (show j ≤ j+(k+1) by omega) (h (37-(k+1)) (by omega))
      exact fun b hb => both (w b hb) (v b hb)
  have r : Bounds (10^(j+37)*a) q (fun t => rightToLeft f (37-t)) := by
    intro k hk
    have u := right (37-k) (by omega)
    rw [show 37-(37-k)=k by omega] at u
    exact later (by omega) u
  intro k hk
  induction k with
  | zero => exact r 0 (by decide)
  | succ k ih =>
    exact fun b hb => both (r _ hk b hb) (up_keeps pos (ih (by omega)) b hb)

def lag : Nat := 37*7

theorem tail_middle (pos : 0 < q) (h : Through a q 37) :
    Represented (2^15*(10^lag*a)%q) q := by
  have all_sweeps : ∀ k, Bounds (10^(37*k)*a) q (strip k) := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.mul_zero,Nat.pow_zero,Nat.one_mul]
      exact fun t ht b hb => digit_mask (layer_bound pos hb) (h t ht b hb)
    | succ k ih =>
      rw [Nat.mul_succ]
      exact sweep_tail pos ih
  apply middle_from pos
  · exact fun k hk x hx => h k hk x (reindex _ _ _ _ hx)
  · rw [← window_checked,lag]
    exact all_sweeps 7 15 (by decide)

theorem pow_five {x : Nat} (h : Represented x q) (k : Nat) :
    Represented (5^k*x%q) q := by
  induction k with
  | zero =>
    obtain ⟨b,r,hb,e⟩ := h
    have p := cross_mod 1 e
    rw [Nat.one_mul,Nat.one_mul,Nat.mod_eq_of_lt (listed_closed.bound hb)] at p
    rw [Nat.pow_zero,Nat.one_mul]
    exact ⟨b,r,hb,p⟩
  | succ k ih =>
    rw [Nat.pow_succ',Nat.mul_assoc,← Nat.mul_mod_mod]
    exact step_rep ih (Or.inr rfl)

/-- Every rational decimal tail passing the first 38 layers
    has reached one of the listed points after 274 rotations. -/
theorem rational_tail (pos : 0 < q) (h : Through a q 37) :
    Represented (10^(15+lag)*a%q) q := by
  have v := pow_five (tail_middle pos h) 15
  rw [Nat.mul_mod_mod,← Nat.mul_assoc,← Nat.mul_pow,
      show (5:Nat)*2=10 by decide,← Nat.mul_assoc,← Nat.pow_add] at v
  exact v

/-- For the example the decimal expansion has at most 12 transient
    digits and its repeating block has length dividing six. -/
theorem repeat_example (j n : Nat) :
    10^(18+j)*n%6451200 = 10^(12+j)*n%6451200 := by
  rw [Nat.pow_add,Nat.pow_add,Nat.mul_assoc,Nat.mul_assoc,
      ← Nat.mod_mul_mod,show 10^18%6451200=10^12%6451200 by decide,Nat.mod_mul_mod]

theorem example_prefix (j n : Nat) :
    ∃ i < 18, 10^j*n%6451200 = 10^i*n%6451200 := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases b : j < 18
    · exact ⟨j,b,rfl⟩
    obtain ⟨i,hi,e⟩ := ih (12+(j-18)) (by omega)
    refine ⟨i,hi,?_⟩
    calc
      _ = 10^(18+(j-18))*n%6451200 := by rw [Nat.add_sub_cancel' (by omega)]
      _ = _ := (repeat_example _ _).trans e

theorem example_check : test 18 106241 6451200 67 = true ∧
    100*(2^68*106241%6451200)/6451200 = 77 := by decide +kernel

theorem tail_lower_bound : Through 106241 6451200 67 ∧ ¬ Through 106241 6451200 68 := by
  constructor
  · intro k hk x hx
    obtain ⟨j,rfl⟩ := hx
    obtain ⟨i,hi,e⟩ := example_prefix j (2^k*106241)
    rw [e]
    have v := example_check.1
    simp only [test,List.all_eq_true,List.mem_range,decide_eq_true_eq] at v
    exact v k (by omega) i hi
  · intro h
    have u := h 68 (by decide) _ ⟨0,rfl⟩
    unfold Clear at u
    rw [Nat.pow_zero,Nat.one_mul,example_check.2] at u
    exact u (by decide)

/-- At any fixed horizon, a point loses a layer when it is doubled.
    This is the set recurrence in the independent doubling-graph count. -/
theorem through_next {T : Nat} : Through a q (T+1) ↔
    Through a q T ∧ Through (2*a%q) q T := by
  have lift (k i : Nat) : 10^i*(2^k*(2*a%q))%q = 10^i*(2^(k+1)*a)%q := by
    rw [← Nat.mul_assoc,Nat.mul_mod_mod,Nat.mul_assoc,← Nat.mul_assoc (2^k),← Nat.pow_succ]
  constructor
  · intro h
    refine ⟨fun k hk => h k (by omega),?_⟩
    intro k hk x hx
    obtain ⟨i,rfl⟩ := hx
    rw [lift]
    exact h (k+1) (by omega) _ ⟨i,rfl⟩
  · rintro ⟨u,v⟩ k hk x hx
    cases k with
    | zero => exact u 0 (by omega) x hx
    | succ k =>
      obtain ⟨i,rfl⟩ := hx
      rw [← lift]
      exact v k (by omega) _ ⟨i,rfl⟩

/-- Split off the first pair and shift to the next digit. -/
theorem through_tail {T : Nat} : Through a q T ↔
    (∀ k ≤ T, Clear (2^k*a%q) q) ∧ Through (10*a%q) q T := by
  have shift (k i : Nat) : 10^i*(2^k*(10*a%q))%q = 10^(i+1)*(2^k*a)%q := by
    rw [← Nat.mul_assoc,Nat.mul_mod_mod,Nat.pow_succ]
    congr 1
    ring
  constructor
  · intro h
    constructor
    · exact fun k hk => h k hk _ ⟨0,by rw [Nat.pow_zero,Nat.one_mul]⟩
    · intro k hk x hx
      obtain ⟨i,rfl⟩ := hx
      rw [shift]
      exact h k hk _ ⟨i+1,rfl⟩
  · rintro ⟨u,v⟩ k hk x hx
    obtain ⟨i,rfl⟩ := hx
    cases i with
    | zero => rw [Nat.pow_zero,Nat.one_mul];exact u k hk
    | succ i => rw [← shift];exact v k hk _ ⟨i,rfl⟩

end DecimalGrid
#print axioms DecimalGrid.through_next
#print axioms DecimalGrid.through_tail
#print axioms DecimalGrid.tail_lower_bound
#print axioms DecimalGrid.rational_tail
