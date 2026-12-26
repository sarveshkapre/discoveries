import OffsetCert
/-! A height certificate for every index and a four-edge cycle realizing
both signs of the logarithmic error. -/
namespace ThreeOffsets
set_option maxHeartbeats 800000

def Node (n k : ℕ) : Prop :=
  0 < n ∧ Safe n k ∧ (k = 0 ∨ 3^k+3*(k+5) ≤ 3*n) ∧ n + k + 8 ≤ 3^(k+3)

variable {n k t : ℕ}

theorem root (hn : 0 < n) (he : n ≤ 6) : Node n 0 := by
  have hs := early.2.2.2 n (List.mem_range.mpr (by omega)) hn.ne'
  exact ⟨hn,hs,Or.inl rfl,by norm_num; omega⟩

theorem descend (h : Node n k) (ht : t < (state n).g1) :
    Node (child n t) (k+1) := by
  obtain ⟨hn,hs,hl,hu⟩ := h
  have he := rate hs
  have hg := (gap_data n).2.2.2.2
  have hd : delta n = (cut n : ℤ) - 3*n := rfl
  have hp : 2*n+4 ≤ cut n := by unfold cut; omega
  refine ⟨by unfold child; omega, safe_edge hn ht hs, Or.inr ?_, ?_⟩
  · rw [pow_succ]
    unfold child
    rcases hl with h|h
    · subst k
      norm_num
      omega
    · omega
  · rw [show k+1+3 = k+3+1 by omega, pow_succ]
    unfold child
    omega

theorem level (hn : 0 < n) : ∃ k, Node n k := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hs : n ≤ 6
    · exact ⟨0,root hn hs⟩
    have hp : 0 < H n := by
      have := (inverse (show 0 < 1 by decide) n).mpr (by rw [early.1]; omega)
      omega
    have hl := (inverse hp n).mp le_rfl
    have hu : n ≤ cut (H n+1) :=
      le_of_not_gt fun h => by have := (inverse (Nat.succ_pos (H n)) n).mpr h; omega
    have he := (gap_data (H n)).1
    obtain ⟨k,hk⟩ := ih (H n) (h_lt hn) hp
    let t := n - cut (H n) - 1
    have ht : t < (state (H n)).g1 := by dsimp [t]; omega
    have hm : child (H n) t = n := by unfold child t; omega
    exact ⟨k+1,hm ▸ descend hk ht⟩

lemma step_known {w : State} (hn : Node n k) (hw : state n = w) (ht : t < w.g1) :
    Node (child n t) (k+1) ∧ state (child n t) = w.next t ∧
      delta (child n t) = w.weight t - delta n := by
  subst w
  exact ⟨descend hn ht,follow hn.1 ht⟩

theorem cycle (i : ℕ) :
    ∃ n, Node n (4*i) ∧ state n = ⟨0,0,1,1,2,2⟩ ∧ delta n = 1 - (i : ℤ) := by
  induction i with
  | zero =>
    exact ⟨4,root (by decide) (by decide),early.2.1,by simpa using early.2.2.1⟩
  | succ i ih =>
    obtain ⟨n,h₀,e₀,d₀⟩ := ih
    obtain ⟨h1,e1,d1⟩ := step_known (t := 0) h₀ e₀ (by decide)
    rw [show (⟨0,0,1,1,2,2⟩ : State).next 0 = ⟨0,1,1,1,1,2⟩ by decide] at e1
    rw [show (⟨0,0,1,1,2,2⟩ : State).weight 0 = 4 by decide] at d1
    obtain ⟨h2,e2,d2⟩ := step_known (t := 0) h1 e1 (by decide)
    rw [show (⟨0,1,1,1,1,2⟩ : State).next 0 = ⟨0,0,1,1,1,2⟩ by decide] at e2
    rw [show (⟨0,1,1,1,1,2⟩ : State).weight 0 = 4 by decide] at d2
    obtain ⟨h3,e3,d3⟩ := step_known (t := 1) h2 e2 (by decide)
    rw [show (⟨0,0,1,1,1,2⟩ : State).next 1 = ⟨1,1,1,2,2,2⟩ by decide] at e3
    rw [show (⟨0,0,1,1,1,2⟩ : State).weight 1 = 4 by decide] at d3
    obtain ⟨h4,e4,d4⟩ := step_known (t := 1) h3 e3 (by decide)
    rw [show (⟨1,1,1,2,2,2⟩ : State).next 1 = ⟨0,0,1,1,2,2⟩ by decide] at e4
    rw [show (⟨1,1,1,2,2,2⟩ : State).weight 1 = 3 by decide] at d4
    rw [Nat.mul_succ]
    exact ⟨_,h4,e4,by omega⟩

def errorOf (a : ℕ → ℕ) (j : ℕ) : ℤ :=
  (a j : ℤ) + a (j+1) + a (j+3) - 4*j

lemma error_eq {a : ℕ → ℕ} (ha : Greedy a) (j : ℕ) : errorOf a j = delta j := by
  rw [unique ha greedy_term]
  unfold errorOf delta
  have := sum_rank j
  omega

/-- Every index admits a scale k within a constant of log₃ n.
The upper estimate and witnesses together give sharp coefficients ±1/4. -/
theorem logarithmic :
    (∃! a, Greedy a) ∧ ∀ a, Greedy a →
    (∀ n > 0, ∃ k : ℕ, 3^k ≤ 3*n ∧ n ≤ 3^(k+3) ∧
       4 * errorOf a n ≤ (k : ℤ) + 33 ∧ -(4*errorOf a n) ≤ (k : ℤ) + 20) ∧
    ∀ i : ℕ, ∃ n m : ℕ, 0 < n ∧ n ≤ 3^(4*i+3) ∧ 0 < m ∧ m ≤ 3^(4*i+4) ∧
      errorOf a n = 1 - (i : ℤ) ∧ errorOf a m = 3 + (i : ℤ) := by
  refine ⟨⟨term,greedy_term,fun _ h => unique h greedy_term⟩, ?_⟩
  intro a ha
  constructor
  · intro n hn
    obtain ⟨k,_,hs,hl,hu⟩ := level hn
    rw [error_eq ha]
    refine ⟨k,?_,by omega,rate hs⟩
    rcases hl with h|h
    · subst k
      norm_num
      omega
    · omega
  · intro i
    obtain ⟨n,h,e,d⟩ := cycle i
    obtain ⟨h',_,d'⟩ := step_known (t := 0) h e (by decide)
    rw [show (⟨0,0,1,1,2,2⟩ : State).weight 0 = 4 by decide] at d'
    refine ⟨n,child n 0,h.1,?_,h'.1,?_,?_,?_⟩
    · have := h.2.2.2
      omega
    · have := h'.2.2.2
      rw [show 4*i+1+3 = 4*i+4 by omega] at this
      omega
    · rw [error_eq ha,d]
    · rw [error_eq ha,d',d]
      omega

#print axioms logarithmic
end ThreeOffsets
