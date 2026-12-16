import Mathlib

/-! The finite set of excess orders and its period. The hypotheses on
    savings and excluded orders are separated from the graph theorem. -/
namespace CyclicThreshold

def feasible (s : ℕ → ℕ) (L k n : ℕ) : Prop :=
  ¬ L ∣ n ∧ n / 2 ≤ k + s n

def best (s : ℕ → ℕ) (L k n : ℕ) : Prop :=
  feasible s L k n ∧ ∀ m, feasible s L k m → m ≤ n

theorem base (s : ℕ → ℕ) {L : ℕ} (even : Even L) (k : ℕ) :
    feasible s L k (2*k+1) := by
  refine ⟨?_,by omega⟩
  intro h
  obtain ⟨r,hr⟩ := even
  obtain ⟨a,ha⟩ := h
  rw [hr,add_mul] at ha
  omega

theorem candidates {L k n B : ℕ} {s : ℕ → ℕ} (even : Even L)
    (bound : ∀ m, s m ≤ B) (maximal : best s L k n) :
    ∃ t ≤ 2*B, n = 2*k+1+t ∧ (t+1)/2 ≤ s n := by
  have a := maximal.2 _ (base s even k)
  have b := maximal.1.2
  have d := bound n
  exact ⟨n-(2*k+1),by omega,by omega,by omega⟩

theorem translate {s : ℕ → ℕ} {L p : ℕ} (per : ∀ x, s (x + 2*p) = s x)
    (mult : L ∣ 2*p) (n k : ℕ) :
    feasible s L (k+p) (n+2*p) ↔ feasible s L k n := by
  unfold feasible
  have m : L ∣ n+2*p ↔ L ∣ n :=
    ⟨fun h => (Nat.dvd_add_iff_left mult).mpr h,fun h => dvd_add h mult⟩
  rw [m,per]
  omega

theorem periodic {s : ℕ → ℕ} {L p n k : ℕ}
    (per : ∀ x, s (x + 2*p) = s x) (mult : L ∣ 2*p) (winner : best s L k n) :
    best s L (k+p) (n+2*p) := by
  refine ⟨(translate per mult n k).mpr winner.1,?_⟩
  intro m h
  by_cases big : 2*p ≤ m
  · have t := translate per mult (m-2*p) k
    rw [Nat.sub_add_cancel big] at t
    have := winner.2 _ (t.mp h)
    omega
  · omega

theorem exists_best {s : ℕ → ℕ} {L k B : ℕ}
    (even : Even L) (bound : ∀ m, s m ≤ B) :
    ∃ n, best s L k n := by
  classical
  let A := (Finset.range (2*(k+B)+2)).filter (feasible s L k)
  have mem (m : ℕ) (h : feasible s L k m) : m ∈ A := by
    have := h.2
    have := bound m
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),h⟩
  have ne : A.Nonempty := ⟨_,mem _ (base s even k)⟩
  exact ⟨A.max' ne,(Finset.mem_filter.mp (A.max'_mem ne)).2,
    fun m h => Finset.le_max' A m (mem m h)⟩

#print axioms base
#print axioms candidates
#print axioms translate
#print axioms periodic
#print axioms exists_best
end CyclicThreshold
