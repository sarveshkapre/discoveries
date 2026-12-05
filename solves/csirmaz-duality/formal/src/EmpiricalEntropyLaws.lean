import ObservationLaw
import UniformTypes

/-! Empirical entropies are the entropy profiles of a uniformly chosen word
position. Approximation and relabeling act on these finite laws. -/
namespace CsirmazAudit
open Real Filter Topology

theorem empiricalEntropy_eq_uniform {A : Type} [Fintype A] [DecidableEq A]
    {n : ℕ} (hn : 0 < n) (word : Fin n → A) :
    letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    empiricalEntropy word = entropy (margin word (uniformLaw (Fin n)).prob) := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [empirical_entropy_eq hn word]
  congr 1
  funext a
  unfold margin uniformLaw
  simp only [Fintype.card_fin]
  have sum_eq :
      (∑ i : Fin n, if word i = a then (1 : ℝ) / n else 0) =
      (∑ i : Fin n, if word i = a then (1 : ℝ) else 0) / n := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    split <;> simp_all
  rw [sum_eq, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
    Fintype.card_subtype]

theorem empiricalEntropy_embedding {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] {n : ℕ} (hn : 0 < n) (word : Fin n → A)
    (e : A ↪ B) :
    empiricalEntropy (e ∘ word) = empiricalEntropy word := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [empiricalEntropy_eq_uniform hn (e ∘ word), empiricalEntropy_eq_uniform hn word]
  exact entropy_margin_embedding word e (uniformLaw (Fin n)).prob

theorem word_approximates_jointLaw {P : Type} [Fintype P] [DecidableEq P] {d : ℕ}
    (law : FiniteLaw (P → Fin d)) (ε : ℝ) (pos : 0 < ε) :
    ∃ (n : ℕ) (word : Fin n → P → Fin d), 0 < n ∧ ∀ S : Finset P,
      |empiricalEntropy (restrictRow S ∘ word) - entropy (margin (restrictRow S) law.prob)| < ε := by
  classical
  have : Nonempty (P → Fin d) := by
    by_contra! empty
    let : IsEmpty (P → Fin d) := empty
    simpa using law.total
  have hd (n : ℕ) : 0 < roundedDenom law n := by
    unfold roundedDenom
    exact Finset.sum_pos (fun _ _ ↦ Nat.succ_pos _) Finset.univ_nonempty
  have near : ∀ᶠ n : ℕ in atTop, ∀ S : Finset P,
      |entropy (margin (restrictRow S) (roundedMass law n)) -
        entropy (margin (restrictRow S) law.prob)| < ε := by
    rw [eventually_all]
    intro S
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp
      (marginal_entropy_tendsto (restrictRow S) (roundedMass law) law.prob (roundedMass_tendsto law)) ε pos
  obtain ⟨n, hn⟩ := near.exists
  refine ⟨roundedDenom law n, wordOfCounts (roundedCount law n), hd n, fun S ↦ ?_⟩
  change |empiricalEntropy (restrictRow S ∘ wordOfCounts (roundedCount law n)) - _| < ε
  rw [empirical_entropy_rounded law n (restrictRow S) (hd n)]
  exact hn S

theorem empiricalEntropy_with_coordinate {P : Type} [Fintype P] [DecidableEq P] {n d : ℕ}
    (hn : 0 < n) (word : Fin n → P → Fin d) (p : P) (S : Finset P) :
    empiricalEntropy ((fun x ↦ (restrictRow S x, x p)) ∘ word) =
      empiricalEntropy (restrictRow (insert p S) ∘ word) := by
  let e : (↑(insert p S) → Fin d) ↪ ((↑S → Fin d) × Fin d) :=
    ⟨fun y ↦ (fun i ↦ y ⟨i.val, Finset.mem_insert_of_mem i.property⟩, y ⟨p,Finset.mem_insert_self _ _⟩),
      fun x y eq ↦ by
        funext i
        rcases Finset.mem_insert.mp i.property with equal | old
        · have r : i = ⟨p, Finset.mem_insert_self _ _⟩ := Subtype.ext equal
          rw [r]
          exact congrArg Prod.snd eq
        · exact congrFun (congrArg Prod.fst eq) ⟨i.val,old⟩⟩
  exact empiricalEntropy_embedding hn (restrictRow (insert p S) ∘ word) e

#print axioms empiricalEntropy_embedding
#print axioms word_approximates_jointLaw
#print axioms empiricalEntropy_with_coordinate
end CsirmazAudit
