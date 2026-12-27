import Growth.RootBound
import Growth.Limits
import Growth.Bushes

/-!
# High moments of the unrooted optimum

Combine the finite-address inputs with the deterministic path split,
followed by the independent clock event. The only factor left at
order q is a constant depending on q and the model.
-/

noncomputable section
open Filter MeasureTheory Real
namespace PA.Growth
open Frontier Moment

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {k : ℕ} {f : BirthRate} {p : ℕ}

/-- Largest possible rooted score at each depth of the first host, with
all choices of initial vertices allowed. `Y` and `V` are normalized by
the common rate at time t. The index of a rooted restart is its finite
depth cutoff and the budgets remaining in all k+1 hosts. -/
structure Decomposition (μ : Measure Ω) (f : BirthRate) (p : ℕ) (s : ℝ)
    (X : ℕ → Budget (k+1) → Ω → ℝ) (Y : Ω → ℝ) where
  V : ℕ → Ω → ℝ
  nonneg : ∀ d, ∀ᵐ ω ∂μ, 0 ≤ V d ω
  finite : ∀ d, Integrable (fun ω => V d ω ^ p) μ
  witness : ∀ᵐ ω ∂μ, ∃ (n : ℕ) (w : ℝ) (M : Layout (k+1) n), 0 ≤ w ∧
    Y ω = n * w ∧ ∀ x ∈ M.starts, ((M.piece x).card : ℝ) * w ≤ V (M.depth 0 x) ω
  starts : ∀ d, Search μ (fun i : ℕ × Budget (k+1) => X i.1 i.2) p
    (fun m (z : BirthRate.Roots k m d) => f.rootsWeight s z) 0 (fun ω => V d ω ^ p)

/-- At most two pieces per host can start at each depth. This factor
is independent of the depth of the trees and of the moment order. -/
theorem Decomposition.split {s : ℝ} {X : ℕ → Budget (k+1) → Ω → ℝ} {Y : Ω → ℝ}
    (D : Decomposition μ f p s X Y) :
    ∀ᵐ ω ∂μ, ∃ m, Y ω ≤ 2 * (↑(k+1) : ℝ) * ∑ d ∈ Finset.range m, D.V d ω := by
  filter_upwards [D.witness, ae_all_iff.mpr D.nonneg] with ω e pos
  obtain ⟨n, w, M, hw, eq, cover⟩ := e
  rw [eq]
  exact M.bound 0 hw pos cover

variable [IsProbabilityMeasure μ]

/-- Optimize after seeing the realized trees. `r` controls the cost
of all choices at a level, with `r = f.price s`. -/
theorem Decomposition.bound {s B : ℝ} {X : ℕ → Budget (k+1) → Ω → ℝ} {Y : Ω → ℝ}
    (D : Decomposition μ f p s X Y) (hp : 0 < p)
    (hs : f.b < s) (small : 2 * f.price s < 1)
    (hy : ∀ᵐ ω ∂μ, 0 ≤ Y ω) (iy : Integrable (fun ω => Y ω ^ p) μ)
    (hB : 0 < B) (budget : ∀ h t, moment μ (X h t) p ≤ B) :
    moment μ Y p ≤ (2 * (↑(k+1) : ℝ) * layers p)^p *
      ((2 * (1 - f.price s)⁻¹)^k * 2 * B * (1-2*f.price s)⁻¹) := by
  have hr := f.price_pos hs
  have ht : 0 < 1 - f.price s := by linarith
  refine span_moment hp (by positivity) (by positivity) hr.le small iy hy D.nonneg D.finite D.split ?_
  intro d
  exact (D.starts d).roots hs (by linarith) (D.finite d)
    ((D.nonneg d).mono fun _ hx => pow_nonneg hx _) hB.le fun _ => budget _ _

variable {F T : Mean (k+1) f.alpha} {W : ℕ → Budget (k+1) → Ω → ℝ}
  {Y : ℝ → Ω → ℝ} {X : ℕ → Ω → ℝ}

/-- The branching-process inputs at fixed addresses. In applications
`k+1` is the number of hosts. Both optimizers must satisfy a mean
restart law. The finite layout supplies the orientation count. -/
structure Trees (μ : Measure Ω) (f : BirthRate) (F T : Mean (k+1) f.alpha)
    (W : ℕ → Budget (k+1) → Ω → ℝ) (Y : ℝ → Ω → ℝ) where
  compare : Mean.Layers F T
  planted : Planted μ T W
  nonneg : ∀ t, 0 ≤ t → ∀ᵐ ω ∂μ, 0 ≤ Y t ω
  finite : ∀ t, 0 ≤ t → ∀ p : ℕ, Integrable (fun ω => Y t ω ^ p) μ
  branch : ∀ q : ℕ, 0 < q → ∀ s, s = tilt F.gamma (2*q) (k+1) → f.b < s →
    Branch μ f q s (normalized T W)
  decompose : ∀ p : ℕ, 0 < p → ∀ s, s = tilt F.gamma p (k+1) → f.b < s →
    ∀ t, 0 ≤ t → Decomposition μ f p s (normalized T W) (fun ω => Y t ω / exp (F.gamma*t))

/-- The exact exponential scale in continuous time, without a height cutoff. -/
theorem Trees.timeMoments (D : Trees μ f F T W Y) : TimeMoments μ Y F.gamma := by
  intro m
  obtain ⟨n, hn⟩ := eventually_atTop.mp (f.eventually_cheap (k := k+1) F.gamma_pos)
  let r := n+m
  let p := 2*(r+1)
  let s := tilt F.gamma p (k+1)
  have hp : 0 < p := by omega
  obtain ⟨hs, small, cheap⟩ := hn p (by omega)
  obtain ⟨B, hB, budget⟩ := D.planted.uniform D.compare
    (D.branch (r+1) (by omega) s rfl hs) hs cheap
  have unit : ∀ h t, moment μ (normalized T W h t) p ≤ B := by
    intro h t
    unfold normalized
    rw [D.compare.same_rate]
    exact budget h t
  have hr : 0 < f.price s := f.price_pos hs
  have cut : 2 * f.price s < 1 := small
  have h₁ : 0 < 1 - f.price s := by linarith
  have h₂ : 0 < 1 - 2*f.price s := by linarith
  have hv := layers_pos hp
  refine ⟨p, by omega, (2 * (↑(k+1) : ℝ) * layers p)^p *
    ((2 * (1 - f.price s)⁻¹)^k * 2 * B * (1-2*f.price s)⁻¹), by positivity, ?_⟩
  intro t ht
  have int := D.finite t ht p
  have iz : Integrable (fun ω => (Y t ω / exp (F.gamma*t))^p) μ := by
    simp only [div_pow]
    exact int.div_const _
  have le := (D.decompose p hp s rfl hs t ht).bound hp hs cut
    ((D.nonneg t ht).mono fun _ h => div_nonneg h (exp_pos _).le) iz hB unit
  simp only [moment, div_pow, integral_div] at le
  exact ⟨int, (div_le_iff₀ (pow_pos (exp_pos (F.gamma*t)) p)).mp le⟩

/-- A caller supplies the finite-address model and a coupling with the
holding times. The same rate works for every real positive order. -/
theorem Trees.moments (D : Trees μ f F T W Y) (link : Coupling μ X Y f.alpha)
    {q : ℝ} (hq : 0 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → Integrable (fun ω => X n ω ^ q) μ ∧
      (∫ ω, X n ω ^ q ∂μ) ^ q⁻¹ ≤ C * (n:ℝ)^(F.gamma/f.alpha) :=
  (link.highMoments f.alpha_pos D.timeMoments).all_orders link.measurable link.pos hq

/-- Uniform integrability at all positive orders implies arbitrary
polynomial decay above the critical exponent. -/
theorem Trees.tail (D : Trees μ f F T W Y) (link : Coupling μ X Y f.alpha)
    {ρ A : ℝ} (hρ : 0 < ρ) (hA : 0 < A) :
    ∀ᶠ n : ℕ in atTop, μ.real {ω | (n:ℝ)^(F.gamma/f.alpha + ρ) ≤ X n ω} ≤ (n:ℝ)^(-A) :=
  (link.highMoments f.alpha_pos D.timeMoments).tail link.measurable link.pos
    (lt_add_of_pos_right _ hρ) hA

end PA.Growth
