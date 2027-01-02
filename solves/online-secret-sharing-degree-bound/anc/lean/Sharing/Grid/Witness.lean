import Sharing.Grid.Connected
import Sharing.Grid.Average
import Sharing.Grid.Online
import Sharing.General.Relative

/-! # One family witnessing both extreme costs
-/
namespace Layered
open Finset Hyper CsirmazAudit
noncomputable section
open scoped Classical
variable {r k h n : ℕ} [NeZero h] (e : Site r k h ≃ Fin n)

open OnlineSharing StarPrefix

/-- The groups meet every color exactly once, every person lies on d
of them, and two people never share two different groups. -/
structure Regular (T : Family n) (r d : ℕ) : Prop where
  admissible : Valid T d
  connected : Connected T
  uniform : ∀ g ∈ T, #g = r
  transverse : ∃ c : Fin n → Fin r, ∀ g ∈ T, ∀ i, ∃! p, p ∈ g ∧ c p = i
  degree : ∀ v, #(incident T v) = d
  unique : ∀ g ∈ T, ∀ f ∈ T, ∀ p ∈ g, ∀ q ∈ g, p ≠ q → p ∈ f → q ∈ f → g = f

theorem geometry (w : Wide r h) : Regular (grid e) r (k+2) := by
  refine ⟨valid e w,connected e w,fun _ m ↦ line_size e m,?_,regular e w,
    fun _ mg _ mf _ pg _ qg ne pf qf ↦ pair_unique e w mg mf ne pg qg pf qf⟩
  refine ⟨fun v ↦ (e.symm v).1,?_⟩
  intro g m i
  obtain ⟨y,hy,uy⟩ := transverse e m i
  refine ⟨e (i,y),⟨hy,by simp⟩,?_⟩
  rintro z ⟨hz,hc⟩
  obtain ⟨⟨j,x⟩,rfl⟩ := e.surjective z
  simp at hc
  subst j
  rw [uy x hz]

/-- One offline dealer attains (d+1)/2 locally. Even the mean
entropy cannot be smaller. -/
def ExactOffline (T : Family n) (d : ℕ) :=
  (∃ D : FiniteScheme (Fin n), 0 < D.secretEntropy ∧ D.perfect (wins T) ∧
    ∀ v, D.shareEntropy v ≤ (d+1:ℝ)/2 * D.secretEntropy) ∧
  (∀ D : FiniteScheme (Fin n), D.perfect (wins T) →
    (n:ℝ)*((d+1:ℝ)/2)*D.secretEntropy ≤ ∑ v, D.shareEntropy v)

theorem exact_offline (w : Wide r h) : ExactOffline (grid e) (k+2) := by
  unfold ExactOffline
  rw [Nat.cast_add,Nat.cast_ofNat,show (k:ℝ)+2+1 = k+3 by ring]
  exact offline e w

/-- The same grid has a perfect online policy but all such policies
come within ε of the degree or cost even more. -/
def NearDegree [NeZero n] (T : Family n) (d : ℕ) (ε : ℝ) :=
  OnFamily T (d - (d:ℝ)/(4*n-4)) ∧ ∀ t, OnFamily T t → (d:ℝ)-ε < t

theorem near [NeZero n] (w : Wide r h) (hn : 2 ≤ n) {ε : ℝ} {m : ℕ}
    (count : m + r*(k+2) ≤ (r-1)*h^(k+1) + 2)
    (big : pairs (k+2) * ((k+2:ℕ) - (1:ℝ)) < m*ε) (pos : 0 < ε) :
    NearDegree (grid e) (k+2) ε := by
  constructor
  · obtain ⟨D,h,p⟩ := Degree.relative n (k+2) hn (by omega)
    exact ⟨D,h,fun f ↦ p _ (permute_valid f (valid e w))⟩
  intro t cap
  have z := online e w count cap
  have ge : 0 ≤ pairs (k+2) := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  by_contra! le
  push_cast at le big
  have top : t-1 ≤ (k:ℝ)+2-1 := by linarith
  have low : ε ≤ (k:ℝ)+2-t := by linarith
  exact big.not_ge ((mul_le_mul_of_nonneg_left low (Nat.cast_nonneg m)).trans
    (z.trans (mul_le_mul_of_nonneg_left top ge)))

end
end Layered
