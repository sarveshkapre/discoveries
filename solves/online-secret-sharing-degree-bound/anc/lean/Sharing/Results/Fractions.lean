import Sharing.Results.DegreeTwo

/-! # Fractional savings and two finite-length consequences -/
namespace OnlineSharing
open Hyper
noncomputable section
variable {n : ℕ} [NeZero n] {δ : ℝ}

/-- A fixed fraction of the budget, for every cap d ≥ 2. -/
def CommonFraction (n : ℕ) [NeZero n] (δ : ℝ) :=
  ∀ d : ℕ, 2 ≤ d → universal n d (d - d*δ)

def KnownFraction (n : ℕ) [NeZero n] (δ : ℝ) :=
  ∀ d : ℕ, 2 ≤ d → Tailored n d (d - d*δ)

def universalFraction (n : ℕ) [NeZero n] := sSup {δ | CommonFraction n δ}
def informedFraction (n : ℕ) [NeZero n] := sSup {δ | KnownFraction n δ}

theorem fractions (hn : 5 ≤ n) :
    1 / (4*(n:ℝ)-4) ≤ universalFraction n ∧
    universalFraction n ≤ informedFraction n ∧
    informedFraction n ≤ 1 / (4*(n:ℝ)-12) := by
  have ok : CommonFraction n (1 / (4*(n:ℝ)-4)) :=
    fun d hd ↦ by simpa only [mul_one_div] using Degree.relative n d (by omega) hd
  have weaker : ∀ δ, CommonFraction n δ → KnownFraction n δ :=
    fun _ h d hd ↦ known_of_common (h d hd)
  have cap : ∀ δ ∈ {δ | KnownFraction n δ}, δ ≤ 1 / (4*(n:ℝ)-12) := by
    intro δ h
    have bound := two_ceiling hn (δ:=2*δ) (by simpa using (show KnownFraction n δ from h) 2 le_rfl)
    have ge : (5:ℝ) ≤ n := by exact_mod_cast hn
    rw [le_div_iff₀ (by linarith)] at bound ⊢
    linarith
  refine ⟨le_csSup ?_ ok,?_,csSup_le ⟨_,weaker _ ok⟩ cap⟩
  · exact ⟨_, fun r h ↦ cap r (weaker _ h)⟩
  exact csSup_le ⟨_,ok⟩ fun r h ↦ le_csSup ⟨_,cap⟩ (weaker r h)

theorem common_fraction_cap (hn : 5 ≤ n) :
    universalFraction n ≤ 2 / (8*(n:ℝ)-23) := by
  have ok : CommonFraction n (1 / (4*(n:ℝ)-4)) :=
    fun d hd ↦ by simpa only [mul_one_div] using Degree.relative n d (by omega) hd
  apply csSup_le ⟨_,ok⟩
  intro δ h
  have q : CommonFraction n δ := h
  have a := triple_cap hn (δ:=2*δ) (by simpa using q 2 le_rfl)
  have ge : (5:ℝ) ≤ n := by exact_mod_cast hn
  rw [le_div_iff₀ (by linarith)] at a ⊢
  linarith

/-- A policy need only cover the three-group class for this conclusion.
The alphabet, field size and operations of the dealer are otherwise arbitrary. -/
theorem length_needed {K q : ℕ} (hn : 5 ≤ n) (hk : 0 < K) (hq : 2 ≤ q)
    (h : SymbolBound (ThreeGroups.Shape (n:=n)) 2 q K 1) :
    2*n - 5 ≤ K :=
  needed hn hk (by simpa [ThreeGroups.Common] using h.entropy hq hk (by omega))

/-- At length 2n−4, saving a second whole symbol is impossible for the
same class. Thus one symbol is the exact integer saving in this budget. -/
theorem no_second {q : ℕ} (hn : 5 ≤ n) (hq : 2 ≤ q)
    (h : SymbolBound (ThreeGroups.Shape (n:=n)) 2 q (2*n-4) 2) : False := by
  have y : 2 ≤ 2*n-4 := by omega
  have g : ThreeGroups.Common n (2-2/(2*(n:ℝ)-4)) := by
    unfold ThreeGroups.Common
    simpa only [Nat.cast_sub (by omega : 4 ≤ 2*n),Nat.cast_mul,Nat.cast_ofNat] using
      h.entropy hq (by omega) (by omega)
  have a := ThreeGroups.barrier hn g
  have ge : (5:ℝ) ≤ n := by exact_mod_cast hn
  rw [div_le_div_iff₀ (by linarith) (by linarith)] at a
  linarith

end
end OnlineSharing
