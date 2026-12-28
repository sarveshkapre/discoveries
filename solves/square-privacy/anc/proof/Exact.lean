import Dealer

/-! Main theorems stated in terms of normalized laws and observable events. -/
noncomputable section
namespace WeakPrivacy.Square
open scoped Classical

/-- A separate map and Boolean test may be used for each number of seats. -/
def attainable (K : Type) [Field K] [Fintype K] : Set ℝ :=
  {p | ∀ k, ∃ (F : K × K → K × K) (b : K × K → Bool), Planar F ∧ Secure F b k p}

/-- Exact sharp privacy at every odd prime-power square alphabet.
No balance, class size, endpoint, convergence or rank assumptions are needed. -/
theorem exact_optimum (p n : ℕ) [Fact p.Prime] (hp : p ≠ 2) (hn : n ≠ 0) :
    let K := GaloisField p n
    let _ : Fintype K := Fintype.ofFinite _
    IsGreatest (attainable K) (((p : ℝ)^n - 1)^2 / (((p : ℝ)^n)^2 + 1)) := by
  intro K
  let _ : Fintype K := Fintype.ofFinite _
  have eq : attainable K = achievable K := by
    ext w
    simp only [attainable, achievable, Set.mem_ofPred_eq, secure_iff]
  dsimp only
  rw [eq]
  exact prime_power p n hp hn

/-- A single quadratic map and a single set of stripes suffice simultaneously.
The first coefficient is a nonsquare, so the plane is ordinary extension squaring. -/
theorem fixed_dealer (p n : ℕ) [Fact p.Prime] (hp : p ≠ 2) (hn : n ≠ 0) :
    let K := GaloisField p n
    let _ : Fintype K := Fintype.ofFinite _
    ∃ (d : K) (B : Finset K), ¬IsSquare d ∧ 0 ∉ B ∧ 2*B.card = p^n+1 ∧
      Planar (plane d) ∧ QuadraticOver K (plane d) ∧
      ∀ k, Secure (plane d) (fun x => decide (x.2 ∈ B)) k
        (((p : ℝ)^n - 1)^2 / (((p : ℝ)^n)^2 + 1)) := by
  intro K
  let _ : Fintype K := Fintype.ofFinite _
  obtain ⟨h₂,hh,ho,hr,hc⟩ := prime_power_data (p := p) (n := n) hp hn
  obtain ⟨d,B,hd,hz,hb,h,hq,hu⟩ := plane_exists h₂ hh ho hr
  refine ⟨d,B,hd,hz,by rwa [← hc],h,hq,fun k => (secure_iff _ _ _ _).mpr ?_⟩
  simpa only [optimum, hc, Nat.cast_pow, Function.comp_def] using hu k

end WeakPrivacy.Square
