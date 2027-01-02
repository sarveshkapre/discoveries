import Sharing.Middle.Fourth
import Sharing.Results.Fractions
import Sharing.Comparison.Offline

/-! # A nonlinear gap already for one connected family of four
-/
namespace Four
open Finset Hyper CsirmazAudit Middle
noncomputable section
open scoped Classical
variable {n : ℕ} [NeZero n] {a b c x : Fin n} {D : Policy n} {t : ℝ}

theorem fixed_bound (g : Fits D t) (h : Layout a b c x) (pos : 0 < D.secretEntropy) :
    14 / 9 ≤ t := by
  have ab := pair_given g h
  have ac := pair_given g h.swap
  have bc := pair_given g h.turn.swap
  have f : ({a,c,b} : Edge n) = {a,b,c} := by rw [Finset.pair_comm c b]
  have k : ({b,c,a} : Edge n) = {a,b,c} := by rw [Finset.pair_comm c a,insert_comm b a]
  rw [f] at ac
  rw [k] at bc
  obtain ⟨ok,cap⟩ := g _ h.pattern
  have q := FiniteScheme.hidden_triple (Q:=∅) (a:=a) (b:=b) (c:=c) (x:=x) ok
    (by simp [h.ac.symm,h.bc.symm,h.ax.ne',h.bx.ne'])
    (by simp [h.ac,h.bc,h.ax.ne,h.bx.ne]) (by simp) (by simp)
  have old : ∀ i ∈ ({a,b,c} : Edge n), i < x := by simp [h.ax,h.bx,h.cx]
  have eq (U : Edge n) (u : U ⊆ {a,b,c}) : (run D (wedge a x b c)).jointH U =
      (run D {{a,b,c}}).jointH U :=
    ThreeGroups.unchanged D U (fun i hi ↦ old _ (u hi)) (fun i hi ↦ old _ (u hi))
  have same (i j k : Fin n) (e : ({i,j,k} : Edge n) = {a,b,c}) :
      (run D (wedge a x b c)).info i j {k} = (run D {{a,b,c}}).info i j {k} := by
    unfold FiniteScheme.info
    rw [eq _ (by rw [← e]; simp),eq _ (by rw [← e]; simp),eq _ e.subset,eq _ (by rw [← e]; simp)]
  simp only [insert_empty_eq,same _ _ _ rfl,same _ _ _ f,same _ _ _ k] at q
  change 2 * D.secretEntropy - _ ≤ _ at q
  apply le_of_mul_le_mul_right _ pos
  linarith only [ab,ac,bc,q,cap x]

theorem layout : Layout (0:Fin 4) 1 2 3 := by constructor <;> decide

/-- The family itself is known. Its ordering is hidden, and even an
arbitrary finite law must pay more than the offline construction. -/
theorem gap :
    (∃ D : FiniteScheme (Fin 4), 0 < D.secretEntropy ∧ D.perfect (wins (wedge 0 3 1 2)) ∧
      ∀ i, D.shareEntropy i ≤ 3/2 * D.secretEntropy) ∧
    (∀ (D : Policy 4) (t : ℝ), 0 < D.secretEntropy → Fits D t → 14/9 ≤ t) := by
  constructor
  · simpa [show (2:ℝ) + 1 = 3 by norm_num] using Offline.degree (pattern_shape layout.pattern).1
  exact fun _ _ p g ↦ fixed_bound g layout p

theorem needed {K q : ℕ} (hk : 0 < K) (hq : 2 ≤ q)
    (h : SymbolBound (Middle.Pattern (n:=4)) 2 q K 1) : 3 ≤ K := by
  obtain ⟨D,pos,g⟩ := h.entropy hq hk (by omega)
  have p : 14 / 9 ≤ 2 - 1 / (K:ℝ) :=
    gap.2 D _ pos (by simpa only [Fits,Nat.cast_ofNat,Nat.cast_one] using g)
  have t : 0 < (K:ℝ) := by exact_mod_cast hk
  have b : 1 / (K:ℝ) ≤ 4/9 := by linarith
  rw [div_le_div_iff₀ t (by norm_num)] at b
  have s : 9 ≤ 4*K := by exact_mod_cast (show (9:ℝ) ≤ 4*K by linarith)
  omega

end
end Four
