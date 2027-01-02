import Sharing.Separation.Contact
import Sharing.Separation.Table

/-! # One completion by a pair and a triple
-/
namespace OnlineLinear
open Module Hyper Finset
noncomputable section
open scoped Classical

variable {F V U W K : Type} [Field F]
  [AddCommGroup V] [Module F V] [AddCommGroup U] [Module F U]
  [AddCommGroup W] [Module F W] [AddCommGroup K] [Module F K]
variable {n p b : ℕ} [NeZero n] {P : Fin n → U →ₗ[F] V}
  {a j k x c d : Fin n} {E : Edge n} {D : Scheme F n U V K}

/-- All but one packet are already fixed when X completes AXD and BX. -/
abbrev trial (a j c d x : Fin n) := branch {a,j,c} x {a,d} {j}

/-- Only the A and B parts of the three decoders will be used. -/
structure Samples (P : Fin n → U →ₗ[F] V) (a j d : Fin n)
    (g h f l : V →ₗ[F] K) : Prop where
  alone : ∀ s, ∃ y ∈ onTwo P a a, g (P a y) = s
  both : ∀ s, ∃ y ∈ onTwo P a j, g (P a y) + h (P j y) = s ∧
    f (P a y) = s ∧ l (P j y) = s
  other : ∀ s, ∃ y ∈ onTwo P j d, h (P j y) = s ∧ l (P j y) = s

theorem samples (aa : a < j) (jj : j < c) (cc : c < d) (dd : d < x)
    (top : ∀ i, i ≤ x) (w : D.Works (trial a j c d x) b) :
    ∃ g h f l : V →ₗ[F] K, Samples (before D {a,j,c} x) a j d g h f l := by
  have ax : a ≠ x := by omega
  have jx : j ≠ x := by omega
  have cx : c ≠ x := by omega
  have dx : d ≠ x := by omega
  obtain ⟨g,h,i,old⟩ := decode w (a:=a) (j:=j) (k:=c) (by simp [trial,branch])
  obtain ⟨f,u,q,left⟩ := decode w (a:=a) (j:=d) (k:=x) (by
    have e : ({a,d,x} : Edge n) = {x,a,d} := by ext; simp; tauto
    rw [e]; simp [trial,branch])
  obtain ⟨l,l',q',right⟩ := decode w (a:=j) (j:=j) (k:=x) (by
    simp [trial,branch,Finset.pair_comm])
  unfold trial at old left right
  simp only [same_prefix top ax,same_prefix top jx,same_prefix top cx] at old
  simp only [same_prefix top ax,same_prefix top dx] at left
  simp only [same_prefix top jx] at right
  refine ⟨g,h,f,l+l',?_,?_,?_⟩
  · intro s
    obtain ⟨y,m,e,_⟩ := vary (a:=a) (j:=a) top w (by simp) s
    have a₀ := outside m (show j ≠ a by omega) (by omega)
    have b₀ := outside m (show c ≠ a by omega) (by omega)
    exact ⟨y,m,by simpa [a₀,b₀,e] using old y⟩
  · intro s
    obtain ⟨y,m,e,k⟩ := vary (a:=a) (j:=j) top w (by simp) s
    have z := k (by
      simp only [wins_branch,insert_subset_iff,singleton_subset_iff,mem_filter,mem_univ,true_and]
      grind) ax jx
    have c₀ := outside m (show c ≠ a by omega) (by omega)
    have d₀ := outside m (show d ≠ a by omega) (by omega)
    exact ⟨y,m,by simpa [c₀,e] using old y,by simpa [d₀,z,e] using left y,
      by simpa [z,e] using right y⟩
  intro s
  obtain ⟨y,m,e,k⟩ := vary (a:=j) (j:=d) top w (by simp) s
  have z := k (by
    simp only [wins_branch,insert_subset_iff,singleton_subset_iff,mem_filter,mem_univ,true_and]
    grind) jx dx
  have a₀ := outside m (show a ≠ j by omega) (by omega)
  have c₀ := outside m (show c ≠ j by omega) (by omega)
  exact ⟨y,m,by simpa [a₀,c₀,e] using old y,by simpa [z,e] using right y⟩

end
end OnlineLinear
