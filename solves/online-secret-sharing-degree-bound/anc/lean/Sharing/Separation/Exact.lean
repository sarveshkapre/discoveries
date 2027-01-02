import Sharing.Separation.Charge

/-! # Three small groups already force the general linear cost

All histories have the same initial triple. We need one triple and
two pairs for the contacts, then two triples and a pair exactly once.
-/
namespace OnlineLinear
open Module
noncomputable section
open scoped Classical

variable {F V U W K : Type} [Field F]
  [AddCommGroup V] [Module F V]
  [AddCommGroup U] [Module F U]
  [AddCommGroup W] [Module F W]
  [AddCommGroup K] [Module F K]
open Hyper Finset
variable {n p b : ℕ} [NeZero n] {P : Fin n → U →ₗ[F] V}
  {a j k x : Fin n}
variable {E L R : Edge n} {c d e : Fin n} {D : Scheme F n U V K}

omit [NeZero n] in
theorem leave_three [FiniteDimensional F V]
    (ax : a ≠ x) (aj : a ≠ j) (jx : j ≠ x)
    (all : ∀ i, i ≠ a → i ≠ x → Nonempty (Contact P a i p))
    (cap : dim (LinearMap.range (P a)) ≤ b) :
    dim (moves P a j) + (n-3)*p ≤ b := by
  let I : Edge n := (univ \ {a,j,x})
  have size : #I = n-3 := by simp [I,card_sdiff_of_subset,aj,ax,jx]
  rw [←size]
  apply le_trans _ cap
  apply room
  · rintro _ ⟨s,_,rfl⟩; exact ⟨s,rfl⟩
  · simp [I]
  intro i hi
  simp [I] at hi
  obtain ⟨c⟩ := all i hi.1 hi.2.2
  exact ⟨c,c.silent hi.1 hi.2.1⟩

omit [NeZero n] in
theorem leave_four [FiniteDimensional F V]
    (ax : a ≠ x) (aj : a ≠ j) (ak : a ≠ k) (jx : j ≠ x) (jk : j ≠ k) (kx : k ≠ x)
    (all : ∀ i, i ≠ a → i ≠ x → Nonempty (Contact P a i p))
    (cap : dim (LinearMap.range (P a)) ≤ b) :
    dim (moves P a j ⊔ moves P a k) + (n-4)*p ≤ b := by
  let I : Edge n := (univ \ {a,j,k,x})
  have size : #I = n-4 := by
    simp [I,card_sdiff_of_subset,aj,ak,ax,jk,jx,kx]
  rw [←size]
  apply le_trans _ cap
  apply room
  · apply sup_le <;> rintro _ ⟨s,_,rfl⟩ <;> exact ⟨s,rfl⟩
  · simp [I]
  intro i hi
  simp [I] at hi
  obtain ⟨c⟩ := all i hi.1 hi.2.2.2
  exact ⟨c,sup_le (c.silent hi.1 hi.2.1) (c.silent hi.1 hi.2.2.1)⟩

variable [FiniteDimensional F V] [FiniteDimensional F K]

theorem access (work : ∀ T, Small T → D.Works T b)
    (cap : b+p ≤ 2*finrank F K) (top : ∀ i, i ≤ x)
    (size : #E = 3) (nx : x ∉ E) (ha : a ∈ E) (aj : j ≠ a) (jx : j ≠ x) :
    Nonempty (Contact (before D E x) a j p) := by
  have ax := ne_of_mem_of_not_mem ha nx
  exact contact (work _ (size_branch size nx (by simp) (by simp)
    (by simp [ax.symm]) (by simp [jx.symm]) (by simp [aj.symm]))) top cap ha size ax jx

theorem compare_at (aa : a < j) (jj : j < c) (cc : c < d) (dd : d < x)
    (top : ∀ i, i ≤ x) (hn : 5 ≤ n) (work : ∀ T, Small T → D.Works T b)
    (cap : b+p ≤ 2*finrank F K) : (2*n-4)*p ≤ finrank F K := by
  let G : Edge n := {a,j,c}
  have size : #G = 3 := by simp [G,show a ≠ j by omega,show a ≠ c by omega,show j ≠ c by omega]
  have nx : x ∉ G := by simp [G]; omega
  have ax : a ≠ x := by omega
  have jx : j ≠ x := by omega
  have w : D.Works (trial a j c d x) b :=
    work _ (size_branch size nx (by simp [show a ≠ d by omega]) (by simp)
      (by simp [ax.symm,show x ≠ d by omega]) (by simp [jx.symm])
      (by simp; omega))
  obtain ⟨g,h,f,l,t⟩ := samples aa jj cc dd top w
  have pa := fun (y : Fin n) ↦ access work cap top size nx (a:=a) (j:=y) (by simp [G])
  have pj := fun (y : Fin n) ↦ access work cap top size nx (a:=j) (j:=y) (by simp [G])
  obtain ⟨q⟩ := pa j (by omega) jx
  have past_cap (i) (ix : i ≠ x) : dim (LinearMap.range (before D G x i)) ≤ b := by
    have h := w.bound i
    unfold trial at h
    rwa [same_prefix top ix] at h
  have left := leave_three ax (by omega : a ≠ j) jx pa (past_cap a ax)
  have right := leave_four jx (by omega : j ≠ a) (by omega : j ≠ d) ax (by omega)
    (by omega) pj (past_cap j jx)
  unfold G at left right
  have cost := t.charge q (by omega) (by omega)
  rw [show (2*n-4)*p = (n-3)*p+(n-4)*p+3*p by rw [←add_mul,←add_mul]; congr 1; omega]
  omega

theorem linear_limit (hn : 5 ≤ n) (work : ∀ T, Small T → D.Works T b)
    (cap : b+p ≤ 2*finrank F K) : (2*n-4)*p ≤ finrank F K := by
  let a : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  let c : Fin n := ⟨2,by omega⟩
  let d : Fin n := ⟨3,by omega⟩
  let x : Fin n := ⟨n-1,by omega⟩
  apply compare_at (a:=a) (j:=j) (c:=c) (d:=d) (x:=x) _ _ _ _ _ hn work cap
  · exact (show 0 < (1:ℕ) by decide)
  · exact (show 1 < (2:ℕ) by decide)
  · exact (show 2 < (3:ℕ) by decide)
  · change 3 < n-1; omega
  · intro i; change i.val ≤ n-1; omega

end
end OnlineLinear
