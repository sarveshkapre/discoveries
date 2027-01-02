import Sharing.Three.NoDoubles

/-! # Solving the scalar equation of a double finish
-/
namespace Three
open Hyper Finset Incidence
open Extra (Early)
open ThreeGroups (Shape)
noncomputable section
open scoped Classical

variable {n : ℕ} [NeZero n] {T : Family n} {e f g p I : Edge n}
  {i j k v w : Fin n} {F : Type} [Field F]

theorem Single.pay (h : Shape T) (s : Sink T v) (m : Single T g) (a : Fin n → F)
    (f : ∀ i ∈ I, a i = 0) (q : Edge n → F) (fix : Closed I q)
    {y : F} (c : (∑ i ∈ g, a i) + ∑ p ∈ inner T g, q p = y)
    (d : v ∈ I → ∑ p ∈ outside T v, fee T v p a q = y) : ScalarPlan T I y a a q := by
  refine ⟨fun _ b ↦ ⟨f _ b,f _ b⟩,fix,?_,?_⟩
  · intro e r
    rw [m.unique h s r]
    simpa only [rate,ite_self] using c
  intro w l t
  obtain rfl := sink_unique h s t
  exact d l

omit [NeZero n] in
theorem fill (s : F) (m : (g \ I).Nonempty) :
    ∃ a : Fin n → F, (∀ i ∈ I, a i = 0) ∧ ∑ i ∈ g, a i = s := by
  obtain ⟨j,q⟩ := m
  obtain ⟨b,c⟩ := mem_sdiff.mp q
  exact ⟨fun i ↦ if i = j then s else 0,fun i d ↦ if_neg (ne_of_mem_of_not_mem d c),by simp [b]⟩

theorem missing_cross (s : Sink T v) (h : Shape T) (no : ¬wins T I) (hv : v ∈ I) :
    ∃ p ∈ outside T v, ∀ i ∈ p, i ∉ I := by
  obtain ⟨a,b,_⟩ := two le_rfl s
  obtain ⟨i,l⟩ := left_missing no a hv
  obtain ⟨j,r⟩ := left_missing no b hv
  obtain ⟨u,t⟩ := mem_sdiff.mp l
  obtain ⟨w,d⟩ := mem_sdiff.mp r
  have y : j ∈ right T v := by rwa [right,if_pos s]
  have ij : i ≠ j := fun q ↦ disjoint_left.mp (opposite_sides h s) u (q.symm ▸ y)
  exact ⟨_,Extra.member u y ij,by simp [t,d]⟩

theorem skip_unique (h : Shape T) (s : Sink T v) (m : Single T g)
    (b : FirstPair T p) : p = g :=
  m.unique h s ⟨b.1.1,b.1.solo⟩

theorem cross_pay (h : Shape T) (s : Sink T v) (m : Single T g) (no : ¬wins T I)
    (hp : p ∈ outside T v) (off : ∀ i ∈ p, i ∉ I) (skip : ¬FirstPair T p)
    (y : F) : ∃ a b q, ScalarPlan T I y a b q := by
  let q (t : F) (k : Edge n) := if k = p then t else 0
  have fix (t : F) : Closed I (q t) :=
    fun r i l u ↦ if_neg fun (e : r = p) ↦ off i (e ▸ l) u
  have miss : (g \ I).Nonempty := sdiff_nonempty.mpr (fun r ↦ no ⟨_,m.1,r⟩)
  by_cases u : FirstTriple T g
  · have k (r : Edge n) : ¬FirstPair T r := by
      intro l
      have eq := skip_unique h s m l
      have a := l.2
      rw [eq,u.2] at a
      contradiction
    obtain ⟨a,f,c⟩ := fill (y-∑ b ∈ inner T g, q y b) miss
    exact ⟨_,_,_,m.pay h s a f (q y) (fix _) (by rw [c,sub_add_cancel])
      (fun _ ↦ by simp [fee,k,q,hp])⟩
  obtain ⟨a,f,c⟩ := fill y miss
  let t := y - ∑ b ∈ (outside T v).erase p, fee T v b a 0
  refine ⟨_,_,_,m.pay h s a f (q t) (fix _) (by simp [c,inner,u]) (fun _ ↦ ?_)⟩
  rw [← add_sum_erase _ _ hp]
  have eq : ∑ b ∈ (outside T v).erase p, fee T v b a (q t) =
      ∑ b ∈ (outside T v).erase p, fee T v b a 0 := by
    exact sum_congr rfl fun i l ↦ by simp [fee,q,(mem_erase.mp l).1]
  rw [eq,fee,if_neg skip]
  simp only [q,if_pos rfl,t,sub_add_cancel]

end
end Three
