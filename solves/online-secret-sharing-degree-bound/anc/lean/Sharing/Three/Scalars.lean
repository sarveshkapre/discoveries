import Sharing.Three.Cross

/-! # The skipped pair already possesses two complementary primary scalars
-/
namespace Three
open Hyper Finset Incidence
open Extra (Early)
open ThreeGroups (Shape)
noncomputable section
open scoped Classical

variable {n : ℕ} [NeZero n] {T : Family n} {e f g p I : Edge n}
  {i j k v w : Fin n} {F : Type} [Field F]

theorem source_sum (u : FirstPair T p)
    (hp : p ∈ outside T v) (a : Fin n → F) (q : Edge n → F) :
    (∑ r ∈ outside T v, fee T v r a q) =
      -a (source T v p) + ∑ r ∈ (outside T v).erase p, q r := by
  rw [←add_sum_erase _ _ hp,fee,if_pos u]
  apply congrArg (-a (source T v p) + ·)
  apply sum_congr rfl
  intro r m
  exact if_neg fun (k : FirstPair T r) ↦ (mem_erase.mp m).1 (Opens.unique k.1 u.1)

theorem bridge_pay (h : Shape T) (s : Sink T v) (hp : p ∈ outside T v)
    (off : ∀ i ∈ p, i ∉ I) (u : FirstPair T p)
    (y : F) : ∃ a b q, ScalarPlan T I y a b q := by
  let i := source T v p
  let j := (address (left T v) (right T v) p).2
  have ne : i ≠ j := (addressed hp).2.2.1
  have eq : p = {i,j} := (addressed hp).2.2.2
  let a (l : Fin n) := if l = i then -y else if l = j then y+y else 0
  have fixed : ∀ k ∈ I, a k = 0 := by
    intro l m
    have b : l ∉ p := fun e ↦ off l e m
    rw [eq,mem_insert,mem_singleton,not_or] at b
    simp [a,b.1,b.2]
  have solo : Single T p := ⟨u.1.1,u.1.solo⟩
  refine ⟨_,_,_,solo.pay h s a fixed 0 (fun _ _ _ _ ↦ rfl) ?_ ?_⟩
  · rw [eq]
    simp [ne,ne.symm,a]
  intro _
  rw [source_sum u hp]
  simp [a,i]

theorem scalar_solution (h : Shape T) (no : ¬wins T I) (y : F) :
    ∃ a b q, ScalarPlan T I y a b q := by
  by_cases r : Serial T
  · exact serial_solution h r no y
  unfold Serial at r
  push Not at r
  obtain ⟨v,s⟩ := r
  obtain ⟨g,m⟩ := only_two_dates h s
  by_cases l : v ∈ I
  case neg =>
    obtain ⟨a,f,c⟩ := fill y (sdiff_nonempty.mpr (show ¬g ⊆ I from fun r ↦ no ⟨_,m.1,r⟩))
    exact ⟨_,_,_,m.pay h s a f 0 (fun _ _ _ _ ↦ rfl) (by simp [c]) (fun z ↦ (l z).elim)⟩
  obtain ⟨p,hp,o⟩ := missing_cross s h no l
  by_cases k : FirstPair T p
  · exact bridge_pay h s hp o k y
  exact cross_pay h s m no hp o k y

end
end Three
