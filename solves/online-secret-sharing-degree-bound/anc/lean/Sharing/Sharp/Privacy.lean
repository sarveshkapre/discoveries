import Sharing.Sharp.Consistency

/-! # Every unqualified observation is unchanged
-/
namespace Incidence
open Hyper Finset
open Extra (Links Early)
noncomputable section
open scoped Classical

variable {n : ℕ} [NeZero n] {T : Family n} {e f g p I : Edge n}
  {i j k v w : Fin n} {F : Type} [Field F]

namespace Adjustment
variable {z : Fin n → F} {β : Plane F} {x : Changes F n}
variable (a : Adjustment T I z β x)
include a

theorem remainder (h : Valid T 2) (he : e ∈ T) (l : ¬Live T (last e)) :
    observe T I e F (residual z T β (tape T x) e) = 0 := by
  have k : ¬Links T (last e) := fun u ↦ l ⟨u.2,by rw [u.1]; decide⟩
  have eq := a.fits e
  rw [a.raw h he,points,if_neg k] at eq
  simp only [residual,a.dealer_base h,sub_sub, map_sub,eq,sub_self]

theorem projected_zero (h : Valid T 2) (hv : v ∈ I) (t : Thin T v)
    (m : e ∈ back T v) : projected z T β (tape T x) e = 0 := by
  have u : Thin T (last e) := by rwa [advancing m]
  have he := (in_back.mp m).1
  have iv : last e ∈ I := by rwa [advancing m]
  have eq := a.remainder h he u.inactive
  have d : Active T I e := ⟨he,Or.inr iv⟩
  rw [observe,if_pos d,if_pos u] at eq
  exact congrArg Prod.snd eq

theorem pair_zero (h : Valid T 2) (hv : v ∈ I) : Incidence.pair z T β (tape T x) v = 0 := by
  unfold Incidence.pair
  split
  · rw [a.dealer_base h,a.primary _ hv]
  · next l =>
    split
    · next t =>
      rw [a.projected_zero h hv t t.head]
      split
      · next s =>
        rw [a.projected_zero h hv t (two le_rfl s).2.1]
        rfl
      rfl
    · next t =>
      split
      · next q =>
        have m : first T v ∈ back T v := selected q
        have he := (in_back.mp m).1
        have i : last (first T v) ∈ I := by rwa [advancing m]
        have e := a.remainder h he (by rwa [advancing m])
        have d : Active T I (first T v) := ⟨he,Or.inr i⟩
        rwa [observe,if_pos d,advancing m,if_neg t,LinearMap.id_apply] at e
      rfl

theorem silent (h : Valid T 2) : Silent z T β (tape T x) I := by
  intro v hv p hp
  rcases p with (b|u|j)
  · cases b <;> simp [send,a.pair_zero h hv]
  · have t : Thin T v := by
      by_contra k
      simp [places,k] at hp
    simp only [send,Incidence.joint,a.dealer_base h,outer_value h t,sub_sub,a.joint v hv t,sub_self]
  have l : Live T v := by
    by_contra k
    simp [places,k] at hp
  exact a.fixed l hv _

end Adjustment

end
end Incidence
