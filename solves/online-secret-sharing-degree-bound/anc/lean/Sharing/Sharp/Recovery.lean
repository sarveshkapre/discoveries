import Sharing.Sharp.Read

/-! # Each completed group determines both coordinates
-/
namespace Incidence
open Hyper Finset
open Extra (Links Early)
noncomputable section
open scoped Classical

variable {n : ℕ} [NeZero n] {T : Family n} {e f g p I : Edge n}
  {i j k v w : Fin n} {F : Type} [Field F]

variable {z : Fin n → F} {s : Plane F} {r : Seeds F n}

theorem common_left (h : Thin T v) (m : e ∈ back T v) (k : i ∈ common T v) :
    i ∈ prev e := by
  obtain ⟨u,b⟩ := mem_inter.mp k
  rcases h with t|t
  · rcases either t m with rfl|rfl
    · exact u
    rwa [right,if_pos t] at b
  rwa [t.single m]

theorem Silent.project_zero (a : Silent z T s r I) (t : Thin T v) (hv : v ∈ I)
    (m : e ∈ back T v) : projected z T s r e = 0 := by
  have k := a.pair_zero hv
  rw [pair,if_neg t.inactive,if_pos t] at k
  by_cases c : e = first T v
  · rw [c]; exact congrArg Prod.fst k
  have d := t.resolve_right fun u ↦ c (u.single m)
  rw [(either d m).resolve_left c]
  rw [if_pos d] at k
  exact congrArg Prod.snd k

theorem Silent.recover (a : Silent z T s r I) (h : Valid T 2)
    (he : e ∈ T) (sub : e ⊆ I) : s = 0 := by
  have hv := sub (h.mem he)
  have d := back_mem he
  have u := a.residual_eq h he sub
  by_cases b : Thin T (last e)
  · have xy := a.project_zero b hv d
    rw [projected,u,along] at xy
    have x := a.joint_zero b hv
    rw [joint,a.outer_zero h b d sub,sum_eq_zero,sub_zero,sub_zero] at x
    · rw [x,mul_zero,sub_zero] at xy
      exact Prod.ext x xy
    intro i mi
    have c := common_left b d mi
    rw [a.base_zero (live_before h he c) (sub (in_prev.mp c).1)]
    rfl
  have k := a.pair_zero hv
  have eq := plain h b d
  by_cases l : Live T (last e)
  · rw [pair,if_pos l,first_sum (l.links d),←eq] at k
    rw [residual,plain_interior b,sub_zero,k] at u
    exact u.symm
  rw [pair,if_neg l,if_neg b,if_pos ⟨_,d⟩,←eq,u] at k
  exact k

end
end Incidence
