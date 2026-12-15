import SmallCore
namespace Ternary.Quad.Radii
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

set_option maxRecDepth 4096
variable {P : Plan} {J : Type} [Fintype J] {p q : Point J} {u : Rows J}
variable {k d : ℕ} {b h : ℚ}

abbrev Wall := Fin 202 × Color
abbrev Targets := ℕ → Color → ℤ

def idx (z : Wall) := 19+z.1.val
def radius (z : Wall) : ℚ := (idx z : ℚ)-4

lemma positive (z : Wall) : 0 < radius z := by
  unfold radius idx
  push_cast
  linarith [(Nat.cast_nonneg (α := ℚ) z.1.val)]

def T (u : Rows J) (z : Wall) : Point J :=
  (radius z)⁻¹ • test (query u (idx z) z.2)

def offset (a : Targets) (z : Wall) := (radius z)⁻¹ * center (a (idx z) z.2)

lemma show_err (u : Rows J) (a : Targets) (q : Point J) (z : Wall) :
    |err (T u) (offset a) q z| =
    (radius z)⁻¹ * |massAt u q (idx z) z.2 - center (a (idx z) z.2)| := by
  simp only [err,T,offset,scale_stat,←mul_sub,abs_mul,abs_of_pos (inv_pos.mpr (positive z)),massAt]

def BandsOK (u : Rows J) (p : Point J) (a : Targets) :=
  ∀ i, 18 < i → i ≤ 220 → ∀ c, |massAt u p i c - center (a i c)| ≤ (i:ℚ)-4

variable {a : Targets}

lemma to_walls (g : BandsOK u q a) : ∀ z, |err (T u) (offset a) q z| ≤ 1 := by
  intro z
  rw [show_err,inv_mul_le_iff₀ (positive z),mul_one]
  exact g _ (by unfold idx; omega) (by unfold idx; omega) _

lemma from_walls (g : ∀ z, |err (T u) (offset a) q z| ≤ 1) : BandsOK u q a := by
  intro i hi ht c
  let z : Wall := (⟨i-19,by omega⟩,c)
  have e := g z
  rw [show_err,inv_mul_le_iff₀ (positive z),mul_one,radius,show idx z = i by simp [idx,z]; omega] at e
  exact e

/-- No nonzero supported motion preserving column sums, the first 18 rows
and the equalities at every tight margin. -/
def Corner (u : Rows J) (q : Point J) (a : Targets) :=
  ¬ ∃ v : Point J, Refines v q ∧ (∀ j, ∑ c, v j c = 0) ∧
    (∀ x, stat (front u 18 x) v = 0) ∧
    (∀ i ∈ active (T u) (offset a) q, stat (T u i) v = 0) ∧
    ∃ j c, 0 < v j c

theorem rank_limit (h : Corner u q a) :
    Budget q (36 + (active (T u) (offset a) q).card) := by
  by_contra hg
  let A : ((Fin 18 × Fin 2) ⊕ ↥(active (T u) (offset a) q)) → Point J :=
    Sum.elim (front u 18) (fun z => T u z.val)
  obtain ⟨v,hr,hm,hv,hz⟩ := direction q A (by
    rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_coe]
    unfold Budget at hg
    omega)
  exact h ⟨v,hr,hm,fun z => hv (.inl z),fun i hi => hv (.inr ⟨i,hi⟩),hz⟩

theorem corner_exists {p : Point J} (hp : Valid p) (hg : BandsOK u p a) :
    ∃ q, Valid q ∧ Refines q p ∧
      (∀ i, 0 < i → i ≤ 18 → ∀ c, massAt u q i c = massAt u p i c) ∧
      BandsOK u q a ∧ Corner u q a := by
  by_cases h : Corner u p a
  · exact ⟨p,hp,fun _ _ => id,fun _ _ _ _ => rfl,hg,h⟩
  unfold Corner at h
  obtain ⟨v,hv,hm,hs,he,j,c,hl⟩ := not_not.mp h
  obtain ⟨t,_,hok,hinc⟩ := move_line (pad_valid.mpr ⟨hp,to_walls hg⟩)
    (vel_refines hv he) (vel_mass (T u) hm) ⟨.inl j,c,hl⟩
  rw [←pad_vel] at hok hinc
  obtain ⟨hq,hg'⟩ := pad_valid.mp hok
  have hkeep : ∀ x, stat (front u 18 x) (p-t • v) = stat (front u 18 x) p := by
    intro x
    rw [stat_comm,stat_proj,stat_comm v,hs,mul_zero,sub_zero,stat_comm]
  obtain ⟨w,hw,hr,hfirst,hwg,hwv⟩ := corner_exists hq (from_walls hg')
  refine ⟨w,hw,hr.trans ?_,?_,hwg,hwv⟩
  · intro i b e
    simp [e,hv i b e]
  · intro i lo hi b
    exact (hfirst i lo hi b).trans (first_two u hp hq hkeep i lo hi b)
termination_by (live (pad (T u) (offset a) p)).card
decreasing_by rw [pad_vel]; exact hinc

#print axioms rank_limit
#print axioms corner_exists

end
end Ternary.Quad.Radii
