import Triples
namespace NestedCut.Four
open MeasureTheory
noncomputable section
set_option maxHeartbeats 1500000

namespace SDP
open Finset

variable {α : Type} [DecidableEq α]


namespace Node
variable (a b c : Node α)
lemma mix_sum : a.mixNum b ≤ a.hit b + b.hit a := min_le_left _ _
lemma hit_bound : a.mixNum b ≤ a.hit b + 1 :=
  (a.mix_sum b).trans (Nat.add_le_add_left (b.hit_le a) _)

lemma total : a.mixNum b + b.mixNum c + c.mixNum a ≤
    3 + (a.ov b + b.ov c + c.ov a) := by
  have h1 := a.shared b c
  have h2 := b.shared c a
  have h3 := c.shared a b
  have := a.mix_sum b
  have := b.mix_sum c
  have := c.mix_sum a
  omega

lemma around : a.mixNum b + b.mixNum c + c.mixNum a ≤ 4 := by
  have h1 := a.shared b c
  have h2 := b.shared c a
  have h3 := c.shared a b
  have h4 := a.mix_sum b
  have h5 := b.mix_sum c
  have h6 := c.mix_sum a
  have h7 := a.cap b
  have h8 := b.cap c
  have h9 := c.cap a
  have := a.hit_le b
  have := b.hit_le a
  have := c.hit_le b
  have := b.hit_le c
  have := a.hit_le c
  have := c.hit_le a
  omega

lemma same_mid_mix (h : a.mid = c.mid) : a.mixNum b ≤ c.mixNum b + 1 := by
  have ha : a.hit b = c.hit b := by simp [hit,h]
  have := a.hit_bound b
  have := c.hit_mix b
  omega

lemma same_ends_mix (h : a.ov c = 2) : a.mixNum b ≤ c.mixNum b + 1 := by
  have ha : b.hit a = b.hit c := by simp [hit,(a.ov_two c).mp h]
  have := b.hit_bound a
  have := b.hit_mix c
  rw [mix_comm a b, mix_comm c b]
  omega

lemma path_aux :
    a.mixNum b ≤ a.mixNum c + c.mixNum b + 1 ∨ a.ov c + c.ov b ≤ 2 := by
  have h1 : a.ov c = 2 → a.mixNum b ≤ c.mixNum b + 1 := a.same_ends_mix b c
  have h2 : b.ov c = 2 → b.mixNum a ≤ c.mixNum a + 1 := b.same_ends_mix a c
  rw [mix_comm b a, mix_comm c a, ov_comm b c] at h2
  have := a.ov_le c
  have := c.ov_le b
  omega

lemma mix_exact (h : a ≠ b) :
    a.hit b + b.hit a = a.mixNum b + (if a.supp = b.supp then 1 else 0) := by
  by_cases he : a.supp = b.supp
  · obtain ⟨hx,hy,hz⟩ := a.same_diff b he (fun hm => h (a.same b he hm))
    simp [he,mixNum,hx,hy,hz]
  · have h1 := a.hit_le b
    have h2 := b.hit_le a
    have h3 := a.ov_le b
    have h4 := a.hit_mix b
    have h5 := b.hit_mix a
    rw [mix_comm b a] at h5
    have h6 : a.hit b + b.hit a = 2 → 1 ≤ a.ov b → False :=
      fun x y => he (a.supp_of_hits b x y)
    rw [if_neg he]
    have h7 : a.hit b + b.hit a ≠ 2 ∨ a.ov b = 0 := by
      by_cases hq : a.hit b + b.hit a = 2
      · have hq' := h6 hq
        exact Or.inr (Nat.eq_zero_of_not_pos hq')
      · exact Or.inl hq
    unfold mixNum at *
    rcases h7 with h7 | h7 <;> omega
end Node

end SDP

end
end NestedCut.Four
