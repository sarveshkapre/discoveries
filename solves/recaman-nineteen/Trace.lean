import Credit

namespace WitnessDescent.Reverse
open Finset
open scoped Classical
noncomputable section

variable {u : ℕ → ℤ} {N s t : ℕ} {g q : ℤ} {x : Query}

/-- Missing area needed from the part of the window still to the left. -/
def want (u : ℕ → ℤ) (s t : ℕ) : ℤ :=
  ∑ i ∈ Ico s (t+1), (u t - 1 - u i)

lemma want_eq {a : ℕ} (ha : a ≤ s) (hs : s ≤ t) (hw : Witness u a t) :
    want u s t = ∑ i ∈ Ico a s, (u i - u a) := by
  have hh := hw.2.2
  rw [← sum_Ico_consecutive _ ha hs] at hh
  rw [want,sum_Ico_succ_top hs,hw.2.1]
  simp only [add_sub_cancel_right]
  have eq : ∑ i ∈ Ico s t, (u a - u i) = -∑ i ∈ Ico s t, (u i-u a) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun _ _ => by omega
  rw [eq]
  omega

lemma want_zero (hs : s < t) (hz : u t - 1 - u s = 0) (hr : want u s t = 0) :
    Witness u s t := by
  refine ⟨hs,by omega,?_⟩
  rw [want,sum_Ico_succ_top hs.le,show u t - 1 = u s by omega] at hr
  have eq : ∑ i ∈ Ico s t, (u s - u i) = -∑ i ∈ Ico s t, (u i-u s) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun _ _ => by omega
  rw [eq] at hr
  omega

structure Pending (u : ℕ → ℤ) (s t : ℕ) (x : Query) : Prop where
  upstep : u (t+1) = u t + 1
  left : ∀ a, Witness u a t → a < s
  offset : x.z = u t - 1 - u s
  area : x.r = want u s t

def Fits (u : ℕ → ℤ) (s t : ℕ) : Option Query → Prop
  | none => lossAt u t = 0
  | some x => Pending u s t x

lemma shift_fits (h : s+1 ≤ t) (c : Cell) (hc : Fits u (s+1) t c.live) :
    Fits u s t (shift (u (s+1)-u s) c).live := by
  unfold shift
  cases he : c.live with
  | none => rw [he] at hc ⊢; exact hc
  | some x =>
    rw [he] at hc
    change Pending u (s+1) t x at hc
    have hz : x.z + (u (s+1) - u s) = u t - 1 - u s := by rw [hc.offset]; omega
    have hr : x.r + (x.z + (u (s+1)-u s)) = want u s t := by
      rw [hc.area,hz,want,want,front _ (show s < t+1 by omega),add_comm]
    dsimp only
    split
    · rename_i hh
      simp only [Bool.and_eq_true,beq_iff_eq] at hh
      have hw := want_zero (u := u) (s := s) (t := t) h (by omega) (by omega)
      have hup : Rise u t := ⟨hc.upstep,s,hw⟩
      simp [Fits,lossAt,hup]
    · rename_i hn
      simp only [Bool.and_eq_true,beq_iff_eq] at hn
      refine ⟨hc.upstep, ?_,hz,hr⟩
      intro a hw
      have := hc.left a hw
      by_contra hna
      have he' : a=s := by omega
      subst a
      have hz' := hw.2.1
      have hr' := want_eq le_rfl (by omega : s ≤ t) hw
      simp only [Ico_self,sum_empty] at hr'
      exact hn ⟨by omega, by omega⟩

end
end WitnessDescent.Reverse
