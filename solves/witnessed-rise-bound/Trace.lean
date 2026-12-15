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

theorem necessary (h : UnitWalk u N) (st : Strict q u N) (hq : 0 ≤ q)
    (hs : s ≤ t) (ht : t < N) (hx : Pending u s t x)
    {l : ℤ} (hl : l ≤ L u (t+1) N) (hyes : Rise u t) :
    possible q (credit q u s N) l x = true := by
  obtain ⟨a,hw⟩ := hyes.2
  have ha := hx.left a hw
  have hz : x.z = u a - u s := by rw [hx.offset,hw.2.1]; omega
  have hr := hx.area.trans (want_eq ha.le hs hw)
  have h1 := st a (by omega)
  have h2 := mul_le_mul_of_nonneg_left (hl.trans (lmono (by omega : a ≤ t+1) ht)) hq
  let b := credit q u s N - q*(x.z+l) - 1
  have hb : D u a s ≤ b := by
    have dd : D u a s + D u s N = D u a N := sum_Ico_consecutive _ ha.le (by omega)
    unfold b credit
    unfold credit at h1
    rw [hz]
    have aux : q*l + 1 ≤ q*(u N-u a) - D u a N := by omega
    linarith
  obtain ⟨h₀,h₁,h₃,h₄⟩ := envelope h ha.le (by omega : s ≤ N)
  rw [← hz] at h₁ h₃ h₄
  rw [← hr] at h₃ h₄
  simp only [possible,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨⟨h₀.trans hb,sub_nonneg.mpr (h₁.trans hb)⟩,h₃.trans ?_⟩,h₄.trans ?_⟩
  · exact mul_le_mul (by linarith : 2*D u a s ≤ 2*b) hb h₀ (by unfold b at *; linarith)
  · have hy : D u a s - x.z ≤ b-x.z := by omega
    exact mul_le_mul (by linarith : 2*(D u a s-x.z) ≤ 2*(b-x.z)) hy (by omega)
      (by change 0 ≤ 2*(b-x.z); omega)
end
end WitnessDescent.Reverse
