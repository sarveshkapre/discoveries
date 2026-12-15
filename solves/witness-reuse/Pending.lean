import Ledger

namespace WitnessDescent.Gate
open Finset
open scoped Classical
noncomputable section

variable {u : ℕ → ℤ} {N s t : ℕ} {M : ℕ → Prop} {x : Query}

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

structure Pending (u : ℕ → ℤ) (s t : ℕ) (x : Query) : Prop where
  upstep : u (t+1) = u t + 1
  left : ∀ a, Witness u a t → a < s
  offset : x.z = u t - 1 - u s
  area : x.r = want u s t
  spent : x.d = D u s t

def Fits (u : ℕ → ℤ) (s t : ℕ) : Option Query → Prop
  | none => True
  | some x => Pending u s t x

lemma shift_fits (h : s+1 ≤ t) (c : Cell) (hc : Fits u (s+1) t c.live) :
    Fits u s t (shift (u (s+1)-u s) c).live := by
  unfold shift
  cases he : c.live with
  | none => rw [he];trivial
  | some x =>
    rw [he] at hc
    change Pending u (s+1) t x at hc
    have hz : x.z + (u (s+1) - u s) = u t - 1 - u s := by rw [hc.offset]; omega
    have hr : x.r + (x.z + (u (s+1)-u s)) = want u s t := by
      rw [hc.area,hz,want,want,front _ (show s < t+1 by omega),add_comm]
    dsimp only
    split
    · trivial
    · rename_i hn
      simp only [Bool.and_eq_true,beq_iff_eq] at hn
      have hd : x.d + (if u (s+1) - u s = -1 then 1 else 0) = D u s t := by
        rw [hc.spent]
        unfold D
        rw [front _ (by omega : s < t)]
        unfold dropAt
        split_ifs <;> omega
      refine ⟨hc.upstep, ?_,hz,hr,hd⟩
      intro a hw
      have := hc.left a hw
      by_contra hna
      have he' : a=s := by omega
      subst a
      have hz' := hw.2.1
      have hr' := want_eq le_rfl (by omega : s ≤ t) hw
      simp only [Ico_self,sum_empty] at hr'
      exact hn ⟨by omega, by omega⟩

theorem necessary {w : Bool} (h : UnitWalk u N) (leg : Guard w u M t) (st : Strict u M N)
    (hs : s ≤ t) (ht : t < N) (hx : Pending u s t x) (yes : M t)
    {l : ℤ} (hl : l ≤ L u M (t+1) N) :
    possible w (credit u t N-l) x = true ∧ (s = 0 → free w ≤ credit u t N-l) := by
  have bal := (st t ht).1
  have eq : L u M t N = L u M (t+1) N := by
    unfold L
    rw [front _ ht,show lossAt u M t=0 by simp [lossAt,yes],zero_add]
  have ge : balance u M t + 1 ≤ credit u t N-l := by omega
  rcases leg yes with hi|⟨a,hw,cap⟩
  · have : free w ≤ credit u t N-l := by omega
    exact ⟨by simp [possible,this],fun _ => this⟩
  have ha := hx.left a hw
  refine ⟨?_,by omega⟩
  have hz : x.z = u a - u s := by rw [hx.offset,hw.2.1]; omega
  have hr := hx.area.trans (want_eq ha.le hs hw)
  let b := budget w (credit u t N-l) - x.d
  have hb : D u a s ≤ b := by
    have dd : D u a s + D u s t = D u a t := sum_Ico_consecutive _ ha.le hs
    have := mono_budget (w:=w) ge
    unfold b
    rw [hx.spent]
    omega
  obtain ⟨h₀,h₁,h₃,h₄⟩ := envelope h ha.le (by omega : s ≤ N)
  rw [← hz] at h₁ h₃ h₄
  rw [← hr] at h₃ h₄
  simp only [possible,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  refine Or.inr ⟨⟨⟨h₀.trans hb,sub_nonneg.mpr (h₁.trans hb)⟩,h₃.trans ?_⟩,h₄.trans ?_⟩
  · exact mul_le_mul (by linarith : 2*D u a s ≤ 2*b) hb h₀ (by unfold b at *; linarith)
  · have hy : D u a s - x.z ≤ b-x.z := by omega
    exact mul_le_mul (by linarith : 2*(D u a s-x.z) ≤ 2*(b-x.z)) hy (by omega)
      (by change 0 ≤ 2*(b-x.z); omega)
end
end WitnessDescent.Gate
