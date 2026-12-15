import Shapes

namespace WitnessDescent.Gate.Tight
open Finset
open scoped Classical
noncomputable section
variable {u : ℕ → ℤ} {N a s t r : ℕ} {M : ℕ → Prop} {cs : List Cell} {w : List Bool}

def Local (u : ℕ → ℤ) (M : ℕ → Prop) (N : ℕ) :=
  ∀ t < N, M t → ∃ a, Witness u a t ∧ D u a t ≤ 17

lemma fits_cap {x : Query} (h : UnitWalk u N) (hs : s ≤ t) (ht : t < N)
    (hx : Pending u s t x) (hw : Witness u a t) (cap : D u a t ≤ 17) :
    possible true 1 x = true := by
  have ha := hx.left a hw
  have hz : x.z = u a - u s := by rw [hx.offset,hw.2.1]; omega
  have hr := hx.area.trans (want_eq ha.le hs hw)
  let b := budget true 1 - x.d
  have hb : D u a s ≤ b := by
    have dd : D u a s + D u s t = D u a t := sum_Ico_consecutive _ ha.le hs
    have : D u a t ≤ budget true 1 := cap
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

variable {edge : Bool} {m : ℤ} {c : Cell}

lemma force (h : UnitWalk u N) (loc : Local u M N) (pre : edge = true → Safe u s)
    (hs : s ≤ t) (ht : t < N) (hf : Fits u s t c.live)
    (hm : m ≤ L u M (t+1) N) :
    stepMiss edge c m ≤ L u M t N := by
  have hl : L u M t N = lossAt u M t + L u M (t+1) N := front _ ht
  have pos : 0 ≤ lossAt u M t := by unfold lossAt;split <;> omega
  rw [hl]
  unfold stepMiss
  cases he : c.live with
  | none => dsimp only; omega
  | some x =>
    rw [he] at hf
    change Pending u s t x at hf
    dsimp only
    by_cases yes : M t
    · obtain ⟨a,hw,cap⟩ := loc t ht yes
      rw [fits_cap h hs ht hf hw cap,Bool.true_and]
      have ok : (!edge || (x.z < 0 && 0 ≤ x.r && (x.z < -1 || x.r == 0))) = true := by
        cases edge with
        | false => rfl
        | true =>
          have ha := hf.left a hw
          have safeA := pre rfl a ha
          unfold SafeAt at safeA
          dsimp only at safeA
          have hz : x.z = u a - u s := by rw [hf.offset,hw.2.1];omega
          have hr := hf.area.trans (want_eq ha.le hs hw)
          simp
          exact ⟨⟨by omega,by omega⟩,by omega⟩
      rw [if_pos ok]
      omega
    · rw [show lossAt u M t = 1 by simp [lossAt,hf.upstep,yes]]
      split <;> omega

lemma survives (h : UnitWalk u N) (loc : Local u M N) (pre : edge = true → Safe u s)
    (hg : Good u N s t cs) (hs : s ≤ t)
    (pos : ∀ i, t ≤ i → i < N → L u M i N < credit u i N) :
    ∃ k, scan edge cs = some k ∧ k ≤ L u M t N := by
  induction hg with
  | nil => exact ⟨0,rfl,by simp [L]⟩
  | @cons i c ds hi hc hf _ ih =>
    obtain ⟨m,eq,b⟩ := ih (by omega) (fun j hj => pos j (by omega))
    have good := force h loc pre hs hi hf b
    refine ⟨_,?_,good⟩
    rw [scan,eq]
    exact if_pos (by rw [hc];exact good.trans_lt (pos i le_rfl hi))

lemma terminal (h : UnitWalk u N) (loc : Local u M N) (pr : Safe u s)
    (hg : Good u N s s cs) (hs : s < N)
    (pos : ∀ i, s < i → i < N → L u M i N < credit u i N)
    (eq : L u M s N ≤ credit u s N) : ending cs = true := by
  cases hg with
  | nil => omega
  | @cons _ c ds hi hc hf rest =>
    obtain ⟨m,em,b⟩ := survives (edge:=true) h loc (fun _ => pr) rest (by omega) pos
    have val := force (edge:=true) h loc (fun _ => pr) le_rfl hi hf b
    rw [ending,em]
    exact decide_eq_true (by rw [hc]; exact val.trans eq)
end
end WitnessDescent.Gate.Tight
