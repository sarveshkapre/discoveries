module

public import ShiftWord

@[expose] public section

/-! Detecting coefficients at a largest letter, without a quotient construction. -/
namespace Shift
open Finset
variable {a b d k m n p : ℕ} {f g : Obs} {w : Word}

theorem Alt.repeated (h : Alt f) (mem : a ∈ w) : f (a::w) = 0 := by
  induction w generalizing f with
  | nil => simp at mem
  | cons b w ih =>
    rcases List.mem_cons.mp mem with rfl | hh
    · exact h.kill a w
    · rw [h.swap a b]
      exact neg_eq_zero.mpr (ih (h.pre b) hh)

def lower (a : ℕ) (f : Obs) : Obs
  | [] => 0
  | b::w => (if b=a+1 then f (a::w) else 0) + lower a (headAt b f) w

theorem lower_neg (a : ℕ) (f : Obs) : lower a (-f) = -(lower a f) := by
  funext w
  induction w generalizing f with
  | nil => simp [lower]
  | cons b w ih =>
    rw [lower,show headAt b (-f) = -headAt b f from rfl,ih]
    simp only [Pi.neg_apply, lower]
    split <;> ring

theorem Alt.lowering (h : Alt f) (m : ℕ) : Alt (lower m f) := by
  intro t a b u
  induction t generalizing f with
  | nil =>
    have e : headAt b (headAt a f) = - headAt a (headAt b f) :=
      funext (h.swap a b)
    simp only [List.nil_append, lower, head_apply]
    rw [e, lower_neg, Pi.neg_apply, h.swap m b, h.swap m a]
    split_ifs <;> ring
  | cons i w ih =>
    have he := h (m::w) a b u
    simp only [List.cons_append] at he
    simp only [List.cons_append,lower]
    rw [he, ih (h.pre i)]
    split <;> ring

theorem lower_zero (h : Small (m+1) w) (f : Obs) : lower m f w = 0 := by
  induction w generalizing f with
  | nil => rfl
  | cons a w ih =>
    obtain ⟨ha,hw⟩ := small_cons.mp h
    rw [lower, if_neg (Nat.ne_of_lt ha), ih hw, zero_add]

theorem lower_then_adv (h : Alt f) (hs : Small (m+1) w) :
    adv 1 (lower m f) w = if m ∈ w then f w else 0 := by
  induction w generalizing f with
  | nil => simp [adv]
  | cons a w ih =>
    obtain ⟨ha,hw⟩ := small_cons.mp hs
    have ee : headAt a (lower m f) = lower m (headAt a f) := by
      funext v
      rw [head_apply,lower,if_neg (Nat.ne_of_lt ha), zero_add]
    rw [adv, ee, lower, lower_zero hw, ih (h.pre a) hw, head_apply]
    by_cases e : m=a
    · subst a
      by_cases b : m ∈ w
      · simp [b, h.repeated b]
      · simp [b]
    · simp [e,Ne.symm e]

def comm (f : Obs) : Obs := up f - endAt 0 f

theorem Alt.comm (h : Alt f) : Alt (Shift.comm f) := h.step.minus (h.post 0)

theorem peel (h : Alt f) (hzero : ∀ v, Small m v → f v = 0) (hs : Small (m+1) w) :
    (f - comm (lower m f)) w = 0 := by
  have top : Small (m+1) (0::w) := small_cons.mpr ⟨Nat.zero_lt_succ _,hs⟩
  have bot : Small (m+1) (w++[0]) := by
    intro i hi
    rcases List.mem_append.mp hi with h'|h'
    · exact hs i h'
    · simp at h'
      omega
  simp only [comm, Pi.sub_apply,up,end_apply,lower_zero top,lower_zero bot,lower_then_adv h hs]
  split
  · ring
  · next hmem =>
    have hvs : Small m w := by
      intro i hi
      have := hs i hi
      have : i ≠ m := by intro e; apply hmem; rwa [← e]
      omega
    rw [hzero _ hvs]
    ring

theorem adv_mod (hs : Small m w) (e : ∀ t, Small (m+d) t → f t ≡ g t [ZMOD (p:ℤ)]) :
    adv d f w ≡ adv d g w [ZMOD (p:ℤ)] := by
  induction w generalizing f g with
  | nil => exact Int.ModEq.refl 0
  | cons a w ih =>
    obtain ⟨ha,hw⟩ := small_cons.mp hs
    rw [adv,adv]
    exact (e _ (small_cons.mpr ⟨by omega,hw.weaken (by omega)⟩)).add
      (ih hw (fun t h => e (a::t) (small_cons.mpr ⟨by omega,h⟩)))

theorem walk_mod (hs : Small m w) (e : ∀ t, Small (m+n) t → f t ≡ g t [ZMOD (p:ℤ)]) :
    walk n f w ≡ walk n g w [ZMOD (p:ℤ)] := by
  induction n generalizing m w with
  | zero => exact e w hs
  | succ n ih =>
    have he : ∀ t, Small (m+1) t → walk n f t ≡ walk n g t [ZMOD (p:ℤ)] :=
      fun t ht => ih ht (by rw [show m+1+n=m+(n+1) by omega]; exact e)
    rw [walk,walk,up,up]
    exact (he _ (small_cons.mpr ⟨Nat.zero_lt_succ m,hs.weaken (by omega)⟩)).add
      (adv_mod hs he)

end Shift
