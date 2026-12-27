import ShiftMixed

/-! The projected jumps on univariate row weights. -/
namespace Shift
open Finset
variable {a b d k m n p : ℕ} {f g : Obs} {w : Word}

def once (m : ℕ) (q : Weight) : Weight := fun r =>
  oddI r*q r + eps r*q (r+1) + (eps m-eps r)*q (r+2)

def twice (m : ℕ) (q : Weight) : Weight := fun r =>
  (r:ℤ)*q r + q (r+1) + 2*eps m*oddI r*q (r+2) +
  2*eps r*(eps m-eps r)*q (r+3) +
  ((eps m-eps r)^2-4*((m:ℤ)-r))*q (r+4)

theorem pair_add (m : ℕ) (f g : Obs) (w : Word) :
    pair m (f+g) w = pair m f w + pair m g w := by
  simp [pair,mul_add,sum_add_distrib]

theorem projection_one (h : Good w) (s : Small m w) (q : Weight) :
    jump m (obs q) w = once m q w.length := by
  rw [jump,adv_val h (s.weaken (by omega)), pair_val h s, once]
  simp only [obs,signW,sign_inc h, cross_below (s.weaken (show m≤2*m by omega)),
    List.length_cons,mul_one]

theorem projection_two (h : Good w) (s : Small m w) (q : Weight) :
    jump m (jump m (obs q)) w = twice m q w.length := by
  have eq : jump m (obs q) = adv (2*m+1) (obs q) + headAt (2*m) (obs q) +
      pair m (obs q) := rfl
  rw [jump,eq, adv_add,adv_add, pair_add,pair_add,Pi.add_apply,Pi.add_apply,
    Pi.add_apply,Pi.add_apply,head_apply,(obs_alt q).kill,
    adv_adv_val h (s.weaken (by omega)), adv_one h s, one_adv h s,
    pair_prefix m (obs_alt q), pair_one h s, pair_pair h s,
    pairs_adv h s, adv_pairs h s]
  unfold twice
  have he : 1-eps w.length=2*oddI w.length := by rw [ep_odd]; ring
  linear_combination 2*q (w.length+2) * odd_ep w.length +
    q (w.length+2) * he

theorem pair_mod (m : ℕ) (h : ∀ t, f t ≡ g t [ZMOD (p:ℤ)]) :
    pair m f w ≡ pair m g w [ZMOD (p:ℤ)] := by
  rw [Int.modEq_iff_dvd, pair,pair, ← sum_sub_distrib]
  apply Finset.dvd_sum
  intro i _
  exact Int.modEq_iff_dvd.mp ((h _).mul_left _)

theorem bound (w : Word) : ∃ d, Small d w := by
  induction w with
  | nil => exact ⟨0,small_nil⟩
  | cons b w ih =>
    obtain ⟨d,hd⟩ := ih
    exact ⟨d+b+1,small_cons.mpr ⟨by omega,hd.weaken (by omega)⟩⟩

theorem jump_mod (m : ℕ) (h : ∀ t, f t ≡ g t [ZMOD (p:ℤ)]) :
    jump m f w ≡ jump m g w [ZMOD (p:ℤ)] := by
  obtain ⟨d,hd⟩ := bound w
  exact ((adv_mod hd (d:=2*m+1) (fun t _ => h t)).add (h _)).add (pair_mod m h)

theorem double_jump (hp : (2*m+1).Prime) (h : Alt f) (w : Word) :
    walk (2*m+1+(2*m+1)) f w ≡ jump m (jump m f) w [ZMOD ((2*m+1:ℕ):ℤ)] := by
  rw [walk_add]
  exact (prime_jump hp (h.walk _) w).trans (jump_mod m (prime_jump hp h))

theorem projected_once (hp : (2*m+1).Prime) (q : Weight) (h : Good w) (s : Small m w) :
    walk (2*m+1) (obs q) w ≡ once m q w.length [ZMOD ((2*m+1:ℕ):ℤ)] := by
  rw [← projection_one h s q]
  exact prime_jump hp (obs_alt q) w

theorem projected_twice (hp : (2*m+1).Prime) (q : Weight) (h : Good w) (s : Small m w) :
    walk (2*m+1+(2*m+1)) (obs q) w ≡ twice m q w.length [ZMOD ((2*m+1:ℕ):ℤ)] := by
  rw [← projection_two h s q]
  exact double_jump hp (obs_alt q) w

#print axioms projected_once
#print axioms projected_twice
end Shift
