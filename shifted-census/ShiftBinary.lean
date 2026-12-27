module

public import ShiftLayer

@[expose] public section

/-! A short binary readout of row parity. This part of the argument
does not require the odd-prime pair terms or moment induction. -/
namespace Shift
open Finset
variable {a b d k m n p : ℕ} {f g : Obs} {w : Word}
variable {u v : Word} {q r : Weight}

theorem twice_adv_binary (d : ℕ) (f : Obs) (w : Word) :
    adv d (adv d f) w ≡ adv (d+d) f w [ZMOD 2] := by
  induction w generalizing f with
  | nil => simp [adv]
  | cons a w ih =>
    have e : headAt a (adv d f) = headAt (a+d) f + adv d (headAt a f) := by
      funext t
      rw [head_apply,adv]
      rfl
    have z := ih (headAt a f)
    rw [adv,e,adv_add,Pi.add_apply,adv,adv,Nat.add_assoc]
    unfold Int.ModEq at *
    omega

def binary (d : ℕ) (f : Obs) := headAt (d-1) f + adv d f

theorem binary_two (hd : 0<d) (h : Alt f) (w : Word) :
    binary d (binary d f) w ≡ binary (d+d) f w [ZMOD 2] := by
  unfold binary
  rw [Pi.add_apply,head_apply, Pi.add_apply,head_apply,h.kill,adv,adv_add,
    Pi.add_apply,Pi.add_apply, head_apply,show d-1+d=d+d-1 by omega]
  have z := twice_adv_binary d f w
  unfold Int.ModEq at *
  omega

theorem binary_mod (d : ℕ) (h : ∀ t, f t ≡ g t [ZMOD 2]) (w : Word) :
    binary d f w ≡ binary d g w [ZMOD 2] := by
  obtain ⟨b,hb⟩ := bound w
  exact (h _).add (adv_mod (p:=2) (d:=d) hb (fun t _ => h t))

theorem dyadic (k : ℕ) (h : Alt f) (w : Word) :
    walk (2^k) f w ≡ binary (2^k) f w [ZMOD 2] := by
  induction k generalizing f w with
  | zero => exact Int.ModEq.refl _
  | succ k ih =>
    rw [pow_succ, Nat.mul_two,walk_add]
    exact (ih (h.walk _) _).trans
      ((binary_mod _ (ih h) _).trans (binary_two (Nat.pow_pos (by decide)) h w))

theorem parity_layer (k : ℕ) (g : Good w) (s : Small (2^k-1) w) :
    (census w (2^k):ℤ) ≡ oddI w.length + 1 [ZMOD 2] := by
  have c := dyadic k (obs_alt (fun _ => 1)) w
  rw [census_sum _ g,total_one,binary,Pi.add_apply,head_apply,
    adv_val g (s.weaken (Nat.sub_le _ _)),obs,signW,cross_below s,
    sign_inc g,ep_odd] at c
  unfold census
  unfold Int.ModEq at *
  omega

theorem dyadic_size (hm : 0<m) : ∃ k : ℕ, 2*m < 2^k ∧ 2^k ≤ 4*m := by
  have e : ∃ k : ℕ, 2*m < 2^k := ⟨2*m, Nat.lt_two_pow_self⟩
  refine ⟨Nat.find e, Nat.find_spec e, ?_⟩
  generalize hn : Nat.find e = j
  cases j with
  | zero => simp; omega
  | succ j =>
    have small : 2^j ≤ 2*m := by
      by_contra! z
      have := Nat.find_min' e z
      omega
    rw [pow_succ]
    omega

end Shift
