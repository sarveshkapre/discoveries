import Multiplicity

namespace BoundedGreedy

theorem packing_bound {k G h : ℕ} (w : VectorN k) (hw : Good G h w) :
    (h/k+1)^k ≤ (h * last w + 1)*G := by
  classical
  let I := Fin k → Fin (h/k+1)
  let a (f : I) : VectorN k := fun i => (f i).val
  have hc (f : I) : wt (a f) ≤ h := by
    calc
      _ ≤ ∑ _ : Fin k, h/k := Finset.sum_le_sum (fun i _ => Nat.le_of_lt_succ (f i).isLt)
      _ = k*(h/k) := by simp
      _ ≤ h := Nat.mul_div_le h k
  let β := Fin (h * last w + 1)
  let enc (f : I) : β :=
    ⟨val w (a f), Nat.lt_succ_of_le ((val_le w _).trans (Nat.mul_le_mul_right _ (hc f)))⟩
  have hf (n : β) : Fintype.card {f : I // enc f=n} ≤ G := by
    by_contra! he
    obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin (G+1)) ≤ Fintype.card {f : I // enc f=n} by
        rw [Fintype.card_fin]
        exact he)
    apply hw
    refine ⟨fun r => a (j r).val, ?_, fun r => hc _, ?_⟩
    · intro r t H
      apply j.injective
      apply Subtype.ext
      funext i
      exact Fin.ext (congrFun H i)
    · intro r t
      exact congrArg Fin.val ((j r).property.trans (j t).property.symm)
  have hcard : Fintype.card I ≤ Fintype.card β * G := by
    rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv enc),Fintype.card_sigma]
    calc
      _ ≤ ∑ _ : β, G := Finset.sum_le_sum (fun n _ => hf n)
      _ = _ := by simp
  simpa only [I,β,Fintype.card_fun,Fintype.card_fin] using hcard

def factor (G k : ℕ) : ℕ := 2*(k+1)^(k+1)*G
def cap (G k : ℕ) : ℕ := factor G k * 2^k

theorem gamma_lower {G h : ℕ} (hG : 1 ≤ G) (hh : 1 ≤ h) (k : ℕ) :
    h^k ≤ factor G k * gamma G h (k+1) := by
  let m := k+1
  let x := gamma G h (k+1)
  have hm : 0 < m := by dsimp [m]; omega
  have hx : 1 ≤ x := Nat.lt_of_le_of_lt (Nat.zero_le _) (gamma_valid hG hh k).1
  have hpack : (h/m+1)^m ≤ (h*x+1)*G := packing_bound _ (prefix_good hG hh (k+1))
  have hdiv : h ≤ m*(h/m+1) := by
    have hrem := Nat.mod_lt h hm
    have hsplit := Nat.mod_add_div h m
    rw [Nat.mul_add,mul_one]
    omega
  have h1 : 1 ≤ h*x := Nat.mul_pos hh hx
  have hmul : h*h^k ≤ h*((2*m^m*G)*x) := calc
    _ = h^m := by simp [m,pow_succ']
    _ ≤ (m*(h/m+1))^m := Nat.pow_le_pow_left hdiv m
    _ = m^m*(h/m+1)^m := by rw [mul_pow]
    _ ≤ m^m*((h*x+1)*G) := Nat.mul_le_mul_left _ hpack
    _ ≤ m^m*((h*x+h*x)*G) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left hmul hh

theorem h_last_upper {G h : ℕ} (hG : 1 ≤ G) (hh : 1 ≤ h) (k : ℕ) :
    h * last (weights G h k) ≤ 2^k * h^k := by
  change h * gamma G h k ≤ _
  rw [← mul_pow]
  cases k with
  | zero => simp
  | succ k =>
    rw [pow_succ']
    exact Nat.mul_le_mul (by omega) ((gamma_upper hG hh k).trans (Nat.pow_le_pow_left (by omega) k))

theorem capped {G h k x : ℕ} (hG : 1 ≤ G) (hh : 1 ≤ h) (hc : h^k ≤ factor G k*x) :
    ¬ Good G h (push x (weights G h k)) ↔
      ∃ (s : Fin (G+1) → Fin (cap G k + 1)) (a : Fin (G+1) → VectorN k),
        Clash h (weights G h k) x (fun r => (s r).val) a := by
  constructor
  · intro hb
    obtain ⟨s,a,hsa,hs⟩ := normalize hb
    have hlt (r) : s r ≤ cap G k := by
      have hp := Nat.pow_pos (n:=k) hh
      apply Nat.le_of_mul_le_mul_right _ hp
      calc
        _ ≤ s r * (factor G k*x) := Nat.mul_le_mul_left _ hc
        _ = factor G k * (s r*x) := by ring
        _ ≤ factor G k * (2^k*h^k) := Nat.mul_le_mul_left _ ((hs r).trans (h_last_upper hG hh k))
        _ = _ := by simp [cap,mul_assoc]
    exact ⟨fun r => ⟨s r,Nat.lt_succ_of_le (hlt r)⟩,a,hsa⟩
  · rintro ⟨s,a,H⟩
    exact H.bad

end BoundedGreedy

#print axioms BoundedGreedy.gamma_lower
#print axioms BoundedGreedy.capped
