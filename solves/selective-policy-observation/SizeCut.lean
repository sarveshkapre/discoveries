import Mathlib

namespace Rectangle

def target (n m : ℕ) := if n.Coprime m then n*m - 1 else n*m
def price (n m x y : ℕ) :=
  min (min (x*m + y*n) ((n-x)*m + (m-y)*n)) (min (n*m) (m*n))

theorem price_bound {n m x y : ℕ} (hx : 0 < x) (hxn : x < n)
    (_hy : 0 < y) (hym : y < m) :
    price n m x y ≤ target n m := by
  unfold price target
  split_ifs with h
  · have hp : x*m + y*n ≠ n*m := by
      intro he
      have hd : n ∣ x*m := (Nat.dvd_add_iff_left (Nat.dvd_mul_left n y)).mpr
        (he ▸ Nat.dvd_mul_right n m)
      have dl := Nat.le_of_dvd hx (h.dvd_of_dvd_mul_right hd)
      omega
    have a := Nat.mul_le_mul_right m hxn.le
    have b := Nat.mul_le_mul_right n hym.le
    rw [Nat.sub_mul,Nat.sub_mul,Nat.mul_comm m n]
    rw [Nat.mul_comm m n] at b
    omega
  · omega

/-- Choose proper row and column counts. For coprime dimensions the
red weight is one over half, and otherwise it is exactly half. -/
theorem choose_counts {n m : ℕ} (hn : 1 < n) (hm : 1 < m) :
    ∃ x y, 0 < x ∧ x < n ∧ 0 < y ∧ y < m ∧ price n m x y = target n m := by
  have hn' : 0 < n := by omega
  have hm' : 0 < m := by omega
  have pos := Nat.mul_pos hn' hm'
  by_cases h : n.Coprime m
  · obtain ⟨x,hxn,he⟩ := Nat.exists_mul_mod_eq_one_of_coprime h.symm hn
    let z := m*x/n
    have eq : 1 + n*z = m*x := by
      have a := Nat.mod_add_div (m*x) n
      rwa [he] at a
    have hx : 0 < x := by
      by_contra! en
      have ez : x = 0 := by omega
      simp [ez] at eq
    have zpos : 0 < z := by
      have a := Nat.mul_le_mul_left m (show 1 ≤ x from hx)
      have b : m ≤ m*x := by simpa using a
      by_contra! en
      have ez : z = 0 := Nat.eq_zero_of_le_zero en
      rw [ez,mul_zero] at eq
      omega
    have zm : z < m :=
      (Nat.div_lt_iff_lt_mul hn').mpr (Nat.mul_lt_mul_of_pos_left hxn hm')
    refine ⟨x,m-z,hx,hxn,by omega,by omega,?_⟩
    have le1 := Nat.mul_le_mul_right m hxn.le
    have le2 := Nat.mul_le_mul_right n zm.le
    unfold price target
    rw [ite_eq_left h,Nat.sub_sub_self zm.le,Nat.sub_mul,Nat.sub_mul,
      Nat.mul_comm m n,Nat.mul_comm x m,Nat.mul_comm z n]
    rw [Nat.mul_comm x m] at le1
    rw [Nat.mul_comm z n,Nat.mul_comm m n] at le2
    omega
  · let g := n.gcd m
    have gp : 0 < g := Nat.gcd_pos_of_pos_left m hn'
    have gt : 1 < g := by
      have hg : g ≠ 1 := h
      omega
    let x := n/g
    let z := m/g
    have a : g ∣ n := Nat.gcd_dvd_left n m
    have d : g ∣ m := Nat.gcd_dvd_right n m
    have hx : 0 < x := Nat.div_pos (Nat.le_of_dvd hn' a) gp
    have hxn : x < n := Nat.div_lt_self hn' gt
    have hz : 0 < z := Nat.div_pos (Nat.le_of_dvd hm' d) gp
    have hzm : z < m := Nat.div_lt_self hm' gt
    have eq : x*m = z*n := by
      have an : g*x = n := Nat.mul_div_cancel' a
      have dm : g*z = m := Nat.mul_div_cancel' d
      calc
        x*m = x*(g*z) := by rw [dm]
        _ = z*(g*x) := by ring
        _ = z*n := by rw [an]
    refine ⟨x,m-z,hx,hxn,by omega,by omega,?_⟩
    have le1 := Nat.mul_le_mul_right m hxn.le
    unfold price target
    rw [ite_eq_right h,Nat.sub_sub_self hzm.le,Nat.sub_mul,Nat.sub_mul,Nat.mul_comm m n]
    omega

end Rectangle

#print axioms Rectangle.price_bound
#print axioms Rectangle.choose_counts
