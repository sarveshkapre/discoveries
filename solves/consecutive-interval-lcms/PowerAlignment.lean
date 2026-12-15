import Mathlib

/-! Prime powers distinguish the two sides of a candidate collision. -/
namespace IntervalLCM
open Finset

def terms (n k : ℕ) := Ioc n (n+k)
def M (n k : ℕ) := (terms n k).lcm id

theorem bounds {n k y : ℕ} (hy : y ∈ terms n k) : n < y ∧ y ≤ n+k :=
  mem_Ioc.mp hy
theorem term_pos {n k y : ℕ} (hy : y ∈ terms n k) : 0 < y :=
  lt_of_le_of_lt (Nat.zero_le n) (bounds hy).1
theorem nonzero (n k : ℕ) : M n k ≠ 0 := by
  intro h
  obtain ⟨y,hy,he⟩ := (Finset.lcm_eq_zero_iff).mp h
  exact (term_pos hy).ne' he

theorem term_dvd {n k y : ℕ} (hy : y ∈ terms n k) : y ∣ M n k :=
  Finset.dvd_lcm hy

theorem locate {n k p e : ℕ} (hp : p.Prime) (he : 0 < e) (hd : p^e ∣ M n k) :
    ∃ x ∈ terms n k, p^e ∣ x := by
  have h := (hp.pow_dvd_iff_le_factorization (nonzero n k)).mp hd
  unfold M at h
  rw [Finset.factorization_lcm (s:=terms n k) (f:=id) (fun _ hy => (term_pos hy).ne') p] at h
  obtain ⟨x,hx,le⟩ := (Finset.le_sup_iff (α:=ℕ) he).mp h
  exact ⟨x,hx,(hp.pow_dvd_iff_le_factorization (term_pos hx).ne').mpr le⟩

def aligned (n k s t y : ℕ) : Prop := ∃ x ∈ terms n k, s*x = t*y
def width (n m k s t : ℕ) :=
  max (s*(n+k)-t*(m+1)) (t*(m+k)-s*(n+1))

theorem narrow {n m k s t x y q : ℕ} (hx : x ∈ terms n k) (hy : y ∈ terms m k)
    (dx : q ∣ x) (dy : q ∣ y) (big : width n m k s t < q) : s*x=t*y := by
  have u := dvd_trans dx (dvd_mul_left x s)
  have v := dvd_trans dy (dvd_mul_left y t)
  have hx' := bounds hx
  have hy' := bounds hy
  have l := Nat.mul_le_mul_left s (show n+1 ≤ x from hx'.1)
  have r := Nat.mul_le_mul_left s hx'.2
  have l' := Nat.mul_le_mul_left t (show m+1 ≤ y from hy'.1)
  have r' := Nat.mul_le_mul_left t hy'.2
  unfold width at big
  rcases lt_trichotomy (s*x) (t*y) with h|h|h
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub v u)
    omega
  · exact h
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub u v)
    omega

theorem force {n m k s t y p e : ℕ} (eq : M n k = M m k) (hy : y ∈ terms m k)
    (hp : p.Prime) (he : 0 < e) (dy : p^e ∣ y)
    (big : width n m k s t < p^e) : aligned n k s t y := by
  have hd := dvd_trans dy (term_dvd hy)
  rw [← eq] at hd
  obtain ⟨x,hx,dx⟩ := locate hp he hd
  exact ⟨x,hx,narrow hx hy dx dy big⟩

theorem unaligned_smooth {n m k s t y : ℕ} (eq : M n k = M m k)
    (hy : y ∈ terms m k) (ha : ¬aligned n k s t y) :
    y ∣ M 0 (width n m k s t) := by
  apply (Nat.factorization_le_iff_dvd (term_pos hy).ne' (nonzero _ _)).mp
  intro p
  by_cases hp : p.Prime
  · by_cases he : 0 < y.factorization p
    · have hd : p^(y.factorization p) ∣ y :=
        (hp.pow_dvd_iff_le_factorization (term_pos hy).ne').mpr le_rfl
      have h := le_of_not_gt fun hq => ha (force eq hy hp he hd hq)
      apply (hp.pow_dvd_iff_le_factorization (nonzero 0 _)).mp
      apply term_dvd
      exact mem_Ioc.mpr ⟨pow_pos hp.pos _,by simpa using h⟩
    · omega
  · rw [Nat.factorization_eq_zero_of_not_prime y hp]
    exact Nat.zero_le _

theorem aligned_multiple {n k s t y : ℕ} (hc : s.Coprime t)
    (ha : aligned n k s t y) : s ∣ y := by
  obtain ⟨x,_,h⟩ := ha
  exact hc.dvd_of_dvd_mul_left ⟨x,h.symm⟩

end IntervalLCM
#print axioms IntervalLCM.locate
#print axioms IntervalLCM.force
#print axioms IntervalLCM.unaligned_smooth
