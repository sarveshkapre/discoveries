import Grid

/-!
Three consecutive choices occupying three of four residues and repeating
with stride four leave a single residue for nearby marks. The column
sums of three overlapping blocks make this impossible.
-/
open Finset
namespace SignedGreedy
variable {r : Rule} {a : ℕ → ℤ}

/-- Each column has the sum of the first three terms plus four times
its column number. Sum after weighting by the original coefficients. -/
theorem triple_sum (hs : r.total = 1) (i : ℕ)
    (shift : ∀ j ≤ r.h, a (i+j+3) = a (i+j)+4) :
    ∃ w : ℤ, r.old a i + r.old a (i+1) + r.old a (i+2) =
      a i+a (i+1)+a (i+2)+4*w := by
  let T := a i + a (i+1) + a (i+2)
  let f := fun j : ℕ => a (i+j)+a (i+1+j)+a (i+2+j)
  have col (j : ℕ) (hj : j ≤ r.h) : f j = T+4*j := by
    induction j with
    | zero => simp [f,T]
    | succ j ih =>
      specialize ih (by omega)
      unfold f at *
      rw [show i+j.succ = i+1+j by omega,
          show i+1+j.succ=i+2+j by omega, show i+2+j.succ=i+j+3 by omega,
          shift j (by omega)]
      omega
  have sum : r.old a i + r.old a (i+1) + r.old a (i+2) =
      (∑ j ∈ range r.h, r.c j * f j) + r.u*f r.h := by
    unfold Rule.old Rule.mark f
    simp only [mul_add,sum_add_distrib]
    ring
  have wt : (∑ j ∈ range r.h, r.c j * f j) =
      (∑ j ∈ range r.h,r.c j)*T+4*(∑ j ∈ range r.h,r.c j*j) := by
    rw [sum_mul,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    rw [col j (mem_range.mp hj).le]
    ring
  refine ⟨(∑ j ∈ range r.h,r.c j*j)+r.u*r.h,?_⟩
  rw [sum,wt,col r.h le_rfl]
  unfold Rule.total at hs
  change _ = T+4*_
  linear_combination T*hs

private theorem impossible {b c u v w p : ℤ}
    (hb : 0 < b) (hc : b < c) (ht : c < 4)
    (hu : u%4 ≠ 0 ∧ u%4 ≠ b ∧ u%4 ≠ c)
    (hv : v%4 ≠ 0 ∧ v%4 ≠ b ∧ v%4 ≠ c)
    (hw : w%4 ≠ 0 ∧ w%4 ≠ b ∧ w%4 ≠ c)
    (total : u+v+w=b+c+4*p) : False := by
  have only (x : ℤ) (e : x%4 ≠ 0 ∧ x%4 ≠ b ∧ x%4 ≠ c) :
      x%4+b+c=6 := by omega
  have h1 := only u hu
  have h2 := only v hv
  have h3 := only w hw
  clear hu hv hw
  omega

/-- If a choice can be shifted by four throughout a sufficiently long
interval, every nearby integer of this residue class is a choice. -/
private theorem realize {l m u : ℕ} {x : ℤ}
    (shift : ∀ j, l ≤ j → j ≤ u → a (j+3) = a j+4)
    (ex : (x-a m)%4=0)
    (left : (l:ℤ)+|x-a m| ≤ m)
    (right : (m:ℤ)+|x-a m| ≤ u) : ∃ j, a j=x := by
  have advance (d k : ℕ) (lo : l ≤ d) (hi : d+3*k ≤ u) :
      a (d+3*k) = a d + 4*k := by
    induction k with
    | zero => simp
    | succ k ih =>
      specialize ih (by omega)
      rw [show d+3*k.succ=d+3*k+3 by omega,shift _ (by omega) (by omega)]
      omega
  by_cases high : a m ≤ x
  · let k := ((x-a m)/4).toNat
    have eq : x-a m=4*(k:ℤ) := by unfold k; omega
    rw [abs_of_nonneg (sub_nonneg.mpr high)] at left right
    exact ⟨_,(advance m k (by omega) (by omega)).trans (by omega)⟩
  · let k := ((a m-x)/4).toNat
    have eq : a m-x=4*(k:ℤ) := by unfold k; omega
    rw [abs_of_neg (by omega : x-a m<0)] at left right
    have e := advance (m-3*k) k (by omega) (by omega)
    rw [show m-3*k+3*k=m by omega] at e
    exact ⟨m-3*k,by omega⟩

/-- A step-four periodic interval cannot contain all the marks of
three consecutive blocks in its interior. -/
theorem four_holes (g : Greedy r a) (hs : r.total = 1)
    {i l u : ℕ} (lo : l ≤ i) (hi : i+r.h ≤ u)
    (shift : ∀ j, l ≤ j → j ≤ u → a (j+3) = a j+4)
    (bd : ∀ k : ℕ, k ≤ 2 →
      (l:ℤ)+|r.old a (i+k)-a i|+6 ≤ i ∧
      (i:ℤ)+|r.old a (i+k)-a i|+6 ≤ u) : False := by
  have one := g.step i
  have two := g.step (i+1)
  have three := g.step (i+2)
  rw [show i+1+1=i+2 by omega] at two
  rw [show i+2+1=i+3 by omega] at three
  have endval := shift i lo (by omega)
  have miss (k : ℕ) (hk : k ≤ 2) : (r.old a (i+k)-a i)%4 ≠ 0 ∧
      (r.old a (i+k)-a i)%4 ≠ a (i+1)-a i ∧
      (r.old a (i+k)-a i)%4 ≠ a (i+2)-a i := by
    obtain ⟨left,right⟩ := bd k hk
    have side := abs_le.mp (le_refl |r.old a (i+k)-a i|)
    have aux (m : ℕ) (low : i ≤ m) (high : m ≤ i+2) :
        (r.old a (i+k)-a i)%4 ≠ a m-a i := by
      have := g.mono.monotone low
      have := g.mono.monotone high
      intro e
      obtain ⟨j,hj⟩ := realize (m := m) (x := r.old a (i+k)) shift
        (by omega) (by
          rw [add_comm,← le_sub_iff_add_le,abs_le];omega) (by
          rw [add_comm,← le_sub_iff_add_le,abs_le];omega)
      exact avoids g _ _ hj.symm
    exact ⟨by simpa using aux i le_rfl (by omega),
      aux (i+1) (by omega) (by omega), aux (i+2) (by omega) le_rfl⟩
  obtain ⟨w,eq⟩ := triple_sum (a := a) hs i (fun j h => shift _ (by omega) (by omega))
  exact impossible (p := w) (by omega) (by omega) (by omega)
    (miss 0 (by omega)) (miss 1 (by omega)) (miss 2 (by omega)) (by simp only [Nat.add_zero]; omega)

end SignedGreedy
