import Locality
import Mathlib.Tactic.LinearCombination

open Finset
namespace SignedGreedy

variable {r : Rule} {a : ℕ → ℤ} {G : ℤ} {L n m : ℕ}

/-- Translate the initial h entries and the trial together. -/
theorem translate_mark (hs : r.total = 1) {i j : ℕ} {z : ℤ}
    (eq : ∀ k < r.h, a (j+k) = a (i+k) + z) (x : ℤ) :
    r.mark a j (x+z) = r.mark a i x + z := by
  have swap : (∑ k ∈ range r.h, r.c k*a (j+k)) =
      (∑ k ∈ range r.h, r.c k*a (i+k)) + (∑ k ∈ range r.h, r.c k)*z := by
    rw [sum_mul, ← sum_add_distrib]
    apply sum_congr rfl
    intro k hk
    rw [eq k (mem_range.mp hk), mul_add]
  unfold Rule.mark
  rw [swap]
  unfold Rule.total at hs
  linear_combination z * hs

/-- If two recent histories match up to translation then the first gap
is an admissible trial after the second history. Remote blocks and terms
cannot reach it, by the bounds defining L. -/
private theorem transfer (g : Greedy r a) (hs : r.total = 1)
    (hg : ∀ i, gap a i ≤ G) (hw : r.h ≤ L) (far : (r.weight+1)*r.h*G ≤ L)
    {z : ℤ} (eq : ∀ k ≤ L, a (m+k) = a (n+k) + z) :
    gap a (m+L) ≤ gap a (n+L) := by
  let x := a (n+L+1)
  have hx : a (m+L) < x + z := by have := eq L le_rfl; have := g.step (n+L); unfold x; omega
  have xpos : x+z-a (m+L) ≤ G := by
    have := eq L le_rfl; have := hg (n+L); unfold gap at this; unfold x; omega
  have hh := r.width
  have ok := g.ok (n+L)
  have new := ok.2 (by omega)
  have tr : r.mark a (m+L+1-r.h) (x+z) = r.mark a (n+L+1-r.h) x + z := by
    apply translate_mark hs
    intro k hk
    rw [show m+L+1-r.h+k = m+(L+1-r.h+k) by omega,
        show n+L+1-r.h+k = n+(L+1-r.h+k) by omega]
    exact eq _ (by omega)
  have localErr (i : ℕ) (y : ℤ) (hy : a (i+r.h-1) < y)
      (step : y-a (i+r.h-1) ≤ G) :
      |r.mark a i y - y| ≤ (L : ℤ) := by
    have span := upper_span (a := a) (n := i+(r.h-1)) (fun j _ => hg j) i (r.h-1) le_rfl
    rw [Int.natCast_sub (by omega : 1 ≤ r.h), Nat.cast_one,
        show i+(r.h-1) = i+r.h-1 by omega] at span
    have err := Rule.deviation g i y (by
      have := g.mono.monotone (show i ≤ i+r.h-1 by omega); omega)
      (fun j hj => (g.mono.monotone (by omega : i+j ≤ i+r.h-1)).trans hy.le)
    rw [hs, one_mul] at err
    apply err.trans
    have h := Int.mul_le_mul_of_nonneg_left (by linarith : y-a i ≤ (r.h : ℤ)*G)
      r.weight_pos.le
    have p := hg 0; have := g.step 0; unfold gap at p
    have := Int.mul_nonneg (Int.natCast_nonneg r.h) (show 0 ≤ G by omega)
    linarith
  have works : r.Allowed a (m+L) (x+z) := by
    constructor
    · intro i hi hit
      by_cases before : i < m
      · unfold Rule.old at hit
        have bound := g.rise (show i ≤ m+L by omega)
        have span := upper_span (a := a) (n := i+r.h) (fun j _ => hg j) i r.h le_rfl
        have abs0 := Rule.old_deviation g i hs.ge
        rw [hs, one_mul, abs_le] at abs0
        have remote := Int.mul_le_mul_of_nonneg_left span (by have := r.weight_pos; omega : 0 ≤ r.weight+1)
        unfold Rule.old at abs0
        have away : a i + (L : ℤ) ≤ a (m+L) := by omega
        linarith [abs0.2]
      · let k := i-m
        have idx : m+k = i := by unfold k; omega
        have mk : r.old a i = r.old a (n+k) + z := by
          rw [← idx]
          unfold Rule.old
          rw [Nat.add_assoc, Nat.add_assoc n, eq (k+r.h) (by omega)]
          apply translate_mark hs
          intro j hj
          rw [Nat.add_assoc, Nat.add_assoc n]
          exact eq _ (by omega)
        exact ok.1 (n+k) (by omega) (by unfold x at hit; omega)
    · intro _
      rw [tr]
      refine ⟨by unfold x; have := new.1; omega, ?_⟩
      intro j hj hit
      by_cases before : j < m
      · have sep := g.rise hj
        have err := localErr (m+L+1-r.h) (x+z)
          (by rwa [show m+L+1-r.h+r.h-1 = m+L by omega])
          (by rwa [show m+L+1-r.h+r.h-1 = m+L by omega])
        rw [tr, abs_le] at err
        omega
      · have here := eq (j-m) (by omega)
        rw [Nat.add_sub_of_le (by omega : m ≤ j)] at here
        have := new.2 (n+(j-m)) (by omega)
        unfold x at hit; omega
  have := g.least _ _ hx works
  have := eq L le_rfl
  unfold gap; unfold x at *
  omega

/-- Thanh, Proposition 6.1, the nontrivial direction. The state consists
only of a recent list of choices translated to begin at zero. -/
theorem periodic_of_bounded (g : Greedy r a) (hs : r.total = 1)
    (hg : ∀ i, gap a i ≤ G) : PeriodicGaps a := by
  let L := r.h + ((r.weight+1)*r.h*G).toNat
  have hw : r.h ≤ L := by unfold L; omega
  have far : (r.weight+1)*r.h*G ≤ (L : ℤ) := by unfold L; omega
  have gp : 0 ≤ G := by have := hg 0; have := g.step 0; unfold gap at *; omega
  let state : ℕ → Fin (L+1) → Fin (((L : ℤ)*G).toNat+1) := fun n k =>
    ⟨(a (n+k.val)-a n).toNat, by
      have up := upper_span (a := a) (n := n+k.val) (fun j _ => hg j) n k.val le_rfl
      have := Int.mul_le_mul_of_nonneg_right (show (k.val : ℤ) ≤ L by omega) gp
      omega⟩
  have same (i j : ℕ) (e : state i = state j) (k : ℕ) (hk : k ≤ L) :
      a (j+k) = a (i+k)+(a j-a i) := by
    have h := congrArg Fin.val (congrFun e ⟨k, by omega⟩)
    change (a (i+k)-a i).toNat = (a (j+k)-a j).toNat at h
    have := g.mono.monotone (show i ≤ i+k by omega)
    have := g.mono.monotone (show j ≤ j+k by omega)
    omega
  have aux : PeriodicGaps (fun n => a (n+L)) := by
    apply periodic_of_finite state
    intro i j eq
    have u := transfer g hs hg hw far (same i j eq)
    have v := transfer g hs hg hw far (same j i eq.symm)
    unfold gap at u v
    constructor
    · unfold gap
      simp only [show i+1+L = i+L+1 by omega, show j+1+L = j+L+1 by omega]
      omega
    · funext k
      apply Fin.ext
      change (a (i+1+k.val)-a (i+1)).toNat = (a (j+1+k.val)-a (j+1)).toNat
      have w := same i j eq 1 (by have := r.width; omega)
      by_cases lt : k.val < L
      · have z := same i j eq (k.val+1) lt
        rw [show i+1+k.val = i+(k.val+1) by omega,
            show j+1+k.val = j+(k.val+1) by omega]
        omega
      · have z := same i j eq L le_rfl
        rw [show i+1+k.val = i+L+1 by omega,
            show j+1+k.val = j+L+1 by omega]
        omega
  obtain ⟨N, p, hp, rep⟩ := aux
  refine ⟨N+L, p, hp, ?_⟩
  intro n hn
  have h := rep (n-L) (by omega)
  unfold gap at h ⊢
  simpa only [show n-L+p+1+L = n+p+1 by omega, show n-L+p+L = n+p by omega,
    show n-L+1+L = n+1 by omega, show n-L+L = n by omega] using h

end SignedGreedy
