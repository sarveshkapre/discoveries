module

public import A226912

@[expose] public section

/-!
# Turning the second shelf

A failed packing has two diagnoses. Either the largest two sides already
overfill a line, or the three smallest of the largest five do. The second
test requires a stronger tail estimate and the option to turn a shelf.
-/

namespace SquareLists
namespace Shelf

theorem turn {w h : ℕ} {xs : List ℕ} (hf : fits w h xs) : fits h w xs := by
  let swap := fun s : Tile => (⟨s.side,s.y,s.x⟩ : Tile)
  obtain ⟨ts,ht,hi,hp⟩ := hf
  refine ⟨ts.map swap,?_,?_,?_⟩
  · rw [List.map_map]
    exact ht
  · intro s hs
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hs
    exact (hi u hu).symm
  · rw [List.pairwise_map]
    refine hp.imp ?_
    intro p q
    simp only [separate,swap]
    tauto

theorem first {q : ℕ} {xs : List ℕ} (hq : 2 ≤ q) (h : ∀ x ∈ xs, q ≤ x)
    (hne : xs ≠ []) : (q : ℤ)^2 - 1 ≤ deficit xs := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    rw [List.forall_mem_cons] at h
    have hn := positive (xs := xs) fun a ha => hq.trans (h.2 a ha)
    rw [deficit]
    linarith [pow_le_pow_left₀ (Int.natCast_nonneg q) (show (q:ℤ) ≤ x by omega) 2]

theorem wide_bill {q : ℕ} {xs : List ℕ} (hq : 5 ≤ q) (h : ∀ x ∈ xs, q ≤ x) :
    24 * (q : ℤ) * xs.sum ≤ 25 * deficit xs := by
  induction xs with
  | nil => simp [deficit]
  | cons x xs ih =>
    rw [List.forall_mem_cons] at h
    rw [List.sum_cons,Nat.cast_add,deficit]
    have hx : (q:ℤ) ≤ x := by omega
    have hx' : (5:ℤ) ≤ x := by omega
    nlinarith only [ih h.2,mul_le_mul_of_nonneg_right hx (Int.natCast_nonneg x),
      pow_le_pow_left₀ (show (0:ℤ) ≤ 5 by decide) hx' 2]

/-- K is 100 times the charge per unit of missing height. Lose at most
half a unit once, at the first transition to a side below five. -/
theorem stronger_tail {n h a : ℕ} {xs : List ℕ} (hs : (a :: xs).Pairwise (· ≥ ·))
    (hu : ∀ x ∈ xs, 2 ≤ x) (_ha : 2 ≤ a) (hw : a < n)
    (hf : ¬ fits (n - 1) h (a :: xs)) {K : ℤ} (hK : 0 ≤ K)
    (h₁ : K ≤ 96*((n:ℤ)-a)) (h₂ : K ≤ 75*((n:ℤ)-4)) :
    K*(2*((h:ℤ)+1-a)-1) ≤ 200 * deficit xs := by
  by_cases hh : a ≤ h
  · obtain ⟨us,b,ys,rfl,hcut,hr⟩ := peel hs hw hh hf
    obtain ⟨hba,hb,hbu,hys,hy⟩ := ordered hs hu
    rw [split,deficit]
    have hx : (n:ℤ)-a ≤ (b:ℤ)+us.sum := by omega
    by_cases hbig : 5 ≤ b
    · have hi := stronger_tail hys hy hb (by omega) hr hK (by omega) h₂
      rw [Nat.cast_sub hh] at hi
      have he : (24:ℤ)*b*b ≤ 25*((b:ℤ)^2-1) := by
        nlinarith [show (5:ℤ) ≤ b by omega]
      linarith only [wide_bill hbig hbu,he,hi,
        mul_le_mul_of_nonneg_right h₁ (Int.natCast_nonneg b),
        mul_le_mul_of_nonneg_left hx (Int.natCast_nonneg b)]
    · have hi := tail hys hy hb (by omega) hr
      rw [Nat.cast_sub hh] at hi
      have hz : K*((h:ℤ)-a+1-b) ≤ 100*deficit ys := by
        by_cases ht : 0 ≤ (h:ℤ)-a+1-b
        · linarith only [hi,mul_le_mul_of_nonneg_right
            (show K ≤ 75*((n:ℤ)-b) by omega) ht]
        linarith only [positive hy,mul_nonpos_of_nonneg_of_nonpos hK (le_of_not_ge ht)]
      have hk : K ≤ 100*((b:ℤ)+us.sum) := by omega
      have he : (2*(b:ℤ)-1)*b ≤ 2*((b:ℤ)^2-1) := by
        nlinarith [show (2:ℤ) ≤ b by omega]
      linarith only [he,bill hb hbu,hz,
        mul_le_mul_of_nonneg_right hk (show 0 ≤ 2*(b:ℤ)-1 by omega)]
  have hm : 2*((h:ℤ)+1-a)-1 ≤ 0 := by omega
  linarith only [positive hu,mul_nonpos_of_nonneg_of_nonpos hK hm]
termination_by h
decreasing_by omega

/-- The cost inequality when the second shelf is turned. -/
private lemma column_form {n a b c : ℤ} (hw : a < n) (hb : c ≤ b) :
    let w := n-a
    let K := min (70*w) (90*(w-c))
    1129*n^2 ≤ 2000*(a^2 + b*w + 2*c^2) + 20*K*(n-b-c) := by
  intro w K
  have hk : K ≤ 100*w := by unfold K w; omega
  have ho := mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hb)
  have hx : 1129 * n^2 ≤ 2000*(a^2 + c*w + 2*c^2) + 20*K*(n-2*c) := by
    unfold K
    rcases le_total (70*w) (90*(w-c)) with h|h
    · rw [min_eq_left h]
      unfold w
      linarith only [sq_nonneg (20*a+4*c-7*n),sq_nonneg (196*c-13*n),sq_nonneg n]
    rw [min_eq_right h]
    unfold w
    linarith only [sq_nonneg (20*a+8*c-9*n),sq_nonneg (364*c-67*n),sq_nonneg n]
  linarith only [hx,ho]

/-- A lower bound for the first shelf, including the next head. -/
lemma filled {a n b : ℕ} {us : List ℕ} (hc : n ≤ a + us.sum + b)
    (hb : 2 ≤ b) (hbu : ∀ x ∈ us, b ≤ x) :
    (2*(b:ℤ)-1)*((n:ℤ)-a) ≤ 2*(deficit us+(b:ℤ)^2-1) := by
  have hx : (n:ℤ)-a ≤ (b:ℤ)+us.sum := by omega
  have hy : (2*(b:ℤ)-1)*b ≤ 2*((b:ℤ)^2-1) := by
    nlinarith [show (2:ℤ) ≤ b by omega]
  linarith only [hy,bill hb hbu,mul_le_mul_of_nonneg_left hx (show 0 ≤ 2*(b:ℤ)-1 by omega)]

lemma turned {n a b : ℕ} {us ys : List ℕ}
    (hn : 240 ≤ n) (hwide : 60 ≤ n-a) (hb : 2 ≤ b)
    (hbu : ∀ x ∈ us, b ≤ x) (hc : n ≤ a + us.sum + b)
    (hs : (b :: ys).Pairwise (· ≥ ·)) (hu : ∀ y ∈ ys, 2 ≤ y)
    (hall : ∀ y ∈ ys, a+b+y < n) (hab : a+b < n)
    (hf : ¬ fits (n-1) (n-1-a) (b :: ys)) :
    42*(n:ℤ)^2 ≤ 75*(deficit (a :: (us ++ b :: ys))+6)+50*n := by
  have hr : ¬ fits (n-a-1) (n-1) (b :: ys) := by
    intro h
    apply hf
    rw [show n-1-a=n-a-1 by omega]
    exact turn h
  obtain ⟨vs,c,zs,rfl,hw,hf'⟩ := peel hs (show b < n-a by omega) (by omega) hr
  obtain ⟨hcb,hc',hcv,hz,hu'⟩ := ordered hs hu
  have hbc := hall c (by simp)
  have hne : vs ≠ [] := by intro he; rw [he,List.sum_nil] at hw; omega
  have hv := first hc' hcv hne
  let w := (n:ℤ)-a
  let K := min (70*w) (90*(w-c))
  have ht := stronger_tail hz hu' hc' (by omega) hf' (K:=K)
    (by unfold K w; omega) (by unfold K w; omega) (by unfold K w; omega)
  rw [Nat.cast_sub (show b ≤ n-1 by omega),Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one] at ht
  have hf₁ := filled hc hb hbu
  have hform := column_form (n:=n) (a:=a) (b:=b) (c:=c) (by omega) (by omega)
  change 1129*(n:ℤ)^2 ≤ 2000*((a:ℤ)^2 + b*w + 2*(c:ℤ)^2) +
      20*K*((n:ℤ)-b-c) at hform
  rw [deficit, split, deficit, split, deficit]
  have hk : K ≤ 70*(n:ℤ) := by unfold K w; omega
  have hg : 240*(n:ℤ) ≤ (n:ℤ)^2 := by nlinarith
  unfold w at hform
  linarith only [hv,hf₁,ht,hk,hform,hg,Int.natCast_nonneg a,Int.natCast_nonneg n]

/-- The first extra tile y on the second shelf must use the gap S.
Charge y² once in full and once with the linear charge on the whole row. -/
private lemma double_bill {n a b y c : ℕ} {vs : List ℕ} (hc : 2 ≤ c)
    (hu : ∀ z ∈ y :: vs, c ≤ z) (hcut : n ≤ b + (y :: vs).sum + c)
    (hab : a+b < n) (hy : n ≤ a+b+y) (hne : vs ≠ []) :
    let S := (n:ℤ)-a-b
    S^2 + 2*(c:ℤ)^2 - 3 ≤ deficit (y::vs)+(c:ℤ)^2-1 ∧
    2*((c:ℤ)*(n-(b:ℤ))+S*(S-c)) - n - 4 ≤
      2*(deficit (y::vs)+(c:ℤ)^2-1) := by
  rw [List.forall_mem_cons] at hu
  rw [List.sum_cons] at hcut
  intro S
  have hs : 0 ≤ S := by unfold S; omega
  have hs' : S ≤ y := by unfold S; omega
  have hcy : (c:ℤ) ≤ y := by omega
  have hsq := pow_le_pow_left₀ hs hs' 2
  rw [deficit]
  constructor
  · linarith only [hsq,first hc hu.2 hne]
  have hw : (n:ℤ)-b-y-c ≤ vs.sum := by omega
  have hm := mul_nonneg (sub_nonneg.mpr hs') (sub_nonneg.mpr hcy)
  have hs0 := mul_nonneg (sub_nonneg.mpr hs') hs
  linarith only [hm, hs0, bill hc hu.2, Int.natCast_nonneg b,
    Int.natCast_nonneg y, Int.natCast_nonneg c,
    mul_le_mul_of_nonneg_left hw (show 0 ≤ 2*(c:ℤ)-1 by omega)]

/-- Horizontal case with two or more extra tiles. -/
lemma across {n a b c y : ℕ} {us vs zs : List ℕ}
    (hn : 240 ≤ n) (hab : a+b < n) (hy : n ≤ a+b+y)
    (hba : b ≤ a) (hcb : c ≤ b) (hc : 2 ≤ c)
    (hbu : ∀ x ∈ us, b ≤ x) (hne : us ≠ [])
    (hcv : ∀ z ∈ y :: vs, c ≤ z) (hne' : vs ≠ []) (hcut : n ≤ b + (y::vs).sum + c)
    (hz : (c :: zs).Pairwise (· ≥ ·)) (hu : ∀ z ∈ zs, 2 ≤ z)
    (hf : ¬ fits (n-1) (n-1-a-b) (c :: zs)) :
    42*(n:ℤ)^2 ≤ 75*(deficit (a :: (us ++ b :: ((y::vs) ++ c :: zs)))+6)+50*n := by
  have hb := first (show 2 ≤ b by omega) hbu hne
  obtain ⟨he,hl⟩ := double_bill hc hcv hcut hab hy hne'
  simp only [deficit,split] at he hl ⊢
  by_cases hbig : n ≤ 3*c
  · have hs := pow_le_pow_left₀ (Int.natCast_nonneg n) (show (n:ℤ) ≤ 3*c by omega) 2
    have hs₁ := pow_le_pow_left₀ (Int.natCast_nonneg c) (show (c:ℤ) ≤ b by omega) 2
    have hs₂ := pow_le_pow_left₀ (Int.natCast_nonneg b) (show (b:ℤ) ≤ a by omega) 2
    have hsy := pow_le_pow_left₀ (Int.natCast_nonneg c) (show (c:ℤ) ≤ y by
      have := hcv y (by simp); omega) 2
    linarith only [hs,hs₁,hs₂,hsy,first hc (List.forall_mem_cons.mp hcv).2 hne',hb,
      positive hu,sq_nonneg (n:ℤ),Int.natCast_nonneg n]
  have ht := stronger_tail hz hu hc (by omega) hf (K:=64*(n:ℤ)) (by omega) (by omega) (by omega)
  rw [Nat.cast_sub (by omega : b ≤ n-1-a),Nat.cast_sub (by omega : a ≤ n-1),
      Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one] at ht
  linarith only [hb,he,hl,ht,sq_nonneg (150*(a:ℤ)+75*b+25*c-99*n),
    sq_nonneg (375*(b:ℤ)-25*c-99*n),sq_nonneg (25*(c:ℤ)-6*n),Int.natCast_nonneg n]

end Shelf
end SquareLists
