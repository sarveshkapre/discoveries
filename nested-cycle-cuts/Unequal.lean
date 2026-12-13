module

public import NestedOptimum

@[expose] public section

/-! A strict improvement on the centered nested family. The weight k allows
the two outer intervals to have different lengths. For k = q this is the
ordinary cut. Complementing the inner rule sends k to 2q-k. -/
namespace NestedCut.Unequal
open Finset

def edge (k u v : ℤ) : ℤ := k*(u+v)-2*u*v

def cell (k : ℤ) (f : Rule) (q x y : ℕ) : ℤ :=
  edge k (outgoing f q x y) (incoming f q x y)

def total (k : ℤ) (f : Rule) (q : ℕ) : ℤ :=
  ∑ i ∈ range q, ∑ j ∈ range q, cell k f q i j

def flip (f : Rule) : Rule := fun x y z => !(f x y z)

lemma bit_neg (b : Bool) : bit (!b) = 1 - bit b := by
  cases b <;> decide

lemma total_flip (k : ℤ) (f : Rule) (q : ℕ) :
    total k (flip f) q = 2 * (k-q) * (q:ℤ)^3 + total (2*q-k) f q := by
  have one (x y : ℕ) : cell k (flip f) q x y =
      2*(k-q)*q + cell (2*q-k) f q x y := by
    unfold cell edge outgoing incoming flip
    simp only [bit_neg,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_one]
    ring1
  unfold total
  simp only [one,sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  ring1

lemma cut_middle (l m h : ℕ) (g G : ℕ → Bool)
    (a : ∀ i < l, g i = true) (b : ∀ i < m, g (l+i) = G i)
    (c : ∀ i < h, g (l+m+i) = false) :
    (∑ i ∈ range (l+m+h), bit (g i)) = l + ∑ i ∈ range m, bit (G i) := by
  rw [sum_range_add, sum_range_add]
  have ha := cut_one (le_refl l) g (fun i hi => iff_of_true (a i hi) hi)
  have hc := cut_none (q := h) (fun i => g (l+m+i)) c
  rw [ha, hc, add_zero]
  congr 1
  exact sum_congr rfl fun i hi => congrArg bit (b i (mem_range.mp hi))

variable (k : ℤ) (f : Rule) (l m h : ℕ) {x y : ℕ}

lemma whigh (hx : l+m ≤ x) (hy : l+m ≤ y) :
    cell k (layer l m f) (l+m+h) x y = edge k (l+(m:ℕ) : ℕ) (l+(m:ℕ) : ℕ) := by
  unfold cell outgoing incoming
  congr 1
  · apply cut_one (by omega)
    intro i _
    simp [layer, hy, Nat.not_lt.mpr hx]
  · apply cut_one (by omega)
    intro i _
    simp [layer, hx, Nat.not_lt.mpr hy]

lemma wleft (hx : x < l+m) (hy : l+m ≤ y) :
    cell k (layer l m f) (l+m+h) x y = k * (↑(l+m+h : ℕ) : ℤ) := by
  have a : outgoing (layer l m f) (l+m+h) x y = ↑(l+m+h : ℕ) := by
    apply cut_one (le_refl _)
    intro i hi
    simp [layer,hy,hx,hi]
  have b : incoming (layer l m f) (l+m+h) x y = 0 := by
    apply cut_none
    intro i _
    simp [layer,not_le.mpr hx,hy]
  unfold cell
  rw [a,b]
  unfold edge
  push_cast
  ring1

lemma wright (hx : l+m ≤ x) (hy : y < l+m) :
    cell k (layer l m f) (l+m+h) x y = k * (↑(l+m+h : ℕ) : ℤ) := by
  have a : outgoing (layer l m f) (l+m+h) x y = 0 := by
    apply cut_none
    intro i _
    simp [layer,not_le.mpr hy,hx]
  have b : incoming (layer l m f) (l+m+h) x y = ↑(l+m+h : ℕ) := by
    apply cut_one (le_refl _)
    intro i hi
    simp [layer,hx,hy,hi]
  unfold cell
  rw [a,b]
  unfold edge
  push_cast
  ring1

lemma wlowUp (hx : x < l) (hxy : x ≤ y) (hy : y < l+m) :
    cell k (layer l m f) (l+m+h) x y =
      edge k (↑(l+m : ℕ)) (↑(x+1 : ℕ)) := by
  unfold cell outgoing incoming
  congr 1
  · apply cut_one (by omega)
    intro i _
    simp only [layer, if_neg (show ¬l+m ≤ y by omega)]
    split_ifs <;> simp_all; omega
  · apply cut_one (by omega)
    intro i _
    simp only [layer, if_neg (show ¬l+m ≤ x by omega)]
    split_ifs <;> simp_all; omega

lemma wlowDown (hy : y < l) (hxy : y < x) (hx : x < l+m) :
    cell k (layer l m f) (l+m+h) x y =
      edge k (↑y) (↑(l+m : ℕ)) := by
  unfold cell outgoing incoming
  congr 1
  · apply cut_one (by omega)
    intro i _
    simp only [layer, if_neg (show ¬l+m ≤ y by omega)]
    split_ifs <;> simp_all; omega
  · apply cut_one (by omega)
    intro i _
    simp only [layer, if_neg (show ¬l+m ≤ x by omega)]
    split_ifs <;> simp_all; omega

lemma wmid (hx : x < m) (hy : y < m) :
    cell k (layer l m f) (l+m+h) (l+x) (l+y) =
      2 * (l:ℤ) * (k-l) + cell (k-2*l) f m x y := by
  have a : outgoing (layer l m f) (l+m+h) (l+x) (l+y) = l + outgoing f m x y := by
    refine cut_middle l m h _ (f x y) ?_ ?_ ?_
    · intro i hi
      simp [layer, not_le.mpr hx, not_le.mpr hy, hi, show ¬l+m ≤ i by omega]
    · intro i hi
      simp [layer, not_le.mpr hx, not_le.mpr hy, not_le.mpr hi]
    · intro i hi
      simp [layer, not_le.mpr hy]
  have b : incoming (layer l m f) (l+m+h) (l+x) (l+y) = l + incoming f m x y := by
    refine cut_middle l m h _ (fun i => f i x y) ?_ ?_ ?_
    · intro i hi
      simp [layer, not_le.mpr hx, not_le.mpr hy, hi, show ¬l+m ≤ i by omega]
    · intro i hi
      simp [layer, not_le.mpr hx, not_le.mpr hy, not_le.mpr hi]
    · intro i hi
      simp [layer, not_le.mpr hx]
  unfold cell
  rw [a,b]
  unfold edge
  ring1

lemma strip_identity (k : ℤ) (t l : ℕ) :
    3 * (∑ i ∈ range l, (((t:ℤ)-i) * edge k t (↑(i+1 : ℕ)) +
         ((t:ℤ)-i-1) * edge k i t)) = strip3 k t l := by
  induction l with
  | zero => simp [strip3]
  | succ l ih =>
    rw [sum_range_succ, mul_add, ih]
    unfold strip3 edge
    push_cast
    ring1

lemma low_square (k : ℤ) (f : Rule) (l m h : ℕ) :
    3 * block (cell k (layer l m f) (l+m+h)) 0 (l+m) =
    strip3 k (l+m : ℕ) l +
      3 * (2 * (l:ℤ) * (k-l) * m^2 + total (k-2*l) f m) := by
  let F := cell k (layer l m f) (l+m+h)
  have eq := bands F (l+m) l (by omega)
    (fun i => edge k (l+m : ℕ) (i+1 : ℕ))
    (fun i => edge k i (l+m : ℕ))
    (fun _ hx _ hxy hy => wlowUp k f l m h hx hxy hy)
    (fun _ hy _ hxy hx => wlowDown k f l m h hy hxy hx)
  have mid : block F l m = 2 * (l:ℤ) * (k-l) * m^2 + total (k-2*l) f m := by
    unfold block total
    have hs : (∑ i ∈ range m, ∑ j ∈ range m, F (l+i) (l+j)) =
        ∑ i ∈ range m, ∑ j ∈ range m, (2 * (l:ℤ) * (k-l) + cell (k-2*l) f m i j) :=
      sum_congr rfl fun _ hi => sum_congr rfl fun _ hj =>
        wmid k f l m h (mem_range.mp hi) (mem_range.mp hj)
    rw [hs]
    simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
    ring1
  rw [eq, Nat.add_sub_cancel_left, mid, mul_add, strip_identity]

def gain (k l m h : ℤ) : ℤ :=
  let t := l+m
  strip3 k t l + 6*l*(k-l)*m^2 + 6*t*h*k*(t+h) + 6*h^2*t*(k-t)

theorem peel_layer (k : ℤ) (f : Rule) (l m h : ℕ) :
    3 * total k (layer l m f) (l+m+h) =
    gain k l m h + 3 * total (k-2*l) f m := by
  have all := squares (cell k (layer l m f) (l+m+h)) (l+m) h
    (k * (↑(l+m+h : ℕ):ℤ)) (edge k (l+m : ℕ) (l+m : ℕ))
    (fun _ hx _ hy => wleft k f l m h hx hy)
    (fun _ hy _ hx => wright k f l m h hx hy)
    (fun _ hx _ hy => whigh k f l m h hx hy)
  change total k (layer l m f) (l+m+h) = _ at all
  rw [all, mul_add, mul_add, low_square]
  unfold edge gain
  push_cast
  ring1

theorem two_layers (l a b h : ℕ) :
    3 * literal (layer l (a+b) (flip (layer a 0 (build [])))) (l+(a+b)+h) =
    let q : ℤ := ↑(l+(a+b)+h)
    let m : ℤ := ↑(a+b)
    let k : ℤ := q-2*l
    gain q l m h + 6*(k-m)*m^3 + gain (2*m-k) a 0 b := by
  rw [count_formula]
  change 3 * total (↑(l+(a+b)+h : ℕ)) _ (l+(a+b)+h) = _
  rw [peel_layer, total_flip, mul_add, show a+b = a+0+b by rfl]
  rw [peel_layer]
  simp only [total,range_zero,sum_empty,Nat.add_zero,Nat.cast_zero]
  ring1

end NestedCut.Unequal
