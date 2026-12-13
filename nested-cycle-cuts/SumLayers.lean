module

public import Layers

@[expose] public section

namespace NestedCut
open Finset

def block (F : ℕ → ℕ → ℤ) (a n : ℕ) :=
  ∑ i ∈ range n, ∑ j ∈ range n, F (a+i) (a+j)

lemma peel {F : ℕ → ℕ → ℤ} {u d : ℤ} {a n : ℕ}
    (upper : ∀ y, a ≤ y → y ≤ a+n → F a y = u)
    (lower : ∀ x, a < x → x ≤ a+n → F x a = d) :
    block F a (n+1) = (↑n + 1)*u + ↑n*d + block F (a+1) n := by
  have hu : (∑ j ∈ range (n+1), F a (a+j)) = (↑n+1)*u := by
    calc
      _ = ∑ _j ∈ range (n+1), u :=
        sum_congr rfl fun j hj => upper _ (by omega) (by have := mem_range.mp hj; omega)
      _ = _ := by simp
  unfold block
  rw [sum_range_succ']
  simp only [Nat.add_zero,hu]
  have hd (i : ℕ) (hi : i ∈ range n) :
      (∑ j ∈ range (n+1), F (a+(i+1)) (a+j)) =
      (∑ j ∈ range n, F (a+1+i) (a+1+j)) + d := by
    rw [sum_range_succ']
    refine congrArg₂ (· + ·) ?_ (lower (a+(i+1)) (by omega) (by have := mem_range.mp hi; omega))
    apply sum_congr rfl
    intro j _
    rw [show a+(i+1) = a+1+i by omega, show a+(j+1) = a+1+j by omega]
  rw [sum_congr rfl hd, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  ring

lemma bands (F : ℕ → ℕ → ℤ) (t l : ℕ) (hl : l ≤ t)
    (u d : ℕ → ℤ)
    (upper : ∀ x < l, ∀ y, x ≤ y → y < t → F x y = u x)
    (lower : ∀ y < l, ∀ x, y < x → x < t → F x y = d y) :
    block F 0 t =
      (∑ i ∈ range l, (((t:ℤ)-i)*u i + ((t:ℤ)-i-1)*d i)) + block F l (t-l) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [ih (by omega) (fun x hx => upper x (by omega)) (fun y hy => lower y (by omega)),
        sum_range_succ]
    have hpeel := peel (F := F) (u := u l) (d := d l) (a := l) (n := t-(l+1))
      (fun y hy hy' => upper l (by omega) y hy (by omega))
      (fun x hx hx' => lower l (by omega) x hx (by omega))
    rw [show t-(l+1)+1 = t-l by omega] at hpeel
    rw [hpeel, show (↑(t-(l+1)):ℤ) = ↑t-l-1 by omega]
    ring

/-- Three times the contribution of all pairs below t touching the first l letters. -/
def strip3 (q t l : ℤ) : ℤ :=
  3*t*q*(2*t*l-l*l) + (q-2*t)*(3*t*l*l-2*l*(l*l-1))

lemma strip_eval (q t l : ℕ) :
    3 * (∑ i ∈ range l, (((t:ℤ)-i) * pair q t (↑(i+1 : ℕ)) +
         ((t:ℤ)-i-1) * pair q i t)) = strip3 q t l := by
  induction l with
  | zero => simp [strip3]
  | succ l ih =>
    rw [sum_range_succ, mul_add, ih]
    unfold strip3 pair
    push_cast
    ring

lemma low_square (f : Rule) (l m : ℕ) :
    3 * block (weight (layer l m f) (l+m+l)) 0 (l+m) =
    strip3 (l+m+l : ℕ) (l+m : ℕ) l +
      3 * (2 * (l:ℤ) * (l+m : ℕ) * m^2 + cuts f m) := by
  let F := weight (layer l m f) (l+m+l)
  have eq := bands F (l+m) l (by omega)
    (fun i => pair (l+m+l) (l+m : ℕ) (i+1 : ℕ))
    (fun i => pair (l+m+l) i (l+m : ℕ))
    (fun _ hx _ hxy hy => wlowUp f l m hx hxy hy)
    (fun _ hy _ hxy hx => wlowDown f l m hy hxy hx)
  have mid : block F l m = 2 * (l:ℤ) * (l+m : ℕ) * m^2 + cuts f m := by
    unfold block cuts
    have hs : (∑ i ∈ range m, ∑ j ∈ range m, F (l+i) (l+j)) =
        ∑ i ∈ range m, ∑ j ∈ range m, (2 * (l:ℤ) * (l+m : ℕ) + weight f m i j) :=
      sum_congr rfl fun _ hi => sum_congr rfl fun _ hj =>
        wmid f l m (mem_range.mp hi) (mem_range.mp hj)
    rw [hs]
    simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
    ring
  rw [eq, Nat.add_sub_cancel_left, mid, mul_add, strip_eval]

lemma squares (F : ℕ → ℕ → ℤ) (t l : ℕ) (a b : ℤ)
    (left : ∀ x < t, ∀ y, t ≤ y → F x y = a)
    (right : ∀ y < t, ∀ x, t ≤ x → F x y = a)
    (both : ∀ x, t ≤ x → ∀ y, t ≤ y → F x y = b) :
    (∑ i ∈ range (t+l), ∑ j ∈ range (t+l), F i j) =
    block F 0 t + 2 * (t:ℤ) * l * a + (l:ℤ)^2 * b := by
  have h1 : (∑ i ∈ range t, ∑ j ∈ range l, F i (t+j)) =
      ∑ _i ∈ range t, ∑ _j ∈ range l, a :=
    sum_congr rfl fun i hi => sum_congr rfl fun j _ =>
      left i (mem_range.mp hi) _ (by omega)
  have h2 : (∑ i ∈ range l, ∑ j ∈ range t, F (t+i) j) =
      ∑ _i ∈ range l, ∑ _j ∈ range t, a :=
    sum_congr rfl fun i _ => sum_congr rfl fun j hj =>
      right j (mem_range.mp hj) _ (by omega)
  have h3 : (∑ i ∈ range l, ∑ j ∈ range l, F (t+i) (t+j)) =
      ∑ _i ∈ range l, ∑ _j ∈ range l, b :=
    sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
      both _ (by omega) _ (by omega)
  simp only [sum_range_add _ t l, sum_add_distrib, h1, h2, h3, block, Nat.zero_add,
    sum_const, card_range, nsmul_eq_mul]
  ring

/-- Integer polynomial. Three times all contributions outside the inner cube
including the cross-terms with exactly one triple in it. -/
def gain3 (l m : ℤ) : ℤ :=
  6*(l+m)*l*((l+m+l)^2+l^2+m^2) +
  3*(l+m)*(l+m+l)*((l+m)^2-m^2) - m*(3*(l+m)*l*l - 2*l*(l*l-1))

theorem layer_formula (f : Rule) (l m : ℕ) :
    3 * cuts (layer l m f) (l+m+l) = gain3 l m + 3 * cuts f m := by
  have all := squares (weight (layer l m f) (l+m+l)) (l+m) l
    ((↑(l+m+l : ℕ):ℤ)^2) (pair (l+m+l) (l+m : ℕ) (l+m : ℕ))
    (fun _ hx _ hy => wleft f l m hx hy) (fun _ hy _ hx => wright f l m hx hy)
    (fun _ hx _ hy => whigh f l m hx hy)
  change cuts (layer l m f) (l+m+l) = _ at all
  rw [all, mul_add, mul_add, low_square]
  unfold strip3 pair gain3
  push_cast
  ring

end NestedCut
#print axioms NestedCut.layer_formula
