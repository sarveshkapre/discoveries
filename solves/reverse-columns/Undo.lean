import Transfer
namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section

namespace Reverse
open FactorPoset.Filter.Tree
variable {x y z u v r s t : Bag} {w a b c d i j n : ℕ} {A B : Finset Bag}


def second (t : Bag) := peak (t.erase (peak t))

def Exchange (s t : Bag) := ∃ (w a b c d i j : ℕ) (r : Bag),
  s = w ::ₘ supply a b c d j r ∧ t = output w a b i r ∧
  w*b = peak t ∧ w*a = second t ∧
  b*c = i ∧ a*d = i ∧ c*j = w*a ∧ d*j = w*b ∧ |(coeff s t:ℝ)| ≤ 1

lemma maxima (hw : 1 < w) (ha : 1 < a) (ab : a < b) (sm : i < w)
    (hr : Below w r) :
    w*b = peak (output w a b i r) ∧ w*a = second (output w a b i r) := by
  have p := grow hw ha
  have q := Nat.mul_lt_mul_of_pos_left ab (show 0<w by omega)
  have m : ∀ x ∈ i ::ₘ r, x ≤ w*a := by
    intro x h
    rcases mem_cons.mp h with e|k
    · omega
    exact (hr _ k).le.trans p.le
  unfold output second
  rw [cons_swap (w*a) (w*b)]
  have k : peak (w*b ::ₘ w*a ::ₘ i ::ₘ r) = w*b := by
    apply top_peak
    intro x f
    rcases mem_cons.mp f with e|h
    · omega
    exact (m _ h).trans q.le
  rw [k,erase_cons_head,top_peak m]
  exact ⟨rfl,rfl⟩

def pairCost (p : ℕ × ℕ) := mass p.1 * mass p.2

lemma pair_ok (p : ℕ × ℕ) : 0 ≤ pairCost p :=
  mul_nonneg (Tree.nonneg _) (Tree.nonneg _)

def scale (t : Bag) := bulk ((t.erase (peak t)).erase (second t))

lemma scale_ok (ht : High 1 t) : 0 ≤ scale t :=
  (bulk_pos (fun _ m => ht _ (mem_of_mem_erase (mem_of_mem_erase m)))).le

lemma two_splits (ht : High 1 t) (nt : 2 ≤ card t) :
    ∑ p ∈ splits (peak t) ×ˢ splits (second t), pairCost p.1 * pairCost p.2 * scale t ≤
    bulk t := by
  have a := top_mem (show t ≠ 0 by intro e; simp [e] at nt)
  have b := top_mem (show t.erase (peak t) ≠ 0 by
    apply card_pos.mp;rw [card_erase_of_mem a,Nat.pred_eq_sub_one];omega)
  have e : mass (peak t) * mass (second t) * scale t = bulk t := by
    rw [mul_assoc,scale,←front,second,cons_erase b,←front,cons_erase a]
  rw [←Finset.sum_mul,Finset.sum_product]
  simp only [←Finset.mul_sum,←Finset.sum_mul]
  refine le_trans ?_ e.le
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (branches _) (branches _) (Finset.sum_nonneg fun _ _ => pair_ok _)
      (Tree.nonneg _)) (scale_ok ht)

lemma undo (hs : High 1 s) (es : s = w ::ₘ supply a b c d j r) (et : t = output w a b i r)
    (p : w*b = peak t) (q : w*a = second t) (ad : a*d = i) :
    bulk s ≤ pairCost (w,b) * pairCost (c,j) * scale t := by
  have e : scale t = mass i * bulk r := by
    rw [scale,←q,←p,et,output,cons_swap (w*a) (w*b),erase_cons_head,erase_cons_head,front]
  have h := branch (hs a (by simp [es,supply])) (hs d (by simp [es,supply]))
  rw [ad] at h
  have hr := bulk_pos (show High 1 r from fun x m => hs x (by simp [es,supply,m]))
  rw [es,e]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h hr.le)
    (mul_nonneg (pair_ok _) (pair_ok _)))
  simp only [supply,front,pairCost]
  exact le_of_eq (by ring)

#print axioms two_splits
#print axioms undo
end Reverse

end
end FactorPoset.Filter
