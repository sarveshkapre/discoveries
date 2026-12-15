import Rounded
import Relabel
namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section
variable {x y z u v r s t : Bag} {w a b c d : ℕ}
variable {p q i j L : ℕ}


lemma count_step (a : ℕ) (x : Bag) :
    (a ::ₘ x).countPerms = (card x + 1) * x.countPerms / (count a x + 1) := by
  have h := count_head (mem_cons_self a x)
  rw [card_cons,erase_cons_head,count_cons_self] at h
  rw [h,Nat.mul_div_cancel _ (by omega)]

lemma map_counts {f : ℕ → ℕ} (hf : Set.InjOn f {i | i ∈ x}) :
    (map f x).countPerms = x.countPerms := by
  induction x using Multiset.induction_on with
  | empty => simp
  | cons a y ih =>
    have g := count_map_eq_count f _ hf a (mem_cons_self a y)
    rw [map_cons,count_cons_self,count_cons_self] at g
    rw [map_cons,count_step,count_step a,card_map,g,ih (hf.mono ?_)]
    intro i hi
    exact mem_cons_of_mem hi

def Fits (x : Bag) : Prop := value x = expected x

lemma fits_map {f : ℕ → ℕ} (hf : MultiplicativeOnPos f)
    (hin : Set.InjOn f {i | i ∣ x.prod}) (hx : High 1 x) (hn : 0<card x)
    (he : Fits x) : Fits (map f x) := by
  have h : Set.InjOn f {i | i ∈ x} := hin.mono fun _ hi => dvd_prod hi
  unfold Fits at *
  rw [value_map hf hin hx hn,he,expected,expected,average,average,card_map,map_counts h]

def Four (w p q : ℕ) : Prop :=
  Fits (w ::ₘ w ::ₘ p^2*q ::ₘ 0) ∧
  Fits (w ::ₘ w ::ₘ p ::ₘ p*q ::ₘ 0) ∧
  Fits (w ::ₘ w ::ₘ q ::ₘ p^2 ::ₘ 0) ∧
  Fits (w ::ₘ w ::ₘ p ::ₘ p ::ₘ q ::ₘ 0)

def Two (w p : ℕ) : Prop :=
  Fits (w ::ₘ w ::ₘ p^2 ::ₘ 0) ∧ Fits (w ::ₘ w ::ₘ p ::ₘ p ::ₘ 0)

lemma four_map {f : ℕ → ℕ} (hf : MultiplicativeOnPos f)
    (hin : Set.InjOn f {i | i ∣ w^2*(p^2*q)}) (hw : 1<w) (hp : 1<p) (hq : 1<q)
    (h : Four w p q) : Four (f w) (f p) (f q) := by
  have h2 := one_lt_pow₀ hp (by decide : 2≠0)
  have h3 := hp.trans (grow hp hq)
  have h4 := h2.trans (grow h2 hq)
  have e2 : f (p^2) = f p^2 := by rw [sq,sq,hf _ _ (by omega) (by omega)]
  have e3 : f (p^2*q) = f p^2*f q := by rw [hf _ _ (by omega) (by omega),e2]
  have e4 := hf p q (by omega) (by omega)
  have transport {r : Bag} (hr : High 1 r) (he : r.prod = p^2*q)
      (g : Fits (w ::ₘ w ::ₘ r)) : Fits (f w ::ₘ f w ::ₘ map f r) := by
    rw [←map_cons,←map_cons]
    exact fits_map hf (by rw [prod_cons,prod_cons,he,←mul_assoc,←sq];exact hin)
      (high_cons.mpr ⟨hw,high_cons.mpr ⟨hw,hr⟩⟩) (by simp) g
  obtain ⟨A,B,C,D⟩ := h
  have a := transport (r:=p^2*q ::ₘ 0) (by simp only [high_cons,h4,high_zero,and_self]) (by simp) A
  have b := transport (r:=p ::ₘ p*q ::ₘ 0) (by simp only [high_cons,hp,h3,high_zero,and_self]) (by simp;ring) B
  have c := transport (r:=q ::ₘ p^2 ::ₘ 0) (by simp only [high_cons,hq,h2,high_zero,and_self]) (by simp;ring) C
  have d := transport (r:=p ::ₘ p ::ₘ q ::ₘ 0) (by simp only [high_cons,hq,hp,high_zero,and_self]) (by simp;ring) D
  simp only [map_cons,Multiset.map_zero,e2,e3,e4] at a b c d
  exact ⟨a,b,c,d⟩

lemma two_map {f : ℕ → ℕ} (hf : MultiplicativeOnPos f)
    (hin : Set.InjOn f {i | i ∣ w^2*p^2}) (hw : 1<w) (hp : 1<p) (h : Two w p) :
    Two (f w) (f p) := by
  have h2 := one_lt_pow₀ hp (by decide : 2≠0)
  have e2 : f (p^2) = f p^2 := by rw [sq,sq,hf _ _ (by omega) (by omega)]
  have transport {r : Bag} (hr : High 1 r) (he : r.prod = p^2)
      (g : Fits (w ::ₘ w ::ₘ r)) : Fits (f w ::ₘ f w ::ₘ map f r) := by
    rw [←map_cons,←map_cons]
    exact fits_map hf (by rw [prod_cons,prod_cons,he,←mul_assoc,←sq];exact hin)
      (high_cons.mpr ⟨hw,high_cons.mpr ⟨hw,hr⟩⟩) (by simp) g
  have a := transport (r:=p^2 ::ₘ 0) (by simp only [high_cons,h2,high_zero,and_self]) (by simp) h.1
  have b := transport (r:=p ::ₘ p ::ₘ 0) (by simp only [high_cons,hp,high_zero,and_self]) (by simp [sq]) h.2
  simp only [map_cons,Multiset.map_zero,e2] at a b
  exact ⟨a,b⟩

#print axioms four_map
#print axioms two_map
end
end FactorPoset.Filter
