import Encoding

namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section
variable {x y z u v r s t : Bag} {w a b c d : ℕ}
variable {p i j L : ℕ}

open CubeEncoding

def Table (w p : ℕ) (u v z : ℤ) : Prop :=
  value (w ::ₘ w ::ₘ p^3 ::ₘ 0) = u ∧
  value (w ::ₘ w ::ₘ p ::ₘ p^2 ::ₘ 0) = v ∧
  value (w ::ₘ w ::ₘ p ::ₘ p ::ₘ p ::ₘ 0) = z

lemma table_map {u v z : ℤ} {f : ℕ → ℕ} (hf : MultiplicativeOnPos f)
    (hin : Set.InjOn f {i | i ∣ w^2*p^3}) (hw : 1<w) (hp : 1<p)
    (h : Table w p u v z) : Table (f w) (f p) u v z := by
  have e2 : f (p^2) = f p^2 := by rw [sq,sq,hf _ _ (by omega) (by omega)]
  have e3 : f (p^3) = f p^3 := by
    rw [pow_succ,hf _ _ (by positivity) (by omega),e2,pow_succ (f p) 2]
  have transport {r : Bag} (hr : High 1 r) (he : r.prod = p^3) :
      value (f w ::ₘ f w ::ₘ map f r) = value (w ::ₘ w ::ₘ r) := by
    rw [← map_cons,←map_cons]
    exact value_map hf (by rw [prod_cons,prod_cons,he,←mul_assoc,←sq];exact hin)
      (high_cons.mpr ⟨hw,high_cons.mpr ⟨hw,hr⟩⟩) (by simp)
  have h2 := one_lt_pow₀ hp (by decide : 2≠0)
  have h3 := one_lt_pow₀ hp (by decide : 3≠0)
  have A := transport (r:=p^3 ::ₘ 0) (by simp only [high_cons,high_zero,and_self,h3]) (by simp)
  have B := transport (r:=p ::ₘ p^2 ::ₘ 0) (by simp only [high_cons,high_zero,and_self,hp,h2]) (by simp;ring)
  have C := transport (r:=p ::ₘ p ::ₘ p ::ₘ 0) (by simp only [high_cons,high_zero,and_self,hp]) (by simp;ring)
  simp only [map_cons,Multiset.map_zero,e2,e3] at A B C
  exact ⟨A.trans h.1,B.trans h.2.1,C.trans h.2.2⟩

lemma pure_map {u v z : ℤ} (hp : 1<p) (hi : 0 < i) (h : Table (2^i) 2 u v z) :
    Table (p^i) p u v z := by
  have inj : Set.InjOn (code p 1) {m | m ∣ (2^i)^2*2^3} := by
    rw [←pow_mul,←pow_add]
    exact pure hp
  have G := table_map (code_mul p 1) inj (one_lt_pow₀ (by decide) hi.ne') (by decide) h
  have A : code p 1 (2^i) = p^i := by simpa using code_eq p 1 i 0
  have B : code p 1 2 = p := by simpa using code_eq p 1 1 0
  rwa [A,B] at G

lemma nondiv_map (hw : 1<w) (hp : 1<p) (nd : ¬ w ∣ p^3) (h : Table 2 3 1 (-3) 2) :
    Table w p 1 (-3) 2 := by
  have G := table_map (code_mul w p) (faithful hw hp nd) (by decide) (by decide) h
  have A : code w p 2 = w := by simpa using code_eq w p 1 0
  have B : code w p 3 = p := by simpa using code_eq w p 0 1
  rwa [A,B] at G

#print axioms table_map
end
end FactorPoset.Filter
