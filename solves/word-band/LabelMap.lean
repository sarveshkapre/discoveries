import SmallLabels
import Rivals
namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section
variable {x y z u v r s t : Bag} {w a b c d : ℕ}
variable {p q i j L : ℕ}


open CubeEncoding

lemma exp_bound {k u v : ℕ} (ha : 1<a) (nd : ¬ a ∣ b)
    (h : v ∣ b) (e : a^i*u = a^k*v) : i ≤ k := by
  by_contra! hlt
  have div : a^(k+1) ∣ a^k*v := e ▸ (pow_dvd_pow a hlt).trans (dvd_mul_right _ _)
  rw [pow_succ,Nat.mul_dvd_mul_iff_left (pow_pos (by omega) _)] at div
  exact nd (div.trans h)

lemma code_faithful {m n : ℕ} (ha : 1<a) (hb : 1<b) (nd : ¬ a ∣ b^n) :
    Set.InjOn (code a b) {u | u ∣ 2^m*3^n} := by
  intro u hu v hv eq
  obtain ⟨u1,u2,hu1,hu2,rfl⟩ := Nat.dvd_mul.mp hu
  obtain ⟨v1,v2,hv1,hv2,rfl⟩ := Nat.dvd_mul.mp hv
  obtain ⟨i,_,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hu1
  obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hu2
  obtain ⟨k,_,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hv1
  obtain ⟨l,hl,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hv2
  rw [code_eq,code_eq] at eq
  have ik := le_antisymm (exp_bound ha nd (pow_dvd_pow b hl) eq)
    (exp_bound ha nd (pow_dvd_pow b hj) eq.symm)
  subst k
  have jl : j = l := Nat.pow_right_injective hb (Nat.eq_of_mul_eq_mul_left (pow_pos (by omega) _) eq)
  rw [jl]

def tag (w p q m : ℕ) := w^(m.factorization 5) * code p q m

lemma tag_mul (w p q : ℕ) : MultiplicativeOnPos (tag w p q) := by
  intro u v hu hv
  simp only [tag,Nat.factorization_mul hu.ne' hv.ne',Finsupp.add_apply,pow_add,
    code_mul p q u v hu hv]
  ring

lemma tag_2 (w p q : ℕ) : tag w p q 2 = p := by
  simp [tag,code,Nat.prime_two.factorization]
lemma tag_3 (w p q : ℕ) : tag w p q 3 = q := by
  simp [tag,code,Nat.prime_three.factorization]
lemma tag_5 (w p q : ℕ) : tag w p q 5 = w := by
  simp [tag,code,(by decide : Nat.Prime 5).factorization]

lemma pos_pow {f : ℕ → ℕ} (hf : MultiplicativeOnPos f) (h : f 1 = 1) (ha : 0<a) :
    f (a^i) = f a ^i := by
  induction i with
  | zero => simp [h]
  | succ i ih => rw [pow_succ,hf _ _ (pow_pos ha _) ha,ih,pow_succ]

lemma tag_eq (w p q i j k : ℕ) :
    tag w p q (5^k*(2^i*3^j)) = w^k*(p^i*q^j) := by
  have h : tag w p q 1 = 1 := by simp [tag,code]
  rw [tag_mul w p q _ _ (by positivity) (by positivity),
    tag_mul w p q (2^i) _ (by positivity) (by positivity),
    pos_pow (tag_mul w p q) h (by decide : 0<5),
    pos_pow (tag_mul w p q) h (by decide : 0<2),
    pos_pow (tag_mul w p q) h (by decide : 0<3),tag_2,tag_3,tag_5]

lemma independent_tag (hw : 1<w) (hp : p.Prime) (hq : q.Prime) (ne : p≠q)
    (nd : ¬ w ∣ p^2*q) :
    Set.InjOn (tag w p q) {u | u ∣ 5^2*(2^2*3)} := by
  have repr (u : ℕ) (hu : u ∣ 5^2*(2^2*3)) :
      ∃ a b c : ℕ, b≤2 ∧ c≤1 ∧ u = 5^a*(2^b*3^c) := by
    obtain ⟨u1,u2,h1,h2,rfl⟩ := Nat.dvd_mul.mp hu
    obtain ⟨i,_,rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 5)).mp h1
    obtain ⟨v1,v2,hv1,hv2,rfl⟩ := Nat.dvd_mul.mp h2
    obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hv1
    obtain ⟨k,hk,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp (show v2 ∣ 3^1 by simpa using hv2)
    exact ⟨i,j,k,hj,hk,rfl⟩
  intro u hu v hv e
  obtain ⟨a,b,c,hb,hc,rfl⟩ := repr u hu
  obtain ⟨k,l,m,hl,hm,rfl⟩ := repr v hv
  rw [tag_eq,tag_eq] at e
  have d (b c : ℕ) (h : b≤2) (g : c≤1) : p^b*q^c ∣ p^2*q :=
    mul_dvd_mul (pow_dvd_pow p h) (by simpa using pow_dvd_pow q g)
  have ak := le_antisymm (exp_bound hw nd (d l m hl hm) e)
    (exp_bound hw nd (d b c hb hc) e.symm)
  subst k
  have er := Nat.eq_of_mul_eq_mul_left (pow_pos (by omega) _) e
  have ndp : ¬p ∣ q := miss_p hq hp ne.symm
  have bl := le_antisymm (exp_bound hp.one_lt ndp (by simpa using pow_dvd_pow q hm) er)
    (exp_bound hp.one_lt ndp (by simpa using pow_dvd_pow q hc) er.symm)
  subst l
  have cm := Nat.pow_right_injective hq.one_lt (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) er)
  rw [cm]

#print axioms independent_tag
end
end FactorPoset.Filter
