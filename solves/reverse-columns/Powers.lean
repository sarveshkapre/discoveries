import Gadget
namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section
variable {x y z u v r s t : Bag} {w a b c d i j : ℕ}

namespace Powers
variable {m k l : ℕ}

def mark (m : ℕ) := 2^(4*m+4)
def mate (m k : ℕ) := 2^(4*(m-k))
def triple (m k : ℕ) : Bag := 2*mark k ::ₘ 4*mark k ::ₘ mate m k ::ₘ 0
def base (m : ℕ) : Bag := 2 ::ₘ 4 ::ₘ (∑ k ∈ Finset.range m, triple m k)
def rest (m k : ℕ) : Bag := ∑ l ∈ (Finset.range m).erase k, triple m l
def child (m k : ℕ) := crossOut (mark m) (mark k) (rest m k)

lemma selected (hk : k < m) : base m = crossInput (mark k) (mate m k) (rest m k) := by
  unfold base
  rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hk)]
  simp only [crossInput,triple,cons_add,zero_add,rest]

lemma pair (hk : k < m) : mark m = mark k * mate m k := by
  unfold mark mate;rw [←pow_add];congr 1;omega

lemma scale_pow (k d : ℕ) : 2^d * mark k = 2^(d+(4*k+4)) := by rw [pow_add];rfl

lemma lt_pow (hk : k < m) : 8*mark k < mark m := by
  rw [show 8=2^3 by decide,scale_pow]
  exact pow_lt_pow_right₀ (by decide : (1:ℕ)<2) (by omega : 3+(4*k+4)<4*m+4)

lemma big (m : ℕ) : 1 < mark m :=
  one_lt_pow₀ (by decide : (1:ℕ)<2) (by omega : 4*m+4 ≠ 0)

lemma spec {a m : ℕ} (h : a ∈ base m) :
    ∃ b : ℕ, a = 2^b ∧ 0 < b ∧ b < 4*m+4 ∧ ∀ l : ℕ, b ≠ 3+(4*l+4) := by
  simp only [base,mem_cons,mem_sum] at h
  rcases h with rfl|rfl|⟨k,hk,hk'⟩
  · exact ⟨1,rfl,by omega,by omega,by intro;omega⟩
  · exact ⟨2,rfl,by omega,by omega,by intro;omega⟩
  simp only [triple,mem_cons,notMem_zero,or_false] at hk'
  replace hk := Finset.mem_range.mp hk
  rcases hk' with rfl|rfl|rfl
  · exact ⟨_,scale_pow k 1,by omega,by omega,by intro;omega⟩
  · exact ⟨_,scale_pow k 2,by omega,by omega,by intro;omega⟩
  · exact ⟨4*(m-k),rfl,by omega,by omega,by intro;omega⟩

lemma high (m : ℕ) : High 1 (base m) := by
  intro a ha
  obtain ⟨b,rfl,hb,_⟩ := spec ha
  exact one_lt_pow₀ (by decide) hb.ne'

lemma small (m : ℕ) : Below (mark m) (base m) := by
  intro a ha
  obtain ⟨b,rfl,_,hb,_⟩ := spec ha
  exact pow_lt_pow_right₀ (by decide : (1:ℕ)<2) hb

lemma absent (k m : ℕ) : 8*mark k ∉ base m := by
  intro ha
  obtain ⟨b,e,_,_,hb⟩ := spec ha
  rw [show 8=2^3 by decide,scale_pow] at e
  exact hb k ((pow_right_strictMono₀ (by decide : (1:ℕ)<2)).injective e.symm)

lemma prod_pow (s : Bag) (h : ∀ a ∈ s, ∃ b : ℕ, a = 2^b) :
    ∃ b : ℕ, s.prod = 2^b := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @cons a s ih =>
    obtain ⟨b,rfl⟩ := h a (by simp)
    obtain ⟨c,hc⟩ := ih (fun y hy => h y (by simp [hy]))
    exact ⟨b+c, by rw [prod_cons,hc,pow_add]⟩

lemma total (m : ℕ) : ∃ b : ℕ, (mark m ::ₘ base m).prod = 2^b := by
  apply prod_pow
  intro a ha
  rcases mem_cons.mp ha with rfl|h
  · exact ⟨4*m+4,rfl⟩
  obtain ⟨b,hb,_⟩ := spec h
  exact ⟨b,hb⟩

theorem minus (hk : k < m) : Krow (mark m) (child m k) (base m) = -1 :=
  cross_coeff (big m) (pair hk) (high m) (small m) (lt_pow hk) (absent k m) (selected hk)

#print axioms minus
end Powers

end
end FactorPoset.Filter
