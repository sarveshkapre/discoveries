module

public import UpperBound
public import ExactUpperBudget
public import ExactGreedy

@[expose] public section

open GreedyQuasipolynomial

namespace A369819

def parameter (n r : ℕ) : ℕ := 30*n+r
def finalU (r : ℕ) (m : ℤ) : ℤ := m-(r%2 : ℕ)
def finalJ (r : ℕ) (m : ℤ) : ℤ := m+1-(r%2 : ℕ)

structure Fits (n r : ℕ) : Prop where
  h_eq : (prefixAt r n).h=(parameter n r : ℤ)
  a_eq : (prefixAt r n).a=(g (parameter n r) 2 : ℤ)
  radix : let h := parameter n r
          let t := prefixAt r n
          Radices h (g h 2) (g h 3) (g h 4) (g h 5) t.m t.e t.Q t.V t.U t.J
  final_eq : let t := prefixAt r n
             let a : ℤ := g (parameter n r) 2
             t.m*a+t.e=finalU r t.m*a+finalJ r t.m
  final_unit : 0 ≤ finalJ r (prefixAt r n).m ∧ finalJ r (prefixAt r n).m < (prefixAt r n).a
  digits : let h := parameter n r
           let x := exactAt r n
           Digits (g h 2) (g h 3) (g h 4) (g h 5) x.fourth x.third x.second x.units
  p_large : 2 ≤ (exactAt r n).top ∧ (parameter n r : ℤ) < 2*(exactAt r n).top

noncomputable def value (n r : ℕ) : ℤ :=
  let h := parameter n r
  let x := exactAt r n
  x.top*(g h 5 : ℤ)+x.fourth*(g h 4 : ℤ)+x.third*(g h 3 : ℤ)+x.second*(g h 2 : ℤ)+x.units

theorem fit_of_list {n r a c d G : ℕ}
    (hn : 1 ≤ n) (hlist : A369818.greedy (parameter n r) 6 = [0,1,a,c,d,G])
    (hh : (prefixAt r n).h=(parameter n r : ℤ))
    (ha' : (prefixAt r n).a=(a : ℤ))
    (ha : (a:ℤ)=(parameter n r : ℤ)+1)
    (hc : (c:ℤ)=(parameter n r : ℤ)*(a:ℤ)+1)
    (hd : let t := prefixAt r n; (d:ℤ)=t.m*c+t.m*a+t.e)
    (hG : let t := prefixAt r n; (G:ℤ)=t.Q*d+t.V*c+t.U*a+t.J)
    (hclose : let t := prefixAt r n; PrefixClose (r%2==1) (parameter n r) t.m t.e t.Q t.V t.U t.J)
    (hu₀ : let t := prefixAt r n; t.m*(a:ℤ)+t.e=finalU r t.m*a+finalJ r t.m)
    (hj₀ : 0 ≤ finalJ r (prefixAt r n).m ∧ finalJ r (prefixAt r n).m < (prefixAt r n).a)
    (hq : 0 ≤ (exactAt r n).fourth ∧ (exactAt r n).fourth+1 ≤ (prefixAt r n).Q)
    (hv : 0 ≤ (exactAt r n).third ∧ (exactAt r n).third+1 ≤ (prefixAt r n).m)
    (hu : 0 ≤ (exactAt r n).second ∧ (exactAt r n).second+1 ≤ (parameter n r : ℤ))
    (hj : 0 ≤ (exactAt r n).units ∧ (exactAt r n).units < (prefixAt r n).a)
    (hp : 2 ≤ (exactAt r n).top ∧ (parameter n r : ℤ) < 2*(exactAt r n).top) :
    Fits n r := by
  let h := parameter n r
  have h2 : g h 2 = a := by
    rw [←greedy_getLastD_eq,←greedy_take h (show 3 ≤ 6 by decide),hlist]
    rfl
  have h3 : g h 3 = c := by
    rw [←greedy_getLastD_eq,←greedy_take h (show 4 ≤ 6 by decide),hlist]
    rfl
  have h4 : g h 4 = d := by
    rw [←greedy_getLastD_eq,←greedy_take h (show 5 ≤ 6 by decide),hlist]
    rfl
  have h5 : g h 5 = G := by rw [←greedy_getLastD_eq,hlist]; rfl
  have hl : 30 ≤ (h:ℤ) := by dsimp [h,parameter]; omega
  have hr := radices_only_of_close (r%2==1) hl ha hc hd hG hclose
  have hx := digits_of_rect hr hq hv hu (by simpa only [ha'] using hj)
  refine ⟨hh,?_,?_,?_,hj₀,?_,hp⟩
  · change (prefixAt r n).a=(g h 2 : ℤ)
    rw [h2]
    exact ha'
  · change Radices h (g h 2) (g h 3) (g h 4) (g h 5) _ _ _ _ _ _
    rw [h2,h3,h4,h5]
    exact hr
  · change _*(g h 2 : ℤ)+_=_*(g h 2 : ℤ)+_
    rw [h2]
    exact hu₀
  · change Digits (g h 2) (g h 3) (g h 4) (g h 5) _ _ _ _
    rw [h2,h3,h4,h5]
    exact hx

def Covered (n r : ℕ) : Prop :=
  let t := prefixAt r n
  let x := exactAt r n
  (∀ q v u j : ℤ, CanonicalBlock t.h t.m t.Q t.V t.U t.J (finalU r t.m) (finalJ r t.m) q v u j →
      HasCarry t.h t.a t.m t.e t.Q t.V t.U t.J (x.top-1) q v u j) ∧
    (∀ q v u j : ℤ, CanonicalBlock t.h t.m t.Q t.V t.U t.J (finalU r t.m) (finalJ r t.m) q v u j →
      TailBelow q v u j x.fourth x.third x.second x.units →
      HasCarry t.h t.a t.m t.e t.Q t.V t.U t.J x.top q v u j)

theorem exact_from_tables {n r : ℕ}
    (hn : 1 ≤ n) (hf : Fits n r) (hu : ValidUpperRow r) (hb : Covered n r) :
    (g (parameter n r) 6 : ℤ) = value n r := by
  let h := parameter n r
  let t := prefixAt r n
  let x := exactAt r n
  have hpos : 1 ≤ h := by dsimp [h,parameter]; omega
  have hunit := hf.final_unit
  rw [hf.a_eq] at hunit
  obtain ⟨hP,hP2⟩ := hf.p_large
  unfold value
  apply exact_of_covers hpos rfl rfl rfl rfl hf.radix hf.digits hf.final_eq hunit hP hP2
  · intro i k l z hi hk hl hz hbad
    have hr := exact_carry_rejected (by exact_mod_cast hn : (1:ℤ) ≤ n) hu hi hk hl hz
    unfold CarryBudget at hbad
    have he₁ : (prefixRow r).h.eval (n:ℤ)=(h:ℤ) := hf.h_eq
    have he₂ : (prefixRow r).a.eval (n:ℤ)=(g h 2 : ℤ) := hf.a_eq
    simp only [shiftedRows,Five.map,Five.mass,eval_add,eval_sub,eval_scale,eval_point] at hr
    simp only [he₁,he₂] at hr
    change (h:ℤ) < max (x.top+i) 0 + _ ∨ (h:ℤ) ≤ max (-(x.top+i)) 0 + _ at hr
    have h0 := hbad.1
    rw [max_eq_left h0,max_eq_right (neg_nonpos.mpr h0),zero_add] at hr
    exact hr.elim (not_lt_of_ge hbad.2.1) (not_le_of_gt hbad.2.2)
  · have h₁ := hb.1
    rwa [hf.h_eq,hf.a_eq] at h₁
  · have h₂ := hb.2
    rwa [hf.h_eq,hf.a_eq] at h₂

end A369819

#print axioms A369819.exact_from_tables
