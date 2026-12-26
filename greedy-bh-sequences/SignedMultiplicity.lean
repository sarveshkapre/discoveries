module

public import GreedyCollision
public import UpperBudget

@[expose] public section

open GreedyQuasipolynomial

namespace A369819

/-- Cancelling the multiplicities of preceding terms gives two signed budgets. -/
theorem signed_of_counts {h x s : ℕ} {a c d G : ℤ} {pos neg : Fin 5 → ℕ}
    (hh : 1 ≤ h) (ha : (g h 2 : ℤ)=a) (hc : (g h 3 : ℤ)=c)
    (hd : (g h 4 : ℤ)=d) (hG : (g h 5 : ℤ)=G)
    (hCount : CountsCollision h 5 x s pos neg) :
    ∃ P N K L M : ℤ, max P 0+mass N K L M ≤ (h:ℤ) ∧
      (s:ℤ)+max (-P) 0+mass (-N) (-K) (-L) (-M) ≤ (h:ℤ) ∧
        (s:ℤ)*(x:ℤ)=P*G+N*d+K*c+L*a+M := by
  let f (i : Fin 5) : ℤ := (pos i:ℤ)-(neg i:ℤ)
  have hp : ∑ i, max (f i) 0 ≤ (h:ℤ) := calc
    _ ≤ ∑ i, (pos i:ℤ) := Finset.sum_le_sum (by intro i _; dsimp [f]; omega)
    _ ≤ _ := by exact_mod_cast hCount.2.1
  have hnSum : ∑ i, max (-f i) 0 ≤ ∑ i, (neg i:ℤ) :=
    Finset.sum_le_sum (by intro i _; dsimp [f]; omega)
  have hn : (s:ℤ)+∑ i, max (-f i) 0 ≤ (h:ℤ) := calc
    _ ≤ (s:ℤ)+∑ i, (neg i:ℤ) := by omega
    _ ≤ _ := by exact_mod_cast hCount.2.2.1
  have he : (s:ℤ)*(x:ℤ) = ∑ i : Fin 5, f i*(g h (i.val+1) : ℤ) := by
    have he' : (s:ℤ)*(x:ℤ)+(∑ i : Fin 5, neg i*g h (i.val+1) : ℕ) =
        (∑ i : Fin 5, pos i*g h (i.val+1) : ℕ) := by exact_mod_cast hCount.2.2.2
    push_cast at he'
    simp only [f,sub_mul,Finset.sum_sub_distrib]
    omega
  refine ⟨f 4,f 3,f 2,f 1,f 0,?_,?_,?_⟩
  · norm_num [Fin.sum_univ_succ] at hp
    change max (f 0) 0+(max (f 1) 0+(max (f 2) 0+(max (f 3) 0+max (f 4) 0))) ≤ _ at hp
    unfold mass
    omega
  · norm_num [Fin.sum_univ_succ] at hn
    change (s:ℤ)+(max (-(f 0)) 0+(max (-(f 1)) 0+(max (-(f 2)) 0+
      (max (-(f 3)) 0+max (-(f 4)) 0)))) ≤ _ at hn
    unfold mass
    omega
  · norm_num [Fin.sum_univ_succ] at he
    rw [g_one hh,ha,hc,hd,hG] at he
    change (s:ℤ)*(x:ℤ)=f 0*1+(f 1*a+(f 2*c+(f 3*d+f 4*G))) at he
    linarith only [he]

end A369819

#print axioms A369819.signed_of_counts
