module

public import ExactPrefix
public import ValidR21
public import CombinedFastR21

@[expose] public section

namespace A369819

private theorem fit_21 (n : ℕ) (hn : 1 ≤ n) : Fits n 21 := by
  let l := 5*n+3-2
  have hl : (l:ℤ)=5*(n:ℤ)+3-2 := by dsimp [l]; omega
  have hh : parameter n 21=6*l+15 := by unfold parameter l; omega
  have hlist := A369818.fifth_3 l
  dsimp only at hlist
  rw [←hh] at hlist
  apply fit_of_list hn hlist
  all_goals norm_num [prefixAt,Prefix.map,prefixRow,quarticConstants,exactAt,Five.map,exactRow,finalU,finalJ,parameter] <;> try simp only [eval_add,eval_neg,eval_point]
  all_goals norm_num [eval_add,eval_neg,eval_point,Affine.eval,abs_le] <;> push_cast <;> try rw [hl]
  all_goals first | omega | (constructor <;> norm_num [abs_le] <;> omega) | ring

private theorem covered_21 (n : ℕ) (hn : 1 ≤ n) : Covered n 21 := by
  have hn' : (1:ℤ) ≤ n := by exact_mod_cast hn
  constructor
  · intro q v u j hc
    norm_num [prefixAt,Prefix.map,prefixRow,quarticConstants,exactAt,Five.map,exactRow,finalU,finalJ] at hc ⊢
    try simp only [eval_add,eval_neg,eval_point] at hc ⊢
    norm_num [eval_add,eval_neg,eval_point,Affine.eval,abs_le] at hc ⊢
    have hs := covered_21_1 (n:ℤ) q v u j hn' (by first | exact hc | convert hc using 1 <;> ring)
    first | exact hs | convert hs using 1 <;> ring
  · intro q v u j hc ht
    norm_num [prefixAt,Prefix.map,prefixRow,quarticConstants,exactAt,Five.map,exactRow,finalU,finalJ] at hc ht ⊢
    try simp only [eval_add,eval_neg,eval_point] at hc ht ⊢
    norm_num [eval_add,eval_neg,eval_point,Affine.eval,abs_le] at hc ht ⊢
    have hs := covered_21_0 (n:ℤ) q v u j hn' (by first | exact hc | convert hc using 1 <;> ring) ht
    first | exact hs | convert hs using 1 <;> ring

theorem exact_21 (n : ℕ) (hn : 1 ≤ n) :
    (GreedyQuasipolynomial.g (parameter n 21) 6 : ℤ) = value n 21 :=
  exact_from_tables hn (fit_21 n hn) upper_21 (covered_21 n hn)

end A369819
