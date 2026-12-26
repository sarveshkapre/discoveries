module

public import ExactPrefix
public import ValidR24
public import CombinedFastR24

@[expose] public section

namespace A369819

private theorem fit_24 (n : ℕ) (hn : 1 ≤ n) : Fits n 24 := by
  let l := 5*n+4-2
  have hl : (l:ℤ)=5*(n:ℤ)+4-2 := by dsimp [l]; omega
  have hh : parameter n 24=6*l+12 := by unfold parameter l; omega
  have hlist := A369818.fifth_0 l
  dsimp only at hlist
  rw [←hh] at hlist
  apply fit_of_list hn hlist
  all_goals norm_num [prefixAt,Prefix.map,prefixRow,quarticConstants,exactAt,Five.map,exactRow,finalU,finalJ,parameter] <;> try simp only [eval_add,eval_neg,eval_point]
  all_goals norm_num [eval_add,eval_neg,eval_point,Affine.eval,abs_le] <;> push_cast <;> try rw [hl]
  all_goals first | omega | (constructor <;> norm_num [abs_le] <;> omega) | ring

private theorem covered_24 (n : ℕ) (hn : 1 ≤ n) : Covered n 24 := by
  have hn' : (1:ℤ) ≤ n := by exact_mod_cast hn
  constructor
  · intro q v u j hc
    norm_num [prefixAt,Prefix.map,prefixRow,quarticConstants,exactAt,Five.map,exactRow,finalU,finalJ] at hc ⊢
    try simp only [eval_add,eval_neg,eval_point] at hc ⊢
    norm_num [eval_add,eval_neg,eval_point,Affine.eval,abs_le] at hc ⊢
    have hs := covered_24_1 (n:ℤ) q v u j hn' (by first | exact hc | convert hc using 1 <;> ring)
    first | exact hs | convert hs using 1 <;> ring
  · intro q v u j hc ht
    norm_num [prefixAt,Prefix.map,prefixRow,quarticConstants,exactAt,Five.map,exactRow,finalU,finalJ] at hc ht ⊢
    try simp only [eval_add,eval_neg,eval_point] at hc ht ⊢
    norm_num [eval_add,eval_neg,eval_point,Affine.eval,abs_le] at hc ht ⊢
    have hs := covered_24_0 (n:ℤ) q v u j hn' (by first | exact hc | convert hc using 1 <;> ring) ht
    first | exact hs | convert hs using 1 <;> ring

theorem exact_24 (n : ℕ) (hn : 1 ≤ n) :
    (GreedyQuasipolynomial.g (parameter n 24) 6 : ℤ) = value n 24 :=
  exact_from_tables hn (fit_24 n hn) upper_24 (covered_24 n hn)

end A369819
