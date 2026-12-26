module

public import ExactPrefix

@[expose] public section

namespace A369819

private theorem fit_0 (n : ℕ) (hn : 1 ≤ n) : Fits n 0 := by
  let l := 5*n+0-2
  have hl : (l:ℤ)=5*(n:ℤ)+0-2 := by dsimp [l]; omega
  have hh : parameter n 0=6*l+12 := by unfold parameter l; omega
  have hlist := A369818.fifth_0 l
  dsimp only at hlist
  rw [←hh] at hlist
  apply fit_of_list hn hlist
  all_goals norm_num [prefixAt,Prefix.map,prefixRow,quarticConstants,exactAt,Five.map,exactRow,finalU,finalJ,parameter] <;> try simp only [eval_add,eval_neg,eval_point]
  all_goals norm_num [eval_add,eval_neg,eval_point,Affine.eval,abs_le] <;> push_cast <;> try rw [hl]
  all_goals first | omega | (constructor <;> norm_num [abs_le] <;> omega) | ring

private theorem fit_1 (n : ℕ) (hn : 1 ≤ n) : Fits n 1 := by
  let l := 5*n+0-2
  have hl : (l:ℤ)=5*(n:ℤ)+0-2 := by dsimp [l]; omega
  have hh : parameter n 1=6*l+13 := by unfold parameter l; omega
  have hlist := A369818.fifth_1 l
  dsimp only at hlist
  rw [←hh] at hlist
  apply fit_of_list hn hlist
  all_goals norm_num [prefixAt,Prefix.map,prefixRow,quarticConstants,exactAt,Five.map,exactRow,finalU,finalJ,parameter] <;> try simp only [eval_add,eval_neg,eval_point]
  all_goals norm_num [eval_add,eval_neg,eval_point,Affine.eval,abs_le] <;> push_cast <;> try rw [hl]
  all_goals first | omega | (constructor <;> norm_num [abs_le] <;> omega) | ring

private theorem fit_2 (n : ℕ) (hn : 1 ≤ n) : Fits n 2 := by
  let l := 5*n+0-2
  have hl : (l:ℤ)=5*(n:ℤ)+0-2 := by dsimp [l]; omega
  have hh : parameter n 2=6*l+14 := by unfold parameter l; omega
  have hlist := A369818.fifth_2 l
  dsimp only at hlist
  rw [←hh] at hlist
  apply fit_of_list hn hlist
  all_goals norm_num [prefixAt,Prefix.map,prefixRow,quarticConstants,exactAt,Five.map,exactRow,finalU,finalJ,parameter] <;> try simp only [eval_add,eval_neg,eval_point]
  all_goals norm_num [eval_add,eval_neg,eval_point,Affine.eval,abs_le] <;> push_cast <;> try rw [hl]
  all_goals first | omega | (constructor <;> norm_num [abs_le] <;> omega) | ring

private theorem fit_3 (n : ℕ) (hn : 1 ≤ n) : Fits n 3 := by
  let l := 5*n+0-2
  have hl : (l:ℤ)=5*(n:ℤ)+0-2 := by dsimp [l]; omega
  have hh : parameter n 3=6*l+15 := by unfold parameter l; omega
  have hlist := A369818.fifth_3 l
  dsimp only at hlist
  rw [←hh] at hlist
  apply fit_of_list hn hlist
  all_goals norm_num [prefixAt,Prefix.map,prefixRow,quarticConstants,exactAt,Five.map,exactRow,finalU,finalJ,parameter] <;> try simp only [eval_add,eval_neg,eval_point]
  all_goals norm_num [eval_add,eval_neg,eval_point,Affine.eval,abs_le] <;> push_cast <;> try rw [hl]
  all_goals first | omega | (constructor <;> norm_num [abs_le] <;> omega) | ring

private theorem fit_4 (n : ℕ) (hn : 1 ≤ n) : Fits n 4 := by
  let l := 5*n+0-2
  have hl : (l:ℤ)=5*(n:ℤ)+0-2 := by dsimp [l]; omega
  have hh : parameter n 4=6*l+16 := by unfold parameter l; omega
  have hlist := A369818.fifth_4 l
  dsimp only at hlist
  rw [←hh] at hlist
  apply fit_of_list hn hlist
  all_goals norm_num [prefixAt,Prefix.map,prefixRow,quarticConstants,exactAt,Five.map,exactRow,finalU,finalJ,parameter] <;> try simp only [eval_add,eval_neg,eval_point]
  all_goals norm_num [eval_add,eval_neg,eval_point,Affine.eval,abs_le] <;> push_cast <;> try rw [hl]
  all_goals first | omega | (constructor <;> norm_num [abs_le] <;> omega) | ring

private theorem fit_5 (n : ℕ) (hn : 1 ≤ n) : Fits n 5 := by
  let l := 5*n+0-2
  have hl : (l:ℤ)=5*(n:ℤ)+0-2 := by dsimp [l]; omega
  have hh : parameter n 5=6*l+17 := by unfold parameter l; omega
  have hlist := A369818.fifth_5 l
  dsimp only at hlist
  rw [←hh] at hlist
  apply fit_of_list hn hlist
  all_goals norm_num [prefixAt,Prefix.map,prefixRow,quarticConstants,exactAt,Five.map,exactRow,finalU,finalJ,parameter] <;> try simp only [eval_add,eval_neg,eval_point]
  all_goals norm_num [eval_add,eval_neg,eval_point,Affine.eval,abs_le] <;> push_cast <;> try rw [hl]
  all_goals first | omega | (constructor <;> norm_num [abs_le] <;> omega) | ring

private theorem fit_6 (n : ℕ) (hn : 1 ≤ n) : Fits n 6 := by
  let l := 5*n+1-2
  have hl : (l:ℤ)=5*(n:ℤ)+1-2 := by dsimp [l]; omega
  have hh : parameter n 6=6*l+12 := by unfold parameter l; omega
  have hlist := A369818.fifth_0 l
  dsimp only at hlist
  rw [←hh] at hlist
  apply fit_of_list hn hlist
  all_goals norm_num [prefixAt,Prefix.map,prefixRow,quarticConstants,exactAt,Five.map,exactRow,finalU,finalJ,parameter] <;> try simp only [eval_add,eval_neg,eval_point]
  all_goals norm_num [eval_add,eval_neg,eval_point,Affine.eval,abs_le] <;> push_cast <;> try rw [hl]
  all_goals first | omega | (constructor <;> norm_num [abs_le] <;> omega) | ring

private theorem fit_7 (n : ℕ) (hn : 1 ≤ n) : Fits n 7 := by
  let l := 5*n+1-2
  have hl : (l:ℤ)=5*(n:ℤ)+1-2 := by dsimp [l]; omega
  have hh : parameter n 7=6*l+13 := by unfold parameter l; omega
  have hlist := A369818.fifth_1 l
  dsimp only at hlist
  rw [←hh] at hlist
  apply fit_of_list hn hlist
  all_goals norm_num [prefixAt,Prefix.map,prefixRow,quarticConstants,exactAt,Five.map,exactRow,finalU,finalJ,parameter] <;> try simp only [eval_add,eval_neg,eval_point]
  all_goals norm_num [eval_add,eval_neg,eval_point,Affine.eval,abs_le] <;> push_cast <;> try rw [hl]
  all_goals first | omega | (constructor <;> norm_num [abs_le] <;> omega) | ring

private theorem fit_8 (n : ℕ) (hn : 1 ≤ n) : Fits n 8 := by
  let l := 5*n+1-2
  have hl : (l:ℤ)=5*(n:ℤ)+1-2 := by dsimp [l]; omega
  have hh : parameter n 8=6*l+14 := by unfold parameter l; omega
  have hlist := A369818.fifth_2 l
  dsimp only at hlist
  rw [←hh] at hlist
  apply fit_of_list hn hlist
  all_goals norm_num [prefixAt,Prefix.map,prefixRow,quarticConstants,exactAt,Five.map,exactRow,finalU,finalJ,parameter] <;> try simp only [eval_add,eval_neg,eval_point]
  all_goals norm_num [eval_add,eval_neg,eval_point,Affine.eval,abs_le] <;> push_cast <;> try rw [hl]
  all_goals first | omega | (constructor <;> norm_num [abs_le] <;> omega) | ring

private theorem fit_9 (n : ℕ) (hn : 1 ≤ n) : Fits n 9 := by
  let l := 5*n+1-2
  have hl : (l:ℤ)=5*(n:ℤ)+1-2 := by dsimp [l]; omega
  have hh : parameter n 9=6*l+15 := by unfold parameter l; omega
  have hlist := A369818.fifth_3 l
  dsimp only at hlist
  rw [←hh] at hlist
  apply fit_of_list hn hlist
  all_goals norm_num [prefixAt,Prefix.map,prefixRow,quarticConstants,exactAt,Five.map,exactRow,finalU,finalJ,parameter] <;> try simp only [eval_add,eval_neg,eval_point]
  all_goals norm_num [eval_add,eval_neg,eval_point,Affine.eval,abs_le] <;> push_cast <;> try rw [hl]
  all_goals first | omega | (constructor <;> norm_num [abs_le] <;> omega) | ring

private theorem fit_10 (n : ℕ) (hn : 1 ≤ n) : Fits n 10 := by
  let l := 5*n+1-2
  have hl : (l:ℤ)=5*(n:ℤ)+1-2 := by dsimp [l]; omega
  have hh : parameter n 10=6*l+16 := by unfold parameter l; omega
  have hlist := A369818.fifth_4 l
  dsimp only at hlist
  rw [←hh] at hlist
  apply fit_of_list hn hlist
  all_goals norm_num [prefixAt,Prefix.map,prefixRow,quarticConstants,exactAt,Five.map,exactRow,finalU,finalJ,parameter] <;> try simp only [eval_add,eval_neg,eval_point]
  all_goals norm_num [eval_add,eval_neg,eval_point,Affine.eval,abs_le] <;> push_cast <;> try rw [hl]
  all_goals first | omega | (constructor <;> norm_num [abs_le] <;> omega) | ring

private theorem fit_11 (n : ℕ) (hn : 1 ≤ n) : Fits n 11 := by
  let l := 5*n+1-2
  have hl : (l:ℤ)=5*(n:ℤ)+1-2 := by dsimp [l]; omega
  have hh : parameter n 11=6*l+17 := by unfold parameter l; omega
  have hlist := A369818.fifth_5 l
  dsimp only at hlist
  rw [←hh] at hlist
  apply fit_of_list hn hlist
  all_goals norm_num [prefixAt,Prefix.map,prefixRow,quarticConstants,exactAt,Five.map,exactRow,finalU,finalJ,parameter] <;> try simp only [eval_add,eval_neg,eval_point]
  all_goals norm_num [eval_add,eval_neg,eval_point,Affine.eval,abs_le] <;> push_cast <;> try rw [hl]
  all_goals first | omega | (constructor <;> norm_num [abs_le] <;> omega) | ring

private theorem fit_12 (n : ℕ) (hn : 1 ≤ n) : Fits n 12 := by
  let l := 5*n+2-2
  have hl : (l:ℤ)=5*(n:ℤ)+2-2 := by dsimp [l]; omega
  have hh : parameter n 12=6*l+12 := by unfold parameter l; omega
  have hlist := A369818.fifth_0 l
  dsimp only at hlist
  rw [←hh] at hlist
  apply fit_of_list hn hlist
  all_goals norm_num [prefixAt,Prefix.map,prefixRow,quarticConstants,exactAt,Five.map,exactRow,finalU,finalJ,parameter] <;> try simp only [eval_add,eval_neg,eval_point]
  all_goals norm_num [eval_add,eval_neg,eval_point,Affine.eval,abs_le] <;> push_cast <;> try rw [hl]
  all_goals first | omega | (constructor <;> norm_num [abs_le] <;> omega) | ring

private theorem fit_13 (n : ℕ) (hn : 1 ≤ n) : Fits n 13 := by
  let l := 5*n+2-2
  have hl : (l:ℤ)=5*(n:ℤ)+2-2 := by dsimp [l]; omega
  have hh : parameter n 13=6*l+13 := by unfold parameter l; omega
  have hlist := A369818.fifth_1 l
  dsimp only at hlist
  rw [←hh] at hlist
  apply fit_of_list hn hlist
  all_goals norm_num [prefixAt,Prefix.map,prefixRow,quarticConstants,exactAt,Five.map,exactRow,finalU,finalJ,parameter] <;> try simp only [eval_add,eval_neg,eval_point]
  all_goals norm_num [eval_add,eval_neg,eval_point,Affine.eval,abs_le] <;> push_cast <;> try rw [hl]
  all_goals first | omega | (constructor <;> norm_num [abs_le] <;> omega) | ring

private theorem fit_14 (n : ℕ) (hn : 1 ≤ n) : Fits n 14 := by
  let l := 5*n+2-2
  have hl : (l:ℤ)=5*(n:ℤ)+2-2 := by dsimp [l]; omega
  have hh : parameter n 14=6*l+14 := by unfold parameter l; omega
  have hlist := A369818.fifth_2 l
  dsimp only at hlist
  rw [←hh] at hlist
  apply fit_of_list hn hlist
  all_goals norm_num [prefixAt,Prefix.map,prefixRow,quarticConstants,exactAt,Five.map,exactRow,finalU,finalJ,parameter] <;> try simp only [eval_add,eval_neg,eval_point]
  all_goals norm_num [eval_add,eval_neg,eval_point,Affine.eval,abs_le] <;> push_cast <;> try rw [hl]
  all_goals first | omega | (constructor <;> norm_num [abs_le] <;> omega) | ring

private theorem fit_15 (n : ℕ) (hn : 1 ≤ n) : Fits n 15 := by
  let l := 5*n+2-2
  have hl : (l:ℤ)=5*(n:ℤ)+2-2 := by dsimp [l]; omega
  have hh : parameter n 15=6*l+15 := by unfold parameter l; omega
  have hlist := A369818.fifth_3 l
  dsimp only at hlist
  rw [←hh] at hlist
  apply fit_of_list hn hlist
  all_goals norm_num [prefixAt,Prefix.map,prefixRow,quarticConstants,exactAt,Five.map,exactRow,finalU,finalJ,parameter] <;> try simp only [eval_add,eval_neg,eval_point]
  all_goals norm_num [eval_add,eval_neg,eval_point,Affine.eval,abs_le] <;> push_cast <;> try rw [hl]
  all_goals first | omega | (constructor <;> norm_num [abs_le] <;> omega) | ring

private theorem fit_16 (n : ℕ) (hn : 1 ≤ n) : Fits n 16 := by
  let l := 5*n+2-2
  have hl : (l:ℤ)=5*(n:ℤ)+2-2 := by dsimp [l]; omega
  have hh : parameter n 16=6*l+16 := by unfold parameter l; omega
  have hlist := A369818.fifth_4 l
  dsimp only at hlist
  rw [←hh] at hlist
  apply fit_of_list hn hlist
  all_goals norm_num [prefixAt,Prefix.map,prefixRow,quarticConstants,exactAt,Five.map,exactRow,finalU,finalJ,parameter] <;> try simp only [eval_add,eval_neg,eval_point]
  all_goals norm_num [eval_add,eval_neg,eval_point,Affine.eval,abs_le] <;> push_cast <;> try rw [hl]
  all_goals first | omega | (constructor <;> norm_num [abs_le] <;> omega) | ring

private theorem fit_17 (n : ℕ) (hn : 1 ≤ n) : Fits n 17 := by
  let l := 5*n+2-2
  have hl : (l:ℤ)=5*(n:ℤ)+2-2 := by dsimp [l]; omega
  have hh : parameter n 17=6*l+17 := by unfold parameter l; omega
  have hlist := A369818.fifth_5 l
  dsimp only at hlist
  rw [←hh] at hlist
  apply fit_of_list hn hlist
  all_goals norm_num [prefixAt,Prefix.map,prefixRow,quarticConstants,exactAt,Five.map,exactRow,finalU,finalJ,parameter] <;> try simp only [eval_add,eval_neg,eval_point]
  all_goals norm_num [eval_add,eval_neg,eval_point,Affine.eval,abs_le] <;> push_cast <;> try rw [hl]
  all_goals first | omega | (constructor <;> norm_num [abs_le] <;> omega) | ring

private theorem fit_18 (n : ℕ) (hn : 1 ≤ n) : Fits n 18 := by
  let l := 5*n+3-2
  have hl : (l:ℤ)=5*(n:ℤ)+3-2 := by dsimp [l]; omega
  have hh : parameter n 18=6*l+12 := by unfold parameter l; omega
  have hlist := A369818.fifth_0 l
  dsimp only at hlist
  rw [←hh] at hlist
  apply fit_of_list hn hlist
  all_goals norm_num [prefixAt,Prefix.map,prefixRow,quarticConstants,exactAt,Five.map,exactRow,finalU,finalJ,parameter] <;> try simp only [eval_add,eval_neg,eval_point]
  all_goals norm_num [eval_add,eval_neg,eval_point,Affine.eval,abs_le] <;> push_cast <;> try rw [hl]
  all_goals first | omega | (constructor <;> norm_num [abs_le] <;> omega) | ring

private theorem fit_19 (n : ℕ) (hn : 1 ≤ n) : Fits n 19 := by
  let l := 5*n+3-2
  have hl : (l:ℤ)=5*(n:ℤ)+3-2 := by dsimp [l]; omega
  have hh : parameter n 19=6*l+13 := by unfold parameter l; omega
  have hlist := A369818.fifth_1 l
  dsimp only at hlist
  rw [←hh] at hlist
  apply fit_of_list hn hlist
  all_goals norm_num [prefixAt,Prefix.map,prefixRow,quarticConstants,exactAt,Five.map,exactRow,finalU,finalJ,parameter] <;> try simp only [eval_add,eval_neg,eval_point]
  all_goals norm_num [eval_add,eval_neg,eval_point,Affine.eval,abs_le] <;> push_cast <;> try rw [hl]
  all_goals first | omega | (constructor <;> norm_num [abs_le] <;> omega) | ring

private theorem fit_20 (n : ℕ) (hn : 1 ≤ n) : Fits n 20 := by
  let l := 5*n+3-2
  have hl : (l:ℤ)=5*(n:ℤ)+3-2 := by dsimp [l]; omega
  have hh : parameter n 20=6*l+14 := by unfold parameter l; omega
  have hlist := A369818.fifth_2 l
  dsimp only at hlist
  rw [←hh] at hlist
  apply fit_of_list hn hlist
  all_goals norm_num [prefixAt,Prefix.map,prefixRow,quarticConstants,exactAt,Five.map,exactRow,finalU,finalJ,parameter] <;> try simp only [eval_add,eval_neg,eval_point]
  all_goals norm_num [eval_add,eval_neg,eval_point,Affine.eval,abs_le] <;> push_cast <;> try rw [hl]
  all_goals first | omega | (constructor <;> norm_num [abs_le] <;> omega) | ring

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

private theorem fit_22 (n : ℕ) (hn : 1 ≤ n) : Fits n 22 := by
  let l := 5*n+3-2
  have hl : (l:ℤ)=5*(n:ℤ)+3-2 := by dsimp [l]; omega
  have hh : parameter n 22=6*l+16 := by unfold parameter l; omega
  have hlist := A369818.fifth_4 l
  dsimp only at hlist
  rw [←hh] at hlist
  apply fit_of_list hn hlist
  all_goals norm_num [prefixAt,Prefix.map,prefixRow,quarticConstants,exactAt,Five.map,exactRow,finalU,finalJ,parameter] <;> try simp only [eval_add,eval_neg,eval_point]
  all_goals norm_num [eval_add,eval_neg,eval_point,Affine.eval,abs_le] <;> push_cast <;> try rw [hl]
  all_goals first | omega | (constructor <;> norm_num [abs_le] <;> omega) | ring

private theorem fit_23 (n : ℕ) (hn : 1 ≤ n) : Fits n 23 := by
  let l := 5*n+3-2
  have hl : (l:ℤ)=5*(n:ℤ)+3-2 := by dsimp [l]; omega
  have hh : parameter n 23=6*l+17 := by unfold parameter l; omega
  have hlist := A369818.fifth_5 l
  dsimp only at hlist
  rw [←hh] at hlist
  apply fit_of_list hn hlist
  all_goals norm_num [prefixAt,Prefix.map,prefixRow,quarticConstants,exactAt,Five.map,exactRow,finalU,finalJ,parameter] <;> try simp only [eval_add,eval_neg,eval_point]
  all_goals norm_num [eval_add,eval_neg,eval_point,Affine.eval,abs_le] <;> push_cast <;> try rw [hl]
  all_goals first | omega | (constructor <;> norm_num [abs_le] <;> omega) | ring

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

private theorem fit_25 (n : ℕ) (hn : 1 ≤ n) : Fits n 25 := by
  let l := 5*n+4-2
  have hl : (l:ℤ)=5*(n:ℤ)+4-2 := by dsimp [l]; omega
  have hh : parameter n 25=6*l+13 := by unfold parameter l; omega
  have hlist := A369818.fifth_1 l
  dsimp only at hlist
  rw [←hh] at hlist
  apply fit_of_list hn hlist
  all_goals norm_num [prefixAt,Prefix.map,prefixRow,quarticConstants,exactAt,Five.map,exactRow,finalU,finalJ,parameter] <;> try simp only [eval_add,eval_neg,eval_point]
  all_goals norm_num [eval_add,eval_neg,eval_point,Affine.eval,abs_le] <;> push_cast <;> try rw [hl]
  all_goals first | omega | (constructor <;> norm_num [abs_le] <;> omega) | ring

private theorem fit_26 (n : ℕ) (hn : 1 ≤ n) : Fits n 26 := by
  let l := 5*n+4-2
  have hl : (l:ℤ)=5*(n:ℤ)+4-2 := by dsimp [l]; omega
  have hh : parameter n 26=6*l+14 := by unfold parameter l; omega
  have hlist := A369818.fifth_2 l
  dsimp only at hlist
  rw [←hh] at hlist
  apply fit_of_list hn hlist
  all_goals norm_num [prefixAt,Prefix.map,prefixRow,quarticConstants,exactAt,Five.map,exactRow,finalU,finalJ,parameter] <;> try simp only [eval_add,eval_neg,eval_point]
  all_goals norm_num [eval_add,eval_neg,eval_point,Affine.eval,abs_le] <;> push_cast <;> try rw [hl]
  all_goals first | omega | (constructor <;> norm_num [abs_le] <;> omega) | ring

private theorem fit_27 (n : ℕ) (hn : 1 ≤ n) : Fits n 27 := by
  let l := 5*n+4-2
  have hl : (l:ℤ)=5*(n:ℤ)+4-2 := by dsimp [l]; omega
  have hh : parameter n 27=6*l+15 := by unfold parameter l; omega
  have hlist := A369818.fifth_3 l
  dsimp only at hlist
  rw [←hh] at hlist
  apply fit_of_list hn hlist
  all_goals norm_num [prefixAt,Prefix.map,prefixRow,quarticConstants,exactAt,Five.map,exactRow,finalU,finalJ,parameter] <;> try simp only [eval_add,eval_neg,eval_point]
  all_goals norm_num [eval_add,eval_neg,eval_point,Affine.eval,abs_le] <;> push_cast <;> try rw [hl]
  all_goals first | omega | (constructor <;> norm_num [abs_le] <;> omega) | ring

private theorem fit_28 (n : ℕ) (hn : 1 ≤ n) : Fits n 28 := by
  let l := 5*n+4-2
  have hl : (l:ℤ)=5*(n:ℤ)+4-2 := by dsimp [l]; omega
  have hh : parameter n 28=6*l+16 := by unfold parameter l; omega
  have hlist := A369818.fifth_4 l
  dsimp only at hlist
  rw [←hh] at hlist
  apply fit_of_list hn hlist
  all_goals norm_num [prefixAt,Prefix.map,prefixRow,quarticConstants,exactAt,Five.map,exactRow,finalU,finalJ,parameter] <;> try simp only [eval_add,eval_neg,eval_point]
  all_goals norm_num [eval_add,eval_neg,eval_point,Affine.eval,abs_le] <;> push_cast <;> try rw [hl]
  all_goals first | omega | (constructor <;> norm_num [abs_le] <;> omega) | ring

private theorem fit_29 (n : ℕ) (hn : 1 ≤ n) : Fits n 29 := by
  let l := 5*n+4-2
  have hl : (l:ℤ)=5*(n:ℤ)+4-2 := by dsimp [l]; omega
  have hh : parameter n 29=6*l+17 := by unfold parameter l; omega
  have hlist := A369818.fifth_5 l
  dsimp only at hlist
  rw [←hh] at hlist
  apply fit_of_list hn hlist
  all_goals norm_num [prefixAt,Prefix.map,prefixRow,quarticConstants,exactAt,Five.map,exactRow,finalU,finalJ,parameter] <;> try simp only [eval_add,eval_neg,eval_point]
  all_goals norm_num [eval_add,eval_neg,eval_point,Affine.eval,abs_le] <;> push_cast <;> try rw [hl]
  all_goals first | omega | (constructor <;> norm_num [abs_le] <;> omega) | ring

theorem fits_all (n r : ℕ) (hn : 1 ≤ n) (hr : r < 30) : Fits n r := by
  interval_cases r <;> first | exact fit_0 n hn | exact fit_1 n hn | exact fit_2 n hn | exact fit_3 n hn | exact fit_4 n hn | exact fit_5 n hn | exact fit_6 n hn | exact fit_7 n hn | exact fit_8 n hn | exact fit_9 n hn | exact fit_10 n hn | exact fit_11 n hn | exact fit_12 n hn | exact fit_13 n hn | exact fit_14 n hn | exact fit_15 n hn | exact fit_16 n hn | exact fit_17 n hn | exact fit_18 n hn | exact fit_19 n hn | exact fit_20 n hn | exact fit_21 n hn | exact fit_22 n hn | exact fit_23 n hn | exact fit_24 n hn | exact fit_25 n hn | exact fit_26 n hn | exact fit_27 n hn | exact fit_28 n hn | exact fit_29 n hn

end A369819
