module

public import Words

@[expose] public section

/- AFTD's neutral-period construction, 9 December 2026.
   This development keeps the arithmetic needed for the limiting exponent. -/
namespace Strip.Build
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
variable {v w p q r : List ℤ} {l h : ℤ} {m : ℕ}

def high : Word := [1,-1]
def low : Word := [-1,1]
def seed (n : ℕ) := rep high (3*n) ++ rep low (3*n)
def top (n : ℕ) : Word := [1] ++ rep high n ++ [-1]
def bottom (w : Word) : Word := [-1] ++ rep w 3 ++ [1]
def period (w : Word) := top w.length ++ bottom w
def layer (w : Word) (m : ℕ) := seed w.length ++ rep (period w) m
def Neutral (v : Word) := v.sum=0 ∧ A v=0

@[simp] lemma hs : high.sum=0 := by decide
@[simp] lemma ls : low.sum=0 := by decide
@[simp] lemma ha : A high=1 := by decide
@[simp] lemma la : A low= -1 := by decide
@[simp] lemma hl : high.length=2 := rfl
@[simp] lemma ll : low.length=2 := rfl

lemma seed_neutral (n : ℕ) : Neutral (seed n) := by
  unfold Neutral seed
  simp [app,rep_area hs,rep_area ls]
lemma neutral (x : Neutral w) : Neutral (period w) := by
  unfold Neutral period top bottom
  simp only [app,List.length_append,List.sum_append]
  simp [rep_area hs,rep_area x.1,x.1,x.2,show A [1]=0 by decide,show A [-1]=0 by decide]
  ring
lemma built (x : Neutral w) (m : ℕ) : Neutral (layer w m) := by
  have a := seed_neutral w.length
  have b := neutral x
  unfold Neutral layer
  simp [a.1,a.2,b.1,b.2,app,rep_area b.1]
lemma len (w : Word) (m : ℕ) :
    (layer w m).length = 12*w.length + m*(5*w.length+4) := by
  simp [layer,period,top,bottom,seed]
  ring

lemma rep_add (w : Word) (a b : ℕ) : rep w (a+b) = rep w a ++ rep w b := by
  induction a with
  | zero => simp [rep]
  | succ a ih => rw [Nat.succ_add,rep,rep,ih,List.append_assoc]

structure Stock (n : ℕ) (p : Word) : Prop where
  starts : ∃ v, p=seed n++v
  zero : Neutral p

lemma stock_append {n : ℕ} (st : Stock n p) (hz : Neutral w) : Stock n (p++w) := by
  obtain ⟨v,e⟩ := st.starts
  refine ⟨⟨v++w, by rw [e,List.append_assoc]⟩,?_⟩
  simp [Neutral,app,st.zero.1,st.zero.2,hz.1,hz.2]

lemma stocked {n i : ℕ} (st : Stock n p) (lt : i < n) :
    Ready (p++[1]++rep high i) := by
  let x := rep high (3*i+1)
  have sub : ∃ z, p++[1]++rep high i=x++z := by
    obtain ⟨v,he⟩ := st.starts
    have e : rep high (3*n) = x ++ rep high (3*n-(3*i+1)) := by
      unfold x
      rw [← rep_add, Nat.add_sub_of_le (by omega)]
    rw [he,seed,e]
    simp only [List.append_assoc]
    exact ⟨_,rfl⟩
  obtain ⟨z,e⟩ := sub
  have b : x.sum=0 := rep_sum hs _
  have a : A x = (3*i+1:ℤ) := by unfold x; rw [rep_area hs,ha];push_cast;ring
  have x1 := congrArg List.sum e
  have x2 := congrArg A e
  simp only [app,List.sum_append] at x1 x2
  simp [b,a,st.zero.1,st.zero.2,rep_area hs,show A [1]=0 by decide] at x1 x2
  exact ⟨x,z,e,by omega,by omega⟩

lemma loops {n : ℕ} (st : Stock n p) (i k : ℕ) (le : i+k ≤ n) :
    k ≤ score (p++[1]++rep high i) (rep high k) := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    have ok := stocked (i:=i) st (by omega)
    have t := ih (i+1) (by omega)
    have e : rep high (i+1) = rep high i ++ high := by
      rw [rep_add,show rep high 1=high by simp [rep]]
    rw [e, ← List.append_assoc] at t
    have yes : 1 ≤ score (p++[1]++rep high i) high := by
      rw [show high=[1,-1] from rfl] at *
      rw [score,ite_eq_left ⟨rfl,ok⟩]; omega
    rw [rep,glue];omega

lemma reward {w p : Word} (st : Stock w.length p) :
    w.length+3*score [] w ≤ score p (period w) := by
  rw [period,glue,top,bottom,glue,glue,glue,glue]
  have a := loops st 0 w.length (by omega)
  rw [rep,List.append_nil] at a
  have b := rep_score w (p++([1]++rep high w.length++[-1])++[-1]) 3
  omega

lemma copies {w p : Word} (z : Neutral w) (st : Stock w.length p) (j : ℕ) :
    j*(w.length+3*score [] w) ≤ score p (rep (period w) j) := by
  induction j generalizing p with
  | zero => simp
  | succ j ih =>
    rw [rep,glue,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (reward st) (ih (stock_append st (neutral z)))

theorem reward_all (z : Neutral w) (j : ℕ) :
    j*(w.length+3*score [] w) ≤ score [] (layer w j) := by
  rw [layer,glue,List.nil_append]
  exact le_add_left (copies z ⟨⟨[],by simp⟩,seed_neutral _⟩ j)
end
end Strip.Build
