module

public import Upper

@[expose] public section

namespace Strip.Build
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
variable {v w p q r : List ℤ} {l h : ℤ} {m : ℕ}

abbrev Word := List ℤ
def A : Word → ℤ
  | [] => 0
  | a::w => A w + (w.length:ℤ)*a
lemma app (p w : Word) :
    A (p++w) = A p + A w + w.length*p.sum := by
  induction p with
  | nil => simp [A]
  | cons x p ih => simp [A,ih]; ring

def Ready (p : Word) : Prop := ∃ x z, p=x++z ∧ z.sum=1 ∧ A z= -1
def score (p : Word) : Word → ℕ
  | [] => 0
  | x::w => (if x=1 ∧ Ready p then 1 else 0) + score (p++[x]) w

lemma ready_more (h : Ready p) (v : Word) : Ready (v++p) := by
  obtain ⟨x,z,rfl,a,b⟩ := h
  exact ⟨v++x,z,by simp,a,b⟩

lemma glue (p v w : Word) :
    score p (v++w) = score p v + score (p++v) w := by
  induction v generalizing p with
  | nil => simp [score]
  | cons x v ih => simp only [List.cons_append,score,ih,List.append_assoc,List.nil_append,add_assoc]

lemma mono (q p w : Word) : score p w ≤ score (q++p) w := by
  induction w generalizing p with
  | nil => simp [score]
  | cons a w ih =>
    rw [score,score, List.append_assoc]
    refine Nat.add_le_add ?_ (ih _)
    split
    · rename_i e
      rw [ite_eq_left ⟨e.1,ready_more e.2 q⟩]
    · exact Nat.zero_le _

lemma fresh (q w : Word) : score [] w ≤ score q w := by simpa using mono q [] w

def Ok (w : Word) := ∀ a ∈ w, a = 1 ∨ a = -1
def Fits (l h : ℤ) (w : Word) := ∀ x z : Word, w=x++z → l ≤ x.sum ∧ x.sum ≤ h
lemma both (hv : Ok v) (hw : Ok w) : Ok (v++w) := by
  intro a ha
  exact (List.mem_append.mp ha).elim (hv a) (hw a)

lemma fit (hv : Fits l h v) (hw : Fits (l-v.sum) (h-v.sum) w) : Fits l h (v++w) := by
  intro x z e
  rcases List.append_eq_append_iff.mp e with ⟨a,ha,ea⟩|⟨a,ha,ea⟩
  · have le := hw a z ea
    simp only [ha,List.sum_append] at *
    omega
  · apply hv x a
    exact ha

lemma widen {l' h' : ℤ} (a : l' ≤ l) (b : h ≤ h') (f : Fits l h w) : Fits l' h' w :=
  fun x z e => ⟨a.trans (f x z e).1,(f x z e).2.trans b⟩
lemma nil (a : l ≤ 0) (b : 0 ≤ h) : Fits l h [] := by
  intro x z e
  have eq := congrArg List.length e
  simp at eq
  have e0 : x=[] := List.length_eq_zero_iff.mp (by omega)
  simp [e0,a,b]
lemma push (a : l ≤ 0) (b : 0 ≤ h) (z : ℤ) (f : Fits (l-z) (h-z) w) : Fits l h (z::w) := by
  intro x y e
  cases x with
  | nil => simpa using And.intro a b
  | cons c xs =>
    simp only [List.cons_append,List.cons.injEq] at e
    have r := f xs y e.2
    simp only [List.sum_cons];omega

def rep (w : Word) : ℕ → Word
  | 0 => []
  | n+1 => w++rep w n
@[simp] lemma rep_len (w : Word) (n : ℕ) : (rep w n).length=n*w.length := by
  induction n <;> simp [rep, *,Nat.succ_mul,Nat.add_comm]
@[simp] lemma rep_sum (e : w.sum=0) (n : ℕ) : (rep w n).sum=0 := by
  induction n <;> simp [rep, *]
lemma rep_area (e : w.sum=0) (n : ℕ) : A (rep w n)=n*A w := by
  induction n with
  | zero => simp [rep,A]
  | succ n ih => rw [rep,app,ih,e];push_cast; ring
lemma rep_ok (hw : Ok w) (n : ℕ) : Ok (rep w n) := by
  induction n with
  | zero => simp [rep,Ok]
  | succ n ih => exact both hw ih
lemma rep_fit (e : w.sum=0) (hw : Fits l h w) (n : ℕ) : Fits l h (rep w n) := by
  induction n with
  | zero =>
    have z := hw [] w rfl
    exact nil z.1 z.2
  | succ n ih => exact fit hw (by simpa [e])
lemma rep_score (w p : Word) (n : ℕ) : n*score [] w ≤ score p (rep w n) := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    rw [rep,glue,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (fresh _ _) (ih _)
end
end Strip.Build
