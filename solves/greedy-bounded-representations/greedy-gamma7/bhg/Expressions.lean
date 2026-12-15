import Packing

open Polynomial GreedyQuasipolynomial GreedyQuasipolynomial.BoundedPresburger

namespace BoundedGreedy

structure Expr (n : ℕ) where
  c : Polynomial ℤ
  a : Fin n → Polynomial ℤ

namespace Expr

variable {n : ℕ}
noncomputable section
def run (e : Expr n) (t : ℕ) (v : VectorN n) : ℤ := evalAffine e.c e.a t v
def con (c : Polynomial ℤ) : Expr n := ⟨c,fun _ => 0⟩
def coord (i : Fin n) (p : Polynomial ℤ) : Expr n := ⟨0,only i p⟩
def plus (e f : Expr n) : Expr n := ⟨e.c+f.c,fun i => e.a i+f.a i⟩
def minus (e f : Expr n) : Expr n := ⟨e.c-f.c,fun i => e.a i-f.a i⟩
def total {α : Type} [Fintype α] (e : α → Expr n) : Expr n :=
  ⟨∑ i,(e i).c,fun j => ∑ i,(e i).a j⟩
def eq (e f : Expr n) : Formula n := .eqZero (e.minus f).c (e.minus f).a
def le (e f : Expr n) : Formula n := .nonneg (f.minus e).c (f.minus e).a

@[simp] theorem run_con (p : Polynomial ℤ) (t : ℕ) (v : VectorN n) :
    run (con p) t v = p.eval (t:ℤ) := by simp [run,con,evalAffine]

@[simp] theorem run_coord (i : Fin n) (p : Polynomial ℤ) (t : ℕ) (v : VectorN n) :
    run (coord i p) t v = p.eval (t:ℤ) * (v i:ℤ) := by simp [run,coord,evalAffine]

@[simp] theorem run_plus (e f : Expr n) (t : ℕ) (v : VectorN n) :
    run (e.plus f) t v = run e t v + run f t v := by
  simp only [run,plus,evalAffine,eval_add,add_mul,Finset.sum_add_distrib]
  ring

@[simp] theorem run_minus (e f : Expr n) (t : ℕ) (v : VectorN n) :
    run (e.minus f) t v = run e t v - run f t v := by
  simp only [run,minus,evalAffine,eval_sub,sub_mul,Finset.sum_sub_distrib]
  ring

@[simp] theorem run_total {α : Type} [Fintype α] (e : α → Expr n) (t : ℕ) (v : VectorN n) :
    run (total e) t v = ∑ i, run (e i) t v := by
  simp only [run,total,evalAffine,eval_finsetSum,Finset.sum_mul,Finset.sum_add_distrib]
  rw [Finset.sum_comm (s:=Finset.univ (α:=Fin n))]

@[simp] theorem holds_eq (e f : Expr n) (t w : ℕ) (v : VectorN n) :
    Holds (e.eq f) t w v ↔ run e t v = run f t v := by
  change (e.minus f).run t v = 0 ↔ _
  rw [run_minus,sub_eq_zero]

@[simp] theorem holds_le (e f : Expr n) (t w : ℕ) (v : VectorN n) :
    Holds (e.le f) t w v ↔ run e t v ≤ run f t v := by
  change 0 ≤ (f.minus e).run t v ↔ _
  rw [run_minus,sub_nonneg]
end
end Expr

noncomputable section
open Expr

def truth {n : ℕ} (P : Prop) : Formula n := by
  classical
  exact if P then (con 0).eq (con 0) else (con 0).eq (con 1)

@[simp] theorem holds_truth {n : ℕ} (P : Prop) (t w : ℕ) (v : VectorN n) :
    Holds (truth P) t w v ↔ P := by
  by_cases hp : P <;> simp [truth,hp]

def allList {n : ℕ} {α : Type} (f : α → Formula n) : List α → Formula n
  | [] => truth True
  | a::l => .and (f a) (allList f l)

theorem holds_list {n : ℕ} {α : Type} (f : α → Formula n) (l : List α) (t w : ℕ) (v : VectorN n) :
    Holds (allList f l) t w v ↔ ∀ a ∈ l, Holds (f a) t w v := by
  induction l with
  | nil => simp [allList]
  | cons a l ih =>
    rw [allList,Holds,ih]
    simp

def every {n : ℕ} {α : Type} [Fintype α] (f : α → Formula n) :=
  allList f Finset.univ.toList

@[simp] theorem holds_every {n : ℕ} {α : Type} [Fintype α] (f : α → Formula n) (t w : ℕ) (v : VectorN n) :
    Holds (every f) t w v ↔ ∀ a, Holds (f a) t w v := by simp [every,holds_list]

def implies {n : ℕ} (f g : Formula n) : Formula n := .not (.and f (.not g))

@[simp] theorem holds_implies {n : ℕ} (f g : Formula n) (t w : ℕ) (v : VectorN n) :
    Holds (implies f g) t w v ↔ (Holds f t w v → Holds g t w v) := by
  simp [implies,Holds]

end
end BoundedGreedy
