import Mathlib

namespace FactorPoset

open Finset Relation

abbrev State := List ℕ

def mergeAt (xs : State) (i j : ℕ) : State :=
  (xs[i]?.getD 1 * xs[j]?.getD 1 :: ((xs.eraseIdx j).eraseIdx i)).insertionSort (· ≤ ·)

def covers (xs : State) : List State :=
  (List.range xs.length).flatMap fun i =>
    (List.range xs.length).filterMap fun j => if i < j then some (mergeAt xs i j) else none

def OneMerge (xs ys : State) : Prop := ys ∈ covers xs

def Coarsens (xs ys : State) : Prop := ReflTransGen OneMerge xs ys

theorem oneMerge_iff {xs ys : State} :
    OneMerge xs ys ↔ ∃ i j : ℕ, i < j ∧ j < xs.length ∧ mergeAt xs i j = ys := by
  unfold OneMerge covers
  simp only [List.mem_flatMap,List.mem_range,List.mem_filterMap]
  constructor
  · rintro ⟨i,hi,j,hj,h⟩
    split at h
    · rename_i hij
      exact ⟨i,j,hij,hj,Option.some.inj h⟩
    · contradiction
  · rintro ⟨i,j,hij,hj,rfl⟩
    exact ⟨i,hij.trans hj,j,hj,if_pos hij⟩

theorem oneMerge_length {xs ys : State} (h : OneMerge xs ys) : ys.length+1=xs.length := by
  obtain ⟨i,j,hij,hj,rfl⟩ := oneMerge_iff.mp h
  have he := List.length_eraseIdx_of_lt hj
  have hi : i < (xs.eraseIdx j).length := by rw [he]; omega
  rw [mergeAt,List.length_insertionSort,List.length_cons,List.length_eraseIdx_of_lt hi,he]
  omega

theorem coarsens_length_le {xs ys : State} (h : Coarsens xs ys) : ys.length ≤ xs.length := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih =>
    have h := oneMerge_length hstep
    omega

theorem coarsens_length_lt {xs ys : State} (h : Coarsens xs ys) (hne : ys≠xs) :
    ys.length < xs.length := by
  cases h with
  | refl => exact (hne rfl).elim
  | tail h hstep =>
    have h₁ := coarsens_length_le h
    have h₂ := oneMerge_length hstep
    omega

def depth : ℕ → State → Finset State
  | 0,xs => {xs}
  | k+1,xs => insert xs ((covers xs).toFinset.biUnion (depth k))

theorem mem_depth_sound {k : ℕ} {xs ys : State} (h : ys∈depth k xs) : Coarsens xs ys := by
  induction k generalizing xs ys with
  | zero =>
    have he : ys=xs := by simpa [depth] using h
    subst ys
    exact .refl
  | succ k ih =>
    simp only [depth,mem_insert,mem_biUnion,List.mem_toFinset] at h
    rcases h with rfl | ⟨zs,hz,hy⟩
    · exact .refl
    · exact (ih hy).head hz

theorem mem_depth_complete {k : ℕ} {xs ys : State} (hk : xs.length ≤ k) (h : Coarsens xs ys) :
    ys∈depth k xs := by
  induction k generalizing xs ys with
  | zero =>
    have hl := coarsens_length_le h
    have hx : xs=[] := List.eq_nil_of_length_eq_zero (by omega)
    have hy : ys=[] := List.eq_nil_of_length_eq_zero (by omega)
    simp [depth,hx,hy]
  | succ k ih =>
    rcases h.cases_head with rfl | ⟨z,hz,hy⟩
    · exact mem_insert_self ..
    · have hlen := oneMerge_length hz
      exact mem_insert_of_mem (mem_biUnion.mpr ⟨z,List.mem_toFinset.mpr hz,ih (by omega) hy⟩)

def strictCoarsenings (xs : State) : Finset State := (depth xs.length xs).erase xs

theorem mem_strictCoarsenings {xs ys : State} :
    ys∈strictCoarsenings xs ↔ ys≠xs ∧ Coarsens xs ys := by
  rw [strictCoarsenings,mem_erase]
  exact and_congr_right fun _ => ⟨mem_depth_sound,mem_depth_complete le_rfl⟩

/-- Upward Möbius inversion in the factorization poset. A proper coarsening has smaller length. -/
def mobiusFuel : ℕ → State → ℤ
  | 0,_ => 0
  | k+1,xs => if xs.length=1 then 1 else -∑ y ∈ strictCoarsenings xs, mobiusFuel k y

def mobiusTop (xs : State) : ℤ := mobiusFuel xs.length xs

end FactorPoset
