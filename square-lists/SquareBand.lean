module

public import A226912
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-!
# The row difference next to the stable region

Use deficit rather than number of tiles as the column index. Throughout
the band the lists lost on shrinking the board are exactly the disjoint
images of unrestricted partitions under the operation of prepending
(n−b,b). The second largest side b is visible in the output.
-/

namespace SquareLists
open Finset

def family (w : ℕ) (D : ℤ) : Set (List ℕ) :=
  {xs | xs ∈ parts D ∧ fits w w xs}

noncomputable def count (w : ℕ) (D : ℤ) := (family w D).ncard

noncomputable def P (D : ℤ) := (parts D).ncard

lemma family_finite (w : ℕ) (D : ℤ) : (family w D).Finite :=
  (finite_parts D).subset fun _ h => h.1

lemma triangle (n k : ℕ) : T n k = count n ((n : ℤ)^2 - k) := by
  unfold T count
  congr 1
  ext xs
  simp only [family, parts, lists, Set.mem_ofPred_eq, eq_sub_iff_add_eq, and_assoc]

/-- The stable values count unrestricted partitions into parts s²−1. -/
theorem unrestricted {n k : ℕ} (hn : 7 ≤ n) (hk : n^2/2 + 3 ≤ k) :
    T n k = P ((n:ℤ)^2 - k) := by
  rw [T, all_parts hn hk, P]

def cost (n b : ℕ) : ℤ := ((n:ℤ)-b)^2 + (b:ℤ)^2 - 2

def prepend (n b : ℕ) (ys : List ℕ) := (n-b) :: b :: ys

def slice (n : ℕ) (D : ℤ) (b : ℕ) : Set (List ℕ) :=
  prepend n b '' parts (D - cost n b)

private lemma slice_size (n : ℕ) (D : ℤ) (b : ℕ) :
    (slice n D b).ncard = P (D - cost n b) := by
  apply Set.ncard_image_of_injective
  intro x y h
  simpa [prepend] using h

lemma part_nonneg {D : ℤ} {ys : List ℕ} (hy : ys ∈ parts D) : 0 ≤ D := by
  obtain ⟨hs,hu,rfl⟩ := hy
  clear hs
  induction ys with
  | nil => rw [deficit]
  | cons x ys ih =>
    rw [List.forall_mem_cons] at hu
    rw [deficit]
    have h : (2:ℤ) ≤ x := by exact_mod_cast hu.1
    nlinarith [ih hu.2]

theorem head_bound {ys : List ℕ} {b : ℕ} {d : ℤ} (h : ys ∈ parts d)
    (hb : (b:ℤ)^2 - 1 > d) : ∀ t ∈ ys, t < b := by
  obtain ⟨hs,hu,rfl⟩ := h
  cases ys with
  | nil => simp
  | cons a ys =>
    rw [List.pairwise_cons] at hs
    rw [List.forall_mem_cons] at hu
    rw [deficit] at hb
    have hpos : 0 ≤ deficit ys := part_nonneg (ys := ys) ⟨hs.2,hu.2,rfl⟩
    have ha : a < b := by
      by_contra! h
      have h' : (b:ℤ) ≤ a := by omega
      nlinarith [Int.natCast_nonneg b]
    exact List.forall_mem_cons.mpr ⟨ha,fun t ht => lt_of_le_of_lt (hs.1 t ht) ha⟩

/-- An unrestricted tail fits below the second side automatically. -/
theorem tail_short {n b : ℕ} {D : ℤ} {ys : List ℕ}
    (h : band n D) (hy : ys ∈ parts (D - cost n b)) : ∀ x ∈ ys, x < b := by
  apply head_bound hy
  have hn : (12:ℤ) ≤ n := by exact_mod_cast h.1
  unfold cost
  nlinarith [h.relax, sq_nonneg ((n:ℤ)-3*(b:ℤ)), sq_nonneg ((n:ℤ)-12)]

lemma slice_exact {n b : ℕ} {D : ℤ} (h : band n D)
    (hb : b ∈ Icc 2 (n/2)) {xs : List ℕ} (hx : xs ∈ slice n D b) :
    xs ∈ family n D ∧ xs ∉ family (n-1) D := by
  obtain ⟨h1,h2⟩ := mem_Icc.mp hb
  obtain ⟨ys,hy,rfl⟩ := hx
  have ht := tail_short h hy
  obtain ⟨hs,hu,hd⟩ := hy
  have hba : b ≤ n-b := by omega
  have hs' : (prepend n b ys).Pairwise (· ≥ ·) := by
    rw [prepend, List.pairwise_cons, List.pairwise_cons, List.forall_mem_cons]
    exact ⟨⟨hba, fun t h => (ht t h).le.trans hba⟩, fun t h => (ht t h).le, hs⟩
  have hu' : ∀ x ∈ prepend n b ys, 2 ≤ x := by
    rw [prepend, List.forall_mem_cons, List.forall_mem_cons]
    exact ⟨h1.trans hba,h1,hu⟩
  have he : deficit (prepend n b ys) = D := by
    rw [prepend, deficit, deficit, hd, cost, Nat.cast_sub (by omega : b ≤ n)]
    ring
  have hband : band (n+1) (deficit (prepend n b ys)) := he.symm ▸ h.grow
  have hf : fits n n (prepend n b ys) := by
    apply (band_criterion hs' hu' hband).mpr
    intro a' b' zs h'
    simp only [prepend, List.cons.injEq] at h'
    omega
  refine ⟨⟨⟨hs',hu',he⟩,hf⟩,?_⟩
  intro hg
  have := pair_necessary hg.2 (n-b) b ys rfl
  omega

def slices (n : ℕ) (D : ℤ) (s : Finset ℕ) : Set (List ℕ) :=
  {xs | ∃ b ∈ s, xs ∈ slice n D b}

lemma sum_slices (n : ℕ) (D : ℤ) (s : Finset ℕ) :
    (slices n D s).Finite ∧ (slices n D s).ncard = ∑ b ∈ s, P (D - cost n b) := by
  induction s using Finset.induction_on with
  | empty =>
    have he : slices n D ∅ = ∅ := by ext; simp [slices]
    simp [he]
  | @insert b s hb ih =>
    have hu : slices n D (insert b s) = slice n D b ∪ slices n D s := by
      ext xs
      simp [slices, or_and_right, exists_or]
    have hd : Disjoint (slice n D b) (slices n D s) := by
      apply Set.disjoint_left.mpr
      rintro _ ⟨ys,_,rfl⟩ ⟨c,hc,ts,_,he⟩
      simp only [prepend,List.cons.injEq] at he
      exact hb (he.2.1 ▸ hc)
    have hf : (slice n D b).Finite := (finite_parts _).image _
    rw [hu, Set.ncard_union_eq hd hf ih.1, slice_size, ih.2, Finset.sum_insert hb]
    exact ⟨hf.union ih.1,rfl⟩

/-- The portion lost on shrinking the board has no exclusions on the tail. -/
theorem lost_lists {n : ℕ} {D : ℤ} (h : band n D) :
    family n D \ family (n-1) D = slices n D (Icc 2 (n/2)) := by
  ext xs
  constructor
  · rintro ⟨⟨⟨hs,hu,he⟩,hf⟩,hg⟩
    have hb : band n (deficit xs) := he.symm ▸ h
    have hh : ¬ shortPair n xs := by
      intro hi
      exact hg ⟨⟨hs,hu,he⟩,(band_criterion hs hu hb).mpr hi⟩
    unfold shortPair at hh
    push Not at hh
    obtain ⟨a,b,ys,rfl,hab⟩ := hh
    have ht := pair_necessary hf a b ys rfl
    rw [List.pairwise_cons, List.forall_mem_cons, List.pairwise_cons] at hs
    rw [List.forall_mem_cons,List.forall_mem_cons] at hu
    have ha : a = n-b := by omega
    refine ⟨b,mem_Icc.mpr ⟨hu.2.1,by omega⟩,ys,⟨hs.2.2,hu.2.2,?_⟩,by rw [prepend,← ha]⟩
    rw [deficit,deficit,ha,Nat.cast_sub (by omega : b ≤ n)] at he
    unfold cost
    linarith
  · rintro ⟨b,hb,hx⟩
    exact slice_exact h hb hx

private theorem count_union {n : ℕ} {D : ℤ} (h : band n D) :
    count n D = count (n-1) D + (family n D \ family (n-1) D).ncard := by
  have hsub : family (n-1) D ⊆ family n D := by
    rintro xs ⟨⟨hs,hu,he⟩,hf⟩
    have hb : band n (deficit xs) := he.symm ▸ h
    refine ⟨⟨hs,hu,he⟩,(band_criterion hs hu hb.grow).mpr ?_⟩
    intro a b ys he'
    exact Nat.lt_succ_of_le ((pair_necessary hf a b ys he').trans (Nat.sub_le _ _))
  have hun : family (n-1) D ∪ (family n D \ family (n-1) D) = family n D :=
    Set.union_sdiff_cancel hsub
  have hd : Disjoint (family (n-1) D) (family n D \ family (n-1) D) :=
    Set.disjoint_left.mpr (fun _ hx hy => hy.2 hx)
  exact (congrArg Set.ncard hun.symm).trans (Set.ncard_union_eq hd (family_finite _ _) ((family_finite _ _).subset
    fun _ hx => hx.1))

/-- An exact convolution for every row difference in the quadratic band. -/
theorem row_difference {n : ℕ} {D : ℤ} (h : band n D) :
    count n D = count (n-1) D + ∑ b ∈ Icc 2 (n/2), P (D - cost n b) := by
  rw [count_union h, lost_lists h, (sum_slices _ _ _).2]

lemma P_neg {D : ℤ} (h : D < 0) : P D = 0 := by
  have he : parts D = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ hx =>
    h.not_ge (part_nonneg hx)
  simp [P,he]

lemma P_zero : P 0 = 1 := by
  apply Set.ncard_eq_one.mpr
  refine ⟨[],?_⟩
  ext xs
  constructor
  · rintro ⟨hs,hu,he⟩
    cases xs with
    | nil => rfl
    | cons x xs =>
      exfalso
      rw [List.pairwise_cons] at hs
      rw [List.forall_mem_cons] at hu
      have hx : (2:ℤ) ≤ x := by exact_mod_cast hu.1
      have hp : 0 ≤ deficit xs := part_nonneg (ys := xs) ⟨hs.2,hu.2,rfl⟩
      rw [deficit] at he
      nlinarith
  · rintro rfl
    simp [parts, deficit]

/-- First deficit at which the two rows differ. -/
def edge (n : ℕ) : ℤ := cost n (n/2)

lemma twice_edge (n : ℕ) :
    2 * edge n + 4 = (n:ℤ)^2 + ((n%2:ℕ):ℤ) := by
  have h : (n:ℤ) = 2*((n/2:ℕ):ℤ)+((n%2:ℕ):ℤ) := by omega
  have h0 : ((n%2:ℕ):ℤ) = 0 ∨ ((n%2:ℕ):ℤ) = 1 := by omega
  unfold edge cost
  rw [h]
  rcases h0 with h0|h0 <;> rw [h0] <;> ring

lemma edge_column (n : ℕ) : (n:ℤ)^2 - ((n^2 / 2 + 2 : ℕ):ℤ) = edge n := by
  have he := twice_edge n
  have hm : ((n^2%2:ℕ):ℤ) = ((n%2:ℕ):ℤ) := by
    rw [sq, Nat.mul_mod]
    have : n%2 = 0 ∨ n%2 = 1 := by omega
    rcases this with h|h <;> rw [h]
  have hh : (n:ℤ)^2 = 2*((n^2/2:ℕ):ℤ)+((n^2%2:ℕ):ℤ) := by
    rw [← Nat.cast_pow]
    omega
  rw [Nat.cast_add, Nat.cast_ofNat]
  linarith only [he,hm,hh]

def shiftWeight (ε j : ℕ) : ℤ := 2*(j:ℤ)*(j+ε)

/-- Profile in column r, counting from the first unequal diagonal. -/
noncomputable def profile (ε r : ℕ) : ℕ := ∑ j ∈ range (r+1), P ((r:ℤ) - shiftWeight ε j)

lemma shift_cost {n b : ℕ} (hb : b ≤ n/2) :
    cost n b = edge n + shiftWeight (n%2) (n/2-b) := by
  have h : (n:ℤ) = 2*((n/2:ℕ):ℤ)+((n%2:ℕ):ℤ) := by omega
  unfold edge cost shiftWeight
  rw [Nat.cast_sub hb, h]
  ring

private lemma profile_bound {n r : ℕ} (h : 12 ≤ n ∧ 25*(edge n+(r:ℤ)+2) < 14*(n:ℤ)^2) {j : ℕ}
    (hj : n/2-1 ≤ j) : (r:ℤ) < shiftWeight (n%2) j := by
  have h1 := h.2
  have h2 := twice_edge n
  have hl : (12:ℤ) ≤ n := by exact_mod_cast h.1
  have he : (n:ℤ) ≤ 2*(j:ℤ)+3 := by omega
  have hh : (n:ℤ) ≤ 3*(j:ℤ) := by omega
  have hu := pow_le_pow_left₀ (Int.natCast_nonneg _) hh 2
  unfold shiftWeight
  linarith only [hu,h1,h2,Int.natCast_nonneg (n%2),
    mul_nonneg (Int.natCast_nonneg j) (Int.natCast_nonneg (n%2)),sq_nonneg (j:ℤ)]

private lemma profile_range {n r : ℕ} (h : 12 ≤ n ∧ 25*(edge n+(r:ℤ)+2) < 14*(n:ℤ)^2) :
    (∑ j ∈ range (n/2-1), P ((r:ℤ) - shiftWeight (n%2) j)) = profile (n%2) r := by
  unfold profile
  rcases le_total (n/2-1) (r+1) with hl|hl
  · apply sum_subset (range_mono hl)
    intro j _ hj
    exact P_neg (sub_neg.mpr (profile_bound h (not_lt.mp (mt mem_range.mpr hj))))
  · symm
    apply sum_subset (range_mono hl)
    intro j _ hj
    have hj' : (r:ℤ) < j := by simp only [mem_range] at hj; omega
    apply P_neg
    unfold shiftWeight
    nlinarith [Int.natCast_nonneg r, mul_nonneg (Int.natCast_nonneg j)
      (Int.natCast_nonneg (n%2))]

/-- Reindexing a pair by the distance of the second side from n/2. -/
theorem sum_cost_profile {n r : ℕ} (h : 12 ≤ n ∧ 25*(edge n+(r:ℤ)+2) < 14*(n:ℤ)^2) :
    (∑ b ∈ Icc 2 (n/2), P (edge n + r - cost n b)) = profile (n%2) r := by
  rw [← profile_range h]
  apply sum_bij' (fun b _ => n/2-b) (fun j _ => n/2-j)
  · intro b hb; rw [mem_Icc] at hb; rw [mem_range]; omega
  · intro j hj; rw [mem_range] at hj; rw [mem_Icc]; omega
  · intro b hb; rw [mem_Icc] at hb; omega
  · intro j hj; rw [mem_range] at hj; omega
  · intro b hb
    rw [shift_cost (mem_Icc.mp hb).2]
    congr 1
    ring

/-- All rows of a given parity have exactly the same difference profile in the band. -/
theorem parity_profile {n r : ℕ} (h : band n (edge n + r)) :
    count n (edge n + r) = count (n-1) (edge n + r) + profile (n%2) r := by
  rw [row_difference h, sum_cost_profile ⟨h.1,by linarith [h.relax,sq_nonneg (n:ℤ)]⟩]

theorem edge_jump {n : ℕ} (hn : 12 ≤ n) :
    count n (edge n) = count (n-1) (edge n) + 1 := by
  have hb : band n (edge n + ↑(0:ℕ)) := by
    refine ⟨hn,.inl ?_⟩
    have := twice_edge n
    omega
  simpa [profile,shiftWeight,P_zero] using parity_profile hb

theorem triangle_edge {n : ℕ} (hn : 12 ≤ n) :
    T n (n^2/2+2) = T (n-1) (n^2/2+3-2*n) + 1 := by
  have hh : 2*n ≤ n^2/2+3 := by
    have : 4*n ≤ n^2 := by nlinarith
    omega
  have he := edge_column n
  rw [triangle, triangle, he, edge_jump hn, Nat.cast_sub hh,
    Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one, Nat.cast_add, Nat.cast_ofNat, Nat.cast_mul,
    Nat.cast_ofNat]
  rw [Nat.cast_add, Nat.cast_ofNat] at he
  congr 2
  linarith

end SquareLists
