module

public import SquareBand
public import SquareFive
public import Mathlib.Data.Finset.Prod

@[expose] public section

/-!
# Counting losses with two possible obstructions

All first-five sums below refer to sorted lists. The fourth and fifth
coordinates can tie. Using a tuple rather than a set preserves repetitions.
-/

namespace SquareLists
open Finset

abbrev Front := ℕ × ℕ × ℕ × ℕ × ℕ

def fronts (n : ℕ) : Finset Front :=
  ((range n) ×ˢ (range n) ×ˢ (range n) ×ˢ (range n) ×ˢ (range n)).filter
    fun (a,x,b,y,c) => a ≥ x ∧ x ≥ b ∧ b ≥ y ∧ y ≥ c ∧ 2 ≤ c ∧ b+y+c = n

lemma front_iff {a x b y c n : ℕ} : (a,x,b,y,c) ∈ fronts n ↔
    a < n ∧ a ≥ x ∧ x ≥ b ∧ b ≥ y ∧ y ≥ c ∧ 2 ≤ c ∧ b+y+c = n := by
  simp only [fronts, mem_filter, mem_product, mem_range]
  omega

def frontCost : Front → ℤ
  | (a,x,b,y,c) => (a:ℤ)^2 + (x:ℤ)^2 + (b:ℤ)^2 + (y:ℤ)^2 + (c:ℤ)^2 - 5

def concatFront (f : Front) (zs : List ℕ) :=
  let (a,x,b,y,c) := f
  a :: x :: b :: y :: c :: zs

def fiveSlice (D : ℤ) (f : Front) :=
  concatFront f '' parts (D - frontCost f)

def fiveSlices (D : ℤ) (s : Finset Front) : Set (List ℕ) :=
  {xs | ∃ f ∈ s, xs ∈ fiveSlice D f}

noncomputable def correction (n : ℕ) (D : ℤ) :=
  ∑ f ∈ fronts n, P (D - frontCost f)

theorem sum_five (D : ℤ) (s : Finset Front) :
    (fiveSlices D s).Finite ∧
    (fiveSlices D s).ncard = ∑ f ∈ s, P (D - frontCost f) := by
  induction s using Finset.induction_on with
  | empty =>
    have he : fiveSlices D ∅ = ∅ := by ext; simp [fiveSlices]
    simp [he]
  | @insert f s h ih =>
    have hu : fiveSlices D (insert f s) = fiveSlice D f ∪ fiveSlices D s := by
      ext xs
      simp [fiveSlices, or_and_right, exists_or]
    have hd : Disjoint (fiveSlice D f) (fiveSlices D s) := by
      apply Set.disjoint_left.mpr
      rintro _ ⟨ys,_,rfl⟩ ⟨g,hg,ts,_,he⟩
      obtain ⟨a,x,b,y,c⟩ := f
      obtain ⟨p,q,r,t,u⟩ := g
      simp only [concatFront,List.cons.injEq] at he
      obtain ⟨rfl,rfl,rfl,rfl,rfl,_⟩ := he
      exact h hg
    have hf : (fiveSlice D f).Finite := (finite_parts _).image _
    have hs : (fiveSlice D f).ncard = P (D-frontCost f) := by
      apply Set.ncard_image_of_injective
      obtain ⟨a,x,b,y,c⟩ := f
      simp [concatFront,Function.Injective]
    rw [hu, Set.ncard_union_eq hd hf ih.1, hs, ih.2, Finset.sum_insert h]
    exact ⟨hf.union ih.1,rfl⟩

/-- Two obstructions cannot occur together in this range. -/
lemma exclusive {n a x b y c : ℕ} {zs : List ℕ}
    (h : broad n (deficit (a::x::b::y::c::zs))) (hz : ∀ z ∈ zs, 2 ≤ z)
    (hp : n ≤ a+x) (hf : n ≤ b+y+c) : False := by
  have ht := h.relax
  simp only [deficit] at ht
  have h1 := pow_le_pow_left₀ (Int.natCast_nonneg n) (show (n:ℤ) ≤ (a:ℤ)+x by omega) 2
  have h2 := pow_le_pow_left₀ (Int.natCast_nonneg n) (show (n:ℤ) ≤ (b:ℤ)+y+c by omega) 2
  linarith only [Shelf.positive hz,h1,h2,ht,sq_nonneg ((a:ℤ)-x),sq_nonneg ((b:ℤ)-y),
    sq_nonneg ((b:ℤ)-c),sq_nonneg ((y:ℤ)-c),sq_nonneg (n:ℤ)]

lemma pair_in_broad {n b : ℕ} {D : ℤ} (h : broad n D)
    {ys : List ℕ} (hy : ys ∈ parts (D - cost n b)) : ∀ x ∈ ys, x < b := by
  apply head_bound hy
  unfold cost
  linarith only [h.relax,sq_nonneg ((n:ℤ)-3*(b:ℤ)),sq_nonneg (n:ℤ)]

lemma front_in_broad {n a x b y c : ℕ} {D : ℤ} {zs : List ℕ} (h : broad n D)
    (hf : (a,x,b,y,c) ∈ fronts n)
    (hz : zs ∈ parts (D-frontCost (a,x,b,y,c))) : ∀ z ∈ zs, z < c := by
  apply head_bound hz
  obtain ⟨_,h₁,h₂,h₃,_,_,hn⟩ := front_iff.mp hf
  have he : (n:ℤ) = (b:ℤ)+y+c := by omega
  have hq : 2*(n:ℤ)^2 ≤ 3*((a:ℤ)^2+(x:ℤ)^2+(b:ℤ)^2+(y:ℤ)^2+2*(c:ℤ)^2) := by
    rw [he]
    have ha := pow_le_pow_left₀ (Int.natCast_nonneg b) (show (b:ℤ) ≤ a by omega) 2
    have hx := pow_le_pow_left₀ (Int.natCast_nonneg b) (show (b:ℤ) ≤ x by omega) 2
    linarith only [ha,hx,sq_nonneg ((b:ℤ)+y-2*c),
      mul_nonneg (Int.natCast_nonneg b) (show 0 ≤ (b:ℤ)-y by omega)]
  rw [frontCost]
  linarith only [h.relax,hq,sq_nonneg (n:ℤ)]

lemma pair_cases {n : ℕ} {D : ℤ} {xs : List ℕ} (h : broad n D) :
    xs ∈ slices n D (Icc 2 (n/2)) ↔
    xs ∈ parts D ∧ ∃ a x ys, xs = a :: x :: ys ∧ a+x = n := by
  constructor
  · rintro ⟨x,hx,ys,hy,rfl⟩
    rw [mem_Icc] at hx
    have ht := pair_in_broad h hy
    obtain ⟨hs,hu,hd⟩ := hy
    refine ⟨⟨?_,?_,?_⟩,n-x,x,ys,rfl,by omega⟩
    · rw [prepend,List.pairwise_cons,List.pairwise_cons,List.forall_mem_cons]
      exact ⟨⟨by omega,fun z hz => by have := ht z hz; omega⟩,fun z hz => (ht z hz).le,hs⟩
    · rw [prepend,List.forall_mem_cons,List.forall_mem_cons]
      exact ⟨by omega,hx.1,hu⟩
    · unfold cost at hd
      rw [prepend,deficit,deficit,hd,Nat.cast_sub (show x ≤ n by omega)]
      ring
  · rintro ⟨⟨hs,hu,he⟩,a,x,ys,rfl,hx⟩
    rw [List.pairwise_cons,List.pairwise_cons,List.forall_mem_cons] at hs
    rw [List.forall_mem_cons,List.forall_mem_cons] at hu
    have ha : a = n-x := by omega
    refine ⟨x,mem_Icc.mpr ⟨hu.2.1,by omega⟩,ys,⟨hs.2.2,hu.2.2,?_⟩,by rw [prepend,← ha]⟩
    rw [deficit,deficit,ha,Nat.cast_sub (by omega : x ≤ n)] at he
    unfold cost
    linarith

lemma front_cases {n : ℕ} {D : ℤ} {xs : List ℕ} (h : broad n D) :
    xs ∈ fiveSlices D (fronts n) ↔
    xs ∈ parts D ∧ ∃ a x b y c zs, xs = a :: x :: b :: y :: c :: zs ∧ b+y+c = n := by
  constructor
  · rintro ⟨⟨a,x,b,y,c⟩,hf,zs,hz,rfl⟩
    have ht := front_in_broad h hf hz
    obtain ⟨_,h₁,h₂,h₃,h₄,h₅,hn⟩ := front_iff.mp hf
    obtain ⟨hs,hu,hd⟩ := hz
    refine ⟨⟨?_,?_,?_⟩,a,x,b,y,c,zs,rfl,hn⟩
    · simp only [concatFront,List.pairwise_cons,List.forall_mem_cons]
      repeat' first | exact hs | constructor | omega | (intro z hm; have := ht z hm; omega)
    · simp only [concatFront,List.forall_mem_cons]
      exact ⟨by omega,by omega,by omega,by omega,h₅,hu⟩
    · simp only [concatFront,deficit,hd,frontCost]
      ring
  · rintro ⟨⟨hs,hu,he⟩,a,x,b,y,c,zs,rfl,hf⟩
    simp only [List.pairwise_cons,List.forall_mem_cons] at hs hu
    have ha : a < n := by
      by_contra! hh
      apply exclusive (n:=n) (a:=a) (x:=x) (b:=b) (y:=y) (c:=c) (zs:=zs) (he.symm ▸ h)
        hu.2.2.2.2.2 (by omega) hf.ge
    refine ⟨(a,x,b,y,c),front_iff.mpr ⟨ha,hs.1.1,hs.2.1.1,hs.2.2.1.1,hs.2.2.2.1.1,
      hu.2.2.2.2.1,hf⟩,zs,⟨hs.2.2.2.2.2,hu.2.2.2.2.2,?_⟩,rfl⟩
    simp only [deficit] at he
    rw [frontCost]
    linarith

lemma separate_losses {n : ℕ} {D : ℤ} (h : broad n D) :
    Disjoint (slices n D (Icc 2 (n/2))) (fiveSlices D (fronts n)) := by
  apply Set.disjoint_left.mpr
  intro xs h₁ h₂
  obtain ⟨⟨_,hu,he⟩,a,x,b,y,c,zs,rfl,hf⟩ := (front_cases h).mp h₂
  obtain ⟨_,p,q,ys,hp,hpq⟩ := (pair_cases h).mp h₁
  simp only [List.cons.injEq] at hp
  simp only [List.forall_mem_cons] at hu
  exact exclusive (he.symm ▸ h) hu.2.2.2.2.2 (by omega) hf.ge

/-- The two sorts of lost list are disjoint, each with an unrestricted tail. -/
theorem lost_all {n : ℕ} {D : ℤ} (h : broad n D) :
    family n D \ family (n-1) D = slices n D (Icc 2 (n/2)) ∪ fiveSlices D (fronts n) := by
  ext xs
  rw [Set.mem_union,pair_cases h,front_cases h,← and_or_left]
  constructor
  · rintro ⟨⟨hp,hf⟩,hg⟩
    have hb : broad n (deficit xs) := hp.2.2.symm ▸ h
    have hh := (five_test hp.1 hp.2.1 hb.grow).mp (by simpa using hf)
    have hl : ¬(shortPair n xs ∧ shortFive n xs) :=
      fun t => hg ⟨hp,(five_test hp.1 hp.2.1 hb).mpr t⟩
    refine ⟨hp,?_⟩
    by_cases h₁ : shortPair n xs
    · have hk : ¬ shortFive n xs := fun t => hl ⟨h₁,t⟩
      unfold shortFive at hk
      push Not at hk
      obtain ⟨a,x,b,y,c,zs,he,he'⟩ := hk
      have := hh.2 a x b y c zs he
      exact .inr ⟨a,x,b,y,c,zs,he,by omega⟩
    · unfold shortPair at h₁
      push Not at h₁
      obtain ⟨a,x,ys,he,he'⟩ := h₁
      have := hh.1 a x ys he
      exact .inl ⟨a,x,ys,he,by omega⟩
  · rintro ⟨hp,hx⟩
    have hb : broad n (deficit xs) := hp.2.2.symm ▸ h
    refine ⟨⟨hp,?_⟩,?_⟩
    · apply (show fits n n xs ↔ _ by simpa using five_test hp.1 hp.2.1 hb.grow).mpr
      rcases hx with ⟨a,x,ys,rfl,hax⟩|⟨a,x,b,y,c,zs,rfl,hf⟩
      · constructor
        · rintro i j ts he
          simp only [List.cons.injEq] at he
          omega
        · intro i j k l m rs he
          simp only [List.cons.injEq] at he
          obtain ⟨rfl,rfl,rfl⟩ := he
          have hu := hp.2.1
          simp only [List.forall_mem_cons] at hu
          by_contra! hz
          exact exclusive hb hu.2.2.2.2.2 hax.ge (by omega)
      · constructor
        · intro i j ts he
          simp only [List.cons.injEq] at he
          have hu := hp.2.1
          simp only [List.forall_mem_cons] at hu
          by_contra! hz
          exact exclusive hb hu.2.2.2.2.2 (by omega) hf.ge
        · intro i j k l m rs he
          simp only [List.cons.injEq] at he
          omega
    · intro ht
      have hl := (five_test hp.1 hp.2.1 hb).mp ht.2
      rcases hx with ⟨a,x,ys,he,hax⟩|⟨a,x,b,y,c,zs,he,hf⟩
      · have := hl.1 a x ys he; omega
      · have := hl.2 a x b y c zs he; omega

theorem broad_row {n : ℕ} {D : ℤ} (h : broad n D) :
    count n D = count (n-1) D + (∑ b ∈ Icc 2 (n/2), P (D - cost n b)) + correction n D := by
  have hsub : family (n-1) D ⊆ family n D := by
    rintro xs ⟨hp,hf⟩
    have hb : broad n (deficit xs) := hp.2.2.symm ▸ h
    obtain ⟨h₁,h₂⟩ := (five_test hp.1 hp.2.1 hb).mp hf
    refine ⟨hp,?_⟩
    simpa using (five_test hp.1 hp.2.1 hb.grow).mpr
      ⟨fun a x ys he => (h₁ a x ys he).trans (Nat.lt_succ_self _),
       fun a x b y c zs he => (h₂ a x b y c zs he).trans (Nat.lt_succ_self _)⟩
  have hne : family (n-1) D ∪ (family n D \ family (n-1) D) = family n D :=
    Set.union_sdiff_cancel hsub
  have hd : Disjoint (family (n-1) D) (family n D \ family (n-1) D) :=
    Set.disjoint_left.mpr (fun _ hx hy => hy.2 hx)
  have hw := Set.ncard_union_eq hd (family_finite _ _) ((family_finite _ _).subset
    fun _ hx => hx.1)
  rw [hne,lost_all h,Set.ncard_union_eq (separate_losses h) (sum_slices _ _ _).1
    (sum_five _ _).1,(sum_slices _ _ _).2,(sum_five _ _).2,← Nat.add_assoc] at hw
  exact hw

theorem broad_profile {n r : ℕ} (h : broad n (edge n + r)) :
    count n (edge n + r) = count (n-1) (edge n + r) + profile (n%2) r +
      correction n (edge n + r) := by
  rw [broad_row h,sum_cost_profile ⟨by have := h.1; omega,by linarith [h.relax]⟩]

end SquareLists
