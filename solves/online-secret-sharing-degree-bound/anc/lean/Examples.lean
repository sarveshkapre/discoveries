import OnlineSharing

/-! # Examples using just the public import

Small boundaries, a concrete field, and the distinction between cost
and the number of whole symbols in a packet.
-/
open OnlineSharing Hyper

section Hundred
private instance : Fact (Nat.Prime 101) := ⟨by decide⟩

private def label (i : Fin 100) : ZMod 101 := i.val

private theorem distinct : Function.Injective label := by
  intro i j h
  have e := congrArg ZMod.val h
  unfold label at e
  rw [ZMod.val_natCast_of_lt (by omega : i.val < 101),
    ZMod.val_natCast_of_lt (by omega : j.val < 101)] at e
  exact Fin.ext e

-- One triple and two pairs. Saving a whole symbol first becomes possible at 195.
example : SymbolBound (ThreeGroups.Shape (n:=100)) 2 101 195 1 := by
  simpa only [ZMod.card] using Three.symbols (by decide : 4 ≤ 100) distinct
    (by decide : (2:ZMod 101) ≠ 0)

-- The smallest three-group example, over five elements.
example : SymbolBound (ThreeGroups.Shape (n:=4)) 2 5 3 1 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨z⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 4) ≤ Fintype.card (ZMod 5) by rw [Fintype.card_fin,ZMod.card]; decide)
  simpa only [ZMod.card] using Three.symbols le_rfl z.injective (by decide : (2:ZMod 5) ≠ 0)

-- Over a slightly larger field, 196 symbols suffice and 391 are sent.
example : SymbolBound (fun T : Family 100 ↦ Valid T 2) 2 103 196 1 := by
  let : Fact (Nat.Prime 103) := ⟨by decide⟩
  simpa only [ZMod.card] using Incidence.one_saved 100 (by decide) (ZMod 103)
    (by rw [ZMod.card]; decide)

-- A 197-symbol secret and packets of length at most 393.
example : SymbolBound (fun T : Family 100 ↦ Valid T 2) 2 101 197 1 := by
  simpa only [ZMod.card] using Lines.one_saved distinct (by decide : 2 ≤ 2)

-- Ten incidences and a 396-symbol secret. 10 × 396 − 10 = 3950.
example : SymbolBound (fun T : Family 100 ↦ Valid T 10) 10 101 396 10 := by
  simpa only [ZMod.card] using Degree.proportional distinct (by decide) (by decide : 2 ≤ 10)

-- Any alphabet of size ≥ 2. Linearity is absent from both converses.
example {K q : ℕ} (hk : 0 < K) (hq : 2 ≤ q)
    (h : SymbolBound (ThreeGroups.Shape (n:=100)) 2 q K 1) : 195 ≤ K :=
  length_needed (by decide) hk hq h

example {q : ℕ} (hq : 2 ≤ q) :
    ¬ SymbolBound (ThreeGroups.Shape (n:=100)) 2 q 196 2 :=
  no_second (n:=100) (by decide) hq
end Hundred

example : 1/196 ≤ universalSaving 100 ∧ universalSaving 100 ≤ 4/777 ∧
    informedSaving 100 ≤ 1/194 := by
  obtain ⟨a,b,_,_,c⟩ := guarantees (n:=100) (by decide)
  norm_num at a b c ⊢
  exact ⟨a,b,c⟩

example (δ : ℝ) : PairBridge.uniform 7 δ ↔ universal 7 2 (2-δ) :=
  common_iff_two le_rfl

example (δ : ℝ) (h : Tailored 7 2 (2-δ)) : universal 7 3 (3-δ) := by
  simpa using higher (by decide) (by decide : 3 ≤ 3) h

example : graphPrice 5 = 7/4 := by norm_num [graphPrice]

example (t : ℝ) (h : ThreeGroups.Common 5 t) : 30/17 ≤ t := triple_five h

example : Five.OfflineCap 0 (3/2) := (Five.offline 0).1

-- The smallest size at which the three denominators are consecutive.
example : SymbolBound (fun T : Family 5 ↦ Valid T 2) 2 7 6 1 := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  simpa only [ZMod.card] using Incidence.one_saved 5 (by decide) (ZMod 7)
    (by rw [ZMod.card])

example {F U V K : Type} [Field F] [AddCommGroup U] [Module F U]
    [AddCommGroup V] [Module F V] [AddCommGroup K] [Module F K]
    [FiniteDimensional F V] [FiniteDimensional F K] (D : OnlineLinear.Scheme F 5 U V K)
    (b : ℕ) (h : ∀ T, OnlineLinear.Small T → D.Works T b)
    (save : b+1 ≤ 2*Module.finrank F K) : 6 ≤ Module.finrank F K :=
  OnlineLinear.linear_limit le_rfl h save

-- At four participants a common policy has an exact unrestricted price.
example (t : ℝ) : universal 4 2 t ↔ 5/3 ≤ t := by
  rw [ShortTable.optimal (by decide) le_rfl]
  norm_num

-- The finite checker accepts both translations of a single masked pair.
-- It rejects an incorrect decoder, an omitted team and a broken translation.
section Validation
open ShortTable

private noncomputable def checkPair := certifies 1 1 Two.menu [[0,1]]
example : checkPair ⟨[[[0,1]]], [([0],[]),([1],[[0]])]⟩ = true := by decide +kernel
example : checkPair ⟨[[[1]]], [([0],[]),([1],[[0]])]⟩ = false := by decide +kernel
example : checkPair ⟨[[[0,1]]], [([0],[])]⟩ = false := by decide +kernel
example : checkPair ⟨[[[0,1]]], [([0],[]),([1],[])]⟩ = false := by decide +kernel

end Validation

section RegularGrid
open Layered

-- A concrete gap on a three-partite, three-uniform, three-regular example.
-- The address space is a 5 by 5 square in each part.
example (e : Site 3 1 5 ≃ Fin 75) :
    Regular (grid e) 3 3 ∧ ExactOffline (grid e) 3 ∧
    ∀ t, OnFamily (grid e) t → 66/23 ≤ t := by
  have w : Wide 3 5 := ⟨by decide,by decide⟩
  refine ⟨geometry e w,exact_offline e w,?_⟩
  intro t cap
  have z := online e w (m:=43) (by decide) cap
  have c := StarPrefix.twice_pairs 3
  norm_num at c z
  nlinarith only [c,z]

-- The missing inner directions at degree two cause no exceptional case.
example (e : Site 2 0 3 ≃ Fin 6) :
    Regular (grid e) 2 2 ∧ ExactOffline (grid e) 2 := by
  have w : Wide 2 3 := ⟨by decide,by decide⟩
  exact ⟨geometry e w,exact_offline e w⟩

example (N : ℕ) :
    ∃ n : ℕ, ∃ _ : NeZero n, N ≤ n ∧ ∃ T : Family n,
      Regular T 4 7 ∧ ExactOffline T 7 ∧ NearDegree T 7 (1/100) :=
  extremal (by decide) (by decide) (by norm_num) N
end RegularGrid
