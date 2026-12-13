import PackedCount

namespace OMA.Lozenge

open Finset

instance (n : ℕ) : LinearOrder (Anchor n) :=
  LinearOrder.lift' (fun p => (toLex (p.val.1, toLex p.val.2) : Fin n ×ₗ (Fin n ×ₗ Fin n))) (by
    intro p q h
    apply Subtype.ext
    exact Prod.ext (congrArg Prod.fst (toLex.injective h))
      (toLex.injective (congrArg Prod.snd (toLex.injective h))))

def candidateOrbits (n : ℕ) : Finset (Anchor n) := univ.filter orbitInternallyCompatible

def candidatePacked (n : ℕ) : Finset PackedScore := (candidateOrbits n).map (packedScore n)

def rotationCount (n : ℕ) : ℕ := Counting.count3 packedCompatible (candidatePacked n)

theorem orbitSetCard (n : ℕ) : Fintype.card (OrbitSet n 3) = rotationCount n := by
  rw [rotationCount, candidatePacked, ← Counting.count3_correct packedCompatible_swap,
    goodSubsets_map_card (packedScore n) packedKey]
  rw [← Fintype.card_coe]
  apply Fintype.card_congr
  refine ⟨fun s => ⟨s.val, ?_⟩, fun s => ⟨s.val, ?_⟩, fun _ => rfl, fun _ => rfl⟩
  · refine Counting.mem_goodSubsets.mpr ⟨fun p hp => ?_, s.property.1, s.property.2.2⟩
    exact mem_filter.mpr ⟨mem_univ _, s.property.2.1 _ hp⟩
  · have h := Counting.mem_goodSubsets.mp s.property
    exact ⟨h.2.1, (fun p hp => (mem_filter.mp (h.1 hp)).2), h.2.2⟩

theorem tilings_modEq_rotationCount (n : ℕ) : tilings n 9 ≡ rotationCount n [MOD 3] :=
  (orbitSetCard n) ▸ card_modEq_orbitSet n 3

def edgeRow (s : Finset PackedScore) (a : PackedScore) : Finset (PackedScore × PackedScore) :=
  (s.filter (fun b => a < b ∧ ¬ packedCompatible a b)).map
    ⟨fun b => (a,b), by intro b c h; exact congrArg Prod.snd h⟩

theorem mem_edgeRow {s : Finset PackedScore} {a : PackedScore} {e : PackedScore × PackedScore} :
    e ∈ edgeRow s a ↔ e.1 = a ∧ e.2 ∈ s ∧ e.1 < e.2 ∧ ¬ packedCompatible e.1 e.2 := by
  constructor
  · rintro he
    obtain ⟨b,hb,rfl⟩ := mem_map.mp he
    exact ⟨rfl,(mem_filter.mp hb).1,(mem_filter.mp hb).2⟩
  · rcases e with ⟨b,c⟩
    rintro ⟨rfl,hc,hlt,hn⟩
    exact mem_map.mpr ⟨c,mem_filter.mpr ⟨hc,hlt,hn⟩,rfl⟩

def sparseConflicts (s : Finset PackedScore) : Finset (PackedScore × PackedScore) :=
  s.disjiUnion (edgeRow s) (by
    intro a _ b _ hab
    apply disjoint_left.mpr
    intro e ha hb
    exact hab ((mem_edgeRow.mp ha).1.symm.trans (mem_edgeRow.mp hb).1))

theorem conflictPairs_sparse (s : Finset PackedScore) :
    Counting.conflictPairs packedCompatible s = sparseConflicts s := by
  ext e
  constructor
  · intro he
    obtain ⟨hp,hlt,hn⟩ := mem_filter.mp he
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    exact mem_disjiUnion.mpr ⟨e.1,ha,mem_edgeRow.mpr ⟨rfl,hb,hlt,hn⟩⟩
  · intro he
    obtain ⟨a,ha,he⟩ := mem_disjiUnion.mp he
    obtain ⟨heq,hb,hlt,hn⟩ := mem_edgeRow.mp he
    exact mem_filter.mpr ⟨mem_product.mpr ⟨heq.symm ▸ ha,hb⟩,hlt,hn⟩

end OMA.Lozenge
