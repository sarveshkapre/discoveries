import SeamWeight

/-! The entire window has a single maximizing pair, without relying on
    concavity of the continuous relaxation. -/
namespace UniquePair
open SeamWeight Finset

def Best (r s : ℕ) (u : ℝ) : Prop :=
  ∀ i j : ℕ, W i j u ≤ W r s u

lemma box {u : ℝ} (lo : 36.5 ≤ u) (hi : u ≤ 39)
    {b r s : ℕ} (hb : 9 ≤ b) (hr : r ≤ b) (hs : s ≤ b)
    (peak : ∀ i j : ℕ, i ≤ b → j ≤ b → W i j u ≤ W r s u) : r = 8 ∧ s = 8 := by
  have r9 : r ≤ 9 := by
    by_contra! h
    have e := reduceR (r-1) s lo (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ r)] at e
    exact e.not_ge (peak _ _ (by omega) hs)
  have s9 : s ≤ 9 := by
    by_contra! h
    have e := reduceS r (s-1) lo r9 (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ s)] at e
    exact e.not_ge (peak _ _ hr (by omega))
  have r8 : 8 ≤ r := by
    by_contra! h
    exact (increaseR r s hi (by omega) s9).not_ge (peak _ _ (by omega) hs)
  have s8 : 8 ≤ s := by
    by_contra! h
    exact (increaseS r s hi r9 (by omega)).not_ge (peak _ _ hr (by omega))
  have re : r = 8 := by
    by_contra h
    have e := nineR s lo s8
    have z := peak 8 s (by omega) hs
    rw [show r = 9 by omega] at z
    exact e.not_ge z
  refine ⟨re, ?_⟩
  by_contra h
  have z := peak 8 8 (by omega) (by omega)
  rw [re,show s = 9 by omega] at z
  exact (nineS lo).not_ge z

theorem unique {u : ℝ} (lo : 36.5 ≤ u) (hi : u ≤ 39) (r s : ℕ) :
    Best r s u ↔ r = 8 ∧ s = 8 := by
  constructor
  · intro h
    exact box lo hi (b:=9+r+s) (by omega) (by omega) (by omega) (fun i j _ _ => h i j)
  · rintro ⟨rfl,rfl⟩ i j
    let b := 9+i+j
    let grid := range (b+1) ×ˢ range (b+1)
    have mem (x y : ℕ) : (x,y) ∈ grid ↔ x ≤ b ∧ y ≤ b := by
      simp [grid]
    have has : grid.Nonempty := ⟨(0,0),(mem 0 0).mpr (by simp)⟩
    obtain ⟨⟨v,w⟩,hv,hmax⟩ :=
      Finset.exists_max_image grid (fun p : ℕ × ℕ => W p.1 p.2 u) has
    have bd := (mem v w).mp hv
    have e := box lo hi (b:=b) (by unfold b; omega) bd.1 bd.2
      (fun a c ha hc => hmax (a,c) ((mem a c).mpr ⟨ha,hc⟩))
    obtain ⟨rfl,rfl⟩ := e
    exact hmax (i,j) ((mem i j).mpr (by unfold b; omega))

def wins (d : ℕ) (u : ℝ) := ∃ r s : ℕ, r+s=d ∧ Best r s u

theorem index {u : ℝ} (lo : 36.5 ≤ u) (hi : u ≤ 39) (d : ℕ) :
    wins d u ↔ d=16 := by
  constructor
  · rintro ⟨r,s,e,h⟩
    obtain ⟨rfl,rfl⟩ := (unique lo hi r s).mp h
    exact e.symm
  · rintro rfl
    exact ⟨8,8,rfl,(unique lo hi 8 8).mpr ⟨rfl,rfl⟩⟩

theorem bottom (u : ℝ) (h : u ≤ 36.2) : ¬wins 16 u := by
  rintro ⟨r,s,e,peak⟩
  have at37 := (unique (by norm_num : (36.5:ℝ) ≤ 37) (by norm_num) 8 8).mpr ⟨rfl,rfl⟩ r s
  have z : (r:ℝ) + s = 16 := by exact_mod_cast e
  have h1 : W r s u ≤ W 8 8 u := by
    unfold W at *
    rw [z] at at37 ⊢
    norm_num at at37 ⊢
    linarith
  exact (beatsEight h).not_ge ((peak 8 9).trans h1)

#print axioms unique
#print axioms index
#print axioms bottom
end UniquePair
