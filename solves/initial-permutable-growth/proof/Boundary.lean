import Diagrams
/-! Closing a free left boundary costs one column at every height together. -/
namespace InitialPermutable.Swap
open Classical
noncomputable section

def place (k r j : ℕ) := 2^r*(k+1)+j

theorem slot {k r j : ℕ} (hj : j ≤ 2^r*(k-1)) (hk : 1 ≤ k) :
    2^r*k < place k r j ∧ place k r j ≤ 2^(r+1)*k := by
  have hi : 0 < 2^r := by positivity
  have hh : 2^r*(k-1)+2^r = 2^r*k := by
    simpa only [Nat.succ_eq_add_one, Nat.sub_add_cancel hk] using (Nat.mul_succ (2^r) (k-1)).symm
  unfold place
  rw [Nat.mul_succ, pow_succ, mul_comm (2^r) 2, mul_assoc]
  omega

theorem growing {r s : ℕ} (h : r ≤ s) (k : ℕ) : 2^r*k ≤ 2^s*k :=
  Nat.mul_le_mul_right k (Nat.pow_le_pow_right (by decide) h)

theorem unique_slot {k r j s i : ℕ} (hk : 1 ≤ k)
    (hj : j ≤ 2^r*(k-1)) (hi : i ≤ 2^s*(k-1))
    (he : place k r j = place k s i) : r = s ∧ j = i := by
  obtain ⟨h₁,h₂⟩ := slot hj hk
  obtain ⟨h₃,h₄⟩ := slot hi hk
  rcases lt_trichotomy r s with h | h | h
  · have := growing (show r+1 ≤ s from h) k
    omega
  · subst s
    exact ⟨rfl, Nat.add_left_cancel he⟩
  · have := growing (show s+1 ≤ r from h) k
    omega

def join {h k : ℕ} (g : Diagram h (k-1)) (i : ℕ) : Fin 2 :=
  if i ≤ k then ⟨i%2, Nat.mod_lt _ (by decide)⟩
  else if ∃ r j, i = place k r j ∧ g.val r j ≠ 0 then 1 else 0

theorem copied {h k : ℕ} (hk : 1 ≤ k) (g : Diagram h (k-1)) (r j : ℕ)
    (hj : j ≤ 2^r*(k-1)) : join (k := k) g (place k r j) = g.val r j := by
  have hi := (slot hj hk).1
  have lo : k ≤ 2^r*k := Nat.le_mul_of_pos_left _ (by positivity)
  rw [join, if_neg (by omega)]
  split
  next hx =>
    obtain ⟨s,i,he,hn⟩ := hx
    obtain ⟨rfl,rfl⟩ := unique_slot hk hj (g.property.1 s i hn).2 he
    exact Fin.ext (by have := (g.val r j).isLt; change 1 = _; have hh : (g.val r j).val ≠ 0 := fun heq => hn (Fin.ext heq); omega)
  next hx => exact (not_not.mp (fun hn => hx ⟨r,j,rfl,hn⟩)).symm

theorem outside_prefix {h k i : ℕ} {g : Diagram h (k-1)}
    (hi : k < i) (hn : join (k := k) g i ≠ 0) :
    ∃ r j, i = place k r j ∧ g.val r j ≠ 0 := by
  rw [join, if_neg (by omega)] at hn
  exact of_not_not fun h => hn (if_neg h)

/-- If a nonzero copied swap has its controlling pair beyond the alternating
prefix, that pair belongs to a single earlier row of the diagram. -/
theorem controller {k i t r j : ℕ} (hk : 1 ≤ k) (hi : k ≤ i)
    (hj : j ≤ 2^r*(k-1)) (he : 2^t*(2*i+1) = place k r j) :
    ∃ s u, r = s+t+1 ∧ i = place k s u ∧ j = 2^t*(2*u+1) ∧ u+1 ≤ 2^s*(k-1) := by
  have ht : t < r := by
    by_contra! hn
    have hb := (slot hj hk).2.trans (growing (Nat.succ_le_succ hn) k)
    rw [← he, Nat.succ_eq_add_one, pow_succ, mul_assoc] at hb
    have := Nat.le_of_mul_le_mul_left hb (by positivity)
    omega
  let s := r-(t+1)
  have hr : r = s+t+1 := by omega
  clear_value s
  subst r
  have hl : 2^s*(k+1) ≤ i := by
    have he' : 2^t*(2*(2^s*(k+1))) ≤ 2^t*(2*i+1) := by
      rw [he, place, pow_succ, pow_add]
      exact le_trans (le_of_eq (by ring : 2^t*(2*(2^s*(k+1))) = 2^s*2^t*2*(k+1))) (Nat.le_add_right _ _)
    have := Nat.le_of_mul_le_mul_left he' (by positivity)
    omega
  let u := i-2^s*(k+1)
  have hu : i = place k s u := (Nat.add_sub_of_le hl).symm
  have hu' : j = 2^t*(2*u+1) := by
    rw [hu, place, ← shift, place] at he
    exact (Nat.add_left_cancel he).symm
  exact ⟨s,u,rfl,hu,hu',inside (hu' ▸ hj)⟩

def close {h k : ℕ} (hk : 1 ≤ k) (g : Diagram h (k-1)) : Mask (2^h*k) := by
  refine ⟨join (k := k) g, by simp [join], ?_, ?_⟩
  · intro i hi
    by_contra hn
    have hl : k ≤ 2^h*k := Nat.le_mul_of_pos_left _ (by positivity)
    obtain ⟨r,j,he,hg⟩ := outside_prefix (by omega : k < i) hn
    obtain ⟨hr,hj⟩ := g.property.1 _ _ hg
    have hb := (slot hj hk).2.trans (growing (show r+1 ≤ h from hr) k)
    omega
  · intro i t hn
    by_cases hi : i < k
    · rw [join, if_pos (by omega), join, if_pos (by omega)]
      intro heq
      have hh : i%2 = (i+1)%2 := congrArg Fin.val heq
      omega
    have hl := Nat.le_mul_of_pos_left (2*i+1) (by positivity : 0 < 2^t)
    obtain ⟨r,j,he,hg⟩ := outside_prefix (show k < 2^t*(2*i+1) by omega) hn
    obtain ⟨s,u,rfl,hu,rfl,hb⟩ := controller hk (by omega) (g.property.1 r j hg).2 he
    rw [hu, show place k s u + 1 = place k s (u+1) by unfold place; omega,
      copied hk g s u (by omega), copied hk g s (u+1) hb]
    exact g.property.2 s t u hg

theorem lower (h k : ℕ) (hk : 1 ≤ k) : W h (k-1) ≤ count (2^h*k) := by
  rw [← card_mask]
  apply Nat.card_le_card_of_injective (close (h := h) hk)
  intro a b he
  apply grid_ext
  intro r j _ hj
  rw [← copied hk a r j hj, ← copied hk b r j hj]
  exact congrArg (fun e : Mask (2^h*k) => e.val (place k r j)) he

end
end InitialPermutable.Swap
