import Restart

/-! Halve the exactly balanced prefix. Rows are indexed starting at 1. -/
namespace Ternary
open Finset
open scoped Classical
noncomputable section

abbrev Rows (J : Type) := ℕ → J → Color
variable {J : Type} [Fintype J] {p q : Point J} {r : ℕ}

def query (u : Rows J) (i : ℕ) (c : Color) : J → Color := fun j => u i j - c

def massAt (u : Rows J) (p : Point J) (i : ℕ) (c : Color) :=
  stat (test (query u i c)) p

def avg (J : Type) [Fintype J] : ℚ := Fintype.card J / (3 : ℚ)

lemma total (u : Rows J) (hp : Valid p) (i : ℕ) :
    ∑ c, massAt u p i c = Fintype.card J := by
  simp only [massAt,stat_test,query]
  rw [sum_comm]
  have h (j : J) : ∑ c, p j (u i j - c) = 1 := by
    rw [← hp.mass j]
    exact Fintype.sum_equiv (Equiv.subLeft (u i j)) _ _ (fun _ => rfl)
  simp [h]

def front (u : Rows J) (r : ℕ) (x : Fin r × Fin 2) : Point J :=
  test (query u (x.1.val+1) (x.2.castSucc))

def window (u : Rows J) (r : ℕ) (x : Fin (33*r) × Color) : J → Color :=
  query u (r + x.1.val + 1) x.2

lemma first_two (u : Rows J) (hp : Valid p) (hq : Valid q)
    (h : ∀ x, stat (front u r x) q = stat (front u r x) p)
    (i : ℕ) (hi : 0 < i) (hr : i ≤ r) (c : Color) :
    massAt u q i c = massAt u p i c := by
  have hx (z : Fin 2) : massAt u q i z.castSucc = massAt u p i z.castSucc := by
    cases i with
    | zero => omega
    | succ i => exact h (⟨i,by omega⟩,z)
  have a : massAt u q i 0 = massAt u p i 0 := hx 0
  have b : massAt u q i 1 = massAt u p i 1 := hx 1
  have e := (total u hq i).trans (total u hp i).symm
  rw [Fin.sum_univ_three,Fin.sum_univ_three,a,b] at e
  fin_cases c
  · exact a
  · exact b
  · exact add_left_cancel e

lemma shift_limit (hp : Valid p) (hq : Valid q) (h : Refines q p)
    {d : ℕ} (hb : Budget p d) (a : J → Color) :
    |stat (test a) q - stat (test a) p| ≤ (d : ℚ) := by
  rw [stat_test, stat_test, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  have hw (j : J) : |q j (a j) - p j (a j)| + 1 ≤ (width p j : ℚ) := by
    by_cases e : width p j = 1
    · simp [frozen hp hq h j e,e]
    have ht : (2 : ℚ) ≤ width p j := by
      exact_mod_cast (show 2 ≤ width p j by have := width_pos hp j; omega)
    have h' : |q j (a j) - p j (a j)| ≤ 1 := by
      rw [abs_sub_le_iff]
      constructor <;> linarith [hp.le j (a j), hq.le j (a j),hp.nonneg j (a j),hq.nonneg j (a j)]
    linarith
  have hs := sum_le_sum (s := univ) (fun j _ => hw j)
  rw [sum_add_distrib, sum_const, nsmul_one, card_univ, ← Nat.cast_sum, total_width] at hs
  unfold Budget at hb
  have hx : ((live p).card : ℚ) ≤ (Fintype.card J : ℚ) + d := by exact_mod_cast hb
  linarith

structure Stage (u : Rows J) (r : ℕ) (p : Point J) : Prop where
  valid : Valid p
  size : Budget p (6*r)
  exactRows : ∀ i, 0 < i → i ≤ r → ∀ c, massAt u p i c = avg J
  nearRows : ∀ i, r < i → i ≤ 17*r → ∀ c,
    3 * |massAt u p i c - avg J| ≤ 2*(i : ℚ) - r
  farRows : ∀ q, Valid q → Refines q p → ∀ i, 17*r < i → ∀ c,
    |massAt u q i c - avg J| < (i : ℚ)

lemma halve {u : Rows J} (h : Stage u (2*r) p) (hr : 4010 ≤ r) :
    ∃ q, Stage u r q ∧ Refines q p := by
  have hc : (4010 : ℚ) ≤ r := by exact_mod_cast hr
  have hb : (0 : ℚ) < r / (3 : ℚ) := by linarith
  have hlim : ((6*(2*r) : ℕ) : ℚ)^2 * Fintype.card (Fin (33*r) × Color) ≤
      2 * ((4*r-1 : ℕ) : ℚ) * (((4*r-1 : ℕ) : ℚ)+1) * ((r : ℚ)/3)^2 := by
    simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Color]
    rw [Nat.cast_sub (by omega : 1 ≤ 4*r)]
    push_cast
    linarith [show 0 ≤ (r : ℚ)^3 by positivity, mul_le_mul_of_nonneg_right hc (show 0 ≤ (r : ℚ)^3 by positivity)]
  obtain ⟨q,hq,g,hf,hw,hs⟩ := partialRound h.valid (by omega) h.size hb
    (window u r) (4*r-1) (front u r) hlim
  have near (i : ℕ) (hi : r < i) (hu : i ≤ 34*r) (c : Color) :
      3 * |massAt u q i c - avg J| ≤ 2*(i : ℚ) - r := by
    have he : |massAt u q i c - massAt u p i c| ≤ (r : ℚ)/3 := by
      have e := hw (⟨i-r-1,by omega⟩,c)
      simp only [window,show r+(i-r-1)+1 = i by omega] at e
      exact e
    have ht := abs_sub_le (massAt u q i c) (massAt u p i c) (avg J)
    by_cases hi' : i ≤ 2*r
    · rw [h.exactRows i (by omega) hi' c] at he
      have hx : (r : ℚ) < i := by exact_mod_cast hi
      linarith
    · have hx := h.nearRows i (by omega) (by omega) c
      push_cast at hx
      linarith
  refine ⟨q,⟨hq,?_,?_,fun i hl hu => near i hl (by omega),?_⟩,g⟩
  · simp only [Fintype.card_prod,Fintype.card_fin] at hs
    rwa [show 6*r = r * 2 + 1 + (4*r-1) by omega]
  · intro i hl hu c
    rw [first_two u h.valid hq hf i hl hu c,h.exactRows i hl (by omega) c]
  · intro w hv hg i hi c
    by_cases hu : 34*r < i
    · exact h.farRows w hv (hg.trans g) i (by omega) c
    have e := near i (by omega) (by omega) c
    have hx : 17*(r : ℚ) < i := by exact_mod_cast hi
    have hd := shift_limit hq hv hg (show Budget q (6*r) from by
      simp only [Fintype.card_prod,Fintype.card_fin] at hs
      rwa [show 6*r = r * 2 + 1 + (4*r-1) by omega]) (query u i c)
    change |massAt u w i c - massAt u q i c| ≤ (↑(6*r : ℕ) : ℚ) at hd
    push_cast at hd
    linarith [abs_sub_le (massAt u w i c) (massAt u q i c) (avg J)]

#print axioms halve

def flat (J : Type) : Point J := fun _ _ => 1/3

lemma start (u : Rows J) (hr : Fintype.card J ≤ r) : Stage u r (flat J) := by
  have hp : Valid (flat J) := by
    constructor
    · intro j c
      norm_num [flat]
    · intro j
      norm_num [flat,Fin.sum_univ_three]
  have hb : Budget (flat J) (6*r) := by
    have h := card_le_univ (live (flat J))
    rw [Fintype.card_prod,Fintype.card_fin] at h
    unfold Budget
    omega
  have he (i : ℕ) (c : Color) : massAt u (flat J) i c = avg J := by
    simp [massAt,stat_test,flat,avg]
    ring
  refine ⟨hp,hb,fun i _ _ => he i,?_,?_⟩
  · intro i h _ c
    have hx : (r : ℚ) < i := by exact_mod_cast h
    rw [he,sub_self,abs_zero]
    linarith [Nat.cast_nonneg (α := ℚ) r]
  · intro q hq g i h c
    rw [← he i c]
    exact (shift_limit hp hq g hb (query u i c)).trans_lt (by
      exact_mod_cast (show 6*r < i by omega))

theorem shrink (u : Rows J) (hr : 4010 ≤ r) : ∃ p, Stage u r p := by
  suffices h : ∀ k r : ℕ, 4010 ≤ r → Fintype.card J ≤ 2^k * r → ∃ p, Stage u r p by
    apply h (Fintype.card J) r hr
    exact le_trans Nat.lt_two_pow_self.le (Nat.le_mul_of_pos_right _ (by omega))
  intro k
  induction k with
  | zero =>
    intro n _ hn
    simp only [pow_zero,one_mul] at hn
    exact ⟨_,start u hn⟩
  | succ k ih =>
    intro n hn h
    rw [pow_succ,mul_assoc] at h
    obtain ⟨p,hp⟩ := ih (2*n) (by omega) h
    obtain ⟨q,hq,_⟩ := halve hp hn
    exact ⟨q,hq⟩

#print axioms shrink
end
end Ternary
