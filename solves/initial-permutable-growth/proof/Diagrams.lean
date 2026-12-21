import SwapCode
/-! Diagrams written in swap coordinates. An odd child imposes a condition
on all its even descendants. Column zero records the incoming boundary. -/
namespace InitialPermutable.Swap
abbrev Grid := ℕ → Seq

def Fits (h k : ℕ) (g : Grid) : Prop :=
  (∀ r j, g r j ≠ 0 → r < h ∧ j ≤ 2^r*k) ∧
  ∀ r t j : ℕ, g (r+t+1) (2^t*(2*j+1)) ≠ 0 → g r j ≠ g r (j+1)

abbrev Diagram (h k : ℕ) := {g : Grid // Fits h k g}

theorem grid_ext {h k : ℕ} {a b : Diagram h k}
    (hp : ∀ r j, r < h → j ≤ 2^r*k → a.val r j = b.val r j) : a = b := by
  apply Subtype.ext
  funext r j
  by_cases hh : r < h ∧ j ≤ 2^r*k
  · exact hp r j hh.1 hh.2
  · exact (not_not.mp (mt (a.property.1 r j) hh)).trans (not_not.mp (mt (b.property.1 r j) hh)).symm

instance (h k : ℕ) : Finite (Diagram h k) := by
  let f (a : Diagram h k) (r : Fin h) (j : Fin (2^r.val*k+1)) := a.val r.val j.val
  apply Finite.of_injective f
  intro a b hab
  exact grid_ext fun r j hr hj =>
    congrFun (congrFun hab ⟨r,hr⟩) ⟨j,Nat.lt_succ_of_le hj⟩

noncomputable def W (h k : ℕ) := Nat.card (Diagram h k)
theorem Wpos (h k : ℕ) : 0 < W h k := by
  have : Nonempty (Diagram h k) := ⟨⟨fun _ _ => 0, by simp [Fits]⟩⟩
  exact Nat.card_pos

theorem shift (r t j a : ℕ) :
    2^(r+t+1)*a + 2^t*(2*j+1) = 2^t*(2*(2^r*a+j)+1) := by
  rw [pow_succ, pow_add]
  ring

theorem inside {r t j k : ℕ} (hd : 2^t*(2*j+1) ≤ 2^(r+t+1)*k) :
    j+1 ≤ 2^r*k := by
  rw [show 2^(r+t+1)*k = 2^t*(2*(2^r*k)) by rw [pow_succ, pow_add]; ring] at hd
  have := Nat.le_of_mul_le_mul_left hd (by positivity)
  omega

def clip (h k : ℕ) (g : Grid) (r j : ℕ) : Fin 2 :=
  if r < h ∧ j ≤ 2^r*k then g r j else 0

theorem clipped {g : Grid} (h k : ℕ)
    (hp : ∀ r t j : ℕ, r+t+1 < h → j+1 ≤ 2^r*k →
      g (r+t+1) (2^t*(2*j+1)) ≠ 0 → g r j ≠ g r (j+1)) :
    Fits h k (clip h k g) := by
  constructor
  · intro r j hn
    exact of_not_not fun hn' => hn (if_neg hn')
  · intro r t j hn
    have hh : r+t+1 < h ∧ 2^t*(2*j+1) ≤ 2^(r+t+1)*k :=
      of_not_not fun hh => hn (if_neg hh)
    have hj := inside hh.2
    rw [clip, if_pos hh] at hn
    rw [clip, if_pos (show r < h ∧ j ≤ 2^r*k by omega),
      clip, if_pos (show r < h ∧ j+1 ≤ 2^r*k by omega)]
    exact hp r t j hh.1 hj hn

def sliceD {h k : ℕ} (a b : ℕ) (g : Diagram h k) : Diagram h b := by
  let v : Grid := fun r j => g.val r (2^r*a+j)
  refine ⟨clip h b v, clipped h b ?_⟩
  intro r t j _ _ hn
  unfold v at *
  rw [shift] at hn
  simpa only [Nat.add_assoc] using g.property.2 r t (2^r*a+j) hn

theorem slice_at {h k : ℕ} (a b : ℕ) (g : Diagram h k) (r j : ℕ)
    (hr : r < h) (hj : j ≤ 2^r*b) :
    (sliceD a b g).val r j = g.val r (2^r*a+j) := if_pos ⟨hr,hj⟩

theorem split_inj {h k l : ℕ} : Function.Injective
    (fun g : Diagram h (k+l) => (sliceD 0 k g, sliceD k l g)) := by
  intro a b he
  obtain ⟨hl,hr⟩ := Prod.mk.inj he
  apply grid_ext
  intro r j hh hj
  rw [Nat.mul_add] at hj
  by_cases hc : j ≤ 2^r*k
  · simpa only [slice_at _ _ _ r j hh hc, mul_zero, zero_add] using
      congrArg (fun g : Diagram h k => g.val r j) hl
  · have hk : j-2^r*k ≤ 2^r*l := by omega
    have heq := congrArg (fun g : Diagram h l => g.val r (j-2^r*k)) hr
    simpa only [slice_at _ _ _ r _ hh hk, Nat.add_sub_of_le (by omega : 2^r*k ≤ j)] using heq

theorem submul (h k l : ℕ) : W h (k+l) ≤ W h k * W h l := by
  unfold W
  rw [← Nat.card_prod]
  exact Nat.card_le_card_of_injective _ split_inj

def crop {n : ℕ} (k : ℕ) (e : Mask n) : Mask k := by
  refine ⟨fun i => if i ≤ k then e.val i else 0, by simp [e.property.1],
    fun i hi => if_neg (by omega), ?_⟩
  intro j t hn
  have hk : 2^t*(2*j+1) ≤ k := of_not_not fun hh => hn (if_neg hh)
  have hi := Nat.le_mul_of_pos_left (2*j+1) (by positivity : 0 < 2^t)
  dsimp only at hn ⊢
  rw [if_pos hk] at hn
  rw [if_pos (show j ≤ k by omega), if_pos (show j+1 ≤ k by omega)]
  exact e.property.2.2 j t hn

def extractD {n : ℕ} (h k : ℕ) (e : Mask n) : Diagram h k := by
  let g : Grid := fun r j => e.val (2^r*k+j)
  refine ⟨clip h k g, clipped h k ?_⟩
  intro r t j _ _ hn
  unfold g at *
  rw [shift] at hn
  simpa only [Nat.add_assoc] using e.property.2.2 (2^r*k+j) t hn

theorem upper_inj {h k : ℕ} : Function.Injective
    (fun e : Mask (2^h*k) => (crop k e, extractD h k e)) := by
  intro a b he
  obtain ⟨hl,hr⟩ := Prod.mk.inj he
  have aux (s : ℕ) (hs : s ≤ h) (i : ℕ) (hi : i ≤ 2^s*k) : a.val i = b.val i := by
    induction s generalizing i with
    | zero =>
      simp only [pow_zero, one_mul] at hi
      have heq := congrArg (fun e : Mask k => e.val i) hl
      simpa only [crop, if_pos hi] using heq
    | succ s ih =>
      by_cases hc : i ≤ 2^s*k
      · exact ih (by omega) i hc
      rw [pow_succ, mul_comm (2^s), mul_assoc] at hi
      have hc' : s < h ∧ i-2^s*k ≤ 2^s*k := by omega
      have heq := congrArg (fun g : Diagram h k => g.val s (i-2^s*k)) hr
      simpa only [extractD, clip, if_pos hc', Nat.add_sub_of_le (by omega : 2^s*k ≤ i)] using heq
  apply Subtype.ext
  funext i
  by_cases hi : i ≤ 2^h*k
  · exact aux h le_rfl i hi
  · exact (a.property.2.1 i (by omega)).trans (b.property.2.1 i (by omega)).symm

theorem upper (h k : ℕ) : count (2^h*k) ≤ count k * W h k := by
  rw [← card_mask, ← card_mask, W, ← Nat.card_prod]
  exact Nat.card_le_card_of_injective _ upper_inj
end InitialPermutable.Swap
