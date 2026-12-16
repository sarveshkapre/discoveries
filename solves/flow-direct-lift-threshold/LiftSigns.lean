import CutCharge

/-! Representatives of a residue on an edge oriented with the cycle.
The modular congruence uses an explicit integer multiplier. -/
namespace DirectLift

def Rep (k r x : ℤ) : Prop :=
  (-k < x ∧ x < k) ∧ ∃ q : ℤ, x = r + q*k

def Fits (k d r x : ℤ) : Prop :=
  Rep k r x ∧ -k < x+d ∧ x+d < k

lemma alternatives {k r x : ℤ} (hr : 0 < r) (hk : r < k) (p : Rep k r x) :
    x = r ∨ x = r-k := by
  obtain ⟨⟨u,v⟩,q,e⟩ := p
  have h : 0 < k := by omega
  have a : -1 ≤ q := by
    by_contra! z
    have := mul_le_mul_of_nonneg_right (show q ≤ -2 by omega) h.le
    linarith
  have b : q ≤ 0 := by
    by_contra! z
    have := mul_le_mul_of_nonneg_right (show 1 ≤ q by omega) h.le
    linarith
  rcases (show q = 0 ∨ q = -1 by omega) with rfl | rfl <;> simp_all [sub_eq_add_neg]

lemma signed_step (k c d : ℤ) (hk : 0 < k) (h : ∃ q : ℤ, d = c + q*k) :
    c ≤ d ∨ d ≤ c-k := by
  obtain ⟨q,rfl⟩ := h
  rcases le_or_gt 0 q with u|u
  · exact Or.inl (le_add_of_nonneg_right (mul_nonneg u hk.le))
  · have := mul_le_mul_of_nonneg_right (show q ≤ -1 by omega) hk.le
    right
    linarith

lemma high {k c d r x : ℤ} (hr : 0 < r) (hk : r < k)
    (h : k-c < r) (hd : c ≤ d) (p : Fits k d r x) :
    x = r-k := by
  have := alternatives hr hk p.1
  have := p.2.2
  omega

lemma low {k c d r x : ℤ} (hr : 0 < r) (hk : r < k)
    (h : r < k-c) (hd : d ≤ c-k) (p : Fits k d r x) :
    x = r := by
  have := alternatives hr hk p.1
  have := p.2.1
  omega

/-- A pair records the increase in its positive labels, together with
the amount it actually contributes to the cut in the integer lift. -/
def Gain (k d r u g : ℤ) : Prop :=
  ∃ x y : ℤ, Fits k d r x ∧ Fits k d (r+u) y ∧ g = y-x

lemma high_gain (k c d u g : ℤ) (hc : 3 ≤ c) (hr : 3 ≤ k-c)
    (hd : c ≤ d) (hu : 0 < u ∧ u ≤ c-2) (p : Gain k d (k-c+1) u g) :
    g = u := by
  obtain ⟨x,y,a,b,e⟩ := p
  have := high (by omega) (by omega) (by omega) hd a
  have := high (by omega) (by omega) (by omega) hd b
  omega

lemma low_gain (k c d u g : ℤ) (hc : 3 ≤ c) (hr : 3 ≤ k-c)
    (hd : d ≤ c-k) (hu : 0 < u ∧ u ≤ k-c-2) (p : Gain k d 1 u g) :
    g = u := by
  obtain ⟨x,y,a,b,e⟩ := p
  have := low (by omega) (by omega) (by omega) hd a
  have := low (by omega) (by omega) (by omega) hd b
  omega

#print axioms signed_step
#print axioms high_gain
#print axioms low_gain
end DirectLift
