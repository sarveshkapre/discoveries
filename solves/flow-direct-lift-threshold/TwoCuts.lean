import LiftSigns
import CutThreshold

/-! A failed balance on either of the two cuts rules out simultaneous
representatives. The entries of a block are the jumps within its pairs.
Every extra edge on this cut leaves the block with label k-1. -/
namespace DirectLift

structure Block (k c : ℤ) where
  jumps : List ℤ
  extra : ℕ
  limits : ∀ u ∈ jumps, 0 < u ∧ u ≤ c-2
  total : jumps.sum = k + extra

def Balances {k c : ℤ} (p : Block k c) (d r : ℤ) : Prop :=
  ∃ gs es : List ℤ, List.Forall₂ (Gain k d r) p.jumps gs ∧
    es.length = p.extra ∧ (∀ e ∈ es, Rep k (k-1) e) ∧ gs.sum + es.sum = 0

lemma extra_floor (k : ℤ) (hk : 2 ≤ k) (es : List ℤ)
    (h : ∀ e ∈ es, Rep k (k-1) e) : -(es.length:ℤ) ≤ es.sum := by
  induction es with
  | nil => simp
  | cons e es ih =>
    have he := alternatives (by omega) (by omega) (h e (by simp))
    have := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [List.sum_cons, List.length_cons]
    omega

lemma gains_eq {k c d r : ℤ} (us gs : List ℤ) (p : List.Forall₂ (Gain k d r) us gs)
    (h : ∀ u ∈ us, 0 < u ∧ u ≤ c-2)
    (f : ∀ u g, (0 < u ∧ u ≤ c-2) → Gain k d r u g → g = u) : gs = us := by
  induction p with
  | nil => rfl
  | @cons u g us gs a _ ih =>
    rw [f u g (h u (by simp)) a, ih (fun z hz => h z (List.mem_cons_of_mem _ hz))]

lemma obstruct {k c d r : ℤ} (p : Block k c) (hk : 2 ≤ k)
    (f : ∀ u g, (0 < u ∧ u ≤ c-2) → Gain k d r u g → g = u) :
    ¬ Balances p d r := by
  rintro ⟨gs,es,h,len,v,bal⟩
  rw [gains_eq _ _ h p.limits f, p.total] at bal
  have := extra_floor k hk es v
  omega

theorem no_direct (k c d : ℤ) (hc : 3 ≤ c) (hr : 3 ≤ k-c)
    (p : Block k c) (n : Block k (k-c)) (step : ∃ q : ℤ, d = c + q*k) :
    ¬ (Balances p d (k-c+1) ∧ Balances n d 1) := by
  rintro ⟨a,b⟩
  rcases signed_step k c d (by omega) step with h|h
  · exact obstruct p (by omega) (fun u g => high_gain k c d u g hc hr h) a
  · exact obstruct n (by omega) (fun u g => low_gain k c d u g hc hr h) b

theorem saturated (k c t s : ℤ) (hs : 0 ≤ s) (hc : 3 ≤ c) (hr : 3 ≤ k-c) :
    ∃ p : Block k c, (p.jumps.length:ℤ) = count k c t s ∧
      s ≤ p.extra ∧ t ≤ 2 * (p.jumps.length:ℤ) + p.extra := by
  obtain ⟨a,b,v,w⟩ := size_conditions k c t s hs hc hr
  let n := (count k c t s).toNat
  let m := (exits k c t s).toNat
  have en : (n:ℤ) = count k c t s := Int.toNat_of_nonneg (by omega)
  have em : (m:ℤ) = exits k c t s := Int.toNat_of_nonneg (by omega)
  have bd : ∀ u ∈ List.replicate n (c-2), 0 < u ∧ u ≤ c-2 := by
    intro u hu
    have he := (List.mem_replicate.mp hu).2
    omega
  have sm : (List.replicate n (c-2)).sum = k + (m:ℤ) := by
    rw [List.sum_replicate, nsmul_eq_mul, en, em, mul_comm]
    exact w
  refine ⟨⟨_,m,bd,sm⟩, ?_⟩
  simp only [List.length_replicate, en, em]
  exact ⟨trivial,b,v⟩

#print axioms no_direct
#print axioms saturated
end DirectLift
