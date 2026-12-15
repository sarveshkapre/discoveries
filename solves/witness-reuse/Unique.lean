import Chord
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace WitnessDescent
open Finset

variable {N : ℕ} {u : ℕ → ℤ}

def Thin (u : ℕ → ℤ) (N : ℕ) (r : ℤ) : Prop :=
  ∀ ⦃i j⦄, i ∈ downs u 0 N → j ∈ downs u 0 N → u i = r → u j = r → i = j

def Rise (u : ℕ → ℤ) (t : ℕ) : Prop :=
  u (t+1) = u t + 1 ∧ ∃ s, Witness u s t

noncomputable def rises (u : ℕ → ℤ) (N : ℕ) : Finset ℕ := by
  classical
  exact (range N).filter (Rise u)

theorem mem_rises {t : ℕ} :
    t ∈ rises u N ↔ t < N ∧ Rise u t := by
  classical
  simp [rises]

theorem mem_down {i a b : ℕ} :
    i ∈ downs u a b ↔ a ≤ i ∧ i < b ∧ u (i+1) = u i - 1 := by
  simp [downs, and_assoc]

theorem extend_down {a b i : ℕ} (hb : b ≤ N) (hi : i ∈ downs u a b) :
    i ∈ downs u 0 N := by
  rw [mem_down] at *
  exact ⟨by omega, by omega, hi.2.2⟩

theorem crossing (h : UnitWalk u N) {a b : ℕ} {r : ℤ} (hab : a ≤ b)
    (hb : b ≤ N) (ha : r ≤ u a) (hl : u b < r) :
    ∃ i ∈ downs u a b, u i = r := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst a
    omega
  | succ b ih =>
    have hab' : a ≤ b := by
      by_contra hn
      have : a = b+1 := by omega
      rw [this] at ha
      omega
    by_cases hlow : u b < r
    · obtain ⟨i, hi, hr⟩ := ih hab' (by omega) hlow
      rw [mem_down] at hi
      exact ⟨i, mem_down.mpr ⟨hi.1, by omega, hi.2.2⟩, hr⟩
    · have step := h b (by omega)
      exact ⟨b, mem_down.mpr ⟨hab', by omega, by omega⟩, by omega⟩

theorem witness_down (h : UnitWalk u N) {s t : ℕ} (ht : t ≤ N)
    (hw : Witness u s t) : ∃ i ∈ downs u s t, u i = u s := by
  by_contra hn
  have hpos : 0 ≤ ∑ i ∈ Ico s t, (u i - u s) := by
    apply sum_nonneg
    intro i hi
    obtain ⟨hsi, hit⟩ := mem_Ico.mp hi
    by_contra hneg
    obtain ⟨d, hd, he⟩ := crossing h hsi (by omega) (le_refl (u s)) (by omega)
    rw [mem_down] at hd
    exact hn ⟨d, mem_down.mpr ⟨hd.1, by omega, hd.2.2⟩, he⟩
  rw [hw.2.2] at hpos
  omega

/-- With at most one descent from each of r and r+1, and none from higher
levels in the window, a witness at r has to start by going down. -/
theorem starts_down (h : UnitWalk u N) {s t : ℕ} (ht : t ≤ N)
    (hw : Witness u s t) (h₀ : Thin u N (u s)) (h₁ : Thin u N (u s + 1))
    (cap : ∀ i ∈ downs u s t, u i ≤ u s + 1) : s ∈ downs u 0 N := by
  obtain ⟨d, hd, ed⟩ := witness_down h ht hw
  have dg := extend_down ht hd
  suffices d = s by rwa [← this]
  by_contra hne
  have hsd := mem_down.mp hd
  have first : u (s+1) = u s + 1 := by
    rcases h s (by omega) with he | he
    · exact he
    · exact False.elim (hne (h₀ dg (mem_down.mpr ⟨by omega, by omega, he⟩) ed rfl))
  obtain ⟨e, he, ee⟩ := crossing h (show s+1 ≤ d by omega) (by omega)
    (show u s + 1 ≤ u (s+1) by omega) (by omega)
  have he' := mem_down.mp he
  have heD : e ∈ downs u s t := mem_down.mpr ⟨by omega, by omega, he'.2.2⟩
  have eg := extend_down ht heD
  let D := downs u s t
  have heE : e ∈ D.erase d := mem_erase.mpr ⟨by omega, heD⟩
  have rest : ∑ i ∈ (D.erase d).erase e, (u i - u s) ≤
      ∑ _i ∈ (D.erase d).erase e, (-1 : ℤ) := by
    apply sum_le_sum
    intro i hi
    obtain ⟨hneE, hi'⟩ := mem_erase.mp hi
    obtain ⟨hneD, hiD⟩ := mem_erase.mp hi'
    have top := cap i hiD
    have ig := extend_down ht hiD
    have h0 : u i ≠ u s := fun a => hneD (h₀ ig dg a ed)
    have h1 : u i ≠ u s + 1 := fun a => hneE (h₁ ig eg a ee)
    omega
  rw [sum_const, nsmul_eq_mul, card_erase_of_mem heE, card_erase_of_mem hd] at rest
  have hc := (chord_iff h hw.1 ht hw.2.1).mp hw
  rw [← sum_erase_add D _ hd, ← sum_erase_add _ _ heE] at hc
  change 2 * (_ + _ + _) + 1 = (D.card : ℤ) at hc
  have hsize := card_pos.mpr (show (D.erase d).Nonempty from ⟨e, heE⟩)
  rw [card_erase_of_mem hd] at hsize
  unfold D at *
  omega

/-- A local obstruction to repeated witnessed rises. Only the three levels
around their common departure height need to have unique descents. -/
theorem no_repeat (h : UnitWalk u N) {t v : ℕ}
    (ht : t ∈ rises u N) (hv : v ∈ rises u N) (lt : t < v) (eq : u v = u t)
    (h₀ : Thin u N (u t - 1)) (h₁ : Thin u N (u t)) (h₂ : Thin u N (u t + 1)) :
    False := by
  obtain ⟨tN, up, s, hw⟩ := mem_rises.mp ht
  obtain ⟨vN, _, a, ha⟩ := mem_rises.mp hv
  have et := hw.2.1
  have ev := ha.2.1
  have hs := hw.1
  have heq : u a = u s := by omega
  obtain ⟨d, hd, ed⟩ := crossing h (show t+1 ≤ v by omega) vN.le
    (show u t + 1 ≤ u (t+1) by omega) (by omega)
  have dg := extend_down vN.le hd
  have dt := (mem_down.mp hd).1
  have cap : ∀ i ∈ downs u s t, u i ≤ u s + 1 := by
    intro i hi
    have it := (mem_down.mp hi).2.1
    by_contra hn
    obtain ⟨f, hf, ef⟩ := crossing h it.le tN.le
      (show u t + 1 ≤ u i by omega) (by omega)
    have fe := h₂ (extend_down tN.le hf) dg ef ed
    have ft := (mem_down.mp hf).2.1
    omega
  rw [et, add_sub_cancel_right] at h₀
  rw [et] at h₁
  have sd := starts_down h tN.le hw h₀ h₁ cap
  obtain ⟨b, hb, eb⟩ := witness_down h vN.le ha
  have bs := h₀ (extend_down vN.le hb) sd (eb.trans heq) rfl
  have asle : a ≤ s := by have := (mem_down.mp hb).1; omega
  have left : 0 ≤ ∑ i ∈ Ico a s, (u i - u s) := by
    apply sum_nonneg
    intro i hi
    obtain ⟨ai, is⟩ := mem_Ico.mp hi
    by_contra hn
    obtain ⟨c, hc, ec⟩ := crossing h ai (by omega)
      (show u s ≤ u a by omega) (by omega)
    have cs := h₀ (extend_down (by omega) hc) sd ec rfl
    have ci := (mem_down.mp hc).2.1
    omega
  have right : (0 : ℤ) < ∑ i ∈ Ico t v, (u i - u s) := by
    apply sum_pos'
    · intro i hi
      obtain ⟨ti, iv⟩ := mem_Ico.mp hi
      by_contra hn
      obtain ⟨c, hc, ec⟩ := crossing h ti (by omega)
        (show u s ≤ u t by omega) (by omega)
      have cs := h₀ (extend_down (by omega) hc) sd ec rfl
      have tc := (mem_down.mp hc).1
      omega
    · exact ⟨t, mem_Ico.mpr ⟨le_rfl,lt⟩, by omega⟩
  have H := ha.2.2
  rw [heq, ← sum_Ico_consecutive _ (asle.trans hs.le) lt.le,
      ← sum_Ico_consecutive _ asle hs.le, hw.2.2] at H
  omega

/-- The full inequality on any collection of rises whose departure heights
have a three-level neighbourhood of thin descents. -/
theorem local_bound (h : UnitWalk u N) (A : Finset ℕ) (sub : A ⊆ rises u N)
    (thin : ∀ t ∈ A, Thin u N (u t - 1) ∧ Thin u N (u t) ∧ Thin u N (u t + 1)) :
    A.card ≤ ((downs u 0 N).image u).card := by
  have inj : Set.InjOn (fun t => u t - 1) (A : Set ℕ) := by
    intro t ht v hv he
    change u t - 1 = u v - 1 at he
    rcases lt_trichotomy t v with l | e | g
    · obtain ⟨h₀,h₁,h₂⟩ := thin t ht
      exact (no_repeat h (sub ht) (sub hv) l (by omega) h₀ h₁ h₂).elim
    · exact e
    · obtain ⟨h₀,h₁,h₂⟩ := thin v hv
      exact (no_repeat h (sub hv) (sub ht) g (by omega) h₀ h₁ h₂).elim
  rw [← card_image_of_injOn inj]
  apply card_le_card
  intro x hx
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
  obtain ⟨tN, _, s, hw⟩ := mem_rises.mp (sub ht)
  obtain ⟨i, hi, ei⟩ := witness_down h tN.le hw
  exact mem_image.mpr ⟨i, extend_down tN.le hi, by have := hw.2.1; omega⟩

/-- Chardine's Conjecture 7.3 for finite walks with pairwise distinct
down-step departure heights, with no bound on length or drawdown. -/
theorem distinct_descent_bound (h : UnitWalk u N)
    (distinct : Set.InjOn u (downs u 0 N : Set ℕ)) :
    (rises u N).card ≤ (downs u 0 N).card := by
  have allthin (r : ℤ) : Thin u N r :=
    fun _ _ hi hj ei ej => distinct hi hj (ei.trans ej.symm)
  exact le_trans (local_bound h _ (Finset.Subset.refl _) fun _ _ =>
    ⟨allthin _, allthin _, allthin _⟩) card_image_le

end WitnessDescent

#print axioms WitnessDescent.no_repeat
#print axioms WitnessDescent.local_bound
#print axioms WitnessDescent.distinct_descent_bound
