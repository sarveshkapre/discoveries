import A075100
import Mathlib.Data.Finset.Max

/-!
# Rigidity of optimal binary concatenation programs

Strengthens the doubling formula of A075100. Every optimal pool for length
2n contains the entire middle layer and no longer words. The counting
argument and private layer lemmas are adapted from the joint A075100 proof.
-/

namespace BinaryProgram.Rigidity

open Finset

variable {n : ℕ} {s : Pool} {w : Word}

private theorem partition (n : ℕ) (s : Pool) :
    (short n s).card + (middle n s).card + (long n s).card = s.card := by
  have h₁ := card_filter_add_card_filter_not (s := s) (fun w => w.length < n)
  have h₂ := card_filter_add_card_filter_not
    (s := s.filter (fun w => ¬w.length < n)) (fun w => w.length = n)
  have hm : (s.filter (fun w => ¬w.length < n)).filter (fun w => w.length = n) =
      middle n s := by
    ext w
    simp only [middle, mem_filter, and_assoc]
    exact and_congr_right fun _ => by omega
  have hl : (s.filter (fun w => ¬w.length < n)).filter (fun w => ¬w.length = n) =
      long n s := by
    ext w
    simp only [long, mem_filter, and_assoc]
    exact and_congr_right fun _ => by omega
  rw [hm, hl] at h₂
  unfold short
  omega

private theorem positive (hs : Program (2 * n) s) (hw : Ready s w) : 1 ≤ w.length := by
  rcases hw with h | h
  · omega
  · have := hs.size w h
    omega

private theorem restrict (hs : Program (2 * n) s) (hw : w ∈ s) (hl : w.length ≤ n) :
    Split (short n s) w := by
  obtain ⟨u, v, hu, hv, rfl⟩ := hs.build w hw
  have := positive hs hu
  have := positive hs hv
  rw [List.length_append] at hl
  exact ⟨u, v, hu.imp_right (fun h => mem_filter.mpr ⟨h, by omega⟩),
    hv.imp_right (fun h => mem_filter.mpr ⟨h, by omega⟩), rfl⟩

private theorem complete (hs : Program (2 * n) s) (hm : words n ⊆ middle n s) :
    Program n (short n s) := by
  refine ⟨?_, ?_, ?_⟩
  · intro w h
    obtain ⟨hw, hl⟩ := mem_filter.mp h
    exact ⟨(hs.size w hw).1, hl⟩
  · intro w h
    obtain ⟨hw, hl⟩ := mem_filter.mp h
    exact restrict hs hw hl.le
  · intro w hw _
    exact restrict hs (mem_filter.mp (hm (mem_words.mpr hw))).1 hw.le

/-- At least one two-letter product is needed before making a longer word. -/
private theorem has_pair (hs : Program (2 * n) s) (hn : 2 ≤ n) :
    ∃ t ∈ s, t.length = 2 := by
  have step (v : Word) (h : Split s v) (hv : 3 ≤ v.length) :
      ∃ u ∈ s, u.length < v.length := by
    obtain ⟨a, b, ha, hb, rfl⟩ := h
    have := positive hs ha
    have := positive hs hb
    rw [List.length_append] at hv ⊢
    by_cases e : a.length = 1
    · exact ⟨b, hb.resolve_left (by omega), by omega⟩
    · exact ⟨a, ha.resolve_left e, by omega⟩
  let v := List.replicate (2 * n) false
  have hv : v.length = 2 * n := List.length_replicate
  obtain ⟨u, hu, _⟩ := step v (hs.output v hv (by omega)) (by omega)
  obtain ⟨t, ht, hmin⟩ := exists_min_image s List.length ⟨u, hu⟩
  refine ⟨t, ht, ?_⟩
  have := (hs.size t ht).1
  by_contra! bad
  obtain ⟨z, hz, hlt⟩ := step t (hs.build t ht) (by omega)
  exact (hmin z hz).not_gt hlt

/-- At any fixed length greater than two, a single available nonletter t
of length two and the two free letters make at most four different words. -/
private theorem few (hs : Program (2 * n) s) {j : ℕ} (hj : 3 ≤ j)
    {t : Word} (ht : t.length = 2)
    (single : ∀ u ∈ short n s, u.length < j → u = t) :
    (middle j (short n s)).card ≤ 4 := by
  let candidates : Pool := if j = 3 then
    (words 1).image (t ++ ·) ∪ (words 1).image (· ++ t) else {t ++ t}
  have small : candidates.card ≤ 4 := by
    unfold candidates
    split
    · exact (card_union_le _ _).trans
        ((Nat.add_le_add card_image_le card_image_le).trans (by simp))
    · simp
  refine (card_le_card ?_).trans small
  intro w hw
  obtain ⟨hw, he⟩ := mem_filter.mp hw
  obtain ⟨hw, hl⟩ := mem_filter.mp hw
  obtain ⟨u, v, hu, hv, rfl⟩ := hs.build w hw
  have := positive hs hu
  have := positive hs hv
  rw [List.length_append] at he hl
  have factor (a : Word) (ha : Ready s a) (lt : a.length < j) :
      a.length = 1 ∨ a = t := by
    by_cases h : a.length = 1
    · exact .inl h
    · exact .inr (single a (mem_filter.mpr ⟨ha.resolve_left h, by omega⟩) lt)
  unfold candidates
  rcases factor u hu (by omega) with h | rfl <;>
    rcases factor v hv (by omega) with k | rfl
  · omega
  · rw [if_pos (show j = 3 by omega)]
    exact mem_union_right _ (mem_image.mpr ⟨u, mem_words.mpr h, rfl⟩)
  · rw [if_pos (show j = 3 by omega)]
    exact mem_union_left _ (mem_image.mpr ⟨v, mem_words.mpr k, rfl⟩)
  · simp [show j ≠ 3 by omega]

/-- Five or more partners at a given length require two slots outside it. -/
private def capacity (a : ℕ) := if a ≤ 4 then max 2 a else max 4 (a - 2)

private theorem partner_bound (hs : Program (2 * n) s) (hn : 3 ≤ n) (j : ℕ) :
    (partners n s j).card ≤ capacity (short n s).card := by
  unfold partners capacity
  split
  · rw [card_words]
    split <;> omega
  have hs' : (middle j (short n s)).card ≤ (short n s).card := card_filter_le _ _
  split
  · omega
  by_cases h : j ≤ 2
  · have sub : middle j (short n s) ⊆ words j :=
      fun _ hw => mem_words.mpr (mem_filter.mp hw).2
    have b := card_le_card sub
    rw [card_words] at b
    have : 2 ^ j ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide : 2 > 0) h
    omega
  obtain ⟨t, ht, he⟩ := has_pair hs (by omega)
  have ht' : t ∈ short n s := mem_filter.mpr ⟨ht, by omega⟩
  by_cases e : ∀ u ∈ short n s, u.length < j → u = t
  · have := few hs (by omega : 3 ≤ j) he e
    omega
  push Not at e
  obtain ⟨u, hu, hl, hne⟩ := e
  have sub : middle j (short n s) ⊆ ((short n s).erase t).erase u := by
    intro w hw
    obtain ⟨hw, eq⟩ := mem_filter.mp hw
    exact mem_erase.mpr ⟨by rintro rfl; omega, mem_erase.mpr ⟨by rintro rfl; omega, hw⟩⟩
  have b := card_le_card sub
  rw [card_erase_of_mem (mem_erase.mpr ⟨hne, hu⟩), card_erase_of_mem ht'] at b
  omega

private def fromLong (n : ℕ) (s : Pool) (w : Word) : Pool :=
  let p := partners n s (2 * n - w.length)
  p.image (· ++ w) ∪ p.image (w ++ ·)

private theorem unbalanced {u v : Word} (hu : Ready s u) (hv : Ready s v)
    (hv' : n < v.length) (h : u.length + v.length = 2 * n) :
    v ∈ long n s ∧ u ∈ partners n s (2 * n - v.length) := by
  refine ⟨mem_filter.mpr ⟨hv.resolve_left (by omega), hv'⟩, ?_⟩
  unfold partners
  split
  · exact mem_words.mpr (by omega)
  · exact mem_filter.mpr ⟨mem_filter.mpr ⟨hu.resolve_left (by omega), by omega⟩, by omega⟩

private theorem cover (hs : Program (2 * n) s) (hn : 2 ≤ n) :
    words (2 * n) ⊆ ((middle n s ×ˢ middle n s).image fun p => p.1 ++ p.2) ∪
      (long n s).biUnion (fromLong n s) := by
  intro w hw
  obtain ⟨u, v, hu, hv, rfl⟩ := hs.output w (mem_words.mp hw) (by omega)
  have h := mem_words.mp hw
  rw [List.length_append] at h
  by_cases h₁ : n < v.length
  · obtain ⟨hl, hp⟩ := unbalanced hu hv h₁ h
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨v, hl, mem_union_left _ (mem_image.mpr ⟨u, hp, rfl⟩)⟩)
  by_cases h₂ : n < u.length
  · obtain ⟨hl, hp⟩ := unbalanced hv hu h₂ (by omega)
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨u, hl, mem_union_right _ (mem_image.mpr ⟨v, hp, rfl⟩)⟩)
  have hum : u ∈ middle n s := mem_filter.mpr ⟨hu.resolve_left (by omega), by omega⟩
  have hvm : v ∈ middle n s := mem_filter.mpr ⟨hv.resolve_left (by omega), by omega⟩
  exact mem_union_left _ (mem_image.mpr ⟨(u, v), mem_product.mpr ⟨hum, hvm⟩, rfl⟩)

/-- Charge a balanced cut to its ordered pair, and any other cut to its
    longer factor, the shorter partner of fixed length and a side. -/
private theorem sharp_count (hs : Program (2 * n) s) (hn : 3 ≤ n) :
    (2 ^ n) ^ 2 ≤ (middle n s).card ^ 2 + 2 * capacity (short n s).card * (long n s).card := by
  have h := (card_le_card (cover hs (by omega))).trans (card_union_le _ _)
  rw [card_words, mul_comm 2 n, pow_mul] at h
  refine h.trans (Nat.add_le_add ?_ ?_)
  · refine card_image_le.trans ?_
    rw [card_product, sq]
  · refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _w ∈ long n s, 2 * capacity (short n s).card := by
        apply sum_le_sum
        intro w _
        unfold fromLong
        rw [two_mul (capacity _)]
        exact (card_union_le _ _).trans (Nat.add_le_add
          (card_image_le.trans (partner_bound hs hn _)) (card_image_le.trans (partner_bound hs hn _)))
      _ = _ := by rw [sum_const, mul_comm _ (long n s).card]; rfl

/-- Spare capacity needed when m central words are absent. -/
private def gap (N c s K m : ℤ) := m * (2 * N - m) - 2 * K * (c + m - s)

private theorem endpoints {N c s K : ℤ} (hN : 8 ≤ N) (hc : 0 ≤ c)
    (hK : 0 ≤ K)
    (hk : K = 2 ∧ 1 ≤ s ∨ K = 3 ∧ 3 ≤ s ∨ K = 4 ∧ 4 ≤ s ∨ K + 2 ≤ s)
    (h₁ : 4 * c ≤ N + 8) (h₂ : 4 * c ≤ 2 * N - 4)
    (h₃ : c ^ 2 + 3 < 4 * N + 2 * c) :
    0 < gap N c s K 1 ∧ 0 < gap N c s K N := by
  unfold gap
  rcases hk with ⟨rfl, hs'⟩ | ⟨rfl, hs'⟩ | ⟨rfl, hs'⟩ | h
  · constructor <;> nlinarith [sq_nonneg (N - 8)]
  · constructor <;> nlinarith [sq_nonneg (N - 8)]
  · constructor <;> nlinarith [sq_nonneg (N - 8)]
  have lost := mul_le_mul_of_nonneg_left h hK
  constructor
  · linarith [sq_nonneg (c - 1 - 2 * K)]
  · have h₄ : (8 * (c + N - 1)) ^ 2 ≤ (11 * N) ^ 2 := by
      have h₅ : 0 ≤ 8 * (c + N - 1) := by omega
      exact pow_le_pow_left₀ h₅ (by linarith) 2
    nlinarith [sq_nonneg (c + N - 1 - 2 * K)]

/-- A concave quadratic is positive between two positive endpoints. -/
private theorem gap_pos {N c s K m : ℤ} (hN : 8 ≤ N) (h₀ : 1 ≤ m) (hm : m ≤ N)
    (h : 0 < gap N c s K 1 ∧ 0 < gap N c s K N) :
    0 < gap N c s K m := by
  by_cases he : m = N
  · exact he.symm ▸ h.2
  have h₁ := mul_pos (sub_pos.mpr (lt_of_le_of_ne hm he)) h.1
  have h₂ := mul_nonneg (sub_nonneg.mpr h₀) h.2.le
  have h₃ := mul_nonneg (mul_nonneg (show 0 ≤ N - 1 by omega)
    (sub_nonneg.mpr hm)) (sub_nonneg.mpr h₀)
  apply pos_of_mul_pos_right _ (show 0 ≤ N - 1 by omega)
  unfold gap at *
  linarith only [h₁, h₂, h₃]

private theorem strict_cost (hn : 3 ≤ n) {a l r : ℕ} (ha : 1 ≤ a) (hr : r < 2 ^ n)
    (cover : (2 ^ n) ^ 2 ≤ r ^ 2 + 2 * capacity a * l) :
    cost n + 2 ^ n < a + r + l := by
  have hN : 8 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 2 > 0) hn
  have h₁ := coarse n
  have h₂ : 4 * cost n + 4 ≤ 2 * 2 ^ n := by
    by_cases he : n = 3
    · subst n
      have : cost 3 ≤ 3 := by simpa using odd_upper (n := 1) (by decide)
      omega
    have : 16 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 2 > 0) (show 4 ≤ n by omega)
    omega
  have hk : capacity a = 2 ∧ 1 ≤ a ∨ capacity a = 3 ∧ 3 ≤ a ∨
      capacity a = 4 ∧ 4 ≤ a ∨ capacity a + 2 ≤ a := by
    unfold capacity
    split <;> omega
  have ep := endpoints (N := (2 : ℤ) ^ n) (c := cost n) (s := a) (K := capacity a)
    (by exact_mod_cast hN) (by omega) (by omega) (by exact_mod_cast hk)
    (by exact_mod_cast h₁) (by
      apply le_sub_iff_add_le.mpr
      exact_mod_cast h₂) (by exact_mod_cast square_bound hn)
  have hN' : 8 ≤ (2 : ℤ) ^ n := by exact_mod_cast hN
  have hr' : (r : ℤ) < 2 ^ n := by exact_mod_cast hr
  have gp := gap_pos (m := 2 ^ n - r) hN' (by omega) (by omega) ep
  have hc : ((2 : ℤ) ^ n) ^ 2 ≤ (r : ℤ) ^ 2 + 2 * capacity a * l := by exact_mod_cast cover
  unfold gap at gp
  by_contra! bad
  have hu : (a : ℤ) + r + l ≤ cost n + 2 ^ n := by exact_mod_cast bad
  have hl : (l : ℤ) ≤ cost n + (2 ^ n - (r : ℤ)) - a := by omega
  linarith only [gp, hc, mul_le_mul_of_nonneg_left hl (Int.natCast_nonneg (capacity a))]

private theorem no_missing (hs : Program (2 * n) s) (hn : 2 ≤ n)
    (h : s.card ≤ cost n + 2 ^ n) : words n ⊆ middle n s := by
  obtain ⟨t, ht, he⟩ := has_pair hs hn
  have sub : middle n s ⊆ words n := fun _ hw => mem_words.mpr (mem_filter.mp hw).2
  by_contra bad
  have hr := card_lt_card (show middle n s ⊂ words n from ⟨sub, bad⟩)
  rw [card_words] at hr
  rw [← partition n s] at h
  by_cases h₂ : n = 2
  · subst n
    have hcov := count hs hn
    have z : short 2 s = ∅ := by
      ext w
      simp only [short, mem_filter, notMem_empty, iff_false]
      exact fun hw => (hs.size w hw.1).1.not_gt hw.2
    have hpos := card_pos.mpr (show (middle 2 s).Nonempty from ⟨t, mem_filter.mpr ⟨ht, he⟩⟩)
    rw [free (n := 2) (by decide)] at h
    rw [z, card_empty] at hcov h
    norm_num [cap] at hcov hr h
    nlinarith
  have ha : 1 ≤ (short n s).card :=
    card_pos.mpr ⟨t, mem_filter.mpr ⟨ht, by omega⟩⟩
  exact (strict_cost (by omega) ha hr (sharp_count hs (by omega))).not_ge h

/-- Every optimal intermediate pool is precisely an optimal pool for
the half length together with all the half-length words. -/
theorem optimal_structure (hs : Program (2 * n) s) (hn : 2 ≤ n) (h : s.card = cost (2 * n)) :
    middle n s = words n ∧ long n s = ∅ ∧
      Program n (short n s) ∧ (short n s).card = cost n := by
  have limit := h.le.trans (even_upper hn)
  have hm := no_missing hs hn limit
  have eq := Subset.antisymm
    (show middle n s ⊆ words n from fun _ hw => mem_words.mpr (mem_filter.mp hw).2) hm
  have hs' := complete hs hm
  have part := partition n s
  rw [eq, card_words] at part
  have := hs'.bound
  exact ⟨eq, card_eq_zero.mp (by omega), hs', by omega⟩

/-- Every feasible final cut in a minimum pool is balanced. -/
theorem balanced_outputs (hs : Program (2 * n) s) (hn : 2 ≤ n)
    (h : s.card = cost (2 * n)) {u v : Word} (hu : Ready s u) (hv : Ready s v)
    (hlen : (u ++ v).length = 2 * n) : u.length = n ∧ v.length = n := by
  have empty := (optimal_structure hs hn h).2.1
  have bound (w : Word) (hw : Ready s w) : w.length ≤ n := by
    rcases hw with h₁ | h₁
    · omega
    by_contra! hlt
    have mem : w ∈ long n s := mem_filter.mpr ⟨h₁, hlt⟩
    rw [empty] at mem
    exact notMem_empty w mem
  have := bound u hu
  have := bound v hv
  rw [List.length_append] at hlen
  omega

end BinaryProgram.Rigidity
