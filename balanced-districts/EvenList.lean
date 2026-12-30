module

public import ElectionRows

@[expose] public section

/-!
# All electorates with an even optimum

Minimize twice the vote bill plus a parity bit. The bit breaks equal
bills in favor of even district counts and never reverses a strict cost
comparison. The finite reduction below uses the Lean kernel.
-/

namespace LastEven.Fixed

def encoded (n k : ℕ) := 2*cost n k + k%2

def best (n : ℕ) : ℕ → ℕ
  | 0 => encoded n 1
  | k+1 => min (encoded n (k+1)) (best n k)

def hasEven (n : ℕ) : Bool := decide (1 ≤ n) && decide (best n n % 2 = 0)

def listed : List ℕ := [2,3,5,6,8,9,11,12,14,15,18,20,21,28,33,34,35,40,41,42,54,55,
  56,62,63,75,76,77,88,99,130,131,132,164,165,206,207,208,209,210,300,341,342]

set_option maxRecDepth 8000 in
theorem computed : (List.range 343).filter hasEven = listed := by decide +kernel

lemma best_spec (n t : ℕ) :
    (∃ k, 1 ≤ k ∧ k ≤ max 1 t ∧ encoded n k = best n t) ∧
    ∀ k, 1 ≤ k → k ≤ t → best n t ≤ encoded n k := by
  induction t with
  | zero => exact ⟨⟨1,by decide,by decide,rfl⟩,fun k hk ht => by omega⟩
  | succ t ih =>
    rw [best]
    constructor
    · obtain ⟨k,hk,hl,he⟩ := ih.1
      by_cases h : encoded n (t+1) ≤ best n t
      · exact ⟨t+1,by omega,by omega,(min_eq_left h).symm⟩
      · exact ⟨k,hk,by omega,he.trans (min_eq_right (le_of_not_ge h)).symm⟩
    · intro k hk h
      by_cases he : k=t+1
      · rw [he]; exact min_le_left _ _
      exact (min_le_right _ _).trans (ih.2 k hk (by omega))

theorem hasEven_iff (n : ℕ) : hasEven n = true ↔ evenOptimum n := by
  simp only [hasEven,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨hn,hbit⟩
    obtain ⟨k,hk,hle,he⟩ := (best_spec n n).1
    have hk' : k ≤ n := by omega
    obtain ⟨j,hj,hj',hjc⟩ := best_exists hn
    have hg := (best_spec n n).2 j hj hj'
    have hmin := global_le hk hk'
    unfold encoded at he hg
    have hit : cost n k = a n := by omega
    have hw := (minimum hk hk').1
    rw [hit] at hw
    obtain ⟨d,xs,hd,hx,hm,hv,hs,hk''⟩ := hw
    exact ⟨d,xs,hd,hx,hm,hv,hs,by rw [Nat.even_iff]; omega⟩
  · rintro ⟨d,xs,hd,hx,hm,hv,hs,hk⟩
    have hw : win n xs.length (a n) := ⟨d,xs,hd,hx,hm,hv,hs,rfl⟩
    obtain ⟨hk1,hk2,hc⟩ := necessary hw
    have hg := (best_spec n n).2 _ hk1 hk2
    obtain ⟨j,hj,hj',he⟩ := (best_spec n n).1
    have hjc := global_le hj (show j ≤ n by omega)
    rw [Nat.even_iff] at hk
    unfold encoded at he hg
    omega

theorem classification (n : ℕ) : evenOptimum n ↔ n ∈ listed := by
  rw [← computed,List.mem_filter,List.mem_range,hasEven_iff]
  exact ⟨fun h => ⟨Nat.lt_succ_of_le (last n h),h⟩,And.right⟩

theorem count_even : {n : ℕ | evenOptimum n} = {n | n ∈ listed} ∧
    listed.Nodup ∧ listed.length = 43 :=
  ⟨Set.ext classification, by decide +kernel, by decide +kernel⟩

end LastEven.Fixed
