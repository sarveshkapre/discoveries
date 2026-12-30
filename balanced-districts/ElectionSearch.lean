module

public import OddOptimum

@[expose] public section

/-!
# A two-candidate optimizer for balanced districts

At fixed x = u + 2v - 1 the magnitudes |u - 2v| form a progression
of step two or four. Only the nearest values on either side of the
real target can improve the result. This module turns the existence
and interval theorems into a certified integer search.
-/

namespace LastEven.Search

def mag (u v : ℕ) := u - 2*v + (2*v - u)

def progression (x t : ℕ) : Prop :=
  if x%2 = 0 then t%2 = 1 ∧ t ≤ x-1
  else t%4 = (x+1)%4 ∧ t ≤ x-3

lemma in_progression {u v : ℕ} (hu : 0 < u) (hv : 0 < v) {x : ℕ} (hx : x+1 = u+2*v) :
    progression x (mag u v) := by
  unfold progression mag
  split <;> omega

def districtHalf (x t : ℕ) :=
  if (x+1)%4 = t%4 then (x+1-t)/4 else (x+1+t)/4

lemma realizes {x t : ℕ} (hx : 2 ≤ x) (ht : progression x t) :
    let v := districtHalf x t
    let u := x+1-2*v
    0 < u ∧ 0 < v ∧ x+1 = u+2*v ∧ mag u v = t := by
  unfold progression at ht
  dsimp only [districtHalf,mag]
  split at ht <;> split <;> omega

def clamp (l h d r : ℕ) := min h (l+d*((r-l)/d))

def below (x r : ℕ) :=
  if x%2 = 0 then clamp 1 (x-1) 2 r else clamp ((x+1)%4) (x-3) 4 r

def above (x r : ℕ) :=
  if x%2 = 0 then min (x-1) (below x r+2) else min (x-3) (below x r+4)

lemma straddle {x : ℕ} (hx : 2 ≤ x) (r : ℕ) :
    progression x (below x r) ∧ progression x (above x r) ∧
    ∀ t, progression x t →
      t = below x r ∨ t = above x r ∨ t < below x r ∧ below x r ≤ r ∨
      r < above x r ∧ above x r < t := by
  by_cases he : x%2 = 0
  · simp only [above,below,progression,ite_eq_left he,clamp]
    refine ⟨by omega,by omega,?_⟩
    intro t ht
    omega
  · simp only [above,below,progression,ite_eq_right he,clamp]
    refine ⟨by omega,by omega,?_⟩
    intro t ht
    omega

/-- The skew penalty on a magnitude t at fixed sum x. -/
def fine (n x t : ℕ) : ℤ :=
  let δ := (x:ℤ)^2 - (t:ℤ)^2 - (2*(n:ℤ)+1)
  max δ (-3*δ)

def target (n x : ℕ) := (x^2-(2*n+1)).sqrt

lemma fine_le_left {n x i j : ℕ} (hi : i ≤ j) (hj : j ≤ target n x) :
    fine n x j ≤ fine n x i := by
  by_cases hm : i = j
  · rw [hm]
  have hs := (Nat.mul_self_le_mul_self hj).trans (Nat.sqrt_le (x^2-(2*n+1)))
  have hb : 0 < j*j := Nat.mul_pos (by omega) (by omega)
  have h₁ : (j:ℤ)^2+(2*(n:ℤ)+1) ≤ (x:ℤ)^2 := by
    exact_mod_cast (show j^2+(2*n+1) ≤ x^2 by rw [sq]; omega)
  have h₂ : (i:ℤ)^2 ≤ (j:ℤ)^2 := by exact_mod_cast Nat.pow_le_pow_left hi 2
  unfold fine
  dsimp
  omega

lemma fine_le_right {n x i j : ℕ} (hi : target n x < i) (hj : i ≤ j) :
    fine n x i ≤ fine n x j := by
  have hs := (Nat.lt_succ_sqrt (x^2-(2*n+1))).trans_le (Nat.mul_self_le_mul_self hi)
  have h₁ : (x:ℤ)^2 < (i:ℤ)^2+(2*(n:ℤ)+1) := by
    exact_mod_cast (show x^2 < i^2+(2*n+1) by rw [sq i]; omega)
  have h₂ : (i:ℤ)^2 ≤ (j:ℤ)^2 := by exact_mod_cast Nat.pow_le_pow_left hj 2
  unfold fine
  dsimp
  omega

lemma two_nearest {n x t : ℕ} (hx : 2 ≤ x) (ht : progression x t) :
    min (fine n x (below x (target n x))) (fine n x (above x (target n x))) ≤ fine n x t := by
  rcases (straddle hx (target n x)).2.2 t ht with h | h | ⟨hi,hj⟩ | ⟨hi,hj⟩
  · rw [h]; exact min_le_left _ _
  · rw [h]; exact min_le_right _ _
  · exact min_le_of_left_le (fine_le_left hi.le hj)
  · exact min_le_of_right_le (fine_le_right hi hj.le)

lemma priced (n u v x t : ℕ) (hx : x+1 = u+2*v) (ht : mag u v = t) :
    2*(4*(offer n u v:ℤ)-n-1) = 2*(x:ℤ) + fine n x t := by
  have ht' : (t:ℤ)^2 = ((u:ℤ)-2*v)^2 := by
    unfold mag at ht
    rcases le_total u (2*v) with h|h
    · rw [show (t:ℤ) = 2*v-(u:ℤ) by omega]; ring
    · rw [show (t:ℤ) = u-2*(v:ℤ) by omega]
  rw [price,penalty,fine,ht',show (x:ℤ)=u+2*(v:ℤ)-1 by omega]
  ring_nf

def bill (n x t : ℕ) :=
  let v := districtHalf x t
  offer n (x+1-2*v) v

lemma bill_bound {n x t : ℕ} (hn : 1 ≤ n) (hx : 2 ≤ x) (ht : progression x t) :
    a n ≤ bill n x t ∧ 2*(4*(bill n x t:ℤ)-n-1) = 2*(x:ℤ) + fine n x t := by
  obtain ⟨hu,hv,hs,hm⟩ := realizes hx ht
  exact ⟨all_offer_upper hn hu hv,priced _ _ _ _ _ hs hm⟩

def bestAt (n x : ℕ) :=
  min (bill n x (below x (target n x))) (bill n x (above x (target n x)))

lemma bestAt_spec {n x : ℕ} (hn : 1 ≤ n) (hx : 2 ≤ x) :
    a n ≤ bestAt n x ∧
    ∀ u v : ℕ, 0 < u → 0 < v → x+1 = u+2*v → bestAt n x ≤ offer n u v := by
  obtain ⟨hl,hr,_⟩ := straddle hx (target n x)
  obtain ⟨h₁,h₂⟩ := bill_bound hn hx hl
  obtain ⟨h₃,h₄⟩ := bill_bound hn hx hr
  refine ⟨le_min h₁ h₃,?_⟩
  intro u v hu hv he
  have ht := two_nearest (n:=n) hx (in_progression hu hv he)
  have hp := priced n u v x _ he rfl
  unfold bestAt
  omega

def start (n : ℕ) := if n < 343 then 2 else (2*n).sqrt
def stop (n : ℕ) := if n < 343 then 3*n-1 else searchTop n

lemma start_ge {n : ℕ} : 2 ≤ start n := by
  unfold start
  split
  · exact le_rfl
  · apply Nat.le_sqrt.mpr; omega

lemma short_window {n u v : ℕ} (hn : 1 ≤ n) (hu : 0 < u) (hv : 0 < v)
    (he : a n = offer n u v) :
    start n ≤ u+2*v-1 ∧ u+2*v-1 ≤ stop n := by
  by_cases hs : n < 343
  · rw [start,stop,ite_eq_left hs,ite_eq_left hs]
    have hb := all_offer_upper hn (by decide : 0 < 1) (by decide : 0 < 1)
    have ht := price n u v
    have hp : 0 ≤ penalty n u v := by unfold penalty; dsimp; omega
    have hf : offer n 1 1 = n := by unfold offer; omega
    omega
  · rw [start,stop,ite_eq_right hs,ite_eq_right hs]
    obtain ⟨h₀,h₁,_⟩ := search_window (by omega : 343 ≤ n) hu hv he
    omega

def least (n l : ℕ) : ℕ → ℕ
  | 0 => bestAt n l
  | w+1 => min (least n l w) (bestAt n (l+w+1))

lemma least_spec {n l : ℕ} (hn : 1 ≤ n) (hl : 2 ≤ l) (w : ℕ) :
    a n ≤ least n l w ∧ ∀ x, l ≤ x → x ≤ l+w → least n l w ≤ bestAt n x := by
  induction w with
  | zero =>
    refine ⟨(bestAt_spec hn hl).1,?_⟩
    intro x hx hx'
    have : x = l := by omega
    rw [this,least]
  | succ w ih =>
    rw [least]
    refine ⟨le_min ih.1 (bestAt_spec hn (by omega)).1,?_⟩
    intro x hx hx'
    by_cases h : x = l+w+1
    · exact h.symm ▸ min_le_right _ _
    · exact min_le_of_left_le (ih.2 x hx (by omega))

/-- Two progression neighbors per sum, for every positive electorate. -/
def votes (n : ℕ) := least n (start n) (stop n - start n)

theorem votes_eq {n : ℕ} (hn : 1 ≤ n) : votes n = a n := by
  obtain ⟨u,v,hu,hv,he⟩ := (all_product_minimum hn).1
  obtain ⟨h₀,h₁⟩ := short_window hn hu hv he
  obtain ⟨ha,hb⟩ := least_spec hn (start_ge (n:=n)) (stop n - start n)
  apply le_antisymm _ ha
  refine (hb _ h₀ (by omega)).trans ?_
  rw [he]
  exact (bestAt_spec hn (start_ge.trans h₀)).2 u v hu hv (by omega)

theorem votes_optimal {n : ℕ} (hn : 1 ≤ n) :
    oddWin n (votes n) ∧ ∀ V, feasible n V → votes n ≤ V := by
  rw [votes_eq hn]
  exact ⟨odd_optimum hn,fun _ h => Nat.sInf_le (s:={w | feasible n w}) h⟩

end LastEven.Search
