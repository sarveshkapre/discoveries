import Unique
import Reverse

/-! Suffix accounting and sharp bounds for the area of the missing part of a witness. -/
namespace WitnessDescent.Reverse
open Finset
open scoped Classical
noncomputable section

variable {u : ℕ → ℤ} {N s t : ℕ} {q : ℤ}

def dropAt (u : ℕ → ℤ) (i : ℕ) : ℤ := if u (i+1) = u i - 1 then 1 else 0
def lossAt (u : ℕ → ℤ) (i : ℕ) : ℤ := if u (i+1) = u i + 1 ∧ ¬Rise u i then 1 else 0
def D (u : ℕ → ℤ) (s t : ℕ) := ∑ i ∈ Ico s t, dropAt u i
def L (u : ℕ → ℤ) (s t : ℕ) := ∑ i ∈ Ico s t, lossAt u i
def credit (q : ℤ) (u : ℕ → ℤ) (s N : ℕ) := q * (u N - u s) - D u s N
def Strict (q : ℤ) (u : ℕ → ℤ) (N : ℕ) :=
  ∀ t < N, q * L u t N < credit q u t N

lemma front (f : ℕ → ℤ) (hs : s < t) :
    ∑ i ∈ Ico s t, f i = f s + ∑ i ∈ Ico (s+1) t, f i := by
  rw [← sum_Ico_consecutive f (Nat.le_succ s) hs]
  simp

lemma credit_step (hs : s < N) :
    credit q u s N = credit q u (s+1) N + q*(u (s+1)-u s) - dropAt u s := by
  unfold credit D
  rw [front _ hs]
  ring

lemma lmono {a : ℕ} (ha : a ≤ s) (hs : s ≤ N) : L u s N ≤ L u a N := by
  unfold L
  rw [← sum_Ico_consecutive _ ha hs]
  exact le_add_of_nonneg_left (sum_nonneg fun i _ => by unfold lossAt; split <;> decide)

lemma credit_count (q : ℤ) (h : UnitWalk u N) :
    credit q u 0 N - q * L u 0 N =
    q * ((rises u N).card : ℤ) - (q+1) * ((downs u 0 N).card : ℤ) := by
  have wr : ((rises u N).card : ℤ) =
      ∑ i ∈ Ico 0 N, if Rise u i then (1:ℤ) else 0 := by
    rw [← sum_filter, ← range_eq_Ico]
    simp [rises]
  have dd : ((downs u 0 N).card : ℤ) = D u 0 N := by
    simp [D,dropAt,downs]
  have hs : u N - u 0 = ((rises u N).card : ℤ) + L u 0 N - D u 0 N := by
    rw [← sum_Ico_sub u (Nat.zero_le N),wr,L,D,← sum_add_distrib,← sum_sub_distrib]
    refine sum_congr rfl ?_
    intro i hi
    rcases h i (mem_Ico.mp hi).2 with uph | dnh
    · by_cases hh : Rise u i <;> simp [uph,hh,dropAt,lossAt,show u i + 1 ≠ u i - 1 by omega]
    · have hh : ¬Rise u i := fun hh => by have := hh.1; omega
      simp [dnh,hh,dropAt,lossAt,show u i - 1 ≠ u i + 1 by omega]
  rw [credit,hs,dd]
  ring

theorem first_bad (q : ℤ) (h : UnitWalk u N)
    (hf : (q+1) * ((downs u 0 N).card : ℤ) < q * ((rises u N).card : ℤ)) :
    ∃ n, 0 < n ∧ UnitWalk u n ∧ Strict q u n := by
  have hex : ∃ n, credit q u 0 n - q * L u 0 n > 0 := ⟨N, by rw [credit_count q h]; omega⟩
  let n := Nat.find hex
  have hn : n ≤ N := Nat.find_min' hex (by rw [credit_count q h]; omega)
  have hp : credit q u 0 n - q * L u 0 n > 0 := Nat.find_spec hex
  refine ⟨n, ?_, fun i hi => h i (hi.trans_le hn), ?_⟩
  · by_contra! he
    have he' : n = 0 := by omega
    simp [he',credit,L,D] at hp
  · intro t ht
    have h0 : ¬credit q u 0 t - q * L u 0 t > 0 := Nat.find_min hex ht
    unfold credit D L at *
    rw [← sum_Ico_consecutive _ (Nat.zero_le t) ht.le,
        ← sum_Ico_consecutive _ (Nat.zero_le t) ht.le] at hp
    linarith

/-- With b down-steps, z net drop and area a relative to the starting height,
the two extremal orders put every step of one kind before the other kind. -/
theorem envelope (h : UnitWalk u N) (hst : s ≤ t) (ht : t ≤ N) :
    let z := u s - u t
    let a := ∑ i ∈ Ico s t, (u i - u s)
    let b := D u s t
    0 ≤ b ∧ z ≤ b ∧ z*(z+1) - 2*a ≤ 2*b*b ∧ 2*a + z*(z-1) ≤ 2*(b-z)*(b-z) := by
  induction t with
  | zero => have : s = 0 := by omega
            simp [this,D]
  | succ t ih =>
    by_cases he : s = t+1
    · simp [he,D]
    have hst' : s ≤ t := by omega
    obtain ⟨p1,p2,p3,p4⟩ := ih hst' (by omega)
    have hd : D u s (t+1) = D u s t + dropAt u t := sum_Ico_succ_top hst' _
    dsimp only
    rw [hd, sum_Ico_succ_top hst']
    rcases h t ht with hu | hd'
    · rw [hu,show dropAt u t = 0 by simp [dropAt,hu]; omega]
      refine ⟨by omega,by omega,?_,?_⟩ <;> linarith
    · rw [hd',show dropAt u t = 1 by simp [dropAt,hd']]
      refine ⟨by omega,by omega,?_,?_⟩ <;> linarith

end
end WitnessDescent.Reverse
