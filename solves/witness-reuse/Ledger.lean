import Unique
import Gate
namespace WitnessDescent.Gate
open Finset
open scoped Classical
noncomputable section
variable {u : ℕ → ℤ} {N s t : ℕ} {M : ℕ → Prop}

def dropAt (u : ℕ → ℤ) (i : ℕ) : ℤ := if u (i+1) = u i - 1 then 1 else 0
def lossAt (u : ℕ → ℤ) (M : ℕ → Prop) (i : ℕ) : ℤ :=
  if u (i+1) = u i + 1 ∧ ¬M i then 1 else 0
def D (u : ℕ → ℤ) (s t : ℕ) := ∑ i ∈ Ico s t, dropAt u i
def L (u : ℕ → ℤ) (M : ℕ → Prop) (s t : ℕ) := ∑ i ∈ Ico s t, lossAt u M i
def credit (u : ℕ → ℤ) (s t : ℕ) := u t - u s
def selected (M : ℕ → Prop) (t : ℕ) := (range t).filter M
def balance (u : ℕ → ℤ) (M : ℕ → Prop) (t : ℕ) :=
  ((downs u 0 t).card : ℤ) - (selected M t).card

def Marks (u : ℕ → ℤ) (M : ℕ → Prop) (N : ℕ) := ∀ t < N, M t → u (t+1) = u t + 1

def Guard (w : Bool) (u : ℕ → ℤ) (M : ℕ → Prop) (t : ℕ) := M t → (free w ≤ balance u M t + 1 ∨
    ∃ a, Witness u a t ∧ D u a t ≤ budget w (balance u M t + 1))

def Legal (w : Bool) (u : ℕ → ℤ) (M : ℕ → Prop) (N : ℕ) :=
  Marks u M N ∧ ∀ t < N, Guard w u M t

def Strict (u : ℕ → ℤ) (M : ℕ → Prop) (N : ℕ) :=
  ∀ t < N, L u M t N + balance u M t < credit u t N ∧ 0 ≤ balance u M t

lemma front (f : ℕ → ℤ) (hs : s < t) :
    ∑ i ∈ Ico s t, f i = f s + ∑ i ∈ Ico (s+1) t, f i := by
  rw [← sum_Ico_consecutive f (Nat.le_succ s) hs]
  simp

lemma drop_count : D u s t = ((downs u s t).card : ℤ) := by
  simp [D,dropAt,downs]

lemma account (h : UnitWalk u N) (leg : Marks u M N) (ht : t ≤ N) :
    balance u M t = L u M 0 t - credit u 0 t := by
  have cc : ((selected M t).card : ℤ) =
      ∑ i ∈ Ico 0 t, if M i then (1:ℤ) else 0 := by
    rw [← sum_filter, ← range_eq_Ico]
    simp [selected]
  unfold balance credit
  rw [← drop_count, cc, ← sum_Ico_sub u (Nat.zero_le t)]
  unfold D L
  rw [← sum_sub_distrib,← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro i hi
  have bound := (mem_Ico.mp hi).2.trans_le ht
  rcases h i bound with a|a
  · by_cases m : M i <;> simp [dropAt,lossAt,m,a,show u i+1 ≠ u i-1 by omega]
  · have nm : ¬M i := fun m => by have := leg i bound m;omega
    simp [dropAt,lossAt,nm,a,show u i-1 ≠ u i+1 by omega]

lemma first_bad (h : UnitWalk u N) (leg : Marks u M N) (bad : 0 > balance u M N) :
    ∃ n, 0 < n ∧ UnitWalk u n ∧ Marks u M n ∧ Strict u M n := by
  have hex : ∃ n, 0 > balance u M n := ⟨N,bad⟩
  let n := Nat.find hex
  have hn : n ≤ N := Nat.find_min' hex bad
  have hp : 0 > balance u M n := Nat.find_spec hex
  rw [account h leg hn] at hp
  refine ⟨n,?_,fun i hi => h i (hi.trans_le hn),fun i hi => leg i (hi.trans_le hn),?_⟩
  · by_contra! he
    have : n=0 := by omega
    simp [this,L,credit] at hp
  intro t ht
  have h0 : ¬0 > balance u M t := Nat.find_min hex ht
  refine ⟨?_,by omega⟩
  rw [account h leg (ht.le.trans hn)]
  unfold credit L at *
  rw [← sum_Ico_consecutive _ (Nat.zero_le t) ht.le] at hp
  omega

lemma mono_budget {w : Bool} {a b : ℤ} (h : a ≤ b) : budget w a ≤ budget w b := by
  cases w <;> simp only [budget] <;> split_ifs <;> omega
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
end WitnessDescent.Gate
