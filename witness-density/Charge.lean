module

public import Walk

@[expose] public section

namespace Strip
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
variable {u : ℕ → ℤ} {s t n : ℕ} {y : ℤ}

def delta (u : ℕ → ℤ) (y : ℤ) (i : ℕ) : ℤ :=
  if Up u i then
    let d := y-u i
    max 0 (2*d-3) +
    (if d=2 ∧ ¬Hit u i then 5 else 0) +
    (if d=1 ∧ Prev u i then 5 else 0) -
    (if d=0 ∧ Hit u i then 3 else 0) -
    (if d=1 ∧ Hit u i then 1 else 0) -
    (if d= -1 ∧ Prev u i then 2 else 0)
  else 0

def bank (u : ℕ → ℤ) (y : ℤ) (t : ℕ) := ∑ i ∈ range t, delta u y i

lemma covers (u : ℕ → ℤ) (y : ℤ) (i : ℕ) :
    flow u y i ≤ delta u y i := by
  unfold flow delta
  dsimp only
  split_ifs <;> omega

lemma extra (h : Walk u n) (ht : t ≤ n) (w : Witness u s t) :
    ∃ i ∈ Ico s t, 5 + flow u (u t) i ≤ delta u (u t) i := by
  obtain ⟨k,hk,hk',e,uk,uk'⟩ := double_up h ht w
  by_cases v : Hit u k
  · have eq : u t - u (k+1) = 1 := by unfold Up at uk;omega
    have r : Prev u (k+1) := ⟨k,rfl,v⟩
    refine ⟨k+1,hk',?_⟩
    simp only [flow,delta,ite_eq_left uk',eq,r]
    split_ifs <;> first | omega | tauto
  · have eq : u t - u k = 2 := by omega
    exact ⟨k,hk,by norm_num [flow,delta,uk,eq,v]⟩

lemma more (h : Walk u n) (ht : t ≤ n) (w : Witness u s t) :
    1 ≤ ∑ i ∈ Ico s t, flow u (u t + 1) i := by
  obtain ⟨k,hk,_,_,uk,_⟩ := double_up h ht w
  let a := fun i => flow u (u t+1) i - flow u (u t) i
  have e : 1 ≤ ∑ i ∈ Ico s t, a i := by
    have l : 1 ≤ a k := by simp only [a,flow,ite_eq_left uk];omega
    refine l.trans (single_le_sum ?_ hk)
    intro i _
    simp only [a,flow];split <;> omega
  simp only [a,sum_sub_distrib,balance h ht w,sub_zero] at e
  exact e

lemma ready (h : Walk u n) (ht : t ≤ n) (w : Witness u s t)
    (ih : ∀ i < t, 0 ≤ bank u y i) :
    (y=u t → 5 ≤ bank u y t) ∧ (y=u t+1 → 1 ≤ bank u y t) := by
  have l : (∑ i ∈ Ico s t, delta u y i) ≤ bank u y t := by
    have nz := ih s w.1
    unfold bank at *
    rw [range_eq_Ico] at nz ⊢
    rw [← sum_Ico_consecutive _ (Nat.zero_le s) w.1.le]
    exact le_add_of_nonneg_left nz
  constructor
  · intro eq
    subst y
    obtain ⟨i,hi,he⟩ := extra h ht w
    have le : 5 ≤ ∑ j ∈ Ico s t, (delta u (u t) j - flow u (u t) j) := by
      exact (show 5 ≤ delta u (u t) i - flow u (u t) i by omega).trans
        (single_le_sum (fun j _ => sub_nonneg.mpr (covers _ _ _)) hi)
    rw [sum_sub_distrib,balance h ht w,sub_zero] at le
    exact le.trans l
  · intro eq
    subst y
    exact (more h ht w).trans ((sum_le_sum fun i _ => covers _ _ i).trans l)

lemma next (_hu : Up u t) (p : Prev u t) (h : Walk u n) (ht : t < n)
    (hy : y = u t-1) (ih : ∀ i < t, 0 ≤ bank u y i) :
    2 ≤ bank u y t := by
  obtain ⟨k,rfl,f,w⟩ := p
  obtain ⟨s,v⟩ := w
  have e : y=u k := by unfold Up at f;omega
  have r := (ready h (by omega : k ≤ n) v (y:=y) (fun i hi => ih i (by omega))).1 e
  have a : -3 ≤ delta u y k := by
    simp only [delta,ite_eq_left f,e,sub_self];split_ifs <;> first | omega | tauto
  rw [bank,sum_range_succ]
  change 2 ≤ bank u y k + delta u y k
  omega

theorem nonneg (h : Walk u n) (ht : t ≤ n) (y : ℤ) : 0 ≤ bank u y t := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    cases t with
    | zero => simp [bank]
    | succ i =>
      have b := ih i (by omega) (by omega)
      have r (f : Hit u i) : (y=u i → 5 ≤ bank u y i) ∧ (y=u i+1 → 1 ≤ bank u y i) := by
        obtain ⟨s,v⟩ := f.2
        exact ready h (by omega : i ≤ n) v (y:=y) (fun j hj => ih j (by omega) (by omega))
      have m (a : Up u i) (p : Prev u i) (e : y=u i-1) :=
        next a p h ht e (fun j hj => ih j (by omega) (by omega))
      rw [bank,sum_range_succ]
      change 0 ≤ bank u y i + delta u y i
      by_cases up : Up u i
      · by_cases hit : Hit u i
        · obtain ⟨r0,r1⟩ := r hit
          specialize m up
          by_cases prev : Prev u i
          · specialize m prev
            simp [delta,up,hit,prev]; split_ifs <;> omega
          · simp [delta,up,hit,prev]; split_ifs <;> omega
        · by_cases prev : Prev u i
          · specialize m up prev
            simp [delta,up,hit,prev]; split_ifs <;> omega
          · simp [delta,up,hit,prev]; split_ifs <;> omega
      · simpa [delta,up] using b
end
end Strip
