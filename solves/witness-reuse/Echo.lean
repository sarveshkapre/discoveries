import Overlap
import ReuseProof
namespace Reused
open WitnessDescent Finset
open Valley (weight rise_sum)

def key (u : ℕ → ℤ) (t : ℕ) : ℤ × ℤ :=
  (u t, ∑ i ∈ Ico 0 t, weight u (u t) i)

def history (u : ℕ → ℤ) (a : ℕ) : ℕ → List ℤ
  | 0 => []
  | t+1 => if a ≤ t ∧ u (t+1) = u t+1 then u t :: history u a t else history u a t

variable {u : ℕ → ℤ} {a s t N i : ℕ} {y c : ℤ}

theorem same_start (h : UnitWalk u N) (hi : i ≤ N) (ht : t ≤ N)
    (w : Witness u s i) (v : Witness u s t) : key u i = key u t := by
  have eq : u i = u t := by have := w.2.1;have := v.2.1;omega
  have x := rise_sum h hi w
  have z := rise_sum h ht v
  rw [eq] at x
  unfold key
  rw [eq,← sum_Ico_consecutive _ (Nat.zero_le s) w.1.le,
    ← sum_Ico_consecutive _ (Nat.zero_le s) v.1.le,x,z]

lemma key_sum (st : s ≤ t) (e : key u s = key u t) :
    u s = u t ∧ ∑ i ∈ Ico s t, weight u (u t) i = 0 := by
  simp only [key,Prod.mk.injEq] at e
  obtain ⟨eq,x⟩ := e
  rw [eq,← sum_Ico_consecutive _ (Nat.zero_le s) st] at x
  exact ⟨eq,by omega⟩

lemma valid (h : UnitWalk u N) (ht : t ≤ N) (le : y ≤ u t) :
    allowed y (history u a t) = true := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [history]
    split
    · simp only [allowed,decide_eq_true_eq];omega
    · rename_i no
      by_cases ge : a ≤ t
      · have := h t (by omega)
        exact ih (by omega) (by omega)
      · have none : ∀ j ≤ t, history u a j = [] := by
          intro j
          induction j with
          | zero => intro; rfl
          | succ j ih =>
            intro le
            rw [history,if_neg (by omega)]
            exact ih (by omega)
        rw [none t le_rfl];rfl

/-- Both a literal witness and an earlier rise with the same key suffice. -/
lemma scan_complete (h : UnitWalk u N) (ha : a ≤ s) (st : s ≤ t) (ht : t ≤ N)
    (lo : u s ≤ y) (hi : y ≤ u s + 1)
    (hc : c + ∑ i ∈ Ico s t, weight u y i = 0) :
    scan y c (history u a t) = true ∨
      (u t ≤ u s ∧ allowed (y-1) (history u a t) = true ∧ c=0 ∧ (s=t ∨ u t < u s)) := by
  induction t generalizing c with
  | zero =>
    have : s = 0 := by omega
    subst s
    exact .inr ⟨le_rfl,rfl,by simpa using hc,.inl rfl⟩
  | succ t ih =>
    by_cases e : s = t+1
    · subst s
      exact .inr ⟨le_rfl,valid h ht (by omega),by simpa using hc,.inl rfl⟩
    have lt : s ≤ t := by omega
    rw [sum_Ico_succ_top lt] at hc
    have step := h t (by omega)
    rw [history]
    split
    · rename_i yes
      rw [weight,if_pos yes.2] at hc
      have prev := ih (c:=c+(2*(u t-y)+3)) lt (by omega) (by omega)
      left
      rw [scan,Bool.or_eq_true]
      rcases prev with x|⟨small,ok,z,_⟩
      · exact .inr x
      · exact .inl (by simp [z,show u t ≤ y by omega,ok])
    · rename_i dn
      rw [weight,if_neg (by omega),add_zero] at hc
      exact (ih lt (by omega) hc).imp_right (fun b => ⟨by omega,b.2.1,b.2.2.1,.inr (by omega)⟩)

theorem accepts (h : UnitWalk u N) (ha : a ≤ s) (st : s < t) (ht : t ≤ N)
    (which : Witness u s t ∨ key u s = key u t) : hit (u t) (history u a t) = true := by
  have data : u s ≤ u t ∧ u t ≤ u s+1 ∧ ∑ i ∈ Ico s t, weight u (u t) i = 0 := by
    rcases which with w|e
    · have := w.2.1
      exact ⟨by omega,by omega,rise_sum h ht w⟩
    · obtain ⟨eq,x⟩ := key_sum st.le e
      exact ⟨by omega,by omega,x⟩
  exact (scan_complete h ha st.le ht data.1 data.2.1 (c:=0)
    (by rw [data.2.2,add_zero])).resolve_right (by omega)

end Reused
#print axioms Reused.accepts
#print axioms Reused.same_start
