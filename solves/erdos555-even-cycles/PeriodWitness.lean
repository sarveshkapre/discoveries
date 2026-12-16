import CyclicThreshold

/-! Sufficient tests for a proposed period to be the least positive one.
    The graph parameters supply witnesses for each prime divisor. -/
namespace PeriodWitness
variable {α : Type*}

def repeats (f : ℕ → α) (p : ℕ) : Prop := ∀ n, f (n+p) = f n

theorem mult {f : ℕ → α} {p : ℕ} (h : repeats f p) (a : ℕ) :
    repeats f (p*a) := by
  intro n
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,h _,ih]

theorem least_dvd {f : ℕ → α} {m T : ℕ}
    (pos : 0 < m) (hm : repeats f m)
    (least : ∀ t, 0 < t → repeats f t → m ≤ t) (hT : repeats f T) : m ∣ T := by
  have h : repeats f (T%m) := by
    intro i
    calc
      f (i+T%m) = f ((i+T%m)+m*(T/m)) := (mult hm (T/m) _).symm
      _ = f (i+T) := by rw [Nat.add_assoc, Nat.mod_add_div]
      _ = f i := hT i
  apply Nat.dvd_of_mod_eq_zero
  by_contra ne
  exact (not_lt_of_ge (least _ (Nat.pos_of_ne_zero ne) h)) (Nat.mod_lt _ pos)

theorem minimal {f : ℕ → α} {T : ℕ} (pos : 0 < T) (ht : repeats f T)
    (w : ∀ p : ℕ, Nat.Prime p → p ∣ T →
      ∃ n a, f (n + (T / p)*a) ≠ f n) :
    ∀ b, 0 < b → repeats f b → T ≤ b := by
  classical
  have ex : ∃ m, 0 < m ∧ repeats f m := ⟨T,pos,ht⟩
  let m := Nat.find ex
  have prop : 0 < m ∧ repeats f m := Nat.find_spec ex
  have small (x : ℕ) (px : 0 < x) (hx : repeats f x) : m ≤ x :=
    Nat.find_min' ex ⟨px,hx⟩
  obtain ⟨c,he⟩ := least_dvd prop.1 prop.2 small ht
  by_cases hc : c = 1
  · have e : T = m := by simpa [hc] using he
    rw [e]
    exact small
  obtain ⟨p,hp,t,hct⟩ := Nat.exists_prime_and_dvd hc
  have ep : T = (m*t)*p := by rw [he,hct]; ring
  obtain ⟨n,a,neq⟩ := w p hp (by rw [ep]; exact dvd_mul_left p _)
  have eq : T/p = m*t := by rw [ep,Nat.mul_div_cancel _ hp.pos]
  rw [eq] at neq
  exact (neq (mult (mult prop.2 t) a n)).elim

open CyclicThreshold

theorem extra {L k r : ℕ} {s : ℕ → ℕ}
    (notDiv : ¬ L ∣ 2*k+r)
    (enough : r/2 ≤ s (2*k+r)) :
    feasible s L k (2*k+r) := ⟨notDiv,by omega⟩

theorem maximal_even {L k B : ℕ} {s : ℕ → ℕ}
    (ok : feasible s L k (2*k+2*B)) (all : ∀ m, s m ≤ B)
    (less : ∀ m, Odd m → s m < B) :
    best s L k (2*k+2*B) := by
  refine ⟨ok,?_⟩
  intro m h
  have := h.2
  have b := all m
  by_contra! ne
  have odd : Odd m := ⟨k+B,by omega⟩
  have := less m odd
  omega

#print axioms mult
#print axioms least_dvd
#print axioms minimal
#print axioms extra
#print axioms maximal_even
end PeriodWitness
