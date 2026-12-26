import JumpBound
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-! A finite binary automaton for the deficit, including its value at zero.
We exhibit a finite state space, the state reached at each prefix, the transition
and the output. The choice of a representative for the transition is immaterial. -/
namespace Jump

def deviation (d n : ℕ) := n - 2*H d n
def width (d : ℕ) := 2*d+2
def deficit (a : ℕ → ℕ) (n : ℕ) := (3*n-1)/2 - a n

/-- The certificate for a DFA with output reading from the most significant end.
The initial state is prefix 0. Leading zeroes fix it. -/
def BinaryAutomatic (f : ℕ → ℕ) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (run : ℕ → Q) (step : Q → Fin 2 → Q) (out : Q → ℕ),
    (∀ n b, run (2*n + b.val) = step (run n) b) ∧ (∀ n, f n = out (run n))

variable {d n m : ℕ}

theorem decomp (hd : 0 < d) (n : ℕ) : deviation d n + 2*H d n = n := by
  unfold deviation
  rcases Nat.eq_zero_or_pos n with h | h
  · simp [h]
  · have := h_upper hd h
    omega

/-- Two centered windows agree, including all offsets in the closed interval. -/
def agrees (d n m : ℕ) : Prop :=
  ∀ i j, i+m=j+n → n ≤ i+width d → i ≤ n+width d →
    deviation d i = deviation d j

theorem agrees_symm (w : agrees d n m) : agrees d m n := by
  intro i j e l r
  exact (w j i e.symm (by omega) (by omega)).symm

theorem transport (hd : 0 < d) (hn : width d ≤ n) (hm : width d ≤ m)
    (w : agrees d n m) {x y : ℕ} (e : x+2*m=y+2*n)
    (lo : 2*n ≤ x + width d) (hi : x ≤ 2*n+width d+1) :
    deviation d y ≤ deviation d x := by
  let a := H d x
  let b := a+m-n
  have x₁ : x ≤ 2*a+d+1 := h_lower hd x
  have x₂ : 2*a < x := h_upper hd (by unfold width at *; omega)
  have ha : 0 < a := by unfold width at *; omega
  have hb : 0 < b := by unfold b; unfold width at *; omega
  have ab : a+m=b+n := by unfold b; unfold width at *; omega
  have h₀ := w a b ab (by unfold width at *; omega) (by unfold width at *; omega)
  have h₁ := w (a+d) (b+d) (by omega)
    (by unfold width at *; omega) (by unfold width at *; omega)
  have eq : cut d a + 2*m = cut d b + 2*n := by
    have ea := decomp hd a
    have eb := decomp hd b
    have ec := decomp hd (a+d)
    have ed := decomp hd (b+d)
    unfold cut
    omega
  have u : cut d a < x := (inverse ha d x).mp le_rfl
  have v : b ≤ H d y := (inverse hb d y).mpr (by omega)
  have ux : deviation d x + 2*a = x := decomp hd x
  have vy := decomp hd y
  omega

theorem next_agrees (hd : 0 < d) (hn : width d ≤ n) (hm : width d ≤ m)
    (w : agrees d n m) (b : Fin 2) : agrees d (2*n+b.val) (2*m+b.val) := by
  intro x y e l r
  have hb := b.isLt
  exact le_antisymm (transport hd hm hn (agrees_symm w) (by omega) (by omega) (by omega))
    (transport hd hn hm w (by omega) (by omega) (by omega))

abbrev State (d : ℕ) := Fin (width d+1) × (Fin (2*width d+1) → Fin (d+2))

def key (hd : 0 < d) (n : ℕ) : State d :=
  (⟨min n (width d), by omega⟩, fun j =>
    ⟨deviation d (n+j.val-width d), by
      unfold deviation
      have := h_lower hd (n+j.val-width d)
      omega⟩)

theorem agree_of_key {hd : 0 < d} (h : key hd n = key hd m) :
    n = m ∨ (width d ≤ n ∧ width d ≤ m ∧ agrees d n m) := by
  have hf : min n (width d) = min m (width d) :=
    congrArg (fun u : State d => u.1.val) h
  by_cases hnm : n = m
  · exact Or.inl hnm
  refine Or.inr ⟨by omega, by omega, ?_⟩
  intro i j e l r
  let q : Fin (2*width d+1) := ⟨i+width d-n, by omega⟩
  have eq : deviation d (n+q.val-width d) = deviation d (m+q.val-width d) :=
    congrArg (fun u : State d => (u.2 q).val) h
  rw [show n+q.val-width d = i by dsimp [q]; omega,
    show m+q.val-width d = j by dsimp [q]; omega] at eq
  exact eq

theorem key_of_agree (hd : 0 < d) (hn : width d ≤ n) (hm : width d ≤ m)
    (w : agrees d n m) : key hd n = key hd m := by
  apply Prod.ext
  · apply Fin.ext
    exact (min_eq_right hn).trans (min_eq_right hm).symm
  · funext q
    apply Fin.ext
    change deviation d (n+q.val-width d) = deviation d (m+q.val-width d)
    have := q.isLt
    exact w _ _ (by omega) (by omega) (by omega)

theorem step_unique {hd : 0 < d} (h : key hd n = key hd m) (b : Fin 2) :
    key hd (2*n+b.val) = key hd (2*m+b.val) := by
  rcases agree_of_key h with rfl | ⟨hn, hm, w⟩
  · rfl
  exact key_of_agree hd (by omega) (by omega) (next_agrees hd hn hm w b)

noncomputable def advance (hd : 0 < d) (s : State d) (b : Fin 2) : State d := by
  classical
  exact if h : ∃ k, key hd k = s then key hd (2*h.choose+b.val) else s

def readState (d : ℕ) (s : State d) : ℕ :=
  ((s.2 ⟨width d, by omega⟩).val - 1)/2

theorem automatic {a : ℕ → ℕ} (hd : 0 < d) (ha : Greedy d a) :
    BinaryAutomatic (deficit a) := by
  rw [unique ha (greedy_term d)]
  refine ⟨State d, inferInstance, key hd, advance hd, readState d, ?_, ?_⟩
  · intro n b
    unfold advance
    split
    · rename_i h
      exact step_unique h.choose_spec.symm b
    · rename_i h
      exact (h ⟨n, rfl⟩).elim
  · intro n
    change (3*n-1)/2 - (n+H d n) = (deviation d (n+width d-width d)-1)/2
    rw [Nat.add_sub_cancel]
    have := decomp hd n
    omega

end Jump
