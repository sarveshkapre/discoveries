import Rule
import Survival

/-!
A local state for the ordinary five-coefficient process, with the origin
translated by one. The history a is still a run of the original predicate.
-/
namespace SignedGreedy.Five

def rule (m : ℤ) : Rule where
  h := 4
  c := fun i => match i with
    | 0 => m-4
    | 1 => 4-m
    | 2 => -m
    | _ => m+4
  u := -3
  width := by decide
  last := by decide

def dot (m p q r s x : ℤ) := (m-4)*p+(4-m)*q-m*r+(m+4)*s-3*x

theorem sum_one (m : ℤ) : (rule m).total = 1 := by
  simp [Rule.total,rule,Finset.sum_range_succ]

theorem gap_eval (m p q r s d : ℤ) :
    dot m p q r s (s+d) = s + m*(s-r) + (4-m)*(q-p) - 3*d := by
  unfold dot
  ring

structure Frame (m : ℤ) (a : ℕ → ℤ) (n : ℕ) (p q r s : ℤ) (F : ℤ → Prop) : Prop where
  h0 : a n = p+1
  h1 : a (n+1) = q+1
  h2 : a (n+2) = r+1
  h3 : a (n+3) = s+1
  ahead : ∀ z, s < z → ((∃ i < n, (rule m).old a i = z+1) ↔ F z)

def Hit (a : ℕ → ℤ) (x : ℤ) := ∃ i, a i = x+1
def empty : ℤ → Prop := fun _ => False

variable {m p q r s x v : ℤ} {a : ℕ → ℤ} {n : ℕ} {F H : ℤ → Prop}

theorem negative (g : Greedy (rule m) a) (h : v < 0) : ¬ Hit a v := by
  rintro ⟨i,hi⟩
  have := g.lower i
  omega

theorem between (g : Greedy (rule m) a) {i : ℕ} (hl : a i < v+1)
    (hr : v+1 < a (i+1)) : ¬ Hit a v := by
  rintro ⟨j,hj⟩
  rcases Nat.lt_or_ge i j with lt|ge
  · have : a (i+1) ≤ a j := g.mono.monotone (Nat.succ_le_iff.mpr lt)
    omega
  · have := g.mono.monotone ge
    omega

theorem Frame.hole (w : Frame m a n p q r s F) (g : Greedy (rule m) a)
    (hl : r < v) (hr : v < s) : ¬ Hit a v :=
  between g (i:=n+2) (by rw [w.h2];omega) (by rw [w.h3];omega)

theorem Frame.eval (w : Frame m a n p q r s F) (y : ℤ) :
    (rule m).mark a n (y+1) = dot m p q r s y + 1 := by
  simp [Rule.mark,rule,Finset.sum_range_succ,w.h0,w.h1,w.h2,w.h3,dot]
  ring

theorem Frame.replace (w : Frame m a n p q r s F)
    (future : ∀ z, s < z → (F z ↔ H z)) : Frame m a n p q r s H :=
  ⟨w.h0,w.h1,w.h2,w.h3,fun z hz => (w.ahead z hz).trans (future z hz)⟩

/-- Certify a proposed choice, including every rejected trial and the new
set of future marks. Only the target of any backward mark needs a proof
about the more distant past. -/
theorem Frame.go (w : Frame m a n p q r s F) (g : Greedy (rule m) a)
    (x v : ℤ) (H : ℤ → Prop)
    (advance : s < x) (free : ¬ F x) (value : dot m p q r s x = v)
    (self : v ≠ x) (fresh : s < v ∨ ¬ Hit a v)
    (reject : ∀ y, s < y → y < x → F y ∨ dot m p q r s y = y ∨
      (dot m p q r s y ≤ s ∧ Hit a (dot m p q r s y)))
    (future : ∀ z, x < z → ((F z ∨ z=v) ↔ H z)) :
    Frame m a (n+1) q r s x H := by
  have eq : (rule m).mark a n (x+1) = v+1 := by rw [w.eval,value]
  have tx : a (n+3) < x+1 := by rw [w.h3];omega
  have ok : (rule m).Allowed a (n+3) (x+1) := by
    change (∀ i, i+4 ≤ n+3 → (rule m).old a i ≠ x+1) ∧
      (4 ≤ n+3+1 → (rule m).mark a (n+3+1-4) (x+1) ≠ x+1 ∧
        ∀ j, j ≤ n+3 → (rule m).mark a (n+3+1-4) (x+1) ≠ a j)
    rw [show n+3+1-4=n by omega,eq]
    refine ⟨fun i hi he => free ((w.ahead _ advance).mp ⟨i,by omega,he⟩),
      fun _ => ⟨by omega,?_⟩⟩
    intro j hj he
    rcases fresh with h|h
    · have := g.mono.monotone hj
      rw [w.h3] at this
      omega
    · exact h ⟨j,he.symm⟩
  have next : a (n+4) = x+1 := by
    apply le_antisymm (g.least (n+3) (x+1) tx ok)
    by_contra! small
    change a (n+4) < x+1 at small
    let y := a (n+4)-1
    have hy : a (n+4)=y+1 := by dsimp [y];omega
    have gy : s < y := by have : a (n+3) < a (n+4) := g.step (n+3); rw [w.h3] at this; omega
    have yes := g.ok (n+3)
    have nv := yes.2 (by change 4 ≤ n+3+1;omega)
    change (rule m).mark a (n+3+1-4) (a (n+4)) ≠ a (n+4) ∧
      ∀ j, j ≤ n+3 → (rule m).mark a (n+3+1-4) (a (n+4)) ≠ a j at nv
    rw [show n+3+1-4=n by omega,hy,w.eval] at nv
    rcases reject y gy (by omega) with hit|same|⟨lt,j,he⟩
    · obtain ⟨i,hi,hi'⟩ := (w.ahead _ gy).mpr hit
      exact yes.1 i (by change i+4 ≤ n+3; omega) (hi'.trans hy.symm)
    · exact nv.1 (by omega)
    · exact nv.2 j (g.mono.le_iff_le.mp (by rw [he,w.h3];omega)) he.symm
  refine ⟨w.h1,w.h2,w.h3,next,?_⟩
  intro z hz
  have last : (rule m).old a n = v+1 := by
    change (rule m).mark a n (a (n+4)) = v+1
    rw [next,eq]
  rw [← future z hz, ← w.ahead z (lt_trans advance hz)]
  constructor
  · rintro ⟨i,hi,hi'⟩
    by_cases h : i=n
    · subst i; exact .inr (by omega)
    · exact .inl ⟨i,by omega,hi'⟩
  · rintro (⟨i,hi,h⟩|rfl)
    · exact ⟨i,by omega,h⟩
    · exact ⟨n,by omega,last⟩

theorem Frame.simple (w : Frame m a n p q r s F) (g : Greedy (rule m) a)
    (x v : ℤ) (H : ℤ → Prop)
    (advance : s < x) (free : ¬ F x) (value : dot m p q r s x = v)
    (self : v ≠ x) (fresh : s < v ∨ ¬ Hit a v)
    (reject : ∀ y, s < y → y < x → F y ∨ dot m p q r s y = y)
    (future : ∀ z, x < z → ((F z ∨ z=v) ↔ H z)) :
    Frame m a (n+1) q r s x H :=
  w.go g x v H advance free value self fresh
    (fun y h k => (reject y h k).imp_right Or.inl) future

end SignedGreedy.Five
