import Forward

namespace WitnessDescent.Gate.Tight
open Finset
open scoped Classical
noncomputable section
variable {u : ℕ → ℤ} {N a s t r : ℕ} {M : ℕ → Prop} {cs : List Cell} {w : List Bool}

/-- The signed quantity stays in a strip above the value at each block
boundary. The value at the right boundary is the minimum in its block. -/
def F (u : ℕ → ℤ) (i : ℕ) := 2*(i:ℤ)-5*u i

lemma band (p : Along u r w) (b : block w = true) (lo : r ≤ t) (hi : t ≤ r+w.length) :
    F u (r+w.length) ≤ F u t ∧ F u t ≤ F u (r+w.length) + 14 := by
  simp only [block,decide_eq_true_eq] at b
  rcases b with rfl | rfl | rfl
  · change t ≤ r+1 at hi
    change F u (r+1) ≤ F u t ∧ F u t ≤ F u (r+1)+14
    simp [one,Along] at p
    have parts : t = r ∨ t = r+1 := by omega
    rcases parts with e|e <;> subst t <;> unfold F <;> constructor <;> omega
  · change t ≤ r+4 at hi
    change F u (r+4) ≤ F u t ∧ F u t ≤ F u (r+4)+14
    simp [four,Along,Nat.add_assoc] at p
    have parts : t = r ∨ t = r+1 ∨ t = r+2 ∨ t = r+3 ∨ t = r+4 := by omega
    rcases parts with e|e|e|e|e <;> subst t <;> unfold F <;> constructor <;> omega
  · change t ≤ r+10 at hi
    change F u (r+10) ≤ F u t ∧ F u t ≤ F u (r+10)+14
    simp [ten,Along,Nat.add_assoc] at p
    have parts : t = r ∨ t = r+1 ∨ t = r+2 ∨ t = r+3 ∨ t = r+4 ∨ t = r+5 ∨ t = r+6 ∨ t = r+7 ∨ t = r+8 ∨ t = r+9 ∨ t = r+10 := by omega
    rcases parts with e|e|e|e|e|e|e|e|e|e|e <;> subst t <;> unfold F <;> constructor <;> omega

theorem slope (p : Sharp u N) :
    (∀ a ≤ N, F u N ≤ F u a) ∧
    ∀ a t, a ≤ t → t ≤ N → F u t ≤ F u a + 14 := by
  induction p with
  | nil =>
    exact ⟨fun i hi => by rw [show i=0 by omega],
      fun i t hi ht => by rw [show i=t by omega]; omega⟩
  | @step r w prev walk b ih =>
    have dec := (band walk b (t:=r) le_rfl (by omega)).1
    have minF : ∀ a ≤ r+w.length, F u (r+w.length) ≤ F u a := by
      intro a hi
      by_cases e : a ≤ r
      · exact dec.trans (ih.1 a e)
      · exact (band walk b (by omega) hi).1
    refine ⟨minF,?_⟩
    intro a t lo hi
    by_cases e : t ≤ r
    · exact ih.2 a t lo e
    · have := (band walk b (by omega) hi).2
      have := minF a (lo.trans hi)
      omega

theorem short_inside (h : UnitWalk u N) (p : Sharp u N)
    (ht : t ≤ N) (hw : Witness u a t) : t ≤ a+7 := by
  have span := (slope p).2 a t hw.1.le ht
  have e := hw.2.1
  obtain ⟨d,j,hj⟩ := duration h ht hw
  unfold F at span
  omega

theorem full_inside (h : UnitWalk u N) (p : Sharp u N) :
    rises u N = selected (Short u 7) N := by
  ext i
  rw [mem_rises,selected,mem_filter,mem_range]
  constructor
  · rintro ⟨lt,up,a,hw⟩
    exact ⟨lt,up,a,hw,short_inside h p lt.le hw⟩
  · rintro ⟨lt,up,a,hw,_⟩
    exact ⟨lt,up,a,hw⟩

end
end WitnessDescent.Gate.Tight
#print axioms WitnessDescent.Gate.Tight.short_inside
