import QuintRealize

/-! Once the last four entries have gaps 2,1,2, each pair of choices
carries that pattern forward by three. A distant mark M breaks the pattern. -/
namespace SignedGreedy.Quint

def band (F : ℤ → Prop) (M R z : ℤ) := z=M ∨ z=R+2 ∨ z=R+5 ∨ F z
def mid (F : ℤ → Prop) (M R z : ℤ) := band F M R z ∨ z=R+8

def Pair (m : ℤ) (a : ℕ → ℤ) (n : ℕ) (F : ℤ → Prop) (M R : ℤ) :=
  Frame m a n (R-5) (R-3) (R-2) R (band F M R)

def Good (F : ℤ → Prop) (M : ℤ) := ∀ z, F z → z<M ∧ (z-M)%3=1
def Track (a : ℕ → ℤ) (A R : ℤ) :=
  ∀ z, A ≤ z → z ≤ R → (Hit a z ↔ (z-R)%3 ≠ 2)

variable {m M R A : ℤ} {a : ℕ → ℤ} {n : ℕ} {F : ℤ → Prop}

theorem Pair.back (w : Pair m a n F M R) (g : Greedy (rule m) a) : ¬ Hit a (R-4) := by
  unfold Pair at w
  exact between g (i:=n) (by rw [w.h0];omega) (by rw [w.h1];omega)

theorem Pair.one (w : Pair m a n F M R) (g : Greedy (rule m) a) (good : Good F M)
    (hm : R+3 < M) (phase : (M-R)%3=1) :
    Frame m a (n+1) (R-3) (R-2) R (R+1) (mid F M R) := by
  unfold Pair at w
  apply w.simple g _ (R+8)
  · omega
  · have no : ¬ F (R+1) := fun h => by have := good _ h;omega
    simp only [band,no,or_false];omega
  · unfold dot;ring
  · omega
  · left;omega
  · intros;omega
  · exact fun _ _ => Iff.rfl

theorem Pair.next (w : Pair m a n F M R) (g : Greedy (rule m) a) (good : Good F M)
    (hm : R+3 < M) (phase : (M-R)%3=1) : Pair m a (n+2) F M (R+3) := by
  have q := w.one g good hm phase
  unfold Pair
  rw [show R+3-5=R-2 by omega,show R+3-3=R by omega,show R+3-2=R+1 by omega]
  apply q.simple g _ (R-4)
  · omega
  · have no : ¬ F (R+3) := fun h => by have := good _ h;omega
    simp only [mid,band,no,or_false];omega
  · unfold dot;ring
  · omega
  · exact .inr (w.back g)
  · unfold mid band;intros;omega
  · intro z hz;unfold mid band;by_cases h : F z
    · simp [h]
    · simp only [h,or_false];omega

theorem Pair.track (g : Greedy (rule m) a) (q : Pair m a (n+2) F M (R+3))
    (e : Track a A R) : Track a A (R+3) := by
  unfold Pair at q
  intro z lo hi
  by_cases h : z ≤ R
  · rw [e z lo h];omega
  rcases (show z=R+1 ∨ z=R+2 ∨ z=R+3 by omega) with hz|hz|hz
  · exact iff_of_true ⟨n+2+2,by rw [q.h2];omega⟩ (by omega)
  · exact iff_of_false (q.hole g (by omega) (by omega)) (by omega)
  · exact iff_of_true ⟨n+2+3,by rw [q.h3];omega⟩ (by omega)

theorem Pair.many (w : Pair m a n F M A) (g : Greedy (rule m) a) (good : Good F M)
    (j : ℕ) (hm : A+3*j<M) (phase : (M-A)%3=1) :
    Pair m a (n+2*j) F M (A+3*j) ∧ Track a A (A+3*j) := by
  induction j with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, add_zero]
    refine ⟨w,?_⟩
    intro z lo hi
    exact iff_of_true ⟨n+3,by unfold Pair at w;rw [w.h3];omega⟩ (by omega)
  | succ j ih =>
    obtain ⟨q,e⟩ := ih (by omega)
    rw [show n+2*(j+1)=n+2*j+2 by omega,show A+3*((j+1:ℕ):ℤ)=A+3*j+3 by omega]
    have q' := q.next g good (by omega) (by omega)
    exact ⟨q',Pair.track g q' e⟩

theorem Pair.toEnd (w : Pair m a n F M A) (g : Greedy (rule m) a) (good : Good F M)
    (lo : A < M) (phase : (M-A)%3=1) :
    ∃ j : ℕ, A+3*j=M-1 ∧ Pair m a (n+2*j) F M (M-1) ∧ Track a A (M-1) := by
  let j := ((M-1-A)/3).toNat
  have he : M-1=A+3*j := by unfold j; omega
  have q := w.many g good j (by omega) phase
  rw [← he] at q
  exact ⟨_,he.symm,q⟩

theorem Pair.finish (w : Pair m a n F M (M-1)) (g : Greedy (rule m) a) (good : Good F M) :
    Frame m a (n+1) (M-4) (M-3) (M-1) (M+2) (fun z => z=M+4) := by
  have miss := w.back g
  unfold Pair at w
  rw [show M-4=M-1-3 by omega, show M-3=M-1-2 by omega]
  apply w.simple g _ (M-1-4)
  · omega
  · have no : ¬ F (M+2) := fun h => by have := good _ h; omega
    simp only [band,no,or_false];omega
  · unfold dot; ring
  · omega
  · exact .inr miss
  · unfold band;intros;omega
  · intro z hz
    have no : ¬ F z := fun h => by have := good _ h;omega
    simp only [band,no,or_false];omega

end SignedGreedy.Quint
