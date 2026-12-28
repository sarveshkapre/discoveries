import FiveFrame

/-! Two chosen offsets in every three positions. -/
namespace SignedGreedy.Five

variable {m p q r s x v M X R G Y J : ℤ} {a : ℕ → ℤ} {n : ℕ} {F H : ℤ → Prop}

def Band (a : ℕ → ℤ) (X R : ℤ) : Prop :=
  ∀ z, X ≤ z → z ≤ R → (Hit a z ↔ (z-X)%3 ≠ 2)

def Reg (m : ℤ) (a : ℕ → ℤ) (n : ℕ) (R : ℤ) (F : ℤ → Prop) :=
  Frame m a n (R-5) (R-3) (R-2) R (fun z => z=R+2 ∨ F z)

def Clear (F : ℤ → Prop) (x y : ℤ) := ∀ z, x < z → z ≤ y → ¬ F z

theorem Band.extend (b : Band a X R) (h : (R-X)%3=0)
    (h1 : Hit a (R+1)) (h2 : ¬ Hit a (R+2)) (h3 : Hit a (R+3)) :
    Band a X (R+3) := by
  intro z l u
  by_cases t : z ≤ R
  · exact b z l t
  rcases (show z=R+1 ∨ z=R+2 ∨ z=R+3 by omega) with rfl|rfl|rfl
  · exact iff_of_true h1 (by omega)
  · exact iff_of_false h2 (by omega)
  · exact iff_of_true h3 (by omega)

theorem Reg.step (w : Reg m a n R F) (g : Greedy (rule m) a)
    (b : Band a X R) (ph : (R-X)%3=0) (c1 : ¬F (R+1)) (c3 : ¬F (R+3)) :
    Reg m a (n+2) (R+3) F ∧ Band a X (R+3) := by
  unfold Reg at w
  have v := w.simple g (R+1) (R+5) (fun z => z=R+2 ∨ z=R+5 ∨ F z)
    (by omega) (by simp only [c1,or_false]; omega) (by unfold dot;ring)
    (by omega) (.inl (by omega)) (by intros;omega)
    (by intro z hz; tauto)
  have y := v.simple g (R+3) (R-1) (fun z => z=R+5 ∨ F z)
    (by omega) (by simp only [c3,or_false]; omega) (by unfold dot;ring)
    (by omega) (.inr (w.hole g (by omega) (by omega)))
    (by intro z l u;left;left;omega)
    (by intro z hz; have h1 : z ≠ R+2 := by omega
        have h2 : z ≠ R-1 := by omega
        simp [h1,h2])
  constructor
  · unfold Reg
    rw [show R+3-5=R-2 by omega, show R+3-3=R by omega,
      show R+3-2=R+1 by omega, show R+3+2=R+5 by omega]
    exact y
  · exact b.extend ph ⟨_,v.h3⟩ (y.hole g (by omega) (by omega)) ⟨_,y.h3⟩

theorem Reg.run (w : Reg m a n R F) (g : Greedy (rule m) a)
    (b : Band a X R) (ph : (R-X)%3=0) (k : ℕ)
    (free : ∀ z, R < z → z ≤ R+3*k → (z-X)%3 ≠ 2 → ¬ F z) :
    Reg m a (n+2*k) (R+3*k) F ∧ Band a X (R+3*k) := by
  induction k with
  | zero => simpa using And.intro w b
  | succ k ih =>
    obtain ⟨wk,bk⟩ := ih (fun z hz hq => free z hz (by omega))
    have next := wk.step g bk (by omega) (free _ (by omega) (by omega) (by omega))
      (free _ (by omega) (by omega) (by omega))
    rw [show n+2*(k+1)=n+2*k+2 by omega,
      show R+3*(↑(k+1:ℕ):ℤ)=R+3*k+3 by omega]
    exact next

theorem Reg.until (w : Reg m a n R F) (g : Greedy (rule m) a)
    (b : Band a X R) (ph : (R-X)%3=0) (Y : ℤ) (lo : R ≤ Y)
    (phase : (Y-X)%3=0)
    (free : ∀ z, R < z → z ≤ Y → (z-X)%3 ≠ 2 → ¬ F z) :
    ∃ j, Reg m a j Y F ∧ Band a X Y ∧ (j:ℤ)=n+2*((Y-R)/3) := by
  let k := ((Y-R)/3).toNat
  have he : R+3*k=Y := by dsimp [k]; omega
  obtain ⟨v,u⟩ := w.run g b ph k (by rw [he]; exact free)
  rw [he] at v u
  exact ⟨_,v,u,by dsimp [k];omega⟩

end SignedGreedy.Five
