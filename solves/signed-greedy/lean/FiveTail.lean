import FiveJump

/-! The state at the end of each exceptional gap. A mark in class 2 gives the exact tail. -/
namespace SignedGreedy.Five

variable {m p q r s x v M X R G Y J : ℤ} {a : ℕ → ℤ} {n : ℕ} {F H : ℤ → Prop}

structure Start (m : ℤ) (a : ℕ → ℤ) (n : ℕ) (X G : ℤ) : Prop where
  hm : 40 ≤ m
  unit : m % 3 = 1
  big : 2*m < G
  upper : X ≤ 5*G
  state : Land m a n X G 1 empty

theorem Start.at_gap (h : Start m a n X G) : gap a (n+2)=G := by
  have w := h.state
  unfold Land at w
  change a (n+3) - a (n+2) = G
  rw [w.h3,w.h2];omega

theorem Start.prepare (h : Start m a n X G) (g : Greedy (rule m) a) (M : ℤ)
    (e : M=X+m*(G-1)+1) :
    Reg m a (n+6) (X+9) (fun z => z=M ∨ empty z) ∧ Band a X (X+9) ∧
    M-X > 70*m ∧ (M-X)%3 = G%3 := by
  have hm := h.hm
  have hb := h.big
  have hx := h.upper
  have he : M-X > 70*m := by nlinarith
  have hv : X+2*m+(4-m)*G < 0 := by nlinarith
  have hx' : 0 ≤ X := by
    have w := h.state
    unfold Land at w
    have l := g.lower (n+3)
    rw [w.h3] at l
    omega
  obtain ⟨w,b⟩ := h.state.prepare g (by omega) M (by rw [e];ring) (by omega)
    (fun _ _ _ z => z) (negative g hv) (by omega)
  refine ⟨w,b,he,?_⟩
  have hu := h.unit
  have eu : m=3*(m/3)+1 := by omega
  rw [e,show X+m*(G-1)+1-X=G+3*(m/3*(G-1)) by
    conv_lhs => rw [eu]
    ring]
  omega

def Alternating (a : ℕ → ℤ) (i : ℕ) : Prop :=
  ∀ k : ℕ, gap a (i+2*k)=1 ∧ gap a (i+2*k+1)=2

theorem alternating_of_hits (g : Greedy (rule m) a) {i : ℕ} (e : a i = X+1)
    (all : ∀ z, X ≤ z → (Hit a z ↔ (z-X)%3 ≠ 2)) : Alternating a i := by
  have next (j : ℕ) (z : ℤ) (h : a j < z+1) (hz : Hit a z) : a (j+1) ≤ z+1 := by
    obtain ⟨r,hr⟩ := hz
    rw [← hr] at h ⊢
    exact g.mono.monotone (Nat.succ_le_iff.mpr (g.mono.lt_iff_lt.mp h))
  have seq (k : ℕ) :
      a (i+2*k)=X+3*k+1 ∧ a (i+2*k+1)=X+3*k+2 := by
    induction k with
    | zero =>
      simp only [Nat.cast_zero,mul_zero,add_zero]
      have hn := next i (X+1) (by omega) ((all _ (by omega)).mpr (by omega))
      have := g.step i
      exact ⟨e,by omega⟩
    | succ k ih =>
      have h1 := next (i+2*k+1) (X+3*k+3) (by omega)
        ((all _ (by omega)).mpr (by omega))
      have st : a (i+2*k+1) < a (i+2*k+2) := g.step _
      have miss : ¬Hit a (X+3*k+2) := mt (all _ (by omega)).mp (by omega)
      have ne : a (i+2*k+2) ≠ X+3*k+2+1 := fun he => miss ⟨_,he⟩
      change a (i+2*k+2) ≤ _ at h1
      rw [show i+2*(k+1)=i+2*k+2 by omega]
      have h2 := next (i+2*k+2) (X+3*k+4) (by omega)
        ((all _ (by omega)).mpr (by omega))
      have := g.step (i+2*k+2)
      omega
  intro k
  have h1 := seq k
  have h2 := (seq (k+1)).1
  rw [show i+2*(k+1)=i+2*k+1+1 by omega] at h2
  unfold gap
  omega

theorem Start.stop (h : Start m a n X G) (g : Greedy (rule m) a)
    (hp : G%3=2) : Alternating a (n+3) := by
  let M := X+m*(G-1)+1
  obtain ⟨w,b,_,phase⟩ := h.prepare g M rfl
  have e := h.state
  unfold Land at e
  apply alternating_of_hits g e.h3
  intro z hz
  have hv := w.run g b (by omega) (z-X).toNat
    (by rintro u _ _ hu (rfl|f);omega;exact f)
  exact hv.2 z hz (by omega)

theorem Alternating.tail {i : ℕ} (h : Alternating a i) :
    ∀ j, i ≤ j → gap a (j+2) = gap a j ∧ gap a j ≤ 2 := by
  intro j hj
  let k := (j-i)/2
  have dis : j=i+2*k ∨ j=i+2*k+1 := by dsimp [k];omega
  rcases dis with e|e
  · rw [e,show i+2*k+2=i+2*(k+1) by omega,(h k).1,(h (k+1)).1]
    omega
  · rw [e,show i+2*k+1+2=i+2*(k+1)+1 by omega,(h k).2,(h (k+1)).2]
    omega

end SignedGreedy.Five
