import QuintPair

/-! A hole in a residue class forces a long jump. -/
namespace SignedGreedy.Quint
variable {m M R H G X : ℤ} {a : ℕ → ℤ} {n : ℕ} {F : ℤ → Prop}

def Jump (m : ℤ) (a : ℕ → ℤ) (n : ℕ) (X G : ℤ) :=
  Frame m a n (X-G-5) (X-G-3) (X-G) X empty

theorem Column.extend (c : Column a H R) (t : Track a R (M-1)) (dv : m%6=0) (eq : M+23-2*m-H=6*G) :
    Column a H (M-1) := by
  refine ⟨c.1,?_⟩
  intro z lo hi hc
  by_cases h : z ≤ R
  · exact c.2 z lo h hc
  · exact (t _ (by omega) hi).mpr (by omega)

theorem force (g : Greedy (rule m) a) (size : 12 ≤ m)
    (w : Frame m a n (M-4) (M-3) (M-1) (M+2) (fun z => z=M+4))
    (c : Column a H (M-1)) (eq : M+23-2*m-H=6*G) (big : 3 ≤ G) :
    Jump m a (n+1) (M+2+G) G := by
  unfold Jump
  rw [show M+2+G-G=M+2 by omega,show M+2-5=M-3 by omega,show M+2-3=M-1 by omega]
  apply w.go g _ H
  · omega
  · omega
  · unfold dot;ring_nf;omega
  · omega
  · exact .inr c.1
  · intro z lo hi
    right;right
    unfold dot
    ring_nf
    exact ⟨by omega,c.2 _ (by omega) (by omega) (by omega)⟩
  · simp only [empty,iff_false]
    intros;omega

theorem traverse (g : Greedy (rule m) a) (size : 12 ≤ m) (dv : m%6=0) (w : Pair m a n F M R) (good : Good F M)
    (c : Column a H R) (lo : R < M) (phase : (M-R)%3=1)
    (eq : M+23-2*m-H=6*G) (big : 3 ≤ G) :
    ∃ j : ℕ, R+3*j=M-1 ∧ Track a R (M-1) ∧ Jump m a (n+2*j+2) (M+2+G) G := by
  obtain ⟨j,h,p,t⟩ := w.toEnd g good lo phase
  exact ⟨j,h,t,force g size (p.finish g good) (c.extend t dv eq) eq big⟩

/-- The step at X+2 also makes a mark. It is this mark at distance
2m+2 from the base that changes the second finite computation. -/
def carry (m X G : ℤ) := X + m*G+3-m
def seed (m X G z : ℤ) := z=X+(2*m+2) ∨ z=carry m X G

theorem seed_frame (w : Jump m a n X G) (g : Greedy (rule m) a)
    (size : 25 ≤ m) (big : 100 ≤ G) (ratio : X ≤ 8*G) :
    Frame m a (n+3) X (X+1) (X+2) (X+3) (seed m X G) := by
  unfold Jump at w
  have high : 15*G+2*m < m*G := by nlinarith
  have p : Frame m a (n+1) (X-G-3) (X-G) X (X+1) empty := by
    apply w.simple g _ (X+7*G-m*G+2*m-6)
    · omega
    · exact id
    · unfold dot;ring
    · omega
    · exact .inr (negative g (by omega))
    · intros;omega
    · simp only [empty,false_or,iff_false];intros;omega
  have q : Frame m a (n+2) (X-G) X (X+1) (X+2) (fun z => z=X+(2*m+2)) := by
    apply p.simple g _ (X+(2*m+2))
    · omega
    · exact id
    · unfold dot;ring
    · omega
    · left;omega
    · intros;omega
    · simp [empty]
  apply q.simple g _ (carry m X G)
  · omega
  · omega
  · unfold dot carry;ring
  · unfold carry;omega
  · left;unfold carry;omega
  · intros;omega
  · exact fun _ _ => Iff.rfl

end SignedGreedy.Quint
