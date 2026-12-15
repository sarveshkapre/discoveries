import CyclePivot

/- Every true frame has to survive every filter pass, provided all frames
are initially on the list. The join test may be any sound overestimate. -/
namespace CyclePivot
variable {E : Type} {C : Code E}

structure Screen (E : Type) where
  live : Mask E → Prop
  may : Mask E → E → E → Prop

def Sound (C : Code E) (s : Screen E) : Prop :=
  ∀ b : Frame C, s.live b.D ∧ ∀ i j, b.path i j → s.may b.D i j

def Joins (C : Code E) (join : E → Mask E → Prop) : Prop :=
  ∀ (b : Frame C) i, b.D i → ∀ r, (∀ j, b.path i j → r j) → join i r

def first (bad : Mask E → Prop) : Screen E where
  live := bad
  may D i j := bad (replace D i j)

theorem first_sound (bad : Mask E → Prop) (h : ∀ b : Frame C, bad b.D) :
    Sound C (first bad) := by
  intro b
  exact ⟨h b,fun _ _ hij => h (pivot b hij)⟩

def basic (join : E → Mask E → Prop) (s : Screen E) (D : Mask E) (i j : E) : Prop :=
  s.may D i j ∧ s.live (replace D i j) ∧ s.may (replace D i j) j i ∧
  join i (fun f => f = j ∨ (s.may D i f ∧ s.may (replace D i j) j f)) ∧
  ∀ k, D k → k ≠ i →
    (s.may D k j ∧ s.may (replace D i j) k i) ∨
    join k (fun f => s.may D k f ∧ s.may (replace D i j) k f)

def next (join : E → Mask E → Prop) (s : Screen E) : Screen E where
  live D := s.live D ∧ ∀ i, D i → join i (basic join s D i)
  may := basic join s

theorem basic_sound {join : E → Mask E → Prop} (J : Joins C join)
    {s : Screen E} (H : Sound C s) (b : Frame C) (i j : E) (h : b.path i j) :
    basic join s b.D i j := by
  obtain ⟨live,allow⟩ := H (pivot b h)
  have old := (H b).2
  refine ⟨old _ _ h,live,allow _ _ (reverse_path b h),J b i h.1 _ ?_,?_⟩
  · intro f hf
    by_cases e : f = j
    · exact .inl e
    · refine .inr ⟨old _ _ hf,allow _ _ ⟨.inr rfl,?_,?_⟩⟩
      · rintro (⟨df,_⟩|eq)
        · exact hf.2.1 df
        · exact e eq
      · change row b i j j f
        simpa [row] using hf.2.2
  · intro k dk ki
    rcases other_path b h dk ki with ⟨a,c⟩|same
    · exact .inl ⟨old _ _ a,allow _ _ c⟩
    · exact .inr (J b k dk _ fun f hf => ⟨old _ _ hf,allow _ _ (same f hf)⟩)

theorem next_sound {join : E → Mask E → Prop} (J : Joins C join)
    {s : Screen E} (H : Sound C s) : Sound C (next join s) := by
  intro b
  exact ⟨⟨(H b).1,fun i di => J b i di _ (basic_sound J H b i)⟩,basic_sound J H b⟩

def iterate (join : E → Mask E → Prop) (bad : Mask E → Prop) : Nat → Screen E
  | 0 => first bad
  | n+1 => next join (iterate join bad n)

theorem filter_sound {join : E → Mask E → Prop} (J : Joins C join)
    {bad : Mask E → Prop} (H : ∀ b : Frame C, bad b.D) (n : Nat) :
    Sound C (iterate join bad n) := by
  induction n with
  | zero => exact first_sound bad H
  | succ _ ih => exact next_sound J ih

theorem good_basis {join : E → Mask E → Prop} (J : Joins C join)
    (b : Frame C) (bad : Mask E → Prop) (n : Nat)
    (empty : ∀ D, ¬ (iterate join bad n).live D) :
    ∃ f : Frame C, ¬bad f.D := by
  apply Classical.byContradiction
  intro h
  have all : ∀ f : Frame C, bad f.D := by
    intro f
    apply Classical.byContradiction
    intro hf
    exact h ⟨f,hf⟩
  exact empty _ ((filter_sound J all n b).1)

#print axioms first_sound
#print axioms basic_sound
#print axioms filter_sound
#print axioms good_basis
end CyclePivot
