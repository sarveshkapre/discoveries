import Mathlib

/- Two coordinate directions. A completed grid can have a constant row
and a constant column only when the two constants agree. -/
namespace Rectangle
open scoped Classical
noncomputable section

variable {I J : Type}
abbrev Table (I J : Type) := I → J → Prop
def tr (p : Table I J) : Table J I := fun j i => p i j
def disjoint (r b : Table I J) := ∀ i j, r i j → ¬ b i j
def fits (r b p : Table I J) := (∀ i j, r i j → p i j) ∧ (∀ i j, b i j → ¬ p i j)
def hit (r : Table I J) (i : I) := ∃ j, r i j
def purePin (r b : Table I J) (i : I) := hit r i ∧ ¬ hit b i
def loose (r b : Table I J) (i : I) := ¬ (hit r i ∧ hit b i)
def varies (p : Table I J) (i : I) := (∃ j, p i j) ∧ (∃ j, ¬ p i j)
def extra (r b p : Table I J) (i : I) := loose r b i ∧ varies p i

theorem constant_row {p : Table I J} {i : I} (h : ¬ varies p i) (j k : J) :
    p i j → p i k := fun hj => by
  by_contra hk
  exact h ⟨⟨j,hj⟩,⟨k,hk⟩⟩

theorem transpose_fit {r b p : Table I J} (h : fits r b p) :
    fits (tr r) (tr b) (tr p) :=
  ⟨fun j i => h.1 i j,fun j i => h.2 i j⟩

/-- Total lookup charge of the indicated lines. -/
def wt [Fintype I] (w : I → ℕ) (a : I → Prop) := ∑ i, if a i then w i else 0

variable [Fintype I] [Fintype J] (u : I → ℕ) (v : J → ℕ) (r b : Table I J)

theorem mono {s t : I → Prop} (h : ∀ i, s i → t i) : wt u s ≤ wt u t := by
  apply Finset.sum_le_sum
  intro i _
  by_cases e : s i
  · simp [e,h i e]
  · simp [e]

def charge (p : Table I J) := wt u (extra r b p) + wt v (extra (tr r) (tr b) (tr p))
def single := wt u (purePin r b) + wt v (purePin (tr r) (tr b))
def formula := min (min (single u v r b) (single u v b r))
    (min (wt u (loose r b)) (wt v (loose (tr r) (tr b))))

-- Subtracting the forced charge gives precisely the charge on loose lines.
omit [Fintype J] in
theorem remove_forced (p : Table I J) (h : fits r b p) :
    wt u (varies p) = wt u (fun i => hit r i ∧ hit b i) + wt u (extra r b p) := by
  unfold wt
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases e : hit r i ∧ hit b i
  · obtain ⟨⟨j,hj⟩,⟨k,hk⟩⟩ := And.intro e.1 e.2
    have hv : varies p i := ⟨⟨j,h.1 i j hj⟩,⟨k,h.2 i k hk⟩⟩
    simp [extra,loose,hv,e.1,e.2]
  · simp [extra,loose,e]

omit [Fintype I] [Fintype J] in
theorem at_red (i : I) (h : extra r b r i) : purePin r b i :=
  ⟨h.2.1,fun hb => h.1 ⟨h.2.1,hb⟩⟩

omit [Fintype I] [Fintype J] in
theorem at_blue (i : I) (h : extra r b (fun i j => ¬ b i j) i) : purePin b r i := by
  obtain ⟨j,hj⟩ := h.2.2
  have hb : hit b i := ⟨j,not_not.mp hj⟩
  exact ⟨hb,fun hr => h.1 ⟨hr,hb⟩⟩

def byRow : Table I J := fun i j => r i j ∨ (hit r i ∧ ¬ hit b i)

omit [Fintype I] [Fintype J] in
theorem byRow_fit (h : disjoint r b) : fits r b (byRow r b) := by
  refine ⟨fun _ _ hr => Or.inl hr,?_⟩
  rintro i j hb (hr | ht)
  · exact h i j hr hb
  · exact ht.2 ⟨j,hb⟩

omit [Fintype J] in
theorem byRow_zero : wt u (extra r b (byRow r b)) = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  have e : ¬ extra r b (byRow r b) i := by
    rintro ⟨hl,⟨j,hj⟩,⟨k,hk⟩⟩
    have hr : hit r i := hj.elim (fun x => ⟨j,x⟩) And.left
    exact hk (Or.inr ⟨hr,fun hb => hl ⟨hr,hb⟩⟩)
  simp [e]

theorem attain (h : disjoint r b) : ∃ p, fits r b p ∧ charge u v r b p ≤ formula u v r b := by
  have choice (x y : ℕ)
      (hx : ∃ p, fits r b p ∧ charge u v r b p ≤ x)
      (hy : ∃ p, fits r b p ∧ charge u v r b p ≤ y) :
      ∃ p, fits r b p ∧ charge u v r b p ≤ min x y := by
    rcases le_total x y with hxy | hyx
    · rwa [min_eq_left hxy]
    · rwa [min_eq_right hyx]
  apply choice
  · apply choice
    · exact ⟨r,⟨fun _ _ e => e,fun i j hb hr => h i j hr hb⟩,
        Nat.add_le_add (mono u (at_red r b)) (mono v (at_red (tr r) (tr b)))⟩
    · exact ⟨fun i j => ¬ b i j,⟨h,fun _ _ hb en => en hb⟩,
        Nat.add_le_add (mono u (at_blue r b)) (mono v (at_blue (tr r) (tr b)))⟩
  · apply choice
    · let q := byRow (tr r) (tr b)
      refine ⟨tr q,transpose_fit (byRow_fit _ _ (fun j i => h i j)),?_⟩
      change wt u (extra r b (tr q)) + wt v (extra (tr r) (tr b) q) ≤ _
      rw [byRow_zero,add_zero]
      exact mono u (fun _ e => e.1)
    · refine ⟨byRow r b,byRow_fit r b h,?_⟩
      rw [charge,byRow_zero,zero_add]
      exact mono v (fun _ e => e.1)

omit [Fintype J] in
theorem red_needed (p : Table I J) (h : fits r b p) (j : J) (hc : ∀ i, ¬ p i j) :
    wt u (purePin r b) ≤ wt u (extra r b p) := by
  apply mono
  rintro i ⟨⟨k,hk⟩,hn⟩
  exact ⟨fun e => hn e.2,⟨k,h.1 i k hk⟩,⟨j,hc i⟩⟩

omit [Fintype J] in
theorem blue_needed (p : Table I J) (h : fits r b p) (j : J) (hc : ∀ i, p i j) :
    wt u (purePin b r) ≤ wt u (extra r b p) := by
  apply mono
  rintro i ⟨⟨k,hk⟩,hn⟩
  exact ⟨fun e => hn e.1,⟨j,hc i⟩,⟨k,h.2 i k hk⟩⟩

theorem lower (p : Table I J) (h : fits r b p) : formula u v r b ≤ charge u v r b p := by
  by_cases a : ∀ i, varies p i
  · have he : wt u (loose r b) ≤ charge u v r b p :=
      (mono u (t := extra r b p) (fun i e => ⟨e,a i⟩)).trans (Nat.le_add_right _ _)
    exact (min_le_of_right_le (min_le_of_left_le he))
  by_cases d : ∀ j, varies (tr p) j
  · have he : wt v (loose (tr r) (tr b)) ≤ charge u v r b p :=
      (mono v (t := extra (tr r) (tr b) (tr p)) (fun j e => ⟨e,d j⟩)).trans
        (Nat.le_add_left _ _)
    exact min_le_of_right_le (min_le_of_right_le he)
  obtain ⟨i,hrow⟩ := not_forall.mp a
  obtain ⟨j,hcol⟩ := not_forall.mp d
  by_cases e : p i j
  · have x := blue_needed u r b p h j (fun k => constant_row hcol i k e)
    have y := blue_needed v (tr r) (tr b) (tr p) (transpose_fit h) i
      (fun k => constant_row hrow j k e)
    exact min_le_of_left_le (min_le_of_right_le (Nat.add_le_add x y))
  · have x := red_needed u r b p h j (fun k hk => e (constant_row hcol k i hk))
    have y := red_needed v (tr r) (tr b) (tr p) (transpose_fit h) i
      (fun k hk => e (constant_row hrow k j hk))
    exact min_le_of_left_le (min_le_of_left_le (Nat.add_le_add x y))

theorem exact_formula (h : disjoint r b) :
    (∃ p, fits r b p ∧ charge u v r b p = formula u v r b) ∧
      ∀ p, fits r b p → formula u v r b ≤ charge u v r b p := by
  obtain ⟨p,hp,he⟩ := attain u v r b h
  exact ⟨⟨p,hp,le_antisymm he (lower u v r b p hp)⟩,lower u v r b⟩

end
end Rectangle

#print axioms Rectangle.remove_forced
#print axioms Rectangle.exact_formula
