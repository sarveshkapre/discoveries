import Sharing.Three.Dealer

/-! # When the second report arrives, the opening data are permanent
-/
namespace Three
open Hyper Finset Incidence
open Extra (Early)
open ThreeGroups (Shape)
noncomputable section
open scoped Classical

variable {n : ℕ} [NeZero n] {T : Family n} {e f g p I : Edge n}
  {i j k v w : Fin n} {F : Type} [Field F]

theorem prefix_initial (T : Family n) (l : i ≤ v) :
    Initial (past T v) i ↔ Initial T i := by
  have eq : past (past T v) i = past T i := by
    ext e
    simp only [in_past]
    exact ⟨fun m ↦ ⟨m.1.1,m.2⟩,fun m ↦ ⟨⟨m.1,m.2.trans l⟩,m.2⟩⟩
  rw [Initial,eq,Initial]

theorem prefix_open (T : Family n) (l : last e ≤ v) :
    Opens (past T v) e ↔ Opens T e := by
  simp only [Opens,prefix_initial T l,in_past,and_iff_left l]

omit [Field F] in
theorem prefix_book (T : Family n) (r : Tape F n) (l : i ≤ v) (j : Fin n) :
    book (past T v) r i j = book T r i j := by
  by_cases w : j < i
  · have e : last ({i,j} : Edge n) ≤ v := by
      apply Finset.sup_le
      intro k m
      simp at m
      rcases m with rfl|rfl
      · exact l
      exact w.le.trans l
    have b : FirstPair (past T v) {i,j} ↔ FirstPair T {i,j} :=
      and_congr (prefix_open T e) Iff.rfl
    exact if_congr (and_congr Iff.rfl (not_congr b)) rfl rfl
  simp [book,w]

theorem prefix_clock (c : ¬ Initial T v) : clock (past T v) = clock T := by
  have x := clock_data c
  have y := clock_data (mt (prefix_initial T (le_refl v)).mp c)
  exact le_antisymm (clock_data (mt (prefix_initial T x.1).mp x.2)).1
    (clock_data (mt (prefix_initial T y.1).mpr y.2)).1

theorem fixed_open (c : ¬ Initial T v) (e : Edge n) :
    Opens (past T v) e ↔ Opens T e := by
  by_cases u : last e ≤ v
  · exact prefix_open T u
  exact iff_of_false (fun m ↦ u (in_past.mp m.1).2)
    (fun m ↦ c (m.2.before (le_of_not_ge u)))

theorem fixed_pair (c : ¬ Initial T v) (e : Edge n) :
    FirstPair (past T v) e ↔ FirstPair T e := by
  simp only [FirstPair,fixed_open c]

theorem fixed_mate (c : ¬ Initial T v) (i : Fin n) :
    mate (past T v) i = mate T i := by
  by_cases m : Mated T i
  · have a : Mated (past T v) i := by simpa only [Mated,fixed_pair c] using m
    obtain ⟨d,p⟩ := partner_data a
    have k := (partner_data m).2
    have eq := ((fixed_pair c _).mp p).1.unique k.1
    have y := eq.subset (show mate (past T v) i ∈ ({i,mate (past T v) i} : Edge n) by simp)
    exact mem_singleton.mp ((mem_insert.mp y).resolve_left d.symm)
  have b : ¬ ∃ j, i ≠ j ∧ FirstPair T {i,j} := by
    rintro ⟨j,_,p⟩
    exact m ⟨_,p,by simp⟩
  have w : ¬ ∃ j, i ≠ j ∧ FirstPair (past T v) {i,j} := by simpa only [fixed_pair c] using b
  rw [mate,mate,dif_neg b,dif_neg w]

theorem fixed_weak (c : ¬Initial T v) : Weak (past T v) ↔ Weak T := by
  simp only [Weak,prefix_clock c,FirstTriple,fixed_open c]

theorem past_old (T : Family n) (l : last e ≤ v) (i : Fin n) :
    old (past T v) i e ↔ old T i e := by
  constructor
  · rintro ⟨f,hf,hi,t⟩
    exact ⟨f,(in_past.mp hf).1,hi,t⟩
  rintro ⟨f,hf,hi,t⟩
  exact ⟨f,in_past.mpr ⟨hf,t.le.trans l⟩,hi,t⟩

end
end Three
