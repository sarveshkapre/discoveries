import FiniteSplits

namespace CoverPowers

variable {ι : Type} [DecidableEq ι]

def ind (i : ι) (s : Finset ι) : ℝ := if i ∈ s then 1 else 0

def load (w : ι → ℝ) (s : Finset ι) := ∑ i ∈ s, w i

def Ready (w : ι → ℝ) (R : ℝ) (T s : Finset ι) :=
  s ⊆ T ∧ (load w s < R ∨ ∃ j, s = {j})

theorem weighted (w : ι → ℝ) {T s : Finset ι} (h : s ⊆ T) :
    load w s = ∑ i ∈ T, w i * ind i s := by
  simp only [ind, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
  rw [Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr h]
  rfl

omit [DecidableEq ι] in
theorem min_load {w : ι → ℝ} {x : ℝ} {s : Finset ι} (hs : s.Nonempty)
    (hx : 0 ≤ x) (hm : ∀ j ∈ s, x ≤ w j) : x ≤ load w s := by
  obtain ⟨j,hj⟩ := hs
  exact (hm j hj).trans (Finset.single_le_sum (f:=w) (fun i hi => hx.trans (hm i hi)) hj)

noncomputable def nextSlot (w : ι → ℝ) (i : ι) (R : ℝ) (s : Finset ι) : Finset ι :=
  if load w s < max (w i) (R-w i) then insert i s else s

theorem step_ready {w : ι → ℝ} {i : ι} {R : ℝ} {T s : Finset ι}
    (hi : i ∉ T) (hx : 0 ≤ w i) (hm : ∀ j ∈ T, w i ≤ w j)
    (hr : Ready w R T s) : Ready w R (insert i T) (nextSlot w i R s) := by
  unfold nextSlot
  split
  next h =>
    refine ⟨Finset.insert_subset_insert i hr.1,?_⟩
    rcases lt_max_iff.mp h with h|h
    · right
      obtain he | he := s.eq_empty_or_nonempty
      · exact ⟨i,by simp [he]⟩
      · exact False.elim (h.not_ge (min_load he hx (fun j hj => hm j (hr.1 hj))))
    · left
      have hn : i ∉ s := fun e => hi (hr.1 e)
      unfold load at h ⊢
      rw [Finset.sum_insert hn]
      linarith
  next =>
    exact ⟨hr.1.trans (Finset.subset_insert ..),hr.2⟩

theorem step_success {w : ι → ℝ} {i : ι} {R : ℝ} {T : Finset ι}
    {E : (Finset ι → ℝ) → ℝ} (e : Mix (Ready w R T) E) (hi : i ∉ T)
    (hx : 0 < w i) (hm : ∀ j ∈ T, w i ≤ w j)
    {L : ι → ℝ} (he : ∀ j ∈ T, E (ind j) = L j)
    (h : (∑ j ∈ T, w j * L j) ≤ max (w i) (R-w i)*(1-L i)) :
    L i ≤ E (fun s => ind i (nextSlot w i R s)) := by
  let B := max (w i) (R-w i)
  have hb : 0 < B := lt_of_lt_of_le hx (le_max_left ..)
  have hl : E (load w) = ∑ j ∈ T, w j * L j := by
    calc
      _ = E (fun s => ∑ j ∈ T, w j * ind j s) :=
        e.congr (fun _ hs => weighted _ hs.1)
      _ = ∑ j ∈ T, E (fun s => w j * ind j s) :=
        e.sum T (fun j s => w j * ind j s)
      _ = _ := Finset.sum_congr rfl fun j hj => by rw [e.scale, he j hj]
  let f := fun s => ind i (nextSlot w i R s)
  have hd : E (fun _ => B) ≤ E (fun s => load w s + B * f s) := by
    apply e.mono
    intro s hs
    have hp : 0 ≤ load w s :=
      Finset.sum_nonneg (fun j hj => hx.le.trans (hm j (hs.1 hj)))
    have hn : i ∉ s := fun h => hi (hs.1 h)
    by_cases ht : load w s < max (w i) (R-w i)
    · have hj : f s = 1 := by
        unfold f ind nextSlot
        rw [ite_eq_left ht,ite_eq_left (Finset.mem_insert_self ..)]
      rw [hj,mul_one]
      exact le_add_of_nonneg_left hp
    · have hj : f s = 0 := by
        unfold f ind nextSlot
        rw [ite_eq_right ht,ite_eq_right hn]
      rw [hj,mul_zero,add_zero]
      exact le_of_not_gt ht
  rw [e.const,e.add,e.scale,hl] at hd
  change L i ≤ E f
  change _ ≤ B*(1-L i) at h
  apply le_of_mul_le_mul_left _ hb
  linarith

end CoverPowers
#print axioms CoverPowers.step_ready
#print axioms CoverPowers.step_success
