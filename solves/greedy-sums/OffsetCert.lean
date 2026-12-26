import OffsetWord

/-! A finite certificate of the optimal logarithmic coefficient. There are
separate potentials for each sign because each edge reverses the error. -/
namespace ThreeOffsets
set_option maxHeartbeats 1500000

abbrev Row := State × ℕ × ℕ
def table : List Row :=
  [(⟨0,0,0,0,0,1⟩,0,0),
   (⟨0,0,0,0,1,1⟩,0,0),
   (⟨0,0,0,1,1,1⟩,19,2),
   (⟨0,0,0,1,1,2⟩,17,4),
   (⟨0,0,1,1,1,1⟩,21,0),
   (⟨0,0,1,1,1,2⟩,19,2),
   (⟨0,0,1,1,2,2⟩,19,4),
   (⟨0,1,1,1,1,2⟩,19,4),
   (⟨0,1,1,1,2,2⟩,17,6),
   (⟨0,1,1,2,2,2⟩,15,8),
   (⟨0,1,1,2,2,3⟩,0,0),
   (⟨1,1,1,1,2,2⟩,19,4),
   (⟨1,1,1,2,2,2⟩,17,6),
   (⟨1,1,1,2,2,3⟩,15,6),
   (⟨1,1,2,2,2,2⟩,19,2),
   (⟨1,1,2,2,2,3⟩,19,4),
   (⟨1,1,2,2,3,3⟩,0,0)]

theorem edge_table :
    ∀ r ∈ table, r.2.1 ≤ 21 ∧ r.2.2 ≤ 8 ∧
      ∀ h ∈ List.range r.1.g1, ∃ t ∈ table,
        t.1 = r.1.next h ∧
        (r.2.2 : ℤ) + 4*r.1.weight h ≤ 1 + (t.2.1 : ℤ) ∧
        (r.2.1 : ℤ) - 4*r.1.weight h ≤ 1 + (t.2.2 : ℤ) := by
  decide +kernel

def Safe (n k : ℕ) : Prop :=
  ∃ r ∈ table, r.1 = state n ∧
    4*delta n ≤ (k : ℤ) + 12 + r.2.1 ∧
   -(4*delta n) ≤ (k : ℤ) + 12 + r.2.2

lemma safe_edge {n k h : ℕ} (hn : 0 < n) (hh : h < (state n).g1) (hs : Safe n k) :
    Safe (child n h) (k+1) := by
  obtain ⟨r,hr,he,hp,hm⟩ := hs
  obtain ⟨hs,hd⟩ := follow hn hh
  rw [← he] at hh hs hd
  obtain ⟨t,ht,hts,htp,htm⟩ := (edge_table r hr).2.2 h (List.mem_range.mpr hh)
  refine ⟨t,ht,hts.trans hs.symm,?_,?_⟩ <;> omega

lemma rate {n k : ℕ} (hs : Safe n k) :
    4 * delta n ≤ (k : ℤ) + 33 ∧ -(4*delta n) ≤ (k : ℤ) + 20 := by
  obtain ⟨r,hr,_,hp,hm⟩ := hs
  have h := edge_table r hr
  omega

def RootOK (n : ℕ) : Prop :=
  state n ∈ table.map Prod.fst ∧ -3 ≤ delta n ∧ delta n ≤ 3

lemma early : cut 1 = 6 ∧ state 4 = ⟨0,0,1,1,2,2⟩ ∧ delta 4 = 1 ∧
    ∀ n ∈ List.range 7, n ≠ 0 → Safe n 0 := by
  have h1 : H 1 = 0 := by
    have h := inverse (show 0 < 1 by decide) 1
    unfold cut at h
    omega
  have h2 : H 2 = 0 := by
    have h := inverse (show 0 < 1 by decide) 2
    unfold cut at h
    omega
  have h3 : H 3 = 0 := by
    have h := inverse (show 0 < 1 by decide) 3
    unfold cut at h
    omega
  have h4 : H 4 = 0 := by
    have h := inverse (show 0 < 1 by decide) 4
    unfold cut at h
    omega
  have h5 : H 5 = 0 := by
    have h := inverse (show 0 < 1 by decide) 5
    unfold cut at h
    omega
  have h6 : H 6 = 0 := by
    have h := inverse (show 0 < 1 by decide) 6
    unfold cut at h
    omega
  have h7 : H 7 = 1 := by
    rw [show (7:ℕ) = 6+1 by rfl, h_step, h6, cut]
    norm_num [h1,h2,h4]
  have h8 : H 8 = 1 := by
    rw [show (8:ℕ) = 7+1 by rfl, h_step, h7, cut]
    norm_num [h2,h3,h5]
  have h9 : H 9 = 2 := by
    rw [show (9:ℕ) = 8+1 by rfl, h_step, h8, cut]
    norm_num [h2,h3,h5]
  have h10 : H 10 = 2 := by
    rw [show (10:ℕ) = 9+1 by rfl, h_step, h9, cut]
    norm_num [h3,h4,h6]
  have h11 : H 11 = 3 := by
    rw [show (11:ℕ) = 10+1 by rfl, h_step, h10, cut]
    norm_num [h3,h4,h6]
  have h12 : H 12 = 3 := by
    rw [show (12:ℕ) = 11+1 by rfl, h_step, h11, cut]
    norm_num [h4,h5,h7]
  have e : ∀ n ∈ List.range 7, n ≠ 0 → RootOK n := by
    intro n hn hne
    have ha := List.mem_range.mp hn
    interval_cases n
    · contradiction
    all_goals
      unfold RootOK state delta cut
      simp only [Nat.reduceAdd, h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
      decide +kernel
  refine ⟨?_,?_,?_,?_⟩
  · norm_num [cut,h1,h2,h4]
  · norm_num [state,h4,h5,h6,h7,h8,h9,h10]
  · norm_num [delta,cut,h4,h5,h7]
  · intro n hn hne
    have ⟨hm,hp,hl⟩ := e n hn hne
    obtain ⟨r,hr,he⟩ := List.mem_map.mp hm
    refine ⟨r,hr,he,?_,?_⟩ <;> omega

end ThreeOffsets
