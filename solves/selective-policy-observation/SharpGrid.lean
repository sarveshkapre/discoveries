import SizeCut
import BlockCut

namespace Rectangle
open scoped Classical
noncomputable section

variable {n m : ℕ}
def count (s : Fin n → Prop) := (Finset.univ.filter s).card

theorem count_total (s : Fin n → Prop) : count s + count (inv s) = n := by
  unfold count
  have e : (Finset.univ.filter (inv s)) = (Finset.univ.filter (fun i => ¬s i)) := by
    ext i
    simp [inv]
  rw [e,Finset.card_filter_add_card_filter_not,Finset.card_univ,Fintype.card_fin]

theorem count_pos (s : Fin n → Prop) : 0 < count s ↔ ∃ i, s i := by
  simp [count,Finset.card_pos,Finset.Nonempty]

theorem count_proper (s : Fin n → Prop) : proper s ↔ 0 < count s ∧ count s < n := by
  have h := count_total s
  have e : proper s ↔ 0 < count s ∧ 0 < count (inv s) :=
    and_congr (count_pos s).symm (count_pos (inv s)).symm
  rw [e]
  omega

theorem choose_side_size {x : ℕ} (hx : 0 < x) (hx' : x < n) :
    ∃ s : Fin n → Prop, proper s ∧ count s = x := by
  obtain ⟨q,_,hq⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin n))) (n := x) (by simpa using hx'.le)
  have e : count (fun i => i ∈ q) = x := by simp [count,hq]
  exact ⟨_,(count_proper _).mpr (by rw [e]; exact ⟨hx,hx'⟩),e⟩

theorem constant_wt (s : Fin n → Prop) (k : ℕ) :
    wt (fun _ => k) s = count s * k := by
  unfold wt
  rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul]
  rfl

theorem uniform (s : Fin n → Prop) (t : Fin m → Prop) :
    balance (fun _ => m) (fun _ => n) s t = price n m (count s) (count t) := by
  have a : count (inv s) = n - count s := by have := count_total s; omega
  have d : count (inv t) = m - count t := by have := count_total t; omega
  have all (k : ℕ) : count (fun _ : Fin k => True) = k := by simp [count]
  simp only [balance,constant_wt,a,d,price,all]

abbrev Grid (n m : ℕ) := Table (Fin n) (Fin m)
def optimum (r b : Grid n m) := formula (fun _ => m) (fun _ => n) r b
def penalty (r b p : Grid n m) := charge (fun _ => m) (fun _ => n) r b p

theorem upper (hn : 1 < n) (hm : 1 < m) (r b : Grid n m) : optimum r b ≤ target n m := by
  let _ : Nontrivial (Fin n) := ⟨⟨⟨0,by omega⟩,⟨1,hn⟩,by simp⟩⟩
  let _ : Nontrivial (Fin m) := ⟨⟨⟨0,by omega⟩,⟨1,hm⟩,by simp⟩⟩
  obtain ⟨s,t,hs,ht,he⟩ := dominated (fun _ => m) (fun _ => n) r b
  obtain ⟨a,b'⟩ := (count_proper s).mp hs
  obtain ⟨c,d⟩ := (count_proper t).mp ht
  rw [uniform] at he
  exact he.trans (price_bound a b' c d)

theorem extremal (hn : 1 < n) (hm : 1 < m) :
    ∃ r b : Grid n m, disjoint r b ∧ optimum r b = target n m := by
  obtain ⟨x,y,a,b,c,d,e⟩ := choose_counts hn hm
  obtain ⟨s,hs,hx⟩ := choose_side_size a b
  obtain ⟨t,ht,hy⟩ := choose_side_size c d
  refine ⟨block s t,block (inv s) (inv t),disjoint_blocks s t,?_⟩
  rw [optimum,blocks _ _ hs ht,uniform,hx,hy,e]

/-- Maximum over all disjoint pin sets of the minimum extra charge among completions. -/
theorem sharp (hn : 1 < n) (hm : 1 < m) :
    (∀ r b : Grid n m, disjoint r b → ∃ p, fits r b p ∧ penalty r b p ≤ target n m) ∧
    (∃ r b : Grid n m, disjoint r b ∧ ∀ p, fits r b p → target n m ≤ penalty r b p) := by
  constructor
  · intro r b h
    obtain ⟨p,hp,e⟩ := (exact_formula (fun _ => m) (fun _ => n) r b h).1
    exact ⟨p,hp,e.le.trans (upper hn hm r b)⟩
  · obtain ⟨r,b,h,e⟩ := extremal hn hm
    exact ⟨r,b,h,fun p hp => e.ge.trans (lower _ _ r b p hp)⟩

end
end Rectangle

#print axioms Rectangle.uniform
#print axioms Rectangle.sharp
