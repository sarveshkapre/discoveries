import KernelRow
namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section
variable {x y z u v r s t : Bag} {w a b c d i j : ℕ}


def Below (w : ℕ) (t : Bag) := ∀ a ∈ t, a < w

lemma below_miss (h : Below w x) (ha : w ≤ a) : a ∉ x := fun m => (h a m).not_ge ha

lemma below_free (h : Below w x) (hx : High 1 x) : Free w x :=
  fun a m g => (h a m).not_ge (Nat.le_of_dvd (Nat.zero_lt_of_lt (hx a m)) g)

lemma only_new (h : step x y) (na : a ∉ x) (nb : b ∉ x) (ne : a ≠ b)
    (ma : a ∈ y) : b ∉ y := by
  obtain ⟨i,j,v,rfl,rfl⟩ := h
  have hu := (mem_cons.mp ma).resolve_right (fun m => na (by simp [m]))
  subst a
  intro mb
  exact nb (mem_cons_of_mem (mem_cons_of_mem ((mem_cons.mp mb).resolve_left ne.symm)))

lemma split_new (h : step x (a ::ₘ y)) (na : a ∉ x) :
    ∃ i j, x = i ::ₘ j ::ₘ y ∧ i*j = a := by
  obtain ⟨i,j,v,rfl,e⟩ := h
  rcases cons_eq_cons.mp e with ⟨g,rfl⟩|⟨_,s,_,rfl⟩
  · exact ⟨i,j,rfl,g.symm⟩
  exact (na (by simp)).elim

lemma forced_mark (hc : 1<c) (cb : c < b) (hu : step z (w*b ::ₘ c ::ₘ r)) (hv : step z (w*c ::ₘ b ::ₘ r))
    (na : w*b ∉ z) (nb : w*c ∉ z) : w ∈ z := by
  obtain ⟨i,j,e,ij⟩ := split_new hu na
  obtain ⟨k,l,f,_⟩ := split_new hv nb
  have eq : i ::ₘ j ::ₘ c ::ₘ (0:Bag) = k ::ₘ l ::ₘ b ::ₘ (0:Bag) := by
    apply add_right_cancel (b:=r)
    simpa only [cons_add,zero_add] using e.symm.trans f
  have v : b ∈ i ::ₘ j ::ₘ c ::ₘ (0:Bag) := by rw [eq];simp
  simp only [mem_cons,notMem_zero,or_false] at v
  rw [e]
  rcases v with h|h|h
  · subst i; rw [mul_comm] at ij;rw [Nat.eq_of_mul_eq_mul_right (show 0 < b by omega) ij];simp
  · subst j; rw [Nat.eq_of_mul_eq_mul_right (show 0 < b by omega) ij];simp
  · omega

lemma clash (hw : 1<w) (hc : 1 < c) (cb : c < b) (xc : Below w x) (rc : Below w r)
    (ha : a < w) (nx : a ∉ x) (sz : card x = card r + 5)
    (h : up x z)
    (hu : up z (w*b ::ₘ c ::ₘ a ::ₘ r))
    (hv : up z (w*c ::ₘ b ::ₘ a ::ₘ r)) :
    x=z := by
  have lt := Nat.mul_lt_mul_of_pos_left cb (show 0 < w by omega)
  have gc := grow hw hc
  have gb : b < w*b := by rw [mul_comm];exact grow (by omega) hw
  have nl : card r + 3 < card z := by
    by_contra! f
    have e := (up_same hu (by simp;omega)).symm.trans (up_same hv (by simp;omega))
    have hm : w*b ∈ w*c ::ₘ b ::ₘ a ::ₘ r := by rw [←e];simp
    have nm := below_miss rc (show w ≤ w*b by omega)
    simp only [mem_cons] at hm
    rcases hm with q|q|q|q <;> first | exact nm q | omega
  by_contra ne
  have le : card z < card x := lt_of_not_ge (fun g => ne (up_same h g))
  have e := up_adj h (by omega)
  have u := up_adj hu (by simp;omega)
  have v := up_adj hv (by simp;omega)
  have n4 := below_miss xc (show w ≤ w*b by omega)
  have n2 := below_miss xc (show w ≤ w*c by omega)
  have mz : a ∈ z := by
    by_contra n
    have p : w*b ∈ z := by
      by_contra k
      exact only_new u n k (by omega) (by simp) (by simp)
    have q : w*c ∈ z := by
      by_contra k
      exact only_new v n k (by omega) (by simp) (by simp)
    exact only_new e n4 n2 (by omega) p q
  exact only_new e nx (below_miss xc le_rfl) ha.ne mz
    (forced_mark hc cb u v (only_new e nx n4 (by omega) mz) (only_new e nx n2 (by omega) mz))

#print axioms clash

end
end FactorPoset.Filter
