import GridMiddle

namespace DecimalGrid

variable {a q w t : Nat}

theorem step_rep {m : Nat} (h : Represented a q) (hm : m=2 ∨ m=5) :
    Represented (m*a%q) q := by
  obtain ⟨b,r,hb,e⟩ := h
  exact ⟨_,r,listed_closed.fwd hb hm,cross_mod m e⟩

theorem rotate_rep (ha : a < q) (h : Represented a q) (j : Nat) :
    Represented (10^j*a%q) q := by
  induction j with
  | zero => simpa only [Nat.pow_zero,Nat.one_mul,Nat.mod_eq_of_lt ha]
  | succ j ih =>
    have u := step_rep (step_rep ih (Or.inl rfl)) (Or.inr rfl)
    rw [Nat.mul_mod_mod,← Nat.mul_assoc 5,Nat.mul_mod_mod,
      show (5:Nat)*2=10 by decide,← Nat.mul_assoc,← Nat.pow_succ'] at u
    exact u

theorem back_rep (pos : 0 < q) (dec : Decimal q) (h : Represented (2*a%q) q) :
    Represented (a%q) q := by
  obtain ⟨v,hv⟩ := dec
  have u := rotate_rep (Nat.mod_lt _ pos) (step_rep h (Or.inr rfl)) v
  rw [Nat.mul_mod_mod,← Nat.mul_assoc,Nat.mul_mod_mod,Nat.mul_assoc,
    ← Nat.mul_assoc 5,show (5:Nat)*2=10 by decide,← Nat.mul_assoc,← Nat.pow_succ,rotate_wrap hv] at u
  exact u

theorem transfer_back (ha : a < q) (dec : Decimal q) (k : Nat)
    (h : Represented (2^k*a%q) q) : Represented a q := by
  induction k with
  | zero => simpa only [Nat.pow_zero,Nat.one_mul,Nat.mod_eq_of_lt ha] using h
  | succ k ih =>
    rw [Nat.pow_succ',Nat.mul_assoc] at h
    exact ih (back_rep (Nat.zero_lt_of_lt ha) dec h)

theorem rep_forever (ha : a < q) (h : Represented a q) : Forever a q := by
  intro k x hx
  have pos := Nat.zero_lt_of_lt ha
  have u : Represented (2^k*a%q) q := by
    clear hx
    induction k with
    | zero => simpa only [Nat.pow_zero,Nat.one_mul,Nat.mod_eq_of_lt ha]
    | succ k ih =>
      rw [Nat.pow_succ',Nat.mul_assoc,← Nat.mul_mod_mod]
      exact step_rep ih (Or.inl rfl)
  obtain ⟨j,rfl⟩ := hx
  obtain ⟨b,r,hb,e⟩ := rotate_rep (Nat.mod_lt _ pos) u j
  rw [Nat.mul_mod_mod] at e
  unfold Clear
  rw [cross_digits pos (Nat.zero_lt_of_lt (listed_closed.bound hb)) e]
  exact listed_closed.digits hb

/-- The classification applies without assuming a minimal width or a reduced input. -/
theorem through_iff (ha : a < q) (dec : Decimal q) :
    Through a q 37 ↔ Represented a q :=
  ⟨fun h => transfer_back ha dec 15 (middle (Nat.zero_lt_of_lt ha) dec h),
   fun h k _ => rep_forever ha h k⟩

theorem classification (ha : a < q) (dec : Decimal q) :
    Forever a q ↔ Represented a q :=
  ⟨fun h => (through_iff ha dec).mp (fun k _ => h k), rep_forever ha⟩

/-- Executable finite test. w is the actual number of digits, including leading zeros.
    The initial word is tested at t = 0. -/
def test (w a q T : Nat) : Bool :=
  (List.range (T+1)).all fun k =>
    (List.range w).all fun j => decide ((100*(10^j*(2^k*a)%q)/q)%11 ≠ 0)

theorem short_rotation (hw : 10^(w+1) = q+1) (n j : Nat) :
    ∃ i < w+1, 10^j*n%q = 10^i*n%q := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases e : j < w+1
    · exact ⟨j,e,rfl⟩
    obtain ⟨i,hi,eq⟩ := ih (j-(w+1)) (by omega)
    refine ⟨i,hi,?_⟩
    calc
      _ = 10^(w+1+(j-(w+1)))*n%q := by rw [Nat.add_sub_cancel' (by omega)]
      _ = 10^(j-(w+1))*n%q := by rw [Nat.pow_add,Nat.mul_assoc,rotate_wrap hw]
      _ = _ := eq

theorem test_iff (hw : 10^(w+1) = q+1) : test (w+1) a q t = true ↔ Through a q t := by
  simp only [test,List.all_eq_true,List.mem_range,decide_eq_true_eq]
  constructor
  · intro h k hk x hx
    obtain ⟨j,rfl⟩ := hx
    obtain ⟨i,hi,e⟩ := short_rotation hw (2^k*a) j
    rw [e]
    exact h k (by omega) i hi
  · exact fun h k hk j _ => h k (by omega) _ ⟨j,rfl⟩

/-- A width-independent cutoff with a matching lower-bound example. -/
theorem cutoff (hw : 10^(w+1) = q+1) (ha : a < q) :
    test (w+1) a q 37 = true ↔ Forever a q := by
  rw [test_iff hw,through_iff ha ⟨w,hw⟩,classification ha ⟨w,hw⟩]

theorem sharp_check : witness < den ∧ test 16 witness den 36 = true ∧
    test 16 witness den 37 = false := by decide +kernel

theorem sharp : Through witness den 36 ∧ ¬ Forever witness den := by
  have hw : 10^(15+1) = den+1 := by decide
  refine ⟨(test_iff hw).mp sharp_check.2.1,?_⟩
  intro h
  have u : test 16 witness den 37 = true := (cutoff hw sharp_check.1).mpr h
  rw [sharp_check.2.2] at u
  contradiction

end DecimalGrid
#print axioms DecimalGrid.classification
#print axioms DecimalGrid.cutoff
#print axioms DecimalGrid.sharp
