module

public import CanonicalDigits

@[expose] public section

namespace A369818

instance (h s w v u j : ℤ) : Decidable (SignedBudget h s w v u j) := by
  unfold SignedBudget
  infer_instance

/-- The signed coefficient choices left by the radix inequalities for s=1. -/
def candidates (a c d x : ℤ) : List (ℤ × ℤ × ℤ × ℤ) :=
  ([-1,0,1,2] : List ℤ).flatMap fun δ =>
    let w := x/d+δ
    let r := x-w*d
    ([0,1] : List ℤ).flatMap fun ε =>
      let v := r/c+ε
      let t := r-v*c
      ([0,1] : List ℤ).map fun ζ =>
        let u := t/a+ζ
        (w,v,u,t-u*a)

private theorem candidates_sound {a c d x w v u j : ℤ}
    (hmem : (w,v,u,j) ∈ candidates a c d x) : x = w*d+v*c+u*a+j := by
  simp only [candidates, List.mem_flatMap, List.mem_map] at hmem
  obtain ⟨δ, _, ε, _, ζ, _, h⟩ := hmem
  simp only [Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl⟩
  ring

private theorem candidates_complete {h a c d x w v u j : ℤ}
    (ha : a = h+1) (ha1 : 1 ≤ a) (hc : c = h*a+1) (hac : a ≤ c)
    (hd : 0 < d) (hshort : h*c < 2*d) (hb : SignedBudget h 1 w v u j)
    (heq : x = w*d+v*c+u*a+j) : (w,v,u,j) ∈ candidates a c d x := by
  have ha0 : 0 < a := by omega
  have hc0 : 0 < c := by omega
  have hh : 0 ≤ h := by omega
  unfold SignedBudget at hb
  have hwp := le_max_right w 0
  have hwm := le_max_right (-w) 0
  have hvp := le_max_right v 0
  have hvm := le_max_right (-v) 0
  have hup := le_max_right u 0
  have hum := le_max_right (-u) 0
  have hjp := le_max_right j 0
  have hjm := le_max_right (-j) 0
  have htail := tail_bounds v u j a c h ha1 hac (by omega) (by omega)
  have hxrem : 0 ≤ x%d ∧ x%d < d := ⟨Int.emod_nonneg _ hd.ne', Int.emod_lt_of_pos _ hd⟩
  have hxd := Int.ediv_mul_add_emod x d
  have hwd := signed_high_coefficient (x := x/d) (b := 2) (w := w) (t := v*c+u*a+j) hd hxrem
    (by omega) (by omega)
  let r := x-w*d
  have hrc := Int.ediv_mul_add_emod r c
  have hr : 0 ≤ r%c ∧ r%c < c := ⟨Int.emod_nonneg _ hc0.ne', Int.emod_lt_of_pos _ hc0⟩
  have hvd := signed_second_coefficient (h := h) (v₀ := r/c) (v := v) (u := u) (j := j)
    ha1 hc hac hr (by omega) (by omega) (by dsimp [r] at *; omega)
  let t := r-v*c
  have hta := Int.ediv_mul_add_emod t a
  have ht : 0 ≤ t%a ∧ t%a < a := ⟨Int.emod_nonneg _ ha0.ne', Int.emod_lt_of_pos _ ha0⟩
  have hud := signed_third_coefficient (h := h) (u₀ := t/a) (u := u) (j := j) ha hh ht
    (by omega) (by dsimp [r,t] at *; omega)
  simp only [candidates, List.mem_flatMap, List.mem_map]
  refine ⟨w-x/d, by simp; omega, ?_⟩
  have hw : x/d+(w-x/d) = w := by omega
  simp only [hw]
  change ∃ ε ∈ ([0,1] : List ℤ), ∃ ζ ∈ ([0,1] : List ℤ),
    (w, r/c+ε, (r-(r/c+ε)*c)/a+ζ, r-(r/c+ε)*c-((r-(r/c+ε)*c)/a+ζ)*a) = (w,v,u,j)
  refine ⟨v-r/c, by simp; omega, ?_⟩
  have hv : r/c+(v-r/c) = v := by omega
  simp only [hv]
  refine ⟨u-t/a, by simp; omega, ?_⟩
  have hu : t/a+(u-t/a) = u := by omega
  change (w,v,t/a+(u-t/a),t-(t/a+(u-t/a))*a) = (w,v,u,j)
  rw [hu]
  have hj : t-u*a = j := by dsimp [r,t]; omega
  rw [hj]

def oneCopy (h a c d x : ℤ) : Bool :=
  (candidates a c d x).any fun (w,v,u,j) => decide (SignedBudget h 1 w v u j)

theorem checked_collision {h a c d x : ℤ} (hyes : oneCopy h a c d x = true) :
    ∃ w v u j, SignedBudget h 1 w v u j ∧ x = w*d+v*c+u*a+j := by
  obtain ⟨⟨w,v,u,j⟩, hmem, hb⟩ := List.any_eq_true.mp hyes
  exact ⟨w,v,u,j,of_decide_eq_true hb,candidates_sound hmem⟩

theorem checked_no_collision {h a c d x : ℤ} (ha : a = h+1) (ha1 : 1 ≤ a)
    (hc : c = h*a+1) (hac : a ≤ c) (hcd : c ≤ d) (hshort : h*c < 2*d)
    (hx0 : 0 ≤ x) (hlong : h*d < 2*x) (hno : oneCopy h a c d x = false) :
    ∀ (s w v u j : ℤ), 1 ≤ s → SignedBudget h s w v u j →
      s*x = w*d+v*c+u*a+j → False := by
  intro s w v u j hs hb heq
  have htail := signed_tail_bound hb ha1 hac hcd
  have hs1 : s = 1 := by
    by_contra! hne
    have hst := mul_le_mul_of_nonneg_right (show 2 ≤ s by omega) hx0
    omega
  subst s
  simp only [one_mul] at heq
  have hmem := candidates_complete ha ha1 hc hac (show 0 < d by omega) hshort hb heq
  have hone : oneCopy h a c d x = true := List.any_eq_true.mpr
    ⟨(w,v,u,j),hmem,decide_eq_true hb⟩
  rw [hno] at hone
  cases hone

theorem checked_collision_block {h a c d : ℤ} {lo size : ℕ}
    (hcheck : (List.range size).all (fun k => oneCopy h a c d ((lo : ℤ)+(k : ℤ))) = true)
    {x : ℤ} (hlo : (lo : ℤ) ≤ x) (hhi : x < (lo : ℤ)+(size : ℤ)) :
    ∃ w v u j, SignedBudget h 1 w v u j ∧ x = w*d+v*c+u*a+j := by
  let k : ℕ := (x-(lo : ℤ)).toNat
  have hk : k < size := by dsimp [k]; omega
  have hx : x=(lo : ℤ)+(k : ℤ) := by dsimp [k]; omega
  rw [hx]
  exact checked_collision (List.all_eq_true.mp hcheck k (List.mem_range.mpr hk))

end A369818

#print axioms A369818.checked_no_collision
#print axioms A369818.checked_collision_block
