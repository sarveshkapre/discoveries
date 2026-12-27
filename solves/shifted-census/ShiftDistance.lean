import ShiftLayer

/-! The exact distance to a shape with a prescribed number of extra rows.
The triangular part pays for new rows. The function fill pays for boxes
missing from the old rows once the new staircase has been inserted. -/
namespace Shift
open Finset
variable {a b d k m n p : ℕ} {f g : Obs} {w : Word}
variable {u v : Word} {q r : Weight}

def fill : ℕ → Word → ℕ
  | _, [] => 0
  | d, a::t => (d-a) + fill (d+1) t

def tri : ℕ → ℕ
  | 0 => 0
  | d+1 => tri d + (d+1)

def cost (d : ℕ) (w : Word) := tri d + fill d w

theorem fill_vanish (h : Good (a::w)) : fill d (a::w) = 0 ↔ d ≤ a := by
  induction w generalizing a d with
  | nil => simp [fill,Nat.sub_eq_zero_iff_le]
  | cons b t ih =>
    obtain ⟨hab,g⟩ := good_cons.mp h
    have hlt := (above_cons.mp hab).1
    rw [fill,Nat.add_eq_zero_iff, Nat.sub_eq_zero_iff_le, ih g]
    omega

theorem fill_zero (h : Good w) : fill 0 w = 0 := by
  cases w with
  | nil => rfl
  | cons b t => exact (fill_vanish h).mpr (Nat.zero_le _)

theorem bumps_length (e : v ∈ bumps w) : v.length = w.length := by
  obtain ⟨t,x,r,rfl,rfl⟩ := mem_bumps.mp e
  simp

theorem above_bump (h : Above a w) (e : v ∈ bumps w) : Above a v := by
  obtain ⟨t,x,r,rfl,rfl⟩ := mem_bumps.mp e
  intro i hi
  rcases List.mem_append.mp hi with ht|hr
  · exact h i (by simp [ht])
  rcases List.mem_cons.mp hr with rfl|hr
  · exact Nat.lt_succ_of_lt (h x (by simp))
  · exact h i (by simp [hr])

theorem bump_fill (d : ℕ) (e : v ∈ bumps w) : fill d w ≤ fill d v + 1 := by
  induction w generalizing d v with
  | nil => simp [bumps] at e
  | cons x t ih =>
    rcases List.mem_cons.mp e with rfl|e
    · rw [fill,fill]; omega
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp e
      have := ih (d+1) hy
      rw [fill,fill]; omega

theorem cheaper_bump (h : Good (a::w)) (b : a < d) :
    ∃ v ∈ bumps (a::w), Good v ∧ fill d (a::w) = fill d v + 1 := by
  induction w generalizing a d with
  | nil =>
    refine ⟨[a+1],by simp [bumps],by simp [Above],?_⟩
    simp only [fill]
    omega
  | cons x t ih =>
    obtain ⟨hab,g⟩ := good_cons.mp h
    obtain ⟨ax,_⟩ := above_cons.mp hab
    by_cases eq : x = a+1
    · obtain ⟨v,hv,gv,ev⟩ := ih g (show x < d+1 by omega)
      refine ⟨a::v, List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨v,hv,rfl⟩)),
        good_cons.mpr ⟨above_bump hab hv,gv⟩,?_⟩
      rw [fill,ev]
      simp only [fill,add_assoc]
    · refine ⟨(a+1)::x::t,List.mem_cons.mpr (.inl rfl),good_cons.mpr ⟨?_,g⟩,?_⟩
      · obtain ⟨l,_⟩ := good_cons.mp g
        apply above_cons.mpr
        refine ⟨by omega,?_⟩
        intro i hi
        have := l i hi
        omega
      · simp only [fill]; omega

theorem insert_cost (d : ℕ) (w : Word) : cost (d+1) w = cost d (0::w) + 1 := by
  unfold cost
  rw [tri,fill]
  omega

theorem step_down (g : Good w) (d : ℕ) :
    ∃ v ∈ kids w, ∃ d', v.length + d' = w.length + (d+1) ∧
      cost (d+1) w = cost d' v + 1 := by
  by_cases e : 0 ∈ w
  · cases w with
    | nil => simp at e
    | cons a w =>
      obtain ⟨h,_⟩ := good_cons.mp g
      have a0 : a = 0 := by
        rcases List.mem_cons.mp e with e|e
        · exact e.symm
        · have := h 0 e
          omega
      obtain ⟨v,hv,gv,ev⟩ := cheaper_bump g (show a < d+1 by omega)
      refine ⟨v,mem_kids.mpr ⟨.inr hv,gv⟩,d+1,by rw [bumps_length hv],?_⟩
      rw [cost,cost,ev,add_assoc]
  · have gv : Good (0::w) := good_cons.mpr ⟨fun i hi =>
      Nat.pos_of_ne_zero (fun b => e (b ▸ hi)),g⟩
    refine ⟨0::w,mem_kids.mpr ⟨.inl rfl,gv⟩,d,?_,insert_cost d w⟩
    rw [List.length_cons]
    omega

theorem reach_exact (g : Good w) (d : ℕ) :
    ∃ t ∈ layer (cost d w) w, t.length = w.length+d := by
  generalize hn : cost d w = n
  induction n generalizing w d with
  | zero =>
    cases d with
    | zero => exact ⟨w,by simp [layer],rfl⟩
    | succ d => rw [insert_cost] at hn; omega
  | succ n ih =>
    cases d with
    | zero => simp [cost,tri,fill_zero g] at hn
    | succ d =>
      obtain ⟨v,hv,b,hb,hcost⟩ := step_down g d
      obtain ⟨t,ht,l⟩ := ih (mem_kids.mp hv).2 b (by omega)
      exact ⟨t,List.mem_flatMap.mpr ⟨v,hv,ht⟩,l.trans hb⟩

theorem reach_bound (g : Good w) (e : v ∈ layer n w) (l : v.length = w.length + d) :
    cost d w ≤ n := by
  induction n generalizing d w with
  | zero =>
    simp only [layer,List.mem_singleton] at e
    subst v
    have hd : d=0 := by omega
    subst d
    simp [cost,tri,fill_zero g]
  | succ n ih =>
    obtain ⟨t,ht,hv⟩ := List.mem_flatMap.mp e
    rcases (mem_kids.mp ht).1 with rfl|hb
    · cases d with
      | zero => simp [cost,tri,fill_zero g]
      | succ d =>
        have he := ih (mem_kids.mp ht).2 hv (show v.length = (0::w).length+d by rw [List.length_cons]; omega)
        rw [insert_cost]
        omega
    · have he := ih (mem_kids.mp ht).2 hv (show v.length = t.length+d by rw [bumps_length hb,l])
      have := bump_fill d hb
      unfold cost at *
      omega

#print axioms reach_exact
#print axioms reach_bound
end Shift
