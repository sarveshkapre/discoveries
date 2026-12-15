import CycleCut
import InverseBudget

namespace PrimeWalk

variable {p : ℕ} [Fact p.Prime]

/- An edge contained in the complement of V. -/
def Gap (V : Finset (ZMod p)) (a : ZMod p) :=
  ∃ x, x ∉ V ∧ x+a ∉ V

def Slot (V : Finset (ZMod p)) (a b : ZMod p) :=
  ∃ x ∈ V, x+a ∉ V ∧ x+a+b ∉ V

theorem shift_edge {V : Finset (ZMod p)} {a b : ZMod p} (hv : V.Nonempty)
    (hs : a+b ≠ 0) (h : Gap V a) : Slot V a b ∨ Slot V b a := by
  let E := Vᶜ.filter (fun z => z+a ∉ V)
  have he (x : ZMod p) : x ∈ E ↔ x ∉ V ∧ x+a ∉ V := by simp [E]
  obtain ⟨v,hm⟩ := hv
  obtain ⟨w,hw,hw'⟩ := h
  obtain ⟨x,hx,hout⟩ := boundary (neg_ne_zero.mpr hs)
    (show E.Nonempty from ⟨w,(he w).mpr ⟨hw,hw'⟩⟩)
    ⟨v,fun h => (he v |>.mp h).1 hm⟩
  obtain ⟨h0,h1⟩ := (he _).mp hx
  by_cases ht : x-b ∈ V
  · exact Or.inr ⟨x-b,ht,by simpa using h0,by simpa using h1⟩
  have h2 : x + -(a+b) + a = x-b := by abel
  have h3 : x + -(a+b) ∈ V := by
    by_contra hn
    exact hout ((he _).mpr ⟨hn,by rw [h2]; exact ht⟩)
  exact Or.inl ⟨_,h3,by rw [h2]; exact ht,by rw [h2,sub_add_cancel]; exact h0⟩

theorem slot_iff {V : Finset (ZMod p)} {a b : ZMod p} (hv : V.Nonempty)
    (hs : a+b ≠ 0) : Slot V a b ∨ Slot V b a ↔ Gap V a ∨ Gap V b := by
  constructor
  · rintro (⟨x,_,h,h'⟩|⟨x,_,h,h'⟩)
    · exact Or.inr ⟨x+a,h,h'⟩
    · exact Or.inl ⟨x+b,h,h'⟩
  · rintro (h|h)
    · exact shift_edge hv hs h
    · exact (shift_edge hv (show b+a ≠ 0 by rwa [add_comm]) h).symm

theorem finish_vertex (l : List (ZMod p)) (a : ZMod p) (hn : l ≠ []) :
    a + l.sum ∈ walk a l := by
  induction l generalizing a with
  | nil => contradiction
  | cons x l ih =>
    by_cases he : l = []
    · simp [he,walk]
    rw [walk, List.sum_cons,← add_assoc]
    exact List.mem_cons_of_mem _ (ih _ he)

theorem pair_cut {s : List (ZMod p)} {a b : ZMod p}
    (hn : s ≠ []) (hz : s.sum = 0) (hv : Valid s) (hb : b ≠ 0) :
    (∃ l r, s = l ++ r ∧ Valid ((r ++ l) ++ [a,b])) ↔
    Slot (walk 0 s).toFinset a b := by
  have hc (l r : List (ZMod p)) (e : s = l ++ r) :
      Valid ((r ++ l) ++ [a,b]) ↔
        l.sum+a ∉ (walk 0 s).toFinset ∧ l.sum+a+b ∉ (walk 0 s).toFinset := by
    subst s
    have hz' := (List.perm_append_comm (l₁:=r) (l₂:=l)).sum_eq.trans hz
    have hp : (walk l.sum (r++l)).Perm (walk 0 (l++r)) := by
      rw [rotate hz,compose 0,zero_add]
      exact List.perm_append_comm
    rw [← shift l.sum,compose, hz',add_zero,walk,walk,walk]
    have hh := (shift l.sum _).mpr (rotate_valid hz hv)
    simp only [List.nodup_append,hh,List.mem_toFinset,← hp.mem_iff]
    have hd : l.sum+a ≠ l.sum+a+b := fun h => hb (add_left_cancel (show l.sum+a+b = l.sum+a+0 by simpa using h.symm))
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil]
    grind
  constructor
  · rintro ⟨l,r,e,hw⟩
    refine ⟨l.sum,List.mem_toFinset.mpr ?_,(hc l r e).mp hw⟩
    subst s
    by_cases hl : l = []
    · have hm := finish_vertex (l++r) 0 hn
      rw [hz,zero_add] at hm
      simpa [hl] using hm
    · rw [compose]
      exact List.mem_append.mpr (.inl (by simpa using finish_vertex l 0 hl))
  · rintro ⟨x,hx,h1,h2⟩
    obtain ⟨l,r,e,hs⟩ := prefix_vertex (List.mem_toFinset.mp hx)
    rw [zero_add] at hs
    exact ⟨l,r,e,(hc l r e).mpr (by rw [hs]; exact ⟨h1,h2⟩)⟩

theorem two_steps {s : List (ZMod p)} {a b : ZMod p} (hn : s ≠ []) (hz : s.sum = 0)
    (hv : Valid s) (ha : a ≠ 0) (hb : b ≠ 0) (hs : a+b ≠ 0) :
    (∃ l r, s = l ++ r ∧ Valid ((r ++ l) ++ [a,b])) ∨
    (∃ l r, s = l ++ r ∧ Valid ((r ++ l) ++ [b,a])) ↔
    Gap (walk 0 s).toFinset a ∨ Gap (walk 0 s).toFinset b := by
  rw [pair_cut hn hz hv hb, pair_cut hn hz hv ha]
  exact slot_iff ⟨_,List.mem_toFinset.mpr (finish_vertex s 0 hn)⟩ hs

end PrimeWalk
#print axioms PrimeWalk.slot_iff
#print axioms PrimeWalk.two_steps
