import QuintLedger

/-! Realize each certified step by induction on its center. -/
namespace SignedGreedy.Quint

def Column (a : ℕ → ℤ) (H R : ℤ) :=
  ¬ Hit a H ∧ ∀ z, H<z → z≤R → z%6=H%6 → Hit a z

namespace Table
variable {T : Table} {s : Row} {y z X : ℤ} {k n : ℕ}
  {F : ℤ → Prop} {a : ℕ → ℤ}

theorem window_of (e : T.Entry a k X F) (done : T.Done a k X y) (v : ValidRow T s)
    (yc : s.centers.Has y) : ∃ n, k ≤ n ∧ T.Ledger a k n X ∧ Window T s a n X y := by
  rcases pred_of v yc with ⟨u,p,q,r⟩|⟨t,ht,d,b,c,h⟩
  · refine ⟨k,le_rfl,fun i hi hi' => by omega,?_,?_,?_,?_,fun _ _ => Iff.rfl⟩
    · rw [e.start.h0]; omega
    · rw [e.start.h1]; omega
    · rw [e.start.h2]; omega
    · rw [e.start.h3]; omega
  · have := v.g
    obtain ⟨m,step⟩ := done t ht _ h (by omega)
    refine ⟨m+1,Nat.le_succ_of_le step.index,step.ledger,?_,?_,?_,?_,fun _ _ => Iff.rfl⟩
    · rw [step.after.h0];omega
    · rw [step.after.h1];omega
    · rw [step.after.h2];omega
    · rw [step.after.h3];omega

theorem actual (g : Greedy (rule T.m) a) (ok : T.check) (e : T.Entry a k X F)
    (done : T.Done a k X y) (hs : s ∈ T.rows) (yc : s.centers.Has y) :
    ∃ n, T.Step a k X s y n := by
  have v := row ok hs
  obtain ⟨n,kn,ld,w⟩ := window_of e done v yc
  have eq : dot T.m (X+y-s.g-s.h-s.j) (X+y-s.g-s.h) (X+y-s.g) (X+y) (X+(y+s.d)) =
      X+(y+s.offset) := by
    rw [← add_assoc, Row.project _ _ v.base, add_assoc]
    rfl
  have ne : X+(y+s.offset) ≠ X+(y+s.d) := by
    intro h
    have hp := pick hs yc
    rw [← add_left_cancel h] at hp
    exact exclusion ok (issue hs yc) hp
  have := v.d
  have r := w.go g (X+(y+s.d)) (X+(y+s.offset)) (fun z => Old T.m a n z ∨ z=X+(y+s.offset))
    (by omega) (available ok e ld hs yc) eq ne (safe_value g ok e ld w hs yc)
    (blocked_actual g ok e done w kn v yc) (fun _ _ => Iff.rfl)
  have after : a (n+4)=X+(y+s.d)+1 := r.h3
  have mark : (rule T.m).old a n=X+(y+s.offset)+1 := by
    change (rule T.m).mark a n (a (n+4)) = _
    rw [after,w.eval,eq]
  refine ⟨n,kn,?_,mark,r.h0,r.h1,r.h2,r.h3,fun _ _ => Iff.rfl⟩
  intro i hi h
  by_cases a' : i=n
  · subst i
    rw [mark,after,show X+(y+s.offset)+1-1-X=y+s.offset by omega,
      show X+(y+s.d)+1-1-X=y+s.d by omega]
    exact ⟨issue hs yc,pick hs yc⟩
  · exact ld i hi (by omega)

theorem up_to (g : Greedy (rule T.m) a) (ok : T.check) (e : T.Entry a k X F)
    (b : ℕ) : T.Done a k X b := by
  induction b with
  | zero =>
    intro r hr w hw _
    have := Row.center hw
    have := (row ok hr).lo
    omega
  | succ b ih =>
    intro r hr w hw lt
    exact actual g ok e (fun t ht u hu h => ih t ht u hu (by omega)) hr hw

def rest (T : Table) (X : ℤ) (F : ℤ → Prop) (z : ℤ) := F z ∨ z-X ∈ T.beyond

theorem realize (g : Greedy (rule T.m) a) (ok : T.check) (e : T.Entry a k X F) :
    ∃ m, k ≤ m ∧
      Frame T.m a m (X+T.last-5) (X+T.last-3) (X+T.last-2) (X+T.last) (T.rest X F) ∧
      Column a (X+T.hole) (X+T.last) := by
  have h := ending ok
  have u := h.start
  have t := h.stop
  have done : T.Done a k X T.last := by
    intro r hr b hb lt
    exact up_to g ok e T.last.toNat r hr b hb (by omega)
  obtain ⟨s,hs,eq,d,p,q⟩ := h.final
  have v := row ok hs
  obtain ⟨i,last⟩ := done s hs s.hi ⟨v.ord,le_rfl,v.residue⟩ (by omega)
  have ki := last.index
  have after : a (i+1+3)=X+T.last+1 := by rw [last.after.h3];omega
  refine ⟨i+1,by omega,⟨?_,?_,?_,after,?_⟩,?_,?_⟩
  · rw [last.after.h0];omega
  · rw [last.after.h1];omega
  · rw [last.after.h2];omega
  · intro z l
    unfold rest
    rw [← pending ok (show T.last < z-X by omega), ← e.start.ahead z (by omega)]
    constructor
    · rintro ⟨j,hj,r⟩
      by_cases b : j<k
      · exact .inl ⟨j,b,r⟩
      · have a' := (last.ledger j (by omega) hj).1
        rw [r,add_sub_cancel_right] at a'
        exact .inr a'
    · rintro (⟨j,hj,r⟩|b)
      · exact ⟨j,by omega,r⟩
      · obtain ⟨r,hr,y',c,ex⟩ := mark_from b
        have := (row ok hr).last
        have := (row ok hr).d
        have := Row.center c
        obtain ⟨j,x⟩ := done r hr y' c (by omega)
        have le : j+1+3 ≤ i+1+3 := g.mono.le_iff_le.mp (by rw [x.after.h3,after];omega)
        exact ⟨j,by omega,by rw [x.issued];omega⟩
  · rintro ⟨j,hj⟩
    have le : j ≤ i+1+3 := g.mono.le_iff_le.mp (by rw [hj,after];omega)
    exact Span.missList h.miss (Span.point_hit.mpr rfl)
      (prefix_pick g e last.ledger le (by omega) hj)
  · intro z l r c
    have picked := covered_col (z:=z-X) h (by omega) (by omega) (by omega)
    have hit := taken ok e done picked (by omega)
    rwa [show X+(z-X)=z by omega] at hit

end Table
end SignedGreedy.Quint
