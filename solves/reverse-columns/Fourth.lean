import SplitFour
namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section

namespace Reverse
open FactorPoset.Filter.Tree
variable {x y z u v r s t : Bag} {w a b c d i j n : ℕ} {A B : Finset Bag}


def before (c d j : ℕ) (r : Bag) := 2 ::ₘ 2 ::ₘ 2 ::ₘ c ::ₘ d ::ₘ j ::ₘ r

theorem fourth (hw : 1 < w) (bc : 4*c = i) (ad : 2*d = i)
    (cj : c*j = w*2) (dj : d*j = w*4)
    (hi : High 4 (c ::ₘ d ::ₘ j ::ₘ r)) (lt : Below w (supply 2 4 c d j r))
    (sm : i < w) (nx : i ∉ supply 2 4 c d j r) :
    Krow w (output w 2 4 i r) (before c d j r) = 1 := by
  let A := w*4 ::ₘ 2 ::ₘ i ::ₘ r
  let B := w*2 ::ₘ 4 ::ₘ i ::ₘ r
  let C := 2 ::ₘ 2 ::ₘ w*2 ::ₘ i ::ₘ r
  let D := supply 2 4 c d j r
  let X := before c d j r
  have h4 : High 4 r := fun _ m => hi _ (by simp [m])
  have rc : Below w r := fun _ m => lt _ (by simp [supply,m])
  have hh := hi c (by simp)
  have h1 : 1 < i := by omega
  have hv := high_down hi (show 1 ≤ 4 by decide)
  have hx : High 1 X := by
    simp only [X,before,high_cons] at hv ⊢
    exact ⟨by decide,by decide,by decide,hv⟩
  have hf := below_free (show Below w (i ::ₘ r) by simpa [Below] using And.intro sm rc)
    (high_cons.mpr ⟨h1,high_down h4 (by decide)⟩)
  have nt : w ∉ w*2 ::ₘ w*4 ::ₘ i ::ₘ r := by simp [below_miss rc le_rfl];omega
  have xd : up X D := ((join 2 2 (c ::ₘ d ::ₘ j ::ₘ r)).keep 2).reach
  have xc : up X C := by
    have f := stay (stay (paired 2 d c j r) 2) 2
    rw [ad,cj] at f
    simpa only [X,C,before,cons_swap] using f
  have da : up D A := by
    have f := stay (paired 4 c d j r) 2
    rw [bc,dj] at f
    simpa only [D,A,supply,cons_swap] using f
  have db : up D B := by
    have f := stay (paired 2 d c j r) 4
    rw [ad,cj] at f
    simpa only [D,B,supply,cons_swap] using f
  have ca : up C A := by
    have f := stay (join 2 (w*2) (i ::ₘ r)).reach 2
    rw [show 2*(w*2) = w*4 by omega] at f
    simpa only [C,A,cons_swap] using f
  have cb : up C B := by
    have f := (join 2 2 (w*2 ::ₘ i ::ₘ r)).reach
    rw [show 2*2=4 by decide] at f
    simpa only [C,B,cons_swap] using f
  have no : ¬up D C := by
    intro g
    have v : High 2 (4 ::ₘ c ::ₘ d ::ₘ j ::ₘ r) :=
      high_cons.mpr ⟨by decide,high_down hi (by decide)⟩
    have e := cancel_common (a:=2) (by decide) (high_down v (by decide)) g
    have h := (high_cons.mp (high_mono v e)).1
    omega
  have len : card D = card r + 5 := by simp [D,supply]
  refine binary_fork (x:=X) (A:=A) (B:=B) (C:=C) (D:=D) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro z _
    simpa only [output,A,B,cons_swap 2 (w*4),cons_swap 4 (w*2)] using
      (double_path (z:=z) hw nt hf)
  · intro z h
    constructor
    · rintro ⟨u,v⟩
      by_cases m : 4 ∈ z
      · have na : 4 ∉ 2 ::ₘ c ::ₘ d ::ₘ j ::ₘ r := by
          exact fun a => (mem_cons.mp a).elim (by decide : 4 ≠ 2) (fun g => (hi 4 g).false)
        have q := produced (high_cons.mpr (show 1<2 ∧ High 1 (c ::ₘ d ::ₘ j ::ₘ r) from
          ⟨by decide,hv⟩)) na h m
        rw [cons_swap 4 2] at q
        have e := clash hw (by decide : 1<2) (by decide : 2<4) lt rc sm nx len q u v
        right
        rw [←e]
      left
      change up z (w*2 ::ₘ 4 ::ₘ i ::ₘ r) at v
      rw [cons_swap] at v
      exact split_four (high_mono hx h) m v
    rintro (g|g)
    · exact ⟨g.trans ca,g.trans cb⟩
    exact ⟨g.trans da,g.trans db⟩
  · intro z h
    constructor
    · rintro ⟨u,v⟩
      by_cases e : X=z
      · rw [e]
      have lt := lt_of_not_ge (fun m => e (up_same h m))
      have l : card X = card r + 6 := by simp [X,before]
      exact (no ((up_same v (by omega)) ▸ u)).elim
    exact fun g => ⟨g.trans xc,g.trans xd⟩
  all_goals intro e;have h := congrArg Multiset.card e;simp [X,before,A,B,C,D,supply] at h <;> omega

#print axioms fourth
end Reverse

end
end FactorPoset.Filter
