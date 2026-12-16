import Clash
namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section
variable {x y z u v r s t : Bag} {w a b c d i j : ℕ}


def crossInput (i j : ℕ) (r : Bag) := 2 ::ₘ 4 ::ₘ 2*i ::ₘ 4*i ::ₘ j ::ₘ r
def crossOut (w i : ℕ) (r : Bag) := w*2 ::ₘ w*4 ::ₘ 8*i ::ₘ r

lemma paired (a b c d : ℕ) (r : Bag) :
    up (a ::ₘ b ::ₘ c ::ₘ d ::ₘ r) (a*b ::ₘ c*d ::ₘ r) :=
  (join a b _).reach.tail ((join c d _).keep _)

def supply (a b c d j : ℕ) (r : Bag) := a ::ₘ b ::ₘ c ::ₘ d ::ₘ j ::ₘ r
def output (w a b i : ℕ) (r : Bag) := w*a ::ₘ w*b ::ₘ i ::ₘ r

theorem exchange (hw : 1 < w) (ha : 1 < a) (ab : a < b)
    (bc : b*c = i) (ad : a*d = i) (cj : c*j = w*a) (dj : d*j = w*b)
    (hx : High 1 x) (lt : Below w x) (sm : i < w) (nx : i ∉ x)
    (h : x = supply a b c d j r) : Krow w (output w a b i r) x = -1 := by
  have rc : Below w r := fun d m => lt d (by simp [h,supply,m])
  have rr : High 1 r := fun d m => hx d (by simp [h,supply,m])
  have hh := hx c (by simp [h,supply])
  have hi : 1 < i := by rw [←bc];exact one_lt_mul_of_lt_of_le (by omega) hh.le
  have hf : Free w (i ::ₘ r) := by
    apply below_free
    · simpa [Below] using And.intro sm rc
    · simpa [High] using And.intro hi rr
  have ht : w ∉ w*a ::ₘ w*b ::ₘ i ::ₘ r := by
    simp [below_miss rc le_rfl,(grow hw ha).ne,(grow hw (show 1<b by omega)).ne,sm.ne.symm]
  let A := w*b ::ₘ a ::ₘ i ::ₘ r
  let B := w*a ::ₘ b ::ₘ i ::ₘ r
  have u : up x A := by
    have p := stay (paired b c d j r) a
    rw [bc,dj] at p
    simpa only [h,supply,A,cons_swap] using p
  have v : up x B := by
    have p := stay (paired a d c j r) b
    rw [ad,cj] at p
    simpa only [h,supply,B,cons_swap] using p
  have sz : card x = card r + 5 := by simp [h,supply]
  have g : Krow w (output w a b i r) x = point A x + point B x - point x x := by
    apply identify_Krow w _ x (fun y => point A y + point B y - point x y)
    intro z hz
    have path : up (w ::ₘ z) (output w a b i r) ↔ up z A ∨ up z B := by
      simpa only [output,A,B,cons_swap a (w*b),cons_swap b (w*a)] using
        (double_path (z:=z) hw ht hf)
    have meet : up z x ↔ up z A ∧ up z B := by
      constructor
      · exact fun y => ⟨y.trans u,y.trans v⟩
      · rintro ⟨p,q⟩
        have eq := clash hw ha ab lt rc sm nx sz hz p q
        rw [eq]
    rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,point_sum,point_sum,point_sum,
      if_congr path rfl rfl,if_congr meet rfl rfl]
    split_ifs <;> first | decide | tauto
  have na : x ≠ A := by intro eq;rw [eq] at sz;simp [A] at sz
  have nb : x ≠ B := by intro eq;rw [eq] at sz;simp [B] at sz
  simp [g,point,na,nb]

theorem cross_coeff (hw : 1 < w) (e : w = i*j)
    (hx : High 1 x) (lt : Below w x) (sm : 8*i < w) (nx : 8*i ∉ x)
    (h : x = crossInput i j r) : Krow w (crossOut w i r) x = -1 := by
  change Krow w (output w 2 4 (8*i) r) x = -1
  exact exchange (c:=2*i) (d:=4*i) (j:=j) hw (by decide) (by decide)
    (by ring) (by ring) (by rw [e];ring) (by rw [e];ring) hx lt sm nx h

#print axioms exchange
#print axioms cross_coeff

end
end FactorPoset.Filter
