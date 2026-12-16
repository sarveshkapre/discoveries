import Cases
namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section
variable {x y z u v r s t : Bag} {w a b c d : ℕ}
variable {p q i j L : ℕ}


/-- The two permitted signed values in the short-residual theorem. -/
def Band (t : Bag) : Prop := value t = answer t False ∨ value t = answer t True

lemma band_of_answer {P : Prop} (h : value t = answer t P) : Band t := by
  by_cases e : P
  · right;simpa only [answer,if_pos e,if_true] using h
  left;simpa only [answer,if_neg e,if_false] using h

theorem broad (hw : 1<w) (hd : 0<d) (ht : High 1 t) (he : t.prod = w^2*d)
    (hm : ∃ a ∈ t, w ∣ a) (hr : Squarefree d ∨ d.primeFactorsList.length ≤ 3) :
    Band t ∧ |value t| < (t.prod:ℤ) := by
  rcases residual_cases hd hr with sf|⟨p,hp,rfl⟩|⟨p,q,hp,hq,rfl⟩
  · obtain ⟨f,g⟩ := sqfree_linear hw ht he hm sf
    exact ⟨band_of_answer f,g⟩
  · obtain ⟨f,g⟩ := two_linear hw hp ht he hm
    exact ⟨band_of_answer f,g⟩
  obtain ⟨f,g,h⟩ := three_linear hw hp hq ht he hm
  exact ⟨band_of_answer f,g.trans_lt h⟩

theorem list_bound {l : State} (hl : l.Pairwise (· ≤ ·)) (h : ∀ a ∈ l, 1<a)
    (hw : 1<w) (hd : 0<d) (he : l.prod = w^2*d) (hm : ∃ a ∈ l, w ∣ a)
    (hr : Squarefree d ∨ d.primeFactorsList.length ≤ 3) :
    let Q : ℤ := ((l:Bag).countPerms / l.length : ℕ)
    (mobiusTop l = (-1:ℤ)^(l.length-1)*Q ∨ mobiusTop l = (-1:ℤ)^(l.length-1)*(Q+1)) ∧
    |mobiusTop l| < (l.prod:ℤ) := by
  have g := broad (t:=(l:Bag)) hw hd (fun a ha => h a (mem_coe.mp ha))
    (by rw [prod_coe,he]) (by simpa only [mem_coe] using hm) hr
  have ck : card (l:Bag) = l.length := by simpa only [line_coe hl] using (len_line (l:Bag)).symm
  simpa only [Band,value,line_coe hl,answer,average,ck,prod_coe,if_false,if_true,add_zero] using g

def Guaranteed (k : ℕ) : Prop :=
  ∀ (w d : ℕ) (t : Bag), 1<w → 0<d → High 1 t → t.prod = w^2*d → (∃ a ∈ t, w ∣ a) →
    d.primeFactorsList.length ≤ k → Band t

def example576 : Bag := 2 ::ₘ 2 ::ₘ 2 ::ₘ 3 ::ₘ 4 ::ₘ 6 ::ₘ 0

set_option maxHeartbeats 4000000 in
theorem witness576 : value example576 = -22 ∧ average example576 = 20 ∧ ¬ Band example576 := by
  have mu : value example576 = -22 := by
    change mobiusTop (line (↑[2,2,2,3,4,6] : Bag)) = -22
    rw [line_coe (by norm_num)]
    decide +kernel
  have av : average example576 = 20 := by
    simp only [average,example576,count_step,card_cons,card_zero,countPerms_zero]
    decide +kernel
  refine ⟨mu,av,?_⟩
  rw [Band,mu,answer,answer,av,show card example576 = 6 by simp [example576]]
  norm_num

theorem sharp (k : ℕ) : Guaranteed k ↔ k ≤ 3 := by
  constructor
  · intro h
    by_contra! lt
    apply witness576.2.2
    apply h 6 16 example576 (by decide) (by decide)
    · simp only [example576,high_cons,high_zero];decide
    · simp only [example576,prod_cons,prod_zero];decide
    · exact ⟨6,by simp [example576],dvd_refl _⟩
    · have g : Nat.primeFactorsList 16 = [2,2,2,2] := by decide +kernel
      rw [g];exact lt
  intro h w d t hw hd ht e hm g
  exact (broad hw hd ht e hm (.inr (g.trans h))).1

#print axioms list_bound
#print axioms witness576
#print axioms sharp
end
end FactorPoset.Filter
