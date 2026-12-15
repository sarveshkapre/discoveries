import ShortRatio

/-! On a prime layer, a translation-invariant undirected coloring
    assigns a color to the difference, with the two signs identified.
    Its value at zero is never used on an edge. -/
namespace CyclicLayer
open ShortRatio
variable {p r : ℕ}

def balanced (c : ZMod p → Fin r) : Prop :=
  ∀ v : Fin (r+1) → ZMod p, Function.Injective v → ∀ k : Fin r,
    ∃ i j, i.val < j.val ∧ c (v j - v i) = k

variable [Fact p.Prime]

lemma progression (c : ZMod p → Fin r) (ok : balanced c)
    (hr : r < p) (d : ZMod p) (hd : d ≠ 0) :
    Function.Injective (fun i : Fin r => c (↑(i.val+1 : ℕ) * d)) := by
  let v : Fin (r+1) → ZMod p := fun i => i.val * d
  have hin : Function.Injective v := by
    intro i j eq
    have H := mul_right_cancel₀ hd (show (i.val : ZMod p)*d = j.val*d from eq)
    have e := congrArg ZMod.val H
    rw [ZMod.val_natCast_of_lt (show i.val < p by omega),
        ZMod.val_natCast_of_lt (show j.val < p by omega)] at e
    exact Fin.ext e
  apply Finite.injective_iff_surjective.mpr
  intro k
  obtain ⟨i,j,ij,h⟩ := ok v hin k
  refine ⟨⟨j.val-i.val-1,by omega⟩,?_⟩
  change c (↑(j.val-i.val-1+1 : ℕ)*d) = k
  rw [show j.val-i.val-1+1 = j.val-i.val by omega,Nat.cast_sub (by omega : i.val ≤ j.val),
    sub_mul]
  exact h

theorem obstruction (hr : 2 ≤ r) (lo : 2*r+1 < p) (hi : p < (r+1)^2)
    (c : ZMod p → Fin r) (sym : ∀ x, c (-x) = c x) (ok : balanced c) : False := by
  obtain ⟨i,j,ne,same⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (r+1) => c (↑(i.val+1 : ℕ))) (by simp)
  let x : ZMod p := ↑(i.val+1 : ℕ)
  let y : ZMod p := ↑(j.val+1 : ℕ)
  have hx : x ≠ 0 := small _ (by omega) (by omega)
  have hy : y ≠ 0 := small _ (by omega) (by omega)
  have diff : x ≠ y := by
    intro h
    have e := congrArg ZMod.val h
    unfold x y at e
    rw [ZMod.val_natCast_of_lt (by omega : i.val+1 < p),
        ZMod.val_natCast_of_lt (by omega : j.val+1 < p)] at e
    exact ne (Fin.ext (by omega))
  have opp : x ≠ -y := by
    intro e
    have nz := small (p:=p) (i.val+1+(j.val+1)) (by omega) (by omega)
    rw [Nat.cast_add] at nz
    exact nz (eq_neg_iff_add_eq_zero.mp e)
  obtain ⟨a,b,ha,ar,hb,br,s⟩ :=
    ratio hr (by omega) hi (x/y) (div_ne_zero hx hy)
  let d : ZMod p := y/a
  have az : (a : ZMod p) ≠ 0 := small a ha (by omega)
  have hd : d ≠ 0 := div_ne_zero hy az
  have ay : (a : ZMod p) * d = y := mul_div_cancel₀ y az
  have bx : (b : ZMod p)*d = x ∨ (b : ZMod p)*d = -x := by
    dsimp [d]
    rw [← mul_div_assoc] at s
    rw [← mul_div_assoc]
    rcases s with e|e
    · left
      rw [(div_eq_iff hy).mp e |>.symm, mul_div_assoc, mul_div_cancel₀ _ az]
    · right
      have q := (div_eq_iff hy).mp e
      rw [neg_mul] at q
      apply (div_eq_iff az).mpr
      linear_combination q
  have equal : c (↑a*d) = c (↑b*d) := by
    rw [ay]
    rcases bx with e|e
    · rw [e]
      exact same.symm
    · rw [e,sym]
      exact same.symm
  have k : (⟨a-1,by omega⟩ : Fin r) = ⟨b-1,by omega⟩ := by
    apply progression c ok (by omega) d hd
    simpa only [Nat.sub_add_cancel ha,Nat.sub_add_cancel hb] using equal
  have ab : a=b := by
    have H : a-1=b-1 := congrArg Fin.val k
    omega
  subst b
  rw [ay] at bx
  exact bx.elim (fun e => diff e.symm) (fun e => opp (by rw [e,neg_neg]))

theorem thirteen (c : ZMod 13 → Fin 5) (sym : ∀ x, c (-x) = c x) : ¬ balanced c := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  exact fun ok => obstruction (by decide) (by decide) (by decide) c sym ok

#print axioms progression
#print axioms obstruction
#print axioms thirteen
end CyclicLayer
