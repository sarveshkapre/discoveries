import Sharing.Comparison.OfflineLines

/-! # Uniform measure on each affine fiber and the entropy ratio -/
namespace Offline
open Hyper Finset CsirmazAudit
noncomputable section
open scoped Classical
variable {n d : ℕ} {T : Family n} {e : Edge n} {v : Fin n}
variable {F : Type} [Field F] {z : Fin n → F}

variable [Fintype F]
abbrev Idx (F : Type) [Fintype F] := Fin (Fintype.card (F × F))
def coords (F : Type) [Fintype F] := (Fintype.equivFin (F × F)).symm

def dealer (inj : Function.Injective z) (he : ∀ e ∈ T, e.Nonempty) (s : Idx F) :
    Dealer ((v : Fin n) → Packet F T v) where
  Seed := Space T z (coords F s)
  finiteSeed := inferInstance
  weight _ := 1/(Fintype.card (Space T z (coords F s)) : ℝ)
  row r := send T r.val
  nonneg _ := by positivity
  normalized := by
    let _ := exists_tape inj he (coords F s)
    have ne : (Fintype.card (Space T z (coords F s)) : ℝ) ≠ 0 := by positivity
    rw [sum_const,card_univ,nsmul_eq_mul]
    field_simp

def scheme (inj : Function.Injective z) (he : ∀ e ∈ T, e.Nonempty) :
    FiniteScheme (Fin n) where
  Outcome := Σ s, (dealer inj he s).Seed
  finiteOutcome := inferInstance
  k := Fintype.card (F × F)
  law := Dealer.joint (dealer inj he) Fintype.card_pos
  secret := Sigma.fst
  Alphabet := Packet F T
  finiteAlphabet _ := inferInstance
  decidableAlphabet _ := inferInstance
  share v x := (dealer inj he x.1).row x.2 v

theorem correct (inj : Function.Injective z) (he : ∀ e ∈ T, e.Nonempty) :
    (scheme inj he).perfect (wins T) := by
  refine ⟨?_,?_,?_⟩
  · change 2 ≤ Fintype.card (F × F)
    exact Fintype.one_lt_card
  · intro S yes
    let D := scheme inj he
    let view := D.observe S
    have unique (x y : D.Outcome) (e : view x = view y) : D.secret x = D.secret y := by
      apply (coords F).injective
      exact reconstruction (z:=z) x.2 y.2 yes (fun i hi ↦ congrFun e ⟨i,hi⟩)
    let zero : Fin D.k := ⟨0,Fintype.card_pos (α:=F × F)⟩
    refine ⟨fun z ↦ if a : ∃ x, view x = z then D.secret a.choose else zero, ?_⟩
    intro x _
    have q : ∃ y, view y = view x := ⟨x,rfl⟩
    change (if a : ∃ y, view y = view x then D.secret a.choose else zero) = D.secret x
    rw [dif_pos q]
    exact unique _ _ q.choose_spec
  · intro S no s y0
    let f : ((v : Fin n) → Packet F T v) → ((i : S) → (scheme inj he).Alphabet i.val) :=
      fun x i ↦ x i.val
    refine @Dealer.independence _ _ (dealer inj he)
        ((i : S) → (scheme inj he).Alphabet i.val) inferInstance Fintype.card_pos f ?_ s y0
    intro u w y
    obtain ⟨t,ht⟩ := privacy inj no (coords F u) (coords F w)
    unfold Dealer.mass
    refine Fintype.sum_equiv t _ _ ?_
    intro r
    have q : f ((dealer inj he u).row r) = f ((dealer inj he w).row (t r)) :=
      funext (fun i ↦ ht r i.val i.property)
    have weight : (dealer inj he u).weight r = (dealer inj he w).weight (t r) := by
      change 1/(Fintype.card (Space T z (coords F u)) : ℝ) =
          1/(Fintype.card (Space T z (coords F w)) : ℝ)
      rw [Fintype.card_congr t]
    rw [q,weight]

theorem size (F : Type) [Fintype F] (T : Family n) (v : Fin n) :
    Fintype.card (Packet F T v) = Fintype.card F ^ (#(incident T v)+1) := by
  simp only [Packet,Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,pow_succ,mul_comm]

theorem cap (inj : Function.Injective z) (he : ∀ e ∈ T, e.Nonempty) (v : Fin n) :
    (scheme inj he).shareEntropy v ≤ ((#(incident T v):ℝ)+1)/2 * (scheme inj he).secretEntropy := by
  have key : (scheme inj he).secretEntropy = Real.log (Fintype.card (F × F)) :=
    Dealer.joint_secret_entropy (dealer inj he) Fintype.card_pos
  have share : (scheme inj he).shareEntropy v ≤ Real.log (Fintype.card (Packet F T v)) :=
    Dealer.joint_share_entropy (dealer inj he) Fintype.card_pos (fun z ↦ z v)
  apply share.trans
  rw [size,Nat.cast_pow,Real.log_pow,key,Fintype.card_prod,←sq,Nat.cast_pow,Real.log_pow]
  push_cast
  exact le_of_eq (by ring)

theorem positive (inj : Function.Injective z) (he : ∀ e ∈ T, e.Nonempty) :
    0 < (scheme inj he).secretEntropy := by
  have key : (scheme inj he).secretEntropy = Real.log (Fintype.card (F × F)) :=
    Dealer.joint_secret_entropy (dealer inj he) Fintype.card_pos
  rw [key]
  exact Real.log_pos (by exact_mod_cast (Fintype.one_lt_card (α:=F × F)))

end
end Offline
