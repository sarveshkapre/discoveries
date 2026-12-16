import Select
namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section
variable {x y z u v r s t : Bag} {w a b c d i j : ℕ}

namespace Slots
variable {p q : ℕ} {S D E P : Finset ℕ}

open FactorPoset.Filter.Tree
variable {k N : ℕ}

lemma prime_mass (h : p.Prime) : mass p = seed p := by
  have em : splits p = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro t m
    obtain ⟨u,v,e⟩ := criteria.mp m
    have d := h.eq_one_or_self_of_dvd t.1 (by rw [←e];simp)
    have := grow u v
    omega
  rw [unfold_mass,em,Finset.sum_empty,add_zero]

lemma pair_mass (hw : w.Prime) (hp : p.Prime) (lt : p<w) :
    mass (w*p) = 3*mass w*mass p := by
  have sp : splits (w*p) = {(w,p),(p,w)} := by
    ext ⟨a,b⟩
    simp only [criteria, Finset.mem_insert, Finset.mem_singleton,Prod.mk.injEq]
    constructor
    · rintro ⟨ha,hb,h⟩
      exact product_pair hw hp ha hb h
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact ⟨hw.one_lt,hp.one_lt,rfl⟩
    exact ⟨hp.one_lt,hw.one_lt,mul_comm _ _⟩
  rw [unfold_mass,sp,Finset.sum_insert (by simp [lt.ne.symm]),Finset.sum_singleton]
  simp only [prime_mass hw,prime_mass hp,seed,Nat.cast_mul,mul_pow]
  ring

lemma unroll (hw : w.Prime) (hs : Suitable w S) (r : Bag) :
    bulk (S.val.map (w*·) + r) = 3^S.card * bulk (replicate S.card w + S.val + r) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S m ih =>
    have s : Suitable w S := fun q v => hs q (by simp [v])
    obtain ⟨h,l⟩ := hs p (by simp)
    rw [Finset.insert_val_of_notMem m,Finset.card_insert_of_notMem m,map_cons,cons_add,
        front,pair_mass hw h l,ih s,replicate_succ,cons_add,add_cons,cons_add,cons_add,
        front,front,pow_succ]
    ring

lemma loss (sub : S ⊆ P) (size : S.card = k) (hk : 0<k) :
    card (w ::ₘ input w k P) = card (result w P S) + k := by
  simp only [result,input,card_add,card_cons,card_map,card_replicate,Finset.card_val]
  have := Finset.card_sdiff_add_card_eq_card sub
  omega

lemma result_bulk (hw : w.Prime) (hp : Suitable w P) (sub : S ⊆ P)
    (size : S.card = k) (hk : 0<k) :
    bulk (result w P S) = 3^k * bulk (w ::ₘ input w k P) := by
  have s : Suitable w S := fun p h => hp p (sub h)
  rw [result,unroll hw s,before hk sub size,spread (Finset.Subset.refl _),size]

lemma price (hw : w.Prime) (hp : Suitable w P) (sub : S ⊆ P)
    (size : S.card = k) (hk : 0<k) :
    ticket w (input w k P) (result w P S) = ((w:ℝ) / peak (result w P S))^3 / 6^k := by
  have hb := bulk_pos (high_cons.mpr ⟨hw.one_lt,in_high hw hp k⟩)
  have eq := marked_sign hw hp sub size hk
  rw [ticket,fare,eq,result_bulk hw hp sub size hk,loss sub size hk,Nat.add_sub_cancel_left]
  simp only [Int.cast_neg,Int.cast_pow,Int.cast_one,abs_neg,abs_pow,abs_one,one_pow,mul_one]
  rw [show (6:ℝ)=3*2 by norm_num,mul_pow]
  field_simp

lemma in_tail (hw : w.Prime) (hp : Suitable w P) (sub : S ⊆ P)
    (size : S.card = k) (hk : 4 ≤ k) :
    result w P S ∈ tailTerms w (input w k P) := by
  have z := loss (w:=w) sub size (by omega)
  rw [card_cons] at z
  have nz : Krow w (result w P S) (input w k P) ≠ 0 := by
    rw [marked_sign hw hp sub size (by omega)];simp
  have ne : result w P S ≠ w ::ₘ input w k P := by
    intro e;rw [e,card_cons] at z;omega
  have m : w ∈ input w k P := mem_add.mpr (.inl (mem_replicate.mpr ⟨by omega,rfl⟩))
  have n : ¬special w (input w k P) (result w P S) := fun h => (lt_irrefl w) (h.1 _ m)
  simp only [tailTerms,Tree.residual,deep,active,strictCone,Finset.mem_filter,Finset.mem_erase,mem_cone]
  exact ⟨⟨⟨⟨⟨ne,Krow_reach nz⟩,nz⟩,by omega⟩,n⟩,by omega⟩

#print axioms price
#print axioms in_tail
end Slots

end
end FactorPoset.Filter
