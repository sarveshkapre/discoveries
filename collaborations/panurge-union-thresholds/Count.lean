import Local
import Mathlib.Data.Nat.Choose.Bounds
open Finset
namespace Panurge

lemma total_le {α β : Type} [DecidableEq α] [DecidableEq β]
    (I : Finset α) (J : Finset β) (f : α → Finset β) (b : ℕ)
    (sub : ∀ i ∈ I, f i ⊆ J)
    (cost : ∀ j ∈ J, (I.filter (fun i => j ∈ f i)).card ≤ b) :
    (∑ i ∈ I, (f i).card) ≤ J.card * b := by
  classical
  calc
    _ = ∑ i ∈ I, ∑ j ∈ J, if j ∈ f i then 1 else (0 : ℕ) := by
      apply sum_congr rfl
      intro i hi
      rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (sub i hi)]
      simp
    _ = ∑ j ∈ J, (I.filter (fun i => j ∈ f i)).card := by
      rw [sum_comm]; simp
    _ ≤ ∑ _j ∈ J, b := sum_le_sum cost
    _ = _ := by simp

lemma simple_sum {α : Type} {I : Finset α} {f : α → ℕ} {b : ℕ}
    (h : ∀ i ∈ I, f i ≤ b) : ∑ i ∈ I, f i ≤ I.card*b := by
  simpa using (sum_le_sum h : _ ≤ ∑ _i ∈ I, b)

lemma cover_bound {α β : Type} [DecidableEq β]
    (I : Finset α) (J : Finset β) (f : α → Finset β) (b : ℕ)
    (sub : ∀ j ∈ J, ∃ i ∈ I, j ∈ f i)
    (size : ∀ i ∈ I, (f i).card ≤ b) : J.card ≤ I.card * b :=
  (card_le_card (show J ⊆ I.biUnion f from fun j hj =>
    mem_biUnion.mpr (sub j hj))).trans (card_biUnion_le.trans (simple_sum size))

lemma H_le {n : ℕ} (hn : 0 < n) (r : ℕ) : H n r ≤ (r+1)*n^r := by
  unfold H
  rw [← card_range (r+1)]
  simp only [card_range]
  exact (simple_sum (I := range (r+1)) (f := n.choose) (b := n^r) fun i hi =>
    (Nat.choose_le_pow n i).trans (Nat.pow_le_pow_right hn (Nat.le_of_lt_succ (mem_range.mp hi)))).trans
      (by rw [card_range])

def K (r : ℕ) := (r+2)^r * r.factorial

lemma bin_lower {n m r : ℕ} (hn : r ≤ m) (hm : n ≤ m+2) :
    n^r ≤ K r * m.choose r := by
  unfold K
  rw [mul_assoc,← Nat.descFactorial_eq_factorial_mul_choose]
  have h : n ≤ (r+2)*(m+1-r) := by
    have h1 : r*(1:ℕ) ≤ r*(m+1-r) := Nat.mul_le_mul_left _ (by omega)
    nlinarith [Nat.sub_add_cancel (show r ≤ m+1 by omega)]
  exact (Nat.pow_le_pow_left h r).trans (by
    rw [mul_pow]; exact Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial _ _))

lemma extensions {R P : Pt} {a b : ℕ} (hp : P ⊆ R) (hc : P.card = a) :
    ((R.powersetCard (a+b)).filter (P ⊆ ·)).card = (R.card-a).choose b := by
  let L := (R \ P).powersetCard b
  have e : L.image (P ∪ ·) = (R.powersetCard (a+b)).filter (P ⊆ ·) := by
    ext B
    simp only [L,mem_image,mem_filter,mem_powersetCard]
    constructor
    · rintro ⟨C,⟨cs,cc⟩,rfl⟩
      have hd : Disjoint P C := disjoint_left.mpr fun i hi hi' => (mem_sdiff.mp (cs hi')).2 hi
      exact ⟨⟨union_subset hp (cs.trans sdiff_subset),by rw [card_union_of_disjoint hd,hc,cc]⟩,subset_union_left⟩
    · rintro ⟨⟨bs,bc⟩,pb⟩
      exact ⟨B \ P,⟨by grind,by rw [card_sdiff_of_subset pb]; omega⟩,union_sdiff_of_subset pb⟩
  have inj : Set.InjOn (P ∪ ·) ↑L := by
    intro A ha B hb eq
    have sa : A ⊆ R \ P := (mem_powersetCard.mp ha).1
    have sb : B ⊆ R \ P := (mem_powersetCard.mp hb).1
    dsimp at eq
    ext x
    have eqx : x ∈ P ∪ A ↔ x ∈ P ∪ B := by rw [eq]
    grind
  rw [← e,card_image_of_injOn inj]
  unfold L
  rw [card_powersetCard,card_sdiff_of_subset hp,hc]

lemma many_extensions {R : Pt} {F : Family} {a b : ℕ}
    (h : ∀ A ∈ F, A ⊆ R ∧ A.card = a)
    (bad : Family) (exclude : ∀ A ∈ F, ∀ B ∈ R.powersetCard (a+b), A ⊆ B → B ∈ bad)
    (size : ∀ B ∈ bad, B.card ≤ a+b) :
    F.card * (R.card-a).choose b ≤ bad.card * 2^(a+b) := by
  let f := fun A : Pt => (R.powersetCard (a+b)).filter (A ⊆ ·)
  have hl : F.card * (R.card-a).choose b = ∑ A ∈ F, (f A).card := by
    rw [← sum_congr (s₁ := F) (f := fun _ => (R.card-a).choose b) (g := fun A => (f A).card)
      rfl (fun A ha => (extensions (h A ha).1 (h A ha).2).symm)]
    simp
  rw [hl]
  refine total_le F bad f _ (fun A ha B hb => exclude A ha B (mem_filter.mp hb).1 (mem_filter.mp hb).2) ?_
  intro B hb
  have sub : (F.filter fun A => B ∈ f A) ⊆ B.powerset := fun A ha =>
    mem_powerset.mpr (mem_filter.mp (mem_filter.mp ha).2).2
  exact (card_le_card sub).trans (by rw [card_powerset]; exact Nat.pow_le_pow_right (by decide) (size B hb))

noncomputable def extBad (F : Family) (R B : Pt) :=
  R.filter fun x => x ∉ B ∧ insert x B ∈ F

lemma total_ext (F : Family) (R : Pt) (I : Family) (r : ℕ)
    (h : ∀ B ∈ I, B.card = r) :
    ∑ B ∈ I, (extBad F R B).card ≤ F.card * 2^(r+1) := by
  let f := fun B : Pt => (extBad F R B).image (fun x => insert x B)
  have eq : ∀ B ∈ I, (extBad F R B).card = (f B).card := by
    intro B _
    symm
    apply card_image_of_injOn
    intro i hi j hj e
    have hn := (mem_filter.mp hi).2.1
    dsimp at e
    have hh : i ∈ insert j B := by rw [← e]; simp
    simpa [hn] using hh
  rw [sum_congr rfl eq]
  apply total_le
  · intro B _ A ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact (mem_filter.mp hx).2.2
  · intro A _
    let G := I.filter fun B => A ∈ f B
    have sub : G ⊆ A.powerset := by
      intro B hb
      obtain ⟨x,_,rfl⟩ := mem_image.mp (mem_filter.mp hb).2
      exact mem_powerset.mpr (subset_insert _ _)
    by_cases hg : G.Nonempty
    · obtain ⟨B,hb⟩ := hg
      obtain ⟨x,hx,rfl⟩ := mem_image.mp (mem_filter.mp hb).2
      apply (card_le_card sub).trans
      rw [card_powerset,card_insert_of_notMem (mem_filter.mp hx).2.1,h B (mem_filter.mp hb).1]
    · change G.card ≤ _
      rw [not_nonempty_iff_eq_empty.mp hg,card_empty]
      exact Nat.zero_le _
end Panurge
