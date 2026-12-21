import Density
open Finset
namespace Panurge.Scene
variable {r u v : ℕ} (S : Scene r u v) {R B P X A : Pt} {p : ℕ}

def volume (r p : ℕ) := 2 * p * p^r * K r * 2^(r+1)

lemma select_base (hp : S.n ≤ p*P.card) (big : p*(2*(r+(v+1))+1) ≤ S.n)
    (dense : volume r p * (S.flaws R).card < S.n * S.n^r) :
    ∃ B ⊆ P, B.card = r ∧
      2*p*(extBad (S.flaws R) P B).card < S.n ∧
      v+1 < ((P \ B).filter fun x => insert x B ∉ S.flaws R).card := by
  have pos : 0 < p := Nat.pos_of_ne_zero (by intro he; rw [he,zero_mul] at hp; have := S.pos; omega)
  have hlarge := Nat.le_of_mul_le_mul_left (big.trans hp) pos
  have hh : ∃ B ∈ P.powersetCard r, 2*p*(extBad (S.flaws R) P B).card < S.n := by
    by_contra! bad
    let I := P.powersetCard r
    have s := total_ext (S.flaws R) P I r (fun B hb => (mem_powersetCard.mp hb).2)
    have hsum := sum_le_sum bad
    rw [← mul_sum] at hsum
    simp only [sum_const,card_powersetCard] at hsum
    have h : S.n * P.card.choose r ≤ 2*p*((S.flaws R).card * 2^(r+1)) := by
      apply le_trans _ (Nat.mul_le_mul_left _ s)
      simpa [mul_comm S.n] using hsum
    have hpow := (Nat.pow_le_pow_left hp r).trans (by
      rw [mul_pow]
      exact Nat.mul_le_mul_left _ (bin_lower (m := P.card) (r := r) (n := P.card) (by omega) (by omega)) :
      (p*P.card)^r ≤ p^r*(K r*P.card.choose r))
    apply dense.not_ge
    calc
      _ ≤ _ := Nat.mul_le_mul_left S.n hpow
      _ = p^r*K r*(S.n*P.card.choose r) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h
      _ = _ := by unfold volume; ring
  obtain ⟨B,hb,h⟩ := hh
  obtain ⟨bp,hc⟩ := mem_powersetCard.mp hb
  refine ⟨B,bp,hc,h,?_⟩
  rw [mul_comm 2 p,mul_assoc] at h
  have := Nat.lt_of_mul_lt_mul_left (h.trans_le hp)
  have := ext_partition (S.flaws R) P B
  omega

lemma face (ha : A ⊆ R) (hc : A.card = r+1) (good : A ∉ S.flaws R)
    (h : B ⊆ A) (c : B.card = r) : S.cost R B ≤ v := by
  by_contra! high
  have rich : B ∈ S.rich R := mem_filter.mpr ⟨mem_powersetCard.mpr ⟨h.trans ha,c⟩,high⟩
  obtain ⟨x,xa,xb⟩ := exists_mem_notMem_of_card_lt_card (show B.card < A.card by omega)
  have e : insert x B = A := eq_of_subset_of_card_le (insert_subset xa h)
    (by rw [card_insert_of_notMem xb,c,hc])
  exact good (mem_union_right _ (mem_biUnion.mpr ⟨B,rich,mem_image.mpr ⟨x,ha xa,e⟩⟩))

lemma full {T : Pt} (hc : B.card = r) (br : B ⊆ R) (ht : v+1 < T.card)
    (good : ∀ x ∈ T, x ∈ R ∧ x ∉ B ∧ insert x B ∉ S.flaws R) :
    (S.halo B (S.U \ R)).card = v ∧ ∃ x ∈ T, S.halo B (S.U \ R) ⊆ S.cl (insert x B) := by
  apply S.fan hc ht
  · intro x hx
    obtain ⟨xr,xb,go⟩ := good x hx
    have sz : (insert x B).card = r+1 := by rw [card_insert_of_notMem xb,hc]
    obtain ⟨ha,sub⟩ := S.fault_mem (insert_subset xr br) sz (fun h => go (mem_union_left _ h))
    exact ⟨xb,ha,S.outside ha sz hc (subset_insert _ _) sub⟩
  · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < T.card by omega)
    obtain ⟨xr,xb,go⟩ := good x hx
    exact S.face (insert_subset xr br) (by rw [card_insert_of_notMem xb,hc]) go (subset_insert _ _) hc

lemma every (pr : P ⊆ R) (hp : S.n ≤ p*P.card) (big : p*(2*(r+(v+1))+1) ≤ S.n)
    (dense : volume r p * (S.flaws R).card < S.n * S.n^r) :
    ∃ B ⊆ P, (S.halo B (S.U \ R)).card = v := by
  obtain ⟨B,bp,c,_,ht⟩ := S.select_base hp big dense
  exact ⟨B,bp,(S.full c (bp.trans pr) ht (fun _ hx =>
    ⟨pr (mem_sdiff.mp (mem_filter.mp hx).1).1,(mem_sdiff.mp (mem_filter.mp hx).1).2,
      (mem_filter.mp hx).2⟩)).1⟩

lemma transfer (hr : 1 ≤ r) (br : B ⊆ R) (c : B.card = r)
    (e : X = S.halo B (S.U \ R)) (sz : X.card = v)
    {x : ℕ} (xr : x ∈ R) (xb : x ∉ B) (go : insert x B ∉ S.flaws R)
    (inside : X ⊆ S.cl (insert x B)) : S.halo {x} (S.U \ R) ⊆ X := by
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < B.card by omega)
  let A := insert x B
  let C := A.erase y
  have ar : A ⊆ R := insert_subset xr br
  have ca : C ⊆ A := erase_subset _ _
  have ac : A.card = r+1 := by unfold A; rw [card_insert_of_notMem xb,c]
  have cc : C.card = r := by unfold C; rw [card_erase_of_mem (mem_insert_of_mem hy : y ∈ A),ac]; omega
  have hle : (S.halo C (S.U \ R)).card ≤ v := S.face ar ac go ca cc
  obtain ⟨ha,sub⟩ := S.fault_mem ar ac (fun h => go (mem_union_left _ h))
  have hx : X ⊆ S.halo C (S.U \ R) := by
    intro z hz
    have out := S.outside ha ac cc ca sub (inside hz)
    have zr := (mem_sdiff.mp (mem_filter.mp (show z ∈ S.halo B (S.U \ R) by rw [← e]; exact hz)).1).2
    exact (mem_union.mp out).resolve_left fun h => zr (ar h)
  have he := eq_of_subset_of_card_le hx (hle.trans sz.ge)
  rw [he]
  intro z hz
  obtain ⟨out,i,hi,h⟩ := mem_filter.mp hz
  have xy : x ≠ y := by grind
  exact mem_filter.mpr ⟨out,i,by simp [C,A,mem_singleton.mp hi,xy],h⟩
end Panurge.Scene
