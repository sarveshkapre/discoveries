module

public import ProblemData
public import Mathlib

@[expose] public section

/- The ball-size bound comes from @ZedingZhang, Left to Solve #9141. The slice and affine bounds are extracted from Sarvesh Kapre’s #189954, with the other cases omitted. -/

namespace OMA.R_oeis_a004044_R2

lemma ball_bound {n : ℕ} (c : Fin n → Fin 3) :
    (Finset.univ.filter (fun x => hammingDist x c ≤ 1)).card ≤ 1+2*n := by
  classical
  let sides (i : Fin n) := (Finset.univ.erase (c i)).image (Function.update c i)
  let near := Finset.univ.biUnion sides
  have incl : Finset.univ.filter (fun x => hammingDist x c ≤ 1) ⊆ insert c near := by
    intro x hx
    by_cases he : x=c
    · simp [he]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp he
    have hdist := (Finset.mem_filter.mp hx).2
    have hone := Finset.card_le_one.mp hdist
    apply Finset.mem_insert_of_mem
    apply Finset.mem_biUnion.mpr
    refine ⟨i,Finset.mem_univ _,Finset.mem_image.mpr ⟨x i,by simp [hi],?_⟩⟩
    funext j
    by_cases hji : j=i
    · simp [hji]
    · rw [Function.update_of_ne hji]
      by_contra hd
      exact hji (hone j (by simp [Ne.symm hd]) i (by simp [hi]))
  have hlocal (i : Fin n) : (sides i).card ≤ 2 := by
    have h := Finset.card_image_le (f := Function.update c i) (s := Finset.univ.erase (c i))
    simpa [sides] using h
  have hnear : near.card ≤ 2*n := calc
    _ ≤ ∑ i : Fin n, (sides i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin n, (2 : ℕ) := Finset.sum_le_sum (fun i _ => hlocal i)
    _ = 2*n := by simp [mul_comm]
  have := (Finset.card_le_card incl).trans (Finset.card_insert_le c near)
  omega

/-- Slicing a translated sumset along any surjective homomorphism. If all
centers have the same image, the smallest error fiber controls the cover. -/
theorem surjective_slice {G B : Type*} [AddCommGroup G] [Fintype G]
    [AddCommGroup B] [Fintype B] (f : G →+ B) (hf : Function.Surjective f)
    (C E : Finset G) (a : B) (same : ∀ c ∈ C, f c = a)
    (covers : ∀ x, ∃ c ∈ C, ∃ e ∈ E, c + e = x)
    {D : ℕ} (small : E.card < Fintype.card B * (D+1)) :
    Fintype.card G ≤ Fintype.card B * (C.card*D) := by
  classical
  obtain ⟨b, _, hb⟩ := Finset.exists_card_fiber_lt_of_card_lt_mul
    (f := f) (t := Finset.univ) (s := E) (by simpa using small)
  let F (j : B) := (Finset.univ : Finset G).filter (fun x => f x = j)
  let Eb := E.filter (fun x => f x = b)
  have he : Eb.card ≤ D := by dsimp only [Eb]; omega
  have hcontains : F (a+b) ⊆ (C ×ˢ Eb).image (fun z => z.1 + z.2) := by
    intro x hx
    obtain ⟨c,hc,e,he',rfl⟩ := covers x
    have h := (Finset.mem_filter.mp hx).2
    rw [map_add, same c hc] at h
    exact Finset.mem_image.mpr ⟨(c, e), Finset.mem_product.mpr
      ⟨hc, Finset.mem_filter.mpr ⟨he', add_left_cancel h⟩⟩, rfl⟩
  have hsize : (F (a+b)).card ≤ C.card*D := calc
    _ ≤ _ := Finset.card_le_card hcontains
    _ ≤ (C ×ˢ Eb).card := Finset.card_image_le
    _ = C.card*Eb.card := Finset.card_product _ _
    _ ≤ _ := Nat.mul_le_mul_left _ he
  have uniform (u v : B) : (F u).card = (F v).card := by
    have eq := Nat.card_congr (AddMonoidHom.fiberEquivOfSurjective hf u v)
    simpa [F, Set.preimage, Nat.card_eq_fintype_card, Fintype.card_subtype] using eq
  calc
    Fintype.card G = ∑ y : B, (F y).card := by
      simpa [F] using Finset.card_eq_sum_card_fiberwise
        (f := f) (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    _ ≤ ∑ _y : B, (C.card*D) := Finset.sum_le_sum (fun y _ => (uniform y (a+b)).le.trans hsize)
    _ = _ := by simp

/-- For the conjectured lengths, a covering code contained in any proper affine
hyperplane already satisfies the target lower bound. -/
theorem affine_lower {s n : ℕ} (hlen : 2*n = 3^(s+1)+1) (hsn : s+1 ≤ n)
    (C : Finset (Fin n → ZMod 3)) (cover : ∀ x, ∃ c ∈ C, hammingDist x c ≤ 1)
    (f : (Fin n → ZMod 3) →+ ZMod 3) (hf : Function.Surjective f)
    (a : ZMod 3) (same : ∀ c ∈ C, f c = a) : 3^(n-(s+1)) ≤ C.card := by
  classical
  let E := Finset.univ.filter (fun x : Fin n → ZMod 3 => hammingDist x 0 ≤ 1)
  have cap : E.card < Fintype.card (ZMod 3)*(3^s+1) := by
    have h := ball_bound (0 : Fin n → ZMod 3)
    change E.card ≤ 1+2*n at h
    rw [ZMod.card]
    rw [pow_succ] at hlen
    omega
  have hc (x : Fin n → ZMod 3) : ∃ c ∈ C, ∃ e ∈ E, c+e=x := by
    obtain ⟨c,hc,hd⟩ := cover x
    refine ⟨c,hc,x-c,Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by abel⟩
    simpa [hammingDist, Pi.sub_apply, sub_eq_zero] using hd
  have bound := surjective_slice f hf C E a same hc cap
  simp only [Fintype.card_pi, Fintype.card_fin, ZMod.card, Finset.prod_const,
    Finset.card_univ] at bound
  have hmul : 3^(n-(s+1))*3^(s+1) ≤ C.card*3^(s+1) := calc
    _ = 3^n := by rw [← pow_add, Nat.sub_add_cancel hsn]
    _ ≤ 3*(C.card*3^s) := bound
    _ = _ := by rw [pow_succ]; ring
  exact Nat.le_of_mul_le_mul_right hmul (by positivity)

end OMA.R_oeis_a004044_R2
