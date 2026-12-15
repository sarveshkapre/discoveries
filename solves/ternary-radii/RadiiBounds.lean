import Passes
import Threshold
import Bounded
import ThreeRows
namespace Ternary.Quad.Radii
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

variable {P : Plan} {J : Type} [Fintype J] {p q : Point J} {u : Rows J}
variable {k d : ℕ} {b h : ℚ}

lemma drift (hf : Frame P u p q d b h) (x : Index P) (c : Color) :
    |massAt u q (row P x) c - massAt u p (row P x) c| ≤ price P x := by
  have g := hf.bounds (x,c)
  simp only [err,base,meters,scale_stat,← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr (price_pos P x))] at g
  simpa only [massAt,mul_one] using (inv_mul_le_iff₀ (price_pos P x)).mp g

lemma near_bound (hs : Stage u 400 p) (hf : Frame P u p q d b h)
    (i : ℕ) (lo : P.s < i) (hi : i ≤ P.B) (c : Color) :
    |massAt u q i c - avg J| ≤ (i:ℚ)-P.a := by
  have := P.maxB
  have := P.near
  have g := drift hf (.inl ⟨i-(P.s+1),by omega⟩) c
  simp only [row,price,Sum.elim_inl,show P.s+1+(i-(P.s+1))=i by omega,
    show P.s-P.a+(i-(P.s+1))+1=i-P.a by omega] at g
  rw [hs.exactRows i (by omega) (by omega) c,Nat.cast_sub (by omega : P.a ≤ i)] at g
  exact g

lemma far_bound (hs : Stage u 400 p) (hf : Frame P u p q d b h)
    (i : ℕ) (lo : P.B < i) (hi : i ≤ 3379) (c : Color) :
    |massAt u q i c - avg J| ≤ (i:ℚ)-P.c := by
  have := P.mid
  have := P.far
  by_cases small : i ≤ 400
  · have g := drift hf (.inr (.inl ⟨i-(P.B+1),by omega⟩)) c
    simp only [row,price,Sum.elim_inr,Sum.elim_inl,show P.B+1+(i-(P.B+1))=i by omega,
      show P.B-P.c+(i-(P.B+1))+1=i-P.c by omega] at g
    rw [hs.exactRows i (by omega) small c,Nat.cast_sub (by omega : P.c ≤ i)] at g
    exact g
  · have g := drift hf (.inr (.inr ⟨i-401,by omega⟩)) c
    simp only [row,price,Sum.elim_inr,show 401+(i-401)=i by omega,
      show 800-3*P.c+(i-401)+1=i+400-3*P.c by omega] at g
    rw [Nat.cast_sub (by omega : 3*P.c ≤ i+400)] at g
    have e := hs.nearRows i (by omega) (by omega) c
    push_cast at g e
    linarith [abs_sub_le (massAt u q i c) (massAt u p i c) (avg J)]

lemma shift_word (hJ : Fintype.card J = 3*k+1) (hq : Valid q)
    (w : J → Color) (i : ℕ) (c : Color) (t : ℚ)
    (hd : |massAt u q i c - avg J| ≤ (i:ℚ)-t)
    (hw : stat (loss q) (test w) < t + 1/3) :
    |(countAt u w i c : ℚ) - avg J| < (i : ℚ) := by
  have hc : avg J = center k := by
    unfold avg center
    rw [hJ]
    push_cast
    ring
  have he := distance hq (test_valid w) (query u i c)
  change |massAt u (test w) i c - massAt u q i c| ≤ _ at he
  rw [hc]
  apply Threshold.strict_gap
  rw [←hc,←count_id]
  linarith [abs_sub_le (massAt u (test w) i c) (massAt u q i c) (avg J)]

lemma attached_cost (R : J → Prop) (v : {j // R j} → Color) (z : {j // ¬R j} → Color)
    (hz : restrictTo q (fun j => ¬R j) = test z) :
    stat (loss q) (test (attachWords R v z)) = stat (loss (restrictTo q R)) (test v) := by
  rw [stat_comm,stat_test,stat_comm (loss (restrictTo q R)),stat_test,
    ← Fintype.sum_subtype_add_sum_subtype R (fun j => loss q j (attachWords R v z j))]
  have h1 (j : {j // ¬R j}) : q j.val (z j) = 1 := by
    change restrictTo q (fun j => ¬R j) j (z j) = 1
    rw [hz]
    simp [test]
  have h2 (j : {j // ¬R j}) : loss q j.val (attachWords R v z j.val) = 0 := by
    simp [loss,attachWords,j.property,h1 j]
  simp only [h2,sum_const_zero,add_zero]
  apply sum_congr rfl
  intro j _
  simp [loss,restrictTo,attachWords,j.property]

#print axioms shift_word
#print axioms attached_cost

end
end Ternary.Quad.Radii
