import Gather
open Finset
namespace Panurge.Scene
variable {r u v : ℕ} (S : Scene r u v)

def scale (r v : ℕ) := 2*D2 r v*(v+4)+4
def mult (r v p : ℕ) := 2*volume r p*(v*r) + p
def cutoff (r v p : ℕ) := mult r v p * (v*(r+1)*C r*2)
def start (r v : ℕ) :=
  let p := scale r v
  let b := cutoff r v p
  2*volume r p*(F1 r v b + v*r)+1 + 4*(r+(v+1)) +
    p*(2*(r+(v+1))+1) + D3 r v + 2*v

lemma high (hr : 1 ≤ r) (p : ℕ) :
    mult r v p * (S.n-(S.light (cutoff r v p)).card) ≤ S.n := by
  let c := v*(r+1)*C r*2
  have hc : 0 < c := by
    have := S.positive
    unfold c C K
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos this (Nat.succ_pos _))
      (Nat.mul_pos (Nat.two_pow_pos _) (Nat.mul_pos (pow_pos (Nat.succ_pos _) _)
        (Nat.factorial_pos _)))) (by decide)
  have g := S.heavy_count hr (cutoff r v p)
  apply Nat.le_of_mul_le_mul_left _ hc
  unfold c
  rw [← mul_assoc,mul_comm (v*(r+1)*C r*2),mul_right_comm (v*(r+1)*C r) 2]
  exact g

lemma no_large (r2 : 2 ≤ r) (big : start r v ≤ S.k) : False := by
  let p := scale r v
  let b := cutoff r v p
  let R := S.light b
  have ru : R ⊆ S.U := filter_subset _ _
  have le : R.card ≤ S.n := card_le_card ru
  have room : S.n = S.k+(r+1)+v := S.room
  change 2*volume r p*(F1 r v b + v*r)+1 + 4*(r+(v+1)) +
    p*(2*(r+(v+1))+1) + D3 r v + 2*v ≤ S.k at big
  have h := S.high (by omega) p
  change (2*volume r p*(v*r)+p)*(S.n-R.card) ≤ S.n at h
  rw [add_mul] at h
  have p4 : 4 ≤ p := Nat.le_add_left _ _
  have heavy : p*(S.n-R.card) ≤ S.n := by omega
  have four := (Nat.mul_le_mul_right (S.n-R.card) p4).trans heavy
  have sz : 2*S.n ≤ 4*(R.card-(r+(v+1))) := by omega
  have hp : S.n ≤ p*R.card := by
    have := Nat.mul_le_mul_right R.card p4
    omega
  have dense : volume r p * (S.flaws R).card < S.n * S.n^r := by
    have g : volume r p*(F1 r v b+v*r*(S.n-R.card+1)) < S.n := by
      have eq : 2*(volume r p*(F1 r v b+v*r*(S.n-R.card+1))) =
          2*volume r p*(F1 r v b+v*r)+2*volume r p*(v*r)*(S.n-R.card) := by ring
      omega
    apply lt_of_le_of_lt (Nat.mul_le_mul_left _ (S.flaw_bound (by omega) b sz))
    rw [← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right g (pow_pos S.pos _)
  have enough : p*(2*(r+(v+1))+1) ≤ S.n := by omega
  obtain ⟨X,xu,xc,hx⟩ := S.collect (by omega) ru hp heavy enough dense
  let T := S.U \ X
  have tc : T.card = S.k+(r+1) := by
    unfold T
    rw [card_sdiff_of_subset xu,xc,S.room]
    omega
  apply S.rounding tc sdiff_subset r2 _ (by omega)
  have np : p ≤ S.n := le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) enough
  have hmul : p*((S.link T).card+1) ≤ (v+4)*S.n := by
    change p*(S.link T).card ≤ _ at hx
    rw [mul_add,mul_one,show v+4 = v+3+1 by omega,add_mul,one_mul]
    omega
  have step : 2*D2 r v*(v+4) ≤ p := Nat.le_add_right _ _
  have cmp := (Nat.mul_le_mul_right ((S.link T).card+1) step).trans hmul
  have fin : 2*(D2 r v*((S.link T).card+1)) ≤ S.n := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos (v+3))
    exact (le_of_eq (by ring : (v+4)*(2*(D2 r v*((S.link T).card+1))) =
      2*D2 r v*(v+4)*((S.link T).card+1))).trans cmp
  omega

end Panurge.Scene
