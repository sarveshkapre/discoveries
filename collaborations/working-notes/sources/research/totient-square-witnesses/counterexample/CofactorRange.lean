import Cofactor
namespace TotientCounterexample.CofactorRange
set_option maxRecDepth 20000
set_option maxHeartbeats 0
def residue (a e m : ℕ) : ℕ :=
  if e = 0 then 1 % m
  else
    let half := residue a (e / 2) m
    (half * half * (if e % 2 = 0 then 1 else a)) % m
termination_by e
decreasing_by omega

theorem residue_correct (a e m : ℕ) : residue a e m = a ^ e % m := by
  by_cases he : e = 0
  · subst e
    rw [residue, if_pos rfl, pow_zero]
  rw [residue, if_neg he, residue_correct a (e / 2) m]
  have hsplit : e / 2 + e / 2 + e % 2 = e := by omega
  have hpower : a ^ e = a ^ (e / 2) * a ^ (e / 2) * a ^ (e % 2) := by
    rw [← pow_add, ← pow_add, hsplit]
  rw [hpower]
  have hbit : e % 2 = 0 ∨ e % 2 = 1 := by omega
  have hfactor : (if e % 2 = 0 then 1 else a) = a ^ (e % 2) := by
    rcases hbit with h | h <;> simp [h]
  rw [hfactor]
  exact ((Nat.mod_modEq (a ^ (e / 2)) m).mul (Nat.mod_modEq (a ^ (e / 2)) m)).mul
    (Nat.ModEq.refl _)
termination_by e
decreasing_by omega

theorem mem_factors_of_prime_dvd_prod {q : ℕ} (hq : q.Prime) (factors : List ℕ)
    (hprime : ∀ r ∈ factors, Nat.Prime r) (hd : q ∣ factors.prod) : q ∈ factors := by
  induction factors with
  | nil => exact (hq.not_dvd_one hd).elim
  | cons r rest ih =>
    rw [List.prod_cons, hq.dvd_mul] at hd
    rcases hd with hd | hd
    · have hr := hprime r List.mem_cons_self
      have h := (Nat.dvd_prime hr).1 hd
      exact List.mem_cons.mpr (Or.inl (h.resolve_left hq.ne_one))
    · exact List.mem_cons.mpr (Or.inr (ih (fun s hs => hprime s (List.mem_cons_of_mem _ hs)) hd))

theorem prime_of_lucas_residues (p a : ℕ) (factors : List ℕ)
    (hprod : factors.prod = p - 1)
    (hprime : ∀ r ∈ factors, Nat.Prime r)
    (hone : residue a (p - 1) p = 1 % p)
    (hproper : ∀ r ∈ factors, residue a ((p - 1) / r) p ≠ 1 % p) : p.Prime := by
  apply lucas_primality p (a : ZMod p)
  · have hcast : ((1 : ℕ) : ZMod p) = 1 := Nat.cast_one
    rw [← hcast, ← Nat.cast_pow, ZMod.natCast_eq_natCast_iff]
    exact (residue_correct a (p - 1) p).symm.trans hone
  · intro q hq hd heq
    rw [← hprod] at hd
    have hmem := mem_factors_of_prime_dvd_prod hq factors hprime hd
    have hcast : ((1 : ℕ) : ZMod p) = 1 := Nat.cast_one
    rw [← hcast, ← Nat.cast_pow, ZMod.natCast_eq_natCast_iff] at heq
    exact hproper q hmem ((residue_correct a ((p - 1) / q) p).trans heq)


private theorem certP2 : Nat.Prime 2 := by norm_num
private theorem certP5 : Nat.Prime 5 := by norm_num
private theorem certP13 : Nat.Prime 13 := by norm_num
private theorem certP3 : Nat.Prime 3 := by norm_num
private theorem certP41 : Nat.Prime 41 := by norm_num
private theorem certP151507 : Nat.Prime 151507 := by norm_num
private theorem certP223624333 : Nat.Prime 223624333 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 3, 41, 151507]
  · decide
  · simp [certP2, certP3, certP41, certP151507]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP290711632901 : Nat.Prime 290711632901 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 5, 13, 223624333]
  · decide
  · simp [certP2, certP5, certP13, certP223624333]
  · decide +kernel
  · simp <;> decide +kernel
private theorem cofactor1 : ∀ q : ℕ, q.Prime → ¬q ∣ 1 → ¬(1*q+N ∣ (1*q).totient^2+N.totient^2) := by
  apply exclude_cofactor 1 1 [(290711632901, 1)] [89] (by decide) (by decide +kernel)
  · simp [certP290711632901]
  · decide +kernel
  · decide +kernel
private theorem certP53 : Nat.Prime 53 := by norm_num
private theorem certP113 : Nat.Prime 113 := by norm_num
private theorem certP970817 : Nat.Prime 970817 := by norm_num
private theorem cofactor2 : ∀ q : ℕ, q.Prime → ¬q ∣ 2 → ¬(2*q+N ∣ (2*q).totient^2+N.totient^2) := by
  apply exclude_cofactor 2 1 [(2, 4), (5, 1), (53, 1), (113, 1), (970817, 1)] [3, 7, 37, 47, 67] (by decide) (by decide +kernel)
  · simp [certP2, certP5, certP53, certP113, certP970817]
  · decide +kernel
  · decide +kernel
private theorem certP37889 : Nat.Prime 37889 := by norm_num
private theorem certP959093 : Nat.Prime 959093 := by norm_num
private theorem cofactor3 : ∀ q : ℕ, q.Prime → ¬q ∣ 3 → ¬(3*q+N ∣ (3*q).totient^2+N.totient^2) := by
  apply exclude_cofactor 3 2 [(2, 3), (5, 1), (37889, 1), (959093, 1)] [2, 7] (by decide) (by decide +kernel)
  · simp [certP2, certP5, certP37889, certP959093]
  · decide +kernel
  · decide +kernel
private theorem certP857 : Nat.Prime 857 := by norm_num
private theorem certP23557 : Nat.Prime 23557 := by norm_num
private theorem certP2261473 : Nat.Prime 2261473 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 2, 2, 3, 23557]
  · decide
  · simp [certP2, certP3, certP23557]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP135688381 : Nat.Prime 135688381 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 5, 2261473]
  · decide
  · simp [certP2, certP3, certP5, certP2261473]
  · decide +kernel
  · simp <;> decide +kernel
private theorem cofactor4 : ∀ q : ℕ, q.Prime → ¬q ∣ 4 → ¬(4*q+N ∣ (4*q).totient^2+N.totient^2) := by
  apply exclude_cofactor 4 2 [(2, 4), (857, 1), (135688381, 1)] [3, 613] (by decide) (by decide +kernel)
  · simp [certP2, certP857, certP135688381]
  · decide +kernel
  · decide +kernel
private theorem certP13649 : Nat.Prime 13649 := by norm_num
private theorem certP7 : Nat.Prime 7 := by norm_num
private theorem certP135403 : Nat.Prime 135403 := by norm_num
private theorem certP94782101 : Nat.Prime 94782101 := by
  apply prime_of_lucas_residues _ 10 [2, 2, 5, 5, 7, 135403]
  · decide
  · simp [certP2, certP5, certP7, certP135403]
  · decide +kernel
  · simp <;> decide +kernel
private theorem cofactor5 : ∀ q : ℕ, q.Prime → ¬q ∣ 5 → ¬(5*q+N ∣ (5*q).totient^2+N.totient^2) := by
  apply exclude_cofactor 5 4 [(2, 2), (13649, 1), (94782101, 1)] [2, 3] (by decide) (by decide +kernel)
  · simp [certP2, certP13649, certP94782101]
  · decide +kernel
  · decide +kernel
private theorem certP89 : Nat.Prime 89 := by norm_num
private theorem certP11 : Nat.Prime 11 := by norm_num
private theorem certP17 : Nat.Prime 17 := by norm_num
private theorem certP4463 : Nat.Prime 4463 := by norm_num
private theorem certP1669163 : Nat.Prime 1669163 := by
  apply prime_of_lucas_residues _ 2 [2, 11, 17, 4463]
  · decide
  · simp [certP2, certP11, certP17, certP4463]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP40059913 : Nat.Prime 40059913 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 1669163]
  · decide
  · simp [certP2, certP3, certP1669163]
  · decide +kernel
  · simp <;> decide +kernel
private theorem cofactor6 : ∀ q : ℕ, q.Prime → ¬q ∣ 6 → ¬(6*q+N ∣ (6*q).totient^2+N.totient^2) := by
  apply exclude_cofactor 6 2 [(2, 4), (53, 1), (89, 1), (40059913, 1)] [2, 3] (by decide) (by decide +kernel)
  · simp [certP2, certP53, certP89, certP40059913]
  · decide +kernel
  · decide +kernel
private theorem certP37 : Nat.Prime 37 := by norm_num
private theorem certP491 : Nat.Prime 491 := by norm_num
private theorem certP9810181 : Nat.Prime 9810181 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 3, 3, 5, 37, 491]
  · decide
  · simp [certP2, certP3, certP5, certP37, certP491]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP28597 : Nat.Prime 28597 := by norm_num
private theorem cofactor7 : ∀ q : ℕ, q.Prime → ¬q ∣ 7 → ¬(7*q+N ∣ (7*q).totient^2+N.totient^2) := by
  apply exclude_cofactor 7 6 [(2, 3), (5, 1), (9810181, 1), (28597, 1)] [2, 3] (by decide) (by decide +kernel)
  · simp [certP2, certP5, certP9810181, certP28597]
  · decide +kernel
  · decide +kernel
private theorem certP525769 : Nat.Prime 525769 := by norm_num
private theorem certP221173 : Nat.Prime 221173 := by norm_num
private theorem cofactor8 : ∀ q : ℕ, q.Prime → ¬q ∣ 8 → ¬(8*q+N ∣ (8*q).totient^2+N.totient^2) := by
  apply exclude_cofactor 8 4 [(2, 6), (525769, 1), (221173, 1)] [] (by decide) (by decide +kernel)
  · simp [certP2, certP525769, certP221173]
  · decide +kernel
  · decide +kernel
private theorem certP1297 : Nat.Prime 1297 := by norm_num
private theorem certP19073 : Nat.Prime 19073 := by norm_num
private theorem cofactor9 : ∀ q : ℕ, q.Prime → ¬q ∣ 9 → ¬(9*q+N ∣ (9*q).totient^2+N.totient^2) := by
  apply exclude_cofactor 9 6 [(2, 3), (3, 2), (5, 1), (13, 1), (113, 1), (1297, 1), (19073, 1)] [2, 7] (by decide) (by decide +kernel)
  · simp [certP2, certP3, certP5, certP13, certP113, certP1297, certP19073]
  · decide +kernel
  · decide +kernel
private theorem certP757 : Nat.Prime 757 := by norm_num
private theorem certP158341 : Nat.Prime 158341 := by norm_num
private theorem certP787271453 : Nat.Prime 787271453 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11, 113, 158341]
  · decide
  · simp [certP2, certP11, certP113, certP158341]
  · decide +kernel
  · simp <;> decide +kernel
private theorem cofactor10 : ∀ q : ℕ, q.Prime → ¬q ∣ 10 → ¬(10*q+N ∣ (10*q).totient^2+N.totient^2) := by
  apply exclude_cofactor 10 4 [(2, 4), (757, 1), (787271453, 1)] [11] (by decide) (by decide +kernel)
  · simp [certP2, certP757, certP787271453]
  · decide +kernel
  · decide +kernel
private theorem certP137 : Nat.Prime 137 := by norm_num
private theorem certP3769 : Nat.Prime 3769 := by norm_num
private theorem certP389 : Nat.Prime 389 := by norm_num
private theorem certP1571 : Nat.Prime 1571 := by norm_num
private theorem certP7333429 : Nat.Prime 7333429 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 389, 1571]
  · decide
  · simp [certP2, certP3, certP389, certP1571]
  · decide +kernel
  · simp <;> decide +kernel
private theorem cofactor11 : ∀ q : ℕ, q.Prime → ¬q ∣ 11 → ¬(11*q+N ∣ (11*q).totient^2+N.totient^2) := by
  apply exclude_cofactor 11 10 [(2, 3), (137, 1), (3769, 1), (7333429, 1)] [2] (by decide) (by decide +kernel)
  · simp [certP2, certP137, certP3769, certP7333429]
  · decide +kernel
  · decide +kernel
private theorem certP83 : Nat.Prime 83 := by norm_num
private theorem certP97 : Nat.Prime 97 := by norm_num
private theorem certP8629 : Nat.Prime 8629 := by norm_num
private theorem certP138944159 : Nat.Prime 138944159 := by
  apply prime_of_lucas_residues _ 7 [2, 83, 97, 8629]
  · decide
  · simp [certP2, certP83, certP97, certP8629]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1111553273 : Nat.Prime 1111553273 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 138944159]
  · decide
  · simp [certP2, certP138944159]
  · decide +kernel
  · simp <;> decide +kernel
private theorem cofactor12 : ∀ q : ℕ, q.Prime → ¬q ∣ 12 → ¬(12*q+N ∣ (12*q).totient^2+N.totient^2) := by
  apply exclude_cofactor 12 4 [(2, 7), (5, 1), (17, 1), (1111553273, 1)] [3, 7] (by decide) (by decide +kernel)
  · simp [certP2, certP5, certP17, certP1111553273]
  · decide +kernel
  · decide +kernel
private theorem certP23 : Nat.Prime 23 := by norm_num
private theorem certP181 : Nat.Prime 181 := by norm_num
private theorem certP306763 : Nat.Prime 306763 := by norm_num
private theorem certP32516879 : Nat.Prime 32516879 := by
  apply prime_of_lucas_residues _ 13 [2, 53, 306763]
  · decide
  · simp [certP2, certP53, certP306763]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP2165884276433 : Nat.Prime 2165884276433 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 23, 181, 32516879]
  · decide
  · simp [certP2, certP23, certP181, certP32516879]
  · decide +kernel
  · simp <;> decide +kernel
private theorem cofactor13 : ∀ q : ℕ, q.Prime → ¬q ∣ 13 → ¬(13*q+N ∣ (13*q).totient^2+N.totient^2) := by
  apply exclude_cofactor 13 12 [(2, 2), (5, 1), (2165884276433, 1)] [] (by decide) (by decide +kernel)
  · simp [certP2, certP5, certP2165884276433]
  · decide +kernel
  · decide +kernel
private theorem certP233 : Nat.Prime 233 := by norm_num
private theorem certP679843 : Nat.Prime 679843 := by norm_num
private theorem certP6798431 : Nat.Prime 6798431 := by
  apply prime_of_lucas_residues _ 17 [2, 5, 679843]
  · decide
  · simp [certP2, certP5, certP679843]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP81581173 : Nat.Prime 81581173 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 6798431]
  · decide
  · simp [certP2, certP3, certP6798431]
  · decide +kernel
  · simp <;> decide +kernel
private theorem cofactor14 : ∀ q : ℕ, q.Prime → ¬q ∣ 14 → ¬(14*q+N ∣ (14*q).totient^2+N.totient^2) := by
  apply exclude_cofactor 14 6 [(2, 4), (5, 1), (13, 1), (233, 1), (81581173, 1)] [2, 3] (by decide) (by decide +kernel)
  · simp [certP2, certP5, certP13, certP233, certP81581173]
  · decide +kernel
  · decide +kernel
private theorem certP5279 : Nat.Prime 5279 := by norm_num
private theorem certP604223 : Nat.Prime 604223 := by norm_num
private theorem certP51035091473 : Nat.Prime 51035091473 := by
  apply prime_of_lucas_residues _ 3 [2, 2, 2, 2, 5279, 604223]
  · decide
  · simp [certP2, certP5279, certP604223]
  · decide +kernel
  · simp <;> decide +kernel
private theorem cofactor15 : ∀ q : ℕ, q.Prime → ¬q ∣ 15 → ¬(15*q+N ∣ (15*q).totient^2+N.totient^2) := by
  apply exclude_cofactor 15 8 [(2, 2), (137, 1), (51035091473, 1)] [2] (by decide) (by decide +kernel)
  · simp [certP2, certP137, certP51035091473]
  · decide +kernel
  · decide +kernel
private theorem certP1601 : Nat.Prime 1601 := by norm_num
private theorem certP16141 : Nat.Prime 16141 := by norm_num
private theorem certP72634501 : Nat.Prime 72634501 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 3, 5, 5, 5, 16141]
  · decide
  · simp [certP2, certP3, certP5, certP16141]
  · decide +kernel
  · simp <;> decide +kernel
private theorem cofactor16 : ∀ q : ℕ, q.Prime → ¬q ∣ 16 → ¬(16*q+N ∣ (16*q).totient^2+N.totient^2) := by
  apply exclude_cofactor 16 8 [(2, 8), (1601, 1), (72634501, 1)] [] (by decide) (by decide +kernel)
  · simp [certP2, certP1601, certP72634501]
  · decide +kernel
  · decide +kernel
private theorem certP409 : Nat.Prime 409 := by norm_num
private theorem certP16433 : Nat.Prime 16433 := by norm_num
private theorem certP567949 : Nat.Prime 567949 := by norm_num
private theorem cofactor17 : ∀ q : ℕ, q.Prime → ¬q ∣ 17 → ¬(17*q+N ∣ (17*q).totient^2+N.totient^2) := by
  apply exclude_cofactor 17 16 [(2, 2), (5, 1), (409, 1), (16433, 1), (567949, 1)] [] (by decide) (by decide +kernel)
  · simp [certP2, certP5, certP409, certP16433, certP567949]
  · decide +kernel
  · decide +kernel
private theorem certP1153 : Nat.Prime 1153 := by norm_num
private theorem certP3529 : Nat.Prime 3529 := by norm_num
private theorem certP46441 : Nat.Prime 46441 := by norm_num
private theorem cofactor18 : ∀ q : ℕ, q.Prime → ¬q ∣ 18 → ¬(18*q+N ∣ (18*q).totient^2+N.totient^2) := by
  apply exclude_cofactor 18 6 [(2, 4), (3, 2), (1153, 1), (3529, 1), (46441, 1)] [] (by decide) (by decide +kernel)
  · simp [certP2, certP3, certP1153, certP3529, certP46441]
  · decide +kernel
  · decide +kernel
private theorem certP401 : Nat.Prime 401 := by norm_num
private theorem certP23899 : Nat.Prime 23899 := by norm_num
private theorem certP926417681333 : Nat.Prime 926417681333 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11, 13, 13, 13, 401, 23899]
  · decide
  · simp [certP2, certP11, certP13, certP401, certP23899]
  · decide +kernel
  · simp <;> decide +kernel
private theorem cofactor19 : ∀ q : ℕ, q.Prime → ¬q ∣ 19 → ¬(19*q+N ∣ (19*q).totient^2+N.totient^2) := by
  apply exclude_cofactor 19 18 [(2, 3), (13, 1), (926417681333, 1)] [] (by decide) (by decide +kernel)
  · simp [certP2, certP13, certP926417681333]
  · decide +kernel
  · decide +kernel
private theorem certP77377 : Nat.Prime 77377 := by norm_num
private theorem certP13099 : Nat.Prime 13099 := by norm_num
private theorem certP7702213 : Nat.Prime 7702213 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 3, 7, 7, 13099]
  · decide
  · simp [certP2, certP3, certP7, certP13099]
  · decide +kernel
  · simp <;> decide +kernel
private theorem cofactor20 : ∀ q : ℕ, q.Prime → ¬q ∣ 20 → ¬(20*q+N ∣ (20*q).totient^2+N.totient^2) := by
  apply exclude_cofactor 20 8 [(2, 6), (77377, 1), (7702213, 1)] [] (by decide) (by decide +kernel)
  · simp [certP2, certP77377, certP7702213]
  · decide +kernel
  · decide +kernel
private theorem certP43 : Nat.Prime 43 := by norm_num
private theorem certP31 : Nat.Prime 31 := by norm_num
private theorem certP338531 : Nat.Prime 338531 := by norm_num
private theorem certP20988923 : Nat.Prime 20988923 := by
  apply prime_of_lucas_residues _ 2 [2, 31, 338531]
  · decide
  · simp [certP2, certP31, certP338531]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP1642593113981 : Nat.Prime 1642593113981 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 5, 7, 13, 43, 20988923]
  · decide
  · simp [certP2, certP5, certP7, certP13, certP43, certP20988923]
  · decide +kernel
  · simp <;> decide +kernel
private theorem cofactor21 : ∀ q : ℕ, q.Prime → ¬q ∣ 21 → ¬(21*q+N ∣ (21*q).totient^2+N.totient^2) := by
  apply exclude_cofactor 21 12 [(2, 2), (3, 2), (1642593113981, 1)] [] (by decide) (by decide +kernel)
  · simp [certP2, certP3, certP1642593113981]
  · decide +kernel
  · decide +kernel
private theorem certP29 : Nat.Prime 29 := by norm_num
private theorem certP15173 : Nat.Prime 15173 := by norm_num
private theorem certP23669881 : Nat.Prime 23669881 := by
  apply prime_of_lucas_residues _ 31 [2, 2, 2, 3, 5, 13, 15173]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP15173]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP110775043081 : Nat.Prime 110775043081 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 3, 5, 13, 23669881]
  · decide
  · simp [certP2, certP3, certP5, certP13, certP23669881]
  · decide +kernel
  · simp <;> decide +kernel
private theorem cofactor22 : ∀ q : ℕ, q.Prime → ¬q ∣ 22 → ¬(22*q+N ∣ (22*q).totient^2+N.totient^2) := by
  apply exclude_cofactor 22 10 [(2, 4), (29, 1), (110775043081, 1)] [] (by decide) (by decide +kernel)
  · simp [certP2, certP29, certP110775043081]
  · decide +kernel
  · decide +kernel
private theorem certP61 : Nat.Prime 61 := by norm_num
private theorem certP127 : Nat.Prime 127 := by norm_num
private theorem certP65196721 : Nat.Prime 65196721 := by
  apply prime_of_lucas_residues _ 11 [2, 2, 2, 2, 3, 3, 5, 23, 31, 127]
  · decide
  · simp [certP2, certP3, certP5, certP23, certP31, certP127]
  · decide +kernel
  · simp <;> decide +kernel
private theorem cofactor23 : ∀ q : ℕ, q.Prime → ¬q ∣ 23 → ¬(23*q+N ∣ (23*q).totient^2+N.totient^2) := by
  apply exclude_cofactor 23 22 [(2, 3), (5, 1), (17, 1), (53, 1), (61, 1), (65196721, 1)] [2, 13] (by decide) (by decide +kernel)
  · simp [certP2, certP5, certP17, certP53, certP61, certP65196721]
  · decide +kernel
  · decide +kernel
private theorem certP1433 : Nat.Prime 1433 := by norm_num
private theorem certP137077 : Nat.Prime 137077 := by norm_num
private theorem cofactor24 : ∀ q : ℕ, q.Prime → ¬q ∣ 24 → ¬(24*q+N ∣ (24*q).totient^2+N.totient^2) := by
  apply exclude_cofactor 24 8 [(2, 9), (13, 1), (37, 1), (1433, 1), (137077, 1)] [] (by decide) (by decide +kernel)
  · simp [certP2, certP13, certP37, certP1433, certP137077]
  · decide +kernel
  · decide +kernel
private theorem certP26141 : Nat.Prime 26141 := by norm_num
private theorem certP19 : Nat.Prime 19 := by norm_num
private theorem certP18089 : Nat.Prime 18089 := by norm_num
private theorem certP2062147 : Nat.Prime 2062147 := by
  apply prime_of_lucas_residues _ 2 [2, 3, 19, 18089]
  · decide
  · simp [certP2, certP3, certP19, certP18089]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP49491529 : Nat.Prime 49491529 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 2062147]
  · decide
  · simp [certP2, certP3, certP2062147]
  · decide +kernel
  · simp <;> decide +kernel
private theorem cofactor25 : ∀ q : ℕ, q.Prime → ¬q ∣ 25 → ¬(25*q+N ∣ (25*q).totient^2+N.totient^2) := by
  apply exclude_cofactor 25 20 [(2, 2), (5, 2), (26141, 1), (49491529, 1)] [3] (by decide) (by decide +kernel)
  · simp [certP2, certP5, certP26141, certP49491529]
  · decide +kernel
  · decide +kernel
private theorem certP773 : Nat.Prime 773 := by norm_num
private theorem certP73 : Nat.Prime 73 := by norm_num
private theorem certP226487 : Nat.Prime 226487 := by norm_num
private theorem certP5885944157 : Nat.Prime 5885944157 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 73, 89, 226487]
  · decide
  · simp [certP2, certP73, certP89, certP226487]
  · decide +kernel
  · simp <;> decide +kernel
private theorem cofactor26 : ∀ q : ℕ, q.Prime → ¬q ∣ 26 → ¬(26*q+N ∣ (26*q).totient^2+N.totient^2) := by
  apply exclude_cofactor 26 12 [(2, 4), (773, 1), (5885944157, 1)] [] (by decide) (by decide +kernel)
  · simp [certP2, certP773, certP5885944157]
  · decide +kernel
  · decide +kernel
private theorem certP1193 : Nat.Prime 1193 := by norm_num
private theorem certP204719 : Nat.Prime 204719 := by norm_num
private theorem certP152310937 : Nat.Prime 152310937 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 2, 3, 31, 204719]
  · decide
  · simp [certP2, certP3, certP31, certP204719]
  · decide +kernel
  · simp <;> decide +kernel
private theorem cofactor27 : ∀ q : ℕ, q.Prime → ¬q ∣ 27 → ¬(27*q+N ∣ (27*q).totient^2+N.totient^2) := by
  apply exclude_cofactor 27 18 [(2, 3), (3, 4), (1193, 1), (152310937, 1)] [2] (by decide) (by decide +kernel)
  · simp [certP2, certP3, certP1193, certP152310937]
  · decide +kernel
  · decide +kernel
private theorem certP613 : Nat.Prime 613 := by norm_num
private theorem certP4261 : Nat.Prime 4261 := by norm_num
private theorem certP16796863 : Nat.Prime 16796863 := by
  apply prime_of_lucas_residues _ 3 [2, 3, 3, 3, 73, 4261]
  · decide
  · simp [certP2, certP3, certP73, certP4261]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP201562357 : Nat.Prime 201562357 := by
  apply prime_of_lucas_residues _ 6 [2, 2, 3, 16796863]
  · decide
  · simp [certP2, certP3, certP16796863]
  · decide +kernel
  · simp <;> decide +kernel
private theorem cofactor28 : ∀ q : ℕ, q.Prime → ¬q ∣ 28 → ¬(28*q+N ∣ (28*q).totient^2+N.totient^2) := by
  apply exclude_cofactor 28 12 [(2, 7), (5, 1), (613, 1), (201562357, 1)] [317] (by decide) (by decide +kernel)
  · simp [certP2, certP5, certP613, certP201562357]
  · decide +kernel
  · decide +kernel
private theorem certP116189 : Nat.Prime 116189 := by norm_num
private theorem certP213737 : Nat.Prime 213737 := by norm_num
private theorem certP41464979 : Nat.Prime 41464979 := by
  apply prime_of_lucas_residues _ 2 [2, 97, 213737]
  · decide
  · simp [certP2, certP97, certP213737]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP57813293340373 : Nat.Prime 57813293340373 := by
  apply prime_of_lucas_residues _ 5 [2, 2, 3, 116189, 41464979]
  · decide
  · simp [certP2, certP3, certP116189, certP41464979]
  · decide +kernel
  · simp <;> decide +kernel
private theorem cofactor29 : ∀ q : ℕ, q.Prime → ¬q ∣ 29 → ¬(29*q+N ∣ (29*q).totient^2+N.totient^2) := by
  apply exclude_cofactor 29 28 [(2, 2), (57813293340373, 1)] [] (by decide) (by decide +kernel)
  · simp [certP2, certP57813293340373]
  · decide +kernel
  · decide +kernel
private theorem certP541 : Nat.Prime 541 := by norm_num
private theorem certP2262529 : Nat.Prime 2262529 := by
  apply prime_of_lucas_residues _ 14 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 491]
  · decide
  · simp [certP2, certP3, certP491]
  · decide +kernel
  · simp <;> decide +kernel
private theorem certP4200864744649 : Nat.Prime 4200864744649 := by
  apply prime_of_lucas_residues _ 7 [2, 2, 2, 3, 11, 13, 541, 2262529]
  · decide
  · simp [certP2, certP3, certP11, certP13, certP541, certP2262529]
  · decide +kernel
  · simp <;> decide +kernel
private theorem cofactor30 : ∀ q : ℕ, q.Prime → ¬q ∣ 30 → ¬(30*q+N ∣ (30*q).totient^2+N.totient^2) := by
  apply exclude_cofactor 30 8 [(2, 4), (4200864744649, 1)] [] (by decide) (by decide +kernel)
  · simp [certP2, certP4200864744649]
  · decide +kernel
  · decide +kernel
private theorem certP255589 : Nat.Prime 255589 := by norm_num
private theorem certP95093 : Nat.Prime 95093 := by norm_num
private theorem certP129706853 : Nat.Prime 129706853 := by
  apply prime_of_lucas_residues _ 2 [2, 2, 11, 31, 95093]
  · decide
  · simp [certP2, certP11, certP31, certP95093]
  · decide +kernel
  · simp <;> decide +kernel
private theorem cofactor31 : ∀ q : ℕ, q.Prime → ¬q ∣ 31 → ¬(31*q+N ∣ (31*q).totient^2+N.totient^2) := by
  apply exclude_cofactor 31 30 [(2, 3), (255589, 1), (129706853, 1)] [] (by decide) (by decide +kernel)
  · simp [certP2, certP255589, certP129706853]
  · decide +kernel
  · decide +kernel
private theorem certP2377 : Nat.Prime 2377 := by norm_num
private theorem certP67481 : Nat.Prime 67481 := by norm_num
private theorem cofactor32 : ∀ q : ℕ, q.Prime → ¬q ∣ 32 → ¬(32*q+N ∣ (32*q).totient^2+N.totient^2) := by
  apply exclude_cofactor 32 16 [(2, 10), (5, 2), (29, 1), (2377, 1), (67481, 1)] [] (by decide) (by decide +kernel)
  · simp [certP2, certP5, certP29, certP2377, certP67481]
  · decide +kernel
  · decide +kernel
theorem upTo32 (t : ℕ) (pos : 1 ≤ t) (bound : t ≤ 32) :
    ∀ q : ℕ, q.Prime → ¬q ∣ t → ¬(t*q+N ∣ (t*q).totient^2+N.totient^2) := by
  interval_cases t
  · exact cofactor1
  · exact cofactor2
  · exact cofactor3
  · exact cofactor4
  · exact cofactor5
  · exact cofactor6
  · exact cofactor7
  · exact cofactor8
  · exact cofactor9
  · exact cofactor10
  · exact cofactor11
  · exact cofactor12
  · exact cofactor13
  · exact cofactor14
  · exact cofactor15
  · exact cofactor16
  · exact cofactor17
  · exact cofactor18
  · exact cofactor19
  · exact cofactor20
  · exact cofactor21
  · exact cofactor22
  · exact cofactor23
  · exact cofactor24
  · exact cofactor25
  · exact cofactor26
  · exact cofactor27
  · exact cofactor28
  · exact cofactor29
  · exact cofactor30
  · exact cofactor31
  · exact cofactor32
end TotientCounterexample.CofactorRange
#print axioms TotientCounterexample.CofactorRange.upTo32
