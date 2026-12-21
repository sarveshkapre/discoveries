import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Tactic.LinearCombination
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

/-! Coefficient-only proof for Hanna's A397244. -/
namespace HannaMod3
open PowerSeries
abbrev R := PowerSeries (ZMod 3)
local notation "x" => (PowerSeries.X : R)
local notation "E" => (PowerSeries.expand 3 (by decide : (3 : ℕ) ≠ 0) :
  R →ₐ[ZMod 3] R)

private theorem cube (f : R) : f ^ 3 = E f := by
  have h := MvPowerSeries.map_frobenius_expand (p := 3) (by decide : (3 : ℕ) ≠ 0)
    (f := f)
  rw [ZMod.frobenius_zmod, MvPowerSeries.map_id] at h
  exact h.symm

private theorem coeff_shift (f : R) (m d r : ℕ) (hd : d < 3) (hr : r < 3) :
    coeff (3*m+d) (x^r * E f) = if d = r then coeff m f else 0 := by
  rw [PowerSeries.coeff_X_pow_mul']
  by_cases h : d = r
  · subst r
    rw [if_pos (by omega), show 3*m+d-d=3*m by omega, PowerSeries.coeff_expand_mul]
    simp
  · rw [if_neg h]
    split_ifs with hle
    · rw [PowerSeries.coeff_expand_of_not_dvd]
      intro hdiv
      omega
    · rfl

private theorem coeff_e (f : R) (m d : ℕ) (hd : d < 3) :
    coeff (3*m+d) (E f) = if d = 0 then coeff m f else 0 := by
  simpa using coeff_shift f m d 0 hd (by decide)

private theorem xthree : (3 : R) = 0 := by
  have h := congrArg (PowerSeries.C : ZMod 3 →+* R) (show (3:ZMod 3)=0 by decide)
  simpa only [map_ofNat,map_zero] using h

private theorem minusx (g : R) : E g - x = (x + E g) + x := by
  have hh : x + x + x = 0 := by
    calc x+x+x = (3:R)*x := by ring
         _ = 0 := by rw [xthree, zero_mul]
  calc E g-x = (x + E g) + x - (x+x+x) := by ring
       _ = _ := by rw [hh, sub_zero]

private theorem hdesc (d : R) (g c : R) (hg : g = 1+x*d) (hc : c = x+E g)
    (hinv : c*d=1) :
    ∀ m : ℕ, 0 < m → coeff m (g*c^(2*m)) = 0 := by
  have hgx : g*c = E g-x := by
    calc g*c = c+x*(c*d) := by rw [hg]; ring
         _ = E g-x := by
           rw [hinv,mul_one,hc]
           exact (minusx g).symm
  have hform : ∀ m : ℕ, 0 < m → g*c^(2*m) = (E g-x)*c^(2*m-1) := by
    intro m hm
    conv_lhs => rw [show 2*m=(2*m-1)+1 by omega, pow_succ]
    rw [show g*(c^(2*m-1)*c)=(g*c)*c^(2*m-1) by ring,hgx]
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    let j := m/3
    have hjm : j < m := by dsimp [j]; omega
    have hdiv : m=3*j ∨ m=3*j+1 ∨ m=3*j+2 := by dsimp [j]; omega
    rw [hform m hm]
    rcases hdiv with h | h | h
    · have hj : 0 < j := by omega
      rw [h, show 2*(3*j)-1=3*(2*j-1)+2 by omega,pow_add,pow_mul',cube]
      have poly : (E g - x) * (E (c ^ (2 * j - 1)) * c^2) =
          E ((g^3-x)*c^(2*j-1)) + x*E (g^2*c^(2*j-1)) -
          x^2*E (g*c^(2*j-1)) := by
        conv_lhs => arg 2; arg 2; rw [hc]
        simp only [map_mul,map_sub,map_pow,PowerSeries.expand_X]
        ring
      rw [poly,map_sub,map_add,PowerSeries.coeff_expand_mul]
      have h2 := coeff_shift (g*c^(2*j-1)) j 0 2 (by decide) (by decide)
      simp only [Nat.add_zero,reduceCtorEq,if_false] at h2
      rw [h2]
      have h1 := coeff_shift (g^2*c^(2*j-1)) j 0 1 (by decide) (by decide)
      simp only [pow_one,Nat.add_zero,reduceCtorEq,if_false] at h1
      rw [h1,add_zero,sub_zero]
      have hcub : g^3-x=E g-x := by rw [cube]
      rw [hcub, ← hform j hj]
      exact ih j hjm hj
    · have hp : c^(2*(3*j+1)-1) = E (c^(2*j))*c := by
        rw [show 2*(3*j+1)-1=3*(2*j)+1 by omega,pow_succ,pow_mul',cube]
      rw [h,hp]
      have poly : (E g-x)*(E (c^(2*j))*c) =
          E (g^2*c^(2*j))-x^2*E (c^(2*j)) := by
        conv_lhs => arg 2; arg 2; rw [hc]
        simp only [map_mul,map_pow]
        ring
      rw [poly,map_sub,coeff_e _ _ 1 (by decide),coeff_shift _ _ 1 2 (by decide) (by decide)]
      simp
    · have hp : c^(2*(3*j+2)-1) = E (c^(2*j+1)) := by
        rw [show 2*(3*j+2)-1=3*(2*j+1) by omega,pow_mul',cube]
      rw [h,hp,sub_mul,←map_mul,map_sub,coeff_e _ _ 2 (by decide)]
      have h1 := coeff_shift (c^(2*j+1)) j 2 1 (by decide) (by decide)
      rw [pow_one] at h1
      rw [h1]
      simp


private noncomputable def phi (d : R) : R := 1 - x*d - x^3*d^4

private noncomputable def approx : ℕ → R
  | 0 => 1
  | n+1 => phi (approx n)

private theorem phi_dvd (u v : R) (n : ℕ) (h : x^n ∣ u-v) :
    x^(n+1) ∣ phi u-phi v := by
  obtain ⟨q,hq⟩ := h
  let k := -1-x^2*(u^3+u^2*v+u*v^2+v^3)
  refine ⟨q*k, ?_⟩
  calc
    phi u - phi v = (u-v)*x*k := by unfold phi k; ring
    _ = x^(n+1)*(q*k) := by rw [hq,pow_succ]; ring

private theorem approx_dvd (n : ℕ) : x^n ∣ approx (n+1)-approx n := by
  induction n with
  | zero => simp
  | succ n ih => exact phi_dvd _ _ _ ih

private theorem approx_stable (i j : ℕ) (h : i < j) :
    coeff i (approx j) = coeff i (approx (i+1)) := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hj : i < j
    · have hh := (PowerSeries.X_pow_dvd_iff.mp (approx_dvd j)) i hj
      rw [map_sub, sub_eq_zero] at hh
      exact hh.trans (ih hj)
    · have he : j=i := by omega
      subst j
      rfl

private noncomputable def reciprocal : R :=
  PowerSeries.mk fun i => coeff i (approx (i+1))

private theorem reciprocal_fixed : phi reciprocal = reciprocal := by
  ext i
  have ha : x^(i+1) ∣ reciprocal-approx (i+1) := by
    apply PowerSeries.X_pow_dvd_iff.mpr
    intro j hj
    rw [map_sub, sub_eq_zero, reciprocal, PowerSeries.coeff_mk]
    exact (approx_stable j (i+1) hj).symm
  have hb := (PowerSeries.X_pow_dvd_iff.mp (phi_dvd _ _ _ ha)) i (by omega)
  rw [map_sub, sub_eq_zero] at hb
  rw [hb]
  change coeff i (approx (i+2)) = _
  rw [reciprocal, PowerSeries.coeff_mk]
  exact approx_stable _ _ (by omega)

private noncomputable def G : R := 1+x*reciprocal
noncomputable def candidate : R := x+E G

private theorem candidate_inverse : candidate*reciprocal = 1 := by
  have h := reciprocal_fixed
  unfold phi at h
  unfold candidate G
  rw [map_add,map_one,map_mul,PowerSeries.expand_X,←cube]
  calc
    (x + (1+x^3*reciprocal^3))*reciprocal =
        reciprocal+x*reciprocal+x^3*reciprocal^4 := by ring
    _ = 1 := by
      nth_rw 1 [← h]
      ring

/-- The all-index vanishing identity that drives the three diagonal cases. -/
theorem core_vanishing (m : ℕ) (hm : 0 < m) :
    coeff m (G*candidate^(2*m)) = 0 :=
  hdesc _ _ _ rfl rfl candidate_inverse m hm

#print axioms core_vanishing

private theorem cand_mul (f : R) :
    E f*candidate = E (G*f)+x*E f := by
  rw [candidate,map_mul]; ring

private theorem cand_sq_mul (f : R) :
    E f*candidate^2 = E (G^2*f)+x*E (G*f+G*f)+x^2*E f := by
  rw [candidate,map_mul,map_pow,map_add,map_mul]
  ring

private theorem cut (f : R) (j d : ℕ) (hd : d < 3) :
    coeff (3*j+d) (E f*candidate) =
      (if d=0 then coeff j (G*f) else 0) + (if d=1 then coeff j f else 0) := by
  have hh := coeff_shift f j d 1 hd (by decide)
  rw [pow_one] at hh
  rw [cand_mul,map_add,coeff_e _ _ d hd,hh]

private theorem cut_sq_one (f : R) (j : ℕ) :
    coeff (3*j+1) (E f*candidate^2) = coeff j (G*f)+coeff j (G*f) := by
  have hh := coeff_shift (G*f+G*f) j 1 1 (by decide) (by decide)
  rw [pow_one] at hh
  rw [cand_sq_mul,map_add,map_add,coeff_e _ _ 1 (by decide),hh,
    coeff_shift _ _ 1 2 (by decide) (by decide)]
  simp

/-- Hanna's defining diagonal equation for the explicit candidate, in ZMod 3. -/
theorem candidate_diagonal (n : ℕ) (hn : 1 < n) :
    (2*(n:ZMod 3))*coeff n (candidate^(2*n)) =
      (2*(n:ZMod 3)-1)*coeff n (candidate^(2*n+1)) := by
  let j := n/3
  have hh : n=3*j ∨ n=3*j+1 ∨ n=3*j+2 := by dsimp [j]; omega
  have h3 : ((3:ℕ):ZMod 3)=0 := by decide
  rcases hh with h | h | h
  · have hc : (n:ZMod 3)=0 := by rw [h,Nat.cast_mul,h3,zero_mul]
    have hp : candidate^(2*n+1)=E (candidate^(2*j))*candidate := by
      rw [h,show 2*(3*j)+1=3*(2*j)+1 by omega,pow_succ,pow_mul',cube]
    have hv : coeff n (candidate^(2*n+1)) = 0 := by
      rw [hp,h,show 3*j=3*j+0 by omega,cut _ _ 0 (by decide)]
      simpa using core_vanishing j (by omega)
    simp [hc,hv]
  · have hc : (n:ZMod 3)=1 := by rw [h,Nat.cast_add,Nat.cast_mul,h3,zero_mul]; simp
    have hp : candidate^(2*n)=E (candidate^(2*j))*candidate^2 := by
      rw [h,show 2*(3*j+1)=3*(2*j)+2 by omega,pow_add,pow_mul',cube]
    have hq : candidate^(2*n+1)=E (candidate^(2*j+1)) := by
      rw [h,show 2*(3*j+1)+1=3*(2*j+1) by omega,pow_mul',cube]
    have hv : coeff n (candidate^(2*n)) = 0 := by
      rw [hp,h,cut_sq_one,core_vanishing j (by omega),zero_add]
    have hw : coeff n (candidate^(2*n+1)) = 0 := by
      rw [hq,h,coeff_e _ _ 1 (by decide)]
      simp
    simp [hv,hw]
  · have hc : (n:ZMod 3)=2 := by rw [h,Nat.cast_add,Nat.cast_mul,h3,zero_mul]; simp
    have hm : 2*(n:ZMod 3)-1=0 := by rw [hc]; decide
    have hp : candidate^(2*n)=E (candidate^(2*j+1))*candidate := by
      rw [h,show 2*(3*j+2)=3*(2*j+1)+1 by omega,pow_succ,pow_mul',cube]
    have hv : coeff n (candidate^(2*n)) = 0 := by
      rw [hp,h,cut _ _ 2 (by decide)]
      simp
    simp [hm,hv]

#print axioms candidate_diagonal

private theorem coeff_border (f g : R) (n : ℕ) (h : x^n ∣ f) :
    coeff n (f*g) = coeff n f * coeff 0 g := by
  obtain ⟨q,rfl⟩ := h
  rw [mul_assoc]
  have hh (p : R) : coeff n (x^n*p) = coeff 0 p := by
    simpa using PowerSeries.coeff_X_pow_mul p n 0
  rw [hh,hh]
  simp [coeff_zero_eq_constantCoeff]

private theorem pow_border (f g : R) (n k : ℕ) (hf : coeff 0 f=1)
    (hg : coeff 0 g=1) (h : x^n ∣ f-g) :
    coeff n (f^k-g^k) = (k:ZMod 3)*coeff n (f-g) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpk : x^n ∣ f^k-g^k := h.trans (sub_dvd_pow_sub_pow f g k)
    have hgk : coeff 0 (g^k)=1 := by
      simpa [coeff_zero_eq_constantCoeff] using (congrArg (fun a : ZMod 3 => a^k) hg)
    rw [pow_succ,pow_succ,
      show f^k*f-g^k*g=(f^k-g^k)*f+(f-g)*g^k by ring,
      map_add,coeff_border _ _ _ hpk, coeff_border _ _ _ h,ih,hf,hgk,
      Nat.cast_succ]
    ring

private theorem diagonal_unique (f g : R)
    (hf0 : coeff 0 f = 1) (hg0 : coeff 0 g = 1) (hf1 : coeff 1 f = 1) (hg1 : coeff 1 g = 1)
    (hf : ∀ n : ℕ, 1<n → (2*(n:ZMod 3))*coeff n (f^(2*n)) =
      (2*(n:ZMod 3)-1)*coeff n (f^(2*n+1)))
    (hg : ∀ n : ℕ, 1<n → (2*(n:ZMod 3))*coeff n (g^(2*n)) =
      (2*(n:ZMod 3)-1)*coeff n (g^(2*n+1))) : f = g := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : 1<n
    · have hd : x^n ∣ f-g := by
        apply PowerSeries.X_pow_dvd_iff.mpr
        intro m hm
        rw [map_sub,ih m hm,sub_self]
      have h1 := pow_border f g n (2*n) hf0 hg0 hd
      have h2 := pow_border f g n (2*n+1) hf0 hg0 hd
      push_cast at h1 h2
      simp only [map_sub] at h1 h2
      linear_combination -(2*(n:ZMod 3))*h1+(2*(n:ZMod 3)-1)*h2+hf n hn-hg n hn
    · have he : n=0 ∨ n=1 := by omega
      rcases he with rfl | rfl
      · rw [hf0,hg0]
      · rw [hf1,hg1]

private theorem candidate_zero : coeff 0 candidate=1 := by
  unfold candidate G
  rw [map_add,map_add,map_one,map_mul,PowerSeries.expand_X]
  simp [coeff_zero_eq_constantCoeff]

private theorem candidate_one : coeff 1 candidate=1 := by
  unfold candidate
  rw [map_add,PowerSeries.coeff_one_X,
    show (1:ℕ)=3*0+1 by decide,coeff_e _ _ 1 (by decide)]
  simp

/-- Reduction of any integral series satisfying Hanna's exact OEIS definition.
    The witness d is its reciprocal and the coefficient equation uses x ↦ x³. -/
theorem hanna_mod_three (a : PowerSeries ℤ)
    (ha0 : coeff 0 a=1) (ha1 : coeff 1 a=1)
    (hd : ∀ n : ℕ, 1<n →
      (2*(n:ℤ))*coeff n (a^(2*n)) = (2*(n:ℤ)-1)*coeff n (a^(2*n+1))) :
    let b := PowerSeries.map (Int.castRingHom (ZMod 3)) a
    ∃ d : R, b*d=1 ∧ b=1+x+x^3*E d := by
  let ρ := Int.castRingHom (ZMod 3)
  let b := PowerSeries.map ρ a
  change ∃ d : R, b*d=1 ∧ b=1+x+x^3*E d
  have h0 : coeff 0 b=1 := by simp [b,PowerSeries.coeff_map,ha0]
  have h1 : coeff 1 b=1 := by simp [b,PowerSeries.coeff_map,ha1]
  have he : b=candidate := by
    apply diagonal_unique b candidate h0 candidate_zero h1 candidate_one _ candidate_diagonal
    intro n hn
    have hh := congrArg ρ (hd n hn)
    simpa [ρ,b,← map_pow,PowerSeries.coeff_map] using hh
  refine ⟨reciprocal,?_,?_⟩
  · rw [he,candidate_inverse]
  · rw [he,candidate,G,map_add,map_one,map_mul,PowerSeries.expand_X]
    ring

#print axioms hanna_mod_three

/-- Except for the linear term, the coefficients at indices not divisible by three vanish. -/
theorem hanna_off_multiples (a : PowerSeries ℤ)
    (ha0 : coeff 0 a=1) (ha1 : coeff 1 a=1)
    (hd : ∀ n : ℕ, 1<n →
      (2*(n:ℤ))*coeff n (a^(2*n)) = (2*(n:ℤ)-1)*coeff n (a^(2*n+1)))
    (n : ℕ) (hn : 1<n) (h3 : ¬ 3 ∣ n) : (↑(coeff (R := ℤ) n a) : ZMod 3) = 0 := by
  obtain ⟨d,_,h⟩ := hanna_mod_three a ha0 ha1 hd
  have hh : x^3 * E d = E (x*d) := by rw [map_mul,PowerSeries.expand_X]
  change PowerSeries.map (Int.castRingHom (ZMod 3)) a = 1+x+x^3*E d at h
  rw [hh] at h
  change (Int.castRingHom (ZMod 3)) (coeff n a) = 0
  rw [←PowerSeries.coeff_map,h,map_add,map_add,PowerSeries.coeff_one,
    PowerSeries.coeff_X,PowerSeries.coeff_expand_of_not_dvd _ _ _ h3]
  simp [show n ≠ 0 by omega, show n ≠ 1 by omega]

#print axioms hanna_off_multiples

private noncomputable def tin (a b c : R) : R := E a + x * E b + x^2 * E c

private theorem ctin (a b c : R) (m d : ℕ) (hd : d < 3) :
    coeff (3*m+d) (tin a b c) = if d=0 then coeff m a else
      if d=1 then coeff m b else coeff m c := by
  have h1 := coeff_shift b m d 1 hd (by decide)
  rw [pow_one] at h1
  unfold tin
  rw [map_add,map_add,coeff_e _ _ _ hd,h1,coeff_shift _ _ _ 2 hd (by decide)]
  have hh : d=0 ∨ d=1 ∨ d=2 := by omega
  rcases hh with rfl | rfl | rfl <;> simp

private noncomputable def U : R := x*reciprocal^2
private noncomputable def V : R := x^2*reciprocal^3
private noncomputable def A : R := reciprocal-U+V
private noncomputable def B : R := -reciprocal-U

private theorem tin_one : (1:R) = tin 1 0 0 := by simp [tin]

private theorem tin_c : candidate = tin G 1 0 := by simp [candidate,tin,add_comm]

private theorem gd : G*reciprocal = reciprocal+U := by unfold G U; ring

private theorem ggd : G^2*reciprocal = A := by
  unfold G A U V
  linear_combination x*reciprocal^2*xthree

private theorem twogd : G*reciprocal+G*reciprocal=B := by
  rw [gd]
  unfold B
  linear_combination (reciprocal+U)*xthree

private theorem tin_r : reciprocal = tin A B reciprocal := by
  calc
    reciprocal = E reciprocal * candidate^2 := by
      rw [←cube,show reciprocal^3*candidate^2=reciprocal*(candidate*reciprocal)^2 by ring,
        candidate_inverse,one_pow,mul_one]
    _ = tin A B reciprocal := by rw [cand_sq_mul,ggd,twogd,tin]

private theorem tin_g : G = tin G A B := by
  calc
    G = 1+x*tin A B reciprocal := by conv_lhs => rw [G,tin_r]
    _ = 1 + x^3*E reciprocal + x*E A + x^2*E B := by unfold tin; ring
    _ = tin G A B := by
      have h : E G = 1+x^3*E reciprocal := by
        unfold G
        rw [map_add,map_one,map_mul,PowerSeries.expand_X]
      rw [tin,h]

private theorem tin_u : U = tin 0 (reciprocal+U) reciprocal := by
  calc
    U = x*(E reciprocal*candidate) := by
      unfold U
      rw [← cube,show reciprocal^3*candidate=reciprocal^2*(candidate*reciprocal) by ring,
        candidate_inverse,mul_one]
    _ = _ := by rw [cand_mul,gd,tin,map_zero,zero_add]; ring

private theorem tin_v : V = tin 0 0 reciprocal := by simp [V,tin,cube]

private noncomputable def kill (n : ℕ) : Prop :=
  coeff n candidate=0 ∧ coeff n (1:R)=0 ∧ coeff n G=0 ∧
    coeff n reciprocal=0 ∧ coeff n U=0 ∧ coeff n V=0

private theorem kill_step (m d : ℕ) (hd : d<3) (h : kill m) : kill (3*m+d) := by
  rcases h with ⟨hc,hi,hg,hr,hu,hv⟩
  have ha : coeff m A=0 := by simp [A,hr,hu,hv]
  have hb : coeff m B=0 := by simp [B,hr,hu]
  unfold kill
  conv =>
    congr
    · lhs; rw [tin_c]
    · congr
      · lhs; rw [tin_one]
      · congr
        · lhs; rw [tin_g]
        · congr
          · lhs; rw [tin_r]
          · congr
            · lhs; rw [tin_u]
            · lhs; rw [tin_v]
  simp [ctin,hd,hi,hg,hr,hu,ha,hb]

private theorem kill_base (m : ℕ) : kill (13+27*m) := by
  have e (j : ℕ) : coeff (3*j+1) (0:R)=0 := map_zero _
  have hi (j : ℕ) : coeff (3*j+1) (1:R)=0 := by
    conv_lhs => rw [tin_one]
    simp [ctin]
  have hc (j : ℕ) : coeff (3*j+1) candidate=coeff j (1:R) := by
    conv_lhs => rw [tin_c]
    simp [ctin]
  have hg (j : ℕ) : coeff (3*j+1) G=coeff j A := by
    conv_lhs => rw [tin_g]
    simp [ctin]
  have hr (j : ℕ) : coeff (3*j+1) reciprocal=coeff j B := by
    conv_lhs => rw [tin_r]
    simp [ctin]
  have hu (j : ℕ) : coeff (3*j+1) U=coeff j reciprocal+coeff j U := by
    conv_lhs => rw [tin_u]
    simp [ctin]
  have hv (j : ℕ) : coeff (3*j+1) V=0 := by
    conv_lhs => rw [tin_v]
    simp [ctin]
  let j := 3*m+1
  have hb (n : ℕ) : coeff n B=-coeff n reciprocal-coeff n U := by simp [B]
  have ha (n : ℕ) : coeff n A=coeff n reciprocal-coeff n U+coeff n V := by simp [A]
  rw [show 13+27*m=3*(3*j+1)+1 by dsimp [j]; omega]
  refine ⟨?_,hi _,?_,?_,?_,hv _⟩
  · rw [hc,hi]
  · rw [hg,ha,hr,hu,hv,hb]
    rw [hr,hu,hb]
    ring
  · rw [hr,hb,hr,hu,hb]
    ring
  · rw [hu,hr,hu,hb]
    ring

private theorem kill_prefix (k lo m : ℕ) (hlo : lo < 3^k) :
    kill (lo + 3^k * (13+27*m)) := by
  induction k generalizing lo with
  | zero =>
    have : lo=0 := by simpa using hlo
    subst lo
    simpa using kill_base m
  | succ k ih =>
    have hp : 3^k * 3 = 3^(k+1) := (pow_succ 3 k).symm
    have hq : lo/3 < 3^k := by omega
    have hs : lo + 3^(k+1)*(13+27*m) =
        3*(lo/3 + 3^k*(13+27*m)) + lo%3 := by
      rw [←hp,show (3^k*3)*(13+27*m)=3*(3^k*(13+27*m)) by ring]
      have := Nat.mod_add_div lo 3
      omega
    rw [hs]
    exact kill_step _ _ (by omega) (ih _ hq)

theorem candidate_ternary_111 (k lo m : ℕ) (hlo : lo < 3^k) :
    coeff (lo+3^k*(13+27*m)) candidate = 0 :=
  (kill_prefix k lo m hlo).1

/-- Any index whose ternary expansion contains 111 has coefficient divisible by three.
    The low k digits are lo, the next three digits encode 13, and m is the prefix above them. -/
theorem hanna_ternary_111 (a : PowerSeries ℤ)
    (ha0 : coeff 0 a=1) (ha1 : coeff 1 a=1)
    (hd : ∀ n : ℕ, 1<n →
      (2*(n:ℤ))*coeff n (a^(2*n)) = (2*(n:ℤ)-1)*coeff n (a^(2*n+1)))
    (k lo m : ℕ) (hlo : lo < 3^k) :
    (↑(coeff (R := ℤ) (lo+3^k*(13+27*m)) a) : ZMod 3) = 0 := by
  let ρ := Int.castRingHom (ZMod 3)
  let b := PowerSeries.map ρ a
  have h0 : coeff 0 b=1 := by simp [b,PowerSeries.coeff_map,ha0]
  have h1 : coeff 1 b=1 := by simp [b,PowerSeries.coeff_map,ha1]
  have he : b=candidate := by
    apply diagonal_unique b candidate h0 candidate_zero h1 candidate_one _ candidate_diagonal
    intro n hn
    have hh := congrArg ρ (hd n hn)
    simpa [ρ,b,← map_pow,PowerSeries.coeff_map] using hh
  change ρ (coeff (lo+3^k*(13+27*m)) a) = 0
  rw [←PowerSeries.coeff_map,show PowerSeries.map ρ a=candidate from he]
  exact candidate_ternary_111 k lo m hlo

#print axioms hanna_ternary_111

/-- The ten reachable coefficient sections of the mod-three generating series. -/
inductive Section
  | c | g | one | zero | a | b | plus | r | negA | negR
  deriving DecidableEq

private noncomputable def series : Section → R
  | .c => candidate | .g => G | .one => 1 | .zero => 0
  | .a => A | .b => B | .plus => reciprocal+U | .r => reciprocal
  | .negA => -A | .negR => -reciprocal

def step0 : Section → Section
  | .c | .g => .g | .one => .one | .zero => .zero
  | .a | .plus | .r => .a | .b | .negA | .negR => .negA

def step1 : Section → Section
  | .c => .one | .g => .a
  | .one | .zero | .b | .plus => .zero
  | .a | .negR => .plus | .r | .negA => .b

def step2 : Section → Section
  | .c | .one | .zero => .zero | .g => .b
  | .a | .b | .r => .r | .plus | .negA | .negR => .negR

def step (s : Section) (d : ℕ) : Section :=
  if d=0 then step0 s else if d=1 then step1 s else step2 s

private theorem tin_a : A = tin A (reciprocal+U) reciprocal := by
  calc
    A = tin A B reciprocal - tin 0 (reciprocal+U) reciprocal +
        tin 0 0 reciprocal :=
      congrArg₂ (· + ·) (congrArg₂ (· - ·) tin_r tin_u) tin_v
    _ = _ := by
      simp only [tin,map_sub,map_add,map_neg,map_zero,B]
      linear_combination -(x*E reciprocal + x*E U)*xthree

private theorem sectionSplit (s : Section) :
    series s = tin (series (step0 s)) (series (step1 s)) (series (step2 s)) := by
  cases s
  · exact tin_c
  · exact tin_g
  · exact tin_one
  · simp [series,step0,step1,step2,tin]
  · exact tin_a
  · calc
      B = -tin A B reciprocal - tin 0 (reciprocal+U) reciprocal :=
        congrArg₂ (· - ·) (congrArg Neg.neg tin_r) tin_u
      _ = _ := by
        simp [series,step0,step1,step2,tin,B]
        linear_combination -x^2*E reciprocal*xthree
  · calc
      reciprocal+U = tin A B reciprocal + tin 0 (reciprocal+U) reciprocal :=
        congrArg₂ (· + ·) tin_r tin_u
      _ = _ := by
        simp only [series,step0,step1,step2,tin,map_sub,map_add,map_neg,map_zero,B]
        linear_combination x^2*E reciprocal*xthree
  · exact tin_r
  · calc
      -A = -tin A (reciprocal+U) reciprocal := congrArg Neg.neg tin_a
      _ = _ := by simp [series,step0,step1,step2,tin,B]; ring
  · calc
      -reciprocal = -tin A B reciprocal := congrArg Neg.neg tin_r
      _ = _ := by simp [series,step0,step1,step2,tin,B]; ring

private theorem sectionCoeff (s : Section) (m d : ℕ) (hd : d<3) :
    coeff (3*m+d) (series s) = coeff m (series (step s d)) := by
  calc
    _ = coeff (3*m+d) (tin (series (step0 s)) (series (step1 s)) (series (step2 s))) :=
      congrArg (coeff (3*m+d)) (sectionSplit s)
    _ = _ := by rw [ctin _ _ _ _ _ hd]; by_cases h : d=0 <;> by_cases h' : d=1 <;> simp [step,h,h']

def output : Section → ZMod 3
  | .c | .g | .one | .a | .plus | .r => 1
  | .zero => 0
  | .b | .negA | .negR => 2

private theorem r_zero : coeff 0 reciprocal = 1 := by
  have h := congrArg (PowerSeries.constantCoeff (R := ZMod 3)) candidate_inverse
  simpa [map_mul, ← coeff_zero_eq_constantCoeff, candidate_zero] using h

private theorem seriesZero (s : Section) : coeff 0 (series s) = output s := by
  have hr : PowerSeries.constantCoeff reciprocal = 1 := by
    simpa [coeff_zero_eq_constantCoeff] using r_zero
  cases s <;> simp [series,output,candidate_zero,G,A,B,U,V,r_zero,
    coeff_zero_eq_constantCoeff,hr] <;> decide

/-- Consume a fixed number of ternary digits, least significant first. -/
def readDigits : ℕ → Section → ℕ → ZMod 3
  | 0,s,_ => output s
  | k+1,s,n => readDigits k (step s (n%3)) (n/3)

private theorem readDigits_spec (k : ℕ) (s : Section) (n : ℕ) (hn : n<3^k) :
    readDigits k s n = coeff n (series s) := by
  induction k generalizing s n with
  | zero =>
    have : n=0 := by simpa using hn
    subst n
    exact (seriesZero s).symm
  | succ k ih =>
    have hq : n/3 < 3^k := by
      rw [pow_succ] at hn
      omega
    rw [readDigits,ih _ _ hq]
    have he : n = 3*(n/3)+n%3 := by omega
    exact (sectionCoeff s (n/3) (n%3) (by omega)).symm.trans
      (congrArg (fun j => coeff j (series s)) he.symm)

theorem candidate_residue_by_digits (k n : ℕ) (hn : n<3^k) :
    coeff n candidate = readDigits k .c n := (readDigits_spec k .c n hn).symm

theorem hanna_residue_by_digits (a : PowerSeries ℤ)
    (ha0 : coeff 0 a=1) (ha1 : coeff 1 a=1)
    (hd : ∀ n : ℕ, 1<n →
      (2*(n:ℤ))*coeff n (a^(2*n)) = (2*(n:ℤ)-1)*coeff n (a^(2*n+1)))
    (k n : ℕ) (hn : n<3^k) :
    (↑(coeff (R := ℤ) n a) : ZMod 3) = readDigits k .c n := by
  let ρ := Int.castRingHom (ZMod 3)
  let b := PowerSeries.map ρ a
  have h0 : coeff 0 b=1 := by simp [b,PowerSeries.coeff_map,ha0]
  have h1 : coeff 1 b=1 := by simp [b,PowerSeries.coeff_map,ha1]
  have he : b=candidate := by
    apply diagonal_unique b candidate h0 candidate_zero h1 candidate_one _ candidate_diagonal
    intro n hh
    have hh' := congrArg ρ (hd n hh)
    simpa [ρ,b,← map_pow,PowerSeries.coeff_map] using hh'
  change ρ (coeff (R := ℤ) n a) = _
  rw [←PowerSeries.coeff_map,show PowerSeries.map ρ a=candidate from he]
  exact candidate_residue_by_digits k n hn

#print axioms hanna_residue_by_digits

/-- Sum a terminal weight over all words of a fixed length. -/
def digitWeight (f : Section → ℤ) : ℕ → Section → ℤ
  | 0,s => f s
  | k+1,s => digitWeight f k (step0 s) + digitWeight f k (step1 s) +
      digitWeight f k (step2 s)

def countNonzeroFrom : ℕ → Section → ℤ :=
  digitWeight (fun s => if output s = 0 then 0 else 1)

def nonzeroCount (k : ℕ) : ℤ := countNonzeroFrom k .c

private def offset : Section → ℤ
  | .c | .one => -3
  | _ => 0

private theorem fixedOffset (s : Section) :
    offset (step0 s) + offset (step1 s) + offset (step2 s) = offset s := by
  cases s <;> decide

private theorem affineResidueCount (k : ℕ) (s : Section) :
    countNonzeroFrom (k+3) s =
      2*countNonzeroFrom (k+2) s + 2*countNonzeroFrom (k+1) s + offset s := by
  induction k generalizing s with
  | zero => cases s <;> decide
  | succ k ih =>
    change countNonzeroFrom (k+3) (step0 s) + countNonzeroFrom (k+3) (step1 s) +
      countNonzeroFrom (k+3) (step2 s) =
      2*(countNonzeroFrom (k+2) (step0 s) + countNonzeroFrom (k+2) (step1 s) +
          countNonzeroFrom (k+2) (step2 s)) +
        2*(countNonzeroFrom (k+1) (step0 s) + countNonzeroFrom (k+1) (step1 s) +
          countNonzeroFrom (k+1) (step2 s)) + offset s
    rw [ih (step0 s),ih (step1 s),ih (step2 s)]
    have h := fixedOffset s
    omega

theorem nonzeroCount_recurrence (k : ℕ) :
    nonzeroCount (k+3) = 2*nonzeroCount (k+2) + 2*nonzeroCount (k+1) - 3 := by
  exact affineResidueCount k .c

theorem nonzeroCount_initial : nonzeroCount 0 = 1 ∧ nonzeroCount 1 = 2 ∧
    nonzeroCount 2 = 4 := by decide

#print axioms nonzeroCount_recurrence

open scoped BigOperators

private theorem sumThree (f : ℕ → ℤ) (m : ℕ) :
    (∑ n ∈ Finset.range (3*m), f n) =
      ∑ j ∈ Finset.range m, (f (3*j) + f (3*j+1) + f (3*j+2)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 3*(m+1)=(3*m+2)+1 by omega]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]
    ring

private theorem digitWeight_eq_sum (f : Section → ℤ) (g : ZMod 3 → ℤ)
    (hg : ∀ s, f s = g (output s)) (k : ℕ) (s : Section) :
    digitWeight f k s = ∑ n ∈ Finset.range (3^k), g (readDigits k s n) := by
  induction k generalizing s with
  | zero => simp [digitWeight,readDigits,hg]
  | succ k ih =>
    rw [digitWeight, ih (step0 s), ih (step1 s), ih (step2 s),
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      pow_succ, mul_comm (3^k), sumThree]
    apply Finset.sum_congr rfl
    intro n _
    have h0 : (3*n)/3 = n := by omega
    have h1 : (3*n+1)/3 = n := by omega
    have h2 : (3*n+2)/3 = n := by omega
    have h0' : (3*n)%3=0 := by omega
    have h1' : (3*n+1)%3=1 := by omega
    have h2' : (3*n+2)%3=2 := by omega
    simp [readDigits,step,h0,h1,h2,h0',h1',h2']

/-- The recurrence counts the actual nonzero residues, not just automaton paths. -/
theorem hanna_nonzeroCount (a : PowerSeries ℤ)
    (ha0 : coeff 0 a=1) (ha1 : coeff 1 a=1)
    (hd : ∀ n : ℕ, 1<n →
      (2*(n:ℤ))*coeff n (a^(2*n)) = (2*(n:ℤ)-1)*coeff n (a^(2*n+1)))
    (k : ℕ) :
    nonzeroCount k =
      ∑ n ∈ Finset.range (3^k), if (↑(coeff (R := ℤ) n a) : ZMod 3) = 0 then 0 else 1 := by
  unfold nonzeroCount countNonzeroFrom
  rw [digitWeight_eq_sum _ (fun t => if t=0 then 0 else 1) (fun _ => rfl)]
  apply Finset.sum_congr rfl
  intro n hn
  rw [hanna_residue_by_digits a ha0 ha1 hd k n (Finset.mem_range.mp hn)]

#print axioms hanna_nonzeroCount

private def signedFrom : ℕ → Section → ℤ :=
  digitWeight (fun s => if output s = 1 then 1 else if output s = 2 then -1 else 0)

def signedCount (k : ℕ) : ℤ := signedFrom k .c

private theorem signedRec (k : ℕ) (s : Section) :
    signedFrom (k+4) s = 3*signedFrom (k+3) s - 6*signedFrom (k+1) s + 4*signedFrom k s := by
  induction k generalizing s with
  | zero => cases s <;> decide
  | succ k ih =>
    change signedFrom (k+4) (step0 s) + signedFrom (k+4) (step1 s) +
      signedFrom (k+4) (step2 s) =
      3*(signedFrom (k+3) (step0 s) + signedFrom (k+3) (step1 s) +
          signedFrom (k+3) (step2 s)) -
        6*(signedFrom (k+1) (step0 s) + signedFrom (k+1) (step1 s) +
          signedFrom (k+1) (step2 s)) +
        4*(signedFrom k (step0 s) + signedFrom k (step1 s) + signedFrom k (step2 s))
    rw [ih (step0 s),ih (step1 s),ih (step2 s)]
    omega

theorem signedCount_recurrence (k : ℕ) :
    signedCount (k+4) = 3*signedCount (k+3) - 6*signedCount (k+1) + 4*signedCount k :=
  signedRec k .c

theorem signedCount_initial : signedCount 0 = 1 ∧ signedCount 1 = 2 ∧
    signedCount 2 = 2 ∧ signedCount 3 = 5 := by decide

theorem hanna_signedCount (a : PowerSeries ℤ)
    (ha0 : coeff 0 a=1) (ha1 : coeff 1 a=1)
    (hd : ∀ n : ℕ, 1<n →
      (2*(n:ℤ))*coeff n (a^(2*n)) = (2*(n:ℤ)-1)*coeff n (a^(2*n+1)))
    (k : ℕ) :
    signedCount k =
      ∑ n ∈ Finset.range (3^k), if (↑(coeff (R := ℤ) n a) : ZMod 3) = 1 then 1
        else if (↑(coeff (R := ℤ) n a) : ZMod 3) = 2 then -1 else 0 := by
  unfold signedCount signedFrom
  rw [digitWeight_eq_sum _ (fun t => if t=1 then 1 else if t=2 then -1 else 0)
    (fun _ => rfl)]
  apply Finset.sum_congr rfl
  intro n hn
  rw [hanna_residue_by_digits a ha0 ha1 hd k n (Finset.mem_range.mp hn)]

#print axioms hanna_signedCount
end HannaMod3
