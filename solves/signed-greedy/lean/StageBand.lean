import Cutoffs

namespace SignedGreedy.Six
variable {a : ℕ → ℤ}

/-- Every cutoff in the dense part is close to a complete block endpoint.
At these mesh points the discrepancy is constant. -/
theorem mesh (g : Greedy rule a) {j x : ℕ} (lo : bottom j ≤ x) (hi : x ≤ crest j) :
    ∃ t : ℕ, x ≤ t+16 ∧ t ≤ x+16 ∧
      2*(countTo a t:ℤ)-t = 2*(countTo a (bottom j):ℤ)-bottom j+2 := by
  obtain ⟨n, _, w, h⟩ := stages g j
  generalize hx : 250*(5:ℤ)^j+250-2*j = X at w h
  generalize hg : 50*(5:ℤ)^j = G at w h
  have hh := h.1
  have he := h.2.1
  have heq : a (n+4) = X := w.h4
  have start := g.lower (n+4)
  have eb : bottom j = X.toNat := by unfold bottom; rw [hx]
  rw [eb] at lo ⊢
  unfold crest at hi
  have walk (k : ℕ) (hk : 6*(k:ℤ) ≤ 15*G-30) :
      Core a (n+9+3*k) X G (X+16+6*k) := by
    induction k with
    | zero => simpa using enter g h w
    | succ k ih =>
      rw [Nat.mul_succ,← Nat.add_assoc,Nat.cast_succ,
        show X+16+6*((k:ℤ)+1) = X+16+6*k+6 by omega]
      exact advance g h (ih (by omega)) (by omega)
  let k := min (((x:ℤ)-X-16)/6).toNat ((15*G-30)/6).toNat
  have hk : 6*(k:ℤ) ≤ 15*G-30 := by unfold k; omega
  have H := (walk k hk).run.h4
  have near : (x:ℤ)-16 ≤ X+16+6*k ∧ X+16+6*k ≤ (x:ℤ)+16 := by
    unfold k
    omega
  refine ⟨(a (n+9+3*k+4)).toNat, by omega, by omega, ?_⟩
  rw [atTerm g, ← heq,atTerm g]
  omega

/-- A uniform lower and upper bound over a whole stage, including its
last long gap. The additive error in the numerator grows only linearly. -/
theorem full_band (g : Greedy rule a) {j x : ℕ} (lo : bottom j ≤ x)
    (hi : x < bottom (j+1)) :
    3*(x:ℤ) ≤ 8*countTo a x ∧
      32*(countTo a x:ℤ) ≤ 15*x+500+158*j := by
  have cl := bottom_count g j
  rcases le_total (crest j) x with hx|hx
  · have := crest_count g j x hx hi
    have rel : 8*(countTo a x:ℤ) + 8 = 3*bottom (j+1)+204+38*((j:ℤ)+1) := by
      unfold crest at this
      unfold bottom
      rw [pow_succ,Nat.cast_succ]
      have hp : (j:ℤ) < 250*(5:ℤ)^j := by
        have := five_grows j
        nlinarith
      omega
    omega
  obtain ⟨t,hl,hr,eq⟩ := mesh g lo hx
  have z : 2*(countTo a x:ℤ)-x ≤ 2*(countTo a t:ℤ)-t+16 ∧
      2*(countTo a t:ℤ)-t-16 ≤ 2*(countTo a x:ℤ)-x := by
    rcases le_total x t with ht|ht
    · have := count_lip g ht
      have := count_mono a ht
      omega
    · have := count_lip g ht
      have := count_mono a ht
      omega
  have rel : (crest j:ℤ) + 752 = 4*bottom j + 6*j := by
    unfold crest bottom
    have := bottom_size j
    unfold bottom at this
    have := sq_nonneg (j:ℤ)
    omega
  omega

end SignedGreedy.Six
