module

public import SmallGreedy

@[expose] public section

open GreedyQuasipolynomial

namespace A369819

/-- Direct finite check for the three parameters whose radices are too small for the general carry bound. -/
def RawReject (h : ℕ) (s x a c d G : ℤ) : Prop :=
  ∀ P N K L M : Fin (2*h+1),
    let P := (P.val:ℤ)-(h:ℤ)
    let N := (N.val:ℤ)-(h:ℤ)
    let K := (K.val:ℤ)-(h:ℤ)
    let L := (L.val:ℤ)-(h:ℤ)
    let M := (M.val:ℤ)-(h:ℤ)
    max P 0+mass N K L M ≤ (h:ℤ) →
    s+max (-P) 0+mass (-N) (-K) (-L) (-M) ≤ (h:ℤ) →
    s*x ≠ P*G+N*d+K*c+L*a+M

instance (h : ℕ) (s x a c d G : ℤ) : Decidable (RawReject h s x a c d G) := by
  unfold RawReject
  infer_instance

theorem raw_reject_sound {h : ℕ} {s x a c d G P N K L M : ℤ}
    (hs : 1 ≤ s) (hv : RawReject h s x a c d G)
    (hp : max P 0+mass N K L M ≤ (h:ℤ))
    (hn : s+max (-P) 0+mass (-N) (-K) (-L) (-M) ≤ (h:ℤ)) :
    s*x ≠ P*G+N*d+K*c+L*a+M := by
  have pos (z : ℤ) := le_max_left z 0
  have zero (z : ℤ) := le_max_right z 0
  unfold mass at hp hn
  have bounds :
      (-(h:ℤ) ≤ P ∧ P ≤ h) ∧ (-(h:ℤ) ≤ N ∧ N ≤ h) ∧ (-(h:ℤ) ≤ K ∧ K ≤ h) ∧
      (-(h:ℤ) ≤ L ∧ L ≤ h) ∧ (-(h:ℤ) ≤ M ∧ M ≤ h) := by
    have pP := pos P
    have pN := pos N
    have pK := pos K
    have pL := pos L
    have pM := pos M
    have nP := pos (-P)
    have nN := pos (-N)
    have nK := pos (-K)
    have nL := pos (-L)
    have nM := pos (-M)
    have zP := zero P
    have zN := zero N
    have zK := zero K
    have zL := zero L
    have zM := zero M
    have nzP := zero (-P)
    have nzN := zero (-N)
    have nzK := zero (-K)
    have nzL := zero (-L)
    have nzM := zero (-M)
    omega
  let choose (z : ℤ) (hz : -(h:ℤ) ≤ z ∧ z ≤ h) : Fin (2*h+1) :=
    ⟨(z+(h:ℤ)).toNat,by omega⟩
  have hchoose (z : ℤ) (hz : -(h:ℤ) ≤ z ∧ z ≤ h) : ((choose z hz).val:ℤ)-(h:ℤ)=z := by
    dsimp only [choose]
    omega
  obtain ⟨p,n,k,l,m⟩ := bounds
  have H := hv (choose P p) (choose N n) (choose K k) (choose L l) (choose M m)
  simp only [hchoose] at H
  exact H hp hn

theorem minimum_from_raw {h x : ℕ} (hh : 1 ≤ h)
    (ha : Admissible h (positivePrefix h 5) x)
    (hb : ∀ y : ℕ, g h 5 < y → y < x → ∃ s ps ns, CountsCollision h 5 y s ps ns) :
    g h 6 = x := by
  apply le_antisymm (g_le_of_admissible ha)
  by_contra! hlt
  have hmon : g h 5 < g h 6 := (g_strictMono hh) (by decide)
  obtain ⟨s,ps,ns,hc⟩ := hb (g h 6) hmon hlt
  exact (admissible_iff_no_counts hh hmon).mp (g_succ_admissible hh 5) s ps ns hc

end A369819

#print axioms A369819.raw_reject_sound
