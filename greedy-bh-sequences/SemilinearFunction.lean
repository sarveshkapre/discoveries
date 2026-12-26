module

public import Mathlib.ModelTheory.Arithmetic.Presburger.Definability
public import Mathlib.Tactic

@[expose] public section

open Set Pointwise AddSubmonoid
open scoped BigOperators

namespace GreedyQuasipolynomial

/-- An eventual affine formula along every class of a common positive modulus. -/
def EventuallyQuasiAffine {α : Type*} (f : ℕ → α → ℕ) : Prop :=
  ∃ m > 0, ∃ N : ℕ, ∀ r : Fin m, ∃ a b : α → ℚ, ∀ t ≥ N, ∀ j,
    (f (m*t+r.val) j : ℚ) = a j*((m*t+r.val : ℕ) : ℚ)+b j

private theorem semilinear_graph_affine_on_linear {L : Set (ℕ × ℕ)}
    (hl : IsLinearSet L)
    (hfun : ∀ x ∈ L, ∀ y ∈ L, x.1 = y.1 → x.2 = y.2) :
    ∃ a b : ℚ, ∀ x ∈ L, (x.2 : ℚ) = a*(x.1 : ℚ)+b := by
  obtain ⟨b, P, _, rfl⟩ := isLinearSet_iff_exists_fg_eq_vadd.mp hl
  have translate {p : ℕ × ℕ} (hp : p ∈ P) : b+p ∈ b +ᵥ (P : Set (ℕ × ℕ)) :=
    ⟨p, hp, rfl⟩
  by_cases hex : ∃ p ∈ P, 0 < (p : ℕ × ℕ).1
  · obtain ⟨p, hp, hpos⟩ := hex
    have slope {q : ℕ × ℕ} (hq : q ∈ P) : p.1*q.2 = q.1*p.2 := by
      have hq' := translate (P.nsmul_mem hq p.1)
      have hp' := translate (P.nsmul_mem hp q.1)
      have hf : (b+p.1 • q).1 = (b+q.1 • p).1 := by
        simp [nsmul_eq_mul, mul_comm]
      have hs := hfun _ hq' _ hp' hf
      simpa [nsmul_eq_mul] using hs
    refine ⟨(p.2 : ℚ)/(p.1 : ℚ), (b.2 : ℚ)-(p.2 : ℚ)/(p.1 : ℚ)*(b.1 : ℚ), ?_⟩
    rintro x ⟨q,hq,rfl⟩
    have hs : (p.1 : ℚ)*(q.2 : ℚ) = (q.1 : ℚ)*(p.2 : ℚ) := by exact_mod_cast slope hq
    have hpq : (p.1 : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
    change ((b.2+q.2 : ℕ) : ℚ) =
      (p.2 : ℚ)/(p.1 : ℚ)*((b.1+q.1 : ℕ) : ℚ)+
        ((b.2 : ℚ)-(p.2 : ℚ)/(p.1 : ℚ)*(b.1 : ℚ))
    push_cast
    field_simp
    linear_combination hs
  · refine ⟨0, (b.2 : ℚ), ?_⟩
    rintro x ⟨q,hq,rfl⟩
    have hq0 : q.1 = 0 := by
      by_contra h
      exact hex ⟨q,hq,Nat.pos_of_ne_zero h⟩
    have hb : b ∈ b +ᵥ (P : Set (ℕ × ℕ)) := by simpa using translate P.zero_mem
    have hsame := hfun (b+q) (translate hq) b hb (by simp [hq0])
    simp only [zero_mul, zero_add]
    exact_mod_cast hsame

private theorem periodic_add_mul {T : Set ℕ} {N p : ℕ}
    (hp : ∀ n ≥ N, n ∈ T ↔ n+p ∈ T) (n : ℕ) (hn : N ≤ n)
    (d : ℕ) : n ∈ T ↔ n+p*d ∈ T := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h := hp (n+p*d) (by omega)
    rw [Nat.mul_succ, ← add_assoc]
    exact ih.trans h


private theorem semilinear_graph_vector_affine_on_linear {α : Type*}
    {L : Set (ℕ × (α → ℕ))} (hl : IsLinearSet L)
    (hfun : ∀ x ∈ L, ∀ y ∈ L, x.1=y.1 → x.2=y.2) :
    ∃ a b : α → ℚ, ∀ x ∈ L, ∀ j, (x.2 j:ℚ)=a j*(x.1:ℚ)+b j := by
  let pick (j : α) : (ℕ × (α → ℕ)) →+ (ℕ × ℕ) :=
    { toFun := fun x => (x.1,x.2 j)
      map_zero' := rfl
      map_add' := by intros; rfl }
  have he (j : α) : ∃ a b : ℚ, ∀ x ∈ L, (x.2 j:ℚ) = a*(x.1:ℚ)+b := by
    have h := semilinear_graph_affine_on_linear (hl.image (pick j)) (by
      rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ h
      exact congrFun (hfun x hx y hy h) j)
    obtain ⟨a,b,hab⟩ := h
    exact ⟨a,b,fun x hx => hab _ ⟨x,hx,rfl⟩⟩
  choose a b hab using he
  exact ⟨a,b,fun x hx j => hab j x hx⟩

/-- A single-valued semilinear relation with an eventual full domain has eventual affine
formulas on residue classes. The input can be just the eventual part of the graph. -/
theorem semilinear_function_eventually_quasiAffine {α : Type*} (f : ℕ → α → ℕ)
    {G : Set (ℕ × (α → ℕ))}
    (hg : IsSemilinearSet G)
    (hfun : ∀ z ∈ G, z.2 = f z.1)
    (hdom : ∃ N : ℕ, ∀ n ≥ N, (n, f n) ∈ G) :
    EventuallyQuasiAffine f := by
  classical
  obtain ⟨N0, hdom⟩ := hdom
  obtain ⟨S, hlinear, hG⟩ := isSemilinearSet_iff.mp hg
  let I := { L : Set (ℕ × (α → ℕ)) // L ∈ S }
  let T (i : I) : Set ℕ := Prod.fst '' i.val
  let fstHom : (ℕ × (α → ℕ)) →+ ℕ :=
    { toFun := Prod.fst
      map_zero' := rfl
      map_add' := by intros; rfl }
  have hiSub (i : I) : i.val ⊆ G := by
    intro z hz
    rw [hG]
    exact Set.mem_sUnion.mpr ⟨i.val, i.property, hz⟩
  have hproj (i : I) : IsSemilinearSet (T i) :=
    (hlinear _ i.property).isSemilinearSet.image fstHom
  have hper (i : I) : ∃ N, ∃ p > 0, ∀ n ≥ N, n ∈ T i ↔ n+p ∈ T i :=
    Nat.isSemilinearSet_iff_ultimately_periodic.mp (hproj i)
  choose N p hp hper using hper
  let M : ℕ := ∏ i : I, p i
  let K : ℕ := max N0 (Finset.univ.sup N)
  have hM : 0 < M := Finset.prod_pos (fun i _ => hp i)
  have hK (i : I) : N i ≤ K :=
    (Finset.le_sup (f := N) (Finset.mem_univ i)).trans (le_max_right _ _)
  refine ⟨M, hM, K, ?_⟩
  intro r
  have hnK : K ≤ M*K+r.val := by
    have := Nat.mul_le_mul_right K (show 1 ≤ M by omega)
    omega
  have hrX := hdom (M*K+r.val) ((le_max_left _ _).trans hnK)
  rw [hG] at hrX
  obtain ⟨L,hLS,hrL⟩ := Set.mem_sUnion.mp hrX
  let i : I := ⟨L,hLS⟩
  have hi : M*K+r.val ∈ T i := ⟨_, hrL, rfl⟩
  have hdiv : p i ∣ M := Finset.dvd_prod_of_mem p (Finset.mem_univ i)
  obtain ⟨d, hd⟩ := hdiv
  have hclosed (n : ℕ) (hn : K ≤ n) (h : n ∈ T i) : n+M ∈ T i := by
    rw [hd]
    exact (periodic_add_mul (hper i) n ((hK i).trans hn) d).mp h
  have hrec (j : ℕ) : M*K+r.val+M*j ∈ T i := by
    induction j with
    | zero => simpa using hi
    | succ j ih =>
      rw [Nat.mul_succ, ← add_assoc]
      exact hclosed _ (by omega) ih
  obtain ⟨a,b,hab⟩ := semilinear_graph_vector_affine_on_linear (hlinear _ hLS)
    (by
      intro x hx y hy hxy
      rw [hfun x (hiSub i hx), hfun y (hiSub i hy), hxy])
  refine ⟨a,b,?_⟩
  intro t ht j
  have ht' : M*t+r.val ∈ T i := by
    convert hrec (t-K) using 1
    have heq : t = K+(t-K) := by omega
    conv_lhs => rw [heq]
    rw [Nat.mul_add]
    omega
  obtain ⟨x,hx,hfst⟩ := ht'
  have hsnd := hfun x (hiSub i hx)
  have h := hab x hx j
  change x.1 = M*t+r.val at hfst
  rwa [hsnd, hfst] at h

end GreedyQuasipolynomial

#print axioms GreedyQuasipolynomial.semilinear_function_eventually_quasiAffine
