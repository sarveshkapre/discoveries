import Expressions

open Polynomial GreedyQuasipolynomial GreedyQuasipolynomial.BoundedPresburger
namespace BoundedGreedy

open Expr
noncomputable section

variable {k G n t h w : ℕ}

def Model (G : ℕ) (d : StepPolynomials k) (t h : ℕ) : Prop :=
  0 < d.scale ∧ d.h.eval (t:ℤ)=(h:ℤ) ∧
  (∀ i, (d.weights i).eval (t:ℤ)=(d.scale:ℤ)*(weights G h k i:ℤ)) ∧
  d.last.eval (t:ℤ)=(d.scale:ℤ)*(gamma G h k:ℤ)

theorem holds_and (f g : Formula n) (t w : ℕ) (v : VectorN n) :
    Holds (.and f g) t w v ↔ Holds f t w v ∧ Holds g t w v := Iff.rfl

theorem holds_not (f : Formula n) (t w : ℕ) (v : VectorN n) :
    Holds (.not f) t w v ↔ ¬ Holds f t w v := Iff.rfl

theorem holds_ex {m : ℕ} (f : Formula (m+n)) (t w : ℕ) (v : VectorN n) :
    Holds (.ex (m:=m) f) t w v ↔
    ∃ u : VectorN m, (∀ i, u i < t^w) ∧ Holds f t w (Fin.append u v) := Iff.rfl

def cost (s : VectorN (G+1)) (l : Fin (G+1) → Fin k → Fin n) (r : Fin (G+1)) :=
  (con (C (s r:ℤ))).plus (total fun i => coord (l r i) 1)

def amount (d : StepPolynomials k) (j : Fin n)
    (s : VectorN (G+1)) (l : Fin (G+1) → Fin k → Fin n) (r : Fin (G+1)) :=
  (coord j (C ((d.scale:ℤ)*(s r:ℤ)))).plus (total fun i => coord (l r i) (d.weights i))

def core (d : StepPolynomials k) (j : Fin n)
    (s : VectorN (G+1)) (l : Fin (G+1) → Fin k → Fin n) : Formula n :=
  .and (every fun r => every fun u =>
          implies (truth (s r=s u))
            (implies (every fun i => (coord (l r i) 1).eq (coord (l u i) 1)) (truth (r=u))))
    (.and (every fun r => (cost s l r).le (con d.h))
      (every fun r => every fun u => (amount d j s l r).eq (amount d j s l u)))

theorem core_spec {d : StepPolynomials k} (hd : Model G d t h)
    (j : Fin n) (s : VectorN (G+1)) (l : Fin (G+1) → Fin k → Fin n) (v : VectorN n) :
    Holds (core d j s l) t w v ↔ Clash h (weights G h k) (v j) s (fun r i => v (l r i)) := by
  have hcost (r : Fin (G+1)) : run (cost s l r) t v =
      ((s r + wt (fun i => v (l r i)) : ℕ):ℤ) := by
    simp [cost,wt]
  have hvalue (r : Fin (G+1)) : run (amount d j s l r) t v =
      (d.scale:ℤ)*((s r*v j + val (weights G h k) (fun i => v (l r i)) : ℕ):ℤ) := by
    simp only [amount,run_plus,run_coord,eval_C,run_total,hd.2.2.1,val]
    push_cast
    rw [mul_add,Finset.mul_sum,mul_assoc]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hne : (d.scale:ℤ) ≠ 0 := by exact_mod_cast hd.1.ne'
  simp only [core,holds_and,holds_every,holds_implies,holds_truth,holds_eq,hvalue,
    mul_right_inj' hne,holds_le,hcost,run_con,hd.2.1,run_coord,eval_one,one_mul,
    Nat.cast_inj,Nat.cast_le,Clash]

abbrev rows (G k : ℕ) := Fin (G+1) × Fin k
abbrev size (G k : ℕ) := Fintype.card (rows G k)
def idx (G k : ℕ) := Fintype.equivFin (rows G k)

def collision (d : StepPolynomials k) (j : Fin n) (s : VectorN (G+1)) : Formula n :=
  .ex (m:=size G k) (core d (Fin.natAdd (size G k) j) s
    (fun r i => Fin.castAdd n (idx G k (r,i))))

theorem collision_spec {d : StepPolynomials k} (hd : Model G d t h) (hhw : h < t^w)
    (j : Fin n) (s : VectorN (G+1)) (v : VectorN n) :
    Holds (collision d j s) t w v ↔ ∃ a, Clash h (weights G h k) (v j) s a := by
  simp only [collision,holds_ex,core_spec hd,Fin.append_right,Fin.append_left]
  constructor
  · rintro ⟨u,_,hc⟩
    exact ⟨_,hc⟩
  · rintro ⟨a,ha⟩
    let f (q : Fin (size G k)) := a ((idx G k).symm q).1 ((idx G k).symm q).2
    refine ⟨f,?_,by simpa [f] using ha⟩
    intro q
    let r := ((idx G k).symm q).1
    let i := ((idx G k).symm q).2
    have hsum : a r i ≤ wt (a r) := Finset.single_le_sum (f:=a r)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    change a r i < _
    have := ha.2.1 r
    omega

def eligible (G : ℕ) (d : StepPolynomials k) (j : Fin n) : Formula n :=
  .and ((con (d.last+C (d.scale:ℤ))).le (coord j (C (d.scale:ℤ))))
    (.and ((con (d.h^k)).le (coord j (C (factor G k:ℤ))))
      (every fun s : Fin (G+1) → Fin (cap G k+1) =>
        .not (collision d j (fun r => (s r).val))))

theorem eligible_spec {d : StepPolynomials k} (hd : Model G d t h)
    (hG : 1 ≤ G) (hh : 1 ≤ h) (hhw : h < t^w) (j : Fin n) (v : VectorN n) :
    Holds (eligible G d j) t w v ↔
      h^k ≤ factor G k*v j ∧ Allowed G h (weights G h k) (v j) := by
  have hpos : 0 < (d.scale:ℤ) := by exact_mod_cast hd.1
  have hlast : (d.scale:ℤ)*(gamma G h k:ℤ)+(d.scale:ℤ) ≤ (d.scale:ℤ)*(v j:ℤ) ↔
      last (weights G h k) < v j := by
    rw [← mul_add_one,mul_le_mul_iff_right₀ hpos]
    unfold gamma
    omega
  have hlo : (h:ℤ)^k ≤ (factor G k:ℤ)*(v j:ℤ) ↔ h^k ≤ factor G k*v j := by
    norm_cast
  simp only [eligible,holds_and,holds_le,run_con,run_coord,eval_C,eval_add,eval_pow,
    hd.2.1,hd.2.2.2,hlast,hlo,holds_every,holds_not,collision_spec hd hhw]
  constructor
  · rintro ⟨hx,hcut,hn⟩
    refine ⟨hcut,hx,?_⟩
    by_contra hb
    obtain ⟨s,a,ha⟩ := (capped hG hh hcut).mp hb
    exact hn s ⟨a,ha⟩
  · rintro ⟨hcut,hx,hgood⟩
    refine ⟨hx,hcut,?_⟩
    rintro s ⟨a,ha⟩
    exact ha.bad hgood

end
end BoundedGreedy
