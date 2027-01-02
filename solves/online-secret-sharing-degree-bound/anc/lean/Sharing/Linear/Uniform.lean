import Sharing.Linear.Format

/-! # One linear policy gives a perfect finite dealer
-/
namespace OnlineLinear
open Module Hyper
noncomputable section
open scoped Classical

variable {F V U K R : Type} [Field F]
  [AddCommGroup V] [Module F V] [AddCommGroup U] [Module F U]
  [AddCommGroup K] [Module F K] [AddCommGroup R] [Module F R]

variable {n d k p b : ℕ} [NeZero n] [Fintype K] [Fintype R] [Fintype F]
variable (D : Scheme F n (K × R) (Fin b → F) K)

def emit (a : Report n) (s : K) (r : R) : Fin b → F := D.send a (s,r)

theorem symbols_for {P : Family n → Prop} (key : D.key = LinearMap.fst F K R)
    (work : ∀ T, P T → D.Works T b)
    (bk : 2 ≤ Fintype.card K) (size : Fintype.card K = Fintype.card F ^ k)
    (save : b = d*k-p) : SymbolBound P d (Fintype.card F) k p := by
  refine ⟨uniformPolicy (emit D),size,uniform_mass _,fun T h ↦ ⟨?_,?_⟩⟩
  · apply perfect_of_translation _ bk
    · rintro I ⟨e,he,sub⟩ s t r u a
      have v := (work T h).recover e he ((s,r)-(t,u)) fun i hi ↦ by
        rw [map_sub,sub_eq_zero]
        exact a i (sub hi)
      rw [key,LinearMap.fst_apply,Prod.fst_sub] at v
      exact sub_eq_zero.mp v
    intro I no s t
    obtain ⟨⟨k',u⟩,e,m⟩ := (work T h).hide I no (t-s)
    rw [key,LinearMap.fst_apply] at e
    change k' = t-s at e
    subst k'
    refine ⟨u,fun r i hi ↦ ?_⟩
    have q : (t,r+u) = (s,r)+(t-s,u) := Prod.ext (by simp) rfl
    change D.read T i (s,r) = D.read T i (t,r+u)
    rw [q,map_add,m i hi,add_zero]
  intro i
  change Fintype.card (Fin b → F) ≤ _
  simp only [Fintype.card_fun,Fintype.card_fin,save,le_refl]

theorem symbols (key : D.key = LinearMap.fst F K R) (work : D.Uniform d b)
    (bk : 2 ≤ Fintype.card K) (size : Fintype.card K = Fintype.card F ^ k)
    (save : b = d*k-p) : SymbolBound (n:=n) (fun T ↦ Valid T d) d (Fintype.card F) k p :=
  symbols_for D key work bk size save

end
end OnlineLinear
