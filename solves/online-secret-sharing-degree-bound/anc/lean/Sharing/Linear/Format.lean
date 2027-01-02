import Sharing.Linear.Policy
import Sharing.Model.Symbols

/-! # Converting a variable packet format to a fixed ambient vector space
-/
namespace OnlineLinear
open Module Hyper
noncomputable section
open scoped Classical

variable {F V U K R : Type} [Field F]
  [AddCommGroup V] [Module F V] [AddCommGroup U] [Module F U]
  [AddCommGroup K] [Module F K] [AddCommGroup R] [Module F R]

/-- One calculation checks both homogeneity and addition. -/
def ofMix (f : U → V) (h : ∀ (t : F) x y, f (t • x + y) = t • f x + f y) :
    U →ₗ[F] V where
  toFun := f
  map_add' x y := by simpa only [one_smul] using h 1 x y
  map_smul' t x := by
    have e : f 0 = f 0 + f 0 := by simpa only [one_smul,add_zero] using h 1 0 0
    have u : f 0 = 0 := by simpa using (add_left_cancel (show f 0 + f 0 = f 0 + 0 by
      rw [←e,add_zero]))
    simpa only [u,add_zero,RingHom.id_apply] using h t x 0

variable (F V) in
def pad [FiniteDimensional F V] (b : ℕ) : V →ₗ[F] (Fin b → F) :=
  if h : finrank F V ≤ b then
    (finrank_le_iff_exists_linearMap (R:=F) (M:=V) (M':=Fin b → F) |>.mp (by simpa using h)).choose
  else 0

theorem pad_injective [FiniteDimensional F V] {b : ℕ} (h : finrank F V ≤ b) :
    Function.Injective (pad F V b) := by
  unfold pad
  rw [dif_pos h]
  exact (finrank_le_iff_exists_linearMap (R:=F) (M:=V) (M':=Fin b → F)
    |>.mp (by simpa using h)).choose_spec

variable {n b d : ℕ} [NeZero n]
variable {W : Report n → Type} [∀ a, AddCommGroup (W a)] [∀ a, Module F (W a)]
    [∀ a, FiniteDimensional F (W a)]
variable (f : (a : Report n) → K × R →ₗ[F] W a)

def fixed (b : ℕ) : Scheme F n (K × R) (Fin b → F) K :=
  ⟨LinearMap.fst F K R,fun a ↦ (pad F (W a) b).comp (f a)⟩

theorem fixed_works (T : Family n)
    (cost : ∀ i, finrank F (W (report T i)) ≤ b)
    (recover : ∀ e ∈ T, ∀ x, (∀ i ∈ e, f (report T i) x = 0) → x.1 = 0)
    (hide : ∀ I, ¬wins T I → ∀ s, ∃ r, ∀ i ∈ I, f (report T i) (s,r) = 0) :
    (fixed f b).Works T b := by
  refine ⟨fun e he x a ↦ recover e he x (fun i hi ↦ ?_),?_,?_⟩
  · apply pad_injective (cost i)
    rw [map_zero]
    exact a i hi
  · intro I no s
    obtain ⟨r,u⟩ := hide I no s
    refine ⟨(s,r),rfl,fun i hi ↦ ?_⟩
    change pad F _ _ (f (report T i) (s,r)) = _
    rw [u i hi,map_zero]
  intro i
  exact (Submodule.finrank_le _).trans (by simp)

end
end OnlineLinear
