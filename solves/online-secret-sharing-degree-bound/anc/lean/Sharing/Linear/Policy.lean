import Sharing.Linear.Dimension
import Sharing.Model.Policy

/-! # Linear online policies

An element of U is a source word. Secrets and packets are linear images.
Recovery asks for unique determination. Privacy asks to vary the secret freely
while every observed packet is fixed at zero. Addition gives the same property
in any fiber. The cost is the maximum packet rank, even for redundant formats.
-/
namespace OnlineLinear
open Module
noncomputable section
open scoped Classical

variable {F V U W K : Type} [Field F]
  [AddCommGroup V] [Module F V]
  [AddCommGroup U] [Module F U]
  [AddCommGroup W] [Module F W]
  [AddCommGroup K] [Module F K]
variable {n : ℕ} [NeZero n]
open Hyper

structure Scheme (F : Type) [Field F] (n : ℕ)
    (U V K : Type) [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
    [AddCommGroup K] [Module F K] where
  key : U →ₗ[F] K
  send : Report n → U →ₗ[F] V

namespace Scheme
variable (D : Scheme F n U V K)

abbrev read (T : Family n) (i : Fin n) := D.send (report T i)

structure Works (T : Family n) (b : ℕ) : Prop where
  recover : ∀ e ∈ T, ∀ r, (∀ i ∈ e, D.read T i r = 0) → D.key r = 0
  hide : ∀ I, ¬wins T I → ∀ s, ∃ r, D.key r = s ∧ ∀ i ∈ I, D.read T i r = 0
  bound : ∀ i, dim (LinearMap.range (D.read T i)) ≤ b

def Uniform (d b : ℕ) : Prop := ∀ T : Family n, Valid T d → D.Works T b

end Scheme

/- A unique linear determination has a linear decoder, even when the
definition of recovery only asks that the key be determined. -/
omit [NeZero n] in
theorem decoder (f : U →ₗ[F] V) (s : U →ₗ[F] K) (h : ∀ r, f r = 0 → s r = 0) :
    ∃ g : V →ₗ[F] K, ∀ r, g (f r) = s r := by
  obtain ⟨j,e⟩ := f.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (by
      rintro ⟨_,x,rfl⟩
      exact ⟨x,rfl⟩))
  obtain ⟨g,hg⟩ := (s.comp j).exists_extend
  refine ⟨g,fun r ↦ ?_⟩
  have w : f (j (f.rangeRestrict r)) = f r :=
    congrArg Subtype.val (DFunLike.congr_fun e (f.rangeRestrict r))
  have u := h (j (f.rangeRestrict r)-r) (by rw [map_sub,w,sub_self])
  rw [map_sub,sub_eq_zero] at u
  exact (DFunLike.congr_fun hg (f.rangeRestrict r)).trans u

omit [NeZero n] in
theorem three (a b c : U →ₗ[F] V) (s : U →ₗ[F] K)
    (h : ∀ r, a r = 0 → b r = 0 → c r = 0 → s r = 0) :
    ∃ x y z : V →ₗ[F] K, ∀ r, x (a r) + y (b r) + z (c r) = s r := by
  obtain ⟨g,e⟩ := decoder ((a.prod b).prod c) s fun r eq ↦ h r
    (congrArg (fun p ↦ p.1.1) eq) (congrArg (fun p ↦ p.1.2) eq) (congrArg Prod.snd eq)
  let f := g.comp (LinearMap.inl F (V × V) V)
  refine ⟨f.comp (LinearMap.inl F V V),f.comp (LinearMap.inr F V V),
    g.comp (LinearMap.inr F (V × V) V),fun r ↦ ?_⟩
  change g ((a r,0),0) + g ((0,b r),0) + g ((0,0),c r) = _
  simpa only [←map_add,Prod.mk_add_mk,zero_add,add_zero] using
    (show g (((a r,0),0)+((0,b r),0)+((0,0),c r)) = s r by simpa using e r)

end
end OnlineLinear
