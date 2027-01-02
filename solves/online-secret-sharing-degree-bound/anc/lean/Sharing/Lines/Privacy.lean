import Sharing.Lines.Shift

/-! # A single translation preserves every observed symbol, in every order. -/
namespace Ordinary
open Hyper Finset
open Slope (offset)
noncomputable section
open scoped Classical
variable {n : ℕ} [NeZero n] {d h : ℕ} {T : Family n} {e f p : Edge n} {u v w t : Fin n}
variable {F : Type} [Field F] {z : Fin n → F}
variable {I : Edge n} {s s' : Key F h} {r r' : Seed F n d h} {l : Fin h}

variable {x : Key F h} {P : Adjust F n h}

omit [NeZero n] in
theorem proj_add (z : Fin n → F) (s x : Key F h) (v : Fin n) (l : Fin h) :
    proj z (s+x) v l = proj z s v l + proj z x v l := by
  simp only [proj,Prod.fst_add,Prod.snd_add,Pi.add_apply]; ring

theorem alt_tick (g : Valid T d) (he : e ∈ T) (hu : u ∈ prev e)
    (r : Seed F n d h) (P : Adjust F n h) (l : Fin h) :
    ticket T (r + alt z T I x P d) u e l = ticket T r u e l + P e l u := by
  simp only [ticket,Prod.snd_add,Pi.add_apply,alt,used g he hu]

theorem Plan.alt_left (a : Plan z T I x P) (g : Valid T d) (he : e ∈ T)
    (r : Seed F n d h) (l : Fin h) :
    leftSum T (r + alt z T I x P d) e l =
      leftSum T r e l + if last e ∈ I then proj z x (last e) l else 0 := by
  rw [← a.left e he l,leftSum,leftSum,←sum_add_distrib]
  exact sum_congr rfl (fun _ hu ↦ alt_tick g he hu r P l)

theorem Plan.alt_anchor (a : Plan z T I x P) (g : Valid T d)
    (r : Seed F n d h) (u : Fin n) (l : Fin h) :
    anchor z T (s+x) (r+alt z T I x P d) u l =
      anchor z T s r u l + offset z I (x.1 l) (x.2 l) u := by
  rw [anchor,anchor,proj_add]
  by_cases b : (back T u).Nonempty
  · have lft : first T u ∈ back T u := selected b
    obtain ⟨he,k⟩ := in_back.mp lft
    rw [if_pos b,if_pos b,a.alt_left g he,k]
    by_cases t : u ∈ I <;> simp only [offset,proj,t,↓reduceIte] <;> ring
  · rw [if_neg b,if_neg b]
    simp only [Prod.fst_add,Pi.add_apply,alt]
    by_cases t : u ∈ I <;> simp only [offset,proj,t,↓reduceIte] <;> ring

theorem Plan.alt_right (a : Plan z T I x P) (g : Valid T d) (he : e ∈ T)
    (hv : last e ∈ I) (s : Key F h) (r : Seed F n d h) (l : Fin h) :
    rightSum z T (s+x) (r+alt z T I x P d) e l = rightSum z T s r e l + x.2 l := by
  conv_rhs => arg 2; rw [← a.right e he hv l]
  rw [rightSum,rightSum,←sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [a.alt_anchor g,alt_tick g he hi,←add_div]
  congr 1
  abel

theorem Plan.alt_output (a : Plan z T I x P) (g : Valid T d) (he : e ∈ T)
    (hv : last e ∈ I) (s : Key F h) (r : Seed F n d h) (j : Bool) (l : Fin h) :
    output z T s r e j l = output z T (s+x) (r+alt z T I x P d) e j l := by
  simp only [output,a.alt_left g he,proj_add,a.alt_right g he hv,if_pos hv,
    Prod.snd_add,Pi.add_apply,add_sub_add_right_eq_sub]

theorem Plan.secure (a : Plan z T I x P) (g : Valid T d) (s : Key F h) (r : Seed F n d h) :
    Same z T I s (s+x) r (r+alt z T I x P d) := by
  intro v hv y hy
  rcases y with l|⟨j,l⟩|⟨e,i,l⟩
  · simp only [symbol,proj_add,Prod.fst_add,Pi.add_apply,alt,if_pos hv,add_sub_add_right_eq_sub]
  · simp only [symbol,alt,Prod.snd_add,Pi.add_apply,a.fixed_delta hv,add_zero]
  · simp only [positions,inr_mem_disjSum] at hy
    obtain ⟨he,k⟩ := in_back.mp ((mem_product.mp hy).1)
    exact a.alt_output g he (by rwa [k]) s r i l

theorem hide (inj : Function.Injective z) (g : Valid T d)
    (no : ¬wins T I) (s s' : Key F h) :
    ∃ f : Seed F n d h, ∀ r, Same z T I s s' r (r+f) := by
  obtain ⟨P,a⟩ := has_plan inj no (s'-s)
  refine ⟨alt z T I (s'-s) P d,fun r ↦ ?_⟩
  simpa only [add_sub_cancel] using a.secure g s r

end
end Ordinary
