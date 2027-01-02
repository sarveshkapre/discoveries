import Sharing.Grid.Projection
import Sharing.Star.Online

/-! # A large pool before the first nonempty report

At one center, fix every required member of a line except for one
position in a designated color. Everybody outside the center's color
and the fixed set can still be assigned one of these positions.
-/
namespace Layered
open Finset Hyper CsirmazAudit
noncomputable section
open scoped Classical
variable {r k h n : ℕ} [NeZero h] (e : Site r k h ≃ Fin n)

/-- The marked leaves in color i on lines through the center in color l. -/
def leaves (i l : Fin r) (b : Address k h) : Edge n :=
  univ.image fun j : Direction k ↦ e (i,b + shift j ((i.val:ZMod h) - (l.val:ZMod h)))

/-- All other old participants needed for those lines. -/
def fixed (i l : Fin r) (b : Address k h) : Edge n :=
  (((univ.erase i).erase l) ×ˢ (univ : Finset (Direction k))).image fun p ↦
    e (p.1,b + shift p.2 ((p.1.val:ZMod h) - (l.val:ZMod h)))

def pool (i l : Fin r) (b : Address k h) := background e i l univ \ fixed e i l b

variable {i l : Fin r} (b : Address k h)

omit [NeZero h] in
theorem marked (w : Wide r h) (il : i ≠ l) : #(leaves e i l b) = k+2 := by
  rw [leaves,card_image_of_injective]
  · simp [Direction]
  intro a c eq
  exact shift_injective (w.distinct il.symm).1 (add_left_cancel (congrArg Prod.snd (e.injective eq)))

omit [NeZero h] in
theorem fixed_size (il : i ≠ l) : #(fixed e i l b) ≤ (r-2)*(k+2) := by
  refine card_image_le.trans ?_
  rw [card_product,card_erase_of_mem (mem_erase.mpr ⟨il.symm,mem_univ l⟩),
    card_erase_of_mem (mem_univ i)]
  simp [Direction]
  omega

theorem fixed_old (i l : Fin r) : fixed e i l b ⊆ background e i l univ := by
  intro v hv
  obtain ⟨⟨a,j⟩,h,rfl⟩ := mem_image.mp hv
  exact (in_background e _ _).mpr ⟨(mem_erase.mp (mem_product.mp h).1).1,
    fun _ ↦ mem_univ _⟩

omit [NeZero h] in
theorem fixed_avoid (i l : Fin r) (a : Address k h) : e (i,a) ∉ fixed e i l b := by
  intro m
  obtain ⟨⟨c,j⟩,u,hc⟩ := mem_image.mp m
  have cl := (mem_erase.mp (mem_product.mp u).1).2
  exact (mem_erase.mp cl).1 (congrArg Prod.fst (e.injective hc))

theorem all_size (i l : Fin r) : #(background e i l univ) = (r-1)*h^(k+1) := by
  have eq : background e i l univ =
      ((univ.erase l) ×ˢ (univ : Finset (Address k h))).map e.toEmbedding := by
    ext p
    obtain ⟨⟨a,z⟩,rfl⟩ := e.surjective p
    simp
  rw [eq,card_map,card_product,card_erase_of_mem (mem_univ l),card_univ,
    Fintype.card_fin,card_univ,address_count]

theorem room (il : i ≠ l) :
    (r-1)*h^(k+1) ≤ #(pool e i l b) + (r-2)*(k+2) := by
  rw [pool,card_sdiff_of_subset (fixed_old e b i l),all_size]
  have bound := fixed_size e b il
  omega

theorem available (il : i ≠ l) : leaves e i l b ⊆ pool e i l b := by
  intro v m
  obtain ⟨j,_,rfl⟩ := mem_image.mp m
  exact mem_sdiff.mpr ⟨(left e il).mpr (mem_univ _),fixed_avoid e b i l _⟩

end
end Layered
