import Sharing.Three.Ordinary
import Sharing.Three.Write

/-! # Which private and shared coordinates can be read
-/
namespace Three
open Hyper Finset Incidence
open Extra (Early)
open ThreeGroups (Shape)
noncomputable section
open scoped Classical

variable {n : ℕ} [NeZero n] {T : Family n} {e f g p I : Edge n}
  {i j k v w : Fin n} {F : Type} [Field F]
variable {z : Fin n → F} {s : ExtraKey F} {r : Tape F n}
namespace Silent
variable (a : Silent z T s r I)
include a

theorem main_zero (m : i ∈ I) : (packet z T s r i).1 = 0 :=
  Prod.ext (a i m (.inl ()) (by simp [places]))
    (Prod.ext (a i m (.inr (.inl false)) (by simp [places]))
      (a i m (.inr (.inl true)) (by simp [places])))

theorem extra_zero (m : i ∈ I) (l : ¬Initial T i) : (packet z T s r i).2 = 0 :=
  Prod.ext (a i m (.inr (.inr (.inl false))) (by simp [places,l]))
    (a i m (.inr (.inr (.inl true))) (by simp [places,l]))

theorem core_zero (m : i ∈ I) (t : ¬Sink T i) : core z T s r i = 0 := by
  simpa only [packet,if_neg t] using a.main_zero m

theorem reserves_zero (m : i ∈ I) (t : ¬Sink T i) (l : ¬Initial T i) : r.2.2 i = 0 := by
  simpa only [packet,if_neg t] using a.extra_zero m l

theorem book_zero (h : Shape T) (m : i ∈ I) (u : Initial T i) (l : Early j) (ne : i ≠ j) :
    book T r i j = 0 :=
  a i m (.inr (.inr (.inr j))) (by simp [places,u,Extra.partners,initial_early h u,l,ne.symm])

theorem mask_zero (h : Shape T) (m : i ∈ I) (u : Initial T i) (l : Initial T j)
    (ne : i ≠ j) (b : ¬FirstPair T {i,j}) : mask r {i,j} = 0 := by
  rw [←same_mask (T:=T) _ ne b]
  exact a.book_zero h m u (initial_early h l) ne

theorem tilt_zero (h : Shape T) (m : i ∈ I) (k : ¬Sink T i) (b : inclined T e i) :
    tilt T r i = 0 := by
  by_cases u : Initial T i
  case neg => simp [tilt,u,a.reserves_zero m k u]
  rw [tilt,if_pos u]
  by_cases x : Mated T i
  · have j := partner_data x
    rw [if_pos x]
    exact a.book_zero h m u (initial_early h (Mated.first ⟨_,j.2,by simp⟩)) j.1
  rw [if_neg x]
  exact a.book_zero h m u (Classical.byContradiction fun l ↦ x (tall_of_last h b.2 l b.1))
    (later_clock u (noninitial h)).ne

theorem spare_zero (h : Shape T) (m : i ∈ I) (k : ¬Sink T i)
    (c : Single T e) (b : solo T e i) : spare T r i = 0 := by
  by_cases u : Initial T i
  case neg => simp [spare,u,a.reserves_zero m k u]
  rw [spare,if_pos u]
  exact a.book_zero h m u (early_clock_one h b.1 c.1 c.2) (later_clock u (noninitial h)).ne

end Silent

end
end Three
