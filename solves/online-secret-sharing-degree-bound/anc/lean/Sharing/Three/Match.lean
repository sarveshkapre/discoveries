import Sharing.Three.Write
import Sharing.Three.Ordinary

/-! # Matching the prescribed changes to the recursive dealer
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
variable {u : Fin n → Plane F} {l a b : Fin n → F} {q : Edge n → F}
variable (x : PlanePlan T I z s.2 u l) (y : ScalarPlan T I s.1 a b q)

def want (T : Family n) (z : Fin n → F) (u : Fin n → Plane F) (l a b : Fin n → F)
    (e : Edge n) (i : Fin n) : ExtraKey F :=
  (rate T e i (a i) (b i), vector z T e i (u i) (l i))

theorem entry_want (h : Shape T) (e : Edge n) (i : Fin n) :
    entry z T (realize T u l a b q) e i (a i,u i) = want T z u l a b e i := by
  simp only [entry,want,read_tilt u l a b q h,read_rate u l a b q h]

theorem last_want (y : Ordinary T e) : want T z u l a b e (last e) = (a (last e),u (last e)) := by
  have f : ¬old T (last e) e := fun m ↦ lt_irrefl _ (old_person m)
  simp [want,vector,rate,solo,inclined,f,scale_one y]

include x y
theorem ordinary_want (h : Shape T) (m : Single T e) :
    (∑ i ∈ e, want T z u l a b e i) + inside T (realize T u l a b q) e = s := by
  apply Prod.ext
  · have eq : ∑ p ∈ inner T e, mask (realize T u l a b q) p = ∑ p ∈ inner T e, q p :=
      sum_congr rfl fun _ p ↦ read_inner u l a b q h p
    simpa only [inside,Prod.fst_add,Prod.fst_sum,want,eq] using y.single e m
  have c := x.2 e ⟨m.1,Or.inl m.2⟩
  rw [area,if_pos (show Ordinary T e from m.2)] at c
  simpa only [inside,Prod.snd_add,Prod.snd_sum,want,add_zero] using c

theorem core_want (h : Shape T) (v : Fin n) :
    core z T s (realize T u l a b q) v = (a v,u v) := by
  induction v using WellFoundedLT.induction with
  | ind v ih =>
    by_cases c : building T v
    case neg => rw [core,dif_neg c]; rfl
    have m : first T v ∈ back T v := selected c.1
    have l' := advancing m
    have he := (in_back.mp m).1
    have o : Ordinary T (first T v) := by rw [Ordinary,l']; exact c.2
    have t := ordinary_want x y h (show Single T (first T v) from ⟨he,o⟩)
    rw [←add_sum_erase _ _ (h.1.mem he),last_want o] at t
    change (a _,u _) + (∑ i ∈ prev (first T v), want T z u l a b (first T v) i)
      + inside T (realize T u l a b q) (first T v) = s at t
    rw [l'] at t
    rw [balance c]
    have eq : ∑ i ∈ prev (first T v), give z T s (realize T u l a b q) (first T v) i =
        ∑ i ∈ prev (first T v), want T z u l a b (first T v) i := by
      refine sum_congr rfl fun i d ↦ ?_
      rw [give,ih _ (previous c d),entry_want h]
    rw [eq,←t]
    abel

end
end Three
