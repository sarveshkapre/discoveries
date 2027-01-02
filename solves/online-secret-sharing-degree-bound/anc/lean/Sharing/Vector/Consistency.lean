import Sharing.Vector.Opposite

/-! # Solving all hidden equations together

A clique and a disjoint grid can have the same nonempty edge set
only when that set consists of a single edge. Both then request the
same vector. The equality holds before projection.
-/

namespace VectorSharing
open Hyper Finset
open Extra (Early Links)
noncomputable section
open scoped Classical
variable {n : ℕ} [NeZero n] {d : ℕ} {T : Family n} {e f : Day n} {A B p I : Edge n}
    {i j k v w : Fin n}
    {c l : Channel}
    {x y : Cell n} {F : Type} [Field F] {a : Law T I d F}

open Extra (cross only_edge support)

theorem image (a : Active T I e c) :
    (entries T I d (e,c)).image Prod.fst = hole T I e c := by
  rw [entries,if_pos a,image_image]
  exact image_id

theorem grid (h : Simple T I e c) (u : Active T I e c) (q : e.Joint) (β : Vec F) :
    target T I β (e,c) = β := by
  have z : sides T I e c = ∅ := by
    rw [sides,show (L T e c ∩ R T e c) \ I = (L T e c \ I) ∩ (R T e c \ I) by
      ext i; simp; tauto]
    exact disjoint_iff_inter_eq_empty.mp (h.disjoint u q)
  simp [target,u,demand,q,z]

theorem clique (u : Active T I e c) (q : ¬e.Joint) (β : Vec F) :
    target T I β (e,c) = #(L T e c \ I) • β - β := by
  simp [target,u,demand,q,sides,←on_diagonal q u]

theorem mixed (h : Simple T I e c) (k : Simple T I f l)
    (u : Active T I e c) (v : Active T I f l)
    (ne : (hole T I e c).Nonempty) (eq : hole T I e c = hole T I f l)
    (q : ¬e.Joint) (r : f.Joint) (β : Vec F) : target T I β (e,c) = target T I β (f,l) := by
  rw [h.full,←on_diagonal q u] at ne eq
  rw [k.full] at eq
  have two := only_edge ne eq (k.disjoint v r)
  rw [grid k v r,clique u q,two,two_smul,add_sub_cancel_right]

theorem simple_due (h : Simple T I e c) (k : Simple T I f l)
    (u : Active T I e c) (v : Active T I f l)
    (ne : (hole T I e c).Nonempty) (eq : hole T I e c = hole T I f l)
    (β : Vec F) : target T I β (e,c) = target T I β (f,l) := by
  have ne' := eq ▸ ne
  by_cases q : e.Joint
  · by_cases r : f.Joint
    · rw [grid h u q,grid k v r]
    exact (mixed k h v u ne' eq.symm r q β).symm
  by_cases r : f.Joint
  · exact mixed h k u v ne eq q r β
  rw [clique u q,clique v r]
  rw [h.full] at eq ne
  rw [k.full] at eq ne'
  have s := congrArg (fun M : Family n ↦ M.biUnion id) eq
  simp only [support ne,support ne'] at s
  simp only [←on_diagonal q u,←on_diagonal r v,union_idempotent] at s
  rw [s]

theorem compatible (g : Valid T d) (hd : 2 ≤ d) (β : Vec F)
    (nz : a.w (e,c) ≠ 0) (nz' : a.w (f,l) ≠ 0)
    (m : x ∈ entries T I d (e,c)) (p : x ∈ entries T I d (f,l)) :
    entries T I d (e,c) = entries T I d (f,l) ∧ target T I β (e,c) = target T I β (f,l) := by
  by_cases ne : e = f
  · subst f; exact same_at_one g hd nz nz' m p β
  have ne : e ≠ f := ne
  have eq : entries T I d (e,c) = entries T I d (f,l) :=
    Subset.antisymm (fun _ ↦ together g hd nz nz' m p ne)
      (fun _ ↦ together g hd nz' nz p m ne.symm)
  have u := (entry.mp m).1
  have v := (entry.mp p).1
  refine ⟨eq,simple_due (simple_at_both g hd nz m p ne) (simple_at_both g hd nz' p m ne.symm)
    u v ⟨_,(entry.mp m).2.1⟩ ?_ β⟩
  rw [←image (d:=d) u,eq,image v]

def Remedy (T : Family n) (I : Edge n) (d : ℕ) (β : Vec F) (r : Cell n → Vec F) :=
  (∀ p, ∀ i ∈ p, i ∈ I → ∀ j, r (p,j) = 0) ∧
  ∀ e c, Active T I e c →
    c.project (∑ p ∈ pairs T e c, r (cell T d e p)) = c.project (demand T I β e c)

theorem repair (g : Valid T d) (hd : 2 ≤ d) (no : ¬ wins T I) (β : Vec F) :
    ∃ r, Remedy T I d β r := by
  obtain ⟨r,solve⟩ := Projected.compatible (entries T I d)
    (fun z ↦ Channel.project (F:=F) z.2) (target T I β) (empty_target no β)
    (fun a i j x ↦ compatible (a:=a) g hd β (e:=i.1) (c:=i.2) (f:=j.1) (l:=j.2) (x:=x))
  let fix (x : Cell n) := if ∀ i ∈ x.1, i ∉ I then r x else 0
  refine ⟨fix,fun p i hi m j ↦ if_neg (fun t ↦ t i hi m),?_⟩
  intro e c a
  have z := solve (e,c)
  simp only [entries,target,a,if_true] at z
  rw [sum_image] at z
  · rw [←z,hole,sum_filter]
    rfl
  intro p _ q _ eq
  exact congrArg Prod.fst eq

end
end VectorSharing
