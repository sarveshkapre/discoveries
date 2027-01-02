import Sharing.Sharp.Repeated

/-! # When a projected row has only one hidden contributor
-/
namespace Incidence
open Hyper Finset
open Extra (Links Early)
noncomputable section
open scoped Classical

variable {n : ℕ} [NeZero n] {T : Family n} {e f g p I : Edge n}
  {i j k v w : Fin n} {F : Type} [Field F]

theorem no_old (h : Valid T 2) (he : e ∈ T) (hf : f ∈ T) (ne : e ≠ f)
    (ie : i ∈ e) (jf : i ∈ f) (t : last e ≤ last f) : ¬ old T i e := by
  rintro ⟨r,hr,ir,lt⟩
  rcases only_two h he hf ne ie jf hr ir with rfl|rfl
  · exact lt_irrefl _ lt
  exact t.not_gt lt

theorem Thin.not_links (a : Thin T v) : ¬Links T v := by
  intro b
  rcases a with t|t
  · exact (by decide : (1 : ℕ) ≠ 2) (b.1.symm.trans t)
  exact t.1.1 b.2

theorem Thin.points (a : Thin T v) (m : e ∈ back T v) :
    Incidence.points T e = prev e := by
  rw [Incidence.points, advancing m, if_neg a.not_links]

theorem not_both (h : Links T v) : ¬Thin T v := fun a ↦ a.not_links h

theorem alone_total (s : Thin T (last e)) (m : prev e \ I = {i})
    (a : ¬old T i e) (x : Changes F n) (z : Fin n → F) :
    total z T I e x = x.1 i := by
  have b : hidden T I e = {i} := by rwa [hidden,points,if_neg s.not_links]
  have c : spenders T I e = ∅ := by simp [spenders,b,Uses,a]
  have u : inside T I e = ∅ := by
    apply eq_empty_of_forall_notMem
    intro q hq
    obtain ⟨k,o⟩ := mem_filter.mp hq
    unfold internal at k
    split at k
    · obtain ⟨j,hj,l,hl,ne,rfl⟩ := Extra.crossing.mp k
      have z (w) (hw : w ∈ singles T e) (t : w ∉ I) : w = i :=
        mem_singleton.mp (m ▸ mem_sdiff.mpr ⟨(mem_filter.mp hw).1,t⟩ : w ∈ ({i} : Edge n))
      exact ne ((z _ hj (o _ (by simp))).trans (z _ hl (o _ (by simp))).symm)
    exact notMem_empty _ k
  simp only [total,b,c,u,sum_singleton,sum_empty,add_zero]

def Fits (T : Family n) (I : Edge n) (z : Fin n → F) (β : Plane F) (x : Changes F n) :=
  ∀ e, observe T I e F (total z T I e x) = observe T I e F β

theorem Fits.charge {β : Plane F} {x : Changes F n} {z : Fin n → F}
    (ok : Fits T I z β x) (s : Thin T v) (m : e ∈ back T v) (hv : v ∈ I)
    (a : ¬old T i e) (l : prev e \ I = {i}) :
    along (slope T e F) (x.1 i) = along (slope T e F) β := by
  have t : Thin T (last e) := by rwa [advancing m]
  have act : Active T I e := ⟨(in_back.mp m).1,Or.inr (by rwa [advancing m])⟩
  have b := ok e
  rw [observe,if_pos act,if_pos t,alone_total t l a] at b
  exact congrArg Prod.snd b

theorem left_missing (no : ¬wins T I) (m : e ∈ back T v) (hv : v ∈ I) :
    (prev e \ I).Nonempty := by
  obtain ⟨i,hi,t⟩ := Hyper.missing no (in_back.mp m).1 (by rwa [advancing m])
  exact ⟨i,mem_sdiff.mpr ⟨hi,t⟩⟩

end
end Incidence
