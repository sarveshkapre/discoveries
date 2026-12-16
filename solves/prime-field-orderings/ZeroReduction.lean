import CycleCut
import InverseBudget

/-! The two resource bounds are simultaneous. Neither the cardinality
nor the number of elements missing their negative may increase. -/
namespace PrimeWalk

def Good {G : Type} [AddCommGroup G] [DecidableEq G] (A : Finset G) :=
  ∃ l : List G, l.Nodup ∧ l.toFinset = A ∧ Valid l

section
variable {G : Type} [AddCommGroup G] [DecidableEq G]

theorem total_eq {l : List G} {A : Finset G} (hn : l.Nodup) (he : l.toFinset = A) :
    l.sum = ∑ x ∈ A, x := by
  rw [← he, List.sum_toFinset (fun x => x) hn]
  simp

theorem swap_back {A : Finset G} {x y : G} (hx : x ∈ A) (hy : y ∉ A)
    (hz : (∑ z ∈ insert y (A.erase x), z) = 0)
    (hg : Good (insert y (A.erase x))) : Good A := by
  obtain ⟨l,hn,he,hv⟩ := hg
  have ht := (total_eq hn he).trans hz
  have hym : y ∈ l := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self ..)
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp hym
  rw [show a ++ y::b = (a ++ [y]) ++ b by simp] at ht hv hn he
  have hv' := rotate_valid ht hv
  have hp : ((a ++ [y]) ++ b).Perm ((b ++ a) ++ [y]) := by
    rw [List.append_assoc b]
    exact List.perm_append_comm
  have ht' := hp.sum_eq.symm.trans ht
  rw [← List.append_assoc] at hv'
  have hn' := hp.nodup_iff.mp hn
  have he' : (b ++ a).toFinset = A.erase x := by
    have hm : y ∉ (b ++ a).toFinset := by
      intro h
      exact (List.nodup_append.mp hn').2.2 y (List.mem_toFinset.mp h) y (by simp) rfl
    have hh : insert y (b ++ a).toFinset = insert y (A.erase x) := by
      rw [← he]
      ext z
      simp only [Finset.mem_insert, List.mem_toFinset, hp.mem_iff]
      simp [or_comm, or_assoc]
    have h' : y ∉ A.erase x := fun h => hy (Finset.mem_of_mem_erase h)
    simpa only [Finset.erase_insert hm, Finset.erase_insert h'] using
      congrArg (fun C : Finset G => C.erase y) hh
  refine ⟨x :: (b ++ a), List.nodup_cons.mpr ⟨?_,(List.nodup_append.mp hn').1⟩,?_,
    cut_last ht' hv'⟩
  · rw [← List.mem_toFinset, he']
    exact Finset.notMem_erase _ _
  · rw [List.toFinset_cons,he', Finset.insert_erase hx]
end

variable {p : ℕ} [Fact p.Prime]

theorem append_removed {A : Finset (ZMod p)} {u : ZMod p}
    (h0 : 0 ∉ A) (hu : u ∈ A) (hz : (∑ x ∈ A.erase u, x) = 0)
    (hg : Good (A.erase u)) : Good A := by
  obtain ⟨l,hn,he,hv⟩ := hg
  have ht := (total_eq hn he).trans hz
  have hu0 : u ≠ 0 := fun h => h0 (h ▸ hu)
  have hnot : u ∉ l := by rw [← List.mem_toFinset, he]; simp
  by_cases hl : l = []
  · subst l
    refine ⟨[u], by simp, ?_, by simp [Valid,walk]⟩
    rw [← Finset.insert_erase hu, ← he]
    simp
  let S := (walk 0 l).toFinset
  have hs : S.Nonempty := by
    cases l with
    | nil => contradiction
    | cons x l => exact ⟨0+x, List.mem_toFinset.mpr (by simp [walk])⟩
  have hg : ∃ b, b ∉ S := by
    by_contra! hall
    have hle : (insert u l.toFinset).card ≤ S.card :=
      Finset.card_le_card (fun _ _ => hall _)
    have heq : S.card = l.length := by
      unfold S
      rw [List.toFinset_card_of_nodup hv, walk_length]
    rw [Finset.card_insert_of_notMem (by simpa using hnot),
        List.toFinset_card_of_nodup hn,heq] at hle
    omega
  obtain ⟨x,hx,hout⟩ := boundary hu0 hs hg
  obtain ⟨t,hp,hw⟩ := insert_after ht hv (List.mem_toFinset.mp hx)
    (fun h => hout (List.mem_toFinset.mpr h))
  have hn' : (t ++ [u]).Nodup := by
    refine List.nodup_append.mpr ⟨hp.nodup_iff.mpr hn,by simp,?_⟩
    intro a ha b hb h
    rw [List.mem_singleton.mp hb] at h
    exact hnot (h ▸ hp.mem_iff.mp ha)
  refine ⟨t ++ [u],hn',?_,hw⟩
  have hte : t.toFinset = A.erase u := by
    rw [← he]
    ext z
    simp only [List.mem_toFinset, hp.mem_iff]
  simp [hte, Finset.insert_erase hu]

theorem reduce {A : Finset (ZMod p)} (htwo : (2 : ZMod p) ≠ 0) (h0 : 0 ∉ A)
    (h : ∀ B : Finset (ZMod p), 0 ∉ B → B.card ≤ A.card →
      (single B).card ≤ (single A).card → (∑ b ∈ B, b) = 0 → Good B) : Good A := by
  let s := ∑ x ∈ A, x
  by_cases hs : s = 0
  · exact h A h0 le_rfl le_rfl hs
  obtain ⟨u,hu,hout⟩ := boundary (neg_ne_zero.mpr hs) (nonempty_single A htwo hs)
    ⟨0, fun hz => h0 (in_single.mp hz).1⟩
  obtain ⟨hm,hn⟩ := in_single.mp hu
  let v := u-s
  have hvu : v ∉ single A := by simpa only [v,sub_eq_add_neg] using hout
  have replace (x y : ZMod p) (hx : x ∈ A) (hy : y ∉ A) (hy0 : y ≠ 0)
      (he : y = x-s) (hc : (single (insert y (A.erase x))).card ≤ (single A).card) :
      Good A := by
    have hb : y ∉ A.erase x := fun hp => hy (Finset.mem_of_mem_erase hp)
    have hz : (∑ b ∈ insert y (A.erase x), b) = 0 := by
      rw [Finset.sum_insert hb, Finset.sum_erase_eq_sub hx, he]
      unfold s
      abel
    refine swap_back hx hy hz (h _ ?_ ?_ hc hz)
    · simp [Ne.symm hy0,h0]
    · rw [Finset.card_insert_of_notMem hb, Finset.card_erase_add_one hx]
  by_cases hv : v = 0
  · have hz : (∑ b ∈ A.erase u, b) = 0 := by
      rw [Finset.sum_erase_eq_sub hm]
      exact sub_eq_zero.mpr (sub_eq_zero.mp hv).symm
    refine append_removed h0 hm hz (h _ (by simp [h0]) (Finset.card_erase_le ..) ?_ hz)
    rw [erase_single hu]
    exact Finset.card_erase_le ..
  by_cases hi : v ∈ A
  · have ha : -v ∈ A := by
      by_contra hnv
      exact hvu (in_single.mpr ⟨hi,hnv⟩)
    exact replace (-v) (-u) ha hn (neg_ne_zero.mpr (fun e => h0 (e ▸ hm)))
      (by unfold v; abel) (repair_pair hu hi)
  · exact replace u v hm hi hv rfl (new_step hu v)

theorem obstruction {A : Finset (ZMod p)} (htwo : (2 : ZMod p) ≠ 0)
    (h0 : 0 ∉ A) (h : ¬ Good A) :
    ∃ B : Finset (ZMod p), 0 ∉ B ∧ B.card ≤ A.card ∧
      (single B).card ≤ (single A).card ∧ (∑ b ∈ B, b) = 0 ∧ ¬ Good B := by
  by_contra! hn
  exact h (reduce htwo h0 hn)

end PrimeWalk
#print axioms PrimeWalk.swap_back
#print axioms PrimeWalk.append_removed
#print axioms PrimeWalk.obstruction
