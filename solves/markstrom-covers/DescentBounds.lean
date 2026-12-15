import Std

/- Combinatorial accounting for an auxiliary graph of high vertices.
   A list records the back degrees along a degeneracy ordering. -/
namespace Markstrom

theorem deficit_extends (front rest : List Nat)
    (two : ∀ a ∈ rest, a ≤ 2) (d : Nat)
    (h : front.sum + d ≤ 2 * front.length) :
    (front ++ rest).sum + d ≤ 2 * (front ++ rest).length := by
  have aux : rest.sum ≤ 2 * rest.length := by
    clear h
    induction rest with
    | nil => simp
    | cons a t ih =>
      have ha := two a (by simp)
      have ht := ih (fun x hx => two x (List.mem_cons_of_mem _ hx))
      simp only [List.sum_cons,List.length_cons]
      omega
  rw [List.sum_append,List.length_append]
  omega

theorem cubic_count (h x y t d : Nat)
    (incidences : 4 * h ≤ 2 * x + y) (population : x + y ≤ t)
    (sparse : x + d ≤ 2 * h) :
    3 * h + d ≤ h + t := by omega

theorem prefix_bound (h x y t d : Nat) (front rest : List Nat)
    (two : ∀ a ∈ rest, a ≤ 2) (threshold : front.sum + d ≤ 2 * front.length)
    (verts : (front ++ rest).length = h) (edges : (front ++ rest).sum = x)
    (incidences : 4 * h ≤ 2 * x + y) (population : x + y ≤ t) :
    3 * h + d ≤ h + t := by
  have hd := deficit_extends front rest two d threshold
  rw [verts, edges] at hd
  exact cubic_count h x y t d incidences population hd

theorem support_bound (m c s a : Nat) (small : c ≤ s)
    (incidences : 3 * s = 2 * a) (fits : a ≤ m) :
    2 * ((3 * c + 1) / 2) ≤ 2 * m := by omega

theorem puncture_bound (delta inside outside : Nat) (din : inside ≤ delta)
    (first : delta ≤ inside + outside)
    (second : delta ≤ delta - inside + outside) :
    (delta + 1) / 2 ≤ outside := by omega

#print axioms prefix_bound
#print axioms support_bound
#print axioms puncture_bound
end Markstrom
