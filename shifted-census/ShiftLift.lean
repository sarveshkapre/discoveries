module

public import ShiftLayer

@[expose] public section

/-! The set of weights on which two censuses agree at every level.
Uniform prime jumps enlarge this set, even though each jump gives only
a congruence and depends on the prime. -/
namespace Shift
open Finset
variable {a b d k m n p : ℕ} {f g : Obs} {w : Word}
variable {u v : Word} {q r : Weight}

def Same (u v : Word) (q : Weight) := ∀ n, total q (layer n u) = total q (layer n v)

theorem total_add (q r : Weight) (l : List Word) :
    total (fun j => q j + r j) l = total q l + total r l := by
  induction l with
  | nil => simp
  | cons w l ih => simp only [total_cons, ih]; ring

theorem total_sub (q r : Weight) (l : List Word) :
    total (fun j => q j - r j) l = total q l - total r l := by
  induction l with
  | nil => simp
  | cons w l ih => simp only [total_cons, ih]; ring

theorem total_scale (c : ℤ) (q : Weight) (l : List Word) :
    total (fun j => c * q j) l = c * total q l := by
  induction l with
  | nil => simp
  | cons w l ih => simp only [total_cons, ih]; ring

theorem Same.add (h : Same u v q) (e : Same u v r) :
    Same u v (fun j => q j + r j) := by
  intro n
  rw [total_add, total_add, h n, e n]

theorem Same.sub (h : Same u v q) (e : Same u v r) :
    Same u v (fun j => q j - r j) := by
  intro n
  rw [total_sub, total_sub, h n, e n]

theorem Same.scale (h : Same u v q) (c : ℤ) :
    Same u v (fun j => c * q j) := by
  intro n
  rw [total_scale,total_scale,h n]

theorem Same.change (h : Same u v q) (e : ∀ j, q j = r j) : Same u v r :=
  funext e ▸ h

theorem same_sum {k : ℕ} {F : ℕ → Weight} (h : ∀ t < k, Same u v (F t)) :
    Same u v (fun j => ∑ t ∈ range k, F t j) := by
  induction k with
  | zero =>
    simp only [range_zero, sum_empty]
    have z (l : List Word) : total (fun _ => 0) l = 0 := by
      induction l with
      | nil => rfl
      | cons w l ih => simp [ih]
    intro n
    rw [z,z]
  | succ k ih =>
    exact ((ih (fun t ht => h t (by omega))).add (h k (by omega))).change
      (fun j => (sum_range_succ (fun t => F t j) k).symm)

theorem lift_sum (l : List Word) (h : ∀ t ∈ l, f t ≡ q t.length [ZMOD (p:ℤ)]) :
    (l.map f).sum ≡ total q l [ZMOD (p:ℤ)] := by
  induction l with
  | nil => exact Int.ModEq.refl _
  | cons t l ih =>
    rw [List.map_cons,List.sum_cons,total_cons]
    exact (h t (by simp)).add (ih (fun v hv => h _ (.tail _ hv)))

theorem lift_level (g : Good w) (s : Small d w) (b : d+n ≤ m)
    (e : ∀ t, Good t → Small m t → walk k (obs q) t ≡ r t.length [ZMOD (p:ℤ)]) :
    total q (layer (n+k) w) ≡ total r (layer n w) [ZMOD (p:ℤ)] := by
  rw [← census_sum q g, walk_add, along_layer ((obs_alt q).walk _) g]
  apply lift_sum
  intro t ht
  obtain ⟨gt,st⟩ := layer_bound g s ht
  exact e _ gt (st.weaken b)

theorem unbounded_eq {x y : ℤ} (d : ℕ)
    (h : ∀ m ≥ d, (2*m+1).Prime → x ≡ y [ZMOD ((2*m+1:ℕ):ℤ)]) : x = y := by
  by_contra e
  obtain ⟨p,b,hp⟩ := Nat.exists_infinite_primes (2*d+3+(y-x).natAbs)
  obtain ⟨m,rfl⟩ := hp.odd_of_ne_two (by omega)
  have D := Int.natAbs_dvd_natAbs.mpr (Int.modEq_iff_dvd.mp (h m (by omega) hp))
  rw [Int.natAbs_natCast] at D
  have l := Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr (Ne.symm e))) D
  omega

theorem Same.jump (h : Same u v q) (gu : Good u) (gv : Good v)
    (J : ℕ → Weight → Weight) (K : ℕ → ℕ)
    (proj : ∀ m, (2*m+1).Prime → ∀ t, Good t → Small m t →
      walk (K m) (obs q) t ≡ J m q t.length [ZMOD ((2*m+1:ℕ):ℤ)])
    {c : ℤ} (hc : c ≠ 0)
    (low : ∀ m, Same u v (fun j => J m q j - c * r j)) : Same u v r := by
  obtain ⟨d,du⟩ := bound u
  obtain ⟨b,bv⟩ := bound v
  intro n
  apply mul_left_cancel₀ hc
  apply unbounded_eq (d+b+n)
  intro m hm hp
  have U := lift_level (n:=n) gu du (show d+n≤m by omega) (proj m hp)
  have V := lift_level (n:=n) gv bv (show b+n≤m by omega) (proj m hp)
  rw [h (n+K m)] at U
  have cgr := U.symm.trans V
  have E := low m n
  rw [total_sub,total_sub,total_scale,total_scale] at E
  rw [Int.modEq_iff_dvd] at cgr ⊢
  rwa [show c * total r (layer n v) - c * total r (layer n u) =
      total (J m q) (layer n v) - total (J m q) (layer n u) by omega]

end Shift
