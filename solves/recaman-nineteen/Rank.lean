import Clock
import Sound

namespace WitnessDescent.Reverse.Joint
open Finset
open scoped Classical
noncomputable section

variable {u : ℕ → ℤ} {s a i j t N : ℕ} {q b z v g d : ℤ} {x y : Query}

def Bound (q g : ℤ) (u : ℕ → ℤ) (s : ℕ) :=
  ∀ j ≤ s, q*(u j-u s)+D u j s ≤ g

def AtPoint (u : ℕ → ℤ) (s a : ℕ) (x : Query) :=
  x.z = u a - u s ∧ x.r = ∑ j ∈ Ico a s, (u j-u a)

def Aligned (u : ℕ → ℤ) (s i : ℕ) (d : ℤ) :=
  d ≤ D u i s ∧ (D u i s-d)%2 = 0

def mass (u : ℕ → ℤ) (r : ℤ) (a i : ℕ) :=
  ∑ j ∈ Ico a i, if u (j+1) = u j-1 then 2*(u j-r)-1 else 0

lemma mass_eq (h : UnitWalk u N) (hai : a ≤ i) (hi : i ≤ N) :
    2*mass u (u a) a i =
    2*(∑ j ∈ Ico a i, (u j-u a)) - (u a-u i)*(u a-u i+1) := by
  rw [area h hai hi,mass,← sum_filter]
  unfold potential downs
  ring

lemma mass_mod : (2*mass u (u a) a i - 2*D u a i)%4 = 0 := by
  have e : mass u (u a) a i =
      2*(∑ j ∈ downs u a i, (u j-u a)) - D u a i := by
    unfold mass D dropAt downs
    rw [sum_filter,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by split <;> omega
  omega

lemma diff (h : UnitWalk u N) (hai : a ≤ i) (his : i ≤ s) (hs : s ≤ N)
    (hx : AtPoint u s i x) (hy : AtPoint u s a y) :
    value y - value x + 4*(y.z-x.z)*d =
      2*mass u (u a) a i - 4*(u a-u i)*(D u i s-d) := by
  have hm : mass u (u a) a s = mass u (u a) a i + mass u (u i) i s -
      2*(u a-u i)*D u i s := by
    unfold mass D dropAt
    rw [← sum_Ico_consecutive _ hai his,add_sub_assoc,mul_sum,← sum_sub_distrib]
    congr 1
    exact sum_congr rfl fun _ _ => by split <;> ring
  rw [value,value,hx.1,hx.2,hy.1,hy.2,← mass_eq h (hai.trans his) hs,
    ← mass_eq h his hs,hm]
  ring

lemma virtual (_hq : 0 < q) (n : ℕ) (hn : q*(-z) + n ≤ b) :
    -2*z*n ≤ total q b z n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total,Nat.cast_succ]
    have h2 : -2*z ≤ capTerm q b z (n+1) := by
      unfold capTerm
      omega
    linarith [ih (by omega)]

lemma rank_bound (h : UnitWalk u N) (hs : s ≤ N) (hq : 0 < q)
    (hc : Bound q g u s) (his : i ≤ s) (hd : d ≤ D u i s)
    (hb : b = g-q*(u a-u s)-d) (hz : z = u a-u i)
    (haj : a ≤ j) (hji : j ≤ i) :
    mass u (u a) j i - 2*z*(D u i s-d) ≤ total q b z (D u j s-d).toNat := by
  induction hji using Nat.decreasingInduction with
  | self =>
    have hv := virtual (q := q) (z := z) (b := b) hq (D u i s-d).toNat (by
      rw [Int.toNat_of_nonneg (by omega),hb,hz]
      linarith [hc i his])
    rw [Int.toNat_of_nonneg (by omega)] at hv
    simpa [mass,neg_mul] using hv
  | of_succ j hj ih =>
    change j+1 ≤ i at hj
    have hh : j < i := by omega
    have hd1 : D u (j+1) s = D u (j+1) i + D u i s :=
      (sum_Ico_consecutive _ hj his).symm
    have hn := (envelope h hj (his.trans hs)).1
    have hd2 : D u j s = dropAt u j + D u (j+1) s := front _ (hh.trans_le his)
    have hi := ih (by omega)
    unfold mass at *
    rw [front _ hh,hd2]
    split
    · rename_i e
      rw [show dropAt u j = 1 by simp [dropAt,e],
        show (1 + D u (j+1) s - d).toNat = (D u (j+1) s - d).toNat+1 by omega,
        total, Int.toNat_of_nonneg (by omega)]
      have hh1 : u j-u a ≤ (b-(D u (j+1) s-d+1))/q := by
        apply (Int.le_ediv_iff_mul_le hq).mpr
        rw [hb]
        rw [show dropAt u j = 1 by simp [dropAt,e]] at hd2
        linarith [hc j (by omega)]
      have hh2 := (envelope h hj (his.trans hs)).2.1
      unfold capTerm
      omega
    · rename_i e
      rw [show dropAt u j = 0 by simp [dropAt,e],zero_add,zero_add]
      exact hi

lemma seek_hit {n k : ℕ} (hn : z ≤ (n:ℤ)) (hp : -2*(n:ℤ)*n ≤ v)
    (he : (v-2*(n:ℤ))%4 = 0) (hu : v ≤ 2*total q b z n)
    (fuel : ℕ) (hk : k ≤ n) (hf : n < k+fuel) :
    ∃ e : ℤ, seek q b z v k (total q b z k) fuel = some e ∧ e ≤ n ∧ ((n:ℤ)-e)%2 = 0 := by
  induction fuel generalizing k with
  | zero => omega
  | succ f ih =>
    rw [seek]
    split
    · rename_i ht
      simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ht
      exact ⟨k,rfl,by omega,by omega⟩
    · rename_i ht
      have hne : k ≠ n := by
        intro h
        subst k
        exact ht (by simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,hn,hp,he,hu,and_self])
      exact ih (k := k+1) (by omega) (by omega)

/-- Any genuine origin survives the test. The new clock can underestimate
the number of descents by an even number, which is safe at the next call. -/
lemma arrives (h : UnitWalk u N) (hs : s ≤ N) (hq : 0 < q) (hc : Bound q g u s)
    (hai : a ≤ i) (his : i ≤ s) (hx : AtPoint u s i x) (hd : Aligned u s i d)
    (hy : AtPoint u s a y) :
    ∃ e, arrive q g x d y = some e ∧ Aligned u s a e := by
  let k := D u a s - d
  let z := y.z-x.z
  let b := g-q*y.z-d
  let v := value y-value x+4*z*d
  have ha := hai.trans his
  have hz : z = u a-u i := by unfold z; rw [hy.1,hx.1]; omega
  have hb : b = g-q*(u a-u s)-d := by unfold b; rw [hy.1]
  obtain ⟨h0,h1,h2,_⟩ := envelope h hai (his.trans hs)
  have hdd : D u a i + D u i s = D u a s := sum_Ico_consecutive _ hai his
  obtain ⟨hd1,hd2⟩ := hd
  have hk : k = D u a i + (D u i s-d) := by unfold k; omega
  have hkn : 0 ≤ k := by omega
  have hv : v = 2*mass u (u a) a i - 4*(u a-u i)*(D u i s-d) := diff h hai his hs hx hy
  have hp : -2*k*k ≤ v := by
    have hh : -2*D u a i * D u a i ≤ 2*mass u (u a) a i := by
      rw [mass_eq h hai (his.trans hs)]
      linarith
    rw [hv,hk]
    linarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hd1),sq_nonneg (D u i s-d)]
  have he : (v-2*k)%4 = 0 := by
    have hm := mass_mod (u := u) (a := a) (i := i)
    rw [hv,mul_assoc 4]
    omega
  have hu : v ≤ 2*total q b z k.toNat := by
    have hr := rank_bound h hs hq hc his hd1 hb hz (le_refl a) hai
    rw [hv,← hz]
    unfold k
    linarith
  have hg : k ≤ b := by
    have := hc a ha
    rw [hb]
    unfold k
    omega
  obtain ⟨e,hes,hle,hem⟩ := seek_hit (n := k.toNat) (k := 0) (q := q) (b := b)
    (z := z) (v := v) (by omega) (by rwa [Int.toNat_of_nonneg hkn])
    (by omega) hu (b+1).toNat (by omega) (by omega)
  refine ⟨d+e,?_,?_⟩
  · change (seek q b z v 0 (total q b z 0) (b+1).toNat).map (d+·) = _
    rw [hes]
    rfl
  · unfold Aligned
    unfold k at *
    omega

end
end WitnessDescent.Reverse.Joint
