import Ahead
import ReuseProof
namespace Reused
variable {k n l r a z : ℕ} {y lo x old : ℤ} {xs ys b : List ℤ}

lemma room (prev : ∀ i ≤ 9, Bound i) (total : k+z=10)
    (pre : Prefix b a z) (len : n+1+a=28) : cap k ≤ n := by
  by_cases h : k = 0
  · subst k;exact Nat.zero_le _
  have small : a ≤ cap z := by
    by_contra! large
    have p : Play [] z a := by simpa using pre 0 0 (by trivial)
    exact prev z (by omega) (shorter p large)
  have all : ∀ i : Fin 11, cap i.val + cap (10-i.val) ≤ 27 := by decide
  have add : cap k + cap (10-k) ≤ 27 := all ⟨k,by omega⟩
  rw [show 10-k=z by omega] at add
  omega

lemma erase_old (forbid : ¬Play ys k (r+1)) (sz : r ≤ n)
    (ok : allowed y (ys++b) = true) (le : l ≤ k)
    (d : l < k ∨ hit y (ys++b) = true) (q : Play (y::(ys++b)) l n)
    (low : ∀ w ∈ b, y+r < w) : False := by
  apply forbid
  rw [Play]
  refine ⟨y,allowed_cut ok,l,le,d.imp_right (fun e => scan_cut e ?_),?_⟩
  · intro w hw; have := low w hw;omega
  · exact trim (c:=ys) (shorter q sz) low

lemma next_recent (forbid : ¬ Play ys k (r+1)) (ok : allowed y ys = true)
    (le : l ≤ k) (d : l < k ∨ hit y ys = true) :
    r ≠ 0 ∧ ¬Play (y::ys) l (r-1+1) := by
  have no : ¬Play (y::ys) l r := fun p => forbid (by
    rw [Play]
    exact ⟨y,ok,l,le,d,p⟩)
  have pos : r ≠ 0 := by
    rintro rfl
    exact no (by trivial)
  exact ⟨pos,by rwa [Nat.sub_add_cancel (by omega)]⟩

lemma prove10 (prev : ∀ i ≤ 9, Bound i) (total : k+z=10) (pos : 0 < z)
    (pre : Prefix (x::xs) a z) (low : ∀ y ∈ x::xs, lo ≤ y)
    (len : n+a=28) (eq : x::xs = ys++b)
    (lowB : ∀ w ∈ b, old ≤ w) (forbid : ¬ Play ys k (r+1)) (sr : 0<n → r<n)
    (cert : ahead n k lo x xs old r ys = true) (p : Play (x::xs) k n) : False := by
  induction n generalizing k z x xs lo a ys b old r with
  | zero => contradiction
  | succ n ih =>
    rw [Play] at p
    obtain ⟨y,ok,l,le,d,q⟩ := p
    have step : y ≤ x+1 := by simpa [allowed] using ok
    let base := max (lo-(cap k : ℤ)) (old-r)
    have bound : base ≤ y := by
      apply max_le
      · by_contra! bad
        apply cut (prev k (by omega)) (room prev total pre len) le d q
        intro w hw;have := low w hw;omega
      · by_contra! bad
        rw [eq] at ok d q
        apply erase_old forbid (by have := sr (by omega);omega) ok le d q
        intro w hw;have := lowB w hw;omega
    rw [ahead,List.all_eq_true] at cert
    specialize cert (y-base).toNat (List.mem_range.mpr (by change _ < (x+2-base).toNat;omega))
    have sub : base+((y-base).toNat:ℤ) = y := by omega
    dsimp only at cert
    unfold base at sub
    rw [sub] at cert
    have low' : ∀ w ∈ y::x::xs, min lo y ≤ w := by
      intro w hw
      rcases List.mem_cons.mp hw with rfl|hm
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (low _ hm)
    have ok' : allowed y ys = true := allowed_cut (b:=b) (by rwa [← eq])
    cases e : hit y (x::xs) with
    | true =>
      have pr : Prefix (y::x::xs) (a+1) z := advance pre ok (e:=0) (.inr e)
      cases f : hit y ys with
      | false =>
        simp only [e,f,Bool.not_false,Bool.true_and,if_true] at cert
        refine ih total pos pr low' (by omega) (b:=y::x::xs) (ys:=[]) rfl low'
          (r:=cap k) (prev k (by omega)) ?_ cert (more q le)
        intro pn
        have := room (n:=n-1) prev total pr (by omega)
        omega
      | true =>
        obtain ⟨nz,no⟩ := next_recent forbid ok' le_rfl (.inr f)
        simp [e,f,nz] at cert
        refine ih total pos pr low' (by omega) (ys:=y::ys) ?_ lowB no ?_ cert (more q le)
        · simp only [List.cons_append,← eq]
        · have := sr (by omega);omega
    | false =>
      have lt : l < k := d.resolve_right (by simp [e])
      obtain ⟨nz,no⟩ := next_recent (l:=k-1) forbid ok' (by omega) (.inl (by omega))
      simp [e,nz,show k ≠ 0 by omega] at cert
      refine ih (z:=z+1) (k:=k-1) (a:=a+1) (by omega) (by omega)
        (advance pre ok (.inl (by omega))) low' (by omega) (ys:=y::ys) ?_ lowB no
        ?_ cert (more q (by omega))
      · simp only [List.cons_append,← eq]
      · have := sr (by omega);omega
end Reused
#print axioms Reused.prove10
