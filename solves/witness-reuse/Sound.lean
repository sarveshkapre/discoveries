import Cut
namespace Valley
variable {k K n z a : ℕ} {lo x : ℤ} {xs : List ℤ}

def Prefix (b : List ℤ) (a z : ℕ) := ∀ m r, Play b m r → Play [] (m+z) (r+a)

lemma advance {b : List ℤ} {y : ℤ} (pre : Prefix b a z)
    (ok : allowed y b = true) {e : ℕ} (yes : 0 < e ∨ hit y b = true) :
    Prefix (y::b) (a+1) (z+e) := by
  intro m r p
  rw [show m+(z+e) = m+e+z by omega,show r+(a+1) = r+1+a by omega]
  apply pre
  rw [Play]
  exact ⟨y,ok,m,by omega,yes.imp_left (by omega),p⟩

lemma sound (prev : ∀ i, i < K → Bound i) (lim : K ≤ 9)
    (total : k + z = K) (pos : 0 < z)
    (pre : Prefix (x::xs) a z)
    (low : ∀ y ∈ x::xs, lo ≤ y)
    (len : n+a = cap K+1)
    (cert : tree n k lo x xs = true) (p : Play (x::xs) k n) : False := by
  induction n generalizing x xs k lo z a with
  | zero => contradiction
  | succ n ih =>
    rw [Play] at p
    obtain ⟨y,ok,l,a₁,mark,q⟩ := p
    have le : y ≤ x+1 := by simpa [allowed] using ok
    let r := lo + 1 - (cap k : ℤ)
    have ge : r ≤ y := by
      by_contra! bad
      have room : cap k ≤ n := by
        by_cases h : k=0
        · subst k; exact Nat.zero_le _
        have small : a ≤ cap z := by
          by_contra! large
          have play : Play [] z a := by simpa using pre 0 0 (by trivial)
          exact prev z (by omega) (shorter play large)
        have add : cap k + cap z ≤ cap (k+z) :=
          super ⟨k,by omega⟩ ⟨z,by omega⟩ (by dsimp;omega)
        rw [total] at add
        omega
      apply cut (prev k (by omega)) room a₁ mark q
      intro w hw
      have := low w hw
      unfold r at bad
      omega
    rw [tree,List.all_eq_true] at cert
    specialize cert (y-r).toNat (List.mem_range.mpr (by dsimp [r] at *;omega))
    have sub : lo+1-(cap k : ℤ)+((y-r).toNat:ℤ) = y := by unfold r at *;omega
    dsimp only at cert
    rw [sub] at cert
    have low' : ∀ w ∈ y::x::xs, min lo y ≤ w := by
      intro w hw
      rcases List.mem_cons.mp hw with rfl|hm
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (low _ hm)
    cases e : hit y (x::xs) with
    | true =>
      simp only [e,Bool.true_or,if_true] at cert
      exact ih (a:=a+1) total pos (by simpa using advance pre ok (e:=0) (.inr e)) low'
        (by omega) cert (more q a₁)
    | false =>
      have lt : l < k := mark.resolve_right (by simp [e])
      simp [e,show k ≠ 0 by omega] at cert
      exact ih (z:=z+1) (a:=a+1) (k:=k-1) (by omega) (by omega)
        (advance pre ok (.inl (by omega))) low' (by omega) cert (more q (by omega))

theorem all_caps (cert : verified = true) (K : ℕ) (hk : K ≤ 9) : Bound K := by
  induction K using Nat.strong_induction_on with
  | h K ih =>
    cases K with
    | zero => exact base
    | succ k =>
      intro p
      rw [Play] at p
      obtain ⟨y,_,l,_,e,q⟩ := p
      have lt : l ≤ k := by
        rcases e with e|e
        · omega
        · exact False.elim (Bool.false_ne_true e)
      have q' : Play [0] k (cap (k+1)) := by simpa only [List.map_cons,List.map_nil,sub_self] using shift (more q lt) y
      have root : Prefix [0] 1 1 := by
        intro m r t
        rw [Play]
        exact ⟨0,rfl,m,by omega,.inl (by omega),t⟩
      rw [verified,List.all_eq_true] at cert
      exact sound (k:=k) (K:=k+1) (n:=cap (k+1)) (fun i hi => ih i hi (by omega)) hk rfl (by omega) root (lo:=0)
        (by simp) rfl (cert k (List.mem_range.mpr (by omega))) q'
end Valley
#print axioms Valley.all_caps
