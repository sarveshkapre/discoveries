import Stream
namespace AtlasPartitions.General
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
variable {N : Nat} [NeZero N]

variable {m h : Nat}

def pool (N : Nat) : Nat → List (Poly N)
  | 0 => [[]]
  | i+1 => [] :: (List.finRange N).flatMap fun a => (pool N i).map (a :: ·)

def budget (N : Nat) : Nat → Nat
  | 0 => 1
  | i+1 => 1+N*budget N i

omit [NeZero N] in
theorem poolLength (d : Nat) : (pool N d).length = budget N d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have aux (xs : List (Fin N)) :
        (xs.flatMap fun a => (pool N d).map (a :: ·)).length = xs.length*budget N d := by
      induction xs with
      | nil => simp
      | cons a xs h => rw [List.flatMap_cons,List.length_append,List.length_map,h,ih,
                            List.length_cons,Nat.succ_mul,Nat.add_comm]
    rw [pool,List.length_cons,aux,List.length_finRange,budget,Nat.add_comm]

omit [NeZero N] in
theorem covered (d : Nat) (P : Poly N) (hp : P.length ≤ d) : P ∈ pool N d := by
  induction d generalizing P with
  | zero => simp [pool,List.eq_nil_of_length_eq_zero (show P.length=0 by omega)]
  | succ d ih =>
    cases P with
    | nil => simp [pool]
    | cons a P =>
      rw [pool,List.mem_cons]
      exact .inr (List.mem_flatMap.mpr ⟨a,List.mem_finRange a,
        List.mem_map.mpr ⟨P,ih P (by simpa using hp),rfl⟩⟩)

abbrev valAt (m h u : Nat) (P : Poly N) := filt P (Z N m h u)
def IsFirst (m h u : Nat) (P : Poly N) (r : Fin N) (n : Nat) :=
  valAt m h u P n = r ∧ ∀ i < n, valAt m h u P i ≠ r

theorem earliest {f : Nat → Prop} (n : Nat) (w : f n) :
    ∃ j, f j ∧ ∀ i<j, ¬f i := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : ∃ i<n, f i
    · obtain ⟨i,l,a⟩ := h
      exact ih i l a
    · exact ⟨n,w,fun i l a => h ⟨i,l,a⟩⟩

theorem dropDigit (p : Precision N m h) {u n : Nat} {P : Poly N} {r : Fin N}
    (w : IsFirst m h u P r n) :
    IsFirst m h (u/2) (child m h (u%2) (n%2) P) r (n/2) := by
  have a (i : Nat) :
      valAt m h (u/2) (child m h (u%2) (n%2) P) i =
      valAt m h u P (2*i+n%2) := by
    unfold valAt
    rw [← step p _ _ _ _ _ (by omega),Nat.div_add_mod]
  constructor
  · rw [a,Nat.div_add_mod]; exact w.1
  · intro i hi
    rw [a]
    exact w.2 _ (by omega)

-- Along a shortest nonzero path, first-hit indices strictly decrease.
theorem tailBound (p : Precision N m h) (r : Fin N) (n : Nat) (P : Poly N)
    (hp : P.length ≤ h+m+1) (w : IsFirst m h 0 P r n)
    (A : List (Poly N))
    (cover : ∀ Q : Poly N, Q.length ≤ h+m+1 → ∀ i ≤ n, IsFirst m h 0 Q r i → Q ∈ A) :
    n < 2^A.length := by
  induction n using Nat.strongRecOn generalizing P A with
  | ind n ih =>
    by_cases z : n=0
    · exact z.symm ▸ Nat.two_pow_pos _
    have pos : 0<A.length := List.length_pos_of_mem (cover P hp n (by omega) w)
    have t := ih (n/2) (by omega) _ (bounded p _ _ (by decide : 0%2<2) (by omega) P hp)
        (dropDigit p w) (A.erase P) (by
          intro Q hq i hi wi
          have ne : Q≠P := by
            intro e
            subst Q
            exact w.2 i (by omega) wi.1
          exact (List.mem_erase_of_ne ne).mpr (cover Q hq i (by omega) wi))
    rw [List.length_erase_of_mem (cover P hp n (by omega) w)] at t
    rw [show A.length=A.length-1+1 by omega,Nat.pow_succ]
    omega

theorem window (p : Precision N m h) (r : Fin N) (u n : Nat) (P : Poly N)
    (hp : P.length ≤ h+m+1) (w : IsFirst m h u P r n)
    (i : Nat) (hi : u < 2^i) :
    n < 2^(budget N (h+m+1)+i) := by
  induction i generalizing P n u with
  | zero =>
    have : u=0 := by simpa using hi
    subst u
    simpa only [poolLength,Nat.add_zero] using
      tailBound p r n P hp w (pool N (h+m+1)) (fun Q hq _ _ _ => covered _ Q hq)
  | succ i ih =>
    rw [Nat.pow_succ] at hi
    have b := ih (u/2) (n/2) _ (bounded p _ _ (by omega) (by omega) P hp)
        (dropDigit p w) (by omega)
    rw [← Nat.add_assoc,Nat.pow_succ]
    omega
end AtlasPartitions.General
