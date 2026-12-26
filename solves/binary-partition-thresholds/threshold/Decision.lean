import Window
namespace AtlasPartitions.General
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
variable {N : Nat} [NeZero N]

variable {m h : Nat}
def hitsTarget (m h u : Nat) (P : Poly N) (r : Fin N) : Prop :=
  ∃ n, valAt m h u P n = r

-- Compute backwards from a desired output. Every table is a sublist of the same pool.
def pre (m h b : Nat) (S : Bag N) : Bag N :=
  (pool N (h+m+1)).filter fun P =>
    decide (child m h b 0 P ∈ S) || decide (child m h b 1 P ∈ S)

def endset (m h : Nat) (r : Fin N) : Bag N :=
  (pool N (h+m+1)).filter fun P => P.headD 0 == r

def zeros (m h : Nat) (r : Fin N) : Nat → Bag N
  | 0 => endset m h r
  | j+1 => pre m h 0 (zeros m h r j)

def table (m h : Nat) (r : Fin N) (u : Nat) : Bag N :=
  if u=0 then zeros m h r (budget N (h+m+1))
  else pre m h (u%2) (table m h r (u/2))
termination_by u
decreasing_by omega

theorem finiteMemory (m h : Nat) (r : Fin N) (u : Nat) :
    (table m h r u).Sublist (pool N (h+m+1)) := by
  rw [table]
  split
  · cases budget N (h+m+1) with
    | zero => exact List.filter_sublist
    | succ => exact List.filter_sublist
  · exact List.filter_sublist

theorem backwards (p : Precision N m h) (u b t : Nat) (hb : b<2) (r : Fin N) (S : Bag N)
    (ok : ∀ Q : Poly N, Q.length≤h+m+1 →
      (Q ∈ S ↔ ∃ i<t, valAt m h u Q i = r))
    (P : Poly N) (hp : P.length≤h+m+1) :
    P ∈ pre m h b S ↔ ∃ i<2*t, valAt m h (2*u+b) P i = r := by
  rw [pre,List.mem_filter,and_iff_right (covered _ P hp),Bool.or_eq_true,
      decide_eq_true_eq,decide_eq_true_eq,ok _ (bounded p b 0 hb (by decide) P hp),
      ok _ (bounded p b 1 hb (by decide) P hp)]
  unfold valAt
  constructor
  · rintro (⟨i,l,w⟩|⟨i,l,w⟩)
    · exact ⟨2*i+0,by omega,(step p u b 0 i P (by decide)).trans w⟩
    · exact ⟨2*i+1,by omega,(step p u b 1 i P (by decide)).trans w⟩
  · rintro ⟨i,l,w⟩
    have x := step p u b (i%2) (i/2) P (by omega)
    rw [Nat.div_add_mod] at x
    rw [x] at w
    rcases (show i%2=0 ∨ i%2=1 by omega) with e|e
    · rw [e] at w; exact .inl ⟨i/2,by omega,w⟩
    · rw [e] at w; exact .inr ⟨i/2,by omega,w⟩

theorem zerosSpec (p : Precision N m h) (r : Fin N) (j : Nat) (P : Poly N)
    (hp : P.length ≤ h+m+1) :
    P ∈ zeros m h r j ↔ ∃ n<2^j, valAt m h 0 P n = r := by
  induction j generalizing P with
  | zero => simp [zeros,endset,covered _ P hp,Nat.lt_one_iff,valAt,headVal]
  | succ j ih =>
    rw [zeros,Nat.pow_succ,Nat.mul_comm _ 2]
    exact backwards p 0 0 _ (by decide) r _ ih P hp

theorem tableSpec (p : Precision N m h) (r : Fin N) (u : Nat) (P : Poly N)
    (hp : P.length ≤ h+m+1) :
    P ∈ table m h r u ↔ hitsTarget m h u P r := by
  induction u using Nat.strongRecOn generalizing P with
  | ind u ih =>
    rw [table]
    split
    · subst u
      rw [zerosSpec p _ _ _ hp]
      constructor
      · rintro ⟨n,_,w⟩; exact ⟨n,w⟩
      · rintro ⟨n,w⟩
        obtain ⟨j,hj⟩ := earliest (f:=fun i => valAt m h 0 P i=r) n w
        exact ⟨j,window p r 0 j P hp hj 0 (by decide),hj.1⟩
    · rw [pre,List.mem_filter,and_iff_right (covered _ P hp),Bool.or_eq_true,
        decide_eq_true_eq,decide_eq_true_eq,ih (u/2) (by omega) _ (bounded p _ 0 (by omega) (by decide) P hp),
        ih (u/2) (by omega) _ (bounded p _ 1 (by omega) (by decide) P hp)]
      have a (i d : Nat) (hd : d<2) :
          valAt m h u P (2*i+d) = valAt m h (u/2) (child m h (u%2) d P) i := by
        have w := step p (u/2) (u%2) d i P hd
        rw [Nat.div_add_mod] at w
        exact w
      constructor
      · rintro (⟨i,w⟩|⟨i,w⟩)
        · exact ⟨2*i+0,(a i 0 (by decide)).trans w⟩
        · exact ⟨2*i+1,(a i 1 (by decide)).trans w⟩
      · rintro ⟨i,w⟩
        have z := a (i/2) (i%2) (by omega)
        rw [Nat.div_add_mod] at z
        rw [z] at w
        rcases (show i%2=0 ∨ i%2=1 by omega) with e|e
        · rw [e] at w; exact .inl ⟨i/2,w⟩
        · rw [e] at w; exact .inr ⟨i/2,w⟩

def testResidue (k c : Nat) (r : Fin (2^(k+1))) : Bool :=
  decide ([1] ∈ table (2^k) (2^k-c%2^k) r (c/2^k+1))

theorem parameters (k c : Nat) :
    Precision (2^(k+1)) (2^k) (2^k-c%2^k) ∧ c+(2^k-c%2^k)=2^k*(c/2^k+1) := by
  refine ⟨⟨Nat.sub_le _ _,Nat.two_pow_pos _,⟨k,rfl⟩,by rw [Nat.pow_succ,Nat.mul_two]⟩,?_⟩
  have := Nat.div_add_mod c (2^k)
  have := Nat.mod_lt c (Nat.two_pow_pos k)
  rw [Nat.mul_succ]
  omega

theorem classify (k c : Nat) (r : Fin (2^(k+1))) :
    testResidue k c r = true ↔ ∃ n, uniform 2 c n % 2^(k+1) = r.val := by
  obtain ⟨p,e⟩ := parameters k c
  rw [testResidue,decide_eq_true_eq,tableSpec p _ _ _ (by simp),hitsTarget]
  have a (s : Sq (2^(k+1))) : filt [1] s = s := diff_none s
  simp only [valAt,start p _ _ e,a,red,Fin.ext_iff,Fin.val_ofNat]

theorem divisibility (k c : Nat) :
    testResidue k c 0 = true ↔ ∃ n, 2^(k+1) ∣ uniform 2 c n := by
  simpa only [Nat.dvd_iff_mod_eq_zero,Fin.val_zero] using classify k c 0
#print axioms classify
#print axioms divisibility
end AtlasPartitions.General
