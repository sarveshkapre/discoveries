module

public import Mathlib

@[expose] public section

namespace KurkovA290615

/-- Kurkov's recursion using the explicit odd decomposition of n>0.
Thus `2^s` is exactly the largest power of two dividing the argument n. -/
def Recurrence (b : ℕ → ℕ) : Prop :=
  b 0 = 1 ∧ b 1 = 1 ∧ ∀ s u : ℕ,
    let n := 2^s*(2*u+1)
    b (2*n+1) = b (n-2^s) ∧ b (2*n) = b n + b (2*n-2^s)

/-- Each list entry gives the number of zeros after one bit, from low to high. -/
def value : List ℕ → ℕ
  | [] => 0
  | t::l => 2^t * (2*value l+1)

def shift (j : ℕ) : List ℕ → List ℕ
  | [] => []
  | t::l => (t+j)::l

def height (l : List ℕ) : ℕ := (l.length+1)/2+1

def weight : List ℕ → ℕ
  | [] => 1
  | [t] => 2^t
  | t::s::l => weight l * height l^(s+1) * (height l+1)^t

theorem shift_length (j : ℕ) (l : List ℕ) : (shift j l).length = l.length := by
  cases l <;> rfl

theorem height_shift (j : ℕ) (l : List ℕ) : height (shift j l) = height l := by
  simp [height,shift_length]

theorem value_shift (j : ℕ) (l : List ℕ) : value (shift j l) = 2^j * value l := by
  cases l with
  | nil => simp [shift,value]
  | cons t l =>
    simp only [shift,value,pow_add]
    ring

theorem weight_shift (j : ℕ) (l : List ℕ) : weight (shift j l) = weight l * height l^j := by
  rcases l with _ | ⟨t,_ | ⟨s,l⟩⟩
  · simp [weight,shift,height]
  · simp [weight,shift,height,pow_add]
  · simp only [shift,weight,pow_add]
    have he : height (t::s::l) = height l + 1 := by
      simp only [height,List.length_cons]
      omega
    rw [he]
    ring

theorem odd_step {b : ℕ → ℕ} (hb : Recurrence b) (s u : ℕ) :
    b (2*(2^s*(2*u+1))+1) = b (2^(s+1)*u) := by
  rw [(hb.2.2 s u).1]
  have h : 2^s*(2*u+1)-2^s = 2^(s+1)*u := by
    rw [show 2^s*(2*u+1)=2^(s+1)*u+2^s by rw [pow_succ]; ring]
    omega
  rw [h]

theorem even_step {b : ℕ → ℕ} (hb : Recurrence b) (t u : ℕ) :
    b (2^(t+1)*(2*u+1)) = b (2^t*(2*u+1)) + b (2^t*(2*(2*u)+1)) := by
  have h : 2^(t+1)*(2*u+1) = 2*(2^t*(2*u+1)) := by rw [pow_succ]; ring
  rw [h,(hb.2.2 t u).2]
  have he : 2*(2^t*(2*u+1))-2^t = 2^t*(2*(2*u)+1) := by
    have hh : 2*(2^t*(2*u+1)) = 2^t*(2*(2*u)+1)+2^t := by ring
    omega
  rw [he]

theorem b_pow {b : ℕ → ℕ} (hb : Recurrence b) (t : ℕ) : b (2^t) = 2^t := by
  induction t with
  | zero => simpa using hb.2.1
  | succ t ih =>
    have h := even_step hb t 0
    norm_num at h
    rw [h,ih,pow_succ]
    ring

theorem value_weight {b : ℕ → ℕ} (hb : Recurrence b) (l : List ℕ) :
    b (value l) = weight l := by
  refine (measure (fun g : List ℕ => g.length)).wf.induction
    (C := fun g => b (value g) = weight g) l ?_
  intro l ih
  show b (value l) = weight l
  {
    rcases l with _ | ⟨t,_ | ⟨s,l⟩⟩
    · exact hb.1
    · simpa only [value,weight,mul_zero,zero_add,mul_one] using b_pow hb t
    · have main (t : ℕ) : ∀ s : ℕ,
          b (value (t::s::l)) = weight l * height l^(s+1) * (height l+1)^t := by
        induction t with
        | zero =>
          intro s'
          simp only [value,pow_zero,one_mul,mul_one]
          rw [odd_step hb s' (value l), ←value_shift]
          rw [ih (shift (s'+1) l) (by
            change (shift (s'+1) l).length < (t::s::l).length
            simp [shift_length])]
          exact weight_shift (s'+1) l
        | succ t ihlow =>
          intro s'
          simp only [value] at *
          rw [even_step hb t (2^s'*(2*value l+1)), ihlow s']
          rw [show 2*(2^s'*(2*value l+1)) = 2^(s'+1)*(2*value l+1) by rw [pow_succ]; ring,
              ihlow (s'+1)]
          simp only [pow_succ]
          ring
      exact main t s
  }

def alternating (n : ℕ) : List ℕ :=
  match n with
  | 0 => []
  | n+1 => 0::List.replicate n 1

theorem alternating_length (n : ℕ) : (alternating n).length = n := by
  cases n <;> simp [alternating,List.length_replicate]

theorem replicate_value (n : ℕ) : 3*value (List.replicate n 1)+2 = 2*4^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [List.replicate_succ, value, pow_succ] at *
    omega

theorem alternating_value (n : ℕ) : value (alternating n) = (4^n-1)/3 := by
  cases n with
  | zero => decide
  | succ n =>
    have h := replicate_value n
    simp only [alternating,value,pow_zero,one_mul,pow_succ]
    omega

theorem shift_alternating (n : ℕ) : shift 1 (alternating n) = List.replicate n 1 := by
  cases n <;> rfl

theorem weight_alternating (n : ℕ) : weight (alternating n) = ((n+1)/2).factorial^3 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n
    · decide
    · decide
    change weight (List.replicate n 1) * height (List.replicate n 1)^(1+1)
      * (height (List.replicate n 1)+1)^0 = ((n+1+1+1)/2).factorial^3
    rw [← shift_alternating n,weight_shift,height_shift,ih n (by omega)]
    have hh : (n+1+1+1)/2 = (n+1)/2+1 := by omega
    rw [hh, Nat.factorial_succ]
    have hheight : height (alternating n) = (n+1)/2+1 := by simp [height,alternating_length]
    rw [hheight]
    ring

theorem alternating_cube {b : ℕ → ℕ} (hb : Recurrence b) (n : ℕ) :
    b ((4^n-1)/3) = ((n+1)/2).factorial^3 := by
  rw [← alternating_value, value_weight hb, weight_alternating]


theorem exists_odd_split {n : ℕ} (hn : n ≠ 0) : ∃ s u, n=2^s*(2*u+1) := by
  obtain ⟨s,m,⟨u,hu⟩,hs⟩ := Nat.exists_eq_two_pow_mul_odd hn
  exact ⟨s,u,by rwa [hu] at hs⟩

noncomputable def lowExponent (n : ℕ) : ℕ := by
  classical
  exact if hn : n=0 then 0 else Classical.choose (exists_odd_split hn)

theorem lowExponent_spec {n : ℕ} (hn : n≠0) :
    ∃ u, n=2^(lowExponent n)*(2*u+1) := by
  classical
  unfold lowExponent
  rw [dif_neg hn]
  exact Classical.choose_spec (exists_odd_split hn)

theorem lowExponent_pow (s u : ℕ) : lowExponent (2^s*(2*u+1))=s := by
  have hne : 2^s*(2*u+1) ≠ 0 := by positivity
  obtain ⟨v,hv⟩ := lowExponent_spec hne
  let t := lowExponent (2^s*(2*u+1))
  change 2^s*(2*u+1)=2^t*(2*v+1) at hv
  change t=s
  by_contra! hne'
  rcases lt_or_gt_of_ne hne' with h | h
  · have hbit := congrArg (fun n : ℕ => n.testBit t) hv
    simp [Nat.testBit_two_pow_mul,not_le_of_gt h,Nat.testBit_zero] at hbit
  · have hbit := congrArg (fun n : ℕ => n.testBit s) hv
    simp [Nat.testBit_two_pow_mul,not_le_of_gt h,Nat.testBit_zero] at hbit

noncomputable def canonical (k : ℕ) : ℕ :=
  if k ≤ 1 then 1
  else if k%2 = 1 then canonical (k/2-2^lowExponent (k/2))
  else canonical (k/2) + canonical (k-2^lowExponent (k/2))
termination_by k
decreasing_by
  all_goals have hp := Nat.two_pow_pos (lowExponent (k/2))
  all_goals omega

theorem canonical_recurrence : Recurrence canonical := by
  refine ⟨?_,?_,?_⟩
  · rw [canonical]
    decide
  · rw [canonical]
    decide
  intro s u
  let n := 2^s*(2*u+1)
  have hpos : 0<n := by dsimp [n]; positivity
  have hex : lowExponent n = s := lowExponent_pow s u
  constructor
  · change canonical (2*n+1)=canonical (n-2^s)
    rw [canonical]
    simp [hex,show ¬(2*n+1 ≤ 1) by omega,show (2*n+1)/2=n by omega]
  · change canonical (2*n)=canonical n+canonical (2*n-2^s)
    rw [canonical]
    simp [hex,show ¬(2*n ≤ 1) by omega,show (2*n)/2=n by omega]

theorem recurrence_unique (b : ℕ → ℕ) (hb : Recurrence b) : b=canonical := by
  funext k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases h0 : k=0
    · subst k
      exact hb.1.trans canonical_recurrence.1.symm
    by_cases h1 : k=1
    · subst k
      exact hb.2.1.trans canonical_recurrence.2.1.symm
    let n := k/2
    have hp : n≠0 := by dsimp [n]; omega
    obtain ⟨s,u,hs⟩ := exists_odd_split hp
    have hb' := hb.2.2 s u
    have hc' := canonical_recurrence.2.2 s u
    rw [← hs] at hb' hc'
    by_cases hod : k%2=1
    · have he : k=2*n+1 := by dsimp [n]; omega
      rw [he,hb'.1,hc'.1]
      exact ih (n - 2^s) (lt_of_le_of_lt (Nat.sub_le n _) (by dsimp [n]; omega))
    · have he : k=2*n := by dsimp [n]; omega
      rw [he,hb'.2,hc'.2]
      rw [ih n (by dsimp [n]; omega),ih (2*n-2^s)
        (by have hp' := Nat.two_pow_pos s; dsimp [n]; omega)]

theorem cube_with_unique_sequence :
    (∃! b : ℕ → ℕ, Recurrence b) ∧
      ∀ (b : ℕ → ℕ), Recurrence b → ∀ n : ℕ,
        b ((4^n-1)/3) = ((n+1)/2).factorial^3 :=
  ⟨⟨canonical,canonical_recurrence,recurrence_unique⟩, fun _ => alternating_cube⟩

end KurkovA290615

#print axioms KurkovA290615.cube_with_unique_sequence
