import Std

/- A direct section proof for colored partitions. No dependencies on replays
   or external packages, no native_decide. Coefficients are read in
   ascending degree. U^r is r geometric factors, I_q substitutes X^q. -/
namespace AtlasPartitions
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

def U (s : Nat → Nat) : Nat → Nat
| 0 => s 0
| n+1 => s (n+1) + U s n

def geom : Nat → (Nat → Nat) → (Nat → Nat)
| 0, s => s
| k+1, s => U (geom k s)

def dilate (q : Nat) (s : Nat → Nat) (n : Nat) : Nat :=
  if n%q = 0 then s (n/q) else 0

/-- Coefficients of the product over 1, q, ..., q^(h-1), with K colors at each part. -/
def stages (q K : Nat) : Nat → Nat → Nat
| 0 => fun n => if n=0 then 1 else 0
| h+1 => geom K (dilate q (stages q K h))

theorem geom_zero (k : Nat) (s) : geom k s 0 = s 0 := by
  induction k <;> simp_all [geom,U]

theorem geom_add (i j : Nat) (s) : geom (i+j) s = geom i (geom j s) := by
  induction i with
  | zero => simp [geom]
  | succ i ih => simp only [Nat.succ_add,geom,ih]

theorem geom_agree (k n : Nat) {s t : Nat → Nat}
    (h : ∀ a ≤ n, s a = t a) : geom k s n = geom k t n := by
  induction k generalizing n with
  | zero => exact h n (Nat.le_refl _)
  | succ k ih =>
    simp only [geom]
    induction n with
    | zero => exact ih 0 h
    | succ n hn =>
      rw [U,U,ih _ h, hn (fun a le => h a (by omega))]

theorem stages_zero (q K h : Nat) : stages q K h 0 = 1 := by
  induction h with
  | zero => rfl
  | succ h ih => rw [stages,geom_zero]; simp [dilate,ih]

theorem stages_agree (q K h j n : Nat) (hq : 1 < q) (a : n < q^h) :
    stages q K (h+j) n = stages q K h n := by
  induction h generalizing n with
  | zero =>
    have : n=0 := by simpa using a
    rw [this,stages_zero,stages_zero]
  | succ h ih =>
    rw [Nat.succ_add, stages,stages]
    apply geom_agree
    intro i hi
    have lt : i/q < q^h := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      rw [Nat.pow_succ] at a
      omega
    simp only [dilate,ih _ lt]

/-- Diagonal of the stabilized products. All part sizes beyond the
    first n powers exceed n, for q ≥ 2. -/
def uniform (q K n : Nat) := stages q K n n

theorem stable (q K h n : Nat) (hq : 1 < q) (a : n < q^h) :
    stages q K h n = uniform q K n := by
  have e := stages_agree q K h n n hq a
  have f := stages_agree q K n h n hq (Nat.lt_pow_self hq)
  rw [Nat.add_comm] at f
  exact e.symm.trans f

theorem uniform_rule (q K : Nat) (hq : 1 < q) :
    uniform q K = geom K (dilate q (uniform q K)) := by
  funext n
  have b : n < q^(n+1) := Nat.lt_of_succ_lt (Nat.lt_pow_self hq)
  rw [← stable q K (n+1) n hq b, stages]
  apply geom_agree
  intro a ha
  have g : a/q < q^n := Nat.lt_of_le_of_lt
    (Nat.le_trans (Nat.div_le_self _ _) ha) (Nat.lt_pow_self hq)
  simp only [dilate,stable q K n _ hq g]

variable {M : Nat} [NeZero M]
abbrev Sq (M : Nat) := Nat → Fin M
abbrev Poly (M : Nat) := List (Fin M)

def red (M : Nat) [NeZero M] (s : Nat → Nat) : Sq M := fun n => Fin.ofNat M (s n)
def minus (M : Nat) [NeZero M] := Fin.ofNat M (M-1)

theorem red_add (a b : Nat) :
    Fin.ofNat M (a+b) = Fin.ofNat M a + Fin.ofNat M b := by
  apply Fin.ext
  simp [Fin.val_add,Nat.mod_add_mod,Nat.add_mod_mod]

omit [NeZero M] in
theorem fa (a b c : Fin M) : a + b + c = a + (b+c) := by
  apply Fin.ext
  simp [Fin.val_add,Nat.mod_add_mod,Nat.add_mod_mod,Nat.add_assoc]

omit [NeZero M] in
theorem fc (a b : Fin M) : a + b = b + a := by
  apply Fin.ext
  simp [Fin.val_add,Nat.add_comm]

omit [NeZero M] in
theorem fm (a b c : Fin M) : (a+b)*c = a*c+b*c := by
  apply Fin.ext
  simp [Fin.val_add,Fin.val_mul,Nat.mod_add_mod,Nat.add_mod_mod,Nat.mod_mul_mod,Nat.add_mul]

omit [NeZero M] in
theorem mf (a b c : Fin M) : a*(b+c) = a*b+a*c := by
  rw [Fin.mul_comm, fm, Fin.mul_comm b, Fin.mul_comm c]

theorem cancel (x : Fin M) : x + minus M*x = 0 := by
  have h : (1:Fin M) + minus M = 0 := by
    change Fin.ofNat M 1 + Fin.ofNat M (M-1) = Fin.ofNat M 0
    have : 1+(M-1) = M := by have := NeZero.ne M; omega
    rw [← red_add,this]
    apply Fin.ext
    simp
  calc
    _ = (1+minus M)*x := by rw [fm, Fin.one_mul]
    _ = 0 := by rw [h,Fin.zero_mul]

def diff (s : Sq M) : Sq M
| 0 => s 0
| i+1 => s (i+1) + minus M * s i

theorem diff_U (s : Nat → Nat) : diff (red M (U s)) = red M s := by
  funext n
  cases n with
  | zero => rfl
  | succ n => simp only [diff,red,U,red_add,fa,cancel,Fin.add_zero]

theorem diff_inj {s t : Sq M} (e : diff s = diff t) : s=t := by
  funext n
  induction n with
  | zero => exact congrFun e 0
  | succ n h =>
    have g := congrFun e (n+1)
    simp only [diff, h] at g
    have f := congrArg (fun x => x + t n) g
    simp only [fa,fc (minus M * t n) (t n),cancel,Fin.add_zero] at f
    exact f

attribute [local simp] Fin.one_mul Fin.mul_one Fin.mul_zero Fin.zero_mul

def filt : Poly M → Sq M → Sq M
| [],_ => fun _ => 0
| a::t,s => fun n => a*s n + match n with
    | 0 => 0
    | j+1 => filt t s j

def plus : Poly M → Poly M → Poly M
| [],ys => ys
| xs,[] => xs
| a::xs,b::ys => (a+b)::plus xs ys

def mul : Poly M → Poly M → Poly M
| [],_ => []
| a::xs, ys => plus (ys.map (a*·)) (0::mul xs ys)

def diffs (M : Nat) [NeZero M] : Nat → Poly M
| 0 => [1]
| j+1 => mul [1,minus M] (diffs M j)

omit [NeZero M] in
theorem middle (a b c d : Fin M) : (a+b)+(c+d)=(a+c)+(b+d) := by
  rw [fa,fa,← fa b, fc b c,fa c]

theorem filt_plus (u v : Poly M) (s : Sq M) (n : Nat) :
    filt (plus u v) s n = filt u s n + filt v s n := by
  induction u generalizing v n with
  | nil => simp [plus,filt]
  | cons a u ih =>
    cases v with
    | nil => simp [plus,filt]
    | cons b v =>
      cases n with
      | zero => simp [plus,filt,fm]
      | succ n =>
        simp only [plus,filt, fm, ih]
        exact middle _ _ _ _

theorem filt_scale (a : Fin M) (v : Poly M) (s : Sq M) (n : Nat) :
    filt (v.map (a*·)) s n = a*filt v s n := by
  induction v generalizing n with
  | nil => simp [filt]
  | cons b v ih => cases n <;> simp [filt,ih,mf,Fin.mul_assoc]

theorem filt_mul (u v : Poly M) (s : Sq M) : filt (mul u v) s = filt u (filt v s) := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    funext n
    rw [mul, filt_plus,filt_scale]
    cases n <;> simp [filt,ih]

theorem diff_step (s : Sq M) (j : Nat) :
    filt (diffs M (j+1)) s = diff (filt (diffs M j) s) := by
  rw [diffs,filt_mul]
  funext n
  generalize filt (diffs M j) s = x
  cases n with
  | zero => simp [filt,diff]
  | succ n => cases n <;> simp [filt,diff]

theorem diff_none (s : Sq M) : filt (diffs M 0) s = s := by
  funext n
  cases n <;> simp [diffs, filt]

theorem diff_geometric (k : Nat) (a : Nat → Nat) :
    filt (diffs M k) (red M (geom k a)) = red M a := by
  induction k with
  | zero => exact diff_none _
  | succ k ih =>
    have aux (j : Nat) (s : Sq M) :
        diff (filt (diffs M j) s) = filt (diffs M j) (diff s) := by
      induction j with
      | zero => rw [diff_none,diff_none]
      | succ j hj => rw [diff_step,diff_step,hj]
    rw [diff_step,aux,geom,diff_U,ih]

theorem diff_unique (k : Nat) {s t : Sq M} (h : filt (diffs M k) s = filt (diffs M k) t) : s=t := by
  induction k with
  | zero => simpa only [diff_none] using h
  | succ k ih =>
    rw [diff_step,diff_step] at h
    exact ih (diff_inj h)

def pick (q : Nat) : Nat → Poly M → Poly M
| _,[] => []
| 0,x::xs => x :: pick q (q-1) xs
| d+1,_::xs => pick q d xs

def up (q : Nat) (s : Sq M) : Sq M :=
  fun n => if n%q = 0 then s (n/q) else 0

theorem up_digit (q d n : Nat) (hd : d < q) (s : Sq M) :
    up q s (q*n+d) = if d=0 then s n else 0 := by
  have h : q>0 := by omega
  simp [up,Nat.mod_eq_of_lt hd,Nat.mul_add_div h,Nat.div_eq_of_lt hd]

/-- The digit at residue d in P(x)S(x^q) only uses the d-section of P. -/
theorem digit_step (q d n : Nat) (hd : d < q) (P : Poly M) (s : Sq M) :
    filt P (up q s) (q*n+d) = filt (pick q d P) s n := by
  induction P generalizing n d with
  | nil => rfl
  | cons a xs ih =>
    cases d with
    | zero =>
      have u : up q s (q*n) = s n := by simpa using (up_digit q 0 n hd s)
      cases n with
      | zero => simp [pick,filt,up]
      | succ n =>
        have h : q*(n+1) = q*n+(q-1)+1 := by rw [Nat.mul_succ]; omega
        simp only [Nat.add_zero,filt,u]
        rw [h]
        simp only [pick,filt,ih (q-1) n (by omega)]
    | succ d =>
      simp only [filt,up_digit q (d+1) n hd]
      simp only [pick, Fin.mul_zero, Fin.zero_add, Nat.succ_ne_zero,
        if_false,Nat.add_succ]
      exact ih d n (by omega)

theorem filter_zero (P : Poly M) (h : P.all (· == 0) = true) (s : Sq M) (n : Nat) :
    filt P s n = 0 := by
  induction P generalizing n with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.all_cons,Bool.and_eq_true,beq_iff_eq] at h
    cases n <;> simp [filt,h.1,ih h.2]

def numeratorOK (q K d : Nat) (Q : Poly M) : Bool :=
  let R := mul (diffs M (d+K)) Q
  (List.range q).all fun j =>
    if j==0 then pick q j R == diffs M d else (pick q j R).all (· == 0)

theorem quotient_eq (q K d : Nat) (Q : Poly M) (hq : 1 < q)
    (cert : numeratorOK q K d Q = true) (s : Sq M) :
    filt (diffs M (d+K)) (filt Q (up q s)) = up q (filt (diffs M d) s) := by
  rw [← filt_mul]
  simp only [numeratorOK, List.all_eq_true, List.mem_range] at cert
  funext n
  have hd := Nat.mod_lt n (show 0 < q by omega)
  have ht := cert _ hd
  have form := Nat.div_add_mod n q
  conv => lhs; arg 3; rw [← form]
  conv => rhs; arg 3; rw [← form]
  rw [digit_step _ _ _ hd,up_digit _ _ _ hd]
  by_cases h : n%q = 0
  · simp [h,beq_iff_eq] at ht
    simp [h,ht]
  · simp only [beq_iff_eq,if_neg h] at ht
    rw [if_neg h,filter_zero _ ht]

def state (M : Nat) [NeZero M] (q K d : Nat) : Sq M :=
  red M (geom d (uniform q K))

theorem state_rule (q K d : Nat) (Q : Poly M) (hq : 1 < q)
    (cert : numeratorOK q K d Q = true) :
    state M q K d = filt Q (up q (state M q K d)) := by
  apply diff_unique (d+K)
  rw [quotient_eq q K d Q hq cert, state,diff_geometric]
  conv => lhs; rw [uniform_rule q K hq,← geom_add,diff_geometric]
  funext n
  simp only [up,dilate,red]
  split <;> rfl
end AtlasPartitions
