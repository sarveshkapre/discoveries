module

public import ShiftCut
public import ShiftBin

@[expose] public section

/-! Jump by a prime number of boxes. The proof successively removes the
largest letter that an observable can detect. -/
namespace Shift
open Finset
variable {a b d k m n p : ℕ} {f g : Obs} {w : Word}

def eps (i : ℕ) : ℤ := (-1)^i

@[simp] theorem ep0 : eps 0 = 1 := rfl
@[simp] theorem ep1 (i : ℕ) : eps (i+1) = -eps i := by
  simp [eps,pow_succ]
theorem ep_sq (i : ℕ) : eps i * eps i = 1 := by
  induction i with
  | zero => rfl
  | succ i ih => simp [ih]

def mate (m i : ℕ) := 2*m-1-i

def pair (m : ℕ) (f : Obs) : Obs := fun t =>
  ∑ i ∈ range m, (-2 * eps i) * f (i :: mate m i :: t)

def jump (m : ℕ) (f : Obs) : Obs := fun t =>
  adv (2*m+1) f t + f (2*m :: t) + pair m f t

theorem jump_end (a m : ℕ) (f : Obs) (w : Word) :
    jump m f (w++[a]) = jump m (endAt a f) w + f (w++[a+(2*m+1)]) := by
  have h := congrFun (adv_end a (2*m+1) f) w
  simp only [end_apply,Pi.add_apply] at h
  simp only [jump,pair,h,end_apply,List.cons_append]
  ring

theorem jump_sub (m : ℕ) (f g : Obs) (w : Word) :
    jump m (f-g) w = jump m f w - jump m g w := by
  simp only [jump,adv_sub,Pi.sub_apply,pair,mul_sub,sum_sub_distrib]
  ring

theorem jump_vac (m : ℕ) (h : Alt f) : jump m (up f) [] = jump m f [0] := by
  let x (i : ℕ) : ℤ := 2 * eps i * f [i,2*m-i]
  have hsum : pair m (up f) [] = pair m f [0] + (x m - x 0) := by
    rw [← sum_range_sub x]
    unfold pair
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    have e : f [0,i,mate m i] = f [i,mate m i,0] := by
      have e2 := (h.pre i).swap 0 (mate m i) []
      simp only [head_apply] at e2
      rw [h.swap 0 i,e2]
      ring
    simp only [up,adv,head_apply,e,x,ep1]
    rw [show mate m i+1=2*m-i by unfold mate; omega,
      show 2*m-(i+1)=mate m i by unfold mate; omega]
    ring
  have last : x m = 0 := by
    unfold x
    rw [show 2*m-m=m by omega,h.kill m [],mul_zero]
  have first : x 0 = 2 * f [0,2*m] := by simp [x]
  rw [jump,jump,hsum,last,first]
  simp only [adv,up, Nat.zero_add]
  rw [h.swap (2*m) 0 []]
  ring

theorem jump_comm (h : Alt f) (hp : (2*m+1).Prime) :
    walk (2*m+1) (comm f) [] ≡ jump m (comm f) [] [ZMOD ((2*m+1:ℕ):ℤ)] := by
  rw [comm,walk_sub,Pi.sub_apply,jump_sub,jump_vac m h,walk_up,
    show up (walk (2*m+1) f) [] = walk (2*m+1) f [0] by simp [up,adv]]
  have r := append_prime hp 0 f []
  have s := jump_end 0 m f []
  simp only [List.nil_append,Nat.zero_add] at r s
  rw [s]
  exact ((r.sub (Int.ModEq.refl _)).trans
      (by rw [add_sub_cancel_left,add_sub_cancel_left]))

theorem zero_walk (k : ℕ) : walk k 0 = 0 := by
  have h := walk_sub k (0:Obs) 0
  simpa only [sub_self] using h

theorem prime_vac_aux (hp : (2*m+1).Prime) (d : ℕ) {f : Obs} (h : Alt f)
    (hs : ∀ t, Small d t → f t = 0) :
    walk (2*m+1) f [] ≡ jump m f [] [ZMOD ((2*m+1:ℕ):ℤ)] := by
  by_cases hd : 2*m+1 ≤ d
  · have hw := walk_mod (m:=0) (n:=2*m+1) (p:=2*m+1) (w:=[]) (f:=f) (g:=0)
        small_nil (by
          intro t ht
          rw [Nat.zero_add] at ht
          rw [hs _ (ht.weaken hd)]
          exact Int.ModEq.refl _)
    have pair0 : pair m f [] = 0 := by
      apply sum_eq_zero
      intro i hi
      have := mem_range.mp hi
      rw [hs _ (by simp [mate]; omega),mul_zero]
    rw [zero_walk] at hw
    rw [jump,adv,hs _ (by simp; omega),pair0,add_zero,add_zero]
    exact hw
  · have hrec := prime_vac_aux hp (d+1) (h.minus (h.lowering d).comm)
        (fun _ hw => peel h hs hw)
    rw [walk_sub,Pi.sub_apply,jump_sub] at hrec
    have add := hrec.add (jump_comm (h.lowering d) hp)
    rwa [sub_add_cancel,sub_add_cancel] at add
termination_by 2*m+1-d
decreasing_by omega

theorem prime_jump (hp : (2*m+1).Prime) (h : Alt f) (w : Word) :
    walk (2*m+1) f w ≡ jump m f w [ZMOD ((2*m+1:ℕ):ℤ)] := by
  induction w using List.reverseRecOn generalizing f with
  | nil =>
    let one : Obs := fun v => if v=[] then f [] else 0
    have ha : Alt one := by intro t a b u; simp [one]
    have hz : ∀ t, Small 0 t → (f-one) t = 0 := by
      rintro (_|⟨a,t⟩) hv <;> simp_all [one]
    have res := prime_vac_aux hp 0 (h.minus ha) hz
    have wo : walk (2*m+1) one [] = 0 := by
      have h1 : up one = 0 := by
        have h0 (t : Word) : adv 1 one t = 0 := by
          cases t with
          | nil => rfl
          | cons x t =>
            rw [adv,show headAt x one=0 by funext u; simp [one]]
            have e := adv_sub 1 (0:Obs) 0
            simp only [sub_self] at e
            simp [one,e]
        funext t
        simp [up,h0,one]
      rw [walk,← walk_up,h1,zero_walk]
      rfl
    have jo : jump m one [] = 0 := by simp [jump,adv,pair,one]
    rwa [walk_sub,Pi.sub_apply,wo,jump_sub,jo,sub_zero,sub_zero] at res
  | append_singleton w a ih =>
    rw [jump_end]
    exact (append_prime hp a f w).trans ((ih (h.post a)).add_right _)

end Shift
