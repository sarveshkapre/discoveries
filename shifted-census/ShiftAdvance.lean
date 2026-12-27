module

public import ShiftPair

@[expose] public section

/-! Advancing one or two letters through a strictly increasing small word. -/
namespace Shift
open Finset
variable {a b d k m n p : ℕ} {f g : Obs} {w : Word}

theorem Alt.cycle (h : Alt f) (u : Word) (x : ℕ) (v : Word) :
    f (u++x::v) = eps v.length * f ((u++v)++[x]) := by
  induction v generalizing u with
  | nil => simp
  | cons y v ih =>
    rw [h u x y v]
    have e := ih (u++[y])
    simp only [List.append_assoc,List.singleton_append] at e ⊢
    rw [e,List.length_cons,ep1,neg_mul]

theorem adv_uniform (h : Alt f) (d : ℕ) (v : ℤ)
    (e : ∀ (u : Word) (x : ℕ) (t : Word), w=u++x::t → f ((u++t)++[x+d])=v) :
    adv d f w = oddI w.length * v := by
  induction w generalizing f with
  | nil => simp [adv]
  | cons a w ih =>
    have ee := e [] a w rfl
    have move := h.cycle [] (a+d) w
    simp only [List.nil_append] at ee move
    rw [adv,move,ee,ih (h.pre a) (by
      intro u x t eq
      exact e (a::u) x t (by rw [eq]; rfl))]
    rw [List.length_cons,odd_next,ep_odd]
    ring

theorem drop_letter {u t : Word} {i : ℕ} (gw : Good (u++i::t)) (s : Small m (u++i::t)) :
    Good (u++t) ∧ Small m (u++t) ∧ (u++t).length+1=(u++i::t).length := by
  have sub : (u++t).Sublist (u++i::t) := by
    clear gw s
    induction u with
    | nil => exact List.Sublist.cons i (List.Sublist.refl t)
    | cons a u ih => exact List.Sublist.cons_cons a ih
  refine ⟨List.Pairwise.sublist sub gw,fun x hx => s _ (sub.subset hx),?_⟩
  simp [Nat.add_assoc]

theorem adv_val (h : Good w) (s : Small d w) (q : Weight) :
    adv d (obs q) w = oddI w.length * q w.length := by
  refine adv_uniform (obs_alt q) _ _ ?_
  rintro u x t rfl
  obtain ⟨g,sm,len⟩ := drop_letter h s
  have g' : Good ((u++t)++[x+d]) := by
    refine List.pairwise_append.mpr ⟨g,by simp,?_⟩
    intro i hi j hj
    obtain rfl := List.mem_singleton.mp hj
    have := sm i hi
    omega
  rw [obs_inc q g',List.length_append,List.length_singleton,len]

theorem cross_append (a : ℕ) (v w : Word) :
    cross a (v++w) = cross a v * cross a w := by
  induction v with
  | nil => simp [cross]
  | cons b t ih =>
    rw [List.cons_append,cross,ih,cross,mul_assoc]

theorem adv_high (h : Good w) (s : Small d w) (q : Weight)
    (lo : Small b w) (hi : ∀ x ∈ w, b < x+d) :
    adv d (headAt b (obs q)) w =
      oddI w.length * (eps (w.length-1) * q (w.length+1)) := by
  refine adv_uniform ((obs_alt q).pre b) _ _ ?_
  rintro u x t rfl
  obtain ⟨g,sm,len⟩ := drop_letter h s
  have sm' := (drop_letter h lo).2.1
  have g' : Good ((u++t)++[x+d]) := by
    refine List.pairwise_append.mpr ⟨g,by simp,?_⟩
    intro i hh j hj
    obtain rfl := List.mem_singleton.mp hj
    have := sm i hh
    omega
  rw [head_apply,obs,signW,cross_append,cross_below sm',sign_inc g',cross,
    sgn_smaller (hi x (by simp)),cross,List.length_cons,List.length_append (bs:=[x+d]),
    List.length_singleton,← len]
  simp

theorem adv_restrict (d : ℕ) (h : Above a w) (e : ∀ v, Above a v → f v = g v) :
    adv d f w = adv d g w := by
  induction w generalizing f g with
  | nil => rfl
  | cons b t ih =>
    obtain ⟨l,r⟩ := above_cons.mp h
    rw [adv,adv,e _ (above_cons.mpr ⟨by omega,r⟩)]
    congr 1
    exact ih r (fun v hv => e (b::v) (above_cons.mpr ⟨l,hv⟩))

theorem adv_adv_val (h : Good w) (s : Small d w) (q : Weight) :
    adv d (adv d (obs q)) w = (w.length:ℤ) * q w.length := by
  induction w generalizing q with
  | nil => simp [adv]
  | cons a w ih =>
    obtain ⟨gt,gw⟩ := good_cons.mp h
    obtain ⟨lt,sw⟩ := small_cons.mp s
    let u : Weight := fun k => q (k+1)
    have high := adv_high gw sw q (b:=a+d) (sw.weaken (by omega))
      (fun x hx => Nat.add_lt_add_right (gt x hx) d)
    have eq : adv d (adv d (headAt a (obs q))) w =
        adv d (adv d (obs u)) w := by
      apply adv_restrict d gt
      intro v hv
      exact adv_restrict d hv (fun v h => by
        simp only [head_apply,obs,signW,cross_above h,List.length_cons,one_mul,u])
    have e : headAt a (adv d (obs q)) =
        headAt (a+d) (obs q) + adv d (headAt a (obs q)) := by
      funext t
      rw [head_apply,adv]
      rfl
    have single : obs q ((a+d+d)::w) = eps w.length * q (w.length+1) := by
      simp only [obs,signW,cross_below (sw.weaken (show d ≤ a+d+d by omega)),
        sign_inc gw,mul_one,List.length_cons]
    rw [adv,e,adv_add,Pi.add_apply,adv,eq,high,ih gw sw,single,
      List.length_cons,Nat.cast_add,Nat.cast_one]
    dsimp only [u]
    have flip : oddI w.length * eps (w.length-1) = oddI w.length := by
      cases w with
      | nil => rfl
      | cons b v =>
        rw [List.length_cons,Nat.add_sub_cancel,odd_next,ep_odd]
        linear_combination 2*odd_sq v.length
    rw [← mul_assoc,flip,ep_odd w.length]
    ring

end Shift
