module

public import ShiftTree

@[expose] public section

/-! The parity test separates the two kinds of growth. A commutator then
reads every part. Depth is counted in edges. -/
namespace Shift
open Finset
variable {a b d k m n p : ℕ} {f g : Obs} {w : Word}
variable {u v : Word} {q r : Weight}

def Visible (k r : ℕ) (f : Obs) :=
  ∀ ⦃u v : Word⦄ ⦃m : ℕ⦄, Good u → Good v → Small m u → Small m v →
    m+r < 2^k → Twin (2^k+r) u v → f u=f v

theorem Visible.sub (a : Visible k d f) (b : Visible k d g) :
    Visible k d (f-g) := by
  intro u v m gu gv su sv size h
  rw [Pi.sub_apply,Pi.sub_apply,a gu gv su sv size h,b gu gv su sv size h]

theorem Visible.pair_ops (vis : Visible k d f) (alt : Alt f) :
    Visible k (d+1) (headAt 0 f) ∧ Visible k (d+1) (adv 1 f) := by
  have j (u v : Word) (m : ℕ) (gu : Good u) (gv : Good v) (su : Small m u)
      (sv : Small m v) (size : m+(d+1)<2^k) (h : Twin (2^k+(d+1)) u v) :
      f (0::u) = f (0::v) ∧ adv 1 f u = adv 1 f v := by
    have l := (h.trim (k:=2^k) (by omega)).parity gu gv
      (su.weaken (by omega)) (sv.weaken (by omega))
    have S : m+1+d < 2^k := by omega
    have h' : Twin (2^k+d+1) u v := h
    have e : f (0::u) = f (0::v) := by
      rw [←alt.mask_sum gu,←alt.mask_sum gv]
      apply h'.eval
      intro a ha b hb c
      have ga := (mem_kids.mp ha).2
      have gb := (mem_kids.mp hb).2
      have sa := small_kid su ha
      have sb := small_kid sv hb
      have eq := (c.trim (k:=2^k) (by omega)).parity ga gb
        (sa.weaken (by omega)) (sb.weaken (by omega))
      rw [mask,mask,l,eq,vis ga gb sa sb S c]
    have all : up f u = up f v := by
      rw [←legal_sum alt gu,←legal_sum alt gv]
      exact h'.eval _ _ (fun _ ha _ hb c => vis (mem_kids.mp ha).2 (mem_kids.mp hb).2
        (small_kid su ha) (small_kid sv hb) S c)
    rw [up,up,e] at all
    exact ⟨e,add_left_cancel all⟩
  constructor
  · intro u v m gu gv su sv s h
    exact (j _ _ _ gu gv su sv s h).1
  · intro u v m gu gv su sv s h
    exact (j _ _ _ gu gv su sv s h).2

theorem Visible.head (i : ℕ) (vis : Visible k d f) (a : Alt f) :
    Visible k (d+(i+1)) (headAt i f) := by
  induction i generalizing d f with
  | zero => exact (vis.pair_ops a).1
  | succ i ih =>
    have x : Visible k (d+1+(i+1)) (headAt i (adv 1 f)) := ih (vis.pair_ops a).2 (a.advancing 1)
    have y : Visible k (d+(i+1)+1) (adv 1 (headAt i f)) := ((ih vis a).pair_ops (a.pre i)).2
    rw [show d+1+(i+1) = d+(i+1)+1 by omega] at x
    have e : headAt (i+1) f = headAt i (adv 1 f) - adv 1 (headAt i f) := by
      funext t
      rw [Pi.sub_apply,head_apply,head_apply,adv,add_sub_cancel_right]
    rw [e,← Nat.add_assoc]
    exact x.sub y

theorem entry_read (gu : Good u) (gv : Good v) (su : Small m u) (sv : Small m v)
    (size : m+(d+1)<2^k) (h : Twin (2^k+(d+1)) u v) : d ∈ u ↔ d ∈ v := by
  have vis : Visible k 0 (obs (fun _ => 1)) := by
    intro u v m gu gv _ _ _ _
    rw [obs_inc _ gu,obs_inc _ gv]
  have t : Visible k (0+(d+1)) (headAt d (obs (fun _ => 1))) := vis.head d (obs_alt _)
  rw [zero_add] at t
  have z := t gu gv su sv size h
  simp only [head_apply,obs,signW,sign_inc gu,sign_inc gv,mul_one] at z
  have r := cross_sq d u
  rw [z,cross_sq] at r
  by_cases a : d ∈ u <;> by_cases b : d ∈ v <;> simp [a,b] at r ⊢

/-- All strict partitions whose parts are at most m are distinguished
by rooted, unlabelled truncations of depth 5m. -/
theorem linear_depth (gu : Good u) (gv : Good v) (su : Small m u) (sv : Small m v)
    (h : Twin (5*m) u v) : u = v := by
  apply List.Pairwise.eq_of_mem_iff gu gv
  intro i
  by_cases b : i < m
  · obtain ⟨k,lo,hi⟩ := dyadic_size (show 0<m by omega)
    exact entry_read gu gv su sv (k:=k) (by omega) (h.trim (by omega))
  · exact iff_of_false (fun hu => b (su i hu)) (fun hv => b (sv i hv))

end Shift
