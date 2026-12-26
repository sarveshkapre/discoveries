import Forms
import Cert
namespace AtlasPartitions
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
variable {N : Nat} [NeZero N]

theorem stepZero (m h t : Nat) (S : Bag N) (ok : basis N m h = true) :
    Good m h 0 (2^t) S ↔ clean (zeros m h t S) = true := by
  induction t generalizing S with
  | zero => exact goodOne _ _ _ _
  | succ t ih =>
    rw [Nat.pow_succ,Nat.mul_comm]
    exact (goodStep m h 0 0 _ S ok (by exact Nat.pow_pos (by omega))).trans (ih _)

theorem close (m h : Nat) (rs : List (Row N)) (v : audit m h rs = true)
    (r : Row N) (mem : r ∈ rs) (b : Nat) (hb : b<2) : nextR m h b r ∈ rs := by
  simp only [audit,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at v
  rcases (show b=0 ∨ b=1 by omega) with rfl|rfl
  · exact (v.2 r mem).1.2
  · exact (v.2 r mem).2

theorem atEnd (m h : Nat) (rs : List (Row N)) (v : audit m h rs = true)
    (t : Nat) (r : Row N) (mem : r ∈ rs) (y : Fits r.2 0) :
    clean (zeros m h t r.1) = true := by
  induction t generalizing r with
  | zero =>
    simp only [audit,Bool.and_eq_true,List.all_eq_true] at v
    have f := (v.2 r mem).1.1
    rw [if_pos ((fZero _).mp y)] at f
    exact f
  | succ t ih =>
    exact ih _ (close m h rs v r mem 0 (by decide)) ((fStep r.2 0 0 (by decide)).mp y)

theorem sound (m h : Nat) (rs : List (Row N)) (v : audit m h rs = true)
    (i u : Nat) (lt : u<2^i) (r : Row N) (mem : r ∈ rs) :
    Good m h u (2^(i+5)) r.1 ↔ Fits r.2 u := by
  have ok : basis N m h = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp v).1).1
  induction i generalizing r u with
  | zero =>
    have : u=0 := by simpa using lt
    subst u
    rw [stepZero m h _ _ ok]
    refine ⟨fun p => ?_,atEnd _ _ _ v _ r mem⟩
    rw [fZero]
    simp only [audit,Bool.and_eq_true,List.all_eq_true] at v
    have f := (v.2 r mem).1.1
    cases e : yes r.2
    · simp [e,p] at f
    · rfl
  | succ i ih =>
    have e := Nat.div_add_mod u 2
    have b := Nat.mod_lt u (by decide : 0<2)
    rw [Nat.pow_succ] at lt
    rw [← e, fStep _ _ _ b, show i+1+5=i+5+1 by omega, Nat.pow_succ,Nat.mul_comm (2^(i+5)),
        goodStep _ _ _ _ _ _ ok (Nat.pow_pos (by decide))]
    exact ih (u/2) (by omega) _ (close _ _ _ v _ mem _ b)

def avoids (N c : Nat) := ∀ n, ¬N ∣ uniform 2 c n
theorem core (m h c u i : Nat) (t : test N m = true) (lo : 1≤h) (hi : h≤m)
    (eq : c+h=m*u) (hu : u<2^i) :
    (∀ n < 2^(i+5), ¬N ∣ uniform 2 c n) ↔ Fits (initT m h) u := by
  obtain ⟨rs,v⟩ := passed m h t lo hi
  have r := v
  simp only [audit,Bool.and_eq_true,List.contains_iff_mem] at r
  have g := sound m h rs v i u hu _ r.1.2
  have one (s : Sq N) : filt [1] s = s := diff_none s
  have rediff (n : Nat) : red N (uniform 2 c) n ≠ 0 ↔ ¬ N ∣ uniform 2 c n := by
    simp only [red,ne_eq,Fin.ext_iff,Fin.val_ofNat,Fin.val_zero,Nat.dvd_iff_mod_eq_zero]
  simpa only [seed,Good,List.mem_singleton,forall_eq,one,startEq m h u c r.1.1 eq,rediff] using g

theorem criteria (m h c u : Nat) (t : test N m = true) (lo : 1≤h) (hi : h≤m)
    (eq : c+h=m*u) : avoids N c ↔ Fits (initT m h) u := by
  constructor
  · intro a; exact (core m h c u u t lo hi eq (Nat.lt_pow_self (by decide))).mp (fun n _ => a n)
  · intro a n
    have b := Nat.lt_pow_self (n:=n+u) (by decide : 1<2)
    have w : u<2^(n+u) := by omega
    have f := (core m h c u (n+u) t lo hi eq w).mpr a
    apply f
    rw [Nat.pow_add]; simp; omega
end AtlasPartitions
