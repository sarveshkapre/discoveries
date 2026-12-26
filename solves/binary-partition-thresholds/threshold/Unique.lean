import Isolation
import Maximum
namespace AtlasPartitions.Isolation
open General
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000
variable {h : Nat}

def Safe (h u : Nat) (S : Bag 64) := ∀ P ∈ S, ∀ n, valAt 32 h u P n ≠ 0
def Bad (h u n : Nat) (P : Poly 64) :=
  valAt 32 h u P n + valAt 32 h u P n = 0

theorem carry (b : Nat) (t : Option Nat) (u : Nat) (_hb : b < 2) :
    remStep b t = some u → t = some (2*u+b) := by
  cases t with
  | none => simp [remStep]
  | some i =>
    simp only [remStep,Option.bind_some]
    split <;> simp <;> omega

theorem cleanSafe {S : Bag 64} (x : Safe h 0 S) : clean S = true :=
  (goodOne 32 h 0 S).mp fun P hp i _ => x P hp i

theorem move (p : Precision 64 32 h) (S : Bag 64) (u b : Nat)
    (x : Safe h (2*u+b) S) :
    Safe h u (nextS 32 h b S) ∧ clean (raw 32 h b S) = true := by
  have y : Safe h u (raw 32 h b S) := by
    intro P hp i
    obtain ⟨Q,hq,hp⟩ := List.mem_flatMap.mp hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    unfold valAt
    rcases hp with rfl|rfl
    · rw [← step p _ _ _ _ _ (by decide)]; exact x Q hq _
    · rw [← step p _ _ _ _ _ (by decide)]; exact x Q hq _
  refine ⟨?_,(goodOne 32 h u _).mp (fun P hp i _ => y P hp i)⟩
  intro P hp i
  exact (goodNorm 32 h u b (i+1) S (by omega)).mpr
    (fun Q hq j _ => y Q hq j) P hp i (by omega)

theorem safeTail (p : Precision 64 32 h) (S : Bag 64) (j : Nat) (x : Safe h 0 S) :
    clean (AtlasPartitions.zeros 32 h j S) = true := by
  induction j generalizing S with
  | zero => exact cleanSafe x
  | succ j ih => exact ih _ (move p S 0 0 x).1

theorem badNorm (P : Poly 64) (u i : Nat) (x : Bad h u i P) :
    Bad h u i (normalize P) := by
  unfold normalize
  dsimp only
  split
  · unfold Bad valAt at *
    rw [filt_scale,← mf,x,Fin.mul_zero]
  · exact x

theorem only (p : Precision 64 32 h) (ok : check h = true)
    (t u n : Nat) (lt : u+n < 2^t) (s : Node) (mem : s ∈ rows h)
    (x : Safe h u s.1) (P : Poly 64) (hp : P ∈ s.1) (y : Bad h u n P) :
    s.2 = some u := by
  simp only [check,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at ok
  induction t generalizing u n s P with
  | zero =>
    have a : u=0 := by omega
    have b : n=0 := by omega
    subst u n
    have g := (ok.2 s mem).1.1
    have q := safeTail p s.1 6 x
    simp only [guardRow,q,Bool.not_true,Bool.or_false,Bool.or_eq_true,beq_iff_eq] at g
    refine g.resolve_right (fun w => ?_)
    have v := List.all_eq_true.mp w P hp
    unfold Bad valAt at y
    rw [headVal] at y
    simp only [clear,bne_iff_ne] at v
    exact v y
  | succ t ih =>
    have b : u%2<2 := by omega
    have d : n%2<2 := by omega
    have a := move p s.1 (u/2) (u%2) (by rw [Nat.div_add_mod]; exact x)
    have mem' : edge h (u%2) s ∈ rows h := by
      rcases (show u%2=0 ∨ u%2=1 by omega) with z|z <;> rw [z]
      · exact (ok.2 s mem).1.2
      · exact (ok.2 s mem).2
    let Q := child 32 h (u%2) (n%2) P
    have incl : normalize Q ∈ nextS 32 h (u%2) s.1 := by
      rw [nextS,if_pos a.2,sorted_mem]
      apply List.mem_map.mpr
      refine ⟨Q,List.mem_flatMap.mpr ⟨P,hp,?_⟩,rfl⟩
      unfold Q
      rcases (show n%2=0 ∨ n%2=1 by omega) with z|z <;> simp [z]
    have z : Bad h (u/2) (n/2) Q := by
      unfold Bad valAt Q
      rw [← step p _ _ _ _ _ d,Nat.div_add_mod,Nat.div_add_mod]
      exact y
    rw [Nat.pow_succ] at lt
    have ans := ih (u/2) (n/2) (by omega) _ mem' a.1 _ incl (badNorm Q _ _ z)
    have r := carry _ s.2 _ b ans
    rwa [Nat.div_add_mod] at r

theorem uniqueIf (v : full = true) (c : Nat)
    (a : ∃ n, 32 ∣ uniform 2 c n) (b : ∀ n, ¬64 ∣ uniform 2 c n) : c = 137 := by
  obtain ⟨n,w⟩ := a
  let h := 32-c%32
  let u := c/32+1
  have e : c+h=32*u := by unfold h u; omega
  have p : Precision 64 32 h := ⟨Nat.sub_le _ _,by decide,⟨5,rfl⟩,rfl⟩
  have g (i : Nat) : (valAt 32 h u ([1] : Poly 64) i).val = uniform 2 c i %64 := by
    have l (s : Sq 64) : filt [1] s = s := diff_none s
    rw [valAt,start p _ _ e,l]; rfl
  have x : Safe h u (root h).1 := by
    intro P hp i ha
    have : P=[1] := List.mem_singleton.mp hp
    subst P
    have j := g i
    rw [ha,Fin.val_zero] at j
    exact b i (Nat.dvd_iff_mod_eq_zero.mpr j.symm)
  have y : Bad h u n [1] := by
    unfold Bad
    apply Fin.ext
    rw [Fin.val_add,g,Fin.val_zero]
    omega
  have lo : h>0 := by unfold h;omega
  have hi : h≤32 := p.le
  have ok := List.all_eq_true.mp v (h-1) (List.mem_range.mpr (by omega))
  change check (h-1+1) = true at ok
  rw [Nat.sub_add_cancel lo] at ok
  have incl : root h ∈ rows h := by
    simp only [check,Bool.and_eq_true,List.contains_iff_mem] at ok
    exact ok.1
  have t := only p ok ((u+n).log2+1) u n Nat.lt_log2_self _ incl x [1] (by simp [root]) y
  simp only [root] at t
  split at t <;> simp at t <;> omega
#print axioms uniqueIf
end AtlasPartitions.Isolation
