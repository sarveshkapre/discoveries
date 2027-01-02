import Sharing.Three.TimingRules

/-! # The dealer uses the prefix alone
-/
namespace Three
open Hyper Finset Incidence
open Extra (Early)
open ThreeGroups (Shape)
noncomputable section
open scoped Classical

variable {n : ℕ} [NeZero n] {T : Family n} {e f g p I : Edge n}
  {i j k v w : Fin n} {F : Type} [Field F]

theorem known (T : Family n) (v : Fin n) : places (past T v) v = places T v := by
  simp only [places,prefix_initial T (le_refl v)]

variable (T : Family n) (z : Fin n → F) (s : ExtraKey F) (r : Tape F n)

theorem prefix_core (l : i ≤ v) : core z (past T v) s r i = core z T s r i := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have b : building (past T v) i ↔ building T i := by simp only [building,Sink,seen T l]
    by_cases m : building T i
    case neg =>
      rw [core.eq_def z (past T v),core.eq_def z T,dif_neg (mt b.mp m),dif_neg m]
    have a : first T i ∈ back T i := selected m.1
    have k := (advancing a).le.trans l
    rw [balance (b.mpr m),balance m,Extra.seen_first T l,prefix_inside T r k]
    apply congrArg₂ (· - ·) _ rfl
    apply congrArg (s - ·)
    refine sum_congr rfl fun j u ↦ ?_
    have lt := previous m u
    rw [give,give,ih _ lt (lt.le.trans l),prefix_entry z r (in_back.mp a).1 k u]

theorem prefix_rest (m : e ∈ back T v) :
    rest z (past T v) s r e = rest z T s r e := by
  unfold rest
  apply congrArg (s.2 - ·)
  refine sum_congr rfl fun i u ↦ ?_
  have l := (advancing m).le
  rw [give,give,prefix_core T z s r ((in_prev.mp u).2.le.trans l),
    prefix_entry z r (in_back.mp m).1 l u]

theorem prefix_dues (m : Sink T v) :
    dues z (past T v) s r v = dues z T s r v := by
  have l := prefix_left T (le_refl v)
  have b := prefix_right m (le_refl v)
  have q : outside (past T v) v = outside T v := by rw [outside,outside,l,b]
  rw [dues,dues,q]
  refine sum_congr rfl fun p d ↦ ?_
  have x : source (past T v) v p = source T v p := by rw [source,source,l,b]
  have k : source T v p < v := left_lt m (addressed d).1
  exact if_congr (fixed_pair (at_two m) p) (by simp only [x,prefix_core T z s r k.le]) rfl

theorem prefix_packet (v : Fin n) : packet z (past T v) s r v = packet z T s r v := by
  have l := le_refl v
  by_cases m : Sink T v
  case neg =>
    rw [packet,packet,if_neg (mt (prefix_sink T l).mp m),if_neg m,prefix_core T z s r l]
  have w : second (past T v) v = second T v := by
    simp only [second,Extra.seen_first T l,seen T l]
  obtain ⟨a,c,_⟩ := two le_rfl m
  rw [packet,packet,if_pos m,if_pos ((prefix_sink T l).mpr m),prefix_dues T z s r m,
    Extra.seen_first T l,w,prefix_rest T z s r a,prefix_rest T z s r c]

theorem history (v : Fin n) (p : Part n) :
    send z (past T v) s r v p = send z T s r v p := by
  rcases p with _|c|d|j
  · simp only [send,prefix_packet]
  · cases c <;> simp only [send,prefix_packet]
  · cases d <;> simp only [send,prefix_packet]
  exact prefix_book T r (le_refl v) j

end
end Three
