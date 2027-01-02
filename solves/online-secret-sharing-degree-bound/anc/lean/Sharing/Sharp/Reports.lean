import Sharing.Sharp.Dealer

/-! # Slot choices are fixed as soon as the partner arrives
-/
namespace Incidence
open Hyper Finset
open Extra (Links Early)
noncomputable section
open scoped Classical

variable {n : ℕ} [NeZero n] {T : Family n} {e f g p I : Edge n}
  {i j k v w : Fin n} {F : Type} [Field F]

theorem full_report (l : w ≤ v) (a : ¬Early w) : past T v = T :=
  terminal (by unfold Early at *; omega)

theorem seen_live (T : Family n) (l : w ≤ v) : Live (past T v) w ↔ Live T w := by
  simp only [Live,seen T l]

theorem seen_thin (T : Family n) (l : w ≤ v) : Thin (past T v) w ↔ Thin T w := by
  by_cases a : Early w
  · simp [Thin,Patch,Short,Sink,a,seen T l]
  rw [full_report l a]

theorem seen_short (T : Family n) (l : w ≤ v) : Short (past T v) w ↔ Short T w := by
  by_cases a : Early w
  · simp [Short,a]
  rw [full_report l a]

theorem seen_mark (T : Family n) (l : w ≤ v) : mark (past T v) w = mark T w := by
  by_cases a : Early w
  · simp only [mark,if_pos a]
  rw [full_report l a]

theorem seen_uses (T : Family n) (l : last e ≤ v) (i : Fin n) :
    Uses (past T v) i e ↔ Uses T i e := by
  have m : old (past T v) i e ↔ old T i e := by
    constructor
    · rintro ⟨f,hf,hi,t⟩
      exact ⟨f,(in_past.mp hf).1,hi,t⟩
    rintro ⟨f,hf,hi,t⟩
    exact ⟨f,in_past.mpr ⟨hf,t.le.trans l⟩,hi,t⟩
  simp only [Uses,m,seen_short T l]

theorem seen_held (T : Family n) (l : w ≤ v) (i : Fin n) :
    Held (past T v) i w ↔ Held T i w := by
  rw [Held,seen T l,Held]
  exact exists_congr fun e ↦ and_congr_right fun m ↦
    seen_uses T ((advancing m).le.trans l) i

theorem seen_borrow (T : Family n) (l : i ≤ v) (j : Fin n) :
    Borrow (past T v) i j ↔ Borrow T i j := by
  by_cases a : j < i
  · simp only [Borrow,seen_live T (a.le.trans l),seen_held T l]
  simp [Borrow,a]

omit [Field F] in
theorem seen_slot (T : Family n) (r : Seeds F n) (l : i ≤ v) (j : Fin n) :
    slot (past T v) r i j = slot T r i j := by
  simp only [slot,seen_borrow T l]

theorem seen_bonus (T : Family n) (z : Fin n → F) (r : Seeds F n) (l : last e ≤ v)
    (i : Fin n) : bonus z (past T v) r e i = bonus z T r e i := by
  rw [bonus,bonus,if_congr (seen_uses T l i) rfl rfl,seen_mark T l]
  split
  · next u => rw [seen_slot T r ((in_prev.mp u.1).2.le.trans l)]
  rfl

theorem seen_base (T : Family n) (z : Fin n → F) (s : Plane F) (r : Seeds F n)
    (l : i ≤ v) : base z (past T v) s r i = base z T s r i := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rw [base.eq_def z (past T v),base.eq_def z T]
    by_cases a : Links T i
    · rw [dif_pos ((Extra.seen_links T l).mpr a),dif_pos a,Extra.seen_first T l]
      congr 1
      refine sum_congr rfl fun j _ ↦ ?_
      have t := Extra.earlier a j.property
      rw [ih _ t (t.le.trans l),seen_bonus T z r ((advancing a.member).le.trans l)]
    rw [dif_neg a,dif_neg (mt (Extra.seen_links T l).mp a)]

end
end Incidence
