import RealCompression
namespace NestedCut.Four.Rect
open MeasureTheory Set Filter
noncomputable section
set_option maxHeartbeats 1500000


/-- The inequalities forced by a one at (i,j,k). -/
abbrev PairFn := ℝ → ℝ → ℝ
def Up (a b c : PairFn) (i j k : ℝ) :=
  (∀ x y, x ≤ i → j ≤ y → k ≤ a x y) ∧
  (∀ x y, j ≤ x → y ≤ k → i ≤ b x y) ∧
  (∀ x y, x ≤ i → y ≤ k → 1-j ≤ c x y)

def Down (a b c : PairFn) (i j k : ℝ) :=
  (∀ x y, i ≤ x → y ≤ j → a x y ≤ k) ∧
  (∀ x y, x ≤ j → k ≤ y → b x y ≤ i) ∧
  (∀ x y, i ≤ x → k ≤ y → c x y ≤ 1-j)

abbrev In (x : ℝ) := x ∈ Icc (0:ℝ) 1
structure Profile where
  a : PairFn
  b : PairFn
  c : PairFn
  ra : ∀ x y, In (a x y)
  rb : ∀ x y, In (b x y)
  rc : ∀ x y, In (c x y)
  ma : ∀ x y i j, x ≤ i → j ≤ y → a i j ≤ a x y
  mb : ∀ x y i j, x ≤ i → j ≤ y → b x y ≤ b i j
  cases3 : ∀ i j k, In i → In j → In k → Up a b c i j k ∨ Down a b c i j k

namespace Profile
def val (p : Profile) (x y : ℝ) := p.a x y + p.b x y - 1 + s * (p.c x y - 1/2)
def sq (p : Profile) (r : ℝ × ℝ) := (p.val r.1 r.2)^2

def swap (p : Profile) : Profile where
  a := fun x y => p.b y x
  b := fun x y => p.a y x
  c := fun x y => p.c y x
  ra := fun x y => p.rb y x
  rb := fun x y => p.ra y x
  rc := fun x y => p.rc y x
  ma := fun x y i j hx hy => p.mb j i y x hy hx
  mb := fun x y i j hx hy => p.ma j i y x hy hx
  cases3 := by
    intro i j k hi hj hk
    rcases p.cases3 k j i hk hj hi with ⟨ha,hb,hc⟩|⟨ha,hb,hc⟩
    · exact .inl ⟨fun x y hx hy => hb y x hy hx, fun x y hx hy => ha y x hy hx,
        fun x y hx hy => hc y x hy hx⟩
    · exact .inr ⟨fun x y hx hy => hb y x hy hx, fun x y hx hy => ha y x hy hx,
        fun x y hx hy => hc y x hy hx⟩

lemma invRange {x : ℝ} (hx : In x) : In (1-x) :=
  ⟨sub_nonneg.mpr hx.2,sub_le_self _ hx.1⟩

def dual (p : Profile) : Profile where
  a := fun x y => 1 - p.a (1-x) (1-y)
  b := fun x y => 1 - p.b (1-x) (1-y)
  c := fun x y => 1 - p.c (1-x) (1-y)
  ra := fun x y => invRange (p.ra _ _)
  rb := fun x y => invRange (p.rb _ _)
  rc := fun x y => invRange (p.rc _ _)
  ma := fun x y i j hx hy => sub_le_sub_left (p.ma _ _ _ _ (by linarith) (by linarith)) _
  mb := fun x y i j hx hy => sub_le_sub_left (p.mb _ _ _ _ (by linarith) (by linarith)) _
  cases3 := by
    intro i j k hi hj hk
    rcases p.cases3 _ _ _ (invRange hi) (invRange hj) (invRange hk) with ⟨ha,hb,hc⟩|⟨ha,hb,hc⟩
    · right
      refine ⟨?_,?_,?_⟩ <;> intro x y hx hy
      · linarith [ha (1-x) (1-y) (by linarith) (by linarith)]
      · linarith [hb (1-x) (1-y) (by linarith) (by linarith)]
      · linarith [hc (1-x) (1-y) (by linarith) (by linarith)]
    · left
      refine ⟨?_,?_,?_⟩ <;> intro x y hx hy
      · linarith [ha (1-x) (1-y) (by linarith) (by linarith)]
      · linarith [hb (1-x) (1-y) (by linarith) (by linarith)]
      · linarith [hc (1-x) (1-y) (by linarith) (by linarith)]

lemma sq_swap (p : Profile) (z : ℝ × ℝ) : p.swap.sq z = p.sq z.swap := by
  simp [sq,val,swap,add_comm]

def reflect (z : ℝ × ℝ) := (1-z.1,1-z.2)
lemma sq_dual (p : Profile) (z : ℝ × ℝ) : p.dual.sq z = p.sq (reflect z) := by
  simp only [sq,val,dual,reflect]; ring

end Profile

end
end NestedCut.Four.Rect
