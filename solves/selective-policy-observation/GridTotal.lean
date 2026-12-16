import GridCut

namespace GridCut

def weight (fs : List Fiber) := (fs.map List.length).sum
def low : Labeling := fun i => decide (i = 0)
def high : Labeling := fun i => decide (i ≠ 1)

private theorem two_ends (f : Fiber) :
    fee low f + fee high f ≤ f.length + forced f := by
  have h {p : Labeling} : fee p f ≤ f.length := by
    unfold fee
    split <;> simp
  by_cases z : 0 ∈ f
  · by_cases o : 1 ∈ f
    · simpa [forced,z,o] using Nat.add_le_add (h (p := low)) (h (p := high))
    · have a : ¬ split high f = true := by
        intro hf
        obtain ⟨i,hi,hb⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp hf).2
        have : i = 1 := by simpa [high] using hb
        exact o (this ▸ hi)
      have hb : fee high f = 0 := by simp [fee,a]
      have hh := h (p := low)
      omega
  · have a : ¬ split low f = true := by
      intro hf
      obtain ⟨i,hi,hb⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp hf).1
      have : i = 0 := by simpa [low] using hb
      exact z (this ▸ hi)
    have hb : fee low f = 0 := by simp [fee,a]
    have hh := h (p := high)
    omega

theorem endpoints (fs : List Fiber) :
    score fs low + score fs high ≤ weight fs + separate fs := by
  induction fs with
  | nil => simp [score,weight,separate]
  | cons f fs ih =>
    have h := two_ends f
    simp only [score,weight,separate,List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem half (fs : List Fiber) :
    ∃ p, Pinned p ∧ 2 * score fs p ≤ weight fs + separate fs := by
  have h := endpoints fs
  by_cases l : score fs low ≤ score fs high
  · exact ⟨low,by decide,by omega⟩
  · exact ⟨high,by decide,by omega⟩

/-- The floor is computed separately for every family. A schedule uses a
possibly different labeling at each position, including repeated data. -/
def floors (zs : List Packet) := (zs.map fun z => separate (fibers z.data)).sum
def cost (zs : List Packet) (p : Nat → Labeling) : Nat :=
  match zs with
  | [] => 0
  | z :: zs => score (fibers z.data) (p 0) + cost zs (fun i => p (i+1))

def Minimum (zs : List Packet) (b v : Nat) : Prop :=
  floors zs = b ∧
  (∃ p, (∀ i, Pinned (p i)) ∧ cost zs p = v) ∧
  ∀ p, (∀ i, Pinned (p i)) → v ≤ cost zs p

def bases (zs : List Packet) := (zs.map Packet.base).sum
def values (zs : List Packet) := (zs.map fun z => z.base + z.gap).sum

theorem checked (zs : List Packet) (pass : zs.all verify = true) :
    Minimum zs (bases zs) (values zs) := by
  induction zs with
  | nil =>
    refine ⟨rfl,⟨fun _ => low,fun _ => (by decide : Pinned low),rfl⟩,fun _ _ => le_rfl⟩
  | cons z zs ih =>
    rw [List.all_cons,Bool.and_eq_true] at pass
    obtain ⟨eb,⟨u,hu,eu⟩,bound⟩ := optimum z pass.1
    obtain ⟨bb,⟨p,hp,ep⟩,lowerTail⟩ := ih pass.2
    have a : floors (z :: zs) = separate (fibers z.data) + floors zs := rfl
    have b : bases (z :: zs) = z.base + bases zs := rfl
    have c : values (z :: zs) = (z.base + z.gap) + values zs := rfl
    refine ⟨by rw [a,b,eb,bb],?_,?_⟩
    · refine ⟨(fun i => Nat.casesOn i u p),?_,?_⟩
      · intro i
        cases i with
        | zero => exact hu
        | succ i => exact hp i
      · rw [c]
        exact congrArg₂ Nat.add eu ep
    · intro q hq
      rw [c,cost]
      exact Nat.add_le_add (bound _ (hq 0)) (lowerTail _ (fun i => hq (i+1)))

theorem checked_totals (zs : List Packet) (b v : Nat) (h : zs.all verify = true)
    (hb : bases zs = b) (hv : values zs = v) : Minimum zs b v := by
  rw [← hb,← hv]
  exact checked zs h

end GridCut

#print axioms GridCut.endpoints
#print axioms GridCut.half
#print axioms GridCut.checked_totals
