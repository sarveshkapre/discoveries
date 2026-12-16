import Mathlib

/- A certificate for a minimum over binary labelings.
0 always maps to true, 1 to false. A free cell has its own index ≥ 2. -/
namespace GridCut

abbrev Labeling := Nat → Bool
abbrev Fiber := List Nat
def Pinned (p : Labeling) := p 0 = true ∧ p 1 = false
instance (p : Labeling) : Decidable (Pinned p) := by unfold Pinned; infer_instance

def split (p : Labeling) (f : Fiber) := f.any p && f.any (fun i => !(p i))
def fee (p : Labeling) (f : Fiber) := if split p f then f.length else 0
def forced (f : Fiber) := if 0 ∈ f ∧ 1 ∈ f then f.length else 0

def score (fs : List Fiber) (p : Labeling) := (fs.map (fee p)).sum
def separate (fs : List Fiber) := (fs.map forced).sum

theorem forced_le (p : Labeling) (hp : Pinned p) (f : Fiber) : forced f ≤ fee p f := by
  unfold forced
  split_ifs with h
  · have hs : split p f = true := Bool.and_eq_true_iff.mpr
      ⟨List.any_eq_true.mpr ⟨0,h.1,hp.1⟩,List.any_eq_true.mpr ⟨1,h.2,by simp [hp.2]⟩⟩
    simp [fee,hs]
  · exact Nat.zero_le _

/-- Nonnegative integer units, each routed from a member to another member.
Repetition is allowed. No charge on a fiber already paid for by the floor. -/
structure Line where
  members : Fiber
  start : List Nat
  finish : List Nat

def plain (f : Fiber) : Line := ⟨f,[],[]⟩

def valid (a : Line) : Bool := decide (
  a.start.length = a.finish.length ∧ a.start.length ≤ a.members.length ∧
  (∀ i ∈ a.start, i ∈ a.members) ∧ (∀ i ∈ a.finish, i ∈ a.members) ∧
  (forced a.members ≠ 0 → a.start = []))

def mass (p : Labeling) (xs : List Nat) := (xs.map (fun i => (p i).toNat)).sum

private theorem mass_le (p : Labeling) (xs : List Nat) : mass p xs ≤ xs.length := by
  induction xs with
  | nil => simp [mass]
  | cons i xs ih =>
    change (p i).toNat + mass p xs ≤ xs.length+1
    cases p i <;> simp_all <;> omega

private theorem mass_constant (p : Labeling) (b : Bool) (xs : List Nat)
    (h : ∀ i ∈ xs, p i = b) : mass p xs = b.toNat * xs.length := by
  induction xs with
  | nil => simp [mass]
  | cons i xs ih =>
    change (p i).toNat + mass p xs = b.toNat * (xs.length+1)
    simp only [h i (by simp),ih (fun j hj => h j (by simp [hj])),Nat.mul_add,Nat.mul_one]
    omega

private theorem local_bound (p : Labeling) (hp : Pinned p) (a : Line) (ha : valid a = true) :
    forced a.members + mass p a.start ≤ fee p a.members + mass p a.finish := by
  obtain ⟨len,cap,hs,ht,empty⟩ := of_decide_eq_true ha
  by_cases h : forced a.members = 0
  · rw [h,zero_add]
    by_cases pos : split p a.members = true
    · exact (mass_le p a.start).trans (by rw [fee,ite_eq_left pos]; omega)
    · by_cases yes : a.members.any p = true
      · have hu (i : Nat) (hi : i ∈ a.finish) : p i = true := by
          by_contra hn
          exact pos (Bool.and_eq_true_iff.mpr
            ⟨yes,List.any_eq_true.mpr ⟨i,ht i hi,by simp [hn]⟩⟩)
        rw [mass_constant _ true _ hu]
        have hle := mass_le p a.start
        simp only [Bool.toNat_true,one_mul]
        omega
      · have hz (i : Nat) (hi : i ∈ a.start) : p i = false := by
          cases h' : p i with
          | false => rfl
          | true => exact False.elim (yes (List.any_eq_true.mpr ⟨i,hs i hi,h'⟩))
        simp [mass_constant p false a.start hz]
  · have hb := forced_le p hp a.members
    have hz : mass p a.start = 0 := by simp [empty h,mass]
    omega

def fibers (d : List Line) := d.map Line.members
def sent (d : List Line) := d.flatMap Line.start
def received (d : List Line) := d.flatMap Line.finish

theorem aggregate (p : Labeling) (hp : Pinned p) (d : List Line) (ok : d.all valid = true) :
    separate (fibers d) + mass p (sent d) ≤ score (fibers d) p + mass p (received d) := by
  induction d with
  | nil => simp [separate,score,received,sent,fibers,mass]
  | cons a d ih =>
    obtain ⟨ha,hd⟩ := Bool.and_eq_true_iff.mp (by simpa only [List.all_cons] using ok)
    have h := local_bound p hp a ha
    have b := ih hd
    simp only [separate,score,fibers,sent,received,mass,List.map_cons,List.sum_cons,
      List.flatMap_cons,List.map_append,List.sum_append] at h b ⊢
    omega

def balanced (d : List Line) (q : Nat) : Bool :=
  decide ((sent d ++ List.replicate q 1).Perm (received d ++ List.replicate q 0))

theorem lower (p : Labeling) (hp : Pinned p) (d : List Line) (q : Nat)
    (ok : d.all valid = true) (bal : balanced d q = true) :
    separate (fibers d) + q ≤ score (fibers d) p := by
  have h := aggregate p hp d ok
  have he := ((of_decide_eq_true bal).map (fun i => (p i).toNat)).sum_eq
  simp [List.sum_append,List.map_append,List.map_replicate,hp.1,hp.2] at he
  unfold mass at h
  omega

def assign (ys : List Nat) : Labeling := fun i => ys.contains i

structure Packet where
  data : List Line
  ones : List Nat
  base : Nat
  gap : Nat

def verify (z : Packet) : Bool :=
  z.data.all valid && balanced z.data z.gap &&
  decide (Pinned (assign z.ones) ∧ separate (fibers z.data) = z.base ∧
    score (fibers z.data) (assign z.ones) = z.base + z.gap)

theorem optimum (z : Packet) (ok : verify z = true) :
    let fs := fibers z.data
    separate fs = z.base ∧
    (∃ p, Pinned p ∧ score fs p = z.base + z.gap) ∧
    ∀ p, Pinned p → z.base + z.gap ≤ score fs p := by
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨v,b⟩,h,e,s⟩ := ok
  refine ⟨e,⟨_,h,s⟩,fun p hp => ?_⟩
  rw [← e]
  exact lower p hp z.data z.gap v b

end GridCut

#print axioms GridCut.forced_le
#print axioms GridCut.aggregate
#print axioms GridCut.lower
#print axioms GridCut.optimum
