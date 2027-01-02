import Sharing.Small.Forms

/-! # Linear decoders and shifts checked by cancellation
-/
namespace ShortTable
open Hyper Finset
noncomputable section

variable {n : ℕ} [NeZero n]

variable {k b : ℕ} {v w : Packet}

/-- One linear combination of the observed rows per key symbol. -/
def decoder (k : ℕ) (v w : Packet) : Bool :=
  (List.range k).all fun j ↦ cancels (j :: j :: (pick w j).flatMap (pick v))

theorem recovered (x : Input k) (ok : decoder k v w = true)
    (h : ∀ r ∈ v, value (source x) r = 0) : x.1 = 0 := by
  funext j
  have z := vanishes (source x) (List.all_eq_true.mp ok j.val (List.mem_range.mpr j.isLt))
  change value _ (j.val :: j.val :: (pick w j.val).flatMap (pick v)) = 0 at z
  have blank : value (source x) ∘ pick v = fun _ ↦ 0 := funext (pick_zero _ h)
  have e := comp (source x) (pick v) (pick w j.val)
  rw [blank,show value (fun _ ↦ 0) (pick w j.val) = 0 by simp [value]] at e
  simp only [value,List.map_cons,List.sum_cons,key_read] at e z
  rw [e,add_zero,←two_mul,mul_eq_zero] at z
  exact z.resolve_left (by decide)

/-- The shift certificate prescribes each seed difference as a sum of
key differences. No assumptions about independence between rows. -/
def substRows (k : ℕ) (w : Packet) (i : ℕ) : Row :=
  if i < k then [i] else pick w ((i-k)%18)

def hides (k : ℕ) (v w : Packet) : Bool :=
  v.all fun r ↦ cancels (r.flatMap (substRows k w))

def shifted (s : Key k) (w : Packet) : Input k :=
  (s,fun j ↦ value (source (s,0)) (pick w j.val))

theorem masked (s : Key k) (ok : hides k v w = true) :
    ∀ r ∈ v, value (source (shifted s w)) r = 0 := by
  intro r hr
  have e := vanishes (source (s,0)) (List.all_eq_true.mp ok r hr)
  have f : source (shifted s w) = value (source (s,0)) ∘ substRows k w := by
    funext i
    by_cases h : i < k
    · simp [source,shifted,substRows,h,value]
    simp only [source,shifted,dif_neg h,Function.comp_apply,substRows,if_neg h]
  rw [f,←comp]
  exact e

abbrev Group (n : ℕ) := List (Fin n)
abbrev Scene (n : ℕ) := List (Group n)
abbrev Plan (n : ℕ) := Fin n → Packet

def view (d : Plan n) (g : Group n) := g.flatMap d

omit [NeZero n] in
theorem recovers (d : Plan n) (g : Group n) (x : Input k)
    (small : ∀ i, (d i).length ≤ b) (ok : decoder k (view d g) w = true)
    (z : ∀ i ∈ g, word b k (d i) x = 0) : x.1 = 0 := by
  apply recovered x ok
  intro r hr
  obtain ⟨i,m,u⟩ := List.mem_flatMap.mp hr
  exact zero_from_indices _ (small i) (fun j ↦ congrFun (z i m) j) r u

omit [NeZero n] in
theorem hides_from (d : Plan n) (g : Group n) (s : Key k)
    (ok : hides k (view d g) w = true) (i : Fin n) (hi : i ∈ g) :
    word b k (d i) (shifted s w) = 0 := by
  funext j
  exact pick_zero _ (v:=d i) (fun r hr ↦ masked s ok r (List.mem_flatMap.mpr ⟨i,hi,hr⟩)) j.val

end
end ShortTable
