import Sharing.Linear.Uniform

/-! # Small certificates for linear sharing over three elements
-/
namespace ShortTable
open Hyper Finset
noncomputable section

variable {n : ℕ} [NeZero n]

abbrev F := ZMod 3
abbrev Row := List ℕ
abbrev Packet := List Row
abbrev Key (k : ℕ) := Fin k → F
abbrev Seed := Fin 18 → F
abbrev Input (k : ℕ) := Key k × Seed
variable {k b : ℕ}

/-- Repeated indices implement addition. Two occurrences mean negation. -/
def value (z : ℕ → F) (r : Row) : F := (r.map z).sum

def cancels (r : Row) : Bool := r.all fun i ↦ r.count i % 3 == 0

theorem vanishes (z : ℕ → F) {r : Row} (h : cancels r = true) : value z r = 0 := by
  rw [value,Finset.sum_list_map_count]
  apply Finset.sum_eq_zero
  intro i hi
  have e : r.count i % 3 = 0 := eq_of_beq (List.all_eq_true.mp h i (List.mem_toFinset.mp hi))
  rw [nsmul_eq_mul,(ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero e),zero_mul]

theorem comp (z : ℕ → F) (p : ℕ → Row) (r : Row) :
    value z (r.flatMap p) = value (value z ∘ p) r := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    simp only [value,List.flatMap_cons,List.map_append,List.sum_append,
      List.map_cons,List.sum_cons,Function.comp_apply] at *
    rw [ih]

def pick (v : Packet) (i : ℕ) := v.getD i []

theorem pick_zero (z : ℕ → F) {v : Packet} (h : ∀ r ∈ v, value z r = 0)
    (i : ℕ) : value z (pick v i) = 0 := by
  simp only [pick,List.getD_eq_getElem?_getD,List.getD_getElem?]
  split
  · exact h _ (List.getElem_mem _)
  rfl

theorem zero_from_indices (z : ℕ → F) {v : Packet} (size : v.length ≤ b)
    (h : ∀ i : Fin b, value z (pick v i.val) = 0) : ∀ r ∈ v, value z r = 0 := by
  intro r hr
  obtain ⟨i,m,rfl⟩ := List.mem_iff_getElem.mp hr
  have e := h ⟨i,m.trans_le size⟩
  simpa [pick,List.getD_eq_getElem?_getD,m] using e

def source (x : Input k) (i : ℕ) : F :=
  if h : i < k then x.1 ⟨i,h⟩ else x.2 ⟨(i-k)%18,Nat.mod_lt _ (by decide)⟩

theorem key_read (x : Input k) (i : Fin k) : source x i.val = x.1 i := by
  simp [source,i.isLt]

theorem mix (r : Row) (t : F) (x y : Input k) :
    value (source (t • x + y)) r = t • value (source x) r + value (source y) r := by
  induction r with
  | nil => simp [value]
  | cons a r ih =>
    simp only [value,List.map_cons,List.sum_cons,smul_add] at *
    rw [ih,add_add_add_comm]
    simp [source]
    split <;> simp

def word (b k : ℕ) (v : Packet) : Input k →ₗ[F] (Fin b → F) :=
  OnlineLinear.ofMix (fun x i ↦ value (source x) (pick v i.val))
    (fun t x y ↦ funext fun _ ↦ mix _ t x y)

def plain (k : ℕ) : Packet := (List.range k).map fun j ↦ [j]

theorem plain_zero (x : Input k) (size : k ≤ b) (h : word b k (plain k) x = 0) : x.1 = 0 := by
  funext i
  have e := congrFun h ⟨i.val,i.isLt.trans_le size⟩
  change value (source x) (pick (plain k) i.val) = 0 at e
  simpa [plain,pick,List.getD_eq_getElem?_getD,i.isLt,value,key_read] using e

end
end ShortTable
