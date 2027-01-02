import Sharing.Scalar.Code

/-! # Turning a row solution into a single translation

Increase every unobserved anchor by β. A single completion may have
already determined an anchor from earlier shares; the ordinary row
equation is exactly the condition that it changes by the correct amount.
-/
namespace Extra
open Hyper Finset
noncomputable section
open scoped Classical
variable {n : ℕ} [NeZero n] {d : ℕ} {T : Family n} {e f p I : Edge n}
  {i j k v w : Fin n}
variable {F : Type} [Field F]
variable {s t β : F} {r r' : Seed F n d}

variable {f : Cell n → F}

def inc (I : Edge n) (β : F) (i : Fin n) := if i ∈ I then 0 else β

def change (I : Edge n) (β : F) (f : Cell n → F) (d : ℕ) : Seed F n d :=
  (inc I β,fun p j ↦ f (p,j.val))

omit [NeZero n] in
theorem total (I e : Edge n) (β : F) :
    ∑ i ∈ e, inc I β i = (#(e \ I) : F) * β := by
  have h : e \ I = e.filter (fun i ↦ i ∉ I) := by ext; simp
  rw [h,← nsmul_eq_mul,← sum_const, sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases m : i ∈ I <;> simp [inc,m]

theorem mask_moves (a : Remedy T I d β f) (h : Active T I e) (hd : 2 ≤ d) (r : Seed F n d) :
    amount T (r + change I β f d) e = amount T r e + demand T I e β := by
  rw [←a.2 e h,amount,amount,←sum_add_distrib]
  apply sum_congr rfl
  intro p _
  have less : slot T d p e < d := by unfold slot; omega
  simp only [change,Prod.snd_add,Pi.add_apply,cell,cut,dif_pos less]

theorem ordinary_bill (g : Valid T d) (a : Active T I e) (neg : ¬Joint T e) (β : F) :
    β + demand T I e β = (∑ i ∈ prev e, inc I β i) + inc I β (last e) := by
  have eq : right T e = left T e := if_neg neg
  simp only [demand,if_neg neg,eq,inter_self,←total,add_sub_cancel]
  by_cases l : Links T (last e)
  · have m := g.mem (in_back.mp (stored a.1)).1
    rw [left,if_pos l,prev,sum_erase_add _ _ m]
  have z : inc I β (last e) = 0 := if_pos (a.2.resolve_right l)
  rw [left,if_neg l,z,add_zero]

theorem ordinary_moves (g : Valid T d) (hd : 2 ≤ d)
    (a : Remedy T I d β f) (h : Active T I e) (neg : ¬Joint T e)
    (s : F) (r : Seed F n d)
    (earlier : ∀ i ∈ prev e,
      anchor T (s+β) (r+change I β f d) i = anchor T s r i + inc I β i) :
    value T (s+β) (r+change I β f d) e = value T s r e + inc I β (last e) := by
  have k := ordinary_bill g h neg β
  rw [value,if_neg neg,value,if_neg neg,mask_moves a h hd]
  rw [sum_congr (s₂:=prev e) rfl earlier,sum_add_distrib]
  linear_combination k

theorem anchor_moves (g : Valid T d) (hd : 2 ≤ d) (a : Remedy T I d β f)
    (s : F) (r : Seed F n d) (v : Fin n) :
    anchor T (s+β) (r+change I β f d) v = anchor T s r v + inc I β v := by
  induction v using WellFoundedLT.induction with
  | ind v ih =>
    by_cases h : Links T v
    · have eq := (in_back.mp h.member).2
      have h' : Links T (last (first T v)) := by rwa [eq]
      have k : Active T I (first T v) := ⟨by rw [eq]; exact main h,.inr h'⟩
      have step := ordinary_moves g hd a k (not_joint h') s r
        (fun _ hi ↦ ih _ (earlier h hi))
      rw [linked h,linked h]
      rwa [eq] at step
    · rw [fresh h,fresh h]; rfl

end
end Extra
