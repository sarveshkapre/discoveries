import Limits
import Window
namespace Valley
open WitnessDescent WitnessDescent.Gate Finset
open scoped Classical
noncomputable section
variable {u : ℕ → ℤ} {a t N i : ℕ}

def localWalk (u : ℕ → ℤ) (a i : ℕ) := u (a+i)

def outside (u : ℕ → ℤ) (a t : ℕ) : Finset ℕ :=
  (Ico a t).filter fun j => Rise u j ∧ ∀ s, Witness u s j → s < a

lemma after (h : UnitWalk u N) (ht : t ≤ N) : UnitWalk (localWalk u a) (t-a) := by
  intro i hi
  simpa only [localWalk,← Nat.add_assoc] using h (a+i) (by omega)

lemma translate {s : ℕ} :
    Witness (localWalk u a) s i ↔ Witness u (a+s) (a+i) := by
  unfold Witness localWalk
  rw [sum_Ico_add (fun j => u j - u (a+s)) s i a,Nat.add_comm s a,Nat.add_comm i a]
  simp

lemma same (u : ℕ → ℤ) (a i : ℕ) :
    Rise (localWalk u a) i ↔
      u (a+i+1) = u (a+i)+1 ∧ ∃ s, a ≤ s ∧ Witness u s (a+i) := by
  simp only [Rise,translate,localWalk,← Nat.add_assoc]
  constructor
  · rintro ⟨eq,s,w⟩
    exact ⟨eq,a+s,by omega,w⟩
  · rintro ⟨eq,s,le,w⟩
    exact ⟨eq,s-a,by rwa [Nat.add_sub_of_le le]⟩

theorem loss_split (u : ℕ → ℤ) (a t : ℕ) :
    (E (localWalk u a) (t-a) : ℤ) = L u (Rise u) a t + (outside u a t).card := by
  let v := localWalk u a
  rw [E,Nat.cast_sub (count _ _),U,rises,outside,L,← sum_boole,← sum_boole,← sum_boole,
      sum_Ico_eq_sum_range,sum_Ico_eq_sum_range,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl ?_
  intro j _
  simp only [lossAt,same,localWalk,← Nat.add_assoc]
  split_ifs <;> first | rfl | omega | (exfalso; unfold Rise at *; push Not at *; grind)

lemma rise_count (h : UnitWalk u N) (ht : t ≤ N) (hw : Witness u a t) :
    (U (localWalk u a) (t-a) : ℤ) = D u a t + 1 := by
  have eq := split_steps (after (a:=a) h ht)
  have dc : ((downs (localWalk u a) 0 (t-a)).card : ℤ) = D u a t := by
    rw [downs,← range_eq_Ico,← sum_boole,D,sum_Ico_eq_sum_range]
    simp only [localWalk,dropAt,← Nat.add_assoc]
  have s := (duration h ht hw).1
  omega

theorem imports (h : UnitWalk u N) (ht : t ≤ N) (hw : Witness u a t)
    (long : 39 ≤ t-a) :
    (if 45 ≤ t-a then (10:ℤ) else 9) ≤ L u (Rise u) a t + (outside u a t).card := by
  rw [← loss_split]
  have eq := rise_count h ht hw
  have len := (duration h ht hw).1
  split
  · exact_mod_cast twentyThree (after h ht) (by omega)
  · exact_mod_cast twenty (after h ht) (by omega)

end
end Valley
#print axioms Valley.imports
