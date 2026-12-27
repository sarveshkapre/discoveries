module

public import PABase

@[expose] public section

noncomputable section
namespace PA
open Real Finset

open PA.Tree
/-- Size z of a rooted common subtree. The second root has child list ys.
The positions of the matched children on the two sides need not agree. -/
def Match : Tree → List Tree → ℕ → Prop
  | tip, _, z => z = 1
  | fork s t, ys, z => Match t ys z ∨
      ∃ l r u a b, ys = l ++ u :: r ∧ Match s (kids u) a ∧ Match t (l++r) b ∧ z = a+b

theorem sizes {t : Tree} {ys : List Tree} {z : ℕ} (m : Match t ys z) :
    (z:ℝ) ≤ w t ∧ (z:ℝ) ≤ 1 + S ys w := by
  induction t generalizing ys z with
  | tip =>
    change z = 1 at m
    rw [m,wtip,Nat.cast_one]
    exact ⟨le_rfl,le_add_of_nonneg_right (Snn fun x _ => (wp x).le)⟩
  | fork s t ih ig =>
    rw [wfork]
    rcases m with e | ⟨l,r,u,a,b,rfl,e,f,rfl⟩
    · exact ⟨(ig e).1.trans (le_add_of_nonneg_left (wp s).le),(ig e).2⟩
    · have h := (ih e).2
      have g := (ig f).2
      rw [child_size] at h
      rw [Sappend] at g
      rw [Nat.cast_add,Sappend,Scons]
      exact ⟨add_le_add (ih e).1 (ig f).1,by linarith⟩

lemma charge {t : Tree} {ys : List Tree} {z : ℕ} (m : Match t ys z)
    (a b : Tree → ℝ) (c : Tree → Tree → ℝ)
    (ha : ∀ x, 0 ≤ a x) (hb : ∀ y, 0 ≤ b y) (hc : ∀ x y, 0 ≤ c x y)
    (pair : ∀ x ∈ kids t, ∀ y ∈ ys, ∀ k, Match x (kids y) k → (k:ℝ) ≤ a x + b y + c x y) :
    (z:ℝ) ≤ 1 + S (kids t) a + S ys b + S (kids t) (fun x => S ys (c x)) := by
  induction t generalizing ys z with
  | tip =>
    change z = 1 at m
    simp only [kids,Snil,m,Nat.cast_one,add_zero]
    exact le_add_of_nonneg_right (Snn (fun x _ => hb x))
  | fork s t _ ih =>
    simp only [kids,Scons]
    rcases m with e | ⟨l,r,u,i,j,rfl,e,f,rfl⟩
    · have h := ih e (fun x hx => pair x (by simp [hx]))
      have g : 0 ≤ S ys (c s) := Snn fun y _ => hc _ y
      linarith [ha s]
    · have h := pair s (by simp) u (by simp) i e
      have g := ih f (fun x hx y hy => pair x (by simp [hx]) y (by
        simp only [List.mem_append,List.mem_cons] at hy ⊢
        exact hy.imp_right Or.inr))
      have l₀ : 0 ≤ S l (c s) := Snn fun y _ => hc _ y
      have r₀ : 0 ≤ S r (c s) := Snn fun y _ => hc _ y
      have t₀ : 0 ≤ S (kids t) (fun x => c x u) := Snn fun x _ => hc x u
      simp only [Nat.cast_add,Sappend,Scons,Splus] at g ⊢
      linarith
end PA
