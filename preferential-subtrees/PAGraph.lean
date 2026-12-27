module

public import PAMatch

@[expose] public section

noncomputable section
namespace PA
open Real Finset

open PA.Tree
lemma take_one {α : Type} {xs ys : List α} (h : xs.Sublist ys)
    {l r : List α} {v : α} (e : xs = l ++ v::r) :
    ∃ a b, ys = a ++ v::b ∧ l.Sublist a ∧ r.Sublist b := by
  induction h generalizing l with
  | slnil => simp at e
  | cons x h ih =>
    obtain ⟨a,b,rfl,hl,hr⟩ := ih e
    exact ⟨x::a,b,rfl,hl.cons x,hr⟩
  | cons_cons x h ih =>
    cases l with
    | nil =>
      simp at e
      obtain ⟨rfl,rfl⟩ := e
      exact ⟨[],_,rfl,.slnil,h⟩
    | cons u l =>
      simp only [List.cons_append,List.cons.injEq] at e
      obtain ⟨rfl,e⟩ := e
      obtain ⟨a,b,rfl,hl,hr⟩ := ih e
      exact ⟨x::a,b,rfl,hl.cons_cons x,hr⟩

lemma extend {t : Tree} {xs ys : List Tree} {z : ℕ} (m : Match t xs z)
    (h : xs.Sublist ys) : Match t ys z := by
  induction t generalizing xs ys z with
  | tip => exact m
  | fork s t _ ih =>
    rw [Match]
    rcases m with e | ⟨l,r,u,i,j,e,m,f,rfl⟩
    · exact .inl (ih e h)
    · obtain ⟨a,b,ey,hl,hr⟩ := take_one h e
      exact .inr ⟨a,b,u,i,j,ey,m,ih f (hl.append hr),rfl⟩

def plant (t : Tree) (xs : List Tree) := xs.foldr fork t

lemma plant_size (t : Tree) (xs : List Tree) : w (plant t xs) = w t + S xs w := by
  induction xs with
  | nil => simp [plant]
  | cons x xs ih =>
    change w (fork x (plant t xs)) = _
    rw [wfork,ih,Scons]
    ring

/-- Re-root at each original vertex, with external branches xs at the old root. -/
def roots : Tree → List Tree → List Tree
  | tip, xs => [plant tip xs]
  | fork s t, xs => roots s [plant t xs] ++ roots t (s::xs)

lemma root_count (t : Tree) (xs : List Tree) : (roots t xs).length = sz t := by
  induction t generalizing xs with
  | tip => rfl
  | fork s t ih ig => simp only [roots,List.length_append,ih,ig,sz]

lemma root_size {t y : Tree} {xs : List Tree} (hy : y ∈ roots t xs) :
    w y = w t + S xs w := by
  induction t generalizing xs with
  | tip =>
    simp [roots] at hy
    rw [hy,plant_size]
  | fork s t ih ig =>
    rw [roots,List.mem_append] at hy
    rcases hy with a|a
    · rw [ih a,Scons,Snil,plant_size,wfork]; ring
    · rw [ig a,Scons,wfork]; ring

def options (g : Tree) := (roots g []).flatMap (fun t => t :: kids t)

lemma option_size {g y : Tree} (h : y ∈ options g) : w y ≤ w g := by
  obtain ⟨t,ht,h⟩ := List.mem_flatMap.mp h
  have e : w t = w g := by simpa using root_size ht
  rcases List.mem_cons.mp h with rfl|a
  · exact e.le
  · exact (smaller a).le.trans e.le

lemma option_sum (g : Tree) : S (options g) w ≤ 2 * w g ^ 2 := by
  have u (ts : List Tree) (h : ∀ y ∈ ts, w y = w g) :
      S (ts.flatMap (fun t => t :: kids t)) w ≤ ts.length * (2*w g) := by
    induction ts with
    | nil => simp
    | cons a ts ih =>
      have m := ih (fun y hy => h y (by simp [hy]))
      rw [List.flatMap_cons,Sappend,Scons,child_size,List.length_cons]
      push_cast
      linarith [h a (by simp)]
  have e := u (roots g []) (fun y hy => by simpa using root_size hy)
  rw [root_count] at e
  unfold options
  refine e.trans ?_
  change w g * (2 * w g) ≤ _
  exact le_of_eq (by ring)

def proper : Tree → List Tree
  | tip => []
  | fork s t => (s :: proper s) ++ proper t

def fringes (t : Tree) := t :: proper t
def total (f : Tree → ℝ) (t : Tree) := S (fringes t) f

lemma total_eq (f : Tree → ℝ) (t : Tree) : total f t = f t + S (kids t) (total f) := by
  have h (v : Tree) : S (proper v) f = S (kids v) (total f) := by
    induction v with
    | tip => simp [proper]
    | fork s v _ ih =>
      rw [proper,Sappend,ih,kids,Scons]
      rfl
  rw [total,fringes,Scons,h]

/-- Root the common subtree at the highest vertex of its first image. -/
def Common (t g : Tree) (z : ℕ) :=
  ∃ x ∈ fringes t, ∃ y ∈ roots g [], Match x (kids y) z
end PA
