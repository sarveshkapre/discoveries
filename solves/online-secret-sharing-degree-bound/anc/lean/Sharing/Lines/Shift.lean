import Sharing.Lines.Code

/-! # Plan one translation, assigning each shift to its own reserved slot -/
namespace Ordinary
open Hyper Finset
noncomputable section
open scoped Classical
variable {n : ℕ} [NeZero n] {d h : ℕ} {T : Family n} {e f p : Edge n} {u v w t : Fin n}
variable {F : Type} [Field F] {z : Fin n → F}
variable {I : Edge n} {s s' : Key F h} {r r' : Seed F n d h} {l : Fin h}

open Slope (offset projected)

abbrev Adjust (F : Type) (n h : ℕ) := Edge n → Fin h → Fin n → F

structure Plan (z : Fin n → F) (T : Family n) (I : Edge n) (x : Key F h)
    (p : Adjust F n h) : Prop where
  fixed : ∀ e l u, u ∈ I → p e l u = 0
  left : ∀ e ∈ T, ∀ l, (∑ u ∈ prev e, p e l u) =
    if last e ∈ I then proj z x (last e) l else 0
  right : ∀ e ∈ T, last e ∈ I → ∀ l,
    (∑ u ∈ prev e, (p e l u - offset z I (x.1 l) (x.2 l) u)/(z (last e)-z u)) = x.2 l

theorem has_plan (inj : Function.Injective z) (no : ¬wins T I) (x : Key F h) :
    ∃ p, Plan z T I x p := by
  have pick (e : Edge n) (l : Fin h) :
      ∃ f : Fin n → F, (∀ i ∈ I, f i = 0) ∧
        (e ∈ T → (∑ i ∈ prev e, f i) = if last e ∈ I then proj z x (last e) l else 0) ∧
        (e ∈ T → last e ∈ I →
          (∑ i ∈ prev e, (f i - offset z I (x.1 l) (x.2 l) i)/(z (last e)-z i)) = x.2 l) := by
    by_cases a : e ∈ T ∧ last e ∈ I
    · obtain ⟨f,b,c,k⟩ := projected inj no a.1 a.2 (x.1 l) (x.2 l)
      exact ⟨f,b,fun _ ↦ c.trans (if_pos a.2).symm,fun _ _ ↦ k⟩
    refine ⟨0,fun _ _ ↦ rfl,?_,fun he hv ↦ False.elim (a ⟨he,hv⟩)⟩
    intro he
    simp [show last e ∉ I from fun hv ↦ a ⟨he,hv⟩]
  choose p b c k using pick
  exact ⟨p,b,fun f hf l ↦ c f l hf,fun f hf hv l ↦ k f l hf hv⟩

def routes (T : Family n) (u : Fin n) (j : Fin (d+1)) (e : Edge n) :=
  e ∈ T ∧ u ∈ prev e ∧ cut d (idx T u e) = j

def delta (T : Family n) (p : Adjust F n h) (u : Fin n) (j : Fin (d+1))
    (l : Fin h) : F :=
  if a : ∃ e, routes T u j e then p a.choose l u else 0

theorem used (g : Valid T d) (he : e ∈ T) (hu : u ∈ prev e)
    (p : Adjust F n h) (l : Fin h) :
    delta T p u (cut d (idx T u e)) l = p e l u := by
  have k : ∃ f, routes T u (cut d (idx T u e)) f := ⟨e,he,hu,rfl⟩
  obtain ⟨hf,hv,q⟩ := k.choose_spec
  have eq := cut_eq (lt_of_lt_of_le (g.idx_lt hf hv) (Nat.sub_le _ _))
    (lt_of_lt_of_le (g.idx_lt he hu) (Nat.sub_le _ _)) q
  rw [delta,dif_pos k,idx_eq hf hv he hu eq]

variable {x : Key F h} {P : Adjust F n h}

theorem Plan.fixed_delta (a : Plan z T I x P) (hu : u ∈ I)
    (j : Fin (d+1)) (l : Fin h) : delta T P u j l = 0 := by
  unfold delta
  split
  · exact a.fixed _ _ _ hu
  · rfl

def alt (z : Fin n → F) (T : Family n) (I : Edge n) (x : Key F h)
    (P : Adjust F n h) (d : ℕ) : Seed F n d h :=
  (fun u l ↦ if u ∈ I then proj z x u l else 0, delta T P)

end
end Ordinary
