import Std

/- Local gate semantics on one-hot inputs. Labels on the two shores use
the same type. A partner reads an existing opposite-shore pin. -/
namespace FibreAssembly

structure Lift (A S : Type) where
  edge : A → A → Prop
  exceptional : A → A → Prop
  colAnchor : A → A → Prop
  f : A → A → S → S
  inv : A → A → S → S
  inverse : ∀ i j s t, inv i j t = s ↔ f i j s = t
  ordinary : ∀ i j, edge i j → ¬exceptional i j → ∀ s, f i j s = s

variable {A S : Type} (L : Lift A S) (r c : A) (a b : S)

def pin (u : A) (x : S) (v : A) (y : S) : Prop := u = v ∧ x = y

def localTest (t : S) : Prop :=
  ∃ i j, L.edge i j ∧
    ((¬L.exceptional i j ∧ pin i t r a ∧ pin j t c b) ∨
     (L.exceptional i j ∧
      ((L.colAnchor i j ∧ pin j t c b ∧ pin i (L.inv i j t) r a) ∨
       (¬L.colAnchor i j ∧ pin i t r a ∧ pin j (L.f i j t) c b))))

theorem join_fibres :
    (∃ t, localTest L r c a b t) ↔ L.edge r c ∧ L.f r c a = b := by
  constructor
  · rintro ⟨t,i,j,h,case1|⟨_,case2|case3⟩⟩
    · obtain ⟨ne,⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩ := case1
      exact ⟨h,L.ordinary _ _ h ne _⟩
    · obtain ⟨_,⟨rfl,rfl⟩,⟨rfl,h'⟩⟩ := case2
      exact ⟨h,(L.inverse _ _ _ _).mp h'⟩
    · obtain ⟨_,⟨rfl,rfl⟩,⟨rfl,h'⟩⟩ := case3
      exact ⟨h,h'⟩
  · rintro ⟨h,w⟩
    by_cases ex : L.exceptional r c
    · by_cases e : L.colAnchor r c
      · exact ⟨b,r,c,h,.inr ⟨ex,.inl ⟨e,⟨rfl,rfl⟩,⟨rfl,(L.inverse _ _ _ _).mpr w⟩⟩⟩⟩
      · exact ⟨a,r,c,h,.inr ⟨ex,.inr ⟨e,⟨rfl,rfl⟩,⟨rfl,w⟩⟩⟩⟩
    · rw [L.ordinary _ _ h ex a] at w
      exact ⟨a,r,c,h,.inl ⟨ex,⟨rfl,rfl⟩,⟨rfl,w⟩⟩⟩

theorem same_group {u v : A} {x y : S} (h : pin u x r a)
    (k : pin v y r a) : u = v := h.1.trans k.1.symm

theorem other_group_false {u v : A} {x y : S} (ne : u ≠ v)
    (h : pin u x r a) : ¬pin v y r a :=
  fun k => ne (same_group r a h k)

/-- Combining two terms is exact when the extra products are impossible. -/
theorem couple {x y U V : Prop} (hx : x → ¬V) (hy : y → ¬U) :
    ((x ∨ y) ∧ (U ∨ V)) ↔ ((x ∧ U) ∨ (y ∧ V)) := by
  constructor
  · rintro ⟨a|b,c|d⟩
    · exact .inl ⟨a,c⟩
    · exact False.elim (hx a d)
    · exact False.elim (hy b c)
    · exact .inr ⟨b,d⟩
  · rintro (⟨a,c⟩|⟨b,d⟩)
    · exact ⟨.inl a,.inl c⟩
    · exact ⟨.inr b,.inr d⟩

theorem total_cost {m : Nat} (positive : 0 < m) (per : Nat → Nat)
    (limit : ∀ i < m, per i ≤ 35) :
    ((List.range m).map per).sum + (m-1) < 36*m := by
  suffices h : ∀ t ≤ m, ((List.range t).map per).sum ≤ 35*t by
    have := h m (Nat.le_refl _)
    omega
  intro t
  induction t with
  | zero => simp
  | succ n ih =>
    intro le
    rw [List.range_succ,List.map_append,List.sum_append]
    have old := ih (by omega)
    have := limit n (by omega)
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
    omega

#print axioms join_fibres
#print axioms other_group_false
#print axioms couple
#print axioms total_cost
end FibreAssembly
