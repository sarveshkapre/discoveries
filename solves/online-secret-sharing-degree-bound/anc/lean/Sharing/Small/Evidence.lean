import Sharing.Small.Catalog

/-! # Checking witnesses on every minimal group and maximal private team
-/
namespace ShortTable
open Hyper Finset
noncomputable section

variable {n : ℕ} [NeZero n]

/-- One menu indexed by the position and the groups already reported. -/
abbrev Menu (n : ℕ) := Fin n → Scene n → Packet

def visible (G : Scene n) (v : Fin n) :=
  G.filter fun e ↦ e.all fun i ↦ decide (i ≤ v)

def plan (d : Menu n) (G : Scene n) : Plan n := fun i ↦ d i (visible G i)

/-- Evidence for a single scene. The checker verifies all coverage. -/
structure Evidence (n : ℕ) where
  keys : List Packet
  moves : List (Group n × Packet)

def certifies (k b : ℕ) (d : Menu n) (G : Scene n) (w : Evidence n) : Bool :=
  let f := plan d G
  ((people n).all fun i ↦ (f i).length ≤ b) &&
  (G.all fun e ↦ w.keys.any fun a ↦ decoder k (view f e) a) &&
  (w.moves.all fun m ↦ hides k (view f m.1) m.2) &&
  ((people n).sublists.all fun J ↦ (G.any fun e ↦ covers e J) ||
    (w.moves.any fun m ↦ covers J m.1))

variable {k b : ℕ} {d : Menu n} {G : Scene n} {w : Evidence n}

def Verified (k b : ℕ) (d : Menu n) (G : Scene n) : Prop :=
  ∃ w, certifies k b d G w = true

omit [NeZero n] in
theorem Verified.read (ok : Verified k b d G) (e : Group n) (he : e ∈ G)
    (x : Input k) (z : ∀ i ∈ e, word b k (plan d G i) x = 0) : x.1 = 0 := by
  obtain ⟨w,t⟩ := ok
  simp only [certifies,Bool.and_eq_true_iff] at t
  obtain ⟨p,_,hp⟩ := List.any_eq_true.mp (List.all_eq_true.mp t.1.1.2 e he)
  have size (i) : (plan d G i).length ≤ b :=
    of_decide_eq_true (List.all_eq_true.mp t.1.1.1 i (present i))
  exact recovers _ _ x size hp z

omit [NeZero n] in
theorem Verified.private_team (ok : Verified k b d G) (I : Edge n)
    (no : ∀ e ∈ G, ¬e.toFinset ⊆ I) (s : Key k) :
    ∃ x : Input k, x.1 = s ∧ ∀ i ∈ I, word b k (plan d G i) x = 0 := by
  obtain ⟨w,t⟩ := ok
  simp only [certifies,Bool.and_eq_true_iff] at t
  have a := List.all_eq_true.mp t.2 (listOf I) (List.mem_sublists.mpr List.filter_sublist)
  rcases Bool.or_eq_true_iff.mp a with u|u
  · obtain ⟨e,he,p⟩ := List.any_eq_true.mp u
    exact (no e he (by simpa [covers_iff] using p)).elim
  obtain ⟨⟨g,v⟩,m,h⟩ := List.any_eq_true.mp u
  have sub : I ⊆ g.toFinset := by simpa [covers_iff] using h
  have y := List.all_eq_true.mp t.1.2 _ m
  exact ⟨shifted s v,rfl,fun i hi ↦ hides_from _ g s y i (List.mem_toFinset.mp (sub hi))⟩

theorem current (T : Family n) (i : Fin n) : trim (past T i) = visible (trim T) i := by
  rw [visible,trim,trim,List.filter_filter]
  congr 1
  funext e
  apply Bool.eq_iff_iff.mpr
  simp [last,Finset.sup_le_iff,and_comm]

def deal (d : Menu n) (k b : ℕ) : OnlineLinear.Scheme F n (Input k) (Fin b → F) (Key k) where
  key := LinearMap.fst _ _ _
  send a := word b k (if {a.2} ∈ a.1 then plain k else d a.2 (trim a.1))

theorem deal_at (T : Family n) (i : Fin n) (k b : ℕ) (d : Menu n) :
    (deal d k b).read T i = word b k (if {i} ∈ T then plain k else plan d (trim T) i) := by
  have e : last ({i} : Edge n) = i := by simp [last]
  simp [OnlineLinear.Scheme.read,deal,report,plan,current,e]

end
end ShortTable
