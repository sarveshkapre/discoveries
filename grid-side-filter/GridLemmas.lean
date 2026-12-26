module

-- Adapted from the Apache 2.0 sources cited in the README. Module headers and imports were updated.
public import GraphModel

@[expose] public section

namespace PEqualNP.Outside.L_meta_6973

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

def value (g : Gate) (w : List Bool) : Bool :=
  g.op.eval (g.inputs.map fun i => w.getD i false)

def run (gs : List Gate) (w : List Bool) : List Bool :=
  (Circuit.mk gs 0).wires w

theorem run_cons (g : Gate) (gs : List Gate) (w : List Bool) :
    run (g :: gs) w = run gs (w ++ [value g w]) := rfl

theorem run_append (gs hs : List Gate) (w : List Bool) :
    run (gs ++ hs) w = run hs (run gs w) := by
  simp [run, Circuit.wires, List.foldl_append]

theorem run_length (gs : List Gate) (w : List Bool) :
    (run gs w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih => rw [run_cons, ih]; simp; omega

theorem run_preserves (gs : List Gate) (w : List Bool) (i : ℕ)
    (hi : i < w.length) : (run gs w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    rw [run_cons, ih _ (by simp; omega)]
    exact List.getD_append _ _ _ _ hi

theorem run_gate (gs : List Gate) (w : List Bool) (j : ℕ) (hj : j < gs.length)
    (hrb : ∀ i ∈ gs[j].inputs, i < w.length + j) :
    (run gs w).getD (w.length + j) false = value gs[j] (run gs w) := by
  have hsplit : gs.take j ++ gs[j] :: gs.drop (j+1) = gs := by
    rw [List.getElem_cons_drop, List.take_append_drop]
  have hp : (run (gs.take j) w).length = w.length + j := by
    rw [run_length, List.length_take]; omega
  have heq : run gs w = run (gs.drop (j+1))
      (run (gs.take j) w ++ [value gs[j] (run (gs.take j) w)]) := by
    rw [← run_cons, ← run_append, hsplit]
  have hpre : ∀ i, i < w.length + j + 1 → (run gs w).getD i false =
      (run (gs.take j) w ++ [value gs[j] (run (gs.take j) w)]).getD i false := by
    intro i hi
    rw [heq]
    exact run_preserves _ _ _ (by simp; omega)
  rw [hpre _ (by omega)]
  have h1 : (run (gs.take j) w ++ [value gs[j] (run (gs.take j) w)]).getD (w.length + j) false
      = value gs[j] (run (gs.take j) w) := by
    rw [← hp]
    simp [List.getD_eq_getElem?_getD]
  rw [h1]
  unfold value
  congr 1
  apply List.map_congr_left
  intro i hi
  have hi' := hrb i hi
  rw [hpre i (by omega)]
  exact (List.getD_append _ _ _ _ (by omega)).symm

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = run C.gates x := rfl

theorem gateAt_eq (C : Circuit) (j : ℕ) (hj : j < C.gates.length) :
    gateAt C j = C.gates[j] := by
  unfold gateAt
  simp [List.getD_eq_getElem?_getD, hj]

theorem wires_len (C : Circuit) (x : List Bool) :
    (C.wires x).length = x.length + C.size := by
  rw [wires_eq, run_length]; rfl

theorem wires_gate (n : ℕ) (C : Circuit) (hrb : ReadsBack n C) (x : List Bool)
    (hx : x.length = n) (j : ℕ) (hj : j < C.size) :
    (C.wires x).getD (n + j) false = value (gateAt C j) (C.wires x) := by
  rw [gateAt_eq C j hj, wires_eq, ← hx]
  apply run_gate
  intro i hi
  have := hrb j hj i (by rw [gateAt_eq C j hj]; exact hi)
  omega

end PEqualNP.Outside.L_meta_6973

namespace PEqualNP.Outside.L_meta_8029
open CircuitLowerBounds MetaComplexity EdgeOwnership

lemma wire_mono (C : Circuit) (hm : Monotone2 C) (x y : List Bool)
    (hl : x.length = y.length) (hxy : ∀ k, x.getD k false = true → y.getD k false = true) :
    ∀ k, (C.wires x).getD k false = true → (C.wires y).getD k false = true := by
  have snoc (w : List Bool) (v : Bool) (k : ℕ) : (w ++ [v]).getD k false =
      if k = w.length then v else w.getD k false := by
    rcases lt_trichotomy k w.length with h | h | h
    · rw [ite_eq_right (by omega),List.getD_append _ _ _ _ h]
    · subst k; simp [List.getD_eq_getElem?_getD]
    · rw [ite_eq_right (by omega)]
      rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_eq_none (by simp; omega),
        List.getElem?_eq_none (by omega)]
  obtain ⟨gs,out⟩ := C
  unfold Circuit.wires
  induction gs generalizing x y with
  | nil => exact hxy
  | cons g gs ih =>
    simp only [List.foldl_cons]
    apply ih
    · simp [hl]
    · intro k hk
      simp only [snoc,hl] at hk ⊢
      split_ifs at hk ⊢ with h
      · have hgate : g.op = .and ∨ g.op = .or := (hm g (List.mem_cons_self ..)).1
        rcases hgate with h | h
        · simp only [h,GateOp.eval,List.all_map,List.all_eq_true,Function.comp_apply,id_eq] at hk ⊢
          exact fun i hi => hxy i (hk i hi)
        · simp only [h,GateOp.eval,List.any_map,List.any_eq_true,Function.comp_apply,id_eq] at hk ⊢
          obtain ⟨i,hi,hv⟩ := hk; exact ⟨i,hi,hxy i hv⟩
      · exact hxy k hk
    · exact fun g' hg' => hm g' (List.mem_cons_of_mem _ hg')


end PEqualNP.Outside.L_meta_8029