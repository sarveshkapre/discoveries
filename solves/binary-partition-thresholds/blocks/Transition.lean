import Graph
import Stream
namespace AtlasPartitions.Higher
open General
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
variable {N m d : Nat} [NeZero N] {Q : Table N}

def series (N : Nat) [NeZero N] (d c v : Nat) :=
  D v (state N 2 c (c+d))

theorem represented (c d : Nat) (hd : 0<d) :
    filt (diffs N (d-1)) (series N d c (c+1)) = red N (uniform 2 c) := by
  change D (d-1) (D (c+1) _) = _
  rw [← dadd, show d-1+(c+1)=c+d by omega, state, D, diff_geometric]

theorem extend (p : Precision N m 0) (f : factorCheck m d Q = true) (t : Nat)
    (s : Sq N) :
    D (t+d+t) (filt (Q[t%m]?.getD []) (up 2 s)) = up 2 (D (t+d) s) := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases a : t<m
    · rw [Nat.mod_eq_of_lt a]
      exact quotient_eq 2 t (t+d) _ (by decide)
        (List.all_eq_true.mp f t (List.mem_range.mpr a)) s
    · have mp := p.pos
      have w := ih (t-m) (by omega)
      rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt a),
          show t+d+t = m+m+(t-m+d+(t-m)) by omega,
          dadd,w,rise p,← dadd, show m+(t-m+d)=t+d by omega]

theorem recurrence (p : Precision N m 0) (f : factorCheck m d Q = true)
    (c v b : Nat) (hv : v≤c) :
    series N d c (2*v+b) =
      filt (stepQ Q ((c-v)%m) b) (up 2 (series N d c v)) := by
  have eq (t : Sq N) : filt (stepQ Q ((c-v)%m) b) t =
      D b (filt (Q[(c-v)%m]?.getD []) t) := by
    unfold stepQ; split
    · subst b; rw [D,diff_none]
    · rw [filt_mul]
  rw [eq]
  apply diff_unique (c+d+c)
  change D (c+d+c) (D (2*v+b) (state N 2 c (c+d))) = D (c+d+c) (D b _)
  rw [← dadd,← dadd, show c+d+c+b=2*v+b+(c-v+d+(c-v)) by omega,
    show c+d+c+(2*v+b)=2*v+b+c+(c+d) by omega,
    dadd (2*v+b+c), dadd (2*v+b), dadd (2*v+b), extend p f,
    series,← dadd (c-v+d),show c-v+d+v=c+d by omega,state]
  simp only [D,diff_geometric]
  conv => lhs; arg 2; arg 2; rw [uniform_rule 2 c (by decide)]
  rw [diff_geometric]
  congr 1
  funext n
  simp only [up,dilate,red]
  split <;> rfl


theorem constant (c v d : Nat) : series N d c v 0 = 1 := by
  have h (a : Nat) (s : Sq N) : D a s 0 = s 0 := by
    induction a with
    | zero => simp [D,diff_none]
    | succ a ih => unfold D at *; rw [diff_step,diff]; exact ih
  rw [series,h,state]; simp [red,geom_zero,uniform,stages_zero]; rfl

theorem scaled (I : Array Nat) (P : Poly N) (s : Sq N) (n : Nat) :
    filt (scale I P) s n ≠ 0 ↔ filt P s n ≠ 0 := by
  unfold scale
  dsimp only
  split
  · rename_i h
    rw [filt_scale]
    constructor
    · intro w e; rw [e,Fin.mul_zero] at w;contradiction
    · intro w e
      generalize unitPart 10 _ = z at *
      have a := congrArg (fun x => Fin.ofNat N z * x) e
      simp only [← Fin.mul_assoc,h,Fin.one_mul,Fin.mul_zero] at a
      exact w a
  · rfl

def OK (c d x k : Nat) (S : Bag N) :=
  S ≠ [] ∧ ∀ P ∈ S, ∀ i < 2^k, filt P (series N d c x) i ≠ 0

theorem head (c d x : Nat) (P : Poly N) :
    filt P (series N d c x) 0 = P.headD 0 := by
  cases P <;> simp [filt,constant,Fin.mul_one,List.headD]

theorem cleanOf {c x k : Nat} {S : Bag N} (h : OK c d x k S) : clean S = true := by
  apply List.all_eq_true.mpr
  intro P hp
  simpa [head] using h.2 P hp 0 (Nat.pow_pos (by decide))

theorem rawOK (I : Array Nat) (q : Poly N) (c x k : Nat) (S : Bag N) :
    OK c d x k (buildSet I q S) ↔ OK c d x k (S.flatMap (branches q)) := by
  let T := S.flatMap (branches q)
  unfold buildSet
  dsimp only
  split
  · have nz : sortedP (T.map (scale I)) ≠ [] ↔ T ≠ [] := by
      constructor
      · intro a e; rw [e,List.map_nil,sortedP] at a; contradiction
      · intro a e
        obtain ⟨P,h⟩ := List.exists_mem_of_ne_nil _ a
        have z := (sorted_mem (scale I P) (T.map (scale I))).mpr (List.mem_map_of_mem h)
        rw [e] at z; contradiction
    change OK _ _ _ _ (sortedP (T.map (scale I))) ↔ OK _ _ _ _ T
    simp only [OK,nz,sorted_mem,List.forall_mem_map,scaled]
  · rename_i a
    exact ⟨fun h => (h.1 rfl).elim, fun h => (a (cleanOf h)).elim⟩

theorem reduce (p : Precision N m 0) (f : factorCheck m d Q = true)
    (I : Array Nat) (c v b k : Nat) (hv : v≤c) (S : Bag N) :
    OK c d (2*v+b) (k+1) S ↔
    OK c d v k (buildSet I (stepQ Q ((c-v)%m) b) S) := by
  rw [rawOK]
  let q := stepQ Q ((c-v)%m) b
  have neq : S.flatMap (branches q) ≠ [] ↔ S ≠ [] := by cases S <;> simp [branches]
  have a (P : Poly N) (j i : Nat) (hj : j<2) :
      filt P (series N d c (2*v+b)) (2*i+j) =
        filt (pick 2 j (mul P q)) (series N d c v) i := by
    rw [recurrence p f c v b hv,← filt_mul,digit_step _ _ _ hj]
  change OK _ _ _ _ _ ↔ OK _ _ _ _ (S.flatMap (branches q))
  rw [OK,OK,neq,Nat.pow_succ]
  apply and_congr_right
  intro _
  constructor
  · intro w P hp i hi
    obtain ⟨A,t,e⟩ := List.mem_flatMap.mp hp
    simp only [branches,List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with rfl|rfl <;> rw [← a _ _ _ (by decide)] <;> exact w A t _ (by omega)
  · intro w P hp i hi
    conv => lhs; arg 3; rw [← Nat.div_add_mod i 2]
    rw [a _ _ _ (by omega)]
    apply w _ _ _ (by omega)
    apply List.mem_flatMap.mpr
    refine ⟨P,hp,?_⟩
    rcases (show i%2=0 ∨ i%2=1 by omega) with g|g <;> simp [branches,g]
theorem minusWindow (m c v : Nat) (hm : 0<m) (h : v≤c) :
    (c%m+m-v%m)%m = (c-v)%m := by
  have hv := Nat.mod_lt v hm
  have a : (c%m+m-v%m) + m*(c/m) = (c-v)+m+m*(v/m) := by
    have := Nat.mod_add_div c m
    have := Nat.mod_add_div v m
    omega
  have := congrArg (fun t => t%m) a
  simpa [Nat.add_mul_mod_self_left] using this

theorem window (m x : Nat) (hm : 0<m) (ev : m%2=0) :
    x%m%2=x%2 ∧ (x%m+m*(x/m%2))/2=x/2%m := by
  have h : x%m + m*(x/m%2) + 2*(m*(x/m/2)) = x := by
    calc
      _ = x%m + m*(x/m%2+2*(x/m/2)) := by rw [Nat.mul_add];ac_rfl
      _ = x := by rw [Nat.mod_add_div,Nat.mod_add_div]
  have p : x%m%2=x%2 := by
    conv => rhs; rw [← Nat.mod_add_div x m,Nat.add_mod,Nat.mul_mod,ev]
    simp
  refine ⟨p,?_⟩
  have r : (x%m+m*(x/m%2))/2<m := by
    have := Nat.mod_lt x hm
    rcases (show x/m%2=0 ∨ x/m%2=1 by omega) with e|e <;> rw [e] <;> simp <;> omega
  have t : x/2 = (x%m+m*(x/m%2))/2 + m*(x/m/2) := by omega
  conv => rhs; rw [t,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt r]
end AtlasPartitions.Higher
