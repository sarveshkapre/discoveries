import Residue

/-!
Inferring a signed greedy rule from a finite list of choices.
All test equations are affine in the prefinal coefficients because the
coefficients sum to one. The last coefficient is then determined.
No coefficient bounds are assumed.
-/
namespace SignedGreedy.Recovery

structure Weights where
  p : ℤ
  q : ℤ
  r : ℤ
  s : ℤ
  t : ℤ

structure Form where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  z : ℤ

def Form.val (f : Form) (w : Weights) : ℤ :=
  f.a*w.p + f.b*w.q + f.c*w.r + f.d*w.s + f.e*w.t + f.z

def Form.mix (x : Form) (u : ℤ) (y : Form) (v : ℤ) : Form :=
  ⟨u*x.a-v*y.a,u*x.b-v*y.b,u*x.c-v*y.c,u*x.d-v*y.d,u*x.e-v*y.e,u*x.z-v*y.z⟩

def Form.elim (x y : Form) : Form :=
  if y.a != 0 then x.mix y.a y x.a else
  if y.b != 0 then x.mix y.b y x.b else
  if y.c != 0 then x.mix y.c y x.c else
  if y.d != 0 then x.mix y.d y x.d else
  if y.e != 0 then x.mix y.e y x.e else x

def Form.constant (x : Form) : Bool :=
  x.a == 0 && x.b == 0 && x.c == 0 && x.d == 0 && x.e == 0

variable {x y : Form} {w : Weights}

theorem mix_eval (x y : Form) (u v : ℤ) (w : Weights) :
    (x.mix u y v).val w = u*x.val w-v*y.val w := by
  simp only [Form.val, Form.mix]
  ring

theorem elim_iff (h : y.val w = 0) : (x.elim y).val w = 0 ↔ x.val w = 0 := by
  unfold Form.elim
  split_ifs <;> simp_all [mix_eval]

theorem const_eq (q : x.constant = true) : x.val w = x.z := by
  simp only [Form.constant,Bool.and_eq_true,beq_iff_eq] at q
  obtain ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩ := q
  simp [Form.val,a,b,c,d,e]

def clear (B : List Form) (v : Form) : Form :=
  B.foldl (fun q f => q.elim f) v

theorem clear_iff {B : List Form} (h : ∀ y ∈ B, y.val w = 0) (v : Form) :
    (clear B v).val w = 0 ↔ v.val w = 0 := by
  induction B generalizing v with
  | nil => rfl
  | cons y ys ih =>
    have eq : y.val w = 0 := h y (by simp)
    have rest : ∀ f ∈ ys, f.val w = 0 := fun f hf => h f (List.mem_cons_of_mem _ hf)
    exact (ih rest (v.elim y)).trans (elim_iff eq)

end SignedGreedy.Recovery
