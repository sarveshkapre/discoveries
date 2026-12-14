import SeventhRows

/- Arithmetic consequences of the explicit table.
   Its identification with the greedy sequence is a separate certificate proof. -/
namespace Seventh

def Row.value (p : Row) (n : ℤ) :=
  p.a + n * (p.b + n * (p.c + n * (p.d + n * (p.e + n * (p.f + n * p.g)))))

def Row.advance (p : Row) : Row :=
  ⟨p.a + p.b + p.c + p.d + p.e + p.f + p.g,
   p.b + 2*p.c + 3*p.d + 4*p.e + 5*p.f + 6*p.g,
   p.c + 3*p.d + 6*p.e + 10*p.f + 15*p.g,
   p.d + 4*p.e + 10*p.f + 20*p.g, p.e + 5*p.f + 15*p.g, p.f + 6*p.g, p.g⟩

theorem Row.advance_value (p : Row) (n : ℤ) :
    p.advance.value n = p.value (n + 1) := by
  simp only [advance, value]
  ring

def below (p q : Row) : Prop :=
  p.a < q.a ∧ p.b ≤ q.b ∧ p.c ≤ q.c ∧ p.d ≤ q.d ∧
    p.e ≤ q.e ∧ p.f ≤ q.f ∧ p.g ≤ q.g

instance (p q : Row) : Decidable (below p q) := by unfold below; infer_instance

theorem below_sound {p q : Row} (h : below p q) (t : ℕ) :
    p.value t < q.value t := by
  rcases h with ⟨ha, hb, hc, hd, he, hf, hg⟩
  have ht : 0 ≤ (t : ℤ) := by omega
  unfold Row.value
  exact add_lt_add_of_lt_of_le ha (mul_le_mul_of_nonneg_left
    (add_le_add hb (mul_le_mul_of_nonneg_left (add_le_add hc (mul_le_mul_of_nonneg_left
    (add_le_add hd (mul_le_mul_of_nonneg_left (add_le_add he (mul_le_mul_of_nonneg_left
    (add_le_add hf (mul_le_mul_of_nonneg_left hg ht)) ht)) ht)) ht)) ht)) ht)

def row (r : ℕ) : Row := rows[r]?.getD default

def raw (h : ℕ) : ℤ := (row (h % 300)).value (h / 300 : ℕ)

def term (h : ℕ) : ℤ :=
  if h < 92 then (corrections.lookup h).getD (raw h) else raw h

def high (h : ℕ) : Bool :=
  let r := h % 30
  r == 1 || r == 5 || r == 11 || r == 15 || r == 21

def descent (h : ℕ) : Bool :=
  if h < 276 then h == 245 || h == 251 || h == 261 || h == 271 else high h

def ordered {α : Type} [LT α] (b : Bool) (p q : α) : Prop :=
  if b then q < p else p < q

def earlyTest (h : ℕ) : Bool :=
  if descent h then decide (term (h+1) < term h) else decide (term h < term (h+1))

def left (r : ℕ) := if r < 276 then (row r).advance else row r

def right (r : ℕ) :=
  let p := row ((r+1) % 300)
  if r < 276 ∨ r = 299 then p.advance else p

def rayTest (r : ℕ) : Bool :=
  if high r then decide (below (right r) (left r)) else decide (below (left r) (right r))

set_option maxRecDepth 5000
set_option maxHeartbeats 8000000 in
theorem earlyTable : (List.range 275).all (fun n => earlyTest (n+1)) = true := by
  decide +kernel

set_option maxHeartbeats 16000000 in
theorem rayTable : (List.range 300).all rayTest = true := by
  decide +kernel

theorem boundary :
    term 91 = 40331906156 ∧ raw 91 = 40367109492 ∧
    term 245 = 14981306408989 ∧ term 246 = 14962890868513 ∧
    term 275 < term 276 ∧ high 275 = true := by
  decide +kernel

#print axioms Seventh.earlyTable
#print axioms Seventh.rayTable
#print axioms Seventh.boundary

end Seventh
