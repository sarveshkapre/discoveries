import A297789
/-! Swap coordinates for the normalized binary words of A297789.
Index zero is a fixed sentinel. All masks are zero-padded on the right. -/
namespace InitialPermutable.Swap

abbrev Seq := ℕ → Fin 2

def Legal (n : ℕ) (e : Seq) : Prop :=
  e 0 = 0 ∧ (∀ i, n < i → e i = 0) ∧
  ∀ j t : ℕ, e (2^t * (2*j+1)) ≠ 0 → e j ≠ e (j+1)

abbrev Mask (n : ℕ) := {e : Seq // Legal n e}

def Rep (n : ℕ) (x e : Seq) : Prop :=
  ∀ i, i ≤ 2*n → x i = x (i/2) + e ((i+1)/2)

theorem diff {n : ℕ} {x e : Seq} (hr : Rep n x e) (j t : ℕ)
    (hi : 2^t*(2*j+1) ≤ 2*n) :
    x (2^t*(2*j+1)-1) ≠ x (2^t*(2*j+1)) ↔ e j ≠ e (j+1) := by
  induction t with
  | zero =>
    simp only [pow_zero, one_mul, Nat.add_sub_cancel] at hi ⊢
    rw [hr (2*j) (by omega), hr (2*j+1) hi,
      show 2*j/2=j by omega, show (2*j+1)/2=j by omega,
      show (2*j+1+1)/2=j+1 by omega]
    simp
  | succ t ih =>
    rw [pow_succ, show 2^t*2*(2*j+1)=2*(2^t*(2*j+1)) by ring] at hi ⊢
    let i := 2^t*(2*j+1)
    have hp : 0 < i := by unfold i; positivity
    change 2*i ≤ 2*n at hi
    change x (2*i-1) ≠ x (2*i) ↔ _
    rw [hr (2*i-1) (by omega), hr (2*i) hi,
      show (2*i-1)/2=i-1 by omega, show (2*i-1+1)/2=i by omega,
      show 2*i/2=i by omega, show (2*i+1)/2=i by omega]
    simpa only [ne_eq, add_left_inj] using ih (show i ≤ 2*n by omega)

def readBit {n : ℕ} (w : Valid n) (i : ℕ) : Fin 2 :=
  ⟨bit w.val i, Nat.lt_succ_of_le (bit_bound _ _)⟩

def code {n : ℕ} (w : Valid n) (i : ℕ) : Fin 2 :=
  if i ≤ n then readBit w (2*i) - readBit w i else 0

private theorem local_rule (a b c d : Fin 2) (hs : c.val+d.val = a.val+b.val) :
    c = a + (d-b) ∧ (d-b ≠ 0 → a ≠ b) := by
  revert hs
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide

theorem code_rule {n : ℕ} (w : Valid n) (i : ℕ) (hp : 1 ≤ i) (hi : i ≤ n) :
    readBit w (2*i-1) = readBit w (i-1) + code w i ∧
      (code w i ≠ 0 → readBit w (i-1) ≠ readBit w i) := by
  rw [code, if_pos hi]
  exact local_rule _ _ _ _ (w.property.2 i hp hi)

theorem code_rep {n : ℕ} (w : Valid n) : Rep n (readBit w) (code w) := by
  intro i hi
  by_cases he : i%2 = 0
  · rw [show (i+1)/2=i/2 by omega, code, if_pos (show i/2 ≤ n by omega),
        show 2*(i/2)=i by omega]
    abel
  · have h := (code_rule w ((i+1)/2) (by omega) (by omega)).1
    rwa [show 2*((i+1)/2)-1=i by omega, show (i+1)/2-1=i/2 by omega] at h

def encode {n : ℕ} (w : Valid n) : Mask n := by
  refine ⟨code w, by simp [code], fun i hi => by simp [code, Nat.not_le.mpr hi], ?_⟩
  intro j t h
  have hp : 0 < 2^t*(2*j+1) := by positivity
  have hi : 2^t*(2*j+1) ≤ n := le_of_not_gt fun hh => h (if_neg (Nat.not_le.mpr hh))
  exact (diff (code_rep w) j t (by omega)).mp ((code_rule w _ hp hi).2 h)

theorem encode_inj (n : ℕ) : Function.Injective (encode (n := n)) := by
  intro v w h
  have he : code v = code w := congrArg Subtype.val h
  have heq (i : ℕ) (hi : i ≤ 2*n) : readBit v i = readBit w i := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases hz : i = 0
      · subst i
        exact Fin.ext (v.property.1.trans w.property.1.symm)
      rw [code_rep v i hi, code_rep w i hi, he, ih (i/2) (by omega) (by omega)]
  exact Subtype.ext (ext_of_bits fun i hi => congrArg Fin.val (heq i (by omega)))

def decode (e : Seq) (i : ℕ) : Fin 2 :=
  if i = 0 then 1 else decode e (i/2) + e ((i+1)/2)
termination_by i
decreasing_by omega

theorem decode_rep {n : ℕ} (e : Mask n) : Rep n (decode e.val) e.val := by
  intro i _
  by_cases hi : i = 0
  · subst i; simp [e.property.1]
  · exact (decode.eq_1 e.val i).trans (if_neg hi)

private theorem sum_rule (a b s : Fin 2) (hs : s ≠ 0 → a ≠ b) :
    (a+s).val + (b+s).val = a.val + b.val := by
  revert hs
  fin_cases a <;> fin_cases b <;> fin_cases s <;> decide

def word {n : ℕ} (e : Mask n) : Word n := fun i => decode e.val i.val

theorem bit_word {n : ℕ} (e : Mask n) (i : ℕ) (hi : i ≤ 2*n) :
    bit (word e) i = (decode e.val i).val := by
  simp [bit, word, show i < 2*n+1 by omega]

def realize {n : ℕ} (e : Mask n) : Valid n := by
  refine ⟨word e, by rw [bit_word e 0 (by omega), decode]; simp, ?_⟩
  intro i hp hi
  have hr := decode_rep e
  rw [bit_word e _ (by omega), bit_word e _ (by omega), bit_word e _ (by omega),
    bit_word e _ (by omega), hr (2*i-1) (by omega), hr (2*i) (by omega),
    show (2*i-1)/2=i-1 by omega, show (2*i-1+1)/2=i by omega,
    show 2*i/2=i by omega, show (2*i+1)/2=i by omega]
  apply sum_rule
  obtain ⟨t, _, ⟨j, rfl⟩, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (n := i) (by omega)
  exact fun h => (diff hr j t (by omega)).mpr (e.property.2.2 j t h)

theorem recover {n : ℕ} (e : Mask n) : encode (realize e) = e := by
  apply Subtype.ext
  funext i
  change code (realize e) i = e.val i
  unfold code
  have he (j : ℕ) (hj : j ≤ 2*n) : readBit (realize e) j = decode e.val j :=
    Fin.ext (bit_word e j hj)
  split
  · rw [he (2*i) (by omega), he i (by omega), decode_rep e (2*i) (by omega),
      show 2*i/2=i by omega, show (2*i+1)/2=i by omega]
    abel
  · exact (e.property.2.1 i (by omega)).symm

def equiv (n : ℕ) : Valid n ≃ Mask n :=
  ⟨encode, realize, fun w => encode_inj n (recover (encode w)), recover⟩

instance (n : ℕ) : Finite (Mask n) := Finite.of_injective (equiv n).symm (equiv n).symm.injective

theorem card_mask (n : ℕ) : Nat.card (Mask n) = count n := Nat.card_congr (equiv n).symm
end InitialPermutable.Swap
