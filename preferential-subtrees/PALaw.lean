module

public import PABase

@[expose] public section

noncomputable section
namespace PA
open Real Finset

open PA.Tree
/-- Expectations on a planted tree with n vertices beyond its root. -/
def E : ℕ → (Tree → ℝ) → ℝ
  | 0, f => f tip
  | n+1, f => E n (fun t => S (slots t) f / (2*n+1))

lemma Ezero (f : Tree → ℝ) : E 0 f = f tip := rfl
lemma Esucc (n : ℕ) (f : Tree → ℝ) :
    E (n+1) f = E n (fun t => S (slots t) f / (2*n+1)) := rfl

lemma Eplus (n : ℕ) (f g : Tree → ℝ) :
    E n (fun x => f x + g x) = E n f + E n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [Esucc, Splus, add_div, ih]

lemma Eminus (n : ℕ) (f g : Tree → ℝ) :
    E n (fun x => f x - g x) = E n f - E n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [Esucc, Sminus, sub_div, ih]

lemma Emul (n : ℕ) (c : ℝ) (f : Tree → ℝ) :
    E n (fun x => c * f x) = c * E n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [Esucc, Smul, mul_div_assoc, ih]

lemma Emul' (n : ℕ) (c : ℝ) (f : Tree → ℝ) :
    E n (fun x => f x * c) = E n f * c := by
  simp only [mul_comm _ c, Emul]

lemma Ediv (n : ℕ) (c : ℝ) (f : Tree → ℝ) :
    E n (fun x => f x / c) = E n f / c := by simp only [div_eq_mul_inv, Emul']

lemma Emono {n : ℕ} {f g : Tree → ℝ} (h : ∀ t, sz t = n+1 → f t ≤ g t) : E n f ≤ E n g := by
  induction n generalizing f g with
  | zero => exact h tip rfl
  | succ n ih =>
    apply ih
    intro t ht
    exact div_le_div_of_nonneg_right (Smono fun x hx => h x (by rw [slots_size hx,ht]))
      (by positivity)

lemma Econgr {n : ℕ} {f g : Tree → ℝ} (h : ∀ t, sz t = n+1 → f t = g t) : E n f = E n g :=
  le_antisymm (Emono fun t ht => (h t ht).le) (Emono fun t ht => (h t ht).ge)

lemma w_of {n : ℕ} {t : Tree} (ht : sz t = n+1) : w t = (n:ℝ)+1 := by simp [w, ht]

lemma Econst (n : ℕ) (c : ℝ) : E n (fun _ => c) = c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Esucc]
    refine Eq.trans (Econgr ?_) ih
    intro t ht
    rw [Sconst,slots_length,w_of ht]
    field_simp
    ring

lemma Evalue {n : ℕ} {c : ℝ} {f : Tree → ℝ} (h : ∀ t, sz t = n+1 → f t = c) : E n f = c :=
  (Econgr h).trans (Econst n c)

lemma Ele {n : ℕ} {c : ℝ} {f : Tree → ℝ} (h : ∀ t, sz t = n+1 → f t ≤ c) : E n f ≤ c :=
  (Emono h).trans_eq (Econst n c)

lemma Enn {n : ℕ} {f : Tree → ℝ} (h : ∀ t, sz t = n+1 → 0 ≤ f t) : 0 ≤ E n f :=
  (Econst n 0).symm.trans_le (Emono h)

lemma ES {α : Type} (n : ℕ) (l : List α) (f : Tree → α → ℝ) :
    E n (fun t => S l (f t)) = S l (fun x => E n (fun t => f t x)) := by
  induction l with
  | nil => simp [Econst]
  | cons a l ih => simp only [Scons, Eplus, ih]

def K (f : Tree → ℝ) (t : Tree) := S (kids t) f
def J (f : Tree → ℝ) (t : Tree) := S (slots t) f
def drift (f : Tree → ℝ) (t : Tree) := J f t - (2 * w t - 1) * f t

lemma Edrift (i : ℕ) (f : Tree → ℝ) :
    E i (drift f) = (2*i+1) * (E (i+1) f - E i f) := by
  have h : E i (fun t => (2 * w t - 1) * f t) = (2*i+1) * E i f := by
    rw [← Emul]
    apply Econgr
    intro t ht
    rw [w_of ht]
    ring
  unfold drift J
  rw [Eminus, h, Esucc, Ediv]
  field_simp

lemma slots_children (t : Tree) (f : Tree → ℝ) :
    J (K f) t = (2*w t-1) * K f t + (K (fun _ => 1) t + 1) * f tip + K (drift f) t := by
  induction t with
  | tip => simp [J,K]
  | fork s t _ ih =>
    change S (slots (fork s t)) (K f) = _
    rw [slots,Scons,Sappend,Smap,Smap]
    have a : S (slots s) (fun u => K f (fork u t)) =
        J f s + (2*w s-1)*K f t := by
      simp only [K,kids,Scons,Splus,Sconst,slots_length,J]
    have b : S (slots t) (fun v => K f (fork s v)) =
        (2*w t-1)*f s + J (K f) t := by
      simp only [K,kids,Scons,Splus,Sconst,slots_length,J]
      rfl
    rw [a,b,ih]
    simp only [K,kids,Scons,wfork,drift]
    ring
end PA
