import Sharing.Copy.AccessEntropy

/-! # What an empty prefix forces on the last arrival
-/
namespace ShortTable
open Hyper Finset
noncomputable section

variable {n : ℕ} [NeZero n]

open CsirmazAudit
open scoped Classical
variable {a b x : Fin n} {D : Policy n} {t : ℝ} {Q : Edge n}

def forks (a b x : Fin n) : Family n := {{a,x},{b,x}}

omit [NeZero n] in
theorem valid (ax : a < x) (bx : b < x) : Valid (forks a b x) 2 := by
  have size : ∀ g ∈ forks a b x, #g = 2 := by simp [forks,ax.ne,bx.ne]
  refine ⟨fun g hg ↦ card_pos.mp (by rw [size g hg]; decide),?_,?_⟩
  · exact fun e he f hf sub ↦ eq_of_subset_of_card_le sub (by rw [size e he,size f hf])
  intro v
  refine (card_filter_le _ _).trans ?_
  exact (card_insert_le _ _).trans (by simp)

omit [NeZero n] in
@[simp] theorem eligible (S : Edge n) :
    wins (forks a b x) S ↔ a ∈ S ∧ x ∈ S ∨ b ∈ S ∧ x ∈ S := by
  simp [wins,forks,insert_subset_iff]

theorem early (D : Policy n) (a b : Fin n) (hx : ∀ i ∈ Q, i < x) :
    (run D (forks a b x)).jointH Q = (run D ∅).jointH Q := by
  have read (T : Family n) :
      (run D T).jointH Q = D.observations.profile (Q.image (fun i ↦ some (report T i))) := by
    unfold FiniteScheme.jointH
    rw [FiniteScheme.observation_view]
    exact D.observations.profile_reindex (fun i ↦ some (report T i)) Q
  rw [read, read]
  apply congrArg D.observations.profile
  apply image_congr
  intro i hi
  apply congrArg some
  refine Prod.ext ?_ rfl
  change past (forks a b x) i = past ∅ i
  ext e
  simp only [in_past,notMem_empty,false_and,iff_false]
  rintro ⟨m,k⟩
  have e₀ : x ∈ e := by
    simp only [forks, mem_insert,mem_singleton] at m
    rcases m with rfl|rfl <;> simp
  exact (hx i hi).not_ge ((le_last e₀).trans k)

def Fits (D : Policy n) (t : ℝ) : Prop :=
  ∀ a b x : Fin n, a < x → b < x →
    (run D (forks a b x)).perfect (wins (forks a b x)) ∧
    ∀ i, (run D (forks a b x)).shareEntropy i ≤ t * D.secretEntropy

theorem toll (ok : Fits D t) (ax : a < x) (hx : ∀ i ∈ Q, i < x) (na : a ∉ Q) :
    (run D ∅).jointH (insert a Q) - (run D ∅).jointH Q + #Q * (2-t) * D.secretEntropy ≤
      (run D ∅).jointH {a} := by
  have nx : x ∉ Q := fun h ↦ lt_irrefl x (hx x h)
  have ha : ∀ i ∈ insert a Q, i < x := by simpa using And.intro ax hx
  induction Q using Finset.induction_on with
  | empty => simp
  | @insert b Q hb ih =>
    rw [forall_mem_insert] at hx
    simp only [mem_insert,not_or] at na nx
    have prev := ih hx.2 na.2 nx.2 (by simpa using And.intro ax hx.2)
    obtain ⟨h,c⟩ := ok a b x ax hx.1
    have lo := FiniteScheme.common_neighbor (a:=a) (b:=b) (x:=x) (Q:=Q) h
      (by simp [ax.ne',hx.1.ne',nx.2]) (by simp [ax.ne,hx.1.ne,na.2,hb])
      (by simp) (by simp) (by simp)
    change 2 * D.secretEntropy - _ ≤ _ at lo
    unfold FiniteScheme.info at lo
    rw [early D a b (by simpa using And.intro ax hx.2),early D a b (by simpa using hx),
      early D a b ha,early D a b hx.2] at lo
    rw [card_insert_of_notMem hb,Nat.cast_succ]
    linarith only [prev,lo,c x]

theorem reserve (ok : Fits D t) (pos : 0 < D.secretEntropy) (ax : a < x)
    (hx : ∀ i ∈ Q, i < x) (na : a ∉ Q) : 1 + #Q * (2-t) ≤ t := by
  have ha : ∀ i ∈ insert a Q, i < x := by simpa using And.intro ax hx
  have base : (run D ∅).jointH Q + D.secretEntropy ≤ (run D ∅).jointH (insert a Q) := by
    let T := forks a a x
    have h := (ok a a x ax ax).1
    have k := FiniteScheme.need h (subset_insert a (insert x Q))
      (by simp [ax.ne,na]) (by simp)
    have l := (run D T).increment_le a (subset_insert x Q)
    unfold T at l
    change (run D (forks a a x)).jointH _ + D.secretEntropy ≤ _ at k
    rw [←early D a a hx,←early D a a ha]
    linarith only [k,l]
  have cap : (run D ∅).jointH {a} ≤ t * D.secretEntropy := by
    rw [←early D a a (x:=x) (by simpa using ax),FiniteScheme.single_joint]
    exact (ok a a x ax ax).2 a
  apply le_of_mul_le_mul_right _ pos
  linarith only [base,toll ok ax hx na,cap]

/-- Even a common policy for pairs needs this much at every size. -/
theorem price (h : 2 ≤ n) (ok : Fits D t) (pos : 0 < D.secretEntropy) :
    2 - 1 / ((n:ℝ)-1) ≤ t := by
  let a : Fin n := ⟨n-2,by omega⟩
  let x : Fin n := ⟨n-1,by omega⟩
  have ax : a < x := by change n-2 < n-1; omega
  have q := reserve (Q:=Iio a) ok pos ax (fun _ k ↦ (mem_Iio.mp k).trans ax) (by simp)
  rw [Fin.card_Iio,show a.val = n-2 by rfl,Nat.cast_sub h,Nat.cast_ofNat] at q
  have ge : (2:ℝ) ≤ n := by exact_mod_cast h
  rw [sub_le_comm,le_div_iff₀ (by linarith)]
  linarith

theorem lower (h : 2 ≤ n) (ok : universal n 2 t) :
    2 - 1 / ((n:ℝ)-1) ≤ t := by
  obtain ⟨D,pos,work⟩ := ok
  exact price h (fun _ _ _ ax bx ↦ work _ (valid ax bx)) pos

end
end ShortTable
