import Sharing.Scalar.Privacy
import Sharing.Scalar.Recovery
import Sharing.General.Size
import Sharing.Lines.Recovery
import Sharing.Lines.Privacy
import Sharing.Model.Symbols

/-! # A public report, a secret vector and a uniform seed

The first 2h coordinates use h ordinary lines. The final coordinate uses
the scalar rule. Their random tapes are disjoint, so the two translations
can be combined into one translation of the product sample space.
-/

namespace Lines
open Hyper Finset CsirmazAudit
noncomputable section
open scoped Classical
variable {n : ℕ} [NeZero n] {d h : ℕ} {T : Family n} {I : Edge n} {v : Fin n}
variable {F : Type} [Field F] {z : Fin n → F}

abbrev Key (F : Type) (h : ℕ) := Ordinary.Key F h × F
abbrev Seed (F : Type) (n d h : ℕ) := Ordinary.Seed F n d h × Extra.Seed F n d
abbrev Pack (F : Type) (d h : ℕ) (a : Report n) :=
  (Ordinary.positions a.1 a.2 d h → F) × (Extra.places a.1 a.2 d → F)

def send (z : Fin n → F) (a : Report n) (s : Key F h) (r : Seed F n d h) : Pack F d h a :=
  (fun x ↦ Ordinary.symbol z a.1 a.2 s.1 r.1 x.val,
   fun x ↦ Extra.send a.1 a.2 s.2 r.2 x.val)

abbrev Same (z : Fin n → F) := Agrees (send (d:=d) (h:=h) z)

variable {s t : Key F h} {r r' : Seed F n d h}

theorem same_iff : Same z T I s t r r' ↔
    Ordinary.Same z T I s.1 t.1 r.1 r'.1 ∧ Extra.Same T I s.2 t.2 r.2 r'.2 := by
  constructor
  · intro eq
    constructor
    · intro v hv x hx
      have hx' : x ∈ Ordinary.positions (past T v) v d h := by rwa [Ordinary.known]
      rw [←Ordinary.history z T v s.1 r.1 _ hx,←Ordinary.history z T v t.1 r'.1 _ hx]
      exact congrFun (congrArg Prod.fst (eq v hv)) ⟨x,hx'⟩
    · intro v hv x hx
      have hx' : x ∈ Extra.places (past T v) v d := by rwa [Extra.known]
      rw [←Extra.history T v s.2 r.2 _ hx,←Extra.history T v t.2 r'.2 _ hx]
      exact congrFun (congrArg Prod.snd (eq v hv)) ⟨x,hx'⟩
  rintro ⟨a,b⟩ v hv
  apply Prod.ext
  · funext x
    have hx : x.val ∈ Ordinary.positions T v d h := by
      rw [←Ordinary.known T v]
      exact x.property
    exact (Ordinary.history z T v s.1 r.1 _ hx).trans
      ((a v hv _ hx).trans (Ordinary.history z T v t.1 r'.1 _ hx).symm)
  · funext x
    have hx : x.val ∈ Extra.places T v d := by
      rw [←Extra.known T v]
      exact x.property
    exact (Extra.history T v s.2 r.2 _ hx).trans
      ((b v hv _ hx).trans (Extra.history T v t.2 r'.2 _ hx).symm)

theorem recover (g : Valid T d) (hd : 2 ≤ d) (win : wins T I)
    (a : Same z T I s t r r') : s = t :=
  Prod.ext (Ordinary.recover g win (same_iff.mp a).1)
    (Extra.recover g hd win (same_iff.mp a).2)

theorem hide (inj : Function.Injective z) (g : Valid T d) (hd : 2 ≤ d) (no : ¬wins T I)
    (s t : Key F h) : ∃ u : Seed F n d h, ∀ r, Same z T I s t r (r+u) := by
  obtain ⟨a,ha⟩ := Ordinary.hide inj g no s.1 t.1
  obtain ⟨b,hb⟩ := Extra.hide g hd no s.2 t.2
  exact ⟨(a,b), fun r ↦ same_iff.mpr ⟨ha r.1,hb r.2⟩⟩

variable [Fintype F]

def policy (z : Fin n → F) (d h : ℕ) : Policy n :=
  uniformPolicy (send (d:=d) (h:=h) z)

theorem key_size (F : Type) [Fintype F] (h : ℕ) :
    Fintype.card (Key F h) = Fintype.card F ^ (2*h+1) := by
  simp only [Key,Ordinary.Key,Ordinary.Line,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
  rw [pow_succ,two_mul,pow_add]

theorem packet_size (F : Type) [Fintype F] (T : Family n) (v : Fin n) (d h : ℕ) :
    Fintype.card (Pack F d h (report T v)) =
        Fintype.card F ^ (#(Ordinary.positions T v d h) + #(Extra.places T v d)) := by
  simp only [Pack,report,Ordinary.known,Extra.known,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_coe,pow_add]

end
end Lines
