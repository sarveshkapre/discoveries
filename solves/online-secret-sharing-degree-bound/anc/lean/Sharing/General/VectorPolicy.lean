import Sharing.Vector.Privacy
import Sharing.Vector.Recovery
import Sharing.Vector.Width
import Sharing.Lines.Recovery
import Sharing.Lines.Privacy
import Sharing.Model.Symbols

/-! # One report-indexed dealer for the relative bound

Alongside the ordinary lines, charge two symbols per vector position
and one more for the third projection of each true triple.
-/
namespace Degree
open VectorSharing (Vec)
open Hyper Finset CsirmazAudit
noncomputable section
open scoped Classical
variable {n : ℕ} [NeZero n] {d h : ℕ} {T : Family n} {I : Edge n} {v : Fin n}
variable {F : Type} [Field F] {z : Fin n → F}

abbrev Key (F : Type) (h : ℕ) := Ordinary.Key F h × Vec F
abbrev Seed (F : Type) (n d h : ℕ) := Ordinary.Seed F n d h × VectorSharing.Seed F n d
abbrev Pack (F : Type) (d h : ℕ) (a : Report n) :=
  (Ordinary.positions a.1 a.2 d h → F) × (VectorSharing.places a.1 a.2 d → Vec F) ×
    (VectorSharing.triples a.1 a.2 → F)

def send (z : Fin n → F) (a : Report n) (s : Key F h) (r : Seed F n d h) : Pack F d h a :=
  (fun x ↦ Ordinary.symbol z a.1 a.2 s.1 r.1 x.val,
   (fun x ↦ VectorSharing.emit a.1 a.2 s.2 r.2 x.val),
   fun e ↦ VectorSharing.plus a.1 s.2 r.2 e.val)

abbrev Same (z : Fin n → F) := Agrees (send (d:=d) (h:=h) z)
variable {s t : Key F h} {r r' : Seed F n d h}

theorem same_iff : Same z T I s t r r' ↔
    Ordinary.Same z T I s.1 t.1 r.1 r'.1 ∧ VectorSharing.Same T I s.2 t.2 r.2 r'.2 := by
  rw [VectorSharing.same_iff]
  constructor
  · intro eq
    refine ⟨?_,?_,?_⟩
    · intro v hv x hx
      have hx' : x ∈ Ordinary.positions (past T v) v d h := by rwa [Ordinary.known]
      rw [←Ordinary.history z T v s.1 r.1 _ hx,←Ordinary.history z T v t.1 r'.1 _ hx]
      exact congrFun (congrArg Prod.fst (eq v hv)) ⟨x,hx'⟩
    · intro v hv x hx
      have hx' : x ∈ VectorSharing.places (past T v) v d := by rwa [(VectorSharing.known T v).1]
      rw [←VectorSharing.history T v s.2 r.2 _ hx,←VectorSharing.history T v t.2 r'.2 _ hx]
      exact congrFun (congrArg Prod.fst (congrArg Prod.snd (eq v hv))) ⟨x,hx'⟩
    intro v hv x hx
    have hx' : x ∈ VectorSharing.triples (past T v) v := by
      rwa [(VectorSharing.known (d:=d) T v).2]
    rw [←VectorSharing.history_plus T hx s.2 r.2,←VectorSharing.history_plus T hx t.2 r'.2]
    exact congrFun (congrArg Prod.snd (congrArg Prod.snd (eq v hv))) ⟨x,hx'⟩
  rintro ⟨a,b,c⟩ v hv
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext x
    have hx : x.val ∈ Ordinary.positions T v d h := by
      rw [←Ordinary.known T v]
      exact x.property
    exact (Ordinary.history z T v s.1 r.1 _ hx).trans
      ((a v hv _ hx).trans (Ordinary.history z T v t.1 r'.1 _ hx).symm)
  · funext x
    have hx : x.val ∈ VectorSharing.places T v d := by
      rw [←(VectorSharing.known T v).1]
      exact x.property
    exact (VectorSharing.history T v s.2 r.2 _ hx).trans
      ((b v hv _ hx).trans (VectorSharing.history T v t.2 r'.2 _ hx).symm)
  funext x
  have hx : x.val ∈ VectorSharing.triples T v := by
    rw [←(VectorSharing.known (d:=d) T v).2]
    exact x.property
  exact (VectorSharing.history_plus T hx s.2 r.2).trans
    ((c v hv _ hx).trans (VectorSharing.history_plus T hx t.2 r'.2).symm)

theorem recover (g : Valid T d) (hd : 2 ≤ d) (win : wins T I)
    (a : Same z T I s t r r') : s = t :=
  Prod.ext (Ordinary.recover g win (same_iff.mp a).1)
    (VectorSharing.recover g hd win (same_iff.mp a).2)

theorem hide (inj : Function.Injective z) (g : Valid T d) (hd : 2 ≤ d) (no : ¬wins T I)
    (s t : Key F h) : ∃ u : Seed F n d h, ∀ r, Same z T I s t r (r+u) := by
  obtain ⟨a,ha⟩ := Ordinary.hide inj g no s.1 t.1
  obtain ⟨b,hb⟩ := VectorSharing.hide g hd no s.2 t.2
  exact ⟨(a,b), fun r ↦ same_iff.mpr ⟨ha r.1,hb r.2⟩⟩

variable [Fintype F]

def policy (z : Fin n → F) (d h : ℕ) : Policy n :=
  uniformPolicy (send (d:=d) (h:=h) z)

theorem key_size (F : Type) [Fintype F] (h : ℕ) :
    Fintype.card (Key F h) = Fintype.card F ^ (2*h+2) := by
  simp only [Key,Ordinary.Key,Ordinary.Line,Vec,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
  rw [pow_add,pow_two,two_mul,pow_add]

theorem packet_size (F : Type) [Fintype F] (T : Family n) (v : Fin n) (d h : ℕ) :
    Fintype.card (Pack F d h (report T v)) =
        Fintype.card F ^ (#(Ordinary.positions T v d h) + 2*#(VectorSharing.places T v d) +
        #(VectorSharing.triples T v)) := by
  simp only [Pack,Vec,report,Ordinary.known,(VectorSharing.known (d:=d) T v).1,
    (VectorSharing.known (d:=d) T v).2,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_coe,pow_add,pow_mul,pow_two,mul_assoc]

end
end Degree
