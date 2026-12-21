import RootLimit
namespace InitialPermutable.Swap
abbrev Bit := Fin 2
abbrev State : ℕ → Type
  | 0 => Unit
  | h+1 => Bit × State h

def pack : (h : ℕ) → Seq → State h
  | 0, _ => ()
  | h+1, f => (f 0, pack h (fun i => f (i+1)))

instance stateDec : (h : ℕ) → DecidableEq (State h)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | h+1 => letI := stateDec h
           inferInstanceAs (DecidableEq (Bit × State h))

instance stateFin : (h : ℕ) → Fintype (State h)
  | 0 => inferInstanceAs (Fintype Unit)
  | h+1 => letI := stateFin h
           inferInstanceAs (Fintype (Bit × State h))

theorem packed {f g : Seq} (h : ℕ) :
    pack h f = pack h g ↔ ∀ i < h, f i = g i := by
  induction h generalizing f g with
  | zero => simp [pack]
  | succ h ih =>
    rw [pack, pack, Prod.mk.injEq, ih]
    constructor
    · rintro ⟨hf,hg⟩ (_|i) hi
      · exact hf
      · exact hg i (by omega)
    · intro hf
      exact ⟨hf 0 (by omega),fun i hi => hf (i+1) (by omega)⟩

def left {h k : ℕ} (g : Diagram h k) := pack h fun i => g.val i 0
def right {h k : ℕ} (g : Diagram h k) := pack h fun i => g.val i (2^i*k)
noncomputable instance diagFin (h k : ℕ) : Fintype (Diagram h k) := Fintype.ofFinite _

end InitialPermutable.Swap
