import Next
import Eval6
namespace AtlasPartitions.Higher
set_option maxHeartbeats 20000000
set_option maxRecDepth 40000

theorem classify64 (c : Nat) : misses 64 c ↔ Matches rules64 (c+1) := by
  have a := checked64
  unfold pass64 at a
  exact rule (Q:=q64) (L:=rules64) (m:=32) (d:=5) ⟨by decide,by decide,⟨5,rfl⟩,rfl⟩
    (by decide) (by decide) a (by decide) c

abbrev Pair := Language × Language
def descend (s : Pair) (b : Nat) : Pair := (advance b s.1,advance b s.2)
def paths : Nat → List Pair → List Pair → List Pair
  | 0,_,seen => seen
  | _+1,[],seen => seen
  | n+1,s::todo,seen =>
    let u := descend s 0
    let v := descend s 1
    let a := if u ∈ seen then [] else [u]
    let b := if v ∈ seen ∨ v=u then [] else [v]
    paths n (a++b++todo) (a++b++seen)
def checkPairs (X Y : Language) (S : List Pair) :=
  S.contains (X,Y) && S.all fun s =>
    !(accepts s.1 && accepts s.2) && S.contains (descend s 0) && S.contains (descend s 1)
def disjoint (X Y : Language) := checkPairs X Y (paths 500 [(X,Y)] [(X,Y)])
theorem noBoth (X Y : Language) (a : X.all valid=true) (b : Y.all valid=true)
    (ok : disjoint X Y=true) (n : Nat) : ¬ (Matches X n ∧ Matches Y n) := by
  let S := paths 500 [(X,Y)] [(X,Y)]
  change checkPairs X Y S = true at ok
  simp only [checkPairs,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at ok
  suffices h : ∀ n : Nat, ∀ s ∈ S, s.1.all valid=true → s.2.all valid=true →
      ¬ (Matches s.1 n ∧ Matches s.2 n) from h n _ ok.1 a b
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro s g hx hy
    obtain ⟨⟨stop,left⟩,right⟩ := ok.2 s g
    by_cases h : i=0
    · subst i
      rintro ⟨l,r⟩
      simp [(endSpec _).mp l,(endSpec _).mp r] at stop
    · have l : i%2<2 := by omega
      have w : descend s (i%2) ∈ S := by
        rcases (show i%2=0 ∨ i%2=1 by omega) with v|v <;> rw [v] <;> assumption
      rw [← Nat.div_add_mod i 2,advanceSpec hx _ _ l,advanceSpec hy _ _ l]
      exact ih (i/2) (by omega) _ w (advanceValid hx _) (advanceValid hy _)

def peak (e c : Nat) := (∃ n, 2^e ∣ uniform 2 c n) ∧ misses (2^(e+1)) c
theorem layer (e c : Nat) (X Y : Language)
    (a : X.all valid=true) (b : Y.all valid=true) (ok : disjoint X Y=true)
    (lo : misses (2^e) c ↔ Matches X (c+1))
    (hi : misses (2^(e+1)) c ↔ Matches (X++Y) (c+1)) :
    peak e c ↔ Matches Y (c+1) := by
  have w : (∃ n, 2^e ∣ uniform 2 c n) ↔ ¬misses (2^e) c := by simp [misses]
  rw [peak,w,hi,lo,append]
  have g := noBoth X Y a b ok (c+1)
  grind

theorem check6 : disjoint rules64 extras6=true := by decide +kernel
theorem check7 : disjoint rules128 extras7=true := by decide +kernel
theorem check8 : disjoint rules256 extras8=true := by decide +kernel
theorem max6 (c : Nat) : peak 6 c ↔ six (c+1) :=
  (layer 6 c rules64 extras6 (by decide) (by decide) check6 (classify64 c)
    (classify128 c)).trans (extra6 _)
theorem max7 (c : Nat) : peak 7 c ↔ seven (c+1) :=
  (layer 7 c rules128 extras7 (by decide) (by decide) check7 (classify128 c)
    (classify256 c)).trans (extra7 _)
theorem max8 (c : Nat) : peak 8 c ↔ eight (c+1) :=
  (layer 8 c rules256 extras8 (by decide) (by decide) check8 (classify256 c)
    (classify512 c)).trans (extra8 _)
#print axioms max6
#print axioms max7
#print axioms max8
end AtlasPartitions.Higher
