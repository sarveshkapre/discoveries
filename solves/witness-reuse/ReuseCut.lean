import ReuseTree
import Unique
namespace Reused

/-- n more rises with at most k unmarked. -/
def Play : List Int → Nat → Nat → Prop
  | _,_,0 => True
  | b,k,n+1 => ∃ y, allowed y b = true ∧ ∃ l ≤ k,
       (l < k ∨ hit y b = true) ∧ Play (y::b) l n

def Bound (k : Nat) := ¬ Play [] k (cap k+1)

variable {b c : List Int} {n m k l : Nat} {x y s : Int}

lemma shorter (p : Play b k n) (le : m ≤ n) : Play b k m := by
  induction m generalizing b k n with
  | zero => trivial
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [Play] at p ⊢
      obtain ⟨y,h,l,a,d,q⟩ := p
      exact ⟨y,h,l,a,d,ih q (by omega)⟩

lemma more (p : Play b k n) (le : k ≤ l) : Play b l n := by
  cases n with
  | zero => trivial
  | succ n =>
    rw [Play] at p ⊢
    obtain ⟨y,h,r,a,d,q⟩ := p
    exact ⟨y,h,r,by omega,d.imp_left (by omega),q⟩

lemma allowed_shift (d : Int) : allowed (y-d) (b.map (·-d)) = allowed y b := by
  cases b <;> simp [allowed]
  omega

lemma scan_shift (d : Int) : scan (y-d) s (b.map (·-d)) = scan y s b := by
  induction b generalizing s with
  | nil => rfl
  | cons z b ih =>
    simp only [List.map_cons,scan,show z-d-(y-d) = z-y by omega,
      show y-d-1 = y-1-d by omega, allowed_shift, ih]
    simp

lemma shift (p : Play b k n) (d : Int) : Play (b.map (·-d)) k n := by
  induction n generalizing b k with
  | zero => trivial
  | succ n ih =>
    rw [Play] at p ⊢
    obtain ⟨y,h,l,a,v,q⟩ := p
    exact ⟨y-d,by rwa [allowed_shift],l,a,by rwa [hit,scan_shift],ih q⟩

lemma allowed_cut (h : allowed y (c++b) = true) : allowed y c = true := by
  cases c with
  | nil => rfl
  | cons => exact h

lemma scan_cut (h : scan y s (c++b) = true) (low : ∀ z ∈ b, y < z) :
    scan y s c = true := by
  induction c generalizing s with
  | nil =>
    simp only [List.nil_append] at h
    induction b generalizing s with
    | nil => contradiction
    | cons z b ih =>
      have f := low z (by simp)
      simp only [scan,decide_eq_false (show ¬z ≤ y by omega),Bool.and_false,
        Bool.false_and,Bool.false_or] at h
      exact ih (fun w hw => low w (by simp [hw])) (s:=s + (2*(z-y)+3)) h
  | cons z c ih =>
    simp only [List.cons_append,scan,Bool.or_eq_true,Bool.and_eq_true] at h ⊢
    exact h.imp (fun a => ⟨a.1,allowed_cut a.2⟩) (fun a => ih a)

/-- Remove earlier rises if the entire climb stays below them. -/
lemma trim (p : Play (x::c++b) k n) (low : ∀ z ∈ b, x+n < z) :
    Play (x::c) k n := by
  induction n generalizing x c k with
  | zero => trivial
  | succ n ih =>
    rw [Play] at p ⊢
    obtain ⟨y,h,l,a,d,q⟩ := p
    have le : y ≤ x+1 := by simpa [allowed] using h
    refine ⟨y,allowed_cut h,l,a,d.imp_right (fun e => scan_cut e ?_),
      ih (c:=x::c) q ?_⟩ <;> intro z hz <;> have := low z hz <;> omega

lemma cut (h : Bound k) (sz : cap k ≤ n)
    (a : l ≤ k) (d : l < k ∨ hit y b = true)
    (q : Play (y::b) l n) (low : ∀ z ∈ b, y+cap k < z) : False := by
  apply h
  rw [Play]
  have lt : l < k := by
    rcases d with e|e
    · exact e
    · have bad := scan_cut (c:=[]) (b:=b) (y:=y) (s:=0) e
          (fun z hz => by have := low z hz;omega)
      contradiction
  exact ⟨y,rfl,l,a,.inl lt,trim (c:=[]) (shorter q sz) low⟩

end Reused
namespace Reused
lemma super : ∀ a b : Fin 10, a.val + b.val ≤ 9 →
    cap a.val + cap b.val ≤ cap (a.val+b.val) := by decide

lemma base : Bound 0 := by
  rw [Bound,show cap 0 = 0 by rfl,Play]
  rintro ⟨y,_,l,_,e|e,_⟩
  · omega
  · contradiction
end Reused
