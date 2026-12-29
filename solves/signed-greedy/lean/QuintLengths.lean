import QuintSound
import QuintRun

/-! The counts of choices in the two finite parts are affine functions
of the parameter. -/
namespace SignedGreedy.Quint
namespace Q
def twelfth (p : Q) : Q := ⟨p.a/12,p.b/12,p.c/12⟩
def multiple (p : Q) := decide (p.a%12=0 ∧ p.b%12=0 ∧ p.c%12=0)

theorem divide {p : Q} (h : p.multiple) (n : ℕ) :
    p.twelfth.val n = p.val n/12 := by
  simp only [multiple,decide_eq_true_eq] at h
  have e : p.val n=12*p.twelfth.val n := by
    simp only [val,twelfth]
    have eb : p.b=12*(p.b/12) := by omega
    have ec : p.c=12*(p.c/12) := by omega
    have ea : p.a=12*(p.a/12) := by omega
    conv => lhs;rw [ea,eb,ec]
    ring
  omega
end Q

namespace Lane
open Q (const)
def fits (s : Lane) (x : Q) := (const 0).le s.lo && s.lo.le s.hi && s.hi.le x &&
  (s.hi.sub s.lo).multiple

def size (s : Lane) := (s.hi.sub s.lo).twelfth.plus (const 1)

def sum : List Lane → Q
  | [] => const 0
  | t::ts => t.size.plus (sum ts)

theorem size_val {s : Lane} {x : Q} (h : s.fits x) (n : ℕ) :
    (s.val n).size (-1) = 0 ∧ (s.val n).size (x.val n)=s.size.val n := by
  simp only [fits,Bool.and_eq_true] at h
  obtain ⟨⟨⟨l,r⟩,t⟩,u⟩ := h
  have h1 := Q.le_val (n:=n) l
  have := Q.le_val (n:=n) r
  have := Q.le_val (n:=n) t
  simp only [Span.size,val,size,Q.add_val,Q.fixed,Q.divide u,Q.sub_val] at *
  omega

theorem sum_val {ts : List Lane} {x : Q} (h : ts.all (fun s => s.fits x)) (n : ℕ) :
    Span.count (list ts n) (-1)=0 ∧ Span.count (list ts n) (x.val n)=(sum ts).val n := by
  induction ts with
  | nil => simp [Span.count,list,sum]
  | cons s ts ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    have a := ih h.2
    have b := size_val h.1 n
    simp only [list,Span.count,List.map_cons,List.sum_cons,sum,Q.add_val] at a ⊢
    rw [a.1,a.2,b.1,b.2,add_zero]
    exact ⟨rfl,rfl⟩
end Lane

def Plan.countCheck (T : Plan) (L : Q) :=
  T.choices.all (fun s => s.fits T.last) && decide (Lane.sum T.choices=L)

theorem Plan.length_val {T : Plan} {L : Q} (h : T.countCheck L)
    (d : Lane.disjoint T.choices) (n : ℕ) : (T.val n).lengthCheck (L.val n) := by
  simp only [countCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  have r := Lane.sum_val h.1 n
  simp only [Table.lengthCheck,Bool.and_eq_true,decide_eq_true_eq,← choices_val]
  rw [h.2] at r
  exact ⟨Lane.distinct d,r⟩

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem length_initial (n : ℕ) :
    (startPlan.val n).lengthCheck (1235346+2572296*n) := by
  have h : startPlan.countCheck ⟨1235346,2572296,0⟩ := by decide +kernel
  simpa [Q.val] using Plan.length_val h start_disjoint n

theorem length_reset (n : ℕ) :
    (restartPlan.val n).lengthCheck (500417+1041984*n) := by
  have h : restartPlan.countCheck ⟨500417,1041984,0⟩ := by decide +kernel
  simpa [Q.val] using Plan.length_val h restart_disjoint n

end SignedGreedy.Quint
