import GridShifts

namespace DecimalGrid

theorem collect_on {m j h x p i : Nat} (hm : 0 < m) (hp : p < 2^h) (hi : i < 2^j)
    (b : Has x (m*(p*2^j+i))) :
    Has (collect m j h x) (m*p*2^j+i) := by
  induction j generalizing h p i x with
  | zero => simpa [show i = 0 by simpa using hi,collect] using b
  | succ j ih =>
    rw [Nat.pow_succ] at hi
    rw [Nat.pow_succ] at b
    rw [collect,Nat.pow_succ]
    by_cases lo : i < 2^j
    · rw [show p * (2^j*2) = (2*p)*2^j by ring] at b
      apply keepL
      apply both
      · convert ih (h:=h+1) (p:=2*p) (i:=i) (by rw [Nat.pow_succ]; omega) lo b using 1
        ring
      · convert mask_on m hp lo using 1
        ring
    · let r := i-2^j
      have e : i = r+2^j := by unfold r; omega
      have hr : r < 2^j := by unfold r; omega
      rw [show p * (2^j*2) + i = (2*p+1)*2^j+r by rw [e];ring] at b
      apply keepR
      apply both
      · apply rightBit
        convert ih (h:=h+1) (p:=2*p+1) (i:=r) (by rw [Nat.pow_succ]; omega) hr b using 1
        rw [e,Nat.sub_mul,one_mul]
        have hmul : 2^j ≤ m*2^j := Nat.le_mul_of_pos_left _ hm
        rw [show m*p*(2^j*2)+(r+2^j)+(m*2^j-2^j) = m*p*(2^j*2)+r+m*2^j by omega]
        ring
      · convert leftBit (2^j) (mask_on m hp hr) using 1
        rw [e]
        ring

/-- A multiplier m sends cell v to one of m consecutive cells. -/
def Step (m w v j : Nat) := ∃ t < m, j = m*(v%w)+t

/-- Pull and push a mask of possible cells across one multiplication. -/
def pull (m w depth x : Nat) :=
  copies (collect m depth 0 (foldBlocks x 1 m) &&& ones w) w m

def pushMask (m w depth x : Nat) :=
  copies (scatter m depth 0 (foldBlocks x w m &&& ones w)) 1 m

theorem pull_on {m w d v x j : Nat} (hm : 0 < m) (hw : 0 < w) (fit : w ≤ 2^d)
    (hv : v < m*w) (post : Has x j) (outgoing : Step m w v j) :
    Has (pull m w d x) v := by
  have eq (i : Nat) : i%w+i/w*w=i := by rw [Nat.mul_comm (i/w), Nat.mod_add_div]
  have div (i : Nat) (hi : i<m*w) : i/w<m := (Nat.div_lt_iff_lt_mul hw).mpr hi
  obtain ⟨t,ht,e⟩ := outgoing
  have p := fold_on (x:=x) (m:=m) (i:=m*(v%w)) 1 ht
    (by rw [Nat.mul_one, ← e]; exact post)
  have c := collect_on (j:=d) (h:=0) (p:=0) (i:=v%w) hm (by decide)
    (lt_of_lt_of_le (Nat.mod_lt v hw) fit) (x:=foldBlocks x 1 m) (by simpa using p)
  simp only [Nat.mul_zero,Nat.zero_mul,Nat.zero_add] at c
  have a := copies_on w (div v hv) (both c (ones_on (Nat.mod_lt v hw)))
  rwa [eq] at a

theorem push_on {m w d v x u : Nat} (hm : 0 < m) (hw : 0 < w) (fit : w ≤ 2^d)
    (hu : u < m*w) (pre : Has x u) (incoming : Step m w u v) :
    Has (pushMask m w d x) v := by
  have eq (i : Nat) : i%w+i/w*w=i := by rw [Nat.mul_comm (i/w), Nat.mod_add_div]
  have div (i : Nat) (hi : i<m*w) : i/w<m := (Nat.div_lt_iff_lt_mul hw).mpr hi
  obtain ⟨t,ht,e⟩ := incoming
  have p := fold_on (x:=x) (m:=m) (i:=u%w) w (div u hu) (by rw [eq];exact pre)
  have a := both p (ones_on (Nat.mod_lt u hw))
  have c := scatter_on (j:=d) (h:=0) (p:=0) (i:=u%w) hm (by decide)
    (lt_of_lt_of_le (Nat.mod_lt u hw) fit)
    (x:=foldBlocks x w m &&& ones w) (by simpa using a)
  simp only [Nat.zero_mul,Nat.zero_add] at c
  have z := copies_on 1 ht c
  rwa [Nat.mul_one, ← e] at z

theorem pass_on {m w d v x u j : Nat} (hm : 0 < m) (hw : 0 < w) (fit : w ≤ 2^d)
    (hv : v < m*w) (hu : u < m*w) (self : Has x v)
    (pre : Has x u) (post : Has x j) (incoming : Step m w u v) (outgoing : Step m w v j) :
    Has (pass m w d x) v := by
  exact both (both self (pull_on hm hw fit hv post outgoing)) (push_on hm hw fit hu pre incoming)

end DecimalGrid
#print axioms DecimalGrid.collect_on
#print axioms DecimalGrid.pass_on
