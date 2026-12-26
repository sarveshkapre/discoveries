module

public import GreedyExtension
public import UpperCertificate
public import IntervalCertificate

@[expose] public section

namespace A369818

set_option maxHeartbeats 1200000 in
theorem fifth_0 (n : ℕ) :
    let h := 6*n+12
    let a := h+1
    let c := h*a+1
    let d := (3*n+6)*c+(3*n+6)*a+(3*n+7)
    let x := (4*n+8)*d+(1*n+2)*c+(1*n+2)*a+(1*n+3)
    greedy h 6 = [0,1,a,c,d,x] := by
  intro h a c d x
  have hh : (h : ℤ) = 2*(3*(n : ℤ)+6)-0 := by dsimp [h]; push_cast; ring
  have h₀ : (h : ℤ) = 6*(n : ℤ)+12 := rfl
  have ha₀ : (a : ℤ) = (h : ℤ)+1 := by rfl
  have hc₀ : (c : ℤ) = (h : ℤ)*(a : ℤ)+1 := by rfl
  have hd₀ : (d : ℤ) = (3*(n : ℤ)+6)*(c : ℤ)+(3*(n : ℤ)+6)*(a : ℤ)+(3*(n : ℤ)+6+1) := by
    dsimp [d]
    push_cast
    rw [ha₀,h₀]
    ring
  have hd₁ : (d : ℤ) = (3*(n : ℤ)+6)*(c : ℤ)+
      (3*(n : ℤ)+6-0)*(a : ℤ)+(3*(n : ℤ)+6+1-0) := by
    dsimp [d]
    push_cast
    ring
  have hx₀ : (x : ℤ) = (4*(n : ℤ)+8)*(d : ℤ)+
      (1*(n : ℤ)+2)*(c : ℤ)+(1*(n : ℤ)+2)*(a : ℤ)+(1*(n : ℤ)+3) := rfl
  obtain ⟨hgreedy, hbn⟩ := greedy_four h d (3*(n : ℤ)+6) 0
    (by
      have hn : 0 ≤ (n : ℤ) := by positivity
      omega) (by decide) hh hd₁
  have ha : 1 < a := by dsimp [a,h]; omega
  have hc : a < c := by
    have hhpos : 1 ≤ h := by dsimp [h]; omega
    have hle := Nat.mul_le_mul_right a hhpos
    dsimp [c]
    omega
  have hd : c < d := by
    have hle := Nat.mul_le_mul_right c (show 1 ≤ 3*n+6 by omega)
    dsimp [d]
    omega
  have hx : d < x := by
    have hle := Nat.mul_le_mul_right d (show 1 ≤ (4*n+8) by omega)
    dsimp [x]
    omega
  apply greedy_five ha hc hd hx hgreedy hbn
  · rw [hx₀, hd₀, hc₀, ha₀, h₀]
    exact upper_0 (n : ℤ) (by positivity)
  · rw [hx₀, hd₀, hc₀, ha₀, h₀]
    exact interval_0 (n : ℤ) (by positivity)

set_option maxHeartbeats 1200000 in
theorem fifth_1 (n : ℕ) :
    let h := 6*n+13
    let a := h+1
    let c := h*a+1
    let d := (3*n+7)*c+(3*n+6)*a+(3*n+7)
    let x := (4*n+8)*d+(1*n+3)*c+(1*n+2)*a+(5*n+12)
    greedy h 6 = [0,1,a,c,d,x] := by
  intro h a c d x
  have hh : (h : ℤ) = 2*(3*(n : ℤ)+7)-1 := by dsimp [h]; push_cast; ring
  have h₀ : (h : ℤ) = 6*(n : ℤ)+13 := rfl
  have ha₀ : (a : ℤ) = (h : ℤ)+1 := by rfl
  have hc₀ : (c : ℤ) = (h : ℤ)*(a : ℤ)+1 := by rfl
  have hd₀ : (d : ℤ) = (3*(n : ℤ)+7)*(c : ℤ)+(3*(n : ℤ)+7)*(a : ℤ)+-(3*(n : ℤ)+7) := by
    dsimp [d]
    push_cast
    rw [ha₀,h₀]
    ring
  have hd₁ : (d : ℤ) = (3*(n : ℤ)+7)*(c : ℤ)+
      (3*(n : ℤ)+7-1)*(a : ℤ)+(3*(n : ℤ)+7+1-1) := by
    dsimp [d]
    push_cast
    ring
  have hx₀ : (x : ℤ) = (4*(n : ℤ)+8)*(d : ℤ)+
      (1*(n : ℤ)+3)*(c : ℤ)+(1*(n : ℤ)+2)*(a : ℤ)+(5*(n : ℤ)+12) := rfl
  obtain ⟨hgreedy, hbn⟩ := greedy_four h d (3*(n : ℤ)+7) 1
    (by
      have hn : 0 ≤ (n : ℤ) := by positivity
      omega) (by decide) hh hd₁
  have ha : 1 < a := by dsimp [a,h]; omega
  have hc : a < c := by
    have hhpos : 1 ≤ h := by dsimp [h]; omega
    have hle := Nat.mul_le_mul_right a hhpos
    dsimp [c]
    omega
  have hd : c < d := by
    have hle := Nat.mul_le_mul_right c (show 1 ≤ 3*n+7 by omega)
    dsimp [d]
    omega
  have hx : d < x := by
    have hle := Nat.mul_le_mul_right d (show 1 ≤ (4*n+8) by omega)
    dsimp [x]
    omega
  apply greedy_five ha hc hd hx hgreedy hbn
  · rw [hx₀, hd₀, hc₀, ha₀, h₀]
    exact upper_1 (n : ℤ) (by positivity)
  · rw [hx₀, hd₀, hc₀, ha₀, h₀]
    exact interval_1 (n : ℤ) (by positivity)

set_option maxHeartbeats 1200000 in
theorem fifth_2 (n : ℕ) :
    let h := 6*n+14
    let a := h+1
    let c := h*a+1
    let d := (3*n+7)*c+(3*n+7)*a+(3*n+8)
    let x := (4*n+9)*d+(1*n+3)*c+(1*n+2)*a+(1*n+3)
    greedy h 6 = [0,1,a,c,d,x] := by
  intro h a c d x
  have hh : (h : ℤ) = 2*(3*(n : ℤ)+7)-0 := by dsimp [h]; push_cast; ring
  have h₀ : (h : ℤ) = 6*(n : ℤ)+14 := rfl
  have ha₀ : (a : ℤ) = (h : ℤ)+1 := by rfl
  have hc₀ : (c : ℤ) = (h : ℤ)*(a : ℤ)+1 := by rfl
  have hd₀ : (d : ℤ) = (3*(n : ℤ)+7)*(c : ℤ)+(3*(n : ℤ)+7)*(a : ℤ)+(3*(n : ℤ)+7+1) := by
    dsimp [d]
    push_cast
    rw [ha₀,h₀]
    ring
  have hd₁ : (d : ℤ) = (3*(n : ℤ)+7)*(c : ℤ)+
      (3*(n : ℤ)+7-0)*(a : ℤ)+(3*(n : ℤ)+7+1-0) := by
    dsimp [d]
    push_cast
    ring
  have hx₀ : (x : ℤ) = (4*(n : ℤ)+9)*(d : ℤ)+
      (1*(n : ℤ)+3)*(c : ℤ)+(1*(n : ℤ)+2)*(a : ℤ)+(1*(n : ℤ)+3) := rfl
  obtain ⟨hgreedy, hbn⟩ := greedy_four h d (3*(n : ℤ)+7) 0
    (by
      have hn : 0 ≤ (n : ℤ) := by positivity
      omega) (by decide) hh hd₁
  have ha : 1 < a := by dsimp [a,h]; omega
  have hc : a < c := by
    have hhpos : 1 ≤ h := by dsimp [h]; omega
    have hle := Nat.mul_le_mul_right a hhpos
    dsimp [c]
    omega
  have hd : c < d := by
    have hle := Nat.mul_le_mul_right c (show 1 ≤ 3*n+7 by omega)
    dsimp [d]
    omega
  have hx : d < x := by
    have hle := Nat.mul_le_mul_right d (show 1 ≤ (4*n+9) by omega)
    dsimp [x]
    omega
  apply greedy_five ha hc hd hx hgreedy hbn
  · rw [hx₀, hd₀, hc₀, ha₀, h₀]
    exact upper_2 (n : ℤ) (by positivity)
  · rw [hx₀, hd₀, hc₀, ha₀, h₀]
    exact interval_2 (n : ℤ) (by positivity)

set_option maxHeartbeats 1200000 in
theorem fifth_3 (n : ℕ) :
    let h := 6*n+15
    let a := h+1
    let c := h*a+1
    let d := (3*n+8)*c+(3*n+7)*a+(3*n+8)
    let x := (4*n+10)*d+(1*n+2)*c+(1*n+3)*a+(5*n+13)
    greedy h 6 = [0,1,a,c,d,x] := by
  intro h a c d x
  have hh : (h : ℤ) = 2*(3*(n : ℤ)+8)-1 := by dsimp [h]; push_cast; ring
  have h₀ : (h : ℤ) = 6*(n : ℤ)+15 := rfl
  have ha₀ : (a : ℤ) = (h : ℤ)+1 := by rfl
  have hc₀ : (c : ℤ) = (h : ℤ)*(a : ℤ)+1 := by rfl
  have hd₀ : (d : ℤ) = (3*(n : ℤ)+8)*(c : ℤ)+(3*(n : ℤ)+8)*(a : ℤ)+-(3*(n : ℤ)+8) := by
    dsimp [d]
    push_cast
    rw [ha₀,h₀]
    ring
  have hd₁ : (d : ℤ) = (3*(n : ℤ)+8)*(c : ℤ)+
      (3*(n : ℤ)+8-1)*(a : ℤ)+(3*(n : ℤ)+8+1-1) := by
    dsimp [d]
    push_cast
    ring
  have hx₀ : (x : ℤ) = (4*(n : ℤ)+10)*(d : ℤ)+
      (1*(n : ℤ)+2)*(c : ℤ)+(1*(n : ℤ)+3)*(a : ℤ)+(5*(n : ℤ)+13) := rfl
  obtain ⟨hgreedy, hbn⟩ := greedy_four h d (3*(n : ℤ)+8) 1
    (by
      have hn : 0 ≤ (n : ℤ) := by positivity
      omega) (by decide) hh hd₁
  have ha : 1 < a := by dsimp [a,h]; omega
  have hc : a < c := by
    have hhpos : 1 ≤ h := by dsimp [h]; omega
    have hle := Nat.mul_le_mul_right a hhpos
    dsimp [c]
    omega
  have hd : c < d := by
    have hle := Nat.mul_le_mul_right c (show 1 ≤ 3*n+8 by omega)
    dsimp [d]
    omega
  have hx : d < x := by
    have hle := Nat.mul_le_mul_right d (show 1 ≤ (4*n+10) by omega)
    dsimp [x]
    omega
  apply greedy_five ha hc hd hx hgreedy hbn
  · rw [hx₀, hd₀, hc₀, ha₀, h₀]
    exact upper_3 (n : ℤ) (by positivity)
  · rw [hx₀, hd₀, hc₀, ha₀, h₀]
    exact interval_3 (n : ℤ) (by positivity)

set_option maxHeartbeats 1200000 in
theorem fifth_4 (n : ℕ) :
    let h := 6*n+16
    let a := h+1
    let c := h*a+1
    let d := (3*n+8)*c+(3*n+8)*a+(3*n+9)
    let x := (4*n+11)*d+(1*n+2)*c+(1*n+3)*a+(1*n+4)
    greedy h 6 = [0,1,a,c,d,x] := by
  intro h a c d x
  have hh : (h : ℤ) = 2*(3*(n : ℤ)+8)-0 := by dsimp [h]; push_cast; ring
  have h₀ : (h : ℤ) = 6*(n : ℤ)+16 := rfl
  have ha₀ : (a : ℤ) = (h : ℤ)+1 := by rfl
  have hc₀ : (c : ℤ) = (h : ℤ)*(a : ℤ)+1 := by rfl
  have hd₀ : (d : ℤ) = (3*(n : ℤ)+8)*(c : ℤ)+(3*(n : ℤ)+8)*(a : ℤ)+(3*(n : ℤ)+8+1) := by
    dsimp [d]
    push_cast
    rw [ha₀,h₀]
    ring
  have hd₁ : (d : ℤ) = (3*(n : ℤ)+8)*(c : ℤ)+
      (3*(n : ℤ)+8-0)*(a : ℤ)+(3*(n : ℤ)+8+1-0) := by
    dsimp [d]
    push_cast
    ring
  have hx₀ : (x : ℤ) = (4*(n : ℤ)+11)*(d : ℤ)+
      (1*(n : ℤ)+2)*(c : ℤ)+(1*(n : ℤ)+3)*(a : ℤ)+(1*(n : ℤ)+4) := rfl
  obtain ⟨hgreedy, hbn⟩ := greedy_four h d (3*(n : ℤ)+8) 0
    (by
      have hn : 0 ≤ (n : ℤ) := by positivity
      omega) (by decide) hh hd₁
  have ha : 1 < a := by dsimp [a,h]; omega
  have hc : a < c := by
    have hhpos : 1 ≤ h := by dsimp [h]; omega
    have hle := Nat.mul_le_mul_right a hhpos
    dsimp [c]
    omega
  have hd : c < d := by
    have hle := Nat.mul_le_mul_right c (show 1 ≤ 3*n+8 by omega)
    dsimp [d]
    omega
  have hx : d < x := by
    have hle := Nat.mul_le_mul_right d (show 1 ≤ (4*n+11) by omega)
    dsimp [x]
    omega
  apply greedy_five ha hc hd hx hgreedy hbn
  · rw [hx₀, hd₀, hc₀, ha₀, h₀]
    exact upper_4 (n : ℤ) (by positivity)
  · rw [hx₀, hd₀, hc₀, ha₀, h₀]
    exact interval_4 (n : ℤ) (by positivity)

set_option maxHeartbeats 1200000 in
theorem fifth_5 (n : ℕ) :
    let h := 6*n+17
    let a := h+1
    let c := h*a+1
    let d := (3*n+9)*c+(3*n+8)*a+(3*n+9)
    let x := (4*n+11)*d+(1*n+3)*c+(1*n+3)*a+(5*n+15)
    greedy h 6 = [0,1,a,c,d,x] := by
  intro h a c d x
  have hh : (h : ℤ) = 2*(3*(n : ℤ)+9)-1 := by dsimp [h]; push_cast; ring
  have h₀ : (h : ℤ) = 6*(n : ℤ)+17 := rfl
  have ha₀ : (a : ℤ) = (h : ℤ)+1 := by rfl
  have hc₀ : (c : ℤ) = (h : ℤ)*(a : ℤ)+1 := by rfl
  have hd₀ : (d : ℤ) = (3*(n : ℤ)+9)*(c : ℤ)+(3*(n : ℤ)+9)*(a : ℤ)+-(3*(n : ℤ)+9) := by
    dsimp [d]
    push_cast
    rw [ha₀,h₀]
    ring
  have hd₁ : (d : ℤ) = (3*(n : ℤ)+9)*(c : ℤ)+
      (3*(n : ℤ)+9-1)*(a : ℤ)+(3*(n : ℤ)+9+1-1) := by
    dsimp [d]
    push_cast
    ring
  have hx₀ : (x : ℤ) = (4*(n : ℤ)+11)*(d : ℤ)+
      (1*(n : ℤ)+3)*(c : ℤ)+(1*(n : ℤ)+3)*(a : ℤ)+(5*(n : ℤ)+15) := rfl
  obtain ⟨hgreedy, hbn⟩ := greedy_four h d (3*(n : ℤ)+9) 1
    (by
      have hn : 0 ≤ (n : ℤ) := by positivity
      omega) (by decide) hh hd₁
  have ha : 1 < a := by dsimp [a,h]; omega
  have hc : a < c := by
    have hhpos : 1 ≤ h := by dsimp [h]; omega
    have hle := Nat.mul_le_mul_right a hhpos
    dsimp [c]
    omega
  have hd : c < d := by
    have hle := Nat.mul_le_mul_right c (show 1 ≤ 3*n+9 by omega)
    dsimp [d]
    omega
  have hx : d < x := by
    have hle := Nat.mul_le_mul_right d (show 1 ≤ (4*n+11) by omega)
    dsimp [x]
    omega
  apply greedy_five ha hc hd hx hgreedy hbn
  · rw [hx₀, hd₀, hc₀, ha₀, h₀]
    exact upper_5 (n : ℤ) (by positivity)
  · rw [hx₀, hd₀, hc₀, ha₀, h₀]
    exact interval_5 (n : ℤ) (by positivity)

end A369818

#print axioms A369818.fifth_0
#print axioms A369818.fifth_1
#print axioms A369818.fifth_2
#print axioms A369818.fifth_3
#print axioms A369818.fifth_4
#print axioms A369818.fifth_5
