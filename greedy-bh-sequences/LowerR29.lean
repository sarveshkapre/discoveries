module

public import CoverBudget

@[expose] public section

namespace A369819

set_option maxHeartbeats 5000000 in
theorem box_29_1_0 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (0) ≤ q ∧ q ≤ (20*n + 18))
    (vb : (0) ≤ v ∧ v ≤ (15*n + 14))
    (ub : (0) ≤ u ∧ u ≤ (30*n + 28))
    (jb : (0) ≤ j ∧ j ≤ (30*n + 29))
    : HasCarry (30*n + 29) (30*n + 30) (15*n + 15) (-15*n - 15) (20*n + 19) (5*n + 5) (5*n + 5) (25*n + 25) (16*n + 14) q v u j := by
  by_cases h0 : (q + v + u + j) ≥ (55*n + 55)
  · by_cases h1 : (q + u) ≥ (25*n + 25)
    · by_cases h2 : (q + u + j) ≥ (50*n + 51)
      · by_cases h3 : (q + v + u) ≥ (30*n + 29)
        · by_cases h4 : (v + j) ≤ (44*n + 44)
          · refine ⟨1,0,1,0,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h5 : (q + v + j) ≥ (50*n + 50)
            · by_cases h6 : (v + u + j) ≥ (50*n + 51)
              · by_cases h7 : (q + v + u + j) ≥ (70*n + 69)
                · refine ⟨1,1,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · by_cases h8 : (q) ≤ (14*n + 14)
                  · refine ⟨0,1,0,2,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨1,2,-1,1,?_⟩
                    unfold CarryBudget mass
                    omega
              · refine ⟨1,0,0,1,?_⟩
                unfold CarryBudget mass
                omega
            · refine ⟨0,2,0,2,?_⟩
              unfold CarryBudget mass
              omega
        · by_cases h9 : (q + v) ≤ (14*n + 14)
          · refine ⟨0,0,1,1,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h10 : (v) ≤ (4*n + 3)
            · refine ⟨1,-1,1,0,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h11 : (u + j) ≤ (44*n + 44)
              · refine ⟨1,0,0,0,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,1,0,2,?_⟩
                unfold CarryBudget mass
                omega
      · by_cases h12 : (u + j) ≤ (44*n + 44)
        · by_cases h13 : (j) ≤ (24*n + 24)
          · refine ⟨1,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h14 : (v + u) ≤ (24*n + 24)
            · refine ⟨1,0,0,0,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h15 : (q) ≤ (14*n + 14)
              · by_cases h16 : (v + j) ≥ (30*n + 32)
                · refine ⟨0,1,0,2,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨0,0,1,1,?_⟩
                  unfold CarryBudget mass
                  omega
              · refine ⟨1,2,-1,1,?_⟩
                unfold CarryBudget mass
                omega
        · by_cases h17 : (v + u) ≥ (30*n + 29)
          · by_cases h18 : (q + j) ≤ (29*n + 30)
            · refine ⟨0,1,1,1,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,1,0,2,?_⟩
              unfold CarryBudget mass
              omega
          · by_cases h19 : (q + v) ≤ (14*n + 14)
            · refine ⟨0,0,1,1,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,1,0,2,?_⟩
              unfold CarryBudget mass
              omega
    · by_cases h20 : (v + u + j) ≥ (45*n + 45)
      · by_cases h21 : (q) ≤ (14*n + 14)
        · by_cases h22 : (v + j) ≥ (30*n + 32)
          · refine ⟨0,1,0,2,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h23 : (q + v) ≤ (14*n + 14)
            · refine ⟨0,0,1,1,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h24 : (q + j) ≤ (29*n + 29)
              · by_cases h25 : (q + u + j) ≤ (44*n + 43)
                · refine ⟨0,1,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · by_cases h26 : (v + u) ≥ (30*n + 29)
                  · refine ⟨0,1,1,1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · by_cases h27 : (j) ≤ (24*n + 24)
                    · refine ⟨1,1,0,0,?_⟩
                      unfold CarryBudget mass
                      omega
                    · omega
              · by_cases h28 : (j) ≤ (24*n + 24)
                · refine ⟨1,1,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨1,0,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
        · by_cases h29 : (u) ≤ (4*n + 4)
          · refine ⟨1,1,-1,1,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h30 : (q + v) ≥ (25*n + 25)
            · by_cases h31 : (q + v + j) ≥ (50*n + 49)
              · by_cases h32 : (q + v + u) ≥ (30*n + 30)
                · by_cases h33 : (v) ≥ (5*n + 8)
                  · refine ⟨1,2,-1,1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · omega
                · refine ⟨1,0,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
              · refine ⟨2,0,0,-1,?_⟩
                unfold CarryBudget mass
                omega
            · by_cases h34 : (v + u + j) ≤ (49*n + 49)
              · refine ⟨1,0,0,0,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨2,0,0,-1,?_⟩
                unfold CarryBudget mass
                omega
      · by_cases h35 : (v + u) ≤ (24*n + 24)
        · by_cases h36 : (v + j) ≤ (44*n + 44)
          · by_cases h37 : (u + j) ≤ (44*n + 44)
            · refine ⟨1,0,0,0,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,0,1,1,?_⟩
              unfold CarryBudget mass
              omega
          · refine ⟨1,1,-1,1,?_⟩
            unfold CarryBudget mass
            omega
        · refine ⟨1,1,0,0,?_⟩
          unfold CarryBudget mass
          omega
  · by_cases h38 : (u + j) ≤ (14*n + 15)
    · by_cases h39 : (v + j) ≤ (14*n + 14)
      · by_cases h40 : (v + u + j) ≤ (19*n + 20)
        · by_cases h41 : (j) ≤ (9*n + 9)
          · by_cases h42 : (q + v + u) ≥ (2)
            · refine ⟨1,0,0,-1,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,0,0,0,?_⟩
              unfold CarryBudget mass
              omega
          · by_cases h43 : (q + v + u) ≤ (14*n + 14)
            · refine ⟨0,0,0,1,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h44 : (v + u + j) ≥ (15*n + 16)
              · by_cases h45 : (q) ≤ (14*n + 14)
                · refine ⟨0,1,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨1,0,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
              · by_cases h46 : (q + v + j) ≥ (20*n + 21)
                · by_cases h47 : (q + v + u + j) ≥ (25*n + 26)
                  · refine ⟨1,0,0,0,?_⟩
                    unfold CarryBudget mass
                    omega
                  · by_cases h48 : (q + u + j) ≥ (20*n + 23)
                    · by_cases h49 : (v) ≤ (4*n + 3)
                      · refine ⟨1,-1,1,-1,?_⟩
                        unfold CarryBudget mass
                        omega
                      · refine ⟨1,1,-1,0,?_⟩
                        unfold CarryBudget mass
                        omega
                    · refine ⟨1,1,-1,0,?_⟩
                      unfold CarryBudget mass
                      omega
                · refine ⟨1,-1,1,-1,?_⟩
                  unfold CarryBudget mass
                  omega
        · by_cases h50 : (q) ≤ (14*n + 14)
          · refine ⟨0,1,0,1,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h51 : (q + u) ≥ (25*n + 26)
            · refine ⟨1,0,1,-1,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h52 : (q + j) ≥ (15*n + 16)
              · refine ⟨1,0,0,0,?_⟩
                unfold CarryBudget mass
                omega
              · by_cases h53 : (q + v) ≥ (25*n + 25)
                · refine ⟨1,2,-1,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨2,0,0,-2,?_⟩
                  unfold CarryBudget mass
                  omega
      · by_cases h54 : (q + u + j) ≥ (20*n + 21)
        · by_cases h55 : (q + j) ≥ (15*n + 16)
          · by_cases h56 : (v + u) ≤ (24*n + 24)
            · by_cases h57 : (q + v + u + j) ≥ (25*n + 26)
              · refine ⟨1,0,0,0,?_⟩
                unfold CarryBudget mass
                omega
              · by_cases h58 : (q + v + u) ≤ (14*n + 14)
                · refine ⟨0,0,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · by_cases h59 : (v + u + j) ≥ (15*n + 16)
                  · refine ⟨0,1,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨1,1,-1,0,?_⟩
                    unfold CarryBudget mass
                    omega
            · by_cases h60 : (q + v + u + j) ≥ (40*n + 40)
              · refine ⟨1,1,0,0,?_⟩
                unfold CarryBudget mass
                omega
              · by_cases h61 : (u + j) ≤ (14*n + 14)
                · refine ⟨1,2,-1,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · by_cases h62 : (q) ≤ (14*n + 14)
                  · refine ⟨0,1,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · omega
          · by_cases h63 : (q + v + u + j) ≥ (40*n + 40)
            · refine ⟨1,1,0,0,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h64 : (q) ≤ (14*n + 14)
              · refine ⟨0,1,0,1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨1,2,-1,0,?_⟩
                unfold CarryBudget mass
                omega
        · by_cases h65 : (q) ≤ (14*n + 14)
          · by_cases h66 : (v + u + j) ≥ (15*n + 16)
            · refine ⟨0,1,0,1,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h67 : (q + v) ≥ (10*n + 11)
              · by_cases h68 : (q + v + j) ≥ (20*n + 20)
                · by_cases h69 : (u + j) ≤ (14*n + 14)
                  · refine ⟨1,1,-1,0,?_⟩
                    unfold CarryBudget mass
                    omega
                  · omega
                · by_cases h70 : (q + u + j) ≤ (14*n + 12)
                  · refine ⟨0,2,-1,1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨0,0,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
              · refine ⟨0,0,0,1,?_⟩
                unfold CarryBudget mass
                omega
          · by_cases h71 : (u) ≤ (4*n + 5)
            · refine ⟨1,1,-1,0,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨1,2,-1,0,?_⟩
              unfold CarryBudget mass
              omega
    · by_cases h72 : (v + j) ≤ (14*n + 14)
      · by_cases h73 : (q + v) ≤ (14*n + 14)
        · by_cases h74 : (q + v + j) ≤ (14*n + 15)
          · refine ⟨0,0,1,0,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h75 : (u + j) ≥ (30*n + 31)
            · refine ⟨0,0,1,1,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h76 : (q + u) ≤ (14*n + 14)
              · by_cases h77 : (q + v + u) ≤ (14*n + 14)
                · refine ⟨0,0,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · by_cases h78 : (v + u + j) ≥ (15*n + 16)
                  · refine ⟨0,1,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · by_cases h79 : (q + u + j) ≥ (20*n + 23)
                    · refine ⟨1,-1,1,-1,?_⟩
                      unfold CarryBudget mass
                      omega
                    · omega
              · by_cases h80 : (v + u) ≤ (24*n + 23)
                · by_cases h81 : (v) ≤ (4*n + 3)
                  · by_cases h82 : (q + u + j) ≥ (20*n + 23)
                    · refine ⟨1,-1,1,-1,?_⟩
                      unfold CarryBudget mass
                      omega
                    · refine ⟨0,1,0,1,?_⟩
                      unfold CarryBudget mass
                      omega
                  · by_cases h83 : (q + u) ≤ (29*n + 28)
                    · refine ⟨0,1,0,1,?_⟩
                      unfold CarryBudget mass
                      omega
                    · by_cases h84 : (j) ≤ (9*n + 10)
                      · refine ⟨1,0,1,-1,?_⟩
                        unfold CarryBudget mass
                        omega
                      · refine ⟨1,1,0,0,?_⟩
                        unfold CarryBudget mass
                        omega
                · by_cases h85 : (q + u) ≤ (29*n + 28)
                  · refine ⟨0,1,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · by_cases h86 : (j) ≤ (9*n + 10)
                    · by_cases h87 : (q + v + u) ≥ (30*n + 30)
                      · refine ⟨1,0,1,-1,?_⟩
                        unfold CarryBudget mass
                        omega
                      · omega
                    · refine ⟨1,1,0,0,?_⟩
                      unfold CarryBudget mass
                      omega
        · by_cases h88 : (q + v + u) ≥ (30*n + 30)
          · by_cases h89 : (q + u) ≥ (25*n + 26)
            · by_cases h90 : (j) ≤ (9*n + 10)
              · refine ⟨1,0,1,-1,?_⟩
                unfold CarryBudget mass
                omega
              · by_cases h91 : (v + u + j) ≥ (20*n + 22)
                · by_cases h92 : (q + v + u + j) ≥ (40*n + 40)
                  · refine ⟨1,1,0,0,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨1,0,0,0,?_⟩
                    unfold CarryBudget mass
                    omega
                · refine ⟨1,0,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
            · by_cases h93 : (q) ≤ (14*n + 14)
              · refine ⟨0,1,0,1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨1,0,0,0,?_⟩
                unfold CarryBudget mass
                omega
          · by_cases h94 : (v) ≤ (4*n + 3)
            · refine ⟨1,-1,1,-1,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h95 : (q) ≤ (14*n + 14)
              · refine ⟨0,1,0,1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨1,0,0,0,?_⟩
                unfold CarryBudget mass
                omega
      · by_cases h96 : (v + u) ≤ (24*n + 24)
        · by_cases h97 : (q + j) ≥ (15*n + 16)
          · by_cases h98 : (q + v + u + j) ≥ (25*n + 26)
            · by_cases h99 : (u + j) ≤ (44*n + 44)
              · by_cases h100 : (u) ≤ (19*n + 19)
                · by_cases h101 : (q + v + j) ≥ (20*n + 21)
                  · by_cases h102 : (q + u + j) ≥ (20*n + 21)
                    · by_cases h103 : (v + u + j) ≤ (49*n + 49)
                      · by_cases h104 : (v + j) ≤ (44*n + 44)
                        · by_cases h105 : (q + v + u) ≥ (1)
                          · refine ⟨1,0,0,0,?_⟩
                            unfold CarryBudget mass
                            omega
                          · refine ⟨0,0,0,1,?_⟩
                            unfold CarryBudget mass
                            omega
                        · refine ⟨0,2,-1,2,?_⟩
                          unfold CarryBudget mass
                          omega
                      · refine ⟨0,1,0,2,?_⟩
                        unfold CarryBudget mass
                        omega
                    · refine ⟨0,1,0,1,?_⟩
                      unfold CarryBudget mass
                      omega
                  · refine ⟨0,1,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
                · by_cases h106 : (q + v) ≤ (14*n + 14)
                  · by_cases h107 : (u + j) ≥ (30*n + 31)
                    · refine ⟨0,0,1,1,?_⟩
                      unfold CarryBudget mass
                      omega
                    · by_cases h108 : (q + u) ≤ (29*n + 28)
                      · refine ⟨0,1,0,1,?_⟩
                        unfold CarryBudget mass
                        omega
                      · refine ⟨1,1,0,0,?_⟩
                        unfold CarryBudget mass
                        omega
                  · refine ⟨1,1,0,0,?_⟩
                    unfold CarryBudget mass
                    omega
              · refine ⟨0,0,1,1,?_⟩
                unfold CarryBudget mass
                omega
            · by_cases h109 : (q + v + u) ≤ (14*n + 14)
              · refine ⟨0,0,0,1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,1,0,1,?_⟩
                unfold CarryBudget mass
                omega
          · by_cases h110 : (q) ≤ (14*n + 14)
            · by_cases h111 : (v + u + j) ≥ (15*n + 16)
              · refine ⟨0,1,0,1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,0,0,1,?_⟩
                unfold CarryBudget mass
                omega
            · omega
        · by_cases h112 : (q + v + u + j) ≥ (40*n + 40)
          · by_cases h113 : (u + j) ≤ (44*n + 44)
            · by_cases h114 : (q + v) ≥ (10*n + 10)
              · by_cases h115 : (q + v + u) ≥ (30*n + 30)
                · by_cases h116 : (q + v + j) ≥ (20*n + 20)
                  · by_cases h117 : (j) ≤ (24*n + 24)
                    · refine ⟨1,1,0,0,?_⟩
                      unfold CarryBudget mass
                      omega
                    · by_cases h118 : (v + j) ≥ (30*n + 32)
                      · refine ⟨0,1,0,2,?_⟩
                        unfold CarryBudget mass
                        omega
                      · refine ⟨0,0,1,1,?_⟩
                        unfold CarryBudget mass
                        omega
                  · by_cases h119 : (v + u) ≥ (30*n + 31)
                    · by_cases h120 : (q + j) ≤ (14*n + 13)
                      · refine ⟨0,2,0,1,?_⟩
                        unfold CarryBudget mass
                        omega
                      · refine ⟨0,0,1,1,?_⟩
                        unfold CarryBudget mass
                        omega
                    · by_cases h121 : (q + u) ≤ (29*n + 28)
                      · refine ⟨0,1,0,1,?_⟩
                        unfold CarryBudget mass
                        omega
                      · refine ⟨0,0,1,1,?_⟩
                        unfold CarryBudget mass
                        omega
                · by_cases h122 : (q + u + j) ≤ (44*n + 43)
                  · by_cases h123 : (q + j) ≤ (29*n + 29)
                    · refine ⟨0,1,0,1,?_⟩
                      unfold CarryBudget mass
                      omega
                    · refine ⟨0,1,0,2,?_⟩
                      unfold CarryBudget mass
                      omega
                  · by_cases h124 : (q + v) ≤ (14*n + 14)
                    · refine ⟨0,0,1,1,?_⟩
                      unfold CarryBudget mass
                      omega
                    · refine ⟨0,1,0,2,?_⟩
                      unfold CarryBudget mass
                      omega
              · refine ⟨0,0,1,1,?_⟩
                unfold CarryBudget mass
                omega
            · refine ⟨0,0,1,1,?_⟩
              unfold CarryBudget mass
              omega
          · by_cases h125 : (q) ≤ (14*n + 14)
            · refine ⟨0,1,0,1,?_⟩
              unfold CarryBudget mass
              omega
            · omega

set_option maxHeartbeats 5000000 in
theorem box_29_1_1 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (0) ≤ q ∧ q ≤ (20*n + 18))
    (vb : (0) ≤ v ∧ v ≤ (15*n + 14))
    (ub : (30*n + 29) ≤ u ∧ u ≤ (30*n + 29))
    (jb : (0) ≤ j ∧ j ≤ (0))
    : HasCarry (30*n + 29) (30*n + 30) (15*n + 15) (-15*n - 15) (20*n + 19) (5*n + 5) (5*n + 5) (25*n + 25) (16*n + 14) q v u j := by
  by_cases h0 : (v + j) ≤ (14*n + 14)
  · by_cases h1 : (q + v + u) ≥ (30*n + 30)
    · refine ⟨1,0,1,-1,?_⟩
      unfold CarryBudget mass
      omega
    · refine ⟨0,0,1,0,?_⟩
      unfold CarryBudget mass
      omega
  · by_cases h2 : (q + v + j) ≥ (20*n + 20)
    · refine ⟨1,1,0,0,?_⟩
      unfold CarryBudget mass
      omega
    · refine ⟨0,2,0,1,?_⟩
      unfold CarryBudget mass
      omega

set_option maxHeartbeats 5000000 in
theorem box_29_1_2 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (0) ≤ q ∧ q ≤ (20*n + 18))
    (vb : (15*n + 15) ≤ v ∧ v ≤ (15*n + 15))
    (ub : (0) ≤ u ∧ u ≤ (15*n + 13))
    (jb : (0) ≤ j ∧ j ≤ (30*n + 29))
    : HasCarry (30*n + 29) (30*n + 30) (15*n + 15) (-15*n - 15) (20*n + 19) (5*n + 5) (5*n + 5) (25*n + 25) (16*n + 14) q v u j := by
  by_cases h0 : (q + u + j) ≥ (50*n + 50)
  · by_cases h1 : (v + u + j) ≥ (50*n + 51)
    · by_cases h2 : (q + v + u + j) ≥ (70*n + 69)
      · refine ⟨1,1,0,1,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h3 : (q + v) ≥ (25*n + 25)
        · by_cases h4 : (u + j) ≤ (44*n + 43)
          · refine ⟨1,2,-1,1,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨0,1,0,2,?_⟩
            unfold CarryBudget mass
            omega
        · refine ⟨0,1,0,2,?_⟩
          unfold CarryBudget mass
          omega
    · refine ⟨1,2,-1,1,?_⟩
      unfold CarryBudget mass
      omega
  · by_cases h5 : (q + v + u + j) ≥ (55*n + 54)
    · by_cases h6 : (v + u + j) ≤ (49*n + 49)
      · by_cases h7 : (v + u) ≤ (24*n + 24)
        · by_cases h8 : (v + j) ≤ (44*n + 44)
          · refine ⟨1,0,0,0,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h9 : (u) ≤ (4*n + 4)
            · refine ⟨1,1,-1,1,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h10 : (q) ≤ (14*n + 14)
              · refine ⟨0,1,0,2,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨1,2,-1,1,?_⟩
                unfold CarryBudget mass
                omega
        · by_cases h11 : (j) ≤ (24*n + 24)
          · refine ⟨1,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h12 : (q) ≤ (14*n + 14)
            · refine ⟨0,1,0,2,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨1,2,-1,1,?_⟩
              unfold CarryBudget mass
              omega
      · by_cases h13 : (q) ≤ (14*n + 14)
        · refine ⟨0,1,0,2,?_⟩
          unfold CarryBudget mass
          omega
        · by_cases h14 : (q + v + j) ≥ (50*n + 49)
          · refine ⟨1,2,-1,1,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨1,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
    · by_cases h15 : (q + u) ≤ (14*n + 12)
      · by_cases h16 : (v + j) ≥ (30*n + 32)
        · refine ⟨0,2,-1,2,?_⟩
          unfold CarryBudget mass
          omega
        · by_cases h17 : (u + j) ≥ (1)
          · refine ⟨0,1,0,1,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨0,2,-1,1,?_⟩
            unfold CarryBudget mass
            omega
      · by_cases h18 : (q + j) ≥ (15*n + 16)
        · by_cases h19 : (v + u) ≤ (24*n + 24)
          · by_cases h20 : (q + u + j) ≥ (20*n + 21)
            · by_cases h21 : (v + u + j) ≤ (49*n + 49)
              · refine ⟨1,0,0,0,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,1,0,2,?_⟩
                unfold CarryBudget mass
                omega
            · by_cases h22 : (u) ≤ (4*n + 5)
              · refine ⟨1,1,-1,0,?_⟩
                unfold CarryBudget mass
                omega
              · by_cases h23 : (q) ≤ (14*n + 14)
                · refine ⟨0,1,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨1,2,-1,0,?_⟩
                  unfold CarryBudget mass
                  omega
          · by_cases h24 : (j) ≤ (24*n + 24)
            · by_cases h25 : (q + v + u) ≥ (30*n + 30)
              · by_cases h26 : (q + v + u + j) ≥ (40*n + 40)
                · refine ⟨1,1,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · by_cases h27 : (q) ≤ (14*n + 14)
                  · refine ⟨0,1,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨1,2,-1,0,?_⟩
                    unfold CarryBudget mass
                    omega
              · by_cases h28 : (q + j) ≤ (29*n + 29)
                · refine ⟨0,1,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨0,1,0,2,?_⟩
                  unfold CarryBudget mass
                  omega
            · refine ⟨0,1,0,2,?_⟩
              unfold CarryBudget mass
              omega
        · by_cases h29 : (u + j) ≤ (14*n + 14)
          · by_cases h30 : (u) ≤ (4*n + 5)
            · refine ⟨1,1,-1,0,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h31 : (q) ≤ (14*n + 14)
              · refine ⟨0,1,0,1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨1,2,-1,0,?_⟩
                unfold CarryBudget mass
                omega
          · by_cases h32 : (q) ≤ (14*n + 14)
            · refine ⟨0,1,0,1,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨1,1,0,0,?_⟩
              unfold CarryBudget mass
              omega

set_option maxHeartbeats 5000000 in
theorem box_29_1_3 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (0) ≤ q ∧ q ≤ (20*n + 18))
    (vb : (15*n + 15) ≤ v ∧ v ≤ (15*n + 15))
    (ub : (15*n + 14) ≤ u ∧ u ≤ (15*n + 14))
    (jb : (0) ≤ j ∧ j ≤ (15*n + 14))
    : HasCarry (30*n + 29) (30*n + 30) (15*n + 15) (-15*n - 15) (20*n + 19) (5*n + 5) (5*n + 5) (25*n + 25) (16*n + 14) q v u j := by
  by_cases h0 : (q + v + u + j) ≥ (40*n + 40)
  · by_cases h1 : (q + v + u) ≥ (30*n + 30)
    · refine ⟨1,1,0,0,?_⟩
      unfold CarryBudget mass
      omega
    · refine ⟨0,1,0,1,?_⟩
      unfold CarryBudget mass
      omega
  · refine ⟨0,1,0,1,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem box_29_1_4 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (20*n + 19) ≤ q ∧ q ≤ (20*n + 19))
    (vb : (0) ≤ v ∧ v ≤ (5*n + 4))
    (ub : (0) ≤ u ∧ u ≤ (30*n + 28))
    (jb : (0) ≤ j ∧ j ≤ (30*n + 29))
    : HasCarry (30*n + 29) (30*n + 30) (15*n + 15) (-15*n - 15) (20*n + 19) (5*n + 5) (5*n + 5) (25*n + 25) (16*n + 14) q v u j := by
  by_cases h0 : (v + u + j) ≥ (35*n + 36)
  · by_cases h1 : (u) ≥ (5*n + 6)
    · by_cases h2 : (v + u) ≥ (10*n + 10)
      · refine ⟨1,0,1,0,?_⟩
        unfold CarryBudget mass
        omega
      · refine ⟨1,0,0,0,?_⟩
        unfold CarryBudget mass
        omega
    · refine ⟨1,0,0,0,?_⟩
      unfold CarryBudget mass
      omega
  · by_cases h3 : (v + j) ≤ (14*n + 13)
    · by_cases h4 : (q + u + j) ≥ (40*n + 43)
      · by_cases h5 : (q + u) ≥ (35*n + 37)
        · by_cases h6 : (v + u) ≤ (34*n + 33)
          · refine ⟨2,-1,1,-2,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨1,0,1,-1,?_⟩
            unfold CarryBudget mass
            omega
        · refine ⟨1,0,0,0,?_⟩
          unfold CarryBudget mass
          omega
      · by_cases h7 : (v + u) ≤ (4*n + 5)
        · by_cases h8 : (v + u + j) ≤ (9*n + 10)
          · refine ⟨2,-1,0,-2,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨1,0,0,0,?_⟩
            unfold CarryBudget mass
            omega
        · by_cases h9 : (v + u) ≤ (24*n + 23)
          · by_cases h10 : (v) ≤ (4*n + 3)
            · by_cases h11 : (q + u + j) ≥ (20*n + 23)
              · refine ⟨1,-1,1,-1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨1,0,0,-1,?_⟩
                unfold CarryBudget mass
                omega
            · by_cases h12 : (q + u) ≤ (24*n + 23)
              · refine ⟨1,1,-1,0,?_⟩
                unfold CarryBudget mass
                omega
              · by_cases h13 : (u) ≤ (19*n + 19)
                · refine ⟨1,0,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨1,0,1,-1,?_⟩
                  unfold CarryBudget mass
                  omega
          · refine ⟨1,0,1,-1,?_⟩
            unfold CarryBudget mass
            omega
    · by_cases h14 : (u) ≤ (19*n + 19)
      · refine ⟨1,0,0,0,?_⟩
        unfold CarryBudget mass
        omega
      · refine ⟨1,1,0,0,?_⟩
        unfold CarryBudget mass
        omega

set_option maxHeartbeats 5000000 in
theorem box_29_1_5 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (20*n + 19) ≤ q ∧ q ≤ (20*n + 19))
    (vb : (0) ≤ v ∧ v ≤ (5*n + 4))
    (ub : (30*n + 29) ≤ u ∧ u ≤ (30*n + 29))
    (jb : (0) ≤ j ∧ j ≤ (0))
    : HasCarry (30*n + 29) (30*n + 30) (15*n + 15) (-15*n - 15) (20*n + 19) (5*n + 5) (5*n + 5) (25*n + 25) (16*n + 14) q v u j := by
  refine ⟨1,0,1,-1,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem box_29_1_6 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (20*n + 19) ≤ q ∧ q ≤ (20*n + 19))
    (vb : (5*n + 5) ≤ v ∧ v ≤ (5*n + 5))
    (ub : (0) ≤ u ∧ u ≤ (5*n + 4))
    (jb : (0) ≤ j ∧ j ≤ (30*n + 29))
    : HasCarry (30*n + 29) (30*n + 30) (15*n + 15) (-15*n - 15) (20*n + 19) (5*n + 5) (5*n + 5) (25*n + 25) (16*n + 14) q v u j := by
  by_cases h0 : (u + j) ≥ (2)
  · refine ⟨1,0,0,0,?_⟩
    unfold CarryBudget mass
    omega
  · refine ⟨1,0,0,-1,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem box_29_1_7 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (20*n + 19) ≤ q ∧ q ≤ (20*n + 19))
    (vb : (5*n + 5) ≤ v ∧ v ≤ (5*n + 5))
    (ub : (5*n + 5) ≤ u ∧ u ≤ (5*n + 5))
    (jb : (0) ≤ j ∧ j ≤ (25*n + 24))
    : HasCarry (30*n + 29) (30*n + 30) (15*n + 15) (-15*n - 15) (20*n + 19) (5*n + 5) (5*n + 5) (25*n + 25) (16*n + 14) q v u j := by
  refine ⟨1,0,0,0,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem box_29_0_0 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (0) ≤ q ∧ q ≤ (6*n + 4))
    (vb : (0) ≤ v ∧ v ≤ (15*n + 14))
    (ub : (0) ≤ u ∧ u ≤ (30*n + 28))
    (jb : (0) ≤ j ∧ j ≤ (30*n + 29))
    : HasCarry (30*n + 29) (30*n + 30) (15*n + 15) (-15*n - 15) (20*n + 19) (5*n + 5) (5*n + 5) (25*n + 25) (16*n + 15) q v u j := by
  by_cases h0 : (v + u + j) ≥ (60*n + 60)
  · refine ⟨0,2,0,2,?_⟩
    unfold CarryBudget mass
    omega
  · by_cases h1 : (v + u + j) ≥ (45*n + 45)
    · by_cases h2 : (q + v) ≤ (14*n + 13)
      · refine ⟨0,0,1,1,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h3 : (q + v + u) ≥ (30*n + 30)
        · by_cases h4 : (u + j) ≤ (44*n + 43)
          · by_cases h5 : (j) ≤ (24*n + 23)
            · by_cases h6 : (q + v + j) ≥ (20*n + 20)
              · refine ⟨1,1,0,0,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,1,1,1,?_⟩
                unfold CarryBudget mass
                omega
            · refine ⟨0,1,0,2,?_⟩
              unfold CarryBudget mass
              omega
          · by_cases h7 : (q + u) ≥ (25*n + 25)
            · by_cases h8 : (q + u + j) ≥ (50*n + 51)
              · refine ⟨1,0,1,0,?_⟩
                unfold CarryBudget mass
                omega
              · by_cases h9 : (v + u) ≥ (30*n + 29)
                · by_cases h10 : (q + j) ≤ (29*n + 29)
                  · refine ⟨0,1,1,1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨0,1,0,2,?_⟩
                    unfold CarryBudget mass
                    omega
                · refine ⟨0,1,0,2,?_⟩
                  unfold CarryBudget mass
                  omega
            · refine ⟨0,1,0,2,?_⟩
              unfold CarryBudget mass
              omega
        · by_cases h11 : (v + j) ≥ (30*n + 32)
          · refine ⟨0,1,0,2,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨0,1,0,1,?_⟩
            unfold CarryBudget mass
            omega
    · by_cases h12 : (v + j) ≤ (14*n + 13)
      · by_cases h13 : (u + j) ≤ (14*n + 14)
        · by_cases h14 : (v + u + j) ≤ (19*n + 19)
          · by_cases h15 : (j) ≤ (9*n + 8)
            · by_cases h16 : (q + v + u) ≥ (2)
              · refine ⟨1,0,0,-1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,0,0,0,?_⟩
                unfold CarryBudget mass
                omega
            · by_cases h17 : (q + v + u) ≤ (14*n + 13)
              · refine ⟨0,0,0,1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,1,0,1,?_⟩
                unfold CarryBudget mass
                omega
          · refine ⟨0,1,0,1,?_⟩
            unfold CarryBudget mass
            omega
        · by_cases h18 : (q + v) ≤ (14*n + 13)
          · by_cases h19 : (q + v + j) ≤ (14*n + 14)
            · refine ⟨0,0,1,0,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h20 : (u + j) ≥ (30*n + 31)
              · refine ⟨0,0,1,1,?_⟩
                unfold CarryBudget mass
                omega
              · by_cases h21 : (q + v + u) ≤ (14*n + 13)
                · refine ⟨0,0,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · by_cases h22 : (q + u) ≤ (29*n + 27)
                  · by_cases h23 : (v + u + j) ≥ (15*n + 16)
                    · refine ⟨0,1,0,1,?_⟩
                      unfold CarryBudget mass
                      omega
                    · omega
                  · refine ⟨1,0,1,-1,?_⟩
                    unfold CarryBudget mass
                    omega
          · by_cases h24 : (q + u) ≤ (29*n + 27)
            · refine ⟨0,1,0,1,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,2,0,1,?_⟩
              unfold CarryBudget mass
              omega
      · by_cases h25 : (v + u) ≤ (24*n + 23)
        · by_cases h26 : (q + u + j) ≥ (20*n + 21)
          · by_cases h27 : (q + j) ≥ (15*n + 16)
            · by_cases h28 : (u) ≤ (19*n + 18)
              · by_cases h29 : (q + v + j) ≥ (20*n + 21)
                · by_cases h30 : (q + v + u + j) ≥ (25*n + 26)
                  · by_cases h31 : (u + j) ≤ (44*n + 43)
                    · by_cases h32 : (v + j) ≤ (44*n + 43)
                      · by_cases h33 : (q + v + u) ≥ (1)
                        · refine ⟨1,0,0,0,?_⟩
                          unfold CarryBudget mass
                          omega
                        · refine ⟨0,0,0,1,?_⟩
                          unfold CarryBudget mass
                          omega
                      · refine ⟨0,2,-1,2,?_⟩
                        unfold CarryBudget mass
                        omega
                    · refine ⟨0,0,1,1,?_⟩
                      unfold CarryBudget mass
                      omega
                  · by_cases h34 : (q + v + u) ≤ (14*n + 13)
                    · refine ⟨0,0,0,1,?_⟩
                      unfold CarryBudget mass
                      omega
                    · refine ⟨0,1,0,1,?_⟩
                      unfold CarryBudget mass
                      omega
                · by_cases h35 : (v + u + j) ≥ (15*n + 16)
                  · refine ⟨0,1,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨0,0,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
              · by_cases h36 : (u + j) ≥ (30*n + 31)
                · refine ⟨0,0,1,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨0,1,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
            · refine ⟨0,1,0,1,?_⟩
              unfold CarryBudget mass
              omega
          · by_cases h37 : (v + u + j) ≥ (15*n + 16)
            · by_cases h38 : (v + u) ≥ (1)
              · refine ⟨0,1,0,1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,0,0,1,?_⟩
                unfold CarryBudget mass
                omega
            · by_cases h39 : (q + v) ≥ (10*n + 11)
              · by_cases h40 : (q + v + j) ≥ (20*n + 20)
                · refine ⟨1,1,-1,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · by_cases h41 : (q + u + j) ≤ (14*n + 11)
                  · refine ⟨0,2,-1,1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨0,0,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
              · refine ⟨0,0,0,1,?_⟩
                unfold CarryBudget mass
                omega
        · by_cases h42 : (q + u + j) ≤ (44*n + 42)
          · by_cases h43 : (q + u) ≤ (29*n + 27)
            · refine ⟨0,1,0,1,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h44 : (q + v) ≥ (10*n + 10)
              · by_cases h45 : (q + v + j) ≥ (20*n + 20)
                · refine ⟨1,1,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · by_cases h46 : (v + u) ≥ (30*n + 31)
                  · by_cases h47 : (q + j) ≤ (14*n + 12)
                    · refine ⟨0,2,0,1,?_⟩
                      unfold CarryBudget mass
                      omega
                    · refine ⟨0,0,1,1,?_⟩
                      unfold CarryBudget mass
                      omega
                  · refine ⟨0,0,1,1,?_⟩
                    unfold CarryBudget mass
                    omega
              · refine ⟨0,0,1,1,?_⟩
                unfold CarryBudget mass
                omega
          · refine ⟨0,0,1,1,?_⟩
            unfold CarryBudget mass
            omega

set_option maxHeartbeats 5000000 in
theorem box_29_0_1 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (6*n + 5) ≤ q ∧ q ≤ (6*n + 5))
    (vb : (0) ≤ v ∧ v ≤ (7*n + 6))
    (ub : (0) ≤ u ∧ u ≤ (30*n + 28))
    (jb : (0) ≤ j ∧ j ≤ (30*n + 29))
    : HasCarry (30*n + 29) (30*n + 30) (15*n + 15) (-15*n - 15) (20*n + 19) (5*n + 5) (5*n + 5) (25*n + 25) (16*n + 15) q v u j := by
  by_cases h0 : (u + j) ≥ (30*n + 31)
  · refine ⟨0,0,1,1,?_⟩
    unfold CarryBudget mass
    omega
  · by_cases h1 : (q + v + j) ≤ (14*n + 14)
    · by_cases h2 : (u + j) ≥ (2)
      · by_cases h3 : (u) ≥ (1)
        · refine ⟨0,0,1,0,?_⟩
          unfold CarryBudget mass
          omega
        · refine ⟨0,0,0,0,?_⟩
          unfold CarryBudget mass
          omega
      · refine ⟨0,0,0,0,?_⟩
        unfold CarryBudget mass
        omega
    · by_cases h4 : (q + v + u) ≤ (14*n + 13)
      · refine ⟨0,0,0,1,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h5 : (q + u) ≤ (29*n + 27)
        · by_cases h6 : (q + j) ≤ (29*n + 28)
          · by_cases h7 : (v + u + j) ≥ (15*n + 16)
            · refine ⟨0,1,0,1,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨1,0,0,-1,?_⟩
              unfold CarryBudget mass
              omega
          · refine ⟨1,0,0,0,?_⟩
            unfold CarryBudget mass
            omega
        · refine ⟨1,0,1,-1,?_⟩
          unfold CarryBudget mass
          omega

set_option maxHeartbeats 5000000 in
theorem box_29_0_2 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (6*n + 5) ≤ q ∧ q ≤ (6*n + 5))
    (vb : (7*n + 7) ≤ v ∧ v ≤ (7*n + 7))
    (ub : (0) ≤ u ∧ u ≤ (23*n + 22))
    (jb : (0) ≤ j ∧ j ≤ (30*n + 29))
    : HasCarry (30*n + 29) (30*n + 30) (15*n + 15) (-15*n - 15) (20*n + 19) (5*n + 5) (5*n + 5) (25*n + 25) (16*n + 15) q v u j := by
  by_cases h0 : (u + j) ≥ (30*n + 31)
  · refine ⟨0,0,1,1,?_⟩
    unfold CarryBudget mass
    omega
  · by_cases h1 : (v + u + j) ≥ (15*n + 16)
    · by_cases h2 : (q + j) ≤ (29*n + 28)
      · refine ⟨0,1,0,1,?_⟩
        unfold CarryBudget mass
        omega
      · refine ⟨1,0,0,0,?_⟩
        unfold CarryBudget mass
        omega
    · by_cases h3 : (v + j) ≤ (14*n + 13)
      · refine ⟨1,0,0,-1,?_⟩
        unfold CarryBudget mass
        omega
      · refine ⟨0,0,0,1,?_⟩
        unfold CarryBudget mass
        omega

set_option maxHeartbeats 5000000 in
theorem box_29_0_3 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (6*n + 5) ≤ q ∧ q ≤ (6*n + 5))
    (vb : (7*n + 7) ≤ v ∧ v ≤ (7*n + 7))
    (ub : (23*n + 23) ≤ u ∧ u ≤ (23*n + 23))
    (jb : (0) ≤ j ∧ j ≤ (7*n + 6))
    : HasCarry (30*n + 29) (30*n + 30) (15*n + 15) (-15*n - 15) (20*n + 19) (5*n + 5) (5*n + 5) (25*n + 25) (16*n + 15) q v u j := by
  refine ⟨1,0,1,-1,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem box_29_0_4 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (0) ≤ q ∧ q ≤ (6*n + 4))
    (vb : (0) ≤ v ∧ v ≤ (15*n + 14))
    (ub : (30*n + 29) ≤ u ∧ u ≤ (30*n + 29))
    (jb : (0) ≤ j ∧ j ≤ (0))
    : HasCarry (30*n + 29) (30*n + 30) (15*n + 15) (-15*n - 15) (20*n + 19) (5*n + 5) (5*n + 5) (25*n + 25) (16*n + 15) q v u j := by
  by_cases h0 : (v + j) ≤ (14*n + 13)
  · by_cases h1 : (q + v + u) ≥ (30*n + 30)
    · refine ⟨1,0,1,-1,?_⟩
      unfold CarryBudget mass
      omega
    · refine ⟨0,0,1,0,?_⟩
      unfold CarryBudget mass
      omega
  · refine ⟨0,2,0,1,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem box_29_0_5 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (6*n + 5) ≤ q ∧ q ≤ (6*n + 5))
    (vb : (0) ≤ v ∧ v ≤ (7*n + 6))
    (ub : (30*n + 29) ≤ u ∧ u ≤ (30*n + 29))
    (jb : (0) ≤ j ∧ j ≤ (0))
    : HasCarry (30*n + 29) (30*n + 30) (15*n + 15) (-15*n - 15) (20*n + 19) (5*n + 5) (5*n + 5) (25*n + 25) (16*n + 15) q v u j := by
  refine ⟨0,0,1,0,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem box_29_0_6 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (0) ≤ q ∧ q ≤ (6*n + 4))
    (vb : (15*n + 15) ≤ v ∧ v ≤ (15*n + 15))
    (ub : (0) ≤ u ∧ u ≤ (15*n + 13))
    (jb : (0) ≤ j ∧ j ≤ (30*n + 29))
    : HasCarry (30*n + 29) (30*n + 30) (15*n + 15) (-15*n - 15) (20*n + 19) (5*n + 5) (5*n + 5) (25*n + 25) (16*n + 15) q v u j := by
  by_cases h0 : (u + j) ≥ (30*n + 30)
  · refine ⟨0,1,0,2,?_⟩
    unfold CarryBudget mass
    omega
  · by_cases h1 : (q + j) ≤ (29*n + 28)
    · by_cases h2 : (u + j) ≥ (1)
      · refine ⟨0,1,0,1,?_⟩
        unfold CarryBudget mass
        omega
      · refine ⟨0,2,-1,1,?_⟩
        unfold CarryBudget mass
        omega
    · refine ⟨0,2,-1,2,?_⟩
      unfold CarryBudget mass
      omega

set_option maxHeartbeats 5000000 in
theorem box_29_0_7 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (0) ≤ q ∧ q ≤ (6*n + 4))
    (vb : (15*n + 15) ≤ v ∧ v ≤ (15*n + 15))
    (ub : (15*n + 14) ≤ u ∧ u ≤ (15*n + 14))
    (jb : (0) ≤ j ∧ j ≤ (15*n + 14))
    : HasCarry (30*n + 29) (30*n + 30) (15*n + 15) (-15*n - 15) (20*n + 19) (5*n + 5) (5*n + 5) (25*n + 25) (16*n + 15) q v u j := by
  refine ⟨0,1,0,1,?_⟩
  unfold CarryBudget mass
  omega

end A369819
