module

public import CoverBudget

@[expose] public section

namespace A369819

set_option maxHeartbeats 5000000 in
theorem box_15_1_0 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (0) ≤ q ∧ q ≤ (20*n + 9))
    (vb : (0) ≤ v ∧ v ≤ (15*n + 7))
    (ub : (0) ≤ u ∧ u ≤ (30*n + 14))
    (jb : (0) ≤ j ∧ j ≤ (30*n + 15))
    : HasCarry (30*n + 15) (30*n + 16) (15*n + 8) (-15*n - 8) (20*n + 10) (5*n + 2) (5*n + 3) (25*n + 13) (16*n + 6) q v u j := by
  by_cases h0 : (q + v + u + j) ≥ (55*n + 29)
  · by_cases h1 : (q + u) ≥ (25*n + 14)
    · by_cases h2 : (q + u + j) ≥ (50*n + 28)
      · by_cases h3 : (q + v + u) ≥ (30*n + 15)
        · by_cases h4 : (v + j) ≤ (44*n + 23)
          · refine ⟨1,0,1,0,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h5 : (q + v + j) ≥ (50*n + 26)
            · by_cases h6 : (v + u + j) ≥ (50*n + 27)
              · by_cases h7 : (q + v + u + j) ≥ (70*n + 36)
                · refine ⟨1,1,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · by_cases h8 : (q) ≤ (14*n + 8)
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
        · by_cases h9 : (q + v) ≤ (14*n + 8)
          · refine ⟨0,0,1,1,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h10 : (v) ≤ (4*n + 1)
            · refine ⟨1,-1,1,0,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h11 : (u + j) ≤ (44*n + 24)
              · by_cases h12 : (v + u + j) ≤ (49*n + 26)
                · refine ⟨1,0,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · omega
              · refine ⟨0,1,0,2,?_⟩
                unfold CarryBudget mass
                omega
      · by_cases h13 : (u + j) ≤ (44*n + 24)
        · by_cases h14 : (j) ≤ (24*n + 13)
          · refine ⟨1,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h15 : (v + u) ≤ (24*n + 13)
            · refine ⟨1,0,0,0,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h16 : (q) ≤ (14*n + 8)
              · by_cases h17 : (v + j) ≥ (30*n + 18)
                · refine ⟨0,1,0,2,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨0,0,1,1,?_⟩
                  unfold CarryBudget mass
                  omega
              · refine ⟨1,2,-1,1,?_⟩
                unfold CarryBudget mass
                omega
        · by_cases h18 : (v + u) ≥ (30*n + 15)
          · by_cases h19 : (q + j) ≤ (29*n + 17)
            · refine ⟨0,1,1,1,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,1,0,2,?_⟩
              unfold CarryBudget mass
              omega
          · by_cases h20 : (q + v) ≤ (14*n + 8)
            · refine ⟨0,0,1,1,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,1,0,2,?_⟩
              unfold CarryBudget mass
              omega
    · by_cases h21 : (q + v) ≤ (14*n + 8)
      · refine ⟨0,0,1,1,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h22 : (v + u + j) ≥ (45*n + 24)
        · by_cases h23 : (q) ≤ (14*n + 8)
          · by_cases h24 : (v + j) ≥ (30*n + 18)
            · refine ⟨0,1,0,2,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h25 : (q + j) ≤ (29*n + 16)
              · by_cases h26 : (q + u + j) ≤ (44*n + 23)
                · refine ⟨0,1,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · by_cases h27 : (v + u) ≥ (30*n + 15)
                  · refine ⟨0,1,1,1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · by_cases h28 : (j) ≤ (24*n + 13)
                    · refine ⟨1,1,0,0,?_⟩
                      unfold CarryBudget mass
                      omega
                    · omega
              · by_cases h29 : (j) ≤ (24*n + 13)
                · refine ⟨1,1,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨1,0,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
          · by_cases h30 : (u) ≤ (4*n + 3)
            · refine ⟨1,1,-1,1,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h31 : (q + v) ≥ (25*n + 13)
              · by_cases h32 : (q + v + j) ≥ (50*n + 25)
                · by_cases h33 : (q + v + u) ≥ (30*n + 16)
                  · by_cases h34 : (v) ≥ (5*n + 5)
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
              · by_cases h35 : (v + u + j) ≤ (49*n + 26)
                · refine ⟨1,0,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨2,0,0,-1,?_⟩
                  unfold CarryBudget mass
                  omega
        · by_cases h36 : (v + u) ≤ (24*n + 13)
          · by_cases h37 : (v + j) ≤ (44*n + 23)
            · by_cases h38 : (u + j) ≤ (44*n + 24)
              · refine ⟨1,0,0,0,?_⟩
                unfold CarryBudget mass
                omega
              · omega
            · refine ⟨1,1,-1,1,?_⟩
              unfold CarryBudget mass
              omega
          · refine ⟨1,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
  · by_cases h39 : (u + j) ≤ (14*n + 9)
    · by_cases h40 : (v + j) ≤ (14*n + 7)
      · by_cases h41 : (v + u + j) ≤ (19*n + 11)
        · by_cases h42 : (j) ≤ (9*n + 5)
          · by_cases h43 : (q + v + u) ≥ (2)
            · refine ⟨1,0,0,-1,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,0,0,0,?_⟩
              unfold CarryBudget mass
              omega
          · by_cases h44 : (q + v + u) ≤ (14*n + 8)
            · refine ⟨0,0,0,1,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h45 : (v + u + j) ≥ (15*n + 9)
              · by_cases h46 : (q) ≤ (14*n + 8)
                · refine ⟨0,1,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨1,0,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
              · by_cases h47 : (q + v + j) ≥ (20*n + 11)
                · by_cases h48 : (q + v + u + j) ≥ (25*n + 14)
                  · refine ⟨1,0,0,0,?_⟩
                    unfold CarryBudget mass
                    omega
                  · by_cases h49 : (q + u + j) ≥ (20*n + 14)
                    · by_cases h50 : (v) ≤ (4*n + 1)
                      · by_cases h51 : (q + u) ≥ (10*n + 8)
                        · refine ⟨1,-1,1,-1,?_⟩
                          unfold CarryBudget mass
                          omega
                        · omega
                      · refine ⟨1,1,-1,0,?_⟩
                        unfold CarryBudget mass
                        omega
                    · refine ⟨1,1,-1,0,?_⟩
                      unfold CarryBudget mass
                      omega
                · refine ⟨1,-1,1,-1,?_⟩
                  unfold CarryBudget mass
                  omega
        · by_cases h52 : (q) ≤ (14*n + 8)
          · by_cases h53 : (q + u) ≤ (29*n + 15)
            · refine ⟨0,1,0,1,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨1,0,1,-1,?_⟩
              unfold CarryBudget mass
              omega
          · by_cases h54 : (q + u) ≥ (25*n + 15)
            · refine ⟨1,0,1,-1,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h55 : (q + j) ≥ (15*n + 9)
              · refine ⟨1,0,0,0,?_⟩
                unfold CarryBudget mass
                omega
              · by_cases h56 : (q + v) ≥ (25*n + 13)
                · refine ⟨1,2,-1,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨2,0,0,-2,?_⟩
                  unfold CarryBudget mass
                  omega
      · by_cases h57 : (q + u + j) ≥ (20*n + 12)
        · by_cases h58 : (q + j) ≥ (15*n + 9)
          · by_cases h59 : (v + u) ≤ (24*n + 13)
            · by_cases h60 : (q + v + u + j) ≥ (25*n + 14)
              · refine ⟨1,0,0,0,?_⟩
                unfold CarryBudget mass
                omega
              · by_cases h61 : (q + v + u) ≤ (14*n + 8)
                · refine ⟨0,0,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · by_cases h62 : (v + u + j) ≥ (15*n + 9)
                  · refine ⟨0,1,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨1,1,-1,0,?_⟩
                    unfold CarryBudget mass
                    omega
            · by_cases h63 : (q + v + u + j) ≥ (40*n + 21)
              · refine ⟨1,1,0,0,?_⟩
                unfold CarryBudget mass
                omega
              · by_cases h64 : (u + j) ≤ (14*n + 8)
                · refine ⟨1,2,-1,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · by_cases h65 : (q) ≤ (14*n + 8)
                  · refine ⟨0,1,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · omega
          · by_cases h66 : (q + v + u + j) ≥ (40*n + 21)
            · refine ⟨1,1,0,0,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h67 : (q) ≤ (14*n + 8)
              · refine ⟨0,1,0,1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨1,2,-1,0,?_⟩
                unfold CarryBudget mass
                omega
        · by_cases h68 : (q) ≤ (14*n + 8)
          · by_cases h69 : (v + u + j) ≥ (15*n + 9)
            · refine ⟨0,1,0,1,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h70 : (q + v) ≥ (10*n + 6)
              · by_cases h71 : (q + v + j) ≥ (20*n + 10)
                · by_cases h72 : (u + j) ≤ (14*n + 8)
                  · refine ⟨1,1,-1,0,?_⟩
                    unfold CarryBudget mass
                    omega
                  · omega
                · by_cases h73 : (q + u + j) ≤ (14*n + 6)
                  · refine ⟨0,2,-1,1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨0,0,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
              · refine ⟨0,0,0,1,?_⟩
                unfold CarryBudget mass
                omega
          · by_cases h74 : (u) ≤ (4*n + 4)
            · refine ⟨1,1,-1,0,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h75 : (q + v) ≥ (25*n + 13)
              · refine ⟨1,2,-1,0,?_⟩
                unfold CarryBudget mass
                omega
              · omega
    · by_cases h76 : (v + j) ≤ (14*n + 7)
      · by_cases h77 : (q + v) ≤ (14*n + 8)
        · by_cases h78 : (q + v + j) ≤ (14*n + 9)
          · refine ⟨0,0,1,0,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h79 : (u + j) ≥ (30*n + 17)
            · refine ⟨0,0,1,1,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h80 : (q + u) ≤ (14*n + 8)
              · by_cases h81 : (q + v + u) ≤ (14*n + 8)
                · refine ⟨0,0,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · by_cases h82 : (v + u + j) ≥ (15*n + 9)
                  · by_cases h83 : (q + v + u + j) ≥ (15*n + 8)
                    · refine ⟨0,1,0,1,?_⟩
                      unfold CarryBudget mass
                      omega
                    · omega
                  · by_cases h84 : (q + u + j) ≥ (20*n + 14)
                    · refine ⟨1,-1,1,-1,?_⟩
                      unfold CarryBudget mass
                      omega
                    · omega
              · by_cases h85 : (v + u) ≤ (24*n + 12)
                · by_cases h86 : (v) ≤ (4*n + 1)
                  · by_cases h87 : (q + u + j) ≥ (20*n + 14)
                    · refine ⟨1,-1,1,-1,?_⟩
                      unfold CarryBudget mass
                      omega
                    · refine ⟨0,1,0,1,?_⟩
                      unfold CarryBudget mass
                      omega
                  · by_cases h88 : (q + u) ≤ (29*n + 15)
                    · refine ⟨0,1,0,1,?_⟩
                      unfold CarryBudget mass
                      omega
                    · by_cases h89 : (j) ≤ (9*n + 6)
                      · refine ⟨1,0,1,-1,?_⟩
                        unfold CarryBudget mass
                        omega
                      · refine ⟨1,1,0,0,?_⟩
                        unfold CarryBudget mass
                        omega
                · by_cases h90 : (q + u) ≤ (29*n + 15)
                  · refine ⟨0,1,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · by_cases h91 : (j) ≤ (9*n + 6)
                    · by_cases h92 : (q + v + u) ≥ (30*n + 16)
                      · refine ⟨1,0,1,-1,?_⟩
                        unfold CarryBudget mass
                        omega
                      · omega
                    · refine ⟨1,1,0,0,?_⟩
                      unfold CarryBudget mass
                      omega
        · by_cases h93 : (q + v + u) ≥ (30*n + 16)
          · by_cases h94 : (q + u) ≥ (25*n + 15)
            · by_cases h95 : (j) ≤ (9*n + 6)
              · refine ⟨1,0,1,-1,?_⟩
                unfold CarryBudget mass
                omega
              · by_cases h96 : (v + u + j) ≥ (20*n + 12)
                · by_cases h97 : (q + v + u + j) ≥ (40*n + 21)
                  · refine ⟨1,1,0,0,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨1,0,0,0,?_⟩
                    unfold CarryBudget mass
                    omega
                · refine ⟨1,0,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
            · by_cases h98 : (q) ≤ (14*n + 8)
              · refine ⟨0,1,0,1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨1,0,0,0,?_⟩
                unfold CarryBudget mass
                omega
          · by_cases h99 : (v) ≤ (4*n + 1)
            · refine ⟨1,-1,1,-1,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h100 : (q) ≤ (14*n + 8)
              · refine ⟨0,1,0,1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨1,0,0,0,?_⟩
                unfold CarryBudget mass
                omega
      · by_cases h101 : (v + u) ≤ (24*n + 13)
        · by_cases h102 : (q + j) ≥ (15*n + 9)
          · by_cases h103 : (q + v + u + j) ≥ (25*n + 14)
            · by_cases h104 : (u + j) ≤ (44*n + 24)
              · by_cases h105 : (q + u + j) ≥ (20*n + 12)
                · by_cases h106 : (u) ≤ (19*n + 11)
                  · by_cases h107 : (q + v + j) ≥ (20*n + 11)
                    · by_cases h108 : (v + u + j) ≤ (49*n + 26)
                      · by_cases h109 : (v + j) ≤ (44*n + 23)
                        · by_cases h110 : (q + v + u) ≥ (1)
                          · refine ⟨1,0,0,0,?_⟩
                            unfold CarryBudget mass
                            omega
                          · refine ⟨0,0,0,1,?_⟩
                            unfold CarryBudget mass
                            omega
                        · refine ⟨0,2,-1,2,?_⟩
                          unfold CarryBudget mass
                          omega
                      · by_cases h111 : (v + j) ≥ (30*n + 18)
                        · refine ⟨0,1,0,2,?_⟩
                          unfold CarryBudget mass
                          omega
                        · refine ⟨0,0,1,1,?_⟩
                          unfold CarryBudget mass
                          omega
                    · refine ⟨0,1,0,1,?_⟩
                      unfold CarryBudget mass
                      omega
                  · by_cases h112 : (q + v) ≤ (14*n + 8)
                    · by_cases h113 : (u + j) ≥ (30*n + 17)
                      · refine ⟨0,0,1,1,?_⟩
                        unfold CarryBudget mass
                        omega
                      · by_cases h114 : (q + u) ≤ (29*n + 15)
                        · refine ⟨0,1,0,1,?_⟩
                          unfold CarryBudget mass
                          omega
                        · by_cases h115 : (q + v) ≥ (10*n + 5)
                          · refine ⟨1,1,0,0,?_⟩
                            unfold CarryBudget mass
                            omega
                          · omega
                    · refine ⟨1,1,0,0,?_⟩
                      unfold CarryBudget mass
                      omega
                · refine ⟨0,1,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
              · refine ⟨0,0,1,1,?_⟩
                unfold CarryBudget mass
                omega
            · by_cases h116 : (q + v + u) ≤ (14*n + 8)
              · refine ⟨0,0,0,1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,1,0,1,?_⟩
                unfold CarryBudget mass
                omega
          · by_cases h117 : (q) ≤ (14*n + 8)
            · by_cases h118 : (v + u + j) ≥ (15*n + 9)
              · refine ⟨0,1,0,1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,0,0,1,?_⟩
                unfold CarryBudget mass
                omega
            · omega
        · by_cases h119 : (q + v + u + j) ≥ (40*n + 21)
          · by_cases h120 : (u + j) ≤ (44*n + 24)
            · by_cases h121 : (q + v) ≥ (10*n + 5)
              · by_cases h122 : (q + v + u) ≥ (30*n + 16)
                · by_cases h123 : (q + v + j) ≥ (20*n + 10)
                  · by_cases h124 : (j) ≤ (24*n + 13)
                    · refine ⟨1,1,0,0,?_⟩
                      unfold CarryBudget mass
                      omega
                    · by_cases h125 : (v + j) ≥ (30*n + 18)
                      · refine ⟨0,1,0,2,?_⟩
                        unfold CarryBudget mass
                        omega
                      · refine ⟨0,0,1,1,?_⟩
                        unfold CarryBudget mass
                        omega
                  · by_cases h126 : (v + u) ≥ (30*n + 17)
                    · by_cases h127 : (q + j) ≤ (14*n + 7)
                      · refine ⟨0,2,0,1,?_⟩
                        unfold CarryBudget mass
                        omega
                      · refine ⟨0,0,1,1,?_⟩
                        unfold CarryBudget mass
                        omega
                    · by_cases h128 : (q + u) ≤ (29*n + 15)
                      · refine ⟨0,1,0,1,?_⟩
                        unfold CarryBudget mass
                        omega
                      · refine ⟨0,0,1,1,?_⟩
                        unfold CarryBudget mass
                        omega
                · by_cases h129 : (q + u + j) ≤ (44*n + 23)
                  · by_cases h130 : (q + j) ≤ (29*n + 16)
                    · refine ⟨0,1,0,1,?_⟩
                      unfold CarryBudget mass
                      omega
                    · refine ⟨0,1,0,2,?_⟩
                      unfold CarryBudget mass
                      omega
                  · by_cases h131 : (q + v) ≤ (14*n + 8)
                    · refine ⟨0,0,1,1,?_⟩
                      unfold CarryBudget mass
                      omega
                    · by_cases h132 : (v + j) ≥ (30*n + 18)
                      · refine ⟨0,1,0,2,?_⟩
                        unfold CarryBudget mass
                        omega
                      · omega
              · refine ⟨0,0,1,1,?_⟩
                unfold CarryBudget mass
                omega
            · refine ⟨0,0,1,1,?_⟩
              unfold CarryBudget mass
              omega
          · by_cases h133 : (q) ≤ (14*n + 8)
            · refine ⟨0,1,0,1,?_⟩
              unfold CarryBudget mass
              omega
            · omega

set_option maxHeartbeats 5000000 in
theorem box_15_1_1 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (0) ≤ q ∧ q ≤ (20*n + 9))
    (vb : (0) ≤ v ∧ v ≤ (15*n + 7))
    (ub : (30*n + 15) ≤ u ∧ u ≤ (30*n + 15))
    (jb : (0) ≤ j ∧ j ≤ (0))
    : HasCarry (30*n + 15) (30*n + 16) (15*n + 8) (-15*n - 8) (20*n + 10) (5*n + 2) (5*n + 3) (25*n + 13) (16*n + 6) q v u j := by
  by_cases h0 : (v + j) ≤ (14*n + 7)
  · by_cases h1 : (q + v + u) ≥ (30*n + 16)
    · refine ⟨1,0,1,-1,?_⟩
      unfold CarryBudget mass
      omega
    · refine ⟨0,0,1,0,?_⟩
      unfold CarryBudget mass
      omega
  · by_cases h2 : (q + v + j) ≥ (20*n + 10)
    · refine ⟨1,1,0,0,?_⟩
      unfold CarryBudget mass
      omega
    · refine ⟨0,2,0,1,?_⟩
      unfold CarryBudget mass
      omega

set_option maxHeartbeats 5000000 in
theorem box_15_1_2 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (0) ≤ q ∧ q ≤ (20*n + 9))
    (vb : (15*n + 8) ≤ v ∧ v ≤ (15*n + 8))
    (ub : (0) ≤ u ∧ u ≤ (15*n + 6))
    (jb : (0) ≤ j ∧ j ≤ (30*n + 15))
    : HasCarry (30*n + 15) (30*n + 16) (15*n + 8) (-15*n - 8) (20*n + 10) (5*n + 2) (5*n + 3) (25*n + 13) (16*n + 6) q v u j := by
  by_cases h0 : (q + u + j) ≥ (50*n + 27)
  · by_cases h1 : (v + u + j) ≥ (50*n + 27)
    · by_cases h2 : (q + v + u + j) ≥ (70*n + 36)
      · refine ⟨1,1,0,1,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h3 : (q + v) ≥ (25*n + 13)
        · by_cases h4 : (u + j) ≤ (44*n + 23)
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
  · by_cases h5 : (q + v + u + j) ≥ (55*n + 28)
    · by_cases h6 : (v + u + j) ≤ (49*n + 26)
      · by_cases h7 : (v + u) ≤ (24*n + 13)
        · by_cases h8 : (v + j) ≤ (44*n + 23)
          · refine ⟨1,0,0,0,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h9 : (u) ≤ (4*n + 3)
            · refine ⟨1,1,-1,1,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h10 : (q) ≤ (14*n + 8)
              · refine ⟨0,1,0,2,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨1,2,-1,1,?_⟩
                unfold CarryBudget mass
                omega
        · by_cases h11 : (j) ≤ (24*n + 13)
          · refine ⟨1,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h12 : (q) ≤ (14*n + 8)
            · refine ⟨0,1,0,2,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨1,2,-1,1,?_⟩
              unfold CarryBudget mass
              omega
      · by_cases h13 : (q) ≤ (14*n + 8)
        · refine ⟨0,1,0,2,?_⟩
          unfold CarryBudget mass
          omega
        · by_cases h14 : (q + v + j) ≥ (50*n + 25)
          · refine ⟨1,2,-1,1,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨1,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
    · by_cases h15 : (q + u) ≤ (14*n + 6)
      · by_cases h16 : (v + j) ≥ (30*n + 18)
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
      · by_cases h18 : (q + j) ≥ (15*n + 9)
        · by_cases h19 : (v + u) ≤ (24*n + 13)
          · by_cases h20 : (q + u + j) ≥ (20*n + 12)
            · by_cases h21 : (v + u + j) ≤ (49*n + 26)
              · refine ⟨1,0,0,0,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,1,0,2,?_⟩
                unfold CarryBudget mass
                omega
            · by_cases h22 : (u) ≤ (4*n + 4)
              · refine ⟨1,1,-1,0,?_⟩
                unfold CarryBudget mass
                omega
              · by_cases h23 : (q) ≤ (14*n + 8)
                · refine ⟨0,1,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨1,2,-1,0,?_⟩
                  unfold CarryBudget mass
                  omega
          · by_cases h24 : (j) ≤ (24*n + 13)
            · by_cases h25 : (q + v + u) ≥ (30*n + 16)
              · by_cases h26 : (q + v + u + j) ≥ (40*n + 21)
                · refine ⟨1,1,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · by_cases h27 : (q) ≤ (14*n + 8)
                  · refine ⟨0,1,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨1,2,-1,0,?_⟩
                    unfold CarryBudget mass
                    omega
              · by_cases h28 : (q + j) ≤ (29*n + 16)
                · by_cases h29 : (q + v + j) ≤ (44*n + 24)
                  · refine ⟨0,1,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · omega
                · refine ⟨0,1,0,2,?_⟩
                  unfold CarryBudget mass
                  omega
            · refine ⟨0,1,0,2,?_⟩
              unfold CarryBudget mass
              omega
        · by_cases h30 : (u + j) ≤ (14*n + 8)
          · by_cases h31 : (q + v) ≥ (25*n + 13)
            · by_cases h32 : (q + v + u) ≥ (30*n + 17)
              · refine ⟨1,2,-1,0,?_⟩
                unfold CarryBudget mass
                omega
              · by_cases h33 : (u) ≤ (4*n + 4)
                · refine ⟨1,1,-1,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨0,1,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
            · refine ⟨0,1,0,1,?_⟩
              unfold CarryBudget mass
              omega
          · by_cases h34 : (q) ≤ (14*n + 8)
            · refine ⟨0,1,0,1,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨1,1,0,0,?_⟩
              unfold CarryBudget mass
              omega

set_option maxHeartbeats 5000000 in
theorem box_15_1_3 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (0) ≤ q ∧ q ≤ (20*n + 9))
    (vb : (15*n + 8) ≤ v ∧ v ≤ (15*n + 8))
    (ub : (15*n + 7) ≤ u ∧ u ≤ (15*n + 7))
    (jb : (0) ≤ j ∧ j ≤ (15*n + 7))
    : HasCarry (30*n + 15) (30*n + 16) (15*n + 8) (-15*n - 8) (20*n + 10) (5*n + 2) (5*n + 3) (25*n + 13) (16*n + 6) q v u j := by
  by_cases h0 : (q + v + u + j) ≥ (40*n + 21)
  · by_cases h1 : (q + v + u) ≥ (30*n + 16)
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
theorem box_15_1_4 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (20*n + 10) ≤ q ∧ q ≤ (20*n + 10))
    (vb : (0) ≤ v ∧ v ≤ (5*n + 1))
    (ub : (0) ≤ u ∧ u ≤ (30*n + 14))
    (jb : (0) ≤ j ∧ j ≤ (30*n + 15))
    : HasCarry (30*n + 15) (30*n + 16) (15*n + 8) (-15*n - 8) (20*n + 10) (5*n + 2) (5*n + 3) (25*n + 13) (16*n + 6) q v u j := by
  by_cases h0 : (v + u + j) ≥ (35*n + 19)
  · by_cases h1 : (u) ≥ (5*n + 4)
    · by_cases h2 : (v + u) ≥ (10*n + 5)
      · refine ⟨1,0,1,0,?_⟩
        unfold CarryBudget mass
        omega
      · refine ⟨1,0,0,0,?_⟩
        unfold CarryBudget mass
        omega
    · refine ⟨1,0,0,0,?_⟩
      unfold CarryBudget mass
      omega
  · by_cases h3 : (v + u + j) ≥ (20*n + 12)
    · by_cases h4 : (v + u) ≥ (10*n + 7)
      · by_cases h5 : (q + j) ≤ (44*n + 22)
        · by_cases h6 : (v + j) ≥ (1)
          · refine ⟨1,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨1,0,1,-1,?_⟩
            unfold CarryBudget mass
            omega
        · refine ⟨1,0,0,0,?_⟩
          unfold CarryBudget mass
          omega
      · refine ⟨1,0,0,0,?_⟩
        unfold CarryBudget mass
        omega
    · by_cases h7 : (q + u) ≤ (24*n + 13)
      · by_cases h8 : (q + u + j) ≤ (34*n + 17)
        · by_cases h9 : (v + j) ≥ (1)
          · refine ⟨1,1,-1,0,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨1,0,0,-1,?_⟩
            unfold CarryBudget mass
            omega
        · refine ⟨1,0,0,0,?_⟩
          unfold CarryBudget mass
          omega
      · by_cases h10 : (v + j) ≤ (14*n + 7)
        · by_cases h11 : (v) ≤ (4*n + 1)
          · refine ⟨1,-1,1,-1,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨1,0,0,0,?_⟩
            unfold CarryBudget mass
            omega
        · refine ⟨1,0,0,0,?_⟩
          unfold CarryBudget mass
          omega

set_option maxHeartbeats 5000000 in
theorem box_15_1_5 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (20*n + 10) ≤ q ∧ q ≤ (20*n + 10))
    (vb : (0) ≤ v ∧ v ≤ (5*n + 1))
    (ub : (30*n + 15) ≤ u ∧ u ≤ (30*n + 15))
    (jb : (0) ≤ j ∧ j ≤ (0))
    : HasCarry (30*n + 15) (30*n + 16) (15*n + 8) (-15*n - 8) (20*n + 10) (5*n + 2) (5*n + 3) (25*n + 13) (16*n + 6) q v u j := by
  refine ⟨1,0,1,-1,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem box_15_1_6 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (20*n + 10) ≤ q ∧ q ≤ (20*n + 10))
    (vb : (5*n + 2) ≤ v ∧ v ≤ (5*n + 2))
    (ub : (0) ≤ u ∧ u ≤ (5*n + 2))
    (jb : (0) ≤ j ∧ j ≤ (30*n + 15))
    : HasCarry (30*n + 15) (30*n + 16) (15*n + 8) (-15*n - 8) (20*n + 10) (5*n + 2) (5*n + 3) (25*n + 13) (16*n + 6) q v u j := by
  by_cases h0 : (u + j) ≥ (2)
  · refine ⟨1,0,0,0,?_⟩
    unfold CarryBudget mass
    omega
  · refine ⟨1,0,0,-1,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem box_15_1_7 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (20*n + 10) ≤ q ∧ q ≤ (20*n + 10))
    (vb : (5*n + 2) ≤ v ∧ v ≤ (5*n + 2))
    (ub : (5*n + 3) ≤ u ∧ u ≤ (5*n + 3))
    (jb : (0) ≤ j ∧ j ≤ (25*n + 12))
    : HasCarry (30*n + 15) (30*n + 16) (15*n + 8) (-15*n - 8) (20*n + 10) (5*n + 2) (5*n + 3) (25*n + 13) (16*n + 6) q v u j := by
  refine ⟨1,0,0,0,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem box_15_0_0 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (0) ≤ q ∧ q ≤ (8*n + 3))
    (vb : (0) ≤ v ∧ v ≤ (15*n + 7))
    (ub : (0) ≤ u ∧ u ≤ (30*n + 14))
    (jb : (0) ≤ j ∧ j ≤ (30*n + 15))
    : HasCarry (30*n + 15) (30*n + 16) (15*n + 8) (-15*n - 8) (20*n + 10) (5*n + 2) (5*n + 3) (25*n + 13) (16*n + 7) q v u j := by
  by_cases h0 : (v + u + j) ≥ (60*n + 32)
  · refine ⟨0,2,0,2,?_⟩
    unfold CarryBudget mass
    omega
  · by_cases h1 : (v + u + j) ≥ (45*n + 24)
    · by_cases h2 : (q + v) ≤ (14*n + 7)
      · refine ⟨0,0,1,1,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h3 : (q + v + u) ≥ (30*n + 16)
        · by_cases h4 : (u + j) ≤ (44*n + 23)
          · by_cases h5 : (j) ≤ (24*n + 12)
            · by_cases h6 : (q + v + j) ≥ (20*n + 10)
              · refine ⟨1,1,0,0,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,1,1,1,?_⟩
                unfold CarryBudget mass
                omega
            · refine ⟨0,1,0,2,?_⟩
              unfold CarryBudget mass
              omega
          · by_cases h7 : (q + u) ≥ (25*n + 14)
            · by_cases h8 : (q + u + j) ≥ (50*n + 28)
              · refine ⟨1,0,1,0,?_⟩
                unfold CarryBudget mass
                omega
              · by_cases h9 : (v + u) ≥ (30*n + 15)
                · by_cases h10 : (q + j) ≤ (29*n + 16)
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
        · by_cases h11 : (v + j) ≥ (30*n + 18)
          · refine ⟨0,1,0,2,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h12 : (v + u) ≤ (24*n + 12)
            · refine ⟨1,0,0,0,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,1,0,1,?_⟩
              unfold CarryBudget mass
              omega
    · by_cases h13 : (v + j) ≤ (14*n + 6)
      · by_cases h14 : (u + j) ≤ (14*n + 8)
        · by_cases h15 : (v + u + j) ≤ (19*n + 10)
          · by_cases h16 : (j) ≤ (9*n + 4)
            · by_cases h17 : (q + v + u) ≥ (2)
              · refine ⟨1,0,0,-1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,0,0,0,?_⟩
                unfold CarryBudget mass
                omega
            · by_cases h18 : (q + v + u) ≤ (14*n + 7)
              · refine ⟨0,0,0,1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,1,0,1,?_⟩
                unfold CarryBudget mass
                omega
          · refine ⟨0,1,0,1,?_⟩
            unfold CarryBudget mass
            omega
        · by_cases h19 : (q + v) ≤ (14*n + 7)
          · by_cases h20 : (q + v + j) ≤ (14*n + 8)
            · refine ⟨0,0,1,0,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h21 : (u + j) ≥ (30*n + 17)
              · refine ⟨0,0,1,1,?_⟩
                unfold CarryBudget mass
                omega
              · by_cases h22 : (q + v + u) ≤ (14*n + 7)
                · refine ⟨0,0,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · by_cases h23 : (q + u) ≤ (29*n + 14)
                  · by_cases h24 : (v + u + j) ≥ (15*n + 9)
                    · refine ⟨0,1,0,1,?_⟩
                      unfold CarryBudget mass
                      omega
                    · by_cases h25 : (q + u + j) ≥ (20*n + 14)
                      · refine ⟨1,-1,1,-1,?_⟩
                        unfold CarryBudget mass
                        omega
                      · omega
                  · by_cases h26 : (q + v + u) ≥ (30*n + 16)
                    · refine ⟨1,0,1,-1,?_⟩
                      unfold CarryBudget mass
                      omega
                    · by_cases h27 : (v + u) ≤ (24*n + 11)
                      · refine ⟨1,-1,1,-1,?_⟩
                        unfold CarryBudget mass
                        omega
                      · omega
          · by_cases h28 : (q + u) ≥ (25*n + 15)
            · refine ⟨1,0,1,-1,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,1,0,1,?_⟩
              unfold CarryBudget mass
              omega
      · by_cases h29 : (v + u) ≤ (24*n + 12)
        · by_cases h30 : (q + u + j) ≥ (20*n + 12)
          · by_cases h31 : (q + j) ≥ (15*n + 9)
            · by_cases h32 : (u) ≤ (19*n + 10)
              · by_cases h33 : (q + v + j) ≥ (20*n + 11)
                · by_cases h34 : (q + v + u + j) ≥ (25*n + 14)
                  · by_cases h35 : (v + j) ≤ (44*n + 22)
                    · by_cases h36 : (u + j) ≤ (44*n + 23)
                      · by_cases h37 : (q + v + u) ≥ (1)
                        · refine ⟨1,0,0,0,?_⟩
                          unfold CarryBudget mass
                          omega
                        · refine ⟨0,0,0,1,?_⟩
                          unfold CarryBudget mass
                          omega
                      · refine ⟨0,0,1,1,?_⟩
                        unfold CarryBudget mass
                        omega
                    · refine ⟨0,2,-1,2,?_⟩
                      unfold CarryBudget mass
                      omega
                  · by_cases h38 : (q + v + u) ≤ (14*n + 7)
                    · refine ⟨0,0,0,1,?_⟩
                      unfold CarryBudget mass
                      omega
                    · refine ⟨0,1,0,1,?_⟩
                      unfold CarryBudget mass
                      omega
                · by_cases h39 : (v + u + j) ≥ (15*n + 9)
                  · refine ⟨0,1,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨0,0,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
              · by_cases h40 : (u + j) ≥ (30*n + 17)
                · refine ⟨0,0,1,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨0,1,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
            · refine ⟨0,1,0,1,?_⟩
              unfold CarryBudget mass
              omega
          · by_cases h41 : (v + u + j) ≥ (15*n + 9)
            · by_cases h42 : (v + u) ≥ (1)
              · refine ⟨0,1,0,1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,0,0,1,?_⟩
                unfold CarryBudget mass
                omega
            · by_cases h43 : (q + v) ≥ (10*n + 6)
              · by_cases h44 : (q + v + j) ≥ (20*n + 10)
                · refine ⟨1,1,-1,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · by_cases h45 : (q + u + j) ≤ (14*n + 5)
                  · refine ⟨0,2,-1,1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨0,0,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
              · refine ⟨0,0,0,1,?_⟩
                unfold CarryBudget mass
                omega
        · by_cases h46 : (q + u + j) ≤ (44*n + 22)
          · by_cases h47 : (q + u) ≤ (29*n + 14)
            · refine ⟨0,1,0,1,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h48 : (q + v) ≥ (10*n + 5)
              · by_cases h49 : (q + v + j) ≥ (20*n + 10)
                · refine ⟨1,1,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · by_cases h50 : (v + u) ≥ (30*n + 17)
                  · by_cases h51 : (q + j) ≤ (14*n + 6)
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
          · by_cases h52 : (q + v) ≤ (14*n + 7)
            · refine ⟨0,0,1,1,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h53 : (q + v + u) ≥ (30*n + 16)
              · refine ⟨1,1,0,0,?_⟩
                unfold CarryBudget mass
                omega
              · omega

set_option maxHeartbeats 5000000 in
theorem box_15_0_1 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (8*n + 4) ≤ q ∧ q ≤ (8*n + 4))
    (vb : (0) ≤ v ∧ v ≤ (6*n + 3))
    (ub : (0) ≤ u ∧ u ≤ (30*n + 14))
    (jb : (0) ≤ j ∧ j ≤ (30*n + 15))
    : HasCarry (30*n + 15) (30*n + 16) (15*n + 8) (-15*n - 8) (20*n + 10) (5*n + 2) (5*n + 3) (25*n + 13) (16*n + 7) q v u j := by
  by_cases h0 : (u + j) ≥ (30*n + 17)
  · refine ⟨0,0,1,1,?_⟩
    unfold CarryBudget mass
    omega
  · by_cases h1 : (q + v + j) ≤ (14*n + 8)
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
    · by_cases h4 : (q + v + u) ≤ (14*n + 7)
      · refine ⟨0,0,0,1,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h5 : (q + u) ≤ (29*n + 14)
        · by_cases h6 : (q + j) ≤ (29*n + 15)
          · by_cases h7 : (v + u + j) ≥ (15*n + 9)
            · refine ⟨0,1,0,1,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h8 : (v + j) ≤ (14*n + 6)
              · by_cases h9 : (u + j) ≤ (14*n + 8)
                · refine ⟨1,0,0,-1,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨1,-1,1,-1,?_⟩
                  unfold CarryBudget mass
                  omega
              · refine ⟨1,1,-1,0,?_⟩
                unfold CarryBudget mass
                omega
          · refine ⟨1,0,0,0,?_⟩
            unfold CarryBudget mass
            omega
        · by_cases h10 : (v + j) ≤ (14*n + 6)
          · by_cases h11 : (q + v + u) ≥ (30*n + 16)
            · refine ⟨1,0,1,-1,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨1,-1,1,-1,?_⟩
              unfold CarryBudget mass
              omega
          · refine ⟨1,1,0,0,?_⟩
            unfold CarryBudget mass
            omega

set_option maxHeartbeats 5000000 in
theorem box_15_0_2 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (8*n + 4) ≤ q ∧ q ≤ (8*n + 4))
    (vb : (6*n + 4) ≤ v ∧ v ≤ (6*n + 4))
    (ub : (0) ≤ u ∧ u ≤ (18*n + 8))
    (jb : (0) ≤ j ∧ j ≤ (30*n + 15))
    : HasCarry (30*n + 15) (30*n + 16) (15*n + 8) (-15*n - 8) (20*n + 10) (5*n + 2) (5*n + 3) (25*n + 13) (16*n + 7) q v u j := by
  by_cases h0 : (q + u + j) ≥ (20*n + 12)
  · by_cases h1 : (q + j) ≥ (15*n + 9)
    · by_cases h2 : (v + u + j) ≤ (49*n + 25)
      · refine ⟨1,0,0,0,?_⟩
        unfold CarryBudget mass
        omega
      · refine ⟨0,1,0,2,?_⟩
        unfold CarryBudget mass
        omega
    · refine ⟨0,1,0,1,?_⟩
      unfold CarryBudget mass
      omega
  · by_cases h3 : (v + j) ≤ (14*n + 6)
    · refine ⟨1,0,0,-1,?_⟩
      unfold CarryBudget mass
      omega
    · by_cases h4 : (v + u + j) ≥ (15*n + 9)
      · refine ⟨0,1,0,1,?_⟩
        unfold CarryBudget mass
        omega
      · refine ⟨1,1,-1,0,?_⟩
        unfold CarryBudget mass
        omega

set_option maxHeartbeats 5000000 in
theorem box_15_0_3 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (8*n + 4) ≤ q ∧ q ≤ (8*n + 4))
    (vb : (6*n + 4) ≤ v ∧ v ≤ (6*n + 4))
    (ub : (18*n + 9) ≤ u ∧ u ≤ (18*n + 9))
    (jb : (0) ≤ j ∧ j ≤ (24*n + 12))
    : HasCarry (30*n + 15) (30*n + 16) (15*n + 8) (-15*n - 8) (20*n + 10) (5*n + 2) (5*n + 3) (25*n + 13) (16*n + 7) q v u j := by
  by_cases h0 : (q + u + j) ≤ (44*n + 22)
  · refine ⟨0,1,0,1,?_⟩
    unfold CarryBudget mass
    omega
  · refine ⟨1,1,0,0,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem box_15_0_4 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (0) ≤ q ∧ q ≤ (8*n + 3))
    (vb : (0) ≤ v ∧ v ≤ (15*n + 7))
    (ub : (30*n + 15) ≤ u ∧ u ≤ (30*n + 15))
    (jb : (0) ≤ j ∧ j ≤ (0))
    : HasCarry (30*n + 15) (30*n + 16) (15*n + 8) (-15*n - 8) (20*n + 10) (5*n + 2) (5*n + 3) (25*n + 13) (16*n + 7) q v u j := by
  by_cases h0 : (v + j) ≤ (14*n + 6)
  · by_cases h1 : (q + v + u) ≥ (30*n + 16)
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
theorem box_15_0_5 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (8*n + 4) ≤ q ∧ q ≤ (8*n + 4))
    (vb : (0) ≤ v ∧ v ≤ (6*n + 3))
    (ub : (30*n + 15) ≤ u ∧ u ≤ (30*n + 15))
    (jb : (0) ≤ j ∧ j ≤ (0))
    : HasCarry (30*n + 15) (30*n + 16) (15*n + 8) (-15*n - 8) (20*n + 10) (5*n + 2) (5*n + 3) (25*n + 13) (16*n + 7) q v u j := by
  refine ⟨0,0,1,0,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem box_15_0_6 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (0) ≤ q ∧ q ≤ (8*n + 3))
    (vb : (15*n + 8) ≤ v ∧ v ≤ (15*n + 8))
    (ub : (0) ≤ u ∧ u ≤ (15*n + 6))
    (jb : (0) ≤ j ∧ j ≤ (30*n + 15))
    : HasCarry (30*n + 15) (30*n + 16) (15*n + 8) (-15*n - 8) (20*n + 10) (5*n + 2) (5*n + 3) (25*n + 13) (16*n + 7) q v u j := by
  by_cases h0 : (u + j) ≥ (30*n + 16)
  · refine ⟨0,1,0,2,?_⟩
    unfold CarryBudget mass
    omega
  · by_cases h1 : (q + j) ≤ (29*n + 15)
    · by_cases h2 : (u + j) ≥ (1)
      · refine ⟨0,1,0,1,?_⟩
        unfold CarryBudget mass
        omega
      · refine ⟨0,2,-1,1,?_⟩
        unfold CarryBudget mass
        omega
    · by_cases h3 : (q + u) ≤ (14*n + 5)
      · refine ⟨0,2,-1,2,?_⟩
        unfold CarryBudget mass
        omega
      · refine ⟨1,0,0,0,?_⟩
        unfold CarryBudget mass
        omega

set_option maxHeartbeats 5000000 in
theorem box_15_0_7 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (0) ≤ q ∧ q ≤ (8*n + 3))
    (vb : (15*n + 8) ≤ v ∧ v ≤ (15*n + 8))
    (ub : (15*n + 7) ≤ u ∧ u ≤ (15*n + 7))
    (jb : (0) ≤ j ∧ j ≤ (15*n + 7))
    : HasCarry (30*n + 15) (30*n + 16) (15*n + 8) (-15*n - 8) (20*n + 10) (5*n + 2) (5*n + 3) (25*n + 13) (16*n + 7) q v u j := by
  refine ⟨0,1,0,1,?_⟩
  unfold CarryBudget mass
  omega

end A369819
