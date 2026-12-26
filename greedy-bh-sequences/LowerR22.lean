module

public import CoverBudget

@[expose] public section

namespace A369819

set_option maxHeartbeats 5000000 in
theorem box_22_1_0 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (0) ≤ q ∧ q ≤ (20*n + 14))
    (vb : (0) ≤ v ∧ v ≤ (15*n + 10))
    (ub : (0) ≤ u ∧ u ≤ (30*n + 21))
    (jb : (0) ≤ j ∧ j ≤ (30*n + 22))
    : HasCarry (30*n + 22) (30*n + 23) (15*n + 11) (15*n + 12) (20*n + 15) (5*n + 3) (5*n + 4) (5*n + 5) (16*n + 10) q v u j := by
  by_cases h0 : (q + v + u + j) ≥ (65*n + 50)
  · by_cases h1 : (u + j) ≤ (54*n + 43)
    · refine ⟨1,1,0,0,?_⟩
      unfold CarryBudget mass
      omega
    · by_cases h2 : (q + u + j) ≥ (60*n + 48)
      · refine ⟨1,0,1,1,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h3 : (v + u + j) ≥ (60*n + 47)
        · refine ⟨0,2,0,0,?_⟩
          unfold CarryBudget mass
          omega
        · refine ⟨0,0,1,1,?_⟩
          unfold CarryBudget mass
          omega
  · by_cases h4 : (q + v + u + j) ≥ (50*n + 39)
    · by_cases h5 : (q + v) ≥ (10*n + 7)
      · by_cases h6 : (v + j) ≥ (10*n + 10)
        · by_cases h7 : (q + v + j) ≥ (30*n + 24)
          · by_cases h8 : (v + u) ≥ (10*n + 8)
            · by_cases h9 : (q + v + u) ≥ (30*n + 22)
              · by_cases h10 : (u + j) ≤ (54*n + 43)
                · refine ⟨1,1,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨0,0,1,1,?_⟩
                  unfold CarryBudget mass
                  omega
              · by_cases h11 : (v + u) ≤ (24*n + 17)
                · by_cases h12 : (u) ≤ (19*n + 14)
                  · refine ⟨1,0,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨0,0,1,1,?_⟩
                    unfold CarryBudget mass
                    omega
                · by_cases h13 : (v + j) ≥ (30*n + 25)
                  · by_cases h14 : (v + u + j) ≥ (45*n + 35)
                    · refine ⟨0,1,0,1,?_⟩
                      unfold CarryBudget mass
                      omega
                    · refine ⟨0,1,0,0,?_⟩
                      unfold CarryBudget mass
                      omega
                  · by_cases h15 : (q + v) ≤ (14*n + 11)
                    · refine ⟨0,0,1,1,?_⟩
                      unfold CarryBudget mass
                      omega
                    · by_cases h16 : (q + u + j) ≤ (44*n + 34)
                      · refine ⟨0,1,0,0,?_⟩
                        unfold CarryBudget mass
                        omega
                      · omega
            · refine ⟨1,0,0,1,?_⟩
              unfold CarryBudget mass
              omega
          · by_cases h17 : (v + j) ≤ (24*n + 19)
            · by_cases h18 : (j) ≤ (19*n + 17)
              · refine ⟨1,0,1,0,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,0,1,1,?_⟩
                unfold CarryBudget mass
                omega
            · by_cases h19 : (v + u) ≥ (30*n + 22)
              · by_cases h20 : (u + j) ≥ (30*n + 25)
                · by_cases h21 : (v + u + j) ≥ (45*n + 35)
                  · refine ⟨0,1,1,0,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨0,1,0,0,?_⟩
                    unfold CarryBudget mass
                    omega
                · refine ⟨0,1,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
              · by_cases h22 : (q + v) ≤ (14*n + 11)
                · refine ⟨0,0,1,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨0,1,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
        · refine ⟨1,0,1,0,?_⟩
          unfold CarryBudget mass
          omega
      · refine ⟨0,0,1,1,?_⟩
        unfold CarryBudget mass
        omega
    · by_cases h23 : (q + v + u + j) ≥ (35*n + 28)
      · by_cases h24 : (q + j) ≥ (25*n + 22)
        · by_cases h25 : (u) ≤ (19*n + 14)
          · by_cases h26 : (q + v + j) ≥ (30*n + 25)
            · by_cases h27 : (q + u + j) ≥ (30*n + 25)
              · by_cases h28 : (v + u) ≤ (24*n + 17)
                · refine ⟨1,0,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · by_cases h29 : (v + j) ≤ (24*n + 19)
                  · refine ⟨1,0,1,0,?_⟩
                    unfold CarryBudget mass
                    omega
                  · by_cases h30 : (q + v) ≤ (14*n + 11)
                    · refine ⟨0,0,1,1,?_⟩
                      unfold CarryBudget mass
                      omega
                    · by_cases h31 : (q) ≤ (14*n + 11)
                      · by_cases h32 : (q + u + j) ≤ (44*n + 34)
                        · refine ⟨0,1,0,0,?_⟩
                          unfold CarryBudget mass
                          omega
                        · omega
                      · refine ⟨1,2,-1,-1,?_⟩
                        unfold CarryBudget mass
                        omega
              · by_cases h33 : (v + j) ≥ (30*n + 25)
                · by_cases h34 : (q) ≤ (14*n + 10)
                  · by_cases h35 : (q + u) ≤ (14*n + 10)
                    · refine ⟨0,2,-1,0,?_⟩
                      unfold CarryBudget mass
                      omega
                    · by_cases h36 : (u) ≤ (4*n + 4)
                      · refine ⟨1,1,-1,0,?_⟩
                        unfold CarryBudget mass
                        omega
                      · refine ⟨0,1,0,0,?_⟩
                        unfold CarryBudget mass
                        omega
                  · refine ⟨1,1,-1,0,?_⟩
                    unfold CarryBudget mass
                    omega
                · by_cases h37 : (q) ≤ (14*n + 11)
                  · by_cases h38 : (q + j) ≤ (29*n + 23)
                    · refine ⟨0,1,0,0,?_⟩
                      unfold CarryBudget mass
                      omega
                    · by_cases h39 : (u + j) ≤ (24*n + 20)
                      · refine ⟨1,1,-1,0,?_⟩
                        unfold CarryBudget mass
                        omega
                      · refine ⟨0,0,0,1,?_⟩
                        unfold CarryBudget mass
                        omega
                  · by_cases h40 : (u) ≤ (4*n + 4)
                    · by_cases h41 : (q + u) ≤ (24*n + 18)
                      · refine ⟨1,1,-1,0,?_⟩
                        unfold CarryBudget mass
                        omega
                      · omega
                    · by_cases h42 : (v + j) ≤ (24*n + 19)
                      · refine ⟨1,0,0,0,?_⟩
                        unfold CarryBudget mass
                        omega
                      · by_cases h43 : (q + v + u) ≥ (30*n + 23)
                        · refine ⟨1,2,-1,-1,?_⟩
                          unfold CarryBudget mass
                          omega
                        · omega
            · by_cases h44 : (u + j) ≥ (30*n + 24)
              · by_cases h45 : (q + v) ≤ (14*n + 11)
                · refine ⟨0,0,1,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · by_cases h46 : (v) ≤ (4*n + 2)
                  · refine ⟨1,-1,1,1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · by_cases h47 : (q + u) ≥ (25*n + 20)
                    · by_cases h48 : (q + v + u) ≥ (30*n + 22)
                      · refine ⟨1,0,1,0,?_⟩
                        unfold CarryBudget mass
                        omega
                      · refine ⟨0,1,0,0,?_⟩
                        unfold CarryBudget mass
                        omega
                    · refine ⟨0,1,0,0,?_⟩
                      unfold CarryBudget mass
                      omega
              · by_cases h49 : (q + u) ≤ (29*n + 22)
                · by_cases h50 : (q) ≤ (14*n + 11)
                  · by_cases h51 : (q + j) ≤ (29*n + 23)
                    · refine ⟨0,1,0,0,?_⟩
                      unfold CarryBudget mass
                      omega
                    · by_cases h52 : (v + j) ≤ (24*n + 19)
                      · refine ⟨1,-1,1,1,?_⟩
                        unfold CarryBudget mass
                        omega
                      · refine ⟨0,0,0,1,?_⟩
                        unfold CarryBudget mass
                        omega
                  · by_cases h53 : (v) ≤ (4*n + 2)
                    · refine ⟨1,-1,1,1,?_⟩
                      unfold CarryBudget mass
                      omega
                    · by_cases h54 : (u + j) ≤ (24*n + 20)
                      · refine ⟨1,0,0,0,?_⟩
                        unfold CarryBudget mass
                        omega
                      · refine ⟨1,0,1,0,?_⟩
                        unfold CarryBudget mass
                        omega
                · by_cases h55 : (v) ≤ (4*n + 2)
                  · refine ⟨1,-1,1,1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨1,0,1,0,?_⟩
                    unfold CarryBudget mass
                    omega
          · by_cases h56 : (q + v + u) ≥ (30*n + 22)
            · by_cases h57 : (v + j) ≤ (24*n + 19)
              · by_cases h58 : (q + u) ≥ (25*n + 20)
                · by_cases h59 : (j) ≤ (19*n + 17)
                  · refine ⟨1,0,1,0,?_⟩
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
        · by_cases h60 : (q + u) ≥ (25*n + 20)
          · by_cases h61 : (j) ≤ (19*n + 17)
            · by_cases h62 : (q + u + j) ≥ (30*n + 26)
              · by_cases h63 : (q + v + u) ≥ (30*n + 22)
                · by_cases h64 : (v + j) ≤ (24*n + 19)
                  · refine ⟨1,0,1,0,?_⟩
                    unfold CarryBudget mass
                    omega
                  · by_cases h65 : (q + v) ≤ (14*n + 11)
                    · refine ⟨0,0,1,1,?_⟩
                      unfold CarryBudget mass
                      omega
                    · by_cases h66 : (q) ≤ (14*n + 11)
                      · by_cases h67 : (q + u + j) ≤ (44*n + 34)
                        · refine ⟨0,1,0,0,?_⟩
                          unfold CarryBudget mass
                          omega
                        · omega
                      · refine ⟨1,2,-1,-1,?_⟩
                        unfold CarryBudget mass
                        omega
                · by_cases h68 : (u + j) ≥ (30*n + 24)
                  · by_cases h69 : (q + v) ≤ (14*n + 11)
                    · refine ⟨0,0,1,1,?_⟩
                      unfold CarryBudget mass
                      omega
                    · refine ⟨0,1,0,0,?_⟩
                      unfold CarryBudget mass
                      omega
                  · by_cases h70 : (q) ≤ (14*n + 11)
                    · by_cases h71 : (q + u) ≤ (29*n + 22)
                      · refine ⟨0,1,0,0,?_⟩
                        unfold CarryBudget mass
                        omega
                      · by_cases h72 : (v + u) ≤ (24*n + 16)
                        · refine ⟨1,-1,1,1,?_⟩
                          unfold CarryBudget mass
                          omega
                        · refine ⟨0,0,1,0,?_⟩
                          unfold CarryBudget mass
                          omega
                    · by_cases h73 : (u + j) ≤ (24*n + 20)
                      · refine ⟨1,0,0,0,?_⟩
                        unfold CarryBudget mass
                        omega
                      · refine ⟨1,-1,1,1,?_⟩
                        unfold CarryBudget mass
                        omega
              · by_cases h74 : (v + u) ≥ (30*n + 24)
                · by_cases h75 : (q) ≤ (14*n + 10)
                  · by_cases h76 : (q + j) ≤ (14*n + 11)
                    · by_cases h77 : (v + u + j) ≥ (30*n + 25)
                      · refine ⟨0,2,0,-1,?_⟩
                        unfold CarryBudget mass
                        omega
                      · by_cases h78 : (u + j) ≤ (24*n + 21)
                        · refine ⟨1,1,0,-1,?_⟩
                          unfold CarryBudget mass
                          omega
                        · refine ⟨0,0,1,0,?_⟩
                          unfold CarryBudget mass
                          omega
                    · by_cases h79 : (j) ≤ (4*n + 5)
                      · refine ⟨1,1,0,-1,?_⟩
                        unfold CarryBudget mass
                        omega
                      · refine ⟨0,1,0,0,?_⟩
                        unfold CarryBudget mass
                        omega
                  · refine ⟨1,1,0,-1,?_⟩
                    unfold CarryBudget mass
                    omega
                · by_cases h80 : (q) ≤ (14*n + 11)
                  · by_cases h81 : (q + u) ≤ (29*n + 22)
                    · refine ⟨0,1,0,0,?_⟩
                      unfold CarryBudget mass
                      omega
                    · by_cases h82 : (u + j) ≤ (24*n + 21)
                      · refine ⟨1,1,0,-1,?_⟩
                        unfold CarryBudget mass
                        omega
                      · refine ⟨0,0,1,0,?_⟩
                        unfold CarryBudget mass
                        omega
                  · by_cases h83 : (j) ≤ (4*n + 5)
                    · refine ⟨1,1,0,-1,?_⟩
                      unfold CarryBudget mass
                      omega
                    · by_cases h84 : (v + u) ≤ (24*n + 18)
                      · refine ⟨1,0,0,0,?_⟩
                        unfold CarryBudget mass
                        omega
                      · refine ⟨1,2,-1,-1,?_⟩
                        unfold CarryBudget mass
                        omega
            · refine ⟨0,0,1,1,?_⟩
              unfold CarryBudget mass
              omega
          · by_cases h85 : (q + u + j) ≤ (44*n + 34)
            · by_cases h86 : (q) ≤ (14*n + 11)
              · refine ⟨0,1,0,0,?_⟩
                unfold CarryBudget mass
                omega
              · by_cases h87 : (v + u + j) ≤ (29*n + 23)
                · by_cases h88 : (v + j) ≤ (24*n + 19)
                  · by_cases h89 : (v + u) ≤ (24*n + 18)
                    · refine ⟨1,0,0,0,?_⟩
                      unfold CarryBudget mass
                      omega
                    · by_cases h90 : (j) ≤ (4*n + 5)
                      · refine ⟨1,1,0,-1,?_⟩
                        unfold CarryBudget mass
                        omega
                      · refine ⟨1,2,-1,-1,?_⟩
                        unfold CarryBudget mass
                        omega
                  · by_cases h91 : (u) ≤ (4*n + 4)
                    · refine ⟨1,1,-1,0,?_⟩
                      unfold CarryBudget mass
                      omega
                    · refine ⟨1,2,-1,-1,?_⟩
                      unfold CarryBudget mass
                      omega
                · by_cases h92 : (q + v) ≥ (25*n + 18)
                  · refine ⟨1,2,-1,-1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨2,0,0,0,?_⟩
                    unfold CarryBudget mass
                    omega
            · refine ⟨0,0,1,1,?_⟩
              unfold CarryBudget mass
              omega
      · by_cases h93 : (v + u) ≤ (24*n + 18)
        · by_cases h94 : (v + j) ≤ (24*n + 19)
          · by_cases h95 : (u + j) ≤ (24*n + 20)
            · by_cases h96 : (v + u + j) ≤ (29*n + 23)
              · by_cases h97 : (q + v + u + j) ≥ (5*n + 6)
                · by_cases h98 : (u) ≤ (19*n + 15)
                  · by_cases h99 : (j) ≤ (19*n + 16)
                    · by_cases h100 : (q + u + j) ≥ (3)
                      · by_cases h101 : (q + v + j) ≥ (2)
                        · by_cases h102 : (q + v + u) ≥ (1)
                          · refine ⟨1,0,0,0,?_⟩
                            unfold CarryBudget mass
                            omega
                          · refine ⟨0,0,0,1,?_⟩
                            unfold CarryBudget mass
                            omega
                        · refine ⟨0,0,1,0,?_⟩
                          unfold CarryBudget mass
                          omega
                      · refine ⟨0,2,-1,-1,?_⟩
                        unfold CarryBudget mass
                        omega
                    · by_cases h103 : (q + j) ≤ (29*n + 23)
                      · by_cases h104 : (v + u) ≥ (1)
                        · refine ⟨0,1,0,0,?_⟩
                          unfold CarryBudget mass
                          omega
                        · refine ⟨0,0,0,1,?_⟩
                          unfold CarryBudget mass
                          omega
                      · by_cases h105 : (q + u) ≥ (10*n + 9)
                        · by_cases h106 : (v) ≤ (4*n + 2)
                          · by_cases h107 : (q + u + j) ≥ (30*n + 26)
                            · refine ⟨1,-1,1,1,?_⟩
                              unfold CarryBudget mass
                              omega
                            · by_cases h108 : (q + v + u) ≤ (14*n + 11)
                              · refine ⟨0,0,0,1,?_⟩
                                unfold CarryBudget mass
                                omega
                              · refine ⟨1,1,-1,0,?_⟩
                                unfold CarryBudget mass
                                omega
                          · refine ⟨1,1,-1,0,?_⟩
                            unfold CarryBudget mass
                            omega
                        · by_cases h109 : (q + v + u) ≤ (14*n + 11)
                          · refine ⟨0,0,0,1,?_⟩
                            unfold CarryBudget mass
                            omega
                          · refine ⟨1,1,-1,0,?_⟩
                            unfold CarryBudget mass
                            omega
                  · by_cases h110 : (q + v) ≤ (14*n + 11)
                    · by_cases h111 : (q + v + j) ≤ (14*n + 12)
                      · refine ⟨0,0,1,0,?_⟩
                        unfold CarryBudget mass
                        omega
                      · by_cases h112 : (q + u) ≤ (29*n + 22)
                        · refine ⟨0,1,0,0,?_⟩
                          unfold CarryBudget mass
                          omega
                        · by_cases h113 : (q + v + u) ≥ (30*n + 23)
                          · by_cases h114 : (j) ≤ (4*n + 5)
                            · refine ⟨1,1,0,-1,?_⟩
                              unfold CarryBudget mass
                              omega
                            · refine ⟨1,-1,1,1,?_⟩
                              unfold CarryBudget mass
                              omega
                          · refine ⟨1,-1,1,1,?_⟩
                            unfold CarryBudget mass
                            omega
                    · refine ⟨1,1,0,-1,?_⟩
                      unfold CarryBudget mass
                      omega
                · refine ⟨0,0,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
              · refine ⟨0,1,0,0,?_⟩
                unfold CarryBudget mass
                omega
            · by_cases h115 : (q + u) ≤ (29*n + 22)
              · by_cases h116 : (q + j) ≤ (29*n + 23)
                · refine ⟨0,1,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · by_cases h117 : (q + u) ≤ (14*n + 11)
                  · by_cases h118 : (q + v + u) ≤ (14*n + 11)
                    · refine ⟨0,0,0,1,?_⟩
                      unfold CarryBudget mass
                      omega
                    · by_cases h119 : (q + u) ≥ (10*n + 9)
                      · refine ⟨1,-1,1,1,?_⟩
                        unfold CarryBudget mass
                        omega
                      · omega
                  · refine ⟨1,-1,1,1,?_⟩
                    unfold CarryBudget mass
                    omega
              · by_cases h120 : (q + v + j) ≤ (14*n + 12)
                · refine ⟨0,0,1,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨1,-1,1,1,?_⟩
                  unfold CarryBudget mass
                  omega
          · by_cases h121 : (q + j) ≤ (29*n + 23)
            · by_cases h122 : (v + u) ≥ (1)
              · refine ⟨0,1,0,0,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,0,0,1,?_⟩
                unfold CarryBudget mass
                omega
            · by_cases h123 : (q + v + u) ≤ (14*n + 11)
              · refine ⟨0,0,0,1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨1,1,-1,0,?_⟩
                unfold CarryBudget mass
                omega
        · by_cases h124 : (q + v) ≤ (14*n + 11)
          · by_cases h125 : (v + j) ≤ (14*n + 12)
            · by_cases h126 : (q + v + j) ≤ (14*n + 12)
              · refine ⟨0,0,1,0,?_⟩
                unfold CarryBudget mass
                omega
              · by_cases h127 : (q + u) ≤ (29*n + 22)
                · refine ⟨0,1,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨1,1,0,-1,?_⟩
                  unfold CarryBudget mass
                  omega
            · refine ⟨0,1,0,0,?_⟩
              unfold CarryBudget mass
              omega
          · by_cases h128 : (q + u) ≤ (29*n + 22)
            · refine ⟨0,1,0,0,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨1,1,0,-1,?_⟩
              unfold CarryBudget mass
              omega

set_option maxHeartbeats 5000000 in
theorem box_22_1_1 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (0) ≤ q ∧ q ≤ (20*n + 14))
    (vb : (0) ≤ v ∧ v ≤ (15*n + 10))
    (ub : (30*n + 22) ≤ u ∧ u ≤ (30*n + 22))
    (jb : (0) ≤ j ∧ j ≤ (0))
    : HasCarry (30*n + 22) (30*n + 23) (15*n + 11) (15*n + 12) (20*n + 15) (5*n + 3) (5*n + 4) (5*n + 5) (16*n + 10) q v u j := by
  by_cases h0 : (q + v + u + j) ≥ (35*n + 28)
  · by_cases h1 : (q + u + j) ≥ (30*n + 26)
    · refine ⟨1,0,1,0,?_⟩
      unfold CarryBudget mass
      omega
    · refine ⟨0,2,0,-1,?_⟩
      unfold CarryBudget mass
      omega
  · refine ⟨0,0,1,0,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem box_22_1_2 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (0) ≤ q ∧ q ≤ (20*n + 14))
    (vb : (15*n + 11) ≤ v ∧ v ≤ (15*n + 11))
    (ub : (0) ≤ u ∧ u ≤ (15*n + 10))
    (jb : (0) ≤ j ∧ j ≤ (30*n + 22))
    : HasCarry (30*n + 22) (30*n + 23) (15*n + 11) (15*n + 12) (20*n + 15) (5*n + 3) (5*n + 4) (5*n + 5) (16*n + 10) q v u j := by
  by_cases h0 : (q + v + u + j) ≥ (50*n + 39)
  · by_cases h1 : (q + v + u) ≥ (30*n + 22)
    · refine ⟨1,1,0,0,?_⟩
      unfold CarryBudget mass
      omega
    · by_cases h2 : (v + u) ≤ (24*n + 17)
      · refine ⟨1,0,0,1,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h3 : (u + j) ≥ (30*n + 24)
        · refine ⟨0,1,0,1,?_⟩
          unfold CarryBudget mass
          omega
        · refine ⟨0,1,0,0,?_⟩
          unfold CarryBudget mass
          omega
  · by_cases h4 : (q + v + u + j) ≥ (35*n + 28)
    · by_cases h5 : (q + v + u) ≥ (30*n + 23)
      · by_cases h6 : (u + j) ≤ (24*n + 21)
        · by_cases h7 : (j) ≤ (4*n + 5)
          · refine ⟨1,1,0,-1,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h8 : (q + v) ≥ (25*n + 18)
            · by_cases h9 : (j) ≤ (19*n + 16)
              · by_cases h10 : (q + v + j) ≥ (30*n + 23)
                · refine ⟨1,2,-1,-1,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨0,1,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
              · refine ⟨1,0,0,1,?_⟩
                unfold CarryBudget mass
                omega
            · refine ⟨0,1,0,0,?_⟩
              unfold CarryBudget mass
              omega
        · by_cases h11 : (q + j) ≤ (29*n + 23)
          · by_cases h12 : (q + v + j) ≤ (44*n + 34)
            · refine ⟨0,1,0,0,?_⟩
              unfold CarryBudget mass
              omega
            · omega
          · refine ⟨1,0,0,1,?_⟩
            unfold CarryBudget mass
            omega
      · by_cases h13 : (q + j) ≤ (29*n + 23)
        · by_cases h14 : (q) ≤ (14*n + 11)
          · refine ⟨0,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨1,1,-1,0,?_⟩
            unfold CarryBudget mass
            omega
        · by_cases h15 : (q + u + j) ≥ (30*n + 25)
          · refine ⟨1,0,0,1,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h16 : (u + j) ≤ (24*n + 20)
            · refine ⟨1,1,-1,0,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,2,-1,0,?_⟩
              unfold CarryBudget mass
              omega
    · by_cases h17 : (v + j) ≤ (24*n + 19)
      · by_cases h18 : (v + u + j) ≤ (29*n + 23)
        · by_cases h19 : (v + u) ≤ (24*n + 18)
          · by_cases h20 : (q + u + j) ≥ (3)
            · refine ⟨1,0,0,0,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,2,-1,-1,?_⟩
              unfold CarryBudget mass
              omega
          · refine ⟨0,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
        · refine ⟨0,1,0,0,?_⟩
          unfold CarryBudget mass
          omega
      · refine ⟨0,1,0,0,?_⟩
        unfold CarryBudget mass
        omega

set_option maxHeartbeats 5000000 in
theorem box_22_1_3 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (0) ≤ q ∧ q ≤ (20*n + 14))
    (vb : (15*n + 11) ≤ v ∧ v ≤ (15*n + 11))
    (ub : (15*n + 11) ≤ u ∧ u ≤ (15*n + 11))
    (jb : (0) ≤ j ∧ j ≤ (15*n + 11))
    : HasCarry (30*n + 22) (30*n + 23) (15*n + 11) (15*n + 12) (20*n + 15) (5*n + 3) (5*n + 4) (5*n + 5) (16*n + 10) q v u j := by
  by_cases h0 : (q + u + j) ≥ (30*n + 26)
  · by_cases h1 : (q + v + u + j) ≥ (50*n + 39)
    · refine ⟨1,1,0,0,?_⟩
      unfold CarryBudget mass
      omega
    · by_cases h2 : (q + u) ≥ (25*n + 20)
      · by_cases h3 : (v + j) ≤ (24*n + 19)
        · refine ⟨1,0,1,0,?_⟩
          unfold CarryBudget mass
          omega
        · refine ⟨0,1,0,0,?_⟩
          unfold CarryBudget mass
          omega
      · refine ⟨0,1,0,0,?_⟩
        unfold CarryBudget mass
        omega
  · by_cases h4 : (q) ≤ (14*n + 11)
    · refine ⟨0,1,0,0,?_⟩
      unfold CarryBudget mass
      omega
    · refine ⟨1,1,0,-1,?_⟩
      unfold CarryBudget mass
      omega

set_option maxHeartbeats 5000000 in
theorem box_22_1_4 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (20*n + 15) ≤ q ∧ q ≤ (20*n + 15))
    (vb : (0) ≤ v ∧ v ≤ (5*n + 2))
    (ub : (0) ≤ u ∧ u ≤ (30*n + 21))
    (jb : (0) ≤ j ∧ j ≤ (30*n + 22))
    : HasCarry (30*n + 22) (30*n + 23) (15*n + 11) (15*n + 12) (20*n + 15) (5*n + 3) (5*n + 4) (5*n + 5) (16*n + 10) q v u j := by
  by_cases h0 : (v + u + j) ≥ (30*n + 25)
  · by_cases h1 : (v + j) ≥ (10*n + 10)
    · by_cases h2 : (v + u) ≥ (10*n + 8)
      · by_cases h3 : (q + u + j) ≤ (74*n + 57)
        · refine ⟨1,1,0,0,?_⟩
          unfold CarryBudget mass
          omega
        · refine ⟨1,0,1,1,?_⟩
          unfold CarryBudget mass
          omega
      · refine ⟨1,0,0,1,?_⟩
        unfold CarryBudget mass
        omega
    · refine ⟨1,0,1,0,?_⟩
      unfold CarryBudget mass
      omega
  · by_cases h4 : (v + u) ≤ (4*n + 1)
    · by_cases h5 : (q + j) ≥ (35*n + 31)
      · refine ⟨1,0,0,1,?_⟩
        unfold CarryBudget mass
        omega
      · refine ⟨1,0,0,0,?_⟩
        unfold CarryBudget mass
        omega
    · by_cases h6 : (q + u + j) ≥ (30*n + 26)
      · by_cases h7 : (v + u) ≤ (24*n + 16)
        · by_cases h8 : (v + j) ≤ (24*n + 19)
          · by_cases h9 : (v) ≤ (4*n + 2)
            · refine ⟨1,-1,1,1,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h10 : (q + u) ≤ (24*n + 18)
              · refine ⟨1,1,-1,0,?_⟩
                unfold CarryBudget mass
                omega
              · by_cases h11 : (q + v + j) ≥ (30*n + 25)
                · by_cases h12 : (q + v + u + j) ≥ (40*n + 33)
                  · by_cases h13 : (q + v + u) ≥ (30*n + 23)
                    · refine ⟨2,0,0,0,?_⟩
                      unfold CarryBudget mass
                      omega
                    · refine ⟨1,0,0,1,?_⟩
                      unfold CarryBudget mass
                      omega
                  · refine ⟨1,0,0,0,?_⟩
                    unfold CarryBudget mass
                    omega
                · by_cases h14 : (q + u) ≥ (35*n + 29)
                  · refine ⟨1,0,1,0,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨1,0,0,0,?_⟩
                    unfold CarryBudget mass
                    omega
          · refine ⟨1,0,0,1,?_⟩
            unfold CarryBudget mass
            omega
        · refine ⟨1,0,1,0,?_⟩
          unfold CarryBudget mass
          omega
      · refine ⟨1,0,0,0,?_⟩
        unfold CarryBudget mass
        omega

set_option maxHeartbeats 5000000 in
theorem box_22_1_5 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (20*n + 15) ≤ q ∧ q ≤ (20*n + 15))
    (vb : (0) ≤ v ∧ v ≤ (5*n + 2))
    (ub : (30*n + 22) ≤ u ∧ u ≤ (30*n + 22))
    (jb : (0) ≤ j ∧ j ≤ (0))
    : HasCarry (30*n + 22) (30*n + 23) (15*n + 11) (15*n + 12) (20*n + 15) (5*n + 3) (5*n + 4) (5*n + 5) (16*n + 10) q v u j := by
  refine ⟨1,0,1,0,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem box_22_1_6 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (20*n + 15) ≤ q ∧ q ≤ (20*n + 15))
    (vb : (5*n + 3) ≤ v ∧ v ≤ (5*n + 3))
    (ub : (0) ≤ u ∧ u ≤ (5*n + 3))
    (jb : (0) ≤ j ∧ j ≤ (30*n + 22))
    : HasCarry (30*n + 22) (30*n + 23) (15*n + 11) (15*n + 12) (20*n + 15) (5*n + 3) (5*n + 4) (5*n + 5) (16*n + 10) q v u j := by
  by_cases h0 : (q + u + j) ≤ (44*n + 34)
  · by_cases h1 : (j) ≤ (19*n + 16)
    · refine ⟨1,0,0,0,?_⟩
      unfold CarryBudget mass
      omega
    · refine ⟨1,0,0,1,?_⟩
      unfold CarryBudget mass
      omega
  · refine ⟨1,0,0,1,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem box_22_1_7 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (20*n + 15) ≤ q ∧ q ≤ (20*n + 15))
    (vb : (5*n + 3) ≤ v ∧ v ≤ (5*n + 3))
    (ub : (5*n + 4) ≤ u ∧ u ≤ (5*n + 4))
    (jb : (0) ≤ j ∧ j ≤ (5*n + 4))
    : HasCarry (30*n + 22) (30*n + 23) (15*n + 11) (15*n + 12) (20*n + 15) (5*n + 3) (5*n + 4) (5*n + 5) (16*n + 10) q v u j := by
  refine ⟨1,0,0,0,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem box_22_0_0 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (0) ≤ q ∧ q ≤ (6*n + 3))
    (vb : (0) ≤ v ∧ v ≤ (15*n + 10))
    (ub : (0) ≤ u ∧ u ≤ (30*n + 21))
    (jb : (0) ≤ j ∧ j ≤ (30*n + 22))
    : HasCarry (30*n + 22) (30*n + 23) (15*n + 11) (15*n + 12) (20*n + 15) (5*n + 3) (5*n + 4) (5*n + 5) (16*n + 11) q v u j := by
  by_cases h0 : (v + u + j) ≥ (45*n + 35)
  · by_cases h1 : (v + u + j) ≥ (60*n + 47)
    · refine ⟨0,2,0,0,?_⟩
      unfold CarryBudget mass
      omega
    · by_cases h2 : (q + v) ≤ (14*n + 10)
      · refine ⟨0,0,1,1,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h3 : (q + v + j) ≥ (30*n + 24)
        · by_cases h4 : (q + v + u) ≥ (30*n + 22)
          · by_cases h5 : (q + v + u + j) ≥ (50*n + 39)
            · refine ⟨1,1,0,0,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,1,0,0,?_⟩
              unfold CarryBudget mass
              omega
          · by_cases h6 : (v + j) ≥ (30*n + 25)
            · refine ⟨0,1,0,1,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,1,0,0,?_⟩
              unfold CarryBudget mass
              omega
        · by_cases h7 : (v + u) ≥ (30*n + 22)
          · refine ⟨0,1,1,0,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨0,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
  · by_cases h8 : (q + v + u + j) ≥ (35*n + 28)
    · by_cases h9 : (q + j) ≥ (25*n + 22)
      · by_cases h10 : (u) ≤ (19*n + 13)
        · by_cases h11 : (q + v + j) ≥ (30*n + 25)
          · by_cases h12 : (q + u + j) ≥ (30*n + 25)
            · by_cases h13 : (v + u) ≤ (24*n + 16)
              · refine ⟨1,0,0,1,?_⟩
                unfold CarryBudget mass
                omega
              · by_cases h14 : (q + u + j) ≤ (44*n + 33)
                · refine ⟨0,1,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨0,0,1,1,?_⟩
                  unfold CarryBudget mass
                  omega
            · by_cases h15 : (v + j) ≥ (30*n + 25)
              · refine ⟨0,2,-1,0,?_⟩
                unfold CarryBudget mass
                omega
              · by_cases h16 : (q + j) ≤ (29*n + 22)
                · refine ⟨0,1,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨0,0,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
          · by_cases h17 : (u + j) ≥ (30*n + 24)
            · refine ⟨0,0,1,1,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h18 : (q + j) ≤ (29*n + 22)
              · refine ⟨0,1,0,0,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,0,0,1,?_⟩
                unfold CarryBudget mass
                omega
        · refine ⟨0,0,1,1,?_⟩
          unfold CarryBudget mass
          omega
      · by_cases h19 : (q + u) ≥ (25*n + 20)
        · by_cases h20 : (j) ≤ (19*n + 16)
          · by_cases h21 : (q + u + j) ≥ (30*n + 26)
            · by_cases h22 : (q + v + u) ≥ (30*n + 22)
              · by_cases h23 : (v + j) ≤ (24*n + 18)
                · refine ⟨1,0,1,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · by_cases h24 : (q + u + j) ≤ (44*n + 33)
                  · refine ⟨0,1,0,0,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨0,0,1,1,?_⟩
                    unfold CarryBudget mass
                    omega
              · by_cases h25 : (u + j) ≥ (30*n + 24)
                · refine ⟨0,0,1,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · by_cases h26 : (q + u) ≤ (29*n + 21)
                  · refine ⟨0,1,0,0,?_⟩
                    unfold CarryBudget mass
                    omega
                  · by_cases h27 : (q + v + j) ≤ (14*n + 11)
                    · refine ⟨0,0,1,0,?_⟩
                      unfold CarryBudget mass
                      omega
                    · omega
            · by_cases h28 : (v + u) ≥ (30*n + 24)
              · by_cases h29 : (v + u + j) ≥ (30*n + 25)
                · refine ⟨0,2,0,-1,?_⟩
                  unfold CarryBudget mass
                  omega
                · by_cases h30 : (q + u) ≤ (29*n + 21)
                  · refine ⟨0,1,0,0,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨0,0,1,0,?_⟩
                    unfold CarryBudget mass
                    omega
              · by_cases h31 : (q + u) ≤ (29*n + 21)
                · refine ⟨0,1,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨0,0,1,0,?_⟩
                  unfold CarryBudget mass
                  omega
          · refine ⟨0,0,1,1,?_⟩
            unfold CarryBudget mass
            omega
        · by_cases h32 : (q + u + j) ≤ (44*n + 33)
          · refine ⟨0,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨0,0,1,1,?_⟩
            unfold CarryBudget mass
            omega
    · by_cases h33 : (u + j) ≥ (30*n + 24)
      · refine ⟨0,0,1,1,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h34 : (v + j) ≥ (30*n + 25)
        · refine ⟨0,2,-1,0,?_⟩
          unfold CarryBudget mass
          omega
        · by_cases h35 : (q + u + j) ≥ (30*n + 26)
          · by_cases h36 : (q + j) ≤ (14*n + 12)
            · by_cases h37 : (q + v + j) ≤ (14*n + 11)
              · refine ⟨0,0,1,0,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,1,0,0,?_⟩
                unfold CarryBudget mass
                omega
            · by_cases h38 : (q + j) ≤ (29*n + 22)
              · refine ⟨0,1,0,0,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,0,0,1,?_⟩
                unfold CarryBudget mass
                omega
          · by_cases h39 : (v + u) ≤ (24*n + 17)
            · by_cases h40 : (j) ≤ (19*n + 15)
              · by_cases h41 : (v + u + j) ≥ (15*n + 13)
                · by_cases h42 : (q + u) ≤ (29*n + 21)
                  · by_cases h43 : (v + j) ≥ (2)
                    · by_cases h44 : (v + u) ≥ (1)
                      · refine ⟨0,1,0,0,?_⟩
                        unfold CarryBudget mass
                        omega
                      · refine ⟨0,0,0,1,?_⟩
                        unfold CarryBudget mass
                        omega
                    · refine ⟨0,0,1,0,?_⟩
                      unfold CarryBudget mass
                      omega
                  · refine ⟨0,0,1,0,?_⟩
                    unfold CarryBudget mass
                    omega
                · by_cases h45 : (q + v + u + j) ≥ (5*n + 6)
                  · by_cases h46 : (q + u + j) ≥ (3)
                    · by_cases h47 : (q + v + j) ≥ (2)
                      · by_cases h48 : (q + v + u) ≥ (1)
                        · refine ⟨1,0,0,0,?_⟩
                          unfold CarryBudget mass
                          omega
                        · refine ⟨0,0,0,1,?_⟩
                          unfold CarryBudget mass
                          omega
                      · refine ⟨0,0,1,0,?_⟩
                        unfold CarryBudget mass
                        omega
                    · refine ⟨0,2,-1,-1,?_⟩
                      unfold CarryBudget mass
                      omega
                  · refine ⟨0,0,0,0,?_⟩
                    unfold CarryBudget mass
                    omega
              · by_cases h49 : (v + u) ≤ (14*n + 10)
                · by_cases h50 : (q + v + u) ≤ (14*n + 10)
                  · refine ⟨0,0,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨0,1,0,0,?_⟩
                    unfold CarryBudget mass
                    omega
                · refine ⟨0,1,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
            · by_cases h51 : (v + j) ≤ (14*n + 11)
              · by_cases h52 : (q + v) ≤ (14*n + 10)
                · by_cases h53 : (q + v + j) ≤ (14*n + 11)
                  · refine ⟨0,0,1,0,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨0,1,0,0,?_⟩
                    unfold CarryBudget mass
                    omega
                · refine ⟨0,1,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
              · refine ⟨0,1,0,0,?_⟩
                unfold CarryBudget mass
                omega

set_option maxHeartbeats 5000000 in
theorem box_22_0_1 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (6*n + 4) ≤ q ∧ q ≤ (6*n + 4))
    (vb : (0) ≤ v ∧ v ≤ (7*n + 4))
    (ub : (0) ≤ u ∧ u ≤ (30*n + 21))
    (jb : (0) ≤ j ∧ j ≤ (30*n + 22))
    : HasCarry (30*n + 22) (30*n + 23) (15*n + 11) (15*n + 12) (20*n + 15) (5*n + 3) (5*n + 4) (5*n + 5) (16*n + 11) q v u j := by
  by_cases h0 : (u + j) ≥ (30*n + 24)
  · refine ⟨0,0,1,1,?_⟩
    unfold CarryBudget mass
    omega
  · by_cases h1 : (q + v + j) ≤ (14*n + 11)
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
    · by_cases h4 : (q + v + u) ≤ (14*n + 10)
      · refine ⟨0,0,0,1,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h5 : (q + u) ≤ (29*n + 21)
        · by_cases h6 : (q + j) ≤ (29*n + 22)
          · by_cases h7 : (v + u + j) ≥ (15*n + 13)
            · refine ⟨0,1,0,0,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨1,0,0,0,?_⟩
              unfold CarryBudget mass
              omega
          · refine ⟨1,0,0,1,?_⟩
            unfold CarryBudget mass
            omega
        · refine ⟨1,0,1,0,?_⟩
          unfold CarryBudget mass
          omega

set_option maxHeartbeats 5000000 in
theorem box_22_0_2 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (6*n + 4) ≤ q ∧ q ≤ (6*n + 4))
    (vb : (7*n + 5) ≤ v ∧ v ≤ (7*n + 5))
    (ub : (0) ≤ u ∧ u ≤ (23*n + 17))
    (jb : (0) ≤ j ∧ j ≤ (30*n + 22))
    : HasCarry (30*n + 22) (30*n + 23) (15*n + 11) (15*n + 12) (20*n + 15) (5*n + 3) (5*n + 4) (5*n + 5) (16*n + 11) q v u j := by
  by_cases h0 : (u + j) ≥ (30*n + 24)
  · refine ⟨0,0,1,1,?_⟩
    unfold CarryBudget mass
    omega
  · by_cases h1 : (v + u + j) ≥ (15*n + 13)
    · by_cases h2 : (q + j) ≤ (29*n + 22)
      · refine ⟨0,1,0,0,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h3 : (q + v + u) ≤ (14*n + 10)
        · refine ⟨0,0,0,1,?_⟩
          unfold CarryBudget mass
          omega
        · refine ⟨1,0,0,1,?_⟩
          unfold CarryBudget mass
          omega
    · refine ⟨1,0,0,0,?_⟩
      unfold CarryBudget mass
      omega

set_option maxHeartbeats 5000000 in
theorem box_22_0_3 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (6*n + 4) ≤ q ∧ q ≤ (6*n + 4))
    (vb : (7*n + 5) ≤ v ∧ v ≤ (7*n + 5))
    (ub : (23*n + 18) ≤ u ∧ u ≤ (23*n + 18))
    (jb : (0) ≤ j ∧ j ≤ (n + 2))
    : HasCarry (30*n + 22) (30*n + 23) (15*n + 11) (15*n + 12) (20*n + 15) (5*n + 3) (5*n + 4) (5*n + 5) (16*n + 11) q v u j := by
  refine ⟨0,0,1,0,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem box_22_0_4 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (0) ≤ q ∧ q ≤ (6*n + 3))
    (vb : (0) ≤ v ∧ v ≤ (15*n + 10))
    (ub : (30*n + 22) ≤ u ∧ u ≤ (30*n + 22))
    (jb : (0) ≤ j ∧ j ≤ (0))
    : HasCarry (30*n + 22) (30*n + 23) (15*n + 11) (15*n + 12) (20*n + 15) (5*n + 3) (5*n + 4) (5*n + 5) (16*n + 11) q v u j := by
  by_cases h0 : (q + v + u + j) ≥ (35*n + 28)
  · by_cases h1 : (q + u + j) ≥ (30*n + 26)
    · refine ⟨1,0,1,0,?_⟩
      unfold CarryBudget mass
      omega
    · refine ⟨0,2,0,-1,?_⟩
      unfold CarryBudget mass
      omega
  · refine ⟨0,0,1,0,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem box_22_0_5 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (6*n + 4) ≤ q ∧ q ≤ (6*n + 4))
    (vb : (0) ≤ v ∧ v ≤ (7*n + 4))
    (ub : (30*n + 22) ≤ u ∧ u ≤ (30*n + 22))
    (jb : (0) ≤ j ∧ j ≤ (0))
    : HasCarry (30*n + 22) (30*n + 23) (15*n + 11) (15*n + 12) (20*n + 15) (5*n + 3) (5*n + 4) (5*n + 5) (16*n + 11) q v u j := by
  refine ⟨0,0,1,0,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem box_22_0_6 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (0) ≤ q ∧ q ≤ (6*n + 3))
    (vb : (15*n + 11) ≤ v ∧ v ≤ (15*n + 11))
    (ub : (0) ≤ u ∧ u ≤ (15*n + 10))
    (jb : (0) ≤ j ∧ j ≤ (30*n + 22))
    : HasCarry (30*n + 22) (30*n + 23) (15*n + 11) (15*n + 12) (20*n + 15) (5*n + 3) (5*n + 4) (5*n + 5) (16*n + 11) q v u j := by
  by_cases h0 : (u + j) ≥ (30*n + 24)
  · refine ⟨0,1,0,1,?_⟩
    unfold CarryBudget mass
    omega
  · by_cases h1 : (q + j) ≤ (29*n + 22)
    · by_cases h2 : (u + j) ≥ (2)
      · refine ⟨0,1,0,0,?_⟩
        unfold CarryBudget mass
        omega
      · refine ⟨0,2,-1,-1,?_⟩
        unfold CarryBudget mass
        omega
    · refine ⟨0,2,-1,0,?_⟩
      unfold CarryBudget mass
      omega

set_option maxHeartbeats 5000000 in
theorem box_22_0_7 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (0) ≤ q ∧ q ≤ (6*n + 3))
    (vb : (15*n + 11) ≤ v ∧ v ≤ (15*n + 11))
    (ub : (15*n + 11) ≤ u ∧ u ≤ (15*n + 11))
    (jb : (0) ≤ j ∧ j ≤ (15*n + 11))
    : HasCarry (30*n + 22) (30*n + 23) (15*n + 11) (15*n + 12) (20*n + 15) (5*n + 3) (5*n + 4) (5*n + 5) (16*n + 11) q v u j := by
  refine ⟨0,1,0,0,?_⟩
  unfold CarryBudget mass
  omega

end A369819
