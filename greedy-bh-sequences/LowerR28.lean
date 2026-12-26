module

public import CoverBudget

@[expose] public section

namespace A369819

set_option maxHeartbeats 5000000 in
theorem box_28_1_0 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (0) ≤ q ∧ q ≤ (20*n + 18))
    (vb : (0) ≤ v ∧ v ≤ (15*n + 13))
    (ub : (0) ≤ u ∧ u ≤ (30*n + 27))
    (jb : (0) ≤ j ∧ j ≤ (30*n + 28))
    : HasCarry (30*n + 28) (30*n + 29) (15*n + 14) (15*n + 15) (20*n + 19) (5*n + 4) (5*n + 5) (5*n + 6) (16*n + 14) q v u j := by
  by_cases h0 : (q + v + u + j) ≥ (65*n + 63)
  · by_cases h1 : (u + j) ≤ (54*n + 53)
    · refine ⟨1,1,0,0,?_⟩
      unfold CarryBudget mass
      omega
    · by_cases h2 : (q + u + j) ≥ (60*n + 60)
      · refine ⟨1,0,1,1,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h3 : (v + u + j) ≥ (60*n + 59)
        · refine ⟨0,2,0,0,?_⟩
          unfold CarryBudget mass
          omega
        · refine ⟨0,0,1,1,?_⟩
          unfold CarryBudget mass
          omega
  · by_cases h4 : (q + v + u + j) ≥ (50*n + 49)
    · by_cases h5 : (q + v) ≥ (10*n + 9)
      · by_cases h6 : (v + j) ≥ (10*n + 12)
        · by_cases h7 : (q + v + j) ≥ (30*n + 30)
          · by_cases h8 : (v + u) ≥ (10*n + 10)
            · by_cases h9 : (q + v + u) ≥ (30*n + 28)
              · by_cases h10 : (u + j) ≤ (54*n + 53)
                · refine ⟨1,1,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨0,0,1,1,?_⟩
                  unfold CarryBudget mass
                  omega
              · by_cases h11 : (v + u) ≤ (24*n + 21)
                · by_cases h12 : (u) ≤ (19*n + 17)
                  · refine ⟨1,0,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨0,0,1,1,?_⟩
                    unfold CarryBudget mass
                    omega
                · by_cases h13 : (v + j) ≥ (30*n + 31)
                  · by_cases h14 : (v + u + j) ≥ (45*n + 44)
                    · refine ⟨0,1,0,1,?_⟩
                      unfold CarryBudget mass
                      omega
                    · refine ⟨0,1,0,0,?_⟩
                      unfold CarryBudget mass
                      omega
                  · by_cases h15 : (q + v) ≤ (14*n + 13)
                    · refine ⟨0,0,1,1,?_⟩
                      unfold CarryBudget mass
                      omega
                    · refine ⟨0,1,0,0,?_⟩
                      unfold CarryBudget mass
                      omega
            · refine ⟨1,0,0,1,?_⟩
              unfold CarryBudget mass
              omega
          · by_cases h16 : (v + j) ≤ (24*n + 23)
            · by_cases h17 : (j) ≤ (19*n + 20)
              · refine ⟨1,0,1,0,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,0,1,1,?_⟩
                unfold CarryBudget mass
                omega
            · by_cases h18 : (v + u) ≥ (30*n + 28)
              · by_cases h19 : (u + j) ≥ (30*n + 31)
                · by_cases h20 : (v + u + j) ≥ (45*n + 44)
                  · refine ⟨0,1,1,0,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨0,1,0,0,?_⟩
                    unfold CarryBudget mass
                    omega
                · refine ⟨0,1,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
              · by_cases h21 : (q + v) ≤ (14*n + 13)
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
    · by_cases h22 : (q + v + u + j) ≥ (35*n + 35)
      · by_cases h23 : (q + j) ≥ (25*n + 27)
        · by_cases h24 : (u) ≤ (19*n + 17)
          · by_cases h25 : (q + v + j) ≥ (30*n + 31)
            · by_cases h26 : (q + u + j) ≥ (30*n + 31)
              · by_cases h27 : (v + u) ≤ (24*n + 21)
                · refine ⟨1,0,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · by_cases h28 : (v + j) ≤ (24*n + 23)
                  · refine ⟨1,0,1,0,?_⟩
                    unfold CarryBudget mass
                    omega
                  · by_cases h29 : (q + v) ≤ (14*n + 13)
                    · refine ⟨0,0,1,1,?_⟩
                      unfold CarryBudget mass
                      omega
                    · by_cases h30 : (q) ≤ (14*n + 13)
                      · by_cases h31 : (q + u + j) ≤ (44*n + 42)
                        · refine ⟨0,1,0,0,?_⟩
                          unfold CarryBudget mass
                          omega
                        · omega
                      · refine ⟨1,2,-1,-1,?_⟩
                        unfold CarryBudget mass
                        omega
              · by_cases h32 : (v + j) ≥ (30*n + 31)
                · by_cases h33 : (q) ≤ (14*n + 12)
                  · by_cases h34 : (q + u) ≤ (14*n + 12)
                    · refine ⟨0,2,-1,0,?_⟩
                      unfold CarryBudget mass
                      omega
                    · by_cases h35 : (u) ≤ (4*n + 4)
                      · refine ⟨1,1,-1,0,?_⟩
                        unfold CarryBudget mass
                        omega
                      · refine ⟨0,1,0,0,?_⟩
                        unfold CarryBudget mass
                        omega
                  · refine ⟨1,1,-1,0,?_⟩
                    unfold CarryBudget mass
                    omega
                · by_cases h36 : (q) ≤ (14*n + 13)
                  · by_cases h37 : (q + j) ≤ (29*n + 28)
                    · refine ⟨0,1,0,0,?_⟩
                      unfold CarryBudget mass
                      omega
                    · by_cases h38 : (u + j) ≤ (24*n + 24)
                      · refine ⟨1,1,-1,0,?_⟩
                        unfold CarryBudget mass
                        omega
                      · refine ⟨0,0,0,1,?_⟩
                        unfold CarryBudget mass
                        omega
                  · by_cases h39 : (u) ≤ (4*n + 4)
                    · refine ⟨1,1,-1,0,?_⟩
                      unfold CarryBudget mass
                      omega
                    · by_cases h40 : (v + j) ≤ (24*n + 23)
                      · refine ⟨1,0,0,0,?_⟩
                        unfold CarryBudget mass
                        omega
                      · by_cases h41 : (q + v + u) ≥ (30*n + 29)
                        · refine ⟨1,2,-1,-1,?_⟩
                          unfold CarryBudget mass
                          omega
                        · omega
            · by_cases h42 : (u + j) ≥ (30*n + 30)
              · by_cases h43 : (q + v) ≤ (14*n + 13)
                · refine ⟨0,0,1,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · by_cases h44 : (v) ≤ (4*n + 2)
                  · refine ⟨1,-1,1,1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · by_cases h45 : (q + u) ≥ (25*n + 25)
                    · by_cases h46 : (q + v + u) ≥ (30*n + 28)
                      · refine ⟨1,0,1,0,?_⟩
                        unfold CarryBudget mass
                        omega
                      · refine ⟨0,1,0,0,?_⟩
                        unfold CarryBudget mass
                        omega
                    · refine ⟨0,1,0,0,?_⟩
                      unfold CarryBudget mass
                      omega
              · by_cases h47 : (q + u) ≤ (29*n + 27)
                · by_cases h48 : (q) ≤ (14*n + 13)
                  · by_cases h49 : (q + j) ≤ (29*n + 28)
                    · refine ⟨0,1,0,0,?_⟩
                      unfold CarryBudget mass
                      omega
                    · by_cases h50 : (v + j) ≤ (24*n + 23)
                      · refine ⟨1,-1,1,1,?_⟩
                        unfold CarryBudget mass
                        omega
                      · refine ⟨0,0,0,1,?_⟩
                        unfold CarryBudget mass
                        omega
                  · by_cases h51 : (v) ≤ (4*n + 2)
                    · refine ⟨1,-1,1,1,?_⟩
                      unfold CarryBudget mass
                      omega
                    · by_cases h52 : (u + j) ≤ (24*n + 24)
                      · refine ⟨1,0,0,0,?_⟩
                        unfold CarryBudget mass
                        omega
                      · refine ⟨1,0,1,0,?_⟩
                        unfold CarryBudget mass
                        omega
                · by_cases h53 : (v) ≤ (4*n + 2)
                  · refine ⟨1,-1,1,1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨1,0,1,0,?_⟩
                    unfold CarryBudget mass
                    omega
          · by_cases h54 : (q + v + u) ≥ (30*n + 28)
            · by_cases h55 : (v + j) ≤ (24*n + 23)
              · by_cases h56 : (q + u) ≥ (25*n + 25)
                · by_cases h57 : (j) ≤ (19*n + 20)
                  · refine ⟨1,0,1,0,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨0,0,1,1,?_⟩
                    unfold CarryBudget mass
                    omega
                · omega
              · refine ⟨0,0,1,1,?_⟩
                unfold CarryBudget mass
                omega
            · refine ⟨0,0,1,1,?_⟩
              unfold CarryBudget mass
              omega
        · by_cases h58 : (q + u) ≥ (25*n + 25)
          · by_cases h59 : (j) ≤ (19*n + 20)
            · by_cases h60 : (q + u + j) ≥ (30*n + 32)
              · by_cases h61 : (q + v + u) ≥ (30*n + 28)
                · by_cases h62 : (v + j) ≤ (24*n + 23)
                  · refine ⟨1,0,1,0,?_⟩
                    unfold CarryBudget mass
                    omega
                  · by_cases h63 : (q + v) ≤ (14*n + 13)
                    · refine ⟨0,0,1,1,?_⟩
                      unfold CarryBudget mass
                      omega
                    · by_cases h64 : (q) ≤ (14*n + 13)
                      · by_cases h65 : (q + u + j) ≤ (44*n + 42)
                        · refine ⟨0,1,0,0,?_⟩
                          unfold CarryBudget mass
                          omega
                        · omega
                      · refine ⟨1,2,-1,-1,?_⟩
                        unfold CarryBudget mass
                        omega
                · by_cases h66 : (u + j) ≥ (30*n + 30)
                  · by_cases h67 : (q + v) ≤ (14*n + 13)
                    · refine ⟨0,0,1,1,?_⟩
                      unfold CarryBudget mass
                      omega
                    · refine ⟨0,1,0,0,?_⟩
                      unfold CarryBudget mass
                      omega
                  · by_cases h68 : (q) ≤ (14*n + 13)
                    · by_cases h69 : (q + u) ≤ (29*n + 27)
                      · refine ⟨0,1,0,0,?_⟩
                        unfold CarryBudget mass
                        omega
                      · by_cases h70 : (v + u) ≤ (24*n + 20)
                        · refine ⟨1,-1,1,1,?_⟩
                          unfold CarryBudget mass
                          omega
                        · refine ⟨0,0,1,0,?_⟩
                          unfold CarryBudget mass
                          omega
                    · by_cases h71 : (u + j) ≤ (24*n + 24)
                      · refine ⟨1,0,0,0,?_⟩
                        unfold CarryBudget mass
                        omega
                      · refine ⟨1,-1,1,1,?_⟩
                        unfold CarryBudget mass
                        omega
              · by_cases h72 : (v + u) ≥ (30*n + 30)
                · by_cases h73 : (q) ≤ (14*n + 12)
                  · by_cases h74 : (q + j) ≤ (14*n + 13)
                    · by_cases h75 : (v + u + j) ≥ (30*n + 31)
                      · refine ⟨0,2,0,-1,?_⟩
                        unfold CarryBudget mass
                        omega
                      · by_cases h76 : (u + j) ≤ (24*n + 25)
                        · refine ⟨1,1,0,-1,?_⟩
                          unfold CarryBudget mass
                          omega
                        · refine ⟨0,0,1,0,?_⟩
                          unfold CarryBudget mass
                          omega
                    · by_cases h77 : (j) ≤ (4*n + 5)
                      · refine ⟨1,1,0,-1,?_⟩
                        unfold CarryBudget mass
                        omega
                      · refine ⟨0,1,0,0,?_⟩
                        unfold CarryBudget mass
                        omega
                  · refine ⟨1,1,0,-1,?_⟩
                    unfold CarryBudget mass
                    omega
                · by_cases h78 : (q) ≤ (14*n + 13)
                  · by_cases h79 : (q + u) ≤ (29*n + 27)
                    · refine ⟨0,1,0,0,?_⟩
                      unfold CarryBudget mass
                      omega
                    · by_cases h80 : (u + j) ≤ (24*n + 25)
                      · refine ⟨1,1,0,-1,?_⟩
                        unfold CarryBudget mass
                        omega
                      · refine ⟨0,0,1,0,?_⟩
                        unfold CarryBudget mass
                        omega
                  · by_cases h81 : (j) ≤ (4*n + 5)
                    · refine ⟨1,1,0,-1,?_⟩
                      unfold CarryBudget mass
                      omega
                    · by_cases h82 : (v + u) ≤ (24*n + 22)
                      · refine ⟨1,0,0,0,?_⟩
                        unfold CarryBudget mass
                        omega
                      · refine ⟨1,2,-1,-1,?_⟩
                        unfold CarryBudget mass
                        omega
            · refine ⟨0,0,1,1,?_⟩
              unfold CarryBudget mass
              omega
          · by_cases h83 : (q + u + j) ≤ (44*n + 42)
            · by_cases h84 : (q) ≤ (14*n + 13)
              · refine ⟨0,1,0,0,?_⟩
                unfold CarryBudget mass
                omega
              · by_cases h85 : (v + u + j) ≤ (29*n + 28)
                · by_cases h86 : (v + j) ≤ (24*n + 23)
                  · by_cases h87 : (v + u) ≤ (24*n + 22)
                    · refine ⟨1,0,0,0,?_⟩
                      unfold CarryBudget mass
                      omega
                    · by_cases h88 : (j) ≤ (4*n + 5)
                      · refine ⟨1,1,0,-1,?_⟩
                        unfold CarryBudget mass
                        omega
                      · refine ⟨1,2,-1,-1,?_⟩
                        unfold CarryBudget mass
                        omega
                  · by_cases h89 : (u) ≤ (4*n + 4)
                    · refine ⟨1,1,-1,0,?_⟩
                      unfold CarryBudget mass
                      omega
                    · refine ⟨1,2,-1,-1,?_⟩
                      unfold CarryBudget mass
                      omega
                · by_cases h90 : (q + v) ≥ (25*n + 23)
                  · refine ⟨1,2,-1,-1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨2,0,0,0,?_⟩
                    unfold CarryBudget mass
                    omega
            · refine ⟨0,0,1,1,?_⟩
              unfold CarryBudget mass
              omega
      · by_cases h91 : (v + u) ≤ (24*n + 22)
        · by_cases h92 : (v + j) ≤ (24*n + 23)
          · by_cases h93 : (u + j) ≤ (24*n + 24)
            · by_cases h94 : (v + u + j) ≤ (29*n + 28)
              · by_cases h95 : (q + v + u + j) ≥ (5*n + 7)
                · by_cases h96 : (u) ≤ (19*n + 18)
                  · by_cases h97 : (j) ≤ (19*n + 19)
                    · by_cases h98 : (q + u + j) ≥ (3)
                      · by_cases h99 : (q + v + j) ≥ (2)
                        · by_cases h100 : (q + v + u) ≥ (1)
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
                    · by_cases h101 : (q + j) ≤ (29*n + 28)
                      · by_cases h102 : (v + u) ≥ (1)
                        · refine ⟨0,1,0,0,?_⟩
                          unfold CarryBudget mass
                          omega
                        · refine ⟨0,0,0,1,?_⟩
                          unfold CarryBudget mass
                          omega
                      · by_cases h103 : (q + u) ≥ (10*n + 11)
                        · by_cases h104 : (v) ≤ (4*n + 2)
                          · by_cases h105 : (q + u + j) ≥ (30*n + 32)
                            · refine ⟨1,-1,1,1,?_⟩
                              unfold CarryBudget mass
                              omega
                            · by_cases h106 : (q + v + u) ≤ (14*n + 13)
                              · refine ⟨0,0,0,1,?_⟩
                                unfold CarryBudget mass
                                omega
                              · refine ⟨1,1,-1,0,?_⟩
                                unfold CarryBudget mass
                                omega
                          · refine ⟨1,1,-1,0,?_⟩
                            unfold CarryBudget mass
                            omega
                        · by_cases h107 : (q + v + u) ≤ (14*n + 13)
                          · refine ⟨0,0,0,1,?_⟩
                            unfold CarryBudget mass
                            omega
                          · refine ⟨1,1,-1,0,?_⟩
                            unfold CarryBudget mass
                            omega
                  · by_cases h108 : (q + v) ≤ (14*n + 13)
                    · by_cases h109 : (q + v + j) ≤ (14*n + 14)
                      · refine ⟨0,0,1,0,?_⟩
                        unfold CarryBudget mass
                        omega
                      · by_cases h110 : (q + u) ≤ (29*n + 27)
                        · refine ⟨0,1,0,0,?_⟩
                          unfold CarryBudget mass
                          omega
                        · by_cases h111 : (q + v + u) ≥ (30*n + 29)
                          · by_cases h112 : (j) ≤ (4*n + 5)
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
            · by_cases h113 : (q + u) ≤ (29*n + 27)
              · by_cases h114 : (q + j) ≤ (29*n + 28)
                · refine ⟨0,1,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · by_cases h115 : (q + u) ≤ (14*n + 13)
                  · by_cases h116 : (q + v + u) ≤ (14*n + 13)
                    · refine ⟨0,0,0,1,?_⟩
                      unfold CarryBudget mass
                      omega
                    · refine ⟨1,-1,1,1,?_⟩
                      unfold CarryBudget mass
                      omega
                  · refine ⟨1,-1,1,1,?_⟩
                    unfold CarryBudget mass
                    omega
              · by_cases h117 : (q + v + j) ≤ (14*n + 14)
                · refine ⟨0,0,1,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨1,-1,1,1,?_⟩
                  unfold CarryBudget mass
                  omega
          · by_cases h118 : (q + j) ≤ (29*n + 28)
            · by_cases h119 : (v + u) ≥ (1)
              · refine ⟨0,1,0,0,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,0,0,1,?_⟩
                unfold CarryBudget mass
                omega
            · by_cases h120 : (q + v + u) ≤ (14*n + 13)
              · refine ⟨0,0,0,1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨1,1,-1,0,?_⟩
                unfold CarryBudget mass
                omega
        · by_cases h121 : (q + v) ≤ (14*n + 13)
          · by_cases h122 : (v + j) ≤ (14*n + 14)
            · by_cases h123 : (q + v + j) ≤ (14*n + 14)
              · refine ⟨0,0,1,0,?_⟩
                unfold CarryBudget mass
                omega
              · by_cases h124 : (q + u) ≤ (29*n + 27)
                · refine ⟨0,1,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨1,1,0,-1,?_⟩
                  unfold CarryBudget mass
                  omega
            · refine ⟨0,1,0,0,?_⟩
              unfold CarryBudget mass
              omega
          · by_cases h125 : (q + u) ≤ (29*n + 27)
            · refine ⟨0,1,0,0,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨1,1,0,-1,?_⟩
              unfold CarryBudget mass
              omega

set_option maxHeartbeats 5000000 in
theorem box_28_1_1 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (0) ≤ q ∧ q ≤ (20*n + 18))
    (vb : (0) ≤ v ∧ v ≤ (15*n + 13))
    (ub : (30*n + 28) ≤ u ∧ u ≤ (30*n + 28))
    (jb : (0) ≤ j ∧ j ≤ (0))
    : HasCarry (30*n + 28) (30*n + 29) (15*n + 14) (15*n + 15) (20*n + 19) (5*n + 4) (5*n + 5) (5*n + 6) (16*n + 14) q v u j := by
  by_cases h0 : (q + v + u + j) ≥ (35*n + 35)
  · by_cases h1 : (q + u + j) ≥ (30*n + 32)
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
theorem box_28_1_2 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (0) ≤ q ∧ q ≤ (20*n + 18))
    (vb : (15*n + 14) ≤ v ∧ v ≤ (15*n + 14))
    (ub : (0) ≤ u ∧ u ≤ (15*n + 13))
    (jb : (0) ≤ j ∧ j ≤ (30*n + 28))
    : HasCarry (30*n + 28) (30*n + 29) (15*n + 14) (15*n + 15) (20*n + 19) (5*n + 4) (5*n + 5) (5*n + 6) (16*n + 14) q v u j := by
  by_cases h0 : (q + v + u + j) ≥ (50*n + 49)
  · by_cases h1 : (q + v + u) ≥ (30*n + 28)
    · refine ⟨1,1,0,0,?_⟩
      unfold CarryBudget mass
      omega
    · by_cases h2 : (v + u) ≤ (24*n + 21)
      · refine ⟨1,0,0,1,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h3 : (u + j) ≥ (30*n + 30)
        · refine ⟨0,1,0,1,?_⟩
          unfold CarryBudget mass
          omega
        · refine ⟨0,1,0,0,?_⟩
          unfold CarryBudget mass
          omega
  · by_cases h4 : (q + v + u + j) ≥ (35*n + 35)
    · by_cases h5 : (q + v + u) ≥ (30*n + 29)
      · by_cases h6 : (u + j) ≤ (24*n + 25)
        · by_cases h7 : (j) ≤ (4*n + 5)
          · refine ⟨1,1,0,-1,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h8 : (q + v) ≥ (25*n + 23)
            · by_cases h9 : (j) ≤ (19*n + 19)
              · by_cases h10 : (q + v + j) ≥ (30*n + 29)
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
        · by_cases h11 : (q + j) ≤ (29*n + 28)
          · refine ⟨0,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨1,0,0,1,?_⟩
            unfold CarryBudget mass
            omega
      · by_cases h12 : (q + j) ≤ (29*n + 28)
        · by_cases h13 : (q) ≤ (14*n + 13)
          · refine ⟨0,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨1,1,-1,0,?_⟩
            unfold CarryBudget mass
            omega
        · by_cases h14 : (q + u + j) ≥ (30*n + 31)
          · refine ⟨1,0,0,1,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h15 : (u + j) ≤ (24*n + 24)
            · refine ⟨1,1,-1,0,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,2,-1,0,?_⟩
              unfold CarryBudget mass
              omega
    · by_cases h16 : (v + j) ≤ (24*n + 23)
      · by_cases h17 : (v + u + j) ≤ (29*n + 28)
        · by_cases h18 : (v + u) ≤ (24*n + 22)
          · by_cases h19 : (q + u + j) ≥ (3)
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
theorem box_28_1_3 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (0) ≤ q ∧ q ≤ (20*n + 18))
    (vb : (15*n + 14) ≤ v ∧ v ≤ (15*n + 14))
    (ub : (15*n + 14) ≤ u ∧ u ≤ (15*n + 14))
    (jb : (0) ≤ j ∧ j ≤ (15*n + 14))
    : HasCarry (30*n + 28) (30*n + 29) (15*n + 14) (15*n + 15) (20*n + 19) (5*n + 4) (5*n + 5) (5*n + 6) (16*n + 14) q v u j := by
  by_cases h0 : (q + u + j) ≥ (30*n + 32)
  · by_cases h1 : (q + v + u + j) ≥ (50*n + 49)
    · refine ⟨1,1,0,0,?_⟩
      unfold CarryBudget mass
      omega
    · by_cases h2 : (q + u) ≥ (25*n + 25)
      · by_cases h3 : (v + j) ≤ (24*n + 23)
        · refine ⟨1,0,1,0,?_⟩
          unfold CarryBudget mass
          omega
        · refine ⟨0,1,0,0,?_⟩
          unfold CarryBudget mass
          omega
      · refine ⟨0,1,0,0,?_⟩
        unfold CarryBudget mass
        omega
  · by_cases h4 : (q) ≤ (14*n + 13)
    · refine ⟨0,1,0,0,?_⟩
      unfold CarryBudget mass
      omega
    · refine ⟨1,1,0,-1,?_⟩
      unfold CarryBudget mass
      omega

set_option maxHeartbeats 5000000 in
theorem box_28_1_4 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (20*n + 19) ≤ q ∧ q ≤ (20*n + 19))
    (vb : (0) ≤ v ∧ v ≤ (5*n + 3))
    (ub : (0) ≤ u ∧ u ≤ (30*n + 27))
    (jb : (0) ≤ j ∧ j ≤ (30*n + 28))
    : HasCarry (30*n + 28) (30*n + 29) (15*n + 14) (15*n + 15) (20*n + 19) (5*n + 4) (5*n + 5) (5*n + 6) (16*n + 14) q v u j := by
  by_cases h0 : (v + u + j) ≥ (30*n + 31)
  · by_cases h1 : (v + j) ≥ (10*n + 12)
    · by_cases h2 : (v + u) ≥ (10*n + 10)
      · by_cases h3 : (q + u + j) ≤ (74*n + 71)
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
    · by_cases h5 : (q + j) ≥ (35*n + 38)
      · refine ⟨1,0,0,1,?_⟩
        unfold CarryBudget mass
        omega
      · refine ⟨1,0,0,0,?_⟩
        unfold CarryBudget mass
        omega
    · by_cases h6 : (q + u + j) ≥ (30*n + 32)
      · by_cases h7 : (v + u) ≤ (24*n + 20)
        · by_cases h8 : (v + j) ≤ (24*n + 23)
          · by_cases h9 : (v) ≤ (4*n + 2)
            · refine ⟨1,-1,1,1,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h10 : (q + u) ≤ (24*n + 22)
              · refine ⟨1,1,-1,0,?_⟩
                unfold CarryBudget mass
                omega
              · by_cases h11 : (q + v + j) ≥ (30*n + 31)
                · by_cases h12 : (q + v + u + j) ≥ (40*n + 41)
                  · by_cases h13 : (q + v + u) ≥ (30*n + 29)
                    · refine ⟨2,0,0,0,?_⟩
                      unfold CarryBudget mass
                      omega
                    · refine ⟨1,0,0,1,?_⟩
                      unfold CarryBudget mass
                      omega
                  · refine ⟨1,0,0,0,?_⟩
                    unfold CarryBudget mass
                    omega
                · by_cases h14 : (q + u) ≥ (35*n + 36)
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
theorem box_28_1_5 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (20*n + 19) ≤ q ∧ q ≤ (20*n + 19))
    (vb : (0) ≤ v ∧ v ≤ (5*n + 3))
    (ub : (30*n + 28) ≤ u ∧ u ≤ (30*n + 28))
    (jb : (0) ≤ j ∧ j ≤ (0))
    : HasCarry (30*n + 28) (30*n + 29) (15*n + 14) (15*n + 15) (20*n + 19) (5*n + 4) (5*n + 5) (5*n + 6) (16*n + 14) q v u j := by
  refine ⟨1,0,1,0,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem box_28_1_6 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (20*n + 19) ≤ q ∧ q ≤ (20*n + 19))
    (vb : (5*n + 4) ≤ v ∧ v ≤ (5*n + 4))
    (ub : (0) ≤ u ∧ u ≤ (5*n + 4))
    (jb : (0) ≤ j ∧ j ≤ (30*n + 28))
    : HasCarry (30*n + 28) (30*n + 29) (15*n + 14) (15*n + 15) (20*n + 19) (5*n + 4) (5*n + 5) (5*n + 6) (16*n + 14) q v u j := by
  by_cases h0 : (q + u + j) ≤ (44*n + 42)
  · by_cases h1 : (j) ≤ (19*n + 19)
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
theorem box_28_1_7 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (20*n + 19) ≤ q ∧ q ≤ (20*n + 19))
    (vb : (5*n + 4) ≤ v ∧ v ≤ (5*n + 4))
    (ub : (5*n + 5) ≤ u ∧ u ≤ (5*n + 5))
    (jb : (0) ≤ j ∧ j ≤ (5*n + 5))
    : HasCarry (30*n + 28) (30*n + 29) (15*n + 14) (15*n + 15) (20*n + 19) (5*n + 4) (5*n + 5) (5*n + 6) (16*n + 14) q v u j := by
  refine ⟨1,0,0,0,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem box_28_0_0 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (0) ≤ q ∧ q ≤ (6*n + 3))
    (vb : (0) ≤ v ∧ v ≤ (15*n + 13))
    (ub : (0) ≤ u ∧ u ≤ (30*n + 27))
    (jb : (0) ≤ j ∧ j ≤ (30*n + 28))
    : HasCarry (30*n + 28) (30*n + 29) (15*n + 14) (15*n + 15) (20*n + 19) (5*n + 4) (5*n + 5) (5*n + 6) (16*n + 15) q v u j := by
  by_cases h0 : (v + u + j) ≥ (45*n + 44)
  · by_cases h1 : (v + u + j) ≥ (60*n + 59)
    · refine ⟨0,2,0,0,?_⟩
      unfold CarryBudget mass
      omega
    · by_cases h2 : (q + v) ≤ (14*n + 12)
      · refine ⟨0,0,1,1,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h3 : (q + v + j) ≥ (30*n + 30)
        · by_cases h4 : (q + v + u) ≥ (30*n + 28)
          · by_cases h5 : (q + v + u + j) ≥ (50*n + 49)
            · refine ⟨1,1,0,0,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,1,0,0,?_⟩
              unfold CarryBudget mass
              omega
          · by_cases h6 : (v + j) ≥ (30*n + 31)
            · refine ⟨0,1,0,1,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,1,0,0,?_⟩
              unfold CarryBudget mass
              omega
        · by_cases h7 : (v + u) ≥ (30*n + 28)
          · refine ⟨0,1,1,0,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨0,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
  · by_cases h8 : (q + v + u + j) ≥ (35*n + 35)
    · by_cases h9 : (q + j) ≥ (25*n + 27)
      · by_cases h10 : (u) ≤ (19*n + 16)
        · by_cases h11 : (q + v + j) ≥ (30*n + 31)
          · by_cases h12 : (q + u + j) ≥ (30*n + 31)
            · by_cases h13 : (v + u) ≤ (24*n + 20)
              · refine ⟨1,0,0,1,?_⟩
                unfold CarryBudget mass
                omega
              · by_cases h14 : (q + u + j) ≤ (44*n + 41)
                · refine ⟨0,1,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨0,0,1,1,?_⟩
                  unfold CarryBudget mass
                  omega
            · by_cases h15 : (v + j) ≥ (30*n + 31)
              · refine ⟨0,2,-1,0,?_⟩
                unfold CarryBudget mass
                omega
              · by_cases h16 : (q + j) ≤ (29*n + 27)
                · refine ⟨0,1,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨0,0,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
          · by_cases h17 : (u + j) ≥ (30*n + 30)
            · by_cases h18 : (v + u + j) ≥ (30*n + 29)
              · refine ⟨0,0,1,1,?_⟩
                unfold CarryBudget mass
                omega
              · omega
            · by_cases h19 : (q + j) ≤ (29*n + 27)
              · refine ⟨0,1,0,0,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,0,0,1,?_⟩
                unfold CarryBudget mass
                omega
        · refine ⟨0,0,1,1,?_⟩
          unfold CarryBudget mass
          omega
      · by_cases h20 : (q + u) ≥ (25*n + 25)
        · by_cases h21 : (j) ≤ (19*n + 19)
          · by_cases h22 : (q + u + j) ≥ (30*n + 32)
            · by_cases h23 : (q + v + u) ≥ (30*n + 28)
              · by_cases h24 : (v + j) ≤ (24*n + 22)
                · refine ⟨1,0,1,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · by_cases h25 : (q + u + j) ≤ (44*n + 41)
                  · refine ⟨0,1,0,0,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨0,0,1,1,?_⟩
                    unfold CarryBudget mass
                    omega
              · by_cases h26 : (u + j) ≥ (30*n + 30)
                · by_cases h27 : (v + u + j) ≥ (30*n + 29)
                  · refine ⟨0,0,1,1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · omega
                · by_cases h28 : (q + u) ≤ (29*n + 26)
                  · refine ⟨0,1,0,0,?_⟩
                    unfold CarryBudget mass
                    omega
                  · by_cases h29 : (q + v + j) ≤ (14*n + 13)
                    · refine ⟨0,0,1,0,?_⟩
                      unfold CarryBudget mass
                      omega
                    · omega
            · by_cases h30 : (v + u) ≥ (30*n + 30)
              · by_cases h31 : (v + u + j) ≥ (30*n + 31)
                · refine ⟨0,2,0,-1,?_⟩
                  unfold CarryBudget mass
                  omega
                · by_cases h32 : (q + u) ≤ (29*n + 26)
                  · refine ⟨0,1,0,0,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨0,0,1,0,?_⟩
                    unfold CarryBudget mass
                    omega
              · by_cases h33 : (q + u) ≤ (29*n + 26)
                · refine ⟨0,1,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨0,0,1,0,?_⟩
                  unfold CarryBudget mass
                  omega
          · refine ⟨0,0,1,1,?_⟩
            unfold CarryBudget mass
            omega
        · by_cases h34 : (q + u + j) ≤ (44*n + 41)
          · refine ⟨0,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨0,0,1,1,?_⟩
            unfold CarryBudget mass
            omega
    · by_cases h35 : (u + j) ≥ (30*n + 30)
      · refine ⟨0,0,1,1,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h36 : (v + j) ≥ (30*n + 31)
        · refine ⟨0,2,-1,0,?_⟩
          unfold CarryBudget mass
          omega
        · by_cases h37 : (q + u + j) ≥ (30*n + 32)
          · by_cases h38 : (q + j) ≤ (14*n + 14)
            · by_cases h39 : (q + v + j) ≤ (14*n + 13)
              · refine ⟨0,0,1,0,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,1,0,0,?_⟩
                unfold CarryBudget mass
                omega
            · by_cases h40 : (q + j) ≤ (29*n + 27)
              · refine ⟨0,1,0,0,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,0,0,1,?_⟩
                unfold CarryBudget mass
                omega
          · by_cases h41 : (v + u) ≤ (24*n + 21)
            · by_cases h42 : (j) ≤ (19*n + 18)
              · by_cases h43 : (v + u + j) ≥ (15*n + 16)
                · by_cases h44 : (q + u) ≤ (29*n + 26)
                  · by_cases h45 : (v + j) ≥ (2)
                    · by_cases h46 : (v + u) ≥ (1)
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
                · by_cases h47 : (q + v + u + j) ≥ (5*n + 7)
                  · by_cases h48 : (q + u + j) ≥ (3)
                    · by_cases h49 : (q + v + j) ≥ (2)
                      · by_cases h50 : (q + v + u) ≥ (1)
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
              · by_cases h51 : (v + u) ≤ (14*n + 12)
                · by_cases h52 : (q + v + u) ≤ (14*n + 12)
                  · refine ⟨0,0,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨0,1,0,0,?_⟩
                    unfold CarryBudget mass
                    omega
                · refine ⟨0,1,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
            · by_cases h53 : (v + j) ≤ (14*n + 13)
              · by_cases h54 : (q + v) ≤ (14*n + 12)
                · by_cases h55 : (q + v + j) ≤ (14*n + 13)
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
theorem box_28_0_1 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (6*n + 4) ≤ q ∧ q ≤ (6*n + 4))
    (vb : (0) ≤ v ∧ v ≤ (7*n + 5))
    (ub : (0) ≤ u ∧ u ≤ (30*n + 27))
    (jb : (0) ≤ j ∧ j ≤ (30*n + 28))
    : HasCarry (30*n + 28) (30*n + 29) (15*n + 14) (15*n + 15) (20*n + 19) (5*n + 4) (5*n + 5) (5*n + 6) (16*n + 15) q v u j := by
  by_cases h0 : (u + j) ≥ (30*n + 30)
  · refine ⟨0,0,1,1,?_⟩
    unfold CarryBudget mass
    omega
  · by_cases h1 : (q + v + j) ≤ (14*n + 13)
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
    · by_cases h4 : (q + v + u) ≤ (14*n + 12)
      · refine ⟨0,0,0,1,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h5 : (q + u) ≤ (29*n + 26)
        · by_cases h6 : (q + j) ≤ (29*n + 27)
          · by_cases h7 : (v + u + j) ≥ (15*n + 16)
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
theorem box_28_0_2 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (6*n + 4) ≤ q ∧ q ≤ (6*n + 4))
    (vb : (7*n + 6) ≤ v ∧ v ≤ (7*n + 6))
    (ub : (0) ≤ u ∧ u ≤ (23*n + 22))
    (jb : (0) ≤ j ∧ j ≤ (30*n + 28))
    : HasCarry (30*n + 28) (30*n + 29) (15*n + 14) (15*n + 15) (20*n + 19) (5*n + 4) (5*n + 5) (5*n + 6) (16*n + 15) q v u j := by
  by_cases h0 : (u + j) ≥ (30*n + 30)
  · refine ⟨0,0,1,1,?_⟩
    unfold CarryBudget mass
    omega
  · by_cases h1 : (v + u + j) ≥ (15*n + 16)
    · by_cases h2 : (q + j) ≤ (29*n + 27)
      · refine ⟨0,1,0,0,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h3 : (q + v + u) ≤ (14*n + 12)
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
theorem box_28_0_3 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (6*n + 4) ≤ q ∧ q ≤ (6*n + 4))
    (vb : (7*n + 6) ≤ v ∧ v ≤ (7*n + 6))
    (ub : (23*n + 23) ≤ u ∧ u ≤ (23*n + 23))
    (jb : (0) ≤ j ∧ j ≤ (n + 3))
    : HasCarry (30*n + 28) (30*n + 29) (15*n + 14) (15*n + 15) (20*n + 19) (5*n + 4) (5*n + 5) (5*n + 6) (16*n + 15) q v u j := by
  refine ⟨0,0,1,0,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem box_28_0_4 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (0) ≤ q ∧ q ≤ (6*n + 3))
    (vb : (0) ≤ v ∧ v ≤ (15*n + 13))
    (ub : (30*n + 28) ≤ u ∧ u ≤ (30*n + 28))
    (jb : (0) ≤ j ∧ j ≤ (0))
    : HasCarry (30*n + 28) (30*n + 29) (15*n + 14) (15*n + 15) (20*n + 19) (5*n + 4) (5*n + 5) (5*n + 6) (16*n + 15) q v u j := by
  by_cases h0 : (q + v + u + j) ≥ (35*n + 35)
  · by_cases h1 : (q + u + j) ≥ (30*n + 32)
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
theorem box_28_0_5 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (6*n + 4) ≤ q ∧ q ≤ (6*n + 4))
    (vb : (0) ≤ v ∧ v ≤ (7*n + 5))
    (ub : (30*n + 28) ≤ u ∧ u ≤ (30*n + 28))
    (jb : (0) ≤ j ∧ j ≤ (0))
    : HasCarry (30*n + 28) (30*n + 29) (15*n + 14) (15*n + 15) (20*n + 19) (5*n + 4) (5*n + 5) (5*n + 6) (16*n + 15) q v u j := by
  refine ⟨0,0,1,0,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem box_28_0_6 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (0) ≤ q ∧ q ≤ (6*n + 3))
    (vb : (15*n + 14) ≤ v ∧ v ≤ (15*n + 14))
    (ub : (0) ≤ u ∧ u ≤ (15*n + 13))
    (jb : (0) ≤ j ∧ j ≤ (30*n + 28))
    : HasCarry (30*n + 28) (30*n + 29) (15*n + 14) (15*n + 15) (20*n + 19) (5*n + 4) (5*n + 5) (5*n + 6) (16*n + 15) q v u j := by
  by_cases h0 : (u + j) ≥ (30*n + 30)
  · refine ⟨0,1,0,1,?_⟩
    unfold CarryBudget mass
    omega
  · by_cases h1 : (q + j) ≤ (29*n + 27)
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
theorem box_28_0_7 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (0) ≤ q ∧ q ≤ (6*n + 3))
    (vb : (15*n + 14) ≤ v ∧ v ≤ (15*n + 14))
    (ub : (15*n + 14) ≤ u ∧ u ≤ (15*n + 14))
    (jb : (0) ≤ j ∧ j ≤ (15*n + 14))
    : HasCarry (30*n + 28) (30*n + 29) (15*n + 14) (15*n + 15) (20*n + 19) (5*n + 4) (5*n + 5) (5*n + 6) (16*n + 15) q v u j := by
  refine ⟨0,1,0,0,?_⟩
  unfold CarryBudget mass
  omega

end A369819
