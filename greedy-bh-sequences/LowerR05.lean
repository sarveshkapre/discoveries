module

public import CoverBudget

@[expose] public section

namespace A369819

set_option maxHeartbeats 5000000 in
theorem box_5_1_0 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (0) ≤ q ∧ q ≤ (20*n + 2))
    (vb : (0) ≤ v ∧ v ≤ (15*n + 2))
    (ub : (0) ≤ u ∧ u ≤ (30*n + 4))
    (jb : (0) ≤ j ∧ j ≤ (30*n + 5))
    : HasCarry (30*n + 5) (30*n + 6) (15*n + 3) (-15*n - 3) (20*n + 3) (5*n + 1) (5*n + 1) (25*n + 5) (16*n + 1) q v u j := by
  by_cases h0 : (q + v + u + j) ≥ (55*n + 11)
  · by_cases h1 : (q + u) ≥ (25*n + 5)
    · by_cases h2 : (q + u + j) ≥ (50*n + 11)
      · by_cases h3 : (q + v + u) ≥ (30*n + 5)
        · by_cases h4 : (v + j) ≤ (44*n + 9)
          · by_cases h5 : (q + v + j) ≤ (64*n + 12)
            · refine ⟨1,0,1,0,?_⟩
              unfold CarryBudget mass
              omega
            · omega
          · by_cases h6 : (q + v + j) ≥ (50*n + 10)
            · by_cases h7 : (v + u + j) ≥ (50*n + 11)
              · by_cases h8 : (q + v + u + j) ≥ (70*n + 13)
                · refine ⟨1,1,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · by_cases h9 : (q) ≤ (14*n + 3)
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
        · by_cases h10 : (q + v) ≤ (14*n + 3)
          · refine ⟨0,0,1,1,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h11 : (v) ≤ (4*n)
            · refine ⟨1,-1,1,0,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h12 : (u + j) ≤ (44*n + 9)
              · by_cases h13 : (v + u + j) ≤ (49*n + 10)
                · refine ⟨1,0,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · omega
              · refine ⟨0,1,0,2,?_⟩
                unfold CarryBudget mass
                omega
      · by_cases h14 : (u + j) ≤ (44*n + 9)
        · by_cases h15 : (j) ≤ (24*n + 5)
          · refine ⟨1,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h16 : (v + u) ≤ (24*n + 5)
            · refine ⟨1,0,0,0,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h17 : (q) ≤ (14*n + 3)
              · by_cases h18 : (v + j) ≥ (30*n + 8)
                · refine ⟨0,1,0,2,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨0,0,1,1,?_⟩
                  unfold CarryBudget mass
                  omega
              · refine ⟨1,2,-1,1,?_⟩
                unfold CarryBudget mass
                omega
        · by_cases h19 : (v + u) ≥ (30*n + 5)
          · by_cases h20 : (q + j) ≤ (29*n + 7)
            · refine ⟨0,1,1,1,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,1,0,2,?_⟩
              unfold CarryBudget mass
              omega
          · by_cases h21 : (q + v) ≤ (14*n + 3)
            · refine ⟨0,0,1,1,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,1,0,2,?_⟩
              unfold CarryBudget mass
              omega
    · by_cases h22 : (v + u + j) ≥ (45*n + 9)
      · by_cases h23 : (q) ≤ (14*n + 3)
        · by_cases h24 : (v + j) ≥ (30*n + 8)
          · refine ⟨0,1,0,2,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h25 : (q + v) ≤ (14*n + 3)
            · refine ⟨0,0,1,1,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h26 : (q + j) ≤ (29*n + 6)
              · by_cases h27 : (q + u + j) ≤ (44*n + 8)
                · refine ⟨0,1,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · by_cases h28 : (v + u) ≥ (30*n + 5)
                  · refine ⟨0,1,1,1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · by_cases h29 : (j) ≤ (24*n + 5)
                    · refine ⟨1,1,0,0,?_⟩
                      unfold CarryBudget mass
                      omega
                    · omega
              · by_cases h30 : (j) ≤ (24*n + 5)
                · refine ⟨1,1,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨1,0,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
        · by_cases h31 : (u) ≤ (4*n + 1)
          · refine ⟨1,1,-1,1,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h32 : (q + v) ≥ (25*n + 5)
            · by_cases h33 : (q + v + j) ≥ (50*n + 9)
              · by_cases h34 : (q + v + u) ≥ (30*n + 6)
                · by_cases h35 : (v) ≥ (5*n + 4)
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
            · by_cases h36 : (v + u + j) ≤ (49*n + 10)
              · refine ⟨1,0,0,0,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨2,0,0,-1,?_⟩
                unfold CarryBudget mass
                omega
      · by_cases h37 : (v + u) ≤ (24*n + 5)
        · by_cases h38 : (v + j) ≤ (44*n + 9)
          · by_cases h39 : (q + v + j) ≤ (64*n + 12)
            · by_cases h40 : (u + j) ≤ (44*n + 9)
              · refine ⟨1,0,0,0,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,0,1,1,?_⟩
                unfold CarryBudget mass
                omega
            · omega
          · refine ⟨1,1,-1,1,?_⟩
            unfold CarryBudget mass
            omega
        · refine ⟨1,1,0,0,?_⟩
          unfold CarryBudget mass
          omega
  · by_cases h41 : (u + j) ≤ (14*n + 4)
    · by_cases h42 : (v + j) ≤ (14*n + 3)
      · by_cases h43 : (v + u + j) ≤ (19*n + 5)
        · by_cases h44 : (j) ≤ (9*n + 2)
          · by_cases h45 : (q + v + u) ≥ (2)
            · refine ⟨1,0,0,-1,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,0,0,0,?_⟩
              unfold CarryBudget mass
              omega
          · by_cases h46 : (q + v + u) ≤ (14*n + 3)
            · refine ⟨0,0,0,1,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h47 : (v + u + j) ≥ (15*n + 4)
              · by_cases h48 : (q) ≤ (14*n + 3)
                · refine ⟨0,1,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨1,0,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
              · by_cases h49 : (q + v + j) ≥ (20*n + 5)
                · by_cases h50 : (q + v + u + j) ≥ (25*n + 6)
                  · refine ⟨1,0,0,0,?_⟩
                    unfold CarryBudget mass
                    omega
                  · by_cases h51 : (q + u + j) ≥ (20*n + 7)
                    · by_cases h52 : (v) ≤ (4*n)
                      · by_cases h53 : (q + u) ≥ (10*n + 4)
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
        · by_cases h54 : (q) ≤ (14*n + 3)
          · by_cases h55 : (q + u) ≤ (29*n + 5)
            · refine ⟨0,1,0,1,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨1,0,1,-1,?_⟩
              unfold CarryBudget mass
              omega
          · by_cases h56 : (q + u) ≥ (25*n + 6)
            · refine ⟨1,0,1,-1,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h57 : (q + j) ≥ (15*n + 4)
              · refine ⟨1,0,0,0,?_⟩
                unfold CarryBudget mass
                omega
              · by_cases h58 : (q + v) ≥ (25*n + 5)
                · refine ⟨1,2,-1,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨2,0,0,-2,?_⟩
                  unfold CarryBudget mass
                  omega
      · by_cases h59 : (q + u + j) ≥ (20*n + 5)
        · by_cases h60 : (q + j) ≥ (15*n + 4)
          · by_cases h61 : (v + u) ≤ (24*n + 5)
            · by_cases h62 : (q + v + u + j) ≥ (25*n + 6)
              · refine ⟨1,0,0,0,?_⟩
                unfold CarryBudget mass
                omega
              · by_cases h63 : (q + v + u) ≤ (14*n + 3)
                · refine ⟨0,0,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · by_cases h64 : (v + u + j) ≥ (15*n + 4)
                  · refine ⟨0,1,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨1,1,-1,0,?_⟩
                    unfold CarryBudget mass
                    omega
            · by_cases h65 : (q + v + u + j) ≥ (40*n + 8)
              · refine ⟨1,1,0,0,?_⟩
                unfold CarryBudget mass
                omega
              · by_cases h66 : (u + j) ≤ (14*n + 3)
                · refine ⟨1,2,-1,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · by_cases h67 : (q) ≤ (14*n + 3)
                  · refine ⟨0,1,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · omega
          · by_cases h68 : (q + v + u + j) ≥ (40*n + 8)
            · refine ⟨1,1,0,0,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h69 : (q) ≤ (14*n + 3)
              · refine ⟨0,1,0,1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨1,2,-1,0,?_⟩
                unfold CarryBudget mass
                omega
        · by_cases h70 : (q) ≤ (14*n + 3)
          · by_cases h71 : (v + u + j) ≥ (15*n + 4)
            · refine ⟨0,1,0,1,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h72 : (q + v) ≥ (10*n + 3)
              · by_cases h73 : (q + v + j) ≥ (20*n + 4)
                · by_cases h74 : (u + j) ≤ (14*n + 3)
                  · refine ⟨1,1,-1,0,?_⟩
                    unfold CarryBudget mass
                    omega
                  · omega
                · by_cases h75 : (q + u + j) ≤ (14*n + 1)
                  · refine ⟨0,2,-1,1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨0,0,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
              · refine ⟨0,0,0,1,?_⟩
                unfold CarryBudget mass
                omega
          · by_cases h76 : (u) ≤ (4*n + 2)
            · refine ⟨1,1,-1,0,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h77 : (q + v) ≥ (25*n + 5)
              · refine ⟨1,2,-1,0,?_⟩
                unfold CarryBudget mass
                omega
              · omega
    · by_cases h78 : (v + j) ≤ (14*n + 3)
      · by_cases h79 : (q + v) ≤ (14*n + 3)
        · by_cases h80 : (q + v + j) ≤ (14*n + 4)
          · refine ⟨0,0,1,0,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h81 : (u + j) ≥ (30*n + 7)
            · refine ⟨0,0,1,1,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h82 : (q + u) ≤ (14*n + 3)
              · by_cases h83 : (q + v + u) ≤ (14*n + 3)
                · refine ⟨0,0,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · by_cases h84 : (v + u + j) ≥ (15*n + 4)
                  · by_cases h85 : (q + v + u + j) ≥ (15*n + 3)
                    · refine ⟨0,1,0,1,?_⟩
                      unfold CarryBudget mass
                      omega
                    · omega
                  · by_cases h86 : (q + u + j) ≥ (20*n + 7)
                    · refine ⟨1,-1,1,-1,?_⟩
                      unfold CarryBudget mass
                      omega
                    · omega
              · by_cases h87 : (v + u) ≤ (24*n + 4)
                · by_cases h88 : (v) ≤ (4*n)
                  · by_cases h89 : (q + u + j) ≥ (20*n + 7)
                    · refine ⟨1,-1,1,-1,?_⟩
                      unfold CarryBudget mass
                      omega
                    · refine ⟨0,1,0,1,?_⟩
                      unfold CarryBudget mass
                      omega
                  · by_cases h90 : (q + u) ≤ (29*n + 5)
                    · refine ⟨0,1,0,1,?_⟩
                      unfold CarryBudget mass
                      omega
                    · by_cases h91 : (j) ≤ (9*n + 3)
                      · refine ⟨1,0,1,-1,?_⟩
                        unfold CarryBudget mass
                        omega
                      · refine ⟨1,1,0,0,?_⟩
                        unfold CarryBudget mass
                        omega
                · by_cases h92 : (q + u) ≤ (29*n + 5)
                  · refine ⟨0,1,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · by_cases h93 : (j) ≤ (9*n + 3)
                    · by_cases h94 : (q + v + u) ≥ (30*n + 6)
                      · refine ⟨1,0,1,-1,?_⟩
                        unfold CarryBudget mass
                        omega
                      · omega
                    · refine ⟨1,1,0,0,?_⟩
                      unfold CarryBudget mass
                      omega
        · by_cases h95 : (q + v + u) ≥ (30*n + 6)
          · by_cases h96 : (q + u) ≥ (25*n + 6)
            · by_cases h97 : (j) ≤ (9*n + 3)
              · refine ⟨1,0,1,-1,?_⟩
                unfold CarryBudget mass
                omega
              · by_cases h98 : (v + u + j) ≥ (20*n + 6)
                · by_cases h99 : (q + v + u + j) ≥ (40*n + 8)
                  · refine ⟨1,1,0,0,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨1,0,0,0,?_⟩
                    unfold CarryBudget mass
                    omega
                · refine ⟨1,0,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
            · by_cases h100 : (q) ≤ (14*n + 3)
              · refine ⟨0,1,0,1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨1,0,0,0,?_⟩
                unfold CarryBudget mass
                omega
          · by_cases h101 : (v) ≤ (4*n)
            · refine ⟨1,-1,1,-1,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h102 : (q) ≤ (14*n + 3)
              · refine ⟨0,1,0,1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨1,0,0,0,?_⟩
                unfold CarryBudget mass
                omega
      · by_cases h103 : (v + u) ≤ (24*n + 5)
        · by_cases h104 : (q + j) ≥ (15*n + 4)
          · by_cases h105 : (q + v + u + j) ≥ (25*n + 6)
            · by_cases h106 : (u + j) ≤ (44*n + 9)
              · by_cases h107 : (u) ≤ (19*n + 4)
                · by_cases h108 : (q + v + j) ≥ (20*n + 5)
                  · by_cases h109 : (q + u + j) ≥ (20*n + 5)
                    · by_cases h110 : (v + u + j) ≤ (49*n + 10)
                      · by_cases h111 : (v + j) ≤ (44*n + 9)
                        · by_cases h112 : (q + v + u) ≥ (1)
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
                · by_cases h113 : (q + v) ≤ (14*n + 3)
                  · by_cases h114 : (u + j) ≥ (30*n + 7)
                    · refine ⟨0,0,1,1,?_⟩
                      unfold CarryBudget mass
                      omega
                    · by_cases h115 : (q + u) ≤ (29*n + 5)
                      · refine ⟨0,1,0,1,?_⟩
                        unfold CarryBudget mass
                        omega
                      · by_cases h116 : (q + v) ≥ (10*n + 2)
                        · refine ⟨1,1,0,0,?_⟩
                          unfold CarryBudget mass
                          omega
                        · omega
                  · refine ⟨1,1,0,0,?_⟩
                    unfold CarryBudget mass
                    omega
              · refine ⟨0,0,1,1,?_⟩
                unfold CarryBudget mass
                omega
            · by_cases h117 : (q + v + u) ≤ (14*n + 3)
              · refine ⟨0,0,0,1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,1,0,1,?_⟩
                unfold CarryBudget mass
                omega
          · by_cases h118 : (q) ≤ (14*n + 3)
            · by_cases h119 : (v + u + j) ≥ (15*n + 4)
              · refine ⟨0,1,0,1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,0,0,1,?_⟩
                unfold CarryBudget mass
                omega
            · omega
        · by_cases h120 : (q + v + u + j) ≥ (40*n + 8)
          · by_cases h121 : (u + j) ≤ (44*n + 9)
            · by_cases h122 : (q + v) ≥ (10*n + 2)
              · by_cases h123 : (q + v + u) ≥ (30*n + 6)
                · by_cases h124 : (q + v + j) ≥ (20*n + 4)
                  · by_cases h125 : (j) ≤ (24*n + 5)
                    · refine ⟨1,1,0,0,?_⟩
                      unfold CarryBudget mass
                      omega
                    · by_cases h126 : (v + j) ≥ (30*n + 8)
                      · refine ⟨0,1,0,2,?_⟩
                        unfold CarryBudget mass
                        omega
                      · refine ⟨0,0,1,1,?_⟩
                        unfold CarryBudget mass
                        omega
                  · by_cases h127 : (v + u) ≥ (30*n + 7)
                    · by_cases h128 : (q + j) ≤ (14*n + 2)
                      · refine ⟨0,2,0,1,?_⟩
                        unfold CarryBudget mass
                        omega
                      · refine ⟨0,0,1,1,?_⟩
                        unfold CarryBudget mass
                        omega
                    · by_cases h129 : (q + u) ≤ (29*n + 5)
                      · refine ⟨0,1,0,1,?_⟩
                        unfold CarryBudget mass
                        omega
                      · refine ⟨0,0,1,1,?_⟩
                        unfold CarryBudget mass
                        omega
                · by_cases h130 : (q + u + j) ≤ (44*n + 8)
                  · by_cases h131 : (q + j) ≤ (29*n + 6)
                    · refine ⟨0,1,0,1,?_⟩
                      unfold CarryBudget mass
                      omega
                    · refine ⟨0,1,0,2,?_⟩
                      unfold CarryBudget mass
                      omega
                  · by_cases h132 : (q + v) ≤ (14*n + 3)
                    · refine ⟨0,0,1,1,?_⟩
                      unfold CarryBudget mass
                      omega
                    · by_cases h133 : (v + j) ≥ (30*n + 8)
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
          · by_cases h134 : (q) ≤ (14*n + 3)
            · refine ⟨0,1,0,1,?_⟩
              unfold CarryBudget mass
              omega
            · omega

set_option maxHeartbeats 5000000 in
theorem box_5_1_1 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (0) ≤ q ∧ q ≤ (20*n + 2))
    (vb : (0) ≤ v ∧ v ≤ (15*n + 2))
    (ub : (30*n + 5) ≤ u ∧ u ≤ (30*n + 5))
    (jb : (0) ≤ j ∧ j ≤ (0))
    : HasCarry (30*n + 5) (30*n + 6) (15*n + 3) (-15*n - 3) (20*n + 3) (5*n + 1) (5*n + 1) (25*n + 5) (16*n + 1) q v u j := by
  by_cases h0 : (v + j) ≤ (14*n + 3)
  · by_cases h1 : (q + v + u) ≥ (30*n + 6)
    · refine ⟨1,0,1,-1,?_⟩
      unfold CarryBudget mass
      omega
    · refine ⟨0,0,1,0,?_⟩
      unfold CarryBudget mass
      omega
  · by_cases h2 : (q + v + j) ≥ (20*n + 4)
    · refine ⟨1,1,0,0,?_⟩
      unfold CarryBudget mass
      omega
    · refine ⟨0,2,0,1,?_⟩
      unfold CarryBudget mass
      omega

set_option maxHeartbeats 5000000 in
theorem box_5_1_2 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (0) ≤ q ∧ q ≤ (20*n + 2))
    (vb : (15*n + 3) ≤ v ∧ v ≤ (15*n + 3))
    (ub : (0) ≤ u ∧ u ≤ (15*n + 1))
    (jb : (0) ≤ j ∧ j ≤ (30*n + 5))
    : HasCarry (30*n + 5) (30*n + 6) (15*n + 3) (-15*n - 3) (20*n + 3) (5*n + 1) (5*n + 1) (25*n + 5) (16*n + 1) q v u j := by
  by_cases h0 : (q + u + j) ≥ (50*n + 10)
  · by_cases h1 : (v + u + j) ≥ (50*n + 11)
    · by_cases h2 : (q + v + u + j) ≥ (70*n + 13)
      · refine ⟨1,1,0,1,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h3 : (q + v) ≥ (25*n + 5)
        · by_cases h4 : (u + j) ≤ (44*n + 8)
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
  · by_cases h5 : (q + v + u + j) ≥ (55*n + 10)
    · by_cases h6 : (v + u + j) ≤ (49*n + 10)
      · by_cases h7 : (v + u) ≤ (24*n + 5)
        · by_cases h8 : (v + j) ≤ (44*n + 9)
          · refine ⟨1,0,0,0,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h9 : (u) ≤ (4*n + 1)
            · refine ⟨1,1,-1,1,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h10 : (q) ≤ (14*n + 3)
              · refine ⟨0,1,0,2,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨1,2,-1,1,?_⟩
                unfold CarryBudget mass
                omega
        · by_cases h11 : (j) ≤ (24*n + 5)
          · refine ⟨1,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h12 : (q) ≤ (14*n + 3)
            · refine ⟨0,1,0,2,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨1,2,-1,1,?_⟩
              unfold CarryBudget mass
              omega
      · by_cases h13 : (q) ≤ (14*n + 3)
        · refine ⟨0,1,0,2,?_⟩
          unfold CarryBudget mass
          omega
        · by_cases h14 : (q + v + j) ≥ (50*n + 9)
          · refine ⟨1,2,-1,1,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨1,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
    · by_cases h15 : (q + u) ≤ (14*n + 1)
      · by_cases h16 : (v + j) ≥ (30*n + 8)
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
      · by_cases h18 : (q + j) ≥ (15*n + 4)
        · by_cases h19 : (v + u) ≤ (24*n + 5)
          · by_cases h20 : (q + u + j) ≥ (20*n + 5)
            · by_cases h21 : (v + u + j) ≤ (49*n + 10)
              · refine ⟨1,0,0,0,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,1,0,2,?_⟩
                unfold CarryBudget mass
                omega
            · by_cases h22 : (u) ≤ (4*n + 2)
              · refine ⟨1,1,-1,0,?_⟩
                unfold CarryBudget mass
                omega
              · by_cases h23 : (q) ≤ (14*n + 3)
                · refine ⟨0,1,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨1,2,-1,0,?_⟩
                  unfold CarryBudget mass
                  omega
          · by_cases h24 : (j) ≤ (24*n + 5)
            · by_cases h25 : (q + v + u) ≥ (30*n + 6)
              · by_cases h26 : (q + v + u + j) ≥ (40*n + 8)
                · refine ⟨1,1,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · by_cases h27 : (q) ≤ (14*n + 3)
                  · refine ⟨0,1,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨1,2,-1,0,?_⟩
                    unfold CarryBudget mass
                    omega
              · by_cases h28 : (q + j) ≤ (29*n + 6)
                · by_cases h29 : (q + v + j) ≤ (44*n + 9)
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
        · by_cases h30 : (u + j) ≤ (14*n + 3)
          · by_cases h31 : (q + v) ≥ (25*n + 5)
            · by_cases h32 : (q + v + u) ≥ (30*n + 7)
              · refine ⟨1,2,-1,0,?_⟩
                unfold CarryBudget mass
                omega
              · by_cases h33 : (u) ≤ (4*n + 2)
                · refine ⟨1,1,-1,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨0,1,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
            · refine ⟨0,1,0,1,?_⟩
              unfold CarryBudget mass
              omega
          · by_cases h34 : (q) ≤ (14*n + 3)
            · refine ⟨0,1,0,1,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨1,1,0,0,?_⟩
              unfold CarryBudget mass
              omega

set_option maxHeartbeats 5000000 in
theorem box_5_1_3 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (0) ≤ q ∧ q ≤ (20*n + 2))
    (vb : (15*n + 3) ≤ v ∧ v ≤ (15*n + 3))
    (ub : (15*n + 2) ≤ u ∧ u ≤ (15*n + 2))
    (jb : (0) ≤ j ∧ j ≤ (15*n + 2))
    : HasCarry (30*n + 5) (30*n + 6) (15*n + 3) (-15*n - 3) (20*n + 3) (5*n + 1) (5*n + 1) (25*n + 5) (16*n + 1) q v u j := by
  by_cases h0 : (q + v + u + j) ≥ (40*n + 8)
  · by_cases h1 : (q + v + u) ≥ (30*n + 6)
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
theorem box_5_1_4 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (20*n + 3) ≤ q ∧ q ≤ (20*n + 3))
    (vb : (0) ≤ v ∧ v ≤ (5*n))
    (ub : (0) ≤ u ∧ u ≤ (30*n + 4))
    (jb : (0) ≤ j ∧ j ≤ (30*n + 5))
    : HasCarry (30*n + 5) (30*n + 6) (15*n + 3) (-15*n - 3) (20*n + 3) (5*n + 1) (5*n + 1) (25*n + 5) (16*n + 1) q v u j := by
  by_cases h0 : (v + u + j) ≥ (35*n + 8)
  · by_cases h1 : (u) ≥ (5*n + 2)
    · by_cases h2 : (v + u) ≥ (10*n + 2)
      · refine ⟨1,0,1,0,?_⟩
        unfold CarryBudget mass
        omega
      · refine ⟨1,0,0,0,?_⟩
        unfold CarryBudget mass
        omega
    · refine ⟨1,0,0,0,?_⟩
      unfold CarryBudget mass
      omega
  · by_cases h3 : (v + j) ≤ (14*n + 2)
    · by_cases h4 : (q + u + j) ≥ (40*n + 11)
      · by_cases h5 : (q + u) ≥ (35*n + 9)
        · by_cases h6 : (v + u) ≤ (34*n + 6)
          · refine ⟨2,-1,1,-2,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨1,0,1,-1,?_⟩
            unfold CarryBudget mass
            omega
        · refine ⟨1,0,0,0,?_⟩
          unfold CarryBudget mass
          omega
      · by_cases h7 : (v + u) ≤ (4*n + 2)
        · by_cases h8 : (v + u + j) ≤ (9*n + 3)
          · refine ⟨2,-1,0,-2,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨1,0,0,0,?_⟩
            unfold CarryBudget mass
            omega
        · by_cases h9 : (v + u) ≤ (24*n + 4)
          · by_cases h10 : (v) ≤ (4*n)
            · by_cases h11 : (q + u + j) ≥ (20*n + 7)
              · refine ⟨1,-1,1,-1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨1,0,0,-1,?_⟩
                unfold CarryBudget mass
                omega
            · by_cases h12 : (q + u) ≤ (24*n + 4)
              · refine ⟨1,1,-1,0,?_⟩
                unfold CarryBudget mass
                omega
              · by_cases h13 : (u) ≤ (19*n + 4)
                · refine ⟨1,0,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨1,0,1,-1,?_⟩
                  unfold CarryBudget mass
                  omega
          · refine ⟨1,0,1,-1,?_⟩
            unfold CarryBudget mass
            omega
    · by_cases h14 : (u) ≤ (19*n + 4)
      · refine ⟨1,0,0,0,?_⟩
        unfold CarryBudget mass
        omega
      · refine ⟨1,1,0,0,?_⟩
        unfold CarryBudget mass
        omega

set_option maxHeartbeats 5000000 in
theorem box_5_1_5 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (20*n + 3) ≤ q ∧ q ≤ (20*n + 3))
    (vb : (0) ≤ v ∧ v ≤ (5*n))
    (ub : (30*n + 5) ≤ u ∧ u ≤ (30*n + 5))
    (jb : (0) ≤ j ∧ j ≤ (0))
    : HasCarry (30*n + 5) (30*n + 6) (15*n + 3) (-15*n - 3) (20*n + 3) (5*n + 1) (5*n + 1) (25*n + 5) (16*n + 1) q v u j := by
  refine ⟨1,0,1,-1,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem box_5_1_6 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (20*n + 3) ≤ q ∧ q ≤ (20*n + 3))
    (vb : (5*n + 1) ≤ v ∧ v ≤ (5*n + 1))
    (ub : (0) ≤ u ∧ u ≤ (5*n))
    (jb : (0) ≤ j ∧ j ≤ (30*n + 5))
    : HasCarry (30*n + 5) (30*n + 6) (15*n + 3) (-15*n - 3) (20*n + 3) (5*n + 1) (5*n + 1) (25*n + 5) (16*n + 1) q v u j := by
  by_cases h0 : (u + j) ≥ (2)
  · refine ⟨1,0,0,0,?_⟩
    unfold CarryBudget mass
    omega
  · refine ⟨1,0,0,-1,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem box_5_1_7 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (20*n + 3) ≤ q ∧ q ≤ (20*n + 3))
    (vb : (5*n + 1) ≤ v ∧ v ≤ (5*n + 1))
    (ub : (5*n + 1) ≤ u ∧ u ≤ (5*n + 1))
    (jb : (0) ≤ j ∧ j ≤ (25*n + 4))
    : HasCarry (30*n + 5) (30*n + 6) (15*n + 3) (-15*n - 3) (20*n + 3) (5*n + 1) (5*n + 1) (25*n + 5) (16*n + 1) q v u j := by
  refine ⟨1,0,0,0,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem box_5_0_0 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (0) ≤ q ∧ q ≤ (8*n))
    (vb : (0) ≤ v ∧ v ≤ (15*n + 2))
    (ub : (0) ≤ u ∧ u ≤ (30*n + 4))
    (jb : (0) ≤ j ∧ j ≤ (30*n + 5))
    : HasCarry (30*n + 5) (30*n + 6) (15*n + 3) (-15*n - 3) (20*n + 3) (5*n + 1) (5*n + 1) (25*n + 5) (16*n + 2) q v u j := by
  by_cases h0 : (v + u + j) ≥ (60*n + 12)
  · refine ⟨0,2,0,2,?_⟩
    unfold CarryBudget mass
    omega
  · by_cases h1 : (v + u + j) ≥ (45*n + 9)
    · by_cases h2 : (q + v) ≤ (14*n + 2)
      · refine ⟨0,0,1,1,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h3 : (q + v + u) ≥ (30*n + 6)
        · by_cases h4 : (u + j) ≤ (44*n + 8)
          · by_cases h5 : (j) ≤ (24*n + 4)
            · by_cases h6 : (q + v + j) ≥ (20*n + 4)
              · refine ⟨1,1,0,0,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,1,1,1,?_⟩
                unfold CarryBudget mass
                omega
            · refine ⟨0,1,0,2,?_⟩
              unfold CarryBudget mass
              omega
          · by_cases h7 : (q + u) ≥ (25*n + 5)
            · by_cases h8 : (q + u + j) ≥ (50*n + 11)
              · refine ⟨1,0,1,0,?_⟩
                unfold CarryBudget mass
                omega
              · by_cases h9 : (v + u) ≥ (30*n + 5)
                · by_cases h10 : (q + j) ≤ (29*n + 6)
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
        · by_cases h11 : (v + j) ≥ (30*n + 8)
          · refine ⟨0,1,0,2,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h12 : (v + u) ≤ (24*n + 4)
            · refine ⟨1,0,0,0,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,1,0,1,?_⟩
              unfold CarryBudget mass
              omega
    · by_cases h13 : (v + j) ≤ (14*n + 2)
      · by_cases h14 : (u + j) ≤ (14*n + 3)
        · by_cases h15 : (v + u + j) ≤ (19*n + 4)
          · by_cases h16 : (j) ≤ (9*n + 1)
            · by_cases h17 : (q + v + u) ≥ (2)
              · refine ⟨1,0,0,-1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,0,0,0,?_⟩
                unfold CarryBudget mass
                omega
            · by_cases h18 : (q + v + u) ≤ (14*n + 2)
              · refine ⟨0,0,0,1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,1,0,1,?_⟩
                unfold CarryBudget mass
                omega
          · refine ⟨0,1,0,1,?_⟩
            unfold CarryBudget mass
            omega
        · by_cases h19 : (q + v) ≤ (14*n + 2)
          · by_cases h20 : (q + v + j) ≤ (14*n + 3)
            · refine ⟨0,0,1,0,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h21 : (u + j) ≥ (30*n + 7)
              · refine ⟨0,0,1,1,?_⟩
                unfold CarryBudget mass
                omega
              · by_cases h22 : (q + v + u) ≤ (14*n + 2)
                · refine ⟨0,0,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · by_cases h23 : (q + u) ≤ (29*n + 4)
                  · by_cases h24 : (v + u + j) ≥ (15*n + 4)
                    · refine ⟨0,1,0,1,?_⟩
                      unfold CarryBudget mass
                      omega
                    · by_cases h25 : (q + u + j) ≥ (20*n + 7)
                      · refine ⟨1,-1,1,-1,?_⟩
                        unfold CarryBudget mass
                        omega
                      · omega
                  · by_cases h26 : (q + v + u) ≥ (30*n + 6)
                    · refine ⟨1,0,1,-1,?_⟩
                      unfold CarryBudget mass
                      omega
                    · by_cases h27 : (v + u) ≤ (24*n + 3)
                      · refine ⟨1,-1,1,-1,?_⟩
                        unfold CarryBudget mass
                        omega
                      · omega
          · by_cases h28 : (q + u) ≥ (25*n + 6)
            · refine ⟨1,0,1,-1,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,1,0,1,?_⟩
              unfold CarryBudget mass
              omega
      · by_cases h29 : (v + u) ≤ (24*n + 4)
        · by_cases h30 : (q + u + j) ≥ (20*n + 5)
          · by_cases h31 : (q + j) ≥ (15*n + 4)
            · by_cases h32 : (u) ≤ (19*n + 3)
              · by_cases h33 : (q + v + j) ≥ (20*n + 5)
                · by_cases h34 : (q + v + u + j) ≥ (25*n + 6)
                  · by_cases h35 : (u + j) ≤ (44*n + 8)
                    · by_cases h36 : (v + j) ≤ (44*n + 8)
                      · by_cases h37 : (q + v + u) ≥ (1)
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
                  · by_cases h38 : (q + v + u) ≤ (14*n + 2)
                    · refine ⟨0,0,0,1,?_⟩
                      unfold CarryBudget mass
                      omega
                    · refine ⟨0,1,0,1,?_⟩
                      unfold CarryBudget mass
                      omega
                · by_cases h39 : (v + u + j) ≥ (15*n + 4)
                  · refine ⟨0,1,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨0,0,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
              · by_cases h40 : (u + j) ≥ (30*n + 7)
                · refine ⟨0,0,1,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨0,1,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
            · refine ⟨0,1,0,1,?_⟩
              unfold CarryBudget mass
              omega
          · by_cases h41 : (v + u + j) ≥ (15*n + 4)
            · by_cases h42 : (v + u) ≥ (1)
              · refine ⟨0,1,0,1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,0,0,1,?_⟩
                unfold CarryBudget mass
                omega
            · by_cases h43 : (q + v) ≥ (10*n + 3)
              · by_cases h44 : (q + v + j) ≥ (20*n + 4)
                · refine ⟨1,1,-1,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · by_cases h45 : (q + u + j) ≤ (14*n)
                  · refine ⟨0,2,-1,1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨0,0,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
              · refine ⟨0,0,0,1,?_⟩
                unfold CarryBudget mass
                omega
        · by_cases h46 : (q + u + j) ≤ (44*n + 7)
          · by_cases h47 : (q + u) ≤ (29*n + 4)
            · refine ⟨0,1,0,1,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h48 : (q + v) ≥ (10*n + 2)
              · by_cases h49 : (q + v + j) ≥ (20*n + 4)
                · refine ⟨1,1,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · by_cases h50 : (v + u) ≥ (30*n + 7)
                  · by_cases h51 : (q + j) ≤ (14*n + 1)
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
          · by_cases h52 : (q + v) ≤ (14*n + 2)
            · refine ⟨0,0,1,1,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h53 : (q + v + u) ≥ (30*n + 6)
              · refine ⟨1,1,0,0,?_⟩
                unfold CarryBudget mass
                omega
              · omega

set_option maxHeartbeats 5000000 in
theorem box_5_0_1 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (8*n + 1) ≤ q ∧ q ≤ (8*n + 1))
    (vb : (0) ≤ v ∧ v ≤ (6*n + 1))
    (ub : (0) ≤ u ∧ u ≤ (30*n + 4))
    (jb : (0) ≤ j ∧ j ≤ (30*n + 5))
    : HasCarry (30*n + 5) (30*n + 6) (15*n + 3) (-15*n - 3) (20*n + 3) (5*n + 1) (5*n + 1) (25*n + 5) (16*n + 2) q v u j := by
  by_cases h0 : (u + j) ≥ (30*n + 7)
  · refine ⟨0,0,1,1,?_⟩
    unfold CarryBudget mass
    omega
  · by_cases h1 : (q + v + j) ≤ (14*n + 3)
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
    · by_cases h4 : (q + v + u) ≤ (14*n + 2)
      · refine ⟨0,0,0,1,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h5 : (q + u) ≤ (29*n + 4)
        · by_cases h6 : (q + j) ≤ (29*n + 5)
          · by_cases h7 : (v + u + j) ≥ (15*n + 4)
            · refine ⟨0,1,0,1,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h8 : (v + j) ≤ (14*n + 2)
              · by_cases h9 : (u + j) ≤ (14*n + 3)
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
        · by_cases h10 : (q + v + u) ≥ (30*n + 6)
          · by_cases h11 : (v + j) ≤ (14*n + 2)
            · refine ⟨1,0,1,-1,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨1,1,0,0,?_⟩
              unfold CarryBudget mass
              omega
          · refine ⟨1,-1,1,-1,?_⟩
            unfold CarryBudget mass
            omega

set_option maxHeartbeats 5000000 in
theorem box_5_0_2 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (8*n + 1) ≤ q ∧ q ≤ (8*n + 1))
    (vb : (6*n + 2) ≤ v ∧ v ≤ (6*n + 2))
    (ub : (0) ≤ u ∧ u ≤ (18*n + 2))
    (jb : (0) ≤ j ∧ j ≤ (30*n + 5))
    : HasCarry (30*n + 5) (30*n + 6) (15*n + 3) (-15*n - 3) (20*n + 3) (5*n + 1) (5*n + 1) (25*n + 5) (16*n + 2) q v u j := by
  by_cases h0 : (q + u + j) ≥ (20*n + 5)
  · by_cases h1 : (q + j) ≥ (15*n + 4)
    · by_cases h2 : (v + u + j) ≤ (49*n + 9)
      · refine ⟨1,0,0,0,?_⟩
        unfold CarryBudget mass
        omega
      · refine ⟨0,1,0,2,?_⟩
        unfold CarryBudget mass
        omega
    · refine ⟨0,1,0,1,?_⟩
      unfold CarryBudget mass
      omega
  · by_cases h3 : (v + j) ≤ (14*n + 2)
    · refine ⟨1,0,0,-1,?_⟩
      unfold CarryBudget mass
      omega
    · by_cases h4 : (v + u + j) ≥ (15*n + 4)
      · refine ⟨0,1,0,1,?_⟩
        unfold CarryBudget mass
        omega
      · refine ⟨1,1,-1,0,?_⟩
        unfold CarryBudget mass
        omega

set_option maxHeartbeats 5000000 in
theorem box_5_0_3 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (8*n + 1) ≤ q ∧ q ≤ (8*n + 1))
    (vb : (6*n + 2) ≤ v ∧ v ≤ (6*n + 2))
    (ub : (18*n + 3) ≤ u ∧ u ≤ (18*n + 3))
    (jb : (0) ≤ j ∧ j ≤ (24*n + 4))
    : HasCarry (30*n + 5) (30*n + 6) (15*n + 3) (-15*n - 3) (20*n + 3) (5*n + 1) (5*n + 1) (25*n + 5) (16*n + 2) q v u j := by
  by_cases h0 : (q + u + j) ≤ (44*n + 7)
  · refine ⟨0,1,0,1,?_⟩
    unfold CarryBudget mass
    omega
  · refine ⟨1,1,0,0,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem box_5_0_4 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (0) ≤ q ∧ q ≤ (8*n))
    (vb : (0) ≤ v ∧ v ≤ (15*n + 2))
    (ub : (30*n + 5) ≤ u ∧ u ≤ (30*n + 5))
    (jb : (0) ≤ j ∧ j ≤ (0))
    : HasCarry (30*n + 5) (30*n + 6) (15*n + 3) (-15*n - 3) (20*n + 3) (5*n + 1) (5*n + 1) (25*n + 5) (16*n + 2) q v u j := by
  by_cases h0 : (v + j) ≤ (14*n + 2)
  · by_cases h1 : (q + v + u) ≥ (30*n + 6)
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
theorem box_5_0_5 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (8*n + 1) ≤ q ∧ q ≤ (8*n + 1))
    (vb : (0) ≤ v ∧ v ≤ (6*n + 1))
    (ub : (30*n + 5) ≤ u ∧ u ≤ (30*n + 5))
    (jb : (0) ≤ j ∧ j ≤ (0))
    : HasCarry (30*n + 5) (30*n + 6) (15*n + 3) (-15*n - 3) (20*n + 3) (5*n + 1) (5*n + 1) (25*n + 5) (16*n + 2) q v u j := by
  refine ⟨0,0,1,0,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem box_5_0_6 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (0) ≤ q ∧ q ≤ (8*n))
    (vb : (15*n + 3) ≤ v ∧ v ≤ (15*n + 3))
    (ub : (0) ≤ u ∧ u ≤ (15*n + 1))
    (jb : (0) ≤ j ∧ j ≤ (30*n + 5))
    : HasCarry (30*n + 5) (30*n + 6) (15*n + 3) (-15*n - 3) (20*n + 3) (5*n + 1) (5*n + 1) (25*n + 5) (16*n + 2) q v u j := by
  by_cases h0 : (u + j) ≥ (30*n + 6)
  · refine ⟨0,1,0,2,?_⟩
    unfold CarryBudget mass
    omega
  · by_cases h1 : (q + j) ≤ (29*n + 5)
    · by_cases h2 : (u + j) ≥ (1)
      · refine ⟨0,1,0,1,?_⟩
        unfold CarryBudget mass
        omega
      · refine ⟨0,2,-1,1,?_⟩
        unfold CarryBudget mass
        omega
    · by_cases h3 : (q + u) ≤ (14*n)
      · refine ⟨0,2,-1,2,?_⟩
        unfold CarryBudget mass
        omega
      · refine ⟨1,0,0,0,?_⟩
        unfold CarryBudget mass
        omega

set_option maxHeartbeats 5000000 in
theorem box_5_0_7 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (0) ≤ q ∧ q ≤ (8*n))
    (vb : (15*n + 3) ≤ v ∧ v ≤ (15*n + 3))
    (ub : (15*n + 2) ≤ u ∧ u ≤ (15*n + 2))
    (jb : (0) ≤ j ∧ j ≤ (15*n + 2))
    : HasCarry (30*n + 5) (30*n + 6) (15*n + 3) (-15*n - 3) (20*n + 3) (5*n + 1) (5*n + 1) (25*n + 5) (16*n + 2) q v u j := by
  refine ⟨0,1,0,1,?_⟩
  unfold CarryBudget mass
  omega

end A369819
