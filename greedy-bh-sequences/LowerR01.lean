module

public import CoverBudget

@[expose] public section

namespace A369819

set_option maxHeartbeats 5000000 in
theorem box_1_1_0 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (0) ≤ q ∧ q ≤ (20*n - 1))
    (vb : (0) ≤ v ∧ v ≤ (15*n))
    (ub : (0) ≤ u ∧ u ≤ (30*n))
    (jb : (0) ≤ j ∧ j ≤ (30*n + 1))
    : HasCarry (30*n + 1) (30*n + 2) (15*n + 1) (-15*n - 1) (20*n) (5*n + 1) (5*n) (25*n + 2) (16*n - 1) q v u j := by
  by_cases h0 : (q + v + u + j) ≥ (55*n + 4)
  · by_cases h1 : (q + u) ≥ (25*n + 1)
    · by_cases h2 : (q + u + j) ≥ (50*n + 4)
      · by_cases h3 : (q + v + u) ≥ (30*n + 1)
        · by_cases h4 : (v + j) ≤ (44*n + 4)
          · by_cases h5 : (q + v + j) ≤ (64*n + 4)
            · refine ⟨1,0,1,0,?_⟩
              unfold CarryBudget mass
              omega
            · omega
          · by_cases h6 : (q + v + j) ≥ (50*n + 4)
            · by_cases h7 : (v + u + j) ≥ (50*n + 5)
              · by_cases h8 : (q + v + u + j) ≥ (70*n + 4)
                · refine ⟨1,1,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · by_cases h9 : (q) ≤ (14*n + 1)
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
        · by_cases h10 : (q + v) ≤ (14*n + 1)
          · refine ⟨0,0,1,1,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h11 : (v) ≤ (4*n)
            · refine ⟨1,-1,1,0,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h12 : (u + j) ≤ (44*n + 3)
              · by_cases h13 : (v + u + j) ≤ (49*n + 4)
                · refine ⟨1,0,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · omega
              · refine ⟨0,1,0,2,?_⟩
                unfold CarryBudget mass
                omega
      · by_cases h14 : (u + j) ≤ (44*n + 3)
        · by_cases h15 : (j) ≤ (24*n + 2)
          · refine ⟨1,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h16 : (v + u) ≤ (24*n + 2)
            · refine ⟨1,0,0,0,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h17 : (q) ≤ (14*n + 1)
              · by_cases h18 : (q + v) ≤ (29*n + 2)
                · by_cases h19 : (v + j) ≥ (30*n + 4)
                  · refine ⟨0,1,0,2,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨0,0,1,1,?_⟩
                    unfold CarryBudget mass
                    omega
                · omega
              · refine ⟨1,2,-1,1,?_⟩
                unfold CarryBudget mass
                omega
        · by_cases h20 : (v + u) ≥ (30*n + 1)
          · by_cases h21 : (q + j) ≤ (29*n + 3)
            · refine ⟨0,1,1,1,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,1,0,2,?_⟩
              unfold CarryBudget mass
              omega
          · by_cases h22 : (q + v) ≤ (14*n + 1)
            · refine ⟨0,0,1,1,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,1,0,2,?_⟩
              unfold CarryBudget mass
              omega
    · by_cases h23 : (v + u + j) ≥ (45*n + 3)
      · by_cases h24 : (q) ≤ (14*n + 1)
        · refine ⟨0,1,0,2,?_⟩
          unfold CarryBudget mass
          omega
        · by_cases h25 : (u) ≤ (4*n)
          · refine ⟨1,1,-1,1,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h26 : (q + v) ≥ (25*n + 2)
            · by_cases h27 : (q + v + j) ≥ (50*n + 3)
              · by_cases h28 : (q + v + u) ≥ (30*n + 2)
                · by_cases h29 : (v) ≥ (5*n + 4)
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
            · by_cases h30 : (v + u + j) ≤ (49*n + 4)
              · refine ⟨1,0,0,0,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨2,0,0,-1,?_⟩
                unfold CarryBudget mass
                omega
      · by_cases h31 : (v + u) ≤ (24*n + 2)
        · by_cases h32 : (v + j) ≤ (44*n + 4)
          · by_cases h33 : (q + v + j) ≤ (64*n + 4)
            · by_cases h34 : (u + j) ≤ (44*n + 3)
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
  · by_cases h35 : (u + j) ≤ (14*n + 2)
    · by_cases h36 : (v + j) ≤ (14*n + 2)
      · by_cases h37 : (v + u + j) ≤ (19*n + 3)
        · by_cases h38 : (j) ≤ (9*n + 1)
          · by_cases h39 : (q + v + u) ≥ (2)
            · refine ⟨1,0,0,-1,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,0,0,0,?_⟩
              unfold CarryBudget mass
              omega
          · by_cases h40 : (q + v + u) ≤ (14*n + 1)
            · refine ⟨0,0,0,1,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h41 : (v + u + j) ≥ (15*n + 2)
              · by_cases h42 : (q) ≤ (14*n + 1)
                · refine ⟨0,1,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨1,0,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
              · by_cases h43 : (q + v + j) ≥ (20*n + 3)
                · by_cases h44 : (q + v + u + j) ≥ (25*n + 3)
                  · refine ⟨1,0,0,0,?_⟩
                    unfold CarryBudget mass
                    omega
                  · by_cases h45 : (q + u + j) ≥ (20*n + 4)
                    · by_cases h46 : (v) ≤ (4*n)
                      · by_cases h47 : (q + u) ≥ (10*n + 2)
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
        · by_cases h48 : (q) ≤ (14*n + 1)
          · by_cases h49 : (q + u) ≤ (29*n + 1)
            · refine ⟨0,1,0,1,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨1,0,1,-1,?_⟩
              unfold CarryBudget mass
              omega
          · by_cases h50 : (q + u) ≥ (25*n + 2)
            · refine ⟨1,0,1,-1,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h51 : (v + u) ≤ (24*n + 2)
              · by_cases h52 : (q + u + j) ≥ (20*n + 2)
                · by_cases h53 : (q + j) ≥ (15*n + 2)
                  · refine ⟨1,0,0,0,?_⟩
                    unfold CarryBudget mass
                    omega
                  · by_cases h54 : (q + v) ≥ (25*n + 2)
                    · refine ⟨1,2,-1,0,?_⟩
                      unfold CarryBudget mass
                      omega
                    · refine ⟨2,0,0,-2,?_⟩
                      unfold CarryBudget mass
                      omega
                · refine ⟨1,2,-1,0,?_⟩
                  unfold CarryBudget mass
                  omega
              · refine ⟨1,2,-1,0,?_⟩
                unfold CarryBudget mass
                omega
      · by_cases h55 : (q + u + j) ≥ (20*n + 2)
        · by_cases h56 : (q + j) ≥ (15*n + 2)
          · by_cases h57 : (v + u) ≤ (24*n + 2)
            · by_cases h58 : (q + v + u + j) ≥ (25*n + 3)
              · refine ⟨1,0,0,0,?_⟩
                unfold CarryBudget mass
                omega
              · by_cases h59 : (v + u + j) ≥ (15*n + 2)
                · refine ⟨0,1,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · by_cases h60 : (q + v + u) ≤ (14*n + 1)
                  · refine ⟨0,0,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨1,1,-1,0,?_⟩
                    unfold CarryBudget mass
                    omega
            · by_cases h61 : (q + v + u + j) ≥ (40*n + 3)
              · refine ⟨1,1,0,0,?_⟩
                unfold CarryBudget mass
                omega
              · by_cases h62 : (u + j) ≤ (14*n + 1)
                · refine ⟨1,2,-1,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · by_cases h63 : (q) ≤ (14*n + 1)
                  · refine ⟨0,1,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · omega
          · by_cases h64 : (q + v + u + j) ≥ (40*n + 3)
            · refine ⟨1,1,0,0,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h65 : (q) ≤ (14*n + 1)
              · refine ⟨0,1,0,1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨1,2,-1,0,?_⟩
                unfold CarryBudget mass
                omega
        · by_cases h66 : (q) ≤ (14*n + 1)
          · by_cases h67 : (v + u + j) ≥ (15*n + 2)
            · refine ⟨0,1,0,1,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h68 : (q + v) ≥ (10*n + 2)
              · by_cases h69 : (q + v + j) ≥ (20*n + 2)
                · by_cases h70 : (u + j) ≤ (14*n + 1)
                  · refine ⟨1,1,-1,0,?_⟩
                    unfold CarryBudget mass
                    omega
                  · omega
                · by_cases h71 : (q + j) ≤ (14*n - 1)
                  · by_cases h72 : (q + u + j) ≤ (14*n - 1)
                    · refine ⟨0,2,-1,1,?_⟩
                      unfold CarryBudget mass
                      omega
                    · refine ⟨0,0,0,1,?_⟩
                      unfold CarryBudget mass
                      omega
                  · refine ⟨0,0,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
              · refine ⟨0,0,0,1,?_⟩
                unfold CarryBudget mass
                omega
          · by_cases h73 : (u) ≤ (4*n + 1)
            · refine ⟨1,1,-1,0,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h74 : (q + v) ≥ (25*n + 2)
              · refine ⟨1,2,-1,0,?_⟩
                unfold CarryBudget mass
                omega
              · omega
    · by_cases h75 : (v + j) ≤ (14*n + 2)
      · by_cases h76 : (q + v + u) ≥ (30*n + 2)
        · by_cases h77 : (q + u) ≥ (25*n + 2)
          · by_cases h78 : (j) ≤ (9*n + 2)
            · refine ⟨1,0,1,-1,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h79 : (q + v + j) ≥ (20*n + 2)
              · by_cases h80 : (q + v) ≥ (10*n + 1)
                · by_cases h81 : (v + u + j) ≥ (20*n + 4)
                  · by_cases h82 : (q + v + u + j) ≥ (40*n + 3)
                    · refine ⟨1,1,0,0,?_⟩
                      unfold CarryBudget mass
                      omega
                    · by_cases h83 : (q) ≤ (14*n + 1)
                      · by_cases h84 : (q + u) ≤ (29*n + 1)
                        · refine ⟨0,1,0,1,?_⟩
                          unfold CarryBudget mass
                          omega
                        · refine ⟨1,-1,1,-1,?_⟩
                          unfold CarryBudget mass
                          omega
                      · refine ⟨1,0,0,0,?_⟩
                        unfold CarryBudget mass
                        omega
                  · refine ⟨1,0,0,0,?_⟩
                    unfold CarryBudget mass
                    omega
                · refine ⟨0,0,1,1,?_⟩
                  unfold CarryBudget mass
                  omega
              · by_cases h85 : (u + j) ≥ (30*n + 3)
                · by_cases h86 : (v + u + j) ≥ (30*n + 2)
                  · refine ⟨0,0,1,1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · omega
                · by_cases h87 : (q + u) ≤ (29*n + 1)
                  · refine ⟨0,1,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · by_cases h88 : (v) ≤ (4*n)
                    · refine ⟨1,-1,1,-1,?_⟩
                      unfold CarryBudget mass
                      omega
                    · omega
          · by_cases h89 : (q) ≤ (14*n + 1)
            · refine ⟨0,1,0,1,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨1,0,0,0,?_⟩
              unfold CarryBudget mass
              omega
        · by_cases h90 : (q + v + j) ≤ (14*n + 2)
          · by_cases h91 : (v) ≤ (14*n + 1)
            · by_cases h92 : (q + v) ≤ (14*n + 1)
              · refine ⟨0,0,1,0,?_⟩
                unfold CarryBudget mass
                omega
              · by_cases h93 : (q + u) ≤ (29*n + 1)
                · by_cases h94 : (v + u + j) ≥ (15*n + 2)
                  · by_cases h95 : (v + j) ≥ (2)
                    · refine ⟨0,1,0,1,?_⟩
                      unfold CarryBudget mass
                      omega
                    · omega
                  · refine ⟨1,-1,1,-1,?_⟩
                    unfold CarryBudget mass
                    omega
                · refine ⟨1,-1,1,-1,?_⟩
                  unfold CarryBudget mass
                  omega
            · refine ⟨0,1,0,1,?_⟩
              unfold CarryBudget mass
              omega
          · by_cases h96 : (v) ≤ (4*n)
            · by_cases h97 : (q + u) ≥ (10*n + 2)
              · by_cases h98 : (v + u + j) ≤ (34*n + 3)
                · by_cases h99 : (q + u + j) ≥ (20*n + 4)
                  · by_cases h100 : (v + u) ≤ (24*n + 1)
                    · refine ⟨1,-1,1,-1,?_⟩
                      unfold CarryBudget mass
                      omega
                    · by_cases h101 : (q + u) ≤ (29*n + 1)
                      · refine ⟨0,1,0,1,?_⟩
                        unfold CarryBudget mass
                        omega
                      · by_cases h102 : (u + j) ≥ (30*n + 3)
                        · refine ⟨0,0,1,1,?_⟩
                          unfold CarryBudget mass
                          omega
                        · omega
                  · by_cases h103 : (v + u + j) ≥ (15*n + 2)
                    · refine ⟨0,1,0,1,?_⟩
                      unfold CarryBudget mass
                      omega
                    · refine ⟨0,0,0,1,?_⟩
                      unfold CarryBudget mass
                      omega
                · refine ⟨0,0,1,1,?_⟩
                  unfold CarryBudget mass
                  omega
              · refine ⟨0,0,0,1,?_⟩
                unfold CarryBudget mass
                omega
            · by_cases h104 : (q) ≤ (14*n + 1)
              · refine ⟨0,1,0,1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨1,0,0,0,?_⟩
                unfold CarryBudget mass
                omega
      · by_cases h105 : (v + u) ≤ (24*n + 2)
        · by_cases h106 : (q + j) ≥ (15*n + 2)
          · by_cases h107 : (q + v + u + j) ≥ (25*n + 3)
            · by_cases h108 : (u + j) ≤ (44*n + 3)
              · by_cases h109 : (u) ≤ (19*n + 1)
                · by_cases h110 : (q + v + j) ≥ (20*n + 3)
                  · by_cases h111 : (q + u + j) ≥ (20*n + 2)
                    · by_cases h112 : (v + u + j) ≤ (49*n + 4)
                      · by_cases h113 : (v + j) ≤ (44*n + 4)
                        · by_cases h114 : (q + v + u) ≥ (1)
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
                · by_cases h115 : (q + v) ≤ (14*n + 1)
                  · by_cases h116 : (u + j) ≥ (30*n + 3)
                    · refine ⟨0,0,1,1,?_⟩
                      unfold CarryBudget mass
                      omega
                    · by_cases h117 : (q + u) ≤ (29*n + 1)
                      · refine ⟨0,1,0,1,?_⟩
                        unfold CarryBudget mass
                        omega
                      · by_cases h118 : (q + v) ≥ (10*n + 1)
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
            · by_cases h119 : (q + v + u) ≤ (14*n + 1)
              · refine ⟨0,0,0,1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,1,0,1,?_⟩
                unfold CarryBudget mass
                omega
          · by_cases h120 : (q) ≤ (14*n + 1)
            · by_cases h121 : (v + u + j) ≥ (15*n + 2)
              · refine ⟨0,1,0,1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,0,0,1,?_⟩
                unfold CarryBudget mass
                omega
            · omega
        · by_cases h122 : (q + v + u + j) ≥ (40*n + 3)
          · by_cases h123 : (u + j) ≤ (44*n + 3)
            · by_cases h124 : (q + v) ≥ (10*n + 1)
              · by_cases h125 : (q + v + u) ≥ (30*n + 2)
                · by_cases h126 : (q + v + j) ≥ (20*n + 2)
                  · by_cases h127 : (j) ≤ (24*n + 2)
                    · refine ⟨1,1,0,0,?_⟩
                      unfold CarryBudget mass
                      omega
                    · by_cases h128 : (v + j) ≥ (30*n + 4)
                      · refine ⟨0,1,0,2,?_⟩
                        unfold CarryBudget mass
                        omega
                      · refine ⟨0,0,1,1,?_⟩
                        unfold CarryBudget mass
                        omega
                  · by_cases h129 : (v + u) ≥ (30*n + 3)
                    · by_cases h130 : (q + j) ≤ (14*n)
                      · refine ⟨0,2,0,1,?_⟩
                        unfold CarryBudget mass
                        omega
                      · refine ⟨0,0,1,1,?_⟩
                        unfold CarryBudget mass
                        omega
                    · by_cases h131 : (q + u) ≤ (29*n + 1)
                      · refine ⟨0,1,0,1,?_⟩
                        unfold CarryBudget mass
                        omega
                      · refine ⟨0,0,1,1,?_⟩
                        unfold CarryBudget mass
                        omega
                · by_cases h132 : (q + u + j) ≤ (44*n + 2)
                  · by_cases h133 : (q + j) ≤ (29*n + 2)
                    · refine ⟨0,1,0,1,?_⟩
                      unfold CarryBudget mass
                      omega
                    · refine ⟨0,1,0,2,?_⟩
                      unfold CarryBudget mass
                      omega
                  · by_cases h134 : (q + v) ≤ (14*n + 1)
                    · refine ⟨0,0,1,1,?_⟩
                      unfold CarryBudget mass
                      omega
                    · by_cases h135 : (v + j) ≥ (30*n + 4)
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
          · by_cases h136 : (q) ≤ (14*n + 1)
            · refine ⟨0,1,0,1,?_⟩
              unfold CarryBudget mass
              omega
            · omega

set_option maxHeartbeats 5000000 in
theorem box_1_1_1 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (0) ≤ q ∧ q ≤ (20*n - 1))
    (vb : (0) ≤ v ∧ v ≤ (15*n))
    (ub : (30*n + 1) ≤ u ∧ u ≤ (30*n + 1))
    (jb : (0) ≤ j ∧ j ≤ (0))
    : HasCarry (30*n + 1) (30*n + 2) (15*n + 1) (-15*n - 1) (20*n) (5*n + 1) (5*n) (25*n + 2) (16*n - 1) q v u j := by
  by_cases h0 : (v + j) ≤ (14*n + 2)
  · by_cases h1 : (q + v + j) ≤ (34*n + 2)
    · by_cases h2 : (q + v + u) ≥ (30*n + 2)
      · refine ⟨1,0,1,-1,?_⟩
        unfold CarryBudget mass
        omega
      · refine ⟨0,0,1,0,?_⟩
        unfold CarryBudget mass
        omega
    · omega
  · by_cases h3 : (q + v + j) ≥ (20*n + 2)
    · refine ⟨1,1,0,0,?_⟩
      unfold CarryBudget mass
      omega
    · refine ⟨0,2,0,1,?_⟩
      unfold CarryBudget mass
      omega

set_option maxHeartbeats 5000000 in
theorem box_1_1_2 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (0) ≤ q ∧ q ≤ (20*n - 1))
    (vb : (15*n + 1) ≤ v ∧ v ≤ (15*n + 1))
    (ub : (0) ≤ u ∧ u ≤ (15*n - 1))
    (jb : (0) ≤ j ∧ j ≤ (30*n + 1))
    : HasCarry (30*n + 1) (30*n + 2) (15*n + 1) (-15*n - 1) (20*n) (5*n + 1) (5*n) (25*n + 2) (16*n - 1) q v u j := by
  by_cases h0 : (v + u + j) ≤ (19*n + 3)
  · by_cases h1 : (v + j) ≤ (14*n + 2)
    · refine ⟨1,0,0,-1,?_⟩
      unfold CarryBudget mass
      omega
    · by_cases h2 : (q + v + j) ≥ (20*n + 2)
      · by_cases h3 : (u) ≤ (4*n + 1)
        · refine ⟨1,1,-1,0,?_⟩
          unfold CarryBudget mass
          omega
        · by_cases h4 : (q) ≤ (14*n + 1)
          · refine ⟨0,1,0,1,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨1,2,-1,0,?_⟩
            unfold CarryBudget mass
            omega
      · refine ⟨0,2,-1,1,?_⟩
        unfold CarryBudget mass
        omega
  · by_cases h5 : (q + u + j) ≥ (50*n + 3)
    · by_cases h6 : (v + u + j) ≥ (50*n + 5)
      · by_cases h7 : (q + v + u + j) ≥ (70*n + 4)
        · refine ⟨1,1,0,1,?_⟩
          unfold CarryBudget mass
          omega
        · by_cases h8 : (q + v) ≥ (25*n + 2)
          · by_cases h9 : (u + j) ≤ (44*n + 2)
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
    · by_cases h10 : (q + v + u + j) ≥ (55*n + 3)
      · by_cases h11 : (v + u + j) ≤ (49*n + 4)
        · by_cases h12 : (v + u) ≤ (24*n + 2)
          · by_cases h13 : (v + j) ≤ (44*n + 4)
            · by_cases h14 : (q + v + j) ≤ (64*n + 4)
              · refine ⟨1,0,0,0,?_⟩
                unfold CarryBudget mass
                omega
              · omega
            · by_cases h15 : (u) ≤ (4*n)
              · refine ⟨1,1,-1,1,?_⟩
                unfold CarryBudget mass
                omega
              · by_cases h16 : (q) ≤ (14*n + 1)
                · by_cases h17 : (q + v) ≤ (29*n + 2)
                  · refine ⟨0,1,0,2,?_⟩
                    unfold CarryBudget mass
                    omega
                  · omega
                · refine ⟨1,2,-1,1,?_⟩
                  unfold CarryBudget mass
                  omega
          · by_cases h18 : (j) ≤ (24*n + 2)
            · refine ⟨1,1,0,0,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h19 : (q) ≤ (14*n + 1)
              · by_cases h20 : (q + v) ≤ (29*n + 2)
                · refine ⟨0,1,0,2,?_⟩
                  unfold CarryBudget mass
                  omega
                · omega
              · refine ⟨1,2,-1,1,?_⟩
                unfold CarryBudget mass
                omega
        · by_cases h21 : (q) ≤ (14*n + 1)
          · by_cases h22 : (q + v) ≤ (29*n + 2)
            · by_cases h23 : (q + u) ≤ (29*n)
              · by_cases h24 : (q + v + u) ≤ (44*n + 1)
                · refine ⟨0,1,0,2,?_⟩
                  unfold CarryBudget mass
                  omega
                · omega
              · omega
            · omega
          · by_cases h25 : (q + v + j) ≥ (50*n + 3)
            · refine ⟨1,2,-1,1,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨1,1,0,0,?_⟩
              unfold CarryBudget mass
              omega
      · by_cases h26 : (q + j) ≤ (29*n + 2)
        · by_cases h27 : (q) ≤ (14*n + 1)
          · refine ⟨0,1,0,1,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h28 : (v + u) ≤ (24*n + 2)
            · by_cases h29 : (q + u + j) ≥ (20*n + 2)
              · by_cases h30 : (q + j) ≥ (15*n + 2)
                · refine ⟨1,0,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨1,2,-1,0,?_⟩
                  unfold CarryBudget mass
                  omega
              · by_cases h31 : (u) ≤ (4*n + 1)
                · refine ⟨1,1,-1,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨1,2,-1,0,?_⟩
                  unfold CarryBudget mass
                  omega
            · by_cases h32 : (q + v + u + j) ≥ (40*n + 3)
              · refine ⟨1,1,0,0,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨1,2,-1,0,?_⟩
                unfold CarryBudget mass
                omega
        · by_cases h33 : (v + u + j) ≤ (49*n + 4)
          · by_cases h34 : (v + u) ≤ (24*n + 2)
            · by_cases h35 : (q + v + u) ≤ (44*n + 2)
              · by_cases h36 : (v + j) ≤ (44*n + 4)
                · refine ⟨1,0,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨0,2,-1,2,?_⟩
                  unfold CarryBudget mass
                  omega
              · omega
            · by_cases h37 : (q + v + u) ≥ (30*n + 2)
              · by_cases h38 : (j) ≤ (24*n + 2)
                · refine ⟨1,1,0,0,?_⟩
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

set_option maxHeartbeats 5000000 in
theorem box_1_1_3 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (0) ≤ q ∧ q ≤ (20*n - 1))
    (vb : (15*n + 1) ≤ v ∧ v ≤ (15*n + 1))
    (ub : (15*n) ≤ u ∧ u ≤ (15*n))
    (jb : (0) ≤ j ∧ j ≤ (15*n))
    : HasCarry (30*n + 1) (30*n + 2) (15*n + 1) (-15*n - 1) (20*n) (5*n + 1) (5*n) (25*n + 2) (16*n - 1) q v u j := by
  by_cases h0 : (q + v + u + j) ≥ (40*n + 3)
  · by_cases h1 : (q + v + u) ≥ (30*n + 2)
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
theorem box_1_1_4 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (20*n) ≤ q ∧ q ≤ (20*n))
    (vb : (0) ≤ v ∧ v ≤ (5*n))
    (ub : (0) ≤ u ∧ u ≤ (30*n))
    (jb : (0) ≤ j ∧ j ≤ (30*n + 1))
    : HasCarry (30*n + 1) (30*n + 2) (15*n + 1) (-15*n - 1) (20*n) (5*n + 1) (5*n) (25*n + 2) (16*n - 1) q v u j := by
  by_cases h0 : (v + u + j) ≥ (35*n + 4)
  · by_cases h1 : (u) ≥ (5*n + 1)
    · by_cases h2 : (v + u) ≥ (10*n + 1)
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
    · by_cases h4 : (q + u + j) ≥ (40*n + 5)
      · by_cases h5 : (q + u) ≥ (35*n + 3)
        · by_cases h6 : (v + u) ≤ (34*n + 2)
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
        · by_cases h9 : (v + u) ≤ (24*n + 1)
          · by_cases h10 : (v) ≤ (4*n)
            · by_cases h11 : (q + u + j) ≥ (20*n + 4)
              · refine ⟨1,-1,1,-1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨1,0,0,-1,?_⟩
                unfold CarryBudget mass
                omega
            · by_cases h12 : (q + u) ≤ (24*n)
              · by_cases h13 : (q + u + j) ≤ (34*n)
                · refine ⟨1,1,-1,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨1,0,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
              · by_cases h14 : (u) ≤ (19*n + 1)
                · refine ⟨1,0,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨1,0,1,-1,?_⟩
                  unfold CarryBudget mass
                  omega
          · refine ⟨1,0,1,-1,?_⟩
            unfold CarryBudget mass
            omega
    · by_cases h15 : (u) ≤ (19*n + 1)
      · refine ⟨1,0,0,0,?_⟩
        unfold CarryBudget mass
        omega
      · refine ⟨1,1,0,0,?_⟩
        unfold CarryBudget mass
        omega

set_option maxHeartbeats 5000000 in
theorem box_1_1_5 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (20*n) ≤ q ∧ q ≤ (20*n))
    (vb : (0) ≤ v ∧ v ≤ (5*n))
    (ub : (30*n + 1) ≤ u ∧ u ≤ (30*n + 1))
    (jb : (0) ≤ j ∧ j ≤ (0))
    : HasCarry (30*n + 1) (30*n + 2) (15*n + 1) (-15*n - 1) (20*n) (5*n + 1) (5*n) (25*n + 2) (16*n - 1) q v u j := by
  refine ⟨1,0,1,-1,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem box_1_1_6 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (20*n) ≤ q ∧ q ≤ (20*n))
    (vb : (5*n + 1) ≤ v ∧ v ≤ (5*n + 1))
    (ub : (0) ≤ u ∧ u ≤ (5*n - 1))
    (jb : (0) ≤ j ∧ j ≤ (30*n + 1))
    : HasCarry (30*n + 1) (30*n + 2) (15*n + 1) (-15*n - 1) (20*n) (5*n + 1) (5*n) (25*n + 2) (16*n - 1) q v u j := by
  by_cases h0 : (u + j) ≥ (2)
  · refine ⟨1,0,0,0,?_⟩
    unfold CarryBudget mass
    omega
  · refine ⟨1,0,0,-1,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem box_1_1_7 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (20*n) ≤ q ∧ q ≤ (20*n))
    (vb : (5*n + 1) ≤ v ∧ v ≤ (5*n + 1))
    (ub : (5*n) ≤ u ∧ u ≤ (5*n))
    (jb : (0) ≤ j ∧ j ≤ (25*n + 1))
    : HasCarry (30*n + 1) (30*n + 2) (15*n + 1) (-15*n - 1) (20*n) (5*n + 1) (5*n) (25*n + 2) (16*n - 1) q v u j := by
  refine ⟨1,0,0,0,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem box_1_0_0 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (0) ≤ q ∧ q ≤ (8*n - 1))
    (vb : (0) ≤ v ∧ v ≤ (15*n))
    (ub : (0) ≤ u ∧ u ≤ (30*n))
    (jb : (0) ≤ j ∧ j ≤ (30*n + 1))
    : HasCarry (30*n + 1) (30*n + 2) (15*n + 1) (-15*n - 1) (20*n) (5*n + 1) (5*n) (25*n + 2) (16*n) q v u j := by
  by_cases h0 : (v + u + j) ≥ (60*n + 4)
  · refine ⟨0,2,0,2,?_⟩
    unfold CarryBudget mass
    omega
  · by_cases h1 : (v + u + j) ≥ (45*n + 3)
    · by_cases h2 : (q + v) ≤ (14*n)
      · refine ⟨0,0,1,1,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h3 : (q + v + u) ≥ (30*n + 2)
        · by_cases h4 : (u + j) ≤ (44*n + 2)
          · by_cases h5 : (j) ≤ (24*n + 1)
            · by_cases h6 : (q + v + j) ≥ (20*n + 2)
              · refine ⟨1,1,0,0,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,1,1,1,?_⟩
                unfold CarryBudget mass
                omega
            · refine ⟨0,1,0,2,?_⟩
              unfold CarryBudget mass
              omega
          · by_cases h7 : (q + u) ≥ (25*n + 1)
            · by_cases h8 : (q + u + j) ≥ (50*n + 4)
              · refine ⟨1,0,1,0,?_⟩
                unfold CarryBudget mass
                omega
              · by_cases h9 : (v + u) ≥ (30*n + 1)
                · by_cases h10 : (q + j) ≤ (29*n + 2)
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
        · by_cases h11 : (v + j) ≥ (30*n + 4)
          · refine ⟨0,1,0,2,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h12 : (v + u) ≤ (24*n + 1)
            · refine ⟨1,0,0,0,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,1,0,1,?_⟩
              unfold CarryBudget mass
              omega
    · by_cases h13 : (u + j) ≤ (14*n + 1)
      · by_cases h14 : (v + u + j) ≥ (15*n + 2)
        · refine ⟨0,1,0,1,?_⟩
          unfold CarryBudget mass
          omega
        · by_cases h15 : (j) ≤ (9*n)
          · by_cases h16 : (v + j) ≤ (14*n + 1)
            · by_cases h17 : (q + v + u) ≥ (2)
              · refine ⟨1,0,0,-1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,0,0,0,?_⟩
                unfold CarryBudget mass
                omega
            · by_cases h18 : (q + u + j) ≤ (14*n - 2)
              · refine ⟨0,2,-1,1,?_⟩
                unfold CarryBudget mass
                omega
              · by_cases h19 : (q + v + u) ≤ (14*n)
                · refine ⟨0,0,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · by_cases h20 : (q + v + j) ≥ (20*n + 2)
                  · refine ⟨1,1,-1,0,?_⟩
                    unfold CarryBudget mass
                    omega
                  · omega
          · refine ⟨0,0,0,1,?_⟩
            unfold CarryBudget mass
            omega
      · by_cases h21 : (v + u) ≤ (24*n + 1)
        · by_cases h22 : (q + v + j) ≥ (20*n + 3)
          · by_cases h23 : (q + j) ≥ (15*n + 2)
            · by_cases h24 : (u) ≤ (19*n)
              · by_cases h25 : (q + u + j) ≥ (20*n + 2)
                · by_cases h26 : (q + v + u + j) ≥ (25*n + 3)
                  · by_cases h27 : (u + j) ≤ (44*n + 2)
                    · by_cases h28 : (v + j) ≤ (44*n + 3)
                      · by_cases h29 : (q + v + u) ≥ (1)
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
                  · by_cases h30 : (q + v + u) ≤ (14*n)
                    · refine ⟨0,0,0,1,?_⟩
                      unfold CarryBudget mass
                      omega
                    · refine ⟨0,1,0,1,?_⟩
                      unfold CarryBudget mass
                      omega
                · by_cases h31 : (v + u + j) ≥ (15*n + 2)
                  · refine ⟨0,1,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨0,0,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
              · by_cases h32 : (u + j) ≥ (30*n + 3)
                · refine ⟨0,0,1,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · by_cases h33 : (q + u) ≤ (29*n)
                  · refine ⟨0,1,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · omega
            · refine ⟨0,1,0,1,?_⟩
              unfold CarryBudget mass
              omega
          · by_cases h34 : (q + u) ≤ (29*n)
            · by_cases h35 : (v + u + j) ≥ (15*n + 2)
              · by_cases h36 : (v + j) ≥ (2)
                · by_cases h37 : (q + u + j) ≤ (44*n + 1)
                  · by_cases h38 : (v + u) ≥ (1)
                    · refine ⟨0,1,0,1,?_⟩
                      unfold CarryBudget mass
                      omega
                    · refine ⟨0,0,0,1,?_⟩
                      unfold CarryBudget mass
                      omega
                  · refine ⟨0,0,1,1,?_⟩
                    unfold CarryBudget mass
                    omega
                · refine ⟨0,0,1,0,?_⟩
                  unfold CarryBudget mass
                  omega
              · by_cases h39 : (q + u) ≥ (10*n + 2)
                · by_cases h40 : (q + v + j) ≤ (14*n + 1)
                  · refine ⟨0,0,1,0,?_⟩
                    unfold CarryBudget mass
                    omega
                  · by_cases h41 : (q + u + j) ≥ (20*n + 4)
                    · refine ⟨1,-1,1,-1,?_⟩
                      unfold CarryBudget mass
                      omega
                    · refine ⟨0,0,0,1,?_⟩
                      unfold CarryBudget mass
                      omega
                · refine ⟨0,0,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
            · by_cases h42 : (v + u + j) ≤ (34*n + 2)
              · by_cases h43 : (v + u) ≤ (24*n)
                · refine ⟨1,-1,1,-1,?_⟩
                  unfold CarryBudget mass
                  omega
                · by_cases h44 : (q + v + j) ≤ (14*n + 1)
                  · refine ⟨0,0,1,0,?_⟩
                    unfold CarryBudget mass
                    omega
                  · by_cases h45 : (u + j) ≥ (30*n + 3)
                    · refine ⟨0,0,1,1,?_⟩
                      unfold CarryBudget mass
                      omega
                    · by_cases h46 : (q + v + u) ≥ (30*n + 2)
                      · refine ⟨1,0,1,-1,?_⟩
                        unfold CarryBudget mass
                        omega
                      · omega
              · refine ⟨0,0,1,1,?_⟩
                unfold CarryBudget mass
                omega
        · by_cases h47 : (q + u + j) ≤ (44*n + 1)
          · by_cases h48 : (q + u) ≤ (29*n)
            · by_cases h49 : (v + j) ≥ (2)
              · refine ⟨0,1,0,1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,0,1,0,?_⟩
                unfold CarryBudget mass
                omega
            · by_cases h50 : (v + j) ≤ (14*n + 1)
              · by_cases h51 : (j) ≤ (9*n + 1)
                · by_cases h52 : (q + v + u) ≥ (30*n + 2)
                  · refine ⟨1,0,1,-1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · by_cases h53 : (q + v + j) ≤ (14*n + 1)
                    · refine ⟨0,0,1,0,?_⟩
                      unfold CarryBudget mass
                      omega
                    · refine ⟨0,0,1,1,?_⟩
                      unfold CarryBudget mass
                      omega
                · refine ⟨0,0,1,1,?_⟩
                  unfold CarryBudget mass
                  omega
              · by_cases h54 : (q + v) ≥ (10*n + 1)
                · by_cases h55 : (q + v + j) ≥ (20*n + 2)
                  · refine ⟨1,1,0,0,?_⟩
                    unfold CarryBudget mass
                    omega
                  · by_cases h56 : (v + u) ≥ (30*n + 3)
                    · by_cases h57 : (q + j) ≤ (14*n - 1)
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
          · by_cases h58 : (q + v) ≤ (14*n)
            · refine ⟨0,0,1,1,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h59 : (q + v + u) ≥ (30*n + 2)
              · refine ⟨1,1,0,0,?_⟩
                unfold CarryBudget mass
                omega
              · omega

set_option maxHeartbeats 5000000 in
theorem box_1_0_1 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (8*n) ≤ q ∧ q ≤ (8*n))
    (vb : (0) ≤ v ∧ v ≤ (6*n))
    (ub : (0) ≤ u ∧ u ≤ (30*n))
    (jb : (0) ≤ j ∧ j ≤ (30*n + 1))
    : HasCarry (30*n + 1) (30*n + 2) (15*n + 1) (-15*n - 1) (20*n) (5*n + 1) (5*n) (25*n + 2) (16*n) q v u j := by
  by_cases h0 : (u + j) ≥ (30*n + 3)
  · refine ⟨0,0,1,1,?_⟩
    unfold CarryBudget mass
    omega
  · by_cases h1 : (q + v + j) ≤ (14*n + 1)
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
    · by_cases h4 : (q + v + u) ≤ (14*n)
      · refine ⟨0,0,0,1,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h5 : (q + u) ≤ (29*n)
        · by_cases h6 : (q + j) ≤ (29*n + 1)
          · by_cases h7 : (v + u + j) ≥ (15*n + 2)
            · refine ⟨0,1,0,1,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h8 : (u + j) ≤ (14*n + 1)
              · by_cases h9 : (v + j) ≤ (14*n + 1)
                · refine ⟨1,0,0,-1,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨1,1,-1,0,?_⟩
                  unfold CarryBudget mass
                  omega
              · refine ⟨1,-1,1,-1,?_⟩
                unfold CarryBudget mass
                omega
          · refine ⟨1,0,0,0,?_⟩
            unfold CarryBudget mass
            omega
        · by_cases h10 : (q + v + u) ≥ (30*n + 2)
          · by_cases h11 : (v + j) ≤ (14*n + 1)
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
theorem box_1_0_2 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (8*n) ≤ q ∧ q ≤ (8*n))
    (vb : (6*n + 1) ≤ v ∧ v ≤ (6*n + 1))
    (ub : (0) ≤ u ∧ u ≤ (18*n))
    (jb : (0) ≤ j ∧ j ≤ (30*n + 1))
    : HasCarry (30*n + 1) (30*n + 2) (15*n + 1) (-15*n - 1) (20*n) (5*n + 1) (5*n) (25*n + 2) (16*n) q v u j := by
  by_cases h0 : (q + u + j) ≤ (44*n + 1)
  · by_cases h1 : (v + u + j) ≥ (15*n + 2)
    · by_cases h2 : (q + j) ≤ (29*n + 1)
      · refine ⟨0,1,0,1,?_⟩
        unfold CarryBudget mass
        omega
      · refine ⟨1,0,0,0,?_⟩
        unfold CarryBudget mass
        omega
    · by_cases h3 : (v + j) ≤ (14*n + 1)
      · refine ⟨1,0,0,-1,?_⟩
        unfold CarryBudget mass
        omega
      · refine ⟨1,1,-1,0,?_⟩
        unfold CarryBudget mass
        omega
  · by_cases h4 : (v + j) ≥ (30*n + 4)
    · by_cases h5 : (v + u + j) ≥ (45*n + 3)
      · refine ⟨0,1,0,2,?_⟩
        unfold CarryBudget mass
        omega
      · refine ⟨1,0,0,0,?_⟩
        unfold CarryBudget mass
        omega
    · refine ⟨1,0,0,0,?_⟩
      unfold CarryBudget mass
      omega

set_option maxHeartbeats 5000000 in
theorem box_1_0_3 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (8*n) ≤ q ∧ q ≤ (8*n))
    (vb : (6*n + 1) ≤ v ∧ v ≤ (6*n + 1))
    (ub : (18*n + 1) ≤ u ∧ u ≤ (18*n + 1))
    (jb : (0) ≤ j ∧ j ≤ (24*n + 1))
    : HasCarry (30*n + 1) (30*n + 2) (15*n + 1) (-15*n - 1) (20*n) (5*n + 1) (5*n) (25*n + 2) (16*n) q v u j := by
  by_cases h0 : (q + u + j) ≤ (44*n + 1)
  · refine ⟨0,1,0,1,?_⟩
    unfold CarryBudget mass
    omega
  · refine ⟨1,1,0,0,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem box_1_0_4 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (0) ≤ q ∧ q ≤ (8*n - 1))
    (vb : (0) ≤ v ∧ v ≤ (15*n))
    (ub : (30*n + 1) ≤ u ∧ u ≤ (30*n + 1))
    (jb : (0) ≤ j ∧ j ≤ (0))
    : HasCarry (30*n + 1) (30*n + 2) (15*n + 1) (-15*n - 1) (20*n) (5*n + 1) (5*n) (25*n + 2) (16*n) q v u j := by
  by_cases h0 : (v + j) ≤ (14*n + 1)
  · by_cases h1 : (q + v + u) ≥ (30*n + 2)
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
theorem box_1_0_5 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (8*n) ≤ q ∧ q ≤ (8*n))
    (vb : (0) ≤ v ∧ v ≤ (6*n))
    (ub : (30*n + 1) ≤ u ∧ u ≤ (30*n + 1))
    (jb : (0) ≤ j ∧ j ≤ (0))
    : HasCarry (30*n + 1) (30*n + 2) (15*n + 1) (-15*n - 1) (20*n) (5*n + 1) (5*n) (25*n + 2) (16*n) q v u j := by
  refine ⟨0,0,1,0,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem box_1_0_6 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (0) ≤ q ∧ q ≤ (8*n - 1))
    (vb : (15*n + 1) ≤ v ∧ v ≤ (15*n + 1))
    (ub : (0) ≤ u ∧ u ≤ (15*n - 1))
    (jb : (0) ≤ j ∧ j ≤ (30*n + 1))
    : HasCarry (30*n + 1) (30*n + 2) (15*n + 1) (-15*n - 1) (20*n) (5*n + 1) (5*n) (25*n + 2) (16*n) q v u j := by
  by_cases h0 : (u + j) ≥ (30*n + 2)
  · refine ⟨0,1,0,2,?_⟩
    unfold CarryBudget mass
    omega
  · by_cases h1 : (q + j) ≤ (29*n + 1)
    · by_cases h2 : (u + j) ≥ (1)
      · refine ⟨0,1,0,1,?_⟩
        unfold CarryBudget mass
        omega
      · refine ⟨0,2,-1,1,?_⟩
        unfold CarryBudget mass
        omega
    · by_cases h3 : (q + u) ≤ (14*n - 2)
      · refine ⟨0,2,-1,2,?_⟩
        unfold CarryBudget mass
        omega
      · refine ⟨1,0,0,0,?_⟩
        unfold CarryBudget mass
        omega

set_option maxHeartbeats 5000000 in
theorem box_1_0_7 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (0) ≤ q ∧ q ≤ (8*n - 1))
    (vb : (15*n + 1) ≤ v ∧ v ≤ (15*n + 1))
    (ub : (15*n) ≤ u ∧ u ≤ (15*n))
    (jb : (0) ≤ j ∧ j ≤ (15*n))
    : HasCarry (30*n + 1) (30*n + 2) (15*n + 1) (-15*n - 1) (20*n) (5*n + 1) (5*n) (25*n + 2) (16*n) q v u j := by
  refine ⟨0,1,0,1,?_⟩
  unfold CarryBudget mass
  omega

end A369819
