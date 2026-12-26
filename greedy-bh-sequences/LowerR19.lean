module

public import CoverBudget

@[expose] public section

namespace A369819

set_option maxHeartbeats 5000000 in
theorem box_19_1_0 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (0) ≤ q ∧ q ≤ (20*n + 11))
    (vb : (0) ≤ v ∧ v ≤ (15*n + 9))
    (ub : (0) ≤ u ∧ u ≤ (30*n + 18))
    (jb : (0) ≤ j ∧ j ≤ (30*n + 19))
    : HasCarry (30*n + 19) (30*n + 20) (15*n + 10) (-15*n - 10) (20*n + 12) (5*n + 4) (5*n + 3) (25*n + 17) (16*n + 9) q v u j := by
  by_cases h0 : (q + v + u + j) ≥ (55*n + 37)
  · by_cases h1 : (q + u) ≥ (25*n + 16)
    · by_cases h2 : (q + u + j) ≥ (50*n + 34)
      · by_cases h3 : (q + v + u) ≥ (30*n + 19)
        · by_cases h4 : (v + j) ≤ (44*n + 30)
          · by_cases h5 : (q + v + j) ≤ (64*n + 42)
            · refine ⟨1,0,1,0,?_⟩
              unfold CarryBudget mass
              omega
            · omega
          · by_cases h6 : (q + v + j) ≥ (50*n + 34)
            · by_cases h7 : (v + u + j) ≥ (50*n + 35)
              · by_cases h8 : (q + v + u + j) ≥ (70*n + 46)
                · refine ⟨1,1,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · by_cases h9 : (q) ≤ (14*n + 9)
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
        · by_cases h10 : (q + v) ≤ (14*n + 9)
          · refine ⟨0,0,1,1,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h11 : (v) ≤ (4*n + 2)
            · refine ⟨1,-1,1,0,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h12 : (u + j) ≤ (44*n + 29)
              · refine ⟨1,0,0,0,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,1,0,2,?_⟩
                unfold CarryBudget mass
                omega
      · by_cases h13 : (u + j) ≤ (44*n + 29)
        · by_cases h14 : (j) ≤ (24*n + 16)
          · refine ⟨1,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h15 : (v + u) ≤ (24*n + 16)
            · refine ⟨1,0,0,0,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h16 : (q) ≤ (14*n + 9)
              · by_cases h17 : (v + j) ≥ (30*n + 22)
                · refine ⟨0,1,0,2,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨0,0,1,1,?_⟩
                  unfold CarryBudget mass
                  omega
              · refine ⟨1,2,-1,1,?_⟩
                unfold CarryBudget mass
                omega
        · by_cases h18 : (v + u) ≥ (30*n + 19)
          · by_cases h19 : (q + j) ≤ (29*n + 20)
            · refine ⟨0,1,1,1,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,1,0,2,?_⟩
              unfold CarryBudget mass
              omega
          · by_cases h20 : (q + v) ≤ (14*n + 9)
            · refine ⟨0,0,1,1,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,1,0,2,?_⟩
              unfold CarryBudget mass
              omega
    · by_cases h21 : (v + u + j) ≥ (45*n + 30)
      · by_cases h22 : (q) ≤ (14*n + 9)
        · refine ⟨0,1,0,2,?_⟩
          unfold CarryBudget mass
          omega
        · by_cases h23 : (u) ≤ (4*n + 2)
          · refine ⟨1,1,-1,1,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h24 : (q + v) ≥ (25*n + 17)
            · by_cases h25 : (q + v + j) ≥ (50*n + 33)
              · by_cases h26 : (q + v + u) ≥ (30*n + 20)
                · by_cases h27 : (v) ≥ (5*n + 7)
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
            · by_cases h28 : (v + u + j) ≤ (49*n + 33)
              · refine ⟨1,0,0,0,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨2,0,0,-1,?_⟩
                unfold CarryBudget mass
                omega
      · by_cases h29 : (v + u) ≤ (24*n + 16)
        · by_cases h30 : (v + j) ≤ (44*n + 30)
          · by_cases h31 : (q + v + j) ≤ (64*n + 42)
            · by_cases h32 : (u + j) ≤ (44*n + 29)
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
  · by_cases h33 : (u + j) ≤ (14*n + 10)
    · by_cases h34 : (v + j) ≤ (14*n + 10)
      · by_cases h35 : (v + u + j) ≤ (19*n + 14)
        · by_cases h36 : (j) ≤ (9*n + 6)
          · by_cases h37 : (q + v + u) ≥ (2)
            · refine ⟨1,0,0,-1,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨0,0,0,0,?_⟩
              unfold CarryBudget mass
              omega
          · by_cases h38 : (q + v + u) ≤ (14*n + 9)
            · refine ⟨0,0,0,1,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h39 : (v + u + j) ≥ (15*n + 11)
              · by_cases h40 : (q) ≤ (14*n + 9)
                · refine ⟨0,1,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨1,0,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
              · by_cases h41 : (q + v + j) ≥ (20*n + 15)
                · by_cases h42 : (q + v + u + j) ≥ (25*n + 18)
                  · refine ⟨1,0,0,0,?_⟩
                    unfold CarryBudget mass
                    omega
                  · by_cases h43 : (q + u + j) ≥ (20*n + 16)
                    · by_cases h44 : (v) ≤ (4*n + 2)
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
        · by_cases h45 : (q) ≤ (14*n + 9)
          · refine ⟨0,1,0,1,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h46 : (q + u) ≥ (25*n + 17)
            · refine ⟨1,0,1,-1,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h47 : (q + j) ≥ (15*n + 11)
              · refine ⟨1,0,0,0,?_⟩
                unfold CarryBudget mass
                omega
              · by_cases h48 : (q + v) ≥ (25*n + 17)
                · refine ⟨1,2,-1,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨2,0,0,-2,?_⟩
                  unfold CarryBudget mass
                  omega
      · by_cases h49 : (q + u + j) ≥ (20*n + 14)
        · by_cases h50 : (q + j) ≥ (15*n + 11)
          · by_cases h51 : (v + u) ≤ (24*n + 16)
            · by_cases h52 : (q + v + u + j) ≥ (25*n + 18)
              · refine ⟨1,0,0,0,?_⟩
                unfold CarryBudget mass
                omega
              · by_cases h53 : (v + u + j) ≥ (15*n + 11)
                · refine ⟨0,1,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · by_cases h54 : (q + v + u) ≤ (14*n + 9)
                  · refine ⟨0,0,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨1,1,-1,0,?_⟩
                    unfold CarryBudget mass
                    omega
            · by_cases h55 : (q + v + u + j) ≥ (40*n + 27)
              · refine ⟨1,1,0,0,?_⟩
                unfold CarryBudget mass
                omega
              · by_cases h56 : (u + j) ≤ (14*n + 9)
                · refine ⟨1,2,-1,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · by_cases h57 : (q) ≤ (14*n + 9)
                  · refine ⟨0,1,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · omega
          · by_cases h58 : (q + v + u + j) ≥ (40*n + 27)
            · refine ⟨1,1,0,0,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h59 : (q) ≤ (14*n + 9)
              · refine ⟨0,1,0,1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨1,2,-1,0,?_⟩
                unfold CarryBudget mass
                omega
        · by_cases h60 : (q) ≤ (14*n + 9)
          · by_cases h61 : (v + u + j) ≥ (15*n + 11)
            · refine ⟨0,1,0,1,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h62 : (q + v) ≥ (10*n + 8)
              · by_cases h63 : (q + v + j) ≥ (20*n + 14)
                · by_cases h64 : (u + j) ≤ (14*n + 9)
                  · refine ⟨1,1,-1,0,?_⟩
                    unfold CarryBudget mass
                    omega
                  · omega
                · by_cases h65 : (q + u + j) ≤ (14*n + 7)
                  · refine ⟨0,2,-1,1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨0,0,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
              · refine ⟨0,0,0,1,?_⟩
                unfold CarryBudget mass
                omega
          · by_cases h66 : (u) ≤ (4*n + 3)
            · refine ⟨1,1,-1,0,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨1,2,-1,0,?_⟩
              unfold CarryBudget mass
              omega
    · by_cases h67 : (v + j) ≤ (14*n + 10)
      · by_cases h68 : (q + v + u) ≥ (30*n + 20)
        · by_cases h69 : (q + u) ≥ (25*n + 17)
          · by_cases h70 : (j) ≤ (9*n + 7)
            · refine ⟨1,0,1,-1,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h71 : (q + v + j) ≥ (20*n + 14)
              · by_cases h72 : (q + v) ≥ (10*n + 7)
                · by_cases h73 : (v + u + j) ≥ (20*n + 16)
                  · by_cases h74 : (q + v + u + j) ≥ (40*n + 27)
                    · refine ⟨1,1,0,0,?_⟩
                      unfold CarryBudget mass
                      omega
                    · by_cases h75 : (q) ≤ (14*n + 9)
                      · by_cases h76 : (q + u) ≤ (29*n + 18)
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
              · by_cases h77 : (u + j) ≥ (30*n + 21)
                · refine ⟨0,0,1,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · by_cases h78 : (q + u) ≤ (29*n + 18)
                  · refine ⟨0,1,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · by_cases h79 : (v) ≤ (4*n + 2)
                    · refine ⟨1,-1,1,-1,?_⟩
                      unfold CarryBudget mass
                      omega
                    · omega
          · by_cases h80 : (q) ≤ (14*n + 9)
            · refine ⟨0,1,0,1,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨1,0,0,0,?_⟩
              unfold CarryBudget mass
              omega
        · by_cases h81 : (q + v + j) ≤ (14*n + 10)
          · by_cases h82 : (v) ≤ (14*n + 9)
            · by_cases h83 : (q + v) ≤ (14*n + 9)
              · refine ⟨0,0,1,0,?_⟩
                unfold CarryBudget mass
                omega
              · by_cases h84 : (q + u) ≤ (29*n + 18)
                · by_cases h85 : (v + u + j) ≥ (15*n + 11)
                  · by_cases h86 : (v + j) ≥ (2)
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
          · by_cases h87 : (v) ≤ (4*n + 2)
            · by_cases h88 : (q + u) ≥ (10*n + 8)
              · by_cases h89 : (v + u + j) ≤ (34*n + 23)
                · by_cases h90 : (q + u + j) ≥ (20*n + 16)
                  · by_cases h91 : (v + u) ≤ (24*n + 15)
                    · refine ⟨1,-1,1,-1,?_⟩
                      unfold CarryBudget mass
                      omega
                    · by_cases h92 : (q + u) ≤ (29*n + 18)
                      · refine ⟨0,1,0,1,?_⟩
                        unfold CarryBudget mass
                        omega
                      · refine ⟨0,0,1,1,?_⟩
                        unfold CarryBudget mass
                        omega
                  · by_cases h93 : (v + u + j) ≥ (15*n + 11)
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
            · by_cases h94 : (q) ≤ (14*n + 9)
              · refine ⟨0,1,0,1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨1,0,0,0,?_⟩
                unfold CarryBudget mass
                omega
      · by_cases h95 : (v + u) ≤ (24*n + 16)
        · by_cases h96 : (q + j) ≥ (15*n + 11)
          · by_cases h97 : (q + v + u + j) ≥ (25*n + 18)
            · by_cases h98 : (u + j) ≤ (44*n + 29)
              · by_cases h99 : (u) ≤ (19*n + 12)
                · by_cases h100 : (q + v + j) ≥ (20*n + 15)
                  · by_cases h101 : (q + u + j) ≥ (20*n + 14)
                    · by_cases h102 : (v + u + j) ≤ (49*n + 33)
                      · by_cases h103 : (v + j) ≤ (44*n + 30)
                        · by_cases h104 : (q + v + u) ≥ (1)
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
                · by_cases h105 : (q + v) ≤ (14*n + 9)
                  · by_cases h106 : (u + j) ≥ (30*n + 21)
                    · refine ⟨0,0,1,1,?_⟩
                      unfold CarryBudget mass
                      omega
                    · by_cases h107 : (q + u) ≤ (29*n + 18)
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
            · by_cases h108 : (q + v + u) ≤ (14*n + 9)
              · refine ⟨0,0,0,1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,1,0,1,?_⟩
                unfold CarryBudget mass
                omega
          · by_cases h109 : (q) ≤ (14*n + 9)
            · by_cases h110 : (v + u + j) ≥ (15*n + 11)
              · refine ⟨0,1,0,1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,0,0,1,?_⟩
                unfold CarryBudget mass
                omega
            · omega
        · by_cases h111 : (q + v + u + j) ≥ (40*n + 27)
          · by_cases h112 : (u + j) ≤ (44*n + 29)
            · by_cases h113 : (q + v) ≥ (10*n + 7)
              · by_cases h114 : (q + v + u) ≥ (30*n + 20)
                · by_cases h115 : (q + v + j) ≥ (20*n + 14)
                  · by_cases h116 : (j) ≤ (24*n + 16)
                    · refine ⟨1,1,0,0,?_⟩
                      unfold CarryBudget mass
                      omega
                    · by_cases h117 : (v + j) ≥ (30*n + 22)
                      · refine ⟨0,1,0,2,?_⟩
                        unfold CarryBudget mass
                        omega
                      · refine ⟨0,0,1,1,?_⟩
                        unfold CarryBudget mass
                        omega
                  · by_cases h118 : (v + u) ≥ (30*n + 21)
                    · by_cases h119 : (q + j) ≤ (14*n + 8)
                      · refine ⟨0,2,0,1,?_⟩
                        unfold CarryBudget mass
                        omega
                      · refine ⟨0,0,1,1,?_⟩
                        unfold CarryBudget mass
                        omega
                    · by_cases h120 : (q + u) ≤ (29*n + 18)
                      · refine ⟨0,1,0,1,?_⟩
                        unfold CarryBudget mass
                        omega
                      · refine ⟨0,0,1,1,?_⟩
                        unfold CarryBudget mass
                        omega
                · by_cases h121 : (q + u + j) ≤ (44*n + 28)
                  · by_cases h122 : (q + j) ≤ (29*n + 19)
                    · refine ⟨0,1,0,1,?_⟩
                      unfold CarryBudget mass
                      omega
                    · refine ⟨0,1,0,2,?_⟩
                      unfold CarryBudget mass
                      omega
                  · by_cases h123 : (q + v) ≤ (14*n + 9)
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
          · by_cases h124 : (q) ≤ (14*n + 9)
            · refine ⟨0,1,0,1,?_⟩
              unfold CarryBudget mass
              omega
            · omega

set_option maxHeartbeats 5000000 in
theorem box_19_1_1 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (0) ≤ q ∧ q ≤ (20*n + 11))
    (vb : (0) ≤ v ∧ v ≤ (15*n + 9))
    (ub : (30*n + 19) ≤ u ∧ u ≤ (30*n + 19))
    (jb : (0) ≤ j ∧ j ≤ (0))
    : HasCarry (30*n + 19) (30*n + 20) (15*n + 10) (-15*n - 10) (20*n + 12) (5*n + 4) (5*n + 3) (25*n + 17) (16*n + 9) q v u j := by
  by_cases h0 : (v + j) ≤ (14*n + 10)
  · by_cases h1 : (q + v + u) ≥ (30*n + 20)
    · refine ⟨1,0,1,-1,?_⟩
      unfold CarryBudget mass
      omega
    · refine ⟨0,0,1,0,?_⟩
      unfold CarryBudget mass
      omega
  · by_cases h2 : (q + v + j) ≥ (20*n + 14)
    · refine ⟨1,1,0,0,?_⟩
      unfold CarryBudget mass
      omega
    · refine ⟨0,2,0,1,?_⟩
      unfold CarryBudget mass
      omega

set_option maxHeartbeats 5000000 in
theorem box_19_1_2 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (0) ≤ q ∧ q ≤ (20*n + 11))
    (vb : (15*n + 10) ≤ v ∧ v ≤ (15*n + 10))
    (ub : (0) ≤ u ∧ u ≤ (15*n + 8))
    (jb : (0) ≤ j ∧ j ≤ (30*n + 19))
    : HasCarry (30*n + 19) (30*n + 20) (15*n + 10) (-15*n - 10) (20*n + 12) (5*n + 4) (5*n + 3) (25*n + 17) (16*n + 9) q v u j := by
  by_cases h0 : (q + u + j) ≥ (50*n + 33)
  · by_cases h1 : (v + u + j) ≥ (50*n + 35)
    · by_cases h2 : (q + v + u + j) ≥ (70*n + 46)
      · refine ⟨1,1,0,1,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h3 : (q + v) ≥ (25*n + 17)
        · by_cases h4 : (u + j) ≤ (44*n + 28)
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
  · by_cases h5 : (q + v + u + j) ≥ (55*n + 36)
    · by_cases h6 : (v + u + j) ≤ (49*n + 33)
      · by_cases h7 : (v + u) ≤ (24*n + 16)
        · by_cases h8 : (v + j) ≤ (44*n + 30)
          · refine ⟨1,0,0,0,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h9 : (u) ≤ (4*n + 2)
            · refine ⟨1,1,-1,1,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h10 : (q) ≤ (14*n + 9)
              · refine ⟨0,1,0,2,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨1,2,-1,1,?_⟩
                unfold CarryBudget mass
                omega
        · by_cases h11 : (j) ≤ (24*n + 16)
          · refine ⟨1,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
          · by_cases h12 : (q) ≤ (14*n + 9)
            · refine ⟨0,1,0,2,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨1,2,-1,1,?_⟩
              unfold CarryBudget mass
              omega
      · by_cases h13 : (q) ≤ (14*n + 9)
        · refine ⟨0,1,0,2,?_⟩
          unfold CarryBudget mass
          omega
        · by_cases h14 : (q + v + j) ≥ (50*n + 33)
          · refine ⟨1,2,-1,1,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨1,1,0,0,?_⟩
            unfold CarryBudget mass
            omega
    · by_cases h15 : (q + u) ≤ (14*n + 7)
      · by_cases h16 : (v + j) ≥ (30*n + 22)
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
      · by_cases h18 : (q + j) ≥ (15*n + 11)
        · by_cases h19 : (v + u) ≤ (24*n + 16)
          · by_cases h20 : (q + u + j) ≥ (20*n + 14)
            · by_cases h21 : (v + u + j) ≤ (49*n + 33)
              · refine ⟨1,0,0,0,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,1,0,2,?_⟩
                unfold CarryBudget mass
                omega
            · by_cases h22 : (u) ≤ (4*n + 3)
              · refine ⟨1,1,-1,0,?_⟩
                unfold CarryBudget mass
                omega
              · by_cases h23 : (q) ≤ (14*n + 9)
                · refine ⟨0,1,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨1,2,-1,0,?_⟩
                  unfold CarryBudget mass
                  omega
          · by_cases h24 : (j) ≤ (24*n + 16)
            · by_cases h25 : (q + v + u) ≥ (30*n + 20)
              · by_cases h26 : (q + v + u + j) ≥ (40*n + 27)
                · refine ⟨1,1,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · by_cases h27 : (q) ≤ (14*n + 9)
                  · refine ⟨0,1,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨1,2,-1,0,?_⟩
                    unfold CarryBudget mass
                    omega
              · by_cases h28 : (q + j) ≤ (29*n + 19)
                · refine ⟨0,1,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨0,1,0,2,?_⟩
                  unfold CarryBudget mass
                  omega
            · refine ⟨0,1,0,2,?_⟩
              unfold CarryBudget mass
              omega
        · by_cases h29 : (u + j) ≤ (14*n + 9)
          · by_cases h30 : (u) ≤ (4*n + 3)
            · refine ⟨1,1,-1,0,?_⟩
              unfold CarryBudget mass
              omega
            · by_cases h31 : (q) ≤ (14*n + 9)
              · refine ⟨0,1,0,1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨1,2,-1,0,?_⟩
                unfold CarryBudget mass
                omega
          · by_cases h32 : (q) ≤ (14*n + 9)
            · refine ⟨0,1,0,1,?_⟩
              unfold CarryBudget mass
              omega
            · refine ⟨1,1,0,0,?_⟩
              unfold CarryBudget mass
              omega

set_option maxHeartbeats 5000000 in
theorem box_19_1_3 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (0) ≤ q ∧ q ≤ (20*n + 11))
    (vb : (15*n + 10) ≤ v ∧ v ≤ (15*n + 10))
    (ub : (15*n + 9) ≤ u ∧ u ≤ (15*n + 9))
    (jb : (0) ≤ j ∧ j ≤ (15*n + 9))
    : HasCarry (30*n + 19) (30*n + 20) (15*n + 10) (-15*n - 10) (20*n + 12) (5*n + 4) (5*n + 3) (25*n + 17) (16*n + 9) q v u j := by
  by_cases h0 : (q + v + u + j) ≥ (40*n + 27)
  · by_cases h1 : (q + v + u) ≥ (30*n + 20)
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
theorem box_19_1_4 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (20*n + 12) ≤ q ∧ q ≤ (20*n + 12))
    (vb : (0) ≤ v ∧ v ≤ (5*n + 3))
    (ub : (0) ≤ u ∧ u ≤ (30*n + 18))
    (jb : (0) ≤ j ∧ j ≤ (30*n + 19))
    : HasCarry (30*n + 19) (30*n + 20) (15*n + 10) (-15*n - 10) (20*n + 12) (5*n + 4) (5*n + 3) (25*n + 17) (16*n + 9) q v u j := by
  by_cases h0 : (v + u + j) ≥ (35*n + 25)
  · by_cases h1 : (u) ≥ (5*n + 4)
    · by_cases h2 : (v + u) ≥ (10*n + 7)
      · refine ⟨1,0,1,0,?_⟩
        unfold CarryBudget mass
        omega
      · refine ⟨1,0,0,0,?_⟩
        unfold CarryBudget mass
        omega
    · refine ⟨1,0,0,0,?_⟩
      unfold CarryBudget mass
      omega
  · by_cases h3 : (v + j) ≤ (14*n + 10)
    · by_cases h4 : (q + u + j) ≥ (40*n + 29)
      · by_cases h5 : (q + u) ≥ (35*n + 24)
        · by_cases h6 : (v + u) ≤ (34*n + 22)
          · refine ⟨2,-1,1,-2,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨1,0,1,-1,?_⟩
            unfold CarryBudget mass
            omega
        · refine ⟨1,0,0,0,?_⟩
          unfold CarryBudget mass
          omega
      · by_cases h7 : (v + u) ≤ (4*n + 4)
        · by_cases h8 : (v + u + j) ≤ (9*n + 8)
          · refine ⟨2,-1,0,-2,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨1,0,0,0,?_⟩
            unfold CarryBudget mass
            omega
        · by_cases h9 : (v + u) ≤ (24*n + 15)
          · by_cases h10 : (v) ≤ (4*n + 2)
            · by_cases h11 : (q + u + j) ≥ (20*n + 16)
              · refine ⟨1,-1,1,-1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨1,0,0,-1,?_⟩
                unfold CarryBudget mass
                omega
            · by_cases h12 : (q + u) ≤ (24*n + 14)
              · by_cases h13 : (q + u + j) ≤ (34*n + 20)
                · refine ⟨1,1,-1,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨1,0,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
              · by_cases h14 : (u) ≤ (19*n + 12)
                · refine ⟨1,0,0,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨1,0,1,-1,?_⟩
                  unfold CarryBudget mass
                  omega
          · refine ⟨1,0,1,-1,?_⟩
            unfold CarryBudget mass
            omega
    · by_cases h15 : (u) ≤ (19*n + 12)
      · refine ⟨1,0,0,0,?_⟩
        unfold CarryBudget mass
        omega
      · refine ⟨1,1,0,0,?_⟩
        unfold CarryBudget mass
        omega

set_option maxHeartbeats 5000000 in
theorem box_19_1_5 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (20*n + 12) ≤ q ∧ q ≤ (20*n + 12))
    (vb : (0) ≤ v ∧ v ≤ (5*n + 3))
    (ub : (30*n + 19) ≤ u ∧ u ≤ (30*n + 19))
    (jb : (0) ≤ j ∧ j ≤ (0))
    : HasCarry (30*n + 19) (30*n + 20) (15*n + 10) (-15*n - 10) (20*n + 12) (5*n + 4) (5*n + 3) (25*n + 17) (16*n + 9) q v u j := by
  refine ⟨1,0,1,-1,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem box_19_1_6 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (20*n + 12) ≤ q ∧ q ≤ (20*n + 12))
    (vb : (5*n + 4) ≤ v ∧ v ≤ (5*n + 4))
    (ub : (0) ≤ u ∧ u ≤ (5*n + 2))
    (jb : (0) ≤ j ∧ j ≤ (30*n + 19))
    : HasCarry (30*n + 19) (30*n + 20) (15*n + 10) (-15*n - 10) (20*n + 12) (5*n + 4) (5*n + 3) (25*n + 17) (16*n + 9) q v u j := by
  by_cases h0 : (u + j) ≥ (2)
  · refine ⟨1,0,0,0,?_⟩
    unfold CarryBudget mass
    omega
  · refine ⟨1,0,0,-1,?_⟩
    unfold CarryBudget mass
    omega

set_option maxHeartbeats 5000000 in
theorem box_19_1_7 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (20*n + 12) ≤ q ∧ q ≤ (20*n + 12))
    (vb : (5*n + 4) ≤ v ∧ v ≤ (5*n + 4))
    (ub : (5*n + 3) ≤ u ∧ u ≤ (5*n + 3))
    (jb : (0) ≤ j ∧ j ≤ (25*n + 16))
    : HasCarry (30*n + 19) (30*n + 20) (15*n + 10) (-15*n - 10) (20*n + 12) (5*n + 4) (5*n + 3) (25*n + 17) (16*n + 9) q v u j := by
  refine ⟨1,0,0,0,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem box_19_0_0 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (0) ≤ q ∧ q ≤ (6*n + 2))
    (vb : (0) ≤ v ∧ v ≤ (15*n + 9))
    (ub : (0) ≤ u ∧ u ≤ (30*n + 18))
    (jb : (0) ≤ j ∧ j ≤ (30*n + 19))
    : HasCarry (30*n + 19) (30*n + 20) (15*n + 10) (-15*n - 10) (20*n + 12) (5*n + 4) (5*n + 3) (25*n + 17) (16*n + 10) q v u j := by
  by_cases h0 : (v + u + j) ≥ (60*n + 40)
  · refine ⟨0,2,0,2,?_⟩
    unfold CarryBudget mass
    omega
  · by_cases h1 : (v + u + j) ≥ (45*n + 30)
    · by_cases h2 : (q + v) ≤ (14*n + 8)
      · refine ⟨0,0,1,1,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h3 : (q + v + u) ≥ (30*n + 20)
        · by_cases h4 : (u + j) ≤ (44*n + 28)
          · by_cases h5 : (j) ≤ (24*n + 15)
            · by_cases h6 : (q + v + j) ≥ (20*n + 14)
              · refine ⟨1,1,0,0,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,1,1,1,?_⟩
                unfold CarryBudget mass
                omega
            · refine ⟨0,1,0,2,?_⟩
              unfold CarryBudget mass
              omega
          · by_cases h7 : (q + u) ≥ (25*n + 16)
            · by_cases h8 : (q + u + j) ≥ (50*n + 34)
              · refine ⟨1,0,1,0,?_⟩
                unfold CarryBudget mass
                omega
              · by_cases h9 : (v + u) ≥ (30*n + 19)
                · by_cases h10 : (q + j) ≤ (29*n + 19)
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
        · by_cases h11 : (v + j) ≥ (30*n + 22)
          · refine ⟨0,1,0,2,?_⟩
            unfold CarryBudget mass
            omega
          · refine ⟨0,1,0,1,?_⟩
            unfold CarryBudget mass
            omega
    · by_cases h12 : (u + j) ≤ (14*n + 9)
      · by_cases h13 : (v + u + j) ≥ (15*n + 11)
        · refine ⟨0,1,0,1,?_⟩
          unfold CarryBudget mass
          omega
        · by_cases h14 : (j) ≤ (9*n + 5)
          · by_cases h15 : (v + j) ≤ (14*n + 9)
            · by_cases h16 : (q + v + u) ≥ (2)
              · refine ⟨1,0,0,-1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,0,0,0,?_⟩
                unfold CarryBudget mass
                omega
            · by_cases h17 : (q + u + j) ≤ (14*n + 6)
              · refine ⟨0,2,-1,1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,0,0,1,?_⟩
                unfold CarryBudget mass
                omega
          · refine ⟨0,0,0,1,?_⟩
            unfold CarryBudget mass
            omega
      · by_cases h18 : (v + u) ≤ (24*n + 15)
        · by_cases h19 : (q + v + j) ≥ (20*n + 15)
          · by_cases h20 : (q + j) ≥ (15*n + 11)
            · by_cases h21 : (u) ≤ (19*n + 11)
              · by_cases h22 : (q + u + j) ≥ (20*n + 14)
                · by_cases h23 : (q + v + u + j) ≥ (25*n + 18)
                  · by_cases h24 : (u + j) ≤ (44*n + 28)
                    · by_cases h25 : (v + j) ≤ (44*n + 29)
                      · by_cases h26 : (q + v + u) ≥ (1)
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
                  · by_cases h27 : (q + v + u) ≤ (14*n + 8)
                    · refine ⟨0,0,0,1,?_⟩
                      unfold CarryBudget mass
                      omega
                    · refine ⟨0,1,0,1,?_⟩
                      unfold CarryBudget mass
                      omega
                · by_cases h28 : (v + u + j) ≥ (15*n + 11)
                  · refine ⟨0,1,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · refine ⟨0,0,0,1,?_⟩
                    unfold CarryBudget mass
                    omega
              · by_cases h29 : (u + j) ≥ (30*n + 21)
                · refine ⟨0,0,1,1,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨0,1,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
            · refine ⟨0,1,0,1,?_⟩
              unfold CarryBudget mass
              omega
          · by_cases h30 : (v + u + j) ≥ (15*n + 11)
            · by_cases h31 : (q + u) ≤ (29*n + 17)
              · by_cases h32 : (v + j) ≥ (2)
                · by_cases h33 : (q + u + j) ≤ (44*n + 27)
                  · by_cases h34 : (v + u) ≥ (1)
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
              · by_cases h35 : (v + u + j) ≤ (34*n + 22)
                · by_cases h36 : (v + u) ≤ (24*n + 14)
                  · refine ⟨1,-1,1,-1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · by_cases h37 : (q + v + j) ≤ (14*n + 9)
                    · refine ⟨0,0,1,0,?_⟩
                      unfold CarryBudget mass
                      omega
                    · refine ⟨0,0,1,1,?_⟩
                      unfold CarryBudget mass
                      omega
                · refine ⟨0,0,1,1,?_⟩
                  unfold CarryBudget mass
                  omega
            · by_cases h38 : (q + u) ≥ (10*n + 8)
              · by_cases h39 : (q + v + j) ≤ (14*n + 9)
                · refine ⟨0,0,1,0,?_⟩
                  unfold CarryBudget mass
                  omega
                · refine ⟨0,0,0,1,?_⟩
                  unfold CarryBudget mass
                  omega
              · refine ⟨0,0,0,1,?_⟩
                unfold CarryBudget mass
                omega
        · by_cases h40 : (q + u + j) ≤ (44*n + 27)
          · by_cases h41 : (q + u) ≤ (29*n + 17)
            · by_cases h42 : (v + j) ≥ (2)
              · refine ⟨0,1,0,1,?_⟩
                unfold CarryBudget mass
                omega
              · refine ⟨0,0,1,0,?_⟩
                unfold CarryBudget mass
                omega
            · by_cases h43 : (v + j) ≤ (14*n + 9)
              · by_cases h44 : (j) ≤ (9*n + 6)
                · by_cases h45 : (q + v + u) ≥ (30*n + 20)
                  · refine ⟨1,0,1,-1,?_⟩
                    unfold CarryBudget mass
                    omega
                  · by_cases h46 : (q + v + j) ≤ (14*n + 9)
                    · refine ⟨0,0,1,0,?_⟩
                      unfold CarryBudget mass
                      omega
                    · refine ⟨0,0,1,1,?_⟩
                      unfold CarryBudget mass
                      omega
                · refine ⟨0,0,1,1,?_⟩
                  unfold CarryBudget mass
                  omega
              · by_cases h47 : (q + v) ≥ (10*n + 7)
                · by_cases h48 : (q + v + j) ≥ (20*n + 14)
                  · refine ⟨1,1,0,0,?_⟩
                    unfold CarryBudget mass
                    omega
                  · by_cases h49 : (v + u) ≥ (30*n + 21)
                    · by_cases h50 : (q + j) ≤ (14*n + 7)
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
theorem box_19_0_1 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (6*n + 3) ≤ q ∧ q ≤ (6*n + 3))
    (vb : (0) ≤ v ∧ v ≤ (7*n + 4))
    (ub : (0) ≤ u ∧ u ≤ (30*n + 18))
    (jb : (0) ≤ j ∧ j ≤ (30*n + 19))
    : HasCarry (30*n + 19) (30*n + 20) (15*n + 10) (-15*n - 10) (20*n + 12) (5*n + 4) (5*n + 3) (25*n + 17) (16*n + 10) q v u j := by
  by_cases h0 : (u + j) ≥ (30*n + 21)
  · refine ⟨0,0,1,1,?_⟩
    unfold CarryBudget mass
    omega
  · by_cases h1 : (q + v + j) ≤ (14*n + 9)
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
    · by_cases h4 : (q + v + u) ≤ (14*n + 8)
      · refine ⟨0,0,0,1,?_⟩
        unfold CarryBudget mass
        omega
      · by_cases h5 : (q + u) ≤ (29*n + 17)
        · by_cases h6 : (q + j) ≤ (29*n + 18)
          · by_cases h7 : (v + u + j) ≥ (15*n + 11)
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
theorem box_19_0_2 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (6*n + 3) ≤ q ∧ q ≤ (6*n + 3))
    (vb : (7*n + 5) ≤ v ∧ v ≤ (7*n + 5))
    (ub : (0) ≤ u ∧ u ≤ (23*n + 14))
    (jb : (0) ≤ j ∧ j ≤ (30*n + 19))
    : HasCarry (30*n + 19) (30*n + 20) (15*n + 10) (-15*n - 10) (20*n + 12) (5*n + 4) (5*n + 3) (25*n + 17) (16*n + 10) q v u j := by
  by_cases h0 : (u + j) ≥ (30*n + 21)
  · refine ⟨0,0,1,1,?_⟩
    unfold CarryBudget mass
    omega
  · by_cases h1 : (v + u + j) ≥ (15*n + 11)
    · by_cases h2 : (q + j) ≤ (29*n + 18)
      · refine ⟨0,1,0,1,?_⟩
        unfold CarryBudget mass
        omega
      · refine ⟨1,0,0,0,?_⟩
        unfold CarryBudget mass
        omega
    · by_cases h3 : (v + j) ≤ (14*n + 9)
      · refine ⟨1,0,0,-1,?_⟩
        unfold CarryBudget mass
        omega
      · refine ⟨0,0,0,1,?_⟩
        unfold CarryBudget mass
        omega

set_option maxHeartbeats 5000000 in
theorem box_19_0_3 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (6*n + 3) ≤ q ∧ q ≤ (6*n + 3))
    (vb : (7*n + 5) ≤ v ∧ v ≤ (7*n + 5))
    (ub : (23*n + 15) ≤ u ∧ u ≤ (23*n + 15))
    (jb : (0) ≤ j ∧ j ≤ (7*n + 4))
    : HasCarry (30*n + 19) (30*n + 20) (15*n + 10) (-15*n - 10) (20*n + 12) (5*n + 4) (5*n + 3) (25*n + 17) (16*n + 10) q v u j := by
  refine ⟨1,0,1,-1,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem box_19_0_4 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (0) ≤ q ∧ q ≤ (6*n + 2))
    (vb : (0) ≤ v ∧ v ≤ (15*n + 9))
    (ub : (30*n + 19) ≤ u ∧ u ≤ (30*n + 19))
    (jb : (0) ≤ j ∧ j ≤ (0))
    : HasCarry (30*n + 19) (30*n + 20) (15*n + 10) (-15*n - 10) (20*n + 12) (5*n + 4) (5*n + 3) (25*n + 17) (16*n + 10) q v u j := by
  by_cases h0 : (v + j) ≤ (14*n + 9)
  · by_cases h1 : (q + v + u) ≥ (30*n + 20)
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
theorem box_19_0_5 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (6*n + 3) ≤ q ∧ q ≤ (6*n + 3))
    (vb : (0) ≤ v ∧ v ≤ (7*n + 4))
    (ub : (30*n + 19) ≤ u ∧ u ≤ (30*n + 19))
    (jb : (0) ≤ j ∧ j ≤ (0))
    : HasCarry (30*n + 19) (30*n + 20) (15*n + 10) (-15*n - 10) (20*n + 12) (5*n + 4) (5*n + 3) (25*n + 17) (16*n + 10) q v u j := by
  refine ⟨0,0,1,0,?_⟩
  unfold CarryBudget mass
  omega

set_option maxHeartbeats 5000000 in
theorem box_19_0_6 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (0) ≤ q ∧ q ≤ (6*n + 2))
    (vb : (15*n + 10) ≤ v ∧ v ≤ (15*n + 10))
    (ub : (0) ≤ u ∧ u ≤ (15*n + 8))
    (jb : (0) ≤ j ∧ j ≤ (30*n + 19))
    : HasCarry (30*n + 19) (30*n + 20) (15*n + 10) (-15*n - 10) (20*n + 12) (5*n + 4) (5*n + 3) (25*n + 17) (16*n + 10) q v u j := by
  by_cases h0 : (u + j) ≥ (30*n + 20)
  · refine ⟨0,1,0,2,?_⟩
    unfold CarryBudget mass
    omega
  · by_cases h1 : (q + j) ≤ (29*n + 18)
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
theorem box_19_0_7 (n q v u j : ℤ) (hn : 1 ≤ n)
    (qb : (0) ≤ q ∧ q ≤ (6*n + 2))
    (vb : (15*n + 10) ≤ v ∧ v ≤ (15*n + 10))
    (ub : (15*n + 9) ≤ u ∧ u ≤ (15*n + 9))
    (jb : (0) ≤ j ∧ j ≤ (15*n + 9))
    : HasCarry (30*n + 19) (30*n + 20) (15*n + 10) (-15*n - 10) (20*n + 12) (5*n + 4) (5*n + 3) (25*n + 17) (16*n + 10) q v u j := by
  refine ⟨0,1,0,1,?_⟩
  unfold CarryBudget mass
  omega

end A369819
