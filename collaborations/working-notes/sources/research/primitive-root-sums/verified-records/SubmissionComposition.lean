import OMAReductions.R_oeis_a260947_R2
import OMAReductions.R_oeis_a260947_R2_H1_R1
import OMAReductions.R_oeis_a260947_R2_H1_R1_H1_R1
import OMAReductions.R_oeis_a260947_R2_H1_R1_H1_R1_H2_R1
import OMAReductions.R_oeis_a260947_R2_H1_R1_H1_R1_H2_R1_H1_R1

example
    (leaf1 : OMA.R_oeis_a260947_R2_H1_R1_H1_R1.H1)
    (leaf2 : OMA.R_oeis_a260947_R2_H1_R1_H1_R1_H2_R1_H1_R1.H1)
    (leaf3 : OMA.R_oeis_a260947_R2_H1_R1_H1_R1_H2_R1_H1_R1.H2)
    (leaf4 : OMA.R_oeis_a260947_R2_H1_R1_H1_R1_H2_R1_H1_R1.H3)
    (leaf5 : OMA.R_oeis_a260947_R2_H1_R1_H1_R1_H2_R1_H1_R1.H4)
    (leaf6 : OMA.R_oeis_a260947_R2_H1_R1_H1_R1_H2_R1.H2)
    (leaf7 : OMA.R_oeis_a260947_R2_H1_R1_H1_R1.H3)
    (leaf8 : OMA.R_oeis_a260947_R2_H1_R1.H2)
    (leaf9 : OMA.R_oeis_a260947_R2.H2) : type_of% @OMA.S_oeis_a260947.main :=
  (OMA.R_oeis_a260947_R2.main (OMA.R_oeis_a260947_R2_H1_R1.main (OMA.R_oeis_a260947_R2_H1_R1_H1_R1.main leaf1 (OMA.R_oeis_a260947_R2_H1_R1_H1_R1_H2_R1.main (OMA.R_oeis_a260947_R2_H1_R1_H1_R1_H2_R1_H1_R1.main leaf2 leaf3 leaf4 leaf5) leaf6) leaf7) leaf8) leaf9)
