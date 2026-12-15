/- Apache-2.0. See LICENSE and CREDITS.md.
Search adapted from Sheep12358, https://github.com/open-goat/pequalnp-proofs/pull/178038.
Local instance and certificates for 136358. Imports simplified for the replay. -/
import Engine
namespace PEqualNP.Outside.L_meta_136358
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def graphGs : List Gt := [(false, 0, 1),(false, 0, 2),(false, 0, 3),(false, 0, 6),(false, 0, 5),(false, 0, 4),(false, 0, 7),(false, 0, 8),(false, 0, 9),(false, 1, 2),(false, 1, 5),(false, 1, 4),(false, 1, 3),(false, 1, 6),(false, 1, 7),(false, 1, 8),(false, 1, 9),(false, 2, 3),(false, 2, 4),(false, 2, 5),(false, 2, 8),(false, 2, 6),(false, 2, 7),(false, 2, 9),(false, 3, 4),(false, 3, 5),(false, 3, 6),(false, 3, 9),(false, 3, 7),(false, 3, 8),(false, 4, 5),(false, 4, 7),(false, 4, 6),(false, 4, 8),(false, 4, 9),(false, 5, 6),(false, 5, 7),(false, 5, 8),(false, 5, 9),(false, 6, 7),(false, 6, 9),(false, 6, 8),(true, 0, 4),(true, 0, 5),(true, 0, 6),(true, 1, 4),(true, 1, 5),(true, 1, 6),(true, 2, 4),(true, 2, 5),(true, 2, 6),(true, 3, 4),(true, 3, 5),(true, 3, 6),(true, 4, 5),(true, 4, 6),(true, 4, 7),(true, 4, 8),(true, 4, 9),(true, 5, 6),(true, 5, 7),(true, 5, 8),(true, 5, 9),(true, 6, 7),(true, 6, 8),(true, 6, 9)]
def graphQ : List (ℕ × ℕ) := [(16, 15), (32, 15), (64, 15), (1, 14), (2, 14), (4, 14), (8, 14), (128, 13), (256, 13), (1024, 12), (131072, 12), (16384, 11)]
private def gq0 : List (ℕ × ℕ) := [(1, 14), (2, 14), (16, 15), (32, 15), (64, 15)]
private theorem gc0 : chkT topC [(false, 0, 1)] (tabE (false, 0, 1) [] gq0) (1,0) 0 15 (List.range 16) FF 1 = false := by decide +kernel
private lemma gi0 {L : ℕ} (hQ : ∀ x ∈ graphQ, Imp [] x.1 x.2) (hL : L ≤ 16) (h0 : Imp [] 0 L) : Imp [(false, 0, 1)] 0 L :=
  tyQ (gs := []) (i := 0) (K := 15) (e := (false, 0, 1)) (fb := (1,0)) (Ms := []) (tt := [List.range 16])
    (subT_ok (Q := gq0) (by decide +kernel) hQ) (by decide +kernel) (fc0 gc0 fn0) fn0 hL h0 fn0
private def gq1 : List (ℕ × ℕ) := [(1, 14), (4, 14), (16, 15), (32, 15), (64, 15)]
private theorem gc1 : chkT topC [(false, 0, 2)] (tabE (false, 0, 2) [] gq1) (1,0) 0 15 (List.range 16) FF 1 = false := by decide +kernel
private lemma gi1 {L : ℕ} (hQ : ∀ x ∈ graphQ, Imp [] x.1 x.2) (hL : L ≤ 16) (h0 : Imp [] 0 L) : Imp [(false, 0, 2)] 0 L :=
  tyQ (gs := []) (i := 0) (K := 15) (e := (false, 0, 2)) (fb := (1,0)) (Ms := []) (tt := [List.range 16])
    (subT_ok (Q := gq1) (by decide +kernel) hQ) (by decide +kernel) (fc0 gc1 fn0) fn0 hL h0 fn0
private def gq2 : List (ℕ × ℕ) := [(1, 14), (8, 14), (16, 15), (32, 15), (64, 15)]
private theorem gc2 : chkT topC [(false, 0, 3)] (tabE (false, 0, 3) [] gq2) (1,0) 0 15 (List.range 16) FF 1 = false := by decide +kernel
private lemma gi2 {L : ℕ} (hQ : ∀ x ∈ graphQ, Imp [] x.1 x.2) (hL : L ≤ 16) (h0 : Imp [] 0 L) : Imp [(false, 0, 3)] 0 L :=
  tyQ (gs := []) (i := 0) (K := 15) (e := (false, 0, 3)) (fb := (1,0)) (Ms := []) (tt := [List.range 16])
    (subT_ok (Q := gq2) (by decide +kernel) hQ) (by decide +kernel) (fc0 gc2 fn0) fn0 hL h0 fn0
private def gq3 : List (ℕ × ℕ) := [(64, 15), (1, 14), (16, 15), (32, 15), (2, 14)]
private theorem gc3 : chkT topC [(false, 0, 6)] (tabE (false, 0, 6) [] gq3) (1,0) 0 15 (List.range 16) FF 1 = false := by decide +kernel
private lemma gi3 {L : ℕ} (hQ : ∀ x ∈ graphQ, Imp [] x.1 x.2) (hL : L ≤ 16) (h0 : Imp [] 0 L) : Imp [(false, 0, 6)] 0 L :=
  tyQ (gs := []) (i := 0) (K := 15) (e := (false, 0, 6)) (fb := (1,0)) (Ms := []) (tt := [List.range 16])
    (subT_ok (Q := gq3) (by decide +kernel) hQ) (by decide +kernel) (fc0 gc3 fn0) fn0 hL h0 fn0
private def gq4 : List (ℕ × ℕ) := [(32, 15), (1, 14), (16, 15), (64, 15), (2, 14), (4, 14), (8, 14), (128, 13), (256, 13), (1024, 12), (131072, 12), (16384, 11)]
private theorem gc4 : chkT topC [(false, 0, 5)] (tabE (false, 0, 5) [] gq4) (1,0) 0 15 (List.range 16) FF 1 = false := by decide +kernel
private lemma gi4 {L : ℕ} (hQ : ∀ x ∈ graphQ, Imp [] x.1 x.2) (hL : L ≤ 16) (h0 : Imp [] 0 L) : Imp [(false, 0, 5)] 0 L :=
  tyQ (gs := []) (i := 0) (K := 15) (e := (false, 0, 5)) (fb := (1,0)) (Ms := []) (tt := [List.range 16])
    (subT_ok (Q := gq4) (by decide +kernel) hQ) (by decide +kernel) (fc0 gc4 fn0) fn0 hL h0 fn0
private def gq5 : List (ℕ × ℕ) := [(16, 15), (1, 14), (32, 15), (64, 15), (2, 14), (4, 14), (8, 14), (128, 13), (256, 13), (1024, 12), (131072, 12), (16384, 11)]
private theorem gc5 : chkT topC [(false, 0, 4)] (tabE (false, 0, 4) [] gq5) (1,0) 0 15 (List.range 16) FF 1 = false := by decide +kernel
private lemma gi5 {L : ℕ} (hQ : ∀ x ∈ graphQ, Imp [] x.1 x.2) (hL : L ≤ 16) (h0 : Imp [] 0 L) : Imp [(false, 0, 4)] 0 L :=
  tyQ (gs := []) (i := 0) (K := 15) (e := (false, 0, 4)) (fb := (1,0)) (Ms := []) (tt := [List.range 16])
    (subT_ok (Q := gq5) (by decide +kernel) hQ) (by decide +kernel) (fc0 gc5 fn0) fn0 hL h0 fn0
private def gq6 : List (ℕ × ℕ) := [(1, 14), (16, 15), (32, 15), (64, 15), (128, 13), (2, 14), (4, 14), (8, 14), (256, 13), (1024, 12), (131072, 12), (16384, 11)]
private theorem gc6 : chkT topC [(false, 0, 7)] (tabE (false, 0, 7) [] gq6) (1,0) 0 15 (List.range 16) FF 1 = false := by decide +kernel
private lemma gi6 {L : ℕ} (hQ : ∀ x ∈ graphQ, Imp [] x.1 x.2) (hL : L ≤ 16) (h0 : Imp [] 0 L) : Imp [(false, 0, 7)] 0 L :=
  tyQ (gs := []) (i := 0) (K := 15) (e := (false, 0, 7)) (fb := (1,0)) (Ms := []) (tt := [List.range 16])
    (subT_ok (Q := gq6) (by decide +kernel) hQ) (by decide +kernel) (fc0 gc6 fn0) fn0 hL h0 fn0
private def gq7 : List (ℕ × ℕ) := [(1, 14), (16, 15), (32, 15), (64, 15), (256, 13), (2, 14), (4, 14), (8, 14), (128, 13), (1024, 12), (131072, 12), (16384, 11)]
private theorem gc7 : chkT topC [(false, 0, 8)] (tabE (false, 0, 8) [] gq7) (1,0) 0 15 (List.range 16) FF 1 = false := by decide +kernel
private lemma gi7 {L : ℕ} (hQ : ∀ x ∈ graphQ, Imp [] x.1 x.2) (hL : L ≤ 16) (h0 : Imp [] 0 L) : Imp [(false, 0, 8)] 0 L :=
  tyQ (gs := []) (i := 0) (K := 15) (e := (false, 0, 8)) (fb := (1,0)) (Ms := []) (tt := [List.range 16])
    (subT_ok (Q := gq7) (by decide +kernel) hQ) (by decide +kernel) (fc0 gc7 fn0) fn0 hL h0 fn0
private def gq8 : List (ℕ × ℕ) := [(1, 14), (16, 15), (32, 15), (64, 15), (2, 14), (4, 14), (8, 14), (128, 13), (256, 13), (1024, 12), (131072, 12), (16384, 11)]
private theorem gc8 : chkT topC [(false, 0, 9)] (tabE (false, 0, 9) [] gq8) (1,0) 0 15 (List.range 16) FF 1 = false := by decide +kernel
private lemma gi8 {L : ℕ} (hQ : ∀ x ∈ graphQ, Imp [] x.1 x.2) (hL : L ≤ 16) (h0 : Imp [] 0 L) : Imp [(false, 0, 9)] 0 L :=
  tyQ (gs := []) (i := 0) (K := 15) (e := (false, 0, 9)) (fb := (1,0)) (Ms := []) (tt := [List.range 16])
    (subT_ok (Q := gq8) (by decide +kernel) hQ) (by decide +kernel) (fc0 gc8 fn0) fn0 hL h0 fn0
private def gq9 : List (ℕ × ℕ) := [(2, 14), (4, 14), (16, 15), (32, 15), (64, 15)]
private theorem gc9 : chkT topC [(false, 1, 2)] (tabE (false, 1, 2) [] gq9) (1,0) 0 15 (List.range 16) FF 1 = false := by decide +kernel
private lemma gi9 {L : ℕ} (hQ : ∀ x ∈ graphQ, Imp [] x.1 x.2) (hL : L ≤ 16) (h0 : Imp [] 0 L) : Imp [(false, 1, 2)] 0 L :=
  tyQ (gs := []) (i := 0) (K := 15) (e := (false, 1, 2)) (fb := (1,0)) (Ms := []) (tt := [List.range 16])
    (subT_ok (Q := gq9) (by decide +kernel) hQ) (by decide +kernel) (fc0 gc9 fn0) fn0 hL h0 fn0
private def gq10 : List (ℕ × ℕ) := [(32, 15), (2, 14), (16, 15), (64, 15), (1, 14)]
private theorem gc10 : chkT topC [(false, 1, 5)] (tabE (false, 1, 5) [] gq10) (1,0) 0 15 (List.range 16) FF 1 = false := by decide +kernel
private lemma gi10 {L : ℕ} (hQ : ∀ x ∈ graphQ, Imp [] x.1 x.2) (hL : L ≤ 16) (h0 : Imp [] 0 L) : Imp [(false, 1, 5)] 0 L :=
  tyQ (gs := []) (i := 0) (K := 15) (e := (false, 1, 5)) (fb := (1,0)) (Ms := []) (tt := [List.range 16])
    (subT_ok (Q := gq10) (by decide +kernel) hQ) (by decide +kernel) (fc0 gc10 fn0) fn0 hL h0 fn0
private def gq11 : List (ℕ × ℕ) := [(16, 15), (2, 14), (32, 15), (64, 15), (1, 14), (4, 14), (8, 14), (128, 13), (256, 13), (1024, 12), (131072, 12), (16384, 11)]
private theorem gc11 : chkT topC [(false, 1, 4)] (tabE (false, 1, 4) [] gq11) (1,0) 0 15 (List.range 16) FF 1 = false := by decide +kernel
private lemma gi11 {L : ℕ} (hQ : ∀ x ∈ graphQ, Imp [] x.1 x.2) (hL : L ≤ 16) (h0 : Imp [] 0 L) : Imp [(false, 1, 4)] 0 L :=
  tyQ (gs := []) (i := 0) (K := 15) (e := (false, 1, 4)) (fb := (1,0)) (Ms := []) (tt := [List.range 16])
    (subT_ok (Q := gq11) (by decide +kernel) hQ) (by decide +kernel) (fc0 gc11 fn0) fn0 hL h0 fn0
private def gq12 : List (ℕ × ℕ) := [(2, 14), (8, 14), (16, 15), (32, 15), (64, 15), (1, 14), (4, 14), (128, 13), (256, 13), (1024, 12), (131072, 12), (16384, 11)]
private theorem gc12 : chkT topC [(false, 1, 3)] (tabE (false, 1, 3) [] gq12) (1,0) 0 15 (List.range 16) FF 1 = false := by decide +kernel
private lemma gi12 {L : ℕ} (hQ : ∀ x ∈ graphQ, Imp [] x.1 x.2) (hL : L ≤ 16) (h0 : Imp [] 0 L) : Imp [(false, 1, 3)] 0 L :=
  tyQ (gs := []) (i := 0) (K := 15) (e := (false, 1, 3)) (fb := (1,0)) (Ms := []) (tt := [List.range 16])
    (subT_ok (Q := gq12) (by decide +kernel) hQ) (by decide +kernel) (fc0 gc12 fn0) fn0 hL h0 fn0
private def gq13 : List (ℕ × ℕ) := [(64, 15)]
private theorem gc13 : chkT topC [(false, 1, 6)] (tabE (false, 1, 6) [] gq13) (1,0) 0 15 (List.range 16) FF 1 = false := by decide +kernel
private lemma gi13 {L : ℕ} (hQ : ∀ x ∈ graphQ, Imp [] x.1 x.2) (hL : L ≤ 16) (h0 : Imp [] 0 L) : Imp [(false, 1, 6)] 0 L :=
  tyQ (gs := []) (i := 0) (K := 15) (e := (false, 1, 6)) (fb := (1,0)) (Ms := []) (tt := [List.range 16])
    (subT_ok (Q := gq13) (by decide +kernel) hQ) (by decide +kernel) (fc0 gc13 fn0) fn0 hL h0 fn0
private def gq14 : List (ℕ × ℕ) := [(2, 14), (16, 15), (32, 15), (64, 15), (128, 13)]
private theorem gc14 : chkT topC [(false, 1, 7)] (tabE (false, 1, 7) [] gq14) (1,0) 0 15 (List.range 16) FF 1 = false := by decide +kernel
private lemma gi14 {L : ℕ} (hQ : ∀ x ∈ graphQ, Imp [] x.1 x.2) (hL : L ≤ 16) (h0 : Imp [] 0 L) : Imp [(false, 1, 7)] 0 L :=
  tyQ (gs := []) (i := 0) (K := 15) (e := (false, 1, 7)) (fb := (1,0)) (Ms := []) (tt := [List.range 16])
    (subT_ok (Q := gq14) (by decide +kernel) hQ) (by decide +kernel) (fc0 gc14 fn0) fn0 hL h0 fn0
private def gq15 : List (ℕ × ℕ) := [(2, 14), (16, 15), (32, 15), (64, 15), (256, 13)]
private theorem gc15 : chkT topC [(false, 1, 8)] (tabE (false, 1, 8) [] gq15) (1,0) 0 15 (List.range 16) FF 1 = false := by decide +kernel
private lemma gi15 {L : ℕ} (hQ : ∀ x ∈ graphQ, Imp [] x.1 x.2) (hL : L ≤ 16) (h0 : Imp [] 0 L) : Imp [(false, 1, 8)] 0 L :=
  tyQ (gs := []) (i := 0) (K := 15) (e := (false, 1, 8)) (fb := (1,0)) (Ms := []) (tt := [List.range 16])
    (subT_ok (Q := gq15) (by decide +kernel) hQ) (by decide +kernel) (fc0 gc15 fn0) fn0 hL h0 fn0
private def gq16 : List (ℕ × ℕ) := [(2, 14), (16, 15), (32, 15), (64, 15), (1, 14)]
private theorem gc16 : chkT topC [(false, 1, 9)] (tabE (false, 1, 9) [] gq16) (1,0) 0 15 (List.range 16) FF 1 = false := by decide +kernel
private lemma gi16 {L : ℕ} (hQ : ∀ x ∈ graphQ, Imp [] x.1 x.2) (hL : L ≤ 16) (h0 : Imp [] 0 L) : Imp [(false, 1, 9)] 0 L :=
  tyQ (gs := []) (i := 0) (K := 15) (e := (false, 1, 9)) (fb := (1,0)) (Ms := []) (tt := [List.range 16])
    (subT_ok (Q := gq16) (by decide +kernel) hQ) (by decide +kernel) (fc0 gc16 fn0) fn0 hL h0 fn0
private def gq17 : List (ℕ × ℕ) := [(4, 14), (8, 14), (16, 15), (32, 15), (64, 15)]
private theorem gc17 : chkT topC [(false, 2, 3)] (tabE (false, 2, 3) [] gq17) (1,0) 0 15 (List.range 16) FF 1 = false := by decide +kernel
private lemma gi17 {L : ℕ} (hQ : ∀ x ∈ graphQ, Imp [] x.1 x.2) (hL : L ≤ 16) (h0 : Imp [] 0 L) : Imp [(false, 2, 3)] 0 L :=
  tyQ (gs := []) (i := 0) (K := 15) (e := (false, 2, 3)) (fb := (1,0)) (Ms := []) (tt := [List.range 16])
    (subT_ok (Q := gq17) (by decide +kernel) hQ) (by decide +kernel) (fc0 gc17 fn0) fn0 hL h0 fn0
private def gq18 : List (ℕ × ℕ) := [(16, 15), (4, 14), (32, 15), (64, 15), (1, 14)]
private theorem gc18 : chkT topC [(false, 2, 4)] (tabE (false, 2, 4) [] gq18) (1,0) 0 15 (List.range 16) FF 1 = false := by decide +kernel
private lemma gi18 {L : ℕ} (hQ : ∀ x ∈ graphQ, Imp [] x.1 x.2) (hL : L ≤ 16) (h0 : Imp [] 0 L) : Imp [(false, 2, 4)] 0 L :=
  tyQ (gs := []) (i := 0) (K := 15) (e := (false, 2, 4)) (fb := (1,0)) (Ms := []) (tt := [List.range 16])
    (subT_ok (Q := gq18) (by decide +kernel) hQ) (by decide +kernel) (fc0 gc18 fn0) fn0 hL h0 fn0
private def gq19 : List (ℕ × ℕ) := [(32, 15), (4, 14), (16, 15), (64, 15), (1, 14)]
private theorem gc19 : chkT topC [(false, 2, 5)] (tabE (false, 2, 5) [] gq19) (1,0) 0 15 (List.range 16) FF 1 = false := by decide +kernel
private lemma gi19 {L : ℕ} (hQ : ∀ x ∈ graphQ, Imp [] x.1 x.2) (hL : L ≤ 16) (h0 : Imp [] 0 L) : Imp [(false, 2, 5)] 0 L :=
  tyQ (gs := []) (i := 0) (K := 15) (e := (false, 2, 5)) (fb := (1,0)) (Ms := []) (tt := [List.range 16])
    (subT_ok (Q := gq19) (by decide +kernel) hQ) (by decide +kernel) (fc0 gc19 fn0) fn0 hL h0 fn0
private def gq20 : List (ℕ × ℕ) := [(4, 14), (16, 15), (32, 15), (64, 15), (256, 13)]
private theorem gc20 : chkT topC [(false, 2, 8)] (tabE (false, 2, 8) [] gq20) (1,0) 0 15 (List.range 16) FF 1 = false := by decide +kernel
private lemma gi20 {L : ℕ} (hQ : ∀ x ∈ graphQ, Imp [] x.1 x.2) (hL : L ≤ 16) (h0 : Imp [] 0 L) : Imp [(false, 2, 8)] 0 L :=
  tyQ (gs := []) (i := 0) (K := 15) (e := (false, 2, 8)) (fb := (1,0)) (Ms := []) (tt := [List.range 16])
    (subT_ok (Q := gq20) (by decide +kernel) hQ) (by decide +kernel) (fc0 gc20 fn0) fn0 hL h0 fn0
private def gq21 : List (ℕ × ℕ) := [(64, 15), (4, 14), (16, 15), (32, 15), (1, 14), (2, 14), (8, 14), (128, 13), (256, 13), (1024, 12), (131072, 12), (16384, 11)]
private theorem gc21 : chkT topC [(false, 2, 6)] (tabE (false, 2, 6) [] gq21) (1,0) 0 15 (List.range 16) FF 1 = false := by decide +kernel
private lemma gi21 {L : ℕ} (hQ : ∀ x ∈ graphQ, Imp [] x.1 x.2) (hL : L ≤ 16) (h0 : Imp [] 0 L) : Imp [(false, 2, 6)] 0 L :=
  tyQ (gs := []) (i := 0) (K := 15) (e := (false, 2, 6)) (fb := (1,0)) (Ms := []) (tt := [List.range 16])
    (subT_ok (Q := gq21) (by decide +kernel) hQ) (by decide +kernel) (fc0 gc21 fn0) fn0 hL h0 fn0
private def gq22 : List (ℕ × ℕ) := [(4, 14), (16, 15), (32, 15), (64, 15), (128, 13), (1, 14), (2, 14), (8, 14), (256, 13), (1024, 12), (131072, 12), (16384, 11)]
private theorem gc22 : chkT topC [(false, 2, 7)] (tabE (false, 2, 7) [] gq22) (1,0) 0 15 (List.range 16) FF 1 = false := by decide +kernel
private lemma gi22 {L : ℕ} (hQ : ∀ x ∈ graphQ, Imp [] x.1 x.2) (hL : L ≤ 16) (h0 : Imp [] 0 L) : Imp [(false, 2, 7)] 0 L :=
  tyQ (gs := []) (i := 0) (K := 15) (e := (false, 2, 7)) (fb := (1,0)) (Ms := []) (tt := [List.range 16])
    (subT_ok (Q := gq22) (by decide +kernel) hQ) (by decide +kernel) (fc0 gc22 fn0) fn0 hL h0 fn0
private def gq23 : List (ℕ × ℕ) := [(4, 14), (16, 15), (32, 15), (64, 15), (1, 14), (2, 14), (8, 14), (128, 13), (256, 13), (1024, 12), (131072, 12), (16384, 11)]
private theorem gc23 : chkT topC [(false, 2, 9)] (tabE (false, 2, 9) [] gq23) (1,0) 0 15 (List.range 16) FF 1 = false := by decide +kernel
private lemma gi23 {L : ℕ} (hQ : ∀ x ∈ graphQ, Imp [] x.1 x.2) (hL : L ≤ 16) (h0 : Imp [] 0 L) : Imp [(false, 2, 9)] 0 L :=
  tyQ (gs := []) (i := 0) (K := 15) (e := (false, 2, 9)) (fb := (1,0)) (Ms := []) (tt := [List.range 16])
    (subT_ok (Q := gq23) (by decide +kernel) hQ) (by decide +kernel) (fc0 gc23 fn0) fn0 hL h0 fn0
private def gq24 : List (ℕ × ℕ) := [(16, 15), (8, 14), (32, 15), (64, 15), (1, 14), (2, 14), (4, 14), (128, 13), (256, 13), (1024, 12), (131072, 12), (16384, 11)]
private theorem gc24 : chkT topC [(false, 3, 4)] (tabE (false, 3, 4) [] gq24) (1,0) 0 15 (List.range 16) FF 1 = false := by decide +kernel
private lemma gi24 {L : ℕ} (hQ : ∀ x ∈ graphQ, Imp [] x.1 x.2) (hL : L ≤ 16) (h0 : Imp [] 0 L) : Imp [(false, 3, 4)] 0 L :=
  tyQ (gs := []) (i := 0) (K := 15) (e := (false, 3, 4)) (fb := (1,0)) (Ms := []) (tt := [List.range 16])
    (subT_ok (Q := gq24) (by decide +kernel) hQ) (by decide +kernel) (fc0 gc24 fn0) fn0 hL h0 fn0
private def gq25 : List (ℕ × ℕ) := [(32, 15), (8, 14), (16, 15), (64, 15), (1, 14), (2, 14), (4, 14), (128, 13), (256, 13), (1024, 12), (131072, 12), (16384, 11)]
private theorem gc25 : chkT topC [(false, 3, 5)] (tabE (false, 3, 5) [] gq25) (1,0) 0 15 (List.range 16) FF 1 = false := by decide +kernel
private lemma gi25 {L : ℕ} (hQ : ∀ x ∈ graphQ, Imp [] x.1 x.2) (hL : L ≤ 16) (h0 : Imp [] 0 L) : Imp [(false, 3, 5)] 0 L :=
  tyQ (gs := []) (i := 0) (K := 15) (e := (false, 3, 5)) (fb := (1,0)) (Ms := []) (tt := [List.range 16])
    (subT_ok (Q := gq25) (by decide +kernel) hQ) (by decide +kernel) (fc0 gc25 fn0) fn0 hL h0 fn0
private def gq26 : List (ℕ × ℕ) := [(64, 15), (8, 14), (16, 15), (32, 15), (1, 14)]
private theorem gc26 : chkT topC [(false, 3, 6)] (tabE (false, 3, 6) [] gq26) (1,0) 0 15 (List.range 16) FF 1 = false := by decide +kernel
private lemma gi26 {L : ℕ} (hQ : ∀ x ∈ graphQ, Imp [] x.1 x.2) (hL : L ≤ 16) (h0 : Imp [] 0 L) : Imp [(false, 3, 6)] 0 L :=
  tyQ (gs := []) (i := 0) (K := 15) (e := (false, 3, 6)) (fb := (1,0)) (Ms := []) (tt := [List.range 16])
    (subT_ok (Q := gq26) (by decide +kernel) hQ) (by decide +kernel) (fc0 gc26 fn0) fn0 hL h0 fn0
private def gq27 : List (ℕ × ℕ) := [(8, 14)]
private theorem gc27 : chkT topC [(false, 3, 9)] (tabE (false, 3, 9) [] gq27) (1,0) 0 15 (List.range 16) FF 1 = false := by decide +kernel
private lemma gi27 {L : ℕ} (hQ : ∀ x ∈ graphQ, Imp [] x.1 x.2) (hL : L ≤ 16) (h0 : Imp [] 0 L) : Imp [(false, 3, 9)] 0 L :=
  tyQ (gs := []) (i := 0) (K := 15) (e := (false, 3, 9)) (fb := (1,0)) (Ms := []) (tt := [List.range 16])
    (subT_ok (Q := gq27) (by decide +kernel) hQ) (by decide +kernel) (fc0 gc27 fn0) fn0 hL h0 fn0
private def gq28 : List (ℕ × ℕ) := [(8, 14), (16, 15), (32, 15), (64, 15), (128, 13)]
private theorem gc28 : chkT topC [(false, 3, 7)] (tabE (false, 3, 7) [] gq28) (1,0) 0 15 (List.range 16) FF 1 = false := by decide +kernel
private lemma gi28 {L : ℕ} (hQ : ∀ x ∈ graphQ, Imp [] x.1 x.2) (hL : L ≤ 16) (h0 : Imp [] 0 L) : Imp [(false, 3, 7)] 0 L :=
  tyQ (gs := []) (i := 0) (K := 15) (e := (false, 3, 7)) (fb := (1,0)) (Ms := []) (tt := [List.range 16])
    (subT_ok (Q := gq28) (by decide +kernel) hQ) (by decide +kernel) (fc0 gc28 fn0) fn0 hL h0 fn0
private def gq29 : List (ℕ × ℕ) := [(8, 14), (16, 15), (32, 15), (64, 15), (256, 13)]
private theorem gc29 : chkT topC [(false, 3, 8)] (tabE (false, 3, 8) [] gq29) (1,0) 0 15 (List.range 16) FF 1 = false := by decide +kernel
private lemma gi29 {L : ℕ} (hQ : ∀ x ∈ graphQ, Imp [] x.1 x.2) (hL : L ≤ 16) (h0 : Imp [] 0 L) : Imp [(false, 3, 8)] 0 L :=
  tyQ (gs := []) (i := 0) (K := 15) (e := (false, 3, 8)) (fb := (1,0)) (Ms := []) (tt := [List.range 16])
    (subT_ok (Q := gq29) (by decide +kernel) hQ) (by decide +kernel) (fc0 gc29 fn0) fn0 hL h0 fn0
private def gq30 : List (ℕ × ℕ) := [(16, 15)]
private theorem gc30 : chkT topC [(false, 4, 5)] (tabE (false, 4, 5) [] gq30) (1,0) 0 15 (List.range 16) FF 1 = false := by decide +kernel
private lemma gi30 {L : ℕ} (hQ : ∀ x ∈ graphQ, Imp [] x.1 x.2) (hL : L ≤ 16) (h0 : Imp [] 0 L) : Imp [(false, 4, 5)] 0 L :=
  tyQ (gs := []) (i := 0) (K := 15) (e := (false, 4, 5)) (fb := (1,0)) (Ms := []) (tt := [List.range 16])
    (subT_ok (Q := gq30) (by decide +kernel) hQ) (by decide +kernel) (fc0 gc30 fn0) fn0 hL h0 fn0
private def gq31 : List (ℕ × ℕ) := [(16, 15)]
private theorem gc31 : chkT topC [(false, 4, 7)] (tabE (false, 4, 7) [] gq31) (1,0) 0 15 (List.range 16) FF 1 = false := by decide +kernel
private lemma gi31 {L : ℕ} (hQ : ∀ x ∈ graphQ, Imp [] x.1 x.2) (hL : L ≤ 16) (h0 : Imp [] 0 L) : Imp [(false, 4, 7)] 0 L :=
  tyQ (gs := []) (i := 0) (K := 15) (e := (false, 4, 7)) (fb := (1,0)) (Ms := []) (tt := [List.range 16])
    (subT_ok (Q := gq31) (by decide +kernel) hQ) (by decide +kernel) (fc0 gc31 fn0) fn0 hL h0 fn0
private def gq32 : List (ℕ × ℕ) := [(16, 15)]
private theorem gc32 : chkT topC [(false, 4, 6)] (tabE (false, 4, 6) [] gq32) (1,0) 0 15 (List.range 16) FF 1 = false := by decide +kernel
private lemma gi32 {L : ℕ} (hQ : ∀ x ∈ graphQ, Imp [] x.1 x.2) (hL : L ≤ 16) (h0 : Imp [] 0 L) : Imp [(false, 4, 6)] 0 L :=
  tyQ (gs := []) (i := 0) (K := 15) (e := (false, 4, 6)) (fb := (1,0)) (Ms := []) (tt := [List.range 16])
    (subT_ok (Q := gq32) (by decide +kernel) hQ) (by decide +kernel) (fc0 gc32 fn0) fn0 hL h0 fn0
private def gq33 : List (ℕ × ℕ) := [(16, 15), (32, 15), (64, 15), (256, 13), (1, 14)]
private theorem gc33 : chkT topC [(false, 4, 8)] (tabE (false, 4, 8) [] gq33) (1,0) 0 15 (List.range 16) FF 1 = false := by decide +kernel
private lemma gi33 {L : ℕ} (hQ : ∀ x ∈ graphQ, Imp [] x.1 x.2) (hL : L ≤ 16) (h0 : Imp [] 0 L) : Imp [(false, 4, 8)] 0 L :=
  tyQ (gs := []) (i := 0) (K := 15) (e := (false, 4, 8)) (fb := (1,0)) (Ms := []) (tt := [List.range 16])
    (subT_ok (Q := gq33) (by decide +kernel) hQ) (by decide +kernel) (fc0 gc33 fn0) fn0 hL h0 fn0
private def gq34 : List (ℕ × ℕ) := [(16, 15), (32, 15), (64, 15), (1, 14), (2, 14)]
private theorem gc34 : chkT topC [(false, 4, 9)] (tabE (false, 4, 9) [] gq34) (1,0) 0 15 (List.range 16) FF 1 = false := by decide +kernel
private lemma gi34 {L : ℕ} (hQ : ∀ x ∈ graphQ, Imp [] x.1 x.2) (hL : L ≤ 16) (h0 : Imp [] 0 L) : Imp [(false, 4, 9)] 0 L :=
  tyQ (gs := []) (i := 0) (K := 15) (e := (false, 4, 9)) (fb := (1,0)) (Ms := []) (tt := [List.range 16])
    (subT_ok (Q := gq34) (by decide +kernel) hQ) (by decide +kernel) (fc0 gc34 fn0) fn0 hL h0 fn0
private def gq35 : List (ℕ × ℕ) := [(32, 15), (64, 15), (16, 15), (1, 14), (2, 14)]
private theorem gc35 : chkT topC [(false, 5, 6)] (tabE (false, 5, 6) [] gq35) (1,0) 0 15 (List.range 16) FF 1 = false := by decide +kernel
private lemma gi35 {L : ℕ} (hQ : ∀ x ∈ graphQ, Imp [] x.1 x.2) (hL : L ≤ 16) (h0 : Imp [] 0 L) : Imp [(false, 5, 6)] 0 L :=
  tyQ (gs := []) (i := 0) (K := 15) (e := (false, 5, 6)) (fb := (1,0)) (Ms := []) (tt := [List.range 16])
    (subT_ok (Q := gq35) (by decide +kernel) hQ) (by decide +kernel) (fc0 gc35 fn0) fn0 hL h0 fn0
private def gq36 : List (ℕ × ℕ) := [(32, 15)]
private theorem gc36 : chkT topC [(false, 5, 7)] (tabE (false, 5, 7) [] gq36) (1,0) 0 15 (List.range 16) FF 1 = false := by decide +kernel
private lemma gi36 {L : ℕ} (hQ : ∀ x ∈ graphQ, Imp [] x.1 x.2) (hL : L ≤ 16) (h0 : Imp [] 0 L) : Imp [(false, 5, 7)] 0 L :=
  tyQ (gs := []) (i := 0) (K := 15) (e := (false, 5, 7)) (fb := (1,0)) (Ms := []) (tt := [List.range 16])
    (subT_ok (Q := gq36) (by decide +kernel) hQ) (by decide +kernel) (fc0 gc36 fn0) fn0 hL h0 fn0
private def gq37 : List (ℕ × ℕ) := [(32, 15), (16, 15), (64, 15), (256, 13), (1, 14), (2, 14), (4, 14), (8, 14), (128, 13), (1024, 12), (131072, 12), (16384, 11)]
private theorem gc37 : chkT topC [(false, 5, 8)] (tabE (false, 5, 8) [] gq37) (1,0) 0 15 (List.range 16) FF 1 = false := by decide +kernel
private lemma gi37 {L : ℕ} (hQ : ∀ x ∈ graphQ, Imp [] x.1 x.2) (hL : L ≤ 16) (h0 : Imp [] 0 L) : Imp [(false, 5, 8)] 0 L :=
  tyQ (gs := []) (i := 0) (K := 15) (e := (false, 5, 8)) (fb := (1,0)) (Ms := []) (tt := [List.range 16])
    (subT_ok (Q := gq37) (by decide +kernel) hQ) (by decide +kernel) (fc0 gc37 fn0) fn0 hL h0 fn0
private def gq38 : List (ℕ × ℕ) := [(32, 15), (16, 15), (64, 15), (1, 14), (2, 14), (4, 14), (8, 14), (128, 13), (256, 13), (1024, 12), (131072, 12), (16384, 11)]
private theorem gc38 : chkT topC [(false, 5, 9)] (tabE (false, 5, 9) [] gq38) (1,0) 0 15 (List.range 16) FF 1 = false := by decide +kernel
private lemma gi38 {L : ℕ} (hQ : ∀ x ∈ graphQ, Imp [] x.1 x.2) (hL : L ≤ 16) (h0 : Imp [] 0 L) : Imp [(false, 5, 9)] 0 L :=
  tyQ (gs := []) (i := 0) (K := 15) (e := (false, 5, 9)) (fb := (1,0)) (Ms := []) (tt := [List.range 16])
    (subT_ok (Q := gq38) (by decide +kernel) hQ) (by decide +kernel) (fc0 gc38 fn0) fn0 hL h0 fn0
private def gq39 : List (ℕ × ℕ) := [(64, 15), (16, 15), (32, 15), (128, 13), (1, 14), (2, 14), (4, 14), (8, 14), (256, 13), (1024, 12), (131072, 12), (16384, 11)]
private theorem gc39 : chkT topC [(false, 6, 7)] (tabE (false, 6, 7) [] gq39) (1,0) 0 15 (List.range 16) FF 1 = false := by decide +kernel
private lemma gi39 {L : ℕ} (hQ : ∀ x ∈ graphQ, Imp [] x.1 x.2) (hL : L ≤ 16) (h0 : Imp [] 0 L) : Imp [(false, 6, 7)] 0 L :=
  tyQ (gs := []) (i := 0) (K := 15) (e := (false, 6, 7)) (fb := (1,0)) (Ms := []) (tt := [List.range 16])
    (subT_ok (Q := gq39) (by decide +kernel) hQ) (by decide +kernel) (fc0 gc39 fn0) fn0 hL h0 fn0
private def gq40 : List (ℕ × ℕ) := [(64, 15), (16, 15), (32, 15), (1, 14), (2, 14), (4, 14), (8, 14), (128, 13), (256, 13), (1024, 12), (131072, 12), (16384, 11)]
private theorem gc40 : chkT topC [(false, 6, 9)] (tabE (false, 6, 9) [] gq40) (1,0) 0 15 (List.range 16) FF 1 = false := by decide +kernel
private lemma gi40 {L : ℕ} (hQ : ∀ x ∈ graphQ, Imp [] x.1 x.2) (hL : L ≤ 16) (h0 : Imp [] 0 L) : Imp [(false, 6, 9)] 0 L :=
  tyQ (gs := []) (i := 0) (K := 15) (e := (false, 6, 9)) (fb := (1,0)) (Ms := []) (tt := [List.range 16])
    (subT_ok (Q := gq40) (by decide +kernel) hQ) (by decide +kernel) (fc0 gc40 fn0) fn0 hL h0 fn0
private def gq41 : List (ℕ × ℕ) := [(64, 15), (16, 15), (32, 15), (256, 13), (1, 14), (2, 14), (4, 14), (8, 14), (128, 13), (1024, 12), (131072, 12), (16384, 11)]
private theorem gc41 : chkT topC [(false, 6, 8)] (tabE (false, 6, 8) [] gq41) (1,0) 0 15 (List.range 16) FF 1 = false := by decide +kernel
private lemma gi41 {L : ℕ} (hQ : ∀ x ∈ graphQ, Imp [] x.1 x.2) (hL : L ≤ 16) (h0 : Imp [] 0 L) : Imp [(false, 6, 8)] 0 L :=
  tyQ (gs := []) (i := 0) (K := 15) (e := (false, 6, 8)) (fb := (1,0)) (Ms := []) (tt := [List.range 16])
    (subT_ok (Q := gq41) (by decide +kernel) hQ) (by decide +kernel) (fc0 gc41 fn0) fn0 hL h0 fn0
private def gq42 : List (ℕ × ℕ) := [(16, 15), (32, 15), (64, 15), (1, 14), (2, 14), (4, 14), (8, 14), (1024, 12), (128, 13), (256, 13), (16384, 11), (131072, 12)]
private theorem gc42 : chkT topC [(true, 0, 4)] (tabE (true, 0, 4) [] gq42) (1,0) 0 15 (List.range 16) FF 1 = false := by decide +kernel
private lemma gi42 {L : ℕ} (hQ : ∀ x ∈ graphQ, Imp [] x.1 x.2) (hL : L ≤ 16) (h0 : Imp [] 0 L) : Imp [(true, 0, 4)] 0 L :=
  tyQ (gs := []) (i := 0) (K := 15) (e := (true, 0, 4)) (fb := (1,0)) (Ms := []) (tt := [List.range 16])
    (subT_ok (Q := gq42) (by decide +kernel) hQ) (by decide +kernel) (fc0 gc42 fn0) fn0 hL h0 fn0
private def gq43 : List (ℕ × ℕ) := [(16, 15), (32, 15), (64, 15), (1, 14), (2, 14), (4, 14), (8, 14), (1024, 12), (128, 13), (256, 13), (131072, 12), (16384, 11)]
private theorem gc43 : chkT topC [(true, 0, 5)] (tabE (true, 0, 5) [] gq43) (1,0) 0 15 (List.range 16) FF 1 = false := by decide +kernel
private lemma gi43 {L : ℕ} (hQ : ∀ x ∈ graphQ, Imp [] x.1 x.2) (hL : L ≤ 16) (h0 : Imp [] 0 L) : Imp [(true, 0, 5)] 0 L :=
  tyQ (gs := []) (i := 0) (K := 15) (e := (true, 0, 5)) (fb := (1,0)) (Ms := []) (tt := [List.range 16])
    (subT_ok (Q := gq43) (by decide +kernel) hQ) (by decide +kernel) (fc0 gc43 fn0) fn0 hL h0 fn0
private def gq44 : List (ℕ × ℕ) := [(16, 15), (32, 15), (64, 15), (1, 14), (2, 14), (4, 14), (8, 14), (1024, 12), (128, 13), (256, 13), (131072, 12), (16384, 11)]
private theorem gc44 : chkT topC [(true, 0, 6)] (tabE (true, 0, 6) [] gq44) (1,0) 0 15 (List.range 16) FF 1 = false := by decide +kernel
private lemma gi44 {L : ℕ} (hQ : ∀ x ∈ graphQ, Imp [] x.1 x.2) (hL : L ≤ 16) (h0 : Imp [] 0 L) : Imp [(true, 0, 6)] 0 L :=
  tyQ (gs := []) (i := 0) (K := 15) (e := (true, 0, 6)) (fb := (1,0)) (Ms := []) (tt := [List.range 16])
    (subT_ok (Q := gq44) (by decide +kernel) hQ) (by decide +kernel) (fc0 gc44 fn0) fn0 hL h0 fn0
private def gq45 : List (ℕ × ℕ) := [(16, 15), (32, 15), (64, 15), (1, 14), (2, 14), (4, 14), (8, 14), (128, 13), (256, 13), (16384, 11), (1024, 12), (131072, 12)]
private theorem gc45 : chkT topC [(true, 1, 4)] (tabE (true, 1, 4) [] gq45) (1,0) 0 15 (List.range 16) FF 1 = false := by decide +kernel
private lemma gi45 {L : ℕ} (hQ : ∀ x ∈ graphQ, Imp [] x.1 x.2) (hL : L ≤ 16) (h0 : Imp [] 0 L) : Imp [(true, 1, 4)] 0 L :=
  tyQ (gs := []) (i := 0) (K := 15) (e := (true, 1, 4)) (fb := (1,0)) (Ms := []) (tt := [List.range 16])
    (subT_ok (Q := gq45) (by decide +kernel) hQ) (by decide +kernel) (fc0 gc45 fn0) fn0 hL h0 fn0
private def gq46 : List (ℕ × ℕ) := [(16, 15), (32, 15), (64, 15), (1, 14), (2, 14), (4, 14), (8, 14), (128, 13), (256, 13), (1024, 12), (131072, 12), (16384, 11)]
private theorem gc46 : chkT topC [(true, 1, 5)] (tabE (true, 1, 5) [] gq46) (1,0) 0 15 (List.range 16) FF 1 = false := by decide +kernel
private lemma gi46 {L : ℕ} (hQ : ∀ x ∈ graphQ, Imp [] x.1 x.2) (hL : L ≤ 16) (h0 : Imp [] 0 L) : Imp [(true, 1, 5)] 0 L :=
  tyQ (gs := []) (i := 0) (K := 15) (e := (true, 1, 5)) (fb := (1,0)) (Ms := []) (tt := [List.range 16])
    (subT_ok (Q := gq46) (by decide +kernel) hQ) (by decide +kernel) (fc0 gc46 fn0) fn0 hL h0 fn0
private def gq47 : List (ℕ × ℕ) := [(16, 15), (32, 15), (64, 15), (1, 14), (2, 14), (4, 14), (8, 14), (128, 13), (256, 13), (1024, 12), (131072, 12), (16384, 11)]
private theorem gc47 : chkT topC [(true, 1, 6)] (tabE (true, 1, 6) [] gq47) (1,0) 0 15 (List.range 16) FF 1 = false := by decide +kernel
private lemma gi47 {L : ℕ} (hQ : ∀ x ∈ graphQ, Imp [] x.1 x.2) (hL : L ≤ 16) (h0 : Imp [] 0 L) : Imp [(true, 1, 6)] 0 L :=
  tyQ (gs := []) (i := 0) (K := 15) (e := (true, 1, 6)) (fb := (1,0)) (Ms := []) (tt := [List.range 16])
    (subT_ok (Q := gq47) (by decide +kernel) hQ) (by decide +kernel) (fc0 gc47 fn0) fn0 hL h0 fn0
private def gq48 : List (ℕ × ℕ) := [(16, 15), (32, 15), (64, 15), (1, 14), (2, 14)]
private theorem gc48 : chkT topC [(true, 2, 4)] (tabE (true, 2, 4) [] gq48) (1,0) 0 15 (List.range 16) FF 1 = false := by decide +kernel
private lemma gi48 {L : ℕ} (hQ : ∀ x ∈ graphQ, Imp [] x.1 x.2) (hL : L ≤ 16) (h0 : Imp [] 0 L) : Imp [(true, 2, 4)] 0 L :=
  tyQ (gs := []) (i := 0) (K := 15) (e := (true, 2, 4)) (fb := (1,0)) (Ms := []) (tt := [List.range 16])
    (subT_ok (Q := gq48) (by decide +kernel) hQ) (by decide +kernel) (fc0 gc48 fn0) fn0 hL h0 fn0
private def gq49 : List (ℕ × ℕ) := [(16, 15), (32, 15), (64, 15), (1, 14), (2, 14)]
private theorem gc49 : chkT topC [(true, 2, 5)] (tabE (true, 2, 5) [] gq49) (1,0) 0 15 (List.range 16) FF 1 = false := by decide +kernel
private lemma gi49 {L : ℕ} (hQ : ∀ x ∈ graphQ, Imp [] x.1 x.2) (hL : L ≤ 16) (h0 : Imp [] 0 L) : Imp [(true, 2, 5)] 0 L :=
  tyQ (gs := []) (i := 0) (K := 15) (e := (true, 2, 5)) (fb := (1,0)) (Ms := []) (tt := [List.range 16])
    (subT_ok (Q := gq49) (by decide +kernel) hQ) (by decide +kernel) (fc0 gc49 fn0) fn0 hL h0 fn0
private def gq50 : List (ℕ × ℕ) := [(16, 15), (32, 15), (64, 15), (1, 14), (2, 14)]
private theorem gc50 : chkT topC [(true, 2, 6)] (tabE (true, 2, 6) [] gq50) (1,0) 0 15 (List.range 16) FF 1 = false := by decide +kernel
private lemma gi50 {L : ℕ} (hQ : ∀ x ∈ graphQ, Imp [] x.1 x.2) (hL : L ≤ 16) (h0 : Imp [] 0 L) : Imp [(true, 2, 6)] 0 L :=
  tyQ (gs := []) (i := 0) (K := 15) (e := (true, 2, 6)) (fb := (1,0)) (Ms := []) (tt := [List.range 16])
    (subT_ok (Q := gq50) (by decide +kernel) hQ) (by decide +kernel) (fc0 gc50 fn0) fn0 hL h0 fn0
private def gq51 : List (ℕ × ℕ) := [(16, 15)]
private theorem gc51 : chkT topC [(true, 3, 4)] (tabE (true, 3, 4) [] gq51) (1,0) 0 15 (List.range 16) FF 1 = false := by decide +kernel
private lemma gi51 {L : ℕ} (hQ : ∀ x ∈ graphQ, Imp [] x.1 x.2) (hL : L ≤ 16) (h0 : Imp [] 0 L) : Imp [(true, 3, 4)] 0 L :=
  tyQ (gs := []) (i := 0) (K := 15) (e := (true, 3, 4)) (fb := (1,0)) (Ms := []) (tt := [List.range 16])
    (subT_ok (Q := gq51) (by decide +kernel) hQ) (by decide +kernel) (fc0 gc51 fn0) fn0 hL h0 fn0
private def gq52 : List (ℕ × ℕ) := [(16, 15), (32, 15), (64, 15), (1, 14), (2, 14)]
private theorem gc52 : chkT topC [(true, 3, 5)] (tabE (true, 3, 5) [] gq52) (1,0) 0 15 (List.range 16) FF 1 = false := by decide +kernel
private lemma gi52 {L : ℕ} (hQ : ∀ x ∈ graphQ, Imp [] x.1 x.2) (hL : L ≤ 16) (h0 : Imp [] 0 L) : Imp [(true, 3, 5)] 0 L :=
  tyQ (gs := []) (i := 0) (K := 15) (e := (true, 3, 5)) (fb := (1,0)) (Ms := []) (tt := [List.range 16])
    (subT_ok (Q := gq52) (by decide +kernel) hQ) (by decide +kernel) (fc0 gc52 fn0) fn0 hL h0 fn0
private def gq53 : List (ℕ × ℕ) := [(16, 15), (32, 15), (64, 15), (1, 14), (2, 14)]
private theorem gc53 : chkT topC [(true, 3, 6)] (tabE (true, 3, 6) [] gq53) (1,0) 0 15 (List.range 16) FF 1 = false := by decide +kernel
private lemma gi53 {L : ℕ} (hQ : ∀ x ∈ graphQ, Imp [] x.1 x.2) (hL : L ≤ 16) (h0 : Imp [] 0 L) : Imp [(true, 3, 6)] 0 L :=
  tyQ (gs := []) (i := 0) (K := 15) (e := (true, 3, 6)) (fb := (1,0)) (Ms := []) (tt := [List.range 16])
    (subT_ok (Q := gq53) (by decide +kernel) hQ) (by decide +kernel) (fc0 gc53 fn0) fn0 hL h0 fn0
private def gq54 : List (ℕ × ℕ) := [(16, 15)]
private theorem gc54 : chkT topC [(true, 4, 5)] (tabE (true, 4, 5) [] gq54) (1,0) 0 15 (List.range 16) FF 1 = false := by decide +kernel
private lemma gi54 {L : ℕ} (hQ : ∀ x ∈ graphQ, Imp [] x.1 x.2) (hL : L ≤ 16) (h0 : Imp [] 0 L) : Imp [(true, 4, 5)] 0 L :=
  tyQ (gs := []) (i := 0) (K := 15) (e := (true, 4, 5)) (fb := (1,0)) (Ms := []) (tt := [List.range 16])
    (subT_ok (Q := gq54) (by decide +kernel) hQ) (by decide +kernel) (fc0 gc54 fn0) fn0 hL h0 fn0
private def gq55 : List (ℕ × ℕ) := [(16, 15)]
private theorem gc55 : chkT topC [(true, 4, 6)] (tabE (true, 4, 6) [] gq55) (1,0) 0 15 (List.range 16) FF 1 = false := by decide +kernel
private lemma gi55 {L : ℕ} (hQ : ∀ x ∈ graphQ, Imp [] x.1 x.2) (hL : L ≤ 16) (h0 : Imp [] 0 L) : Imp [(true, 4, 6)] 0 L :=
  tyQ (gs := []) (i := 0) (K := 15) (e := (true, 4, 6)) (fb := (1,0)) (Ms := []) (tt := [List.range 16])
    (subT_ok (Q := gq55) (by decide +kernel) hQ) (by decide +kernel) (fc0 gc55 fn0) fn0 hL h0 fn0
private def gq56 : List (ℕ × ℕ) := [(16, 15)]
private theorem gc56 : chkT topC [(true, 4, 7)] (tabE (true, 4, 7) [] gq56) (1,0) 0 15 (List.range 16) FF 1 = false := by decide +kernel
private lemma gi56 {L : ℕ} (hQ : ∀ x ∈ graphQ, Imp [] x.1 x.2) (hL : L ≤ 16) (h0 : Imp [] 0 L) : Imp [(true, 4, 7)] 0 L :=
  tyQ (gs := []) (i := 0) (K := 15) (e := (true, 4, 7)) (fb := (1,0)) (Ms := []) (tt := [List.range 16])
    (subT_ok (Q := gq56) (by decide +kernel) hQ) (by decide +kernel) (fc0 gc56 fn0) fn0 hL h0 fn0
private def gq57 : List (ℕ × ℕ) := [(16, 15)]
private theorem gc57 : chkT topC [(true, 4, 8)] (tabE (true, 4, 8) [] gq57) (1,0) 0 15 (List.range 16) FF 1 = false := by decide +kernel
private lemma gi57 {L : ℕ} (hQ : ∀ x ∈ graphQ, Imp [] x.1 x.2) (hL : L ≤ 16) (h0 : Imp [] 0 L) : Imp [(true, 4, 8)] 0 L :=
  tyQ (gs := []) (i := 0) (K := 15) (e := (true, 4, 8)) (fb := (1,0)) (Ms := []) (tt := [List.range 16])
    (subT_ok (Q := gq57) (by decide +kernel) hQ) (by decide +kernel) (fc0 gc57 fn0) fn0 hL h0 fn0
private def gq58 : List (ℕ × ℕ) := [(16, 15)]
private theorem gc58 : chkT topC [(true, 4, 9)] (tabE (true, 4, 9) [] gq58) (1,0) 0 15 (List.range 16) FF 1 = false := by decide +kernel
private lemma gi58 {L : ℕ} (hQ : ∀ x ∈ graphQ, Imp [] x.1 x.2) (hL : L ≤ 16) (h0 : Imp [] 0 L) : Imp [(true, 4, 9)] 0 L :=
  tyQ (gs := []) (i := 0) (K := 15) (e := (true, 4, 9)) (fb := (1,0)) (Ms := []) (tt := [List.range 16])
    (subT_ok (Q := gq58) (by decide +kernel) hQ) (by decide +kernel) (fc0 gc58 fn0) fn0 hL h0 fn0
private def gq59 : List (ℕ × ℕ) := [(16, 15), (32, 15), (64, 15), (1, 14), (2, 14)]
private theorem gc59 : chkT topC [(true, 5, 6)] (tabE (true, 5, 6) [] gq59) (1,0) 0 15 (List.range 16) FF 1 = false := by decide +kernel
private lemma gi59 {L : ℕ} (hQ : ∀ x ∈ graphQ, Imp [] x.1 x.2) (hL : L ≤ 16) (h0 : Imp [] 0 L) : Imp [(true, 5, 6)] 0 L :=
  tyQ (gs := []) (i := 0) (K := 15) (e := (true, 5, 6)) (fb := (1,0)) (Ms := []) (tt := [List.range 16])
    (subT_ok (Q := gq59) (by decide +kernel) hQ) (by decide +kernel) (fc0 gc59 fn0) fn0 hL h0 fn0
private def gq60 : List (ℕ × ℕ) := [(16, 15), (32, 15), (64, 15), (1, 14), (2, 14)]
private theorem gc60 : chkT topC [(true, 5, 7)] (tabE (true, 5, 7) [] gq60) (1,0) 0 15 (List.range 16) FF 1 = false := by decide +kernel
private lemma gi60 {L : ℕ} (hQ : ∀ x ∈ graphQ, Imp [] x.1 x.2) (hL : L ≤ 16) (h0 : Imp [] 0 L) : Imp [(true, 5, 7)] 0 L :=
  tyQ (gs := []) (i := 0) (K := 15) (e := (true, 5, 7)) (fb := (1,0)) (Ms := []) (tt := [List.range 16])
    (subT_ok (Q := gq60) (by decide +kernel) hQ) (by decide +kernel) (fc0 gc60 fn0) fn0 hL h0 fn0
private def gq61 : List (ℕ × ℕ) := [(16, 15), (32, 15), (64, 15), (1, 14), (2, 14)]
private theorem gc61 : chkT topC [(true, 5, 8)] (tabE (true, 5, 8) [] gq61) (1,0) 0 15 (List.range 16) FF 1 = false := by decide +kernel
private lemma gi61 {L : ℕ} (hQ : ∀ x ∈ graphQ, Imp [] x.1 x.2) (hL : L ≤ 16) (h0 : Imp [] 0 L) : Imp [(true, 5, 8)] 0 L :=
  tyQ (gs := []) (i := 0) (K := 15) (e := (true, 5, 8)) (fb := (1,0)) (Ms := []) (tt := [List.range 16])
    (subT_ok (Q := gq61) (by decide +kernel) hQ) (by decide +kernel) (fc0 gc61 fn0) fn0 hL h0 fn0
private def gq62 : List (ℕ × ℕ) := [(16, 15), (32, 15), (64, 15), (1, 14), (2, 14)]
private theorem gc62 : chkT topC [(true, 5, 9)] (tabE (true, 5, 9) [] gq62) (1,0) 0 15 (List.range 16) FF 1 = false := by decide +kernel
private lemma gi62 {L : ℕ} (hQ : ∀ x ∈ graphQ, Imp [] x.1 x.2) (hL : L ≤ 16) (h0 : Imp [] 0 L) : Imp [(true, 5, 9)] 0 L :=
  tyQ (gs := []) (i := 0) (K := 15) (e := (true, 5, 9)) (fb := (1,0)) (Ms := []) (tt := [List.range 16])
    (subT_ok (Q := gq62) (by decide +kernel) hQ) (by decide +kernel) (fc0 gc62 fn0) fn0 hL h0 fn0
private def gq63 : List (ℕ × ℕ) := [(16, 15), (32, 15), (64, 15), (1, 14), (2, 14)]
private theorem gc63 : chkT topC [(true, 6, 7)] (tabE (true, 6, 7) [] gq63) (1,0) 0 15 (List.range 16) FF 1 = false := by decide +kernel
private lemma gi63 {L : ℕ} (hQ : ∀ x ∈ graphQ, Imp [] x.1 x.2) (hL : L ≤ 16) (h0 : Imp [] 0 L) : Imp [(true, 6, 7)] 0 L :=
  tyQ (gs := []) (i := 0) (K := 15) (e := (true, 6, 7)) (fb := (1,0)) (Ms := []) (tt := [List.range 16])
    (subT_ok (Q := gq63) (by decide +kernel) hQ) (by decide +kernel) (fc0 gc63 fn0) fn0 hL h0 fn0
private def gq64 : List (ℕ × ℕ) := [(16, 15), (32, 15), (64, 15), (1, 14), (2, 14)]
private theorem gc64 : chkT topC [(true, 6, 8)] (tabE (true, 6, 8) [] gq64) (1,0) 0 15 (List.range 16) FF 1 = false := by decide +kernel
private lemma gi64 {L : ℕ} (hQ : ∀ x ∈ graphQ, Imp [] x.1 x.2) (hL : L ≤ 16) (h0 : Imp [] 0 L) : Imp [(true, 6, 8)] 0 L :=
  tyQ (gs := []) (i := 0) (K := 15) (e := (true, 6, 8)) (fb := (1,0)) (Ms := []) (tt := [List.range 16])
    (subT_ok (Q := gq64) (by decide +kernel) hQ) (by decide +kernel) (fc0 gc64 fn0) fn0 hL h0 fn0
private def gq65 : List (ℕ × ℕ) := [(16, 15), (32, 15), (64, 15), (1, 14), (2, 14)]
private theorem gc65 : chkT topC [(true, 6, 9)] (tabE (true, 6, 9) [] gq65) (1,0) 0 15 (List.range 16) FF 1 = false := by decide +kernel
private lemma gi65 {L : ℕ} (hQ : ∀ x ∈ graphQ, Imp [] x.1 x.2) (hL : L ≤ 16) (h0 : Imp [] 0 L) : Imp [(true, 6, 9)] 0 L :=
  tyQ (gs := []) (i := 0) (K := 15) (e := (true, 6, 9)) (fb := (1,0)) (Ms := []) (tt := [List.range 16])
    (subT_ok (Q := gq65) (by decide +kernel) hQ) (by decide +kernel) (fc0 gc65 fn0) fn0 hL h0 fn0
lemma graphGates {L : ℕ} (hQ : ∀ x ∈ graphQ, Imp [] x.1 x.2) (hL : L ≤ 16) (h0 : Imp [] 0 L) : ∀ g ∈ graphGs, Imp [g] 0 L :=
  (fc0 (gi0 hQ hL h0) (fc0 (gi1 hQ hL h0) (fc0 (gi2 hQ hL h0) (fc0 (gi3 hQ hL h0) (fc0 (gi4 hQ hL h0) (fc0 (gi5 hQ hL h0) (fc0 (gi6 hQ hL h0) (fc0 (gi7 hQ hL h0) (fc0 (gi8 hQ hL h0) (fc0 (gi9 hQ hL h0) (fc0 (gi10 hQ hL h0) (fc0 (gi11 hQ hL h0) (fc0 (gi12 hQ hL h0) (fc0 (gi13 hQ hL h0) (fc0 (gi14 hQ hL h0) (fc0 (gi15 hQ hL h0) (fc0 (gi16 hQ hL h0) (fc0 (gi17 hQ hL h0) (fc0 (gi18 hQ hL h0) (fc0 (gi19 hQ hL h0) (fc0 (gi20 hQ hL h0) (fc0 (gi21 hQ hL h0) (fc0 (gi22 hQ hL h0) (fc0 (gi23 hQ hL h0) (fc0 (gi24 hQ hL h0) (fc0 (gi25 hQ hL h0) (fc0 (gi26 hQ hL h0) (fc0 (gi27 hQ hL h0) (fc0 (gi28 hQ hL h0) (fc0 (gi29 hQ hL h0) (fc0 (gi30 hQ hL h0) (fc0 (gi31 hQ hL h0) (fc0 (gi32 hQ hL h0) (fc0 (gi33 hQ hL h0) (fc0 (gi34 hQ hL h0) (fc0 (gi35 hQ hL h0) (fc0 (gi36 hQ hL h0) (fc0 (gi37 hQ hL h0) (fc0 (gi38 hQ hL h0) (fc0 (gi39 hQ hL h0) (fc0 (gi40 hQ hL h0) (fc0 (gi41 hQ hL h0) (fc0 (gi42 hQ hL h0) (fc0 (gi43 hQ hL h0) (fc0 (gi44 hQ hL h0) (fc0 (gi45 hQ hL h0) (fc0 (gi46 hQ hL h0) (fc0 (gi47 hQ hL h0) (fc0 (gi48 hQ hL h0) (fc0 (gi49 hQ hL h0) (fc0 (gi50 hQ hL h0) (fc0 (gi51 hQ hL h0) (fc0 (gi52 hQ hL h0) (fc0 (gi53 hQ hL h0) (fc0 (gi54 hQ hL h0) (fc0 (gi55 hQ hL h0) (fc0 (gi56 hQ hL h0) (fc0 (gi57 hQ hL h0) (fc0 (gi58 hQ hL h0) (fc0 (gi59 hQ hL h0) (fc0 (gi60 hQ hL h0) (fc0 (gi61 hQ hL h0) (fc0 (gi62 hQ hL h0) (fc0 (gi63 hQ hL h0) (fc0 (gi64 hQ hL h0) (fc0 (gi65 hQ hL h0) fn0))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end PEqualNP.Outside.L_meta_136358
