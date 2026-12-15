/- Apache-2.0. See LICENSE and CREDITS.md.
Search adapted from Sheep12358, https://github.com/open-goat/pequalnp-proofs/pull/178038.
Local instance and certificates for 136358. Imports simplified for the replay. -/
import Engine
namespace PEqualNP.Outside.L_meta_136358
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
lemma r147 : Imp [] 147 9 :=
  okR_imp topC_ok (x := (147, 9)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r131091 : Imp [] 131091 9 :=
  okR_imp topC_ok (x := (131091, 9)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r23 : Imp [] 23 8 :=
  okR_imp topC_ok (x := (23, 8)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r27 : Imp [] 27 8 :=
  okR_imp topC_ok (x := (27, 8)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r51 : Imp [] 51 8 :=
  okR_imp topC_ok (x := (51, 8)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r83 : Imp [] 83 8 :=
  okR_imp topC_ok (x := (83, 8)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r275 : Imp [] 275 8 :=
  okR_imp topC_ok (x := (275, 8)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r531 : Imp [] 531 5 :=
  okR_imp topC_ok (x := (531, 5)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r4115 : Imp [] 4115 5 :=
  okR_imp topC_ok (x := (4115, 5)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r8211 : Imp [] 8211 5 :=
  okR_imp topC_ok (x := (8211, 5)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r32787 : Imp [] 32787 5 :=
  okR_imp topC_ok (x := (32787, 5)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r65555 : Imp [] 65555 5 :=
  okR_imp topC_ok (x := (65555, 5)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r262163 : Imp [] 262163 5 :=
  okR_imp topC_ok (x := (262163, 5)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r524307 : Imp [] 524307 4 :=
  okR_imp topC_ok (x := (524307, 4)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r19 : Imp [] 19 11 :=
  okR_imp topC_ok (x := (19, 11)) (Q := [(147, 9), (131091, 9), (23, 8), (27, 8), (51, 8), (83, 8), (275, 8), (531, 5), (4115, 5), (8211, 5), (32787, 5), (65555, 5), (262163, 5), (524307, 4)]) (Or.inl rfl) (by decide +kernel) (fc0 r147 (fc0 r131091 (fc0 r23 (fc0 r27 (fc0 r51 (fc0 r83 (fc0 r275 (fc0 r531 (fc0 r4115 (fc0 r8211 (fc0 r32787 (fc0 r65555 (fc0 r262163 (fc0 r524307 fn0))))))))))))))
lemma r163 : Imp [] 163 9 :=
  okR_imp topC_ok (x := (163, 9)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r131107 : Imp [] 131107 9 :=
  okR_imp topC_ok (x := (131107, 9)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r47 : Imp [] 47 7 :=
  okR_imp topC_ok (x := (47, 7)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r167 : Imp [] 167 6 :=
  okR_imp topC_ok (x := (167, 6)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r131111 : Imp [] 131111 6 :=
  okR_imp topC_ok (x := (131111, 6)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r39 : Imp [] 39 8 :=
  okR_imp topC_ok (x := (39, 8)) (Q := [(47, 7), (167, 6), (131111, 6)]) (Or.inl rfl) (by decide +kernel) (fc0 r47 (fc0 r167 (fc0 r131111 fn0)))
lemma r35 : Imp [] 35 11 :=
  okR_imp topC_ok (x := (35, 11)) (Q := [(163, 9), (131107, 9), (39, 8)]) (Or.inl rfl) (by decide +kernel) (fc0 r163 (fc0 r131107 (fc0 r39 fn0)))
lemma r67 : Imp [] 67 11 :=
  okR_imp topC_ok (x := (67, 11)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r7 : Imp [] 7 10 :=
  okR_imp topC_ok (x := (7, 10)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r11 : Imp [] 11 10 :=
  okR_imp topC_ok (x := (11, 10)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r131 : Imp [] 131 10 :=
  okR_imp topC_ok (x := (131, 10)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r131075 : Imp [] 131075 10 :=
  okR_imp topC_ok (x := (131075, 10)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r259 : Imp [] 259 9 :=
  okR_imp topC_ok (x := (259, 9)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r16387 : Imp [] 16387 8 :=
  okR_imp topC_ok (x := (16387, 8)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r515 : Imp [] 515 7 :=
  okR_imp topC_ok (x := (515, 7)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r4099 : Imp [] 4099 7 :=
  okR_imp topC_ok (x := (4099, 7)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r8195 : Imp [] 8195 7 :=
  okR_imp topC_ok (x := (8195, 7)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r32771 : Imp [] 32771 6 :=
  okR_imp topC_ok (x := (32771, 6)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r65539 : Imp [] 65539 6 :=
  okR_imp topC_ok (x := (65539, 6)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r262147 : Imp [] 262147 6 :=
  okR_imp topC_ok (x := (262147, 6)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r524291 : Imp [] 524291 6 :=
  okR_imp topC_ok (x := (524291, 6)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r3 : Imp [] 3 13 :=
  okR_imp topC_ok (x := (3, 13)) (Q := [(19, 11), (35, 11), (67, 11), (7, 10), (11, 10), (131, 10), (131075, 10), (259, 9), (16387, 8), (515, 7), (4099, 7), (8195, 7), (32771, 6), (65539, 6), (262147, 6), (524291, 6)]) (Or.inl rfl) (by decide +kernel) (fc0 r19 (fc0 r35 (fc0 r67 (fc0 r7 (fc0 r11 (fc0 r131 (fc0 r131075 (fc0 r259 (fc0 r16387 (fc0 r515 (fc0 r4099 (fc0 r8195 (fc0 r32771 (fc0 r65539 (fc0 r262147 (fc0 r524291 fn0))))))))))))))))
lemma r145 : Imp [] 145 10 :=
  okR_imp topC_ok (x := (145, 10)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r131121 : Imp [] 131121 9 :=
  okR_imp topC_ok (x := (131121, 9)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r131095 : Imp [] 131095 6 :=
  okR_imp topC_ok (x := (131095, 6)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r131101 : Imp [] 131101 6 :=
  okR_imp topC_ok (x := (131101, 6)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r131125 : Imp [] 131125 6 :=
  okR_imp topC_ok (x := (131125, 6)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r131093 : Imp [] 131093 7 :=
  okR_imp topC_ok (x := (131093, 7)) (Q := [(131095, 6), (131101, 6), (131125, 6)]) (Or.inl rfl) (by decide +kernel) (fc0 r131095 (fc0 r131101 (fc0 r131125 fn0)))
lemma r131089 : Imp [] 131089 10 :=
  okR_imp topC_ok (x := (131089, 10)) (Q := [(131091, 9), (131121, 9), (131093, 7)]) (Or.inl rfl) (by decide +kernel) (fc0 r131091 (fc0 r131121 (fc0 r131093 fn0)))
lemma r17 : Imp [] 17 12 :=
  okR_imp topC_ok (x := (17, 12)) (Q := [(19, 11), (145, 10), (131089, 10)]) (Or.inl rfl) (by decide +kernel) (fc0 r19 (fc0 r145 (fc0 r131089 fn0)))
lemma r161 : Imp [] 161 10 :=
  okR_imp topC_ok (x := (161, 10)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r131105 : Imp [] 131105 10 :=
  okR_imp topC_ok (x := (131105, 10)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r33 : Imp [] 33 12 :=
  okR_imp topC_ok (x := (33, 12)) (Q := [(35, 11), (161, 10), (131105, 10)]) (Or.inl rfl) (by decide +kernel) (fc0 r35 (fc0 r161 (fc0 r131105 fn0)))
lemma r1 : Imp [] 1 14 :=
  okR_imp topC_ok (x := (1, 14)) (Q := [(3, 13), (17, 12), (33, 12)]) (Or.inl rfl) (by decide +kernel) (fc0 r3 (fc0 r17 (fc0 r33 fn0)))
lemma r50 : Imp [] 50 10 :=
  okR_imp topC_ok (x := (50, 10)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r1042 : Imp [] 1042 10 :=
  okR_imp topC_ok (x := (1042, 10)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r18 : Imp [] 18 12 :=
  okR_imp topC_ok (x := (18, 12)) (Q := [(19, 11), (50, 10), (1042, 10)]) (Or.inl rfl) (by decide +kernel) (fc0 r19 (fc0 r50 (fc0 r1042 fn0)))
lemma r98 : Imp [] 98 10 :=
  okR_imp topC_ok (x := (98, 10)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r34 : Imp [] 34 12 :=
  okR_imp topC_ok (x := (34, 12)) (Q := [(35, 11), (50, 10), (98, 10)]) (Or.inl rfl) (by decide +kernel) (fc0 r35 (fc0 r50 (fc0 r98 fn0)))
lemma r2 : Imp [] 2 14 :=
  okR_imp topC_ok (x := (2, 14)) (Q := [(3, 13), (18, 12), (34, 12)]) (Or.inl rfl) (by decide +kernel) (fc0 r3 (fc0 r18 (fc0 r34 fn0)))
lemma r31 : Imp [] 31 7 :=
  okR_imp topC_ok (x := (31, 7)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r157 : Imp [] 157 6 :=
  okR_imp topC_ok (x := (157, 6)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r29 : Imp [] 29 8 :=
  okR_imp topC_ok (x := (29, 8)) (Q := [(31, 7), (157, 6), (131101, 6)]) (Or.inl rfl) (by decide +kernel) (fc0 r31 (fc0 r157 (fc0 r131101 fn0)))
lemma r62 : Imp [] 62 6 :=
  okR_imp topC_ok (x := (62, 6)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r1054 : Imp [] 1054 6 :=
  okR_imp topC_ok (x := (1054, 6)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r30 : Imp [] 30 8 :=
  okR_imp topC_ok (x := (30, 8)) (Q := [(31, 7), (62, 6), (1054, 6)]) (Or.inl rfl) (by decide +kernel) (fc0 r31 (fc0 r62 (fc0 r1054 fn0)))
lemma r60 : Imp [] 60 8 :=
  okR_imp topC_ok (x := (60, 8)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r28 : Imp [] 28 11 :=
  okR_imp topC_ok (x := (28, 11)) (Q := [(29, 8), (30, 8), (60, 8)]) (Or.inl rfl) (by decide +kernel) (fc0 r29 (fc0 r30 (fc0 r60 fn0)))
lemma r173 : Imp [] 173 6 :=
  okR_imp topC_ok (x := (173, 6)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r131117 : Imp [] 131117 6 :=
  okR_imp topC_ok (x := (131117, 6)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r45 : Imp [] 45 8 :=
  okR_imp topC_ok (x := (45, 8)) (Q := [(47, 7), (173, 6), (131117, 6)]) (Or.inl rfl) (by decide +kernel) (fc0 r47 (fc0 r173 (fc0 r131117 fn0)))
lemma r46 : Imp [] 46 8 :=
  okR_imp topC_ok (x := (46, 8)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r108 : Imp [] 108 8 :=
  okR_imp topC_ok (x := (108, 8)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r172 : Imp [] 172 8 :=
  okR_imp topC_ok (x := (172, 8)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r300 : Imp [] 300 7 :=
  okR_imp topC_ok (x := (300, 7)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r556 : Imp [] 556 7 :=
  okR_imp topC_ok (x := (556, 7)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r1070 : Imp [] 1070 6 :=
  okR_imp topC_ok (x := (1070, 6)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r1084 : Imp [] 1084 6 :=
  okR_imp topC_ok (x := (1084, 6)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r1196 : Imp [] 1196 6 :=
  okR_imp topC_ok (x := (1196, 6)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r1068 : Imp [] 1068 7 :=
  okR_imp topC_ok (x := (1068, 7)) (Q := [(1070, 6), (1084, 6), (1196, 6)]) (Or.inl rfl) (by decide +kernel) (fc0 r1070 (fc0 r1084 (fc0 r1196 fn0)))
lemma r44 : Imp [] 44 11 :=
  okR_imp topC_ok (x := (44, 11)) (Q := [(45, 8), (46, 8), (60, 8), (108, 8), (172, 8), (300, 7), (556, 7), (1068, 7)]) (Or.inl rfl) (by decide +kernel) (fc0 r45 (fc0 r46 (fc0 r60 (fc0 r108 (fc0 r172 (fc0 r300 (fc0 r556 (fc0 r1068 fn0))))))))
lemma r77 : Imp [] 77 8 :=
  okR_imp topC_ok (x := (77, 8)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r78 : Imp [] 78 8 :=
  okR_imp topC_ok (x := (78, 8)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r92 : Imp [] 92 8 :=
  okR_imp topC_ok (x := (92, 8)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r332 : Imp [] 332 8 :=
  okR_imp topC_ok (x := (332, 8)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r204 : Imp [] 204 7 :=
  okR_imp topC_ok (x := (204, 7)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r588 : Imp [] 588 7 :=
  okR_imp topC_ok (x := (588, 7)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r1100 : Imp [] 1100 6 :=
  okR_imp topC_ok (x := (1100, 6)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r2124 : Imp [] 2124 6 :=
  okR_imp topC_ok (x := (2124, 6)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r16460 : Imp [] 16460 6 :=
  okR_imp topC_ok (x := (16460, 6)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r262220 : Imp [] 262220 6 :=
  okR_imp topC_ok (x := (262220, 6)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r32844 : Imp [] 32844 5 :=
  okR_imp topC_ok (x := (32844, 5)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r131148 : Imp [] 131148 5 :=
  okR_imp topC_ok (x := (131148, 5)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r524364 : Imp [] 524364 5 :=
  okR_imp topC_ok (x := (524364, 5)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r76 : Imp [] 76 11 :=
  okR_imp topC_ok (x := (76, 11)) (Q := [(77, 8), (78, 8), (92, 8), (108, 8), (332, 8), (204, 7), (588, 7), (1100, 6), (2124, 6), (16460, 6), (262220, 6), (32844, 5), (131148, 5), (524364, 5)]) (Or.inl rfl) (by decide +kernel) (fc0 r77 (fc0 r78 (fc0 r92 (fc0 r108 (fc0 r332 (fc0 r204 (fc0 r588 (fc0 r1100 (fc0 r2124 (fc0 r16460 (fc0 r262220 (fc0 r32844 (fc0 r131148 (fc0 r524364 fn0))))))))))))))
lemma r13 : Imp [] 13 10 :=
  okR_imp topC_ok (x := (13, 10)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r14 : Imp [] 14 10 :=
  okR_imp topC_ok (x := (14, 10)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r140 : Imp [] 140 9 :=
  okR_imp topC_ok (x := (140, 9)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r268 : Imp [] 268 9 :=
  okR_imp topC_ok (x := (268, 9)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r524 : Imp [] 524 8 :=
  okR_imp topC_ok (x := (524, 8)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r12 : Imp [] 12 13 :=
  okR_imp topC_ok (x := (12, 13)) (Q := [(28, 11), (44, 11), (76, 11), (13, 10), (14, 10), (140, 9), (268, 9), (524, 8)]) (Or.inl rfl) (by decide +kernel) (fc0 r28 (fc0 r44 (fc0 r76 (fc0 r13 (fc0 r14 (fc0 r140 (fc0 r268 (fc0 r524 fn0))))))))
lemma r21 : Imp [] 21 9 :=
  okR_imp topC_ok (x := (21, 9)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r22 : Imp [] 22 9 :=
  okR_imp topC_ok (x := (22, 9)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r20 : Imp [] 20 12 :=
  okR_imp topC_ok (x := (20, 12)) (Q := [(28, 11), (21, 9), (22, 9)]) (Or.inl rfl) (by decide +kernel) (fc0 r28 (fc0 r21 (fc0 r22 fn0)))
lemma r37 : Imp [] 37 9 :=
  okR_imp topC_ok (x := (37, 9)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r38 : Imp [] 38 9 :=
  okR_imp topC_ok (x := (38, 9)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r36 : Imp [] 36 12 :=
  okR_imp topC_ok (x := (36, 12)) (Q := [(44, 11), (37, 9), (38, 9)]) (Or.inl rfl) (by decide +kernel) (fc0 r44 (fc0 r37 (fc0 r38 fn0)))
lemma r4 : Imp [] 4 14 :=
  okR_imp topC_ok (x := (4, 14)) (Q := [(12, 13), (20, 12), (36, 12)]) (Or.inl rfl) (by decide +kernel) (fc0 r12 (fc0 r20 (fc0 r36 fn0)))
lemma r25 : Imp [] 25 9 :=
  okR_imp topC_ok (x := (25, 9)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r26 : Imp [] 26 9 :=
  okR_imp topC_ok (x := (26, 9)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r24 : Imp [] 24 12 :=
  okR_imp topC_ok (x := (24, 12)) (Q := [(28, 11), (25, 9), (26, 9)]) (Or.inl rfl) (by decide +kernel) (fc0 r28 (fc0 r25 (fc0 r26 fn0)))
lemma r41 : Imp [] 41 9 :=
  okR_imp topC_ok (x := (41, 9)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r42 : Imp [] 42 9 :=
  okR_imp topC_ok (x := (42, 9)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r40 : Imp [] 40 12 :=
  okR_imp topC_ok (x := (40, 12)) (Q := [(44, 11), (41, 9), (42, 9)]) (Or.inl rfl) (by decide +kernel) (fc0 r44 (fc0 r41 (fc0 r42 fn0)))
lemma r8 : Imp [] 8 14 :=
  okR_imp topC_ok (x := (8, 14)) (Q := [(12, 13), (24, 12), (40, 12)]) (Or.inl rfl) (by decide +kernel) (fc0 r12 (fc0 r24 (fc0 r40 fn0)))
lemma r177 : Imp [] 177 9 :=
  okR_imp topC_ok (x := (177, 9)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r1200 : Imp [] 1200 9 :=
  okR_imp topC_ok (x := (1200, 9)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r178 : Imp [] 178 8 :=
  okR_imp topC_ok (x := (178, 8)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r180 : Imp [] 180 8 :=
  okR_imp topC_ok (x := (180, 8)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r184 : Imp [] 184 8 :=
  okR_imp topC_ok (x := (184, 8)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r240 : Imp [] 240 8 :=
  okR_imp topC_ok (x := (240, 8)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r432 : Imp [] 432 8 :=
  okR_imp topC_ok (x := (432, 8)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r688 : Imp [] 688 5 :=
  okR_imp topC_ok (x := (688, 5)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r2224 : Imp [] 2224 5 :=
  okR_imp topC_ok (x := (2224, 5)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r4272 : Imp [] 4272 5 :=
  okR_imp topC_ok (x := (4272, 5)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r8368 : Imp [] 8368 5 :=
  okR_imp topC_ok (x := (8368, 5)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r65712 : Imp [] 65712 5 :=
  okR_imp topC_ok (x := (65712, 5)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r262320 : Imp [] 262320 5 :=
  okR_imp topC_ok (x := (262320, 5)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r524464 : Imp [] 524464 4 :=
  okR_imp topC_ok (x := (524464, 4)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r176 : Imp [] 176 11 :=
  okR_imp topC_ok (x := (176, 11)) (Q := [(177, 9), (1200, 9), (178, 8), (180, 8), (184, 8), (240, 8), (432, 8), (688, 5), (2224, 5), (4272, 5), (8368, 5), (65712, 5), (262320, 5), (524464, 4)]) (Or.inl rfl) (by decide +kernel) (fc0 r177 (fc0 r1200 (fc0 r178 (fc0 r180 (fc0 r184 (fc0 r240 (fc0 r432 (fc0 r688 (fc0 r2224 (fc0 r4272 (fc0 r8368 (fc0 r65712 (fc0 r262320 (fc0 r524464 fn0))))))))))))))
lemma r1168 : Imp [] 1168 10 :=
  okR_imp topC_ok (x := (1168, 10)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r144 : Imp [] 144 12 :=
  okR_imp topC_ok (x := (144, 12)) (Q := [(176, 11), (145, 10), (1168, 10)]) (Or.inl rfl) (by decide +kernel) (fc0 r176 (fc0 r145 (fc0 r1168 fn0)))
lemma r224 : Imp [] 224 10 :=
  okR_imp topC_ok (x := (224, 10)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r160 : Imp [] 160 12 :=
  okR_imp topC_ok (x := (160, 12)) (Q := [(176, 11), (161, 10), (224, 10)]) (Or.inl rfl) (by decide +kernel) (fc0 r176 (fc0 r161 (fc0 r224 fn0)))
lemma r129 : Imp [] 129 11 :=
  okR_imp topC_ok (x := (129, 11)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r128 : Imp [] 128 13 :=
  okR_imp topC_ok (x := (128, 13)) (Q := [(144, 12), (160, 12), (129, 11)]) (Or.inl rfl) (by decide +kernel) (fc0 r144 (fc0 r160 (fc0 r129 fn0)))
lemma r337 : Imp [] 337 8 :=
  okR_imp topC_ok (x := (337, 8)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r338 : Imp [] 338 8 :=
  okR_imp topC_ok (x := (338, 8)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r340 : Imp [] 340 8 :=
  okR_imp topC_ok (x := (340, 8)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r336 : Imp [] 336 11 :=
  okR_imp topC_ok (x := (336, 11)) (Q := [(337, 8), (338, 8), (340, 8)]) (Or.inl rfl) (by decide +kernel) (fc0 r337 (fc0 r338 (fc0 r340 fn0)))
lemma r273 : Imp [] 273 9 :=
  okR_imp topC_ok (x := (273, 9)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r274 : Imp [] 274 9 :=
  okR_imp topC_ok (x := (274, 9)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r272 : Imp [] 272 12 :=
  okR_imp topC_ok (x := (272, 12)) (Q := [(336, 11), (273, 9), (274, 9)]) (Or.inl rfl) (by decide +kernel) (fc0 r336 (fc0 r273 (fc0 r274 fn0)))
lemma r352 : Imp [] 352 10 :=
  okR_imp topC_ok (x := (352, 10)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r321 : Imp [] 321 9 :=
  okR_imp topC_ok (x := (321, 9)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r320 : Imp [] 320 12 :=
  okR_imp topC_ok (x := (320, 12)) (Q := [(336, 11), (352, 10), (321, 9)]) (Or.inl rfl) (by decide +kernel) (fc0 r336 (fc0 r352 (fc0 r321 fn0)))
lemma r288 : Imp [] 288 11 :=
  okR_imp topC_ok (x := (288, 11)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r256 : Imp [] 256 13 :=
  okR_imp topC_ok (x := (256, 13)) (Q := [(272, 12), (320, 12), (288, 11)]) (Or.inl rfl) (by decide +kernel) (fc0 r272 (fc0 r320 (fc0 r288 fn0)))
lemma r1026 : Imp [] 1026 11 :=
  okR_imp topC_ok (x := (1026, 11)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r1040 : Imp [] 1040 11 :=
  okR_imp topC_ok (x := (1040, 11)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r1056 : Imp [] 1056 11 :=
  okR_imp topC_ok (x := (1056, 11)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r1024 : Imp [] 1024 12 :=
  okR_imp topC_ok (x := (1024, 12)) (Q := [(1026, 11), (1040, 11), (1056, 11)]) (Or.inl rfl) (by decide +kernel) (fc0 r1026 (fc0 r1040 (fc0 r1056 fn0)))
lemma r131073 : Imp [] 131073 11 :=
  okR_imp topC_ok (x := (131073, 11)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r131074 : Imp [] 131074 11 :=
  okR_imp topC_ok (x := (131074, 11)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r131088 : Imp [] 131088 11 :=
  okR_imp topC_ok (x := (131088, 11)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r131072 : Imp [] 131072 12 :=
  okR_imp topC_ok (x := (131072, 12)) (Q := [(131073, 11), (131074, 11), (131088, 11)]) (Or.inl rfl) (by decide +kernel) (fc0 r131073 (fc0 r131074 (fc0 r131088 fn0)))
lemma r16384 : Imp [] 16384 11 :=
  okR_imp topC_ok (x := (16384, 11)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r48 : Imp [] 48 12 :=
  okR_imp topC_ok (x := (48, 12)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r81 : Imp [] 81 9 :=
  okR_imp topC_ok (x := (81, 9)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r82 : Imp [] 82 9 :=
  okR_imp topC_ok (x := (82, 9)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r80 : Imp [] 80 12 :=
  okR_imp topC_ok (x := (80, 12)) (Q := [(336, 11), (81, 9), (82, 9)]) (Or.inl rfl) (by decide +kernel) (fc0 r336 (fc0 r81 (fc0 r82 fn0)))
lemma r528 : Imp [] 528 8 :=
  okR_imp topC_ok (x := (528, 8)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r4112 : Imp [] 4112 8 :=
  okR_imp topC_ok (x := (4112, 8)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r8208 : Imp [] 8208 8 :=
  okR_imp topC_ok (x := (8208, 8)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r65552 : Imp [] 65552 8 :=
  okR_imp topC_ok (x := (65552, 8)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r262160 : Imp [] 262160 8 :=
  okR_imp topC_ok (x := (262160, 8)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r2064 : Imp [] 2064 7 :=
  okR_imp topC_ok (x := (2064, 7)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r69 : Imp [] 69 9 :=
  okR_imp topC_ok (x := (69, 9)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r73 : Imp [] 73 9 :=
  okR_imp topC_ok (x := (73, 9)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r65 : Imp [] 65 12 :=
  okR_imp topC_ok (x := (65, 12)) (Q := [(67, 11), (69, 9), (73, 9)]) (Or.inl rfl) (by decide +kernel) (fc0 r67 (fc0 r69 (fc0 r73 fn0)))
lemma r70 : Imp [] 70 9 :=
  okR_imp topC_ok (x := (70, 9)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r66 : Imp [] 66 12 :=
  okR_imp topC_ok (x := (66, 12)) (Q := [(67, 11), (98, 10), (70, 9)]) (Or.inl rfl) (by decide +kernel) (fc0 r67 (fc0 r98 (fc0 r70 fn0)))
lemma r68 : Imp [] 68 12 :=
  okR_imp topC_ok (x := (68, 12)) (Q := [(76, 11), (69, 9), (70, 9)]) (Or.inl rfl) (by decide +kernel) (fc0 r76 (fc0 r69 (fc0 r70 fn0)))
lemma r74 : Imp [] 74 9 :=
  okR_imp topC_ok (x := (74, 9)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r72 : Imp [] 72 12 :=
  okR_imp topC_ok (x := (72, 12)) (Q := [(76, 11), (73, 9), (74, 9)]) (Or.inl rfl) (by decide +kernel) (fc0 r76 (fc0 r73 (fc0 r74 fn0)))
lemma r96 : Imp [] 96 12 :=
  okR_imp topC_ok (x := (96, 12)) (Q := [(98, 10), (224, 10), (352, 10)]) (Or.inl rfl) (by decide +kernel) (fc0 r98 (fc0 r224 (fc0 r352 fn0)))
lemma r192 : Imp [] 192 11 :=
  okR_imp topC_ok (x := (192, 11)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r1088 : Imp [] 1088 10 :=
  okR_imp topC_ok (x := (1088, 10)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r16448 : Imp [] 16448 10 :=
  okR_imp topC_ok (x := (16448, 10)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r576 : Imp [] 576 9 :=
  okR_imp topC_ok (x := (576, 9)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r4160 : Imp [] 4160 9 :=
  okR_imp topC_ok (x := (4160, 9)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r8256 : Imp [] 8256 9 :=
  okR_imp topC_ok (x := (8256, 9)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r131136 : Imp [] 131136 9 :=
  okR_imp topC_ok (x := (131136, 9)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r2112 : Imp [] 2112 8 :=
  okR_imp topC_ok (x := (2112, 8)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
lemma r262208 : Imp [] 262208 8 :=
  okR_imp topC_ok (x := (262208, 8)) (Q := []) (Or.inl rfl) (by decide +kernel) fn0
def qr16 : List (ℕ × ℕ) := [(17, 12), (18, 12), (20, 12), (24, 12), (48, 12), (80, 12), (144, 12), (272, 12), (1040, 11), (131088, 11), (528, 8), (4112, 8), (8208, 8), (65552, 8), (262160, 8), (2064, 7)]
def mr16 : MsT := [(1, [(25717287342749007740639322999675319247593429890243983212285953, 1), (51434574685498015481278645999350638495186859780487966424571906, 0), (102869149370996030962557291998701276990373719560975932849143812, 0), (205738298741992061925114583997402553980747439121951865698287624, 0), (411476597483984123850229167994805107961494878243903731396575248, 0), (822953194967968247700458335989610215922989756487807462793150496, 0), (1645906389935936495400916671979220431845979512975614925586300992, 0), (3291812779871872990801833343958440863691959025951229851172601984, 0), (6583625559743745981603666687916881727383918051902459702345203968, 0), (13167251119487491963207333375833763454767836103804919404690407936, 0), (6429321835687251935159830749918829811898357472560995803071488, 0), (12858643671374503870319661499837659623796714945121991606142976, 0)]), (0, [(25717287342749007740639322999675319247593429890243983212285953, 1), (51434574685498015481278645999350638495186859780487966424571906, 0), (102869149370996030962557291998701276990373719560975932849143812, 0), (205738298741992061925114583997402553980747439121951865698287624, 0), (411476597483984123850229167994805107961494878243903731396575248, 0), (822953194967968247700458335989610215922989756487807462793150496, 0), (1645906389935936495400916671979220431845979512975614925586300992, 0), (3291812779871872990801833343958440863691959025951229851172601984, 0), (6583625559743745981603666687916881727383918051902459702345203968, 0), (13167251119487491963207333375833763454767836103804919404690407936, 0), (6429321835687251935159830749918829811898357472560995803071488, 0), (12858643671374503870319661499837659623796714945121991606142976, 0)])]
def tr16 : List (List ℕ) := [[4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14], [3], [2]]
theorem tc16_0 : chkT topC [] qr16 (1, 0) 16 14 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] FF 1 = false := by decide +kernel
theorem tc16_1 : chkT topC [] qr16 (1, 0) 16 14 [3] FF 1 = false := by decide +kernel
theorem tc16_2 : chkT topC [] qr16 (1, 0) 16 14 [2] FF 1 = false := by decide +kernel
theorem mc16_1_0 : chkG topC [] qr16 (1, 0) 16 14 1 25717287342749007740639322999675319247593429890243983212285953 1 = false := by decide +kernel
theorem mc16_1_1 : chkG topC [] qr16 (1, 0) 16 14 1 51434574685498015481278645999350638495186859780487966424571906 0 = false := by decide +kernel
theorem mc16_1_2 : chkG topC [] qr16 (1, 0) 16 14 1 102869149370996030962557291998701276990373719560975932849143812 0 = false := by decide +kernel
theorem mc16_1_3 : chkG topC [] qr16 (1, 0) 16 14 1 205738298741992061925114583997402553980747439121951865698287624 0 = false := by decide +kernel
theorem mc16_1_4 : chkG topC [] qr16 (1, 0) 16 14 1 411476597483984123850229167994805107961494878243903731396575248 0 = false := by decide +kernel
theorem mc16_1_5 : chkG topC [] qr16 (1, 0) 16 14 1 822953194967968247700458335989610215922989756487807462793150496 0 = false := by decide +kernel
theorem mc16_1_6 : chkG topC [] qr16 (1, 0) 16 14 1 1645906389935936495400916671979220431845979512975614925586300992 0 = false := by decide +kernel
theorem mc16_1_7 : chkG topC [] qr16 (1, 0) 16 14 1 3291812779871872990801833343958440863691959025951229851172601984 0 = false := by decide +kernel
theorem mc16_1_8 : chkG topC [] qr16 (1, 0) 16 14 1 6583625559743745981603666687916881727383918051902459702345203968 0 = false := by decide +kernel
theorem mc16_1_9 : chkG topC [] qr16 (1, 0) 16 14 1 13167251119487491963207333375833763454767836103804919404690407936 0 = false := by decide +kernel
theorem mc16_1_10 : chkG topC [] qr16 (1, 0) 16 14 1 6429321835687251935159830749918829811898357472560995803071488 0 = false := by decide +kernel
theorem mc16_1_11 : chkG topC [] qr16 (1, 0) 16 14 1 12858643671374503870319661499837659623796714945121991606142976 0 = false := by decide +kernel
theorem mc16_0_0 : chkG topC [] qr16 (1, 0) 16 14 0 25717287342749007740639322999675319247593429890243983212285953 1 = false := by decide +kernel
theorem mc16_0_1 : chkG topC [] qr16 (1, 0) 16 14 0 51434574685498015481278645999350638495186859780487966424571906 0 = false := by decide +kernel
theorem mc16_0_2 : chkG topC [] qr16 (1, 0) 16 14 0 102869149370996030962557291998701276990373719560975932849143812 0 = false := by decide +kernel
theorem mc16_0_3 : chkG topC [] qr16 (1, 0) 16 14 0 205738298741992061925114583997402553980747439121951865698287624 0 = false := by decide +kernel
theorem mc16_0_4 : chkG topC [] qr16 (1, 0) 16 14 0 411476597483984123850229167994805107961494878243903731396575248 0 = false := by decide +kernel
theorem mc16_0_5 : chkG topC [] qr16 (1, 0) 16 14 0 822953194967968247700458335989610215922989756487807462793150496 0 = false := by decide +kernel
theorem mc16_0_6 : chkG topC [] qr16 (1, 0) 16 14 0 1645906389935936495400916671979220431845979512975614925586300992 0 = false := by decide +kernel
theorem mc16_0_7 : chkG topC [] qr16 (1, 0) 16 14 0 3291812779871872990801833343958440863691959025951229851172601984 0 = false := by decide +kernel
theorem mc16_0_8 : chkG topC [] qr16 (1, 0) 16 14 0 6583625559743745981603666687916881727383918051902459702345203968 0 = false := by decide +kernel
theorem mc16_0_9 : chkG topC [] qr16 (1, 0) 16 14 0 13167251119487491963207333375833763454767836103804919404690407936 0 = false := by decide +kernel
theorem mc16_0_10 : chkG topC [] qr16 (1, 0) 16 14 0 6429321835687251935159830749918829811898357472560995803071488 0 = false := by decide +kernel
theorem mc16_0_11 : chkG topC [] qr16 (1, 0) 16 14 0 12858643671374503870319661499837659623796714945121991606142976 0 = false := by decide +kernel
lemma r16 : Imp [] 16 15 :=
  (rowS (Q := qr16) (Z := 16) (L := 15) (Ms := mr16) (tt := tr16)
    (fc0 r17 (fc0 r18 (fc0 r20 (fc0 r24 (fc0 r48 (fc0 r80 (fc0 r144 (fc0 r272 (fc0 r1040 (fc0 r131088 (fc0 r528 (fc0 r4112 (fc0 r8208 (fc0 r65552 (fc0 r262160 (fc0 r2064 fn0)))))))))))))))) (by decide +kernel) (fc0 tc16_0 (fc0 tc16_1 (fc0 tc16_2 fn0))) (fc0 (fc0 mc16_1_0 (fc0 mc16_1_1 (fc0 mc16_1_2 (fc0 mc16_1_3 (fc0 mc16_1_4 (fc0 mc16_1_5 (fc0 mc16_1_6 (fc0 mc16_1_7 (fc0 mc16_1_8 (fc0 mc16_1_9 (fc0 mc16_1_10 (fc0 mc16_1_11 fn0)))))))))))) (fc0 (fc0 mc16_0_0 (fc0 mc16_0_1 (fc0 mc16_0_2 (fc0 mc16_0_3 (fc0 mc16_0_4 (fc0 mc16_0_5 (fc0 mc16_0_6 (fc0 mc16_0_7 (fc0 mc16_0_8 (fc0 mc16_0_9 (fc0 mc16_0_10 (fc0 mc16_0_11 fn0)))))))))))) fn0))) (16,15) (List.mem_singleton.2 rfl)
def qr64 : List (ℕ × ℕ) := [(65, 12), (66, 12), (68, 12), (72, 12), (80, 12), (96, 12), (320, 12), (192, 11), (1088, 10), (16448, 10), (576, 9), (4160, 9), (8256, 9), (131136, 9), (2112, 8), (262208, 8)]
def mr64 : MsT := [(1, [(25717287342749007740639322999675319247593429890243983212285953, 1), (51434574685498015481278645999350638495186859780487966424571906, 0), (102869149370996030962557291998701276990373719560975932849143812, 0), (205738298741992061925114583997402553980747439121951865698287624, 0), (411476597483984123850229167994805107961494878243903731396575248, 0), (822953194967968247700458335989610215922989756487807462793150496, 0), (1645906389935936495400916671979220431845979512975614925586300992, 0), (3291812779871872990801833343958440863691959025951229851172601984, 0), (6583625559743745981603666687916881727383918051902459702345203968, 0), (13167251119487491963207333375833763454767836103804919404690407936, 0), (6429321835687251935159830749918829811898357472560995803071488, 0), (12858643671374503870319661499837659623796714945121991606142976, 0)]), (0, [(25717287342749007740639322999675319247593429890243983212285953, 1), (51434574685498015481278645999350638495186859780487966424571906, 0), (102869149370996030962557291998701276990373719560975932849143812, 0), (205738298741992061925114583997402553980747439121951865698287624, 0), (411476597483984123850229167994805107961494878243903731396575248, 0), (822953194967968247700458335989610215922989756487807462793150496, 0), (1645906389935936495400916671979220431845979512975614925586300992, 0), (3291812779871872990801833343958440863691959025951229851172601984, 0), (6583625559743745981603666687916881727383918051902459702345203968, 0), (13167251119487491963207333375833763454767836103804919404690407936, 0), (6429321835687251935159830749918829811898357472560995803071488, 0), (12858643671374503870319661499837659623796714945121991606142976, 0)])]
def tr64 : List (List ℕ) := [[4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14], [3], [2]]
theorem tc64_0 : chkT topC [] qr64 (1, 0) 64 14 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] FF 1 = false := by decide +kernel
theorem tc64_1 : chkT topC [] qr64 (1, 0) 64 14 [3] FF 1 = false := by decide +kernel
theorem tc64_2 : chkT topC [] qr64 (1, 0) 64 14 [2] FF 1 = false := by decide +kernel
theorem mc64_1_0 : chkG topC [] qr64 (1, 0) 64 14 1 25717287342749007740639322999675319247593429890243983212285953 1 = false := by decide +kernel
theorem mc64_1_1 : chkG topC [] qr64 (1, 0) 64 14 1 51434574685498015481278645999350638495186859780487966424571906 0 = false := by decide +kernel
theorem mc64_1_2 : chkG topC [] qr64 (1, 0) 64 14 1 102869149370996030962557291998701276990373719560975932849143812 0 = false := by decide +kernel
theorem mc64_1_3 : chkG topC [] qr64 (1, 0) 64 14 1 205738298741992061925114583997402553980747439121951865698287624 0 = false := by decide +kernel
theorem mc64_1_4 : chkG topC [] qr64 (1, 0) 64 14 1 411476597483984123850229167994805107961494878243903731396575248 0 = false := by decide +kernel
theorem mc64_1_5 : chkG topC [] qr64 (1, 0) 64 14 1 822953194967968247700458335989610215922989756487807462793150496 0 = false := by decide +kernel
theorem mc64_1_6 : chkG topC [] qr64 (1, 0) 64 14 1 1645906389935936495400916671979220431845979512975614925586300992 0 = false := by decide +kernel
theorem mc64_1_7 : chkG topC [] qr64 (1, 0) 64 14 1 3291812779871872990801833343958440863691959025951229851172601984 0 = false := by decide +kernel
theorem mc64_1_8 : chkG topC [] qr64 (1, 0) 64 14 1 6583625559743745981603666687916881727383918051902459702345203968 0 = false := by decide +kernel
theorem mc64_1_9 : chkG topC [] qr64 (1, 0) 64 14 1 13167251119487491963207333375833763454767836103804919404690407936 0 = false := by decide +kernel
theorem mc64_1_10 : chkG topC [] qr64 (1, 0) 64 14 1 6429321835687251935159830749918829811898357472560995803071488 0 = false := by decide +kernel
theorem mc64_1_11 : chkG topC [] qr64 (1, 0) 64 14 1 12858643671374503870319661499837659623796714945121991606142976 0 = false := by decide +kernel
theorem mc64_0_0 : chkG topC [] qr64 (1, 0) 64 14 0 25717287342749007740639322999675319247593429890243983212285953 1 = false := by decide +kernel
theorem mc64_0_1 : chkG topC [] qr64 (1, 0) 64 14 0 51434574685498015481278645999350638495186859780487966424571906 0 = false := by decide +kernel
theorem mc64_0_2 : chkG topC [] qr64 (1, 0) 64 14 0 102869149370996030962557291998701276990373719560975932849143812 0 = false := by decide +kernel
theorem mc64_0_3 : chkG topC [] qr64 (1, 0) 64 14 0 205738298741992061925114583997402553980747439121951865698287624 0 = false := by decide +kernel
theorem mc64_0_4 : chkG topC [] qr64 (1, 0) 64 14 0 411476597483984123850229167994805107961494878243903731396575248 0 = false := by decide +kernel
theorem mc64_0_5 : chkG topC [] qr64 (1, 0) 64 14 0 822953194967968247700458335989610215922989756487807462793150496 0 = false := by decide +kernel
theorem mc64_0_6 : chkG topC [] qr64 (1, 0) 64 14 0 1645906389935936495400916671979220431845979512975614925586300992 0 = false := by decide +kernel
theorem mc64_0_7 : chkG topC [] qr64 (1, 0) 64 14 0 3291812779871872990801833343958440863691959025951229851172601984 0 = false := by decide +kernel
theorem mc64_0_8 : chkG topC [] qr64 (1, 0) 64 14 0 6583625559743745981603666687916881727383918051902459702345203968 0 = false := by decide +kernel
theorem mc64_0_9 : chkG topC [] qr64 (1, 0) 64 14 0 13167251119487491963207333375833763454767836103804919404690407936 0 = false := by decide +kernel
theorem mc64_0_10 : chkG topC [] qr64 (1, 0) 64 14 0 6429321835687251935159830749918829811898357472560995803071488 0 = false := by decide +kernel
theorem mc64_0_11 : chkG topC [] qr64 (1, 0) 64 14 0 12858643671374503870319661499837659623796714945121991606142976 0 = false := by decide +kernel
lemma r64 : Imp [] 64 15 :=
  (rowS (Q := qr64) (Z := 64) (L := 15) (Ms := mr64) (tt := tr64)
    (fc0 r65 (fc0 r66 (fc0 r68 (fc0 r72 (fc0 r80 (fc0 r96 (fc0 r320 (fc0 r192 (fc0 r1088 (fc0 r16448 (fc0 r576 (fc0 r4160 (fc0 r8256 (fc0 r131136 (fc0 r2112 (fc0 r262208 fn0)))))))))))))))) (by decide +kernel) (fc0 tc64_0 (fc0 tc64_1 (fc0 tc64_2 fn0))) (fc0 (fc0 mc64_1_0 (fc0 mc64_1_1 (fc0 mc64_1_2 (fc0 mc64_1_3 (fc0 mc64_1_4 (fc0 mc64_1_5 (fc0 mc64_1_6 (fc0 mc64_1_7 (fc0 mc64_1_8 (fc0 mc64_1_9 (fc0 mc64_1_10 (fc0 mc64_1_11 fn0)))))))))))) (fc0 (fc0 mc64_0_0 (fc0 mc64_0_1 (fc0 mc64_0_2 (fc0 mc64_0_3 (fc0 mc64_0_4 (fc0 mc64_0_5 (fc0 mc64_0_6 (fc0 mc64_0_7 (fc0 mc64_0_8 (fc0 mc64_0_9 (fc0 mc64_0_10 (fc0 mc64_0_11 fn0)))))))))))) fn0))) (64,15) (List.mem_singleton.2 rfl)
end PEqualNP.Outside.L_meta_136358
