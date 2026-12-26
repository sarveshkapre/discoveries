module

public import SmallSearch
public import GreedyExtension

@[expose] public section

namespace A369818

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem small_1 : greedy 1 6 = [0,1,2,3,4,5] := by
  obtain ⟨hprefix, hb⟩ := greedy_four 1 4 1 1
    (by decide) (by decide) (by decide) (by decide)
  apply greedy_five (h := 1) (A := 2) (C := 3) (D := 4) (X := 5)
    (by decide) (by decide) (by decide) (by decide) hprefix hb
  · exact checked_no_collision (h := 1) (a := 2) (c := 3) (d := 4) (x := 5)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel)
  · intro y hy hz
    omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem small_2 : greedy 2 6 = [0,1,3,7,12,20] := by
  obtain ⟨hprefix, hb⟩ := greedy_four 2 12 1 0
    (by decide) (by decide) (by decide) (by decide)
  apply greedy_five (h := 2) (A := 3) (C := 7) (D := 12) (X := 20)
    (by decide) (by decide) (by decide) (by decide) hprefix hb
  · exact checked_no_collision (h := 2) (a := 3) (c := 7) (d := 12) (x := 20)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel)
  · intro y hy hz
    exact checked_collision_block (lo := 13) (size := 7) (by decide +kernel) (by omega) (by omega)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem small_3 : greedy 3 6 = [0,1,4,13,32,71] := by
  obtain ⟨hprefix, hb⟩ := greedy_four 3 32 2 1
    (by decide) (by decide) (by decide) (by decide)
  apply greedy_five (h := 3) (A := 4) (C := 13) (D := 32) (X := 71)
    (by decide) (by decide) (by decide) (by decide) hprefix hb
  · exact checked_no_collision (h := 3) (a := 4) (c := 13) (d := 32) (x := 71)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel)
  · intro y hy hz
    exact checked_collision_block (lo := 33) (size := 38) (by decide +kernel) (by omega) (by omega)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem small_4 : greedy 4 6 = [0,1,5,21,55,153] := by
  obtain ⟨hprefix, hb⟩ := greedy_four 4 55 2 0
    (by decide) (by decide) (by decide) (by decide)
  apply greedy_five (h := 4) (A := 5) (C := 21) (D := 55) (X := 153)
    (by decide) (by decide) (by decide) (by decide) hprefix hb
  · exact checked_no_collision (h := 4) (a := 5) (c := 21) (d := 55) (x := 153)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel)
  · intro y hy hz
    by_cases hy_56 : y < 152
    · exact checked_collision_block (lo := 56) (size := 96) (by decide +kernel) (by omega) (by omega)
    exact checked_collision_block (lo := 152) (size := 1) (by decide +kernel) (by omega) (by omega)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem small_5 : greedy 5 6 = [0,1,6,31,108,366] := by
  obtain ⟨hprefix, hb⟩ := greedy_four 5 108 3 1
    (by decide) (by decide) (by decide) (by decide)
  apply greedy_five (h := 5) (A := 6) (C := 31) (D := 108) (X := 366)
    (by decide) (by decide) (by decide) (by decide) hprefix hb
  · exact checked_no_collision (h := 5) (a := 6) (c := 31) (d := 108) (x := 366)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel)
  · intro y hy hz
    by_cases hy_109 : y < 205
    · exact checked_collision_block (lo := 109) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_205 : y < 301
    · exact checked_collision_block (lo := 205) (size := 96) (by decide +kernel) (by omega) (by omega)
    exact checked_collision_block (lo := 301) (size := 65) (by decide +kernel) (by omega) (by omega)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem small_6 : greedy 6 6 = [0,1,7,43,154,668] := by
  obtain ⟨hprefix, hb⟩ := greedy_four 6 154 3 0
    (by decide) (by decide) (by decide) (by decide)
  apply greedy_five (h := 6) (A := 7) (C := 43) (D := 154) (X := 668)
    (by decide) (by decide) (by decide) (by decide) hprefix hb
  · exact checked_no_collision (h := 6) (a := 7) (c := 43) (d := 154) (x := 668)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel)
  · intro y hy hz
    by_cases hy_155 : y < 251
    · exact checked_collision_block (lo := 155) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_251 : y < 347
    · exact checked_collision_block (lo := 251) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_347 : y < 443
    · exact checked_collision_block (lo := 347) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_443 : y < 539
    · exact checked_collision_block (lo := 443) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_539 : y < 635
    · exact checked_collision_block (lo := 539) (size := 96) (by decide +kernel) (by omega) (by omega)
    exact checked_collision_block (lo := 635) (size := 33) (by decide +kernel) (by omega) (by omega)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem small_7 : greedy 7 6 = [0,1,8,57,256,1153] := by
  obtain ⟨hprefix, hb⟩ := greedy_four 7 256 4 1
    (by decide) (by decide) (by decide) (by decide)
  apply greedy_five (h := 7) (A := 8) (C := 57) (D := 256) (X := 1153)
    (by decide) (by decide) (by decide) (by decide) hprefix hb
  · exact checked_no_collision (h := 7) (a := 8) (c := 57) (d := 256) (x := 1153)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel)
  · intro y hy hz
    by_cases hy_257 : y < 353
    · exact checked_collision_block (lo := 257) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_353 : y < 449
    · exact checked_collision_block (lo := 353) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_449 : y < 545
    · exact checked_collision_block (lo := 449) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_545 : y < 641
    · exact checked_collision_block (lo := 545) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_641 : y < 737
    · exact checked_collision_block (lo := 641) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_737 : y < 833
    · exact checked_collision_block (lo := 737) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_833 : y < 929
    · exact checked_collision_block (lo := 833) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_929 : y < 1025
    · exact checked_collision_block (lo := 929) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_1025 : y < 1121
    · exact checked_collision_block (lo := 1025) (size := 96) (by decide +kernel) (by omega) (by omega)
    exact checked_collision_block (lo := 1121) (size := 32) (by decide +kernel) (by omega) (by omega)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem small_8 : greedy 8 6 = [0,1,9,73,333,1822] := by
  obtain ⟨hprefix, hb⟩ := greedy_four 8 333 4 0
    (by decide) (by decide) (by decide) (by decide)
  apply greedy_five (h := 8) (A := 9) (C := 73) (D := 333) (X := 1822)
    (by decide) (by decide) (by decide) (by decide) hprefix hb
  · exact checked_no_collision (h := 8) (a := 9) (c := 73) (d := 333) (x := 1822)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel)
  · intro y hy hz
    by_cases hy_334 : y < 430
    · exact checked_collision_block (lo := 334) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_430 : y < 526
    · exact checked_collision_block (lo := 430) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_526 : y < 622
    · exact checked_collision_block (lo := 526) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_622 : y < 718
    · exact checked_collision_block (lo := 622) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_718 : y < 814
    · exact checked_collision_block (lo := 718) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_814 : y < 910
    · exact checked_collision_block (lo := 814) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_910 : y < 1006
    · exact checked_collision_block (lo := 910) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_1006 : y < 1102
    · exact checked_collision_block (lo := 1006) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_1102 : y < 1198
    · exact checked_collision_block (lo := 1102) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_1198 : y < 1294
    · exact checked_collision_block (lo := 1198) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_1294 : y < 1390
    · exact checked_collision_block (lo := 1294) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_1390 : y < 1486
    · exact checked_collision_block (lo := 1390) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_1486 : y < 1582
    · exact checked_collision_block (lo := 1486) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_1582 : y < 1678
    · exact checked_collision_block (lo := 1582) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_1678 : y < 1774
    · exact checked_collision_block (lo := 1678) (size := 96) (by decide +kernel) (by omega) (by omega)
    exact checked_collision_block (lo := 1774) (size := 48) (by decide +kernel) (by omega) (by omega)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem small_9 : greedy 9 6 = [0,1,10,91,500,3119] := by
  obtain ⟨hprefix, hb⟩ := greedy_four 9 500 5 1
    (by decide) (by decide) (by decide) (by decide)
  apply greedy_five (h := 9) (A := 10) (C := 91) (D := 500) (X := 3119)
    (by decide) (by decide) (by decide) (by decide) hprefix hb
  · exact checked_no_collision (h := 9) (a := 10) (c := 91) (d := 500) (x := 3119)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel)
  · intro y hy hz
    by_cases hy_501 : y < 597
    · exact checked_collision_block (lo := 501) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_597 : y < 693
    · exact checked_collision_block (lo := 597) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_693 : y < 789
    · exact checked_collision_block (lo := 693) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_789 : y < 885
    · exact checked_collision_block (lo := 789) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_885 : y < 981
    · exact checked_collision_block (lo := 885) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_981 : y < 1077
    · exact checked_collision_block (lo := 981) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_1077 : y < 1173
    · exact checked_collision_block (lo := 1077) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_1173 : y < 1269
    · exact checked_collision_block (lo := 1173) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_1269 : y < 1365
    · exact checked_collision_block (lo := 1269) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_1365 : y < 1461
    · exact checked_collision_block (lo := 1365) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_1461 : y < 1557
    · exact checked_collision_block (lo := 1461) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_1557 : y < 1653
    · exact checked_collision_block (lo := 1557) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_1653 : y < 1749
    · exact checked_collision_block (lo := 1653) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_1749 : y < 1845
    · exact checked_collision_block (lo := 1749) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_1845 : y < 1941
    · exact checked_collision_block (lo := 1845) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_1941 : y < 2037
    · exact checked_collision_block (lo := 1941) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_2037 : y < 2133
    · exact checked_collision_block (lo := 2037) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_2133 : y < 2229
    · exact checked_collision_block (lo := 2133) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_2229 : y < 2325
    · exact checked_collision_block (lo := 2229) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_2325 : y < 2421
    · exact checked_collision_block (lo := 2325) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_2421 : y < 2517
    · exact checked_collision_block (lo := 2421) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_2517 : y < 2613
    · exact checked_collision_block (lo := 2517) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_2613 : y < 2709
    · exact checked_collision_block (lo := 2613) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_2709 : y < 2805
    · exact checked_collision_block (lo := 2709) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_2805 : y < 2901
    · exact checked_collision_block (lo := 2805) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_2901 : y < 2997
    · exact checked_collision_block (lo := 2901) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_2997 : y < 3093
    · exact checked_collision_block (lo := 2997) (size := 96) (by decide +kernel) (by omega) (by omega)
    exact checked_collision_block (lo := 3093) (size := 26) (by decide +kernel) (by omega) (by omega)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem small_10 : greedy 10 6 = [0,1,11,111,616,4448] := by
  obtain ⟨hprefix, hb⟩ := greedy_four 10 616 5 0
    (by decide) (by decide) (by decide) (by decide)
  apply greedy_five (h := 10) (A := 11) (C := 111) (D := 616) (X := 4448)
    (by decide) (by decide) (by decide) (by decide) hprefix hb
  · exact checked_no_collision (h := 10) (a := 11) (c := 111) (d := 616) (x := 4448)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel)
  · intro y hy hz
    by_cases hy_617 : y < 713
    · exact checked_collision_block (lo := 617) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_713 : y < 809
    · exact checked_collision_block (lo := 713) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_809 : y < 905
    · exact checked_collision_block (lo := 809) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_905 : y < 1001
    · exact checked_collision_block (lo := 905) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_1001 : y < 1097
    · exact checked_collision_block (lo := 1001) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_1097 : y < 1193
    · exact checked_collision_block (lo := 1097) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_1193 : y < 1289
    · exact checked_collision_block (lo := 1193) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_1289 : y < 1385
    · exact checked_collision_block (lo := 1289) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_1385 : y < 1481
    · exact checked_collision_block (lo := 1385) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_1481 : y < 1577
    · exact checked_collision_block (lo := 1481) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_1577 : y < 1673
    · exact checked_collision_block (lo := 1577) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_1673 : y < 1769
    · exact checked_collision_block (lo := 1673) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_1769 : y < 1865
    · exact checked_collision_block (lo := 1769) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_1865 : y < 1961
    · exact checked_collision_block (lo := 1865) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_1961 : y < 2057
    · exact checked_collision_block (lo := 1961) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_2057 : y < 2153
    · exact checked_collision_block (lo := 2057) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_2153 : y < 2249
    · exact checked_collision_block (lo := 2153) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_2249 : y < 2345
    · exact checked_collision_block (lo := 2249) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_2345 : y < 2441
    · exact checked_collision_block (lo := 2345) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_2441 : y < 2537
    · exact checked_collision_block (lo := 2441) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_2537 : y < 2633
    · exact checked_collision_block (lo := 2537) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_2633 : y < 2729
    · exact checked_collision_block (lo := 2633) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_2729 : y < 2825
    · exact checked_collision_block (lo := 2729) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_2825 : y < 2921
    · exact checked_collision_block (lo := 2825) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_2921 : y < 3017
    · exact checked_collision_block (lo := 2921) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_3017 : y < 3113
    · exact checked_collision_block (lo := 3017) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_3113 : y < 3209
    · exact checked_collision_block (lo := 3113) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_3209 : y < 3305
    · exact checked_collision_block (lo := 3209) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_3305 : y < 3401
    · exact checked_collision_block (lo := 3305) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_3401 : y < 3497
    · exact checked_collision_block (lo := 3401) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_3497 : y < 3593
    · exact checked_collision_block (lo := 3497) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_3593 : y < 3689
    · exact checked_collision_block (lo := 3593) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_3689 : y < 3785
    · exact checked_collision_block (lo := 3689) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_3785 : y < 3881
    · exact checked_collision_block (lo := 3785) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_3881 : y < 3977
    · exact checked_collision_block (lo := 3881) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_3977 : y < 4073
    · exact checked_collision_block (lo := 3977) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_4073 : y < 4169
    · exact checked_collision_block (lo := 4073) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_4169 : y < 4265
    · exact checked_collision_block (lo := 4169) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_4265 : y < 4361
    · exact checked_collision_block (lo := 4265) (size := 96) (by decide +kernel) (by omega) (by omega)
    exact checked_collision_block (lo := 4361) (size := 87) (by decide +kernel) (by omega) (by omega)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem small_11 : greedy 11 6 = [0,1,12,133,864,6348] := by
  obtain ⟨hprefix, hb⟩ := greedy_four 11 864 6 1
    (by decide) (by decide) (by decide) (by decide)
  apply greedy_five (h := 11) (A := 12) (C := 133) (D := 864) (X := 6348)
    (by decide) (by decide) (by decide) (by decide) hprefix hb
  · exact checked_no_collision (h := 11) (a := 12) (c := 133) (d := 864) (x := 6348)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel)
  · intro y hy hz
    by_cases hy_865 : y < 961
    · exact checked_collision_block (lo := 865) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_961 : y < 1057
    · exact checked_collision_block (lo := 961) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_1057 : y < 1153
    · exact checked_collision_block (lo := 1057) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_1153 : y < 1249
    · exact checked_collision_block (lo := 1153) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_1249 : y < 1345
    · exact checked_collision_block (lo := 1249) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_1345 : y < 1441
    · exact checked_collision_block (lo := 1345) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_1441 : y < 1537
    · exact checked_collision_block (lo := 1441) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_1537 : y < 1633
    · exact checked_collision_block (lo := 1537) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_1633 : y < 1729
    · exact checked_collision_block (lo := 1633) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_1729 : y < 1825
    · exact checked_collision_block (lo := 1729) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_1825 : y < 1921
    · exact checked_collision_block (lo := 1825) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_1921 : y < 2017
    · exact checked_collision_block (lo := 1921) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_2017 : y < 2113
    · exact checked_collision_block (lo := 2017) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_2113 : y < 2209
    · exact checked_collision_block (lo := 2113) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_2209 : y < 2305
    · exact checked_collision_block (lo := 2209) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_2305 : y < 2401
    · exact checked_collision_block (lo := 2305) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_2401 : y < 2497
    · exact checked_collision_block (lo := 2401) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_2497 : y < 2593
    · exact checked_collision_block (lo := 2497) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_2593 : y < 2689
    · exact checked_collision_block (lo := 2593) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_2689 : y < 2785
    · exact checked_collision_block (lo := 2689) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_2785 : y < 2881
    · exact checked_collision_block (lo := 2785) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_2881 : y < 2977
    · exact checked_collision_block (lo := 2881) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_2977 : y < 3073
    · exact checked_collision_block (lo := 2977) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_3073 : y < 3169
    · exact checked_collision_block (lo := 3073) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_3169 : y < 3265
    · exact checked_collision_block (lo := 3169) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_3265 : y < 3361
    · exact checked_collision_block (lo := 3265) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_3361 : y < 3457
    · exact checked_collision_block (lo := 3361) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_3457 : y < 3553
    · exact checked_collision_block (lo := 3457) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_3553 : y < 3649
    · exact checked_collision_block (lo := 3553) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_3649 : y < 3745
    · exact checked_collision_block (lo := 3649) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_3745 : y < 3841
    · exact checked_collision_block (lo := 3745) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_3841 : y < 3937
    · exact checked_collision_block (lo := 3841) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_3937 : y < 4033
    · exact checked_collision_block (lo := 3937) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_4033 : y < 4129
    · exact checked_collision_block (lo := 4033) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_4129 : y < 4225
    · exact checked_collision_block (lo := 4129) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_4225 : y < 4321
    · exact checked_collision_block (lo := 4225) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_4321 : y < 4417
    · exact checked_collision_block (lo := 4321) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_4417 : y < 4513
    · exact checked_collision_block (lo := 4417) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_4513 : y < 4609
    · exact checked_collision_block (lo := 4513) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_4609 : y < 4705
    · exact checked_collision_block (lo := 4609) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_4705 : y < 4801
    · exact checked_collision_block (lo := 4705) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_4801 : y < 4897
    · exact checked_collision_block (lo := 4801) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_4897 : y < 4993
    · exact checked_collision_block (lo := 4897) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_4993 : y < 5089
    · exact checked_collision_block (lo := 4993) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_5089 : y < 5185
    · exact checked_collision_block (lo := 5089) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_5185 : y < 5281
    · exact checked_collision_block (lo := 5185) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_5281 : y < 5377
    · exact checked_collision_block (lo := 5281) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_5377 : y < 5473
    · exact checked_collision_block (lo := 5377) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_5473 : y < 5569
    · exact checked_collision_block (lo := 5473) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_5569 : y < 5665
    · exact checked_collision_block (lo := 5569) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_5665 : y < 5761
    · exact checked_collision_block (lo := 5665) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_5761 : y < 5857
    · exact checked_collision_block (lo := 5761) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_5857 : y < 5953
    · exact checked_collision_block (lo := 5857) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_5953 : y < 6049
    · exact checked_collision_block (lo := 5953) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_6049 : y < 6145
    · exact checked_collision_block (lo := 6049) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_6145 : y < 6241
    · exact checked_collision_block (lo := 6145) (size := 96) (by decide +kernel) (by omega) (by omega)
    by_cases hy_6241 : y < 6337
    · exact checked_collision_block (lo := 6241) (size := 96) (by decide +kernel) (by omega) (by omega)
    exact checked_collision_block (lo := 6337) (size := 11) (by decide +kernel) (by omega) (by omega)

end A369818

#print axioms A369818.small_1
#print axioms A369818.small_2
#print axioms A369818.small_3
#print axioms A369818.small_4
#print axioms A369818.small_5
#print axioms A369818.small_6
#print axioms A369818.small_7
#print axioms A369818.small_8
#print axioms A369818.small_9
#print axioms A369818.small_10
#print axioms A369818.small_11
