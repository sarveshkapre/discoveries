import BernRows
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace PrimBern

theorem hpref : pref 1589 = D := by decide +kernel
theorem hweighted : weighted 0 1 1589 R = weighted 0 1 1589 L + Q*1709^2 := by decide +kernel

theorem all_rows (i : ℕ) (hi : i < 1589) : validRow D L R i = true := by
  by_cases h0 : i < 16
  · exact rows cert0 i (by omega) (by omega)
  by_cases h16 : i < 32
  · exact rows cert16 i (by omega) (by omega)
  by_cases h32 : i < 48
  · exact rows cert32 i (by omega) (by omega)
  by_cases h48 : i < 64
  · exact rows cert48 i (by omega) (by omega)
  by_cases h64 : i < 80
  · exact rows cert64 i (by omega) (by omega)
  by_cases h80 : i < 96
  · exact rows cert80 i (by omega) (by omega)
  by_cases h96 : i < 112
  · exact rows cert96 i (by omega) (by omega)
  by_cases h112 : i < 128
  · exact rows cert112 i (by omega) (by omega)
  by_cases h128 : i < 144
  · exact rows cert128 i (by omega) (by omega)
  by_cases h144 : i < 160
  · exact rows cert144 i (by omega) (by omega)
  by_cases h160 : i < 176
  · exact rows cert160 i (by omega) (by omega)
  by_cases h176 : i < 192
  · exact rows cert176 i (by omega) (by omega)
  by_cases h192 : i < 208
  · exact rows cert192 i (by omega) (by omega)
  by_cases h208 : i < 224
  · exact rows cert208 i (by omega) (by omega)
  by_cases h224 : i < 240
  · exact rows cert224 i (by omega) (by omega)
  by_cases h240 : i < 256
  · exact rows cert240 i (by omega) (by omega)
  by_cases h256 : i < 272
  · exact rows cert256 i (by omega) (by omega)
  by_cases h272 : i < 288
  · exact rows cert272 i (by omega) (by omega)
  by_cases h288 : i < 304
  · exact rows cert288 i (by omega) (by omega)
  by_cases h304 : i < 320
  · exact rows cert304 i (by omega) (by omega)
  by_cases h320 : i < 336
  · exact rows cert320 i (by omega) (by omega)
  by_cases h336 : i < 352
  · exact rows cert336 i (by omega) (by omega)
  by_cases h352 : i < 368
  · exact rows cert352 i (by omega) (by omega)
  by_cases h368 : i < 384
  · exact rows cert368 i (by omega) (by omega)
  by_cases h384 : i < 400
  · exact rows cert384 i (by omega) (by omega)
  by_cases h400 : i < 416
  · exact rows cert400 i (by omega) (by omega)
  by_cases h416 : i < 432
  · exact rows cert416 i (by omega) (by omega)
  by_cases h432 : i < 448
  · exact rows cert432 i (by omega) (by omega)
  by_cases h448 : i < 464
  · exact rows cert448 i (by omega) (by omega)
  by_cases h464 : i < 480
  · exact rows cert464 i (by omega) (by omega)
  by_cases h480 : i < 496
  · exact rows cert480 i (by omega) (by omega)
  by_cases h496 : i < 512
  · exact rows cert496 i (by omega) (by omega)
  by_cases h512 : i < 528
  · exact rows cert512 i (by omega) (by omega)
  by_cases h528 : i < 544
  · exact rows cert528 i (by omega) (by omega)
  by_cases h544 : i < 560
  · exact rows cert544 i (by omega) (by omega)
  by_cases h560 : i < 576
  · exact rows cert560 i (by omega) (by omega)
  by_cases h576 : i < 592
  · exact rows cert576 i (by omega) (by omega)
  by_cases h592 : i < 608
  · exact rows cert592 i (by omega) (by omega)
  by_cases h608 : i < 624
  · exact rows cert608 i (by omega) (by omega)
  by_cases h624 : i < 640
  · exact rows cert624 i (by omega) (by omega)
  by_cases h640 : i < 656
  · exact rows cert640 i (by omega) (by omega)
  by_cases h656 : i < 672
  · exact rows cert656 i (by omega) (by omega)
  by_cases h672 : i < 688
  · exact rows cert672 i (by omega) (by omega)
  by_cases h688 : i < 704
  · exact rows cert688 i (by omega) (by omega)
  by_cases h704 : i < 720
  · exact rows cert704 i (by omega) (by omega)
  by_cases h720 : i < 736
  · exact rows cert720 i (by omega) (by omega)
  by_cases h736 : i < 752
  · exact rows cert736 i (by omega) (by omega)
  by_cases h752 : i < 768
  · exact rows cert752 i (by omega) (by omega)
  by_cases h768 : i < 784
  · exact rows cert768 i (by omega) (by omega)
  by_cases h784 : i < 800
  · exact rows cert784 i (by omega) (by omega)
  by_cases h800 : i < 816
  · exact rows cert800 i (by omega) (by omega)
  by_cases h816 : i < 832
  · exact rows cert816 i (by omega) (by omega)
  by_cases h832 : i < 848
  · exact rows cert832 i (by omega) (by omega)
  by_cases h848 : i < 864
  · exact rows cert848 i (by omega) (by omega)
  by_cases h864 : i < 880
  · exact rows cert864 i (by omega) (by omega)
  by_cases h880 : i < 896
  · exact rows cert880 i (by omega) (by omega)
  by_cases h896 : i < 912
  · exact rows cert896 i (by omega) (by omega)
  by_cases h912 : i < 928
  · exact rows cert912 i (by omega) (by omega)
  by_cases h928 : i < 944
  · exact rows cert928 i (by omega) (by omega)
  by_cases h944 : i < 960
  · exact rows cert944 i (by omega) (by omega)
  by_cases h960 : i < 976
  · exact rows cert960 i (by omega) (by omega)
  by_cases h976 : i < 992
  · exact rows cert976 i (by omega) (by omega)
  by_cases h992 : i < 1008
  · exact rows cert992 i (by omega) (by omega)
  by_cases h1008 : i < 1024
  · exact rows cert1008 i (by omega) (by omega)
  by_cases h1024 : i < 1040
  · exact rows cert1024 i (by omega) (by omega)
  by_cases h1040 : i < 1056
  · exact rows cert1040 i (by omega) (by omega)
  by_cases h1056 : i < 1072
  · exact rows cert1056 i (by omega) (by omega)
  by_cases h1072 : i < 1088
  · exact rows cert1072 i (by omega) (by omega)
  by_cases h1088 : i < 1104
  · exact rows cert1088 i (by omega) (by omega)
  by_cases h1104 : i < 1120
  · exact rows cert1104 i (by omega) (by omega)
  by_cases h1120 : i < 1136
  · exact rows cert1120 i (by omega) (by omega)
  by_cases h1136 : i < 1152
  · exact rows cert1136 i (by omega) (by omega)
  by_cases h1152 : i < 1168
  · exact rows cert1152 i (by omega) (by omega)
  by_cases h1168 : i < 1184
  · exact rows cert1168 i (by omega) (by omega)
  by_cases h1184 : i < 1200
  · exact rows cert1184 i (by omega) (by omega)
  by_cases h1200 : i < 1216
  · exact rows cert1200 i (by omega) (by omega)
  by_cases h1216 : i < 1232
  · exact rows cert1216 i (by omega) (by omega)
  by_cases h1232 : i < 1248
  · exact rows cert1232 i (by omega) (by omega)
  by_cases h1248 : i < 1264
  · exact rows cert1248 i (by omega) (by omega)
  by_cases h1264 : i < 1280
  · exact rows cert1264 i (by omega) (by omega)
  by_cases h1280 : i < 1296
  · exact rows cert1280 i (by omega) (by omega)
  by_cases h1296 : i < 1312
  · exact rows cert1296 i (by omega) (by omega)
  by_cases h1312 : i < 1328
  · exact rows cert1312 i (by omega) (by omega)
  by_cases h1328 : i < 1344
  · exact rows cert1328 i (by omega) (by omega)
  by_cases h1344 : i < 1360
  · exact rows cert1344 i (by omega) (by omega)
  by_cases h1360 : i < 1376
  · exact rows cert1360 i (by omega) (by omega)
  by_cases h1376 : i < 1392
  · exact rows cert1376 i (by omega) (by omega)
  by_cases h1392 : i < 1408
  · exact rows cert1392 i (by omega) (by omega)
  by_cases h1408 : i < 1424
  · exact rows cert1408 i (by omega) (by omega)
  by_cases h1424 : i < 1440
  · exact rows cert1424 i (by omega) (by omega)
  by_cases h1440 : i < 1456
  · exact rows cert1440 i (by omega) (by omega)
  by_cases h1456 : i < 1472
  · exact rows cert1456 i (by omega) (by omega)
  by_cases h1472 : i < 1488
  · exact rows cert1472 i (by omega) (by omega)
  by_cases h1488 : i < 1504
  · exact rows cert1488 i (by omega) (by omega)
  by_cases h1504 : i < 1520
  · exact rows cert1504 i (by omega) (by omega)
  by_cases h1520 : i < 1536
  · exact rows cert1520 i (by omega) (by omega)
  by_cases h1536 : i < 1552
  · exact rows cert1536 i (by omega) (by omega)
  by_cases h1552 : i < 1568
  · exact rows cert1552 i (by omega) (by omega)
  by_cases h1568 : i < 1584
  · exact rows cert1568 i (by omega) (by omega)
  exact rows cert1584 i (by omega) (by omega)

theorem evaluation : value 1589 = -(Q : ℚ) * (1709 : ℕ)^2 := by
  rw [value_eq hpref all_rows, hweighted]
  push_cast
  ring

theorem witness :
    ∃ z : ℤ, value 1589 = z ∧ (1709 : ℤ)^2 ∣ z ∧ ¬Squarefree z :=
  kills (p := 1709) (by decide) evaluation

theorem conjecture_false :
    ¬ ∀ n : ℕ, 7 ≤ n → ∃ z : ℤ, value n = z ∧ Squarefree z := by
  intro h
  obtain ⟨z,hz,_,hn⟩ := witness
  obtain ⟨w,hw,hs⟩ := h 1589 (by decide)
  exact hn ((Rat.intCast_inj.mp (hw.symm.trans hz)) ▸ hs)
#print axioms witness
#print axioms conjecture_false
end PrimBern
