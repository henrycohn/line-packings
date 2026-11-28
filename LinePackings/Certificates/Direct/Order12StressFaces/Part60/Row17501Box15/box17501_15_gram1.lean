module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17501Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17501Box15.Bounds

/-! # Gram checks for row 17501 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17501_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_15_gram0_left.bind (run row17501Orientation.signs 1 0x3260))).map Grid.toRows)
private def box17501_15_gram1_run0 : Option (Grid 12) := box17501_15_gram1_run0Rows.map Grid.ofRows
private theorem box17501_15_gram1_run0_eq : (box17501_15_gram0_left.bind (run row17501Orientation.signs 1 0x3260)) = box17501_15_gram1_run0 := by decide +kernel

private theorem box17501_15_gram1_run : box17501_15_gram0_left.bind (run row17501Orientation.signs 1 0x3260) = box17501_15_gram1_run0 :=
  box17501_15_gram1_run0_eq

private def box17501_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_15_gram1_run0 0 0 2 3 (78024223401531) false).map Grid.toRows)
private def box17501_15_gram1_left : Option (Grid 12) := box17501_15_gram1_leftRows.map Grid.ofRows
private theorem box17501_15_gram1_left_eq : splitChild? row17501Orientation.signs box17501_15_gram1_run0 0 0 2 3 (78024223401531) false = box17501_15_gram1_left := by decide +kernel

private def box17501_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_15_gram1_run0 0 0 2 3 (78024223401531) true).map Grid.toRows)
private def box17501_15_gram1_right : Option (Grid 12) := box17501_15_gram1_rightRows.map Grid.ofRows
private theorem box17501_15_gram1_right_eq : splitChild? row17501Orientation.signs box17501_15_gram1_run0 0 0 2 3 (78024223401531) true = box17501_15_gram1_right := by decide +kernel

private theorem box17501_15_gram2_run : box17501_15_gram1_left.bind (run row17501Orientation.signs 0 0x0) = box17501_15_gram1_left :=
  run_from_zero row17501Orientation.signs 0 box17501_15_gram1_left

private def box17501_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_15_gram1_left 0 0 3 6 (-164743236225480) false).map Grid.toRows)
private def box17501_15_gram2_left : Option (Grid 12) := box17501_15_gram2_leftRows.map Grid.ofRows
private theorem box17501_15_gram2_left_eq : splitChild? row17501Orientation.signs box17501_15_gram1_left 0 0 3 6 (-164743236225480) false = box17501_15_gram2_left := by decide +kernel

private def box17501_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_15_gram1_left 0 0 3 6 (-164743236225480) true).map Grid.toRows)
private def box17501_15_gram2_right : Option (Grid 12) := box17501_15_gram2_rightRows.map Grid.ofRows
private theorem box17501_15_gram2_right_eq : splitChild? row17501Orientation.signs box17501_15_gram1_left 0 0 3 6 (-164743236225480) true = box17501_15_gram2_right := by decide +kernel

private def box17501_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_15_gram2_left.bind (run row17501Orientation.signs 5 0x96306032326060323260))).map Grid.toRows)
private def box17501_15_gram3_run0 : Option (Grid 12) := box17501_15_gram3_run0Rows.map Grid.ofRows
private theorem box17501_15_gram3_run0_eq : (box17501_15_gram2_left.bind (run row17501Orientation.signs 5 0x96306032326060323260)) = box17501_15_gram3_run0 := by decide +kernel

private theorem box17501_15_gram3_run : box17501_15_gram2_left.bind (run row17501Orientation.signs 5 0x96306032326060323260) = box17501_15_gram3_run0 :=
  box17501_15_gram3_run0_eq

def box17501_15_gram3 : Tree 12 := .close 5 0x96306032326060323260
private theorem box17501_15_gram3_checked : box17501_15_gram3.checkToFrom row17501Orientation.signs (fun _ => false) box17501_15_gram2_left = true :=
  Tree.checkToFrom_close_eq box17501_15_gram3_run (by decide +kernel)

private theorem box17501_15_gram4_run : box17501_15_gram2_right.bind (run row17501Orientation.signs 0 0x0) = box17501_15_gram2_right :=
  run_from_zero row17501Orientation.signs 0 box17501_15_gram2_right

private def box17501_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_15_gram2_right 0 0 2 3 (53950297677566) false).map Grid.toRows)
private def box17501_15_gram4_left : Option (Grid 12) := box17501_15_gram4_leftRows.map Grid.ofRows
private theorem box17501_15_gram4_left_eq : splitChild? row17501Orientation.signs box17501_15_gram2_right 0 0 2 3 (53950297677566) false = box17501_15_gram4_left := by decide +kernel

private def box17501_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_15_gram2_right 0 0 2 3 (53950297677566) true).map Grid.toRows)
private def box17501_15_gram4_right : Option (Grid 12) := box17501_15_gram4_rightRows.map Grid.ofRows
private theorem box17501_15_gram4_right_eq : splitChild? row17501Orientation.signs box17501_15_gram2_right 0 0 2 3 (53950297677566) true = box17501_15_gram4_right := by decide +kernel

private def box17501_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_15_gram4_left.bind (run row17501Orientation.signs 1 0x8032))).map Grid.toRows)
private def box17501_15_gram5_run0 : Option (Grid 12) := box17501_15_gram5_run0Rows.map Grid.ofRows
private theorem box17501_15_gram5_run0_eq : (box17501_15_gram4_left.bind (run row17501Orientation.signs 1 0x8032)) = box17501_15_gram5_run0 := by decide +kernel

private theorem box17501_15_gram5_run : box17501_15_gram4_left.bind (run row17501Orientation.signs 1 0x8032) = box17501_15_gram5_run0 :=
  box17501_15_gram5_run0_eq

private def box17501_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_15_gram5_run0 0 0 3 6 (-142265425513501) false).map Grid.toRows)
private def box17501_15_gram5_left : Option (Grid 12) := box17501_15_gram5_leftRows.map Grid.ofRows
private theorem box17501_15_gram5_left_eq : splitChild? row17501Orientation.signs box17501_15_gram5_run0 0 0 3 6 (-142265425513501) false = box17501_15_gram5_left := by decide +kernel

private def box17501_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_15_gram5_run0 0 0 3 6 (-142265425513501) true).map Grid.toRows)
private def box17501_15_gram5_right : Option (Grid 12) := box17501_15_gram5_rightRows.map Grid.ofRows
private theorem box17501_15_gram5_right_eq : splitChild? row17501Orientation.signs box17501_15_gram5_run0 0 0 3 6 (-142265425513501) true = box17501_15_gram5_right := by decide +kernel

private def box17501_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_15_gram5_left.bind (run row17501Orientation.signs 7 0x6193859270829180809392839863))).map Grid.toRows)
private def box17501_15_gram6_run0 : Option (Grid 12) := box17501_15_gram6_run0Rows.map Grid.ofRows
private theorem box17501_15_gram6_run0_eq : (box17501_15_gram5_left.bind (run row17501Orientation.signs 7 0x6193859270829180809392839863)) = box17501_15_gram6_run0 := by decide +kernel

private theorem box17501_15_gram6_run : box17501_15_gram5_left.bind (run row17501Orientation.signs 7 0x6193859270829180809392839863) = box17501_15_gram6_run0 :=
  box17501_15_gram6_run0_eq

private def box17501_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_15_gram6_run0 0 0 2 3 (41913334815584) false).map Grid.toRows)
private def box17501_15_gram6_left : Option (Grid 12) := box17501_15_gram6_leftRows.map Grid.ofRows
private theorem box17501_15_gram6_left_eq : splitChild? row17501Orientation.signs box17501_15_gram6_run0 0 0 2 3 (41913334815584) false = box17501_15_gram6_left := by decide +kernel

private def box17501_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_15_gram6_run0 0 0 2 3 (41913334815584) true).map Grid.toRows)
private def box17501_15_gram6_right : Option (Grid 12) := box17501_15_gram6_rightRows.map Grid.ofRows
private theorem box17501_15_gram6_right_eq : splitChild? row17501Orientation.signs box17501_15_gram6_run0 0 0 2 3 (41913334815584) true = box17501_15_gram6_right := by decide +kernel

private def box17501_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_15_gram6_left.bind (run row17501Orientation.signs 10 0x853253868532b681538653628132613221307320))).map Grid.toRows)
private def box17501_15_gram7_run0 : Option (Grid 12) := box17501_15_gram7_run0Rows.map Grid.ofRows
private theorem box17501_15_gram7_run0_eq : (box17501_15_gram6_left.bind (run row17501Orientation.signs 10 0x853253868532b681538653628132613221307320)) = box17501_15_gram7_run0 := by decide +kernel

private theorem box17501_15_gram7_run : box17501_15_gram6_left.bind (run row17501Orientation.signs 10 0x853253868532b681538653628132613221307320) = box17501_15_gram7_run0 :=
  box17501_15_gram7_run0_eq

private def box17501_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_15_gram7_run0 0 0 3 6 (-153504330869491) false).map Grid.toRows)
private def box17501_15_gram7_left : Option (Grid 12) := box17501_15_gram7_leftRows.map Grid.ofRows
private theorem box17501_15_gram7_left_eq : splitChild? row17501Orientation.signs box17501_15_gram7_run0 0 0 3 6 (-153504330869491) false = box17501_15_gram7_left := by decide +kernel

private def box17501_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_15_gram7_run0 0 0 3 6 (-153504330869491) true).map Grid.toRows)
private def box17501_15_gram7_right : Option (Grid 12) := box17501_15_gram7_rightRows.map Grid.ofRows
private theorem box17501_15_gram7_right_eq : splitChild? row17501Orientation.signs box17501_15_gram7_run0 0 0 3 6 (-153504330869491) true = box17501_15_gram7_right := by decide +kernel

private def box17501_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_15_gram7_left.bind (run row17501Orientation.signs 32 0xa395739592834253a2434321958697a5a395425385324321829695865386928342538532b98143218296b986538685938193619380939863926391634253536261324321))).map Grid.toRows)
private def box17501_15_gram8_run0 : Option (Grid 12) := box17501_15_gram8_run0Rows.map Grid.ofRows
private theorem box17501_15_gram8_run0_eq : (box17501_15_gram7_left.bind (run row17501Orientation.signs 32 0xa395739592834253a2434321958697a5a395425385324321829695865386928342538532b98143218296b986538685938193619380939863926391634253536261324321)) = box17501_15_gram8_run0 := by decide +kernel

private def box17501_15_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_15_gram8_run0.bind (run row17501Orientation.signs 2 0xa3957395))).map Grid.toRows)
private def box17501_15_gram8_run32 : Option (Grid 12) := box17501_15_gram8_run32Rows.map Grid.ofRows
private theorem box17501_15_gram8_run32_eq : (box17501_15_gram8_run0.bind (run row17501Orientation.signs 2 0xa3957395)) = box17501_15_gram8_run32 := by decide +kernel

private theorem box17501_15_gram8_run : box17501_15_gram7_left.bind (run row17501Orientation.signs 34 0xa395739592834253a2434321958697a5a395425385324321829695865386928342538532b98143218296b986538685938193619380939863926391634253536261324321) = box17501_15_gram8_run32 :=
  run_from_eq row17501Orientation.signs 32 2 0xa395739592834253a2434321958697a5a395425385324321829695865386928342538532b98143218296b986538685938193619380939863926391634253536261324321 box17501_15_gram8_run0_eq (box17501_15_gram8_run32_eq)

private def box17501_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_15_gram8_run32 0 0 2 3 (35894853384593) false).map Grid.toRows)
private def box17501_15_gram8_left : Option (Grid 12) := box17501_15_gram8_leftRows.map Grid.ofRows
private theorem box17501_15_gram8_left_eq : splitChild? row17501Orientation.signs box17501_15_gram8_run32 0 0 2 3 (35894853384593) false = box17501_15_gram8_left := by decide +kernel

private def box17501_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_15_gram8_run32 0 0 2 3 (35894853384593) true).map Grid.toRows)
private def box17501_15_gram8_right : Option (Grid 12) := box17501_15_gram8_rightRows.map Grid.ofRows
private theorem box17501_15_gram8_right_eq : splitChild? row17501Orientation.signs box17501_15_gram8_run32 0 0 2 3 (35894853384593) true = box17501_15_gram8_right := by decide +kernel

private def box17501_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_15_gram8_left.bind (run row17501Orientation.signs 11 0xa3956432432195864253853253626132603221307320))).map Grid.toRows)
private def box17501_15_gram9_run0 : Option (Grid 12) := box17501_15_gram9_run0Rows.map Grid.ofRows
private theorem box17501_15_gram9_run0_eq : (box17501_15_gram8_left.bind (run row17501Orientation.signs 11 0xa3956432432195864253853253626132603221307320)) = box17501_15_gram9_run0 := by decide +kernel

private theorem box17501_15_gram9_run : box17501_15_gram8_left.bind (run row17501Orientation.signs 11 0xa3956432432195864253853253626132603221307320) = box17501_15_gram9_run0 :=
  box17501_15_gram9_run0_eq

private def box17501_15_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_15_gram9_run0 0 0 3 6 (-159123783547486) false).map Grid.toRows)
private def box17501_15_gram9_left : Option (Grid 12) := box17501_15_gram9_leftRows.map Grid.ofRows
private theorem box17501_15_gram9_left_eq : splitChild? row17501Orientation.signs box17501_15_gram9_run0 0 0 3 6 (-159123783547486) false = box17501_15_gram9_left := by decide +kernel

private def box17501_15_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_15_gram9_run0 0 0 3 6 (-159123783547486) true).map Grid.toRows)
private def box17501_15_gram9_right : Option (Grid 12) := box17501_15_gram9_rightRows.map Grid.ofRows
private theorem box17501_15_gram9_right_eq : splitChild? row17501Orientation.signs box17501_15_gram9_run0 0 0 3 6 (-159123783547486) true = box17501_15_gram9_right := by decide +kernel

private def box17501_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_15_gram9_left.bind (run row17501Orientation.signs 32 0xa4b3ba43b382ba72a2b7b2a7b283ba63a243b382a690b2a7a395a095b3a44253a543a243a072ba32b3614321b297958697a5a395b9a421639453a2534253a543a2438562ba42b981b6814321b2a7829695865386a39581936193986385639263916321634253a543a24353625062ba42613270326032))).map Grid.toRows)
private def box17501_15_gram10_run0 : Option (Grid 12) := box17501_15_gram10_run0Rows.map Grid.ofRows
private theorem box17501_15_gram10_run0_eq : (box17501_15_gram9_left.bind (run row17501Orientation.signs 32 0xa4b3ba43b382ba72a2b7b2a7b283ba63a243b382a690b2a7a395a095b3a44253a543a243a072ba32b3614321b297958697a5a395b9a421639453a2534253a543a2438562ba42b981b6814321b2a7829695865386a39581936193986385639263916321634253a543a24353625062ba42613270326032)) = box17501_15_gram10_run0 := by decide +kernel

private def box17501_15_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_15_gram10_run0.bind (run row17501Orientation.signs 27 0xa4b3ba43b382ba72a2b7b2a7b283ba63a243b382a690b2a7a395a095b3a44253a543a243a072ba32b3614321b297958697a5a395b9a4))).map Grid.toRows)
private def box17501_15_gram10_run32 : Option (Grid 12) := box17501_15_gram10_run32Rows.map Grid.ofRows
private theorem box17501_15_gram10_run32_eq : (box17501_15_gram10_run0.bind (run row17501Orientation.signs 27 0xa4b3ba43b382ba72a2b7b2a7b283ba63a243b382a690b2a7a395a095b3a44253a543a243a072ba32b3614321b297958697a5a395b9a4)) = box17501_15_gram10_run32 := by decide +kernel

private theorem box17501_15_gram10_run : box17501_15_gram9_left.bind (run row17501Orientation.signs 59 0xa4b3ba43b382ba72a2b7b2a7b283ba63a243b382a690b2a7a395a095b3a44253a543a243a072ba32b3614321b297958697a5a395b9a421639453a2534253a543a2438562ba42b981b6814321b2a7829695865386a39581936193986385639263916321634253a543a24353625062ba42613270326032) = box17501_15_gram10_run32 :=
  run_from_eq row17501Orientation.signs 32 27 0xa4b3ba43b382ba72a2b7b2a7b283ba63a243b382a690b2a7a395a095b3a44253a543a243a072ba32b3614321b297958697a5a395b9a421639453a2534253a543a2438562ba42b981b6814321b2a7829695865386a39581936193986385639263916321634253a543a24353625062ba42613270326032 box17501_15_gram10_run0_eq (box17501_15_gram10_run32_eq)

def box17501_15_gram10 : Tree 12 := .close 59 0xa4b3ba43b382ba72a2b7b2a7b283ba63a243b382a690b2a7a395a095b3a44253a543a243a072ba32b3614321b297958697a5a395b9a421639453a2534253a543a2438562ba42b981b6814321b2a7829695865386a39581936193986385639263916321634253a543a24353625062ba42613270326032
private theorem box17501_15_gram10_checked : box17501_15_gram10.checkToFrom row17501Orientation.signs (fun _ => false) box17501_15_gram9_left = true :=
  Tree.checkToFrom_close_eq box17501_15_gram10_run (by decide +kernel)

private def box17501_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_15_gram9_right.bind (run row17501Orientation.signs 32 0xb2a77395a243b382ba32b2a797a5ba63b3827532b2a77395ba63b382b2a797a5a395a6b4b3a4ba63a543b382a690b2a7a6b4b3a4a072ba32a243a043b382a072b2a7a395b3a4a253a543a243ba32b3827032b2a7a395b3a4a253a543a243ba42753273a5a395a543a2439586a3954253a5438532b6814061829695865386a395819361939863926391636453a5435362))).map Grid.toRows)
private def box17501_15_gram11_run0 : Option (Grid 12) := box17501_15_gram11_run0Rows.map Grid.ofRows
private theorem box17501_15_gram11_run0_eq : (box17501_15_gram9_right.bind (run row17501Orientation.signs 32 0xb2a77395a243b382ba32b2a797a5ba63b3827532b2a77395ba63b382b2a797a5a395a6b4b3a4ba63a543b382a690b2a7a6b4b3a4a072ba32a243a043b382a072b2a7a395b3a4a253a543a243ba32b3827032b2a7a395b3a4a253a543a243ba42753273a5a395a543a2439586a3954253a5438532b6814061829695865386a395819361939863926391636453a5435362)) = box17501_15_gram11_run0 := by decide +kernel

private def box17501_15_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_15_gram11_run0.bind (run row17501Orientation.signs 32 0xb2a77395a243b382ba32b2a797a5ba63b3827532b2a77395ba63b382b2a797a5a395a6b4b3a4ba63a543b382a690b2a7a6b4b3a4a072ba32a243a043b382a072b2a7a395b3a4a253a543a243ba32b382))).map Grid.toRows)
private def box17501_15_gram11_run32 : Option (Grid 12) := box17501_15_gram11_run32Rows.map Grid.ofRows
private theorem box17501_15_gram11_run32_eq : (box17501_15_gram11_run0.bind (run row17501Orientation.signs 32 0xb2a77395a243b382ba32b2a797a5ba63b3827532b2a77395ba63b382b2a797a5a395a6b4b3a4ba63a543b382a690b2a7a6b4b3a4a072ba32a243a043b382a072b2a7a395b3a4a253a543a243ba32b382)) = box17501_15_gram11_run32 := by decide +kernel

private def box17501_15_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_15_gram11_run32.bind (run row17501Orientation.signs 8 0xb2a77395a243b382ba32b2a797a5ba63))).map Grid.toRows)
private def box17501_15_gram11_run64 : Option (Grid 12) := box17501_15_gram11_run64Rows.map Grid.ofRows
private theorem box17501_15_gram11_run64_eq : (box17501_15_gram11_run32.bind (run row17501Orientation.signs 8 0xb2a77395a243b382ba32b2a797a5ba63)) = box17501_15_gram11_run64 := by decide +kernel

private theorem box17501_15_gram11_run : box17501_15_gram9_right.bind (run row17501Orientation.signs 72 0xb2a77395a243b382ba32b2a797a5ba63b3827532b2a77395ba63b382b2a797a5a395a6b4b3a4ba63a543b382a690b2a7a6b4b3a4a072ba32a243a043b382a072b2a7a395b3a4a253a543a243ba32b3827032b2a7a395b3a4a253a543a243ba42753273a5a395a543a2439586a3954253a5438532b6814061829695865386a395819361939863926391636453a5435362) = box17501_15_gram11_run64 :=
  run_from_eq row17501Orientation.signs 32 40 0xb2a77395a243b382ba32b2a797a5ba63b3827532b2a77395ba63b382b2a797a5a395a6b4b3a4ba63a543b382a690b2a7a6b4b3a4a072ba32a243a043b382a072b2a7a395b3a4a253a543a243ba32b3827032b2a7a395b3a4a253a543a243ba42753273a5a395a543a2439586a3954253a5438532b6814061829695865386a395819361939863926391636453a5435362 box17501_15_gram11_run0_eq (run_from_eq row17501Orientation.signs 32 8 0xb2a77395a243b382ba32b2a797a5ba63b3827532b2a77395ba63b382b2a797a5a395a6b4b3a4ba63a543b382a690b2a7a6b4b3a4a072ba32a243a043b382a072b2a7a395b3a4a253a543a243ba32b382 box17501_15_gram11_run32_eq (box17501_15_gram11_run64_eq))

private def box17501_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_15_gram11_run64 0 0 2 3 (32885612669097) false).map Grid.toRows)
private def box17501_15_gram11_left : Option (Grid 12) := box17501_15_gram11_leftRows.map Grid.ofRows
private theorem box17501_15_gram11_left_eq : splitChild? row17501Orientation.signs box17501_15_gram11_run64 0 0 2 3 (32885612669097) false = box17501_15_gram11_left := by decide +kernel

private def box17501_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_15_gram11_run64 0 0 2 3 (32885612669097) true).map Grid.toRows)
private def box17501_15_gram11_right : Option (Grid 12) := box17501_15_gram11_rightRows.map Grid.ofRows
private theorem box17501_15_gram11_right_eq : splitChild? row17501Orientation.signs box17501_15_gram11_run64 0 0 2 3 (32885612669097) true = box17501_15_gram11_right := by decide +kernel

private def box17501_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_15_gram11_left.bind (run row17501Orientation.signs 13 0xb382b342b2a78263a2534253ba43a543b3825362ba3243212130))).map Grid.toRows)
private def box17501_15_gram12_run0 : Option (Grid 12) := box17501_15_gram12_run0Rows.map Grid.ofRows
private theorem box17501_15_gram12_run0_eq : (box17501_15_gram11_left.bind (run row17501Orientation.signs 13 0xb382b342b2a78263a2534253ba43a543b3825362ba3243212130)) = box17501_15_gram12_run0 := by decide +kernel

private theorem box17501_15_gram12_run : box17501_15_gram11_left.bind (run row17501Orientation.signs 13 0xb382b342b2a78263a2534253ba43a543b3825362ba3243212130) = box17501_15_gram12_run0 :=
  box17501_15_gram12_run0_eq

def box17501_15_gram12 : Tree 12 := .close 13 0xb382b342b2a78263a2534253ba43a543b3825362ba3243212130
private theorem box17501_15_gram12_checked : box17501_15_gram12.checkToFrom row17501Orientation.signs (fun _ => false) box17501_15_gram11_left = true :=
  Tree.checkToFrom_close_eq box17501_15_gram12_run (by decide +kernel)

private def box17501_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_15_gram11_right.bind (run row17501Orientation.signs 21 0x32b773a5a395a5b473b4b3a474b3ba43b543b243b38295625362b5327532743282619231b32143212130))).map Grid.toRows)
private def box17501_15_gram13_run0 : Option (Grid 12) := box17501_15_gram13_run0Rows.map Grid.ofRows
private theorem box17501_15_gram13_run0_eq : (box17501_15_gram11_right.bind (run row17501Orientation.signs 21 0x32b773a5a395a5b473b4b3a474b3ba43b543b243b38295625362b5327532743282619231b32143212130)) = box17501_15_gram13_run0 := by decide +kernel

private theorem box17501_15_gram13_run : box17501_15_gram11_right.bind (run row17501Orientation.signs 21 0x32b773a5a395a5b473b4b3a474b3ba43b543b243b38295625362b5327532743282619231b32143212130) = box17501_15_gram13_run0 :=
  box17501_15_gram13_run0_eq

def box17501_15_gram13 : Tree 12 := .close 21 0x32b773a5a395a5b473b4b3a474b3ba43b543b243b38295625362b5327532743282619231b32143212130
private theorem box17501_15_gram13_checked : box17501_15_gram13.checkToFrom row17501Orientation.signs (fun _ => false) box17501_15_gram11_right = true :=
  Tree.checkToFrom_close_eq box17501_15_gram13_run (by decide +kernel)

def box17501_15_gram11 : Tree 12 := .split 72 0xb2a77395a243b382ba32b2a797a5ba63b3827532b2a77395ba63b382b2a797a5a395a6b4b3a4ba63a543b382a690b2a7a6b4b3a4a072ba32a243a043b382a072b2a7a395b3a4a253a543a243ba32b3827032b2a7a395b3a4a253a543a243ba42753273a5a395a543a2439586a3954253a5438532b6814061829695865386a395819361939863926391636453a5435362 2 3 (32885612669097) box17501_15_gram12 box17501_15_gram13
private theorem box17501_15_gram11_checked : box17501_15_gram11.checkToFrom row17501Orientation.signs (fun _ => false) box17501_15_gram9_right = true :=
  Tree.checkToFrom_split_eq box17501_15_gram11_run box17501_15_gram11_left_eq box17501_15_gram11_right_eq box17501_15_gram12_checked box17501_15_gram13_checked

def box17501_15_gram9 : Tree 12 := .split 11 0xa3956432432195864253853253626132603221307320 3 6 (-159123783547486) box17501_15_gram10 box17501_15_gram11
private theorem box17501_15_gram9_checked : box17501_15_gram9.checkToFrom row17501Orientation.signs (fun _ => false) box17501_15_gram8_left = true :=
  Tree.checkToFrom_split_eq box17501_15_gram9_run box17501_15_gram9_left_eq box17501_15_gram9_right_eq box17501_15_gram10_checked box17501_15_gram11_checked

private def box17501_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_15_gram8_right.bind (run row17501Orientation.signs 32 0xb297b29697a5a54375929782b972956287b1b981b681b281826192318721532143217120b297829697a5a395b9a4819392639163216394534253a543956253625162ba429432713261327032b2819231432182302130))).map Grid.toRows)
private def box17501_15_gram14_run0 : Option (Grid 12) := box17501_15_gram14_run0Rows.map Grid.ofRows
private theorem box17501_15_gram14_run0_eq : (box17501_15_gram8_right.bind (run row17501Orientation.signs 32 0xb297b29697a5a54375929782b972956287b1b981b681b281826192318721532143217120b297829697a5a395b9a4819392639163216394534253a543956253625162ba429432713261327032b2819231432182302130)) = box17501_15_gram14_run0 := by decide +kernel

private def box17501_15_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_15_gram14_run0.bind (run row17501Orientation.signs 11 0xb297b29697a5a54375929782b972956287b1b981b681))).map Grid.toRows)
private def box17501_15_gram14_run32 : Option (Grid 12) := box17501_15_gram14_run32Rows.map Grid.ofRows
private theorem box17501_15_gram14_run32_eq : (box17501_15_gram14_run0.bind (run row17501Orientation.signs 11 0xb297b29697a5a54375929782b972956287b1b981b681)) = box17501_15_gram14_run32 := by decide +kernel

private theorem box17501_15_gram14_run : box17501_15_gram8_right.bind (run row17501Orientation.signs 43 0xb297b29697a5a54375929782b972956287b1b981b681b281826192318721532143217120b297829697a5a395b9a4819392639163216394534253a543956253625162ba429432713261327032b2819231432182302130) = box17501_15_gram14_run32 :=
  run_from_eq row17501Orientation.signs 32 11 0xb297b29697a5a54375929782b972956287b1b981b681b281826192318721532143217120b297829697a5a395b9a4819392639163216394534253a543956253625162ba429432713261327032b2819231432182302130 box17501_15_gram14_run0_eq (box17501_15_gram14_run32_eq)

def box17501_15_gram14 : Tree 12 := .close 43 0xb297b29697a5a54375929782b972956287b1b981b681b281826192318721532143217120b297829697a5a395b9a4819392639163216394534253a543956253625162ba429432713261327032b2819231432182302130
private theorem box17501_15_gram14_checked : box17501_15_gram14.checkToFrom row17501Orientation.signs (fun _ => false) box17501_15_gram8_right = true :=
  Tree.checkToFrom_close_eq box17501_15_gram14_run (by decide +kernel)

def box17501_15_gram8 : Tree 12 := .split 34 0xa395739592834253a2434321958697a5a395425385324321829695865386928342538532b98143218296b986538685938193619380939863926391634253536261324321 2 3 (35894853384593) box17501_15_gram9 box17501_15_gram14
private theorem box17501_15_gram8_checked : box17501_15_gram8.checkToFrom row17501Orientation.signs (fun _ => false) box17501_15_gram7_left = true :=
  Tree.checkToFrom_split_eq box17501_15_gram8_run box17501_15_gram8_left_eq box17501_15_gram8_right_eq box17501_15_gram9_checked box17501_15_gram14_checked

private def box17501_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_15_gram7_right.bind (run row17501Orientation.signs 12 0x92834253b382536243218296538661939863916342534321))).map Grid.toRows)
private def box17501_15_gram15_run0 : Option (Grid 12) := box17501_15_gram15_run0Rows.map Grid.ofRows
private theorem box17501_15_gram15_run0_eq : (box17501_15_gram7_right.bind (run row17501Orientation.signs 12 0x92834253b382536243218296538661939863916342534321)) = box17501_15_gram15_run0 := by decide +kernel

private theorem box17501_15_gram15_run : box17501_15_gram7_right.bind (run row17501Orientation.signs 12 0x92834253b382536243218296538661939863916342534321) = box17501_15_gram15_run0 :=
  box17501_15_gram15_run0_eq

private def box17501_15_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_15_gram15_run0 0 0 2 3 (35894853384593) false).map Grid.toRows)
private def box17501_15_gram15_left : Option (Grid 12) := box17501_15_gram15_leftRows.map Grid.ofRows
private theorem box17501_15_gram15_left_eq : splitChild? row17501Orientation.signs box17501_15_gram15_run0 0 0 2 3 (35894853384593) false = box17501_15_gram15_left := by decide +kernel

private def box17501_15_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_15_gram15_run0 0 0 2 3 (35894853384593) true).map Grid.toRows)
private def box17501_15_gram15_right : Option (Grid 12) := box17501_15_gram15_rightRows.map Grid.ofRows
private theorem box17501_15_gram15_right_eq : splitChild? row17501Orientation.signs box17501_15_gram15_run0 0 0 2 3 (35894853384593) true = box17501_15_gram15_right := by decide +kernel

private def box17501_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_15_gram15_left.bind (run row17501Orientation.signs 32 0x32b773a5a395a5b4ba43b543b24343b2b382b342b2a7ba95b983b953b543b382b342b532b2a7a243b382b342ba32b2a7b382ba42b2a7a395a543a243ba42a395a543a243a3959586853282968593926342535362432121307320))).map Grid.toRows)
private def box17501_15_gram16_run0 : Option (Grid 12) := box17501_15_gram16_run0Rows.map Grid.ofRows
private theorem box17501_15_gram16_run0_eq : (box17501_15_gram15_left.bind (run row17501Orientation.signs 32 0x32b773a5a395a5b4ba43b543b24343b2b382b342b2a7ba95b983b953b543b382b342b532b2a7a243b382b342ba32b2a7b382ba42b2a7a395a543a243ba42a395a543a243a3959586853282968593926342535362432121307320)) = box17501_15_gram16_run0 := by decide +kernel

private def box17501_15_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_15_gram16_run0.bind (run row17501Orientation.signs 13 0x32b773a5a395a5b4ba43b543b24343b2b382b342b2a7ba95b983))).map Grid.toRows)
private def box17501_15_gram16_run32 : Option (Grid 12) := box17501_15_gram16_run32Rows.map Grid.ofRows
private theorem box17501_15_gram16_run32_eq : (box17501_15_gram16_run0.bind (run row17501Orientation.signs 13 0x32b773a5a395a5b4ba43b543b24343b2b382b342b2a7ba95b983)) = box17501_15_gram16_run32 := by decide +kernel

private theorem box17501_15_gram16_run : box17501_15_gram15_left.bind (run row17501Orientation.signs 45 0x32b773a5a395a5b4ba43b543b24343b2b382b342b2a7ba95b983b953b543b382b342b532b2a7a243b382b342ba32b2a7b382ba42b2a7a395a543a243ba42a395a543a243a3959586853282968593926342535362432121307320) = box17501_15_gram16_run32 :=
  run_from_eq row17501Orientation.signs 32 13 0x32b773a5a395a5b4ba43b543b24343b2b382b342b2a7ba95b983b953b543b382b342b532b2a7a243b382b342ba32b2a7b382ba42b2a7a395a543a243ba42a395a543a243a3959586853282968593926342535362432121307320 box17501_15_gram16_run0_eq (box17501_15_gram16_run32_eq)

def box17501_15_gram16 : Tree 12 := .close 45 0x32b773a5a395a5b4ba43b543b24343b2b382b342b2a7ba95b983b953b543b382b342b532b2a7a243b382b342ba32b2a7b382ba42b2a7a395a543a243ba42a395a543a243a3959586853282968593926342535362432121307320
private theorem box17501_15_gram16_checked : box17501_15_gram16.checkToFrom row17501Orientation.signs (fun _ => false) box17501_15_gram15_left = true :=
  Tree.checkToFrom_close_eq box17501_15_gram16_run (by decide +kernel)

private def box17501_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_15_gram15_right.bind (run row17501Orientation.signs 32 0xb2a7ba43ba92b982b382ba72b972b321a2b7b2a797a5a3959283a543a243ba428296a3954253a543a2439562b281826192314321a3958193b983928391634253956253626132923143212130))).map Grid.toRows)
private def box17501_15_gram17_run0 : Option (Grid 12) := box17501_15_gram17_run0Rows.map Grid.ofRows
private theorem box17501_15_gram17_run0_eq : (box17501_15_gram15_right.bind (run row17501Orientation.signs 32 0xb2a7ba43ba92b982b382ba72b972b321a2b7b2a797a5a3959283a543a243ba428296a3954253a543a2439562b281826192314321a3958193b983928391634253956253626132923143212130)) = box17501_15_gram17_run0 := by decide +kernel

private def box17501_15_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_15_gram17_run0.bind (run row17501Orientation.signs 6 0xb2a7ba43ba92b982b382ba72))).map Grid.toRows)
private def box17501_15_gram17_run32 : Option (Grid 12) := box17501_15_gram17_run32Rows.map Grid.ofRows
private theorem box17501_15_gram17_run32_eq : (box17501_15_gram17_run0.bind (run row17501Orientation.signs 6 0xb2a7ba43ba92b982b382ba72)) = box17501_15_gram17_run32 := by decide +kernel

private theorem box17501_15_gram17_run : box17501_15_gram15_right.bind (run row17501Orientation.signs 38 0xb2a7ba43ba92b982b382ba72b972b321a2b7b2a797a5a3959283a543a243ba428296a3954253a543a2439562b281826192314321a3958193b983928391634253956253626132923143212130) = box17501_15_gram17_run32 :=
  run_from_eq row17501Orientation.signs 32 6 0xb2a7ba43ba92b982b382ba72b972b321a2b7b2a797a5a3959283a543a243ba428296a3954253a543a2439562b281826192314321a3958193b983928391634253956253626132923143212130 box17501_15_gram17_run0_eq (box17501_15_gram17_run32_eq)

def box17501_15_gram17 : Tree 12 := .close 38 0xb2a7ba43ba92b982b382ba72b972b321a2b7b2a797a5a3959283a543a243ba428296a3954253a543a2439562b281826192314321a3958193b983928391634253956253626132923143212130
private theorem box17501_15_gram17_checked : box17501_15_gram17.checkToFrom row17501Orientation.signs (fun _ => false) box17501_15_gram15_right = true :=
  Tree.checkToFrom_close_eq box17501_15_gram17_run (by decide +kernel)

def box17501_15_gram15 : Tree 12 := .split 12 0x92834253b382536243218296538661939863916342534321 2 3 (35894853384593) box17501_15_gram16 box17501_15_gram17
private theorem box17501_15_gram15_checked : box17501_15_gram15.checkToFrom row17501Orientation.signs (fun _ => false) box17501_15_gram7_right = true :=
  Tree.checkToFrom_split_eq box17501_15_gram15_run box17501_15_gram15_left_eq box17501_15_gram15_right_eq box17501_15_gram16_checked box17501_15_gram17_checked

def box17501_15_gram7 : Tree 12 := .split 10 0x853253868532b681538653628132613221307320 3 6 (-153504330869491) box17501_15_gram8 box17501_15_gram15
private theorem box17501_15_gram7_checked : box17501_15_gram7.checkToFrom row17501Orientation.signs (fun _ => false) box17501_15_gram6_left = true :=
  Tree.checkToFrom_split_eq box17501_15_gram7_run box17501_15_gram7_left_eq box17501_15_gram7_right_eq box17501_15_gram8_checked box17501_15_gram15_checked

private def box17501_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_15_gram6_right.bind (run row17501Orientation.signs 32 0xb2a7ba43a3b2ba92b982b382ba72b972b342b28182619231a2b7b2a7829697a5a39581936193b9839283986391632163a543a243b382ba426342b2818261642143214230a3958193619398639163a543a243956263424031642143214230a3959283a543403143214230a39595629231403153214321421082966193928391635362516261324031432140212130))).map Grid.toRows)
private def box17501_15_gram18_run0 : Option (Grid 12) := box17501_15_gram18_run0Rows.map Grid.ofRows
private theorem box17501_15_gram18_run0_eq : (box17501_15_gram6_right.bind (run row17501Orientation.signs 32 0xb2a7ba43a3b2ba92b982b382ba72b972b342b28182619231a2b7b2a7829697a5a39581936193b9839283986391632163a543a243b382ba426342b2818261642143214230a3958193619398639163a543a243956263424031642143214230a3959283a543403143214230a39595629231403153214321421082966193928391635362516261324031432140212130)) = box17501_15_gram18_run0 := by decide +kernel

private def box17501_15_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_15_gram18_run0.bind (run row17501Orientation.signs 32 0xb2a7ba43a3b2ba92b982b382ba72b972b342b28182619231a2b7b2a7829697a5a39581936193b9839283986391632163a543a243b382ba426342b2818261642143214230a3958193619398639163))).map Grid.toRows)
private def box17501_15_gram18_run32 : Option (Grid 12) := box17501_15_gram18_run32Rows.map Grid.ofRows
private theorem box17501_15_gram18_run32_eq : (box17501_15_gram18_run0.bind (run row17501Orientation.signs 32 0xb2a7ba43a3b2ba92b982b382ba72b972b342b28182619231a2b7b2a7829697a5a39581936193b9839283986391632163a543a243b382ba426342b2818261642143214230a3958193619398639163)) = box17501_15_gram18_run32 := by decide +kernel

private def box17501_15_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_15_gram18_run32.bind (run row17501Orientation.signs 7 0xb2a7ba43a3b2ba92b982b382ba72))).map Grid.toRows)
private def box17501_15_gram18_run64 : Option (Grid 12) := box17501_15_gram18_run64Rows.map Grid.ofRows
private theorem box17501_15_gram18_run64_eq : (box17501_15_gram18_run32.bind (run row17501Orientation.signs 7 0xb2a7ba43a3b2ba92b982b382ba72)) = box17501_15_gram18_run64 := by decide +kernel

private theorem box17501_15_gram18_run : box17501_15_gram6_right.bind (run row17501Orientation.signs 71 0xb2a7ba43a3b2ba92b982b382ba72b972b342b28182619231a2b7b2a7829697a5a39581936193b9839283986391632163a543a243b382ba426342b2818261642143214230a3958193619398639163a543a243956263424031642143214230a3959283a543403143214230a39595629231403153214321421082966193928391635362516261324031432140212130) = box17501_15_gram18_run64 :=
  run_from_eq row17501Orientation.signs 32 39 0xb2a7ba43a3b2ba92b982b382ba72b972b342b28182619231a2b7b2a7829697a5a39581936193b9839283986391632163a543a243b382ba426342b2818261642143214230a3958193619398639163a543a243956263424031642143214230a3959283a543403143214230a39595629231403153214321421082966193928391635362516261324031432140212130 box17501_15_gram18_run0_eq (run_from_eq row17501Orientation.signs 32 7 0xb2a7ba43a3b2ba92b982b382ba72b972b342b28182619231a2b7b2a7829697a5a39581936193b9839283986391632163a543a243b382ba426342b2818261642143214230a3958193619398639163 box17501_15_gram18_run32_eq (box17501_15_gram18_run64_eq))

def box17501_15_gram18 : Tree 12 := .close 71 0xb2a7ba43a3b2ba92b982b382ba72b972b342b28182619231a2b7b2a7829697a5a39581936193b9839283986391632163a543a243b382ba426342b2818261642143214230a3958193619398639163a543a243956263424031642143214230a3959283a543403143214230a39595629231403153214321421082966193928391635362516261324031432140212130
private theorem box17501_15_gram18_checked : box17501_15_gram18.checkToFrom row17501Orientation.signs (fun _ => false) box17501_15_gram6_right = true :=
  Tree.checkToFrom_close_eq box17501_15_gram18_run (by decide +kernel)

def box17501_15_gram6 : Tree 12 := .split 7 0x6193859270829180809392839863 2 3 (41913334815584) box17501_15_gram7 box17501_15_gram18
private theorem box17501_15_gram6_checked : box17501_15_gram6.checkToFrom row17501Orientation.signs (fun _ => false) box17501_15_gram5_left = true :=
  Tree.checkToFrom_split_eq box17501_15_gram6_run box17501_15_gram6_left_eq box17501_15_gram6_right_eq box17501_15_gram7_checked box17501_15_gram18_checked

private def box17501_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_15_gram5_right.bind (run row17501Orientation.signs 6 0x538661939180859680939863))).map Grid.toRows)
private def box17501_15_gram19_run0 : Option (Grid 12) := box17501_15_gram19_run0Rows.map Grid.ofRows
private theorem box17501_15_gram19_run0_eq : (box17501_15_gram5_right.bind (run row17501Orientation.signs 6 0x538661939180859680939863)) = box17501_15_gram19_run0 := by decide +kernel

private theorem box17501_15_gram19_run : box17501_15_gram5_right.bind (run row17501Orientation.signs 6 0x538661939180859680939863) = box17501_15_gram19_run0 :=
  box17501_15_gram19_run0_eq

private def box17501_15_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_15_gram19_run0 0 0 2 3 (41913334815584) false).map Grid.toRows)
private def box17501_15_gram19_left : Option (Grid 12) := box17501_15_gram19_leftRows.map Grid.ofRows
private theorem box17501_15_gram19_left_eq : splitChild? row17501Orientation.signs box17501_15_gram19_run0 0 0 2 3 (41913334815584) false = box17501_15_gram19_left := by decide +kernel

private def box17501_15_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_15_gram19_run0 0 0 2 3 (41913334815584) true).map Grid.toRows)
private def box17501_15_gram19_right : Option (Grid 12) := box17501_15_gram19_rightRows.map Grid.ofRows
private theorem box17501_15_gram19_right_eq : splitChild? row17501Orientation.signs box17501_15_gram19_run0 0 0 2 3 (41913334815584) true = box17501_15_gram19_right := by decide +kernel

private def box17501_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_15_gram19_left.bind (run row17501Orientation.signs 2 0x92832130))).map Grid.toRows)
private def box17501_15_gram20_run0 : Option (Grid 12) := box17501_15_gram20_run0Rows.map Grid.ofRows
private theorem box17501_15_gram20_run0_eq : (box17501_15_gram19_left.bind (run row17501Orientation.signs 2 0x92832130)) = box17501_15_gram20_run0 := by decide +kernel

private theorem box17501_15_gram20_run : box17501_15_gram19_left.bind (run row17501Orientation.signs 2 0x92832130) = box17501_15_gram20_run0 :=
  box17501_15_gram20_run0_eq

private def box17501_15_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_15_gram20_run0 0 0 3 6 (-131026520157511) false).map Grid.toRows)
private def box17501_15_gram20_left : Option (Grid 12) := box17501_15_gram20_leftRows.map Grid.ofRows
private theorem box17501_15_gram20_left_eq : splitChild? row17501Orientation.signs box17501_15_gram20_run0 0 0 3 6 (-131026520157511) false = box17501_15_gram20_left := by decide +kernel

private def box17501_15_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_15_gram20_run0 0 0 3 6 (-131026520157511) true).map Grid.toRows)
private def box17501_15_gram20_right : Option (Grid 12) := box17501_15_gram20_rightRows.map Grid.ofRows
private theorem box17501_15_gram20_right_eq : splitChild? row17501Orientation.signs box17501_15_gram20_run0 0 0 3 6 (-131026520157511) true = box17501_15_gram20_right := by decide +kernel

private def box17501_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_15_gram20_left.bind (run row17501Orientation.signs 17 0x73a5a395958642538532432142537382536282965386859392839863926353624321))).map Grid.toRows)
private def box17501_15_gram21_run0 : Option (Grid 12) := box17501_15_gram21_run0Rows.map Grid.ofRows
private theorem box17501_15_gram21_run0_eq : (box17501_15_gram20_left.bind (run row17501Orientation.signs 17 0x73a5a395958642538532432142537382536282965386859392839863926353624321)) = box17501_15_gram21_run0 := by decide +kernel

private theorem box17501_15_gram21_run : box17501_15_gram20_left.bind (run row17501Orientation.signs 17 0x73a5a395958642538532432142537382536282965386859392839863926353624321) = box17501_15_gram21_run0 :=
  box17501_15_gram21_run0_eq

private def box17501_15_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_15_gram21_run0 0 0 2 3 (35894853384593) false).map Grid.toRows)
private def box17501_15_gram21_left : Option (Grid 12) := box17501_15_gram21_leftRows.map Grid.ofRows
private theorem box17501_15_gram21_left_eq : splitChild? row17501Orientation.signs box17501_15_gram21_run0 0 0 2 3 (35894853384593) false = box17501_15_gram21_left := by decide +kernel

private def box17501_15_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_15_gram21_run0 0 0 2 3 (35894853384593) true).map Grid.toRows)
private def box17501_15_gram21_right : Option (Grid 12) := box17501_15_gram21_rightRows.map Grid.ofRows
private theorem box17501_15_gram21_right_eq : splitChild? row17501Orientation.signs box17501_15_gram21_run0 0 0 2 3 (35894853384593) true = box17501_15_gram21_right := by decide +kernel

private def box17501_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_15_gram21_left.bind (run row17501Orientation.signs 32 0x5432432142b8b2a7ba95b983b573b543a243b3827382b972b342753287b1b281b2a7958697a573a5a395b584a243738271829562ba4285328432813287b1b28171208296a39587b492634253a24353628432743281327032432121307320))).map Grid.toRows)
private def box17501_15_gram22_run0 : Option (Grid 12) := box17501_15_gram22_run0Rows.map Grid.ofRows
private theorem box17501_15_gram22_run0_eq : (box17501_15_gram21_left.bind (run row17501Orientation.signs 32 0x5432432142b8b2a7ba95b983b573b543a243b3827382b972b342753287b1b281b2a7958697a573a5a395b584a243738271829562ba4285328432813287b1b28171208296a39587b492634253a24353628432743281327032432121307320)) = box17501_15_gram22_run0 := by decide +kernel

private def box17501_15_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_15_gram22_run0.bind (run row17501Orientation.signs 15 0x5432432142b8b2a7ba95b983b573b543a243b3827382b972b342753287b1))).map Grid.toRows)
private def box17501_15_gram22_run32 : Option (Grid 12) := box17501_15_gram22_run32Rows.map Grid.ofRows
private theorem box17501_15_gram22_run32_eq : (box17501_15_gram22_run0.bind (run row17501Orientation.signs 15 0x5432432142b8b2a7ba95b983b573b543a243b3827382b972b342753287b1)) = box17501_15_gram22_run32 := by decide +kernel

private theorem box17501_15_gram22_run : box17501_15_gram21_left.bind (run row17501Orientation.signs 47 0x5432432142b8b2a7ba95b983b573b543a243b3827382b972b342753287b1b281b2a7958697a573a5a395b584a243738271829562ba4285328432813287b1b28171208296a39587b492634253a24353628432743281327032432121307320) = box17501_15_gram22_run32 :=
  run_from_eq row17501Orientation.signs 32 15 0x5432432142b8b2a7ba95b983b573b543a243b3827382b972b342753287b1b281b2a7958697a573a5a395b584a243738271829562ba4285328432813287b1b28171208296a39587b492634253a24353628432743281327032432121307320 box17501_15_gram22_run0_eq (box17501_15_gram22_run32_eq)

def box17501_15_gram22 : Tree 12 := .close 47 0x5432432142b8b2a7ba95b983b573b543a243b3827382b972b342753287b1b281b2a7958697a573a5a395b584a243738271829562ba4285328432813287b1b28171208296a39587b492634253a24353628432743281327032432121307320
private theorem box17501_15_gram22_checked : box17501_15_gram22.checkToFrom row17501Orientation.signs (fun _ => false) box17501_15_gram21_left = true :=
  Tree.checkToFrom_close_eq box17501_15_gram22_run (by decide +kernel)

private def box17501_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_15_gram21_right.bind (run row17501Orientation.signs 13 0x42b8b2a7ba72ba428432b281a2414253a1435362813243212130))).map Grid.toRows)
private def box17501_15_gram23_run0 : Option (Grid 12) := box17501_15_gram23_run0Rows.map Grid.ofRows
private theorem box17501_15_gram23_run0_eq : (box17501_15_gram21_right.bind (run row17501Orientation.signs 13 0x42b8b2a7ba72ba428432b281a2414253a1435362813243212130)) = box17501_15_gram23_run0 := by decide +kernel

private theorem box17501_15_gram23_run : box17501_15_gram21_right.bind (run row17501Orientation.signs 13 0x42b8b2a7ba72ba428432b281a2414253a1435362813243212130) = box17501_15_gram23_run0 :=
  box17501_15_gram23_run0_eq

def box17501_15_gram23 : Tree 12 := .close 13 0x42b8b2a7ba72ba428432b281a2414253a1435362813243212130
private theorem box17501_15_gram23_checked : box17501_15_gram23.checkToFrom row17501Orientation.signs (fun _ => false) box17501_15_gram21_right = true :=
  Tree.checkToFrom_close_eq box17501_15_gram23_run (by decide +kernel)

def box17501_15_gram21 : Tree 12 := .split 17 0x73a5a395958642538532432142537382536282965386859392839863926353624321 2 3 (35894853384593) box17501_15_gram22 box17501_15_gram23
private theorem box17501_15_gram21_checked : box17501_15_gram21.checkToFrom row17501Orientation.signs (fun _ => false) box17501_15_gram20_left = true :=
  Tree.checkToFrom_split_eq box17501_15_gram21_run box17501_15_gram21_left_eq box17501_15_gram21_right_eq box17501_15_gram22_checked box17501_15_gram23_checked

private def box17501_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_15_gram20_right.bind (run row17501Orientation.signs 32 0x71a4a143769273827182743287b17382718287b1718287b1718287b1718287b1718287b17120829692838132713270328296a3957395928373829562829697a5928387b29562b2818296928381328296928342534321b2878796829698639263425353624321))).map Grid.toRows)
private def box17501_15_gram24_run0 : Option (Grid 12) := box17501_15_gram24_run0Rows.map Grid.ofRows
private theorem box17501_15_gram24_run0_eq : (box17501_15_gram20_right.bind (run row17501Orientation.signs 32 0x71a4a143769273827182743287b17382718287b1718287b1718287b1718287b1718287b17120829692838132713270328296a3957395928373829562829697a5928387b29562b2818296928381328296928342534321b2878796829698639263425353624321)) = box17501_15_gram24_run0 := by decide +kernel

private def box17501_15_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_15_gram24_run0.bind (run row17501Orientation.signs 19 0x71a4a143769273827182743287b17382718287b1718287b1718287b1718287b1718287b17120))).map Grid.toRows)
private def box17501_15_gram24_run32 : Option (Grid 12) := box17501_15_gram24_run32Rows.map Grid.ofRows
private theorem box17501_15_gram24_run32_eq : (box17501_15_gram24_run0.bind (run row17501Orientation.signs 19 0x71a4a143769273827182743287b17382718287b1718287b1718287b1718287b1718287b17120)) = box17501_15_gram24_run32 := by decide +kernel

private theorem box17501_15_gram24_run : box17501_15_gram20_right.bind (run row17501Orientation.signs 51 0x71a4a143769273827182743287b17382718287b1718287b1718287b1718287b1718287b17120829692838132713270328296a3957395928373829562829697a5928387b29562b2818296928381328296928342534321b2878796829698639263425353624321) = box17501_15_gram24_run32 :=
  run_from_eq row17501Orientation.signs 32 19 0x71a4a143769273827182743287b17382718287b1718287b1718287b1718287b1718287b17120829692838132713270328296a3957395928373829562829697a5928387b29562b2818296928381328296928342534321b2878796829698639263425353624321 box17501_15_gram24_run0_eq (box17501_15_gram24_run32_eq)

private def box17501_15_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_15_gram24_run32 0 0 2 3 (35894853384593) false).map Grid.toRows)
private def box17501_15_gram24_left : Option (Grid 12) := box17501_15_gram24_leftRows.map Grid.ofRows
private theorem box17501_15_gram24_left_eq : splitChild? row17501Orientation.signs box17501_15_gram24_run32 0 0 2 3 (35894853384593) false = box17501_15_gram24_left := by decide +kernel

private def box17501_15_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_15_gram24_run32 0 0 2 3 (35894853384593) true).map Grid.toRows)
private def box17501_15_gram24_right : Option (Grid 12) := box17501_15_gram24_rightRows.map Grid.ofRows
private theorem box17501_15_gram24_right_eq : splitChild? row17501Orientation.signs box17501_15_gram24_run32 0 0 2 3 (35894853384593) true = box17501_15_gram24_right := by decide +kernel

private def box17501_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_15_gram24_left.bind (run row17501Orientation.signs 29 0xa573a3827382a872753287b171b8a2878796829697a573a5a895a395a8759283a243978273827182536287327632853275328132713287b12130))).map Grid.toRows)
private def box17501_15_gram25_run0 : Option (Grid 12) := box17501_15_gram25_run0Rows.map Grid.ofRows
private theorem box17501_15_gram25_run0_eq : (box17501_15_gram24_left.bind (run row17501Orientation.signs 29 0xa573a3827382a872753287b171b8a2878796829697a573a5a895a395a8759283a243978273827182536287327632853275328132713287b12130)) = box17501_15_gram25_run0 := by decide +kernel

private theorem box17501_15_gram25_run : box17501_15_gram24_left.bind (run row17501Orientation.signs 29 0xa573a3827382a872753287b171b8a2878796829697a573a5a895a395a8759283a243978273827182536287327632853275328132713287b12130) = box17501_15_gram25_run0 :=
  box17501_15_gram25_run0_eq

def box17501_15_gram25 : Tree 12 := .close 29 0xa573a3827382a872753287b171b8a2878796829697a573a5a895a395a8759283a243978273827182536287327632853275328132713287b12130
private theorem box17501_15_gram25_checked : box17501_15_gram25.checkToFrom row17501Orientation.signs (fun _ => false) box17501_15_gram24_left = true :=
  Tree.checkToFrom_close_eq box17501_15_gram25_run (by decide +kernel)

private def box17501_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_15_gram24_right.bind (run row17501Orientation.signs 11 0x9287879697a587b4978275328432743287b143212130))).map Grid.toRows)
private def box17501_15_gram26_run0 : Option (Grid 12) := box17501_15_gram26_run0Rows.map Grid.ofRows
private theorem box17501_15_gram26_run0_eq : (box17501_15_gram24_right.bind (run row17501Orientation.signs 11 0x9287879697a587b4978275328432743287b143212130)) = box17501_15_gram26_run0 := by decide +kernel

private theorem box17501_15_gram26_run : box17501_15_gram24_right.bind (run row17501Orientation.signs 11 0x9287879697a587b4978275328432743287b143212130) = box17501_15_gram26_run0 :=
  box17501_15_gram26_run0_eq

def box17501_15_gram26 : Tree 12 := .close 11 0x9287879697a587b4978275328432743287b143212130
private theorem box17501_15_gram26_checked : box17501_15_gram26.checkToFrom row17501Orientation.signs (fun _ => false) box17501_15_gram24_right = true :=
  Tree.checkToFrom_close_eq box17501_15_gram26_run (by decide +kernel)

def box17501_15_gram24 : Tree 12 := .split 51 0x71a4a143769273827182743287b17382718287b1718287b1718287b1718287b1718287b17120829692838132713270328296a3957395928373829562829697a5928387b29562b2818296928381328296928342534321b2878796829698639263425353624321 2 3 (35894853384593) box17501_15_gram25 box17501_15_gram26
private theorem box17501_15_gram24_checked : box17501_15_gram24.checkToFrom row17501Orientation.signs (fun _ => false) box17501_15_gram20_right = true :=
  Tree.checkToFrom_split_eq box17501_15_gram24_run box17501_15_gram24_left_eq box17501_15_gram24_right_eq box17501_15_gram25_checked box17501_15_gram26_checked

def box17501_15_gram20 : Tree 12 := .split 2 0x92832130 3 6 (-131026520157511) box17501_15_gram21 box17501_15_gram24
private theorem box17501_15_gram20_checked : box17501_15_gram20.checkToFrom row17501Orientation.signs (fun _ => false) box17501_15_gram19_left = true :=
  Tree.checkToFrom_split_eq box17501_15_gram20_run box17501_15_gram20_left_eq box17501_15_gram20_right_eq box17501_15_gram21_checked box17501_15_gram24_checked

private def box17501_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_15_gram19_right.bind (run row17501Orientation.signs 32 0xa243a143a24143214230a143403143214230b287a3958532a3414031872143214230532071205362923140315321432150214210516261324031432140212130))).map Grid.toRows)
private def box17501_15_gram27_run0 : Option (Grid 12) := box17501_15_gram27_run0Rows.map Grid.ofRows
private theorem box17501_15_gram27_run0_eq : (box17501_15_gram19_right.bind (run row17501Orientation.signs 32 0xa243a143a24143214230a143403143214230b287a3958532a3414031872143214230532071205362923140315321432150214210516261324031432140212130)) = box17501_15_gram27_run0 := by decide +kernel

private theorem box17501_15_gram27_run : box17501_15_gram19_right.bind (run row17501Orientation.signs 32 0xa243a143a24143214230a143403143214230b287a3958532a3414031872143214230532071205362923140315321432150214210516261324031432140212130) = box17501_15_gram27_run0 :=
  box17501_15_gram27_run0_eq

private def box17501_15_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_15_gram27_run0 0 0 3 6 (-131026520157511) false).map Grid.toRows)
private def box17501_15_gram27_left : Option (Grid 12) := box17501_15_gram27_leftRows.map Grid.ofRows
private theorem box17501_15_gram27_left_eq : splitChild? row17501Orientation.signs box17501_15_gram27_run0 0 0 3 6 (-131026520157511) false = box17501_15_gram27_left := by decide +kernel

private def box17501_15_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_15_gram27_run0 0 0 3 6 (-131026520157511) true).map Grid.toRows)
private def box17501_15_gram27_right : Option (Grid 12) := box17501_15_gram27_rightRows.map Grid.ofRows
private theorem box17501_15_gram27_right_eq : splitChild? row17501Orientation.signs box17501_15_gram27_run0 0 0 3 6 (-131026520157511) true = box17501_15_gram27_right := by decide +kernel

private def box17501_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_15_gram27_left.bind (run row17501Orientation.signs 32 0xa298a2b7a8b4a892ba72ba81b281a241a2b7b2a7a8b4b1a49283a892a182ba72ba42a2418421a2b7b2a7a8b4a143ba428432b2818261923184218296a3958193619392839863916353626132))).map Grid.toRows)
private def box17501_15_gram28_run0 : Option (Grid 12) := box17501_15_gram28_run0Rows.map Grid.ofRows
private theorem box17501_15_gram28_run0_eq : (box17501_15_gram27_left.bind (run row17501Orientation.signs 32 0xa298a2b7a8b4a892ba72ba81b281a241a2b7b2a7a8b4b1a49283a892a182ba72ba42a2418421a2b7b2a7a8b4a143ba428432b2818261923184218296a3958193619392839863916353626132)) = box17501_15_gram28_run0 := by decide +kernel

private def box17501_15_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_15_gram28_run0.bind (run row17501Orientation.signs 6 0xa298a2b7a8b4a892ba72ba81))).map Grid.toRows)
private def box17501_15_gram28_run32 : Option (Grid 12) := box17501_15_gram28_run32Rows.map Grid.ofRows
private theorem box17501_15_gram28_run32_eq : (box17501_15_gram28_run0.bind (run row17501Orientation.signs 6 0xa298a2b7a8b4a892ba72ba81)) = box17501_15_gram28_run32 := by decide +kernel

private theorem box17501_15_gram28_run : box17501_15_gram27_left.bind (run row17501Orientation.signs 38 0xa298a2b7a8b4a892ba72ba81b281a241a2b7b2a7a8b4b1a49283a892a182ba72ba42a2418421a2b7b2a7a8b4a143ba428432b2818261923184218296a3958193619392839863916353626132) = box17501_15_gram28_run32 :=
  run_from_eq row17501Orientation.signs 32 6 0xa298a2b7a8b4a892ba72ba81b281a241a2b7b2a7a8b4b1a49283a892a182ba72ba42a2418421a2b7b2a7a8b4a143ba428432b2818261923184218296a3958193619392839863916353626132 box17501_15_gram28_run0_eq (box17501_15_gram28_run32_eq)

def box17501_15_gram28 : Tree 12 := .close 38 0xa298a2b7a8b4a892ba72ba81b281a241a2b7b2a7a8b4b1a49283a892a182ba72ba42a2418421a2b7b2a7a8b4a143ba428432b2818261923184218296a3958193619392839863916353626132
private theorem box17501_15_gram28_checked : box17501_15_gram28.checkToFrom row17501Orientation.signs (fun _ => false) box17501_15_gram27_left = true :=
  Tree.checkToFrom_close_eq box17501_15_gram28_run (by decide +kernel)

private def box17501_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_15_gram27_right.bind (run row17501Orientation.signs 25 0xa342a3212130321021b8a2b7b2a7a395b1a4a143ba72ba42b281a341a241432182969586a395819398639263916342535362))).map Grid.toRows)
private def box17501_15_gram29_run0 : Option (Grid 12) := box17501_15_gram29_run0Rows.map Grid.ofRows
private theorem box17501_15_gram29_run0_eq : (box17501_15_gram27_right.bind (run row17501Orientation.signs 25 0xa342a3212130321021b8a2b7b2a7a395b1a4a143ba72ba42b281a341a241432182969586a395819398639263916342535362)) = box17501_15_gram29_run0 := by decide +kernel

private theorem box17501_15_gram29_run : box17501_15_gram27_right.bind (run row17501Orientation.signs 25 0xa342a3212130321021b8a2b7b2a7a395b1a4a143ba72ba42b281a341a241432182969586a395819398639263916342535362) = box17501_15_gram29_run0 :=
  box17501_15_gram29_run0_eq

def box17501_15_gram29 : Tree 12 := .close 25 0xa342a3212130321021b8a2b7b2a7a395b1a4a143ba72ba42b281a341a241432182969586a395819398639263916342535362
private theorem box17501_15_gram29_checked : box17501_15_gram29.checkToFrom row17501Orientation.signs (fun _ => false) box17501_15_gram27_right = true :=
  Tree.checkToFrom_close_eq box17501_15_gram29_run (by decide +kernel)

def box17501_15_gram27 : Tree 12 := .split 32 0xa243a143a24143214230a143403143214230b287a3958532a3414031872143214230532071205362923140315321432150214210516261324031432140212130 3 6 (-131026520157511) box17501_15_gram28 box17501_15_gram29
private theorem box17501_15_gram27_checked : box17501_15_gram27.checkToFrom row17501Orientation.signs (fun _ => false) box17501_15_gram19_right = true :=
  Tree.checkToFrom_split_eq box17501_15_gram27_run box17501_15_gram27_left_eq box17501_15_gram27_right_eq box17501_15_gram28_checked box17501_15_gram29_checked

def box17501_15_gram19 : Tree 12 := .split 6 0x538661939180859680939863 2 3 (41913334815584) box17501_15_gram20 box17501_15_gram27
private theorem box17501_15_gram19_checked : box17501_15_gram19.checkToFrom row17501Orientation.signs (fun _ => false) box17501_15_gram5_right = true :=
  Tree.checkToFrom_split_eq box17501_15_gram19_run box17501_15_gram19_left_eq box17501_15_gram19_right_eq box17501_15_gram20_checked box17501_15_gram27_checked

def box17501_15_gram5 : Tree 12 := .split 1 0x8032 3 6 (-142265425513501) box17501_15_gram6 box17501_15_gram19
private theorem box17501_15_gram5_checked : box17501_15_gram5.checkToFrom row17501Orientation.signs (fun _ => false) box17501_15_gram4_left = true :=
  Tree.checkToFrom_split_eq box17501_15_gram5_run box17501_15_gram5_left_eq box17501_15_gram5_right_eq box17501_15_gram6_checked box17501_15_gram19_checked

private def box17501_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_15_gram4_right.bind (run row17501Orientation.signs 5 0x32412130324143212130))).map Grid.toRows)
private def box17501_15_gram30_run0 : Option (Grid 12) := box17501_15_gram30_run0Rows.map Grid.ofRows
private theorem box17501_15_gram30_run0_eq : (box17501_15_gram4_right.bind (run row17501Orientation.signs 5 0x32412130324143212130)) = box17501_15_gram30_run0 := by decide +kernel

private theorem box17501_15_gram30_run : box17501_15_gram4_right.bind (run row17501Orientation.signs 5 0x32412130324143212130) = box17501_15_gram30_run0 :=
  box17501_15_gram30_run0_eq

def box17501_15_gram30 : Tree 12 := .close 5 0x32412130324143212130
private theorem box17501_15_gram30_checked : box17501_15_gram30.checkToFrom row17501Orientation.signs (fun _ => false) box17501_15_gram4_right = true :=
  Tree.checkToFrom_close_eq box17501_15_gram30_run (by decide +kernel)

def box17501_15_gram4 : Tree 12 := .split 0 0x0 2 3 (53950297677566) box17501_15_gram5 box17501_15_gram30
private theorem box17501_15_gram4_checked : box17501_15_gram4.checkToFrom row17501Orientation.signs (fun _ => false) box17501_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box17501_15_gram4_run box17501_15_gram4_left_eq box17501_15_gram4_right_eq box17501_15_gram5_checked box17501_15_gram30_checked

def box17501_15_gram2 : Tree 12 := .split 0 0x0 3 6 (-164743236225480) box17501_15_gram3 box17501_15_gram4
private theorem box17501_15_gram2_checked : box17501_15_gram2.checkToFrom row17501Orientation.signs (fun _ => false) box17501_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box17501_15_gram2_run box17501_15_gram2_left_eq box17501_15_gram2_right_eq box17501_15_gram3_checked box17501_15_gram4_checked

private def box17501_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_15_gram1_right.bind (run row17501Orientation.signs 3 0x324143212130))).map Grid.toRows)
private def box17501_15_gram31_run0 : Option (Grid 12) := box17501_15_gram31_run0Rows.map Grid.ofRows
private theorem box17501_15_gram31_run0_eq : (box17501_15_gram1_right.bind (run row17501Orientation.signs 3 0x324143212130)) = box17501_15_gram31_run0 := by decide +kernel

private theorem box17501_15_gram31_run : box17501_15_gram1_right.bind (run row17501Orientation.signs 3 0x324143212130) = box17501_15_gram31_run0 :=
  box17501_15_gram31_run0_eq

def box17501_15_gram31 : Tree 12 := .close 3 0x324143212130
private theorem box17501_15_gram31_checked : box17501_15_gram31.checkToFrom row17501Orientation.signs (fun _ => false) box17501_15_gram1_right = true :=
  Tree.checkToFrom_close_eq box17501_15_gram31_run (by decide +kernel)

def box17501_15_gram1 : Tree 12 := .split 1 0x3260 2 3 (78024223401531) box17501_15_gram2 box17501_15_gram31
theorem box17501_15_gram1_checked : box17501_15_gram1.checkToFrom row17501Orientation.signs (fun _ => false) box17501_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box17501_15_gram1_run box17501_15_gram1_left_eq box17501_15_gram1_right_eq box17501_15_gram2_checked box17501_15_gram31_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
