module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12263Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12263Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12263 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12263_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12263Pattern row12263Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box12263_10_start : Option (Grid 12) := box12263_10_startRows.map Grid.ofRows
private theorem box12263_10_start_eq : (some (angleStart row12263Pattern row12263Cuts (207482242207841, 207851678114774))) = box12263_10_start := by decide +kernel

private def box12263_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_10_start.bind (run row12263Orientation.signs 17 0x92714031213032102130321021303210439121303210649772b6b976a97491742130))).map Grid.toRows)
private def box12263_10_gram0_run0 : Option (Grid 12) := box12263_10_gram0_run0Rows.map Grid.ofRows
private theorem box12263_10_gram0_run0_eq : (box12263_10_start.bind (run row12263Orientation.signs 17 0x92714031213032102130321021303210439121303210649772b6b976a97491742130)) = box12263_10_gram0_run0 := by decide +kernel

private theorem box12263_10_gram0_run : box12263_10_start.bind (run row12263Orientation.signs 17 0x92714031213032102130321021303210439121303210649772b6b976a97491742130) = box12263_10_gram0_run0 :=
  box12263_10_gram0_run0_eq

private def box12263_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_10_gram0_run0 0 0 6 8 (-116128698489512) false).map Grid.toRows)
private def box12263_10_gram0_left : Option (Grid 12) := box12263_10_gram0_leftRows.map Grid.ofRows
private theorem box12263_10_gram0_left_eq : splitChild? row12263Orientation.signs box12263_10_gram0_run0 0 0 6 8 (-116128698489512) false = box12263_10_gram0_left := by decide +kernel

private def box12263_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_10_gram0_run0 0 0 6 8 (-116128698489512) true).map Grid.toRows)
private def box12263_10_gram0_right : Option (Grid 12) := box12263_10_gram0_rightRows.map Grid.ofRows
private theorem box12263_10_gram0_right_eq : splitChild? row12263Orientation.signs box12263_10_gram0_run0 0 0 6 8 (-116128698489512) true = box12263_10_gram0_right := by decide +kernel

private def box12263_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_10_gram0_left.bind (run row12263Orientation.signs 32 0x3280829692712130328082969271213032808296927121303280829692719041403121304310403132804310829692714031213043104031328043106398829640314310))).map Grid.toRows)
private def box12263_10_gram1_run0 : Option (Grid 12) := box12263_10_gram1_run0Rows.map Grid.ofRows
private theorem box12263_10_gram1_run0_eq : (box12263_10_gram0_left.bind (run row12263Orientation.signs 32 0x3280829692712130328082969271213032808296927121303280829692719041403121304310403132804310829692714031213043104031328043106398829640314310)) = box12263_10_gram1_run0 := by decide +kernel

private def box12263_10_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_10_gram1_run0.bind (run row12263Orientation.signs 2 0x32808296))).map Grid.toRows)
private def box12263_10_gram1_run32 : Option (Grid 12) := box12263_10_gram1_run32Rows.map Grid.ofRows
private theorem box12263_10_gram1_run32_eq : (box12263_10_gram1_run0.bind (run row12263Orientation.signs 2 0x32808296)) = box12263_10_gram1_run32 := by decide +kernel

private theorem box12263_10_gram1_run : box12263_10_gram0_left.bind (run row12263Orientation.signs 34 0x3280829692712130328082969271213032808296927121303280829692719041403121304310403132804310829692714031213043104031328043106398829640314310) = box12263_10_gram1_run32 :=
  run_from_eq row12263Orientation.signs 32 2 0x3280829692712130328082969271213032808296927121303280829692719041403121304310403132804310829692714031213043104031328043106398829640314310 box12263_10_gram1_run0_eq (box12263_10_gram1_run32_eq)

private def box12263_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_10_gram1_run32 0 0 8 11 (-116128698489512) false).map Grid.toRows)
private def box12263_10_gram1_left : Option (Grid 12) := box12263_10_gram1_leftRows.map Grid.ofRows
private theorem box12263_10_gram1_left_eq : splitChild? row12263Orientation.signs box12263_10_gram1_run32 0 0 8 11 (-116128698489512) false = box12263_10_gram1_left := by decide +kernel

private def box12263_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_10_gram1_run32 0 0 8 11 (-116128698489512) true).map Grid.toRows)
private def box12263_10_gram1_right : Option (Grid 12) := box12263_10_gram1_rightRows.map Grid.ofRows
private theorem box12263_10_gram1_right_eq : splitChild? row12263Orientation.signs box12263_10_gram1_run32 0 0 8 11 (-116128698489512) true = box12263_10_gram1_right := by decide +kernel

private def box12263_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_10_gram1_left.bind (run row12263Orientation.signs 27 0x9183817393b2b982b9628762b362b952b85292713280213063b732a7a2b672b68296b285b3a29582b852927172baa2b682b5b2852130))).map Grid.toRows)
private def box12263_10_gram2_run0 : Option (Grid 12) := box12263_10_gram2_run0Rows.map Grid.ofRows
private theorem box12263_10_gram2_run0_eq : (box12263_10_gram1_left.bind (run row12263Orientation.signs 27 0x9183817393b2b982b9628762b362b952b85292713280213063b732a7a2b672b68296b285b3a29582b852927172baa2b682b5b2852130)) = box12263_10_gram2_run0 := by decide +kernel

private theorem box12263_10_gram2_run : box12263_10_gram1_left.bind (run row12263Orientation.signs 27 0x9183817393b2b982b9628762b362b952b85292713280213063b732a7a2b672b68296b285b3a29582b852927172baa2b682b5b2852130) = box12263_10_gram2_run0 :=
  box12263_10_gram2_run0_eq

def box12263_10_gram2 : Tree 12 := .close 27 0x9183817393b2b982b9628762b362b952b85292713280213063b732a7a2b672b68296b285b3a29582b852927172baa2b682b5b2852130
private theorem box12263_10_gram2_checked : box12263_10_gram2.checkToFrom row12263Orientation.signs (fun _ => false) box12263_10_gram1_left = true :=
  Tree.checkToFrom_close_eq box12263_10_gram2_run (by decide +kernel)

private def box12263_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_10_gram1_right.bind (run row12263Orientation.signs 32 0xa287a8b687b6a2b682b672b6b896b296b985b2858794728395828491958092b8a8b786b7819787b6b8968296b2a5b9859582508292712130a5b68296728365829271328021308296728392713280213082967283927132802130829672839271328021308296927132802130829692713280213087b68296328086b7829692712130))).map Grid.toRows)
private def box12263_10_gram3_run0 : Option (Grid 12) := box12263_10_gram3_run0Rows.map Grid.ofRows
private theorem box12263_10_gram3_run0_eq : (box12263_10_gram1_right.bind (run row12263Orientation.signs 32 0xa287a8b687b6a2b682b672b6b896b296b985b2858794728395828491958092b8a8b786b7819787b6b8968296b2a5b9859582508292712130a5b68296728365829271328021308296728392713280213082967283927132802130829672839271328021308296927132802130829692713280213087b68296328086b7829692712130)) = box12263_10_gram3_run0 := by decide +kernel

private def box12263_10_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_10_gram3_run0.bind (run row12263Orientation.signs 32 0xa287a8b687b6a2b682b672b6b896b296b985b2858794728395828491958092b8a8b786b7819787b6b8968296b2a5b9859582508292712130a5b68296728365829271))).map Grid.toRows)
private def box12263_10_gram3_run32 : Option (Grid 12) := box12263_10_gram3_run32Rows.map Grid.ofRows
private theorem box12263_10_gram3_run32_eq : (box12263_10_gram3_run0.bind (run row12263Orientation.signs 32 0xa287a8b687b6a2b682b672b6b896b296b985b2858794728395828491958092b8a8b786b7819787b6b8968296b2a5b9859582508292712130a5b68296728365829271)) = box12263_10_gram3_run32 := by decide +kernel

private def box12263_10_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_10_gram3_run32.bind (run row12263Orientation.signs 1 0xa287))).map Grid.toRows)
private def box12263_10_gram3_run64 : Option (Grid 12) := box12263_10_gram3_run64Rows.map Grid.ofRows
private theorem box12263_10_gram3_run64_eq : (box12263_10_gram3_run32.bind (run row12263Orientation.signs 1 0xa287)) = box12263_10_gram3_run64 := by decide +kernel

private theorem box12263_10_gram3_run : box12263_10_gram1_right.bind (run row12263Orientation.signs 65 0xa287a8b687b6a2b682b672b6b896b296b985b2858794728395828491958092b8a8b786b7819787b6b8968296b2a5b9859582508292712130a5b68296728365829271328021308296728392713280213082967283927132802130829672839271328021308296927132802130829692713280213087b68296328086b7829692712130) = box12263_10_gram3_run64 :=
  run_from_eq row12263Orientation.signs 32 33 0xa287a8b687b6a2b682b672b6b896b296b985b2858794728395828491958092b8a8b786b7819787b6b8968296b2a5b9859582508292712130a5b68296728365829271328021308296728392713280213082967283927132802130829672839271328021308296927132802130829692713280213087b68296328086b7829692712130 box12263_10_gram3_run0_eq (run_from_eq row12263Orientation.signs 32 1 0xa287a8b687b6a2b682b672b6b896b296b985b2858794728395828491958092b8a8b786b7819787b6b8968296b2a5b9859582508292712130a5b68296728365829271 box12263_10_gram3_run32_eq (box12263_10_gram3_run64_eq))

def box12263_10_gram3 : Tree 12 := .close 65 0xa287a8b687b6a2b682b672b6b896b296b985b2858794728395828491958092b8a8b786b7819787b6b8968296b2a5b9859582508292712130a5b68296728365829271328021308296728392713280213082967283927132802130829672839271328021308296927132802130829692713280213087b68296328086b7829692712130
private theorem box12263_10_gram3_checked : box12263_10_gram3.checkToFrom row12263Orientation.signs (fun _ => false) box12263_10_gram1_right = true :=
  Tree.checkToFrom_close_eq box12263_10_gram3_run (by decide +kernel)

def box12263_10_gram1 : Tree 12 := .split 34 0x3280829692712130328082969271213032808296927121303280829692719041403121304310403132804310829692714031213043104031328043106398829640314310 8 11 (-116128698489512) box12263_10_gram2 box12263_10_gram3
private theorem box12263_10_gram1_checked : box12263_10_gram1.checkToFrom row12263Orientation.signs (fun _ => false) box12263_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box12263_10_gram1_run box12263_10_gram1_left_eq box12263_10_gram1_right_eq box12263_10_gram2_checked box12263_10_gram3_checked

private def box12263_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_10_gram0_right.bind (run row12263Orientation.signs 5 0x43104031431040314310))).map Grid.toRows)
private def box12263_10_gram4_run0 : Option (Grid 12) := box12263_10_gram4_run0Rows.map Grid.ofRows
private theorem box12263_10_gram4_run0_eq : (box12263_10_gram0_right.bind (run row12263Orientation.signs 5 0x43104031431040314310)) = box12263_10_gram4_run0 := by decide +kernel

private theorem box12263_10_gram4_run : box12263_10_gram0_right.bind (run row12263Orientation.signs 5 0x43104031431040314310) = box12263_10_gram4_run0 :=
  box12263_10_gram4_run0_eq

private def box12263_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_10_gram4_run0 0 0 8 11 (-116128698489512) false).map Grid.toRows)
private def box12263_10_gram4_left : Option (Grid 12) := box12263_10_gram4_leftRows.map Grid.ofRows
private theorem box12263_10_gram4_left_eq : splitChild? row12263Orientation.signs box12263_10_gram4_run0 0 0 8 11 (-116128698489512) false = box12263_10_gram4_left := by decide +kernel

private def box12263_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_10_gram4_run0 0 0 8 11 (-116128698489512) true).map Grid.toRows)
private def box12263_10_gram4_right : Option (Grid 12) := box12263_10_gram4_rightRows.map Grid.ofRows
private theorem box12263_10_gram4_right_eq : splitChild? row12263Orientation.signs box12263_10_gram4_run0 0 0 8 11 (-116128698489512) true = box12263_10_gram4_right := by decide +kernel

private def box12263_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_10_gram4_left.bind (run row12263Orientation.signs 1 0x82b5))).map Grid.toRows)
private def box12263_10_gram5_run0 : Option (Grid 12) := box12263_10_gram5_run0Rows.map Grid.ofRows
private theorem box12263_10_gram5_run0_eq : (box12263_10_gram4_left.bind (run row12263Orientation.signs 1 0x82b5)) = box12263_10_gram5_run0 := by decide +kernel

private theorem box12263_10_gram5_run : box12263_10_gram4_left.bind (run row12263Orientation.signs 1 0x82b5) = box12263_10_gram5_run0 :=
  box12263_10_gram5_run0_eq

private def box12263_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_10_gram5_run0 0 0 6 8 (-70267208676881) false).map Grid.toRows)
private def box12263_10_gram5_left : Option (Grid 12) := box12263_10_gram5_leftRows.map Grid.ofRows
private theorem box12263_10_gram5_left_eq : splitChild? row12263Orientation.signs box12263_10_gram5_run0 0 0 6 8 (-70267208676881) false = box12263_10_gram5_left := by decide +kernel

private def box12263_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_10_gram5_run0 0 0 6 8 (-70267208676881) true).map Grid.toRows)
private def box12263_10_gram5_right : Option (Grid 12) := box12263_10_gram5_rightRows.map Grid.ofRows
private theorem box12263_10_gram5_right_eq : splitChild? row12263Orientation.signs box12263_10_gram5_run0 0 0 6 8 (-70267208676881) true = box12263_10_gram5_right := by decide +kernel

private def box12263_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_10_gram5_left.bind (run row12263Orientation.signs 1 0x8296))).map Grid.toRows)
private def box12263_10_gram6_run0 : Option (Grid 12) := box12263_10_gram6_run0Rows.map Grid.ofRows
private theorem box12263_10_gram6_run0_eq : (box12263_10_gram5_left.bind (run row12263Orientation.signs 1 0x8296)) = box12263_10_gram6_run0 := by decide +kernel

private theorem box12263_10_gram6_run : box12263_10_gram5_left.bind (run row12263Orientation.signs 1 0x8296) = box12263_10_gram6_run0 :=
  box12263_10_gram6_run0_eq

private def box12263_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_10_gram6_run0 0 0 8 11 (-161990188302143) false).map Grid.toRows)
private def box12263_10_gram6_left : Option (Grid 12) := box12263_10_gram6_leftRows.map Grid.ofRows
private theorem box12263_10_gram6_left_eq : splitChild? row12263Orientation.signs box12263_10_gram6_run0 0 0 8 11 (-161990188302143) false = box12263_10_gram6_left := by decide +kernel

private def box12263_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_10_gram6_run0 0 0 8 11 (-161990188302143) true).map Grid.toRows)
private def box12263_10_gram6_right : Option (Grid 12) := box12263_10_gram6_rightRows.map Grid.ofRows
private theorem box12263_10_gram6_right_eq : splitChild? row12263Orientation.signs box12263_10_gram6_run0 0 0 8 11 (-161990188302143) true = box12263_10_gram6_right := by decide +kernel

private def box12263_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_10_gram6_left.bind (run row12263Orientation.signs 18 0x219661949174617321737192637291727291927197212130321072ba2197928682b5b285))).map Grid.toRows)
private def box12263_10_gram7_run0 : Option (Grid 12) := box12263_10_gram7_run0Rows.map Grid.ofRows
private theorem box12263_10_gram7_run0_eq : (box12263_10_gram6_left.bind (run row12263Orientation.signs 18 0x219661949174617321737192637291727291927197212130321072ba2197928682b5b285)) = box12263_10_gram7_run0 := by decide +kernel

private theorem box12263_10_gram7_run : box12263_10_gram6_left.bind (run row12263Orientation.signs 18 0x219661949174617321737192637291727291927197212130321072ba2197928682b5b285) = box12263_10_gram7_run0 :=
  box12263_10_gram7_run0_eq

def box12263_10_gram7 : Tree 12 := .close 18 0x219661949174617321737192637291727291927197212130321072ba2197928682b5b285
private theorem box12263_10_gram7_checked : box12263_10_gram7.checkToFrom row12263Orientation.signs (fun _ => false) box12263_10_gram6_left = true :=
  Tree.checkToFrom_close_eq box12263_10_gram7_run (by decide +kernel)

private def box12263_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_10_gram6_right.bind (run row12263Orientation.signs 2 0xa8b787b6))).map Grid.toRows)
private def box12263_10_gram8_run0 : Option (Grid 12) := box12263_10_gram8_run0Rows.map Grid.ofRows
private theorem box12263_10_gram8_run0_eq : (box12263_10_gram6_right.bind (run row12263Orientation.signs 2 0xa8b787b6)) = box12263_10_gram8_run0 := by decide +kernel

private theorem box12263_10_gram8_run : box12263_10_gram6_right.bind (run row12263Orientation.signs 2 0xa8b787b6) = box12263_10_gram8_run0 :=
  box12263_10_gram8_run0_eq

private def box12263_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_10_gram8_run0 0 0 6 8 (-93197953583197) false).map Grid.toRows)
private def box12263_10_gram8_left : Option (Grid 12) := box12263_10_gram8_leftRows.map Grid.ofRows
private theorem box12263_10_gram8_left_eq : splitChild? row12263Orientation.signs box12263_10_gram8_run0 0 0 6 8 (-93197953583197) false = box12263_10_gram8_left := by decide +kernel

private def box12263_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_10_gram8_run0 0 0 6 8 (-93197953583197) true).map Grid.toRows)
private def box12263_10_gram8_right : Option (Grid 12) := box12263_10_gram8_rightRows.map Grid.ofRows
private theorem box12263_10_gram8_right_eq : splitChild? row12263Orientation.signs box12263_10_gram8_run0 0 0 6 8 (-93197953583197) true = box12263_10_gram8_right := by decide +kernel

private def box12263_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_10_gram8_left.bind (run row12263Orientation.signs 15 0x217661949174617321737192637291727291927121303210219772969286))).map Grid.toRows)
private def box12263_10_gram9_run0 : Option (Grid 12) := box12263_10_gram9_run0Rows.map Grid.ofRows
private theorem box12263_10_gram9_run0_eq : (box12263_10_gram8_left.bind (run row12263Orientation.signs 15 0x217661949174617321737192637291727291927121303210219772969286)) = box12263_10_gram9_run0 := by decide +kernel

private theorem box12263_10_gram9_run : box12263_10_gram8_left.bind (run row12263Orientation.signs 15 0x217661949174617321737192637291727291927121303210219772969286) = box12263_10_gram9_run0 :=
  box12263_10_gram9_run0_eq

def box12263_10_gram9 : Tree 12 := .close 15 0x217661949174617321737192637291727291927121303210219772969286
private theorem box12263_10_gram9_checked : box12263_10_gram9.checkToFrom row12263Orientation.signs (fun _ => false) box12263_10_gram8_left = true :=
  Tree.checkToFrom_close_eq box12263_10_gram9_run (by decide +kernel)

private theorem box12263_10_gram10_run : box12263_10_gram8_right.bind (run row12263Orientation.signs 0 0x0) = box12263_10_gram8_right :=
  run_from_zero row12263Orientation.signs 0 box12263_10_gram8_right

private def box12263_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_10_gram8_right 0 0 8 11 (-139059443395828) false).map Grid.toRows)
private def box12263_10_gram10_left : Option (Grid 12) := box12263_10_gram10_leftRows.map Grid.ofRows
private theorem box12263_10_gram10_left_eq : splitChild? row12263Orientation.signs box12263_10_gram8_right 0 0 8 11 (-139059443395828) false = box12263_10_gram10_left := by decide +kernel

private def box12263_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_10_gram8_right 0 0 8 11 (-139059443395828) true).map Grid.toRows)
private def box12263_10_gram10_right : Option (Grid 12) := box12263_10_gram10_rightRows.map Grid.ofRows
private theorem box12263_10_gram10_right_eq : splitChild? row12263Orientation.signs box12263_10_gram8_right 0 0 8 11 (-139059443395828) true = box12263_10_gram10_right := by decide +kernel

private def box12263_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_10_gram10_left.bind (run row12263Orientation.signs 8 0x312032a82197a8b682b6928682b5b285))).map Grid.toRows)
private def box12263_10_gram11_run0 : Option (Grid 12) := box12263_10_gram11_run0Rows.map Grid.ofRows
private theorem box12263_10_gram11_run0_eq : (box12263_10_gram10_left.bind (run row12263Orientation.signs 8 0x312032a82197a8b682b6928682b5b285)) = box12263_10_gram11_run0 := by decide +kernel

private theorem box12263_10_gram11_run : box12263_10_gram10_left.bind (run row12263Orientation.signs 8 0x312032a82197a8b682b6928682b5b285) = box12263_10_gram11_run0 :=
  box12263_10_gram11_run0_eq

def box12263_10_gram11 : Tree 12 := .close 8 0x312032a82197a8b682b6928682b5b285
private theorem box12263_10_gram11_checked : box12263_10_gram11.checkToFrom row12263Orientation.signs (fun _ => false) box12263_10_gram10_left = true :=
  Tree.checkToFrom_close_eq box12263_10_gram11_run (by decide +kernel)

private def box12263_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_10_gram10_right.bind (run row12263Orientation.signs 10 0x219797b692b672b6b296b986b985b285956265b8))).map Grid.toRows)
private def box12263_10_gram12_run0 : Option (Grid 12) := box12263_10_gram12_run0Rows.map Grid.ofRows
private theorem box12263_10_gram12_run0_eq : (box12263_10_gram10_right.bind (run row12263Orientation.signs 10 0x219797b692b672b6b296b986b985b285956265b8)) = box12263_10_gram12_run0 := by decide +kernel

private theorem box12263_10_gram12_run : box12263_10_gram10_right.bind (run row12263Orientation.signs 10 0x219797b692b672b6b296b986b985b285956265b8) = box12263_10_gram12_run0 :=
  box12263_10_gram12_run0_eq

def box12263_10_gram12 : Tree 12 := .close 10 0x219797b692b672b6b296b986b985b285956265b8
private theorem box12263_10_gram12_checked : box12263_10_gram12.checkToFrom row12263Orientation.signs (fun _ => false) box12263_10_gram10_right = true :=
  Tree.checkToFrom_close_eq box12263_10_gram12_run (by decide +kernel)

def box12263_10_gram10 : Tree 12 := .split 0 0x0 8 11 (-139059443395828) box12263_10_gram11 box12263_10_gram12
private theorem box12263_10_gram10_checked : box12263_10_gram10.checkToFrom row12263Orientation.signs (fun _ => false) box12263_10_gram8_right = true :=
  Tree.checkToFrom_split_eq box12263_10_gram10_run box12263_10_gram10_left_eq box12263_10_gram10_right_eq box12263_10_gram11_checked box12263_10_gram12_checked

def box12263_10_gram8 : Tree 12 := .split 2 0xa8b787b6 6 8 (-93197953583197) box12263_10_gram9 box12263_10_gram10
private theorem box12263_10_gram8_checked : box12263_10_gram8.checkToFrom row12263Orientation.signs (fun _ => false) box12263_10_gram6_right = true :=
  Tree.checkToFrom_split_eq box12263_10_gram8_run box12263_10_gram8_left_eq box12263_10_gram8_right_eq box12263_10_gram9_checked box12263_10_gram10_checked

def box12263_10_gram6 : Tree 12 := .split 1 0x8296 8 11 (-161990188302143) box12263_10_gram7 box12263_10_gram8
private theorem box12263_10_gram6_checked : box12263_10_gram6.checkToFrom row12263Orientation.signs (fun _ => false) box12263_10_gram5_left = true :=
  Tree.checkToFrom_split_eq box12263_10_gram6_run box12263_10_gram6_left_eq box12263_10_gram6_right_eq box12263_10_gram7_checked box12263_10_gram8_checked

private theorem box12263_10_gram13_run : box12263_10_gram5_right.bind (run row12263Orientation.signs 0 0x0) = box12263_10_gram5_right :=
  run_from_zero row12263Orientation.signs 0 box12263_10_gram5_right

private def box12263_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_10_gram5_right 0 0 8 11 (-161990188302143) false).map Grid.toRows)
private def box12263_10_gram13_left : Option (Grid 12) := box12263_10_gram13_leftRows.map Grid.ofRows
private theorem box12263_10_gram13_left_eq : splitChild? row12263Orientation.signs box12263_10_gram5_right 0 0 8 11 (-161990188302143) false = box12263_10_gram13_left := by decide +kernel

private def box12263_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_10_gram5_right 0 0 8 11 (-161990188302143) true).map Grid.toRows)
private def box12263_10_gram13_right : Option (Grid 12) := box12263_10_gram13_rightRows.map Grid.ofRows
private theorem box12263_10_gram13_right_eq : splitChild? row12263Orientation.signs box12263_10_gram5_right 0 0 8 11 (-161990188302143) true = box12263_10_gram13_right := by decide +kernel

private theorem box12263_10_gram14_run : box12263_10_gram13_left.bind (run row12263Orientation.signs 0 0x0) = box12263_10_gram13_left :=
  run_from_zero row12263Orientation.signs 0 box12263_10_gram13_left

private def box12263_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_10_gram13_left 0 0 6 8 (-47336463770566) false).map Grid.toRows)
private def box12263_10_gram14_left : Option (Grid 12) := box12263_10_gram14_leftRows.map Grid.ofRows
private theorem box12263_10_gram14_left_eq : splitChild? row12263Orientation.signs box12263_10_gram13_left 0 0 6 8 (-47336463770566) false = box12263_10_gram14_left := by decide +kernel

private def box12263_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_10_gram13_left 0 0 6 8 (-47336463770566) true).map Grid.toRows)
private def box12263_10_gram14_right : Option (Grid 12) := box12263_10_gram14_rightRows.map Grid.ofRows
private theorem box12263_10_gram14_right_eq : splitChild? row12263Orientation.signs box12263_10_gram13_left 0 0 6 8 (-47336463770566) true = box12263_10_gram14_right := by decide +kernel

private theorem box12263_10_gram15_run : box12263_10_gram14_left.bind (run row12263Orientation.signs 0 0x0) = box12263_10_gram14_left :=
  run_from_zero row12263Orientation.signs 0 box12263_10_gram14_left

private def box12263_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_10_gram14_left 0 0 8 11 (-184920933208459) false).map Grid.toRows)
private def box12263_10_gram15_left : Option (Grid 12) := box12263_10_gram15_leftRows.map Grid.ofRows
private theorem box12263_10_gram15_left_eq : splitChild? row12263Orientation.signs box12263_10_gram14_left 0 0 8 11 (-184920933208459) false = box12263_10_gram15_left := by decide +kernel

private def box12263_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_10_gram14_left 0 0 8 11 (-184920933208459) true).map Grid.toRows)
private def box12263_10_gram15_right : Option (Grid 12) := box12263_10_gram15_rightRows.map Grid.ofRows
private theorem box12263_10_gram15_right_eq : splitChild? row12263Orientation.signs box12263_10_gram14_left 0 0 8 11 (-184920933208459) true = box12263_10_gram15_right := by decide +kernel

private def box12263_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_10_gram15_left.bind (run row12263Orientation.signs 18 0x213032102197928682b5b2a59271213032102197a5b6928682b5b2a565a7a5b675b665b8))).map Grid.toRows)
private def box12263_10_gram16_run0 : Option (Grid 12) := box12263_10_gram16_run0Rows.map Grid.ofRows
private theorem box12263_10_gram16_run0_eq : (box12263_10_gram15_left.bind (run row12263Orientation.signs 18 0x213032102197928682b5b2a59271213032102197a5b6928682b5b2a565a7a5b675b665b8)) = box12263_10_gram16_run0 := by decide +kernel

private theorem box12263_10_gram16_run : box12263_10_gram15_left.bind (run row12263Orientation.signs 18 0x213032102197928682b5b2a59271213032102197a5b6928682b5b2a565a7a5b675b665b8) = box12263_10_gram16_run0 :=
  box12263_10_gram16_run0_eq

private def box12263_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_10_gram16_run0 0 0 6 8 (-58801836223724) false).map Grid.toRows)
private def box12263_10_gram16_left : Option (Grid 12) := box12263_10_gram16_leftRows.map Grid.ofRows
private theorem box12263_10_gram16_left_eq : splitChild? row12263Orientation.signs box12263_10_gram16_run0 0 0 6 8 (-58801836223724) false = box12263_10_gram16_left := by decide +kernel

private def box12263_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_10_gram16_run0 0 0 6 8 (-58801836223724) true).map Grid.toRows)
private def box12263_10_gram16_right : Option (Grid 12) := box12263_10_gram16_rightRows.map Grid.ofRows
private theorem box12263_10_gram16_right_eq : splitChild? row12263Orientation.signs box12263_10_gram16_run0 0 0 6 8 (-58801836223724) true = box12263_10_gram16_right := by decide +kernel

private def box12263_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_10_gram16_left.bind (run row12263Orientation.signs 13 0x2173719272919271972121303210219772969286927121303210))).map Grid.toRows)
private def box12263_10_gram17_run0 : Option (Grid 12) := box12263_10_gram17_run0Rows.map Grid.ofRows
private theorem box12263_10_gram17_run0_eq : (box12263_10_gram16_left.bind (run row12263Orientation.signs 13 0x2173719272919271972121303210219772969286927121303210)) = box12263_10_gram17_run0 := by decide +kernel

private theorem box12263_10_gram17_run : box12263_10_gram16_left.bind (run row12263Orientation.signs 13 0x2173719272919271972121303210219772969286927121303210) = box12263_10_gram17_run0 :=
  box12263_10_gram17_run0_eq

def box12263_10_gram17 : Tree 12 := .close 13 0x2173719272919271972121303210219772969286927121303210
private theorem box12263_10_gram17_checked : box12263_10_gram17.checkToFrom row12263Orientation.signs (fun _ => false) box12263_10_gram16_left = true :=
  Tree.checkToFrom_close_eq box12263_10_gram17_run (by decide +kernel)

private def box12263_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_10_gram16_right.bind (run row12263Orientation.signs 25 0x219797b692b672b6b296b986b985b28595627291927121303210219782b6928682b5b285829692712130321065b821979286))).map Grid.toRows)
private def box12263_10_gram18_run0 : Option (Grid 12) := box12263_10_gram18_run0Rows.map Grid.ofRows
private theorem box12263_10_gram18_run0_eq : (box12263_10_gram16_right.bind (run row12263Orientation.signs 25 0x219797b692b672b6b296b986b985b28595627291927121303210219782b6928682b5b285829692712130321065b821979286)) = box12263_10_gram18_run0 := by decide +kernel

private theorem box12263_10_gram18_run : box12263_10_gram16_right.bind (run row12263Orientation.signs 25 0x219797b692b672b6b296b986b985b28595627291927121303210219782b6928682b5b285829692712130321065b821979286) = box12263_10_gram18_run0 :=
  box12263_10_gram18_run0_eq

def box12263_10_gram18 : Tree 12 := .close 25 0x219797b692b672b6b296b986b985b28595627291927121303210219782b6928682b5b285829692712130321065b821979286
private theorem box12263_10_gram18_checked : box12263_10_gram18.checkToFrom row12263Orientation.signs (fun _ => false) box12263_10_gram16_right = true :=
  Tree.checkToFrom_close_eq box12263_10_gram18_run (by decide +kernel)

def box12263_10_gram16 : Tree 12 := .split 18 0x213032102197928682b5b2a59271213032102197a5b6928682b5b2a565a7a5b675b665b8 6 8 (-58801836223724) box12263_10_gram17 box12263_10_gram18
private theorem box12263_10_gram16_checked : box12263_10_gram16.checkToFrom row12263Orientation.signs (fun _ => false) box12263_10_gram15_left = true :=
  Tree.checkToFrom_split_eq box12263_10_gram16_run box12263_10_gram16_left_eq box12263_10_gram16_right_eq box12263_10_gram17_checked box12263_10_gram18_checked

private def box12263_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_10_gram15_right.bind (run row12263Orientation.signs 10 0x928682b5b2a5b985a5869586a8b665b8a8b787b6))).map Grid.toRows)
private def box12263_10_gram19_run0 : Option (Grid 12) := box12263_10_gram19_run0Rows.map Grid.ofRows
private theorem box12263_10_gram19_run0_eq : (box12263_10_gram15_right.bind (run row12263Orientation.signs 10 0x928682b5b2a5b985a5869586a8b665b8a8b787b6)) = box12263_10_gram19_run0 := by decide +kernel

private theorem box12263_10_gram19_run : box12263_10_gram15_right.bind (run row12263Orientation.signs 10 0x928682b5b2a5b985a5869586a8b665b8a8b787b6) = box12263_10_gram19_run0 :=
  box12263_10_gram19_run0_eq

private def box12263_10_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_10_gram19_run0 0 0 8 11 (-173455560755301) false).map Grid.toRows)
private def box12263_10_gram19_left : Option (Grid 12) := box12263_10_gram19_leftRows.map Grid.ofRows
private theorem box12263_10_gram19_left_eq : splitChild? row12263Orientation.signs box12263_10_gram19_run0 0 0 8 11 (-173455560755301) false = box12263_10_gram19_left := by decide +kernel

private def box12263_10_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_10_gram19_run0 0 0 8 11 (-173455560755301) true).map Grid.toRows)
private def box12263_10_gram19_right : Option (Grid 12) := box12263_10_gram19_rightRows.map Grid.ofRows
private theorem box12263_10_gram19_right_eq : splitChild? row12263Orientation.signs box12263_10_gram19_run0 0 0 8 11 (-173455560755301) true = box12263_10_gram19_right := by decide +kernel

private def box12263_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_10_gram19_left.bind (run row12263Orientation.signs 14 0x82b6b285826582a3321065b82197a8b697b672b6b296b986928682b5))).map Grid.toRows)
private def box12263_10_gram20_run0 : Option (Grid 12) := box12263_10_gram20_run0Rows.map Grid.ofRows
private theorem box12263_10_gram20_run0_eq : (box12263_10_gram19_left.bind (run row12263Orientation.signs 14 0x82b6b285826582a3321065b82197a8b697b672b6b296b986928682b5)) = box12263_10_gram20_run0 := by decide +kernel

private theorem box12263_10_gram20_run : box12263_10_gram19_left.bind (run row12263Orientation.signs 14 0x82b6b285826582a3321065b82197a8b697b672b6b296b986928682b5) = box12263_10_gram20_run0 :=
  box12263_10_gram20_run0_eq

def box12263_10_gram20 : Tree 12 := .close 14 0x82b6b285826582a3321065b82197a8b697b672b6b296b986928682b5
private theorem box12263_10_gram20_checked : box12263_10_gram20.checkToFrom row12263Orientation.signs (fun _ => false) box12263_10_gram19_left = true :=
  Tree.checkToFrom_close_eq box12263_10_gram20_run (by decide +kernel)

private def box12263_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_10_gram19_right.bind (run row12263Orientation.signs 10 0xb28682b5b28582a33210219772b6b296b986b985))).map Grid.toRows)
private def box12263_10_gram21_run0 : Option (Grid 12) := box12263_10_gram21_run0Rows.map Grid.ofRows
private theorem box12263_10_gram21_run0_eq : (box12263_10_gram19_right.bind (run row12263Orientation.signs 10 0xb28682b5b28582a33210219772b6b296b986b985)) = box12263_10_gram21_run0 := by decide +kernel

private theorem box12263_10_gram21_run : box12263_10_gram19_right.bind (run row12263Orientation.signs 10 0xb28682b5b28582a33210219772b6b296b986b985) = box12263_10_gram21_run0 :=
  box12263_10_gram21_run0_eq

def box12263_10_gram21 : Tree 12 := .close 10 0xb28682b5b28582a33210219772b6b296b986b985
private theorem box12263_10_gram21_checked : box12263_10_gram21.checkToFrom row12263Orientation.signs (fun _ => false) box12263_10_gram19_right = true :=
  Tree.checkToFrom_close_eq box12263_10_gram21_run (by decide +kernel)

def box12263_10_gram19 : Tree 12 := .split 10 0x928682b5b2a5b985a5869586a8b665b8a8b787b6 8 11 (-173455560755301) box12263_10_gram20 box12263_10_gram21
private theorem box12263_10_gram19_checked : box12263_10_gram19.checkToFrom row12263Orientation.signs (fun _ => false) box12263_10_gram15_right = true :=
  Tree.checkToFrom_split_eq box12263_10_gram19_run box12263_10_gram19_left_eq box12263_10_gram19_right_eq box12263_10_gram20_checked box12263_10_gram21_checked

def box12263_10_gram15 : Tree 12 := .split 0 0x0 8 11 (-184920933208459) box12263_10_gram16 box12263_10_gram19
private theorem box12263_10_gram15_checked : box12263_10_gram15.checkToFrom row12263Orientation.signs (fun _ => false) box12263_10_gram14_left = true :=
  Tree.checkToFrom_split_eq box12263_10_gram15_run box12263_10_gram15_left_eq box12263_10_gram15_right_eq box12263_10_gram16_checked box12263_10_gram19_checked

private theorem box12263_10_gram22_run : box12263_10_gram14_right.bind (run row12263Orientation.signs 0 0x0) = box12263_10_gram14_right :=
  run_from_zero row12263Orientation.signs 0 box12263_10_gram14_right

private def box12263_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_10_gram14_right 0 0 8 11 (-184920933208459) false).map Grid.toRows)
private def box12263_10_gram22_left : Option (Grid 12) := box12263_10_gram22_leftRows.map Grid.ofRows
private theorem box12263_10_gram22_left_eq : splitChild? row12263Orientation.signs box12263_10_gram14_right 0 0 8 11 (-184920933208459) false = box12263_10_gram22_left := by decide +kernel

private def box12263_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_10_gram14_right 0 0 8 11 (-184920933208459) true).map Grid.toRows)
private def box12263_10_gram22_right : Option (Grid 12) := box12263_10_gram22_rightRows.map Grid.ofRows
private theorem box12263_10_gram22_right_eq : splitChild? row12263Orientation.signs box12263_10_gram14_right 0 0 8 11 (-184920933208459) true = box12263_10_gram22_right := by decide +kernel

private def box12263_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_10_gram22_left.bind (run row12263Orientation.signs 1 0x82b5))).map Grid.toRows)
private def box12263_10_gram23_run0 : Option (Grid 12) := box12263_10_gram23_run0Rows.map Grid.ofRows
private theorem box12263_10_gram23_run0_eq : (box12263_10_gram22_left.bind (run row12263Orientation.signs 1 0x82b5)) = box12263_10_gram23_run0 := by decide +kernel

private theorem box12263_10_gram23_run : box12263_10_gram22_left.bind (run row12263Orientation.signs 1 0x82b5) = box12263_10_gram23_run0 :=
  box12263_10_gram23_run0_eq

private def box12263_10_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_10_gram23_run0 0 0 6 8 (-35871091317408) false).map Grid.toRows)
private def box12263_10_gram23_left : Option (Grid 12) := box12263_10_gram23_leftRows.map Grid.ofRows
private theorem box12263_10_gram23_left_eq : splitChild? row12263Orientation.signs box12263_10_gram23_run0 0 0 6 8 (-35871091317408) false = box12263_10_gram23_left := by decide +kernel

private def box12263_10_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_10_gram23_run0 0 0 6 8 (-35871091317408) true).map Grid.toRows)
private def box12263_10_gram23_right : Option (Grid 12) := box12263_10_gram23_rightRows.map Grid.ofRows
private theorem box12263_10_gram23_right_eq : splitChild? row12263Orientation.signs box12263_10_gram23_run0 0 0 6 8 (-35871091317408) true = box12263_10_gram23_right := by decide +kernel

private def box12263_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_10_gram23_left.bind (run row12263Orientation.signs 2 0x75b665b8))).map Grid.toRows)
private def box12263_10_gram24_run0 : Option (Grid 12) := box12263_10_gram24_run0Rows.map Grid.ofRows
private theorem box12263_10_gram24_run0_eq : (box12263_10_gram23_left.bind (run row12263Orientation.signs 2 0x75b665b8)) = box12263_10_gram24_run0 := by decide +kernel

private theorem box12263_10_gram24_run : box12263_10_gram23_left.bind (run row12263Orientation.signs 2 0x75b665b8) = box12263_10_gram24_run0 :=
  box12263_10_gram24_run0_eq

private def box12263_10_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_10_gram24_run0 0 0 8 11 (-196386305661617) false).map Grid.toRows)
private def box12263_10_gram24_left : Option (Grid 12) := box12263_10_gram24_leftRows.map Grid.ofRows
private theorem box12263_10_gram24_left_eq : splitChild? row12263Orientation.signs box12263_10_gram24_run0 0 0 8 11 (-196386305661617) false = box12263_10_gram24_left := by decide +kernel

private def box12263_10_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_10_gram24_run0 0 0 8 11 (-196386305661617) true).map Grid.toRows)
private def box12263_10_gram24_right : Option (Grid 12) := box12263_10_gram24_rightRows.map Grid.ofRows
private theorem box12263_10_gram24_right_eq : splitChild? row12263Orientation.signs box12263_10_gram24_run0 0 0 8 11 (-196386305661617) true = box12263_10_gram24_right := by decide +kernel

private def box12263_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_10_gram24_left.bind (run row12263Orientation.signs 9 0x312032a821979286826565b8a8b787b687b5))).map Grid.toRows)
private def box12263_10_gram25_run0 : Option (Grid 12) := box12263_10_gram25_run0Rows.map Grid.ofRows
private theorem box12263_10_gram25_run0_eq : (box12263_10_gram24_left.bind (run row12263Orientation.signs 9 0x312032a821979286826565b8a8b787b687b5)) = box12263_10_gram25_run0 := by decide +kernel

private theorem box12263_10_gram25_run : box12263_10_gram24_left.bind (run row12263Orientation.signs 9 0x312032a821979286826565b8a8b787b687b5) = box12263_10_gram25_run0 :=
  box12263_10_gram25_run0_eq

def box12263_10_gram25 : Tree 12 := .close 9 0x312032a821979286826565b8a8b787b687b5
private theorem box12263_10_gram25_checked : box12263_10_gram25.checkToFrom row12263Orientation.signs (fun _ => false) box12263_10_gram24_left = true :=
  Tree.checkToFrom_close_eq box12263_10_gram25_run (by decide +kernel)

private def box12263_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_10_gram24_right.bind (run row12263Orientation.signs 9 0x321032a82197a8b69286826565b8a8b787b6))).map Grid.toRows)
private def box12263_10_gram26_run0 : Option (Grid 12) := box12263_10_gram26_run0Rows.map Grid.ofRows
private theorem box12263_10_gram26_run0_eq : (box12263_10_gram24_right.bind (run row12263Orientation.signs 9 0x321032a82197a8b69286826565b8a8b787b6)) = box12263_10_gram26_run0 := by decide +kernel

private theorem box12263_10_gram26_run : box12263_10_gram24_right.bind (run row12263Orientation.signs 9 0x321032a82197a8b69286826565b8a8b787b6) = box12263_10_gram26_run0 :=
  box12263_10_gram26_run0_eq

def box12263_10_gram26 : Tree 12 := .close 9 0x321032a82197a8b69286826565b8a8b787b6
private theorem box12263_10_gram26_checked : box12263_10_gram26.checkToFrom row12263Orientation.signs (fun _ => false) box12263_10_gram24_right = true :=
  Tree.checkToFrom_close_eq box12263_10_gram26_run (by decide +kernel)

def box12263_10_gram24 : Tree 12 := .split 2 0x75b665b8 8 11 (-196386305661617) box12263_10_gram25 box12263_10_gram26
private theorem box12263_10_gram24_checked : box12263_10_gram24.checkToFrom row12263Orientation.signs (fun _ => false) box12263_10_gram23_left = true :=
  Tree.checkToFrom_split_eq box12263_10_gram24_run box12263_10_gram24_left_eq box12263_10_gram24_right_eq box12263_10_gram25_checked box12263_10_gram26_checked

private def box12263_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_10_gram23_right.bind (run row12263Orientation.signs 32 0x312032a82197a8b697b672b6b286a28682b5b2a5b98591749271213032a8a8b797b687b6a5b672b687a69586b286b985826565b86598a8b7a8b687b68796b98695866582))).map Grid.toRows)
private def box12263_10_gram27_run0 : Option (Grid 12) := box12263_10_gram27_run0Rows.map Grid.ofRows
private theorem box12263_10_gram27_run0_eq : (box12263_10_gram23_right.bind (run row12263Orientation.signs 32 0x312032a82197a8b697b672b6b286a28682b5b2a5b98591749271213032a8a8b797b687b6a5b672b687a69586b286b985826565b86598a8b7a8b687b68796b98695866582)) = box12263_10_gram27_run0 := by decide +kernel

private def box12263_10_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_10_gram27_run0.bind (run row12263Orientation.signs 2 0x312032a8))).map Grid.toRows)
private def box12263_10_gram27_run32 : Option (Grid 12) := box12263_10_gram27_run32Rows.map Grid.ofRows
private theorem box12263_10_gram27_run32_eq : (box12263_10_gram27_run0.bind (run row12263Orientation.signs 2 0x312032a8)) = box12263_10_gram27_run32 := by decide +kernel

private theorem box12263_10_gram27_run : box12263_10_gram23_right.bind (run row12263Orientation.signs 34 0x312032a82197a8b697b672b6b286a28682b5b2a5b98591749271213032a8a8b797b687b6a5b672b687a69586b286b985826565b86598a8b7a8b687b68796b98695866582) = box12263_10_gram27_run32 :=
  run_from_eq row12263Orientation.signs 32 2 0x312032a82197a8b697b672b6b286a28682b5b2a5b98591749271213032a8a8b797b687b6a5b672b687a69586b286b985826565b86598a8b7a8b687b68796b98695866582 box12263_10_gram27_run0_eq (box12263_10_gram27_run32_eq)

def box12263_10_gram27 : Tree 12 := .close 34 0x312032a82197a8b697b672b6b286a28682b5b2a5b98591749271213032a8a8b797b687b6a5b672b687a69586b286b985826565b86598a8b7a8b687b68796b98695866582
private theorem box12263_10_gram27_checked : box12263_10_gram27.checkToFrom row12263Orientation.signs (fun _ => false) box12263_10_gram23_right = true :=
  Tree.checkToFrom_close_eq box12263_10_gram27_run (by decide +kernel)

def box12263_10_gram23 : Tree 12 := .split 1 0x82b5 6 8 (-35871091317408) box12263_10_gram24 box12263_10_gram27
private theorem box12263_10_gram23_checked : box12263_10_gram23.checkToFrom row12263Orientation.signs (fun _ => false) box12263_10_gram22_left = true :=
  Tree.checkToFrom_split_eq box12263_10_gram23_run box12263_10_gram23_left_eq box12263_10_gram23_right_eq box12263_10_gram24_checked box12263_10_gram27_checked

private def box12263_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_10_gram22_right.bind (run row12263Orientation.signs 21 0x321032a8219772b6b296a28682b5b2a5b98595629271213032a872b6b286826565a8a8b665b8a8b787b6))).map Grid.toRows)
private def box12263_10_gram28_run0 : Option (Grid 12) := box12263_10_gram28_run0Rows.map Grid.ofRows
private theorem box12263_10_gram28_run0_eq : (box12263_10_gram22_right.bind (run row12263Orientation.signs 21 0x321032a8219772b6b296a28682b5b2a5b98595629271213032a872b6b286826565a8a8b665b8a8b787b6)) = box12263_10_gram28_run0 := by decide +kernel

private theorem box12263_10_gram28_run : box12263_10_gram22_right.bind (run row12263Orientation.signs 21 0x321032a8219772b6b296a28682b5b2a5b98595629271213032a872b6b286826565a8a8b665b8a8b787b6) = box12263_10_gram28_run0 :=
  box12263_10_gram28_run0_eq

def box12263_10_gram28 : Tree 12 := .close 21 0x321032a8219772b6b296a28682b5b2a5b98595629271213032a872b6b286826565a8a8b665b8a8b787b6
private theorem box12263_10_gram28_checked : box12263_10_gram28.checkToFrom row12263Orientation.signs (fun _ => false) box12263_10_gram22_right = true :=
  Tree.checkToFrom_close_eq box12263_10_gram28_run (by decide +kernel)

def box12263_10_gram22 : Tree 12 := .split 0 0x0 8 11 (-184920933208459) box12263_10_gram23 box12263_10_gram28
private theorem box12263_10_gram22_checked : box12263_10_gram22.checkToFrom row12263Orientation.signs (fun _ => false) box12263_10_gram14_right = true :=
  Tree.checkToFrom_split_eq box12263_10_gram22_run box12263_10_gram22_left_eq box12263_10_gram22_right_eq box12263_10_gram23_checked box12263_10_gram28_checked

def box12263_10_gram14 : Tree 12 := .split 0 0x0 6 8 (-47336463770566) box12263_10_gram15 box12263_10_gram22
private theorem box12263_10_gram14_checked : box12263_10_gram14.checkToFrom row12263Orientation.signs (fun _ => false) box12263_10_gram13_left = true :=
  Tree.checkToFrom_split_eq box12263_10_gram14_run box12263_10_gram14_left_eq box12263_10_gram14_right_eq box12263_10_gram15_checked box12263_10_gram22_checked

private def box12263_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_10_gram13_right.bind (run row12263Orientation.signs 2 0xa8b787b6))).map Grid.toRows)
private def box12263_10_gram29_run0 : Option (Grid 12) := box12263_10_gram29_run0Rows.map Grid.ofRows
private theorem box12263_10_gram29_run0_eq : (box12263_10_gram13_right.bind (run row12263Orientation.signs 2 0xa8b787b6)) = box12263_10_gram29_run0 := by decide +kernel

private theorem box12263_10_gram29_run : box12263_10_gram13_right.bind (run row12263Orientation.signs 2 0xa8b787b6) = box12263_10_gram29_run0 :=
  box12263_10_gram29_run0_eq

private def box12263_10_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_10_gram29_run0 0 0 6 8 (-47336463770566) false).map Grid.toRows)
private def box12263_10_gram29_left : Option (Grid 12) := box12263_10_gram29_leftRows.map Grid.ofRows
private theorem box12263_10_gram29_left_eq : splitChild? row12263Orientation.signs box12263_10_gram29_run0 0 0 6 8 (-47336463770566) false = box12263_10_gram29_left := by decide +kernel

private def box12263_10_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_10_gram29_run0 0 0 6 8 (-47336463770566) true).map Grid.toRows)
private def box12263_10_gram29_right : Option (Grid 12) := box12263_10_gram29_rightRows.map Grid.ofRows
private theorem box12263_10_gram29_right_eq : splitChild? row12263Orientation.signs box12263_10_gram29_run0 0 0 6 8 (-47336463770566) true = box12263_10_gram29_right := by decide +kernel

private def box12263_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_10_gram29_left.bind (run row12263Orientation.signs 4 0x958665b865a8a8b6))).map Grid.toRows)
private def box12263_10_gram30_run0 : Option (Grid 12) := box12263_10_gram30_run0Rows.map Grid.ofRows
private theorem box12263_10_gram30_run0_eq : (box12263_10_gram29_left.bind (run row12263Orientation.signs 4 0x958665b865a8a8b6)) = box12263_10_gram30_run0 := by decide +kernel

private theorem box12263_10_gram30_run : box12263_10_gram29_left.bind (run row12263Orientation.signs 4 0x958665b865a8a8b6) = box12263_10_gram30_run0 :=
  box12263_10_gram30_run0_eq

private def box12263_10_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_10_gram30_run0 0 0 8 11 (-139059443395828) false).map Grid.toRows)
private def box12263_10_gram30_left : Option (Grid 12) := box12263_10_gram30_leftRows.map Grid.ofRows
private theorem box12263_10_gram30_left_eq : splitChild? row12263Orientation.signs box12263_10_gram30_run0 0 0 8 11 (-139059443395828) false = box12263_10_gram30_left := by decide +kernel

private def box12263_10_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_10_gram30_run0 0 0 8 11 (-139059443395828) true).map Grid.toRows)
private def box12263_10_gram30_right : Option (Grid 12) := box12263_10_gram30_rightRows.map Grid.ofRows
private theorem box12263_10_gram30_right_eq : splitChild? row12263Orientation.signs box12263_10_gram30_run0 0 0 8 11 (-139059443395828) true = box12263_10_gram30_right := by decide +kernel

private def box12263_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_10_gram30_left.bind (run row12263Orientation.signs 15 0x219772b6b2967296928682b5927121303210219797b672b6b296b986b985))).map Grid.toRows)
private def box12263_10_gram31_run0 : Option (Grid 12) := box12263_10_gram31_run0Rows.map Grid.ofRows
private theorem box12263_10_gram31_run0_eq : (box12263_10_gram30_left.bind (run row12263Orientation.signs 15 0x219772b6b2967296928682b5927121303210219797b672b6b296b986b985)) = box12263_10_gram31_run0 := by decide +kernel

private theorem box12263_10_gram31_run : box12263_10_gram30_left.bind (run row12263Orientation.signs 15 0x219772b6b2967296928682b5927121303210219797b672b6b296b986b985) = box12263_10_gram31_run0 :=
  box12263_10_gram31_run0_eq

def box12263_10_gram31 : Tree 12 := .close 15 0x219772b6b2967296928682b5927121303210219797b672b6b296b986b985
private theorem box12263_10_gram31_checked : box12263_10_gram31.checkToFrom row12263Orientation.signs (fun _ => false) box12263_10_gram30_left = true :=
  Tree.checkToFrom_close_eq box12263_10_gram31_run (by decide +kernel)

private def box12263_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_10_gram30_right.bind (run row12263Orientation.signs 13 0xb296928682b5b28582a3927121303210219772b6b296b986b985))).map Grid.toRows)
private def box12263_10_gram32_run0 : Option (Grid 12) := box12263_10_gram32_run0Rows.map Grid.ofRows
private theorem box12263_10_gram32_run0_eq : (box12263_10_gram30_right.bind (run row12263Orientation.signs 13 0xb296928682b5b28582a3927121303210219772b6b296b986b985)) = box12263_10_gram32_run0 := by decide +kernel

private theorem box12263_10_gram32_run : box12263_10_gram30_right.bind (run row12263Orientation.signs 13 0xb296928682b5b28582a3927121303210219772b6b296b986b985) = box12263_10_gram32_run0 :=
  box12263_10_gram32_run0_eq

def box12263_10_gram32 : Tree 12 := .close 13 0xb296928682b5b28582a3927121303210219772b6b296b986b985
private theorem box12263_10_gram32_checked : box12263_10_gram32.checkToFrom row12263Orientation.signs (fun _ => false) box12263_10_gram30_right = true :=
  Tree.checkToFrom_close_eq box12263_10_gram32_run (by decide +kernel)

def box12263_10_gram30 : Tree 12 := .split 4 0x958665b865a8a8b6 8 11 (-139059443395828) box12263_10_gram31 box12263_10_gram32
private theorem box12263_10_gram30_checked : box12263_10_gram30.checkToFrom row12263Orientation.signs (fun _ => false) box12263_10_gram29_left = true :=
  Tree.checkToFrom_split_eq box12263_10_gram30_run box12263_10_gram30_left_eq box12263_10_gram30_right_eq box12263_10_gram31_checked box12263_10_gram32_checked

private def box12263_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_10_gram29_right.bind (run row12263Orientation.signs 5 0xb286826565b865a8a8b6))).map Grid.toRows)
private def box12263_10_gram33_run0 : Option (Grid 12) := box12263_10_gram33_run0Rows.map Grid.ofRows
private theorem box12263_10_gram33_run0_eq : (box12263_10_gram29_right.bind (run row12263Orientation.signs 5 0xb286826565b865a8a8b6)) = box12263_10_gram33_run0 := by decide +kernel

private theorem box12263_10_gram33_run : box12263_10_gram29_right.bind (run row12263Orientation.signs 5 0xb286826565b865a8a8b6) = box12263_10_gram33_run0 :=
  box12263_10_gram33_run0_eq

private def box12263_10_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_10_gram33_run0 0 0 8 11 (-139059443395828) false).map Grid.toRows)
private def box12263_10_gram33_left : Option (Grid 12) := box12263_10_gram33_leftRows.map Grid.ofRows
private theorem box12263_10_gram33_left_eq : splitChild? row12263Orientation.signs box12263_10_gram33_run0 0 0 8 11 (-139059443395828) false = box12263_10_gram33_left := by decide +kernel

private def box12263_10_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_10_gram33_run0 0 0 8 11 (-139059443395828) true).map Grid.toRows)
private def box12263_10_gram33_right : Option (Grid 12) := box12263_10_gram33_rightRows.map Grid.ofRows
private theorem box12263_10_gram33_right_eq : splitChild? row12263Orientation.signs box12263_10_gram33_run0 0 0 8 11 (-139059443395828) true = box12263_10_gram33_right := by decide +kernel

private def box12263_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_10_gram33_left.bind (run row12263Orientation.signs 9 0x312032a8219772b6b28682b5a8b6b28682b5))).map Grid.toRows)
private def box12263_10_gram34_run0 : Option (Grid 12) := box12263_10_gram34_run0Rows.map Grid.ofRows
private theorem box12263_10_gram34_run0_eq : (box12263_10_gram33_left.bind (run row12263Orientation.signs 9 0x312032a8219772b6b28682b5a8b6b28682b5)) = box12263_10_gram34_run0 := by decide +kernel

private theorem box12263_10_gram34_run : box12263_10_gram33_left.bind (run row12263Orientation.signs 9 0x312032a8219772b6b28682b5a8b6b28682b5) = box12263_10_gram34_run0 :=
  box12263_10_gram34_run0_eq

def box12263_10_gram34 : Tree 12 := .close 9 0x312032a8219772b6b28682b5a8b6b28682b5
private theorem box12263_10_gram34_checked : box12263_10_gram34.checkToFrom row12263Orientation.signs (fun _ => false) box12263_10_gram33_left = true :=
  Tree.checkToFrom_close_eq box12263_10_gram34_run (by decide +kernel)

private def box12263_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_10_gram33_right.bind (run row12263Orientation.signs 11 0x97212130321032a8219772b6b286826565b865a8a8b6))).map Grid.toRows)
private def box12263_10_gram35_run0 : Option (Grid 12) := box12263_10_gram35_run0Rows.map Grid.ofRows
private theorem box12263_10_gram35_run0_eq : (box12263_10_gram33_right.bind (run row12263Orientation.signs 11 0x97212130321032a8219772b6b286826565b865a8a8b6)) = box12263_10_gram35_run0 := by decide +kernel

private theorem box12263_10_gram35_run : box12263_10_gram33_right.bind (run row12263Orientation.signs 11 0x97212130321032a8219772b6b286826565b865a8a8b6) = box12263_10_gram35_run0 :=
  box12263_10_gram35_run0_eq

def box12263_10_gram35 : Tree 12 := .close 11 0x97212130321032a8219772b6b286826565b865a8a8b6
private theorem box12263_10_gram35_checked : box12263_10_gram35.checkToFrom row12263Orientation.signs (fun _ => false) box12263_10_gram33_right = true :=
  Tree.checkToFrom_close_eq box12263_10_gram35_run (by decide +kernel)

def box12263_10_gram33 : Tree 12 := .split 5 0xb286826565b865a8a8b6 8 11 (-139059443395828) box12263_10_gram34 box12263_10_gram35
private theorem box12263_10_gram33_checked : box12263_10_gram33.checkToFrom row12263Orientation.signs (fun _ => false) box12263_10_gram29_right = true :=
  Tree.checkToFrom_split_eq box12263_10_gram33_run box12263_10_gram33_left_eq box12263_10_gram33_right_eq box12263_10_gram34_checked box12263_10_gram35_checked

def box12263_10_gram29 : Tree 12 := .split 2 0xa8b787b6 6 8 (-47336463770566) box12263_10_gram30 box12263_10_gram33
private theorem box12263_10_gram29_checked : box12263_10_gram29.checkToFrom row12263Orientation.signs (fun _ => false) box12263_10_gram13_right = true :=
  Tree.checkToFrom_split_eq box12263_10_gram29_run box12263_10_gram29_left_eq box12263_10_gram29_right_eq box12263_10_gram30_checked box12263_10_gram33_checked

def box12263_10_gram13 : Tree 12 := .split 0 0x0 8 11 (-161990188302143) box12263_10_gram14 box12263_10_gram29
private theorem box12263_10_gram13_checked : box12263_10_gram13.checkToFrom row12263Orientation.signs (fun _ => false) box12263_10_gram5_right = true :=
  Tree.checkToFrom_split_eq box12263_10_gram13_run box12263_10_gram13_left_eq box12263_10_gram13_right_eq box12263_10_gram14_checked box12263_10_gram29_checked

def box12263_10_gram5 : Tree 12 := .split 1 0x82b5 6 8 (-70267208676881) box12263_10_gram6 box12263_10_gram13
private theorem box12263_10_gram5_checked : box12263_10_gram5.checkToFrom row12263Orientation.signs (fun _ => false) box12263_10_gram4_left = true :=
  Tree.checkToFrom_split_eq box12263_10_gram5_run box12263_10_gram5_left_eq box12263_10_gram5_right_eq box12263_10_gram6_checked box12263_10_gram13_checked

private theorem box12263_10_gram36_run : box12263_10_gram4_right.bind (run row12263Orientation.signs 0 0x0) = box12263_10_gram4_right :=
  run_from_zero row12263Orientation.signs 0 box12263_10_gram4_right

private def box12263_10_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_10_gram4_right 0 0 6 8 (-70267208676881) false).map Grid.toRows)
private def box12263_10_gram36_left : Option (Grid 12) := box12263_10_gram36_leftRows.map Grid.ofRows
private theorem box12263_10_gram36_left_eq : splitChild? row12263Orientation.signs box12263_10_gram4_right 0 0 6 8 (-70267208676881) false = box12263_10_gram36_left := by decide +kernel

private def box12263_10_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_10_gram4_right 0 0 6 8 (-70267208676881) true).map Grid.toRows)
private def box12263_10_gram36_right : Option (Grid 12) := box12263_10_gram36_rightRows.map Grid.ofRows
private theorem box12263_10_gram36_right_eq : splitChild? row12263Orientation.signs box12263_10_gram4_right 0 0 6 8 (-70267208676881) true = box12263_10_gram36_right := by decide +kernel

private def box12263_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_10_gram36_left.bind (run row12263Orientation.signs 2 0xa8b787b6))).map Grid.toRows)
private def box12263_10_gram37_run0 : Option (Grid 12) := box12263_10_gram37_run0Rows.map Grid.ofRows
private theorem box12263_10_gram37_run0_eq : (box12263_10_gram36_left.bind (run row12263Orientation.signs 2 0xa8b787b6)) = box12263_10_gram37_run0 := by decide +kernel

private theorem box12263_10_gram37_run : box12263_10_gram36_left.bind (run row12263Orientation.signs 2 0xa8b787b6) = box12263_10_gram37_run0 :=
  box12263_10_gram37_run0_eq

private def box12263_10_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_10_gram37_run0 0 0 8 11 (-72173551031744) false).map Grid.toRows)
private def box12263_10_gram37_left : Option (Grid 12) := box12263_10_gram37_leftRows.map Grid.ofRows
private theorem box12263_10_gram37_left_eq : splitChild? row12263Orientation.signs box12263_10_gram37_run0 0 0 8 11 (-72173551031744) false = box12263_10_gram37_left := by decide +kernel

private def box12263_10_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_10_gram37_run0 0 0 8 11 (-72173551031744) true).map Grid.toRows)
private def box12263_10_gram37_right : Option (Grid 12) := box12263_10_gram37_rightRows.map Grid.ofRows
private theorem box12263_10_gram37_right_eq : splitChild? row12263Orientation.signs box12263_10_gram37_run0 0 0 8 11 (-72173551031744) true = box12263_10_gram37_right := by decide +kernel

private def box12263_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_10_gram37_left.bind (run row12263Orientation.signs 1 0xa8b6))).map Grid.toRows)
private def box12263_10_gram38_run0 : Option (Grid 12) := box12263_10_gram38_run0Rows.map Grid.ofRows
private theorem box12263_10_gram38_run0_eq : (box12263_10_gram37_left.bind (run row12263Orientation.signs 1 0xa8b6)) = box12263_10_gram38_run0 := by decide +kernel

private theorem box12263_10_gram38_run : box12263_10_gram37_left.bind (run row12263Orientation.signs 1 0xa8b6) = box12263_10_gram38_run0 :=
  box12263_10_gram38_run0_eq

private def box12263_10_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_10_gram38_run0 0 0 6 8 (-93197953583197) false).map Grid.toRows)
private def box12263_10_gram38_left : Option (Grid 12) := box12263_10_gram38_leftRows.map Grid.ofRows
private theorem box12263_10_gram38_left_eq : splitChild? row12263Orientation.signs box12263_10_gram38_run0 0 0 6 8 (-93197953583197) false = box12263_10_gram38_left := by decide +kernel

private def box12263_10_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_10_gram38_run0 0 0 6 8 (-93197953583197) true).map Grid.toRows)
private def box12263_10_gram38_right : Option (Grid 12) := box12263_10_gram38_rightRows.map Grid.ofRows
private theorem box12263_10_gram38_right_eq : splitChild? row12263Orientation.signs box12263_10_gram38_run0 0 0 6 8 (-93197953583197) true = box12263_10_gram38_right := by decide +kernel

private def box12263_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_10_gram38_left.bind (run row12263Orientation.signs 8 0x82a992a8a9b6a8b6a8968296b9869286))).map Grid.toRows)
private def box12263_10_gram39_run0 : Option (Grid 12) := box12263_10_gram39_run0Rows.map Grid.ofRows
private theorem box12263_10_gram39_run0_eq : (box12263_10_gram38_left.bind (run row12263Orientation.signs 8 0x82a992a8a9b6a8b6a8968296b9869286)) = box12263_10_gram39_run0 := by decide +kernel

private theorem box12263_10_gram39_run : box12263_10_gram38_left.bind (run row12263Orientation.signs 8 0x82a992a8a9b6a8b6a8968296b9869286) = box12263_10_gram39_run0 :=
  box12263_10_gram39_run0_eq

def box12263_10_gram39 : Tree 12 := .close 8 0x82a992a8a9b6a8b6a8968296b9869286
private theorem box12263_10_gram39_checked : box12263_10_gram39.checkToFrom row12263Orientation.signs (fun _ => false) box12263_10_gram38_left = true :=
  Tree.checkToFrom_close_eq box12263_10_gram39_run (by decide +kernel)

private def box12263_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_10_gram38_right.bind (run row12263Orientation.signs 11 0xa96464a9649884b7b497a9b687b6b8a687a6a896b986))).map Grid.toRows)
private def box12263_10_gram40_run0 : Option (Grid 12) := box12263_10_gram40_run0Rows.map Grid.ofRows
private theorem box12263_10_gram40_run0_eq : (box12263_10_gram38_right.bind (run row12263Orientation.signs 11 0xa96464a9649884b7b497a9b687b6b8a687a6a896b986)) = box12263_10_gram40_run0 := by decide +kernel

private theorem box12263_10_gram40_run : box12263_10_gram38_right.bind (run row12263Orientation.signs 11 0xa96464a9649884b7b497a9b687b6b8a687a6a896b986) = box12263_10_gram40_run0 :=
  box12263_10_gram40_run0_eq

def box12263_10_gram40 : Tree 12 := .close 11 0xa96464a9649884b7b497a9b687b6b8a687a6a896b986
private theorem box12263_10_gram40_checked : box12263_10_gram40.checkToFrom row12263Orientation.signs (fun _ => false) box12263_10_gram38_right = true :=
  Tree.checkToFrom_close_eq box12263_10_gram40_run (by decide +kernel)

def box12263_10_gram38 : Tree 12 := .split 1 0xa8b6 6 8 (-93197953583197) box12263_10_gram39 box12263_10_gram40
private theorem box12263_10_gram38_checked : box12263_10_gram38.checkToFrom row12263Orientation.signs (fun _ => false) box12263_10_gram37_left = true :=
  Tree.checkToFrom_split_eq box12263_10_gram38_run box12263_10_gram38_left_eq box12263_10_gram38_right_eq box12263_10_gram39_checked box12263_10_gram40_checked

private def box12263_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_10_gram37_right.bind (run row12263Orientation.signs 4 0xa896a9b6a8b6b986))).map Grid.toRows)
private def box12263_10_gram41_run0 : Option (Grid 12) := box12263_10_gram41_run0Rows.map Grid.ofRows
private theorem box12263_10_gram41_run0_eq : (box12263_10_gram37_right.bind (run row12263Orientation.signs 4 0xa896a9b6a8b6b986)) = box12263_10_gram41_run0 := by decide +kernel

private theorem box12263_10_gram41_run : box12263_10_gram37_right.bind (run row12263Orientation.signs 4 0xa896a9b6a8b6b986) = box12263_10_gram41_run0 :=
  box12263_10_gram41_run0_eq

def box12263_10_gram41 : Tree 12 := .close 4 0xa896a9b6a8b6b986
private theorem box12263_10_gram41_checked : box12263_10_gram41.checkToFrom row12263Orientation.signs (fun _ => false) box12263_10_gram37_right = true :=
  Tree.checkToFrom_close_eq box12263_10_gram41_run (by decide +kernel)

def box12263_10_gram37 : Tree 12 := .split 2 0xa8b787b6 8 11 (-72173551031744) box12263_10_gram38 box12263_10_gram41
private theorem box12263_10_gram37_checked : box12263_10_gram37.checkToFrom row12263Orientation.signs (fun _ => false) box12263_10_gram36_left = true :=
  Tree.checkToFrom_split_eq box12263_10_gram37_run box12263_10_gram37_left_eq box12263_10_gram37_right_eq box12263_10_gram38_checked box12263_10_gram41_checked

private def box12263_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_10_gram36_right.bind (run row12263Orientation.signs 2 0xa8b787b6))).map Grid.toRows)
private def box12263_10_gram42_run0 : Option (Grid 12) := box12263_10_gram42_run0Rows.map Grid.ofRows
private theorem box12263_10_gram42_run0_eq : (box12263_10_gram36_right.bind (run row12263Orientation.signs 2 0xa8b787b6)) = box12263_10_gram42_run0 := by decide +kernel

private theorem box12263_10_gram42_run : box12263_10_gram36_right.bind (run row12263Orientation.signs 2 0xa8b787b6) = box12263_10_gram42_run0 :=
  box12263_10_gram42_run0_eq

private def box12263_10_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_10_gram42_run0 0 0 8 11 (-70267208676881) false).map Grid.toRows)
private def box12263_10_gram42_left : Option (Grid 12) := box12263_10_gram42_leftRows.map Grid.ofRows
private theorem box12263_10_gram42_left_eq : splitChild? row12263Orientation.signs box12263_10_gram42_run0 0 0 8 11 (-70267208676881) false = box12263_10_gram42_left := by decide +kernel

private def box12263_10_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_10_gram42_run0 0 0 8 11 (-70267208676881) true).map Grid.toRows)
private def box12263_10_gram42_right : Option (Grid 12) := box12263_10_gram42_rightRows.map Grid.ofRows
private theorem box12263_10_gram42_right_eq : splitChild? row12263Orientation.signs box12263_10_gram42_run0 0 0 8 11 (-70267208676881) true = box12263_10_gram42_right := by decide +kernel

private theorem box12263_10_gram43_run : box12263_10_gram42_left.bind (run row12263Orientation.signs 0 0x0) = box12263_10_gram42_left :=
  run_from_zero row12263Orientation.signs 0 box12263_10_gram42_left

private def box12263_10_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_10_gram42_left 0 0 6 8 (-47336463770566) false).map Grid.toRows)
private def box12263_10_gram43_left : Option (Grid 12) := box12263_10_gram43_leftRows.map Grid.ofRows
private theorem box12263_10_gram43_left_eq : splitChild? row12263Orientation.signs box12263_10_gram42_left 0 0 6 8 (-47336463770566) false = box12263_10_gram43_left := by decide +kernel

private def box12263_10_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_10_gram42_left 0 0 6 8 (-47336463770566) true).map Grid.toRows)
private def box12263_10_gram43_right : Option (Grid 12) := box12263_10_gram43_rightRows.map Grid.ofRows
private theorem box12263_10_gram43_right_eq : splitChild? row12263Orientation.signs box12263_10_gram42_left 0 0 6 8 (-47336463770566) true = box12263_10_gram43_right := by decide +kernel

private def box12263_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_10_gram43_left.bind (run row12263Orientation.signs 18 0xb698b9a6b896b986b985a9b6958665b8a9b7b896b985958665b865a8b8a6a896a986a8b6))).map Grid.toRows)
private def box12263_10_gram44_run0 : Option (Grid 12) := box12263_10_gram44_run0Rows.map Grid.ofRows
private theorem box12263_10_gram44_run0_eq : (box12263_10_gram43_left.bind (run row12263Orientation.signs 18 0xb698b9a6b896b986b985a9b6958665b8a9b7b896b985958665b865a8b8a6a896a986a8b6)) = box12263_10_gram44_run0 := by decide +kernel

private theorem box12263_10_gram44_run : box12263_10_gram43_left.bind (run row12263Orientation.signs 18 0xb698b9a6b896b986b985a9b6958665b8a9b7b896b985958665b865a8b8a6a896a986a8b6) = box12263_10_gram44_run0 :=
  box12263_10_gram44_run0_eq

def box12263_10_gram44 : Tree 12 := .close 18 0xb698b9a6b896b986b985a9b6958665b8a9b7b896b985958665b865a8b8a6a896a986a8b6
private theorem box12263_10_gram44_checked : box12263_10_gram44.checkToFrom row12263Orientation.signs (fun _ => false) box12263_10_gram43_left = true :=
  Tree.checkToFrom_close_eq box12263_10_gram44_run (by decide +kernel)

private def box12263_10_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_10_gram43_right.bind (run row12263Orientation.signs 23 0x43919174b041b49797a6b197a9b6b9a6b2a5b985a9b6a986a58695869286b985b18365b865a8b387a8b687b69586))).map Grid.toRows)
private def box12263_10_gram45_run0 : Option (Grid 12) := box12263_10_gram45_run0Rows.map Grid.ofRows
private theorem box12263_10_gram45_run0_eq : (box12263_10_gram43_right.bind (run row12263Orientation.signs 23 0x43919174b041b49797a6b197a9b6b9a6b2a5b985a9b6a986a58695869286b985b18365b865a8b387a8b687b69586)) = box12263_10_gram45_run0 := by decide +kernel

private theorem box12263_10_gram45_run : box12263_10_gram43_right.bind (run row12263Orientation.signs 23 0x43919174b041b49797a6b197a9b6b9a6b2a5b985a9b6a986a58695869286b985b18365b865a8b387a8b687b69586) = box12263_10_gram45_run0 :=
  box12263_10_gram45_run0_eq

private def box12263_10_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_10_gram45_run0 0 0 8 11 (-93197953583197) false).map Grid.toRows)
private def box12263_10_gram45_left : Option (Grid 12) := box12263_10_gram45_leftRows.map Grid.ofRows
private theorem box12263_10_gram45_left_eq : splitChild? row12263Orientation.signs box12263_10_gram45_run0 0 0 8 11 (-93197953583197) false = box12263_10_gram45_left := by decide +kernel

private def box12263_10_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_10_gram45_run0 0 0 8 11 (-93197953583197) true).map Grid.toRows)
private def box12263_10_gram45_right : Option (Grid 12) := box12263_10_gram45_rightRows.map Grid.ofRows
private theorem box12263_10_gram45_right_eq : splitChild? row12263Orientation.signs box12263_10_gram45_run0 0 0 8 11 (-93197953583197) true = box12263_10_gram45_right := by decide +kernel

private def box12263_10_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_10_gram45_left.bind (run row12263Orientation.signs 21 0xb28682b5b28582733210219772b697a6b28682b5b2a58265a5b365b853b865a8b387a9b6a8b687b6b985))).map Grid.toRows)
private def box12263_10_gram46_run0 : Option (Grid 12) := box12263_10_gram46_run0Rows.map Grid.ofRows
private theorem box12263_10_gram46_run0_eq : (box12263_10_gram45_left.bind (run row12263Orientation.signs 21 0xb28682b5b28582733210219772b697a6b28682b5b2a58265a5b365b853b865a8b387a9b6a8b687b6b985)) = box12263_10_gram46_run0 := by decide +kernel

private theorem box12263_10_gram46_run : box12263_10_gram45_left.bind (run row12263Orientation.signs 21 0xb28682b5b28582733210219772b697a6b28682b5b2a58265a5b365b853b865a8b387a9b6a8b687b6b985) = box12263_10_gram46_run0 :=
  box12263_10_gram46_run0_eq

def box12263_10_gram46 : Tree 12 := .close 21 0xb28682b5b28582733210219772b697a6b28682b5b2a58265a5b365b853b865a8b387a9b6a8b687b6b985
private theorem box12263_10_gram46_checked : box12263_10_gram46.checkToFrom row12263Orientation.signs (fun _ => false) box12263_10_gram45_left = true :=
  Tree.checkToFrom_close_eq box12263_10_gram46_run (by decide +kernel)

private def box12263_10_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_10_gram45_right.bind (run row12263Orientation.signs 32 0xa0949062a0426032923142314031213043103210439742972197a9b672b697a6b2964296a086b98595b3609392719031403121304310321064a993b863b853b8a0b82197b387a9b6a8b687b672b6b2969286b08682b5b9854031))).map Grid.toRows)
private def box12263_10_gram47_run0 : Option (Grid 12) := box12263_10_gram47_run0Rows.map Grid.ofRows
private theorem box12263_10_gram47_run0_eq : (box12263_10_gram45_right.bind (run row12263Orientation.signs 32 0xa0949062a0426032923142314031213043103210439742972197a9b672b697a6b2964296a086b98595b3609392719031403121304310321064a993b863b853b8a0b82197b387a9b6a8b687b672b6b2969286b08682b5b9854031)) = box12263_10_gram47_run0 := by decide +kernel

private def box12263_10_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_10_gram47_run0.bind (run row12263Orientation.signs 13 0xa0949062a0426032923142314031213043103210439742972197))).map Grid.toRows)
private def box12263_10_gram47_run32 : Option (Grid 12) := box12263_10_gram47_run32Rows.map Grid.ofRows
private theorem box12263_10_gram47_run32_eq : (box12263_10_gram47_run0.bind (run row12263Orientation.signs 13 0xa0949062a0426032923142314031213043103210439742972197)) = box12263_10_gram47_run32 := by decide +kernel

private theorem box12263_10_gram47_run : box12263_10_gram45_right.bind (run row12263Orientation.signs 45 0xa0949062a0426032923142314031213043103210439742972197a9b672b697a6b2964296a086b98595b3609392719031403121304310321064a993b863b853b8a0b82197b387a9b6a8b687b672b6b2969286b08682b5b9854031) = box12263_10_gram47_run32 :=
  run_from_eq row12263Orientation.signs 32 13 0xa0949062a0426032923142314031213043103210439742972197a9b672b697a6b2964296a086b98595b3609392719031403121304310321064a993b863b853b8a0b82197b387a9b6a8b687b672b6b2969286b08682b5b9854031 box12263_10_gram47_run0_eq (box12263_10_gram47_run32_eq)

def box12263_10_gram47 : Tree 12 := .close 45 0xa0949062a0426032923142314031213043103210439742972197a9b672b697a6b2964296a086b98595b3609392719031403121304310321064a993b863b853b8a0b82197b387a9b6a8b687b672b6b2969286b08682b5b9854031
private theorem box12263_10_gram47_checked : box12263_10_gram47.checkToFrom row12263Orientation.signs (fun _ => false) box12263_10_gram45_right = true :=
  Tree.checkToFrom_close_eq box12263_10_gram47_run (by decide +kernel)

def box12263_10_gram45 : Tree 12 := .split 23 0x43919174b041b49797a6b197a9b6b9a6b2a5b985a9b6a986a58695869286b985b18365b865a8b387a8b687b69586 8 11 (-93197953583197) box12263_10_gram46 box12263_10_gram47
private theorem box12263_10_gram45_checked : box12263_10_gram45.checkToFrom row12263Orientation.signs (fun _ => false) box12263_10_gram43_right = true :=
  Tree.checkToFrom_split_eq box12263_10_gram45_run box12263_10_gram45_left_eq box12263_10_gram45_right_eq box12263_10_gram46_checked box12263_10_gram47_checked

def box12263_10_gram43 : Tree 12 := .split 0 0x0 6 8 (-47336463770566) box12263_10_gram44 box12263_10_gram45
private theorem box12263_10_gram43_checked : box12263_10_gram43.checkToFrom row12263Orientation.signs (fun _ => false) box12263_10_gram42_left = true :=
  Tree.checkToFrom_split_eq box12263_10_gram43_run box12263_10_gram43_left_eq box12263_10_gram43_right_eq box12263_10_gram44_checked box12263_10_gram45_checked

private def box12263_10_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_10_gram42_right.bind (run row12263Orientation.signs 21 0xa5b775baa5b775baa5b775baa5b775baa5b775baa5b775baa5b775baa5b775b865b8a8b687b6b085b083))).map Grid.toRows)
private def box12263_10_gram48_run0 : Option (Grid 12) := box12263_10_gram48_run0Rows.map Grid.ofRows
private theorem box12263_10_gram48_run0_eq : (box12263_10_gram42_right.bind (run row12263Orientation.signs 21 0xa5b775baa5b775baa5b775baa5b775baa5b775baa5b775baa5b775baa5b775b865b8a8b687b6b085b083)) = box12263_10_gram48_run0 := by decide +kernel

private theorem box12263_10_gram48_run : box12263_10_gram42_right.bind (run row12263Orientation.signs 21 0xa5b775baa5b775baa5b775baa5b775baa5b775baa5b775baa5b775baa5b775b865b8a8b687b6b085b083) = box12263_10_gram48_run0 :=
  box12263_10_gram48_run0_eq

private def box12263_10_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_10_gram48_run0 0 0 6 8 (-47336463770566) false).map Grid.toRows)
private def box12263_10_gram48_left : Option (Grid 12) := box12263_10_gram48_leftRows.map Grid.ofRows
private theorem box12263_10_gram48_left_eq : splitChild? row12263Orientation.signs box12263_10_gram48_run0 0 0 6 8 (-47336463770566) false = box12263_10_gram48_left := by decide +kernel

private def box12263_10_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_10_gram48_run0 0 0 6 8 (-47336463770566) true).map Grid.toRows)
private def box12263_10_gram48_right : Option (Grid 12) := box12263_10_gram48_rightRows.map Grid.ofRows
private theorem box12263_10_gram48_right_eq : splitChild? row12263Orientation.signs box12263_10_gram48_run0 0 0 6 8 (-47336463770566) true = box12263_10_gram48_right := by decide +kernel

private def box12263_10_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_10_gram48_left.bind (run row12263Orientation.signs 3 0xb8a6a896a986))).map Grid.toRows)
private def box12263_10_gram49_run0 : Option (Grid 12) := box12263_10_gram49_run0Rows.map Grid.ofRows
private theorem box12263_10_gram49_run0_eq : (box12263_10_gram48_left.bind (run row12263Orientation.signs 3 0xb8a6a896a986)) = box12263_10_gram49_run0 := by decide +kernel

private theorem box12263_10_gram49_run : box12263_10_gram48_left.bind (run row12263Orientation.signs 3 0xb8a6a896a986) = box12263_10_gram49_run0 :=
  box12263_10_gram49_run0_eq

def box12263_10_gram49 : Tree 12 := .close 3 0xb8a6a896a986
private theorem box12263_10_gram49_checked : box12263_10_gram49.checkToFrom row12263Orientation.signs (fun _ => false) box12263_10_gram48_left = true :=
  Tree.checkToFrom_close_eq box12263_10_gram49_run (by decide +kernel)

private def box12263_10_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_10_gram48_right.bind (run row12263Orientation.signs 32 0xa52050bab098a5b775b6a08680a4a894a094a984a08460929062506292319031403184a09130213093104310321075ba93b860b8a5b765b743972197b387b08772b687a6b286a08682b5b2a5a89460739062709192719031403184a0849021309310321075baa5b74397219772b682a6b286a286a08682b5b2a5a0837083a0b29062903175ba75b865b893b863b860b8b387a9b6a8b687b6b9a682a6a896b986a986a586a2869286b08682b5b2a5))).map Grid.toRows)
private def box12263_10_gram50_run0 : Option (Grid 12) := box12263_10_gram50_run0Rows.map Grid.ofRows
private theorem box12263_10_gram50_run0_eq : (box12263_10_gram48_right.bind (run row12263Orientation.signs 32 0xa52050bab098a5b775b6a08680a4a894a094a984a08460929062506292319031403184a09130213093104310321075ba93b860b8a5b765b743972197b387b08772b687a6b286a08682b5b2a5a89460739062709192719031403184a0849021309310321075baa5b74397219772b682a6b286a286a08682b5b2a5a0837083a0b29062903175ba75b865b893b863b860b8b387a9b6a8b687b6b9a682a6a896b986a986a586a2869286b08682b5b2a5)) = box12263_10_gram50_run0 := by decide +kernel

private def box12263_10_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_10_gram50_run0.bind (run row12263Orientation.signs 32 0xa52050bab098a5b775b6a08680a4a894a094a984a08460929062506292319031403184a09130213093104310321075ba93b860b8a5b765b743972197b387b08772b687a6b286a08682b5b2a5a89460739062709192719031403184a0849021309310321075baa5b74397219772b6))).map Grid.toRows)
private def box12263_10_gram50_run32 : Option (Grid 12) := box12263_10_gram50_run32Rows.map Grid.ofRows
private theorem box12263_10_gram50_run32_eq : (box12263_10_gram50_run0.bind (run row12263Orientation.signs 32 0xa52050bab098a5b775b6a08680a4a894a094a984a08460929062506292319031403184a09130213093104310321075ba93b860b8a5b765b743972197b387b08772b687a6b286a08682b5b2a5a89460739062709192719031403184a0849021309310321075baa5b74397219772b6)) = box12263_10_gram50_run32 := by decide +kernel

private def box12263_10_gram50_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_10_gram50_run32.bind (run row12263Orientation.signs 23 0xa52050bab098a5b775b6a08680a4a894a094a984a08460929062506292319031403184a091302130931043103210))).map Grid.toRows)
private def box12263_10_gram50_run64 : Option (Grid 12) := box12263_10_gram50_run64Rows.map Grid.ofRows
private theorem box12263_10_gram50_run64_eq : (box12263_10_gram50_run32.bind (run row12263Orientation.signs 23 0xa52050bab098a5b775b6a08680a4a894a094a984a08460929062506292319031403184a091302130931043103210)) = box12263_10_gram50_run64 := by decide +kernel

private theorem box12263_10_gram50_run : box12263_10_gram48_right.bind (run row12263Orientation.signs 87 0xa52050bab098a5b775b6a08680a4a894a094a984a08460929062506292319031403184a09130213093104310321075ba93b860b8a5b765b743972197b387b08772b687a6b286a08682b5b2a5a89460739062709192719031403184a0849021309310321075baa5b74397219772b682a6b286a286a08682b5b2a5a0837083a0b29062903175ba75b865b893b863b860b8b387a9b6a8b687b6b9a682a6a896b986a986a586a2869286b08682b5b2a5) = box12263_10_gram50_run64 :=
  run_from_eq row12263Orientation.signs 32 55 0xa52050bab098a5b775b6a08680a4a894a094a984a08460929062506292319031403184a09130213093104310321075ba93b860b8a5b765b743972197b387b08772b687a6b286a08682b5b2a5a89460739062709192719031403184a0849021309310321075baa5b74397219772b682a6b286a286a08682b5b2a5a0837083a0b29062903175ba75b865b893b863b860b8b387a9b6a8b687b6b9a682a6a896b986a986a586a2869286b08682b5b2a5 box12263_10_gram50_run0_eq (run_from_eq row12263Orientation.signs 32 23 0xa52050bab098a5b775b6a08680a4a894a094a984a08460929062506292319031403184a09130213093104310321075ba93b860b8a5b765b743972197b387b08772b687a6b286a08682b5b2a5a89460739062709192719031403184a0849021309310321075baa5b74397219772b6 box12263_10_gram50_run32_eq (box12263_10_gram50_run64_eq))

def box12263_10_gram50 : Tree 12 := .close 87 0xa52050bab098a5b775b6a08680a4a894a094a984a08460929062506292319031403184a09130213093104310321075ba93b860b8a5b765b743972197b387b08772b687a6b286a08682b5b2a5a89460739062709192719031403184a0849021309310321075baa5b74397219772b682a6b286a286a08682b5b2a5a0837083a0b29062903175ba75b865b893b863b860b8b387a9b6a8b687b6b9a682a6a896b986a986a586a2869286b08682b5b2a5
private theorem box12263_10_gram50_checked : box12263_10_gram50.checkToFrom row12263Orientation.signs (fun _ => false) box12263_10_gram48_right = true :=
  Tree.checkToFrom_close_eq box12263_10_gram50_run (by decide +kernel)

def box12263_10_gram48 : Tree 12 := .split 21 0xa5b775baa5b775baa5b775baa5b775baa5b775baa5b775baa5b775baa5b775b865b8a8b687b6b085b083 6 8 (-47336463770566) box12263_10_gram49 box12263_10_gram50
private theorem box12263_10_gram48_checked : box12263_10_gram48.checkToFrom row12263Orientation.signs (fun _ => false) box12263_10_gram42_right = true :=
  Tree.checkToFrom_split_eq box12263_10_gram48_run box12263_10_gram48_left_eq box12263_10_gram48_right_eq box12263_10_gram49_checked box12263_10_gram50_checked

def box12263_10_gram42 : Tree 12 := .split 2 0xa8b787b6 8 11 (-70267208676881) box12263_10_gram43 box12263_10_gram48
private theorem box12263_10_gram42_checked : box12263_10_gram42.checkToFrom row12263Orientation.signs (fun _ => false) box12263_10_gram36_right = true :=
  Tree.checkToFrom_split_eq box12263_10_gram42_run box12263_10_gram42_left_eq box12263_10_gram42_right_eq box12263_10_gram43_checked box12263_10_gram48_checked

def box12263_10_gram36 : Tree 12 := .split 0 0x0 6 8 (-70267208676881) box12263_10_gram37 box12263_10_gram42
private theorem box12263_10_gram36_checked : box12263_10_gram36.checkToFrom row12263Orientation.signs (fun _ => false) box12263_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box12263_10_gram36_run box12263_10_gram36_left_eq box12263_10_gram36_right_eq box12263_10_gram37_checked box12263_10_gram42_checked

def box12263_10_gram4 : Tree 12 := .split 5 0x43104031431040314310 8 11 (-116128698489512) box12263_10_gram5 box12263_10_gram36
private theorem box12263_10_gram4_checked : box12263_10_gram4.checkToFrom row12263Orientation.signs (fun _ => false) box12263_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box12263_10_gram4_run box12263_10_gram4_left_eq box12263_10_gram4_right_eq box12263_10_gram5_checked box12263_10_gram36_checked

def box12263_10_gram0 : Tree 12 := .split 17 0x92714031213032102130321021303210439121303210649772b6b976a97491742130 6 8 (-116128698489512) box12263_10_gram1 box12263_10_gram4
private theorem box12263_10_gram0_checked : box12263_10_gram0.checkToFrom row12263Orientation.signs (fun _ => false) box12263_10_start = true :=
  Tree.checkToFrom_split_eq box12263_10_gram0_run box12263_10_gram0_left_eq box12263_10_gram0_right_eq box12263_10_gram1_checked box12263_10_gram4_checked

def box12263_10 : CoherenceTree 12 := .box box12263_10_gram0

theorem box12263_10_checked : box12263_10.withAngles row12263Pattern row12263Orientation.signs row12263Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12263Pattern) (s := row12263Orientation.signs) (cuts := row12263Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box12263_10_gram0)
    box12263_10_start_eq box12263_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
