module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12263Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12263Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12263 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12263_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12263Pattern row12263Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box12263_5_start : Option (Grid 12) := box12263_5_startRows.map Grid.ofRows
private theorem box12263_5_start_eq : (some (angleStart row12263Pattern row12263Cuts (205635062673177, 206004498580110))) = box12263_5_start := by decide +kernel

private def box12263_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_5_start.bind (run row12263Orientation.signs 15 0x927121303210213032102130321021303210439172b6b976a97491742130))).map Grid.toRows)
private def box12263_5_gram0_run0 : Option (Grid 12) := box12263_5_gram0_run0Rows.map Grid.ofRows
private theorem box12263_5_gram0_run0_eq : (box12263_5_start.bind (run row12263Orientation.signs 15 0x927121303210213032102130321021303210439172b6b976a97491742130)) = box12263_5_gram0_run0 := by decide +kernel

private theorem box12263_5_gram0_run : box12263_5_start.bind (run row12263Orientation.signs 15 0x927121303210213032102130321021303210439172b6b976a97491742130) = box12263_5_gram0_run0 :=
  box12263_5_gram0_run0_eq

private def box12263_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_5_gram0_run0 0 0 6 8 (-112494026408898) false).map Grid.toRows)
private def box12263_5_gram0_left : Option (Grid 12) := box12263_5_gram0_leftRows.map Grid.ofRows
private theorem box12263_5_gram0_left_eq : splitChild? row12263Orientation.signs box12263_5_gram0_run0 0 0 6 8 (-112494026408898) false = box12263_5_gram0_left := by decide +kernel

private def box12263_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_5_gram0_run0 0 0 6 8 (-112494026408898) true).map Grid.toRows)
private def box12263_5_gram0_right : Option (Grid 12) := box12263_5_gram0_rightRows.map Grid.ofRows
private theorem box12263_5_gram0_right_eq : splitChild? row12263Orientation.signs box12263_5_gram0_run0 0 0 6 8 (-112494026408898) true = box12263_5_gram0_right := by decide +kernel

private def box12263_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_5_gram0_left.bind (run row12263Orientation.signs 22 0x3280829692712130328082969271213032808296927121303280829692712130328082969271213032808296))).map Grid.toRows)
private def box12263_5_gram1_run0 : Option (Grid 12) := box12263_5_gram1_run0Rows.map Grid.ofRows
private theorem box12263_5_gram1_run0_eq : (box12263_5_gram0_left.bind (run row12263Orientation.signs 22 0x3280829692712130328082969271213032808296927121303280829692712130328082969271213032808296)) = box12263_5_gram1_run0 := by decide +kernel

private theorem box12263_5_gram1_run : box12263_5_gram0_left.bind (run row12263Orientation.signs 22 0x3280829692712130328082969271213032808296927121303280829692712130328082969271213032808296) = box12263_5_gram1_run0 :=
  box12263_5_gram1_run0_eq

private def box12263_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_5_gram1_run0 0 0 8 11 (-112494026408898) false).map Grid.toRows)
private def box12263_5_gram1_left : Option (Grid 12) := box12263_5_gram1_leftRows.map Grid.ofRows
private theorem box12263_5_gram1_left_eq : splitChild? row12263Orientation.signs box12263_5_gram1_run0 0 0 8 11 (-112494026408898) false = box12263_5_gram1_left := by decide +kernel

private def box12263_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_5_gram1_run0 0 0 8 11 (-112494026408898) true).map Grid.toRows)
private def box12263_5_gram1_right : Option (Grid 12) := box12263_5_gram1_rightRows.map Grid.ofRows
private theorem box12263_5_gram1_right_eq : splitChild? row12263Orientation.signs box12263_5_gram1_run0 0 0 8 11 (-112494026408898) true = box12263_5_gram1_right := by decide +kernel

private def box12263_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_5_gram1_left.bind (run row12263Orientation.signs 13 0x8296928686b28692b852927172baa2b6829682b5b28592712130))).map Grid.toRows)
private def box12263_5_gram2_run0 : Option (Grid 12) := box12263_5_gram2_run0Rows.map Grid.ofRows
private theorem box12263_5_gram2_run0_eq : (box12263_5_gram1_left.bind (run row12263Orientation.signs 13 0x8296928686b28692b852927172baa2b6829682b5b28592712130)) = box12263_5_gram2_run0 := by decide +kernel

private theorem box12263_5_gram2_run : box12263_5_gram1_left.bind (run row12263Orientation.signs 13 0x8296928686b28692b852927172baa2b6829682b5b28592712130) = box12263_5_gram2_run0 :=
  box12263_5_gram2_run0_eq

def box12263_5_gram2 : Tree 12 := .close 13 0x8296928686b28692b852927172baa2b6829682b5b28592712130
private theorem box12263_5_gram2_checked : box12263_5_gram2.checkToFrom row12263Orientation.signs (fun _ => false) box12263_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box12263_5_gram2_run (by decide +kernel)

private def box12263_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_5_gram1_right.bind (run row12263Orientation.signs 5 0xb285b298b896b9859582))).map Grid.toRows)
private def box12263_5_gram3_run0 : Option (Grid 12) := box12263_5_gram3_run0Rows.map Grid.ofRows
private theorem box12263_5_gram3_run0_eq : (box12263_5_gram1_right.bind (run row12263Orientation.signs 5 0xb285b298b896b9859582)) = box12263_5_gram3_run0 := by decide +kernel

private theorem box12263_5_gram3_run : box12263_5_gram1_right.bind (run row12263Orientation.signs 5 0xb285b298b896b9859582) = box12263_5_gram3_run0 :=
  box12263_5_gram3_run0_eq

def box12263_5_gram3 : Tree 12 := .close 5 0xb285b298b896b9859582
private theorem box12263_5_gram3_checked : box12263_5_gram3.checkToFrom row12263Orientation.signs (fun _ => false) box12263_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box12263_5_gram3_run (by decide +kernel)

def box12263_5_gram1 : Tree 12 := .split 22 0x3280829692712130328082969271213032808296927121303280829692712130328082969271213032808296 8 11 (-112494026408898) box12263_5_gram2 box12263_5_gram3
private theorem box12263_5_gram1_checked : box12263_5_gram1.checkToFrom row12263Orientation.signs (fun _ => false) box12263_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box12263_5_gram1_run box12263_5_gram1_left_eq box12263_5_gram1_right_eq box12263_5_gram2_checked box12263_5_gram3_checked

private def box12263_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_5_gram0_right.bind (run row12263Orientation.signs 10 0x9341958090414031431040314310403143104031))).map Grid.toRows)
private def box12263_5_gram4_run0 : Option (Grid 12) := box12263_5_gram4_run0Rows.map Grid.ofRows
private theorem box12263_5_gram4_run0_eq : (box12263_5_gram0_right.bind (run row12263Orientation.signs 10 0x9341958090414031431040314310403143104031)) = box12263_5_gram4_run0 := by decide +kernel

private theorem box12263_5_gram4_run : box12263_5_gram0_right.bind (run row12263Orientation.signs 10 0x9341958090414031431040314310403143104031) = box12263_5_gram4_run0 :=
  box12263_5_gram4_run0_eq

private def box12263_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_5_gram4_run0 0 0 8 11 (-112494026408898) false).map Grid.toRows)
private def box12263_5_gram4_left : Option (Grid 12) := box12263_5_gram4_leftRows.map Grid.ofRows
private theorem box12263_5_gram4_left_eq : splitChild? row12263Orientation.signs box12263_5_gram4_run0 0 0 8 11 (-112494026408898) false = box12263_5_gram4_left := by decide +kernel

private def box12263_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_5_gram4_run0 0 0 8 11 (-112494026408898) true).map Grid.toRows)
private def box12263_5_gram4_right : Option (Grid 12) := box12263_5_gram4_rightRows.map Grid.ofRows
private theorem box12263_5_gram4_right_eq : splitChild? row12263Orientation.signs box12263_5_gram4_run0 0 0 8 11 (-112494026408898) true = box12263_5_gram4_right := by decide +kernel

private def box12263_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_5_gram4_left.bind (run row12263Orientation.signs 1 0x82b5))).map Grid.toRows)
private def box12263_5_gram5_run0 : Option (Grid 12) := box12263_5_gram5_run0Rows.map Grid.ofRows
private theorem box12263_5_gram5_run0_eq : (box12263_5_gram4_left.bind (run row12263Orientation.signs 1 0x82b5)) = box12263_5_gram5_run0 := by decide +kernel

private theorem box12263_5_gram5_run : box12263_5_gram4_left.bind (run row12263Orientation.signs 1 0x82b5) = box12263_5_gram5_run0 :=
  box12263_5_gram5_run0_eq

private def box12263_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_5_gram5_run0 0 0 6 8 (-65738790323292) false).map Grid.toRows)
private def box12263_5_gram5_left : Option (Grid 12) := box12263_5_gram5_leftRows.map Grid.ofRows
private theorem box12263_5_gram5_left_eq : splitChild? row12263Orientation.signs box12263_5_gram5_run0 0 0 6 8 (-65738790323292) false = box12263_5_gram5_left := by decide +kernel

private def box12263_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_5_gram5_run0 0 0 6 8 (-65738790323292) true).map Grid.toRows)
private def box12263_5_gram5_right : Option (Grid 12) := box12263_5_gram5_rightRows.map Grid.ofRows
private theorem box12263_5_gram5_right_eq : splitChild? row12263Orientation.signs box12263_5_gram5_run0 0 0 6 8 (-65738790323292) true = box12263_5_gram5_right := by decide +kernel

private def box12263_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_5_gram5_left.bind (run row12263Orientation.signs 26 0x3120219732b6928682b5b285b8656582b86263b78296b3a292712130327672b6a276b2858296927163ba72b6b3a272bab2858296))).map Grid.toRows)
private def box12263_5_gram6_run0 : Option (Grid 12) := box12263_5_gram6_run0Rows.map Grid.ofRows
private theorem box12263_5_gram6_run0_eq : (box12263_5_gram5_left.bind (run row12263Orientation.signs 26 0x3120219732b6928682b5b285b8656582b86263b78296b3a292712130327672b6a276b2858296927163ba72b6b3a272bab2858296)) = box12263_5_gram6_run0 := by decide +kernel

private theorem box12263_5_gram6_run : box12263_5_gram5_left.bind (run row12263Orientation.signs 26 0x3120219732b6928682b5b285b8656582b86263b78296b3a292712130327672b6a276b2858296927163ba72b6b3a272bab2858296) = box12263_5_gram6_run0 :=
  box12263_5_gram6_run0_eq

def box12263_5_gram6 : Tree 12 := .close 26 0x3120219732b6928682b5b285b8656582b86263b78296b3a292712130327672b6a276b2858296927163ba72b6b3a272bab2858296
private theorem box12263_5_gram6_checked : box12263_5_gram6.checkToFrom row12263Orientation.signs (fun _ => false) box12263_5_gram5_left = true :=
  Tree.checkToFrom_close_eq box12263_5_gram6_run (by decide +kernel)

private theorem box12263_5_gram7_run : box12263_5_gram5_right.bind (run row12263Orientation.signs 0 0x0) = box12263_5_gram5_right :=
  run_from_zero row12263Orientation.signs 0 box12263_5_gram5_right

private def box12263_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_5_gram5_right 0 0 8 11 (-159249262494504) false).map Grid.toRows)
private def box12263_5_gram7_left : Option (Grid 12) := box12263_5_gram7_leftRows.map Grid.ofRows
private theorem box12263_5_gram7_left_eq : splitChild? row12263Orientation.signs box12263_5_gram5_right 0 0 8 11 (-159249262494504) false = box12263_5_gram7_left := by decide +kernel

private def box12263_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_5_gram5_right 0 0 8 11 (-159249262494504) true).map Grid.toRows)
private def box12263_5_gram7_right : Option (Grid 12) := box12263_5_gram7_rightRows.map Grid.ofRows
private theorem box12263_5_gram7_right_eq : splitChild? row12263Orientation.signs box12263_5_gram5_right 0 0 8 11 (-159249262494504) true = box12263_5_gram7_right := by decide +kernel

private def box12263_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_5_gram7_left.bind (run row12263Orientation.signs 2 0x82b5b2a5))).map Grid.toRows)
private def box12263_5_gram8_run0 : Option (Grid 12) := box12263_5_gram8_run0Rows.map Grid.ofRows
private theorem box12263_5_gram8_run0_eq : (box12263_5_gram7_left.bind (run row12263Orientation.signs 2 0x82b5b2a5)) = box12263_5_gram8_run0 := by decide +kernel

private theorem box12263_5_gram8_run : box12263_5_gram7_left.bind (run row12263Orientation.signs 2 0x82b5b2a5) = box12263_5_gram8_run0 :=
  box12263_5_gram8_run0_eq

private def box12263_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_5_gram8_run0 0 0 6 8 (-42361172280489) false).map Grid.toRows)
private def box12263_5_gram8_left : Option (Grid 12) := box12263_5_gram8_leftRows.map Grid.ofRows
private theorem box12263_5_gram8_left_eq : splitChild? row12263Orientation.signs box12263_5_gram8_run0 0 0 6 8 (-42361172280489) false = box12263_5_gram8_left := by decide +kernel

private def box12263_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_5_gram8_run0 0 0 6 8 (-42361172280489) true).map Grid.toRows)
private def box12263_5_gram8_right : Option (Grid 12) := box12263_5_gram8_rightRows.map Grid.ofRows
private theorem box12263_5_gram8_right_eq : splitChild? row12263Orientation.signs box12263_5_gram8_run0 0 0 6 8 (-42361172280489) true = box12263_5_gram8_right := by decide +kernel

private def box12263_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_5_gram8_left.bind (run row12263Orientation.signs 32 0xa842a832843242718431423121308120321042972197a2b692b682b672b6b28682b5b985b285956272919271213032102197829692712130321065b82197a8b69286))).map Grid.toRows)
private def box12263_5_gram9_run0 : Option (Grid 12) := box12263_5_gram9_run0Rows.map Grid.ofRows
private theorem box12263_5_gram9_run0_eq : (box12263_5_gram8_left.bind (run row12263Orientation.signs 32 0xa842a832843242718431423121308120321042972197a2b692b682b672b6b28682b5b985b285956272919271213032102197829692712130321065b82197a8b69286)) = box12263_5_gram9_run0 := by decide +kernel

private def box12263_5_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_5_gram9_run0.bind (run row12263Orientation.signs 1 0xa842))).map Grid.toRows)
private def box12263_5_gram9_run32 : Option (Grid 12) := box12263_5_gram9_run32Rows.map Grid.ofRows
private theorem box12263_5_gram9_run32_eq : (box12263_5_gram9_run0.bind (run row12263Orientation.signs 1 0xa842)) = box12263_5_gram9_run32 := by decide +kernel

private theorem box12263_5_gram9_run : box12263_5_gram8_left.bind (run row12263Orientation.signs 33 0xa842a832843242718431423121308120321042972197a2b692b682b672b6b28682b5b985b285956272919271213032102197829692712130321065b82197a8b69286) = box12263_5_gram9_run32 :=
  run_from_eq row12263Orientation.signs 32 1 0xa842a832843242718431423121308120321042972197a2b692b682b672b6b28682b5b985b285956272919271213032102197829692712130321065b82197a8b69286 box12263_5_gram9_run0_eq (box12263_5_gram9_run32_eq)

def box12263_5_gram9 : Tree 12 := .close 33 0xa842a832843242718431423121308120321042972197a2b692b682b672b6b28682b5b985b285956272919271213032102197829692712130321065b82197a8b69286
private theorem box12263_5_gram9_checked : box12263_5_gram9.checkToFrom row12263Orientation.signs (fun _ => false) box12263_5_gram8_left = true :=
  Tree.checkToFrom_close_eq box12263_5_gram9_run (by decide +kernel)

private def box12263_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_5_gram8_right.bind (run row12263Orientation.signs 3 0xb2a5a5b665b8))).map Grid.toRows)
private def box12263_5_gram10_run0 : Option (Grid 12) := box12263_5_gram10_run0Rows.map Grid.ofRows
private theorem box12263_5_gram10_run0_eq : (box12263_5_gram8_right.bind (run row12263Orientation.signs 3 0xb2a5a5b665b8)) = box12263_5_gram10_run0 := by decide +kernel

private theorem box12263_5_gram10_run : box12263_5_gram8_right.bind (run row12263Orientation.signs 3 0xb2a5a5b665b8) = box12263_5_gram10_run0 :=
  box12263_5_gram10_run0_eq

private def box12263_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_5_gram10_run0 0 0 8 11 (-182626880537307) false).map Grid.toRows)
private def box12263_5_gram10_left : Option (Grid 12) := box12263_5_gram10_leftRows.map Grid.ofRows
private theorem box12263_5_gram10_left_eq : splitChild? row12263Orientation.signs box12263_5_gram10_run0 0 0 8 11 (-182626880537307) false = box12263_5_gram10_left := by decide +kernel

private def box12263_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_5_gram10_run0 0 0 8 11 (-182626880537307) true).map Grid.toRows)
private def box12263_5_gram10_right : Option (Grid 12) := box12263_5_gram10_rightRows.map Grid.ofRows
private theorem box12263_5_gram10_right_eq : splitChild? row12263Orientation.signs box12263_5_gram10_run0 0 0 8 11 (-182626880537307) true = box12263_5_gram10_right := by decide +kernel

private def box12263_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_5_gram10_left.bind (run row12263Orientation.signs 32 0xb096b086b076b9859074706363826082637295629062703260327291927121303210219772b6b286928682b5b052927121303210219772b6b28682b5b28682b5b2a5a5b6b2868265658265b882b5))).map Grid.toRows)
private def box12263_5_gram11_run0 : Option (Grid 12) := box12263_5_gram11_run0Rows.map Grid.ofRows
private theorem box12263_5_gram11_run0_eq : (box12263_5_gram10_left.bind (run row12263Orientation.signs 32 0xb096b086b076b9859074706363826082637295629062703260327291927121303210219772b6b286928682b5b052927121303210219772b6b28682b5b28682b5b2a5a5b6b2868265658265b882b5)) = box12263_5_gram11_run0 := by decide +kernel

private def box12263_5_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_5_gram11_run0.bind (run row12263Orientation.signs 7 0xb096b086b076b985907470636382))).map Grid.toRows)
private def box12263_5_gram11_run32 : Option (Grid 12) := box12263_5_gram11_run32Rows.map Grid.ofRows
private theorem box12263_5_gram11_run32_eq : (box12263_5_gram11_run0.bind (run row12263Orientation.signs 7 0xb096b086b076b985907470636382)) = box12263_5_gram11_run32 := by decide +kernel

private theorem box12263_5_gram11_run : box12263_5_gram10_left.bind (run row12263Orientation.signs 39 0xb096b086b076b9859074706363826082637295629062703260327291927121303210219772b6b286928682b5b052927121303210219772b6b28682b5b28682b5b2a5a5b6b2868265658265b882b5) = box12263_5_gram11_run32 :=
  run_from_eq row12263Orientation.signs 32 7 0xb096b086b076b9859074706363826082637295629062703260327291927121303210219772b6b286928682b5b052927121303210219772b6b28682b5b28682b5b2a5a5b6b2868265658265b882b5 box12263_5_gram11_run0_eq (box12263_5_gram11_run32_eq)

def box12263_5_gram11 : Tree 12 := .close 39 0xb096b086b076b9859074706363826082637295629062703260327291927121303210219772b6b286928682b5b052927121303210219772b6b28682b5b28682b5b2a5a5b6b2868265658265b882b5
private theorem box12263_5_gram11_checked : box12263_5_gram11.checkToFrom row12263Orientation.signs (fun _ => false) box12263_5_gram10_left = true :=
  Tree.checkToFrom_close_eq box12263_5_gram11_run (by decide +kernel)

private def box12263_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_5_gram10_right.bind (run row12263Orientation.signs 9 0x321032a82197a8b672b6b28682b5a8b7b286))).map Grid.toRows)
private def box12263_5_gram12_run0 : Option (Grid 12) := box12263_5_gram12_run0Rows.map Grid.ofRows
private theorem box12263_5_gram12_run0_eq : (box12263_5_gram10_right.bind (run row12263Orientation.signs 9 0x321032a82197a8b672b6b28682b5a8b7b286)) = box12263_5_gram12_run0 := by decide +kernel

private theorem box12263_5_gram12_run : box12263_5_gram10_right.bind (run row12263Orientation.signs 9 0x321032a82197a8b672b6b28682b5a8b7b286) = box12263_5_gram12_run0 :=
  box12263_5_gram12_run0_eq

def box12263_5_gram12 : Tree 12 := .close 9 0x321032a82197a8b672b6b28682b5a8b7b286
private theorem box12263_5_gram12_checked : box12263_5_gram12.checkToFrom row12263Orientation.signs (fun _ => false) box12263_5_gram10_right = true :=
  Tree.checkToFrom_close_eq box12263_5_gram12_run (by decide +kernel)

def box12263_5_gram10 : Tree 12 := .split 3 0xb2a5a5b665b8 8 11 (-182626880537307) box12263_5_gram11 box12263_5_gram12
private theorem box12263_5_gram10_checked : box12263_5_gram10.checkToFrom row12263Orientation.signs (fun _ => false) box12263_5_gram8_right = true :=
  Tree.checkToFrom_split_eq box12263_5_gram10_run box12263_5_gram10_left_eq box12263_5_gram10_right_eq box12263_5_gram11_checked box12263_5_gram12_checked

def box12263_5_gram8 : Tree 12 := .split 2 0x82b5b2a5 6 8 (-42361172280489) box12263_5_gram9 box12263_5_gram10
private theorem box12263_5_gram8_checked : box12263_5_gram8.checkToFrom row12263Orientation.signs (fun _ => false) box12263_5_gram7_left = true :=
  Tree.checkToFrom_split_eq box12263_5_gram8_run box12263_5_gram8_left_eq box12263_5_gram8_right_eq box12263_5_gram9_checked box12263_5_gram10_checked

private def box12263_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_5_gram7_right.bind (run row12263Orientation.signs 8 0xa9b7b985958665a8a8b665b8a8b787b6))).map Grid.toRows)
private def box12263_5_gram13_run0 : Option (Grid 12) := box12263_5_gram13_run0Rows.map Grid.ofRows
private theorem box12263_5_gram13_run0_eq : (box12263_5_gram7_right.bind (run row12263Orientation.signs 8 0xa9b7b985958665a8a8b665b8a8b787b6)) = box12263_5_gram13_run0 := by decide +kernel

private theorem box12263_5_gram13_run : box12263_5_gram7_right.bind (run row12263Orientation.signs 8 0xa9b7b985958665a8a8b665b8a8b787b6) = box12263_5_gram13_run0 :=
  box12263_5_gram13_run0_eq

private def box12263_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_5_gram13_run0 0 0 6 8 (-42361172280489) false).map Grid.toRows)
private def box12263_5_gram13_left : Option (Grid 12) := box12263_5_gram13_leftRows.map Grid.ofRows
private theorem box12263_5_gram13_left_eq : splitChild? row12263Orientation.signs box12263_5_gram13_run0 0 0 6 8 (-42361172280489) false = box12263_5_gram13_left := by decide +kernel

private def box12263_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_5_gram13_run0 0 0 6 8 (-42361172280489) true).map Grid.toRows)
private def box12263_5_gram13_right : Option (Grid 12) := box12263_5_gram13_rightRows.map Grid.ofRows
private theorem box12263_5_gram13_right_eq : splitChild? row12263Orientation.signs box12263_5_gram13_run0 0 0 6 8 (-42361172280489) true = box12263_5_gram13_right := by decide +kernel

private def box12263_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_5_gram13_left.bind (run row12263Orientation.signs 30 0x76427291927142714231972121304210321064bab4974297219797b672b6b296b986928682b5b985927172b69586b286826565b865a8a8b6a8968296))).map Grid.toRows)
private def box12263_5_gram14_run0 : Option (Grid 12) := box12263_5_gram14_run0Rows.map Grid.ofRows
private theorem box12263_5_gram14_run0_eq : (box12263_5_gram13_left.bind (run row12263Orientation.signs 30 0x76427291927142714231972121304210321064bab4974297219797b672b6b296b986928682b5b985927172b69586b286826565b865a8a8b6a8968296)) = box12263_5_gram14_run0 := by decide +kernel

private theorem box12263_5_gram14_run : box12263_5_gram13_left.bind (run row12263Orientation.signs 30 0x76427291927142714231972121304210321064bab4974297219797b672b6b296b986928682b5b985927172b69586b286826565b865a8a8b6a8968296) = box12263_5_gram14_run0 :=
  box12263_5_gram14_run0_eq

def box12263_5_gram14 : Tree 12 := .close 30 0x76427291927142714231972121304210321064bab4974297219797b672b6b296b986928682b5b985927172b69586b286826565b865a8a8b6a8968296
private theorem box12263_5_gram14_checked : box12263_5_gram14.checkToFrom row12263Orientation.signs (fun _ => false) box12263_5_gram13_left = true :=
  Tree.checkToFrom_close_eq box12263_5_gram14_run (by decide +kernel)

private def box12263_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_5_gram13_right.bind (run row12263Orientation.signs 15 0x97212130321032a8219772b6b29682b5b9859271a8b672b69586b2868265))).map Grid.toRows)
private def box12263_5_gram15_run0 : Option (Grid 12) := box12263_5_gram15_run0Rows.map Grid.ofRows
private theorem box12263_5_gram15_run0_eq : (box12263_5_gram13_right.bind (run row12263Orientation.signs 15 0x97212130321032a8219772b6b29682b5b9859271a8b672b69586b2868265)) = box12263_5_gram15_run0 := by decide +kernel

private theorem box12263_5_gram15_run : box12263_5_gram13_right.bind (run row12263Orientation.signs 15 0x97212130321032a8219772b6b29682b5b9859271a8b672b69586b2868265) = box12263_5_gram15_run0 :=
  box12263_5_gram15_run0_eq

def box12263_5_gram15 : Tree 12 := .close 15 0x97212130321032a8219772b6b29682b5b9859271a8b672b69586b2868265
private theorem box12263_5_gram15_checked : box12263_5_gram15.checkToFrom row12263Orientation.signs (fun _ => false) box12263_5_gram13_right = true :=
  Tree.checkToFrom_close_eq box12263_5_gram15_run (by decide +kernel)

def box12263_5_gram13 : Tree 12 := .split 8 0xa9b7b985958665a8a8b665b8a8b787b6 6 8 (-42361172280489) box12263_5_gram14 box12263_5_gram15
private theorem box12263_5_gram13_checked : box12263_5_gram13.checkToFrom row12263Orientation.signs (fun _ => false) box12263_5_gram7_right = true :=
  Tree.checkToFrom_split_eq box12263_5_gram13_run box12263_5_gram13_left_eq box12263_5_gram13_right_eq box12263_5_gram14_checked box12263_5_gram15_checked

def box12263_5_gram7 : Tree 12 := .split 0 0x0 8 11 (-159249262494504) box12263_5_gram8 box12263_5_gram13
private theorem box12263_5_gram7_checked : box12263_5_gram7.checkToFrom row12263Orientation.signs (fun _ => false) box12263_5_gram5_right = true :=
  Tree.checkToFrom_split_eq box12263_5_gram7_run box12263_5_gram7_left_eq box12263_5_gram7_right_eq box12263_5_gram8_checked box12263_5_gram13_checked

def box12263_5_gram5 : Tree 12 := .split 1 0x82b5 6 8 (-65738790323292) box12263_5_gram6 box12263_5_gram7
private theorem box12263_5_gram5_checked : box12263_5_gram5.checkToFrom row12263Orientation.signs (fun _ => false) box12263_5_gram4_left = true :=
  Tree.checkToFrom_split_eq box12263_5_gram5_run box12263_5_gram5_left_eq box12263_5_gram5_right_eq box12263_5_gram6_checked box12263_5_gram7_checked

private theorem box12263_5_gram16_run : box12263_5_gram4_right.bind (run row12263Orientation.signs 0 0x0) = box12263_5_gram4_right :=
  run_from_zero row12263Orientation.signs 0 box12263_5_gram4_right

private def box12263_5_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_5_gram4_right 0 0 6 8 (-65738790323292) false).map Grid.toRows)
private def box12263_5_gram16_left : Option (Grid 12) := box12263_5_gram16_leftRows.map Grid.ofRows
private theorem box12263_5_gram16_left_eq : splitChild? row12263Orientation.signs box12263_5_gram4_right 0 0 6 8 (-65738790323292) false = box12263_5_gram16_left := by decide +kernel

private def box12263_5_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_5_gram4_right 0 0 6 8 (-65738790323292) true).map Grid.toRows)
private def box12263_5_gram16_right : Option (Grid 12) := box12263_5_gram16_rightRows.map Grid.ofRows
private theorem box12263_5_gram16_right_eq : splitChild? row12263Orientation.signs box12263_5_gram4_right 0 0 6 8 (-65738790323292) true = box12263_5_gram16_right := by decide +kernel

private def box12263_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_5_gram16_left.bind (run row12263Orientation.signs 24 0xb896b986b985958086b9b8a6a896b985903186b993b8b38787b6b8a687a6a89686b9a9b7b985b8a6a8b6a8b787b6a896))).map Grid.toRows)
private def box12263_5_gram17_run0 : Option (Grid 12) := box12263_5_gram17_run0Rows.map Grid.ofRows
private theorem box12263_5_gram17_run0_eq : (box12263_5_gram16_left.bind (run row12263Orientation.signs 24 0xb896b986b985958086b9b8a6a896b985903186b993b8b38787b6b8a687a6a89686b9a9b7b985b8a6a8b6a8b787b6a896)) = box12263_5_gram17_run0 := by decide +kernel

private theorem box12263_5_gram17_run : box12263_5_gram16_left.bind (run row12263Orientation.signs 24 0xb896b986b985958086b9b8a6a896b985903186b993b8b38787b6b8a687a6a89686b9a9b7b985b8a6a8b6a8b787b6a896) = box12263_5_gram17_run0 :=
  box12263_5_gram17_run0_eq

def box12263_5_gram17 : Tree 12 := .close 24 0xb896b986b985958086b9b8a6a896b985903186b993b8b38787b6b8a687a6a89686b9a9b7b985b8a6a8b6a8b787b6a896
private theorem box12263_5_gram17_checked : box12263_5_gram17.checkToFrom row12263Orientation.signs (fun _ => false) box12263_5_gram16_left = true :=
  Tree.checkToFrom_close_eq box12263_5_gram17_run (by decide +kernel)

private def box12263_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_5_gram16_right.bind (run row12263Orientation.signs 2 0xa8b787b6))).map Grid.toRows)
private def box12263_5_gram18_run0 : Option (Grid 12) := box12263_5_gram18_run0Rows.map Grid.ofRows
private theorem box12263_5_gram18_run0_eq : (box12263_5_gram16_right.bind (run row12263Orientation.signs 2 0xa8b787b6)) = box12263_5_gram18_run0 := by decide +kernel

private theorem box12263_5_gram18_run : box12263_5_gram16_right.bind (run row12263Orientation.signs 2 0xa8b787b6) = box12263_5_gram18_run0 :=
  box12263_5_gram18_run0_eq

private def box12263_5_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_5_gram18_run0 0 0 8 11 (-65738790323292) false).map Grid.toRows)
private def box12263_5_gram18_left : Option (Grid 12) := box12263_5_gram18_leftRows.map Grid.ofRows
private theorem box12263_5_gram18_left_eq : splitChild? row12263Orientation.signs box12263_5_gram18_run0 0 0 8 11 (-65738790323292) false = box12263_5_gram18_left := by decide +kernel

private def box12263_5_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_5_gram18_run0 0 0 8 11 (-65738790323292) true).map Grid.toRows)
private def box12263_5_gram18_right : Option (Grid 12) := box12263_5_gram18_rightRows.map Grid.ofRows
private theorem box12263_5_gram18_right_eq : splitChild? row12263Orientation.signs box12263_5_gram18_run0 0 0 8 11 (-65738790323292) true = box12263_5_gram18_right := by decide +kernel

private def box12263_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_5_gram18_left.bind (run row12263Orientation.signs 7 0xa9b782b5b2a5b985958665b8a8b6))).map Grid.toRows)
private def box12263_5_gram19_run0 : Option (Grid 12) := box12263_5_gram19_run0Rows.map Grid.ofRows
private theorem box12263_5_gram19_run0_eq : (box12263_5_gram18_left.bind (run row12263Orientation.signs 7 0xa9b782b5b2a5b985958665b8a8b6)) = box12263_5_gram19_run0 := by decide +kernel

private theorem box12263_5_gram19_run : box12263_5_gram18_left.bind (run row12263Orientation.signs 7 0xa9b782b5b2a5b985958665b8a8b6) = box12263_5_gram19_run0 :=
  box12263_5_gram19_run0_eq

private def box12263_5_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_5_gram19_run0 0 0 6 8 (-42361172280489) false).map Grid.toRows)
private def box12263_5_gram19_left : Option (Grid 12) := box12263_5_gram19_leftRows.map Grid.ofRows
private theorem box12263_5_gram19_left_eq : splitChild? row12263Orientation.signs box12263_5_gram19_run0 0 0 6 8 (-42361172280489) false = box12263_5_gram19_left := by decide +kernel

private def box12263_5_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_5_gram19_run0 0 0 6 8 (-42361172280489) true).map Grid.toRows)
private def box12263_5_gram19_right : Option (Grid 12) := box12263_5_gram19_rightRows.map Grid.ofRows
private theorem box12263_5_gram19_right_eq : splitChild? row12263Orientation.signs box12263_5_gram19_run0 0 0 6 8 (-42361172280489) true = box12263_5_gram19_right := by decide +kernel

private def box12263_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_5_gram19_left.bind (run row12263Orientation.signs 21 0x219797b692b672b6b296b9869286b2a5b9858265a5b3956265b853b865a8b387a8b687b6b8a6a896a586))).map Grid.toRows)
private def box12263_5_gram20_run0 : Option (Grid 12) := box12263_5_gram20_run0Rows.map Grid.ofRows
private theorem box12263_5_gram20_run0_eq : (box12263_5_gram19_left.bind (run row12263Orientation.signs 21 0x219797b692b672b6b296b9869286b2a5b9858265a5b3956265b853b865a8b387a8b687b6b8a6a896a586)) = box12263_5_gram20_run0 := by decide +kernel

private theorem box12263_5_gram20_run : box12263_5_gram19_left.bind (run row12263Orientation.signs 21 0x219797b692b672b6b296b9869286b2a5b9858265a5b3956265b853b865a8b387a8b687b6b8a6a896a586) = box12263_5_gram20_run0 :=
  box12263_5_gram20_run0_eq

def box12263_5_gram20 : Tree 12 := .close 21 0x219797b692b672b6b296b9869286b2a5b9858265a5b3956265b853b865a8b387a8b687b6b8a6a896a586
private theorem box12263_5_gram20_checked : box12263_5_gram20.checkToFrom row12263Orientation.signs (fun _ => false) box12263_5_gram19_left = true :=
  Tree.checkToFrom_close_eq box12263_5_gram20_run (by decide +kernel)

private def box12263_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_5_gram19_right.bind (run row12263Orientation.signs 20 0x72636372729121303210219772b6b296b98592712130321063b82197b38787b672b69586b2868265))).map Grid.toRows)
private def box12263_5_gram21_run0 : Option (Grid 12) := box12263_5_gram21_run0Rows.map Grid.ofRows
private theorem box12263_5_gram21_run0_eq : (box12263_5_gram19_right.bind (run row12263Orientation.signs 20 0x72636372729121303210219772b6b296b98592712130321063b82197b38787b672b69586b2868265)) = box12263_5_gram21_run0 := by decide +kernel

private theorem box12263_5_gram21_run : box12263_5_gram19_right.bind (run row12263Orientation.signs 20 0x72636372729121303210219772b6b296b98592712130321063b82197b38787b672b69586b2868265) = box12263_5_gram21_run0 :=
  box12263_5_gram21_run0_eq

def box12263_5_gram21 : Tree 12 := .close 20 0x72636372729121303210219772b6b296b98592712130321063b82197b38787b672b69586b2868265
private theorem box12263_5_gram21_checked : box12263_5_gram21.checkToFrom row12263Orientation.signs (fun _ => false) box12263_5_gram19_right = true :=
  Tree.checkToFrom_close_eq box12263_5_gram21_run (by decide +kernel)

def box12263_5_gram19 : Tree 12 := .split 7 0xa9b782b5b2a5b985958665b8a8b6 6 8 (-42361172280489) box12263_5_gram20 box12263_5_gram21
private theorem box12263_5_gram19_checked : box12263_5_gram19.checkToFrom row12263Orientation.signs (fun _ => false) box12263_5_gram18_left = true :=
  Tree.checkToFrom_split_eq box12263_5_gram19_run box12263_5_gram19_left_eq box12263_5_gram19_right_eq box12263_5_gram20_checked box12263_5_gram21_checked

private def box12263_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_5_gram18_right.bind (run row12263Orientation.signs 24 0x319093b8b397b98390629271903193b860b8b09772b6b296b983709193109062903193b860b8b38787b6b985b085b083))).map Grid.toRows)
private def box12263_5_gram22_run0 : Option (Grid 12) := box12263_5_gram22_run0Rows.map Grid.ofRows
private theorem box12263_5_gram22_run0_eq : (box12263_5_gram18_right.bind (run row12263Orientation.signs 24 0x319093b8b397b98390629271903193b860b8b09772b6b296b983709193109062903193b860b8b38787b6b985b085b083)) = box12263_5_gram22_run0 := by decide +kernel

private theorem box12263_5_gram22_run : box12263_5_gram18_right.bind (run row12263Orientation.signs 24 0x319093b8b397b98390629271903193b860b8b09772b6b296b983709193109062903193b860b8b38787b6b985b085b083) = box12263_5_gram22_run0 :=
  box12263_5_gram22_run0_eq

def box12263_5_gram22 : Tree 12 := .close 24 0x319093b8b397b98390629271903193b860b8b09772b6b296b983709193109062903193b860b8b38787b6b985b085b083
private theorem box12263_5_gram22_checked : box12263_5_gram22.checkToFrom row12263Orientation.signs (fun _ => false) box12263_5_gram18_right = true :=
  Tree.checkToFrom_close_eq box12263_5_gram22_run (by decide +kernel)

def box12263_5_gram18 : Tree 12 := .split 2 0xa8b787b6 8 11 (-65738790323292) box12263_5_gram19 box12263_5_gram22
private theorem box12263_5_gram18_checked : box12263_5_gram18.checkToFrom row12263Orientation.signs (fun _ => false) box12263_5_gram16_right = true :=
  Tree.checkToFrom_split_eq box12263_5_gram18_run box12263_5_gram18_left_eq box12263_5_gram18_right_eq box12263_5_gram19_checked box12263_5_gram22_checked

def box12263_5_gram16 : Tree 12 := .split 0 0x0 6 8 (-65738790323292) box12263_5_gram17 box12263_5_gram18
private theorem box12263_5_gram16_checked : box12263_5_gram16.checkToFrom row12263Orientation.signs (fun _ => false) box12263_5_gram4_right = true :=
  Tree.checkToFrom_split_eq box12263_5_gram16_run box12263_5_gram16_left_eq box12263_5_gram16_right_eq box12263_5_gram17_checked box12263_5_gram18_checked

def box12263_5_gram4 : Tree 12 := .split 10 0x9341958090414031431040314310403143104031 8 11 (-112494026408898) box12263_5_gram5 box12263_5_gram16
private theorem box12263_5_gram4_checked : box12263_5_gram4.checkToFrom row12263Orientation.signs (fun _ => false) box12263_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box12263_5_gram4_run box12263_5_gram4_left_eq box12263_5_gram4_right_eq box12263_5_gram5_checked box12263_5_gram16_checked

def box12263_5_gram0 : Tree 12 := .split 15 0x927121303210213032102130321021303210439172b6b976a97491742130 6 8 (-112494026408898) box12263_5_gram1 box12263_5_gram4
private theorem box12263_5_gram0_checked : box12263_5_gram0.checkToFrom row12263Orientation.signs (fun _ => false) box12263_5_start = true :=
  Tree.checkToFrom_split_eq box12263_5_gram0_run box12263_5_gram0_left_eq box12263_5_gram0_right_eq box12263_5_gram1_checked box12263_5_gram4_checked

def box12263_5 : CoherenceTree 12 := .box box12263_5_gram0

theorem box12263_5_checked : box12263_5.withAngles row12263Pattern row12263Orientation.signs row12263Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12263Pattern) (s := row12263Orientation.signs) (cuts := row12263Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box12263_5_gram0)
    box12263_5_start_eq box12263_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
