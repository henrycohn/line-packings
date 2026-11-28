module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part23.Row34500Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part23.Row34500Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 34500 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box34500_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row34500Pattern row34500Cuts (199376114722296, 199805979788291)))).map Grid.toRows)
private def box34500_12_start : Option (Grid 11) := box34500_12_startRows.map Grid.ofRows
private theorem box34500_12_start_eq : (some (angleStart row34500Pattern row34500Cuts (199376114722296, 199805979788291))) = box34500_12_start := by decide +kernel

private def box34500_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_start.bind (run row34500Orientation.signs 4 0xa165549391539043))).map Grid.toRows)
private def box34500_12_gram0_run0 : Option (Grid 11) := box34500_12_gram0_run0Rows.map Grid.ofRows
private theorem box34500_12_gram0_run0_eq : (box34500_12_start.bind (run row34500Orientation.signs 4 0xa165549391539043)) = box34500_12_gram0_run0 := by decide +kernel

private theorem box34500_12_gram0_run : box34500_12_start.bind (run row34500Orientation.signs 4 0xa165549391539043) = box34500_12_gram0_run0 :=
  box34500_12_gram0_run0_eq

private def box34500_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_12_gram0_run0 0 0 0 7 (100388837219630) false).map Grid.toRows)
private def box34500_12_gram0_left : Option (Grid 11) := box34500_12_gram0_leftRows.map Grid.ofRows
private theorem box34500_12_gram0_left_eq : splitChild? row34500Orientation.signs box34500_12_gram0_run0 0 0 0 7 (100388837219630) false = box34500_12_gram0_left := by decide +kernel

private def box34500_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_12_gram0_run0 0 0 0 7 (100388837219630) true).map Grid.toRows)
private def box34500_12_gram0_right : Option (Grid 11) := box34500_12_gram0_rightRows.map Grid.ofRows
private theorem box34500_12_gram0_right_eq : splitChild? row34500Orientation.signs box34500_12_gram0_run0 0 0 0 7 (100388837219630) true = box34500_12_gram0_right := by decide +kernel

private def box34500_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram0_left.bind (run row34500Orientation.signs 1 0x9072))).map Grid.toRows)
private def box34500_12_gram1_run0 : Option (Grid 11) := box34500_12_gram1_run0Rows.map Grid.ofRows
private theorem box34500_12_gram1_run0_eq : (box34500_12_gram0_left.bind (run row34500Orientation.signs 1 0x9072)) = box34500_12_gram1_run0 := by decide +kernel

private theorem box34500_12_gram1_run : box34500_12_gram0_left.bind (run row34500Orientation.signs 1 0x9072) = box34500_12_gram1_run0 :=
  box34500_12_gram1_run0_eq

private def box34500_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_12_gram1_run0 0 0 4 7 (-100388837219631) false).map Grid.toRows)
private def box34500_12_gram1_left : Option (Grid 11) := box34500_12_gram1_leftRows.map Grid.ofRows
private theorem box34500_12_gram1_left_eq : splitChild? row34500Orientation.signs box34500_12_gram1_run0 0 0 4 7 (-100388837219631) false = box34500_12_gram1_left := by decide +kernel

private def box34500_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_12_gram1_run0 0 0 4 7 (-100388837219631) true).map Grid.toRows)
private def box34500_12_gram1_right : Option (Grid 11) := box34500_12_gram1_rightRows.map Grid.ofRows
private theorem box34500_12_gram1_right_eq : splitChild? row34500Orientation.signs box34500_12_gram1_run0 0 0 4 7 (-100388837219631) true = box34500_12_gram1_right := by decide +kernel

private def box34500_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram1_left.bind (run row34500Orientation.signs 3 0x713071947340))).map Grid.toRows)
private def box34500_12_gram2_run0 : Option (Grid 11) := box34500_12_gram2_run0Rows.map Grid.ofRows
private theorem box34500_12_gram2_run0_eq : (box34500_12_gram1_left.bind (run row34500Orientation.signs 3 0x713071947340)) = box34500_12_gram2_run0 := by decide +kernel

private theorem box34500_12_gram2_run : box34500_12_gram1_left.bind (run row34500Orientation.signs 3 0x713071947340) = box34500_12_gram2_run0 :=
  box34500_12_gram2_run0_eq

private def box34500_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_12_gram2_run0 0 0 0 7 (50680265935300) false).map Grid.toRows)
private def box34500_12_gram2_left : Option (Grid 11) := box34500_12_gram2_leftRows.map Grid.ofRows
private theorem box34500_12_gram2_left_eq : splitChild? row34500Orientation.signs box34500_12_gram2_run0 0 0 0 7 (50680265935300) false = box34500_12_gram2_left := by decide +kernel

private def box34500_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_12_gram2_run0 0 0 0 7 (50680265935300) true).map Grid.toRows)
private def box34500_12_gram2_right : Option (Grid 11) := box34500_12_gram2_rightRows.map Grid.ofRows
private theorem box34500_12_gram2_right_eq : splitChild? row34500Orientation.signs box34500_12_gram2_run0 0 0 0 7 (50680265935300) true = box34500_12_gram2_right := by decide +kernel

private def box34500_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram2_left.bind (run row34500Orientation.signs 4 0x7041743071307310))).map Grid.toRows)
private def box34500_12_gram3_run0 : Option (Grid 11) := box34500_12_gram3_run0Rows.map Grid.ofRows
private theorem box34500_12_gram3_run0_eq : (box34500_12_gram2_left.bind (run row34500Orientation.signs 4 0x7041743071307310)) = box34500_12_gram3_run0 := by decide +kernel

private theorem box34500_12_gram3_run : box34500_12_gram2_left.bind (run row34500Orientation.signs 4 0x7041743071307310) = box34500_12_gram3_run0 :=
  box34500_12_gram3_run0_eq

def box34500_12_gram3 : Tree 11 := .close 4 0x7041743071307310
private theorem box34500_12_gram3_checked : box34500_12_gram3.checkToFrom row34500Orientation.signs (fun _ => false) box34500_12_gram2_left = true :=
  Tree.checkToFrom_close_eq box34500_12_gram3_run (by decide +kernel)

private def box34500_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram2_right.bind (run row34500Orientation.signs 8 0x754171407430731071a570947593a7817340))).map Grid.toRows)
private def box34500_12_gram4_run0 : Option (Grid 11) := box34500_12_gram4_run0Rows.map Grid.ofRows
private theorem box34500_12_gram4_run0_eq : (box34500_12_gram2_right.bind (run row34500Orientation.signs 8 0x754171407430731071a570947593a7817340)) = box34500_12_gram4_run0 := by decide +kernel

private def box34500_12_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram4_run0.bind (run row34500Orientation.signs 1 0x7541))).map Grid.toRows)
private def box34500_12_gram4_run8 : Option (Grid 11) := box34500_12_gram4_run8Rows.map Grid.ofRows
private theorem box34500_12_gram4_run8_eq : (box34500_12_gram4_run0.bind (run row34500Orientation.signs 1 0x7541)) = box34500_12_gram4_run8 := by decide +kernel

private theorem box34500_12_gram4_run : box34500_12_gram2_right.bind (run row34500Orientation.signs 9 0x754171407430731071a570947593a7817340) = box34500_12_gram4_run8 :=
  run_from_eq row34500Orientation.signs 8 1 0x754171407430731071a570947593a7817340 box34500_12_gram4_run0_eq (box34500_12_gram4_run8_eq)

def box34500_12_gram4 : Tree 11 := .close 9 0x754171407430731071a570947593a7817340
private theorem box34500_12_gram4_checked : box34500_12_gram4.checkToFrom row34500Orientation.signs (fun _ => false) box34500_12_gram2_right = true :=
  Tree.checkToFrom_close_eq box34500_12_gram4_run (by decide +kernel)

def box34500_12_gram2 : Tree 11 := .split 3 0x713071947340 0 7 (50680265935300) box34500_12_gram3 box34500_12_gram4
private theorem box34500_12_gram2_checked : box34500_12_gram2.checkToFrom row34500Orientation.signs (fun _ => false) box34500_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box34500_12_gram2_run box34500_12_gram2_left_eq box34500_12_gram2_right_eq box34500_12_gram3_checked box34500_12_gram4_checked

private theorem box34500_12_gram5_run : box34500_12_gram1_right.bind (run row34500Orientation.signs 0 0x0) = box34500_12_gram1_right :=
  run_from_zero row34500Orientation.signs 0 box34500_12_gram1_right

private def box34500_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_12_gram1_right 0 0 4 7 (-50680265935301) false).map Grid.toRows)
private def box34500_12_gram5_left : Option (Grid 11) := box34500_12_gram5_leftRows.map Grid.ofRows
private theorem box34500_12_gram5_left_eq : splitChild? row34500Orientation.signs box34500_12_gram1_right 0 0 4 7 (-50680265935301) false = box34500_12_gram5_left := by decide +kernel

private def box34500_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_12_gram1_right 0 0 4 7 (-50680265935301) true).map Grid.toRows)
private def box34500_12_gram5_right : Option (Grid 11) := box34500_12_gram5_rightRows.map Grid.ofRows
private theorem box34500_12_gram5_right_eq : splitChild? row34500Orientation.signs box34500_12_gram1_right 0 0 4 7 (-50680265935301) true = box34500_12_gram5_right := by decide +kernel

private def box34500_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram5_left.bind (run row34500Orientation.signs 8 0x5194917454717541914071407130719490747340))).map Grid.toRows)
private def box34500_12_gram6_run0 : Option (Grid 11) := box34500_12_gram6_run0Rows.map Grid.ofRows
private theorem box34500_12_gram6_run0_eq : (box34500_12_gram5_left.bind (run row34500Orientation.signs 8 0x5194917454717541914071407130719490747340)) = box34500_12_gram6_run0 := by decide +kernel

private def box34500_12_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram6_run0.bind (run row34500Orientation.signs 2 0x51949174))).map Grid.toRows)
private def box34500_12_gram6_run8 : Option (Grid 11) := box34500_12_gram6_run8Rows.map Grid.ofRows
private theorem box34500_12_gram6_run8_eq : (box34500_12_gram6_run0.bind (run row34500Orientation.signs 2 0x51949174)) = box34500_12_gram6_run8 := by decide +kernel

private theorem box34500_12_gram6_run : box34500_12_gram5_left.bind (run row34500Orientation.signs 10 0x5194917454717541914071407130719490747340) = box34500_12_gram6_run8 :=
  run_from_eq row34500Orientation.signs 8 2 0x5194917454717541914071407130719490747340 box34500_12_gram6_run0_eq (box34500_12_gram6_run8_eq)

def box34500_12_gram6 : Tree 11 := .close 10 0x5194917454717541914071407130719490747340
private theorem box34500_12_gram6_checked : box34500_12_gram6.checkToFrom row34500Orientation.signs (fun _ => false) box34500_12_gram5_left = true :=
  Tree.checkToFrom_close_eq box34500_12_gram6_run (by decide +kernel)

private def box34500_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram5_right.bind (run row34500Orientation.signs 8 0x3210213032102130321021307194927432707340))).map Grid.toRows)
private def box34500_12_gram7_run0 : Option (Grid 11) := box34500_12_gram7_run0Rows.map Grid.ofRows
private theorem box34500_12_gram7_run0_eq : (box34500_12_gram5_right.bind (run row34500Orientation.signs 8 0x3210213032102130321021307194927432707340)) = box34500_12_gram7_run0 := by decide +kernel

private def box34500_12_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram7_run0.bind (run row34500Orientation.signs 2 0x32102130))).map Grid.toRows)
private def box34500_12_gram7_run8 : Option (Grid 11) := box34500_12_gram7_run8Rows.map Grid.ofRows
private theorem box34500_12_gram7_run8_eq : (box34500_12_gram7_run0.bind (run row34500Orientation.signs 2 0x32102130)) = box34500_12_gram7_run8 := by decide +kernel

private theorem box34500_12_gram7_run : box34500_12_gram5_right.bind (run row34500Orientation.signs 10 0x3210213032102130321021307194927432707340) = box34500_12_gram7_run8 :=
  run_from_eq row34500Orientation.signs 8 2 0x3210213032102130321021307194927432707340 box34500_12_gram7_run0_eq (box34500_12_gram7_run8_eq)

private def box34500_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_12_gram7_run8 0 0 0 7 (50680265935300) false).map Grid.toRows)
private def box34500_12_gram7_left : Option (Grid 11) := box34500_12_gram7_leftRows.map Grid.ofRows
private theorem box34500_12_gram7_left_eq : splitChild? row34500Orientation.signs box34500_12_gram7_run8 0 0 0 7 (50680265935300) false = box34500_12_gram7_left := by decide +kernel

private def box34500_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_12_gram7_run8 0 0 0 7 (50680265935300) true).map Grid.toRows)
private def box34500_12_gram7_right : Option (Grid 11) := box34500_12_gram7_rightRows.map Grid.ofRows
private theorem box34500_12_gram7_right_eq : splitChild? row34500Orientation.signs box34500_12_gram7_run8 0 0 0 7 (50680265935300) true = box34500_12_gram7_right := by decide +kernel

private def box34500_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram7_left.bind (run row34500Orientation.signs 8 0x706470627621602121303270734071407130))).map Grid.toRows)
private def box34500_12_gram8_run0 : Option (Grid 11) := box34500_12_gram8_run0Rows.map Grid.ofRows
private theorem box34500_12_gram8_run0_eq : (box34500_12_gram7_left.bind (run row34500Orientation.signs 8 0x706470627621602121303270734071407130)) = box34500_12_gram8_run0 := by decide +kernel

private def box34500_12_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram8_run0.bind (run row34500Orientation.signs 1 0x7064))).map Grid.toRows)
private def box34500_12_gram8_run8 : Option (Grid 11) := box34500_12_gram8_run8Rows.map Grid.ofRows
private theorem box34500_12_gram8_run8_eq : (box34500_12_gram8_run0.bind (run row34500Orientation.signs 1 0x7064)) = box34500_12_gram8_run8 := by decide +kernel

private theorem box34500_12_gram8_run : box34500_12_gram7_left.bind (run row34500Orientation.signs 9 0x706470627621602121303270734071407130) = box34500_12_gram8_run8 :=
  run_from_eq row34500Orientation.signs 8 1 0x706470627621602121303270734071407130 box34500_12_gram8_run0_eq (box34500_12_gram8_run8_eq)

def box34500_12_gram8 : Tree 11 := .close 9 0x706470627621602121303270734071407130
private theorem box34500_12_gram8_checked : box34500_12_gram8.checkToFrom row34500Orientation.signs (fun _ => false) box34500_12_gram7_left = true :=
  Tree.checkToFrom_close_eq box34500_12_gram8_run (by decide +kernel)

private def box34500_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram7_right.bind (run row34500Orientation.signs 8 0xa152a132a261218061203210a39832985297a195607482935293a95375417621a3909280218098707540714082303210a098a985719485938093a05174909870914054309130213052103210509380439072847092302130927480739072427032707340))).map Grid.toRows)
private def box34500_12_gram9_run0 : Option (Grid 11) := box34500_12_gram9_run0Rows.map Grid.ofRows
private theorem box34500_12_gram9_run0_eq : (box34500_12_gram7_right.bind (run row34500Orientation.signs 8 0xa152a132a261218061203210a39832985297a195607482935293a95375417621a3909280218098707540714082303210a098a985719485938093a05174909870914054309130213052103210509380439072847092302130927480739072427032707340)) = box34500_12_gram9_run0 := by decide +kernel

private def box34500_12_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram9_run0.bind (run row34500Orientation.signs 8 0xa152a132a261218061203210a39832985297a195607482935293a95375417621a3909280218098707540714082303210a098a985719485938093a051749098709140543091302130521032105093804390728470))).map Grid.toRows)
private def box34500_12_gram9_run8 : Option (Grid 11) := box34500_12_gram9_run8Rows.map Grid.ofRows
private theorem box34500_12_gram9_run8_eq : (box34500_12_gram9_run0.bind (run row34500Orientation.signs 8 0xa152a132a261218061203210a39832985297a195607482935293a95375417621a3909280218098707540714082303210a098a985719485938093a051749098709140543091302130521032105093804390728470)) = box34500_12_gram9_run8 := by decide +kernel

private def box34500_12_gram9_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram9_run8.bind (run row34500Orientation.signs 8 0xa152a132a261218061203210a39832985297a195607482935293a95375417621a3909280218098707540714082303210a098a985719485938093a0517490987091405430))).map Grid.toRows)
private def box34500_12_gram9_run16 : Option (Grid 11) := box34500_12_gram9_run16Rows.map Grid.ofRows
private theorem box34500_12_gram9_run16_eq : (box34500_12_gram9_run8.bind (run row34500Orientation.signs 8 0xa152a132a261218061203210a39832985297a195607482935293a95375417621a3909280218098707540714082303210a098a985719485938093a0517490987091405430)) = box34500_12_gram9_run16 := by decide +kernel

private def box34500_12_gram9_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram9_run16.bind (run row34500Orientation.signs 8 0xa152a132a261218061203210a39832985297a195607482935293a95375417621a3909280218098707540714082303210a098a985))).map Grid.toRows)
private def box34500_12_gram9_run24 : Option (Grid 11) := box34500_12_gram9_run24Rows.map Grid.ofRows
private theorem box34500_12_gram9_run24_eq : (box34500_12_gram9_run16.bind (run row34500Orientation.signs 8 0xa152a132a261218061203210a39832985297a195607482935293a95375417621a3909280218098707540714082303210a098a985)) = box34500_12_gram9_run24 := by decide +kernel

private def box34500_12_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram9_run24.bind (run row34500Orientation.signs 8 0xa152a132a261218061203210a39832985297a195607482935293a95375417621a3909280))).map Grid.toRows)
private def box34500_12_gram9_run32 : Option (Grid 11) := box34500_12_gram9_run32Rows.map Grid.ofRows
private theorem box34500_12_gram9_run32_eq : (box34500_12_gram9_run24.bind (run row34500Orientation.signs 8 0xa152a132a261218061203210a39832985297a195607482935293a95375417621a3909280)) = box34500_12_gram9_run32 := by decide +kernel

private def box34500_12_gram9_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram9_run32.bind (run row34500Orientation.signs 8 0xa152a132a261218061203210a39832985297a195))).map Grid.toRows)
private def box34500_12_gram9_run40 : Option (Grid 11) := box34500_12_gram9_run40Rows.map Grid.ofRows
private theorem box34500_12_gram9_run40_eq : (box34500_12_gram9_run32.bind (run row34500Orientation.signs 8 0xa152a132a261218061203210a39832985297a195)) = box34500_12_gram9_run40 := by decide +kernel

private def box34500_12_gram9_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram9_run40.bind (run row34500Orientation.signs 2 0xa152a132))).map Grid.toRows)
private def box34500_12_gram9_run48 : Option (Grid 11) := box34500_12_gram9_run48Rows.map Grid.ofRows
private theorem box34500_12_gram9_run48_eq : (box34500_12_gram9_run40.bind (run row34500Orientation.signs 2 0xa152a132)) = box34500_12_gram9_run48 := by decide +kernel

private theorem box34500_12_gram9_run : box34500_12_gram7_right.bind (run row34500Orientation.signs 50 0xa152a132a261218061203210a39832985297a195607482935293a95375417621a3909280218098707540714082303210a098a985719485938093a05174909870914054309130213052103210509380439072847092302130927480739072427032707340) = box34500_12_gram9_run48 :=
  run_from_eq row34500Orientation.signs 8 42 0xa152a132a261218061203210a39832985297a195607482935293a95375417621a3909280218098707540714082303210a098a985719485938093a05174909870914054309130213052103210509380439072847092302130927480739072427032707340 box34500_12_gram9_run0_eq (run_from_eq row34500Orientation.signs 8 34 0xa152a132a261218061203210a39832985297a195607482935293a95375417621a3909280218098707540714082303210a098a985719485938093a051749098709140543091302130521032105093804390728470 box34500_12_gram9_run8_eq (run_from_eq row34500Orientation.signs 8 26 0xa152a132a261218061203210a39832985297a195607482935293a95375417621a3909280218098707540714082303210a098a985719485938093a0517490987091405430 box34500_12_gram9_run16_eq (run_from_eq row34500Orientation.signs 8 18 0xa152a132a261218061203210a39832985297a195607482935293a95375417621a3909280218098707540714082303210a098a985 box34500_12_gram9_run24_eq (run_from_eq row34500Orientation.signs 8 10 0xa152a132a261218061203210a39832985297a195607482935293a95375417621a3909280 box34500_12_gram9_run32_eq (run_from_eq row34500Orientation.signs 8 2 0xa152a132a261218061203210a39832985297a195 box34500_12_gram9_run40_eq (box34500_12_gram9_run48_eq))))))

def box34500_12_gram9 : Tree 11 := .close 50 0xa152a132a261218061203210a39832985297a195607482935293a95375417621a3909280218098707540714082303210a098a985719485938093a05174909870914054309130213052103210509380439072847092302130927480739072427032707340
private theorem box34500_12_gram9_checked : box34500_12_gram9.checkToFrom row34500Orientation.signs (fun _ => false) box34500_12_gram7_right = true :=
  Tree.checkToFrom_close_eq box34500_12_gram9_run (by decide +kernel)

def box34500_12_gram7 : Tree 11 := .split 10 0x3210213032102130321021307194927432707340 0 7 (50680265935300) box34500_12_gram8 box34500_12_gram9
private theorem box34500_12_gram7_checked : box34500_12_gram7.checkToFrom row34500Orientation.signs (fun _ => false) box34500_12_gram5_right = true :=
  Tree.checkToFrom_split_eq box34500_12_gram7_run box34500_12_gram7_left_eq box34500_12_gram7_right_eq box34500_12_gram8_checked box34500_12_gram9_checked

def box34500_12_gram5 : Tree 11 := .split 0 0x0 4 7 (-50680265935301) box34500_12_gram6 box34500_12_gram7
private theorem box34500_12_gram5_checked : box34500_12_gram5.checkToFrom row34500Orientation.signs (fun _ => false) box34500_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box34500_12_gram5_run box34500_12_gram5_left_eq box34500_12_gram5_right_eq box34500_12_gram6_checked box34500_12_gram7_checked

def box34500_12_gram1 : Tree 11 := .split 1 0x9072 4 7 (-100388837219631) box34500_12_gram2 box34500_12_gram5
private theorem box34500_12_gram1_checked : box34500_12_gram1.checkToFrom row34500Orientation.signs (fun _ => false) box34500_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box34500_12_gram1_run box34500_12_gram1_left_eq box34500_12_gram1_right_eq box34500_12_gram2_checked box34500_12_gram5_checked

private theorem box34500_12_gram10_run : box34500_12_gram0_right.bind (run row34500Orientation.signs 0 0x0) = box34500_12_gram0_right :=
  run_from_zero row34500Orientation.signs 0 box34500_12_gram0_right

private def box34500_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_12_gram0_right 0 0 4 7 (-100388837219631) false).map Grid.toRows)
private def box34500_12_gram10_left : Option (Grid 11) := box34500_12_gram10_leftRows.map Grid.ofRows
private theorem box34500_12_gram10_left_eq : splitChild? row34500Orientation.signs box34500_12_gram0_right 0 0 4 7 (-100388837219631) false = box34500_12_gram10_left := by decide +kernel

private def box34500_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_12_gram0_right 0 0 4 7 (-100388837219631) true).map Grid.toRows)
private def box34500_12_gram10_right : Option (Grid 11) := box34500_12_gram10_rightRows.map Grid.ofRows
private theorem box34500_12_gram10_right_eq : splitChild? row34500Orientation.signs box34500_12_gram0_right 0 0 4 7 (-100388837219631) true = box34500_12_gram10_right := by decide +kernel

private theorem box34500_12_gram11_run : box34500_12_gram10_left.bind (run row34500Orientation.signs 0 0x0) = box34500_12_gram10_left :=
  run_from_zero row34500Orientation.signs 0 box34500_12_gram10_left

private def box34500_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_12_gram10_left 0 0 0 7 (150097408503960) false).map Grid.toRows)
private def box34500_12_gram11_left : Option (Grid 11) := box34500_12_gram11_leftRows.map Grid.ofRows
private theorem box34500_12_gram11_left_eq : splitChild? row34500Orientation.signs box34500_12_gram10_left 0 0 0 7 (150097408503960) false = box34500_12_gram11_left := by decide +kernel

private def box34500_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_12_gram10_left 0 0 0 7 (150097408503960) true).map Grid.toRows)
private def box34500_12_gram11_right : Option (Grid 11) := box34500_12_gram11_rightRows.map Grid.ofRows
private theorem box34500_12_gram11_right_eq : splitChild? row34500Orientation.signs box34500_12_gram10_left 0 0 0 7 (150097408503960) true = box34500_12_gram11_right := by decide +kernel

private def box34500_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram11_left.bind (run row34500Orientation.signs 2 0x71307340))).map Grid.toRows)
private def box34500_12_gram12_run0 : Option (Grid 11) := box34500_12_gram12_run0Rows.map Grid.ofRows
private theorem box34500_12_gram12_run0_eq : (box34500_12_gram11_left.bind (run row34500Orientation.signs 2 0x71307340)) = box34500_12_gram12_run0 := by decide +kernel

private theorem box34500_12_gram12_run : box34500_12_gram11_left.bind (run row34500Orientation.signs 2 0x71307340) = box34500_12_gram12_run0 :=
  box34500_12_gram12_run0_eq

private def box34500_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_12_gram12_run0 0 0 4 7 (-150097408503961) false).map Grid.toRows)
private def box34500_12_gram12_left : Option (Grid 11) := box34500_12_gram12_leftRows.map Grid.ofRows
private theorem box34500_12_gram12_left_eq : splitChild? row34500Orientation.signs box34500_12_gram12_run0 0 0 4 7 (-150097408503961) false = box34500_12_gram12_left := by decide +kernel

private def box34500_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_12_gram12_run0 0 0 4 7 (-150097408503961) true).map Grid.toRows)
private def box34500_12_gram12_right : Option (Grid 11) := box34500_12_gram12_rightRows.map Grid.ofRows
private theorem box34500_12_gram12_right_eq : splitChild? row34500Orientation.signs box34500_12_gram12_run0 0 0 4 7 (-150097408503961) true = box34500_12_gram12_right := by decide +kernel

private def box34500_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram12_left.bind (run row34500Orientation.signs 8 0x21a5a18452939273a261a2517390a46073402130321090872196a1957094927392536072a061a0519841904176909640914091879087a9759875a4755273507380436072857184718541713021305497528771a584757694759332707340))).map Grid.toRows)
private def box34500_12_gram13_run0 : Option (Grid 11) := box34500_12_gram13_run0Rows.map Grid.ofRows
private theorem box34500_12_gram13_run0_eq : (box34500_12_gram12_left.bind (run row34500Orientation.signs 8 0x21a5a18452939273a261a2517390a46073402130321090872196a1957094927392536072a061a0519841904176909640914091879087a9759875a4755273507380436072857184718541713021305497528771a584757694759332707340)) = box34500_12_gram13_run0 := by decide +kernel

private def box34500_12_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram13_run0.bind (run row34500Orientation.signs 8 0x21a5a18452939273a261a2517390a46073402130321090872196a1957094927392536072a061a0519841904176909640914091879087a9759875a475527350738043607285718471854171302130))).map Grid.toRows)
private def box34500_12_gram13_run8 : Option (Grid 11) := box34500_12_gram13_run8Rows.map Grid.ofRows
private theorem box34500_12_gram13_run8_eq : (box34500_12_gram13_run0.bind (run row34500Orientation.signs 8 0x21a5a18452939273a261a2517390a46073402130321090872196a1957094927392536072a061a0519841904176909640914091879087a9759875a475527350738043607285718471854171302130)) = box34500_12_gram13_run8 := by decide +kernel

private def box34500_12_gram13_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram13_run8.bind (run row34500Orientation.signs 8 0x21a5a18452939273a261a2517390a46073402130321090872196a1957094927392536072a061a0519841904176909640914091879087a9759875a4755273))).map Grid.toRows)
private def box34500_12_gram13_run16 : Option (Grid 11) := box34500_12_gram13_run16Rows.map Grid.ofRows
private theorem box34500_12_gram13_run16_eq : (box34500_12_gram13_run8.bind (run row34500Orientation.signs 8 0x21a5a18452939273a261a2517390a46073402130321090872196a1957094927392536072a061a0519841904176909640914091879087a9759875a4755273)) = box34500_12_gram13_run16 := by decide +kernel

private def box34500_12_gram13_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram13_run16.bind (run row34500Orientation.signs 8 0x21a5a18452939273a261a2517390a46073402130321090872196a1957094927392536072a061a051984190417690))).map Grid.toRows)
private def box34500_12_gram13_run24 : Option (Grid 11) := box34500_12_gram13_run24Rows.map Grid.ofRows
private theorem box34500_12_gram13_run24_eq : (box34500_12_gram13_run16.bind (run row34500Orientation.signs 8 0x21a5a18452939273a261a2517390a46073402130321090872196a1957094927392536072a061a051984190417690)) = box34500_12_gram13_run24 := by decide +kernel

private def box34500_12_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram13_run24.bind (run row34500Orientation.signs 8 0x21a5a18452939273a261a2517390a46073402130321090872196a1957094))).map Grid.toRows)
private def box34500_12_gram13_run32 : Option (Grid 11) := box34500_12_gram13_run32Rows.map Grid.ofRows
private theorem box34500_12_gram13_run32_eq : (box34500_12_gram13_run24.bind (run row34500Orientation.signs 8 0x21a5a18452939273a261a2517390a46073402130321090872196a1957094)) = box34500_12_gram13_run32 := by decide +kernel

private def box34500_12_gram13_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram13_run32.bind (run row34500Orientation.signs 7 0x21a5a18452939273a261a2517390))).map Grid.toRows)
private def box34500_12_gram13_run40 : Option (Grid 11) := box34500_12_gram13_run40Rows.map Grid.ofRows
private theorem box34500_12_gram13_run40_eq : (box34500_12_gram13_run32.bind (run row34500Orientation.signs 7 0x21a5a18452939273a261a2517390)) = box34500_12_gram13_run40 := by decide +kernel

private theorem box34500_12_gram13_run : box34500_12_gram12_left.bind (run row34500Orientation.signs 47 0x21a5a18452939273a261a2517390a46073402130321090872196a1957094927392536072a061a0519841904176909640914091879087a9759875a4755273507380436072857184718541713021305497528771a584757694759332707340) = box34500_12_gram13_run40 :=
  run_from_eq row34500Orientation.signs 8 39 0x21a5a18452939273a261a2517390a46073402130321090872196a1957094927392536072a061a0519841904176909640914091879087a9759875a4755273507380436072857184718541713021305497528771a584757694759332707340 box34500_12_gram13_run0_eq (run_from_eq row34500Orientation.signs 8 31 0x21a5a18452939273a261a2517390a46073402130321090872196a1957094927392536072a061a0519841904176909640914091879087a9759875a475527350738043607285718471854171302130 box34500_12_gram13_run8_eq (run_from_eq row34500Orientation.signs 8 23 0x21a5a18452939273a261a2517390a46073402130321090872196a1957094927392536072a061a0519841904176909640914091879087a9759875a4755273 box34500_12_gram13_run16_eq (run_from_eq row34500Orientation.signs 8 15 0x21a5a18452939273a261a2517390a46073402130321090872196a1957094927392536072a061a051984190417690 box34500_12_gram13_run24_eq (run_from_eq row34500Orientation.signs 8 7 0x21a5a18452939273a261a2517390a46073402130321090872196a1957094 box34500_12_gram13_run32_eq (box34500_12_gram13_run40_eq)))))

def box34500_12_gram13 : Tree 11 := .close 47 0x21a5a18452939273a261a2517390a46073402130321090872196a1957094927392536072a061a0519841904176909640914091879087a9759875a4755273507380436072857184718541713021305497528771a584757694759332707340
private theorem box34500_12_gram13_checked : box34500_12_gram13.checkToFrom row34500Orientation.signs (fun _ => false) box34500_12_gram12_left = true :=
  Tree.checkToFrom_close_eq box34500_12_gram13_run (by decide +kernel)

private def box34500_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram12_right.bind (run row34500Orientation.signs 2 0x75947194))).map Grid.toRows)
private def box34500_12_gram14_run0 : Option (Grid 11) := box34500_12_gram14_run0Rows.map Grid.ofRows
private theorem box34500_12_gram14_run0_eq : (box34500_12_gram12_right.bind (run row34500Orientation.signs 2 0x75947194)) = box34500_12_gram14_run0 := by decide +kernel

private theorem box34500_12_gram14_run : box34500_12_gram12_right.bind (run row34500Orientation.signs 2 0x75947194) = box34500_12_gram14_run0 :=
  box34500_12_gram14_run0_eq

private def box34500_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_12_gram14_run0 0 0 0 7 (125243122861795) false).map Grid.toRows)
private def box34500_12_gram14_left : Option (Grid 11) := box34500_12_gram14_leftRows.map Grid.ofRows
private theorem box34500_12_gram14_left_eq : splitChild? row34500Orientation.signs box34500_12_gram14_run0 0 0 0 7 (125243122861795) false = box34500_12_gram14_left := by decide +kernel

private def box34500_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_12_gram14_run0 0 0 0 7 (125243122861795) true).map Grid.toRows)
private def box34500_12_gram14_right : Option (Grid 11) := box34500_12_gram14_rightRows.map Grid.ofRows
private theorem box34500_12_gram14_right_eq : splitChild? row34500Orientation.signs box34500_12_gram14_run0 0 0 0 7 (125243122861795) true = box34500_12_gram14_right := by decide +kernel

private def box34500_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram14_left.bind (run row34500Orientation.signs 3 0x709490749072))).map Grid.toRows)
private def box34500_12_gram15_run0 : Option (Grid 11) := box34500_12_gram15_run0Rows.map Grid.ofRows
private theorem box34500_12_gram15_run0_eq : (box34500_12_gram14_left.bind (run row34500Orientation.signs 3 0x709490749072)) = box34500_12_gram15_run0 := by decide +kernel

private theorem box34500_12_gram15_run : box34500_12_gram14_left.bind (run row34500Orientation.signs 3 0x709490749072) = box34500_12_gram15_run0 :=
  box34500_12_gram15_run0_eq

def box34500_12_gram15 : Tree 11 := .close 3 0x709490749072
private theorem box34500_12_gram15_checked : box34500_12_gram15.checkToFrom row34500Orientation.signs (fun _ => false) box34500_12_gram14_left = true :=
  Tree.checkToFrom_close_eq box34500_12_gram15_run (by decide +kernel)

private def box34500_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram14_right.bind (run row34500Orientation.signs 8 0x70949074905450435471759373407140))).map Grid.toRows)
private def box34500_12_gram16_run0 : Option (Grid 11) := box34500_12_gram16_run0Rows.map Grid.ofRows
private theorem box34500_12_gram16_run0_eq : (box34500_12_gram14_right.bind (run row34500Orientation.signs 8 0x70949074905450435471759373407140)) = box34500_12_gram16_run0 := by decide +kernel

private theorem box34500_12_gram16_run : box34500_12_gram14_right.bind (run row34500Orientation.signs 8 0x70949074905450435471759373407140) = box34500_12_gram16_run0 :=
  box34500_12_gram16_run0_eq

def box34500_12_gram16 : Tree 11 := .close 8 0x70949074905450435471759373407140
private theorem box34500_12_gram16_checked : box34500_12_gram16.checkToFrom row34500Orientation.signs (fun _ => false) box34500_12_gram14_right = true :=
  Tree.checkToFrom_close_eq box34500_12_gram16_run (by decide +kernel)

def box34500_12_gram14 : Tree 11 := .split 2 0x75947194 0 7 (125243122861795) box34500_12_gram15 box34500_12_gram16
private theorem box34500_12_gram14_checked : box34500_12_gram14.checkToFrom row34500Orientation.signs (fun _ => false) box34500_12_gram12_right = true :=
  Tree.checkToFrom_split_eq box34500_12_gram14_run box34500_12_gram14_left_eq box34500_12_gram14_right_eq box34500_12_gram15_checked box34500_12_gram16_checked

def box34500_12_gram12 : Tree 11 := .split 2 0x71307340 4 7 (-150097408503961) box34500_12_gram13 box34500_12_gram14
private theorem box34500_12_gram12_checked : box34500_12_gram12.checkToFrom row34500Orientation.signs (fun _ => false) box34500_12_gram11_left = true :=
  Tree.checkToFrom_split_eq box34500_12_gram12_run box34500_12_gram12_left_eq box34500_12_gram12_right_eq box34500_12_gram13_checked box34500_12_gram14_checked

private def box34500_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram11_right.bind (run row34500Orientation.signs 1 0x7320))).map Grid.toRows)
private def box34500_12_gram17_run0 : Option (Grid 11) := box34500_12_gram17_run0Rows.map Grid.ofRows
private theorem box34500_12_gram17_run0_eq : (box34500_12_gram11_right.bind (run row34500Orientation.signs 1 0x7320)) = box34500_12_gram17_run0 := by decide +kernel

private theorem box34500_12_gram17_run : box34500_12_gram11_right.bind (run row34500Orientation.signs 1 0x7320) = box34500_12_gram17_run0 :=
  box34500_12_gram17_run0_eq

private def box34500_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_12_gram17_run0 0 0 4 7 (-150097408503961) false).map Grid.toRows)
private def box34500_12_gram17_left : Option (Grid 11) := box34500_12_gram17_leftRows.map Grid.ofRows
private theorem box34500_12_gram17_left_eq : splitChild? row34500Orientation.signs box34500_12_gram17_run0 0 0 4 7 (-150097408503961) false = box34500_12_gram17_left := by decide +kernel

private def box34500_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_12_gram17_run0 0 0 4 7 (-150097408503961) true).map Grid.toRows)
private def box34500_12_gram17_right : Option (Grid 11) := box34500_12_gram17_rightRows.map Grid.ofRows
private theorem box34500_12_gram17_right_eq : splitChild? row34500Orientation.signs box34500_12_gram17_run0 0 0 4 7 (-150097408503961) true = box34500_12_gram17_right := by decide +kernel

private def box34500_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram17_left.bind (run row34500Orientation.signs 8 0x927360723290762092736072906232909273906232907620927360729062329076209273607290623290762092733290906292739253607252735287759382703270769473948074))).map Grid.toRows)
private def box34500_12_gram18_run0 : Option (Grid 11) := box34500_12_gram18_run0Rows.map Grid.ofRows
private theorem box34500_12_gram18_run0_eq : (box34500_12_gram17_left.bind (run row34500Orientation.signs 8 0x927360723290762092736072906232909273906232907620927360729062329076209273607290623290762092733290906292739253607252735287759382703270769473948074)) = box34500_12_gram18_run0 := by decide +kernel

private def box34500_12_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram18_run0.bind (run row34500Orientation.signs 8 0x9273607232907620927360729062329092739062329076209273607290623290762092736072906232907620927332909062927392536072))).map Grid.toRows)
private def box34500_12_gram18_run8 : Option (Grid 11) := box34500_12_gram18_run8Rows.map Grid.ofRows
private theorem box34500_12_gram18_run8_eq : (box34500_12_gram18_run0.bind (run row34500Orientation.signs 8 0x9273607232907620927360729062329092739062329076209273607290623290762092736072906232907620927332909062927392536072)) = box34500_12_gram18_run8 := by decide +kernel

private def box34500_12_gram18_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram18_run8.bind (run row34500Orientation.signs 8 0x92736072329076209273607290623290927390623290762092736072906232907620927360729062))).map Grid.toRows)
private def box34500_12_gram18_run16 : Option (Grid 11) := box34500_12_gram18_run16Rows.map Grid.ofRows
private theorem box34500_12_gram18_run16_eq : (box34500_12_gram18_run8.bind (run row34500Orientation.signs 8 0x92736072329076209273607290623290927390623290762092736072906232907620927360729062)) = box34500_12_gram18_run16 := by decide +kernel

private def box34500_12_gram18_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram18_run16.bind (run row34500Orientation.signs 8 0x927360723290762092736072906232909273906232907620))).map Grid.toRows)
private def box34500_12_gram18_run24 : Option (Grid 11) := box34500_12_gram18_run24Rows.map Grid.ofRows
private theorem box34500_12_gram18_run24_eq : (box34500_12_gram18_run16.bind (run row34500Orientation.signs 8 0x927360723290762092736072906232909273906232907620)) = box34500_12_gram18_run24 := by decide +kernel

private def box34500_12_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram18_run24.bind (run row34500Orientation.signs 4 0x9273607232907620))).map Grid.toRows)
private def box34500_12_gram18_run32 : Option (Grid 11) := box34500_12_gram18_run32Rows.map Grid.ofRows
private theorem box34500_12_gram18_run32_eq : (box34500_12_gram18_run24.bind (run row34500Orientation.signs 4 0x9273607232907620)) = box34500_12_gram18_run32 := by decide +kernel

private theorem box34500_12_gram18_run : box34500_12_gram17_left.bind (run row34500Orientation.signs 36 0x927360723290762092736072906232909273906232907620927360729062329076209273607290623290762092733290906292739253607252735287759382703270769473948074) = box34500_12_gram18_run32 :=
  run_from_eq row34500Orientation.signs 8 28 0x927360723290762092736072906232909273906232907620927360729062329076209273607290623290762092733290906292739253607252735287759382703270769473948074 box34500_12_gram18_run0_eq (run_from_eq row34500Orientation.signs 8 20 0x9273607232907620927360729062329092739062329076209273607290623290762092736072906232907620927332909062927392536072 box34500_12_gram18_run8_eq (run_from_eq row34500Orientation.signs 8 12 0x92736072329076209273607290623290927390623290762092736072906232907620927360729062 box34500_12_gram18_run16_eq (run_from_eq row34500Orientation.signs 8 4 0x927360723290762092736072906232909273906232907620 box34500_12_gram18_run24_eq (box34500_12_gram18_run32_eq))))

private def box34500_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_12_gram18_run32 0 0 0 7 (174951694146125) false).map Grid.toRows)
private def box34500_12_gram18_left : Option (Grid 11) := box34500_12_gram18_leftRows.map Grid.ofRows
private theorem box34500_12_gram18_left_eq : splitChild? row34500Orientation.signs box34500_12_gram18_run32 0 0 0 7 (174951694146125) false = box34500_12_gram18_left := by decide +kernel

private def box34500_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_12_gram18_run32 0 0 0 7 (174951694146125) true).map Grid.toRows)
private def box34500_12_gram18_right : Option (Grid 11) := box34500_12_gram18_rightRows.map Grid.ofRows
private theorem box34500_12_gram18_right_eq : splitChild? row34500Orientation.signs box34500_12_gram18_run32 0 0 0 7 (174951694146125) true = box34500_12_gram18_right := by decide +kernel

private def box34500_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram18_left.bind (run row34500Orientation.signs 8 0x61a881a6a1757593a781864093406140713084979087a195a97571947593807360729832913282703270734021307620))).map Grid.toRows)
private def box34500_12_gram19_run0 : Option (Grid 11) := box34500_12_gram19_run0Rows.map Grid.ofRows
private theorem box34500_12_gram19_run0_eq : (box34500_12_gram18_left.bind (run row34500Orientation.signs 8 0x61a881a6a1757593a781864093406140713084979087a195a97571947593807360729832913282703270734021307620)) = box34500_12_gram19_run0 := by decide +kernel

private def box34500_12_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram19_run0.bind (run row34500Orientation.signs 8 0x61a881a6a1757593a781864093406140713084979087a195a975719475938073))).map Grid.toRows)
private def box34500_12_gram19_run8 : Option (Grid 11) := box34500_12_gram19_run8Rows.map Grid.ofRows
private theorem box34500_12_gram19_run8_eq : (box34500_12_gram19_run0.bind (run row34500Orientation.signs 8 0x61a881a6a1757593a781864093406140713084979087a195a975719475938073)) = box34500_12_gram19_run8 := by decide +kernel

private def box34500_12_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram19_run8.bind (run row34500Orientation.signs 8 0x61a881a6a1757593a781864093406140))).map Grid.toRows)
private def box34500_12_gram19_run16 : Option (Grid 11) := box34500_12_gram19_run16Rows.map Grid.ofRows
private theorem box34500_12_gram19_run16_eq : (box34500_12_gram19_run8.bind (run row34500Orientation.signs 8 0x61a881a6a1757593a781864093406140)) = box34500_12_gram19_run16 := by decide +kernel

private theorem box34500_12_gram19_run : box34500_12_gram18_left.bind (run row34500Orientation.signs 24 0x61a881a6a1757593a781864093406140713084979087a195a97571947593807360729832913282703270734021307620) = box34500_12_gram19_run16 :=
  run_from_eq row34500Orientation.signs 8 16 0x61a881a6a1757593a781864093406140713084979087a195a97571947593807360729832913282703270734021307620 box34500_12_gram19_run0_eq (run_from_eq row34500Orientation.signs 8 8 0x61a881a6a1757593a781864093406140713084979087a195a975719475938073 box34500_12_gram19_run8_eq (box34500_12_gram19_run16_eq))

def box34500_12_gram19 : Tree 11 := .close 24 0x61a881a6a1757593a781864093406140713084979087a195a97571947593807360729832913282703270734021307620
private theorem box34500_12_gram19_checked : box34500_12_gram19.checkToFrom row34500Orientation.signs (fun _ => false) box34500_12_gram18_left = true :=
  Tree.checkToFrom_close_eq box34500_12_gram19_run (by decide +kernel)

private def box34500_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram18_right.bind (run row34500Orientation.signs 8 0x81a6a175a78186407130a195a9757593607291328471327073407130213076207320))).map Grid.toRows)
private def box34500_12_gram20_run0 : Option (Grid 11) := box34500_12_gram20_run0Rows.map Grid.ofRows
private theorem box34500_12_gram20_run0_eq : (box34500_12_gram18_right.bind (run row34500Orientation.signs 8 0x81a6a175a78186407130a195a9757593607291328471327073407130213076207320)) = box34500_12_gram20_run0 := by decide +kernel

private def box34500_12_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram20_run0.bind (run row34500Orientation.signs 8 0x81a6a175a78186407130a195a97575936072))).map Grid.toRows)
private def box34500_12_gram20_run8 : Option (Grid 11) := box34500_12_gram20_run8Rows.map Grid.ofRows
private theorem box34500_12_gram20_run8_eq : (box34500_12_gram20_run0.bind (run row34500Orientation.signs 8 0x81a6a175a78186407130a195a97575936072)) = box34500_12_gram20_run8 := by decide +kernel

private def box34500_12_gram20_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram20_run8.bind (run row34500Orientation.signs 1 0x81a6))).map Grid.toRows)
private def box34500_12_gram20_run16 : Option (Grid 11) := box34500_12_gram20_run16Rows.map Grid.ofRows
private theorem box34500_12_gram20_run16_eq : (box34500_12_gram20_run8.bind (run row34500Orientation.signs 1 0x81a6)) = box34500_12_gram20_run16 := by decide +kernel

private theorem box34500_12_gram20_run : box34500_12_gram18_right.bind (run row34500Orientation.signs 17 0x81a6a175a78186407130a195a9757593607291328471327073407130213076207320) = box34500_12_gram20_run16 :=
  run_from_eq row34500Orientation.signs 8 9 0x81a6a175a78186407130a195a9757593607291328471327073407130213076207320 box34500_12_gram20_run0_eq (run_from_eq row34500Orientation.signs 8 1 0x81a6a175a78186407130a195a97575936072 box34500_12_gram20_run8_eq (box34500_12_gram20_run16_eq))

def box34500_12_gram20 : Tree 11 := .close 17 0x81a6a175a78186407130a195a9757593607291328471327073407130213076207320
private theorem box34500_12_gram20_checked : box34500_12_gram20.checkToFrom row34500Orientation.signs (fun _ => false) box34500_12_gram18_right = true :=
  Tree.checkToFrom_close_eq box34500_12_gram20_run (by decide +kernel)

def box34500_12_gram18 : Tree 11 := .split 36 0x927360723290762092736072906232909273906232907620927360729062329076209273607290623290762092733290906292739253607252735287759382703270769473948074 0 7 (174951694146125) box34500_12_gram19 box34500_12_gram20
private theorem box34500_12_gram18_checked : box34500_12_gram18.checkToFrom row34500Orientation.signs (fun _ => false) box34500_12_gram17_left = true :=
  Tree.checkToFrom_split_eq box34500_12_gram18_run box34500_12_gram18_left_eq box34500_12_gram18_right_eq box34500_12_gram19_checked box34500_12_gram20_checked

private theorem box34500_12_gram21_run : box34500_12_gram17_right.bind (run row34500Orientation.signs 0 0x0) = box34500_12_gram17_right :=
  run_from_zero row34500Orientation.signs 0 box34500_12_gram17_right

private def box34500_12_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_12_gram17_right 0 0 0 7 (174951694146125) false).map Grid.toRows)
private def box34500_12_gram21_left : Option (Grid 11) := box34500_12_gram21_leftRows.map Grid.ofRows
private theorem box34500_12_gram21_left_eq : splitChild? row34500Orientation.signs box34500_12_gram17_right 0 0 0 7 (174951694146125) false = box34500_12_gram21_left := by decide +kernel

private def box34500_12_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_12_gram17_right 0 0 0 7 (174951694146125) true).map Grid.toRows)
private def box34500_12_gram21_right : Option (Grid 11) := box34500_12_gram21_rightRows.map Grid.ofRows
private theorem box34500_12_gram21_right_eq : splitChild? row34500Orientation.signs box34500_12_gram17_right 0 0 0 7 (174951694146125) true = box34500_12_gram21_right := by decide +kernel

private def box34500_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram21_left.bind (run row34500Orientation.signs 2 0x71307340))).map Grid.toRows)
private def box34500_12_gram22_run0 : Option (Grid 11) := box34500_12_gram22_run0Rows.map Grid.ofRows
private theorem box34500_12_gram22_run0_eq : (box34500_12_gram21_left.bind (run row34500Orientation.signs 2 0x71307340)) = box34500_12_gram22_run0 := by decide +kernel

private theorem box34500_12_gram22_run : box34500_12_gram21_left.bind (run row34500Orientation.signs 2 0x71307340) = box34500_12_gram22_run0 :=
  box34500_12_gram22_run0_eq

private def box34500_12_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_12_gram22_run0 0 0 4 7 (-125243122861796) false).map Grid.toRows)
private def box34500_12_gram22_left : Option (Grid 11) := box34500_12_gram22_leftRows.map Grid.ofRows
private theorem box34500_12_gram22_left_eq : splitChild? row34500Orientation.signs box34500_12_gram22_run0 0 0 4 7 (-125243122861796) false = box34500_12_gram22_left := by decide +kernel

private def box34500_12_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_12_gram22_run0 0 0 4 7 (-125243122861796) true).map Grid.toRows)
private def box34500_12_gram22_right : Option (Grid 11) := box34500_12_gram22_rightRows.map Grid.ofRows
private theorem box34500_12_gram22_right_eq : splitChild? row34500Orientation.signs box34500_12_gram22_run0 0 0 4 7 (-125243122861796) true = box34500_12_gram22_right := by decide +kernel

private def box34500_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram22_left.bind (run row34500Orientation.signs 8 0x709490749054504354715497759373407140))).map Grid.toRows)
private def box34500_12_gram23_run0 : Option (Grid 11) := box34500_12_gram23_run0Rows.map Grid.ofRows
private theorem box34500_12_gram23_run0_eq : (box34500_12_gram22_left.bind (run row34500Orientation.signs 8 0x709490749054504354715497759373407140)) = box34500_12_gram23_run0 := by decide +kernel

private def box34500_12_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram23_run0.bind (run row34500Orientation.signs 1 0x7094))).map Grid.toRows)
private def box34500_12_gram23_run8 : Option (Grid 11) := box34500_12_gram23_run8Rows.map Grid.ofRows
private theorem box34500_12_gram23_run8_eq : (box34500_12_gram23_run0.bind (run row34500Orientation.signs 1 0x7094)) = box34500_12_gram23_run8 := by decide +kernel

private theorem box34500_12_gram23_run : box34500_12_gram22_left.bind (run row34500Orientation.signs 9 0x709490749054504354715497759373407140) = box34500_12_gram23_run8 :=
  run_from_eq row34500Orientation.signs 8 1 0x709490749054504354715497759373407140 box34500_12_gram23_run0_eq (box34500_12_gram23_run8_eq)

def box34500_12_gram23 : Tree 11 := .close 9 0x709490749054504354715497759373407140
private theorem box34500_12_gram23_checked : box34500_12_gram23.checkToFrom row34500Orientation.signs (fun _ => false) box34500_12_gram22_left = true :=
  Tree.checkToFrom_close_eq box34500_12_gram23_run (by decide +kernel)

private def box34500_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram22_right.bind (run row34500Orientation.signs 8 0x70949074904191769674764242707140))).map Grid.toRows)
private def box34500_12_gram24_run0 : Option (Grid 11) := box34500_12_gram24_run0Rows.map Grid.ofRows
private theorem box34500_12_gram24_run0_eq : (box34500_12_gram22_right.bind (run row34500Orientation.signs 8 0x70949074904191769674764242707140)) = box34500_12_gram24_run0 := by decide +kernel

private theorem box34500_12_gram24_run : box34500_12_gram22_right.bind (run row34500Orientation.signs 8 0x70949074904191769674764242707140) = box34500_12_gram24_run0 :=
  box34500_12_gram24_run0_eq

def box34500_12_gram24 : Tree 11 := .close 8 0x70949074904191769674764242707140
private theorem box34500_12_gram24_checked : box34500_12_gram24.checkToFrom row34500Orientation.signs (fun _ => false) box34500_12_gram22_right = true :=
  Tree.checkToFrom_close_eq box34500_12_gram24_run (by decide +kernel)

def box34500_12_gram22 : Tree 11 := .split 2 0x71307340 4 7 (-125243122861796) box34500_12_gram23 box34500_12_gram24
private theorem box34500_12_gram22_checked : box34500_12_gram22.checkToFrom row34500Orientation.signs (fun _ => false) box34500_12_gram21_left = true :=
  Tree.checkToFrom_split_eq box34500_12_gram22_run box34500_12_gram22_left_eq box34500_12_gram22_right_eq box34500_12_gram23_checked box34500_12_gram24_checked

private def box34500_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram21_right.bind (run row34500Orientation.signs 5 0x71302130327073407320))).map Grid.toRows)
private def box34500_12_gram25_run0 : Option (Grid 11) := box34500_12_gram25_run0Rows.map Grid.ofRows
private theorem box34500_12_gram25_run0_eq : (box34500_12_gram21_right.bind (run row34500Orientation.signs 5 0x71302130327073407320)) = box34500_12_gram25_run0 := by decide +kernel

private theorem box34500_12_gram25_run : box34500_12_gram21_right.bind (run row34500Orientation.signs 5 0x71302130327073407320) = box34500_12_gram25_run0 :=
  box34500_12_gram25_run0_eq

private def box34500_12_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_12_gram25_run0 0 0 4 7 (-125243122861796) false).map Grid.toRows)
private def box34500_12_gram25_left : Option (Grid 11) := box34500_12_gram25_leftRows.map Grid.ofRows
private theorem box34500_12_gram25_left_eq : splitChild? row34500Orientation.signs box34500_12_gram25_run0 0 0 4 7 (-125243122861796) false = box34500_12_gram25_left := by decide +kernel

private def box34500_12_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_12_gram25_run0 0 0 4 7 (-125243122861796) true).map Grid.toRows)
private def box34500_12_gram25_right : Option (Grid 11) := box34500_12_gram25_rightRows.map Grid.ofRows
private theorem box34500_12_gram25_right_eq : splitChild? row34500Orientation.signs box34500_12_gram25_run0 0 0 4 7 (-125243122861796) true = box34500_12_gram25_right := by decide +kernel

private def box34500_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram25_left.bind (run row34500Orientation.signs 8 0x86a18641843161a8849781a6a19586717621a96096406092a061a05196402130a195a97550936092329093409674907490417621914076209087719460729832913292738271713021307694927475938073327073407140))).map Grid.toRows)
private def box34500_12_gram26_run0 : Option (Grid 11) := box34500_12_gram26_run0Rows.map Grid.ofRows
private theorem box34500_12_gram26_run0_eq : (box34500_12_gram25_left.bind (run row34500Orientation.signs 8 0x86a18641843161a8849781a6a19586717621a96096406092a061a05196402130a195a97550936092329093409674907490417621914076209087719460729832913292738271713021307694927475938073327073407140)) = box34500_12_gram26_run0 := by decide +kernel

private def box34500_12_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram26_run0.bind (run row34500Orientation.signs 8 0x86a18641843161a8849781a6a19586717621a96096406092a061a05196402130a195a975509360923290934096749074904176219140762090877194607298329132927382717130))).map Grid.toRows)
private def box34500_12_gram26_run8 : Option (Grid 11) := box34500_12_gram26_run8Rows.map Grid.ofRows
private theorem box34500_12_gram26_run8_eq : (box34500_12_gram26_run0.bind (run row34500Orientation.signs 8 0x86a18641843161a8849781a6a19586717621a96096406092a061a05196402130a195a975509360923290934096749074904176219140762090877194607298329132927382717130)) = box34500_12_gram26_run8 := by decide +kernel

private def box34500_12_gram26_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram26_run8.bind (run row34500Orientation.signs 8 0x86a18641843161a8849781a6a19586717621a96096406092a061a05196402130a195a9755093609232909340967490749041762191407620))).map Grid.toRows)
private def box34500_12_gram26_run16 : Option (Grid 11) := box34500_12_gram26_run16Rows.map Grid.ofRows
private theorem box34500_12_gram26_run16_eq : (box34500_12_gram26_run8.bind (run row34500Orientation.signs 8 0x86a18641843161a8849781a6a19586717621a96096406092a061a05196402130a195a9755093609232909340967490749041762191407620)) = box34500_12_gram26_run16 := by decide +kernel

private def box34500_12_gram26_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram26_run16.bind (run row34500Orientation.signs 8 0x86a18641843161a8849781a6a19586717621a96096406092a061a05196402130a195a97550936092))).map Grid.toRows)
private def box34500_12_gram26_run24 : Option (Grid 11) := box34500_12_gram26_run24Rows.map Grid.ofRows
private theorem box34500_12_gram26_run24_eq : (box34500_12_gram26_run16.bind (run row34500Orientation.signs 8 0x86a18641843161a8849781a6a19586717621a96096406092a061a05196402130a195a97550936092)) = box34500_12_gram26_run24 := by decide +kernel

private def box34500_12_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram26_run24.bind (run row34500Orientation.signs 8 0x86a18641843161a8849781a6a19586717621a96096406092))).map Grid.toRows)
private def box34500_12_gram26_run32 : Option (Grid 11) := box34500_12_gram26_run32Rows.map Grid.ofRows
private theorem box34500_12_gram26_run32_eq : (box34500_12_gram26_run24.bind (run row34500Orientation.signs 8 0x86a18641843161a8849781a6a19586717621a96096406092)) = box34500_12_gram26_run32 := by decide +kernel

private def box34500_12_gram26_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram26_run32.bind (run row34500Orientation.signs 4 0x86a18641843161a8))).map Grid.toRows)
private def box34500_12_gram26_run40 : Option (Grid 11) := box34500_12_gram26_run40Rows.map Grid.ofRows
private theorem box34500_12_gram26_run40_eq : (box34500_12_gram26_run32.bind (run row34500Orientation.signs 4 0x86a18641843161a8)) = box34500_12_gram26_run40 := by decide +kernel

private theorem box34500_12_gram26_run : box34500_12_gram25_left.bind (run row34500Orientation.signs 44 0x86a18641843161a8849781a6a19586717621a96096406092a061a05196402130a195a97550936092329093409674907490417621914076209087719460729832913292738271713021307694927475938073327073407140) = box34500_12_gram26_run40 :=
  run_from_eq row34500Orientation.signs 8 36 0x86a18641843161a8849781a6a19586717621a96096406092a061a05196402130a195a97550936092329093409674907490417621914076209087719460729832913292738271713021307694927475938073327073407140 box34500_12_gram26_run0_eq (run_from_eq row34500Orientation.signs 8 28 0x86a18641843161a8849781a6a19586717621a96096406092a061a05196402130a195a975509360923290934096749074904176219140762090877194607298329132927382717130 box34500_12_gram26_run8_eq (run_from_eq row34500Orientation.signs 8 20 0x86a18641843161a8849781a6a19586717621a96096406092a061a05196402130a195a9755093609232909340967490749041762191407620 box34500_12_gram26_run16_eq (run_from_eq row34500Orientation.signs 8 12 0x86a18641843161a8849781a6a19586717621a96096406092a061a05196402130a195a97550936092 box34500_12_gram26_run24_eq (run_from_eq row34500Orientation.signs 8 4 0x86a18641843161a8849781a6a19586717621a96096406092 box34500_12_gram26_run32_eq (box34500_12_gram26_run40_eq)))))

def box34500_12_gram26 : Tree 11 := .close 44 0x86a18641843161a8849781a6a19586717621a96096406092a061a05196402130a195a97550936092329093409674907490417621914076209087719460729832913292738271713021307694927475938073327073407140
private theorem box34500_12_gram26_checked : box34500_12_gram26.checkToFrom row34500Orientation.signs (fun _ => false) box34500_12_gram25_left = true :=
  Tree.checkToFrom_close_eq box34500_12_gram26_run (by decide +kernel)

private def box34500_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram25_right.bind (run row34500Orientation.signs 8 0x61a881a6a175a781a165657165a885a686a57593867165717621213065a885a63290934065a885a69074759392738671857165719341904176217194917475932130918775949274983282714270327073407140))).map Grid.toRows)
private def box34500_12_gram27_run0 : Option (Grid 11) := box34500_12_gram27_run0Rows.map Grid.ofRows
private theorem box34500_12_gram27_run0_eq : (box34500_12_gram25_right.bind (run row34500Orientation.signs 8 0x61a881a6a175a781a165657165a885a686a57593867165717621213065a885a63290934065a885a69074759392738671857165719341904176217194917475932130918775949274983282714270327073407140)) = box34500_12_gram27_run0 := by decide +kernel

private def box34500_12_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram27_run0.bind (run row34500Orientation.signs 8 0x61a881a6a175a781a165657165a885a686a57593867165717621213065a885a63290934065a885a690747593927386718571657193419041762171949174759321309187))).map Grid.toRows)
private def box34500_12_gram27_run8 : Option (Grid 11) := box34500_12_gram27_run8Rows.map Grid.ofRows
private theorem box34500_12_gram27_run8_eq : (box34500_12_gram27_run0.bind (run row34500Orientation.signs 8 0x61a881a6a175a781a165657165a885a686a57593867165717621213065a885a63290934065a885a690747593927386718571657193419041762171949174759321309187)) = box34500_12_gram27_run8 := by decide +kernel

private def box34500_12_gram27_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram27_run8.bind (run row34500Orientation.signs 8 0x61a881a6a175a781a165657165a885a686a57593867165717621213065a885a63290934065a885a6907475939273867185716571))).map Grid.toRows)
private def box34500_12_gram27_run16 : Option (Grid 11) := box34500_12_gram27_run16Rows.map Grid.ofRows
private theorem box34500_12_gram27_run16_eq : (box34500_12_gram27_run8.bind (run row34500Orientation.signs 8 0x61a881a6a175a781a165657165a885a686a57593867165717621213065a885a63290934065a885a6907475939273867185716571)) = box34500_12_gram27_run16 := by decide +kernel

private def box34500_12_gram27_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram27_run16.bind (run row34500Orientation.signs 8 0x61a881a6a175a781a165657165a885a686a57593867165717621213065a885a632909340))).map Grid.toRows)
private def box34500_12_gram27_run24 : Option (Grid 11) := box34500_12_gram27_run24Rows.map Grid.ofRows
private theorem box34500_12_gram27_run24_eq : (box34500_12_gram27_run16.bind (run row34500Orientation.signs 8 0x61a881a6a175a781a165657165a885a686a57593867165717621213065a885a632909340)) = box34500_12_gram27_run24 := by decide +kernel

private def box34500_12_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram27_run24.bind (run row34500Orientation.signs 8 0x61a881a6a175a781a165657165a885a686a57593))).map Grid.toRows)
private def box34500_12_gram27_run32 : Option (Grid 11) := box34500_12_gram27_run32Rows.map Grid.ofRows
private theorem box34500_12_gram27_run32_eq : (box34500_12_gram27_run24.bind (run row34500Orientation.signs 8 0x61a881a6a175a781a165657165a885a686a57593)) = box34500_12_gram27_run32 := by decide +kernel

private def box34500_12_gram27_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram27_run32.bind (run row34500Orientation.signs 2 0x61a881a6))).map Grid.toRows)
private def box34500_12_gram27_run40 : Option (Grid 11) := box34500_12_gram27_run40Rows.map Grid.ofRows
private theorem box34500_12_gram27_run40_eq : (box34500_12_gram27_run32.bind (run row34500Orientation.signs 2 0x61a881a6)) = box34500_12_gram27_run40 := by decide +kernel

private theorem box34500_12_gram27_run : box34500_12_gram25_right.bind (run row34500Orientation.signs 42 0x61a881a6a175a781a165657165a885a686a57593867165717621213065a885a63290934065a885a69074759392738671857165719341904176217194917475932130918775949274983282714270327073407140) = box34500_12_gram27_run40 :=
  run_from_eq row34500Orientation.signs 8 34 0x61a881a6a175a781a165657165a885a686a57593867165717621213065a885a63290934065a885a69074759392738671857165719341904176217194917475932130918775949274983282714270327073407140 box34500_12_gram27_run0_eq (run_from_eq row34500Orientation.signs 8 26 0x61a881a6a175a781a165657165a885a686a57593867165717621213065a885a63290934065a885a690747593927386718571657193419041762171949174759321309187 box34500_12_gram27_run8_eq (run_from_eq row34500Orientation.signs 8 18 0x61a881a6a175a781a165657165a885a686a57593867165717621213065a885a63290934065a885a6907475939273867185716571 box34500_12_gram27_run16_eq (run_from_eq row34500Orientation.signs 8 10 0x61a881a6a175a781a165657165a885a686a57593867165717621213065a885a632909340 box34500_12_gram27_run24_eq (run_from_eq row34500Orientation.signs 8 2 0x61a881a6a175a781a165657165a885a686a57593 box34500_12_gram27_run32_eq (box34500_12_gram27_run40_eq)))))

def box34500_12_gram27 : Tree 11 := .close 42 0x61a881a6a175a781a165657165a885a686a57593867165717621213065a885a63290934065a885a69074759392738671857165719341904176217194917475932130918775949274983282714270327073407140
private theorem box34500_12_gram27_checked : box34500_12_gram27.checkToFrom row34500Orientation.signs (fun _ => false) box34500_12_gram25_right = true :=
  Tree.checkToFrom_close_eq box34500_12_gram27_run (by decide +kernel)

def box34500_12_gram25 : Tree 11 := .split 5 0x71302130327073407320 4 7 (-125243122861796) box34500_12_gram26 box34500_12_gram27
private theorem box34500_12_gram25_checked : box34500_12_gram25.checkToFrom row34500Orientation.signs (fun _ => false) box34500_12_gram21_right = true :=
  Tree.checkToFrom_split_eq box34500_12_gram25_run box34500_12_gram25_left_eq box34500_12_gram25_right_eq box34500_12_gram26_checked box34500_12_gram27_checked

def box34500_12_gram21 : Tree 11 := .split 0 0x0 0 7 (174951694146125) box34500_12_gram22 box34500_12_gram25
private theorem box34500_12_gram21_checked : box34500_12_gram21.checkToFrom row34500Orientation.signs (fun _ => false) box34500_12_gram17_right = true :=
  Tree.checkToFrom_split_eq box34500_12_gram21_run box34500_12_gram21_left_eq box34500_12_gram21_right_eq box34500_12_gram22_checked box34500_12_gram25_checked

def box34500_12_gram17 : Tree 11 := .split 1 0x7320 4 7 (-150097408503961) box34500_12_gram18 box34500_12_gram21
private theorem box34500_12_gram17_checked : box34500_12_gram17.checkToFrom row34500Orientation.signs (fun _ => false) box34500_12_gram11_right = true :=
  Tree.checkToFrom_split_eq box34500_12_gram17_run box34500_12_gram17_left_eq box34500_12_gram17_right_eq box34500_12_gram18_checked box34500_12_gram21_checked

def box34500_12_gram11 : Tree 11 := .split 0 0x0 0 7 (150097408503960) box34500_12_gram12 box34500_12_gram17
private theorem box34500_12_gram11_checked : box34500_12_gram11.checkToFrom row34500Orientation.signs (fun _ => false) box34500_12_gram10_left = true :=
  Tree.checkToFrom_split_eq box34500_12_gram11_run box34500_12_gram11_left_eq box34500_12_gram11_right_eq box34500_12_gram12_checked box34500_12_gram17_checked

private theorem box34500_12_gram28_run : box34500_12_gram10_right.bind (run row34500Orientation.signs 0 0x0) = box34500_12_gram10_right :=
  run_from_zero row34500Orientation.signs 0 box34500_12_gram10_right

private def box34500_12_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_12_gram10_right 0 0 0 7 (150097408503960) false).map Grid.toRows)
private def box34500_12_gram28_left : Option (Grid 11) := box34500_12_gram28_leftRows.map Grid.ofRows
private theorem box34500_12_gram28_left_eq : splitChild? row34500Orientation.signs box34500_12_gram10_right 0 0 0 7 (150097408503960) false = box34500_12_gram28_left := by decide +kernel

private def box34500_12_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_12_gram10_right 0 0 0 7 (150097408503960) true).map Grid.toRows)
private def box34500_12_gram28_right : Option (Grid 11) := box34500_12_gram28_rightRows.map Grid.ofRows
private theorem box34500_12_gram28_right_eq : splitChild? row34500Orientation.signs box34500_12_gram10_right 0 0 0 7 (150097408503960) true = box34500_12_gram28_right := by decide +kernel

private def box34500_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram28_left.bind (run row34500Orientation.signs 3 0x734171407130))).map Grid.toRows)
private def box34500_12_gram29_run0 : Option (Grid 11) := box34500_12_gram29_run0Rows.map Grid.ofRows
private theorem box34500_12_gram29_run0_eq : (box34500_12_gram28_left.bind (run row34500Orientation.signs 3 0x734171407130)) = box34500_12_gram29_run0 := by decide +kernel

private theorem box34500_12_gram29_run : box34500_12_gram28_left.bind (run row34500Orientation.signs 3 0x734171407130) = box34500_12_gram29_run0 :=
  box34500_12_gram29_run0_eq

private def box34500_12_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_12_gram29_run0 0 0 4 7 (-50680265935301) false).map Grid.toRows)
private def box34500_12_gram29_left : Option (Grid 11) := box34500_12_gram29_leftRows.map Grid.ofRows
private theorem box34500_12_gram29_left_eq : splitChild? row34500Orientation.signs box34500_12_gram29_run0 0 0 4 7 (-50680265935301) false = box34500_12_gram29_left := by decide +kernel

private def box34500_12_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_12_gram29_run0 0 0 4 7 (-50680265935301) true).map Grid.toRows)
private def box34500_12_gram29_right : Option (Grid 11) := box34500_12_gram29_rightRows.map Grid.ofRows
private theorem box34500_12_gram29_right_eq : splitChild? row34500Orientation.signs box34500_12_gram29_run0 0 0 4 7 (-50680265935301) true = box34500_12_gram29_right := by decide +kernel

private def box34500_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram29_left.bind (run row34500Orientation.signs 2 0x92744270))).map Grid.toRows)
private def box34500_12_gram30_run0 : Option (Grid 11) := box34500_12_gram30_run0Rows.map Grid.ofRows
private theorem box34500_12_gram30_run0_eq : (box34500_12_gram29_left.bind (run row34500Orientation.signs 2 0x92744270)) = box34500_12_gram30_run0 := by decide +kernel

private theorem box34500_12_gram30_run : box34500_12_gram29_left.bind (run row34500Orientation.signs 2 0x92744270) = box34500_12_gram30_run0 :=
  box34500_12_gram30_run0_eq

private def box34500_12_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_12_gram30_run0 0 0 0 7 (125243122861795) false).map Grid.toRows)
private def box34500_12_gram30_left : Option (Grid 11) := box34500_12_gram30_leftRows.map Grid.ofRows
private theorem box34500_12_gram30_left_eq : splitChild? row34500Orientation.signs box34500_12_gram30_run0 0 0 0 7 (125243122861795) false = box34500_12_gram30_left := by decide +kernel

private def box34500_12_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_12_gram30_run0 0 0 0 7 (125243122861795) true).map Grid.toRows)
private def box34500_12_gram30_right : Option (Grid 11) := box34500_12_gram30_rightRows.map Grid.ofRows
private theorem box34500_12_gram30_right_eq : splitChild? row34500Orientation.signs box34500_12_gram30_run0 0 0 0 7 (125243122861795) true = box34500_12_gram30_right := by decide +kernel

private def box34500_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram30_left.bind (run row34500Orientation.signs 3 0x709490749072))).map Grid.toRows)
private def box34500_12_gram31_run0 : Option (Grid 11) := box34500_12_gram31_run0Rows.map Grid.ofRows
private theorem box34500_12_gram31_run0_eq : (box34500_12_gram30_left.bind (run row34500Orientation.signs 3 0x709490749072)) = box34500_12_gram31_run0 := by decide +kernel

private theorem box34500_12_gram31_run : box34500_12_gram30_left.bind (run row34500Orientation.signs 3 0x709490749072) = box34500_12_gram31_run0 :=
  box34500_12_gram31_run0_eq

def box34500_12_gram31 : Tree 11 := .close 3 0x709490749072
private theorem box34500_12_gram31_checked : box34500_12_gram31.checkToFrom row34500Orientation.signs (fun _ => false) box34500_12_gram30_left = true :=
  Tree.checkToFrom_close_eq box34500_12_gram31_run (by decide +kernel)

private def box34500_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram30_right.bind (run row34500Orientation.signs 5 0x40979074907292744270))).map Grid.toRows)
private def box34500_12_gram32_run0 : Option (Grid 11) := box34500_12_gram32_run0Rows.map Grid.ofRows
private theorem box34500_12_gram32_run0_eq : (box34500_12_gram30_right.bind (run row34500Orientation.signs 5 0x40979074907292744270)) = box34500_12_gram32_run0 := by decide +kernel

private theorem box34500_12_gram32_run : box34500_12_gram30_right.bind (run row34500Orientation.signs 5 0x40979074907292744270) = box34500_12_gram32_run0 :=
  box34500_12_gram32_run0_eq

def box34500_12_gram32 : Tree 11 := .close 5 0x40979074907292744270
private theorem box34500_12_gram32_checked : box34500_12_gram32.checkToFrom row34500Orientation.signs (fun _ => false) box34500_12_gram30_right = true :=
  Tree.checkToFrom_close_eq box34500_12_gram32_run (by decide +kernel)

def box34500_12_gram30 : Tree 11 := .split 2 0x92744270 0 7 (125243122861795) box34500_12_gram31 box34500_12_gram32
private theorem box34500_12_gram30_checked : box34500_12_gram30.checkToFrom row34500Orientation.signs (fun _ => false) box34500_12_gram29_left = true :=
  Tree.checkToFrom_split_eq box34500_12_gram30_run box34500_12_gram30_left_eq box34500_12_gram30_right_eq box34500_12_gram31_checked box34500_12_gram32_checked

private def box34500_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram29_right.bind (run row34500Orientation.signs 8 0x82712180827121808271218082709130804390728470927421748073427073407140))).map Grid.toRows)
private def box34500_12_gram33_run0 : Option (Grid 11) := box34500_12_gram33_run0Rows.map Grid.ofRows
private theorem box34500_12_gram33_run0_eq : (box34500_12_gram29_right.bind (run row34500Orientation.signs 8 0x82712180827121808271218082709130804390728470927421748073427073407140)) = box34500_12_gram33_run0 := by decide +kernel

private def box34500_12_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram33_run0.bind (run row34500Orientation.signs 8 0x827121808271218082712180827091308043))).map Grid.toRows)
private def box34500_12_gram33_run8 : Option (Grid 11) := box34500_12_gram33_run8Rows.map Grid.ofRows
private theorem box34500_12_gram33_run8_eq : (box34500_12_gram33_run0.bind (run row34500Orientation.signs 8 0x827121808271218082712180827091308043)) = box34500_12_gram33_run8 := by decide +kernel

private def box34500_12_gram33_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram33_run8.bind (run row34500Orientation.signs 1 0x8271))).map Grid.toRows)
private def box34500_12_gram33_run16 : Option (Grid 11) := box34500_12_gram33_run16Rows.map Grid.ofRows
private theorem box34500_12_gram33_run16_eq : (box34500_12_gram33_run8.bind (run row34500Orientation.signs 1 0x8271)) = box34500_12_gram33_run16 := by decide +kernel

private theorem box34500_12_gram33_run : box34500_12_gram29_right.bind (run row34500Orientation.signs 17 0x82712180827121808271218082709130804390728470927421748073427073407140) = box34500_12_gram33_run16 :=
  run_from_eq row34500Orientation.signs 8 9 0x82712180827121808271218082709130804390728470927421748073427073407140 box34500_12_gram33_run0_eq (run_from_eq row34500Orientation.signs 8 1 0x827121808271218082712180827091308043 box34500_12_gram33_run8_eq (box34500_12_gram33_run16_eq))

private def box34500_12_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_12_gram33_run16 0 0 4 7 (-25825980293136) false).map Grid.toRows)
private def box34500_12_gram33_left : Option (Grid 11) := box34500_12_gram33_leftRows.map Grid.ofRows
private theorem box34500_12_gram33_left_eq : splitChild? row34500Orientation.signs box34500_12_gram33_run16 0 0 4 7 (-25825980293136) false = box34500_12_gram33_left := by decide +kernel

private def box34500_12_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_12_gram33_run16 0 0 4 7 (-25825980293136) true).map Grid.toRows)
private def box34500_12_gram33_right : Option (Grid 11) := box34500_12_gram33_rightRows.map Grid.ofRows
private theorem box34500_12_gram33_right_eq : splitChild? row34500Orientation.signs box34500_12_gram33_run16 0 0 4 7 (-25825980293136) true = box34500_12_gram33_right := by decide +kernel

private def box34500_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram33_left.bind (run row34500Orientation.signs 8 0xa2818271a2612180a165657461748143804354918471827176217490217091407140719470949074))).map Grid.toRows)
private def box34500_12_gram34_run0 : Option (Grid 11) := box34500_12_gram34_run0Rows.map Grid.ofRows
private theorem box34500_12_gram34_run0_eq : (box34500_12_gram33_left.bind (run row34500Orientation.signs 8 0xa2818271a2612180a165657461748143804354918471827176217490217091407140719470949074)) = box34500_12_gram34_run0 := by decide +kernel

private def box34500_12_gram34_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram34_run0.bind (run row34500Orientation.signs 8 0xa2818271a2612180a1656574617481438043549184718271))).map Grid.toRows)
private def box34500_12_gram34_run8 : Option (Grid 11) := box34500_12_gram34_run8Rows.map Grid.ofRows
private theorem box34500_12_gram34_run8_eq : (box34500_12_gram34_run0.bind (run row34500Orientation.signs 8 0xa2818271a2612180a1656574617481438043549184718271)) = box34500_12_gram34_run8 := by decide +kernel

private def box34500_12_gram34_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram34_run8.bind (run row34500Orientation.signs 4 0xa2818271a2612180))).map Grid.toRows)
private def box34500_12_gram34_run16 : Option (Grid 11) := box34500_12_gram34_run16Rows.map Grid.ofRows
private theorem box34500_12_gram34_run16_eq : (box34500_12_gram34_run8.bind (run row34500Orientation.signs 4 0xa2818271a2612180)) = box34500_12_gram34_run16 := by decide +kernel

private theorem box34500_12_gram34_run : box34500_12_gram33_left.bind (run row34500Orientation.signs 20 0xa2818271a2612180a165657461748143804354918471827176217490217091407140719470949074) = box34500_12_gram34_run16 :=
  run_from_eq row34500Orientation.signs 8 12 0xa2818271a2612180a165657461748143804354918471827176217490217091407140719470949074 box34500_12_gram34_run0_eq (run_from_eq row34500Orientation.signs 8 4 0xa2818271a2612180a1656574617481438043549184718271 box34500_12_gram34_run8_eq (box34500_12_gram34_run16_eq))

def box34500_12_gram34 : Tree 11 := .close 20 0xa2818271a2612180a165657461748143804354918471827176217490217091407140719470949074
private theorem box34500_12_gram34_checked : box34500_12_gram34.checkToFrom row34500Orientation.signs (fun _ => false) box34500_12_gram33_left = true :=
  Tree.checkToFrom_close_eq box34500_12_gram34_run (by decide +kernel)

private def box34500_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram33_right.bind (run row34500Orientation.signs 8 0x61a56593a1828271a26163212180964093406340321096746174607490728271762160212180927092746174804384718271762121807140))).map Grid.toRows)
private def box34500_12_gram35_run0 : Option (Grid 11) := box34500_12_gram35_run0Rows.map Grid.ofRows
private theorem box34500_12_gram35_run0_eq : (box34500_12_gram33_right.bind (run row34500Orientation.signs 8 0x61a56593a1828271a26163212180964093406340321096746174607490728271762160212180927092746174804384718271762121807140)) = box34500_12_gram35_run0 := by decide +kernel

private def box34500_12_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram35_run0.bind (run row34500Orientation.signs 8 0x61a56593a1828271a261632121809640934063403210967461746074907282717621602121809270))).map Grid.toRows)
private def box34500_12_gram35_run8 : Option (Grid 11) := box34500_12_gram35_run8Rows.map Grid.ofRows
private theorem box34500_12_gram35_run8_eq : (box34500_12_gram35_run0.bind (run row34500Orientation.signs 8 0x61a56593a1828271a261632121809640934063403210967461746074907282717621602121809270)) = box34500_12_gram35_run8 := by decide +kernel

private def box34500_12_gram35_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram35_run8.bind (run row34500Orientation.signs 8 0x61a56593a1828271a2616321218096409340634032109674))).map Grid.toRows)
private def box34500_12_gram35_run16 : Option (Grid 11) := box34500_12_gram35_run16Rows.map Grid.ofRows
private theorem box34500_12_gram35_run16_eq : (box34500_12_gram35_run8.bind (run row34500Orientation.signs 8 0x61a56593a1828271a2616321218096409340634032109674)) = box34500_12_gram35_run16 := by decide +kernel

private def box34500_12_gram35_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram35_run16.bind (run row34500Orientation.signs 4 0x61a56593a1828271))).map Grid.toRows)
private def box34500_12_gram35_run24 : Option (Grid 11) := box34500_12_gram35_run24Rows.map Grid.ofRows
private theorem box34500_12_gram35_run24_eq : (box34500_12_gram35_run16.bind (run row34500Orientation.signs 4 0x61a56593a1828271)) = box34500_12_gram35_run24 := by decide +kernel

private theorem box34500_12_gram35_run : box34500_12_gram33_right.bind (run row34500Orientation.signs 28 0x61a56593a1828271a26163212180964093406340321096746174607490728271762160212180927092746174804384718271762121807140) = box34500_12_gram35_run24 :=
  run_from_eq row34500Orientation.signs 8 20 0x61a56593a1828271a26163212180964093406340321096746174607490728271762160212180927092746174804384718271762121807140 box34500_12_gram35_run0_eq (run_from_eq row34500Orientation.signs 8 12 0x61a56593a1828271a261632121809640934063403210967461746074907282717621602121809270 box34500_12_gram35_run8_eq (run_from_eq row34500Orientation.signs 8 4 0x61a56593a1828271a2616321218096409340634032109674 box34500_12_gram35_run16_eq (box34500_12_gram35_run24_eq)))

def box34500_12_gram35 : Tree 11 := .close 28 0x61a56593a1828271a26163212180964093406340321096746174607490728271762160212180927092746174804384718271762121807140
private theorem box34500_12_gram35_checked : box34500_12_gram35.checkToFrom row34500Orientation.signs (fun _ => false) box34500_12_gram33_right = true :=
  Tree.checkToFrom_close_eq box34500_12_gram35_run (by decide +kernel)

def box34500_12_gram33 : Tree 11 := .split 17 0x82712180827121808271218082709130804390728470927421748073427073407140 4 7 (-25825980293136) box34500_12_gram34 box34500_12_gram35
private theorem box34500_12_gram33_checked : box34500_12_gram33.checkToFrom row34500Orientation.signs (fun _ => false) box34500_12_gram29_right = true :=
  Tree.checkToFrom_split_eq box34500_12_gram33_run box34500_12_gram33_left_eq box34500_12_gram33_right_eq box34500_12_gram34_checked box34500_12_gram35_checked

def box34500_12_gram29 : Tree 11 := .split 3 0x734171407130 4 7 (-50680265935301) box34500_12_gram30 box34500_12_gram33
private theorem box34500_12_gram29_checked : box34500_12_gram29.checkToFrom row34500Orientation.signs (fun _ => false) box34500_12_gram28_left = true :=
  Tree.checkToFrom_split_eq box34500_12_gram29_run box34500_12_gram29_left_eq box34500_12_gram29_right_eq box34500_12_gram30_checked box34500_12_gram33_checked

private theorem box34500_12_gram36_run : box34500_12_gram28_right.bind (run row34500Orientation.signs 0 0x0) = box34500_12_gram28_right :=
  run_from_zero row34500Orientation.signs 0 box34500_12_gram28_right

private def box34500_12_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_12_gram28_right 0 0 4 7 (-50680265935301) false).map Grid.toRows)
private def box34500_12_gram36_left : Option (Grid 11) := box34500_12_gram36_leftRows.map Grid.ofRows
private theorem box34500_12_gram36_left_eq : splitChild? row34500Orientation.signs box34500_12_gram28_right 0 0 4 7 (-50680265935301) false = box34500_12_gram36_left := by decide +kernel

private def box34500_12_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_12_gram28_right 0 0 4 7 (-50680265935301) true).map Grid.toRows)
private def box34500_12_gram36_right : Option (Grid 11) := box34500_12_gram36_rightRows.map Grid.ofRows
private theorem box34500_12_gram36_right_eq : splitChild? row34500Orientation.signs box34500_12_gram28_right 0 0 4 7 (-50680265935301) true = box34500_12_gram36_right := by decide +kernel

private theorem box34500_12_gram37_run : box34500_12_gram36_left.bind (run row34500Orientation.signs 0 0x0) = box34500_12_gram36_left :=
  run_from_zero row34500Orientation.signs 0 box34500_12_gram36_left

private def box34500_12_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_12_gram36_left 0 0 0 7 (174951694146125) false).map Grid.toRows)
private def box34500_12_gram37_left : Option (Grid 11) := box34500_12_gram37_leftRows.map Grid.ofRows
private theorem box34500_12_gram37_left_eq : splitChild? row34500Orientation.signs box34500_12_gram36_left 0 0 0 7 (174951694146125) false = box34500_12_gram37_left := by decide +kernel

private def box34500_12_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_12_gram36_left 0 0 0 7 (174951694146125) true).map Grid.toRows)
private def box34500_12_gram37_right : Option (Grid 11) := box34500_12_gram37_rightRows.map Grid.ofRows
private theorem box34500_12_gram37_right_eq : splitChild? row34500Orientation.signs box34500_12_gram36_left 0 0 0 7 (174951694146125) true = box34500_12_gram37_right := by decide +kernel

private def box34500_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram37_left.bind (run row34500Orientation.signs 4 0x9072927442707130))).map Grid.toRows)
private def box34500_12_gram38_run0 : Option (Grid 11) := box34500_12_gram38_run0Rows.map Grid.ofRows
private theorem box34500_12_gram38_run0_eq : (box34500_12_gram37_left.bind (run row34500Orientation.signs 4 0x9072927442707130)) = box34500_12_gram38_run0 := by decide +kernel

private theorem box34500_12_gram38_run : box34500_12_gram37_left.bind (run row34500Orientation.signs 4 0x9072927442707130) = box34500_12_gram38_run0 :=
  box34500_12_gram38_run0_eq

private def box34500_12_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_12_gram38_run0 0 0 4 7 (-75534551577466) false).map Grid.toRows)
private def box34500_12_gram38_left : Option (Grid 11) := box34500_12_gram38_leftRows.map Grid.ofRows
private theorem box34500_12_gram38_left_eq : splitChild? row34500Orientation.signs box34500_12_gram38_run0 0 0 4 7 (-75534551577466) false = box34500_12_gram38_left := by decide +kernel

private def box34500_12_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_12_gram38_run0 0 0 4 7 (-75534551577466) true).map Grid.toRows)
private def box34500_12_gram38_right : Option (Grid 11) := box34500_12_gram38_rightRows.map Grid.ofRows
private theorem box34500_12_gram38_right_eq : splitChild? row34500Orientation.signs box34500_12_gram38_run0 0 0 4 7 (-75534551577466) true = box34500_12_gram38_right := by decide +kernel

private def box34500_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram38_left.bind (run row34500Orientation.signs 2 0x40979074))).map Grid.toRows)
private def box34500_12_gram39_run0 : Option (Grid 11) := box34500_12_gram39_run0Rows.map Grid.ofRows
private theorem box34500_12_gram39_run0_eq : (box34500_12_gram38_left.bind (run row34500Orientation.signs 2 0x40979074)) = box34500_12_gram39_run0 := by decide +kernel

private theorem box34500_12_gram39_run : box34500_12_gram38_left.bind (run row34500Orientation.signs 2 0x40979074) = box34500_12_gram39_run0 :=
  box34500_12_gram39_run0_eq

def box34500_12_gram39 : Tree 11 := .close 2 0x40979074
private theorem box34500_12_gram39_checked : box34500_12_gram39.checkToFrom row34500Orientation.signs (fun _ => false) box34500_12_gram38_left = true :=
  Tree.checkToFrom_close_eq box34500_12_gram39_run (by decide +kernel)

private def box34500_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram38_right.bind (run row34500Orientation.signs 8 0x61a5a18265918271a261218096409140719461749074907260728271762091769674927421746074804360727642847142707140))).map Grid.toRows)
private def box34500_12_gram40_run0 : Option (Grid 11) := box34500_12_gram40_run0Rows.map Grid.ofRows
private theorem box34500_12_gram40_run0_eq : (box34500_12_gram38_right.bind (run row34500Orientation.signs 8 0x61a5a18265918271a261218096409140719461749074907260728271762091769674927421746074804360727642847142707140)) = box34500_12_gram40_run0 := by decide +kernel

private def box34500_12_gram40_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram40_run0.bind (run row34500Orientation.signs 8 0x61a5a18265918271a2612180964091407194617490749072607282717620917696749274))).map Grid.toRows)
private def box34500_12_gram40_run8 : Option (Grid 11) := box34500_12_gram40_run8Rows.map Grid.ofRows
private theorem box34500_12_gram40_run8_eq : (box34500_12_gram40_run0.bind (run row34500Orientation.signs 8 0x61a5a18265918271a2612180964091407194617490749072607282717620917696749274)) = box34500_12_gram40_run8 := by decide +kernel

private def box34500_12_gram40_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram40_run8.bind (run row34500Orientation.signs 8 0x61a5a18265918271a26121809640914071946174))).map Grid.toRows)
private def box34500_12_gram40_run16 : Option (Grid 11) := box34500_12_gram40_run16Rows.map Grid.ofRows
private theorem box34500_12_gram40_run16_eq : (box34500_12_gram40_run8.bind (run row34500Orientation.signs 8 0x61a5a18265918271a26121809640914071946174)) = box34500_12_gram40_run16 := by decide +kernel

private def box34500_12_gram40_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram40_run16.bind (run row34500Orientation.signs 2 0x61a5a182))).map Grid.toRows)
private def box34500_12_gram40_run24 : Option (Grid 11) := box34500_12_gram40_run24Rows.map Grid.ofRows
private theorem box34500_12_gram40_run24_eq : (box34500_12_gram40_run16.bind (run row34500Orientation.signs 2 0x61a5a182)) = box34500_12_gram40_run24 := by decide +kernel

private theorem box34500_12_gram40_run : box34500_12_gram38_right.bind (run row34500Orientation.signs 26 0x61a5a18265918271a261218096409140719461749074907260728271762091769674927421746074804360727642847142707140) = box34500_12_gram40_run24 :=
  run_from_eq row34500Orientation.signs 8 18 0x61a5a18265918271a261218096409140719461749074907260728271762091769674927421746074804360727642847142707140 box34500_12_gram40_run0_eq (run_from_eq row34500Orientation.signs 8 10 0x61a5a18265918271a2612180964091407194617490749072607282717620917696749274 box34500_12_gram40_run8_eq (run_from_eq row34500Orientation.signs 8 2 0x61a5a18265918271a26121809640914071946174 box34500_12_gram40_run16_eq (box34500_12_gram40_run24_eq)))

def box34500_12_gram40 : Tree 11 := .close 26 0x61a5a18265918271a261218096409140719461749074907260728271762091769674927421746074804360727642847142707140
private theorem box34500_12_gram40_checked : box34500_12_gram40.checkToFrom row34500Orientation.signs (fun _ => false) box34500_12_gram38_right = true :=
  Tree.checkToFrom_close_eq box34500_12_gram40_run (by decide +kernel)

def box34500_12_gram38 : Tree 11 := .split 4 0x9072927442707130 4 7 (-75534551577466) box34500_12_gram39 box34500_12_gram40
private theorem box34500_12_gram38_checked : box34500_12_gram38.checkToFrom row34500Orientation.signs (fun _ => false) box34500_12_gram37_left = true :=
  Tree.checkToFrom_split_eq box34500_12_gram38_run box34500_12_gram38_left_eq box34500_12_gram38_right_eq box34500_12_gram39_checked box34500_12_gram40_checked

private def box34500_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram37_right.bind (run row34500Orientation.signs 7 0x2130764242703270734071307320))).map Grid.toRows)
private def box34500_12_gram41_run0 : Option (Grid 11) := box34500_12_gram41_run0Rows.map Grid.ofRows
private theorem box34500_12_gram41_run0_eq : (box34500_12_gram37_right.bind (run row34500Orientation.signs 7 0x2130764242703270734071307320)) = box34500_12_gram41_run0 := by decide +kernel

private theorem box34500_12_gram41_run : box34500_12_gram37_right.bind (run row34500Orientation.signs 7 0x2130764242703270734071307320) = box34500_12_gram41_run0 :=
  box34500_12_gram41_run0_eq

private def box34500_12_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_12_gram41_run0 0 0 4 7 (-75534551577466) false).map Grid.toRows)
private def box34500_12_gram41_left : Option (Grid 11) := box34500_12_gram41_leftRows.map Grid.ofRows
private theorem box34500_12_gram41_left_eq : splitChild? row34500Orientation.signs box34500_12_gram41_run0 0 0 4 7 (-75534551577466) false = box34500_12_gram41_left := by decide +kernel

private def box34500_12_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_12_gram41_run0 0 0 4 7 (-75534551577466) true).map Grid.toRows)
private def box34500_12_gram41_right : Option (Grid 11) := box34500_12_gram41_rightRows.map Grid.ofRows
private theorem box34500_12_gram41_right_eq : splitChild? row34500Orientation.signs box34500_12_gram41_run0 0 0 4 7 (-75534551577466) true = box34500_12_gram41_right := by decide +kernel

private def box34500_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram41_left.bind (run row34500Orientation.signs 8 0x5041549350935341541052107594549350935041934090745493549193419041719491742130917696747621327073407140))).map Grid.toRows)
private def box34500_12_gram42_run0 : Option (Grid 11) := box34500_12_gram42_run0Rows.map Grid.ofRows
private theorem box34500_12_gram42_run0_eq : (box34500_12_gram41_left.bind (run row34500Orientation.signs 8 0x5041549350935341541052107594549350935041934090745493549193419041719491742130917696747621327073407140)) = box34500_12_gram42_run0 := by decide +kernel

private def box34500_12_gram42_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram42_run0.bind (run row34500Orientation.signs 8 0x50415493509353415410521075945493509350419340907454935491934190417194))).map Grid.toRows)
private def box34500_12_gram42_run8 : Option (Grid 11) := box34500_12_gram42_run8Rows.map Grid.ofRows
private theorem box34500_12_gram42_run8_eq : (box34500_12_gram42_run0.bind (run row34500Orientation.signs 8 0x50415493509353415410521075945493509350419340907454935491934190417194)) = box34500_12_gram42_run8 := by decide +kernel

private def box34500_12_gram42_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram42_run8.bind (run row34500Orientation.signs 8 0x504154935093534154105210759454935093))).map Grid.toRows)
private def box34500_12_gram42_run16 : Option (Grid 11) := box34500_12_gram42_run16Rows.map Grid.ofRows
private theorem box34500_12_gram42_run16_eq : (box34500_12_gram42_run8.bind (run row34500Orientation.signs 8 0x504154935093534154105210759454935093)) = box34500_12_gram42_run16 := by decide +kernel

private def box34500_12_gram42_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram42_run16.bind (run row34500Orientation.signs 1 0x5041))).map Grid.toRows)
private def box34500_12_gram42_run24 : Option (Grid 11) := box34500_12_gram42_run24Rows.map Grid.ofRows
private theorem box34500_12_gram42_run24_eq : (box34500_12_gram42_run16.bind (run row34500Orientation.signs 1 0x5041)) = box34500_12_gram42_run24 := by decide +kernel

private theorem box34500_12_gram42_run : box34500_12_gram41_left.bind (run row34500Orientation.signs 25 0x5041549350935341541052107594549350935041934090745493549193419041719491742130917696747621327073407140) = box34500_12_gram42_run24 :=
  run_from_eq row34500Orientation.signs 8 17 0x5041549350935341541052107594549350935041934090745493549193419041719491742130917696747621327073407140 box34500_12_gram42_run0_eq (run_from_eq row34500Orientation.signs 8 9 0x50415493509353415410521075945493509350419340907454935491934190417194 box34500_12_gram42_run8_eq (run_from_eq row34500Orientation.signs 8 1 0x504154935093534154105210759454935093 box34500_12_gram42_run16_eq (box34500_12_gram42_run24_eq)))

private def box34500_12_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_12_gram42_run24 0 0 0 7 (187378836967208) false).map Grid.toRows)
private def box34500_12_gram42_left : Option (Grid 11) := box34500_12_gram42_leftRows.map Grid.ofRows
private theorem box34500_12_gram42_left_eq : splitChild? row34500Orientation.signs box34500_12_gram42_run24 0 0 0 7 (187378836967208) false = box34500_12_gram42_left := by decide +kernel

private def box34500_12_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_12_gram42_run24 0 0 0 7 (187378836967208) true).map Grid.toRows)
private def box34500_12_gram42_right : Option (Grid 11) := box34500_12_gram42_rightRows.map Grid.ofRows
private theorem box34500_12_gram42_right_eq : splitChild? row34500Orientation.signs box34500_12_gram42_run24 0 0 0 7 (187378836967208) true = box34500_12_gram42_right := by decide +kernel

private def box34500_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram42_left.bind (run row34500Orientation.signs 8 0x81a686a5a175a78186718571657176212140a1656574759365437642534142707540734071405410))).map Grid.toRows)
private def box34500_12_gram43_run0 : Option (Grid 11) := box34500_12_gram43_run0Rows.map Grid.ofRows
private theorem box34500_12_gram43_run0_eq : (box34500_12_gram42_left.bind (run row34500Orientation.signs 8 0x81a686a5a175a78186718571657176212140a1656574759365437642534142707540734071405410)) = box34500_12_gram43_run0 := by decide +kernel

private def box34500_12_gram43_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram43_run0.bind (run row34500Orientation.signs 8 0x81a686a5a175a78186718571657176212140a16565747593))).map Grid.toRows)
private def box34500_12_gram43_run8 : Option (Grid 11) := box34500_12_gram43_run8Rows.map Grid.ofRows
private theorem box34500_12_gram43_run8_eq : (box34500_12_gram43_run0.bind (run row34500Orientation.signs 8 0x81a686a5a175a78186718571657176212140a16565747593)) = box34500_12_gram43_run8 := by decide +kernel

private def box34500_12_gram43_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram43_run8.bind (run row34500Orientation.signs 4 0x81a686a5a175a781))).map Grid.toRows)
private def box34500_12_gram43_run16 : Option (Grid 11) := box34500_12_gram43_run16Rows.map Grid.ofRows
private theorem box34500_12_gram43_run16_eq : (box34500_12_gram43_run8.bind (run row34500Orientation.signs 4 0x81a686a5a175a781)) = box34500_12_gram43_run16 := by decide +kernel

private theorem box34500_12_gram43_run : box34500_12_gram42_left.bind (run row34500Orientation.signs 20 0x81a686a5a175a78186718571657176212140a1656574759365437642534142707540734071405410) = box34500_12_gram43_run16 :=
  run_from_eq row34500Orientation.signs 8 12 0x81a686a5a175a78186718571657176212140a1656574759365437642534142707540734071405410 box34500_12_gram43_run0_eq (run_from_eq row34500Orientation.signs 8 4 0x81a686a5a175a78186718571657176212140a16565747593 box34500_12_gram43_run8_eq (box34500_12_gram43_run16_eq))

def box34500_12_gram43 : Tree 11 := .close 20 0x81a686a5a175a78186718571657176212140a1656574759365437642534142707540734071405410
private theorem box34500_12_gram43_checked : box34500_12_gram43.checkToFrom row34500Orientation.signs (fun _ => false) box34500_12_gram42_left = true :=
  Tree.checkToFrom_close_eq box34500_12_gram43_run (by decide +kernel)

private def box34500_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram42_right.bind (run row34500Orientation.signs 8 0x61a5617565747583853276a1a7817561526165a885a6a18686a5a165853265a885a652a686a58532a28165a885a652a6a1658532a28165a885a6a165657452938573527365438671827176217540213063949674927475935341762142703270734071405410))).map Grid.toRows)
private def box34500_12_gram44_run0 : Option (Grid 11) := box34500_12_gram44_run0Rows.map Grid.ofRows
private theorem box34500_12_gram44_run0_eq : (box34500_12_gram42_right.bind (run row34500Orientation.signs 8 0x61a5617565747583853276a1a7817561526165a885a6a18686a5a165853265a885a652a686a58532a28165a885a652a6a1658532a28165a885a6a165657452938573527365438671827176217540213063949674927475935341762142703270734071405410)) = box34500_12_gram44_run0 := by decide +kernel

private def box34500_12_gram44_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram44_run0.bind (run row34500Orientation.signs 8 0x61a5617565747583853276a1a7817561526165a885a6a18686a5a165853265a885a652a686a58532a28165a885a652a6a1658532a28165a885a6a1656574529385735273654386718271762175402130639496749274))).map Grid.toRows)
private def box34500_12_gram44_run8 : Option (Grid 11) := box34500_12_gram44_run8Rows.map Grid.ofRows
private theorem box34500_12_gram44_run8_eq : (box34500_12_gram44_run0.bind (run row34500Orientation.signs 8 0x61a5617565747583853276a1a7817561526165a885a6a18686a5a165853265a885a652a686a58532a28165a885a652a6a1658532a28165a885a6a1656574529385735273654386718271762175402130639496749274)) = box34500_12_gram44_run8 := by decide +kernel

private def box34500_12_gram44_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram44_run8.bind (run row34500Orientation.signs 8 0x61a5617565747583853276a1a7817561526165a885a6a18686a5a165853265a885a652a686a58532a28165a885a652a6a1658532a28165a885a6a16565745293857352736543))).map Grid.toRows)
private def box34500_12_gram44_run16 : Option (Grid 11) := box34500_12_gram44_run16Rows.map Grid.ofRows
private theorem box34500_12_gram44_run16_eq : (box34500_12_gram44_run8.bind (run row34500Orientation.signs 8 0x61a5617565747583853276a1a7817561526165a885a6a18686a5a165853265a885a652a686a58532a28165a885a652a6a1658532a28165a885a6a16565745293857352736543)) = box34500_12_gram44_run16 := by decide +kernel

private def box34500_12_gram44_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram44_run16.bind (run row34500Orientation.signs 8 0x61a5617565747583853276a1a7817561526165a885a6a18686a5a165853265a885a652a686a58532a28165a885a652a6a1658532a281))).map Grid.toRows)
private def box34500_12_gram44_run24 : Option (Grid 11) := box34500_12_gram44_run24Rows.map Grid.ofRows
private theorem box34500_12_gram44_run24_eq : (box34500_12_gram44_run16.bind (run row34500Orientation.signs 8 0x61a5617565747583853276a1a7817561526165a885a6a18686a5a165853265a885a652a686a58532a28165a885a652a6a1658532a281)) = box34500_12_gram44_run24 := by decide +kernel

private def box34500_12_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram44_run24.bind (run row34500Orientation.signs 8 0x61a5617565747583853276a1a7817561526165a885a6a18686a5a165853265a885a652a686a5))).map Grid.toRows)
private def box34500_12_gram44_run32 : Option (Grid 11) := box34500_12_gram44_run32Rows.map Grid.ofRows
private theorem box34500_12_gram44_run32_eq : (box34500_12_gram44_run24.bind (run row34500Orientation.signs 8 0x61a5617565747583853276a1a7817561526165a885a6a18686a5a165853265a885a652a686a5)) = box34500_12_gram44_run32 := by decide +kernel

private def box34500_12_gram44_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram44_run32.bind (run row34500Orientation.signs 8 0x61a5617565747583853276a1a7817561526165a885a6))).map Grid.toRows)
private def box34500_12_gram44_run40 : Option (Grid 11) := box34500_12_gram44_run40Rows.map Grid.ofRows
private theorem box34500_12_gram44_run40_eq : (box34500_12_gram44_run32.bind (run row34500Orientation.signs 8 0x61a5617565747583853276a1a7817561526165a885a6)) = box34500_12_gram44_run40 := by decide +kernel

private def box34500_12_gram44_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram44_run40.bind (run row34500Orientation.signs 3 0x61a561756574))).map Grid.toRows)
private def box34500_12_gram44_run48 : Option (Grid 11) := box34500_12_gram44_run48Rows.map Grid.ofRows
private theorem box34500_12_gram44_run48_eq : (box34500_12_gram44_run40.bind (run row34500Orientation.signs 3 0x61a561756574)) = box34500_12_gram44_run48 := by decide +kernel

private theorem box34500_12_gram44_run : box34500_12_gram42_right.bind (run row34500Orientation.signs 51 0x61a5617565747583853276a1a7817561526165a885a6a18686a5a165853265a885a652a686a58532a28165a885a652a6a1658532a28165a885a6a165657452938573527365438671827176217540213063949674927475935341762142703270734071405410) = box34500_12_gram44_run48 :=
  run_from_eq row34500Orientation.signs 8 43 0x61a5617565747583853276a1a7817561526165a885a6a18686a5a165853265a885a652a686a58532a28165a885a652a6a1658532a28165a885a6a165657452938573527365438671827176217540213063949674927475935341762142703270734071405410 box34500_12_gram44_run0_eq (run_from_eq row34500Orientation.signs 8 35 0x61a5617565747583853276a1a7817561526165a885a6a18686a5a165853265a885a652a686a58532a28165a885a652a6a1658532a28165a885a6a1656574529385735273654386718271762175402130639496749274 box34500_12_gram44_run8_eq (run_from_eq row34500Orientation.signs 8 27 0x61a5617565747583853276a1a7817561526165a885a6a18686a5a165853265a885a652a686a58532a28165a885a652a6a1658532a28165a885a6a16565745293857352736543 box34500_12_gram44_run16_eq (run_from_eq row34500Orientation.signs 8 19 0x61a5617565747583853276a1a7817561526165a885a6a18686a5a165853265a885a652a686a58532a28165a885a652a6a1658532a281 box34500_12_gram44_run24_eq (run_from_eq row34500Orientation.signs 8 11 0x61a5617565747583853276a1a7817561526165a885a6a18686a5a165853265a885a652a686a5 box34500_12_gram44_run32_eq (run_from_eq row34500Orientation.signs 8 3 0x61a5617565747583853276a1a7817561526165a885a6 box34500_12_gram44_run40_eq (box34500_12_gram44_run48_eq))))))

def box34500_12_gram44 : Tree 11 := .close 51 0x61a5617565747583853276a1a7817561526165a885a6a18686a5a165853265a885a652a686a58532a28165a885a652a6a1658532a28165a885a6a165657452938573527365438671827176217540213063949674927475935341762142703270734071405410
private theorem box34500_12_gram44_checked : box34500_12_gram44.checkToFrom row34500Orientation.signs (fun _ => false) box34500_12_gram42_right = true :=
  Tree.checkToFrom_close_eq box34500_12_gram44_run (by decide +kernel)

def box34500_12_gram42 : Tree 11 := .split 25 0x5041549350935341541052107594549350935041934090745493549193419041719491742130917696747621327073407140 0 7 (187378836967208) box34500_12_gram43 box34500_12_gram44
private theorem box34500_12_gram42_checked : box34500_12_gram42.checkToFrom row34500Orientation.signs (fun _ => false) box34500_12_gram41_left = true :=
  Tree.checkToFrom_split_eq box34500_12_gram42_run box34500_12_gram42_left_eq box34500_12_gram42_right_eq box34500_12_gram43_checked box34500_12_gram44_checked

private def box34500_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram41_right.bind (run row34500Orientation.signs 8 0x759454105041549350935491526193409130617490746074907276212180927480438471827142707140))).map Grid.toRows)
private def box34500_12_gram45_run0 : Option (Grid 11) := box34500_12_gram45_run0Rows.map Grid.ofRows
private theorem box34500_12_gram45_run0_eq : (box34500_12_gram41_right.bind (run row34500Orientation.signs 8 0x759454105041549350935491526193409130617490746074907276212180927480438471827142707140)) = box34500_12_gram45_run0 := by decide +kernel

private def box34500_12_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram45_run0.bind (run row34500Orientation.signs 8 0x7594541050415493509354915261934091306174907460749072))).map Grid.toRows)
private def box34500_12_gram45_run8 : Option (Grid 11) := box34500_12_gram45_run8Rows.map Grid.ofRows
private theorem box34500_12_gram45_run8_eq : (box34500_12_gram45_run0.bind (run row34500Orientation.signs 8 0x7594541050415493509354915261934091306174907460749072)) = box34500_12_gram45_run8 := by decide +kernel

private def box34500_12_gram45_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram45_run8.bind (run row34500Orientation.signs 5 0x75945410504154935093))).map Grid.toRows)
private def box34500_12_gram45_run16 : Option (Grid 11) := box34500_12_gram45_run16Rows.map Grid.ofRows
private theorem box34500_12_gram45_run16_eq : (box34500_12_gram45_run8.bind (run row34500Orientation.signs 5 0x75945410504154935093)) = box34500_12_gram45_run16 := by decide +kernel

private theorem box34500_12_gram45_run : box34500_12_gram41_right.bind (run row34500Orientation.signs 21 0x759454105041549350935491526193409130617490746074907276212180927480438471827142707140) = box34500_12_gram45_run16 :=
  run_from_eq row34500Orientation.signs 8 13 0x759454105041549350935491526193409130617490746074907276212180927480438471827142707140 box34500_12_gram45_run0_eq (run_from_eq row34500Orientation.signs 8 5 0x7594541050415493509354915261934091306174907460749072 box34500_12_gram45_run8_eq (box34500_12_gram45_run16_eq))

private def box34500_12_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_12_gram45_run16 0 0 0 7 (187378836967208) false).map Grid.toRows)
private def box34500_12_gram45_left : Option (Grid 11) := box34500_12_gram45_leftRows.map Grid.ofRows
private theorem box34500_12_gram45_left_eq : splitChild? row34500Orientation.signs box34500_12_gram45_run16 0 0 0 7 (187378836967208) false = box34500_12_gram45_left := by decide +kernel

private def box34500_12_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_12_gram45_run16 0 0 0 7 (187378836967208) true).map Grid.toRows)
private def box34500_12_gram45_right : Option (Grid 11) := box34500_12_gram45_rightRows.map Grid.ofRows
private theorem box34500_12_gram45_right_eq : splitChild? row34500Orientation.signs box34500_12_gram45_run16 0 0 0 7 (187378836967208) true = box34500_12_gram45_right := by decide +kernel

private def box34500_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram45_left.bind (run row34500Orientation.signs 8 0x61a56574a1828132a2818271a26176212180617481438043847176213270754073407140))).map Grid.toRows)
private def box34500_12_gram46_run0 : Option (Grid 11) := box34500_12_gram46_run0Rows.map Grid.ofRows
private theorem box34500_12_gram46_run0_eq : (box34500_12_gram45_left.bind (run row34500Orientation.signs 8 0x61a56574a1828132a2818271a26176212180617481438043847176213270754073407140)) = box34500_12_gram46_run0 := by decide +kernel

private def box34500_12_gram46_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram46_run0.bind (run row34500Orientation.signs 8 0x61a56574a1828132a2818271a261762121806174))).map Grid.toRows)
private def box34500_12_gram46_run8 : Option (Grid 11) := box34500_12_gram46_run8Rows.map Grid.ofRows
private theorem box34500_12_gram46_run8_eq : (box34500_12_gram46_run0.bind (run row34500Orientation.signs 8 0x61a56574a1828132a2818271a261762121806174)) = box34500_12_gram46_run8 := by decide +kernel

private def box34500_12_gram46_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram46_run8.bind (run row34500Orientation.signs 2 0x61a56574))).map Grid.toRows)
private def box34500_12_gram46_run16 : Option (Grid 11) := box34500_12_gram46_run16Rows.map Grid.ofRows
private theorem box34500_12_gram46_run16_eq : (box34500_12_gram46_run8.bind (run row34500Orientation.signs 2 0x61a56574)) = box34500_12_gram46_run16 := by decide +kernel

private theorem box34500_12_gram46_run : box34500_12_gram45_left.bind (run row34500Orientation.signs 18 0x61a56574a1828132a2818271a26176212180617481438043847176213270754073407140) = box34500_12_gram46_run16 :=
  run_from_eq row34500Orientation.signs 8 10 0x61a56574a1828132a2818271a26176212180617481438043847176213270754073407140 box34500_12_gram46_run0_eq (run_from_eq row34500Orientation.signs 8 2 0x61a56574a1828132a2818271a261762121806174 box34500_12_gram46_run8_eq (box34500_12_gram46_run16_eq))

def box34500_12_gram46 : Tree 11 := .close 18 0x61a56574a1828132a2818271a26176212180617481438043847176213270754073407140
private theorem box34500_12_gram46_checked : box34500_12_gram46.checkToFrom row34500Orientation.signs (fun _ => false) box34500_12_gram45_left = true :=
  Tree.checkToFrom_close_eq box34500_12_gram46_run (by decide +kernel)

private def box34500_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram45_right.bind (run row34500Orientation.signs 8 0x86a56593853286718271526176212180634065a885a6639496746574804360728532813286718471827152617621218065a86174529385438043807281328671847182717621327073407140))).map Grid.toRows)
private def box34500_12_gram47_run0 : Option (Grid 11) := box34500_12_gram47_run0Rows.map Grid.ofRows
private theorem box34500_12_gram47_run0_eq : (box34500_12_gram45_right.bind (run row34500Orientation.signs 8 0x86a56593853286718271526176212180634065a885a6639496746574804360728532813286718471827152617621218065a86174529385438043807281328671847182717621327073407140)) = box34500_12_gram47_run0 := by decide +kernel

private def box34500_12_gram47_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram47_run0.bind (run row34500Orientation.signs 8 0x86a56593853286718271526176212180634065a885a6639496746574804360728532813286718471827152617621218065a861745293854380438072))).map Grid.toRows)
private def box34500_12_gram47_run8 : Option (Grid 11) := box34500_12_gram47_run8Rows.map Grid.ofRows
private theorem box34500_12_gram47_run8_eq : (box34500_12_gram47_run0.bind (run row34500Orientation.signs 8 0x86a56593853286718271526176212180634065a885a6639496746574804360728532813286718471827152617621218065a861745293854380438072)) = box34500_12_gram47_run8 := by decide +kernel

private def box34500_12_gram47_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram47_run8.bind (run row34500Orientation.signs 8 0x86a56593853286718271526176212180634065a885a663949674657480436072853281328671847182715261))).map Grid.toRows)
private def box34500_12_gram47_run16 : Option (Grid 11) := box34500_12_gram47_run16Rows.map Grid.ofRows
private theorem box34500_12_gram47_run16_eq : (box34500_12_gram47_run8.bind (run row34500Orientation.signs 8 0x86a56593853286718271526176212180634065a885a663949674657480436072853281328671847182715261)) = box34500_12_gram47_run16 := by decide +kernel

private def box34500_12_gram47_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram47_run16.bind (run row34500Orientation.signs 8 0x86a56593853286718271526176212180634065a885a6639496746574))).map Grid.toRows)
private def box34500_12_gram47_run24 : Option (Grid 11) := box34500_12_gram47_run24Rows.map Grid.ofRows
private theorem box34500_12_gram47_run24_eq : (box34500_12_gram47_run16.bind (run row34500Orientation.signs 8 0x86a56593853286718271526176212180634065a885a6639496746574)) = box34500_12_gram47_run24 := by decide +kernel

private def box34500_12_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram47_run24.bind (run row34500Orientation.signs 6 0x86a565938532867182715261))).map Grid.toRows)
private def box34500_12_gram47_run32 : Option (Grid 11) := box34500_12_gram47_run32Rows.map Grid.ofRows
private theorem box34500_12_gram47_run32_eq : (box34500_12_gram47_run24.bind (run row34500Orientation.signs 6 0x86a565938532867182715261)) = box34500_12_gram47_run32 := by decide +kernel

private theorem box34500_12_gram47_run : box34500_12_gram45_right.bind (run row34500Orientation.signs 38 0x86a56593853286718271526176212180634065a885a6639496746574804360728532813286718471827152617621218065a86174529385438043807281328671847182717621327073407140) = box34500_12_gram47_run32 :=
  run_from_eq row34500Orientation.signs 8 30 0x86a56593853286718271526176212180634065a885a6639496746574804360728532813286718471827152617621218065a86174529385438043807281328671847182717621327073407140 box34500_12_gram47_run0_eq (run_from_eq row34500Orientation.signs 8 22 0x86a56593853286718271526176212180634065a885a6639496746574804360728532813286718471827152617621218065a861745293854380438072 box34500_12_gram47_run8_eq (run_from_eq row34500Orientation.signs 8 14 0x86a56593853286718271526176212180634065a885a663949674657480436072853281328671847182715261 box34500_12_gram47_run16_eq (run_from_eq row34500Orientation.signs 8 6 0x86a56593853286718271526176212180634065a885a6639496746574 box34500_12_gram47_run24_eq (box34500_12_gram47_run32_eq))))

def box34500_12_gram47 : Tree 11 := .close 38 0x86a56593853286718271526176212180634065a885a6639496746574804360728532813286718471827152617621218065a86174529385438043807281328671847182717621327073407140
private theorem box34500_12_gram47_checked : box34500_12_gram47.checkToFrom row34500Orientation.signs (fun _ => false) box34500_12_gram45_right = true :=
  Tree.checkToFrom_close_eq box34500_12_gram47_run (by decide +kernel)

def box34500_12_gram45 : Tree 11 := .split 21 0x759454105041549350935491526193409130617490746074907276212180927480438471827142707140 0 7 (187378836967208) box34500_12_gram46 box34500_12_gram47
private theorem box34500_12_gram45_checked : box34500_12_gram45.checkToFrom row34500Orientation.signs (fun _ => false) box34500_12_gram41_right = true :=
  Tree.checkToFrom_split_eq box34500_12_gram45_run box34500_12_gram45_left_eq box34500_12_gram45_right_eq box34500_12_gram46_checked box34500_12_gram47_checked

def box34500_12_gram41 : Tree 11 := .split 7 0x2130764242703270734071307320 4 7 (-75534551577466) box34500_12_gram42 box34500_12_gram45
private theorem box34500_12_gram41_checked : box34500_12_gram41.checkToFrom row34500Orientation.signs (fun _ => false) box34500_12_gram37_right = true :=
  Tree.checkToFrom_split_eq box34500_12_gram41_run box34500_12_gram41_left_eq box34500_12_gram41_right_eq box34500_12_gram42_checked box34500_12_gram45_checked

def box34500_12_gram37 : Tree 11 := .split 0 0x0 0 7 (174951694146125) box34500_12_gram38 box34500_12_gram41
private theorem box34500_12_gram37_checked : box34500_12_gram37.checkToFrom row34500Orientation.signs (fun _ => false) box34500_12_gram36_left = true :=
  Tree.checkToFrom_split_eq box34500_12_gram37_run box34500_12_gram37_left_eq box34500_12_gram37_right_eq box34500_12_gram38_checked box34500_12_gram41_checked

private def box34500_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram36_right.bind (run row34500Orientation.signs 4 0x4276927476424270))).map Grid.toRows)
private def box34500_12_gram48_run0 : Option (Grid 11) := box34500_12_gram48_run0Rows.map Grid.ofRows
private theorem box34500_12_gram48_run0_eq : (box34500_12_gram36_right.bind (run row34500Orientation.signs 4 0x4276927476424270)) = box34500_12_gram48_run0 := by decide +kernel

private theorem box34500_12_gram48_run : box34500_12_gram36_right.bind (run row34500Orientation.signs 4 0x4276927476424270) = box34500_12_gram48_run0 :=
  box34500_12_gram48_run0_eq

private def box34500_12_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_12_gram48_run0 0 0 0 7 (174951694146125) false).map Grid.toRows)
private def box34500_12_gram48_left : Option (Grid 11) := box34500_12_gram48_leftRows.map Grid.ofRows
private theorem box34500_12_gram48_left_eq : splitChild? row34500Orientation.signs box34500_12_gram48_run0 0 0 0 7 (174951694146125) false = box34500_12_gram48_left := by decide +kernel

private def box34500_12_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_12_gram48_run0 0 0 0 7 (174951694146125) true).map Grid.toRows)
private def box34500_12_gram48_right : Option (Grid 11) := box34500_12_gram48_rightRows.map Grid.ofRows
private theorem box34500_12_gram48_right_eq : splitChild? row34500Orientation.signs box34500_12_gram48_run0 0 0 0 7 (174951694146125) true = box34500_12_gram48_right := by decide +kernel

private def box34500_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram48_left.bind (run row34500Orientation.signs 8 0xa961a160964060a990a6a096a195607496a3a093a953a3826072a2818271a261a06176212180964063406310a387a16561746074659390728072607265a1a7617621218096409340634091406310927461746074a182907260728271a2617621218042769274617480438072827190418041327021607640734091307620607490726072764284717341427071407130))).map Grid.toRows)
private def box34500_12_gram49_run0 : Option (Grid 11) := box34500_12_gram49_run0Rows.map Grid.ofRows
private theorem box34500_12_gram49_run0_eq : (box34500_12_gram48_left.bind (run row34500Orientation.signs 8 0xa961a160964060a990a6a096a195607496a3a093a953a3826072a2818271a261a06176212180964063406310a387a16561746074659390728072607265a1a7617621218096409340634091406310927461746074a182907260728271a2617621218042769274617480438072827190418041327021607640734091307620607490726072764284717341427071407130)) = box34500_12_gram49_run0 := by decide +kernel

private def box34500_12_gram49_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram49_run0.bind (run row34500Orientation.signs 8 0xa961a160964060a990a6a096a195607496a3a093a953a3826072a2818271a261a06176212180964063406310a387a16561746074659390728072607265a1a7617621218096409340634091406310927461746074a182907260728271a26176212180427692746174804380728271904180413270216076407340913076206074))).map Grid.toRows)
private def box34500_12_gram49_run8 : Option (Grid 11) := box34500_12_gram49_run8Rows.map Grid.ofRows
private theorem box34500_12_gram49_run8_eq : (box34500_12_gram49_run0.bind (run row34500Orientation.signs 8 0xa961a160964060a990a6a096a195607496a3a093a953a3826072a2818271a261a06176212180964063406310a387a16561746074659390728072607265a1a7617621218096409340634091406310927461746074a182907260728271a26176212180427692746174804380728271904180413270216076407340913076206074)) = box34500_12_gram49_run8 := by decide +kernel

private def box34500_12_gram49_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram49_run8.bind (run row34500Orientation.signs 8 0xa961a160964060a990a6a096a195607496a3a093a953a3826072a2818271a261a06176212180964063406310a387a16561746074659390728072607265a1a7617621218096409340634091406310927461746074a182907260728271a261762121804276927461748043807282719041))).map Grid.toRows)
private def box34500_12_gram49_run16 : Option (Grid 11) := box34500_12_gram49_run16Rows.map Grid.ofRows
private theorem box34500_12_gram49_run16_eq : (box34500_12_gram49_run8.bind (run row34500Orientation.signs 8 0xa961a160964060a990a6a096a195607496a3a093a953a3826072a2818271a261a06176212180964063406310a387a16561746074659390728072607265a1a7617621218096409340634091406310927461746074a182907260728271a261762121804276927461748043807282719041)) = box34500_12_gram49_run16 := by decide +kernel

private def box34500_12_gram49_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram49_run16.bind (run row34500Orientation.signs 8 0xa961a160964060a990a6a096a195607496a3a093a953a3826072a2818271a261a06176212180964063406310a387a16561746074659390728072607265a1a7617621218096409340634091406310927461746074a182907260728271a2617621))).map Grid.toRows)
private def box34500_12_gram49_run24 : Option (Grid 11) := box34500_12_gram49_run24Rows.map Grid.ofRows
private theorem box34500_12_gram49_run24_eq : (box34500_12_gram49_run16.bind (run row34500Orientation.signs 8 0xa961a160964060a990a6a096a195607496a3a093a953a3826072a2818271a261a06176212180964063406310a387a16561746074659390728072607265a1a7617621218096409340634091406310927461746074a182907260728271a2617621)) = box34500_12_gram49_run24 := by decide +kernel

private def box34500_12_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram49_run24.bind (run row34500Orientation.signs 8 0xa961a160964060a990a6a096a195607496a3a093a953a3826072a2818271a261a06176212180964063406310a387a16561746074659390728072607265a1a76176212180964093406340914063109274))).map Grid.toRows)
private def box34500_12_gram49_run32 : Option (Grid 11) := box34500_12_gram49_run32Rows.map Grid.ofRows
private theorem box34500_12_gram49_run32_eq : (box34500_12_gram49_run24.bind (run row34500Orientation.signs 8 0xa961a160964060a990a6a096a195607496a3a093a953a3826072a2818271a261a06176212180964063406310a387a16561746074659390728072607265a1a76176212180964093406340914063109274)) = box34500_12_gram49_run32 := by decide +kernel

private def box34500_12_gram49_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram49_run32.bind (run row34500Orientation.signs 8 0xa961a160964060a990a6a096a195607496a3a093a953a3826072a2818271a261a06176212180964063406310a387a16561746074659390728072607265a1a761))).map Grid.toRows)
private def box34500_12_gram49_run40 : Option (Grid 11) := box34500_12_gram49_run40Rows.map Grid.ofRows
private theorem box34500_12_gram49_run40_eq : (box34500_12_gram49_run32.bind (run row34500Orientation.signs 8 0xa961a160964060a990a6a096a195607496a3a093a953a3826072a2818271a261a06176212180964063406310a387a16561746074659390728072607265a1a761)) = box34500_12_gram49_run40 := by decide +kernel

private def box34500_12_gram49_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram49_run40.bind (run row34500Orientation.signs 8 0xa961a160964060a990a6a096a195607496a3a093a953a3826072a2818271a261a06176212180964063406310a387a165))).map Grid.toRows)
private def box34500_12_gram49_run48 : Option (Grid 11) := box34500_12_gram49_run48Rows.map Grid.ofRows
private theorem box34500_12_gram49_run48_eq : (box34500_12_gram49_run40.bind (run row34500Orientation.signs 8 0xa961a160964060a990a6a096a195607496a3a093a953a3826072a2818271a261a06176212180964063406310a387a165)) = box34500_12_gram49_run48 := by decide +kernel

private def box34500_12_gram49_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram49_run48.bind (run row34500Orientation.signs 8 0xa961a160964060a990a6a096a195607496a3a093a953a3826072a2818271a261))).map Grid.toRows)
private def box34500_12_gram49_run56 : Option (Grid 11) := box34500_12_gram49_run56Rows.map Grid.ofRows
private theorem box34500_12_gram49_run56_eq : (box34500_12_gram49_run48.bind (run row34500Orientation.signs 8 0xa961a160964060a990a6a096a195607496a3a093a953a3826072a2818271a261)) = box34500_12_gram49_run56 := by decide +kernel

private def box34500_12_gram49_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram49_run56.bind (run row34500Orientation.signs 8 0xa961a160964060a990a6a096a1956074))).map Grid.toRows)
private def box34500_12_gram49_run64 : Option (Grid 11) := box34500_12_gram49_run64Rows.map Grid.ofRows
private theorem box34500_12_gram49_run64_eq : (box34500_12_gram49_run56.bind (run row34500Orientation.signs 8 0xa961a160964060a990a6a096a1956074)) = box34500_12_gram49_run64 := by decide +kernel

private theorem box34500_12_gram49_run : box34500_12_gram48_left.bind (run row34500Orientation.signs 72 0xa961a160964060a990a6a096a195607496a3a093a953a3826072a2818271a261a06176212180964063406310a387a16561746074659390728072607265a1a7617621218096409340634091406310927461746074a182907260728271a2617621218042769274617480438072827190418041327021607640734091307620607490726072764284717341427071407130) = box34500_12_gram49_run64 :=
  run_from_eq row34500Orientation.signs 8 64 0xa961a160964060a990a6a096a195607496a3a093a953a3826072a2818271a261a06176212180964063406310a387a16561746074659390728072607265a1a7617621218096409340634091406310927461746074a182907260728271a2617621218042769274617480438072827190418041327021607640734091307620607490726072764284717341427071407130 box34500_12_gram49_run0_eq (run_from_eq row34500Orientation.signs 8 56 0xa961a160964060a990a6a096a195607496a3a093a953a3826072a2818271a261a06176212180964063406310a387a16561746074659390728072607265a1a7617621218096409340634091406310927461746074a182907260728271a26176212180427692746174804380728271904180413270216076407340913076206074 box34500_12_gram49_run8_eq (run_from_eq row34500Orientation.signs 8 48 0xa961a160964060a990a6a096a195607496a3a093a953a3826072a2818271a261a06176212180964063406310a387a16561746074659390728072607265a1a7617621218096409340634091406310927461746074a182907260728271a261762121804276927461748043807282719041 box34500_12_gram49_run16_eq (run_from_eq row34500Orientation.signs 8 40 0xa961a160964060a990a6a096a195607496a3a093a953a3826072a2818271a261a06176212180964063406310a387a16561746074659390728072607265a1a7617621218096409340634091406310927461746074a182907260728271a2617621 box34500_12_gram49_run24_eq (run_from_eq row34500Orientation.signs 8 32 0xa961a160964060a990a6a096a195607496a3a093a953a3826072a2818271a261a06176212180964063406310a387a16561746074659390728072607265a1a76176212180964093406340914063109274 box34500_12_gram49_run32_eq (run_from_eq row34500Orientation.signs 8 24 0xa961a160964060a990a6a096a195607496a3a093a953a3826072a2818271a261a06176212180964063406310a387a16561746074659390728072607265a1a761 box34500_12_gram49_run40_eq (run_from_eq row34500Orientation.signs 8 16 0xa961a160964060a990a6a096a195607496a3a093a953a3826072a2818271a261a06176212180964063406310a387a165 box34500_12_gram49_run48_eq (run_from_eq row34500Orientation.signs 8 8 0xa961a160964060a990a6a096a195607496a3a093a953a3826072a2818271a261 box34500_12_gram49_run56_eq (box34500_12_gram49_run64_eq))))))))

def box34500_12_gram49 : Tree 11 := .close 72 0xa961a160964060a990a6a096a195607496a3a093a953a3826072a2818271a261a06176212180964063406310a387a16561746074659390728072607265a1a7617621218096409340634091406310927461746074a182907260728271a2617621218042769274617480438072827190418041327021607640734091307620607490726072764284717341427071407130
private theorem box34500_12_gram49_checked : box34500_12_gram49.checkToFrom row34500Orientation.signs (fun _ => false) box34500_12_gram48_left = true :=
  Tree.checkToFrom_close_eq box34500_12_gram49_run (by decide +kernel)

private def box34500_12_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram48_right.bind (run row34500Orientation.signs 8 0x843061748072827176212180804382718041214084714270714071307320))).map Grid.toRows)
private def box34500_12_gram50_run0 : Option (Grid 11) := box34500_12_gram50_run0Rows.map Grid.ofRows
private theorem box34500_12_gram50_run0_eq : (box34500_12_gram48_right.bind (run row34500Orientation.signs 8 0x843061748072827176212180804382718041214084714270714071307320)) = box34500_12_gram50_run0 := by decide +kernel

private def box34500_12_gram50_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram50_run0.bind (run row34500Orientation.signs 7 0x8430617480728271762121808043))).map Grid.toRows)
private def box34500_12_gram50_run8 : Option (Grid 11) := box34500_12_gram50_run8Rows.map Grid.ofRows
private theorem box34500_12_gram50_run8_eq : (box34500_12_gram50_run0.bind (run row34500Orientation.signs 7 0x8430617480728271762121808043)) = box34500_12_gram50_run8 := by decide +kernel

private theorem box34500_12_gram50_run : box34500_12_gram48_right.bind (run row34500Orientation.signs 15 0x843061748072827176212180804382718041214084714270714071307320) = box34500_12_gram50_run8 :=
  run_from_eq row34500Orientation.signs 8 7 0x843061748072827176212180804382718041214084714270714071307320 box34500_12_gram50_run0_eq (box34500_12_gram50_run8_eq)

private def box34500_12_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_12_gram50_run8 0 0 4 7 (-25825980293136) false).map Grid.toRows)
private def box34500_12_gram50_left : Option (Grid 11) := box34500_12_gram50_leftRows.map Grid.ofRows
private theorem box34500_12_gram50_left_eq : splitChild? row34500Orientation.signs box34500_12_gram50_run8 0 0 4 7 (-25825980293136) false = box34500_12_gram50_left := by decide +kernel

private def box34500_12_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34500Orientation.signs box34500_12_gram50_run8 0 0 4 7 (-25825980293136) true).map Grid.toRows)
private def box34500_12_gram50_right : Option (Grid 11) := box34500_12_gram50_rightRows.map Grid.ofRows
private theorem box34500_12_gram50_right_eq : splitChild? row34500Orientation.signs box34500_12_gram50_run8 0 0 4 7 (-25825980293136) true = box34500_12_gram50_right := by decide +kernel

private def box34500_12_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram50_left.bind (run row34500Orientation.signs 8 0x61a56593a18281328271a2612180634096746174607481438043607284717621327073407140))).map Grid.toRows)
private def box34500_12_gram51_run0 : Option (Grid 11) := box34500_12_gram51_run0Rows.map Grid.ofRows
private theorem box34500_12_gram51_run0_eq : (box34500_12_gram50_left.bind (run row34500Orientation.signs 8 0x61a56593a18281328271a2612180634096746174607481438043607284717621327073407140)) = box34500_12_gram51_run0 := by decide +kernel

private def box34500_12_gram51_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram51_run0.bind (run row34500Orientation.signs 8 0x61a56593a18281328271a26121806340967461746074))).map Grid.toRows)
private def box34500_12_gram51_run8 : Option (Grid 11) := box34500_12_gram51_run8Rows.map Grid.ofRows
private theorem box34500_12_gram51_run8_eq : (box34500_12_gram51_run0.bind (run row34500Orientation.signs 8 0x61a56593a18281328271a26121806340967461746074)) = box34500_12_gram51_run8 := by decide +kernel

private def box34500_12_gram51_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram51_run8.bind (run row34500Orientation.signs 3 0x61a56593a182))).map Grid.toRows)
private def box34500_12_gram51_run16 : Option (Grid 11) := box34500_12_gram51_run16Rows.map Grid.ofRows
private theorem box34500_12_gram51_run16_eq : (box34500_12_gram51_run8.bind (run row34500Orientation.signs 3 0x61a56593a182)) = box34500_12_gram51_run16 := by decide +kernel

private theorem box34500_12_gram51_run : box34500_12_gram50_left.bind (run row34500Orientation.signs 19 0x61a56593a18281328271a2612180634096746174607481438043607284717621327073407140) = box34500_12_gram51_run16 :=
  run_from_eq row34500Orientation.signs 8 11 0x61a56593a18281328271a2612180634096746174607481438043607284717621327073407140 box34500_12_gram51_run0_eq (run_from_eq row34500Orientation.signs 8 3 0x61a56593a18281328271a26121806340967461746074 box34500_12_gram51_run8_eq (box34500_12_gram51_run16_eq))

def box34500_12_gram51 : Tree 11 := .close 19 0x61a56593a18281328271a2612180634096746174607481438043607284717621327073407140
private theorem box34500_12_gram51_checked : box34500_12_gram51.checkToFrom row34500Orientation.signs (fun _ => false) box34500_12_gram50_left = true :=
  Tree.checkToFrom_close_eq box34500_12_gram51_run (by decide +kernel)

private def box34500_12_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram50_right.bind (run row34500Orientation.signs 8 0x806286a182a18671a26176212180a1866174814380438671847176217140))).map Grid.toRows)
private def box34500_12_gram52_run0 : Option (Grid 11) := box34500_12_gram52_run0Rows.map Grid.ofRows
private theorem box34500_12_gram52_run0_eq : (box34500_12_gram50_right.bind (run row34500Orientation.signs 8 0x806286a182a18671a26176212180a1866174814380438671847176217140)) = box34500_12_gram52_run0 := by decide +kernel

private def box34500_12_gram52_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34500_12_gram52_run0.bind (run row34500Orientation.signs 7 0x806286a182a18671a26176212180))).map Grid.toRows)
private def box34500_12_gram52_run8 : Option (Grid 11) := box34500_12_gram52_run8Rows.map Grid.ofRows
private theorem box34500_12_gram52_run8_eq : (box34500_12_gram52_run0.bind (run row34500Orientation.signs 7 0x806286a182a18671a26176212180)) = box34500_12_gram52_run8 := by decide +kernel

private theorem box34500_12_gram52_run : box34500_12_gram50_right.bind (run row34500Orientation.signs 15 0x806286a182a18671a26176212180a1866174814380438671847176217140) = box34500_12_gram52_run8 :=
  run_from_eq row34500Orientation.signs 8 7 0x806286a182a18671a26176212180a1866174814380438671847176217140 box34500_12_gram52_run0_eq (box34500_12_gram52_run8_eq)

def box34500_12_gram52 : Tree 11 := .close 15 0x806286a182a18671a26176212180a1866174814380438671847176217140
private theorem box34500_12_gram52_checked : box34500_12_gram52.checkToFrom row34500Orientation.signs (fun _ => false) box34500_12_gram50_right = true :=
  Tree.checkToFrom_close_eq box34500_12_gram52_run (by decide +kernel)

def box34500_12_gram50 : Tree 11 := .split 15 0x843061748072827176212180804382718041214084714270714071307320 4 7 (-25825980293136) box34500_12_gram51 box34500_12_gram52
private theorem box34500_12_gram50_checked : box34500_12_gram50.checkToFrom row34500Orientation.signs (fun _ => false) box34500_12_gram48_right = true :=
  Tree.checkToFrom_split_eq box34500_12_gram50_run box34500_12_gram50_left_eq box34500_12_gram50_right_eq box34500_12_gram51_checked box34500_12_gram52_checked

def box34500_12_gram48 : Tree 11 := .split 4 0x4276927476424270 0 7 (174951694146125) box34500_12_gram49 box34500_12_gram50
private theorem box34500_12_gram48_checked : box34500_12_gram48.checkToFrom row34500Orientation.signs (fun _ => false) box34500_12_gram36_right = true :=
  Tree.checkToFrom_split_eq box34500_12_gram48_run box34500_12_gram48_left_eq box34500_12_gram48_right_eq box34500_12_gram49_checked box34500_12_gram50_checked

def box34500_12_gram36 : Tree 11 := .split 0 0x0 4 7 (-50680265935301) box34500_12_gram37 box34500_12_gram48
private theorem box34500_12_gram36_checked : box34500_12_gram36.checkToFrom row34500Orientation.signs (fun _ => false) box34500_12_gram28_right = true :=
  Tree.checkToFrom_split_eq box34500_12_gram36_run box34500_12_gram36_left_eq box34500_12_gram36_right_eq box34500_12_gram37_checked box34500_12_gram48_checked

def box34500_12_gram28 : Tree 11 := .split 0 0x0 0 7 (150097408503960) box34500_12_gram29 box34500_12_gram36
private theorem box34500_12_gram28_checked : box34500_12_gram28.checkToFrom row34500Orientation.signs (fun _ => false) box34500_12_gram10_right = true :=
  Tree.checkToFrom_split_eq box34500_12_gram28_run box34500_12_gram28_left_eq box34500_12_gram28_right_eq box34500_12_gram29_checked box34500_12_gram36_checked

def box34500_12_gram10 : Tree 11 := .split 0 0x0 4 7 (-100388837219631) box34500_12_gram11 box34500_12_gram28
private theorem box34500_12_gram10_checked : box34500_12_gram10.checkToFrom row34500Orientation.signs (fun _ => false) box34500_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box34500_12_gram10_run box34500_12_gram10_left_eq box34500_12_gram10_right_eq box34500_12_gram11_checked box34500_12_gram28_checked

def box34500_12_gram0 : Tree 11 := .split 4 0xa165549391539043 0 7 (100388837219630) box34500_12_gram1 box34500_12_gram10
private theorem box34500_12_gram0_checked : box34500_12_gram0.checkToFrom row34500Orientation.signs (fun _ => false) box34500_12_start = true :=
  Tree.checkToFrom_split_eq box34500_12_gram0_run box34500_12_gram0_left_eq box34500_12_gram0_right_eq box34500_12_gram1_checked box34500_12_gram10_checked

def box34500_12 : CoherenceTree 11 := .box box34500_12_gram0

theorem box34500_12_checked : box34500_12.withAngles row34500Pattern row34500Orientation.signs row34500Cuts
    (fun _ _ => false) (199376114722296, 199805979788291) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row34500Pattern) (s := row34500Orientation.signs) (cuts := row34500Cuts)
    (finish := (fun _ _ => false)) (b := (199376114722296, 199805979788291)) (t := box34500_12_gram0)
    box34500_12_start_eq box34500_12_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
