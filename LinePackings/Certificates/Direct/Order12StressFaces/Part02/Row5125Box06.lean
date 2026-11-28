module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5125Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5125Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5125 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5125_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5125Pattern row5125Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box5125_6_start : Option (Grid 12) := box5125_6_startRows.map Grid.ofRows
private theorem box5125_6_start_eq : (some (angleStart row5125Pattern row5125Cuts (206004498580110, 206373934487043))) = box5125_6_start := by decide +kernel

private def box5125_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_6_start.bind (run row5125Orientation.signs 8 0x4371326140312130321071434371326154a9ba75a1745163))).map Grid.toRows)
private def box5125_6_gram0_run0 : Option (Grid 12) := box5125_6_gram0_run0Rows.map Grid.ofRows
private theorem box5125_6_gram0_run0_eq : (box5125_6_start.bind (run row5125Orientation.signs 8 0x4371326140312130321071434371326154a9ba75a1745163)) = box5125_6_gram0_run0 := by decide +kernel

private def box5125_6_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_6_gram0_run0.bind (run row5125Orientation.signs 4 0x4371326140312130))).map Grid.toRows)
private def box5125_6_gram0_run8 : Option (Grid 12) := box5125_6_gram0_run8Rows.map Grid.ofRows
private theorem box5125_6_gram0_run8_eq : (box5125_6_gram0_run0.bind (run row5125Orientation.signs 4 0x4371326140312130)) = box5125_6_gram0_run8 := by decide +kernel

private theorem box5125_6_gram0_run : box5125_6_start.bind (run row5125Orientation.signs 12 0x4371326140312130321071434371326154a9ba75a1745163) = box5125_6_gram0_run8 :=
  run_from_eq row5125Orientation.signs 8 4 0x4371326140312130321071434371326154a9ba75a1745163 box5125_6_gram0_run0_eq (box5125_6_gram0_run8_eq)

private def box5125_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_6_gram0_run8 0 0 6 9 (-113219021286511) false).map Grid.toRows)
private def box5125_6_gram0_left : Option (Grid 12) := box5125_6_gram0_leftRows.map Grid.ofRows
private theorem box5125_6_gram0_left_eq : splitChild? row5125Orientation.signs box5125_6_gram0_run8 0 0 6 9 (-113219021286511) false = box5125_6_gram0_left := by decide +kernel

private def box5125_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_6_gram0_run8 0 0 6 9 (-113219021286511) true).map Grid.toRows)
private def box5125_6_gram0_right : Option (Grid 12) := box5125_6_gram0_rightRows.map Grid.ofRows
private theorem box5125_6_gram0_right_eq : splitChild? row5125Orientation.signs box5125_6_gram0_run8 0 0 6 9 (-113219021286511) true = box5125_6_gram0_right := by decide +kernel

private def box5125_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_6_gram0_left.bind (run row5125Orientation.signs 8 0x213042103210213032612130321032612130321064a9a695326121303210))).map Grid.toRows)
private def box5125_6_gram1_run0 : Option (Grid 12) := box5125_6_gram1_run0Rows.map Grid.ofRows
private theorem box5125_6_gram1_run0_eq : (box5125_6_gram0_left.bind (run row5125Orientation.signs 8 0x213042103210213032612130321032612130321064a9a695326121303210)) = box5125_6_gram1_run0 := by decide +kernel

private def box5125_6_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_6_gram1_run0.bind (run row5125Orientation.signs 7 0x2130421032102130326121303210))).map Grid.toRows)
private def box5125_6_gram1_run8 : Option (Grid 12) := box5125_6_gram1_run8Rows.map Grid.ofRows
private theorem box5125_6_gram1_run8_eq : (box5125_6_gram1_run0.bind (run row5125Orientation.signs 7 0x2130421032102130326121303210)) = box5125_6_gram1_run8 := by decide +kernel

private theorem box5125_6_gram1_run : box5125_6_gram0_left.bind (run row5125Orientation.signs 15 0x213042103210213032612130321032612130321064a9a695326121303210) = box5125_6_gram1_run8 :=
  run_from_eq row5125Orientation.signs 8 7 0x213042103210213032612130321032612130321064a9a695326121303210 box5125_6_gram1_run0_eq (box5125_6_gram1_run8_eq)

private def box5125_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_6_gram1_run8 0 0 10 11 (95193130922285) false).map Grid.toRows)
private def box5125_6_gram1_left : Option (Grid 12) := box5125_6_gram1_leftRows.map Grid.ofRows
private theorem box5125_6_gram1_left_eq : splitChild? row5125Orientation.signs box5125_6_gram1_run8 0 0 10 11 (95193130922285) false = box5125_6_gram1_left := by decide +kernel

private def box5125_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_6_gram1_run8 0 0 10 11 (95193130922285) true).map Grid.toRows)
private def box5125_6_gram1_right : Option (Grid 12) := box5125_6_gram1_rightRows.map Grid.ofRows
private theorem box5125_6_gram1_right_eq : splitChild? row5125Orientation.signs box5125_6_gram1_run8 0 0 10 11 (95193130922285) true = box5125_6_gram1_right := by decide +kernel

private def box5125_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_6_gram1_left.bind (run row5125Orientation.signs 2 0xa4b9b7a5))).map Grid.toRows)
private def box5125_6_gram2_run0 : Option (Grid 12) := box5125_6_gram2_run0Rows.map Grid.ofRows
private theorem box5125_6_gram2_run0_eq : (box5125_6_gram1_left.bind (run row5125Orientation.signs 2 0xa4b9b7a5)) = box5125_6_gram2_run0 := by decide +kernel

private theorem box5125_6_gram2_run : box5125_6_gram1_left.bind (run row5125Orientation.signs 2 0xa4b9b7a5) = box5125_6_gram2_run0 :=
  box5125_6_gram2_run0_eq

private def box5125_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_6_gram2_run0 0 0 6 9 (-159796477886777) false).map Grid.toRows)
private def box5125_6_gram2_left : Option (Grid 12) := box5125_6_gram2_leftRows.map Grid.ofRows
private theorem box5125_6_gram2_left_eq : splitChild? row5125Orientation.signs box5125_6_gram2_run0 0 0 6 9 (-159796477886777) false = box5125_6_gram2_left := by decide +kernel

private def box5125_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_6_gram2_run0 0 0 6 9 (-159796477886777) true).map Grid.toRows)
private def box5125_6_gram2_right : Option (Grid 12) := box5125_6_gram2_rightRows.map Grid.ofRows
private theorem box5125_6_gram2_right_eq : splitChild? row5125Orientation.signs box5125_6_gram2_run0 0 0 6 9 (-159796477886777) true = box5125_6_gram2_right := by decide +kernel

private def box5125_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_6_gram2_left.bind (run row5125Orientation.signs 2 0x976576b9))).map Grid.toRows)
private def box5125_6_gram3_run0 : Option (Grid 12) := box5125_6_gram3_run0Rows.map Grid.ofRows
private theorem box5125_6_gram3_run0_eq : (box5125_6_gram2_left.bind (run row5125Orientation.signs 2 0x976576b9)) = box5125_6_gram3_run0 := by decide +kernel

private theorem box5125_6_gram3_run : box5125_6_gram2_left.bind (run row5125Orientation.signs 2 0x976576b9) = box5125_6_gram3_run0 :=
  box5125_6_gram3_run0_eq

def box5125_6_gram3 : Tree 12 := .close 2 0x976576b9
private theorem box5125_6_gram3_checked : box5125_6_gram3.checkToFrom row5125Orientation.signs (fun _ => false) box5125_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box5125_6_gram3_run (by decide +kernel)

private def box5125_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_6_gram2_right.bind (run row5125Orientation.signs 2 0xa69776b9))).map Grid.toRows)
private def box5125_6_gram4_run0 : Option (Grid 12) := box5125_6_gram4_run0Rows.map Grid.ofRows
private theorem box5125_6_gram4_run0_eq : (box5125_6_gram2_right.bind (run row5125Orientation.signs 2 0xa69776b9)) = box5125_6_gram4_run0 := by decide +kernel

private theorem box5125_6_gram4_run : box5125_6_gram2_right.bind (run row5125Orientation.signs 2 0xa69776b9) = box5125_6_gram4_run0 :=
  box5125_6_gram4_run0_eq

private def box5125_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_6_gram4_run0 0 0 10 11 (57628619504131) false).map Grid.toRows)
private def box5125_6_gram4_left : Option (Grid 12) := box5125_6_gram4_leftRows.map Grid.ofRows
private theorem box5125_6_gram4_left_eq : splitChild? row5125Orientation.signs box5125_6_gram4_run0 0 0 10 11 (57628619504131) false = box5125_6_gram4_left := by decide +kernel

private def box5125_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_6_gram4_run0 0 0 10 11 (57628619504131) true).map Grid.toRows)
private def box5125_6_gram4_right : Option (Grid 12) := box5125_6_gram4_rightRows.map Grid.ofRows
private theorem box5125_6_gram4_right_eq : splitChild? row5125Orientation.signs box5125_6_gram4_run0 0 0 10 11 (57628619504131) true = box5125_6_gram4_right := by decide +kernel

private def box5125_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_6_gram4_left.bind (run row5125Orientation.signs 1 0xa6b9))).map Grid.toRows)
private def box5125_6_gram5_run0 : Option (Grid 12) := box5125_6_gram5_run0Rows.map Grid.ofRows
private theorem box5125_6_gram5_run0_eq : (box5125_6_gram4_left.bind (run row5125Orientation.signs 1 0xa6b9)) = box5125_6_gram5_run0 := by decide +kernel

private theorem box5125_6_gram5_run : box5125_6_gram4_left.bind (run row5125Orientation.signs 1 0xa6b9) = box5125_6_gram5_run0 :=
  box5125_6_gram5_run0_eq

def box5125_6_gram5 : Tree 12 := .close 1 0xa6b9
private theorem box5125_6_gram5_checked : box5125_6_gram5.checkToFrom row5125Orientation.signs (fun _ => false) box5125_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box5125_6_gram5_run (by decide +kernel)

private def box5125_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_6_gram4_right.bind (run row5125Orientation.signs 8 0x432043b942a9a4b8b4a692a642a6ba9642963296a486b3769376a27676a592a5a26596ba86ba65baa6b976b964b9b7a9b4a9))).map Grid.toRows)
private def box5125_6_gram6_run0 : Option (Grid 12) := box5125_6_gram6_run0Rows.map Grid.ofRows
private theorem box5125_6_gram6_run0_eq : (box5125_6_gram4_right.bind (run row5125Orientation.signs 8 0x432043b942a9a4b8b4a692a642a6ba9642963296a486b3769376a27676a592a5a26596ba86ba65baa6b976b964b9b7a9b4a9)) = box5125_6_gram6_run0 := by decide +kernel

private def box5125_6_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_6_gram6_run0.bind (run row5125Orientation.signs 8 0x432043b942a9a4b8b4a692a642a6ba9642963296a486b3769376a27676a592a5a265))).map Grid.toRows)
private def box5125_6_gram6_run8 : Option (Grid 12) := box5125_6_gram6_run8Rows.map Grid.ofRows
private theorem box5125_6_gram6_run8_eq : (box5125_6_gram6_run0.bind (run row5125Orientation.signs 8 0x432043b942a9a4b8b4a692a642a6ba9642963296a486b3769376a27676a592a5a265)) = box5125_6_gram6_run8 := by decide +kernel

private def box5125_6_gram6_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_6_gram6_run8.bind (run row5125Orientation.signs 8 0x432043b942a9a4b8b4a692a642a6ba964296))).map Grid.toRows)
private def box5125_6_gram6_run16 : Option (Grid 12) := box5125_6_gram6_run16Rows.map Grid.ofRows
private theorem box5125_6_gram6_run16_eq : (box5125_6_gram6_run8.bind (run row5125Orientation.signs 8 0x432043b942a9a4b8b4a692a642a6ba964296)) = box5125_6_gram6_run16 := by decide +kernel

private def box5125_6_gram6_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_6_gram6_run16.bind (run row5125Orientation.signs 1 0x4320))).map Grid.toRows)
private def box5125_6_gram6_run24 : Option (Grid 12) := box5125_6_gram6_run24Rows.map Grid.ofRows
private theorem box5125_6_gram6_run24_eq : (box5125_6_gram6_run16.bind (run row5125Orientation.signs 1 0x4320)) = box5125_6_gram6_run24 := by decide +kernel

private theorem box5125_6_gram6_run : box5125_6_gram4_right.bind (run row5125Orientation.signs 25 0x432043b942a9a4b8b4a692a642a6ba9642963296a486b3769376a27676a592a5a26596ba86ba65baa6b976b964b9b7a9b4a9) = box5125_6_gram6_run24 :=
  run_from_eq row5125Orientation.signs 8 17 0x432043b942a9a4b8b4a692a642a6ba9642963296a486b3769376a27676a592a5a26596ba86ba65baa6b976b964b9b7a9b4a9 box5125_6_gram6_run0_eq (run_from_eq row5125Orientation.signs 8 9 0x432043b942a9a4b8b4a692a642a6ba9642963296a486b3769376a27676a592a5a265 box5125_6_gram6_run8_eq (run_from_eq row5125Orientation.signs 8 1 0x432043b942a9a4b8b4a692a642a6ba964296 box5125_6_gram6_run16_eq (box5125_6_gram6_run24_eq)))

def box5125_6_gram6 : Tree 12 := .close 25 0x432043b942a9a4b8b4a692a642a6ba9642963296a486b3769376a27676a592a5a26596ba86ba65baa6b976b964b9b7a9b4a9
private theorem box5125_6_gram6_checked : box5125_6_gram6.checkToFrom row5125Orientation.signs (fun _ => false) box5125_6_gram4_right = true :=
  Tree.checkToFrom_close_eq box5125_6_gram6_run (by decide +kernel)

def box5125_6_gram4 : Tree 12 := .split 2 0xa69776b9 10 11 (57628619504131) box5125_6_gram5 box5125_6_gram6
private theorem box5125_6_gram4_checked : box5125_6_gram4.checkToFrom row5125Orientation.signs (fun _ => false) box5125_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box5125_6_gram4_run box5125_6_gram4_left_eq box5125_6_gram4_right_eq box5125_6_gram5_checked box5125_6_gram6_checked

def box5125_6_gram2 : Tree 12 := .split 2 0xa4b9b7a5 6 9 (-159796477886777) box5125_6_gram3 box5125_6_gram4
private theorem box5125_6_gram2_checked : box5125_6_gram2.checkToFrom row5125Orientation.signs (fun _ => false) box5125_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box5125_6_gram2_run box5125_6_gram2_left_eq box5125_6_gram2_right_eq box5125_6_gram3_checked box5125_6_gram4_checked

private def box5125_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_6_gram1_right.bind (run row5125Orientation.signs 8 0x104343724072324140314320429574a954a9a4b854b7b7a9b4a9))).map Grid.toRows)
private def box5125_6_gram7_run0 : Option (Grid 12) := box5125_6_gram7_run0Rows.map Grid.ofRows
private theorem box5125_6_gram7_run0_eq : (box5125_6_gram1_right.bind (run row5125Orientation.signs 8 0x104343724072324140314320429574a954a9a4b854b7b7a9b4a9)) = box5125_6_gram7_run0 := by decide +kernel

private def box5125_6_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_6_gram7_run0.bind (run row5125Orientation.signs 5 0x10434372407232414031))).map Grid.toRows)
private def box5125_6_gram7_run8 : Option (Grid 12) := box5125_6_gram7_run8Rows.map Grid.ofRows
private theorem box5125_6_gram7_run8_eq : (box5125_6_gram7_run0.bind (run row5125Orientation.signs 5 0x10434372407232414031)) = box5125_6_gram7_run8 := by decide +kernel

private theorem box5125_6_gram7_run : box5125_6_gram1_right.bind (run row5125Orientation.signs 13 0x104343724072324140314320429574a954a9a4b854b7b7a9b4a9) = box5125_6_gram7_run8 :=
  run_from_eq row5125Orientation.signs 8 5 0x104343724072324140314320429574a954a9a4b854b7b7a9b4a9 box5125_6_gram7_run0_eq (box5125_6_gram7_run8_eq)

def box5125_6_gram7 : Tree 12 := .close 13 0x104343724072324140314320429574a954a9a4b854b7b7a9b4a9
private theorem box5125_6_gram7_checked : box5125_6_gram7.checkToFrom row5125Orientation.signs (fun _ => false) box5125_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box5125_6_gram7_run (by decide +kernel)

def box5125_6_gram1 : Tree 12 := .split 15 0x213042103210213032612130321032612130321064a9a695326121303210 10 11 (95193130922285) box5125_6_gram2 box5125_6_gram7
private theorem box5125_6_gram1_checked : box5125_6_gram1.checkToFrom row5125Orientation.signs (fun _ => false) box5125_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box5125_6_gram1_run box5125_6_gram1_left_eq box5125_6_gram1_right_eq box5125_6_gram2_checked box5125_6_gram7_checked

private def box5125_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_6_gram0_right.bind (run row5125Orientation.signs 8 0x6032421032107621213032612130321021303210326121303210326121303210326121303210))).map Grid.toRows)
private def box5125_6_gram8_run0 : Option (Grid 12) := box5125_6_gram8_run0Rows.map Grid.ofRows
private theorem box5125_6_gram8_run0_eq : (box5125_6_gram0_right.bind (run row5125Orientation.signs 8 0x6032421032107621213032612130321021303210326121303210326121303210326121303210)) = box5125_6_gram8_run0 := by decide +kernel

private def box5125_6_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_6_gram8_run0.bind (run row5125Orientation.signs 8 0x60324210321076212130326121303210213032103261))).map Grid.toRows)
private def box5125_6_gram8_run8 : Option (Grid 12) := box5125_6_gram8_run8Rows.map Grid.ofRows
private theorem box5125_6_gram8_run8_eq : (box5125_6_gram8_run0.bind (run row5125Orientation.signs 8 0x60324210321076212130326121303210213032103261)) = box5125_6_gram8_run8 := by decide +kernel

private def box5125_6_gram8_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_6_gram8_run8.bind (run row5125Orientation.signs 3 0x603242103210))).map Grid.toRows)
private def box5125_6_gram8_run16 : Option (Grid 12) := box5125_6_gram8_run16Rows.map Grid.ofRows
private theorem box5125_6_gram8_run16_eq : (box5125_6_gram8_run8.bind (run row5125Orientation.signs 3 0x603242103210)) = box5125_6_gram8_run16 := by decide +kernel

private theorem box5125_6_gram8_run : box5125_6_gram0_right.bind (run row5125Orientation.signs 19 0x6032421032107621213032612130321021303210326121303210326121303210326121303210) = box5125_6_gram8_run16 :=
  run_from_eq row5125Orientation.signs 8 11 0x6032421032107621213032612130321021303210326121303210326121303210326121303210 box5125_6_gram8_run0_eq (run_from_eq row5125Orientation.signs 8 3 0x60324210321076212130326121303210213032103261 box5125_6_gram8_run8_eq (box5125_6_gram8_run16_eq))

private def box5125_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_6_gram8_run16 0 0 10 11 (95193130922285) false).map Grid.toRows)
private def box5125_6_gram8_left : Option (Grid 12) := box5125_6_gram8_leftRows.map Grid.ofRows
private theorem box5125_6_gram8_left_eq : splitChild? row5125Orientation.signs box5125_6_gram8_run16 0 0 10 11 (95193130922285) false = box5125_6_gram8_left := by decide +kernel

private def box5125_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_6_gram8_run16 0 0 10 11 (95193130922285) true).map Grid.toRows)
private def box5125_6_gram8_right : Option (Grid 12) := box5125_6_gram8_rightRows.map Grid.ofRows
private theorem box5125_6_gram8_right_eq : splitChild? row5125Orientation.signs box5125_6_gram8_run16 0 0 10 11 (95193130922285) true = box5125_6_gram8_right := by decide +kernel

private def box5125_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_6_gram8_left.bind (run row5125Orientation.signs 1 0xb7a5))).map Grid.toRows)
private def box5125_6_gram9_run0 : Option (Grid 12) := box5125_6_gram9_run0Rows.map Grid.ofRows
private theorem box5125_6_gram9_run0_eq : (box5125_6_gram8_left.bind (run row5125Orientation.signs 1 0xb7a5)) = box5125_6_gram9_run0 := by decide +kernel

private theorem box5125_6_gram9_run : box5125_6_gram8_left.bind (run row5125Orientation.signs 1 0xb7a5) = box5125_6_gram9_run0 :=
  box5125_6_gram9_run0_eq

private def box5125_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_6_gram9_run0 0 0 6 9 (-66641564686245) false).map Grid.toRows)
private def box5125_6_gram9_left : Option (Grid 12) := box5125_6_gram9_leftRows.map Grid.ofRows
private theorem box5125_6_gram9_left_eq : splitChild? row5125Orientation.signs box5125_6_gram9_run0 0 0 6 9 (-66641564686245) false = box5125_6_gram9_left := by decide +kernel

private def box5125_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_6_gram9_run0 0 0 6 9 (-66641564686245) true).map Grid.toRows)
private def box5125_6_gram9_right : Option (Grid 12) := box5125_6_gram9_rightRows.map Grid.ofRows
private theorem box5125_6_gram9_right_eq : splitChild? row5125Orientation.signs box5125_6_gram9_run0 0 0 6 9 (-66641564686245) true = box5125_6_gram9_right := by decide +kernel

private def box5125_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_6_gram9_left.bind (run row5125Orientation.signs 2 0xa697a695))).map Grid.toRows)
private def box5125_6_gram10_run0 : Option (Grid 12) := box5125_6_gram10_run0Rows.map Grid.ofRows
private theorem box5125_6_gram10_run0_eq : (box5125_6_gram9_left.bind (run row5125Orientation.signs 2 0xa697a695)) = box5125_6_gram10_run0 := by decide +kernel

private theorem box5125_6_gram10_run : box5125_6_gram9_left.bind (run row5125Orientation.signs 2 0xa697a695) = box5125_6_gram10_run0 :=
  box5125_6_gram10_run0_eq

private def box5125_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_6_gram10_run0 0 0 10 11 (57628619504131) false).map Grid.toRows)
private def box5125_6_gram10_left : Option (Grid 12) := box5125_6_gram10_leftRows.map Grid.ofRows
private theorem box5125_6_gram10_left_eq : splitChild? row5125Orientation.signs box5125_6_gram10_run0 0 0 10 11 (57628619504131) false = box5125_6_gram10_left := by decide +kernel

private def box5125_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_6_gram10_run0 0 0 10 11 (57628619504131) true).map Grid.toRows)
private def box5125_6_gram10_right : Option (Grid 12) := box5125_6_gram10_rightRows.map Grid.ofRows
private theorem box5125_6_gram10_right_eq : splitChild? row5125Orientation.signs box5125_6_gram10_run0 0 0 10 11 (57628619504131) true = box5125_6_gram10_right := by decide +kernel

private def box5125_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_6_gram10_left.bind (run row5125Orientation.signs 8 0x41b9b1a9a1b691b661b5b165b19451949174716451646473b173a17374b964b965a9b48791a6a396b376937696baa6b976b9b7a9b5a9))).map Grid.toRows)
private def box5125_6_gram11_run0 : Option (Grid 12) := box5125_6_gram11_run0Rows.map Grid.ofRows
private theorem box5125_6_gram11_run0_eq : (box5125_6_gram10_left.bind (run row5125Orientation.signs 8 0x41b9b1a9a1b691b661b5b165b19451949174716451646473b173a17374b964b965a9b48791a6a396b376937696baa6b976b9b7a9b5a9)) = box5125_6_gram11_run0 := by decide +kernel

private def box5125_6_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_6_gram11_run0.bind (run row5125Orientation.signs 8 0x41b9b1a9a1b691b661b5b165b19451949174716451646473b173a17374b964b965a9b48791a6))).map Grid.toRows)
private def box5125_6_gram11_run8 : Option (Grid 12) := box5125_6_gram11_run8Rows.map Grid.ofRows
private theorem box5125_6_gram11_run8_eq : (box5125_6_gram11_run0.bind (run row5125Orientation.signs 8 0x41b9b1a9a1b691b661b5b165b19451949174716451646473b173a17374b964b965a9b48791a6)) = box5125_6_gram11_run8 := by decide +kernel

private def box5125_6_gram11_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_6_gram11_run8.bind (run row5125Orientation.signs 8 0x41b9b1a9a1b691b661b5b165b1945194917471645164))).map Grid.toRows)
private def box5125_6_gram11_run16 : Option (Grid 12) := box5125_6_gram11_run16Rows.map Grid.ofRows
private theorem box5125_6_gram11_run16_eq : (box5125_6_gram11_run8.bind (run row5125Orientation.signs 8 0x41b9b1a9a1b691b661b5b165b1945194917471645164)) = box5125_6_gram11_run16 := by decide +kernel

private def box5125_6_gram11_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_6_gram11_run16.bind (run row5125Orientation.signs 3 0x41b9b1a9a1b6))).map Grid.toRows)
private def box5125_6_gram11_run24 : Option (Grid 12) := box5125_6_gram11_run24Rows.map Grid.ofRows
private theorem box5125_6_gram11_run24_eq : (box5125_6_gram11_run16.bind (run row5125Orientation.signs 3 0x41b9b1a9a1b6)) = box5125_6_gram11_run24 := by decide +kernel

private theorem box5125_6_gram11_run : box5125_6_gram10_left.bind (run row5125Orientation.signs 27 0x41b9b1a9a1b691b661b5b165b19451949174716451646473b173a17374b964b965a9b48791a6a396b376937696baa6b976b9b7a9b5a9) = box5125_6_gram11_run24 :=
  run_from_eq row5125Orientation.signs 8 19 0x41b9b1a9a1b691b661b5b165b19451949174716451646473b173a17374b964b965a9b48791a6a396b376937696baa6b976b9b7a9b5a9 box5125_6_gram11_run0_eq (run_from_eq row5125Orientation.signs 8 11 0x41b9b1a9a1b691b661b5b165b19451949174716451646473b173a17374b964b965a9b48791a6 box5125_6_gram11_run8_eq (run_from_eq row5125Orientation.signs 8 3 0x41b9b1a9a1b691b661b5b165b1945194917471645164 box5125_6_gram11_run16_eq (box5125_6_gram11_run24_eq)))

def box5125_6_gram11 : Tree 12 := .close 27 0x41b9b1a9a1b691b661b5b165b19451949174716451646473b173a17374b964b965a9b48791a6a396b376937696baa6b976b9b7a9b5a9
private theorem box5125_6_gram11_checked : box5125_6_gram11.checkToFrom row5125Orientation.signs (fun _ => false) box5125_6_gram10_left = true :=
  Tree.checkToFrom_close_eq box5125_6_gram11_run (by decide +kernel)

private def box5125_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_6_gram10_right.bind (run row5125Orientation.signs 8 0x93b7b39693b7b39693b7b39693b7b39693b7b39693b7b365b39693b7b396987565a993b787ba85baa6b9b7a9b5a9b4a9))).map Grid.toRows)
private def box5125_6_gram12_run0 : Option (Grid 12) := box5125_6_gram12_run0Rows.map Grid.ofRows
private theorem box5125_6_gram12_run0_eq : (box5125_6_gram10_right.bind (run row5125Orientation.signs 8 0x93b7b39693b7b39693b7b39693b7b39693b7b39693b7b365b39693b7b396987565a993b787ba85baa6b9b7a9b5a9b4a9)) = box5125_6_gram12_run0 := by decide +kernel

private def box5125_6_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_6_gram12_run0.bind (run row5125Orientation.signs 8 0x93b7b39693b7b39693b7b39693b7b39693b7b39693b7b365b39693b7b3969875))).map Grid.toRows)
private def box5125_6_gram12_run8 : Option (Grid 12) := box5125_6_gram12_run8Rows.map Grid.ofRows
private theorem box5125_6_gram12_run8_eq : (box5125_6_gram12_run0.bind (run row5125Orientation.signs 8 0x93b7b39693b7b39693b7b39693b7b39693b7b39693b7b365b39693b7b3969875)) = box5125_6_gram12_run8 := by decide +kernel

private def box5125_6_gram12_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_6_gram12_run8.bind (run row5125Orientation.signs 8 0x93b7b39693b7b39693b7b39693b7b396))).map Grid.toRows)
private def box5125_6_gram12_run16 : Option (Grid 12) := box5125_6_gram12_run16Rows.map Grid.ofRows
private theorem box5125_6_gram12_run16_eq : (box5125_6_gram12_run8.bind (run row5125Orientation.signs 8 0x93b7b39693b7b39693b7b39693b7b396)) = box5125_6_gram12_run16 := by decide +kernel

private theorem box5125_6_gram12_run : box5125_6_gram10_right.bind (run row5125Orientation.signs 24 0x93b7b39693b7b39693b7b39693b7b39693b7b39693b7b365b39693b7b396987565a993b787ba85baa6b9b7a9b5a9b4a9) = box5125_6_gram12_run16 :=
  run_from_eq row5125Orientation.signs 8 16 0x93b7b39693b7b39693b7b39693b7b39693b7b39693b7b365b39693b7b396987565a993b787ba85baa6b9b7a9b5a9b4a9 box5125_6_gram12_run0_eq (run_from_eq row5125Orientation.signs 8 8 0x93b7b39693b7b39693b7b39693b7b39693b7b39693b7b365b39693b7b3969875 box5125_6_gram12_run8_eq (box5125_6_gram12_run16_eq))

private def box5125_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_6_gram12_run16 0 0 6 9 (-89930292986378) false).map Grid.toRows)
private def box5125_6_gram12_left : Option (Grid 12) := box5125_6_gram12_leftRows.map Grid.ofRows
private theorem box5125_6_gram12_left_eq : splitChild? row5125Orientation.signs box5125_6_gram12_run16 0 0 6 9 (-89930292986378) false = box5125_6_gram12_left := by decide +kernel

private def box5125_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_6_gram12_run16 0 0 6 9 (-89930292986378) true).map Grid.toRows)
private def box5125_6_gram12_right : Option (Grid 12) := box5125_6_gram12_rightRows.map Grid.ofRows
private theorem box5125_6_gram12_right_eq : splitChild? row5125Orientation.signs box5125_6_gram12_run16 0 0 6 9 (-89930292986378) true = box5125_6_gram12_right := by decide +kernel

private def box5125_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_6_gram12_left.bind (run row5125Orientation.signs 8 0x6430431043b9b39660434072603232414031432143b993a7b396a396429692a5a2657063a6b976b964b976a965a993b7b396a695))).map Grid.toRows)
private def box5125_6_gram13_run0 : Option (Grid 12) := box5125_6_gram13_run0Rows.map Grid.ofRows
private theorem box5125_6_gram13_run0_eq : (box5125_6_gram12_left.bind (run row5125Orientation.signs 8 0x6430431043b9b39660434072603232414031432143b993a7b396a396429692a5a2657063a6b976b964b976a965a993b7b396a695)) = box5125_6_gram13_run0 := by decide +kernel

private def box5125_6_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_6_gram13_run0.bind (run row5125Orientation.signs 8 0x6430431043b9b39660434072603232414031432143b993a7b396a396429692a5a2657063))).map Grid.toRows)
private def box5125_6_gram13_run8 : Option (Grid 12) := box5125_6_gram13_run8Rows.map Grid.ofRows
private theorem box5125_6_gram13_run8_eq : (box5125_6_gram13_run0.bind (run row5125Orientation.signs 8 0x6430431043b9b39660434072603232414031432143b993a7b396a396429692a5a2657063)) = box5125_6_gram13_run8 := by decide +kernel

private def box5125_6_gram13_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_6_gram13_run8.bind (run row5125Orientation.signs 8 0x6430431043b9b396604340726032324140314321))).map Grid.toRows)
private def box5125_6_gram13_run16 : Option (Grid 12) := box5125_6_gram13_run16Rows.map Grid.ofRows
private theorem box5125_6_gram13_run16_eq : (box5125_6_gram13_run8.bind (run row5125Orientation.signs 8 0x6430431043b9b396604340726032324140314321)) = box5125_6_gram13_run16 := by decide +kernel

private def box5125_6_gram13_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_6_gram13_run16.bind (run row5125Orientation.signs 2 0x64304310))).map Grid.toRows)
private def box5125_6_gram13_run24 : Option (Grid 12) := box5125_6_gram13_run24Rows.map Grid.ofRows
private theorem box5125_6_gram13_run24_eq : (box5125_6_gram13_run16.bind (run row5125Orientation.signs 2 0x64304310)) = box5125_6_gram13_run24 := by decide +kernel

private theorem box5125_6_gram13_run : box5125_6_gram12_left.bind (run row5125Orientation.signs 26 0x6430431043b9b39660434072603232414031432143b993a7b396a396429692a5a2657063a6b976b964b976a965a993b7b396a695) = box5125_6_gram13_run24 :=
  run_from_eq row5125Orientation.signs 8 18 0x6430431043b9b39660434072603232414031432143b993a7b396a396429692a5a2657063a6b976b964b976a965a993b7b396a695 box5125_6_gram13_run0_eq (run_from_eq row5125Orientation.signs 8 10 0x6430431043b9b39660434072603232414031432143b993a7b396a396429692a5a2657063 box5125_6_gram13_run8_eq (run_from_eq row5125Orientation.signs 8 2 0x6430431043b9b396604340726032324140314321 box5125_6_gram13_run16_eq (box5125_6_gram13_run24_eq)))

def box5125_6_gram13 : Tree 12 := .close 26 0x6430431043b9b39660434072603232414031432143b993a7b396a396429692a5a2657063a6b976b964b976a965a993b7b396a695
private theorem box5125_6_gram13_checked : box5125_6_gram13.checkToFrom row5125Orientation.signs (fun _ => false) box5125_6_gram12_left = true :=
  Tree.checkToFrom_close_eq box5125_6_gram13_run (by decide +kernel)

private def box5125_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_6_gram12_right.bind (run row5125Orientation.signs 5 0xb39693a7a39693a7a396))).map Grid.toRows)
private def box5125_6_gram14_run0 : Option (Grid 12) := box5125_6_gram14_run0Rows.map Grid.ofRows
private theorem box5125_6_gram14_run0_eq : (box5125_6_gram12_right.bind (run row5125Orientation.signs 5 0xb39693a7a39693a7a396)) = box5125_6_gram14_run0 := by decide +kernel

private theorem box5125_6_gram14_run : box5125_6_gram12_right.bind (run row5125Orientation.signs 5 0xb39693a7a39693a7a396) = box5125_6_gram14_run0 :=
  box5125_6_gram14_run0_eq

private def box5125_6_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_6_gram14_run0 0 0 10 11 (76410875213208) false).map Grid.toRows)
private def box5125_6_gram14_left : Option (Grid 12) := box5125_6_gram14_leftRows.map Grid.ofRows
private theorem box5125_6_gram14_left_eq : splitChild? row5125Orientation.signs box5125_6_gram14_run0 0 0 10 11 (76410875213208) false = box5125_6_gram14_left := by decide +kernel

private def box5125_6_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_6_gram14_run0 0 0 10 11 (76410875213208) true).map Grid.toRows)
private def box5125_6_gram14_right : Option (Grid 12) := box5125_6_gram14_rightRows.map Grid.ofRows
private theorem box5125_6_gram14_right_eq : splitChild? row5125Orientation.signs box5125_6_gram14_run0 0 0 10 11 (76410875213208) true = box5125_6_gram14_right := by decide +kernel

private def box5125_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_6_gram14_left.bind (run row5125Orientation.signs 8 0x8074807280628271403174b943b9b4a9a4b893a7b487b396a39687b582a5a26580949063706386ba85baa6b976b9b7a9b5a993a7a3b582b5b253))).map Grid.toRows)
private def box5125_6_gram15_run0 : Option (Grid 12) := box5125_6_gram15_run0Rows.map Grid.ofRows
private theorem box5125_6_gram15_run0_eq : (box5125_6_gram14_left.bind (run row5125Orientation.signs 8 0x8074807280628271403174b943b9b4a9a4b893a7b487b396a39687b582a5a26580949063706386ba85baa6b976b9b7a9b5a993a7a3b582b5b253)) = box5125_6_gram15_run0 := by decide +kernel

private def box5125_6_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_6_gram15_run0.bind (run row5125Orientation.signs 8 0x8074807280628271403174b943b9b4a9a4b893a7b487b396a39687b582a5a26580949063706386ba85ba))).map Grid.toRows)
private def box5125_6_gram15_run8 : Option (Grid 12) := box5125_6_gram15_run8Rows.map Grid.ofRows
private theorem box5125_6_gram15_run8_eq : (box5125_6_gram15_run0.bind (run row5125Orientation.signs 8 0x8074807280628271403174b943b9b4a9a4b893a7b487b396a39687b582a5a26580949063706386ba85ba)) = box5125_6_gram15_run8 := by decide +kernel

private def box5125_6_gram15_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_6_gram15_run8.bind (run row5125Orientation.signs 8 0x8074807280628271403174b943b9b4a9a4b893a7b487b396a396))).map Grid.toRows)
private def box5125_6_gram15_run16 : Option (Grid 12) := box5125_6_gram15_run16Rows.map Grid.ofRows
private theorem box5125_6_gram15_run16_eq : (box5125_6_gram15_run8.bind (run row5125Orientation.signs 8 0x8074807280628271403174b943b9b4a9a4b893a7b487b396a396)) = box5125_6_gram15_run16 := by decide +kernel

private def box5125_6_gram15_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_6_gram15_run16.bind (run row5125Orientation.signs 5 0x80748072806282714031))).map Grid.toRows)
private def box5125_6_gram15_run24 : Option (Grid 12) := box5125_6_gram15_run24Rows.map Grid.ofRows
private theorem box5125_6_gram15_run24_eq : (box5125_6_gram15_run16.bind (run row5125Orientation.signs 5 0x80748072806282714031)) = box5125_6_gram15_run24 := by decide +kernel

private theorem box5125_6_gram15_run : box5125_6_gram14_left.bind (run row5125Orientation.signs 29 0x8074807280628271403174b943b9b4a9a4b893a7b487b396a39687b582a5a26580949063706386ba85baa6b976b9b7a9b5a993a7a3b582b5b253) = box5125_6_gram15_run24 :=
  run_from_eq row5125Orientation.signs 8 21 0x8074807280628271403174b943b9b4a9a4b893a7b487b396a39687b582a5a26580949063706386ba85baa6b976b9b7a9b5a993a7a3b582b5b253 box5125_6_gram15_run0_eq (run_from_eq row5125Orientation.signs 8 13 0x8074807280628271403174b943b9b4a9a4b893a7b487b396a39687b582a5a26580949063706386ba85ba box5125_6_gram15_run8_eq (run_from_eq row5125Orientation.signs 8 5 0x8074807280628271403174b943b9b4a9a4b893a7b487b396a396 box5125_6_gram15_run16_eq (box5125_6_gram15_run24_eq)))

def box5125_6_gram15 : Tree 12 := .close 29 0x8074807280628271403174b943b9b4a9a4b893a7b487b396a39687b582a5a26580949063706386ba85baa6b976b9b7a9b5a993a7a3b582b5b253
private theorem box5125_6_gram15_checked : box5125_6_gram15.checkToFrom row5125Orientation.signs (fun _ => false) box5125_6_gram14_left = true :=
  Tree.checkToFrom_close_eq box5125_6_gram15_run (by decide +kernel)

private def box5125_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_6_gram14_right.bind (run row5125Orientation.signs 8 0x6430431043b9b4a964a9a4b893b740b7b076b0724031a6b976b964b943b9b7a9b4a9a4b893a7a396b063b253))).map Grid.toRows)
private def box5125_6_gram16_run0 : Option (Grid 12) := box5125_6_gram16_run0Rows.map Grid.ofRows
private theorem box5125_6_gram16_run0_eq : (box5125_6_gram14_right.bind (run row5125Orientation.signs 8 0x6430431043b9b4a964a9a4b893b740b7b076b0724031a6b976b964b943b9b7a9b4a9a4b893a7a396b063b253)) = box5125_6_gram16_run0 := by decide +kernel

private def box5125_6_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_6_gram16_run0.bind (run row5125Orientation.signs 8 0x6430431043b9b4a964a9a4b893b740b7b076b0724031a6b976b964b9))).map Grid.toRows)
private def box5125_6_gram16_run8 : Option (Grid 12) := box5125_6_gram16_run8Rows.map Grid.ofRows
private theorem box5125_6_gram16_run8_eq : (box5125_6_gram16_run0.bind (run row5125Orientation.signs 8 0x6430431043b9b4a964a9a4b893b740b7b076b0724031a6b976b964b9)) = box5125_6_gram16_run8 := by decide +kernel

private def box5125_6_gram16_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_6_gram16_run8.bind (run row5125Orientation.signs 6 0x6430431043b9b4a964a9a4b8))).map Grid.toRows)
private def box5125_6_gram16_run16 : Option (Grid 12) := box5125_6_gram16_run16Rows.map Grid.ofRows
private theorem box5125_6_gram16_run16_eq : (box5125_6_gram16_run8.bind (run row5125Orientation.signs 6 0x6430431043b9b4a964a9a4b8)) = box5125_6_gram16_run16 := by decide +kernel

private theorem box5125_6_gram16_run : box5125_6_gram14_right.bind (run row5125Orientation.signs 22 0x6430431043b9b4a964a9a4b893b740b7b076b0724031a6b976b964b943b9b7a9b4a9a4b893a7a396b063b253) = box5125_6_gram16_run16 :=
  run_from_eq row5125Orientation.signs 8 14 0x6430431043b9b4a964a9a4b893b740b7b076b0724031a6b976b964b943b9b7a9b4a9a4b893a7a396b063b253 box5125_6_gram16_run0_eq (run_from_eq row5125Orientation.signs 8 6 0x6430431043b9b4a964a9a4b893b740b7b076b0724031a6b976b964b9 box5125_6_gram16_run8_eq (box5125_6_gram16_run16_eq))

def box5125_6_gram16 : Tree 12 := .close 22 0x6430431043b9b4a964a9a4b893b740b7b076b0724031a6b976b964b943b9b7a9b4a9a4b893a7a396b063b253
private theorem box5125_6_gram16_checked : box5125_6_gram16.checkToFrom row5125Orientation.signs (fun _ => false) box5125_6_gram14_right = true :=
  Tree.checkToFrom_close_eq box5125_6_gram16_run (by decide +kernel)

def box5125_6_gram14 : Tree 12 := .split 5 0xb39693a7a39693a7a396 10 11 (76410875213208) box5125_6_gram15 box5125_6_gram16
private theorem box5125_6_gram14_checked : box5125_6_gram14.checkToFrom row5125Orientation.signs (fun _ => false) box5125_6_gram12_right = true :=
  Tree.checkToFrom_split_eq box5125_6_gram14_run box5125_6_gram14_left_eq box5125_6_gram14_right_eq box5125_6_gram15_checked box5125_6_gram16_checked

def box5125_6_gram12 : Tree 12 := .split 24 0x93b7b39693b7b39693b7b39693b7b39693b7b39693b7b365b39693b7b396987565a993b787ba85baa6b9b7a9b5a9b4a9 6 9 (-89930292986378) box5125_6_gram13 box5125_6_gram14
private theorem box5125_6_gram12_checked : box5125_6_gram12.checkToFrom row5125Orientation.signs (fun _ => false) box5125_6_gram10_right = true :=
  Tree.checkToFrom_split_eq box5125_6_gram12_run box5125_6_gram12_left_eq box5125_6_gram12_right_eq box5125_6_gram13_checked box5125_6_gram14_checked

def box5125_6_gram10 : Tree 12 := .split 2 0xa697a695 10 11 (57628619504131) box5125_6_gram11 box5125_6_gram12
private theorem box5125_6_gram10_checked : box5125_6_gram10.checkToFrom row5125Orientation.signs (fun _ => false) box5125_6_gram9_left = true :=
  Tree.checkToFrom_split_eq box5125_6_gram10_run box5125_6_gram10_left_eq box5125_6_gram10_right_eq box5125_6_gram11_checked box5125_6_gram12_checked

private def box5125_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_6_gram9_right.bind (run row5125Orientation.signs 4 0xa196a6b9a6979163))).map Grid.toRows)
private def box5125_6_gram17_run0 : Option (Grid 12) := box5125_6_gram17_run0Rows.map Grid.ofRows
private theorem box5125_6_gram17_run0_eq : (box5125_6_gram9_right.bind (run row5125Orientation.signs 4 0xa196a6b9a6979163)) = box5125_6_gram17_run0 := by decide +kernel

private theorem box5125_6_gram17_run : box5125_6_gram9_right.bind (run row5125Orientation.signs 4 0xa196a6b9a6979163) = box5125_6_gram17_run0 :=
  box5125_6_gram17_run0_eq

private def box5125_6_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_6_gram17_run0 0 0 10 11 (57628619504131) false).map Grid.toRows)
private def box5125_6_gram17_left : Option (Grid 12) := box5125_6_gram17_leftRows.map Grid.ofRows
private theorem box5125_6_gram17_left_eq : splitChild? row5125Orientation.signs box5125_6_gram17_run0 0 0 10 11 (57628619504131) false = box5125_6_gram17_left := by decide +kernel

private def box5125_6_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_6_gram17_run0 0 0 10 11 (57628619504131) true).map Grid.toRows)
private def box5125_6_gram17_right : Option (Grid 12) := box5125_6_gram17_rightRows.map Grid.ofRows
private theorem box5125_6_gram17_right_eq : splitChild? row5125Orientation.signs box5125_6_gram17_run0 0 0 10 11 (57628619504131) true = box5125_6_gram17_right := by decide +kernel

private def box5125_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_6_gram17_left.bind (run row5125Orientation.signs 8 0x54a9a487a4b974b9b48787bab7a9b5a9))).map Grid.toRows)
private def box5125_6_gram18_run0 : Option (Grid 12) := box5125_6_gram18_run0Rows.map Grid.ofRows
private theorem box5125_6_gram18_run0_eq : (box5125_6_gram17_left.bind (run row5125Orientation.signs 8 0x54a9a487a4b974b9b48787bab7a9b5a9)) = box5125_6_gram18_run0 := by decide +kernel

private theorem box5125_6_gram18_run : box5125_6_gram17_left.bind (run row5125Orientation.signs 8 0x54a9a487a4b974b9b48787bab7a9b5a9) = box5125_6_gram18_run0 :=
  box5125_6_gram18_run0_eq

private def box5125_6_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_6_gram18_run0 0 0 6 9 (-43352836386112) false).map Grid.toRows)
private def box5125_6_gram18_left : Option (Grid 12) := box5125_6_gram18_leftRows.map Grid.ofRows
private theorem box5125_6_gram18_left_eq : splitChild? row5125Orientation.signs box5125_6_gram18_run0 0 0 6 9 (-43352836386112) false = box5125_6_gram18_left := by decide +kernel

private def box5125_6_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_6_gram18_run0 0 0 6 9 (-43352836386112) true).map Grid.toRows)
private def box5125_6_gram18_right : Option (Grid 12) := box5125_6_gram18_rightRows.map Grid.ofRows
private theorem box5125_6_gram18_right_eq : splitChild? row5125Orientation.signs box5125_6_gram18_run0 0 0 6 9 (-43352836386112) true = box5125_6_gram18_right := by decide +kernel

private def box5125_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_6_gram18_left.bind (run row5125Orientation.signs 8 0xb165b19451949164915451b25461b261652151baa1b651b6b1a691a6b165b132b261b1a9b396b265b1945194a69365a993a791a6a3966473a6b976b964b993b7))).map Grid.toRows)
private def box5125_6_gram19_run0 : Option (Grid 12) := box5125_6_gram19_run0Rows.map Grid.ofRows
private theorem box5125_6_gram19_run0_eq : (box5125_6_gram18_left.bind (run row5125Orientation.signs 8 0xb165b19451949164915451b25461b261652151baa1b651b6b1a691a6b165b132b261b1a9b396b265b1945194a69365a993a791a6a3966473a6b976b964b993b7)) = box5125_6_gram19_run0 := by decide +kernel

private def box5125_6_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_6_gram19_run0.bind (run row5125Orientation.signs 8 0xb165b19451949164915451b25461b261652151baa1b651b6b1a691a6b165b132b261b1a9b396b265b1945194a69365a9))).map Grid.toRows)
private def box5125_6_gram19_run8 : Option (Grid 12) := box5125_6_gram19_run8Rows.map Grid.ofRows
private theorem box5125_6_gram19_run8_eq : (box5125_6_gram19_run0.bind (run row5125Orientation.signs 8 0xb165b19451949164915451b25461b261652151baa1b651b6b1a691a6b165b132b261b1a9b396b265b1945194a69365a9)) = box5125_6_gram19_run8 := by decide +kernel

private def box5125_6_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_6_gram19_run8.bind (run row5125Orientation.signs 8 0xb165b19451949164915451b25461b261652151baa1b651b6b1a691a6b165b132))).map Grid.toRows)
private def box5125_6_gram19_run16 : Option (Grid 12) := box5125_6_gram19_run16Rows.map Grid.ofRows
private theorem box5125_6_gram19_run16_eq : (box5125_6_gram19_run8.bind (run row5125Orientation.signs 8 0xb165b19451949164915451b25461b261652151baa1b651b6b1a691a6b165b132)) = box5125_6_gram19_run16 := by decide +kernel

private def box5125_6_gram19_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_6_gram19_run16.bind (run row5125Orientation.signs 8 0xb165b19451949164915451b25461b261))).map Grid.toRows)
private def box5125_6_gram19_run24 : Option (Grid 12) := box5125_6_gram19_run24Rows.map Grid.ofRows
private theorem box5125_6_gram19_run24_eq : (box5125_6_gram19_run16.bind (run row5125Orientation.signs 8 0xb165b19451949164915451b25461b261)) = box5125_6_gram19_run24 := by decide +kernel

private theorem box5125_6_gram19_run : box5125_6_gram18_left.bind (run row5125Orientation.signs 32 0xb165b19451949164915451b25461b261652151baa1b651b6b1a691a6b165b132b261b1a9b396b265b1945194a69365a993a791a6a3966473a6b976b964b993b7) = box5125_6_gram19_run24 :=
  run_from_eq row5125Orientation.signs 8 24 0xb165b19451949164915451b25461b261652151baa1b651b6b1a691a6b165b132b261b1a9b396b265b1945194a69365a993a791a6a3966473a6b976b964b993b7 box5125_6_gram19_run0_eq (run_from_eq row5125Orientation.signs 8 16 0xb165b19451949164915451b25461b261652151baa1b651b6b1a691a6b165b132b261b1a9b396b265b1945194a69365a9 box5125_6_gram19_run8_eq (run_from_eq row5125Orientation.signs 8 8 0xb165b19451949164915451b25461b261652151baa1b651b6b1a691a6b165b132 box5125_6_gram19_run16_eq (box5125_6_gram19_run24_eq)))

def box5125_6_gram19 : Tree 12 := .close 32 0xb165b19451949164915451b25461b261652151baa1b651b6b1a691a6b165b132b261b1a9b396b265b1945194a69365a993a791a6a3966473a6b976b964b993b7
private theorem box5125_6_gram19_checked : box5125_6_gram19.checkToFrom row5125Orientation.signs (fun _ => false) box5125_6_gram18_left = true :=
  Tree.checkToFrom_close_eq box5125_6_gram19_run (by decide +kernel)

private def box5125_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_6_gram18_right.bind (run row5125Orientation.signs 8 0x31505130531051a75074715371434072a1625162506240314321421042ba65a9b2a6a295429561735163714392614031a6b976b965b9a697a29791639261))).map Grid.toRows)
private def box5125_6_gram20_run0 : Option (Grid 12) := box5125_6_gram20_run0Rows.map Grid.ofRows
private theorem box5125_6_gram20_run0_eq : (box5125_6_gram18_right.bind (run row5125Orientation.signs 8 0x31505130531051a75074715371434072a1625162506240314321421042ba65a9b2a6a295429561735163714392614031a6b976b965b9a697a29791639261)) = box5125_6_gram20_run0 := by decide +kernel

private def box5125_6_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_6_gram20_run0.bind (run row5125Orientation.signs 8 0x31505130531051a75074715371434072a1625162506240314321421042ba65a9b2a6a29542956173516371439261))).map Grid.toRows)
private def box5125_6_gram20_run8 : Option (Grid 12) := box5125_6_gram20_run8Rows.map Grid.ofRows
private theorem box5125_6_gram20_run8_eq : (box5125_6_gram20_run0.bind (run row5125Orientation.signs 8 0x31505130531051a75074715371434072a1625162506240314321421042ba65a9b2a6a29542956173516371439261)) = box5125_6_gram20_run8 := by decide +kernel

private def box5125_6_gram20_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_6_gram20_run8.bind (run row5125Orientation.signs 8 0x31505130531051a75074715371434072a1625162506240314321421042ba))).map Grid.toRows)
private def box5125_6_gram20_run16 : Option (Grid 12) := box5125_6_gram20_run16Rows.map Grid.ofRows
private theorem box5125_6_gram20_run16_eq : (box5125_6_gram20_run8.bind (run row5125Orientation.signs 8 0x31505130531051a75074715371434072a1625162506240314321421042ba)) = box5125_6_gram20_run16 := by decide +kernel

private def box5125_6_gram20_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_6_gram20_run16.bind (run row5125Orientation.signs 7 0x31505130531051a7507471537143))).map Grid.toRows)
private def box5125_6_gram20_run24 : Option (Grid 12) := box5125_6_gram20_run24Rows.map Grid.ofRows
private theorem box5125_6_gram20_run24_eq : (box5125_6_gram20_run16.bind (run row5125Orientation.signs 7 0x31505130531051a7507471537143)) = box5125_6_gram20_run24 := by decide +kernel

private theorem box5125_6_gram20_run : box5125_6_gram18_right.bind (run row5125Orientation.signs 31 0x31505130531051a75074715371434072a1625162506240314321421042ba65a9b2a6a295429561735163714392614031a6b976b965b9a697a29791639261) = box5125_6_gram20_run24 :=
  run_from_eq row5125Orientation.signs 8 23 0x31505130531051a75074715371434072a1625162506240314321421042ba65a9b2a6a295429561735163714392614031a6b976b965b9a697a29791639261 box5125_6_gram20_run0_eq (run_from_eq row5125Orientation.signs 8 15 0x31505130531051a75074715371434072a1625162506240314321421042ba65a9b2a6a29542956173516371439261 box5125_6_gram20_run8_eq (run_from_eq row5125Orientation.signs 8 7 0x31505130531051a75074715371434072a1625162506240314321421042ba box5125_6_gram20_run16_eq (box5125_6_gram20_run24_eq)))

def box5125_6_gram20 : Tree 12 := .close 31 0x31505130531051a75074715371434072a1625162506240314321421042ba65a9b2a6a295429561735163714392614031a6b976b965b9a697a29791639261
private theorem box5125_6_gram20_checked : box5125_6_gram20.checkToFrom row5125Orientation.signs (fun _ => false) box5125_6_gram18_right = true :=
  Tree.checkToFrom_close_eq box5125_6_gram20_run (by decide +kernel)

def box5125_6_gram18 : Tree 12 := .split 8 0x54a9a487a4b974b9b48787bab7a9b5a9 6 9 (-43352836386112) box5125_6_gram19 box5125_6_gram20
private theorem box5125_6_gram18_checked : box5125_6_gram18.checkToFrom row5125Orientation.signs (fun _ => false) box5125_6_gram17_left = true :=
  Tree.checkToFrom_split_eq box5125_6_gram18_run box5125_6_gram18_left_eq box5125_6_gram18_right_eq box5125_6_gram19_checked box5125_6_gram20_checked

private def box5125_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_6_gram17_right.bind (run row5125Orientation.signs 8 0x81653261804164314031652186b59875516371434371652165a951a787b582b5716385baa6b976b9b7a9b5a9b4a9b1a9))).map Grid.toRows)
private def box5125_6_gram21_run0 : Option (Grid 12) := box5125_6_gram21_run0Rows.map Grid.ofRows
private theorem box5125_6_gram21_run0_eq : (box5125_6_gram17_right.bind (run row5125Orientation.signs 8 0x81653261804164314031652186b59875516371434371652165a951a787b582b5716385baa6b976b9b7a9b5a9b4a9b1a9)) = box5125_6_gram21_run0 := by decide +kernel

private def box5125_6_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_6_gram21_run0.bind (run row5125Orientation.signs 8 0x81653261804164314031652186b59875516371434371652165a951a787b582b5))).map Grid.toRows)
private def box5125_6_gram21_run8 : Option (Grid 12) := box5125_6_gram21_run8Rows.map Grid.ofRows
private theorem box5125_6_gram21_run8_eq : (box5125_6_gram21_run0.bind (run row5125Orientation.signs 8 0x81653261804164314031652186b59875516371434371652165a951a787b582b5)) = box5125_6_gram21_run8 := by decide +kernel

private def box5125_6_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_6_gram21_run8.bind (run row5125Orientation.signs 8 0x81653261804164314031652186b59875))).map Grid.toRows)
private def box5125_6_gram21_run16 : Option (Grid 12) := box5125_6_gram21_run16Rows.map Grid.ofRows
private theorem box5125_6_gram21_run16_eq : (box5125_6_gram21_run8.bind (run row5125Orientation.signs 8 0x81653261804164314031652186b59875)) = box5125_6_gram21_run16 := by decide +kernel

private theorem box5125_6_gram21_run : box5125_6_gram17_right.bind (run row5125Orientation.signs 24 0x81653261804164314031652186b59875516371434371652165a951a787b582b5716385baa6b976b9b7a9b5a9b4a9b1a9) = box5125_6_gram21_run16 :=
  run_from_eq row5125Orientation.signs 8 16 0x81653261804164314031652186b59875516371434371652165a951a787b582b5716385baa6b976b9b7a9b5a9b4a9b1a9 box5125_6_gram21_run0_eq (run_from_eq row5125Orientation.signs 8 8 0x81653261804164314031652186b59875516371434371652165a951a787b582b5 box5125_6_gram21_run8_eq (box5125_6_gram21_run16_eq))

private def box5125_6_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_6_gram21_run16 0 0 6 9 (-43352836386112) false).map Grid.toRows)
private def box5125_6_gram21_left : Option (Grid 12) := box5125_6_gram21_leftRows.map Grid.ofRows
private theorem box5125_6_gram21_left_eq : splitChild? row5125Orientation.signs box5125_6_gram21_run16 0 0 6 9 (-43352836386112) false = box5125_6_gram21_left := by decide +kernel

private def box5125_6_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_6_gram21_run16 0 0 6 9 (-43352836386112) true).map Grid.toRows)
private def box5125_6_gram21_right : Option (Grid 12) := box5125_6_gram21_rightRows.map Grid.ofRows
private theorem box5125_6_gram21_right_eq : splitChild? row5125Orientation.signs box5125_6_gram21_run16 0 0 6 9 (-43352836386112) true = box5125_6_gram21_right := by decide +kernel

private def box5125_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_6_gram21_left.bind (run row5125Orientation.signs 8 0x9261a196b184918481b5b18481b5516364b965a9a697b376b176b1847621))).map Grid.toRows)
private def box5125_6_gram22_run0 : Option (Grid 12) := box5125_6_gram22_run0Rows.map Grid.ofRows
private theorem box5125_6_gram22_run0_eq : (box5125_6_gram21_left.bind (run row5125Orientation.signs 8 0x9261a196b184918481b5b18481b5516364b965a9a697b376b176b1847621)) = box5125_6_gram22_run0 := by decide +kernel

private def box5125_6_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_6_gram22_run0.bind (run row5125Orientation.signs 7 0x9261a196b184918481b5b18481b5))).map Grid.toRows)
private def box5125_6_gram22_run8 : Option (Grid 12) := box5125_6_gram22_run8Rows.map Grid.ofRows
private theorem box5125_6_gram22_run8_eq : (box5125_6_gram22_run0.bind (run row5125Orientation.signs 7 0x9261a196b184918481b5b18481b5)) = box5125_6_gram22_run8 := by decide +kernel

private theorem box5125_6_gram22_run : box5125_6_gram21_left.bind (run row5125Orientation.signs 15 0x9261a196b184918481b5b18481b5516364b965a9a697b376b176b1847621) = box5125_6_gram22_run8 :=
  run_from_eq row5125Orientation.signs 8 7 0x9261a196b184918481b5b18481b5516364b965a9a697b376b176b1847621 box5125_6_gram22_run0_eq (box5125_6_gram22_run8_eq)

private def box5125_6_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_6_gram22_run8 0 0 10 11 (76410875213208) false).map Grid.toRows)
private def box5125_6_gram22_left : Option (Grid 12) := box5125_6_gram22_leftRows.map Grid.ofRows
private theorem box5125_6_gram22_left_eq : splitChild? row5125Orientation.signs box5125_6_gram22_run8 0 0 10 11 (76410875213208) false = box5125_6_gram22_left := by decide +kernel

private def box5125_6_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_6_gram22_run8 0 0 10 11 (76410875213208) true).map Grid.toRows)
private def box5125_6_gram22_right : Option (Grid 12) := box5125_6_gram22_rightRows.map Grid.ofRows
private theorem box5125_6_gram22_right_eq : splitChild? row5125Orientation.signs box5125_6_gram22_run8 0 0 10 11 (76410875213208) true = box5125_6_gram22_right := by decide +kernel

private def box5125_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_6_gram22_left.bind (run row5125Orientation.signs 8 0x806580949063605350626052652198ba65a993b75187508787b586b581b59875b36580628271652187ba86ba85ba51baa6b9b7a9b5a9))).map Grid.toRows)
private def box5125_6_gram23_run0 : Option (Grid 12) := box5125_6_gram23_run0Rows.map Grid.ofRows
private theorem box5125_6_gram23_run0_eq : (box5125_6_gram22_left.bind (run row5125Orientation.signs 8 0x806580949063605350626052652198ba65a993b75187508787b586b581b59875b36580628271652187ba86ba85ba51baa6b9b7a9b5a9)) = box5125_6_gram23_run0 := by decide +kernel

private def box5125_6_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_6_gram23_run0.bind (run row5125Orientation.signs 8 0x806580949063605350626052652198ba65a993b75187508787b586b581b59875b36580628271))).map Grid.toRows)
private def box5125_6_gram23_run8 : Option (Grid 12) := box5125_6_gram23_run8Rows.map Grid.ofRows
private theorem box5125_6_gram23_run8_eq : (box5125_6_gram23_run0.bind (run row5125Orientation.signs 8 0x806580949063605350626052652198ba65a993b75187508787b586b581b59875b36580628271)) = box5125_6_gram23_run8 := by decide +kernel

private def box5125_6_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_6_gram23_run8.bind (run row5125Orientation.signs 8 0x806580949063605350626052652198ba65a993b75187))).map Grid.toRows)
private def box5125_6_gram23_run16 : Option (Grid 12) := box5125_6_gram23_run16Rows.map Grid.ofRows
private theorem box5125_6_gram23_run16_eq : (box5125_6_gram23_run8.bind (run row5125Orientation.signs 8 0x806580949063605350626052652198ba65a993b75187)) = box5125_6_gram23_run16 := by decide +kernel

private def box5125_6_gram23_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_6_gram23_run16.bind (run row5125Orientation.signs 3 0x806580949063))).map Grid.toRows)
private def box5125_6_gram23_run24 : Option (Grid 12) := box5125_6_gram23_run24Rows.map Grid.ofRows
private theorem box5125_6_gram23_run24_eq : (box5125_6_gram23_run16.bind (run row5125Orientation.signs 3 0x806580949063)) = box5125_6_gram23_run24 := by decide +kernel

private theorem box5125_6_gram23_run : box5125_6_gram22_left.bind (run row5125Orientation.signs 27 0x806580949063605350626052652198ba65a993b75187508787b586b581b59875b36580628271652187ba86ba85ba51baa6b9b7a9b5a9) = box5125_6_gram23_run24 :=
  run_from_eq row5125Orientation.signs 8 19 0x806580949063605350626052652198ba65a993b75187508787b586b581b59875b36580628271652187ba86ba85ba51baa6b9b7a9b5a9 box5125_6_gram23_run0_eq (run_from_eq row5125Orientation.signs 8 11 0x806580949063605350626052652198ba65a993b75187508787b586b581b59875b36580628271 box5125_6_gram23_run8_eq (run_from_eq row5125Orientation.signs 8 3 0x806580949063605350626052652198ba65a993b75187 box5125_6_gram23_run16_eq (box5125_6_gram23_run24_eq)))

def box5125_6_gram23 : Tree 12 := .close 27 0x806580949063605350626052652198ba65a993b75187508787b586b581b59875b36580628271652187ba86ba85ba51baa6b9b7a9b5a9
private theorem box5125_6_gram23_checked : box5125_6_gram23.checkToFrom row5125Orientation.signs (fun _ => false) box5125_6_gram22_left = true :=
  Tree.checkToFrom_close_eq box5125_6_gram23_run (by decide +kernel)

private def box5125_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_6_gram22_right.bind (run row5125Orientation.signs 8 0x64306420431064a9a4b842b740764295b265607476b965b974b954b9b7a9b5a9b4a964a9a4b8))).map Grid.toRows)
private def box5125_6_gram24_run0 : Option (Grid 12) := box5125_6_gram24_run0Rows.map Grid.ofRows
private theorem box5125_6_gram24_run0_eq : (box5125_6_gram22_right.bind (run row5125Orientation.signs 8 0x64306420431064a9a4b842b740764295b265607476b965b974b954b9b7a9b5a9b4a964a9a4b8)) = box5125_6_gram24_run0 := by decide +kernel

private def box5125_6_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_6_gram24_run0.bind (run row5125Orientation.signs 8 0x64306420431064a9a4b842b740764295b265607476b9))).map Grid.toRows)
private def box5125_6_gram24_run8 : Option (Grid 12) := box5125_6_gram24_run8Rows.map Grid.ofRows
private theorem box5125_6_gram24_run8_eq : (box5125_6_gram24_run0.bind (run row5125Orientation.signs 8 0x64306420431064a9a4b842b740764295b265607476b9)) = box5125_6_gram24_run8 := by decide +kernel

private def box5125_6_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_6_gram24_run8.bind (run row5125Orientation.signs 3 0x643064204310))).map Grid.toRows)
private def box5125_6_gram24_run16 : Option (Grid 12) := box5125_6_gram24_run16Rows.map Grid.ofRows
private theorem box5125_6_gram24_run16_eq : (box5125_6_gram24_run8.bind (run row5125Orientation.signs 3 0x643064204310)) = box5125_6_gram24_run16 := by decide +kernel

private theorem box5125_6_gram24_run : box5125_6_gram22_right.bind (run row5125Orientation.signs 19 0x64306420431064a9a4b842b740764295b265607476b965b974b954b9b7a9b5a9b4a964a9a4b8) = box5125_6_gram24_run16 :=
  run_from_eq row5125Orientation.signs 8 11 0x64306420431064a9a4b842b740764295b265607476b965b974b954b9b7a9b5a9b4a964a9a4b8 box5125_6_gram24_run0_eq (run_from_eq row5125Orientation.signs 8 3 0x64306420431064a9a4b842b740764295b265607476b9 box5125_6_gram24_run8_eq (box5125_6_gram24_run16_eq))

def box5125_6_gram24 : Tree 12 := .close 19 0x64306420431064a9a4b842b740764295b265607476b965b974b954b9b7a9b5a9b4a964a9a4b8
private theorem box5125_6_gram24_checked : box5125_6_gram24.checkToFrom row5125Orientation.signs (fun _ => false) box5125_6_gram22_right = true :=
  Tree.checkToFrom_close_eq box5125_6_gram24_run (by decide +kernel)

def box5125_6_gram22 : Tree 12 := .split 15 0x9261a196b184918481b5b18481b5516364b965a9a697b376b176b1847621 10 11 (76410875213208) box5125_6_gram23 box5125_6_gram24
private theorem box5125_6_gram22_checked : box5125_6_gram22.checkToFrom row5125Orientation.signs (fun _ => false) box5125_6_gram21_left = true :=
  Tree.checkToFrom_split_eq box5125_6_gram22_run box5125_6_gram22_left_eq box5125_6_gram22_right_eq box5125_6_gram23_checked box5125_6_gram24_checked

private def box5125_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_6_gram21_right.bind (run row5125Orientation.signs 8 0xa175716361725162615276b965b92130))).map Grid.toRows)
private def box5125_6_gram25_run0 : Option (Grid 12) := box5125_6_gram25_run0Rows.map Grid.ofRows
private theorem box5125_6_gram25_run0_eq : (box5125_6_gram21_right.bind (run row5125Orientation.signs 8 0xa175716361725162615276b965b92130)) = box5125_6_gram25_run0 := by decide +kernel

private theorem box5125_6_gram25_run : box5125_6_gram21_right.bind (run row5125Orientation.signs 8 0xa175716361725162615276b965b92130) = box5125_6_gram25_run0 :=
  box5125_6_gram25_run0_eq

def box5125_6_gram25 : Tree 12 := .close 8 0xa175716361725162615276b965b92130
private theorem box5125_6_gram25_checked : box5125_6_gram25.checkToFrom row5125Orientation.signs (fun _ => false) box5125_6_gram21_right = true :=
  Tree.checkToFrom_close_eq box5125_6_gram25_run (by decide +kernel)

def box5125_6_gram21 : Tree 12 := .split 24 0x81653261804164314031652186b59875516371434371652165a951a787b582b5716385baa6b976b9b7a9b5a9b4a9b1a9 6 9 (-43352836386112) box5125_6_gram22 box5125_6_gram25
private theorem box5125_6_gram21_checked : box5125_6_gram21.checkToFrom row5125Orientation.signs (fun _ => false) box5125_6_gram17_right = true :=
  Tree.checkToFrom_split_eq box5125_6_gram21_run box5125_6_gram21_left_eq box5125_6_gram21_right_eq box5125_6_gram22_checked box5125_6_gram25_checked

def box5125_6_gram17 : Tree 12 := .split 4 0xa196a6b9a6979163 10 11 (57628619504131) box5125_6_gram18 box5125_6_gram21
private theorem box5125_6_gram17_checked : box5125_6_gram17.checkToFrom row5125Orientation.signs (fun _ => false) box5125_6_gram9_right = true :=
  Tree.checkToFrom_split_eq box5125_6_gram17_run box5125_6_gram17_left_eq box5125_6_gram17_right_eq box5125_6_gram18_checked box5125_6_gram21_checked

def box5125_6_gram9 : Tree 12 := .split 1 0xb7a5 6 9 (-66641564686245) box5125_6_gram10 box5125_6_gram17
private theorem box5125_6_gram9_checked : box5125_6_gram9.checkToFrom row5125Orientation.signs (fun _ => false) box5125_6_gram8_left = true :=
  Tree.checkToFrom_split_eq box5125_6_gram9_run box5125_6_gram9_left_eq box5125_6_gram9_right_eq box5125_6_gram10_checked box5125_6_gram17_checked

private def box5125_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_6_gram8_right.bind (run row5125Orientation.signs 8 0x10434372407232414320429574a954a9a4b854b7b7a9b4a9))).map Grid.toRows)
private def box5125_6_gram26_run0 : Option (Grid 12) := box5125_6_gram26_run0Rows.map Grid.ofRows
private theorem box5125_6_gram26_run0_eq : (box5125_6_gram8_right.bind (run row5125Orientation.signs 8 0x10434372407232414320429574a954a9a4b854b7b7a9b4a9)) = box5125_6_gram26_run0 := by decide +kernel

private def box5125_6_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_6_gram26_run0.bind (run row5125Orientation.signs 4 0x1043437240723241))).map Grid.toRows)
private def box5125_6_gram26_run8 : Option (Grid 12) := box5125_6_gram26_run8Rows.map Grid.ofRows
private theorem box5125_6_gram26_run8_eq : (box5125_6_gram26_run0.bind (run row5125Orientation.signs 4 0x1043437240723241)) = box5125_6_gram26_run8 := by decide +kernel

private theorem box5125_6_gram26_run : box5125_6_gram8_right.bind (run row5125Orientation.signs 12 0x10434372407232414320429574a954a9a4b854b7b7a9b4a9) = box5125_6_gram26_run8 :=
  run_from_eq row5125Orientation.signs 8 4 0x10434372407232414320429574a954a9a4b854b7b7a9b4a9 box5125_6_gram26_run0_eq (box5125_6_gram26_run8_eq)

def box5125_6_gram26 : Tree 12 := .close 12 0x10434372407232414320429574a954a9a4b854b7b7a9b4a9
private theorem box5125_6_gram26_checked : box5125_6_gram26.checkToFrom row5125Orientation.signs (fun _ => false) box5125_6_gram8_right = true :=
  Tree.checkToFrom_close_eq box5125_6_gram26_run (by decide +kernel)

def box5125_6_gram8 : Tree 12 := .split 19 0x6032421032107621213032612130321021303210326121303210326121303210326121303210 10 11 (95193130922285) box5125_6_gram9 box5125_6_gram26
private theorem box5125_6_gram8_checked : box5125_6_gram8.checkToFrom row5125Orientation.signs (fun _ => false) box5125_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box5125_6_gram8_run box5125_6_gram8_left_eq box5125_6_gram8_right_eq box5125_6_gram9_checked box5125_6_gram26_checked

def box5125_6_gram0 : Tree 12 := .split 12 0x4371326140312130321071434371326154a9ba75a1745163 6 9 (-113219021286511) box5125_6_gram1 box5125_6_gram8
private theorem box5125_6_gram0_checked : box5125_6_gram0.checkToFrom row5125Orientation.signs (fun _ => false) box5125_6_start = true :=
  Tree.checkToFrom_split_eq box5125_6_gram0_run box5125_6_gram0_left_eq box5125_6_gram0_right_eq box5125_6_gram1_checked box5125_6_gram8_checked

def box5125_6 : CoherenceTree 12 := .box box5125_6_gram0

theorem box5125_6_checked : box5125_6.withAngles row5125Pattern row5125Orientation.signs row5125Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5125Pattern) (s := row5125Orientation.signs) (cuts := row5125Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box5125_6_gram0)
    box5125_6_start_eq box5125_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
