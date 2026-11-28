module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12263Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12263Box12.Bounds

/-! # Gram checks for row 12263 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12263_12_gram6_run : box12263_12_gram0_right.bind (run row12263Orientation.signs 0 0x0) = box12263_12_gram0_right :=
  run_from_zero row12263Orientation.signs 0 box12263_12_gram0_right

private def box12263_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_12_gram0_right 0 0 8 11 (-117589355706549) false).map Grid.toRows)
private def box12263_12_gram6_left : Option (Grid 12) := box12263_12_gram6_leftRows.map Grid.ofRows
private theorem box12263_12_gram6_left_eq : splitChild? row12263Orientation.signs box12263_12_gram0_right 0 0 8 11 (-117589355706549) false = box12263_12_gram6_left := by decide +kernel

private def box12263_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_12_gram0_right 0 0 8 11 (-117589355706549) true).map Grid.toRows)
private def box12263_12_gram6_right : Option (Grid 12) := box12263_12_gram6_rightRows.map Grid.ofRows
private theorem box12263_12_gram6_right_eq : splitChild? row12263Orientation.signs box12263_12_gram0_right 0 0 8 11 (-117589355706549) true = box12263_12_gram6_right := by decide +kernel

private theorem box12263_12_gram7_run : box12263_12_gram6_left.bind (run row12263Orientation.signs 0 0x0) = box12263_12_gram6_left :=
  run_from_zero row12263Orientation.signs 0 box12263_12_gram6_left

private def box12263_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_12_gram6_left 0 0 6 8 (-72088758595504) false).map Grid.toRows)
private def box12263_12_gram7_left : Option (Grid 12) := box12263_12_gram7_leftRows.map Grid.ofRows
private theorem box12263_12_gram7_left_eq : splitChild? row12263Orientation.signs box12263_12_gram6_left 0 0 6 8 (-72088758595504) false = box12263_12_gram7_left := by decide +kernel

private def box12263_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_12_gram6_left 0 0 6 8 (-72088758595504) true).map Grid.toRows)
private def box12263_12_gram7_right : Option (Grid 12) := box12263_12_gram7_rightRows.map Grid.ofRows
private theorem box12263_12_gram7_right_eq : splitChild? row12263Orientation.signs box12263_12_gram6_left 0 0 6 8 (-72088758595504) true = box12263_12_gram7_right := by decide +kernel

private def box12263_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_12_gram7_left.bind (run row12263Orientation.signs 1 0x8296))).map Grid.toRows)
private def box12263_12_gram8_run0 : Option (Grid 12) := box12263_12_gram8_run0Rows.map Grid.ofRows
private theorem box12263_12_gram8_run0_eq : (box12263_12_gram7_left.bind (run row12263Orientation.signs 1 0x8296)) = box12263_12_gram8_run0 := by decide +kernel

private theorem box12263_12_gram8_run : box12263_12_gram7_left.bind (run row12263Orientation.signs 1 0x8296) = box12263_12_gram8_run0 :=
  box12263_12_gram8_run0_eq

private def box12263_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_12_gram8_run0 0 0 8 11 (-163089952817595) false).map Grid.toRows)
private def box12263_12_gram8_left : Option (Grid 12) := box12263_12_gram8_leftRows.map Grid.ofRows
private theorem box12263_12_gram8_left_eq : splitChild? row12263Orientation.signs box12263_12_gram8_run0 0 0 8 11 (-163089952817595) false = box12263_12_gram8_left := by decide +kernel

private def box12263_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_12_gram8_run0 0 0 8 11 (-163089952817595) true).map Grid.toRows)
private def box12263_12_gram8_right : Option (Grid 12) := box12263_12_gram8_rightRows.map Grid.ofRows
private theorem box12263_12_gram8_right_eq : splitChild? row12263Orientation.signs box12263_12_gram8_run0 0 0 8 11 (-163089952817595) true = box12263_12_gram8_right := by decide +kernel

private def box12263_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_12_gram8_left.bind (run row12263Orientation.signs 19 0x71927132729192719721213032102197928682b5b28572919271213032102197928682b5b285))).map Grid.toRows)
private def box12263_12_gram9_run0 : Option (Grid 12) := box12263_12_gram9_run0Rows.map Grid.ofRows
private theorem box12263_12_gram9_run0_eq : (box12263_12_gram8_left.bind (run row12263Orientation.signs 19 0x71927132729192719721213032102197928682b5b28572919271213032102197928682b5b285)) = box12263_12_gram9_run0 := by decide +kernel

private theorem box12263_12_gram9_run : box12263_12_gram8_left.bind (run row12263Orientation.signs 19 0x71927132729192719721213032102197928682b5b28572919271213032102197928682b5b285) = box12263_12_gram9_run0 :=
  box12263_12_gram9_run0_eq

def box12263_12_gram9 : Tree 12 := .close 19 0x71927132729192719721213032102197928682b5b28572919271213032102197928682b5b285
private theorem box12263_12_gram9_checked : box12263_12_gram9.checkToFrom row12263Orientation.signs (fun _ => false) box12263_12_gram8_left = true :=
  Tree.checkToFrom_close_eq box12263_12_gram9_run (by decide +kernel)

private theorem box12263_12_gram10_run : box12263_12_gram8_right.bind (run row12263Orientation.signs 0 0x0) = box12263_12_gram8_right :=
  run_from_zero row12263Orientation.signs 0 box12263_12_gram8_right

private def box12263_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_12_gram8_right 0 0 8 11 (-140339654262072) false).map Grid.toRows)
private def box12263_12_gram10_left : Option (Grid 12) := box12263_12_gram10_leftRows.map Grid.ofRows
private theorem box12263_12_gram10_left_eq : splitChild? row12263Orientation.signs box12263_12_gram8_right 0 0 8 11 (-140339654262072) false = box12263_12_gram10_left := by decide +kernel

private def box12263_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_12_gram8_right 0 0 8 11 (-140339654262072) true).map Grid.toRows)
private def box12263_12_gram10_right : Option (Grid 12) := box12263_12_gram10_rightRows.map Grid.ofRows
private theorem box12263_12_gram10_right_eq : splitChild? row12263Orientation.signs box12263_12_gram8_right 0 0 8 11 (-140339654262072) true = box12263_12_gram10_right := by decide +kernel

private def box12263_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_12_gram10_left.bind (run row12263Orientation.signs 23 0x217371927291927121303210219792b6b985b28595629271213032102197829692712130321065b82197928682b5))).map Grid.toRows)
private def box12263_12_gram11_run0 : Option (Grid 12) := box12263_12_gram11_run0Rows.map Grid.ofRows
private theorem box12263_12_gram11_run0_eq : (box12263_12_gram10_left.bind (run row12263Orientation.signs 23 0x217371927291927121303210219792b6b985b28595629271213032102197829692712130321065b82197928682b5)) = box12263_12_gram11_run0 := by decide +kernel

private theorem box12263_12_gram11_run : box12263_12_gram10_left.bind (run row12263Orientation.signs 23 0x217371927291927121303210219792b6b985b28595629271213032102197829692712130321065b82197928682b5) = box12263_12_gram11_run0 :=
  box12263_12_gram11_run0_eq

def box12263_12_gram11 : Tree 12 := .close 23 0x217371927291927121303210219792b6b985b28595629271213032102197829692712130321065b82197928682b5
private theorem box12263_12_gram11_checked : box12263_12_gram11.checkToFrom row12263Orientation.signs (fun _ => false) box12263_12_gram10_left = true :=
  Tree.checkToFrom_close_eq box12263_12_gram11_run (by decide +kernel)

private theorem box12263_12_gram12_run : box12263_12_gram10_right.bind (run row12263Orientation.signs 0 0x0) = box12263_12_gram10_right :=
  run_from_zero row12263Orientation.signs 0 box12263_12_gram10_right

private def box12263_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_12_gram10_right 0 0 6 8 (-94839057151027) false).map Grid.toRows)
private def box12263_12_gram12_left : Option (Grid 12) := box12263_12_gram12_leftRows.map Grid.ofRows
private theorem box12263_12_gram12_left_eq : splitChild? row12263Orientation.signs box12263_12_gram10_right 0 0 6 8 (-94839057151027) false = box12263_12_gram12_left := by decide +kernel

private def box12263_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_12_gram10_right 0 0 6 8 (-94839057151027) true).map Grid.toRows)
private def box12263_12_gram12_right : Option (Grid 12) := box12263_12_gram12_rightRows.map Grid.ofRows
private theorem box12263_12_gram12_right_eq : splitChild? row12263Orientation.signs box12263_12_gram10_right 0 0 6 8 (-94839057151027) true = box12263_12_gram12_right := by decide +kernel

private def box12263_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_12_gram12_left.bind (run row12263Orientation.signs 7 0xb296b986b985b285956265b88296))).map Grid.toRows)
private def box12263_12_gram13_run0 : Option (Grid 12) := box12263_12_gram13_run0Rows.map Grid.ofRows
private theorem box12263_12_gram13_run0_eq : (box12263_12_gram12_left.bind (run row12263Orientation.signs 7 0xb296b986b985b285956265b88296)) = box12263_12_gram13_run0 := by decide +kernel

private theorem box12263_12_gram13_run : box12263_12_gram12_left.bind (run row12263Orientation.signs 7 0xb296b986b985b285956265b88296) = box12263_12_gram13_run0 :=
  box12263_12_gram13_run0_eq

def box12263_12_gram13 : Tree 12 := .close 7 0xb296b986b985b285956265b88296
private theorem box12263_12_gram13_checked : box12263_12_gram13.checkToFrom row12263Orientation.signs (fun _ => false) box12263_12_gram12_left = true :=
  Tree.checkToFrom_close_eq box12263_12_gram13_run (by decide +kernel)

private def box12263_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_12_gram12_right.bind (run row12263Orientation.signs 6 0xb698b896b986b985956265b8))).map Grid.toRows)
private def box12263_12_gram14_run0 : Option (Grid 12) := box12263_12_gram14_run0Rows.map Grid.ofRows
private theorem box12263_12_gram14_run0_eq : (box12263_12_gram12_right.bind (run row12263Orientation.signs 6 0xb698b896b986b985956265b8)) = box12263_12_gram14_run0 := by decide +kernel

private theorem box12263_12_gram14_run : box12263_12_gram12_right.bind (run row12263Orientation.signs 6 0xb698b896b986b985956265b8) = box12263_12_gram14_run0 :=
  box12263_12_gram14_run0_eq

def box12263_12_gram14 : Tree 12 := .close 6 0xb698b896b986b985956265b8
private theorem box12263_12_gram14_checked : box12263_12_gram14.checkToFrom row12263Orientation.signs (fun _ => false) box12263_12_gram12_right = true :=
  Tree.checkToFrom_close_eq box12263_12_gram14_run (by decide +kernel)

def box12263_12_gram12 : Tree 12 := .split 0 0x0 6 8 (-94839057151027) box12263_12_gram13 box12263_12_gram14
private theorem box12263_12_gram12_checked : box12263_12_gram12.checkToFrom row12263Orientation.signs (fun _ => false) box12263_12_gram10_right = true :=
  Tree.checkToFrom_split_eq box12263_12_gram12_run box12263_12_gram12_left_eq box12263_12_gram12_right_eq box12263_12_gram13_checked box12263_12_gram14_checked

def box12263_12_gram10 : Tree 12 := .split 0 0x0 8 11 (-140339654262072) box12263_12_gram11 box12263_12_gram12
private theorem box12263_12_gram10_checked : box12263_12_gram10.checkToFrom row12263Orientation.signs (fun _ => false) box12263_12_gram8_right = true :=
  Tree.checkToFrom_split_eq box12263_12_gram10_run box12263_12_gram10_left_eq box12263_12_gram10_right_eq box12263_12_gram11_checked box12263_12_gram12_checked

def box12263_12_gram8 : Tree 12 := .split 1 0x8296 8 11 (-163089952817595) box12263_12_gram9 box12263_12_gram10
private theorem box12263_12_gram8_checked : box12263_12_gram8.checkToFrom row12263Orientation.signs (fun _ => false) box12263_12_gram7_left = true :=
  Tree.checkToFrom_split_eq box12263_12_gram8_run box12263_12_gram8_left_eq box12263_12_gram8_right_eq box12263_12_gram9_checked box12263_12_gram10_checked

private theorem box12263_12_gram15_run : box12263_12_gram7_right.bind (run row12263Orientation.signs 0 0x0) = box12263_12_gram7_right :=
  run_from_zero row12263Orientation.signs 0 box12263_12_gram7_right

private def box12263_12_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_12_gram7_right 0 0 8 11 (-163089952817595) false).map Grid.toRows)
private def box12263_12_gram15_left : Option (Grid 12) := box12263_12_gram15_leftRows.map Grid.ofRows
private theorem box12263_12_gram15_left_eq : splitChild? row12263Orientation.signs box12263_12_gram7_right 0 0 8 11 (-163089952817595) false = box12263_12_gram15_left := by decide +kernel

private def box12263_12_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_12_gram7_right 0 0 8 11 (-163089952817595) true).map Grid.toRows)
private def box12263_12_gram15_right : Option (Grid 12) := box12263_12_gram15_rightRows.map Grid.ofRows
private theorem box12263_12_gram15_right_eq : splitChild? row12263Orientation.signs box12263_12_gram7_right 0 0 8 11 (-163089952817595) true = box12263_12_gram15_right := by decide +kernel

private theorem box12263_12_gram16_run : box12263_12_gram15_left.bind (run row12263Orientation.signs 0 0x0) = box12263_12_gram15_left :=
  run_from_zero row12263Orientation.signs 0 box12263_12_gram15_left

private def box12263_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_12_gram15_left 0 0 6 8 (-49338460039981) false).map Grid.toRows)
private def box12263_12_gram16_left : Option (Grid 12) := box12263_12_gram16_leftRows.map Grid.ofRows
private theorem box12263_12_gram16_left_eq : splitChild? row12263Orientation.signs box12263_12_gram15_left 0 0 6 8 (-49338460039981) false = box12263_12_gram16_left := by decide +kernel

private def box12263_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_12_gram15_left 0 0 6 8 (-49338460039981) true).map Grid.toRows)
private def box12263_12_gram16_right : Option (Grid 12) := box12263_12_gram16_rightRows.map Grid.ofRows
private theorem box12263_12_gram16_right_eq : splitChild? row12263Orientation.signs box12263_12_gram15_left 0 0 6 8 (-49338460039981) true = box12263_12_gram16_right := by decide +kernel

private theorem box12263_12_gram17_run : box12263_12_gram16_left.bind (run row12263Orientation.signs 0 0x0) = box12263_12_gram16_left :=
  run_from_zero row12263Orientation.signs 0 box12263_12_gram16_left

private def box12263_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_12_gram16_left 0 0 8 11 (-185840251373118) false).map Grid.toRows)
private def box12263_12_gram17_left : Option (Grid 12) := box12263_12_gram17_leftRows.map Grid.ofRows
private theorem box12263_12_gram17_left_eq : splitChild? row12263Orientation.signs box12263_12_gram16_left 0 0 8 11 (-185840251373118) false = box12263_12_gram17_left := by decide +kernel

private def box12263_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_12_gram16_left 0 0 8 11 (-185840251373118) true).map Grid.toRows)
private def box12263_12_gram17_right : Option (Grid 12) := box12263_12_gram17_rightRows.map Grid.ofRows
private theorem box12263_12_gram17_right_eq : splitChild? row12263Orientation.signs box12263_12_gram16_left 0 0 8 11 (-185840251373118) true = box12263_12_gram17_right := by decide +kernel

private def box12263_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_12_gram17_left.bind (run row12263Orientation.signs 6 0x87b582b5b2a5a5b675b665b8))).map Grid.toRows)
private def box12263_12_gram18_run0 : Option (Grid 12) := box12263_12_gram18_run0Rows.map Grid.ofRows
private theorem box12263_12_gram18_run0_eq : (box12263_12_gram17_left.bind (run row12263Orientation.signs 6 0x87b582b5b2a5a5b675b665b8)) = box12263_12_gram18_run0 := by decide +kernel

private theorem box12263_12_gram18_run : box12263_12_gram17_left.bind (run row12263Orientation.signs 6 0x87b582b5b2a5a5b675b665b8) = box12263_12_gram18_run0 :=
  box12263_12_gram18_run0_eq

private def box12263_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_12_gram18_run0 0 0 6 8 (-60713609317743) false).map Grid.toRows)
private def box12263_12_gram18_left : Option (Grid 12) := box12263_12_gram18_leftRows.map Grid.ofRows
private theorem box12263_12_gram18_left_eq : splitChild? row12263Orientation.signs box12263_12_gram18_run0 0 0 6 8 (-60713609317743) false = box12263_12_gram18_left := by decide +kernel

private def box12263_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_12_gram18_run0 0 0 6 8 (-60713609317743) true).map Grid.toRows)
private def box12263_12_gram18_right : Option (Grid 12) := box12263_12_gram18_rightRows.map Grid.ofRows
private theorem box12263_12_gram18_right_eq : splitChild? row12263Orientation.signs box12263_12_gram18_run0 0 0 6 8 (-60713609317743) true = box12263_12_gram18_right := by decide +kernel

private def box12263_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_12_gram18_left.bind (run row12263Orientation.signs 9 0x82b6b28582a33210a8b72197a8b687b69286))).map Grid.toRows)
private def box12263_12_gram19_run0 : Option (Grid 12) := box12263_12_gram19_run0Rows.map Grid.ofRows
private theorem box12263_12_gram19_run0_eq : (box12263_12_gram18_left.bind (run row12263Orientation.signs 9 0x82b6b28582a33210a8b72197a8b687b69286)) = box12263_12_gram19_run0 := by decide +kernel

private theorem box12263_12_gram19_run : box12263_12_gram18_left.bind (run row12263Orientation.signs 9 0x82b6b28582a33210a8b72197a8b687b69286) = box12263_12_gram19_run0 :=
  box12263_12_gram19_run0_eq

def box12263_12_gram19 : Tree 12 := .close 9 0x82b6b28582a33210a8b72197a8b687b69286
private theorem box12263_12_gram19_checked : box12263_12_gram19.checkToFrom row12263Orientation.signs (fun _ => false) box12263_12_gram18_left = true :=
  Tree.checkToFrom_close_eq box12263_12_gram19_run (by decide +kernel)

private def box12263_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_12_gram18_right.bind (run row12263Orientation.signs 26 0x312032a82197a8b682b6928682b5b28582a33210a8b7219787b6928687b582b5b2a59271213032102197a5b675b665b8a8b69286))).map Grid.toRows)
private def box12263_12_gram20_run0 : Option (Grid 12) := box12263_12_gram20_run0Rows.map Grid.ofRows
private theorem box12263_12_gram20_run0_eq : (box12263_12_gram18_right.bind (run row12263Orientation.signs 26 0x312032a82197a8b682b6928682b5b28582a33210a8b7219787b6928687b582b5b2a59271213032102197a5b675b665b8a8b69286)) = box12263_12_gram20_run0 := by decide +kernel

private theorem box12263_12_gram20_run : box12263_12_gram18_right.bind (run row12263Orientation.signs 26 0x312032a82197a8b682b6928682b5b28582a33210a8b7219787b6928687b582b5b2a59271213032102197a5b675b665b8a8b69286) = box12263_12_gram20_run0 :=
  box12263_12_gram20_run0_eq

def box12263_12_gram20 : Tree 12 := .close 26 0x312032a82197a8b682b6928682b5b28582a33210a8b7219787b6928687b582b5b2a59271213032102197a5b675b665b8a8b69286
private theorem box12263_12_gram20_checked : box12263_12_gram20.checkToFrom row12263Orientation.signs (fun _ => false) box12263_12_gram18_right = true :=
  Tree.checkToFrom_close_eq box12263_12_gram20_run (by decide +kernel)

def box12263_12_gram18 : Tree 12 := .split 6 0x87b582b5b2a5a5b675b665b8 6 8 (-60713609317743) box12263_12_gram19 box12263_12_gram20
private theorem box12263_12_gram18_checked : box12263_12_gram18.checkToFrom row12263Orientation.signs (fun _ => false) box12263_12_gram17_left = true :=
  Tree.checkToFrom_split_eq box12263_12_gram18_run box12263_12_gram18_left_eq box12263_12_gram18_right_eq box12263_12_gram19_checked box12263_12_gram20_checked

private def box12263_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_12_gram17_right.bind (run row12263Orientation.signs 7 0x82b5b2a5b985958665b8a8b787b6))).map Grid.toRows)
private def box12263_12_gram21_run0 : Option (Grid 12) := box12263_12_gram21_run0Rows.map Grid.ofRows
private theorem box12263_12_gram21_run0_eq : (box12263_12_gram17_right.bind (run row12263Orientation.signs 7 0x82b5b2a5b985958665b8a8b787b6)) = box12263_12_gram21_run0 := by decide +kernel

private theorem box12263_12_gram21_run : box12263_12_gram17_right.bind (run row12263Orientation.signs 7 0x82b5b2a5b985958665b8a8b787b6) = box12263_12_gram21_run0 :=
  box12263_12_gram21_run0_eq

private def box12263_12_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_12_gram21_run0 0 0 6 8 (-60713609317743) false).map Grid.toRows)
private def box12263_12_gram21_left : Option (Grid 12) := box12263_12_gram21_leftRows.map Grid.ofRows
private theorem box12263_12_gram21_left_eq : splitChild? row12263Orientation.signs box12263_12_gram21_run0 0 0 6 8 (-60713609317743) false = box12263_12_gram21_left := by decide +kernel

private def box12263_12_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_12_gram21_run0 0 0 6 8 (-60713609317743) true).map Grid.toRows)
private def box12263_12_gram21_right : Option (Grid 12) := box12263_12_gram21_rightRows.map Grid.ofRows
private theorem box12263_12_gram21_right_eq : splitChild? row12263Orientation.signs box12263_12_gram21_run0 0 0 6 8 (-60713609317743) true = box12263_12_gram21_right := by decide +kernel

private def box12263_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_12_gram21_left.bind (run row12263Orientation.signs 12 0x217371927291927121303210219797b672b6b296b9869286))).map Grid.toRows)
private def box12263_12_gram22_run0 : Option (Grid 12) := box12263_12_gram22_run0Rows.map Grid.ofRows
private theorem box12263_12_gram22_run0_eq : (box12263_12_gram21_left.bind (run row12263Orientation.signs 12 0x217371927291927121303210219797b672b6b296b9869286)) = box12263_12_gram22_run0 := by decide +kernel

private theorem box12263_12_gram22_run : box12263_12_gram21_left.bind (run row12263Orientation.signs 12 0x217371927291927121303210219797b672b6b296b9869286) = box12263_12_gram22_run0 :=
  box12263_12_gram22_run0_eq

def box12263_12_gram22 : Tree 12 := .close 12 0x217371927291927121303210219797b672b6b296b9869286
private theorem box12263_12_gram22_checked : box12263_12_gram22.checkToFrom row12263Orientation.signs (fun _ => false) box12263_12_gram21_left = true :=
  Tree.checkToFrom_close_eq box12263_12_gram22_run (by decide +kernel)

private def box12263_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_12_gram21_right.bind (run row12263Orientation.signs 8 0x312032a821979286826565b865a8a8b6))).map Grid.toRows)
private def box12263_12_gram23_run0 : Option (Grid 12) := box12263_12_gram23_run0Rows.map Grid.ofRows
private theorem box12263_12_gram23_run0_eq : (box12263_12_gram21_right.bind (run row12263Orientation.signs 8 0x312032a821979286826565b865a8a8b6)) = box12263_12_gram23_run0 := by decide +kernel

private theorem box12263_12_gram23_run : box12263_12_gram21_right.bind (run row12263Orientation.signs 8 0x312032a821979286826565b865a8a8b6) = box12263_12_gram23_run0 :=
  box12263_12_gram23_run0_eq

def box12263_12_gram23 : Tree 12 := .close 8 0x312032a821979286826565b865a8a8b6
private theorem box12263_12_gram23_checked : box12263_12_gram23.checkToFrom row12263Orientation.signs (fun _ => false) box12263_12_gram21_right = true :=
  Tree.checkToFrom_close_eq box12263_12_gram23_run (by decide +kernel)

def box12263_12_gram21 : Tree 12 := .split 7 0x82b5b2a5b985958665b8a8b787b6 6 8 (-60713609317743) box12263_12_gram22 box12263_12_gram23
private theorem box12263_12_gram21_checked : box12263_12_gram21.checkToFrom row12263Orientation.signs (fun _ => false) box12263_12_gram17_right = true :=
  Tree.checkToFrom_split_eq box12263_12_gram21_run box12263_12_gram21_left_eq box12263_12_gram21_right_eq box12263_12_gram22_checked box12263_12_gram23_checked

def box12263_12_gram17 : Tree 12 := .split 0 0x0 8 11 (-185840251373118) box12263_12_gram18 box12263_12_gram21
private theorem box12263_12_gram17_checked : box12263_12_gram17.checkToFrom row12263Orientation.signs (fun _ => false) box12263_12_gram16_left = true :=
  Tree.checkToFrom_split_eq box12263_12_gram17_run box12263_12_gram17_left_eq box12263_12_gram17_right_eq box12263_12_gram18_checked box12263_12_gram21_checked

private theorem box12263_12_gram24_run : box12263_12_gram16_right.bind (run row12263Orientation.signs 0 0x0) = box12263_12_gram16_right :=
  run_from_zero row12263Orientation.signs 0 box12263_12_gram16_right

private def box12263_12_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_12_gram16_right 0 0 8 11 (-185840251373118) false).map Grid.toRows)
private def box12263_12_gram24_left : Option (Grid 12) := box12263_12_gram24_leftRows.map Grid.ofRows
private theorem box12263_12_gram24_left_eq : splitChild? row12263Orientation.signs box12263_12_gram16_right 0 0 8 11 (-185840251373118) false = box12263_12_gram24_left := by decide +kernel

private def box12263_12_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_12_gram16_right 0 0 8 11 (-185840251373118) true).map Grid.toRows)
private def box12263_12_gram24_right : Option (Grid 12) := box12263_12_gram24_rightRows.map Grid.ofRows
private theorem box12263_12_gram24_right_eq : splitChild? row12263Orientation.signs box12263_12_gram16_right 0 0 8 11 (-185840251373118) true = box12263_12_gram24_right := by decide +kernel

private def box12263_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_12_gram24_left.bind (run row12263Orientation.signs 1 0x65b8))).map Grid.toRows)
private def box12263_12_gram25_run0 : Option (Grid 12) := box12263_12_gram25_run0Rows.map Grid.ofRows
private theorem box12263_12_gram25_run0_eq : (box12263_12_gram24_left.bind (run row12263Orientation.signs 1 0x65b8)) = box12263_12_gram25_run0 := by decide +kernel

private theorem box12263_12_gram25_run : box12263_12_gram24_left.bind (run row12263Orientation.signs 1 0x65b8) = box12263_12_gram25_run0 :=
  box12263_12_gram25_run0_eq

private def box12263_12_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_12_gram25_run0 0 0 6 8 (-37963310762220) false).map Grid.toRows)
private def box12263_12_gram25_left : Option (Grid 12) := box12263_12_gram25_leftRows.map Grid.ofRows
private theorem box12263_12_gram25_left_eq : splitChild? row12263Orientation.signs box12263_12_gram25_run0 0 0 6 8 (-37963310762220) false = box12263_12_gram25_left := by decide +kernel

private def box12263_12_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_12_gram25_run0 0 0 6 8 (-37963310762220) true).map Grid.toRows)
private def box12263_12_gram25_right : Option (Grid 12) := box12263_12_gram25_rightRows.map Grid.ofRows
private theorem box12263_12_gram25_right_eq : splitChild? row12263Orientation.signs box12263_12_gram25_run0 0 0 6 8 (-37963310762220) true = box12263_12_gram25_right := by decide +kernel

private def box12263_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_12_gram25_left.bind (run row12263Orientation.signs 2 0x75b69586))).map Grid.toRows)
private def box12263_12_gram26_run0 : Option (Grid 12) := box12263_12_gram26_run0Rows.map Grid.ofRows
private theorem box12263_12_gram26_run0_eq : (box12263_12_gram25_left.bind (run row12263Orientation.signs 2 0x75b69586)) = box12263_12_gram26_run0 := by decide +kernel

private theorem box12263_12_gram26_run : box12263_12_gram25_left.bind (run row12263Orientation.signs 2 0x75b69586) = box12263_12_gram26_run0 :=
  box12263_12_gram26_run0_eq

private def box12263_12_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_12_gram26_run0 0 0 8 11 (-197215400650879) false).map Grid.toRows)
private def box12263_12_gram26_left : Option (Grid 12) := box12263_12_gram26_leftRows.map Grid.ofRows
private theorem box12263_12_gram26_left_eq : splitChild? row12263Orientation.signs box12263_12_gram26_run0 0 0 8 11 (-197215400650879) false = box12263_12_gram26_left := by decide +kernel

private def box12263_12_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_12_gram26_run0 0 0 8 11 (-197215400650879) true).map Grid.toRows)
private def box12263_12_gram26_right : Option (Grid 12) := box12263_12_gram26_rightRows.map Grid.ofRows
private theorem box12263_12_gram26_right_eq : splitChild? row12263Orientation.signs box12263_12_gram26_run0 0 0 8 11 (-197215400650879) true = box12263_12_gram26_right := by decide +kernel

private def box12263_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_12_gram26_left.bind (run row12263Orientation.signs 9 0x312032a821979286826565b8a8b787b687b5))).map Grid.toRows)
private def box12263_12_gram27_run0 : Option (Grid 12) := box12263_12_gram27_run0Rows.map Grid.ofRows
private theorem box12263_12_gram27_run0_eq : (box12263_12_gram26_left.bind (run row12263Orientation.signs 9 0x312032a821979286826565b8a8b787b687b5)) = box12263_12_gram27_run0 := by decide +kernel

private theorem box12263_12_gram27_run : box12263_12_gram26_left.bind (run row12263Orientation.signs 9 0x312032a821979286826565b8a8b787b687b5) = box12263_12_gram27_run0 :=
  box12263_12_gram27_run0_eq

def box12263_12_gram27 : Tree 12 := .close 9 0x312032a821979286826565b8a8b787b687b5
private theorem box12263_12_gram27_checked : box12263_12_gram27.checkToFrom row12263Orientation.signs (fun _ => false) box12263_12_gram26_left = true :=
  Tree.checkToFrom_close_eq box12263_12_gram27_run (by decide +kernel)

private def box12263_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_12_gram26_right.bind (run row12263Orientation.signs 14 0x321032a82197a8b6729692868265917465b8a8b797b687b6b986b985))).map Grid.toRows)
private def box12263_12_gram28_run0 : Option (Grid 12) := box12263_12_gram28_run0Rows.map Grid.ofRows
private theorem box12263_12_gram28_run0_eq : (box12263_12_gram26_right.bind (run row12263Orientation.signs 14 0x321032a82197a8b6729692868265917465b8a8b797b687b6b986b985)) = box12263_12_gram28_run0 := by decide +kernel

private theorem box12263_12_gram28_run : box12263_12_gram26_right.bind (run row12263Orientation.signs 14 0x321032a82197a8b6729692868265917465b8a8b797b687b6b986b985) = box12263_12_gram28_run0 :=
  box12263_12_gram28_run0_eq

def box12263_12_gram28 : Tree 12 := .close 14 0x321032a82197a8b6729692868265917465b8a8b797b687b6b986b985
private theorem box12263_12_gram28_checked : box12263_12_gram28.checkToFrom row12263Orientation.signs (fun _ => false) box12263_12_gram26_right = true :=
  Tree.checkToFrom_close_eq box12263_12_gram28_run (by decide +kernel)

def box12263_12_gram26 : Tree 12 := .split 2 0x75b69586 8 11 (-197215400650879) box12263_12_gram27 box12263_12_gram28
private theorem box12263_12_gram26_checked : box12263_12_gram26.checkToFrom row12263Orientation.signs (fun _ => false) box12263_12_gram25_left = true :=
  Tree.checkToFrom_split_eq box12263_12_gram26_run box12263_12_gram26_left_eq box12263_12_gram26_right_eq box12263_12_gram27_checked box12263_12_gram28_checked

private def box12263_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_12_gram25_right.bind (run row12263Orientation.signs 30 0x97212130321072ba32a882b672b6b286a286b28582a32130321032a8a286213032a8a8b6a2869174a8b787b6879697b6b985826565b86598b9869586))).map Grid.toRows)
private def box12263_12_gram29_run0 : Option (Grid 12) := box12263_12_gram29_run0Rows.map Grid.ofRows
private theorem box12263_12_gram29_run0_eq : (box12263_12_gram25_right.bind (run row12263Orientation.signs 30 0x97212130321072ba32a882b672b6b286a286b28582a32130321032a8a286213032a8a8b6a2869174a8b787b6879697b6b985826565b86598b9869586)) = box12263_12_gram29_run0 := by decide +kernel

private theorem box12263_12_gram29_run : box12263_12_gram25_right.bind (run row12263Orientation.signs 30 0x97212130321072ba32a882b672b6b286a286b28582a32130321032a8a286213032a8a8b6a2869174a8b787b6879697b6b985826565b86598b9869586) = box12263_12_gram29_run0 :=
  box12263_12_gram29_run0_eq

def box12263_12_gram29 : Tree 12 := .close 30 0x97212130321072ba32a882b672b6b286a286b28582a32130321032a8a286213032a8a8b6a2869174a8b787b6879697b6b985826565b86598b9869586
private theorem box12263_12_gram29_checked : box12263_12_gram29.checkToFrom row12263Orientation.signs (fun _ => false) box12263_12_gram25_right = true :=
  Tree.checkToFrom_close_eq box12263_12_gram29_run (by decide +kernel)

def box12263_12_gram25 : Tree 12 := .split 1 0x65b8 6 8 (-37963310762220) box12263_12_gram26 box12263_12_gram29
private theorem box12263_12_gram25_checked : box12263_12_gram25.checkToFrom row12263Orientation.signs (fun _ => false) box12263_12_gram24_left = true :=
  Tree.checkToFrom_split_eq box12263_12_gram25_run box12263_12_gram25_left_eq box12263_12_gram25_right_eq box12263_12_gram26_checked box12263_12_gram29_checked

private def box12263_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_12_gram24_right.bind (run row12263Orientation.signs 30 0x219792b672b6b296b276b9859562729192712130321032a872b6b286a28682b5213032a8b286a28682b5b2a5a586b286826565a8a8b665b8a8b787b6))).map Grid.toRows)
private def box12263_12_gram30_run0 : Option (Grid 12) := box12263_12_gram30_run0Rows.map Grid.ofRows
private theorem box12263_12_gram30_run0_eq : (box12263_12_gram24_right.bind (run row12263Orientation.signs 30 0x219792b672b6b296b276b9859562729192712130321032a872b6b286a28682b5213032a8b286a28682b5b2a5a586b286826565a8a8b665b8a8b787b6)) = box12263_12_gram30_run0 := by decide +kernel

private theorem box12263_12_gram30_run : box12263_12_gram24_right.bind (run row12263Orientation.signs 30 0x219792b672b6b296b276b9859562729192712130321032a872b6b286a28682b5213032a8b286a28682b5b2a5a586b286826565a8a8b665b8a8b787b6) = box12263_12_gram30_run0 :=
  box12263_12_gram30_run0_eq

def box12263_12_gram30 : Tree 12 := .close 30 0x219792b672b6b296b276b9859562729192712130321032a872b6b286a28682b5213032a8b286a28682b5b2a5a586b286826565a8a8b665b8a8b787b6
private theorem box12263_12_gram30_checked : box12263_12_gram30.checkToFrom row12263Orientation.signs (fun _ => false) box12263_12_gram24_right = true :=
  Tree.checkToFrom_close_eq box12263_12_gram30_run (by decide +kernel)

def box12263_12_gram24 : Tree 12 := .split 0 0x0 8 11 (-185840251373118) box12263_12_gram25 box12263_12_gram30
private theorem box12263_12_gram24_checked : box12263_12_gram24.checkToFrom row12263Orientation.signs (fun _ => false) box12263_12_gram16_right = true :=
  Tree.checkToFrom_split_eq box12263_12_gram24_run box12263_12_gram24_left_eq box12263_12_gram24_right_eq box12263_12_gram25_checked box12263_12_gram30_checked

def box12263_12_gram16 : Tree 12 := .split 0 0x0 6 8 (-49338460039981) box12263_12_gram17 box12263_12_gram24
private theorem box12263_12_gram16_checked : box12263_12_gram16.checkToFrom row12263Orientation.signs (fun _ => false) box12263_12_gram15_left = true :=
  Tree.checkToFrom_split_eq box12263_12_gram16_run box12263_12_gram16_left_eq box12263_12_gram16_right_eq box12263_12_gram17_checked box12263_12_gram24_checked

private def box12263_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_12_gram15_right.bind (run row12263Orientation.signs 5 0x65a8a8b665b8a8b787b6))).map Grid.toRows)
private def box12263_12_gram31_run0 : Option (Grid 12) := box12263_12_gram31_run0Rows.map Grid.ofRows
private theorem box12263_12_gram31_run0_eq : (box12263_12_gram15_right.bind (run row12263Orientation.signs 5 0x65a8a8b665b8a8b787b6)) = box12263_12_gram31_run0 := by decide +kernel

private theorem box12263_12_gram31_run : box12263_12_gram15_right.bind (run row12263Orientation.signs 5 0x65a8a8b665b8a8b787b6) = box12263_12_gram31_run0 :=
  box12263_12_gram31_run0_eq

private def box12263_12_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_12_gram31_run0 0 0 6 8 (-49338460039981) false).map Grid.toRows)
private def box12263_12_gram31_left : Option (Grid 12) := box12263_12_gram31_leftRows.map Grid.ofRows
private theorem box12263_12_gram31_left_eq : splitChild? row12263Orientation.signs box12263_12_gram31_run0 0 0 6 8 (-49338460039981) false = box12263_12_gram31_left := by decide +kernel

private def box12263_12_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_12_gram31_run0 0 0 6 8 (-49338460039981) true).map Grid.toRows)
private def box12263_12_gram31_right : Option (Grid 12) := box12263_12_gram31_rightRows.map Grid.ofRows
private theorem box12263_12_gram31_right_eq : splitChild? row12263Orientation.signs box12263_12_gram31_run0 0 0 6 8 (-49338460039981) true = box12263_12_gram31_right := by decide +kernel

private def box12263_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_12_gram31_left.bind (run row12263Orientation.signs 4 0x958665b865a8a8b6))).map Grid.toRows)
private def box12263_12_gram32_run0 : Option (Grid 12) := box12263_12_gram32_run0Rows.map Grid.ofRows
private theorem box12263_12_gram32_run0_eq : (box12263_12_gram31_left.bind (run row12263Orientation.signs 4 0x958665b865a8a8b6)) = box12263_12_gram32_run0 := by decide +kernel

private theorem box12263_12_gram32_run : box12263_12_gram31_left.bind (run row12263Orientation.signs 4 0x958665b865a8a8b6) = box12263_12_gram32_run0 :=
  box12263_12_gram32_run0_eq

private def box12263_12_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_12_gram32_run0 0 0 8 11 (-140339654262072) false).map Grid.toRows)
private def box12263_12_gram32_left : Option (Grid 12) := box12263_12_gram32_leftRows.map Grid.ofRows
private theorem box12263_12_gram32_left_eq : splitChild? row12263Orientation.signs box12263_12_gram32_run0 0 0 8 11 (-140339654262072) false = box12263_12_gram32_left := by decide +kernel

private def box12263_12_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_12_gram32_run0 0 0 8 11 (-140339654262072) true).map Grid.toRows)
private def box12263_12_gram32_right : Option (Grid 12) := box12263_12_gram32_rightRows.map Grid.ofRows
private theorem box12263_12_gram32_right_eq : splitChild? row12263Orientation.signs box12263_12_gram32_run0 0 0 8 11 (-140339654262072) true = box12263_12_gram32_right := by decide +kernel

private def box12263_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_12_gram32_left.bind (run row12263Orientation.signs 20 0x321032a8219792b682b6b985b28582a321303210219772b69586b286a2869286826565b865a8a8b6))).map Grid.toRows)
private def box12263_12_gram33_run0 : Option (Grid 12) := box12263_12_gram33_run0Rows.map Grid.ofRows
private theorem box12263_12_gram33_run0_eq : (box12263_12_gram32_left.bind (run row12263Orientation.signs 20 0x321032a8219792b682b6b985b28582a321303210219772b69586b286a2869286826565b865a8a8b6)) = box12263_12_gram33_run0 := by decide +kernel

private theorem box12263_12_gram33_run : box12263_12_gram32_left.bind (run row12263Orientation.signs 20 0x321032a8219792b682b6b985b28582a321303210219772b69586b286a2869286826565b865a8a8b6) = box12263_12_gram33_run0 :=
  box12263_12_gram33_run0_eq

def box12263_12_gram33 : Tree 12 := .close 20 0x321032a8219792b682b6b985b28582a321303210219772b69586b286a2869286826565b865a8a8b6
private theorem box12263_12_gram33_checked : box12263_12_gram33.checkToFrom row12263Orientation.signs (fun _ => false) box12263_12_gram32_left = true :=
  Tree.checkToFrom_close_eq box12263_12_gram33_run (by decide +kernel)

private def box12263_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_12_gram32_right.bind (run row12263Orientation.signs 21 0x321032a8219772b6b286a286928682b5917492712130321074bab4972197a8b697b672b6b296b986b985))).map Grid.toRows)
private def box12263_12_gram34_run0 : Option (Grid 12) := box12263_12_gram34_run0Rows.map Grid.ofRows
private theorem box12263_12_gram34_run0_eq : (box12263_12_gram32_right.bind (run row12263Orientation.signs 21 0x321032a8219772b6b286a286928682b5917492712130321074bab4972197a8b697b672b6b296b986b985)) = box12263_12_gram34_run0 := by decide +kernel

private theorem box12263_12_gram34_run : box12263_12_gram32_right.bind (run row12263Orientation.signs 21 0x321032a8219772b6b286a286928682b5917492712130321074bab4972197a8b697b672b6b296b986b985) = box12263_12_gram34_run0 :=
  box12263_12_gram34_run0_eq

def box12263_12_gram34 : Tree 12 := .close 21 0x321032a8219772b6b286a286928682b5917492712130321074bab4972197a8b697b672b6b296b986b985
private theorem box12263_12_gram34_checked : box12263_12_gram34.checkToFrom row12263Orientation.signs (fun _ => false) box12263_12_gram32_right = true :=
  Tree.checkToFrom_close_eq box12263_12_gram34_run (by decide +kernel)

def box12263_12_gram32 : Tree 12 := .split 4 0x958665b865a8a8b6 8 11 (-140339654262072) box12263_12_gram33 box12263_12_gram34
private theorem box12263_12_gram32_checked : box12263_12_gram32.checkToFrom row12263Orientation.signs (fun _ => false) box12263_12_gram31_left = true :=
  Tree.checkToFrom_split_eq box12263_12_gram32_run box12263_12_gram32_left_eq box12263_12_gram32_right_eq box12263_12_gram33_checked box12263_12_gram34_checked

private def box12263_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_12_gram31_right.bind (run row12263Orientation.signs 10 0x917497a6a9b6b985a9b7a5869586b98565b89586))).map Grid.toRows)
private def box12263_12_gram35_run0 : Option (Grid 12) := box12263_12_gram35_run0Rows.map Grid.ofRows
private theorem box12263_12_gram35_run0_eq : (box12263_12_gram31_right.bind (run row12263Orientation.signs 10 0x917497a6a9b6b985a9b7a5869586b98565b89586)) = box12263_12_gram35_run0 := by decide +kernel

private theorem box12263_12_gram35_run : box12263_12_gram31_right.bind (run row12263Orientation.signs 10 0x917497a6a9b6b985a9b7a5869586b98565b89586) = box12263_12_gram35_run0 :=
  box12263_12_gram35_run0_eq

private def box12263_12_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_12_gram35_run0 0 0 8 11 (-140339654262072) false).map Grid.toRows)
private def box12263_12_gram35_left : Option (Grid 12) := box12263_12_gram35_leftRows.map Grid.ofRows
private theorem box12263_12_gram35_left_eq : splitChild? row12263Orientation.signs box12263_12_gram35_run0 0 0 8 11 (-140339654262072) false = box12263_12_gram35_left := by decide +kernel

private def box12263_12_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_12_gram35_run0 0 0 8 11 (-140339654262072) true).map Grid.toRows)
private def box12263_12_gram35_right : Option (Grid 12) := box12263_12_gram35_rightRows.map Grid.ofRows
private theorem box12263_12_gram35_right_eq : splitChild? row12263Orientation.signs box12263_12_gram35_run0 0 0 8 11 (-140339654262072) true = box12263_12_gram35_right := by decide +kernel

private def box12263_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_12_gram35_left.bind (run row12263Orientation.signs 18 0x321032a8219772b6b29682b5b98595629271213032a872b6b286a286826565b865a8a8b6))).map Grid.toRows)
private def box12263_12_gram36_run0 : Option (Grid 12) := box12263_12_gram36_run0Rows.map Grid.ofRows
private theorem box12263_12_gram36_run0_eq : (box12263_12_gram35_left.bind (run row12263Orientation.signs 18 0x321032a8219772b6b29682b5b98595629271213032a872b6b286a286826565b865a8a8b6)) = box12263_12_gram36_run0 := by decide +kernel

private theorem box12263_12_gram36_run : box12263_12_gram35_left.bind (run row12263Orientation.signs 18 0x321032a8219772b6b29682b5b98595629271213032a872b6b286a286826565b865a8a8b6) = box12263_12_gram36_run0 :=
  box12263_12_gram36_run0_eq

def box12263_12_gram36 : Tree 12 := .close 18 0x321032a8219772b6b29682b5b98595629271213032a872b6b286a286826565b865a8a8b6
private theorem box12263_12_gram36_checked : box12263_12_gram36.checkToFrom row12263Orientation.signs (fun _ => false) box12263_12_gram35_left = true :=
  Tree.checkToFrom_close_eq box12263_12_gram36_run (by decide +kernel)

private def box12263_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_12_gram35_right.bind (run row12263Orientation.signs 30 0x321032a821977296a28682b5917482a392712130321032a8219772b697a6b286a286928682b5b2a58265a5b365b853b865a8b387a9b6a8b687b6b985))).map Grid.toRows)
private def box12263_12_gram37_run0 : Option (Grid 12) := box12263_12_gram37_run0Rows.map Grid.ofRows
private theorem box12263_12_gram37_run0_eq : (box12263_12_gram35_right.bind (run row12263Orientation.signs 30 0x321032a821977296a28682b5917482a392712130321032a8219772b697a6b286a286928682b5b2a58265a5b365b853b865a8b387a9b6a8b687b6b985)) = box12263_12_gram37_run0 := by decide +kernel

private theorem box12263_12_gram37_run : box12263_12_gram35_right.bind (run row12263Orientation.signs 30 0x321032a821977296a28682b5917482a392712130321032a8219772b697a6b286a286928682b5b2a58265a5b365b853b865a8b387a9b6a8b687b6b985) = box12263_12_gram37_run0 :=
  box12263_12_gram37_run0_eq

def box12263_12_gram37 : Tree 12 := .close 30 0x321032a821977296a28682b5917482a392712130321032a8219772b697a6b286a286928682b5b2a58265a5b365b853b865a8b387a9b6a8b687b6b985
private theorem box12263_12_gram37_checked : box12263_12_gram37.checkToFrom row12263Orientation.signs (fun _ => false) box12263_12_gram35_right = true :=
  Tree.checkToFrom_close_eq box12263_12_gram37_run (by decide +kernel)

def box12263_12_gram35 : Tree 12 := .split 10 0x917497a6a9b6b985a9b7a5869586b98565b89586 8 11 (-140339654262072) box12263_12_gram36 box12263_12_gram37
private theorem box12263_12_gram35_checked : box12263_12_gram35.checkToFrom row12263Orientation.signs (fun _ => false) box12263_12_gram31_right = true :=
  Tree.checkToFrom_split_eq box12263_12_gram35_run box12263_12_gram35_left_eq box12263_12_gram35_right_eq box12263_12_gram36_checked box12263_12_gram37_checked

def box12263_12_gram31 : Tree 12 := .split 5 0x65a8a8b665b8a8b787b6 6 8 (-49338460039981) box12263_12_gram32 box12263_12_gram35
private theorem box12263_12_gram31_checked : box12263_12_gram31.checkToFrom row12263Orientation.signs (fun _ => false) box12263_12_gram15_right = true :=
  Tree.checkToFrom_split_eq box12263_12_gram31_run box12263_12_gram31_left_eq box12263_12_gram31_right_eq box12263_12_gram32_checked box12263_12_gram35_checked

def box12263_12_gram15 : Tree 12 := .split 0 0x0 8 11 (-163089952817595) box12263_12_gram16 box12263_12_gram31
private theorem box12263_12_gram15_checked : box12263_12_gram15.checkToFrom row12263Orientation.signs (fun _ => false) box12263_12_gram7_right = true :=
  Tree.checkToFrom_split_eq box12263_12_gram15_run box12263_12_gram15_left_eq box12263_12_gram15_right_eq box12263_12_gram16_checked box12263_12_gram31_checked

def box12263_12_gram7 : Tree 12 := .split 0 0x0 6 8 (-72088758595504) box12263_12_gram8 box12263_12_gram15
private theorem box12263_12_gram7_checked : box12263_12_gram7.checkToFrom row12263Orientation.signs (fun _ => false) box12263_12_gram6_left = true :=
  Tree.checkToFrom_split_eq box12263_12_gram7_run box12263_12_gram7_left_eq box12263_12_gram7_right_eq box12263_12_gram8_checked box12263_12_gram15_checked

private theorem box12263_12_gram38_run : box12263_12_gram6_right.bind (run row12263Orientation.signs 0 0x0) = box12263_12_gram6_right :=
  run_from_zero row12263Orientation.signs 0 box12263_12_gram6_right

private def box12263_12_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_12_gram6_right 0 0 6 8 (-72088758595504) false).map Grid.toRows)
private def box12263_12_gram38_left : Option (Grid 12) := box12263_12_gram38_leftRows.map Grid.ofRows
private theorem box12263_12_gram38_left_eq : splitChild? row12263Orientation.signs box12263_12_gram6_right 0 0 6 8 (-72088758595504) false = box12263_12_gram38_left := by decide +kernel

private def box12263_12_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_12_gram6_right 0 0 6 8 (-72088758595504) true).map Grid.toRows)
private def box12263_12_gram38_right : Option (Grid 12) := box12263_12_gram38_rightRows.map Grid.ofRows
private theorem box12263_12_gram38_right_eq : splitChild? row12263Orientation.signs box12263_12_gram6_right 0 0 6 8 (-72088758595504) true = box12263_12_gram38_right := by decide +kernel

private def box12263_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_12_gram38_left.bind (run row12263Orientation.signs 2 0xa8b787b6))).map Grid.toRows)
private def box12263_12_gram39_run0 : Option (Grid 12) := box12263_12_gram39_run0Rows.map Grid.ofRows
private theorem box12263_12_gram39_run0_eq : (box12263_12_gram38_left.bind (run row12263Orientation.signs 2 0xa8b787b6)) = box12263_12_gram39_run0 := by decide +kernel

private theorem box12263_12_gram39_run : box12263_12_gram38_left.bind (run row12263Orientation.signs 2 0xa8b787b6) = box12263_12_gram39_run0 :=
  box12263_12_gram39_run0_eq

private def box12263_12_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_12_gram39_run0 0 0 8 11 (-72088758595504) false).map Grid.toRows)
private def box12263_12_gram39_left : Option (Grid 12) := box12263_12_gram39_leftRows.map Grid.ofRows
private theorem box12263_12_gram39_left_eq : splitChild? row12263Orientation.signs box12263_12_gram39_run0 0 0 8 11 (-72088758595504) false = box12263_12_gram39_left := by decide +kernel

private def box12263_12_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_12_gram39_run0 0 0 8 11 (-72088758595504) true).map Grid.toRows)
private def box12263_12_gram39_right : Option (Grid 12) := box12263_12_gram39_rightRows.map Grid.ofRows
private theorem box12263_12_gram39_right_eq : splitChild? row12263Orientation.signs box12263_12_gram39_run0 0 0 8 11 (-72088758595504) true = box12263_12_gram39_right := by decide +kernel

private def box12263_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_12_gram39_left.bind (run row12263Orientation.signs 1 0xa8b6))).map Grid.toRows)
private def box12263_12_gram40_run0 : Option (Grid 12) := box12263_12_gram40_run0Rows.map Grid.ofRows
private theorem box12263_12_gram40_run0_eq : (box12263_12_gram39_left.bind (run row12263Orientation.signs 1 0xa8b6)) = box12263_12_gram40_run0 := by decide +kernel

private theorem box12263_12_gram40_run : box12263_12_gram39_left.bind (run row12263Orientation.signs 1 0xa8b6) = box12263_12_gram40_run0 :=
  box12263_12_gram40_run0_eq

private def box12263_12_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_12_gram40_run0 0 0 6 8 (-94839057151027) false).map Grid.toRows)
private def box12263_12_gram40_left : Option (Grid 12) := box12263_12_gram40_leftRows.map Grid.ofRows
private theorem box12263_12_gram40_left_eq : splitChild? row12263Orientation.signs box12263_12_gram40_run0 0 0 6 8 (-94839057151027) false = box12263_12_gram40_left := by decide +kernel

private def box12263_12_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_12_gram40_run0 0 0 6 8 (-94839057151027) true).map Grid.toRows)
private def box12263_12_gram40_right : Option (Grid 12) := box12263_12_gram40_rightRows.map Grid.ofRows
private theorem box12263_12_gram40_right_eq : splitChild? row12263Orientation.signs box12263_12_gram40_run0 0 0 6 8 (-94839057151027) true = box12263_12_gram40_right := by decide +kernel

private def box12263_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_12_gram40_left.bind (run row12263Orientation.signs 9 0x64a9649884b7b497a9b687b6b8a6a896b986))).map Grid.toRows)
private def box12263_12_gram41_run0 : Option (Grid 12) := box12263_12_gram41_run0Rows.map Grid.ofRows
private theorem box12263_12_gram41_run0_eq : (box12263_12_gram40_left.bind (run row12263Orientation.signs 9 0x64a9649884b7b497a9b687b6b8a6a896b986)) = box12263_12_gram41_run0 := by decide +kernel

private theorem box12263_12_gram41_run : box12263_12_gram40_left.bind (run row12263Orientation.signs 9 0x64a9649884b7b497a9b687b6b8a6a896b986) = box12263_12_gram41_run0 :=
  box12263_12_gram41_run0_eq

def box12263_12_gram41 : Tree 12 := .close 9 0x64a9649884b7b497a9b687b6b8a6a896b986
private theorem box12263_12_gram41_checked : box12263_12_gram41.checkToFrom row12263Orientation.signs (fun _ => false) box12263_12_gram40_left = true :=
  Tree.checkToFrom_close_eq box12263_12_gram41_run (by decide +kernel)

private def box12263_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_12_gram40_right.bind (run row12263Orientation.signs 9 0xa694649884b7b497a9b687b687a6a896b986))).map Grid.toRows)
private def box12263_12_gram42_run0 : Option (Grid 12) := box12263_12_gram42_run0Rows.map Grid.ofRows
private theorem box12263_12_gram42_run0_eq : (box12263_12_gram40_right.bind (run row12263Orientation.signs 9 0xa694649884b7b497a9b687b687a6a896b986)) = box12263_12_gram42_run0 := by decide +kernel

private theorem box12263_12_gram42_run : box12263_12_gram40_right.bind (run row12263Orientation.signs 9 0xa694649884b7b497a9b687b687a6a896b986) = box12263_12_gram42_run0 :=
  box12263_12_gram42_run0_eq

def box12263_12_gram42 : Tree 12 := .close 9 0xa694649884b7b497a9b687b687a6a896b986
private theorem box12263_12_gram42_checked : box12263_12_gram42.checkToFrom row12263Orientation.signs (fun _ => false) box12263_12_gram40_right = true :=
  Tree.checkToFrom_close_eq box12263_12_gram42_run (by decide +kernel)

def box12263_12_gram40 : Tree 12 := .split 1 0xa8b6 6 8 (-94839057151027) box12263_12_gram41 box12263_12_gram42
private theorem box12263_12_gram40_checked : box12263_12_gram40.checkToFrom row12263Orientation.signs (fun _ => false) box12263_12_gram39_left = true :=
  Tree.checkToFrom_split_eq box12263_12_gram40_run box12263_12_gram40_left_eq box12263_12_gram40_right_eq box12263_12_gram41_checked box12263_12_gram42_checked

private def box12263_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_12_gram39_right.bind (run row12263Orientation.signs 4 0xa896a9b6a8b6b986))).map Grid.toRows)
private def box12263_12_gram43_run0 : Option (Grid 12) := box12263_12_gram43_run0Rows.map Grid.ofRows
private theorem box12263_12_gram43_run0_eq : (box12263_12_gram39_right.bind (run row12263Orientation.signs 4 0xa896a9b6a8b6b986)) = box12263_12_gram43_run0 := by decide +kernel

private theorem box12263_12_gram43_run : box12263_12_gram39_right.bind (run row12263Orientation.signs 4 0xa896a9b6a8b6b986) = box12263_12_gram43_run0 :=
  box12263_12_gram43_run0_eq

def box12263_12_gram43 : Tree 12 := .close 4 0xa896a9b6a8b6b986
private theorem box12263_12_gram43_checked : box12263_12_gram43.checkToFrom row12263Orientation.signs (fun _ => false) box12263_12_gram39_right = true :=
  Tree.checkToFrom_close_eq box12263_12_gram43_run (by decide +kernel)

def box12263_12_gram39 : Tree 12 := .split 2 0xa8b787b6 8 11 (-72088758595504) box12263_12_gram40 box12263_12_gram43
private theorem box12263_12_gram39_checked : box12263_12_gram39.checkToFrom row12263Orientation.signs (fun _ => false) box12263_12_gram38_left = true :=
  Tree.checkToFrom_split_eq box12263_12_gram39_run box12263_12_gram39_left_eq box12263_12_gram39_right_eq box12263_12_gram40_checked box12263_12_gram43_checked

private def box12263_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_12_gram38_right.bind (run row12263Orientation.signs 2 0xa8b787b6))).map Grid.toRows)
private def box12263_12_gram44_run0 : Option (Grid 12) := box12263_12_gram44_run0Rows.map Grid.ofRows
private theorem box12263_12_gram44_run0_eq : (box12263_12_gram38_right.bind (run row12263Orientation.signs 2 0xa8b787b6)) = box12263_12_gram44_run0 := by decide +kernel

private theorem box12263_12_gram44_run : box12263_12_gram38_right.bind (run row12263Orientation.signs 2 0xa8b787b6) = box12263_12_gram44_run0 :=
  box12263_12_gram44_run0_eq

private def box12263_12_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_12_gram44_run0 0 0 8 11 (-72088758595504) false).map Grid.toRows)
private def box12263_12_gram44_left : Option (Grid 12) := box12263_12_gram44_leftRows.map Grid.ofRows
private theorem box12263_12_gram44_left_eq : splitChild? row12263Orientation.signs box12263_12_gram44_run0 0 0 8 11 (-72088758595504) false = box12263_12_gram44_left := by decide +kernel

private def box12263_12_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_12_gram44_run0 0 0 8 11 (-72088758595504) true).map Grid.toRows)
private def box12263_12_gram44_right : Option (Grid 12) := box12263_12_gram44_rightRows.map Grid.ofRows
private theorem box12263_12_gram44_right_eq : splitChild? row12263Orientation.signs box12263_12_gram44_run0 0 0 8 11 (-72088758595504) true = box12263_12_gram44_right := by decide +kernel

private def box12263_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_12_gram44_left.bind (run row12263Orientation.signs 1 0xa8b6))).map Grid.toRows)
private def box12263_12_gram45_run0 : Option (Grid 12) := box12263_12_gram45_run0Rows.map Grid.ofRows
private theorem box12263_12_gram45_run0_eq : (box12263_12_gram44_left.bind (run row12263Orientation.signs 1 0xa8b6)) = box12263_12_gram45_run0 := by decide +kernel

private theorem box12263_12_gram45_run : box12263_12_gram44_left.bind (run row12263Orientation.signs 1 0xa8b6) = box12263_12_gram45_run0 :=
  box12263_12_gram45_run0_eq

private def box12263_12_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_12_gram45_run0 0 0 6 8 (-49338460039981) false).map Grid.toRows)
private def box12263_12_gram45_left : Option (Grid 12) := box12263_12_gram45_leftRows.map Grid.ofRows
private theorem box12263_12_gram45_left_eq : splitChild? row12263Orientation.signs box12263_12_gram45_run0 0 0 6 8 (-49338460039981) false = box12263_12_gram45_left := by decide +kernel

private def box12263_12_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_12_gram45_run0 0 0 6 8 (-49338460039981) true).map Grid.toRows)
private def box12263_12_gram45_right : Option (Grid 12) := box12263_12_gram45_rightRows.map Grid.ofRows
private theorem box12263_12_gram45_right_eq : splitChild? row12263Orientation.signs box12263_12_gram45_run0 0 0 6 8 (-49338460039981) true = box12263_12_gram45_right := by decide +kernel

private def box12263_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_12_gram45_left.bind (run row12263Orientation.signs 32 0x86418160612064ba86b984b981b961b960b990b8b098b497b1976197219797b672b684a6b896b296b986b08691749271b041903174ba86b993b8b4976497b397b19772b6b9a6b8a697a6a896a986b28682b5826565b8a9b6b896a896b2a5b985a9b7b896a5869586b98565b865a8b896b985b8a6a896958665b865a8a9b7b387b8a687a6a896b985a9b79586b98565a8a896a9869586b183817365b865a8a8b687b6a896a986))).map Grid.toRows)
private def box12263_12_gram46_run0 : Option (Grid 12) := box12263_12_gram46_run0Rows.map Grid.ofRows
private theorem box12263_12_gram46_run0_eq : (box12263_12_gram45_left.bind (run row12263Orientation.signs 32 0x86418160612064ba86b984b981b961b960b990b8b098b497b1976197219797b672b684a6b896b296b986b08691749271b041903174ba86b993b8b4976497b397b19772b6b9a6b8a697a6a896a986b28682b5826565b8a9b6b896a896b2a5b985a9b7b896a5869586b98565b865a8b896b985b8a6a896958665b865a8a9b7b387b8a687a6a896b985a9b79586b98565a8a896a9869586b183817365b865a8a8b687b6a896a986)) = box12263_12_gram46_run0 := by decide +kernel

private def box12263_12_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_12_gram46_run0.bind (run row12263Orientation.signs 32 0x86418160612064ba86b984b981b961b960b990b8b098b497b1976197219797b672b684a6b896b296b986b08691749271b041903174ba86b993b8b4976497b397b19772b6b9a6b8a697a6a896a986b28682b5826565b8a9b6b896a896b2a5b985a9b7b896a586))).map Grid.toRows)
private def box12263_12_gram46_run32 : Option (Grid 12) := box12263_12_gram46_run32Rows.map Grid.ofRows
private theorem box12263_12_gram46_run32_eq : (box12263_12_gram46_run0.bind (run row12263Orientation.signs 32 0x86418160612064ba86b984b981b961b960b990b8b098b497b1976197219797b672b684a6b896b296b986b08691749271b041903174ba86b993b8b4976497b397b19772b6b9a6b8a697a6a896a986b28682b5826565b8a9b6b896a896b2a5b985a9b7b896a586)) = box12263_12_gram46_run32 := by decide +kernel

private def box12263_12_gram46_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_12_gram46_run32.bind (run row12263Orientation.signs 19 0x86418160612064ba86b984b981b961b960b990b8b098b497b1976197219797b672b684a6b896))).map Grid.toRows)
private def box12263_12_gram46_run64 : Option (Grid 12) := box12263_12_gram46_run64Rows.map Grid.ofRows
private theorem box12263_12_gram46_run64_eq : (box12263_12_gram46_run32.bind (run row12263Orientation.signs 19 0x86418160612064ba86b984b981b961b960b990b8b098b497b1976197219797b672b684a6b896)) = box12263_12_gram46_run64 := by decide +kernel

private theorem box12263_12_gram46_run : box12263_12_gram45_left.bind (run row12263Orientation.signs 83 0x86418160612064ba86b984b981b961b960b990b8b098b497b1976197219797b672b684a6b896b296b986b08691749271b041903174ba86b993b8b4976497b397b19772b6b9a6b8a697a6a896a986b28682b5826565b8a9b6b896a896b2a5b985a9b7b896a5869586b98565b865a8b896b985b8a6a896958665b865a8a9b7b387b8a687a6a896b985a9b79586b98565a8a896a9869586b183817365b865a8a8b687b6a896a986) = box12263_12_gram46_run64 :=
  run_from_eq row12263Orientation.signs 32 51 0x86418160612064ba86b984b981b961b960b990b8b098b497b1976197219797b672b684a6b896b296b986b08691749271b041903174ba86b993b8b4976497b397b19772b6b9a6b8a697a6a896a986b28682b5826565b8a9b6b896a896b2a5b985a9b7b896a5869586b98565b865a8b896b985b8a6a896958665b865a8a9b7b387b8a687a6a896b985a9b79586b98565a8a896a9869586b183817365b865a8a8b687b6a896a986 box12263_12_gram46_run0_eq (run_from_eq row12263Orientation.signs 32 19 0x86418160612064ba86b984b981b961b960b990b8b098b497b1976197219797b672b684a6b896b296b986b08691749271b041903174ba86b993b8b4976497b397b19772b6b9a6b8a697a6a896a986b28682b5826565b8a9b6b896a896b2a5b985a9b7b896a586 box12263_12_gram46_run32_eq (box12263_12_gram46_run64_eq))

def box12263_12_gram46 : Tree 12 := .close 83 0x86418160612064ba86b984b981b961b960b990b8b098b497b1976197219797b672b684a6b896b296b986b08691749271b041903174ba86b993b8b4976497b397b19772b6b9a6b8a697a6a896a986b28682b5826565b8a9b6b896a896b2a5b985a9b7b896a5869586b98565b865a8b896b985b8a6a896958665b865a8a9b7b387b8a687a6a896b985a9b79586b98565a8a896a9869586b183817365b865a8a8b687b6a896a986
private theorem box12263_12_gram46_checked : box12263_12_gram46.checkToFrom row12263Orientation.signs (fun _ => false) box12263_12_gram45_left = true :=
  Tree.checkToFrom_close_eq box12263_12_gram46_run (by decide +kernel)

private def box12263_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_12_gram45_right.bind (run row12263Orientation.signs 11 0x4391917497a6a9b6b985a986a586958665b865a8a8b6))).map Grid.toRows)
private def box12263_12_gram47_run0 : Option (Grid 12) := box12263_12_gram47_run0Rows.map Grid.ofRows
private theorem box12263_12_gram47_run0_eq : (box12263_12_gram45_right.bind (run row12263Orientation.signs 11 0x4391917497a6a9b6b985a986a586958665b865a8a8b6)) = box12263_12_gram47_run0 := by decide +kernel

private theorem box12263_12_gram47_run : box12263_12_gram45_right.bind (run row12263Orientation.signs 11 0x4391917497a6a9b6b985a986a586958665b865a8a8b6) = box12263_12_gram47_run0 :=
  box12263_12_gram47_run0_eq

private def box12263_12_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_12_gram47_run0 0 0 8 11 (-94839057151027) false).map Grid.toRows)
private def box12263_12_gram47_left : Option (Grid 12) := box12263_12_gram47_leftRows.map Grid.ofRows
private theorem box12263_12_gram47_left_eq : splitChild? row12263Orientation.signs box12263_12_gram47_run0 0 0 8 11 (-94839057151027) false = box12263_12_gram47_left := by decide +kernel

private def box12263_12_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_12_gram47_run0 0 0 8 11 (-94839057151027) true).map Grid.toRows)
private def box12263_12_gram47_right : Option (Grid 12) := box12263_12_gram47_rightRows.map Grid.ofRows
private theorem box12263_12_gram47_right_eq : splitChild? row12263Orientation.signs box12263_12_gram47_run0 0 0 8 11 (-94839057151027) true = box12263_12_gram47_right := by decide +kernel

private def box12263_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_12_gram47_left.bind (run row12263Orientation.signs 32 0x97212130321032b8219772b6b28682b5b2a591748273927121303210219772b697a6a586b286928682b5b2a58265a5b365b853b865a8b387a9b6a8b687b6b985))).map Grid.toRows)
private def box12263_12_gram48_run0 : Option (Grid 12) := box12263_12_gram48_run0Rows.map Grid.ofRows
private theorem box12263_12_gram48_run0_eq : (box12263_12_gram47_left.bind (run row12263Orientation.signs 32 0x97212130321032b8219772b6b28682b5b2a591748273927121303210219772b697a6a586b286928682b5b2a58265a5b365b853b865a8b387a9b6a8b687b6b985)) = box12263_12_gram48_run0 := by decide +kernel

private theorem box12263_12_gram48_run : box12263_12_gram47_left.bind (run row12263Orientation.signs 32 0x97212130321032b8219772b6b28682b5b2a591748273927121303210219772b697a6a586b286928682b5b2a58265a5b365b853b865a8b387a9b6a8b687b6b985) = box12263_12_gram48_run0 :=
  box12263_12_gram48_run0_eq

def box12263_12_gram48 : Tree 12 := .close 32 0x97212130321032b8219772b6b28682b5b2a591748273927121303210219772b697a6a586b286928682b5b2a58265a5b365b853b865a8b387a9b6a8b687b6b985
private theorem box12263_12_gram48_checked : box12263_12_gram48.checkToFrom row12263Orientation.signs (fun _ => false) box12263_12_gram47_left = true :=
  Tree.checkToFrom_close_eq box12263_12_gram48_run (by decide +kernel)

private def box12263_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_12_gram47_right.bind (run row12263Orientation.signs 32 0x813080a6a086a0948193a0b29062a042603292314231903140312130431032104297219772969174923140312130431032104397219772b697a6b2964296927140312130431032102197a9b672b6b28682b5b2a5b98591749271403121304310321064974397219772b697a6a5869586b286928682b5b2a58265a5b34031431064a965b893b863b853b8b387a9b6a8b687b6b086b985b0854031))).map Grid.toRows)
private def box12263_12_gram49_run0 : Option (Grid 12) := box12263_12_gram49_run0Rows.map Grid.ofRows
private theorem box12263_12_gram49_run0_eq : (box12263_12_gram47_right.bind (run row12263Orientation.signs 32 0x813080a6a086a0948193a0b29062a042603292314231903140312130431032104297219772969174923140312130431032104397219772b697a6b2964296927140312130431032102197a9b672b6b28682b5b2a5b98591749271403121304310321064974397219772b697a6a5869586b286928682b5b2a58265a5b34031431064a965b893b863b853b8b387a9b6a8b687b6b086b985b0854031)) = box12263_12_gram49_run0 := by decide +kernel

private def box12263_12_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_12_gram49_run0.bind (run row12263Orientation.signs 32 0x813080a6a086a0948193a0b29062a042603292314231903140312130431032104297219772969174923140312130431032104397219772b697a6b2964296927140312130431032102197a9b672b6b28682b5b2a5b98591749271))).map Grid.toRows)
private def box12263_12_gram49_run32 : Option (Grid 12) := box12263_12_gram49_run32Rows.map Grid.ofRows
private theorem box12263_12_gram49_run32_eq : (box12263_12_gram49_run0.bind (run row12263Orientation.signs 32 0x813080a6a086a0948193a0b29062a042603292314231903140312130431032104297219772969174923140312130431032104397219772b697a6b2964296927140312130431032102197a9b672b6b28682b5b2a5b98591749271)) = box12263_12_gram49_run32 := by decide +kernel

private def box12263_12_gram49_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_12_gram49_run32.bind (run row12263Orientation.signs 13 0x813080a6a086a0948193a0b29062a04260329231423190314031))).map Grid.toRows)
private def box12263_12_gram49_run64 : Option (Grid 12) := box12263_12_gram49_run64Rows.map Grid.ofRows
private theorem box12263_12_gram49_run64_eq : (box12263_12_gram49_run32.bind (run row12263Orientation.signs 13 0x813080a6a086a0948193a0b29062a04260329231423190314031)) = box12263_12_gram49_run64 := by decide +kernel

private theorem box12263_12_gram49_run : box12263_12_gram47_right.bind (run row12263Orientation.signs 77 0x813080a6a086a0948193a0b29062a042603292314231903140312130431032104297219772969174923140312130431032104397219772b697a6b2964296927140312130431032102197a9b672b6b28682b5b2a5b98591749271403121304310321064974397219772b697a6a5869586b286928682b5b2a58265a5b34031431064a965b893b863b853b8b387a9b6a8b687b6b086b985b0854031) = box12263_12_gram49_run64 :=
  run_from_eq row12263Orientation.signs 32 45 0x813080a6a086a0948193a0b29062a042603292314231903140312130431032104297219772969174923140312130431032104397219772b697a6b2964296927140312130431032102197a9b672b6b28682b5b2a5b98591749271403121304310321064974397219772b697a6a5869586b286928682b5b2a58265a5b34031431064a965b893b863b853b8b387a9b6a8b687b6b086b985b0854031 box12263_12_gram49_run0_eq (run_from_eq row12263Orientation.signs 32 13 0x813080a6a086a0948193a0b29062a042603292314231903140312130431032104297219772969174923140312130431032104397219772b697a6b2964296927140312130431032102197a9b672b6b28682b5b2a5b98591749271 box12263_12_gram49_run32_eq (box12263_12_gram49_run64_eq))

def box12263_12_gram49 : Tree 12 := .close 77 0x813080a6a086a0948193a0b29062a042603292314231903140312130431032104297219772969174923140312130431032104397219772b697a6b2964296927140312130431032102197a9b672b6b28682b5b2a5b98591749271403121304310321064974397219772b697a6a5869586b286928682b5b2a58265a5b34031431064a965b893b863b853b8b387a9b6a8b687b6b086b985b0854031
private theorem box12263_12_gram49_checked : box12263_12_gram49.checkToFrom row12263Orientation.signs (fun _ => false) box12263_12_gram47_right = true :=
  Tree.checkToFrom_close_eq box12263_12_gram49_run (by decide +kernel)

def box12263_12_gram47 : Tree 12 := .split 11 0x4391917497a6a9b6b985a986a586958665b865a8a8b6 8 11 (-94839057151027) box12263_12_gram48 box12263_12_gram49
private theorem box12263_12_gram47_checked : box12263_12_gram47.checkToFrom row12263Orientation.signs (fun _ => false) box12263_12_gram45_right = true :=
  Tree.checkToFrom_split_eq box12263_12_gram47_run box12263_12_gram47_left_eq box12263_12_gram47_right_eq box12263_12_gram48_checked box12263_12_gram49_checked

def box12263_12_gram45 : Tree 12 := .split 1 0xa8b6 6 8 (-49338460039981) box12263_12_gram46 box12263_12_gram47
private theorem box12263_12_gram45_checked : box12263_12_gram45.checkToFrom row12263Orientation.signs (fun _ => false) box12263_12_gram44_left = true :=
  Tree.checkToFrom_split_eq box12263_12_gram45_run box12263_12_gram45_left_eq box12263_12_gram45_right_eq box12263_12_gram46_checked box12263_12_gram47_checked

private def box12263_12_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_12_gram44_right.bind (run row12263Orientation.signs 4 0xa586a8b6b085b083))).map Grid.toRows)
private def box12263_12_gram50_run0 : Option (Grid 12) := box12263_12_gram50_run0Rows.map Grid.ofRows
private theorem box12263_12_gram50_run0_eq : (box12263_12_gram44_right.bind (run row12263Orientation.signs 4 0xa586a8b6b085b083)) = box12263_12_gram50_run0 := by decide +kernel

private theorem box12263_12_gram50_run : box12263_12_gram44_right.bind (run row12263Orientation.signs 4 0xa586a8b6b085b083) = box12263_12_gram50_run0 :=
  box12263_12_gram50_run0_eq

private def box12263_12_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_12_gram50_run0 0 0 6 8 (-49338460039981) false).map Grid.toRows)
private def box12263_12_gram50_left : Option (Grid 12) := box12263_12_gram50_leftRows.map Grid.ofRows
private theorem box12263_12_gram50_left_eq : splitChild? row12263Orientation.signs box12263_12_gram50_run0 0 0 6 8 (-49338460039981) false = box12263_12_gram50_left := by decide +kernel

private def box12263_12_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_12_gram50_run0 0 0 6 8 (-49338460039981) true).map Grid.toRows)
private def box12263_12_gram50_right : Option (Grid 12) := box12263_12_gram50_rightRows.map Grid.ofRows
private theorem box12263_12_gram50_right_eq : splitChild? row12263Orientation.signs box12263_12_gram50_run0 0 0 6 8 (-49338460039981) true = box12263_12_gram50_right := by decide +kernel

private def box12263_12_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_12_gram50_left.bind (run row12263Orientation.signs 3 0xb8a6a896a986))).map Grid.toRows)
private def box12263_12_gram51_run0 : Option (Grid 12) := box12263_12_gram51_run0Rows.map Grid.ofRows
private theorem box12263_12_gram51_run0_eq : (box12263_12_gram50_left.bind (run row12263Orientation.signs 3 0xb8a6a896a986)) = box12263_12_gram51_run0 := by decide +kernel

private theorem box12263_12_gram51_run : box12263_12_gram50_left.bind (run row12263Orientation.signs 3 0xb8a6a896a986) = box12263_12_gram51_run0 :=
  box12263_12_gram51_run0_eq

def box12263_12_gram51 : Tree 12 := .close 3 0xb8a6a896a986
private theorem box12263_12_gram51_checked : box12263_12_gram51.checkToFrom row12263Orientation.signs (fun _ => false) box12263_12_gram50_left = true :=
  Tree.checkToFrom_close_eq box12263_12_gram51_run (by decide +kernel)

private def box12263_12_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_12_gram50_right.bind (run row12263Orientation.signs 32 0xa18661a581a4a894a1948194a98491745174814384a274a254a243a251a2a372a1729172613242719231432121306120321060b8549842972197b087a286728687b582b5b2a58265a89484a02130321075ba93b863b892b8a5b765b72197b38775b672b6b286a2869286a08687b582b5b2a582654031213043104210321075baa5b765b7219775b672b69586b286a286928682b5b2a540312130431075baa5b765b77091403132a0849075baa5b7439782a6a0837083a0b29062903175ba75b865b893b860b8b387a8b687b6a896b986a986a586a2869286b08682b5b2a5))).map Grid.toRows)
private def box12263_12_gram52_run0 : Option (Grid 12) := box12263_12_gram52_run0Rows.map Grid.ofRows
private theorem box12263_12_gram52_run0_eq : (box12263_12_gram50_right.bind (run row12263Orientation.signs 32 0xa18661a581a4a894a1948194a98491745174814384a274a254a243a251a2a372a1729172613242719231432121306120321060b8549842972197b087a286728687b582b5b2a58265a89484a02130321075ba93b863b892b8a5b765b72197b38775b672b6b286a2869286a08687b582b5b2a582654031213043104210321075baa5b765b7219775b672b69586b286a286928682b5b2a540312130431075baa5b765b77091403132a0849075baa5b7439782a6a0837083a0b29062903175ba75b865b893b860b8b387a8b687b6a896b986a986a586a2869286b08682b5b2a5)) = box12263_12_gram52_run0 := by decide +kernel

private def box12263_12_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_12_gram52_run0.bind (run row12263Orientation.signs 32 0xa18661a581a4a894a1948194a98491745174814384a274a254a243a251a2a372a1729172613242719231432121306120321060b8549842972197b087a286728687b582b5b2a58265a89484a02130321075ba93b863b892b8a5b765b72197b38775b672b6b286a2869286a08687b582b5b2a582654031213043104210321075baa5b765b7219775b672b69586b286a286928682b5b2a540312130431075ba))).map Grid.toRows)
private def box12263_12_gram52_run32 : Option (Grid 12) := box12263_12_gram52_run32Rows.map Grid.ofRows
private theorem box12263_12_gram52_run32_eq : (box12263_12_gram52_run0.bind (run row12263Orientation.signs 32 0xa18661a581a4a894a1948194a98491745174814384a274a254a243a251a2a372a1729172613242719231432121306120321060b8549842972197b087a286728687b582b5b2a58265a89484a02130321075ba93b863b892b8a5b765b72197b38775b672b6b286a2869286a08687b582b5b2a582654031213043104210321075baa5b765b7219775b672b69586b286a286928682b5b2a540312130431075ba)) = box12263_12_gram52_run32 := by decide +kernel

private def box12263_12_gram52_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_12_gram52_run32.bind (run row12263Orientation.signs 32 0xa18661a581a4a894a1948194a98491745174814384a274a254a243a251a2a372a1729172613242719231432121306120321060b8549842972197b087a286728687b582b5b2a58265a89484a02130321075ba93b863b892b8a5b765b72197))).map Grid.toRows)
private def box12263_12_gram52_run64 : Option (Grid 12) := box12263_12_gram52_run64Rows.map Grid.ofRows
private theorem box12263_12_gram52_run64_eq : (box12263_12_gram52_run32.bind (run row12263Orientation.signs 32 0xa18661a581a4a894a1948194a98491745174814384a274a254a243a251a2a372a1729172613242719231432121306120321060b8549842972197b087a286728687b582b5b2a58265a89484a02130321075ba93b863b892b8a5b765b72197)) = box12263_12_gram52_run64 := by decide +kernel

private def box12263_12_gram52_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_12_gram52_run64.bind (run row12263Orientation.signs 15 0xa18661a581a4a894a1948194a98491745174814384a274a254a243a251a2))).map Grid.toRows)
private def box12263_12_gram52_run96 : Option (Grid 12) := box12263_12_gram52_run96Rows.map Grid.ofRows
private theorem box12263_12_gram52_run96_eq : (box12263_12_gram52_run64.bind (run row12263Orientation.signs 15 0xa18661a581a4a894a1948194a98491745174814384a274a254a243a251a2)) = box12263_12_gram52_run96 := by decide +kernel

private theorem box12263_12_gram52_run : box12263_12_gram50_right.bind (run row12263Orientation.signs 111 0xa18661a581a4a894a1948194a98491745174814384a274a254a243a251a2a372a1729172613242719231432121306120321060b8549842972197b087a286728687b582b5b2a58265a89484a02130321075ba93b863b892b8a5b765b72197b38775b672b6b286a2869286a08687b582b5b2a582654031213043104210321075baa5b765b7219775b672b69586b286a286928682b5b2a540312130431075baa5b765b77091403132a0849075baa5b7439782a6a0837083a0b29062903175ba75b865b893b860b8b387a8b687b6a896b986a986a586a2869286b08682b5b2a5) = box12263_12_gram52_run96 :=
  run_from_eq row12263Orientation.signs 32 79 0xa18661a581a4a894a1948194a98491745174814384a274a254a243a251a2a372a1729172613242719231432121306120321060b8549842972197b087a286728687b582b5b2a58265a89484a02130321075ba93b863b892b8a5b765b72197b38775b672b6b286a2869286a08687b582b5b2a582654031213043104210321075baa5b765b7219775b672b69586b286a286928682b5b2a540312130431075baa5b765b77091403132a0849075baa5b7439782a6a0837083a0b29062903175ba75b865b893b860b8b387a8b687b6a896b986a986a586a2869286b08682b5b2a5 box12263_12_gram52_run0_eq (run_from_eq row12263Orientation.signs 32 47 0xa18661a581a4a894a1948194a98491745174814384a274a254a243a251a2a372a1729172613242719231432121306120321060b8549842972197b087a286728687b582b5b2a58265a89484a02130321075ba93b863b892b8a5b765b72197b38775b672b6b286a2869286a08687b582b5b2a582654031213043104210321075baa5b765b7219775b672b69586b286a286928682b5b2a540312130431075ba box12263_12_gram52_run32_eq (run_from_eq row12263Orientation.signs 32 15 0xa18661a581a4a894a1948194a98491745174814384a274a254a243a251a2a372a1729172613242719231432121306120321060b8549842972197b087a286728687b582b5b2a58265a89484a02130321075ba93b863b892b8a5b765b72197 box12263_12_gram52_run64_eq (box12263_12_gram52_run96_eq)))

def box12263_12_gram52 : Tree 12 := .close 111 0xa18661a581a4a894a1948194a98491745174814384a274a254a243a251a2a372a1729172613242719231432121306120321060b8549842972197b087a286728687b582b5b2a58265a89484a02130321075ba93b863b892b8a5b765b72197b38775b672b6b286a2869286a08687b582b5b2a582654031213043104210321075baa5b765b7219775b672b69586b286a286928682b5b2a540312130431075baa5b765b77091403132a0849075baa5b7439782a6a0837083a0b29062903175ba75b865b893b860b8b387a8b687b6a896b986a986a586a2869286b08682b5b2a5
private theorem box12263_12_gram52_checked : box12263_12_gram52.checkToFrom row12263Orientation.signs (fun _ => false) box12263_12_gram50_right = true :=
  Tree.checkToFrom_close_eq box12263_12_gram52_run (by decide +kernel)

def box12263_12_gram50 : Tree 12 := .split 4 0xa586a8b6b085b083 6 8 (-49338460039981) box12263_12_gram51 box12263_12_gram52
private theorem box12263_12_gram50_checked : box12263_12_gram50.checkToFrom row12263Orientation.signs (fun _ => false) box12263_12_gram44_right = true :=
  Tree.checkToFrom_split_eq box12263_12_gram50_run box12263_12_gram50_left_eq box12263_12_gram50_right_eq box12263_12_gram51_checked box12263_12_gram52_checked

def box12263_12_gram44 : Tree 12 := .split 2 0xa8b787b6 8 11 (-72088758595504) box12263_12_gram45 box12263_12_gram50
private theorem box12263_12_gram44_checked : box12263_12_gram44.checkToFrom row12263Orientation.signs (fun _ => false) box12263_12_gram38_right = true :=
  Tree.checkToFrom_split_eq box12263_12_gram44_run box12263_12_gram44_left_eq box12263_12_gram44_right_eq box12263_12_gram45_checked box12263_12_gram50_checked

def box12263_12_gram38 : Tree 12 := .split 0 0x0 6 8 (-72088758595504) box12263_12_gram39 box12263_12_gram44
private theorem box12263_12_gram38_checked : box12263_12_gram38.checkToFrom row12263Orientation.signs (fun _ => false) box12263_12_gram6_right = true :=
  Tree.checkToFrom_split_eq box12263_12_gram38_run box12263_12_gram38_left_eq box12263_12_gram38_right_eq box12263_12_gram39_checked box12263_12_gram44_checked

def box12263_12_gram6 : Tree 12 := .split 0 0x0 8 11 (-117589355706549) box12263_12_gram7 box12263_12_gram38
theorem box12263_12_gram6_checked : box12263_12_gram6.checkToFrom row12263Orientation.signs (fun _ => false) box12263_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box12263_12_gram6_run box12263_12_gram6_left_eq box12263_12_gram6_right_eq box12263_12_gram7_checked box12263_12_gram38_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
