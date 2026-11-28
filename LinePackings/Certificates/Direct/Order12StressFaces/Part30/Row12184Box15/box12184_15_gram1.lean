module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box15.Bounds

/-! # Gram checks for row 12184 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12184_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram0_left.bind (run row12184Orientation.signs 1 0xb052))).map Grid.toRows)
private def box12184_15_gram1_run0 : Option (Grid 12) := box12184_15_gram1_run0Rows.map Grid.ofRows
private theorem box12184_15_gram1_run0_eq : (box12184_15_gram0_left.bind (run row12184Orientation.signs 1 0xb052)) = box12184_15_gram1_run0 := by decide +kernel

private theorem box12184_15_gram1_run : box12184_15_gram0_left.bind (run row12184Orientation.signs 1 0xb052) = box12184_15_gram1_run0 :=
  box12184_15_gram1_run0_eq

private def box12184_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram1_run0 0 0 0 7 (121726370613165) false).map Grid.toRows)
private def box12184_15_gram1_left : Option (Grid 12) := box12184_15_gram1_leftRows.map Grid.ofRows
private theorem box12184_15_gram1_left_eq : splitChild? row12184Orientation.signs box12184_15_gram1_run0 0 0 0 7 (121726370613165) false = box12184_15_gram1_left := by decide +kernel

private def box12184_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram1_run0 0 0 0 7 (121726370613165) true).map Grid.toRows)
private def box12184_15_gram1_right : Option (Grid 12) := box12184_15_gram1_rightRows.map Grid.ofRows
private theorem box12184_15_gram1_right_eq : splitChild? row12184Orientation.signs box12184_15_gram1_run0 0 0 0 7 (121726370613165) true = box12184_15_gram1_right := by decide +kernel

private def box12184_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram1_left.bind (run row12184Orientation.signs 1 0x8570))).map Grid.toRows)
private def box12184_15_gram2_run0 : Option (Grid 12) := box12184_15_gram2_run0Rows.map Grid.ofRows
private theorem box12184_15_gram2_run0_eq : (box12184_15_gram1_left.bind (run row12184Orientation.signs 1 0x8570)) = box12184_15_gram2_run0 := by decide +kernel

private theorem box12184_15_gram2_run : box12184_15_gram1_left.bind (run row12184Orientation.signs 1 0x8570) = box12184_15_gram2_run0 :=
  box12184_15_gram2_run0_eq

private def box12184_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram2_run0 0 0 0 5 (74831993377561) false).map Grid.toRows)
private def box12184_15_gram2_left : Option (Grid 12) := box12184_15_gram2_leftRows.map Grid.ofRows
private theorem box12184_15_gram2_left_eq : splitChild? row12184Orientation.signs box12184_15_gram2_run0 0 0 0 5 (74831993377561) false = box12184_15_gram2_left := by decide +kernel

private def box12184_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram2_run0 0 0 0 5 (74831993377561) true).map Grid.toRows)
private def box12184_15_gram2_right : Option (Grid 12) := box12184_15_gram2_rightRows.map Grid.ofRows
private theorem box12184_15_gram2_right_eq : splitChild? row12184Orientation.signs box12184_15_gram2_run0 0 0 0 5 (74831993377561) true = box12184_15_gram2_right := by decide +kernel

private def box12184_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram2_left.bind (run row12184Orientation.signs 4 0x87b587a585708750))).map Grid.toRows)
private def box12184_15_gram3_run0 : Option (Grid 12) := box12184_15_gram3_run0Rows.map Grid.ofRows
private theorem box12184_15_gram3_run0_eq : (box12184_15_gram2_left.bind (run row12184Orientation.signs 4 0x87b587a585708750)) = box12184_15_gram3_run0 := by decide +kernel

private theorem box12184_15_gram3_run : box12184_15_gram2_left.bind (run row12184Orientation.signs 4 0x87b587a585708750) = box12184_15_gram3_run0 :=
  box12184_15_gram3_run0_eq

def box12184_15_gram3 : Tree 12 := .close 4 0x87b587a585708750
private theorem box12184_15_gram3_checked : box12184_15_gram3.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram2_left = true :=
  Tree.checkToFrom_close_eq box12184_15_gram3_run (by decide +kernel)

private theorem box12184_15_gram4_run : box12184_15_gram2_right.bind (run row12184Orientation.signs 0 0x0) = box12184_15_gram2_right :=
  run_from_zero row12184Orientation.signs 0 box12184_15_gram2_right

private def box12184_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram2_right 0 0 0 7 (77740127095028) false).map Grid.toRows)
private def box12184_15_gram4_left : Option (Grid 12) := box12184_15_gram4_leftRows.map Grid.ofRows
private theorem box12184_15_gram4_left_eq : splitChild? row12184Orientation.signs box12184_15_gram2_right 0 0 0 7 (77740127095028) false = box12184_15_gram4_left := by decide +kernel

private def box12184_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram2_right 0 0 0 7 (77740127095028) true).map Grid.toRows)
private def box12184_15_gram4_right : Option (Grid 12) := box12184_15_gram4_rightRows.map Grid.ofRows
private theorem box12184_15_gram4_right_eq : splitChild? row12184Orientation.signs box12184_15_gram2_right 0 0 0 7 (77740127095028) true = box12184_15_gram4_right := by decide +kernel

private def box12184_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram4_left.bind (run row12184Orientation.signs 6 0xb08787b587a5b07585708730))).map Grid.toRows)
private def box12184_15_gram5_run0 : Option (Grid 12) := box12184_15_gram5_run0Rows.map Grid.ofRows
private theorem box12184_15_gram5_run0_eq : (box12184_15_gram4_left.bind (run row12184Orientation.signs 6 0xb08787b587a5b07585708730)) = box12184_15_gram5_run0 := by decide +kernel

private theorem box12184_15_gram5_run : box12184_15_gram4_left.bind (run row12184Orientation.signs 6 0xb08787b587a5b07585708730) = box12184_15_gram5_run0 :=
  box12184_15_gram5_run0_eq

def box12184_15_gram5 : Tree 12 := .close 6 0xb08787b587a5b07585708730
private theorem box12184_15_gram5_checked : box12184_15_gram5.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram4_left = true :=
  Tree.checkToFrom_close_eq box12184_15_gram5_run (by decide +kernel)

private def box12184_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram4_right.bind (run row12184Orientation.signs 12 0x7530531051a7a18350737053817051705320512032102170))).map Grid.toRows)
private def box12184_15_gram6_run0 : Option (Grid 12) := box12184_15_gram6_run0Rows.map Grid.ofRows
private theorem box12184_15_gram6_run0_eq : (box12184_15_gram4_right.bind (run row12184Orientation.signs 12 0x7530531051a7a18350737053817051705320512032102170)) = box12184_15_gram6_run0 := by decide +kernel

private theorem box12184_15_gram6_run : box12184_15_gram4_right.bind (run row12184Orientation.signs 12 0x7530531051a7a18350737053817051705320512032102170) = box12184_15_gram6_run0 :=
  box12184_15_gram6_run0_eq

def box12184_15_gram6 : Tree 12 := .close 12 0x7530531051a7a18350737053817051705320512032102170
private theorem box12184_15_gram6_checked : box12184_15_gram6.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram4_right = true :=
  Tree.checkToFrom_close_eq box12184_15_gram6_run (by decide +kernel)

def box12184_15_gram4 : Tree 12 := .split 0 0x0 0 7 (77740127095028) box12184_15_gram5 box12184_15_gram6
private theorem box12184_15_gram4_checked : box12184_15_gram4.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box12184_15_gram4_run box12184_15_gram4_left_eq box12184_15_gram4_right_eq box12184_15_gram5_checked box12184_15_gram6_checked

def box12184_15_gram2 : Tree 12 := .split 1 0x8570 0 5 (74831993377561) box12184_15_gram3 box12184_15_gram4
private theorem box12184_15_gram2_checked : box12184_15_gram2.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box12184_15_gram2_run box12184_15_gram2_left_eq box12184_15_gram2_right_eq box12184_15_gram3_checked box12184_15_gram4_checked

private theorem box12184_15_gram7_run : box12184_15_gram1_right.bind (run row12184Orientation.signs 0 0x0) = box12184_15_gram1_right :=
  run_from_zero row12184Orientation.signs 0 box12184_15_gram1_right

private def box12184_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram1_right 0 0 0 5 (74831993377561) false).map Grid.toRows)
private def box12184_15_gram7_left : Option (Grid 12) := box12184_15_gram7_leftRows.map Grid.ofRows
private theorem box12184_15_gram7_left_eq : splitChild? row12184Orientation.signs box12184_15_gram1_right 0 0 0 5 (74831993377561) false = box12184_15_gram7_left := by decide +kernel

private def box12184_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram1_right 0 0 0 5 (74831993377561) true).map Grid.toRows)
private def box12184_15_gram7_right : Option (Grid 12) := box12184_15_gram7_rightRows.map Grid.ofRows
private theorem box12184_15_gram7_right_eq : splitChild? row12184Orientation.signs box12184_15_gram1_right 0 0 0 5 (74831993377561) true = box12184_15_gram7_right := by decide +kernel

private def box12184_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram7_left.bind (run row12184Orientation.signs 3 0x753053105120))).map Grid.toRows)
private def box12184_15_gram8_run0 : Option (Grid 12) := box12184_15_gram8_run0Rows.map Grid.ofRows
private theorem box12184_15_gram8_run0_eq : (box12184_15_gram7_left.bind (run row12184Orientation.signs 3 0x753053105120)) = box12184_15_gram8_run0 := by decide +kernel

private theorem box12184_15_gram8_run : box12184_15_gram7_left.bind (run row12184Orientation.signs 3 0x753053105120) = box12184_15_gram8_run0 :=
  box12184_15_gram8_run0_eq

def box12184_15_gram8 : Tree 12 := .close 3 0x753053105120
private theorem box12184_15_gram8_checked : box12184_15_gram8.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram7_left = true :=
  Tree.checkToFrom_close_eq box12184_15_gram8_run (by decide +kernel)

private def box12184_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram7_right.bind (run row12184Orientation.signs 1 0xa052))).map Grid.toRows)
private def box12184_15_gram9_run0 : Option (Grid 12) := box12184_15_gram9_run0Rows.map Grid.ofRows
private theorem box12184_15_gram9_run0_eq : (box12184_15_gram7_right.bind (run row12184Orientation.signs 1 0xa052)) = box12184_15_gram9_run0 := by decide +kernel

private theorem box12184_15_gram9_run : box12184_15_gram7_right.bind (run row12184Orientation.signs 1 0xa052) = box12184_15_gram9_run0 :=
  box12184_15_gram9_run0_eq

private def box12184_15_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram9_run0 0 0 0 7 (165712614131302) false).map Grid.toRows)
private def box12184_15_gram9_left : Option (Grid 12) := box12184_15_gram9_leftRows.map Grid.ofRows
private theorem box12184_15_gram9_left_eq : splitChild? row12184Orientation.signs box12184_15_gram9_run0 0 0 0 7 (165712614131302) false = box12184_15_gram9_left := by decide +kernel

private def box12184_15_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram9_run0 0 0 0 7 (165712614131302) true).map Grid.toRows)
private def box12184_15_gram9_right : Option (Grid 12) := box12184_15_gram9_rightRows.map Grid.ofRows
private theorem box12184_15_gram9_right_eq : splitChild? row12184Orientation.signs box12184_15_gram9_run0 0 0 0 7 (165712614131302) true = box12184_15_gram9_right := by decide +kernel

private def box12184_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram9_left.bind (run row12184Orientation.signs 5 0x71307053532032102170))).map Grid.toRows)
private def box12184_15_gram10_run0 : Option (Grid 12) := box12184_15_gram10_run0Rows.map Grid.ofRows
private theorem box12184_15_gram10_run0_eq : (box12184_15_gram9_left.bind (run row12184Orientation.signs 5 0x71307053532032102170)) = box12184_15_gram10_run0 := by decide +kernel

private theorem box12184_15_gram10_run : box12184_15_gram9_left.bind (run row12184Orientation.signs 5 0x71307053532032102170) = box12184_15_gram10_run0 :=
  box12184_15_gram10_run0_eq

private def box12184_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram10_run0 0 0 0 5 (97309804089540) false).map Grid.toRows)
private def box12184_15_gram10_left : Option (Grid 12) := box12184_15_gram10_leftRows.map Grid.ofRows
private theorem box12184_15_gram10_left_eq : splitChild? row12184Orientation.signs box12184_15_gram10_run0 0 0 0 5 (97309804089540) false = box12184_15_gram10_left := by decide +kernel

private def box12184_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram10_run0 0 0 0 5 (97309804089540) true).map Grid.toRows)
private def box12184_15_gram10_right : Option (Grid 12) := box12184_15_gram10_rightRows.map Grid.ofRows
private theorem box12184_15_gram10_right_eq : splitChild? row12184Orientation.signs box12184_15_gram10_run0 0 0 0 5 (97309804089540) true = box12184_15_gram10_right := by decide +kernel

private def box12184_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram10_left.bind (run row12184Orientation.signs 2 0x70535370))).map Grid.toRows)
private def box12184_15_gram11_run0 : Option (Grid 12) := box12184_15_gram11_run0Rows.map Grid.ofRows
private theorem box12184_15_gram11_run0_eq : (box12184_15_gram10_left.bind (run row12184Orientation.signs 2 0x70535370)) = box12184_15_gram11_run0 := by decide +kernel

private theorem box12184_15_gram11_run : box12184_15_gram10_left.bind (run row12184Orientation.signs 2 0x70535370) = box12184_15_gram11_run0 :=
  box12184_15_gram11_run0_eq

def box12184_15_gram11 : Tree 12 := .close 2 0x70535370
private theorem box12184_15_gram11_checked : box12184_15_gram11.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram10_left = true :=
  Tree.checkToFrom_close_eq box12184_15_gram11_run (by decide +kernel)

private def box12184_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram10_right.bind (run row12184Orientation.signs 16 0x1053513232515370327072502150513053107053517053205120321021707250))).map Grid.toRows)
private def box12184_15_gram12_run0 : Option (Grid 12) := box12184_15_gram12_run0Rows.map Grid.ofRows
private theorem box12184_15_gram12_run0_eq : (box12184_15_gram10_right.bind (run row12184Orientation.signs 16 0x1053513232515370327072502150513053107053517053205120321021707250)) = box12184_15_gram12_run0 := by decide +kernel

private theorem box12184_15_gram12_run : box12184_15_gram10_right.bind (run row12184Orientation.signs 16 0x1053513232515370327072502150513053107053517053205120321021707250) = box12184_15_gram12_run0 :=
  box12184_15_gram12_run0_eq

def box12184_15_gram12 : Tree 12 := .close 16 0x1053513232515370327072502150513053107053517053205120321021707250
private theorem box12184_15_gram12_checked : box12184_15_gram12.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram10_right = true :=
  Tree.checkToFrom_close_eq box12184_15_gram12_run (by decide +kernel)

def box12184_15_gram10 : Tree 12 := .split 5 0x71307053532032102170 0 5 (97309804089540) box12184_15_gram11 box12184_15_gram12
private theorem box12184_15_gram10_checked : box12184_15_gram10.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram9_left = true :=
  Tree.checkToFrom_split_eq box12184_15_gram10_run box12184_15_gram10_left_eq box12184_15_gram10_right_eq box12184_15_gram11_checked box12184_15_gram12_checked

private theorem box12184_15_gram13_run : box12184_15_gram9_right.bind (run row12184Orientation.signs 0 0x0) = box12184_15_gram9_right :=
  run_from_zero row12184Orientation.signs 0 box12184_15_gram9_right

private def box12184_15_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram9_right 0 0 0 5 (97309804089540) false).map Grid.toRows)
private def box12184_15_gram13_left : Option (Grid 12) := box12184_15_gram13_leftRows.map Grid.ofRows
private theorem box12184_15_gram13_left_eq : splitChild? row12184Orientation.signs box12184_15_gram9_right 0 0 0 5 (97309804089540) false = box12184_15_gram13_left := by decide +kernel

private def box12184_15_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram9_right 0 0 0 5 (97309804089540) true).map Grid.toRows)
private def box12184_15_gram13_right : Option (Grid 12) := box12184_15_gram13_rightRows.map Grid.ofRows
private theorem box12184_15_gram13_right_eq : splitChild? row12184Orientation.signs box12184_15_gram9_right 0 0 0 5 (97309804089540) true = box12184_15_gram13_right := by decide +kernel

private def box12184_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram13_left.bind (run row12184Orientation.signs 10 0x70535370531051a0a0537053531051a0a0755120))).map Grid.toRows)
private def box12184_15_gram14_run0 : Option (Grid 12) := box12184_15_gram14_run0Rows.map Grid.ofRows
private theorem box12184_15_gram14_run0_eq : (box12184_15_gram13_left.bind (run row12184Orientation.signs 10 0x70535370531051a0a0537053531051a0a0755120)) = box12184_15_gram14_run0 := by decide +kernel

private theorem box12184_15_gram14_run : box12184_15_gram13_left.bind (run row12184Orientation.signs 10 0x70535370531051a0a0537053531051a0a0755120) = box12184_15_gram14_run0 :=
  box12184_15_gram14_run0_eq

def box12184_15_gram14 : Tree 12 := .close 10 0x70535370531051a0a0537053531051a0a0755120
private theorem box12184_15_gram14_checked : box12184_15_gram14.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram13_left = true :=
  Tree.checkToFrom_close_eq box12184_15_gram14_run (by decide +kernel)

private def box12184_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram13_right.bind (run row12184Orientation.signs 5 0x531051a0a130a075a052))).map Grid.toRows)
private def box12184_15_gram15_run0 : Option (Grid 12) := box12184_15_gram15_run0Rows.map Grid.ofRows
private theorem box12184_15_gram15_run0_eq : (box12184_15_gram13_right.bind (run row12184Orientation.signs 5 0x531051a0a130a075a052)) = box12184_15_gram15_run0 := by decide +kernel

private theorem box12184_15_gram15_run : box12184_15_gram13_right.bind (run row12184Orientation.signs 5 0x531051a0a130a075a052) = box12184_15_gram15_run0 :=
  box12184_15_gram15_run0_eq

private def box12184_15_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram15_run0 0 0 0 7 (187705735890370) false).map Grid.toRows)
private def box12184_15_gram15_left : Option (Grid 12) := box12184_15_gram15_leftRows.map Grid.ofRows
private theorem box12184_15_gram15_left_eq : splitChild? row12184Orientation.signs box12184_15_gram15_run0 0 0 0 7 (187705735890370) false = box12184_15_gram15_left := by decide +kernel

private def box12184_15_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_15_gram15_run0 0 0 0 7 (187705735890370) true).map Grid.toRows)
private def box12184_15_gram15_right : Option (Grid 12) := box12184_15_gram15_rightRows.map Grid.ofRows
private theorem box12184_15_gram15_right_eq : splitChild? row12184Orientation.signs box12184_15_gram15_run0 0 0 0 7 (187705735890370) true = box12184_15_gram15_right := by decide +kernel

private def box12184_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram15_left.bind (run row12184Orientation.signs 2 0x70535370))).map Grid.toRows)
private def box12184_15_gram16_run0 : Option (Grid 12) := box12184_15_gram16_run0Rows.map Grid.ofRows
private theorem box12184_15_gram16_run0_eq : (box12184_15_gram15_left.bind (run row12184Orientation.signs 2 0x70535370)) = box12184_15_gram16_run0 := by decide +kernel

private theorem box12184_15_gram16_run : box12184_15_gram15_left.bind (run row12184Orientation.signs 2 0x70535370) = box12184_15_gram16_run0 :=
  box12184_15_gram16_run0_eq

def box12184_15_gram16 : Tree 12 := .close 2 0x70535370
private theorem box12184_15_gram16_checked : box12184_15_gram16.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram15_left = true :=
  Tree.checkToFrom_close_eq box12184_15_gram16_run (by decide +kernel)

private def box12184_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram15_right.bind (run row12184Orientation.signs 32 0x8196619591a486a3819393626532a1326132956192619231a8b0a98095802130321086b961b993b885b7a3b7b6a792b691b690b6b2a5a6756375b17561759365b06590b491a487b387a36532a1326132603240b1a8b0b980a980215071305130b6a795b690b6b986a675b3756375b175b06586a380a3b073a0735073a253a05370536053906265326032a8b053205120321086b992b8a3b7b6a7b986b2a5a675b3756375b06586a382a380a3b073a073a253a053605365326032a8b081b02150513021305320321086b9a3b7b6a7b98686b5a675b375637585a380a3b173b073a0735073a0537053653221507130513021305320321086b9a3b7b9a7b6a7a675b3756375b1755073a6536532213053206120321063756532405163702150513021305320321053b7b3a5215051302130532060753270517072507230))).map Grid.toRows)
private def box12184_15_gram17_run0 : Option (Grid 12) := box12184_15_gram17_run0Rows.map Grid.ofRows
private theorem box12184_15_gram17_run0_eq : (box12184_15_gram15_right.bind (run row12184Orientation.signs 32 0x8196619591a486a3819393626532a1326132956192619231a8b0a98095802130321086b961b993b885b7a3b7b6a792b691b690b6b2a5a6756375b17561759365b06590b491a487b387a36532a1326132603240b1a8b0b980a980215071305130b6a795b690b6b986a675b3756375b175b06586a380a3b073a0735073a253a05370536053906265326032a8b053205120321086b992b8a3b7b6a7b986b2a5a675b3756375b06586a382a380a3b073a073a253a053605365326032a8b081b02150513021305320321086b9a3b7b6a7b98686b5a675b375637585a380a3b173b073a0735073a0537053653221507130513021305320321086b9a3b7b9a7b6a7a675b3756375b1755073a6536532213053206120321063756532405163702150513021305320321053b7b3a5215051302130532060753270517072507230)) = box12184_15_gram17_run0 := by decide +kernel

private def box12184_15_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram17_run0.bind (run row12184Orientation.signs 32 0x8196619591a486a3819393626532a1326132956192619231a8b0a98095802130321086b961b993b885b7a3b7b6a792b691b690b6b2a5a6756375b17561759365b06590b491a487b387a36532a1326132603240b1a8b0b980a980215071305130b6a795b690b6b986a675b3756375b175b06586a380a3b073a0735073a253a05370536053906265326032a8b053205120321086b992b8a3b7b6a7b986b2a5a675b3756375b06586a382a380a3b073a073a253a053605365326032a8b081b02150513021305320321086b9a3b7b6a7b98686b5a675b375637585a380a3b173b073a0735073a0537053653221507130513021305320321086b9a3b7b9a7))).map Grid.toRows)
private def box12184_15_gram17_run32 : Option (Grid 12) := box12184_15_gram17_run32Rows.map Grid.ofRows
private theorem box12184_15_gram17_run32_eq : (box12184_15_gram17_run0.bind (run row12184Orientation.signs 32 0x8196619591a486a3819393626532a1326132956192619231a8b0a98095802130321086b961b993b885b7a3b7b6a792b691b690b6b2a5a6756375b17561759365b06590b491a487b387a36532a1326132603240b1a8b0b980a980215071305130b6a795b690b6b986a675b3756375b175b06586a380a3b073a0735073a253a05370536053906265326032a8b053205120321086b992b8a3b7b6a7b986b2a5a675b3756375b06586a382a380a3b073a073a253a053605365326032a8b081b02150513021305320321086b9a3b7b6a7b98686b5a675b375637585a380a3b173b073a0735073a0537053653221507130513021305320321086b9a3b7b9a7)) = box12184_15_gram17_run32 := by decide +kernel

private def box12184_15_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram17_run32.bind (run row12184Orientation.signs 32 0x8196619591a486a3819393626532a1326132956192619231a8b0a98095802130321086b961b993b885b7a3b7b6a792b691b690b6b2a5a6756375b17561759365b06590b491a487b387a36532a1326132603240b1a8b0b980a980215071305130b6a795b690b6b986a675b3756375b175b06586a380a3b073a0735073a253a05370536053906265326032a8b053205120321086b992b8a3b7b6a7b986b2a5a675b3756375b06586a382a380a3b073a073a253a053605365326032a8b0))).map Grid.toRows)
private def box12184_15_gram17_run64 : Option (Grid 12) := box12184_15_gram17_run64Rows.map Grid.ofRows
private theorem box12184_15_gram17_run64_eq : (box12184_15_gram17_run32.bind (run row12184Orientation.signs 32 0x8196619591a486a3819393626532a1326132956192619231a8b0a98095802130321086b961b993b885b7a3b7b6a792b691b690b6b2a5a6756375b17561759365b06590b491a487b387a36532a1326132603240b1a8b0b980a980215071305130b6a795b690b6b986a675b3756375b175b06586a380a3b073a0735073a253a05370536053906265326032a8b053205120321086b992b8a3b7b6a7b986b2a5a675b3756375b06586a382a380a3b073a073a253a053605365326032a8b0)) = box12184_15_gram17_run64 := by decide +kernel

private def box12184_15_gram17_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram17_run64.bind (run row12184Orientation.signs 32 0x8196619591a486a3819393626532a1326132956192619231a8b0a98095802130321086b961b993b885b7a3b7b6a792b691b690b6b2a5a6756375b17561759365b06590b491a487b387a36532a1326132603240b1a8b0b980a980215071305130b6a795b690b6b986a675b3756375b175b06586a380a3b073a0735073))).map Grid.toRows)
private def box12184_15_gram17_run96 : Option (Grid 12) := box12184_15_gram17_run96Rows.map Grid.ofRows
private theorem box12184_15_gram17_run96_eq : (box12184_15_gram17_run64.bind (run row12184Orientation.signs 32 0x8196619591a486a3819393626532a1326132956192619231a8b0a98095802130321086b961b993b885b7a3b7b6a792b691b690b6b2a5a6756375b17561759365b06590b491a487b387a36532a1326132603240b1a8b0b980a980215071305130b6a795b690b6b986a675b3756375b175b06586a380a3b073a0735073)) = box12184_15_gram17_run96 := by decide +kernel

private def box12184_15_gram17_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_15_gram17_run96.bind (run row12184Orientation.signs 30 0x8196619591a486a3819393626532a1326132956192619231a8b0a98095802130321086b961b993b885b7a3b7b6a792b691b690b6b2a5a6756375b175))).map Grid.toRows)
private def box12184_15_gram17_run128 : Option (Grid 12) := box12184_15_gram17_run128Rows.map Grid.ofRows
private theorem box12184_15_gram17_run128_eq : (box12184_15_gram17_run96.bind (run row12184Orientation.signs 30 0x8196619591a486a3819393626532a1326132956192619231a8b0a98095802130321086b961b993b885b7a3b7b6a792b691b690b6b2a5a6756375b175)) = box12184_15_gram17_run128 := by decide +kernel

private theorem box12184_15_gram17_run : box12184_15_gram15_right.bind (run row12184Orientation.signs 158 0x8196619591a486a3819393626532a1326132956192619231a8b0a98095802130321086b961b993b885b7a3b7b6a792b691b690b6b2a5a6756375b17561759365b06590b491a487b387a36532a1326132603240b1a8b0b980a980215071305130b6a795b690b6b986a675b3756375b175b06586a380a3b073a0735073a253a05370536053906265326032a8b053205120321086b992b8a3b7b6a7b986b2a5a675b3756375b06586a382a380a3b073a073a253a053605365326032a8b081b02150513021305320321086b9a3b7b6a7b98686b5a675b375637585a380a3b173b073a0735073a0537053653221507130513021305320321086b9a3b7b9a7b6a7a675b3756375b1755073a6536532213053206120321063756532405163702150513021305320321053b7b3a5215051302130532060753270517072507230) = box12184_15_gram17_run128 :=
  run_from_eq row12184Orientation.signs 32 126 0x8196619591a486a3819393626532a1326132956192619231a8b0a98095802130321086b961b993b885b7a3b7b6a792b691b690b6b2a5a6756375b17561759365b06590b491a487b387a36532a1326132603240b1a8b0b980a980215071305130b6a795b690b6b986a675b3756375b175b06586a380a3b073a0735073a253a05370536053906265326032a8b053205120321086b992b8a3b7b6a7b986b2a5a675b3756375b06586a382a380a3b073a073a253a053605365326032a8b081b02150513021305320321086b9a3b7b6a7b98686b5a675b375637585a380a3b173b073a0735073a0537053653221507130513021305320321086b9a3b7b9a7b6a7a675b3756375b1755073a6536532213053206120321063756532405163702150513021305320321053b7b3a5215051302130532060753270517072507230 box12184_15_gram17_run0_eq (run_from_eq row12184Orientation.signs 32 94 0x8196619591a486a3819393626532a1326132956192619231a8b0a98095802130321086b961b993b885b7a3b7b6a792b691b690b6b2a5a6756375b17561759365b06590b491a487b387a36532a1326132603240b1a8b0b980a980215071305130b6a795b690b6b986a675b3756375b175b06586a380a3b073a0735073a253a05370536053906265326032a8b053205120321086b992b8a3b7b6a7b986b2a5a675b3756375b06586a382a380a3b073a073a253a053605365326032a8b081b02150513021305320321086b9a3b7b6a7b98686b5a675b375637585a380a3b173b073a0735073a0537053653221507130513021305320321086b9a3b7b9a7 box12184_15_gram17_run32_eq (run_from_eq row12184Orientation.signs 32 62 0x8196619591a486a3819393626532a1326132956192619231a8b0a98095802130321086b961b993b885b7a3b7b6a792b691b690b6b2a5a6756375b17561759365b06590b491a487b387a36532a1326132603240b1a8b0b980a980215071305130b6a795b690b6b986a675b3756375b175b06586a380a3b073a0735073a253a05370536053906265326032a8b053205120321086b992b8a3b7b6a7b986b2a5a675b3756375b06586a382a380a3b073a073a253a053605365326032a8b0 box12184_15_gram17_run64_eq (run_from_eq row12184Orientation.signs 32 30 0x8196619591a486a3819393626532a1326132956192619231a8b0a98095802130321086b961b993b885b7a3b7b6a792b691b690b6b2a5a6756375b17561759365b06590b491a487b387a36532a1326132603240b1a8b0b980a980215071305130b6a795b690b6b986a675b3756375b175b06586a380a3b073a0735073 box12184_15_gram17_run96_eq (box12184_15_gram17_run128_eq))))

def box12184_15_gram17 : Tree 12 := .close 158 0x8196619591a486a3819393626532a1326132956192619231a8b0a98095802130321086b961b993b885b7a3b7b6a792b691b690b6b2a5a6756375b17561759365b06590b491a487b387a36532a1326132603240b1a8b0b980a980215071305130b6a795b690b6b986a675b3756375b175b06586a380a3b073a0735073a253a05370536053906265326032a8b053205120321086b992b8a3b7b6a7b986b2a5a675b3756375b06586a382a380a3b073a073a253a053605365326032a8b081b02150513021305320321086b9a3b7b6a7b98686b5a675b375637585a380a3b173b073a0735073a0537053653221507130513021305320321086b9a3b7b9a7b6a7a675b3756375b1755073a6536532213053206120321063756532405163702150513021305320321053b7b3a5215051302130532060753270517072507230
private theorem box12184_15_gram17_checked : box12184_15_gram17.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram15_right = true :=
  Tree.checkToFrom_close_eq box12184_15_gram17_run (by decide +kernel)

def box12184_15_gram15 : Tree 12 := .split 5 0x531051a0a130a075a052 0 7 (187705735890370) box12184_15_gram16 box12184_15_gram17
private theorem box12184_15_gram15_checked : box12184_15_gram15.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram13_right = true :=
  Tree.checkToFrom_split_eq box12184_15_gram15_run box12184_15_gram15_left_eq box12184_15_gram15_right_eq box12184_15_gram16_checked box12184_15_gram17_checked

def box12184_15_gram13 : Tree 12 := .split 0 0x0 0 5 (97309804089540) box12184_15_gram14 box12184_15_gram15
private theorem box12184_15_gram13_checked : box12184_15_gram13.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram9_right = true :=
  Tree.checkToFrom_split_eq box12184_15_gram13_run box12184_15_gram13_left_eq box12184_15_gram13_right_eq box12184_15_gram14_checked box12184_15_gram15_checked

def box12184_15_gram9 : Tree 12 := .split 1 0xa052 0 7 (165712614131302) box12184_15_gram10 box12184_15_gram13
private theorem box12184_15_gram9_checked : box12184_15_gram9.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram7_right = true :=
  Tree.checkToFrom_split_eq box12184_15_gram9_run box12184_15_gram9_left_eq box12184_15_gram9_right_eq box12184_15_gram10_checked box12184_15_gram13_checked

def box12184_15_gram7 : Tree 12 := .split 0 0x0 0 5 (74831993377561) box12184_15_gram8 box12184_15_gram9
private theorem box12184_15_gram7_checked : box12184_15_gram7.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box12184_15_gram7_run box12184_15_gram7_left_eq box12184_15_gram7_right_eq box12184_15_gram8_checked box12184_15_gram9_checked

def box12184_15_gram1 : Tree 12 := .split 1 0xb052 0 7 (121726370613165) box12184_15_gram2 box12184_15_gram7
theorem box12184_15_gram1_checked : box12184_15_gram1.checkToFrom row12184Orientation.signs (fun _ => false) box12184_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box12184_15_gram1_run box12184_15_gram1_left_eq box12184_15_gram1_right_eq box12184_15_gram2_checked box12184_15_gram7_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
