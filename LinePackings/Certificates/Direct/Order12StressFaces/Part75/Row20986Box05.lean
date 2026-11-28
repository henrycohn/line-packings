module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20986Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20986Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 20986 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box20986_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row20986Pattern row20986Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box20986_5_start : Option (Grid 12) := box20986_5_startRows.map Grid.ofRows
private theorem box20986_5_start_eq : (some (angleStart row20986Pattern row20986Cuts (208221114021707, 208590549928640))) = box20986_5_start := by decide +kernel

private def box20986_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_5_start.bind (run row20986Orientation.signs 28 0xb0832153804354818230213032108453215354818041213032108453215354815471b4758475b3757154b273425363403240213054206310))).map Grid.toRows)
private def box20986_5_gram0_run0 : Option (Grid 12) := box20986_5_gram0_run0Rows.map Grid.ofRows
private theorem box20986_5_gram0_run0_eq : (box20986_5_start.bind (run row20986Orientation.signs 28 0xb0832153804354818230213032108453215354818041213032108453215354815471b4758475b3757154b273425363403240213054206310)) = box20986_5_gram0_run0 := by decide +kernel

private theorem box20986_5_gram0_run : box20986_5_start.bind (run row20986Orientation.signs 28 0xb0832153804354818230213032108453215354818041213032108453215354815471b4758475b3757154b273425363403240213054206310) = box20986_5_gram0_run0 :=
  box20986_5_gram0_run0_eq

private def box20986_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_5_gram0_run0 0 0 0 11 (97007322672814) false).map Grid.toRows)
private def box20986_5_gram0_left : Option (Grid 12) := box20986_5_gram0_leftRows.map Grid.ofRows
private theorem box20986_5_gram0_left_eq : splitChild? row20986Orientation.signs box20986_5_gram0_run0 0 0 0 11 (97007322672814) false = box20986_5_gram0_left := by decide +kernel

private def box20986_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_5_gram0_run0 0 0 0 11 (97007322672814) true).map Grid.toRows)
private def box20986_5_gram0_right : Option (Grid 12) := box20986_5_gram0_rightRows.map Grid.ofRows
private theorem box20986_5_gram0_right_eq : splitChild? row20986Orientation.signs box20986_5_gram0_run0 0 0 0 11 (97007322672814) true = box20986_5_gram0_right := by decide +kernel

private def box20986_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_5_gram0_left.bind (run row20986Orientation.signs 23 0x5021213032107364b57321537642703221303210215321303210215321303210215321303210a0b8215321303210))).map Grid.toRows)
private def box20986_5_gram1_run0 : Option (Grid 12) := box20986_5_gram1_run0Rows.map Grid.ofRows
private theorem box20986_5_gram1_run0_eq : (box20986_5_gram0_left.bind (run row20986Orientation.signs 23 0x5021213032107364b57321537642703221303210215321303210215321303210215321303210a0b8215321303210)) = box20986_5_gram1_run0 := by decide +kernel

private theorem box20986_5_gram1_run : box20986_5_gram0_left.bind (run row20986Orientation.signs 23 0x5021213032107364b57321537642703221303210215321303210215321303210215321303210a0b8215321303210) = box20986_5_gram1_run0 :=
  box20986_5_gram1_run0_eq

private def box20986_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_5_gram1_run0 0 0 0 11 (41215709044901) false).map Grid.toRows)
private def box20986_5_gram1_left : Option (Grid 12) := box20986_5_gram1_leftRows.map Grid.ofRows
private theorem box20986_5_gram1_left_eq : splitChild? row20986Orientation.signs box20986_5_gram1_run0 0 0 0 11 (41215709044901) false = box20986_5_gram1_left := by decide +kernel

private def box20986_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_5_gram1_run0 0 0 0 11 (41215709044901) true).map Grid.toRows)
private def box20986_5_gram1_right : Option (Grid 12) := box20986_5_gram1_rightRows.map Grid.ofRows
private theorem box20986_5_gram1_right_eq : splitChild? row20986Orientation.signs box20986_5_gram1_run0 0 0 0 11 (41215709044901) true = box20986_5_gram1_right := by decide +kernel

private def box20986_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_5_gram1_left.bind (run row20986Orientation.signs 4 0xb593b540b340b430))).map Grid.toRows)
private def box20986_5_gram2_run0 : Option (Grid 12) := box20986_5_gram2_run0Rows.map Grid.ofRows
private theorem box20986_5_gram2_run0_eq : (box20986_5_gram1_left.bind (run row20986Orientation.signs 4 0xb593b540b340b430)) = box20986_5_gram2_run0 := by decide +kernel

private theorem box20986_5_gram2_run : box20986_5_gram1_left.bind (run row20986Orientation.signs 4 0xb593b540b340b430) = box20986_5_gram2_run0 :=
  box20986_5_gram2_run0_eq

def box20986_5_gram2 : Tree 12 := .close 4 0xb593b540b340b430
private theorem box20986_5_gram2_checked : box20986_5_gram2.checkToFrom row20986Orientation.signs (fun _ => false) box20986_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box20986_5_gram2_run (by decide +kernel)

private theorem box20986_5_gram3_run : box20986_5_gram1_right.bind (run row20986Orientation.signs 0 0x0) = box20986_5_gram1_right :=
  run_from_zero row20986Orientation.signs 0 box20986_5_gram1_right

private def box20986_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_5_gram1_right 0 0 0 7 (81483020542571) false).map Grid.toRows)
private def box20986_5_gram3_left : Option (Grid 12) := box20986_5_gram3_leftRows.map Grid.ofRows
private theorem box20986_5_gram3_left_eq : splitChild? row20986Orientation.signs box20986_5_gram1_right 0 0 0 7 (81483020542571) false = box20986_5_gram3_left := by decide +kernel

private def box20986_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_5_gram1_right 0 0 0 7 (81483020542571) true).map Grid.toRows)
private def box20986_5_gram3_right : Option (Grid 12) := box20986_5_gram3_rightRows.map Grid.ofRows
private theorem box20986_5_gram3_right_eq : splitChild? row20986Orientation.signs box20986_5_gram1_right 0 0 0 7 (81483020542571) true = box20986_5_gram3_right := by decide +kernel

private def box20986_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_5_gram3_left.bind (run row20986Orientation.signs 4 0x7531754071407130))).map Grid.toRows)
private def box20986_5_gram4_run0 : Option (Grid 12) := box20986_5_gram4_run0Rows.map Grid.ofRows
private theorem box20986_5_gram4_run0_eq : (box20986_5_gram3_left.bind (run row20986Orientation.signs 4 0x7531754071407130)) = box20986_5_gram4_run0 := by decide +kernel

private theorem box20986_5_gram4_run : box20986_5_gram3_left.bind (run row20986Orientation.signs 4 0x7531754071407130) = box20986_5_gram4_run0 :=
  box20986_5_gram4_run0_eq

def box20986_5_gram4 : Tree 12 := .close 4 0x7531754071407130
private theorem box20986_5_gram4_checked : box20986_5_gram4.checkToFrom row20986Orientation.signs (fun _ => false) box20986_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box20986_5_gram4_run (by decide +kernel)

private def box20986_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_5_gram3_right.bind (run row20986Orientation.signs 5 0xa083b573a3b8b672b270))).map Grid.toRows)
private def box20986_5_gram5_run0 : Option (Grid 12) := box20986_5_gram5_run0Rows.map Grid.ofRows
private theorem box20986_5_gram5_run0_eq : (box20986_5_gram3_right.bind (run row20986Orientation.signs 5 0xa083b573a3b8b672b270)) = box20986_5_gram5_run0 := by decide +kernel

private theorem box20986_5_gram5_run : box20986_5_gram3_right.bind (run row20986Orientation.signs 5 0xa083b573a3b8b672b270) = box20986_5_gram5_run0 :=
  box20986_5_gram5_run0_eq

private def box20986_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_5_gram5_run0 0 0 0 11 (69111515858857) false).map Grid.toRows)
private def box20986_5_gram5_left : Option (Grid 12) := box20986_5_gram5_leftRows.map Grid.ofRows
private theorem box20986_5_gram5_left_eq : splitChild? row20986Orientation.signs box20986_5_gram5_run0 0 0 0 11 (69111515858857) false = box20986_5_gram5_left := by decide +kernel

private def box20986_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_5_gram5_run0 0 0 0 11 (69111515858857) true).map Grid.toRows)
private def box20986_5_gram5_right : Option (Grid 12) := box20986_5_gram5_rightRows.map Grid.ofRows
private theorem box20986_5_gram5_right_eq : splitChild? row20986Orientation.signs box20986_5_gram5_run0 0 0 0 11 (69111515858857) true = box20986_5_gram5_right := by decide +kernel

private def box20986_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_5_gram5_left.bind (run row20986Orientation.signs 9 0xb0a6a064a0b3a083a4b0a3b0b370b640b430))).map Grid.toRows)
private def box20986_5_gram6_run0 : Option (Grid 12) := box20986_5_gram6_run0Rows.map Grid.ofRows
private theorem box20986_5_gram6_run0_eq : (box20986_5_gram5_left.bind (run row20986Orientation.signs 9 0xb0a6a064a0b3a083a4b0a3b0b370b640b430)) = box20986_5_gram6_run0 := by decide +kernel

private theorem box20986_5_gram6_run : box20986_5_gram5_left.bind (run row20986Orientation.signs 9 0xb0a6a064a0b3a083a4b0a3b0b370b640b430) = box20986_5_gram6_run0 :=
  box20986_5_gram6_run0_eq

def box20986_5_gram6 : Tree 12 := .close 9 0xb0a6a064a0b3a083a4b0a3b0b370b640b430
private theorem box20986_5_gram6_checked : box20986_5_gram6.checkToFrom row20986Orientation.signs (fun _ => false) box20986_5_gram5_left = true :=
  Tree.checkToFrom_close_eq box20986_5_gram6_run (by decide +kernel)

private def box20986_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_5_gram5_right.bind (run row20986Orientation.signs 19 0xb076607470646072706276b0b6a0b67060baa0b3703232b0b640a3b8b485b385b593b670b340))).map Grid.toRows)
private def box20986_5_gram7_run0 : Option (Grid 12) := box20986_5_gram7_run0Rows.map Grid.ofRows
private theorem box20986_5_gram7_run0_eq : (box20986_5_gram5_right.bind (run row20986Orientation.signs 19 0xb076607470646072706276b0b6a0b67060baa0b3703232b0b640a3b8b485b385b593b670b340)) = box20986_5_gram7_run0 := by decide +kernel

private theorem box20986_5_gram7_run : box20986_5_gram5_right.bind (run row20986Orientation.signs 19 0xb076607470646072706276b0b6a0b67060baa0b3703232b0b640a3b8b485b385b593b670b340) = box20986_5_gram7_run0 :=
  box20986_5_gram7_run0_eq

def box20986_5_gram7 : Tree 12 := .close 19 0xb076607470646072706276b0b6a0b67060baa0b3703232b0b640a3b8b485b385b593b670b340
private theorem box20986_5_gram7_checked : box20986_5_gram7.checkToFrom row20986Orientation.signs (fun _ => false) box20986_5_gram5_right = true :=
  Tree.checkToFrom_close_eq box20986_5_gram7_run (by decide +kernel)

def box20986_5_gram5 : Tree 12 := .split 5 0xa083b573a3b8b672b270 0 11 (69111515858857) box20986_5_gram6 box20986_5_gram7
private theorem box20986_5_gram5_checked : box20986_5_gram5.checkToFrom row20986Orientation.signs (fun _ => false) box20986_5_gram3_right = true :=
  Tree.checkToFrom_split_eq box20986_5_gram5_run box20986_5_gram5_left_eq box20986_5_gram5_right_eq box20986_5_gram6_checked box20986_5_gram7_checked

def box20986_5_gram3 : Tree 12 := .split 0 0x0 0 7 (81483020542571) box20986_5_gram4 box20986_5_gram5
private theorem box20986_5_gram3_checked : box20986_5_gram3.checkToFrom row20986Orientation.signs (fun _ => false) box20986_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box20986_5_gram3_run box20986_5_gram3_left_eq box20986_5_gram3_right_eq box20986_5_gram4_checked box20986_5_gram5_checked

def box20986_5_gram1 : Tree 12 := .split 23 0x5021213032107364b57321537642703221303210215321303210215321303210215321303210a0b8215321303210 0 11 (41215709044901) box20986_5_gram2 box20986_5_gram3
private theorem box20986_5_gram1_checked : box20986_5_gram1.checkToFrom row20986Orientation.signs (fun _ => false) box20986_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box20986_5_gram1_run box20986_5_gram1_left_eq box20986_5_gram1_right_eq box20986_5_gram2_checked box20986_5_gram3_checked

private def box20986_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_5_gram0_right.bind (run row20986Orientation.signs 14 0x70323210736421537642502121303210215321303210215321303210))).map Grid.toRows)
private def box20986_5_gram8_run0 : Option (Grid 12) := box20986_5_gram8_run0Rows.map Grid.ofRows
private theorem box20986_5_gram8_run0_eq : (box20986_5_gram0_right.bind (run row20986Orientation.signs 14 0x70323210736421537642502121303210215321303210215321303210)) = box20986_5_gram8_run0 := by decide +kernel

private theorem box20986_5_gram8_run : box20986_5_gram0_right.bind (run row20986Orientation.signs 14 0x70323210736421537642502121303210215321303210215321303210) = box20986_5_gram8_run0 :=
  box20986_5_gram8_run0_eq

private def box20986_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_5_gram8_run0 0 0 0 11 (152798936300727) false).map Grid.toRows)
private def box20986_5_gram8_left : Option (Grid 12) := box20986_5_gram8_leftRows.map Grid.ofRows
private theorem box20986_5_gram8_left_eq : splitChild? row20986Orientation.signs box20986_5_gram8_run0 0 0 0 11 (152798936300727) false = box20986_5_gram8_left := by decide +kernel

private def box20986_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_5_gram8_run0 0 0 0 11 (152798936300727) true).map Grid.toRows)
private def box20986_5_gram8_right : Option (Grid 12) := box20986_5_gram8_rightRows.map Grid.ofRows
private theorem box20986_5_gram8_right_eq : splitChild? row20986Orientation.signs box20986_5_gram8_run0 0 0 0 11 (152798936300727) true = box20986_5_gram8_right := by decide +kernel

private theorem box20986_5_gram9_run : box20986_5_gram8_left.bind (run row20986Orientation.signs 0 0x0) = box20986_5_gram8_left :=
  run_from_zero row20986Orientation.signs 0 box20986_5_gram8_left

private def box20986_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_5_gram8_left 0 0 0 7 (81483020542571) false).map Grid.toRows)
private def box20986_5_gram9_left : Option (Grid 12) := box20986_5_gram9_leftRows.map Grid.ofRows
private theorem box20986_5_gram9_left_eq : splitChild? row20986Orientation.signs box20986_5_gram8_left 0 0 0 7 (81483020542571) false = box20986_5_gram9_left := by decide +kernel

private def box20986_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_5_gram8_left 0 0 0 7 (81483020542571) true).map Grid.toRows)
private def box20986_5_gram9_right : Option (Grid 12) := box20986_5_gram9_rightRows.map Grid.ofRows
private theorem box20986_5_gram9_right_eq : splitChild? row20986Orientation.signs box20986_5_gram8_left 0 0 0 7 (81483020542571) true = box20986_5_gram9_right := by decide +kernel

private def box20986_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_5_gram9_left.bind (run row20986Orientation.signs 4 0x7531754071407130))).map Grid.toRows)
private def box20986_5_gram10_run0 : Option (Grid 12) := box20986_5_gram10_run0Rows.map Grid.ofRows
private theorem box20986_5_gram10_run0_eq : (box20986_5_gram9_left.bind (run row20986Orientation.signs 4 0x7531754071407130)) = box20986_5_gram10_run0 := by decide +kernel

private theorem box20986_5_gram10_run : box20986_5_gram9_left.bind (run row20986Orientation.signs 4 0x7531754071407130) = box20986_5_gram10_run0 :=
  box20986_5_gram10_run0_eq

def box20986_5_gram10 : Tree 12 := .close 4 0x7531754071407130
private theorem box20986_5_gram10_checked : box20986_5_gram10.checkToFrom row20986Orientation.signs (fun _ => false) box20986_5_gram9_left = true :=
  Tree.checkToFrom_close_eq box20986_5_gram10_run (by decide +kernel)

private theorem box20986_5_gram11_run : box20986_5_gram9_right.bind (run row20986Orientation.signs 0 0x0) = box20986_5_gram9_right :=
  run_from_zero row20986Orientation.signs 0 box20986_5_gram9_right

private def box20986_5_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_5_gram9_right 0 0 0 11 (124903129486770) false).map Grid.toRows)
private def box20986_5_gram11_left : Option (Grid 12) := box20986_5_gram11_leftRows.map Grid.ofRows
private theorem box20986_5_gram11_left_eq : splitChild? row20986Orientation.signs box20986_5_gram9_right 0 0 0 11 (124903129486770) false = box20986_5_gram11_left := by decide +kernel

private def box20986_5_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_5_gram9_right 0 0 0 11 (124903129486770) true).map Grid.toRows)
private def box20986_5_gram11_right : Option (Grid 12) := box20986_5_gram11_rightRows.map Grid.ofRows
private theorem box20986_5_gram11_right_eq : splitChild? row20986Orientation.signs box20986_5_gram9_right 0 0 0 11 (124903129486770) true = box20986_5_gram11_right := by decide +kernel

private def box20986_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_5_gram11_left.bind (run row20986Orientation.signs 2 0xa0b8b672))).map Grid.toRows)
private def box20986_5_gram12_run0 : Option (Grid 12) := box20986_5_gram12_run0Rows.map Grid.ofRows
private theorem box20986_5_gram12_run0_eq : (box20986_5_gram11_left.bind (run row20986Orientation.signs 2 0xa0b8b672)) = box20986_5_gram12_run0 := by decide +kernel

private theorem box20986_5_gram12_run : box20986_5_gram11_left.bind (run row20986Orientation.signs 2 0xa0b8b672) = box20986_5_gram12_run0 :=
  box20986_5_gram12_run0_eq

private def box20986_5_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_5_gram12_run0 0 0 0 7 (105536622958207) false).map Grid.toRows)
private def box20986_5_gram12_left : Option (Grid 12) := box20986_5_gram12_leftRows.map Grid.ofRows
private theorem box20986_5_gram12_left_eq : splitChild? row20986Orientation.signs box20986_5_gram12_run0 0 0 0 7 (105536622958207) false = box20986_5_gram12_left := by decide +kernel

private def box20986_5_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_5_gram12_run0 0 0 0 7 (105536622958207) true).map Grid.toRows)
private def box20986_5_gram12_right : Option (Grid 12) := box20986_5_gram12_rightRows.map Grid.ofRows
private theorem box20986_5_gram12_right_eq : splitChild? row20986Orientation.signs box20986_5_gram12_run0 0 0 0 7 (105536622958207) true = box20986_5_gram12_right := by decide +kernel

private def box20986_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_5_gram12_left.bind (run row20986Orientation.signs 8 0x73b8875353717541b370734071407130))).map Grid.toRows)
private def box20986_5_gram13_run0 : Option (Grid 12) := box20986_5_gram13_run0Rows.map Grid.ofRows
private theorem box20986_5_gram13_run0_eq : (box20986_5_gram12_left.bind (run row20986Orientation.signs 8 0x73b8875353717541b370734071407130)) = box20986_5_gram13_run0 := by decide +kernel

private theorem box20986_5_gram13_run : box20986_5_gram12_left.bind (run row20986Orientation.signs 8 0x73b8875353717541b370734071407130) = box20986_5_gram13_run0 :=
  box20986_5_gram13_run0_eq

def box20986_5_gram13 : Tree 12 := .close 8 0x73b8875353717541b370734071407130
private theorem box20986_5_gram13_checked : box20986_5_gram13.checkToFrom row20986Orientation.signs (fun _ => false) box20986_5_gram12_left = true :=
  Tree.checkToFrom_close_eq box20986_5_gram13_run (by decide +kernel)

private def box20986_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_5_gram12_right.bind (run row20986Orientation.signs 19 0x706276b0b6a060baa0b3a083b670b640a3b8b485b385b593b5736072703232b0b370b2707640))).map Grid.toRows)
private def box20986_5_gram14_run0 : Option (Grid 12) := box20986_5_gram14_run0Rows.map Grid.ofRows
private theorem box20986_5_gram14_run0_eq : (box20986_5_gram12_right.bind (run row20986Orientation.signs 19 0x706276b0b6a060baa0b3a083b670b640a3b8b485b385b593b5736072703232b0b370b2707640)) = box20986_5_gram14_run0 := by decide +kernel

private theorem box20986_5_gram14_run : box20986_5_gram12_right.bind (run row20986Orientation.signs 19 0x706276b0b6a060baa0b3a083b670b640a3b8b485b385b593b5736072703232b0b370b2707640) = box20986_5_gram14_run0 :=
  box20986_5_gram14_run0_eq

def box20986_5_gram14 : Tree 12 := .close 19 0x706276b0b6a060baa0b3a083b670b640a3b8b485b385b593b5736072703232b0b370b2707640
private theorem box20986_5_gram14_checked : box20986_5_gram14.checkToFrom row20986Orientation.signs (fun _ => false) box20986_5_gram12_right = true :=
  Tree.checkToFrom_close_eq box20986_5_gram14_run (by decide +kernel)

def box20986_5_gram12 : Tree 12 := .split 2 0xa0b8b672 0 7 (105536622958207) box20986_5_gram13 box20986_5_gram14
private theorem box20986_5_gram12_checked : box20986_5_gram12.checkToFrom row20986Orientation.signs (fun _ => false) box20986_5_gram11_left = true :=
  Tree.checkToFrom_split_eq box20986_5_gram12_run box20986_5_gram12_left_eq box20986_5_gram12_right_eq box20986_5_gram13_checked box20986_5_gram14_checked

private def box20986_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_5_gram11_right.bind (run row20986Orientation.signs 2 0xb672b640))).map Grid.toRows)
private def box20986_5_gram15_run0 : Option (Grid 12) := box20986_5_gram15_run0Rows.map Grid.ofRows
private theorem box20986_5_gram15_run0_eq : (box20986_5_gram11_right.bind (run row20986Orientation.signs 2 0xb672b640)) = box20986_5_gram15_run0 := by decide +kernel

private theorem box20986_5_gram15_run : box20986_5_gram11_right.bind (run row20986Orientation.signs 2 0xb672b640) = box20986_5_gram15_run0 :=
  box20986_5_gram15_run0_eq

private def box20986_5_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_5_gram15_run0 0 0 0 7 (105536622958207) false).map Grid.toRows)
private def box20986_5_gram15_left : Option (Grid 12) := box20986_5_gram15_leftRows.map Grid.ofRows
private theorem box20986_5_gram15_left_eq : splitChild? row20986Orientation.signs box20986_5_gram15_run0 0 0 0 7 (105536622958207) false = box20986_5_gram15_left := by decide +kernel

private def box20986_5_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_5_gram15_run0 0 0 0 7 (105536622958207) true).map Grid.toRows)
private def box20986_5_gram15_right : Option (Grid 12) := box20986_5_gram15_rightRows.map Grid.ofRows
private theorem box20986_5_gram15_right_eq : splitChild? row20986Orientation.signs box20986_5_gram15_run0 0 0 0 7 (105536622958207) true = box20986_5_gram15_right := by decide +kernel

private def box20986_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_5_gram15_left.bind (run row20986Orientation.signs 4 0x73b88753b3707340))).map Grid.toRows)
private def box20986_5_gram16_run0 : Option (Grid 12) := box20986_5_gram16_run0Rows.map Grid.ofRows
private theorem box20986_5_gram16_run0_eq : (box20986_5_gram15_left.bind (run row20986Orientation.signs 4 0x73b88753b3707340)) = box20986_5_gram16_run0 := by decide +kernel

private theorem box20986_5_gram16_run : box20986_5_gram15_left.bind (run row20986Orientation.signs 4 0x73b88753b3707340) = box20986_5_gram16_run0 :=
  box20986_5_gram16_run0_eq

def box20986_5_gram16 : Tree 12 := .close 4 0x73b88753b3707340
private theorem box20986_5_gram16_checked : box20986_5_gram16.checkToFrom row20986Orientation.signs (fun _ => false) box20986_5_gram15_left = true :=
  Tree.checkToFrom_close_eq box20986_5_gram16_run (by decide +kernel)

private def box20986_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_5_gram15_right.bind (run row20986Orientation.signs 29 0x10a8a1b6a0b6b1a6a1b5a5b3a0b3b593a083b130a3b8a1b8b385b573b382b670b27032706140b130b32082536072703282b0b270327076407320))).map Grid.toRows)
private def box20986_5_gram17_run0 : Option (Grid 12) := box20986_5_gram17_run0Rows.map Grid.ofRows
private theorem box20986_5_gram17_run0_eq : (box20986_5_gram15_right.bind (run row20986Orientation.signs 29 0x10a8a1b6a0b6b1a6a1b5a5b3a0b3b593a083b130a3b8a1b8b385b573b382b670b27032706140b130b32082536072703282b0b270327076407320)) = box20986_5_gram17_run0 := by decide +kernel

private theorem box20986_5_gram17_run : box20986_5_gram15_right.bind (run row20986Orientation.signs 29 0x10a8a1b6a0b6b1a6a1b5a5b3a0b3b593a083b130a3b8a1b8b385b573b382b670b27032706140b130b32082536072703282b0b270327076407320) = box20986_5_gram17_run0 :=
  box20986_5_gram17_run0_eq

def box20986_5_gram17 : Tree 12 := .close 29 0x10a8a1b6a0b6b1a6a1b5a5b3a0b3b593a083b130a3b8a1b8b385b573b382b670b27032706140b130b32082536072703282b0b270327076407320
private theorem box20986_5_gram17_checked : box20986_5_gram17.checkToFrom row20986Orientation.signs (fun _ => false) box20986_5_gram15_right = true :=
  Tree.checkToFrom_close_eq box20986_5_gram17_run (by decide +kernel)

def box20986_5_gram15 : Tree 12 := .split 2 0xb672b640 0 7 (105536622958207) box20986_5_gram16 box20986_5_gram17
private theorem box20986_5_gram15_checked : box20986_5_gram15.checkToFrom row20986Orientation.signs (fun _ => false) box20986_5_gram11_right = true :=
  Tree.checkToFrom_split_eq box20986_5_gram15_run box20986_5_gram15_left_eq box20986_5_gram15_right_eq box20986_5_gram16_checked box20986_5_gram17_checked

def box20986_5_gram11 : Tree 12 := .split 0 0x0 0 11 (124903129486770) box20986_5_gram12 box20986_5_gram15
private theorem box20986_5_gram11_checked : box20986_5_gram11.checkToFrom row20986Orientation.signs (fun _ => false) box20986_5_gram9_right = true :=
  Tree.checkToFrom_split_eq box20986_5_gram11_run box20986_5_gram11_left_eq box20986_5_gram11_right_eq box20986_5_gram12_checked box20986_5_gram15_checked

def box20986_5_gram9 : Tree 12 := .split 0 0x0 0 7 (81483020542571) box20986_5_gram10 box20986_5_gram11
private theorem box20986_5_gram9_checked : box20986_5_gram9.checkToFrom row20986Orientation.signs (fun _ => false) box20986_5_gram8_left = true :=
  Tree.checkToFrom_split_eq box20986_5_gram9_run box20986_5_gram9_left_eq box20986_5_gram9_right_eq box20986_5_gram10_checked box20986_5_gram11_checked

private def box20986_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_5_gram8_right.bind (run row20986Orientation.signs 1 0xb640))).map Grid.toRows)
private def box20986_5_gram18_run0 : Option (Grid 12) := box20986_5_gram18_run0Rows.map Grid.ofRows
private theorem box20986_5_gram18_run0_eq : (box20986_5_gram8_right.bind (run row20986Orientation.signs 1 0xb640)) = box20986_5_gram18_run0 := by decide +kernel

private theorem box20986_5_gram18_run : box20986_5_gram8_right.bind (run row20986Orientation.signs 1 0xb640) = box20986_5_gram18_run0 :=
  box20986_5_gram18_run0_eq

private def box20986_5_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_5_gram18_run0 0 0 0 7 (81483020542571) false).map Grid.toRows)
private def box20986_5_gram18_left : Option (Grid 12) := box20986_5_gram18_leftRows.map Grid.ofRows
private theorem box20986_5_gram18_left_eq : splitChild? row20986Orientation.signs box20986_5_gram18_run0 0 0 0 7 (81483020542571) false = box20986_5_gram18_left := by decide +kernel

private def box20986_5_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_5_gram18_run0 0 0 0 7 (81483020542571) true).map Grid.toRows)
private def box20986_5_gram18_right : Option (Grid 12) := box20986_5_gram18_rightRows.map Grid.ofRows
private theorem box20986_5_gram18_right_eq : splitChild? row20986Orientation.signs box20986_5_gram18_run0 0 0 0 7 (81483020542571) true = box20986_5_gram18_right := by decide +kernel

private def box20986_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_5_gram18_left.bind (run row20986Orientation.signs 4 0x7531754071407130))).map Grid.toRows)
private def box20986_5_gram19_run0 : Option (Grid 12) := box20986_5_gram19_run0Rows.map Grid.ofRows
private theorem box20986_5_gram19_run0_eq : (box20986_5_gram18_left.bind (run row20986Orientation.signs 4 0x7531754071407130)) = box20986_5_gram19_run0 := by decide +kernel

private theorem box20986_5_gram19_run : box20986_5_gram18_left.bind (run row20986Orientation.signs 4 0x7531754071407130) = box20986_5_gram19_run0 :=
  box20986_5_gram19_run0_eq

def box20986_5_gram19 : Tree 12 := .close 4 0x7531754071407130
private theorem box20986_5_gram19_checked : box20986_5_gram19.checkToFrom row20986Orientation.signs (fun _ => false) box20986_5_gram18_left = true :=
  Tree.checkToFrom_close_eq box20986_5_gram19_run (by decide +kernel)

private def box20986_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_5_gram18_right.bind (run row20986Orientation.signs 2 0x73647640))).map Grid.toRows)
private def box20986_5_gram20_run0 : Option (Grid 12) := box20986_5_gram20_run0Rows.map Grid.ofRows
private theorem box20986_5_gram20_run0_eq : (box20986_5_gram18_right.bind (run row20986Orientation.signs 2 0x73647640)) = box20986_5_gram20_run0 := by decide +kernel

private theorem box20986_5_gram20_run : box20986_5_gram18_right.bind (run row20986Orientation.signs 2 0x73647640) = box20986_5_gram20_run0 :=
  box20986_5_gram20_run0_eq

private def box20986_5_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_5_gram20_run0 0 0 0 11 (180694743114683) false).map Grid.toRows)
private def box20986_5_gram20_left : Option (Grid 12) := box20986_5_gram20_leftRows.map Grid.ofRows
private theorem box20986_5_gram20_left_eq : splitChild? row20986Orientation.signs box20986_5_gram20_run0 0 0 0 11 (180694743114683) false = box20986_5_gram20_left := by decide +kernel

private def box20986_5_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_5_gram20_run0 0 0 0 11 (180694743114683) true).map Grid.toRows)
private def box20986_5_gram20_right : Option (Grid 12) := box20986_5_gram20_rightRows.map Grid.ofRows
private theorem box20986_5_gram20_right_eq : splitChild? row20986Orientation.signs box20986_5_gram20_run0 0 0 0 11 (180694743114683) true = box20986_5_gram20_right := by decide +kernel

private def box20986_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_5_gram20_left.bind (run row20986Orientation.signs 5 0xb130b672b370b270b340))).map Grid.toRows)
private def box20986_5_gram21_run0 : Option (Grid 12) := box20986_5_gram21_run0Rows.map Grid.ofRows
private theorem box20986_5_gram21_run0_eq : (box20986_5_gram20_left.bind (run row20986Orientation.signs 5 0xb130b672b370b270b340)) = box20986_5_gram21_run0 := by decide +kernel

private theorem box20986_5_gram21_run : box20986_5_gram20_left.bind (run row20986Orientation.signs 5 0xb130b672b370b270b340) = box20986_5_gram21_run0 :=
  box20986_5_gram21_run0_eq

private def box20986_5_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_5_gram21_run0 0 0 0 7 (105536622958207) false).map Grid.toRows)
private def box20986_5_gram21_left : Option (Grid 12) := box20986_5_gram21_leftRows.map Grid.ofRows
private theorem box20986_5_gram21_left_eq : splitChild? row20986Orientation.signs box20986_5_gram21_run0 0 0 0 7 (105536622958207) false = box20986_5_gram21_left := by decide +kernel

private def box20986_5_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_5_gram21_run0 0 0 0 7 (105536622958207) true).map Grid.toRows)
private def box20986_5_gram21_right : Option (Grid 12) := box20986_5_gram21_rightRows.map Grid.ofRows
private theorem box20986_5_gram21_right_eq : splitChild? row20986Orientation.signs box20986_5_gram21_run0 0 0 0 7 (105536622958207) true = box20986_5_gram21_right := by decide +kernel

private def box20986_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_5_gram21_left.bind (run row20986Orientation.signs 7 0xb583b5715371b370734071407130))).map Grid.toRows)
private def box20986_5_gram22_run0 : Option (Grid 12) := box20986_5_gram22_run0Rows.map Grid.ofRows
private theorem box20986_5_gram22_run0_eq : (box20986_5_gram21_left.bind (run row20986Orientation.signs 7 0xb583b5715371b370734071407130)) = box20986_5_gram22_run0 := by decide +kernel

private theorem box20986_5_gram22_run : box20986_5_gram21_left.bind (run row20986Orientation.signs 7 0xb583b5715371b370734071407130) = box20986_5_gram22_run0 :=
  box20986_5_gram22_run0_eq

def box20986_5_gram22 : Tree 12 := .close 7 0xb583b5715371b370734071407130
private theorem box20986_5_gram22_checked : box20986_5_gram22.checkToFrom row20986Orientation.signs (fun _ => false) box20986_5_gram21_left = true :=
  Tree.checkToFrom_close_eq box20986_5_gram22_run (by decide +kernel)

private def box20986_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_5_gram21_right.bind (run row20986Orientation.signs 32 0xb37073b8b3a8a3b6b385b593b573875375327032b6703270a3b853b8b3877364b57387537532703287b1327063407140b130b3206072703287b0b270327076407320))).map Grid.toRows)
private def box20986_5_gram23_run0 : Option (Grid 12) := box20986_5_gram23_run0Rows.map Grid.ofRows
private theorem box20986_5_gram23_run0_eq : (box20986_5_gram21_right.bind (run row20986Orientation.signs 32 0xb37073b8b3a8a3b6b385b593b573875375327032b6703270a3b853b8b3877364b57387537532703287b1327063407140b130b3206072703287b0b270327076407320)) = box20986_5_gram23_run0 := by decide +kernel

private def box20986_5_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_5_gram23_run0.bind (run row20986Orientation.signs 1 0xb370))).map Grid.toRows)
private def box20986_5_gram23_run32 : Option (Grid 12) := box20986_5_gram23_run32Rows.map Grid.ofRows
private theorem box20986_5_gram23_run32_eq : (box20986_5_gram23_run0.bind (run row20986Orientation.signs 1 0xb370)) = box20986_5_gram23_run32 := by decide +kernel

private theorem box20986_5_gram23_run : box20986_5_gram21_right.bind (run row20986Orientation.signs 33 0xb37073b8b3a8a3b6b385b593b573875375327032b6703270a3b853b8b3877364b57387537532703287b1327063407140b130b3206072703287b0b270327076407320) = box20986_5_gram23_run32 :=
  run_from_eq row20986Orientation.signs 32 1 0xb37073b8b3a8a3b6b385b593b573875375327032b6703270a3b853b8b3877364b57387537532703287b1327063407140b130b3206072703287b0b270327076407320 box20986_5_gram23_run0_eq (box20986_5_gram23_run32_eq)

def box20986_5_gram23 : Tree 12 := .close 33 0xb37073b8b3a8a3b6b385b593b573875375327032b6703270a3b853b8b3877364b57387537532703287b1327063407140b130b3206072703287b0b270327076407320
private theorem box20986_5_gram23_checked : box20986_5_gram23.checkToFrom row20986Orientation.signs (fun _ => false) box20986_5_gram21_right = true :=
  Tree.checkToFrom_close_eq box20986_5_gram23_run (by decide +kernel)

def box20986_5_gram21 : Tree 12 := .split 5 0xb130b672b370b270b340 0 7 (105536622958207) box20986_5_gram22 box20986_5_gram23
private theorem box20986_5_gram21_checked : box20986_5_gram21.checkToFrom row20986Orientation.signs (fun _ => false) box20986_5_gram20_left = true :=
  Tree.checkToFrom_split_eq box20986_5_gram21_run box20986_5_gram21_left_eq box20986_5_gram21_right_eq box20986_5_gram22_checked box20986_5_gram23_checked

private def box20986_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_5_gram20_right.bind (run row20986Orientation.signs 5 0xb273b230b385b520b230))).map Grid.toRows)
private def box20986_5_gram24_run0 : Option (Grid 12) := box20986_5_gram24_run0Rows.map Grid.ofRows
private theorem box20986_5_gram24_run0_eq : (box20986_5_gram20_right.bind (run row20986Orientation.signs 5 0xb273b230b385b520b230)) = box20986_5_gram24_run0 := by decide +kernel

private theorem box20986_5_gram24_run : box20986_5_gram20_right.bind (run row20986Orientation.signs 5 0xb273b230b385b520b230) = box20986_5_gram24_run0 :=
  box20986_5_gram24_run0_eq

def box20986_5_gram24 : Tree 12 := .close 5 0xb273b230b385b520b230
private theorem box20986_5_gram24_checked : box20986_5_gram24.checkToFrom row20986Orientation.signs (fun _ => false) box20986_5_gram20_right = true :=
  Tree.checkToFrom_close_eq box20986_5_gram24_run (by decide +kernel)

def box20986_5_gram20 : Tree 12 := .split 2 0x73647640 0 11 (180694743114683) box20986_5_gram21 box20986_5_gram24
private theorem box20986_5_gram20_checked : box20986_5_gram20.checkToFrom row20986Orientation.signs (fun _ => false) box20986_5_gram18_right = true :=
  Tree.checkToFrom_split_eq box20986_5_gram20_run box20986_5_gram20_left_eq box20986_5_gram20_right_eq box20986_5_gram21_checked box20986_5_gram24_checked

def box20986_5_gram18 : Tree 12 := .split 1 0xb640 0 7 (81483020542571) box20986_5_gram19 box20986_5_gram20
private theorem box20986_5_gram18_checked : box20986_5_gram18.checkToFrom row20986Orientation.signs (fun _ => false) box20986_5_gram8_right = true :=
  Tree.checkToFrom_split_eq box20986_5_gram18_run box20986_5_gram18_left_eq box20986_5_gram18_right_eq box20986_5_gram19_checked box20986_5_gram20_checked

def box20986_5_gram8 : Tree 12 := .split 14 0x70323210736421537642502121303210215321303210215321303210 0 11 (152798936300727) box20986_5_gram9 box20986_5_gram18
private theorem box20986_5_gram8_checked : box20986_5_gram8.checkToFrom row20986Orientation.signs (fun _ => false) box20986_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box20986_5_gram8_run box20986_5_gram8_left_eq box20986_5_gram8_right_eq box20986_5_gram9_checked box20986_5_gram18_checked

def box20986_5_gram0 : Tree 12 := .split 28 0xb0832153804354818230213032108453215354818041213032108453215354815471b4758475b3757154b273425363403240213054206310 0 11 (97007322672814) box20986_5_gram1 box20986_5_gram8
private theorem box20986_5_gram0_checked : box20986_5_gram0.checkToFrom row20986Orientation.signs (fun _ => false) box20986_5_start = true :=
  Tree.checkToFrom_split_eq box20986_5_gram0_run box20986_5_gram0_left_eq box20986_5_gram0_right_eq box20986_5_gram1_checked box20986_5_gram8_checked

def box20986_5 : CoherenceTree 12 := .box box20986_5_gram0

theorem box20986_5_checked : box20986_5.withAngles row20986Pattern row20986Orientation.signs row20986Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row20986Pattern) (s := row20986Orientation.signs) (cuts := row20986Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box20986_5_gram0)
    box20986_5_start_eq box20986_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
