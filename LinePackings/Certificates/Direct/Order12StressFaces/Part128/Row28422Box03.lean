module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 28422 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box28422_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row28422Pattern row28422Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box28422_3_start : Option (Grid 12) := box28422_3_startRows.map Grid.ofRows
private theorem box28422_3_start_eq : (some (angleStart row28422Pattern row28422Cuts (204896190859312, 205265626766245))) = box28422_3_start := by decide +kernel

private def box28422_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_3_start.bind (run row28422Orientation.signs 6 0x2130854154a3a04390439531))).map Grid.toRows)
private def box28422_3_gram0_run0 : Option (Grid 12) := box28422_3_gram0_run0Rows.map Grid.ofRows
private theorem box28422_3_gram0_run0_eq : (box28422_3_start.bind (run row28422Orientation.signs 6 0x2130854154a3a04390439531)) = box28422_3_gram0_run0 := by decide +kernel

private theorem box28422_3_gram0_run : box28422_3_start.bind (run row28422Orientation.signs 6 0x2130854154a3a04390439531) = box28422_3_gram0_run0 :=
  box28422_3_gram0_run0_eq

private def box28422_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_3_gram0_run0 0 0 0 7 (111046945961443) false).map Grid.toRows)
private def box28422_3_gram0_left : Option (Grid 12) := box28422_3_gram0_leftRows.map Grid.ofRows
private theorem box28422_3_gram0_left_eq : splitChild? row28422Orientation.signs box28422_3_gram0_run0 0 0 0 7 (111046945961443) false = box28422_3_gram0_left := by decide +kernel

private def box28422_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_3_gram0_run0 0 0 0 7 (111046945961443) true).map Grid.toRows)
private def box28422_3_gram0_right : Option (Grid 12) := box28422_3_gram0_rightRows.map Grid.ofRows
private theorem box28422_3_gram0_right_eq : splitChild? row28422Orientation.signs box28422_3_gram0_run0 0 0 0 7 (111046945961443) true = box28422_3_gram0_right := by decide +kernel

private def box28422_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_3_gram0_left.bind (run row28422Orientation.signs 7 0x97817190a0729781713097207120))).map Grid.toRows)
private def box28422_3_gram1_run0 : Option (Grid 12) := box28422_3_gram1_run0Rows.map Grid.ofRows
private theorem box28422_3_gram1_run0_eq : (box28422_3_gram0_left.bind (run row28422Orientation.signs 7 0x97817190a0729781713097207120)) = box28422_3_gram1_run0 := by decide +kernel

private theorem box28422_3_gram1_run : box28422_3_gram0_left.bind (run row28422Orientation.signs 7 0x97817190a0729781713097207120) = box28422_3_gram1_run0 :=
  box28422_3_gram1_run0_eq

private def box28422_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_3_gram1_run0 0 0 4 7 (-111046945961444) false).map Grid.toRows)
private def box28422_3_gram1_left : Option (Grid 12) := box28422_3_gram1_leftRows.map Grid.ofRows
private theorem box28422_3_gram1_left_eq : splitChild? row28422Orientation.signs box28422_3_gram1_run0 0 0 4 7 (-111046945961444) false = box28422_3_gram1_left := by decide +kernel

private def box28422_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_3_gram1_run0 0 0 4 7 (-111046945961444) true).map Grid.toRows)
private def box28422_3_gram1_right : Option (Grid 12) := box28422_3_gram1_rightRows.map Grid.ofRows
private theorem box28422_3_gram1_right_eq : splitChild? row28422Orientation.signs box28422_3_gram1_run0 0 0 4 7 (-111046945961444) true = box28422_3_gram1_right := by decide +kernel

private def box28422_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_3_gram1_left.bind (run row28422Orientation.signs 8 0x71a4a1947190a970a94097a4a9749740))).map Grid.toRows)
private def box28422_3_gram2_run0 : Option (Grid 12) := box28422_3_gram2_run0Rows.map Grid.ofRows
private theorem box28422_3_gram2_run0_eq : (box28422_3_gram1_left.bind (run row28422Orientation.signs 8 0x71a4a1947190a970a94097a4a9749740)) = box28422_3_gram2_run0 := by decide +kernel

private theorem box28422_3_gram2_run : box28422_3_gram1_left.bind (run row28422Orientation.signs 8 0x71a4a1947190a970a94097a4a9749740) = box28422_3_gram2_run0 :=
  box28422_3_gram2_run0_eq

def box28422_3_gram2 : Tree 12 := .close 8 0x71a4a1947190a970a94097a4a9749740
private theorem box28422_3_gram2_checked : box28422_3_gram2.checkToFrom row28422Orientation.signs (fun _ => false) box28422_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box28422_3_gram2_run (by decide +kernel)

private def box28422_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_3_gram1_right.bind (run row28422Orientation.signs 22 0xa970a9409720a08770847082a87280729281a29082a7a287a893a2912190927082709740a1947084a9749740))).map Grid.toRows)
private def box28422_3_gram3_run0 : Option (Grid 12) := box28422_3_gram3_run0Rows.map Grid.ofRows
private theorem box28422_3_gram3_run0_eq : (box28422_3_gram1_right.bind (run row28422Orientation.signs 22 0xa970a9409720a08770847082a87280729281a29082a7a287a893a2912190927082709740a1947084a9749740)) = box28422_3_gram3_run0 := by decide +kernel

private theorem box28422_3_gram3_run : box28422_3_gram1_right.bind (run row28422Orientation.signs 22 0xa970a9409720a08770847082a87280729281a29082a7a287a893a2912190927082709740a1947084a9749740) = box28422_3_gram3_run0 :=
  box28422_3_gram3_run0_eq

def box28422_3_gram3 : Tree 12 := .close 22 0xa970a9409720a08770847082a87280729281a29082a7a287a893a2912190927082709740a1947084a9749740
private theorem box28422_3_gram3_checked : box28422_3_gram3.checkToFrom row28422Orientation.signs (fun _ => false) box28422_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box28422_3_gram3_run (by decide +kernel)

def box28422_3_gram1 : Tree 12 := .split 7 0x97817190a0729781713097207120 4 7 (-111046945961444) box28422_3_gram2 box28422_3_gram3
private theorem box28422_3_gram1_checked : box28422_3_gram1.checkToFrom row28422Orientation.signs (fun _ => false) box28422_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box28422_3_gram1_run box28422_3_gram1_left_eq box28422_3_gram1_right_eq box28422_3_gram2_checked box28422_3_gram3_checked

private theorem box28422_3_gram4_run : box28422_3_gram0_right.bind (run row28422Orientation.signs 0 0x0) = box28422_3_gram0_right :=
  run_from_zero row28422Orientation.signs 0 box28422_3_gram0_right

private def box28422_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_3_gram0_right 0 0 4 7 (-111046945961444) false).map Grid.toRows)
private def box28422_3_gram4_left : Option (Grid 12) := box28422_3_gram4_leftRows.map Grid.ofRows
private theorem box28422_3_gram4_left_eq : splitChild? row28422Orientation.signs box28422_3_gram0_right 0 0 4 7 (-111046945961444) false = box28422_3_gram4_left := by decide +kernel

private def box28422_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_3_gram0_right 0 0 4 7 (-111046945961444) true).map Grid.toRows)
private def box28422_3_gram4_right : Option (Grid 12) := box28422_3_gram4_rightRows.map Grid.ofRows
private theorem box28422_3_gram4_right_eq : splitChild? row28422Orientation.signs box28422_3_gram0_right 0 0 4 7 (-111046945961444) true = box28422_3_gram4_right := by decide +kernel

private def box28422_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_3_gram4_left.bind (run row28422Orientation.signs 1 0x97a4))).map Grid.toRows)
private def box28422_3_gram5_run0 : Option (Grid 12) := box28422_3_gram5_run0Rows.map Grid.ofRows
private theorem box28422_3_gram5_run0_eq : (box28422_3_gram4_left.bind (run row28422Orientation.signs 1 0x97a4)) = box28422_3_gram5_run0 := by decide +kernel

private theorem box28422_3_gram5_run : box28422_3_gram4_left.bind (run row28422Orientation.signs 1 0x97a4) = box28422_3_gram5_run0 :=
  box28422_3_gram5_run0_eq

private def box28422_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_3_gram5_run0 0 0 0 7 (158156286363844) false).map Grid.toRows)
private def box28422_3_gram5_left : Option (Grid 12) := box28422_3_gram5_leftRows.map Grid.ofRows
private theorem box28422_3_gram5_left_eq : splitChild? row28422Orientation.signs box28422_3_gram5_run0 0 0 0 7 (158156286363844) false = box28422_3_gram5_left := by decide +kernel

private def box28422_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_3_gram5_run0 0 0 0 7 (158156286363844) true).map Grid.toRows)
private def box28422_3_gram5_right : Option (Grid 12) := box28422_3_gram5_rightRows.map Grid.ofRows
private theorem box28422_3_gram5_right_eq : splitChild? row28422Orientation.signs box28422_3_gram5_run0 0 0 0 7 (158156286363844) true = box28422_3_gram5_right := by decide +kernel

private def box28422_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_3_gram5_left.bind (run row28422Orientation.signs 2 0x97817130))).map Grid.toRows)
private def box28422_3_gram6_run0 : Option (Grid 12) := box28422_3_gram6_run0Rows.map Grid.ofRows
private theorem box28422_3_gram6_run0_eq : (box28422_3_gram5_left.bind (run row28422Orientation.signs 2 0x97817130)) = box28422_3_gram6_run0 := by decide +kernel

private theorem box28422_3_gram6_run : box28422_3_gram5_left.bind (run row28422Orientation.signs 2 0x97817130) = box28422_3_gram6_run0 :=
  box28422_3_gram6_run0_eq

private def box28422_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_3_gram6_run0 0 0 4 7 (-158156286363845) false).map Grid.toRows)
private def box28422_3_gram6_left : Option (Grid 12) := box28422_3_gram6_leftRows.map Grid.ofRows
private theorem box28422_3_gram6_left_eq : splitChild? row28422Orientation.signs box28422_3_gram6_run0 0 0 4 7 (-158156286363845) false = box28422_3_gram6_left := by decide +kernel

private def box28422_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_3_gram6_run0 0 0 4 7 (-158156286363845) true).map Grid.toRows)
private def box28422_3_gram6_right : Option (Grid 12) := box28422_3_gram6_rightRows.map Grid.ofRows
private theorem box28422_3_gram6_right_eq : splitChild? row28422Orientation.signs box28422_3_gram6_run0 0 0 4 7 (-158156286363845) true = box28422_3_gram6_right := by decide +kernel

private def box28422_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_3_gram6_left.bind (run row28422Orientation.signs 29 0xba91ba51a190a940b19898a7a097b1a5ba7575a3a893819398737391978197a0a1907190a940a097a087a87597a4a97475a3b781978171907340))).map Grid.toRows)
private def box28422_3_gram7_run0 : Option (Grid 12) := box28422_3_gram7_run0Rows.map Grid.ofRows
private theorem box28422_3_gram7_run0_eq : (box28422_3_gram6_left.bind (run row28422Orientation.signs 29 0xba91ba51a190a940b19898a7a097b1a5ba7575a3a893819398737391978197a0a1907190a940a097a087a87597a4a97475a3b781978171907340)) = box28422_3_gram7_run0 := by decide +kernel

private theorem box28422_3_gram7_run : box28422_3_gram6_left.bind (run row28422Orientation.signs 29 0xba91ba51a190a940b19898a7a097b1a5ba7575a3a893819398737391978197a0a1907190a940a097a087a87597a4a97475a3b781978171907340) = box28422_3_gram7_run0 :=
  box28422_3_gram7_run0_eq

def box28422_3_gram7 : Tree 12 := .close 29 0xba91ba51a190a940b19898a7a097b1a5ba7575a3a893819398737391978197a0a1907190a940a097a087a87597a4a97475a3b781978171907340
private theorem box28422_3_gram7_checked : box28422_3_gram7.checkToFrom row28422Orientation.signs (fun _ => false) box28422_3_gram6_left = true :=
  Tree.checkToFrom_close_eq box28422_3_gram7_run (by decide +kernel)

private def box28422_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_3_gram6_right.bind (run row28422Orientation.signs 6 0x71a4a194a9747190a9709740))).map Grid.toRows)
private def box28422_3_gram8_run0 : Option (Grid 12) := box28422_3_gram8_run0Rows.map Grid.ofRows
private theorem box28422_3_gram8_run0_eq : (box28422_3_gram6_right.bind (run row28422Orientation.signs 6 0x71a4a194a9747190a9709740)) = box28422_3_gram8_run0 := by decide +kernel

private theorem box28422_3_gram8_run : box28422_3_gram6_right.bind (run row28422Orientation.signs 6 0x71a4a194a9747190a9709740) = box28422_3_gram8_run0 :=
  box28422_3_gram8_run0_eq

def box28422_3_gram8 : Tree 12 := .close 6 0x71a4a194a9747190a9709740
private theorem box28422_3_gram8_checked : box28422_3_gram8.checkToFrom row28422Orientation.signs (fun _ => false) box28422_3_gram6_right = true :=
  Tree.checkToFrom_close_eq box28422_3_gram8_run (by decide +kernel)

def box28422_3_gram6 : Tree 12 := .split 2 0x97817130 4 7 (-158156286363845) box28422_3_gram7 box28422_3_gram8
private theorem box28422_3_gram6_checked : box28422_3_gram6.checkToFrom row28422Orientation.signs (fun _ => false) box28422_3_gram5_left = true :=
  Tree.checkToFrom_split_eq box28422_3_gram6_run box28422_3_gram6_left_eq box28422_3_gram6_right_eq box28422_3_gram7_checked box28422_3_gram8_checked

private theorem box28422_3_gram9_run : box28422_3_gram5_right.bind (run row28422Orientation.signs 0 0x0) = box28422_3_gram5_right :=
  run_from_zero row28422Orientation.signs 0 box28422_3_gram5_right

private def box28422_3_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_3_gram5_right 0 0 4 7 (-158156286363845) false).map Grid.toRows)
private def box28422_3_gram9_left : Option (Grid 12) := box28422_3_gram9_leftRows.map Grid.ofRows
private theorem box28422_3_gram9_left_eq : splitChild? row28422Orientation.signs box28422_3_gram5_right 0 0 4 7 (-158156286363845) false = box28422_3_gram9_left := by decide +kernel

private def box28422_3_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_3_gram5_right 0 0 4 7 (-158156286363845) true).map Grid.toRows)
private def box28422_3_gram9_right : Option (Grid 12) := box28422_3_gram9_rightRows.map Grid.ofRows
private theorem box28422_3_gram9_right_eq : splitChild? row28422Orientation.signs box28422_3_gram5_right 0 0 4 7 (-158156286363845) true = box28422_3_gram9_right := by decide +kernel

private def box28422_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_3_gram9_left.bind (run row28422Orientation.signs 31 0x71b575a37391b781b19898a7b1a5ba7597a4718475a3a8938493b781978174817190a940734098308130a197a097a09470947184a9748074978171909740))).map Grid.toRows)
private def box28422_3_gram10_run0 : Option (Grid 12) := box28422_3_gram10_run0Rows.map Grid.ofRows
private theorem box28422_3_gram10_run0_eq : (box28422_3_gram9_left.bind (run row28422Orientation.signs 31 0x71b575a37391b781b19898a7b1a5ba7597a4718475a3a8938493b781978174817190a940734098308130a197a097a09470947184a9748074978171909740)) = box28422_3_gram10_run0 := by decide +kernel

private theorem box28422_3_gram10_run : box28422_3_gram9_left.bind (run row28422Orientation.signs 31 0x71b575a37391b781b19898a7b1a5ba7597a4718475a3a8938493b781978174817190a940734098308130a197a097a09470947184a9748074978171909740) = box28422_3_gram10_run0 :=
  box28422_3_gram10_run0_eq

def box28422_3_gram10 : Tree 12 := .close 31 0x71b575a37391b781b19898a7b1a5ba7597a4718475a3a8938493b781978174817190a940734098308130a197a097a09470947184a9748074978171909740
private theorem box28422_3_gram10_checked : box28422_3_gram10.checkToFrom row28422Orientation.signs (fun _ => false) box28422_3_gram9_left = true :=
  Tree.checkToFrom_close_eq box28422_3_gram10_run (by decide +kernel)

private def box28422_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_3_gram9_right.bind (run row28422Orientation.signs 4 0xa893a97497817190))).map Grid.toRows)
private def box28422_3_gram11_run0 : Option (Grid 12) := box28422_3_gram11_run0Rows.map Grid.ofRows
private theorem box28422_3_gram11_run0_eq : (box28422_3_gram9_right.bind (run row28422Orientation.signs 4 0xa893a97497817190)) = box28422_3_gram11_run0 := by decide +kernel

private theorem box28422_3_gram11_run : box28422_3_gram9_right.bind (run row28422Orientation.signs 4 0xa893a97497817190) = box28422_3_gram11_run0 :=
  box28422_3_gram11_run0_eq

private def box28422_3_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_3_gram11_run0 0 0 0 7 (181710956565044) false).map Grid.toRows)
private def box28422_3_gram11_left : Option (Grid 12) := box28422_3_gram11_leftRows.map Grid.ofRows
private theorem box28422_3_gram11_left_eq : splitChild? row28422Orientation.signs box28422_3_gram11_run0 0 0 0 7 (181710956565044) false = box28422_3_gram11_left := by decide +kernel

private def box28422_3_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_3_gram11_run0 0 0 0 7 (181710956565044) true).map Grid.toRows)
private def box28422_3_gram11_right : Option (Grid 12) := box28422_3_gram11_rightRows.map Grid.ofRows
private theorem box28422_3_gram11_right_eq : splitChild? row28422Orientation.signs box28422_3_gram11_run0 0 0 0 7 (181710956565044) true = box28422_3_gram11_right := by decide +kernel

private def box28422_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_3_gram11_left.bind (run row28422Orientation.signs 27 0x98b1b981b1a5b983ba91ba51a190a097b3a5b1a5ba90a940b084b481b451b051a097b1a550a354a1a190a940a097a940a097a0879740))).map Grid.toRows)
private def box28422_3_gram12_run0 : Option (Grid 12) := box28422_3_gram12_run0Rows.map Grid.ofRows
private theorem box28422_3_gram12_run0_eq : (box28422_3_gram11_left.bind (run row28422Orientation.signs 27 0x98b1b981b1a5b983ba91ba51a190a097b3a5b1a5ba90a940b084b481b451b051a097b1a550a354a1a190a940a097a940a097a0879740)) = box28422_3_gram12_run0 := by decide +kernel

private theorem box28422_3_gram12_run : box28422_3_gram11_left.bind (run row28422Orientation.signs 27 0x98b1b981b1a5b983ba91ba51a190a097b3a5b1a5ba90a940b084b481b451b051a097b1a550a354a1a190a940a097a940a097a0879740) = box28422_3_gram12_run0 :=
  box28422_3_gram12_run0_eq

def box28422_3_gram12 : Tree 12 := .close 27 0x98b1b981b1a5b983ba91ba51a190a097b3a5b1a5ba90a940b084b481b451b051a097b1a550a354a1a190a940a097a940a097a0879740
private theorem box28422_3_gram12_checked : box28422_3_gram12.checkToFrom row28422Orientation.signs (fun _ => false) box28422_3_gram11_left = true :=
  Tree.checkToFrom_close_eq box28422_3_gram12_run (by decide +kernel)

private def box28422_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_3_gram11_right.bind (run row28422Orientation.signs 14 0xa08795a3a89397817190a940a097a087a97497817190974071307320))).map Grid.toRows)
private def box28422_3_gram13_run0 : Option (Grid 12) := box28422_3_gram13_run0Rows.map Grid.ofRows
private theorem box28422_3_gram13_run0_eq : (box28422_3_gram11_right.bind (run row28422Orientation.signs 14 0xa08795a3a89397817190a940a097a087a97497817190974071307320)) = box28422_3_gram13_run0 := by decide +kernel

private theorem box28422_3_gram13_run : box28422_3_gram11_right.bind (run row28422Orientation.signs 14 0xa08795a3a89397817190a940a097a087a97497817190974071307320) = box28422_3_gram13_run0 :=
  box28422_3_gram13_run0_eq

private def box28422_3_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_3_gram13_run0 0 0 4 7 (-134601616162645) false).map Grid.toRows)
private def box28422_3_gram13_left : Option (Grid 12) := box28422_3_gram13_leftRows.map Grid.ofRows
private theorem box28422_3_gram13_left_eq : splitChild? row28422Orientation.signs box28422_3_gram13_run0 0 0 4 7 (-134601616162645) false = box28422_3_gram13_left := by decide +kernel

private def box28422_3_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_3_gram13_run0 0 0 4 7 (-134601616162645) true).map Grid.toRows)
private def box28422_3_gram13_right : Option (Grid 12) := box28422_3_gram13_rightRows.map Grid.ofRows
private theorem box28422_3_gram13_right_eq : splitChild? row28422Orientation.signs box28422_3_gram13_run0 0 0 4 7 (-134601616162645) true = box28422_3_gram13_right := by decide +kernel

private def box28422_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_3_gram13_left.bind (run row28422Orientation.signs 32 0x92b6b981b2818271b92121303210b296b1a592832173b9a092a0ba90b08484938271b451b051a087b1a5ba7575a3a8935491509198719571b4715371a1907190a9402130a087b1a5ba757184807475a3a89384939783a27398717590a19071903270a94097407340))).map Grid.toRows)
private def box28422_3_gram14_run0 : Option (Grid 12) := box28422_3_gram14_run0Rows.map Grid.ofRows
private theorem box28422_3_gram14_run0_eq : (box28422_3_gram13_left.bind (run row28422Orientation.signs 32 0x92b6b981b2818271b92121303210b296b1a592832173b9a092a0ba90b08484938271b451b051a087b1a5ba7575a3a8935491509198719571b4715371a1907190a9402130a087b1a5ba757184807475a3a89384939783a27398717590a19071903270a94097407340)) = box28422_3_gram14_run0 := by decide +kernel

private def box28422_3_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_3_gram14_run0.bind (run row28422Orientation.signs 20 0x92b6b981b2818271b92121303210b296b1a592832173b9a092a0ba90b08484938271b451b051a087))).map Grid.toRows)
private def box28422_3_gram14_run32 : Option (Grid 12) := box28422_3_gram14_run32Rows.map Grid.ofRows
private theorem box28422_3_gram14_run32_eq : (box28422_3_gram14_run0.bind (run row28422Orientation.signs 20 0x92b6b981b2818271b92121303210b296b1a592832173b9a092a0ba90b08484938271b451b051a087)) = box28422_3_gram14_run32 := by decide +kernel

private theorem box28422_3_gram14_run : box28422_3_gram13_left.bind (run row28422Orientation.signs 52 0x92b6b981b2818271b92121303210b296b1a592832173b9a092a0ba90b08484938271b451b051a087b1a5ba7575a3a8935491509198719571b4715371a1907190a9402130a087b1a5ba757184807475a3a89384939783a27398717590a19071903270a94097407340) = box28422_3_gram14_run32 :=
  run_from_eq row28422Orientation.signs 32 20 0x92b6b981b2818271b92121303210b296b1a592832173b9a092a0ba90b08484938271b451b051a087b1a5ba7575a3a8935491509198719571b4715371a1907190a9402130a087b1a5ba757184807475a3a89384939783a27398717590a19071903270a94097407340 box28422_3_gram14_run0_eq (box28422_3_gram14_run32_eq)

def box28422_3_gram14 : Tree 12 := .close 52 0x92b6b981b2818271b92121303210b296b1a592832173b9a092a0ba90b08484938271b451b051a087b1a5ba7575a3a8935491509198719571b4715371a1907190a9402130a087b1a5ba757184807475a3a89384939783a27398717590a19071903270a94097407340
private theorem box28422_3_gram14_checked : box28422_3_gram14.checkToFrom row28422Orientation.signs (fun _ => false) box28422_3_gram13_left = true :=
  Tree.checkToFrom_close_eq box28422_3_gram14_run (by decide +kernel)

private def box28422_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_3_gram13_right.bind (run row28422Orientation.signs 15 0xb4515491b051a940a097b1a575a495a3769254915091a1909270a9409740))).map Grid.toRows)
private def box28422_3_gram15_run0 : Option (Grid 12) := box28422_3_gram15_run0Rows.map Grid.ofRows
private theorem box28422_3_gram15_run0_eq : (box28422_3_gram13_right.bind (run row28422Orientation.signs 15 0xb4515491b051a940a097b1a575a495a3769254915091a1909270a9409740)) = box28422_3_gram15_run0 := by decide +kernel

private theorem box28422_3_gram15_run : box28422_3_gram13_right.bind (run row28422Orientation.signs 15 0xb4515491b051a940a097b1a575a495a3769254915091a1909270a9409740) = box28422_3_gram15_run0 :=
  box28422_3_gram15_run0_eq

private def box28422_3_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_3_gram15_run0 0 0 0 7 (193488291665644) false).map Grid.toRows)
private def box28422_3_gram15_left : Option (Grid 12) := box28422_3_gram15_leftRows.map Grid.ofRows
private theorem box28422_3_gram15_left_eq : splitChild? row28422Orientation.signs box28422_3_gram15_run0 0 0 0 7 (193488291665644) false = box28422_3_gram15_left := by decide +kernel

private def box28422_3_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_3_gram15_run0 0 0 0 7 (193488291665644) true).map Grid.toRows)
private def box28422_3_gram15_right : Option (Grid 12) := box28422_3_gram15_rightRows.map Grid.ofRows
private theorem box28422_3_gram15_right_eq : splitChild? row28422Orientation.signs box28422_3_gram15_run0 0 0 0 7 (193488291665644) true = box28422_3_gram15_right := by decide +kernel

private def box28422_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_3_gram15_left.bind (run row28422Orientation.signs 32 0xa396a6b563a565a3ba91ba90a690a940a34063a9a697a097b1a5b0846072a091b451b051ba906390a190a9407620a0976097b1a5b084a174769260725091b471719092709740))).map Grid.toRows)
private def box28422_3_gram16_run0 : Option (Grid 12) := box28422_3_gram16_run0Rows.map Grid.ofRows
private theorem box28422_3_gram16_run0_eq : (box28422_3_gram15_left.bind (run row28422Orientation.signs 32 0xa396a6b563a565a3ba91ba90a690a940a34063a9a697a097b1a5b0846072a091b451b051ba906390a190a9407620a0976097b1a5b084a174769260725091b471719092709740)) = box28422_3_gram16_run0 := by decide +kernel

private def box28422_3_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_3_gram16_run0.bind (run row28422Orientation.signs 3 0xa396a6b563a5))).map Grid.toRows)
private def box28422_3_gram16_run32 : Option (Grid 12) := box28422_3_gram16_run32Rows.map Grid.ofRows
private theorem box28422_3_gram16_run32_eq : (box28422_3_gram16_run0.bind (run row28422Orientation.signs 3 0xa396a6b563a5)) = box28422_3_gram16_run32 := by decide +kernel

private theorem box28422_3_gram16_run : box28422_3_gram15_left.bind (run row28422Orientation.signs 35 0xa396a6b563a565a3ba91ba90a690a940a34063a9a697a097b1a5b0846072a091b451b051ba906390a190a9407620a0976097b1a5b084a174769260725091b471719092709740) = box28422_3_gram16_run32 :=
  run_from_eq row28422Orientation.signs 32 3 0xa396a6b563a565a3ba91ba90a690a940a34063a9a697a097b1a5b0846072a091b451b051ba906390a190a9407620a0976097b1a5b084a174769260725091b471719092709740 box28422_3_gram16_run0_eq (box28422_3_gram16_run32_eq)

def box28422_3_gram16 : Tree 12 := .close 35 0xa396a6b563a565a3ba91ba90a690a940a34063a9a697a097b1a5b0846072a091b451b051ba906390a190a9407620a0976097b1a5b084a174769260725091b471719092709740
private theorem box28422_3_gram16_checked : box28422_3_gram16.checkToFrom row28422Orientation.signs (fun _ => false) box28422_3_gram15_left = true :=
  Tree.checkToFrom_close_eq box28422_3_gram16_run (by decide +kernel)

private def box28422_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_3_gram15_right.bind (run row28422Orientation.signs 32 0xa1b5b162ba91b281b1a5ba91ba90b1a5b061ba90619721736072763263718271b061b051a9406197a0976097b1a5607276325091957163719731ba906197a097b084849376429871b471b451b0516490a1907190a94061206497a0976097b1a57692607254915091957197314231a190a94071302130a087a07475a3a8939283827321738073769298717190927042703270974073407320))).map Grid.toRows)
private def box28422_3_gram17_run0 : Option (Grid 12) := box28422_3_gram17_run0Rows.map Grid.ofRows
private theorem box28422_3_gram17_run0_eq : (box28422_3_gram15_right.bind (run row28422Orientation.signs 32 0xa1b5b162ba91b281b1a5ba91ba90b1a5b061ba90619721736072763263718271b061b051a9406197a0976097b1a5607276325091957163719731ba906197a097b084849376429871b471b451b0516490a1907190a94061206497a0976097b1a57692607254915091957197314231a190a94071302130a087a07475a3a8939283827321738073769298717190927042703270974073407320)) = box28422_3_gram17_run0 := by decide +kernel

private def box28422_3_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_3_gram17_run0.bind (run row28422Orientation.signs 32 0xa1b5b162ba91b281b1a5ba91ba90b1a5b061ba90619721736072763263718271b061b051a9406197a0976097b1a5607276325091957163719731ba906197a097b084849376429871b471b451b0516490a1907190a9406120))).map Grid.toRows)
private def box28422_3_gram17_run32 : Option (Grid 12) := box28422_3_gram17_run32Rows.map Grid.ofRows
private theorem box28422_3_gram17_run32_eq : (box28422_3_gram17_run0.bind (run row28422Orientation.signs 32 0xa1b5b162ba91b281b1a5ba91ba90b1a5b061ba90619721736072763263718271b061b051a9406197a0976097b1a5607276325091957163719731ba906197a097b084849376429871b471b451b0516490a1907190a9406120)) = box28422_3_gram17_run32 := by decide +kernel

private def box28422_3_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_3_gram17_run32.bind (run row28422Orientation.signs 12 0xa1b5b162ba91b281b1a5ba91ba90b1a5b061ba9061972173))).map Grid.toRows)
private def box28422_3_gram17_run64 : Option (Grid 12) := box28422_3_gram17_run64Rows.map Grid.ofRows
private theorem box28422_3_gram17_run64_eq : (box28422_3_gram17_run32.bind (run row28422Orientation.signs 12 0xa1b5b162ba91b281b1a5ba91ba90b1a5b061ba9061972173)) = box28422_3_gram17_run64 := by decide +kernel

private theorem box28422_3_gram17_run : box28422_3_gram15_right.bind (run row28422Orientation.signs 76 0xa1b5b162ba91b281b1a5ba91ba90b1a5b061ba90619721736072763263718271b061b051a9406197a0976097b1a5607276325091957163719731ba906197a097b084849376429871b471b451b0516490a1907190a94061206497a0976097b1a57692607254915091957197314231a190a94071302130a087a07475a3a8939283827321738073769298717190927042703270974073407320) = box28422_3_gram17_run64 :=
  run_from_eq row28422Orientation.signs 32 44 0xa1b5b162ba91b281b1a5ba91ba90b1a5b061ba90619721736072763263718271b061b051a9406197a0976097b1a5607276325091957163719731ba906197a097b084849376429871b471b451b0516490a1907190a94061206497a0976097b1a57692607254915091957197314231a190a94071302130a087a07475a3a8939283827321738073769298717190927042703270974073407320 box28422_3_gram17_run0_eq (run_from_eq row28422Orientation.signs 32 12 0xa1b5b162ba91b281b1a5ba91ba90b1a5b061ba90619721736072763263718271b061b051a9406197a0976097b1a5607276325091957163719731ba906197a097b084849376429871b471b451b0516490a1907190a9406120 box28422_3_gram17_run32_eq (box28422_3_gram17_run64_eq))

def box28422_3_gram17 : Tree 12 := .close 76 0xa1b5b162ba91b281b1a5ba91ba90b1a5b061ba90619721736072763263718271b061b051a9406197a0976097b1a5607276325091957163719731ba906197a097b084849376429871b471b451b0516490a1907190a94061206497a0976097b1a57692607254915091957197314231a190a94071302130a087a07475a3a8939283827321738073769298717190927042703270974073407320
private theorem box28422_3_gram17_checked : box28422_3_gram17.checkToFrom row28422Orientation.signs (fun _ => false) box28422_3_gram15_right = true :=
  Tree.checkToFrom_close_eq box28422_3_gram17_run (by decide +kernel)

def box28422_3_gram15 : Tree 12 := .split 15 0xb4515491b051a940a097b1a575a495a3769254915091a1909270a9409740 0 7 (193488291665644) box28422_3_gram16 box28422_3_gram17
private theorem box28422_3_gram15_checked : box28422_3_gram15.checkToFrom row28422Orientation.signs (fun _ => false) box28422_3_gram13_right = true :=
  Tree.checkToFrom_split_eq box28422_3_gram15_run box28422_3_gram15_left_eq box28422_3_gram15_right_eq box28422_3_gram16_checked box28422_3_gram17_checked

def box28422_3_gram13 : Tree 12 := .split 14 0xa08795a3a89397817190a940a097a087a97497817190974071307320 4 7 (-134601616162645) box28422_3_gram14 box28422_3_gram15
private theorem box28422_3_gram13_checked : box28422_3_gram13.checkToFrom row28422Orientation.signs (fun _ => false) box28422_3_gram11_right = true :=
  Tree.checkToFrom_split_eq box28422_3_gram13_run box28422_3_gram13_left_eq box28422_3_gram13_right_eq box28422_3_gram14_checked box28422_3_gram15_checked

def box28422_3_gram11 : Tree 12 := .split 4 0xa893a97497817190 0 7 (181710956565044) box28422_3_gram12 box28422_3_gram13
private theorem box28422_3_gram11_checked : box28422_3_gram11.checkToFrom row28422Orientation.signs (fun _ => false) box28422_3_gram9_right = true :=
  Tree.checkToFrom_split_eq box28422_3_gram11_run box28422_3_gram11_left_eq box28422_3_gram11_right_eq box28422_3_gram12_checked box28422_3_gram13_checked

def box28422_3_gram9 : Tree 12 := .split 0 0x0 4 7 (-158156286363845) box28422_3_gram10 box28422_3_gram11
private theorem box28422_3_gram9_checked : box28422_3_gram9.checkToFrom row28422Orientation.signs (fun _ => false) box28422_3_gram5_right = true :=
  Tree.checkToFrom_split_eq box28422_3_gram9_run box28422_3_gram9_left_eq box28422_3_gram9_right_eq box28422_3_gram10_checked box28422_3_gram11_checked

def box28422_3_gram5 : Tree 12 := .split 1 0x97a4 0 7 (158156286363844) box28422_3_gram6 box28422_3_gram9
private theorem box28422_3_gram5_checked : box28422_3_gram5.checkToFrom row28422Orientation.signs (fun _ => false) box28422_3_gram4_left = true :=
  Tree.checkToFrom_split_eq box28422_3_gram5_run box28422_3_gram5_left_eq box28422_3_gram5_right_eq box28422_3_gram6_checked box28422_3_gram9_checked

private theorem box28422_3_gram18_run : box28422_3_gram4_right.bind (run row28422Orientation.signs 0 0x0) = box28422_3_gram4_right :=
  run_from_zero row28422Orientation.signs 0 box28422_3_gram4_right

private def box28422_3_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_3_gram4_right 0 0 4 7 (-63937605559043) false).map Grid.toRows)
private def box28422_3_gram18_left : Option (Grid 12) := box28422_3_gram18_leftRows.map Grid.ofRows
private theorem box28422_3_gram18_left_eq : splitChild? row28422Orientation.signs box28422_3_gram4_right 0 0 4 7 (-63937605559043) false = box28422_3_gram18_left := by decide +kernel

private def box28422_3_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_3_gram4_right 0 0 4 7 (-63937605559043) true).map Grid.toRows)
private def box28422_3_gram18_right : Option (Grid 12) := box28422_3_gram18_rightRows.map Grid.ofRows
private theorem box28422_3_gram18_right_eq : splitChild? row28422Orientation.signs box28422_3_gram4_right 0 0 4 7 (-63937605559043) true = box28422_3_gram18_right := by decide +kernel

private def box28422_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_3_gram18_left.bind (run row28422Orientation.signs 7 0x9781719097a47184708497817140))).map Grid.toRows)
private def box28422_3_gram19_run0 : Option (Grid 12) := box28422_3_gram19_run0Rows.map Grid.ofRows
private theorem box28422_3_gram19_run0_eq : (box28422_3_gram18_left.bind (run row28422Orientation.signs 7 0x9781719097a47184708497817140)) = box28422_3_gram19_run0 := by decide +kernel

private theorem box28422_3_gram19_run : box28422_3_gram18_left.bind (run row28422Orientation.signs 7 0x9781719097a47184708497817140) = box28422_3_gram19_run0 :=
  box28422_3_gram19_run0_eq

private def box28422_3_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_3_gram19_run0 0 0 0 7 (163978677979751) false).map Grid.toRows)
private def box28422_3_gram19_left : Option (Grid 12) := box28422_3_gram19_leftRows.map Grid.ofRows
private theorem box28422_3_gram19_left_eq : splitChild? row28422Orientation.signs box28422_3_gram19_run0 0 0 0 7 (163978677979751) false = box28422_3_gram19_left := by decide +kernel

private def box28422_3_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_3_gram19_run0 0 0 0 7 (163978677979751) true).map Grid.toRows)
private def box28422_3_gram19_right : Option (Grid 12) := box28422_3_gram19_rightRows.map Grid.ofRows
private theorem box28422_3_gram19_right_eq : splitChild? row28422Orientation.signs box28422_3_gram19_run0 0 0 0 7 (163978677979751) true = box28422_3_gram19_right := by decide +kernel

private def box28422_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_3_gram19_left.bind (run row28422Orientation.signs 23 0xa870a8408430a0878074a89384938093709197817481987197a07190a940a09771a4a194a094a974978171909740))).map Grid.toRows)
private def box28422_3_gram20_run0 : Option (Grid 12) := box28422_3_gram20_run0Rows.map Grid.ofRows
private theorem box28422_3_gram20_run0_eq : (box28422_3_gram19_left.bind (run row28422Orientation.signs 23 0xa870a8408430a0878074a89384938093709197817481987197a07190a940a09771a4a194a094a974978171909740)) = box28422_3_gram20_run0 := by decide +kernel

private theorem box28422_3_gram20_run : box28422_3_gram19_left.bind (run row28422Orientation.signs 23 0xa870a8408430a0878074a89384938093709197817481987197a07190a940a09771a4a194a094a974978171909740) = box28422_3_gram20_run0 :=
  box28422_3_gram20_run0_eq

def box28422_3_gram20 : Tree 12 := .close 23 0xa870a8408430a0878074a89384938093709197817481987197a07190a940a09771a4a194a094a974978171909740
private theorem box28422_3_gram20_checked : box28422_3_gram20.checkToFrom row28422Orientation.signs (fun _ => false) box28422_3_gram19_left = true :=
  Tree.checkToFrom_close_eq box28422_3_gram20_run (by decide +kernel)

private def box28422_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_3_gram19_right.bind (run row28422Orientation.signs 32 0xb187b1a5a195719497b1ba91b791b78195b6b1a565a3ba91b971a690a190a94063a9a097b1a5ba90a940a097a694b084b4516490a940b1a5649360725491ba9063a9a097a694b08495a36493b451b0515041a94063a9a697a09776925491a0919781b481987171909270a940a0979276b1a595a37692a09197816390a19071909270a940a097978198717190a940a09760729781a940a097a0947184a97476929781719092709740))).map Grid.toRows)
private def box28422_3_gram21_run0 : Option (Grid 12) := box28422_3_gram21_run0Rows.map Grid.ofRows
private theorem box28422_3_gram21_run0_eq : (box28422_3_gram19_right.bind (run row28422Orientation.signs 32 0xb187b1a5a195719497b1ba91b791b78195b6b1a565a3ba91b971a690a190a94063a9a097b1a5ba90a940a097a694b084b4516490a940b1a5649360725491ba9063a9a097a694b08495a36493b451b0515041a94063a9a697a09776925491a0919781b481987171909270a940a0979276b1a595a37692a09197816390a19071909270a940a097978198717190a940a09760729781a940a097a0947184a97476929781719092709740)) = box28422_3_gram21_run0 := by decide +kernel

private def box28422_3_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_3_gram21_run0.bind (run row28422Orientation.signs 32 0xb187b1a5a195719497b1ba91b791b78195b6b1a565a3ba91b971a690a190a94063a9a097b1a5ba90a940a097a694b084b4516490a940b1a5649360725491ba9063a9a097a694b08495a36493b451b0515041a94063a9a697a09776925491a0919781b48198717190))).map Grid.toRows)
private def box28422_3_gram21_run32 : Option (Grid 12) := box28422_3_gram21_run32Rows.map Grid.ofRows
private theorem box28422_3_gram21_run32_eq : (box28422_3_gram21_run0.bind (run row28422Orientation.signs 32 0xb187b1a5a195719497b1ba91b791b78195b6b1a565a3ba91b971a690a190a94063a9a097b1a5ba90a940a097a694b084b4516490a940b1a5649360725491ba9063a9a097a694b08495a36493b451b0515041a94063a9a697a09776925491a0919781b48198717190)) = box28422_3_gram21_run32 := by decide +kernel

private def box28422_3_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_3_gram21_run32.bind (run row28422Orientation.signs 20 0xb187b1a5a195719497b1ba91b791b78195b6b1a565a3ba91b971a690a190a94063a9a097b1a5ba90))).map Grid.toRows)
private def box28422_3_gram21_run64 : Option (Grid 12) := box28422_3_gram21_run64Rows.map Grid.ofRows
private theorem box28422_3_gram21_run64_eq : (box28422_3_gram21_run32.bind (run row28422Orientation.signs 20 0xb187b1a5a195719497b1ba91b791b78195b6b1a565a3ba91b971a690a190a94063a9a097b1a5ba90)) = box28422_3_gram21_run64 := by decide +kernel

private theorem box28422_3_gram21_run : box28422_3_gram19_right.bind (run row28422Orientation.signs 84 0xb187b1a5a195719497b1ba91b791b78195b6b1a565a3ba91b971a690a190a94063a9a097b1a5ba90a940a097a694b084b4516490a940b1a5649360725491ba9063a9a097a694b08495a36493b451b0515041a94063a9a697a09776925491a0919781b481987171909270a940a0979276b1a595a37692a09197816390a19071909270a940a097978198717190a940a09760729781a940a097a0947184a97476929781719092709740) = box28422_3_gram21_run64 :=
  run_from_eq row28422Orientation.signs 32 52 0xb187b1a5a195719497b1ba91b791b78195b6b1a565a3ba91b971a690a190a94063a9a097b1a5ba90a940a097a694b084b4516490a940b1a5649360725491ba9063a9a097a694b08495a36493b451b0515041a94063a9a697a09776925491a0919781b481987171909270a940a0979276b1a595a37692a09197816390a19071909270a940a097978198717190a940a09760729781a940a097a0947184a97476929781719092709740 box28422_3_gram21_run0_eq (run_from_eq row28422Orientation.signs 32 20 0xb187b1a5a195719497b1ba91b791b78195b6b1a565a3ba91b971a690a190a94063a9a097b1a5ba90a940a097a694b084b4516490a940b1a5649360725491ba9063a9a097a694b08495a36493b451b0515041a94063a9a697a09776925491a0919781b48198717190 box28422_3_gram21_run32_eq (box28422_3_gram21_run64_eq))

def box28422_3_gram21 : Tree 12 := .close 84 0xb187b1a5a195719497b1ba91b791b78195b6b1a565a3ba91b971a690a190a94063a9a097b1a5ba90a940a097a694b084b4516490a940b1a5649360725491ba9063a9a097a694b08495a36493b451b0515041a94063a9a697a09776925491a0919781b481987171909270a940a0979276b1a595a37692a09197816390a19071909270a940a097978198717190a940a09760729781a940a097a0947184a97476929781719092709740
private theorem box28422_3_gram21_checked : box28422_3_gram21.checkToFrom row28422Orientation.signs (fun _ => false) box28422_3_gram19_right = true :=
  Tree.checkToFrom_close_eq box28422_3_gram21_run (by decide +kernel)

def box28422_3_gram19 : Tree 12 := .split 7 0x9781719097a47184708497817140 0 7 (163978677979751) box28422_3_gram20 box28422_3_gram21
private theorem box28422_3_gram19_checked : box28422_3_gram19.checkToFrom row28422Orientation.signs (fun _ => false) box28422_3_gram18_left = true :=
  Tree.checkToFrom_split_eq box28422_3_gram19_run box28422_3_gram19_left_eq box28422_3_gram19_right_eq box28422_3_gram20_checked box28422_3_gram21_checked

private def box28422_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_3_gram18_right.bind (run row28422Orientation.signs 2 0x40878074))).map Grid.toRows)
private def box28422_3_gram22_run0 : Option (Grid 12) := box28422_3_gram22_run0Rows.map Grid.ofRows
private theorem box28422_3_gram22_run0_eq : (box28422_3_gram18_right.bind (run row28422Orientation.signs 2 0x40878074)) = box28422_3_gram22_run0 := by decide +kernel

private theorem box28422_3_gram22_run : box28422_3_gram18_right.bind (run row28422Orientation.signs 2 0x40878074) = box28422_3_gram22_run0 :=
  box28422_3_gram22_run0_eq

def box28422_3_gram22 : Tree 12 := .close 2 0x40878074
private theorem box28422_3_gram22_checked : box28422_3_gram22.checkToFrom row28422Orientation.signs (fun _ => false) box28422_3_gram18_right = true :=
  Tree.checkToFrom_close_eq box28422_3_gram22_run (by decide +kernel)

def box28422_3_gram18 : Tree 12 := .split 0 0x0 4 7 (-63937605559043) box28422_3_gram19 box28422_3_gram22
private theorem box28422_3_gram18_checked : box28422_3_gram18.checkToFrom row28422Orientation.signs (fun _ => false) box28422_3_gram4_right = true :=
  Tree.checkToFrom_split_eq box28422_3_gram18_run box28422_3_gram18_left_eq box28422_3_gram18_right_eq box28422_3_gram19_checked box28422_3_gram22_checked

def box28422_3_gram4 : Tree 12 := .split 0 0x0 4 7 (-111046945961444) box28422_3_gram5 box28422_3_gram18
private theorem box28422_3_gram4_checked : box28422_3_gram4.checkToFrom row28422Orientation.signs (fun _ => false) box28422_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box28422_3_gram4_run box28422_3_gram4_left_eq box28422_3_gram4_right_eq box28422_3_gram5_checked box28422_3_gram18_checked

def box28422_3_gram0 : Tree 12 := .split 6 0x2130854154a3a04390439531 0 7 (111046945961443) box28422_3_gram1 box28422_3_gram4
private theorem box28422_3_gram0_checked : box28422_3_gram0.checkToFrom row28422Orientation.signs (fun _ => false) box28422_3_start = true :=
  Tree.checkToFrom_split_eq box28422_3_gram0_run box28422_3_gram0_left_eq box28422_3_gram0_right_eq box28422_3_gram1_checked box28422_3_gram4_checked

def box28422_3 : CoherenceTree 12 := .box box28422_3_gram0

theorem box28422_3_checked : box28422_3.withAngles row28422Pattern row28422Orientation.signs row28422Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row28422Pattern) (s := row28422Orientation.signs) (cuts := row28422Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box28422_3_gram0)
    box28422_3_start_eq box28422_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
