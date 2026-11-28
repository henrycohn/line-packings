module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box07.Bounds

/-! # Gram checks for row 27686 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_7_gram23_run : box27686_7_gram22_left.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram22_left :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram22_left

private def box27686_7_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram22_left 0 0 3 7 (-35992111396689) false).map Grid.toRows)
private def box27686_7_gram23_left : Option (Grid 12) := box27686_7_gram23_leftRows.map Grid.ofRows
private theorem box27686_7_gram23_left_eq : splitChild? row27686Orientation.signs box27686_7_gram22_left 0 0 3 7 (-35992111396689) false = box27686_7_gram23_left := by decide +kernel

private def box27686_7_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram22_left 0 0 3 7 (-35992111396689) true).map Grid.toRows)
private def box27686_7_gram23_right : Option (Grid 12) := box27686_7_gram23_rightRows.map Grid.ofRows
private theorem box27686_7_gram23_right_eq : splitChild? row27686Orientation.signs box27686_7_gram22_left 0 0 3 7 (-35992111396689) true = box27686_7_gram23_right := by decide +kernel

private theorem box27686_7_gram24_run : box27686_7_gram23_left.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram23_left :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram23_left

private def box27686_7_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram23_left 0 0 1 7 (-158290810099674) false).map Grid.toRows)
private def box27686_7_gram24_left : Option (Grid 12) := box27686_7_gram24_leftRows.map Grid.ofRows
private theorem box27686_7_gram24_left_eq : splitChild? row27686Orientation.signs box27686_7_gram23_left 0 0 1 7 (-158290810099674) false = box27686_7_gram24_left := by decide +kernel

private def box27686_7_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram23_left 0 0 1 7 (-158290810099674) true).map Grid.toRows)
private def box27686_7_gram24_right : Option (Grid 12) := box27686_7_gram24_rightRows.map Grid.ofRows
private theorem box27686_7_gram24_right_eq : splitChild? row27686Orientation.signs box27686_7_gram23_left 0 0 1 7 (-158290810099674) true = box27686_7_gram24_right := by decide +kernel

private def box27686_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram24_left.bind (run row27686Orientation.signs 6 0x439191745471974075417031))).map Grid.toRows)
private def box27686_7_gram25_run0 : Option (Grid 12) := box27686_7_gram25_run0Rows.map Grid.ofRows
private theorem box27686_7_gram25_run0_eq : (box27686_7_gram24_left.bind (run row27686Orientation.signs 6 0x439191745471974075417031)) = box27686_7_gram25_run0 := by decide +kernel

private theorem box27686_7_gram25_run : box27686_7_gram24_left.bind (run row27686Orientation.signs 6 0x439191745471974075417031) = box27686_7_gram25_run0 :=
  box27686_7_gram25_run0_eq

private def box27686_7_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram25_run0 0 0 1 10 (64341176766531) false).map Grid.toRows)
private def box27686_7_gram25_left : Option (Grid 12) := box27686_7_gram25_leftRows.map Grid.ofRows
private theorem box27686_7_gram25_left_eq : splitChild? row27686Orientation.signs box27686_7_gram25_run0 0 0 1 10 (64341176766531) false = box27686_7_gram25_left := by decide +kernel

private def box27686_7_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram25_run0 0 0 1 10 (64341176766531) true).map Grid.toRows)
private def box27686_7_gram25_right : Option (Grid 12) := box27686_7_gram25_rightRows.map Grid.ofRows
private theorem box27686_7_gram25_right_eq : splitChild? row27686Orientation.signs box27686_7_gram25_run0 0 0 1 10 (64341176766531) true = box27686_7_gram25_right := by decide +kernel

private def box27686_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram25_left.bind (run row27686Orientation.signs 27 0x73a88793a34173419831974071a4a1749173a471437173417031974071a4a1744391a4717341703171a4a1749173a47171a4a174a451))).map Grid.toRows)
private def box27686_7_gram26_run0 : Option (Grid 12) := box27686_7_gram26_run0Rows.map Grid.ofRows
private theorem box27686_7_gram26_run0_eq : (box27686_7_gram25_left.bind (run row27686Orientation.signs 27 0x73a88793a34173419831974071a4a1749173a471437173417031974071a4a1744391a4717341703171a4a1749173a47171a4a174a451)) = box27686_7_gram26_run0 := by decide +kernel

private theorem box27686_7_gram26_run : box27686_7_gram25_left.bind (run row27686Orientation.signs 27 0x73a88793a34173419831974071a4a1749173a471437173417031974071a4a1744391a4717341703171a4a1749173a47171a4a174a451) = box27686_7_gram26_run0 :=
  box27686_7_gram26_run0_eq

def box27686_7_gram26 : Tree 12 := .close 27 0x73a88793a34173419831974071a4a1749173a471437173417031974071a4a1744391a4717341703171a4a1749173a47171a4a174a451
private theorem box27686_7_gram26_checked : box27686_7_gram26.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram25_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram26_run (by decide +kernel)

private theorem box27686_7_gram27_run : box27686_7_gram25_right.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram25_right :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram25_right

private def box27686_7_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram25_right 0 0 3 7 (-60117885212983) false).map Grid.toRows)
private def box27686_7_gram27_left : Option (Grid 12) := box27686_7_gram27_leftRows.map Grid.ofRows
private theorem box27686_7_gram27_left_eq : splitChild? row27686Orientation.signs box27686_7_gram25_right 0 0 3 7 (-60117885212983) false = box27686_7_gram27_left := by decide +kernel

private def box27686_7_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram25_right 0 0 3 7 (-60117885212983) true).map Grid.toRows)
private def box27686_7_gram27_right : Option (Grid 12) := box27686_7_gram27_rightRows.map Grid.ofRows
private theorem box27686_7_gram27_right_eq : splitChild? row27686Orientation.signs box27686_7_gram25_right 0 0 3 7 (-60117885212983) true = box27686_7_gram27_right := by decide +kernel

private def box27686_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram27_left.bind (run row27686Orientation.signs 12 0x73a88793a34198319173a471974071307341439191737031))).map Grid.toRows)
private def box27686_7_gram28_run0 : Option (Grid 12) := box27686_7_gram28_run0Rows.map Grid.ofRows
private theorem box27686_7_gram28_run0_eq : (box27686_7_gram27_left.bind (run row27686Orientation.signs 12 0x73a88793a34198319173a471974071307341439191737031)) = box27686_7_gram28_run0 := by decide +kernel

private theorem box27686_7_gram28_run : box27686_7_gram27_left.bind (run row27686Orientation.signs 12 0x73a88793a34198319173a471974071307341439191737031) = box27686_7_gram28_run0 :=
  box27686_7_gram28_run0_eq

def box27686_7_gram28 : Tree 12 := .close 12 0x73a88793a34198319173a471974071307341439191737031
private theorem box27686_7_gram28_checked : box27686_7_gram28.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram27_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram28_run (by decide +kernel)

private theorem box27686_7_gram29_run : box27686_7_gram27_right.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram27_right :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram27_right

private def box27686_7_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram27_right 0 0 1 10 (87828585099816) false).map Grid.toRows)
private def box27686_7_gram29_left : Option (Grid 12) := box27686_7_gram29_leftRows.map Grid.ofRows
private theorem box27686_7_gram29_left_eq : splitChild? row27686Orientation.signs box27686_7_gram27_right 0 0 1 10 (87828585099816) false = box27686_7_gram29_left := by decide +kernel

private def box27686_7_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram27_right 0 0 1 10 (87828585099816) true).map Grid.toRows)
private def box27686_7_gram29_right : Option (Grid 12) := box27686_7_gram29_rightRows.map Grid.ofRows
private theorem box27686_7_gram29_right_eq : splitChild? row27686Orientation.signs box27686_7_gram27_right 0 0 1 10 (87828585099816) true = box27686_7_gram29_right := by decide +kernel

private theorem box27686_7_gram30_run : box27686_7_gram29_left.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram29_left :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram29_left

private def box27686_7_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram29_left 0 0 1 7 (-180782415013582) false).map Grid.toRows)
private def box27686_7_gram30_left : Option (Grid 12) := box27686_7_gram30_leftRows.map Grid.ofRows
private theorem box27686_7_gram30_left_eq : splitChild? row27686Orientation.signs box27686_7_gram29_left 0 0 1 7 (-180782415013582) false = box27686_7_gram30_left := by decide +kernel

private def box27686_7_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram29_left 0 0 1 7 (-180782415013582) true).map Grid.toRows)
private def box27686_7_gram30_right : Option (Grid 12) := box27686_7_gram30_rightRows.map Grid.ofRows
private theorem box27686_7_gram30_right_eq : splitChild? row27686Orientation.signs box27686_7_gram29_left 0 0 1 7 (-180782415013582) true = box27686_7_gram30_right := by decide +kernel

private def box27686_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram30_left.bind (run row27686Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27686_7_gram31_run0 : Option (Grid 12) := box27686_7_gram31_run0Rows.map Grid.ofRows
private theorem box27686_7_gram31_run0_eq : (box27686_7_gram30_left.bind (run row27686Orientation.signs 1 0x7210)) = box27686_7_gram31_run0 := by decide +kernel

private theorem box27686_7_gram31_run : box27686_7_gram30_left.bind (run row27686Orientation.signs 1 0x7210) = box27686_7_gram31_run0 :=
  box27686_7_gram31_run0_eq

def box27686_7_gram31 : Tree 12 := .close 1 0x7210
private theorem box27686_7_gram31_checked : box27686_7_gram31.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram30_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram31_run (by decide +kernel)

private def box27686_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram30_right.bind (run row27686Orientation.signs 12 0xa08480a38493a0838091a341a041983140319173a4714371))).map Grid.toRows)
private def box27686_7_gram32_run0 : Option (Grid 12) := box27686_7_gram32_run0Rows.map Grid.ofRows
private theorem box27686_7_gram32_run0_eq : (box27686_7_gram30_right.bind (run row27686Orientation.signs 12 0xa08480a38493a0838091a341a041983140319173a4714371)) = box27686_7_gram32_run0 := by decide +kernel

private theorem box27686_7_gram32_run : box27686_7_gram30_right.bind (run row27686Orientation.signs 12 0xa08480a38493a0838091a341a041983140319173a4714371) = box27686_7_gram32_run0 :=
  box27686_7_gram32_run0_eq

def box27686_7_gram32 : Tree 12 := .close 12 0xa08480a38493a0838091a341a041983140319173a4714371
private theorem box27686_7_gram32_checked : box27686_7_gram32.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram30_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram32_run (by decide +kernel)

def box27686_7_gram30 : Tree 12 := .split 0 0x0 1 7 (-180782415013582) box27686_7_gram31 box27686_7_gram32
private theorem box27686_7_gram30_checked : box27686_7_gram30.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram29_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram30_run box27686_7_gram30_left_eq box27686_7_gram30_right_eq box27686_7_gram31_checked box27686_7_gram32_checked

private def box27686_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram29_right.bind (run row27686Orientation.signs 1 0x4370))).map Grid.toRows)
private def box27686_7_gram33_run0 : Option (Grid 12) := box27686_7_gram33_run0Rows.map Grid.ofRows
private theorem box27686_7_gram33_run0_eq : (box27686_7_gram29_right.bind (run row27686Orientation.signs 1 0x4370)) = box27686_7_gram33_run0 := by decide +kernel

private theorem box27686_7_gram33_run : box27686_7_gram29_right.bind (run row27686Orientation.signs 1 0x4370) = box27686_7_gram33_run0 :=
  box27686_7_gram33_run0_eq

private def box27686_7_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram33_run0 0 0 1 7 (-180782415013582) false).map Grid.toRows)
private def box27686_7_gram33_left : Option (Grid 12) := box27686_7_gram33_leftRows.map Grid.ofRows
private theorem box27686_7_gram33_left_eq : splitChild? row27686Orientation.signs box27686_7_gram33_run0 0 0 1 7 (-180782415013582) false = box27686_7_gram33_left := by decide +kernel

private def box27686_7_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram33_run0 0 0 1 7 (-180782415013582) true).map Grid.toRows)
private def box27686_7_gram33_right : Option (Grid 12) := box27686_7_gram33_rightRows.map Grid.ofRows
private theorem box27686_7_gram33_right_eq : splitChild? row27686Orientation.signs box27686_7_gram33_run0 0 0 1 7 (-180782415013582) true = box27686_7_gram33_right := by decide +kernel

private def box27686_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram33_left.bind (run row27686Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27686_7_gram34_run0 : Option (Grid 12) := box27686_7_gram34_run0Rows.map Grid.ofRows
private theorem box27686_7_gram34_run0_eq : (box27686_7_gram33_left.bind (run row27686Orientation.signs 1 0x7210)) = box27686_7_gram34_run0 := by decide +kernel

private theorem box27686_7_gram34_run : box27686_7_gram33_left.bind (run row27686Orientation.signs 1 0x7210) = box27686_7_gram34_run0 :=
  box27686_7_gram34_run0_eq

def box27686_7_gram34 : Tree 12 := .close 1 0x7210
private theorem box27686_7_gram34_checked : box27686_7_gram34.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram33_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram34_run (by decide +kernel)

private def box27686_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram33_right.bind (run row27686Orientation.signs 12 0xa08480a38493a0838091a341a04198319173a47143717341))).map Grid.toRows)
private def box27686_7_gram35_run0 : Option (Grid 12) := box27686_7_gram35_run0Rows.map Grid.ofRows
private theorem box27686_7_gram35_run0_eq : (box27686_7_gram33_right.bind (run row27686Orientation.signs 12 0xa08480a38493a0838091a341a04198319173a47143717341)) = box27686_7_gram35_run0 := by decide +kernel

private theorem box27686_7_gram35_run : box27686_7_gram33_right.bind (run row27686Orientation.signs 12 0xa08480a38493a0838091a341a04198319173a47143717341) = box27686_7_gram35_run0 :=
  box27686_7_gram35_run0_eq

def box27686_7_gram35 : Tree 12 := .close 12 0xa08480a38493a0838091a341a04198319173a47143717341
private theorem box27686_7_gram35_checked : box27686_7_gram35.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram33_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram35_run (by decide +kernel)

def box27686_7_gram33 : Tree 12 := .split 1 0x4370 1 7 (-180782415013582) box27686_7_gram34 box27686_7_gram35
private theorem box27686_7_gram33_checked : box27686_7_gram33.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram29_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram33_run box27686_7_gram33_left_eq box27686_7_gram33_right_eq box27686_7_gram34_checked box27686_7_gram35_checked

def box27686_7_gram29 : Tree 12 := .split 0 0x0 1 10 (87828585099816) box27686_7_gram30 box27686_7_gram33
private theorem box27686_7_gram29_checked : box27686_7_gram29.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram27_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram29_run box27686_7_gram29_left_eq box27686_7_gram29_right_eq box27686_7_gram30_checked box27686_7_gram33_checked

def box27686_7_gram27 : Tree 12 := .split 0 0x0 3 7 (-60117885212983) box27686_7_gram28 box27686_7_gram29
private theorem box27686_7_gram27_checked : box27686_7_gram27.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram25_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram27_run box27686_7_gram27_left_eq box27686_7_gram27_right_eq box27686_7_gram28_checked box27686_7_gram29_checked

def box27686_7_gram25 : Tree 12 := .split 6 0x439191745471974075417031 1 10 (64341176766531) box27686_7_gram26 box27686_7_gram27
private theorem box27686_7_gram25_checked : box27686_7_gram25.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram24_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram25_run box27686_7_gram25_left_eq box27686_7_gram25_right_eq box27686_7_gram26_checked box27686_7_gram27_checked

private theorem box27686_7_gram36_run : box27686_7_gram24_right.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram24_right :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram24_right

private def box27686_7_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram24_right 0 0 1 10 (64341176766531) false).map Grid.toRows)
private def box27686_7_gram36_left : Option (Grid 12) := box27686_7_gram36_leftRows.map Grid.ofRows
private theorem box27686_7_gram36_left_eq : splitChild? row27686Orientation.signs box27686_7_gram24_right 0 0 1 10 (64341176766531) false = box27686_7_gram36_left := by decide +kernel

private def box27686_7_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram24_right 0 0 1 10 (64341176766531) true).map Grid.toRows)
private def box27686_7_gram36_right : Option (Grid 12) := box27686_7_gram36_rightRows.map Grid.ofRows
private theorem box27686_7_gram36_right_eq : splitChild? row27686Orientation.signs box27686_7_gram24_right 0 0 1 10 (64341176766531) true = box27686_7_gram36_right := by decide +kernel

private theorem box27686_7_gram37_run : box27686_7_gram36_left.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram36_left :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram36_left

private def box27686_7_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram36_left 0 0 1 7 (-134803401766389) false).map Grid.toRows)
private def box27686_7_gram37_left : Option (Grid 12) := box27686_7_gram37_leftRows.map Grid.ofRows
private theorem box27686_7_gram37_left_eq : splitChild? row27686Orientation.signs box27686_7_gram36_left 0 0 1 7 (-134803401766389) false = box27686_7_gram37_left := by decide +kernel

private def box27686_7_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram36_left 0 0 1 7 (-134803401766389) true).map Grid.toRows)
private def box27686_7_gram37_right : Option (Grid 12) := box27686_7_gram37_rightRows.map Grid.ofRows
private theorem box27686_7_gram37_right_eq : splitChild? row27686Orientation.signs box27686_7_gram36_left 0 0 1 7 (-134803401766389) true = box27686_7_gram37_right := by decide +kernel

private def box27686_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram37_left.bind (run row27686Orientation.signs 7 0x417373414371734143a7a471a371))).map Grid.toRows)
private def box27686_7_gram38_run0 : Option (Grid 12) := box27686_7_gram38_run0Rows.map Grid.ofRows
private theorem box27686_7_gram38_run0_eq : (box27686_7_gram37_left.bind (run row27686Orientation.signs 7 0x417373414371734143a7a471a371)) = box27686_7_gram38_run0 := by decide +kernel

private theorem box27686_7_gram38_run : box27686_7_gram37_left.bind (run row27686Orientation.signs 7 0x417373414371734143a7a471a371) = box27686_7_gram38_run0 :=
  box27686_7_gram38_run0_eq

def box27686_7_gram38 : Tree 12 := .close 7 0x417373414371734143a7a471a371
private theorem box27686_7_gram38_checked : box27686_7_gram38.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram37_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram38_run (by decide +kernel)

private def box27686_7_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram37_right.bind (run row27686Orientation.signs 6 0x71434371734143a7a471a371))).map Grid.toRows)
private def box27686_7_gram39_run0 : Option (Grid 12) := box27686_7_gram39_run0Rows.map Grid.ofRows
private theorem box27686_7_gram39_run0_eq : (box27686_7_gram37_right.bind (run row27686Orientation.signs 6 0x71434371734143a7a471a371)) = box27686_7_gram39_run0 := by decide +kernel

private theorem box27686_7_gram39_run : box27686_7_gram37_right.bind (run row27686Orientation.signs 6 0x71434371734143a7a471a371) = box27686_7_gram39_run0 :=
  box27686_7_gram39_run0_eq

def box27686_7_gram39 : Tree 12 := .close 6 0x71434371734143a7a471a371
private theorem box27686_7_gram39_checked : box27686_7_gram39.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram37_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram39_run (by decide +kernel)

def box27686_7_gram37 : Tree 12 := .split 0 0x0 1 7 (-134803401766389) box27686_7_gram38 box27686_7_gram39
private theorem box27686_7_gram37_checked : box27686_7_gram37.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram36_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram37_run box27686_7_gram37_left_eq box27686_7_gram37_right_eq box27686_7_gram38_checked box27686_7_gram39_checked

private def box27686_7_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram36_right.bind (run row27686Orientation.signs 3 0x75a154a1a471))).map Grid.toRows)
private def box27686_7_gram40_run0 : Option (Grid 12) := box27686_7_gram40_run0Rows.map Grid.ofRows
private theorem box27686_7_gram40_run0_eq : (box27686_7_gram36_right.bind (run row27686Orientation.signs 3 0x75a154a1a471)) = box27686_7_gram40_run0 := by decide +kernel

private theorem box27686_7_gram40_run : box27686_7_gram36_right.bind (run row27686Orientation.signs 3 0x75a154a1a471) = box27686_7_gram40_run0 :=
  box27686_7_gram40_run0_eq

private def box27686_7_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram40_run0 0 0 3 7 (-59626740539349) false).map Grid.toRows)
private def box27686_7_gram40_left : Option (Grid 12) := box27686_7_gram40_leftRows.map Grid.ofRows
private theorem box27686_7_gram40_left_eq : splitChild? row27686Orientation.signs box27686_7_gram40_run0 0 0 3 7 (-59626740539349) false = box27686_7_gram40_left := by decide +kernel

private def box27686_7_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram40_run0 0 0 3 7 (-59626740539349) true).map Grid.toRows)
private def box27686_7_gram40_right : Option (Grid 12) := box27686_7_gram40_rightRows.map Grid.ofRows
private theorem box27686_7_gram40_right_eq : splitChild? row27686Orientation.signs box27686_7_gram40_run0 0 0 3 7 (-59626740539349) true = box27686_7_gram40_right := by decide +kernel

private def box27686_7_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram40_left.bind (run row27686Orientation.signs 6 0x734143919174973173414375))).map Grid.toRows)
private def box27686_7_gram41_run0 : Option (Grid 12) := box27686_7_gram41_run0Rows.map Grid.ofRows
private theorem box27686_7_gram41_run0_eq : (box27686_7_gram40_left.bind (run row27686Orientation.signs 6 0x734143919174973173414375)) = box27686_7_gram41_run0 := by decide +kernel

private theorem box27686_7_gram41_run : box27686_7_gram40_left.bind (run row27686Orientation.signs 6 0x734143919174973173414375) = box27686_7_gram41_run0 :=
  box27686_7_gram41_run0_eq

def box27686_7_gram41 : Tree 12 := .close 6 0x734143919174973173414375
private theorem box27686_7_gram41_checked : box27686_7_gram41.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram40_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram41_run (by decide +kernel)

private theorem box27686_7_gram42_run : box27686_7_gram40_right.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram40_right :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram40_right

private def box27686_7_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram40_right 0 0 1 7 (-134803401766389) false).map Grid.toRows)
private def box27686_7_gram42_left : Option (Grid 12) := box27686_7_gram42_leftRows.map Grid.ofRows
private theorem box27686_7_gram42_left_eq : splitChild? row27686Orientation.signs box27686_7_gram40_right 0 0 1 7 (-134803401766389) false = box27686_7_gram42_left := by decide +kernel

private def box27686_7_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram40_right 0 0 1 7 (-134803401766389) true).map Grid.toRows)
private def box27686_7_gram42_right : Option (Grid 12) := box27686_7_gram42_rightRows.map Grid.ofRows
private theorem box27686_7_gram42_right_eq : splitChild? row27686Orientation.signs box27686_7_gram40_right 0 0 1 7 (-134803401766389) true = box27686_7_gram42_right := by decide +kernel

private def box27686_7_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram42_left.bind (run row27686Orientation.signs 5 0x417373414371437575a1))).map Grid.toRows)
private def box27686_7_gram43_run0 : Option (Grid 12) := box27686_7_gram43_run0Rows.map Grid.ofRows
private theorem box27686_7_gram43_run0_eq : (box27686_7_gram42_left.bind (run row27686Orientation.signs 5 0x417373414371437575a1)) = box27686_7_gram43_run0 := by decide +kernel

private theorem box27686_7_gram43_run : box27686_7_gram42_left.bind (run row27686Orientation.signs 5 0x417373414371437575a1) = box27686_7_gram43_run0 :=
  box27686_7_gram43_run0_eq

def box27686_7_gram43 : Tree 12 := .close 5 0x417373414371437575a1
private theorem box27686_7_gram43_checked : box27686_7_gram43.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram42_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram43_run (by decide +kernel)

private def box27686_7_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram42_right.bind (run row27686Orientation.signs 4 0x71434371437575a1))).map Grid.toRows)
private def box27686_7_gram44_run0 : Option (Grid 12) := box27686_7_gram44_run0Rows.map Grid.ofRows
private theorem box27686_7_gram44_run0_eq : (box27686_7_gram42_right.bind (run row27686Orientation.signs 4 0x71434371437575a1)) = box27686_7_gram44_run0 := by decide +kernel

private theorem box27686_7_gram44_run : box27686_7_gram42_right.bind (run row27686Orientation.signs 4 0x71434371437575a1) = box27686_7_gram44_run0 :=
  box27686_7_gram44_run0_eq

def box27686_7_gram44 : Tree 12 := .close 4 0x71434371437575a1
private theorem box27686_7_gram44_checked : box27686_7_gram44.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram42_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram44_run (by decide +kernel)

def box27686_7_gram42 : Tree 12 := .split 0 0x0 1 7 (-134803401766389) box27686_7_gram43 box27686_7_gram44
private theorem box27686_7_gram42_checked : box27686_7_gram42.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram40_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram42_run box27686_7_gram42_left_eq box27686_7_gram42_right_eq box27686_7_gram43_checked box27686_7_gram44_checked

def box27686_7_gram40 : Tree 12 := .split 3 0x75a154a1a471 3 7 (-59626740539349) box27686_7_gram41 box27686_7_gram42
private theorem box27686_7_gram40_checked : box27686_7_gram40.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram36_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram40_run box27686_7_gram40_left_eq box27686_7_gram40_right_eq box27686_7_gram41_checked box27686_7_gram42_checked

def box27686_7_gram36 : Tree 12 := .split 0 0x0 1 10 (64341176766531) box27686_7_gram37 box27686_7_gram40
private theorem box27686_7_gram36_checked : box27686_7_gram36.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram24_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram36_run box27686_7_gram36_left_eq box27686_7_gram36_right_eq box27686_7_gram37_checked box27686_7_gram40_checked

def box27686_7_gram24 : Tree 12 := .split 0 0x0 1 7 (-158290810099674) box27686_7_gram25 box27686_7_gram36
private theorem box27686_7_gram24_checked : box27686_7_gram24.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram23_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram24_run box27686_7_gram24_left_eq box27686_7_gram24_right_eq box27686_7_gram25_checked box27686_7_gram36_checked

private theorem box27686_7_gram45_run : box27686_7_gram23_right.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram23_right :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram23_right

private def box27686_7_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram23_right 0 0 1 7 (-158290810099674) false).map Grid.toRows)
private def box27686_7_gram45_left : Option (Grid 12) := box27686_7_gram45_leftRows.map Grid.ofRows
private theorem box27686_7_gram45_left_eq : splitChild? row27686Orientation.signs box27686_7_gram23_right 0 0 1 7 (-158290810099674) false = box27686_7_gram45_left := by decide +kernel

private def box27686_7_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram23_right 0 0 1 7 (-158290810099674) true).map Grid.toRows)
private def box27686_7_gram45_right : Option (Grid 12) := box27686_7_gram45_rightRows.map Grid.ofRows
private theorem box27686_7_gram45_right_eq : splitChild? row27686Orientation.signs box27686_7_gram23_right 0 0 1 7 (-158290810099674) true = box27686_7_gram45_right := by decide +kernel

private def box27686_7_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram45_left.bind (run row27686Orientation.signs 9 0x321097402130321021a75471327170417531))).map Grid.toRows)
private def box27686_7_gram46_run0 : Option (Grid 12) := box27686_7_gram46_run0Rows.map Grid.ofRows
private theorem box27686_7_gram46_run0_eq : (box27686_7_gram45_left.bind (run row27686Orientation.signs 9 0x321097402130321021a75471327170417531)) = box27686_7_gram46_run0 := by decide +kernel

private theorem box27686_7_gram46_run : box27686_7_gram45_left.bind (run row27686Orientation.signs 9 0x321097402130321021a75471327170417531) = box27686_7_gram46_run0 :=
  box27686_7_gram46_run0_eq

private def box27686_7_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram46_run0 0 0 1 10 (64349107105965) false).map Grid.toRows)
private def box27686_7_gram46_left : Option (Grid 12) := box27686_7_gram46_leftRows.map Grid.ofRows
private theorem box27686_7_gram46_left_eq : splitChild? row27686Orientation.signs box27686_7_gram46_run0 0 0 1 10 (64349107105965) false = box27686_7_gram46_left := by decide +kernel

private def box27686_7_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram46_run0 0 0 1 10 (64349107105965) true).map Grid.toRows)
private def box27686_7_gram46_right : Option (Grid 12) := box27686_7_gram46_rightRows.map Grid.ofRows
private theorem box27686_7_gram46_right_eq : splitChild? row27686Orientation.signs box27686_7_gram46_run0 0 0 1 10 (64349107105965) true = box27686_7_gram46_right := by decide +kernel

private def box27686_7_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram46_left.bind (run row27686Orientation.signs 19 0x7031639792b671a4a1749673907376536352a471632052a7609771a4765275a152a1a271a451))).map Grid.toRows)
private def box27686_7_gram47_run0 : Option (Grid 12) := box27686_7_gram47_run0Rows.map Grid.ofRows
private theorem box27686_7_gram47_run0_eq : (box27686_7_gram46_left.bind (run row27686Orientation.signs 19 0x7031639792b671a4a1749673907376536352a471632052a7609771a4765275a152a1a271a451)) = box27686_7_gram47_run0 := by decide +kernel

private theorem box27686_7_gram47_run : box27686_7_gram46_left.bind (run row27686Orientation.signs 19 0x7031639792b671a4a1749673907376536352a471632052a7609771a4765275a152a1a271a451) = box27686_7_gram47_run0 :=
  box27686_7_gram47_run0_eq

private def box27686_7_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram47_run0 0 0 3 7 (-11866337580396) false).map Grid.toRows)
private def box27686_7_gram47_left : Option (Grid 12) := box27686_7_gram47_leftRows.map Grid.ofRows
private theorem box27686_7_gram47_left_eq : splitChild? row27686Orientation.signs box27686_7_gram47_run0 0 0 3 7 (-11866337580396) false = box27686_7_gram47_left := by decide +kernel

private def box27686_7_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram47_run0 0 0 3 7 (-11866337580396) true).map Grid.toRows)
private def box27686_7_gram47_right : Option (Grid 12) := box27686_7_gram47_rightRows.map Grid.ofRows
private theorem box27686_7_gram47_right_eq : splitChild? row27686Orientation.signs box27686_7_gram47_run0 0 0 3 7 (-11866337580396) true = box27686_7_gram47_right := by decide +kernel

private def box27686_7_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram47_left.bind (run row27686Orientation.signs 13 0x71a4a4714370974071a4a174a47171a4a471703171a4a174a471))).map Grid.toRows)
private def box27686_7_gram48_run0 : Option (Grid 12) := box27686_7_gram48_run0Rows.map Grid.ofRows
private theorem box27686_7_gram48_run0_eq : (box27686_7_gram47_left.bind (run row27686Orientation.signs 13 0x71a4a4714370974071a4a174a47171a4a471703171a4a174a471)) = box27686_7_gram48_run0 := by decide +kernel

private theorem box27686_7_gram48_run : box27686_7_gram47_left.bind (run row27686Orientation.signs 13 0x71a4a4714370974071a4a174a47171a4a471703171a4a174a471) = box27686_7_gram48_run0 :=
  box27686_7_gram48_run0_eq

private def box27686_7_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram48_run0 0 0 1 10 (42682071616692) false).map Grid.toRows)
private def box27686_7_gram48_left : Option (Grid 12) := box27686_7_gram48_leftRows.map Grid.ofRows
private theorem box27686_7_gram48_left_eq : splitChild? row27686Orientation.signs box27686_7_gram48_run0 0 0 1 10 (42682071616692) false = box27686_7_gram48_left := by decide +kernel

private def box27686_7_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram48_run0 0 0 1 10 (42682071616692) true).map Grid.toRows)
private def box27686_7_gram48_right : Option (Grid 12) := box27686_7_gram48_rightRows.map Grid.ofRows
private theorem box27686_7_gram48_right_eq : splitChild? row27686Orientation.signs box27686_7_gram48_run0 0 0 1 10 (42682071616692) true = box27686_7_gram48_right := by decide +kernel

private def box27686_7_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram48_left.bind (run row27686Orientation.signs 2 0x705275a1))).map Grid.toRows)
private def box27686_7_gram49_run0 : Option (Grid 12) := box27686_7_gram49_run0Rows.map Grid.ofRows
private theorem box27686_7_gram49_run0_eq : (box27686_7_gram48_left.bind (run row27686Orientation.signs 2 0x705275a1)) = box27686_7_gram49_run0 := by decide +kernel

private theorem box27686_7_gram49_run : box27686_7_gram48_left.bind (run row27686Orientation.signs 2 0x705275a1) = box27686_7_gram49_run0 :=
  box27686_7_gram49_run0_eq

def box27686_7_gram49 : Tree 12 := .close 2 0x705275a1
private theorem box27686_7_gram49_checked : box27686_7_gram49.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram48_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram49_run (by decide +kernel)

private def box27686_7_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram48_right.bind (run row27686Orientation.signs 26 0x80a7a09787a380a38793a983a341a04170314031a9709870974071a4a97487a380a39073a4714371a071a341a041703171a4a471))).map Grid.toRows)
private def box27686_7_gram50_run0 : Option (Grid 12) := box27686_7_gram50_run0Rows.map Grid.ofRows
private theorem box27686_7_gram50_run0_eq : (box27686_7_gram48_right.bind (run row27686Orientation.signs 26 0x80a7a09787a380a38793a983a341a04170314031a9709870974071a4a97487a380a39073a4714371a071a341a041703171a4a471)) = box27686_7_gram50_run0 := by decide +kernel

private theorem box27686_7_gram50_run : box27686_7_gram48_right.bind (run row27686Orientation.signs 26 0x80a7a09787a380a38793a983a341a04170314031a9709870974071a4a97487a380a39073a4714371a071a341a041703171a4a471) = box27686_7_gram50_run0 :=
  box27686_7_gram50_run0_eq

def box27686_7_gram50 : Tree 12 := .close 26 0x80a7a09787a380a38793a983a341a04170314031a9709870974071a4a97487a380a39073a4714371a071a341a041703171a4a471
private theorem box27686_7_gram50_checked : box27686_7_gram50.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram48_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram50_run (by decide +kernel)

def box27686_7_gram48 : Tree 12 := .split 13 0x71a4a4714370974071a4a174a47171a4a471703171a4a174a471 1 10 (42682071616692) box27686_7_gram49 box27686_7_gram50
private theorem box27686_7_gram48_checked : box27686_7_gram48.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram47_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram48_run box27686_7_gram48_left_eq box27686_7_gram48_right_eq box27686_7_gram49_checked box27686_7_gram50_checked

private def box27686_7_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram47_right.bind (run row27686Orientation.signs 32 0x82a7a2978793a98392739863826386a1a651a251a341a621a321437097402130632032106397a174967361737653615275a1a471a271a251703153219740713021306320321052a76397a974a1749673217390737653607275a1a471a27132717031637097407130))).map Grid.toRows)
private def box27686_7_gram51_run0 : Option (Grid 12) := box27686_7_gram51_run0Rows.map Grid.ofRows
private theorem box27686_7_gram51_run0_eq : (box27686_7_gram47_right.bind (run row27686Orientation.signs 32 0x82a7a2978793a98392739863826386a1a651a251a341a621a321437097402130632032106397a174967361737653615275a1a471a271a251703153219740713021306320321052a76397a974a1749673217390737653607275a1a471a27132717031637097407130)) = box27686_7_gram51_run0 := by decide +kernel

private def box27686_7_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram51_run0.bind (run row27686Orientation.signs 20 0x82a7a2978793a98392739863826386a1a651a251a341a621a321437097402130632032106397a174))).map Grid.toRows)
private def box27686_7_gram51_run32 : Option (Grid 12) := box27686_7_gram51_run32Rows.map Grid.ofRows
private theorem box27686_7_gram51_run32_eq : (box27686_7_gram51_run0.bind (run row27686Orientation.signs 20 0x82a7a2978793a98392739863826386a1a651a251a341a621a321437097402130632032106397a174)) = box27686_7_gram51_run32 := by decide +kernel

private theorem box27686_7_gram51_run : box27686_7_gram47_right.bind (run row27686Orientation.signs 52 0x82a7a2978793a98392739863826386a1a651a251a341a621a321437097402130632032106397a174967361737653615275a1a471a271a251703153219740713021306320321052a76397a974a1749673217390737653607275a1a471a27132717031637097407130) = box27686_7_gram51_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x82a7a2978793a98392739863826386a1a651a251a341a621a321437097402130632032106397a174967361737653615275a1a471a271a251703153219740713021306320321052a76397a974a1749673217390737653607275a1a471a27132717031637097407130 box27686_7_gram51_run0_eq (box27686_7_gram51_run32_eq)

def box27686_7_gram51 : Tree 12 := .close 52 0x82a7a2978793a98392739863826386a1a651a251a341a621a321437097402130632032106397a174967361737653615275a1a471a271a251703153219740713021306320321052a76397a974a1749673217390737653607275a1a471a27132717031637097407130
private theorem box27686_7_gram51_checked : box27686_7_gram51.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram47_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram51_run (by decide +kernel)

def box27686_7_gram47 : Tree 12 := .split 19 0x7031639792b671a4a1749673907376536352a471632052a7609771a4765275a152a1a271a451 3 7 (-11866337580396) box27686_7_gram48 box27686_7_gram51
private theorem box27686_7_gram47_checked : box27686_7_gram47.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram46_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram47_run box27686_7_gram47_left_eq box27686_7_gram47_right_eq box27686_7_gram48_checked box27686_7_gram51_checked

private def box27686_7_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram46_right.bind (run row27686Orientation.signs 2 0xa974a471))).map Grid.toRows)
private def box27686_7_gram52_run0 : Option (Grid 12) := box27686_7_gram52_run0Rows.map Grid.ofRows
private theorem box27686_7_gram52_run0_eq : (box27686_7_gram46_right.bind (run row27686Orientation.signs 2 0xa974a471)) = box27686_7_gram52_run0 := by decide +kernel

private theorem box27686_7_gram52_run : box27686_7_gram46_right.bind (run row27686Orientation.signs 2 0xa974a471) = box27686_7_gram52_run0 :=
  box27686_7_gram52_run0_eq

private def box27686_7_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram52_run0 0 0 3 7 (-11866337580396) false).map Grid.toRows)
private def box27686_7_gram52_left : Option (Grid 12) := box27686_7_gram52_leftRows.map Grid.ofRows
private theorem box27686_7_gram52_left_eq : splitChild? row27686Orientation.signs box27686_7_gram52_run0 0 0 3 7 (-11866337580396) false = box27686_7_gram52_left := by decide +kernel

private def box27686_7_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram52_run0 0 0 3 7 (-11866337580396) true).map Grid.toRows)
private def box27686_7_gram52_right : Option (Grid 12) := box27686_7_gram52_rightRows.map Grid.ofRows
private theorem box27686_7_gram52_right_eq : splitChild? row27686Orientation.signs box27686_7_gram52_run0 0 0 3 7 (-11866337580396) true = box27686_7_gram52_right := by decide +kernel

private def box27686_7_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram52_left.bind (run row27686Orientation.signs 8 0x43709740713090737031974071307031))).map Grid.toRows)
private def box27686_7_gram53_run0 : Option (Grid 12) := box27686_7_gram53_run0Rows.map Grid.ofRows
private theorem box27686_7_gram53_run0_eq : (box27686_7_gram52_left.bind (run row27686Orientation.signs 8 0x43709740713090737031974071307031)) = box27686_7_gram53_run0 := by decide +kernel

private theorem box27686_7_gram53_run : box27686_7_gram52_left.bind (run row27686Orientation.signs 8 0x43709740713090737031974071307031) = box27686_7_gram53_run0 :=
  box27686_7_gram53_run0_eq

private def box27686_7_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram53_run0 0 0 1 10 (87832550269533) false).map Grid.toRows)
private def box27686_7_gram53_left : Option (Grid 12) := box27686_7_gram53_leftRows.map Grid.ofRows
private theorem box27686_7_gram53_left_eq : splitChild? row27686Orientation.signs box27686_7_gram53_run0 0 0 1 10 (87832550269533) false = box27686_7_gram53_left := by decide +kernel

private def box27686_7_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram53_run0 0 0 1 10 (87832550269533) true).map Grid.toRows)
private def box27686_7_gram53_right : Option (Grid 12) := box27686_7_gram53_rightRows.map Grid.ofRows
private theorem box27686_7_gram53_right_eq : splitChild? row27686Orientation.signs box27686_7_gram53_run0 0 0 1 10 (87832550269533) true = box27686_7_gram53_right := by decide +kernel

private def box27686_7_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram53_left.bind (run row27686Orientation.signs 14 0x80a7a097a0948793a9838073a970987087a380a3a341a041a471a071))).map Grid.toRows)
private def box27686_7_gram54_run0 : Option (Grid 12) := box27686_7_gram54_run0Rows.map Grid.ofRows
private theorem box27686_7_gram54_run0_eq : (box27686_7_gram53_left.bind (run row27686Orientation.signs 14 0x80a7a097a0948793a9838073a970987087a380a3a341a041a471a071)) = box27686_7_gram54_run0 := by decide +kernel

private theorem box27686_7_gram54_run : box27686_7_gram53_left.bind (run row27686Orientation.signs 14 0x80a7a097a0948793a9838073a970987087a380a3a341a041a471a071) = box27686_7_gram54_run0 :=
  box27686_7_gram54_run0_eq

def box27686_7_gram54 : Tree 12 := .close 14 0x80a7a097a0948793a9838073a970987087a380a3a341a041a471a071
private theorem box27686_7_gram54_checked : box27686_7_gram54.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram53_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram54_run (by decide +kernel)

private def box27686_7_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram53_right.bind (run row27686Orientation.signs 17 0x73a88793a341a490987080a9a983a970987087a380a3a051a341a041504154a1a471))).map Grid.toRows)
private def box27686_7_gram55_run0 : Option (Grid 12) := box27686_7_gram55_run0Rows.map Grid.ofRows
private theorem box27686_7_gram55_run0_eq : (box27686_7_gram53_right.bind (run row27686Orientation.signs 17 0x73a88793a341a490987080a9a983a970987087a380a3a051a341a041504154a1a471)) = box27686_7_gram55_run0 := by decide +kernel

private theorem box27686_7_gram55_run : box27686_7_gram53_right.bind (run row27686Orientation.signs 17 0x73a88793a341a490987080a9a983a970987087a380a3a051a341a041504154a1a471) = box27686_7_gram55_run0 :=
  box27686_7_gram55_run0_eq

def box27686_7_gram55 : Tree 12 := .close 17 0x73a88793a341a490987080a9a983a970987087a380a3a051a341a041504154a1a471
private theorem box27686_7_gram55_checked : box27686_7_gram55.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram53_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram55_run (by decide +kernel)

def box27686_7_gram53 : Tree 12 := .split 8 0x43709740713090737031974071307031 1 10 (87832550269533) box27686_7_gram54 box27686_7_gram55
private theorem box27686_7_gram53_checked : box27686_7_gram53.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram52_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram53_run box27686_7_gram53_left_eq box27686_7_gram53_right_eq box27686_7_gram54_checked box27686_7_gram55_checked

private def box27686_7_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram52_right.bind (run row27686Orientation.signs 12 0xa47190737031502143709740713021309073327170317130))).map Grid.toRows)
private def box27686_7_gram56_run0 : Option (Grid 12) := box27686_7_gram56_run0Rows.map Grid.ofRows
private theorem box27686_7_gram56_run0_eq : (box27686_7_gram52_right.bind (run row27686Orientation.signs 12 0xa47190737031502143709740713021309073327170317130)) = box27686_7_gram56_run0 := by decide +kernel

private theorem box27686_7_gram56_run : box27686_7_gram52_right.bind (run row27686Orientation.signs 12 0xa47190737031502143709740713021309073327170317130) = box27686_7_gram56_run0 :=
  box27686_7_gram56_run0_eq

private def box27686_7_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram56_run0 0 0 1 10 (87832550269533) false).map Grid.toRows)
private def box27686_7_gram56_left : Option (Grid 12) := box27686_7_gram56_leftRows.map Grid.ofRows
private theorem box27686_7_gram56_left_eq : splitChild? row27686Orientation.signs box27686_7_gram56_run0 0 0 1 10 (87832550269533) false = box27686_7_gram56_left := by decide +kernel

private def box27686_7_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram56_run0 0 0 1 10 (87832550269533) true).map Grid.toRows)
private def box27686_7_gram56_right : Option (Grid 12) := box27686_7_gram56_rightRows.map Grid.ofRows
private theorem box27686_7_gram56_right_eq : splitChild? row27686Orientation.signs box27686_7_gram56_run0 0 0 1 10 (87832550269533) true = box27686_7_gram56_right := by decide +kernel

private def box27686_7_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram56_left.bind (run row27686Orientation.signs 6 0xa983a970987087a3a073a341))).map Grid.toRows)
private def box27686_7_gram57_run0 : Option (Grid 12) := box27686_7_gram57_run0Rows.map Grid.ofRows
private theorem box27686_7_gram57_run0_eq : (box27686_7_gram56_left.bind (run row27686Orientation.signs 6 0xa983a970987087a3a073a341)) = box27686_7_gram57_run0 := by decide +kernel

private theorem box27686_7_gram57_run : box27686_7_gram56_left.bind (run row27686Orientation.signs 6 0xa983a970987087a3a073a341) = box27686_7_gram57_run0 :=
  box27686_7_gram57_run0_eq

def box27686_7_gram57 : Tree 12 := .close 6 0xa983a970987087a3a073a341
private theorem box27686_7_gram57_checked : box27686_7_gram57.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram56_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram57_run (by decide +kernel)

private def box27686_7_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram56_right.bind (run row27686Orientation.signs 10 0xa097a094a983987087a380a3a073a471a051a341))).map Grid.toRows)
private def box27686_7_gram58_run0 : Option (Grid 12) := box27686_7_gram58_run0Rows.map Grid.ofRows
private theorem box27686_7_gram58_run0_eq : (box27686_7_gram56_right.bind (run row27686Orientation.signs 10 0xa097a094a983987087a380a3a073a471a051a341)) = box27686_7_gram58_run0 := by decide +kernel

private theorem box27686_7_gram58_run : box27686_7_gram56_right.bind (run row27686Orientation.signs 10 0xa097a094a983987087a380a3a073a471a051a341) = box27686_7_gram58_run0 :=
  box27686_7_gram58_run0_eq

def box27686_7_gram58 : Tree 12 := .close 10 0xa097a094a983987087a380a3a073a471a051a341
private theorem box27686_7_gram58_checked : box27686_7_gram58.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram56_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram58_run (by decide +kernel)

def box27686_7_gram56 : Tree 12 := .split 12 0xa47190737031502143709740713021309073327170317130 1 10 (87832550269533) box27686_7_gram57 box27686_7_gram58
private theorem box27686_7_gram56_checked : box27686_7_gram56.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram52_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram56_run box27686_7_gram56_left_eq box27686_7_gram56_right_eq box27686_7_gram57_checked box27686_7_gram58_checked

def box27686_7_gram52 : Tree 12 := .split 2 0xa974a471 3 7 (-11866337580396) box27686_7_gram53 box27686_7_gram56
private theorem box27686_7_gram52_checked : box27686_7_gram52.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram46_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram52_run box27686_7_gram52_left_eq box27686_7_gram52_right_eq box27686_7_gram53_checked box27686_7_gram56_checked

def box27686_7_gram46 : Tree 12 := .split 9 0x321097402130321021a75471327170417531 1 10 (64349107105965) box27686_7_gram47 box27686_7_gram52
private theorem box27686_7_gram46_checked : box27686_7_gram46.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram45_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram46_run box27686_7_gram46_left_eq box27686_7_gram46_right_eq box27686_7_gram47_checked box27686_7_gram52_checked

private theorem box27686_7_gram59_run : box27686_7_gram45_right.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram45_right :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram45_right

private def box27686_7_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram45_right 0 0 1 10 (64341176766531) false).map Grid.toRows)
private def box27686_7_gram59_left : Option (Grid 12) := box27686_7_gram59_leftRows.map Grid.ofRows
private theorem box27686_7_gram59_left_eq : splitChild? row27686Orientation.signs box27686_7_gram45_right 0 0 1 10 (64341176766531) false = box27686_7_gram59_left := by decide +kernel

private def box27686_7_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram45_right 0 0 1 10 (64341176766531) true).map Grid.toRows)
private def box27686_7_gram59_right : Option (Grid 12) := box27686_7_gram59_rightRows.map Grid.ofRows
private theorem box27686_7_gram59_right_eq : splitChild? row27686Orientation.signs box27686_7_gram45_right 0 0 1 10 (64341176766531) true = box27686_7_gram59_right := by decide +kernel

private theorem box27686_7_gram60_run : box27686_7_gram59_left.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram59_left :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram59_left

private def box27686_7_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram59_left 0 0 3 7 (-11866337580396) false).map Grid.toRows)
private def box27686_7_gram60_left : Option (Grid 12) := box27686_7_gram60_leftRows.map Grid.ofRows
private theorem box27686_7_gram60_left_eq : splitChild? row27686Orientation.signs box27686_7_gram59_left 0 0 3 7 (-11866337580396) false = box27686_7_gram60_left := by decide +kernel

private def box27686_7_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram59_left 0 0 3 7 (-11866337580396) true).map Grid.toRows)
private def box27686_7_gram60_right : Option (Grid 12) := box27686_7_gram60_rightRows.map Grid.ofRows
private theorem box27686_7_gram60_right_eq : splitChild? row27686Orientation.signs box27686_7_gram59_left 0 0 3 7 (-11866337580396) true = box27686_7_gram60_right := by decide +kernel

private theorem box27686_7_gram61_run : box27686_7_gram60_left.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram60_left :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram60_left

private def box27686_7_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram60_left 0 0 1 7 (-134803401766389) false).map Grid.toRows)
private def box27686_7_gram61_left : Option (Grid 12) := box27686_7_gram61_leftRows.map Grid.ofRows
private theorem box27686_7_gram61_left_eq : splitChild? row27686Orientation.signs box27686_7_gram60_left 0 0 1 7 (-134803401766389) false = box27686_7_gram61_left := by decide +kernel

private def box27686_7_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram60_left 0 0 1 7 (-134803401766389) true).map Grid.toRows)
private def box27686_7_gram61_right : Option (Grid 12) := box27686_7_gram61_rightRows.map Grid.ofRows
private theorem box27686_7_gram61_right_eq : splitChild? row27686Orientation.signs box27686_7_gram60_left 0 0 1 7 (-134803401766389) true = box27686_7_gram61_right := by decide +kernel

private def box27686_7_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram61_left.bind (run row27686Orientation.signs 8 0x73a88793983191739740a37197417031))).map Grid.toRows)
private def box27686_7_gram62_run0 : Option (Grid 12) := box27686_7_gram62_run0Rows.map Grid.ofRows
private theorem box27686_7_gram62_run0_eq : (box27686_7_gram61_left.bind (run row27686Orientation.signs 8 0x73a88793983191739740a37197417031)) = box27686_7_gram62_run0 := by decide +kernel

private theorem box27686_7_gram62_run : box27686_7_gram61_left.bind (run row27686Orientation.signs 8 0x73a88793983191739740a37197417031) = box27686_7_gram62_run0 :=
  box27686_7_gram62_run0_eq

def box27686_7_gram62 : Tree 12 := .close 8 0x73a88793983191739740a37197417031
private theorem box27686_7_gram62_checked : box27686_7_gram62.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram61_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram62_run (by decide +kernel)

private def box27686_7_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram61_right.bind (run row27686Orientation.signs 8 0x73a88793983191739740a37197417031))).map Grid.toRows)
private def box27686_7_gram63_run0 : Option (Grid 12) := box27686_7_gram63_run0Rows.map Grid.ofRows
private theorem box27686_7_gram63_run0_eq : (box27686_7_gram61_right.bind (run row27686Orientation.signs 8 0x73a88793983191739740a37197417031)) = box27686_7_gram63_run0 := by decide +kernel

private theorem box27686_7_gram63_run : box27686_7_gram61_right.bind (run row27686Orientation.signs 8 0x73a88793983191739740a37197417031) = box27686_7_gram63_run0 :=
  box27686_7_gram63_run0_eq

def box27686_7_gram63 : Tree 12 := .close 8 0x73a88793983191739740a37197417031
private theorem box27686_7_gram63_checked : box27686_7_gram63.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram61_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram63_run (by decide +kernel)

def box27686_7_gram61 : Tree 12 := .split 0 0x0 1 7 (-134803401766389) box27686_7_gram62 box27686_7_gram63
private theorem box27686_7_gram61_checked : box27686_7_gram61.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram60_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram61_run box27686_7_gram61_left_eq box27686_7_gram61_right_eq box27686_7_gram62_checked box27686_7_gram63_checked

private theorem box27686_7_gram64_run : box27686_7_gram60_right.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram60_right :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram60_right

private def box27686_7_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram60_right 0 0 1 7 (-134803401766389) false).map Grid.toRows)
private def box27686_7_gram64_left : Option (Grid 12) := box27686_7_gram64_leftRows.map Grid.ofRows
private theorem box27686_7_gram64_left_eq : splitChild? row27686Orientation.signs box27686_7_gram60_right 0 0 1 7 (-134803401766389) false = box27686_7_gram64_left := by decide +kernel

private def box27686_7_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram60_right 0 0 1 7 (-134803401766389) true).map Grid.toRows)
private def box27686_7_gram64_right : Option (Grid 12) := box27686_7_gram64_rightRows.map Grid.ofRows
private theorem box27686_7_gram64_right_eq : splitChild? row27686Orientation.signs box27686_7_gram60_right 0 0 1 7 (-134803401766389) true = box27686_7_gram64_right := by decide +kernel

private def box27686_7_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram64_left.bind (run row27686Orientation.signs 8 0x4371437097409174a471547197417031))).map Grid.toRows)
private def box27686_7_gram65_run0 : Option (Grid 12) := box27686_7_gram65_run0Rows.map Grid.ofRows
private theorem box27686_7_gram65_run0_eq : (box27686_7_gram64_left.bind (run row27686Orientation.signs 8 0x4371437097409174a471547197417031)) = box27686_7_gram65_run0 := by decide +kernel

private theorem box27686_7_gram65_run : box27686_7_gram64_left.bind (run row27686Orientation.signs 8 0x4371437097409174a471547197417031) = box27686_7_gram65_run0 :=
  box27686_7_gram65_run0_eq

private def box27686_7_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram65_run0 0 0 1 10 (40853768433245) false).map Grid.toRows)
private def box27686_7_gram65_left : Option (Grid 12) := box27686_7_gram65_leftRows.map Grid.ofRows
private theorem box27686_7_gram65_left_eq : splitChild? row27686Orientation.signs box27686_7_gram65_run0 0 0 1 10 (40853768433245) false = box27686_7_gram65_left := by decide +kernel

private def box27686_7_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram65_run0 0 0 1 10 (40853768433245) true).map Grid.toRows)
private def box27686_7_gram65_right : Option (Grid 12) := box27686_7_gram65_rightRows.map Grid.ofRows
private theorem box27686_7_gram65_right_eq : splitChild? row27686Orientation.signs box27686_7_gram65_run0 0 0 1 10 (40853768433245) true = box27686_7_gram65_right := by decide +kernel

private def box27686_7_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram65_left.bind (run row27686Orientation.signs 9 0x987387a19871874184a184a585a154a1a471))).map Grid.toRows)
private def box27686_7_gram66_run0 : Option (Grid 12) := box27686_7_gram66_run0Rows.map Grid.ofRows
private theorem box27686_7_gram66_run0_eq : (box27686_7_gram65_left.bind (run row27686Orientation.signs 9 0x987387a19871874184a184a585a154a1a471)) = box27686_7_gram66_run0 := by decide +kernel

private theorem box27686_7_gram66_run : box27686_7_gram65_left.bind (run row27686Orientation.signs 9 0x987387a19871874184a184a585a154a1a471) = box27686_7_gram66_run0 :=
  box27686_7_gram66_run0_eq

def box27686_7_gram66 : Tree 12 := .close 9 0x987387a19871874184a184a585a154a1a471
private theorem box27686_7_gram66_checked : box27686_7_gram66.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram65_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram66_run (by decide +kernel)

private def box27686_7_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram65_right.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341))).map Grid.toRows)
private def box27686_7_gram67_run0 : Option (Grid 12) := box27686_7_gram67_run0Rows.map Grid.ofRows
private theorem box27686_7_gram67_run0_eq : (box27686_7_gram65_right.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341)) = box27686_7_gram67_run0 := by decide +kernel

private theorem box27686_7_gram67_run : box27686_7_gram65_right.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341) = box27686_7_gram67_run0 :=
  box27686_7_gram67_run0_eq

def box27686_7_gram67 : Tree 12 := .close 5 0x987387a1987187a3a341
private theorem box27686_7_gram67_checked : box27686_7_gram67.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram65_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram67_run (by decide +kernel)

def box27686_7_gram65 : Tree 12 := .split 8 0x4371437097409174a471547197417031 1 10 (40853768433245) box27686_7_gram66 box27686_7_gram67
private theorem box27686_7_gram65_checked : box27686_7_gram65.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram64_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram65_run box27686_7_gram65_left_eq box27686_7_gram65_right_eq box27686_7_gram66_checked box27686_7_gram67_checked

private def box27686_7_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram64_right.bind (run row27686Orientation.signs 2 0x54717031))).map Grid.toRows)
private def box27686_7_gram68_run0 : Option (Grid 12) := box27686_7_gram68_run0Rows.map Grid.ofRows
private theorem box27686_7_gram68_run0_eq : (box27686_7_gram64_right.bind (run row27686Orientation.signs 2 0x54717031)) = box27686_7_gram68_run0 := by decide +kernel

private theorem box27686_7_gram68_run : box27686_7_gram64_right.bind (run row27686Orientation.signs 2 0x54717031) = box27686_7_gram68_run0 :=
  box27686_7_gram68_run0_eq

private def box27686_7_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram68_run0 0 0 1 10 (40853768433245) false).map Grid.toRows)
private def box27686_7_gram68_left : Option (Grid 12) := box27686_7_gram68_leftRows.map Grid.ofRows
private theorem box27686_7_gram68_left_eq : splitChild? row27686Orientation.signs box27686_7_gram68_run0 0 0 1 10 (40853768433245) false = box27686_7_gram68_left := by decide +kernel

private def box27686_7_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram68_run0 0 0 1 10 (40853768433245) true).map Grid.toRows)
private def box27686_7_gram68_right : Option (Grid 12) := box27686_7_gram68_rightRows.map Grid.ofRows
private theorem box27686_7_gram68_right_eq : splitChild? row27686Orientation.signs box27686_7_gram68_run0 0 0 1 10 (40853768433245) true = box27686_7_gram68_right := by decide +kernel

private def box27686_7_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram68_left.bind (run row27686Orientation.signs 14 0x90839873807387a1974087a39741a34191434371437575a154a1a471))).map Grid.toRows)
private def box27686_7_gram69_run0 : Option (Grid 12) := box27686_7_gram69_run0Rows.map Grid.ofRows
private theorem box27686_7_gram69_run0_eq : (box27686_7_gram68_left.bind (run row27686Orientation.signs 14 0x90839873807387a1974087a39741a34191434371437575a154a1a471)) = box27686_7_gram69_run0 := by decide +kernel

private theorem box27686_7_gram69_run : box27686_7_gram68_left.bind (run row27686Orientation.signs 14 0x90839873807387a1974087a39741a34191434371437575a154a1a471) = box27686_7_gram69_run0 :=
  box27686_7_gram69_run0_eq

def box27686_7_gram69 : Tree 12 := .close 14 0x90839873807387a1974087a39741a34191434371437575a154a1a471
private theorem box27686_7_gram69_checked : box27686_7_gram69.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram68_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram69_run (by decide +kernel)

private def box27686_7_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram68_right.bind (run row27686Orientation.signs 13 0x987387a19871974087a39741a34191434371437575a154a1a471))).map Grid.toRows)
private def box27686_7_gram70_run0 : Option (Grid 12) := box27686_7_gram70_run0Rows.map Grid.ofRows
private theorem box27686_7_gram70_run0_eq : (box27686_7_gram68_right.bind (run row27686Orientation.signs 13 0x987387a19871974087a39741a34191434371437575a154a1a471)) = box27686_7_gram70_run0 := by decide +kernel

private theorem box27686_7_gram70_run : box27686_7_gram68_right.bind (run row27686Orientation.signs 13 0x987387a19871974087a39741a34191434371437575a154a1a471) = box27686_7_gram70_run0 :=
  box27686_7_gram70_run0_eq

def box27686_7_gram70 : Tree 12 := .close 13 0x987387a19871974087a39741a34191434371437575a154a1a471
private theorem box27686_7_gram70_checked : box27686_7_gram70.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram68_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram70_run (by decide +kernel)

def box27686_7_gram68 : Tree 12 := .split 2 0x54717031 1 10 (40853768433245) box27686_7_gram69 box27686_7_gram70
private theorem box27686_7_gram68_checked : box27686_7_gram68.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram64_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram68_run box27686_7_gram68_left_eq box27686_7_gram68_right_eq box27686_7_gram69_checked box27686_7_gram70_checked

def box27686_7_gram64 : Tree 12 := .split 0 0x0 1 7 (-134803401766389) box27686_7_gram65 box27686_7_gram68
private theorem box27686_7_gram64_checked : box27686_7_gram64.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram60_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram64_run box27686_7_gram64_left_eq box27686_7_gram64_right_eq box27686_7_gram65_checked box27686_7_gram68_checked

def box27686_7_gram60 : Tree 12 := .split 0 0x0 3 7 (-11866337580396) box27686_7_gram61 box27686_7_gram64
private theorem box27686_7_gram60_checked : box27686_7_gram60.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram59_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram60_run box27686_7_gram60_left_eq box27686_7_gram60_right_eq box27686_7_gram61_checked box27686_7_gram64_checked

private def box27686_7_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram59_right.bind (run row27686Orientation.signs 3 0xa94175a1a471))).map Grid.toRows)
private def box27686_7_gram71_run0 : Option (Grid 12) := box27686_7_gram71_run0Rows.map Grid.ofRows
private theorem box27686_7_gram71_run0_eq : (box27686_7_gram59_right.bind (run row27686Orientation.signs 3 0xa94175a1a471)) = box27686_7_gram71_run0 := by decide +kernel

private theorem box27686_7_gram71_run : box27686_7_gram59_right.bind (run row27686Orientation.signs 3 0xa94175a1a471) = box27686_7_gram71_run0 :=
  box27686_7_gram71_run0_eq

private def box27686_7_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram71_run0 0 0 3 7 (-11866337580396) false).map Grid.toRows)
private def box27686_7_gram71_left : Option (Grid 12) := box27686_7_gram71_leftRows.map Grid.ofRows
private theorem box27686_7_gram71_left_eq : splitChild? row27686Orientation.signs box27686_7_gram71_run0 0 0 3 7 (-11866337580396) false = box27686_7_gram71_left := by decide +kernel

private def box27686_7_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram71_run0 0 0 3 7 (-11866337580396) true).map Grid.toRows)
private def box27686_7_gram71_right : Option (Grid 12) := box27686_7_gram71_rightRows.map Grid.ofRows
private theorem box27686_7_gram71_right_eq : splitChild? row27686Orientation.signs box27686_7_gram71_run0 0 0 3 7 (-11866337580396) true = box27686_7_gram71_right := by decide +kernel

private theorem box27686_7_gram72_run : box27686_7_gram71_left.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram71_left :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram71_left

private def box27686_7_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram71_left 0 0 1 7 (-134803401766389) false).map Grid.toRows)
private def box27686_7_gram72_left : Option (Grid 12) := box27686_7_gram72_leftRows.map Grid.ofRows
private theorem box27686_7_gram72_left_eq : splitChild? row27686Orientation.signs box27686_7_gram71_left 0 0 1 7 (-134803401766389) false = box27686_7_gram72_left := by decide +kernel

private def box27686_7_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram71_left 0 0 1 7 (-134803401766389) true).map Grid.toRows)
private def box27686_7_gram72_right : Option (Grid 12) := box27686_7_gram72_rightRows.map Grid.ofRows
private theorem box27686_7_gram72_right_eq : splitChild? row27686Orientation.signs box27686_7_gram71_left 0 0 1 7 (-134803401766389) true = box27686_7_gram72_right := by decide +kernel

private def box27686_7_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram72_left.bind (run row27686Orientation.signs 14 0x73a8879373a88793a34198319173437143519740a471547197417031))).map Grid.toRows)
private def box27686_7_gram73_run0 : Option (Grid 12) := box27686_7_gram73_run0Rows.map Grid.ofRows
private theorem box27686_7_gram73_run0_eq : (box27686_7_gram72_left.bind (run row27686Orientation.signs 14 0x73a8879373a88793a34198319173437143519740a471547197417031)) = box27686_7_gram73_run0 := by decide +kernel

private theorem box27686_7_gram73_run : box27686_7_gram72_left.bind (run row27686Orientation.signs 14 0x73a8879373a88793a34198319173437143519740a471547197417031) = box27686_7_gram73_run0 :=
  box27686_7_gram73_run0_eq

def box27686_7_gram73 : Tree 12 := .close 14 0x73a8879373a88793a34198319173437143519740a471547197417031
private theorem box27686_7_gram73_checked : box27686_7_gram73.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram72_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram73_run (by decide +kernel)

private def box27686_7_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram72_right.bind (run row27686Orientation.signs 16 0x73a88793a37173a88793a37198319173974040314371437575a154a197417031))).map Grid.toRows)
private def box27686_7_gram74_run0 : Option (Grid 12) := box27686_7_gram74_run0Rows.map Grid.ofRows
private theorem box27686_7_gram74_run0_eq : (box27686_7_gram72_right.bind (run row27686Orientation.signs 16 0x73a88793a37173a88793a37198319173974040314371437575a154a197417031)) = box27686_7_gram74_run0 := by decide +kernel

private theorem box27686_7_gram74_run : box27686_7_gram72_right.bind (run row27686Orientation.signs 16 0x73a88793a37173a88793a37198319173974040314371437575a154a197417031) = box27686_7_gram74_run0 :=
  box27686_7_gram74_run0_eq

def box27686_7_gram74 : Tree 12 := .close 16 0x73a88793a37173a88793a37198319173974040314371437575a154a197417031
private theorem box27686_7_gram74_checked : box27686_7_gram74.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram72_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram74_run (by decide +kernel)

def box27686_7_gram72 : Tree 12 := .split 0 0x0 1 7 (-134803401766389) box27686_7_gram73 box27686_7_gram74
private theorem box27686_7_gram72_checked : box27686_7_gram72.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram71_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram72_run box27686_7_gram72_left_eq box27686_7_gram72_right_eq box27686_7_gram73_checked box27686_7_gram74_checked

private theorem box27686_7_gram75_run : box27686_7_gram71_right.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram71_right :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram71_right

private def box27686_7_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram71_right 0 0 1 7 (-134803401766389) false).map Grid.toRows)
private def box27686_7_gram75_left : Option (Grid 12) := box27686_7_gram75_leftRows.map Grid.ofRows
private theorem box27686_7_gram75_left_eq : splitChild? row27686Orientation.signs box27686_7_gram71_right 0 0 1 7 (-134803401766389) false = box27686_7_gram75_left := by decide +kernel

private def box27686_7_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram71_right 0 0 1 7 (-134803401766389) true).map Grid.toRows)
private def box27686_7_gram75_right : Option (Grid 12) := box27686_7_gram75_rightRows.map Grid.ofRows
private theorem box27686_7_gram75_right_eq : splitChild? row27686Orientation.signs box27686_7_gram71_right 0 0 1 7 (-134803401766389) true = box27686_7_gram75_right := by decide +kernel

private def box27686_7_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram75_left.bind (run row27686Orientation.signs 11 0x9740907397404031437150414370a471547197417031))).map Grid.toRows)
private def box27686_7_gram76_run0 : Option (Grid 12) := box27686_7_gram76_run0Rows.map Grid.ofRows
private theorem box27686_7_gram76_run0_eq : (box27686_7_gram75_left.bind (run row27686Orientation.signs 11 0x9740907397404031437150414370a471547197417031)) = box27686_7_gram76_run0 := by decide +kernel

private theorem box27686_7_gram76_run : box27686_7_gram75_left.bind (run row27686Orientation.signs 11 0x9740907397404031437150414370a471547197417031) = box27686_7_gram76_run0 :=
  box27686_7_gram76_run0_eq

private def box27686_7_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram76_run0 0 0 1 10 (87828585099816) false).map Grid.toRows)
private def box27686_7_gram76_left : Option (Grid 12) := box27686_7_gram76_leftRows.map Grid.ofRows
private theorem box27686_7_gram76_left_eq : splitChild? row27686Orientation.signs box27686_7_gram76_run0 0 0 1 10 (87828585099816) false = box27686_7_gram76_left := by decide +kernel

private def box27686_7_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram76_run0 0 0 1 10 (87828585099816) true).map Grid.toRows)
private def box27686_7_gram76_right : Option (Grid 12) := box27686_7_gram76_rightRows.map Grid.ofRows
private theorem box27686_7_gram76_right_eq : splitChild? row27686Orientation.signs box27686_7_gram76_run0 0 0 1 10 (87828585099816) true = box27686_7_gram76_right := by decide +kernel

private def box27686_7_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram76_left.bind (run row27686Orientation.signs 5 0x987387a1987087a3a341))).map Grid.toRows)
private def box27686_7_gram77_run0 : Option (Grid 12) := box27686_7_gram77_run0Rows.map Grid.ofRows
private theorem box27686_7_gram77_run0_eq : (box27686_7_gram76_left.bind (run row27686Orientation.signs 5 0x987387a1987087a3a341)) = box27686_7_gram77_run0 := by decide +kernel

private theorem box27686_7_gram77_run : box27686_7_gram76_left.bind (run row27686Orientation.signs 5 0x987387a1987087a3a341) = box27686_7_gram77_run0 :=
  box27686_7_gram77_run0_eq

def box27686_7_gram77 : Tree 12 := .close 5 0x987387a1987087a3a341
private theorem box27686_7_gram77_checked : box27686_7_gram77.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram76_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram77_run (by decide +kernel)

private def box27686_7_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram76_right.bind (run row27686Orientation.signs 14 0x90a790a4a094a983a341a0419870a94087a380a3a471a051a341a041))).map Grid.toRows)
private def box27686_7_gram78_run0 : Option (Grid 12) := box27686_7_gram78_run0Rows.map Grid.ofRows
private theorem box27686_7_gram78_run0_eq : (box27686_7_gram76_right.bind (run row27686Orientation.signs 14 0x90a790a4a094a983a341a0419870a94087a380a3a471a051a341a041)) = box27686_7_gram78_run0 := by decide +kernel

private theorem box27686_7_gram78_run : box27686_7_gram76_right.bind (run row27686Orientation.signs 14 0x90a790a4a094a983a341a0419870a94087a380a3a471a051a341a041) = box27686_7_gram78_run0 :=
  box27686_7_gram78_run0_eq

def box27686_7_gram78 : Tree 12 := .close 14 0x90a790a4a094a983a341a0419870a94087a380a3a471a051a341a041
private theorem box27686_7_gram78_checked : box27686_7_gram78.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram76_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram78_run (by decide +kernel)

def box27686_7_gram76 : Tree 12 := .split 11 0x9740907397404031437150414370a471547197417031 1 10 (87828585099816) box27686_7_gram77 box27686_7_gram78
private theorem box27686_7_gram76_checked : box27686_7_gram76.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram75_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram76_run box27686_7_gram76_left_eq box27686_7_gram76_right_eq box27686_7_gram77_checked box27686_7_gram78_checked

private def box27686_7_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram75_right.bind (run row27686Orientation.signs 10 0x91739740914040314371435154a1a47197417031))).map Grid.toRows)
private def box27686_7_gram79_run0 : Option (Grid 12) := box27686_7_gram79_run0Rows.map Grid.ofRows
private theorem box27686_7_gram79_run0_eq : (box27686_7_gram75_right.bind (run row27686Orientation.signs 10 0x91739740914040314371435154a1a47197417031)) = box27686_7_gram79_run0 := by decide +kernel

private theorem box27686_7_gram79_run : box27686_7_gram75_right.bind (run row27686Orientation.signs 10 0x91739740914040314371435154a1a47197417031) = box27686_7_gram79_run0 :=
  box27686_7_gram79_run0_eq

private def box27686_7_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram79_run0 0 0 1 10 (87828585099816) false).map Grid.toRows)
private def box27686_7_gram79_left : Option (Grid 12) := box27686_7_gram79_leftRows.map Grid.ofRows
private theorem box27686_7_gram79_left_eq : splitChild? row27686Orientation.signs box27686_7_gram79_run0 0 0 1 10 (87828585099816) false = box27686_7_gram79_left := by decide +kernel

private def box27686_7_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram79_run0 0 0 1 10 (87828585099816) true).map Grid.toRows)
private def box27686_7_gram79_right : Option (Grid 12) := box27686_7_gram79_rightRows.map Grid.ofRows
private theorem box27686_7_gram79_right_eq : splitChild? row27686Orientation.signs box27686_7_gram79_run0 0 0 1 10 (87828585099816) true = box27686_7_gram79_right := by decide +kernel

private def box27686_7_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram79_left.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341))).map Grid.toRows)
private def box27686_7_gram80_run0 : Option (Grid 12) := box27686_7_gram80_run0Rows.map Grid.ofRows
private theorem box27686_7_gram80_run0_eq : (box27686_7_gram79_left.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341)) = box27686_7_gram80_run0 := by decide +kernel

private theorem box27686_7_gram80_run : box27686_7_gram79_left.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341) = box27686_7_gram80_run0 :=
  box27686_7_gram80_run0_eq

def box27686_7_gram80 : Tree 12 := .close 5 0x987387a1987187a3a341
private theorem box27686_7_gram80_checked : box27686_7_gram80.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram79_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram80_run (by decide +kernel)

private def box27686_7_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram79_right.bind (run row27686Orientation.signs 14 0x983181909180981081a7917487939783807387a1987187a3a341a471))).map Grid.toRows)
private def box27686_7_gram81_run0 : Option (Grid 12) := box27686_7_gram81_run0Rows.map Grid.ofRows
private theorem box27686_7_gram81_run0_eq : (box27686_7_gram79_right.bind (run row27686Orientation.signs 14 0x983181909180981081a7917487939783807387a1987187a3a341a471)) = box27686_7_gram81_run0 := by decide +kernel

private theorem box27686_7_gram81_run : box27686_7_gram79_right.bind (run row27686Orientation.signs 14 0x983181909180981081a7917487939783807387a1987187a3a341a471) = box27686_7_gram81_run0 :=
  box27686_7_gram81_run0_eq

def box27686_7_gram81 : Tree 12 := .close 14 0x983181909180981081a7917487939783807387a1987187a3a341a471
private theorem box27686_7_gram81_checked : box27686_7_gram81.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram79_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram81_run (by decide +kernel)

def box27686_7_gram79 : Tree 12 := .split 10 0x91739740914040314371435154a1a47197417031 1 10 (87828585099816) box27686_7_gram80 box27686_7_gram81
private theorem box27686_7_gram79_checked : box27686_7_gram79.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram75_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram79_run box27686_7_gram79_left_eq box27686_7_gram79_right_eq box27686_7_gram80_checked box27686_7_gram81_checked

def box27686_7_gram75 : Tree 12 := .split 0 0x0 1 7 (-134803401766389) box27686_7_gram76 box27686_7_gram79
private theorem box27686_7_gram75_checked : box27686_7_gram75.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram71_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram75_run box27686_7_gram75_left_eq box27686_7_gram75_right_eq box27686_7_gram76_checked box27686_7_gram79_checked

def box27686_7_gram71 : Tree 12 := .split 3 0xa94175a1a471 3 7 (-11866337580396) box27686_7_gram72 box27686_7_gram75
private theorem box27686_7_gram71_checked : box27686_7_gram71.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram59_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram71_run box27686_7_gram71_left_eq box27686_7_gram71_right_eq box27686_7_gram72_checked box27686_7_gram75_checked

def box27686_7_gram59 : Tree 12 := .split 0 0x0 1 10 (64341176766531) box27686_7_gram60 box27686_7_gram71
private theorem box27686_7_gram59_checked : box27686_7_gram59.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram45_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram59_run box27686_7_gram59_left_eq box27686_7_gram59_right_eq box27686_7_gram60_checked box27686_7_gram71_checked

def box27686_7_gram45 : Tree 12 := .split 0 0x0 1 7 (-158290810099674) box27686_7_gram46 box27686_7_gram59
private theorem box27686_7_gram45_checked : box27686_7_gram45.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram23_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram45_run box27686_7_gram45_left_eq box27686_7_gram45_right_eq box27686_7_gram46_checked box27686_7_gram59_checked

def box27686_7_gram23 : Tree 12 := .split 0 0x0 3 7 (-35992111396689) box27686_7_gram24 box27686_7_gram45
theorem box27686_7_gram23_checked : box27686_7_gram23.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram22_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram23_run box27686_7_gram23_left_eq box27686_7_gram23_right_eq box27686_7_gram24_checked box27686_7_gram45_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
