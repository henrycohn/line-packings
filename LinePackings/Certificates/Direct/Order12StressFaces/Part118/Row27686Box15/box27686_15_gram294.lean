module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

/-! # Gram checks for row 27686 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_15_gram294_run : box27686_15_gram293_left.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram293_left :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram293_left

private def box27686_15_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram293_left 0 0 1 10 (158559923560364) false).map Grid.toRows)
private def box27686_15_gram294_left : Option (Grid 12) := box27686_15_gram294_leftRows.map Grid.ofRows
private theorem box27686_15_gram294_left_eq : splitChild? row27686Orientation.signs box27686_15_gram293_left 0 0 1 10 (158559923560364) false = box27686_15_gram294_left := by decide +kernel

private def box27686_15_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram293_left 0 0 1 10 (158559923560364) true).map Grid.toRows)
private def box27686_15_gram294_right : Option (Grid 12) := box27686_15_gram294_rightRows.map Grid.ofRows
private theorem box27686_15_gram294_right_eq : splitChild? row27686Orientation.signs box27686_15_gram293_left 0 0 1 10 (158559923560364) true = box27686_15_gram294_right := by decide +kernel

private theorem box27686_15_gram295_run : box27686_15_gram294_left.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram294_left :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram294_left

private def box27686_15_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram294_left 0 0 1 7 (-71647631878532) false).map Grid.toRows)
private def box27686_15_gram295_left : Option (Grid 12) := box27686_15_gram295_leftRows.map Grid.ofRows
private theorem box27686_15_gram295_left_eq : splitChild? row27686Orientation.signs box27686_15_gram294_left 0 0 1 7 (-71647631878532) false = box27686_15_gram295_left := by decide +kernel

private def box27686_15_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram294_left 0 0 1 7 (-71647631878532) true).map Grid.toRows)
private def box27686_15_gram295_right : Option (Grid 12) := box27686_15_gram295_rightRows.map Grid.ofRows
private theorem box27686_15_gram295_right_eq : splitChild? row27686Orientation.signs box27686_15_gram294_left 0 0 1 7 (-71647631878532) true = box27686_15_gram295_right := by decide +kernel

private def box27686_15_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram295_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471))).map Grid.toRows)
private def box27686_15_gram296_run0 : Option (Grid 12) := box27686_15_gram296_run0Rows.map Grid.ofRows
private theorem box27686_15_gram296_run0_eq : (box27686_15_gram295_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471)) = box27686_15_gram296_run0 := by decide +kernel

private theorem box27686_15_gram296_run : box27686_15_gram295_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471) = box27686_15_gram296_run0 :=
  box27686_15_gram296_run0_eq

private def box27686_15_gram296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram296_run0 0 0 1 10 (136387948251956) false).map Grid.toRows)
private def box27686_15_gram296_left : Option (Grid 12) := box27686_15_gram296_leftRows.map Grid.ofRows
private theorem box27686_15_gram296_left_eq : splitChild? row27686Orientation.signs box27686_15_gram296_run0 0 0 1 10 (136387948251956) false = box27686_15_gram296_left := by decide +kernel

private def box27686_15_gram296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram296_run0 0 0 1 10 (136387948251956) true).map Grid.toRows)
private def box27686_15_gram296_right : Option (Grid 12) := box27686_15_gram296_rightRows.map Grid.ofRows
private theorem box27686_15_gram296_right_eq : splitChild? row27686Orientation.signs box27686_15_gram296_run0 0 0 1 10 (136387948251956) true = box27686_15_gram296_right := by decide +kernel

private theorem box27686_15_gram297_run : box27686_15_gram296_left.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram296_left :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram296_left

private def box27686_15_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram296_left 0 0 1 7 (-92931802411040) false).map Grid.toRows)
private def box27686_15_gram297_left : Option (Grid 12) := box27686_15_gram297_leftRows.map Grid.ofRows
private theorem box27686_15_gram297_left_eq : splitChild? row27686Orientation.signs box27686_15_gram296_left 0 0 1 7 (-92931802411040) false = box27686_15_gram297_left := by decide +kernel

private def box27686_15_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram296_left 0 0 1 7 (-92931802411040) true).map Grid.toRows)
private def box27686_15_gram297_right : Option (Grid 12) := box27686_15_gram297_rightRows.map Grid.ofRows
private theorem box27686_15_gram297_right_eq : splitChild? row27686Orientation.signs box27686_15_gram296_left 0 0 1 7 (-92931802411040) true = box27686_15_gram297_right := by decide +kernel

private def box27686_15_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram297_left.bind (run row27686Orientation.signs 3 0x714343717341))).map Grid.toRows)
private def box27686_15_gram298_run0 : Option (Grid 12) := box27686_15_gram298_run0Rows.map Grid.ofRows
private theorem box27686_15_gram298_run0_eq : (box27686_15_gram297_left.bind (run row27686Orientation.signs 3 0x714343717341)) = box27686_15_gram298_run0 := by decide +kernel

private theorem box27686_15_gram298_run : box27686_15_gram297_left.bind (run row27686Orientation.signs 3 0x714343717341) = box27686_15_gram298_run0 :=
  box27686_15_gram298_run0_eq

def box27686_15_gram298 : Tree 12 := .close 3 0x714343717341
private theorem box27686_15_gram298_checked : box27686_15_gram298.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram297_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram298_run (by decide +kernel)

private def box27686_15_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram297_right.bind (run row27686Orientation.signs 3 0x317443717341))).map Grid.toRows)
private def box27686_15_gram299_run0 : Option (Grid 12) := box27686_15_gram299_run0Rows.map Grid.ofRows
private theorem box27686_15_gram299_run0_eq : (box27686_15_gram297_right.bind (run row27686Orientation.signs 3 0x317443717341)) = box27686_15_gram299_run0 := by decide +kernel

private theorem box27686_15_gram299_run : box27686_15_gram297_right.bind (run row27686Orientation.signs 3 0x317443717341) = box27686_15_gram299_run0 :=
  box27686_15_gram299_run0_eq

def box27686_15_gram299 : Tree 12 := .close 3 0x317443717341
private theorem box27686_15_gram299_checked : box27686_15_gram299.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram297_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram299_run (by decide +kernel)

def box27686_15_gram297 : Tree 12 := .split 0 0x0 1 7 (-92931802411040) box27686_15_gram298 box27686_15_gram299
private theorem box27686_15_gram297_checked : box27686_15_gram297.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram296_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram297_run box27686_15_gram297_left_eq box27686_15_gram297_right_eq box27686_15_gram298_checked box27686_15_gram299_checked

private theorem box27686_15_gram300_run : box27686_15_gram296_right.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram296_right :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram296_right

private def box27686_15_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram296_right 0 0 1 7 (-92931802411040) false).map Grid.toRows)
private def box27686_15_gram300_left : Option (Grid 12) := box27686_15_gram300_leftRows.map Grid.ofRows
private theorem box27686_15_gram300_left_eq : splitChild? row27686Orientation.signs box27686_15_gram296_right 0 0 1 7 (-92931802411040) false = box27686_15_gram300_left := by decide +kernel

private def box27686_15_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram296_right 0 0 1 7 (-92931802411040) true).map Grid.toRows)
private def box27686_15_gram300_right : Option (Grid 12) := box27686_15_gram300_rightRows.map Grid.ofRows
private theorem box27686_15_gram300_right_eq : splitChild? row27686Orientation.signs box27686_15_gram296_right 0 0 1 7 (-92931802411040) true = box27686_15_gram300_right := by decide +kernel

private def box27686_15_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram300_left.bind (run row27686Orientation.signs 3 0x714343717341))).map Grid.toRows)
private def box27686_15_gram301_run0 : Option (Grid 12) := box27686_15_gram301_run0Rows.map Grid.ofRows
private theorem box27686_15_gram301_run0_eq : (box27686_15_gram300_left.bind (run row27686Orientation.signs 3 0x714343717341)) = box27686_15_gram301_run0 := by decide +kernel

private theorem box27686_15_gram301_run : box27686_15_gram300_left.bind (run row27686Orientation.signs 3 0x714343717341) = box27686_15_gram301_run0 :=
  box27686_15_gram301_run0_eq

def box27686_15_gram301 : Tree 12 := .close 3 0x714343717341
private theorem box27686_15_gram301_checked : box27686_15_gram301.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram300_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram301_run (by decide +kernel)

private def box27686_15_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram300_right.bind (run row27686Orientation.signs 3 0x317443717341))).map Grid.toRows)
private def box27686_15_gram302_run0 : Option (Grid 12) := box27686_15_gram302_run0Rows.map Grid.ofRows
private theorem box27686_15_gram302_run0_eq : (box27686_15_gram300_right.bind (run row27686Orientation.signs 3 0x317443717341)) = box27686_15_gram302_run0 := by decide +kernel

private theorem box27686_15_gram302_run : box27686_15_gram300_right.bind (run row27686Orientation.signs 3 0x317443717341) = box27686_15_gram302_run0 :=
  box27686_15_gram302_run0_eq

def box27686_15_gram302 : Tree 12 := .close 3 0x317443717341
private theorem box27686_15_gram302_checked : box27686_15_gram302.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram300_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram302_run (by decide +kernel)

def box27686_15_gram300 : Tree 12 := .split 0 0x0 1 7 (-92931802411040) box27686_15_gram301 box27686_15_gram302
private theorem box27686_15_gram300_checked : box27686_15_gram300.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram296_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram300_run box27686_15_gram300_left_eq box27686_15_gram300_right_eq box27686_15_gram301_checked box27686_15_gram302_checked

def box27686_15_gram296 : Tree 12 := .split 4 0x437575a154a1a471 1 10 (136387948251956) box27686_15_gram297 box27686_15_gram300
private theorem box27686_15_gram296_checked : box27686_15_gram296.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram295_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram296_run box27686_15_gram296_left_eq box27686_15_gram296_right_eq box27686_15_gram297_checked box27686_15_gram300_checked

private def box27686_15_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram295_right.bind (run row27686Orientation.signs 7 0x21307032327070323270a4717031))).map Grid.toRows)
private def box27686_15_gram303_run0 : Option (Grid 12) := box27686_15_gram303_run0Rows.map Grid.ofRows
private theorem box27686_15_gram303_run0_eq : (box27686_15_gram295_right.bind (run row27686Orientation.signs 7 0x21307032327070323270a4717031)) = box27686_15_gram303_run0 := by decide +kernel

private theorem box27686_15_gram303_run : box27686_15_gram295_right.bind (run row27686Orientation.signs 7 0x21307032327070323270a4717031) = box27686_15_gram303_run0 :=
  box27686_15_gram303_run0_eq

private def box27686_15_gram303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram303_run0 0 0 3 7 (-56193265633395) false).map Grid.toRows)
private def box27686_15_gram303_left : Option (Grid 12) := box27686_15_gram303_leftRows.map Grid.ofRows
private theorem box27686_15_gram303_left_eq : splitChild? row27686Orientation.signs box27686_15_gram303_run0 0 0 3 7 (-56193265633395) false = box27686_15_gram303_left := by decide +kernel

private def box27686_15_gram303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram303_run0 0 0 3 7 (-56193265633395) true).map Grid.toRows)
private def box27686_15_gram303_right : Option (Grid 12) := box27686_15_gram303_rightRows.map Grid.ofRows
private theorem box27686_15_gram303_right_eq : splitChild? row27686Orientation.signs box27686_15_gram303_run0 0 0 3 7 (-56193265633395) true = box27686_15_gram303_right := by decide +kernel

private def box27686_15_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram303_left.bind (run row27686Orientation.signs 4 0x734143a771a3a371))).map Grid.toRows)
private def box27686_15_gram304_run0 : Option (Grid 12) := box27686_15_gram304_run0Rows.map Grid.ofRows
private theorem box27686_15_gram304_run0_eq : (box27686_15_gram303_left.bind (run row27686Orientation.signs 4 0x734143a771a3a371)) = box27686_15_gram304_run0 := by decide +kernel

private theorem box27686_15_gram304_run : box27686_15_gram303_left.bind (run row27686Orientation.signs 4 0x734143a771a3a371) = box27686_15_gram304_run0 :=
  box27686_15_gram304_run0_eq

def box27686_15_gram304 : Tree 12 := .close 4 0x734143a771a3a371
private theorem box27686_15_gram304_checked : box27686_15_gram304.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram303_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram304_run (by decide +kernel)

private def box27686_15_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram303_right.bind (run row27686Orientation.signs 13 0x1073703232717321213071203210217332712130321021733270))).map Grid.toRows)
private def box27686_15_gram305_run0 : Option (Grid 12) := box27686_15_gram305_run0Rows.map Grid.ofRows
private theorem box27686_15_gram305_run0_eq : (box27686_15_gram303_right.bind (run row27686Orientation.signs 13 0x1073703232717321213071203210217332712130321021733270)) = box27686_15_gram305_run0 := by decide +kernel

private theorem box27686_15_gram305_run : box27686_15_gram303_right.bind (run row27686Orientation.signs 13 0x1073703232717321213071203210217332712130321021733270) = box27686_15_gram305_run0 :=
  box27686_15_gram305_run0_eq

def box27686_15_gram305 : Tree 12 := .close 13 0x1073703232717321213071203210217332712130321021733270
private theorem box27686_15_gram305_checked : box27686_15_gram305.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram303_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram305_run (by decide +kernel)

def box27686_15_gram303 : Tree 12 := .split 7 0x21307032327070323270a4717031 3 7 (-56193265633395) box27686_15_gram304 box27686_15_gram305
private theorem box27686_15_gram303_checked : box27686_15_gram303.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram295_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram303_run box27686_15_gram303_left_eq box27686_15_gram303_right_eq box27686_15_gram304_checked box27686_15_gram305_checked

def box27686_15_gram295 : Tree 12 := .split 0 0x0 1 7 (-71647631878532) box27686_15_gram296 box27686_15_gram303
private theorem box27686_15_gram295_checked : box27686_15_gram295.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram294_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram295_run box27686_15_gram295_left_eq box27686_15_gram295_right_eq box27686_15_gram296_checked box27686_15_gram303_checked

private def box27686_15_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram294_right.bind (run row27686Orientation.signs 8 0x7341437575a371a354a173a1a471a371))).map Grid.toRows)
private def box27686_15_gram306_run0 : Option (Grid 12) := box27686_15_gram306_run0Rows.map Grid.ofRows
private theorem box27686_15_gram306_run0_eq : (box27686_15_gram294_right.bind (run row27686Orientation.signs 8 0x7341437575a371a354a173a1a471a371)) = box27686_15_gram306_run0 := by decide +kernel

private theorem box27686_15_gram306_run : box27686_15_gram294_right.bind (run row27686Orientation.signs 8 0x7341437575a371a354a173a1a471a371) = box27686_15_gram306_run0 :=
  box27686_15_gram306_run0_eq

def box27686_15_gram306 : Tree 12 := .close 8 0x7341437575a371a354a173a1a471a371
private theorem box27686_15_gram306_checked : box27686_15_gram306.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram294_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram306_run (by decide +kernel)

def box27686_15_gram294 : Tree 12 := .split 0 0x0 1 10 (158559923560364) box27686_15_gram295 box27686_15_gram306
theorem box27686_15_gram294_checked : box27686_15_gram294.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram293_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram294_run box27686_15_gram294_left_eq box27686_15_gram294_right_eq box27686_15_gram295_checked box27686_15_gram306_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
