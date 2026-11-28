module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

/-! # Gram checks for row 27686 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_14_gram284_run : box27686_14_gram283_left.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram283_left :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram283_left

private def box27686_14_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram283_left 0 0 1 10 (158534485888116) false).map Grid.toRows)
private def box27686_14_gram284_left : Option (Grid 12) := box27686_14_gram284_leftRows.map Grid.ofRows
private theorem box27686_14_gram284_left_eq : splitChild? row27686Orientation.signs box27686_14_gram283_left 0 0 1 10 (158534485888116) false = box27686_14_gram284_left := by decide +kernel

private def box27686_14_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram283_left 0 0 1 10 (158534485888116) true).map Grid.toRows)
private def box27686_14_gram284_right : Option (Grid 12) := box27686_14_gram284_rightRows.map Grid.ofRows
private theorem box27686_14_gram284_right_eq : splitChild? row27686Orientation.signs box27686_14_gram283_left 0 0 1 10 (158534485888116) true = box27686_14_gram284_right := by decide +kernel

private theorem box27686_14_gram285_run : box27686_14_gram284_left.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram284_left :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram284_left

private def box27686_14_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram284_left 0 0 1 7 (-70893540628158) false).map Grid.toRows)
private def box27686_14_gram285_left : Option (Grid 12) := box27686_14_gram285_leftRows.map Grid.ofRows
private theorem box27686_14_gram285_left_eq : splitChild? row27686Orientation.signs box27686_14_gram284_left 0 0 1 7 (-70893540628158) false = box27686_14_gram285_left := by decide +kernel

private def box27686_14_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram284_left 0 0 1 7 (-70893540628158) true).map Grid.toRows)
private def box27686_14_gram285_right : Option (Grid 12) := box27686_14_gram285_rightRows.map Grid.ofRows
private theorem box27686_14_gram285_right_eq : splitChild? row27686Orientation.signs box27686_14_gram284_left 0 0 1 7 (-70893540628158) true = box27686_14_gram285_right := by decide +kernel

private def box27686_14_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram285_left.bind (run row27686Orientation.signs 3 0x4375547175a1))).map Grid.toRows)
private def box27686_14_gram286_run0 : Option (Grid 12) := box27686_14_gram286_run0Rows.map Grid.ofRows
private theorem box27686_14_gram286_run0_eq : (box27686_14_gram285_left.bind (run row27686Orientation.signs 3 0x4375547175a1)) = box27686_14_gram286_run0 := by decide +kernel

private theorem box27686_14_gram286_run : box27686_14_gram285_left.bind (run row27686Orientation.signs 3 0x4375547175a1) = box27686_14_gram286_run0 :=
  box27686_14_gram286_run0_eq

private def box27686_14_gram286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram286_run0 0 0 1 10 (136193556422380) false).map Grid.toRows)
private def box27686_14_gram286_left : Option (Grid 12) := box27686_14_gram286_leftRows.map Grid.ofRows
private theorem box27686_14_gram286_left_eq : splitChild? row27686Orientation.signs box27686_14_gram286_run0 0 0 1 10 (136193556422380) false = box27686_14_gram286_left := by decide +kernel

private def box27686_14_gram286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram286_run0 0 0 1 10 (136193556422380) true).map Grid.toRows)
private def box27686_14_gram286_right : Option (Grid 12) := box27686_14_gram286_rightRows.map Grid.ofRows
private theorem box27686_14_gram286_right_eq : splitChild? row27686Orientation.signs box27686_14_gram286_run0 0 0 1 10 (136193556422380) true = box27686_14_gram286_right := by decide +kernel

private theorem box27686_14_gram287_run : box27686_14_gram286_left.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram286_left :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram286_left

private def box27686_14_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram286_left 0 0 1 7 (-92373083792402) false).map Grid.toRows)
private def box27686_14_gram287_left : Option (Grid 12) := box27686_14_gram287_leftRows.map Grid.ofRows
private theorem box27686_14_gram287_left_eq : splitChild? row27686Orientation.signs box27686_14_gram286_left 0 0 1 7 (-92373083792402) false = box27686_14_gram287_left := by decide +kernel

private def box27686_14_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram286_left 0 0 1 7 (-92373083792402) true).map Grid.toRows)
private def box27686_14_gram287_right : Option (Grid 12) := box27686_14_gram287_rightRows.map Grid.ofRows
private theorem box27686_14_gram287_right_eq : splitChild? row27686Orientation.signs box27686_14_gram286_left 0 0 1 7 (-92373083792402) true = box27686_14_gram287_right := by decide +kernel

private def box27686_14_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram287_left.bind (run row27686Orientation.signs 3 0x714343717341))).map Grid.toRows)
private def box27686_14_gram288_run0 : Option (Grid 12) := box27686_14_gram288_run0Rows.map Grid.ofRows
private theorem box27686_14_gram288_run0_eq : (box27686_14_gram287_left.bind (run row27686Orientation.signs 3 0x714343717341)) = box27686_14_gram288_run0 := by decide +kernel

private theorem box27686_14_gram288_run : box27686_14_gram287_left.bind (run row27686Orientation.signs 3 0x714343717341) = box27686_14_gram288_run0 :=
  box27686_14_gram288_run0_eq

def box27686_14_gram288 : Tree 12 := .close 3 0x714343717341
private theorem box27686_14_gram288_checked : box27686_14_gram288.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram287_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram288_run (by decide +kernel)

private def box27686_14_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram287_right.bind (run row27686Orientation.signs 3 0x317443717341))).map Grid.toRows)
private def box27686_14_gram289_run0 : Option (Grid 12) := box27686_14_gram289_run0Rows.map Grid.ofRows
private theorem box27686_14_gram289_run0_eq : (box27686_14_gram287_right.bind (run row27686Orientation.signs 3 0x317443717341)) = box27686_14_gram289_run0 := by decide +kernel

private theorem box27686_14_gram289_run : box27686_14_gram287_right.bind (run row27686Orientation.signs 3 0x317443717341) = box27686_14_gram289_run0 :=
  box27686_14_gram289_run0_eq

def box27686_14_gram289 : Tree 12 := .close 3 0x317443717341
private theorem box27686_14_gram289_checked : box27686_14_gram289.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram287_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram289_run (by decide +kernel)

def box27686_14_gram287 : Tree 12 := .split 0 0x0 1 7 (-92373083792402) box27686_14_gram288 box27686_14_gram289
private theorem box27686_14_gram287_checked : box27686_14_gram287.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram286_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram287_run box27686_14_gram287_left_eq box27686_14_gram287_right_eq box27686_14_gram288_checked box27686_14_gram289_checked

private theorem box27686_14_gram290_run : box27686_14_gram286_right.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram286_right :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram286_right

private def box27686_14_gram290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram286_right 0 0 1 7 (-92373083792402) false).map Grid.toRows)
private def box27686_14_gram290_left : Option (Grid 12) := box27686_14_gram290_leftRows.map Grid.ofRows
private theorem box27686_14_gram290_left_eq : splitChild? row27686Orientation.signs box27686_14_gram286_right 0 0 1 7 (-92373083792402) false = box27686_14_gram290_left := by decide +kernel

private def box27686_14_gram290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram286_right 0 0 1 7 (-92373083792402) true).map Grid.toRows)
private def box27686_14_gram290_right : Option (Grid 12) := box27686_14_gram290_rightRows.map Grid.ofRows
private theorem box27686_14_gram290_right_eq : splitChild? row27686Orientation.signs box27686_14_gram286_right 0 0 1 7 (-92373083792402) true = box27686_14_gram290_right := by decide +kernel

private def box27686_14_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram290_left.bind (run row27686Orientation.signs 3 0x714343717341))).map Grid.toRows)
private def box27686_14_gram291_run0 : Option (Grid 12) := box27686_14_gram291_run0Rows.map Grid.ofRows
private theorem box27686_14_gram291_run0_eq : (box27686_14_gram290_left.bind (run row27686Orientation.signs 3 0x714343717341)) = box27686_14_gram291_run0 := by decide +kernel

private theorem box27686_14_gram291_run : box27686_14_gram290_left.bind (run row27686Orientation.signs 3 0x714343717341) = box27686_14_gram291_run0 :=
  box27686_14_gram291_run0_eq

def box27686_14_gram291 : Tree 12 := .close 3 0x714343717341
private theorem box27686_14_gram291_checked : box27686_14_gram291.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram290_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram291_run (by decide +kernel)

private def box27686_14_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram290_right.bind (run row27686Orientation.signs 3 0x317443717341))).map Grid.toRows)
private def box27686_14_gram292_run0 : Option (Grid 12) := box27686_14_gram292_run0Rows.map Grid.ofRows
private theorem box27686_14_gram292_run0_eq : (box27686_14_gram290_right.bind (run row27686Orientation.signs 3 0x317443717341)) = box27686_14_gram292_run0 := by decide +kernel

private theorem box27686_14_gram292_run : box27686_14_gram290_right.bind (run row27686Orientation.signs 3 0x317443717341) = box27686_14_gram292_run0 :=
  box27686_14_gram292_run0_eq

def box27686_14_gram292 : Tree 12 := .close 3 0x317443717341
private theorem box27686_14_gram292_checked : box27686_14_gram292.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram290_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram292_run (by decide +kernel)

def box27686_14_gram290 : Tree 12 := .split 0 0x0 1 7 (-92373083792402) box27686_14_gram291 box27686_14_gram292
private theorem box27686_14_gram290_checked : box27686_14_gram290.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram286_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram290_run box27686_14_gram290_left_eq box27686_14_gram290_right_eq box27686_14_gram291_checked box27686_14_gram292_checked

def box27686_14_gram286 : Tree 12 := .split 3 0x4375547175a1 1 10 (136193556422380) box27686_14_gram287 box27686_14_gram290
private theorem box27686_14_gram286_checked : box27686_14_gram286.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram285_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram286_run box27686_14_gram286_left_eq box27686_14_gram286_right_eq box27686_14_gram287_checked box27686_14_gram290_checked

private def box27686_14_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram285_right.bind (run row27686Orientation.signs 5 0x213070323270a4717031))).map Grid.toRows)
private def box27686_14_gram293_run0 : Option (Grid 12) := box27686_14_gram293_run0Rows.map Grid.ofRows
private theorem box27686_14_gram293_run0_eq : (box27686_14_gram285_right.bind (run row27686Orientation.signs 5 0x213070323270a4717031)) = box27686_14_gram293_run0 := by decide +kernel

private theorem box27686_14_gram293_run : box27686_14_gram285_right.bind (run row27686Orientation.signs 5 0x213070323270a4717031) = box27686_14_gram293_run0 :=
  box27686_14_gram293_run0_eq

private def box27686_14_gram293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram293_run0 0 0 3 7 (-56688963394325) false).map Grid.toRows)
private def box27686_14_gram293_left : Option (Grid 12) := box27686_14_gram293_leftRows.map Grid.ofRows
private theorem box27686_14_gram293_left_eq : splitChild? row27686Orientation.signs box27686_14_gram293_run0 0 0 3 7 (-56688963394325) false = box27686_14_gram293_left := by decide +kernel

private def box27686_14_gram293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram293_run0 0 0 3 7 (-56688963394325) true).map Grid.toRows)
private def box27686_14_gram293_right : Option (Grid 12) := box27686_14_gram293_rightRows.map Grid.ofRows
private theorem box27686_14_gram293_right_eq : splitChild? row27686Orientation.signs box27686_14_gram293_run0 0 0 3 7 (-56688963394325) true = box27686_14_gram293_right := by decide +kernel

private def box27686_14_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram293_left.bind (run row27686Orientation.signs 4 0x734143a771a3a371))).map Grid.toRows)
private def box27686_14_gram294_run0 : Option (Grid 12) := box27686_14_gram294_run0Rows.map Grid.ofRows
private theorem box27686_14_gram294_run0_eq : (box27686_14_gram293_left.bind (run row27686Orientation.signs 4 0x734143a771a3a371)) = box27686_14_gram294_run0 := by decide +kernel

private theorem box27686_14_gram294_run : box27686_14_gram293_left.bind (run row27686Orientation.signs 4 0x734143a771a3a371) = box27686_14_gram294_run0 :=
  box27686_14_gram294_run0_eq

def box27686_14_gram294 : Tree 12 := .close 4 0x734143a771a3a371
private theorem box27686_14_gram294_checked : box27686_14_gram294.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram293_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram294_run (by decide +kernel)

private def box27686_14_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram293_right.bind (run row27686Orientation.signs 9 0x732121303210217332712130321021733270))).map Grid.toRows)
private def box27686_14_gram295_run0 : Option (Grid 12) := box27686_14_gram295_run0Rows.map Grid.ofRows
private theorem box27686_14_gram295_run0_eq : (box27686_14_gram293_right.bind (run row27686Orientation.signs 9 0x732121303210217332712130321021733270)) = box27686_14_gram295_run0 := by decide +kernel

private theorem box27686_14_gram295_run : box27686_14_gram293_right.bind (run row27686Orientation.signs 9 0x732121303210217332712130321021733270) = box27686_14_gram295_run0 :=
  box27686_14_gram295_run0_eq

def box27686_14_gram295 : Tree 12 := .close 9 0x732121303210217332712130321021733270
private theorem box27686_14_gram295_checked : box27686_14_gram295.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram293_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram295_run (by decide +kernel)

def box27686_14_gram293 : Tree 12 := .split 5 0x213070323270a4717031 3 7 (-56688963394325) box27686_14_gram294 box27686_14_gram295
private theorem box27686_14_gram293_checked : box27686_14_gram293.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram285_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram293_run box27686_14_gram293_left_eq box27686_14_gram293_right_eq box27686_14_gram294_checked box27686_14_gram295_checked

def box27686_14_gram285 : Tree 12 := .split 0 0x0 1 7 (-70893540628158) box27686_14_gram286 box27686_14_gram293
private theorem box27686_14_gram285_checked : box27686_14_gram285.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram284_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram285_run box27686_14_gram285_left_eq box27686_14_gram285_right_eq box27686_14_gram286_checked box27686_14_gram293_checked

private def box27686_14_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram284_right.bind (run row27686Orientation.signs 8 0x7341437575a371a354a173a1a471a371))).map Grid.toRows)
private def box27686_14_gram296_run0 : Option (Grid 12) := box27686_14_gram296_run0Rows.map Grid.ofRows
private theorem box27686_14_gram296_run0_eq : (box27686_14_gram284_right.bind (run row27686Orientation.signs 8 0x7341437575a371a354a173a1a471a371)) = box27686_14_gram296_run0 := by decide +kernel

private theorem box27686_14_gram296_run : box27686_14_gram284_right.bind (run row27686Orientation.signs 8 0x7341437575a371a354a173a1a471a371) = box27686_14_gram296_run0 :=
  box27686_14_gram296_run0_eq

def box27686_14_gram296 : Tree 12 := .close 8 0x7341437575a371a354a173a1a471a371
private theorem box27686_14_gram296_checked : box27686_14_gram296.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram284_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram296_run (by decide +kernel)

def box27686_14_gram284 : Tree 12 := .split 0 0x0 1 10 (158534485888116) box27686_14_gram285 box27686_14_gram296
theorem box27686_14_gram284_checked : box27686_14_gram284.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram283_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram284_run box27686_14_gram284_left_eq box27686_14_gram284_right_eq box27686_14_gram285_checked box27686_14_gram296_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
