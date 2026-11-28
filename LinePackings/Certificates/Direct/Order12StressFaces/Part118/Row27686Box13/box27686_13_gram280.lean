module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

/-! # Gram checks for row 27686 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_13_gram280_run : box27686_13_gram279_left.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram279_left :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram279_left

private def box27686_13_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram279_left 0 0 1 10 (158508760700782) false).map Grid.toRows)
private def box27686_13_gram280_left : Option (Grid 12) := box27686_13_gram280_leftRows.map Grid.ofRows
private theorem box27686_13_gram280_left_eq : splitChild? row27686Orientation.signs box27686_13_gram279_left 0 0 1 10 (158508760700782) false = box27686_13_gram280_left := by decide +kernel

private def box27686_13_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram279_left 0 0 1 10 (158508760700782) true).map Grid.toRows)
private def box27686_13_gram280_right : Option (Grid 12) := box27686_13_gram280_rightRows.map Grid.ofRows
private theorem box27686_13_gram280_right_eq : splitChild? row27686Orientation.signs box27686_13_gram279_left 0 0 1 10 (158508760700782) true = box27686_13_gram280_right := by decide +kernel

private theorem box27686_13_gram281_run : box27686_13_gram280_left.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram280_left :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram280_left

private def box27686_13_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram280_left 0 0 1 7 (-70143943872551) false).map Grid.toRows)
private def box27686_13_gram281_left : Option (Grid 12) := box27686_13_gram281_leftRows.map Grid.ofRows
private theorem box27686_13_gram281_left_eq : splitChild? row27686Orientation.signs box27686_13_gram280_left 0 0 1 7 (-70143943872551) false = box27686_13_gram281_left := by decide +kernel

private def box27686_13_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram280_left 0 0 1 7 (-70143943872551) true).map Grid.toRows)
private def box27686_13_gram281_right : Option (Grid 12) := box27686_13_gram281_rightRows.map Grid.ofRows
private theorem box27686_13_gram281_right_eq : splitChild? row27686Orientation.signs box27686_13_gram280_left 0 0 1 7 (-70143943872551) true = box27686_13_gram281_right := by decide +kernel

private def box27686_13_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram281_left.bind (run row27686Orientation.signs 3 0x4375547175a1))).map Grid.toRows)
private def box27686_13_gram282_run0 : Option (Grid 12) := box27686_13_gram282_run0Rows.map Grid.ofRows
private theorem box27686_13_gram282_run0_eq : (box27686_13_gram281_left.bind (run row27686Orientation.signs 3 0x4375547175a1)) = box27686_13_gram282_run0 := by decide +kernel

private theorem box27686_13_gram282_run : box27686_13_gram281_left.bind (run row27686Orientation.signs 3 0x4375547175a1) = box27686_13_gram282_run0 :=
  box27686_13_gram282_run0_eq

private def box27686_13_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram282_run0 0 0 1 10 (135999142056417) false).map Grid.toRows)
private def box27686_13_gram282_left : Option (Grid 12) := box27686_13_gram282_leftRows.map Grid.ofRows
private theorem box27686_13_gram282_left_eq : splitChild? row27686Orientation.signs box27686_13_gram282_run0 0 0 1 10 (135999142056417) false = box27686_13_gram282_left := by decide +kernel

private def box27686_13_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram282_run0 0 0 1 10 (135999142056417) true).map Grid.toRows)
private def box27686_13_gram282_right : Option (Grid 12) := box27686_13_gram282_rightRows.map Grid.ofRows
private theorem box27686_13_gram282_right_eq : splitChild? row27686Orientation.signs box27686_13_gram282_run0 0 0 1 10 (135999142056417) true = box27686_13_gram282_right := by decide +kernel

private theorem box27686_13_gram283_run : box27686_13_gram282_left.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram282_left :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram282_left

private def box27686_13_gram283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram282_left 0 0 1 7 (-91816733642302) false).map Grid.toRows)
private def box27686_13_gram283_left : Option (Grid 12) := box27686_13_gram283_leftRows.map Grid.ofRows
private theorem box27686_13_gram283_left_eq : splitChild? row27686Orientation.signs box27686_13_gram282_left 0 0 1 7 (-91816733642302) false = box27686_13_gram283_left := by decide +kernel

private def box27686_13_gram283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram282_left 0 0 1 7 (-91816733642302) true).map Grid.toRows)
private def box27686_13_gram283_right : Option (Grid 12) := box27686_13_gram283_rightRows.map Grid.ofRows
private theorem box27686_13_gram283_right_eq : splitChild? row27686Orientation.signs box27686_13_gram282_left 0 0 1 7 (-91816733642302) true = box27686_13_gram283_right := by decide +kernel

private def box27686_13_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram283_left.bind (run row27686Orientation.signs 3 0x714343717341))).map Grid.toRows)
private def box27686_13_gram284_run0 : Option (Grid 12) := box27686_13_gram284_run0Rows.map Grid.ofRows
private theorem box27686_13_gram284_run0_eq : (box27686_13_gram283_left.bind (run row27686Orientation.signs 3 0x714343717341)) = box27686_13_gram284_run0 := by decide +kernel

private theorem box27686_13_gram284_run : box27686_13_gram283_left.bind (run row27686Orientation.signs 3 0x714343717341) = box27686_13_gram284_run0 :=
  box27686_13_gram284_run0_eq

def box27686_13_gram284 : Tree 12 := .close 3 0x714343717341
private theorem box27686_13_gram284_checked : box27686_13_gram284.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram283_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram284_run (by decide +kernel)

private def box27686_13_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram283_right.bind (run row27686Orientation.signs 3 0x317443717341))).map Grid.toRows)
private def box27686_13_gram285_run0 : Option (Grid 12) := box27686_13_gram285_run0Rows.map Grid.ofRows
private theorem box27686_13_gram285_run0_eq : (box27686_13_gram283_right.bind (run row27686Orientation.signs 3 0x317443717341)) = box27686_13_gram285_run0 := by decide +kernel

private theorem box27686_13_gram285_run : box27686_13_gram283_right.bind (run row27686Orientation.signs 3 0x317443717341) = box27686_13_gram285_run0 :=
  box27686_13_gram285_run0_eq

def box27686_13_gram285 : Tree 12 := .close 3 0x317443717341
private theorem box27686_13_gram285_checked : box27686_13_gram285.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram283_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram285_run (by decide +kernel)

def box27686_13_gram283 : Tree 12 := .split 0 0x0 1 7 (-91816733642302) box27686_13_gram284 box27686_13_gram285
private theorem box27686_13_gram283_checked : box27686_13_gram283.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram282_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram283_run box27686_13_gram283_left_eq box27686_13_gram283_right_eq box27686_13_gram284_checked box27686_13_gram285_checked

private theorem box27686_13_gram286_run : box27686_13_gram282_right.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram282_right :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram282_right

private def box27686_13_gram286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram282_right 0 0 1 7 (-91816733642302) false).map Grid.toRows)
private def box27686_13_gram286_left : Option (Grid 12) := box27686_13_gram286_leftRows.map Grid.ofRows
private theorem box27686_13_gram286_left_eq : splitChild? row27686Orientation.signs box27686_13_gram282_right 0 0 1 7 (-91816733642302) false = box27686_13_gram286_left := by decide +kernel

private def box27686_13_gram286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram282_right 0 0 1 7 (-91816733642302) true).map Grid.toRows)
private def box27686_13_gram286_right : Option (Grid 12) := box27686_13_gram286_rightRows.map Grid.ofRows
private theorem box27686_13_gram286_right_eq : splitChild? row27686Orientation.signs box27686_13_gram282_right 0 0 1 7 (-91816733642302) true = box27686_13_gram286_right := by decide +kernel

private def box27686_13_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram286_left.bind (run row27686Orientation.signs 3 0x714343717341))).map Grid.toRows)
private def box27686_13_gram287_run0 : Option (Grid 12) := box27686_13_gram287_run0Rows.map Grid.ofRows
private theorem box27686_13_gram287_run0_eq : (box27686_13_gram286_left.bind (run row27686Orientation.signs 3 0x714343717341)) = box27686_13_gram287_run0 := by decide +kernel

private theorem box27686_13_gram287_run : box27686_13_gram286_left.bind (run row27686Orientation.signs 3 0x714343717341) = box27686_13_gram287_run0 :=
  box27686_13_gram287_run0_eq

def box27686_13_gram287 : Tree 12 := .close 3 0x714343717341
private theorem box27686_13_gram287_checked : box27686_13_gram287.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram286_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram287_run (by decide +kernel)

private def box27686_13_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram286_right.bind (run row27686Orientation.signs 3 0x317443717341))).map Grid.toRows)
private def box27686_13_gram288_run0 : Option (Grid 12) := box27686_13_gram288_run0Rows.map Grid.ofRows
private theorem box27686_13_gram288_run0_eq : (box27686_13_gram286_right.bind (run row27686Orientation.signs 3 0x317443717341)) = box27686_13_gram288_run0 := by decide +kernel

private theorem box27686_13_gram288_run : box27686_13_gram286_right.bind (run row27686Orientation.signs 3 0x317443717341) = box27686_13_gram288_run0 :=
  box27686_13_gram288_run0_eq

def box27686_13_gram288 : Tree 12 := .close 3 0x317443717341
private theorem box27686_13_gram288_checked : box27686_13_gram288.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram286_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram288_run (by decide +kernel)

def box27686_13_gram286 : Tree 12 := .split 0 0x0 1 7 (-91816733642302) box27686_13_gram287 box27686_13_gram288
private theorem box27686_13_gram286_checked : box27686_13_gram286.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram282_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram286_run box27686_13_gram286_left_eq box27686_13_gram286_right_eq box27686_13_gram287_checked box27686_13_gram288_checked

def box27686_13_gram282 : Tree 12 := .split 3 0x4375547175a1 1 10 (135999142056417) box27686_13_gram283 box27686_13_gram286
private theorem box27686_13_gram282_checked : box27686_13_gram282.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram281_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram282_run box27686_13_gram282_left_eq box27686_13_gram282_right_eq box27686_13_gram283_checked box27686_13_gram286_checked

private def box27686_13_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram281_right.bind (run row27686Orientation.signs 5 0x213070323270a4717031))).map Grid.toRows)
private def box27686_13_gram289_run0 : Option (Grid 12) := box27686_13_gram289_run0Rows.map Grid.ofRows
private theorem box27686_13_gram289_run0_eq : (box27686_13_gram281_right.bind (run row27686Orientation.signs 5 0x213070323270a4717031)) = box27686_13_gram289_run0 := by decide +kernel

private theorem box27686_13_gram289_run : box27686_13_gram281_right.bind (run row27686Orientation.signs 5 0x213070323270a4717031) = box27686_13_gram289_run0 :=
  box27686_13_gram289_run0_eq

private def box27686_13_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram289_run0 0 0 3 7 (-57183195583917) false).map Grid.toRows)
private def box27686_13_gram289_left : Option (Grid 12) := box27686_13_gram289_leftRows.map Grid.ofRows
private theorem box27686_13_gram289_left_eq : splitChild? row27686Orientation.signs box27686_13_gram289_run0 0 0 3 7 (-57183195583917) false = box27686_13_gram289_left := by decide +kernel

private def box27686_13_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram289_run0 0 0 3 7 (-57183195583917) true).map Grid.toRows)
private def box27686_13_gram289_right : Option (Grid 12) := box27686_13_gram289_rightRows.map Grid.ofRows
private theorem box27686_13_gram289_right_eq : splitChild? row27686Orientation.signs box27686_13_gram289_run0 0 0 3 7 (-57183195583917) true = box27686_13_gram289_right := by decide +kernel

private def box27686_13_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram289_left.bind (run row27686Orientation.signs 4 0x734143a771a3a371))).map Grid.toRows)
private def box27686_13_gram290_run0 : Option (Grid 12) := box27686_13_gram290_run0Rows.map Grid.ofRows
private theorem box27686_13_gram290_run0_eq : (box27686_13_gram289_left.bind (run row27686Orientation.signs 4 0x734143a771a3a371)) = box27686_13_gram290_run0 := by decide +kernel

private theorem box27686_13_gram290_run : box27686_13_gram289_left.bind (run row27686Orientation.signs 4 0x734143a771a3a371) = box27686_13_gram290_run0 :=
  box27686_13_gram290_run0_eq

def box27686_13_gram290 : Tree 12 := .close 4 0x734143a771a3a371
private theorem box27686_13_gram290_checked : box27686_13_gram290.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram289_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram290_run (by decide +kernel)

private def box27686_13_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram289_right.bind (run row27686Orientation.signs 8 0x73212130321021732130321021733270))).map Grid.toRows)
private def box27686_13_gram291_run0 : Option (Grid 12) := box27686_13_gram291_run0Rows.map Grid.ofRows
private theorem box27686_13_gram291_run0_eq : (box27686_13_gram289_right.bind (run row27686Orientation.signs 8 0x73212130321021732130321021733270)) = box27686_13_gram291_run0 := by decide +kernel

private theorem box27686_13_gram291_run : box27686_13_gram289_right.bind (run row27686Orientation.signs 8 0x73212130321021732130321021733270) = box27686_13_gram291_run0 :=
  box27686_13_gram291_run0_eq

def box27686_13_gram291 : Tree 12 := .close 8 0x73212130321021732130321021733270
private theorem box27686_13_gram291_checked : box27686_13_gram291.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram289_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram291_run (by decide +kernel)

def box27686_13_gram289 : Tree 12 := .split 5 0x213070323270a4717031 3 7 (-57183195583917) box27686_13_gram290 box27686_13_gram291
private theorem box27686_13_gram289_checked : box27686_13_gram289.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram281_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram289_run box27686_13_gram289_left_eq box27686_13_gram289_right_eq box27686_13_gram290_checked box27686_13_gram291_checked

def box27686_13_gram281 : Tree 12 := .split 0 0x0 1 7 (-70143943872551) box27686_13_gram282 box27686_13_gram289
private theorem box27686_13_gram281_checked : box27686_13_gram281.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram280_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram281_run box27686_13_gram281_left_eq box27686_13_gram281_right_eq box27686_13_gram282_checked box27686_13_gram289_checked

private def box27686_13_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram280_right.bind (run row27686Orientation.signs 7 0x7341437575a371a354a1a471a371))).map Grid.toRows)
private def box27686_13_gram292_run0 : Option (Grid 12) := box27686_13_gram292_run0Rows.map Grid.ofRows
private theorem box27686_13_gram292_run0_eq : (box27686_13_gram280_right.bind (run row27686Orientation.signs 7 0x7341437575a371a354a1a471a371)) = box27686_13_gram292_run0 := by decide +kernel

private theorem box27686_13_gram292_run : box27686_13_gram280_right.bind (run row27686Orientation.signs 7 0x7341437575a371a354a1a471a371) = box27686_13_gram292_run0 :=
  box27686_13_gram292_run0_eq

def box27686_13_gram292 : Tree 12 := .close 7 0x7341437575a371a354a1a471a371
private theorem box27686_13_gram292_checked : box27686_13_gram292.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram280_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram292_run (by decide +kernel)

def box27686_13_gram280 : Tree 12 := .split 0 0x0 1 10 (158508760700782) box27686_13_gram281 box27686_13_gram292
theorem box27686_13_gram280_checked : box27686_13_gram280.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram279_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram280_run box27686_13_gram280_left_eq box27686_13_gram280_right_eq box27686_13_gram281_checked box27686_13_gram292_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
