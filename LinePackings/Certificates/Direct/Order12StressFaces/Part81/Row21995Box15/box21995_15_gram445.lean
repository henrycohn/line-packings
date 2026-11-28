module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box15.Bounds

/-! # Gram checks for row 21995 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21995_15_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram389_right.bind (run row21995Orientation.signs 2 0xb39898b1))).map Grid.toRows)
private def box21995_15_gram445_run0 : Option (Grid 12) := box21995_15_gram445_run0Rows.map Grid.ofRows
private theorem box21995_15_gram445_run0_eq : (box21995_15_gram389_right.bind (run row21995Orientation.signs 2 0xb39898b1)) = box21995_15_gram445_run0 := by decide +kernel

private theorem box21995_15_gram445_run : box21995_15_gram389_right.bind (run row21995Orientation.signs 2 0xb39898b1) = box21995_15_gram445_run0 :=
  box21995_15_gram445_run0_eq

private def box21995_15_gram445_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram445_run0 0 0 0 5 (198955038082296) false).map Grid.toRows)
private def box21995_15_gram445_left : Option (Grid 12) := box21995_15_gram445_leftRows.map Grid.ofRows
private theorem box21995_15_gram445_left_eq : splitChild? row21995Orientation.signs box21995_15_gram445_run0 0 0 0 5 (198955038082296) false = box21995_15_gram445_left := by decide +kernel

private def box21995_15_gram445_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram445_run0 0 0 0 5 (198955038082296) true).map Grid.toRows)
private def box21995_15_gram445_right : Option (Grid 12) := box21995_15_gram445_rightRows.map Grid.ofRows
private theorem box21995_15_gram445_right_eq : splitChild? row21995Orientation.signs box21995_15_gram445_run0 0 0 0 5 (198955038082296) true = box21995_15_gram445_right := by decide +kernel

private theorem box21995_15_gram446_run : box21995_15_gram445_left.bind (run row21995Orientation.signs 0 0x0) = box21995_15_gram445_left :=
  run_from_zero row21995Orientation.signs 0 box21995_15_gram445_left

private def box21995_15_gram446_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram445_left 0 0 1 11 (147394555198935) false).map Grid.toRows)
private def box21995_15_gram446_left : Option (Grid 12) := box21995_15_gram446_leftRows.map Grid.ofRows
private theorem box21995_15_gram446_left_eq : splitChild? row21995Orientation.signs box21995_15_gram445_left 0 0 1 11 (147394555198935) false = box21995_15_gram446_left := by decide +kernel

private def box21995_15_gram446_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram445_left 0 0 1 11 (147394555198935) true).map Grid.toRows)
private def box21995_15_gram446_right : Option (Grid 12) := box21995_15_gram446_rightRows.map Grid.ofRows
private theorem box21995_15_gram446_right_eq : splitChild? row21995Orientation.signs box21995_15_gram445_left 0 0 1 11 (147394555198935) true = box21995_15_gram446_right := by decide +kernel

private theorem box21995_15_gram447_run : box21995_15_gram446_left.bind (run row21995Orientation.signs 0 0x0) = box21995_15_gram446_left :=
  run_from_zero row21995Orientation.signs 0 box21995_15_gram446_left

private def box21995_15_gram447_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram446_left 0 0 0 5 (193583128298724) false).map Grid.toRows)
private def box21995_15_gram447_left : Option (Grid 12) := box21995_15_gram447_leftRows.map Grid.ofRows
private theorem box21995_15_gram447_left_eq : splitChild? row21995Orientation.signs box21995_15_gram446_left 0 0 0 5 (193583128298724) false = box21995_15_gram447_left := by decide +kernel

private def box21995_15_gram447_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram446_left 0 0 0 5 (193583128298724) true).map Grid.toRows)
private def box21995_15_gram447_right : Option (Grid 12) := box21995_15_gram447_rightRows.map Grid.ofRows
private theorem box21995_15_gram447_right_eq : splitChild? row21995Orientation.signs box21995_15_gram446_left 0 0 0 5 (193583128298724) true = box21995_15_gram447_right := by decide +kernel

private def box21995_15_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram447_left.bind (run row21995Orientation.signs 4 0x93b898b3b3515310))).map Grid.toRows)
private def box21995_15_gram448_run0 : Option (Grid 12) := box21995_15_gram448_run0Rows.map Grid.ofRows
private theorem box21995_15_gram448_run0_eq : (box21995_15_gram447_left.bind (run row21995Orientation.signs 4 0x93b898b3b3515310)) = box21995_15_gram448_run0 := by decide +kernel

private theorem box21995_15_gram448_run : box21995_15_gram447_left.bind (run row21995Orientation.signs 4 0x93b898b3b3515310) = box21995_15_gram448_run0 :=
  box21995_15_gram448_run0_eq

def box21995_15_gram448 : Tree 12 := .close 4 0x93b898b3b3515310
private theorem box21995_15_gram448_checked : box21995_15_gram448.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram447_left = true :=
  Tree.checkToFrom_close_eq box21995_15_gram448_run (by decide +kernel)

private def box21995_15_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram447_right.bind (run row21995Orientation.signs 5 0xb031b39898b3b3515310))).map Grid.toRows)
private def box21995_15_gram449_run0 : Option (Grid 12) := box21995_15_gram449_run0Rows.map Grid.ofRows
private theorem box21995_15_gram449_run0_eq : (box21995_15_gram447_right.bind (run row21995Orientation.signs 5 0xb031b39898b3b3515310)) = box21995_15_gram449_run0 := by decide +kernel

private theorem box21995_15_gram449_run : box21995_15_gram447_right.bind (run row21995Orientation.signs 5 0xb031b39898b3b3515310) = box21995_15_gram449_run0 :=
  box21995_15_gram449_run0_eq

def box21995_15_gram449 : Tree 12 := .close 5 0xb031b39898b3b3515310
private theorem box21995_15_gram449_checked : box21995_15_gram449.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram447_right = true :=
  Tree.checkToFrom_close_eq box21995_15_gram449_run (by decide +kernel)

def box21995_15_gram447 : Tree 12 := .split 0 0x0 0 5 (193583128298724) box21995_15_gram448 box21995_15_gram449
private theorem box21995_15_gram447_checked : box21995_15_gram447.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram446_left = true :=
  Tree.checkToFrom_split_eq box21995_15_gram447_run box21995_15_gram447_left_eq box21995_15_gram447_right_eq box21995_15_gram448_checked box21995_15_gram449_checked

private def box21995_15_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram446_right.bind (run row21995Orientation.signs 1 0xb031))).map Grid.toRows)
private def box21995_15_gram450_run0 : Option (Grid 12) := box21995_15_gram450_run0Rows.map Grid.ofRows
private theorem box21995_15_gram450_run0_eq : (box21995_15_gram446_right.bind (run row21995Orientation.signs 1 0xb031)) = box21995_15_gram450_run0 := by decide +kernel

private theorem box21995_15_gram450_run : box21995_15_gram446_right.bind (run row21995Orientation.signs 1 0xb031) = box21995_15_gram450_run0 :=
  box21995_15_gram450_run0_eq

def box21995_15_gram450 : Tree 12 := .close 1 0xb031
private theorem box21995_15_gram450_checked : box21995_15_gram450.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram446_right = true :=
  Tree.checkToFrom_close_eq box21995_15_gram450_run (by decide +kernel)

def box21995_15_gram446 : Tree 12 := .split 0 0x0 1 11 (147394555198935) box21995_15_gram447 box21995_15_gram450
private theorem box21995_15_gram446_checked : box21995_15_gram446.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram445_left = true :=
  Tree.checkToFrom_split_eq box21995_15_gram446_run box21995_15_gram446_left_eq box21995_15_gram446_right_eq box21995_15_gram447_checked box21995_15_gram450_checked

private def box21995_15_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram445_right.bind (run row21995Orientation.signs 7 0xb031b39898b3b39898b3b3515310))).map Grid.toRows)
private def box21995_15_gram451_run0 : Option (Grid 12) := box21995_15_gram451_run0Rows.map Grid.ofRows
private theorem box21995_15_gram451_run0_eq : (box21995_15_gram445_right.bind (run row21995Orientation.signs 7 0xb031b39898b3b39898b3b3515310)) = box21995_15_gram451_run0 := by decide +kernel

private theorem box21995_15_gram451_run : box21995_15_gram445_right.bind (run row21995Orientation.signs 7 0xb031b39898b3b39898b3b3515310) = box21995_15_gram451_run0 :=
  box21995_15_gram451_run0_eq

def box21995_15_gram451 : Tree 12 := .close 7 0xb031b39898b3b39898b3b3515310
private theorem box21995_15_gram451_checked : box21995_15_gram451.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram445_right = true :=
  Tree.checkToFrom_close_eq box21995_15_gram451_run (by decide +kernel)

def box21995_15_gram445 : Tree 12 := .split 2 0xb39898b1 0 5 (198955038082296) box21995_15_gram446 box21995_15_gram451
theorem box21995_15_gram445_checked : box21995_15_gram445.checkToFrom row21995Orientation.signs (fun _ => false) box21995_15_gram389_right = true :=
  Tree.checkToFrom_split_eq box21995_15_gram445_run box21995_15_gram445_left_eq box21995_15_gram445_right_eq box21995_15_gram446_checked box21995_15_gram451_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
