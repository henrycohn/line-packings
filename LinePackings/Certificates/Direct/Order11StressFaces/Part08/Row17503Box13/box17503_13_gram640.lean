module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

/-! # Gram checks for row 17503 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_13_gram640_run : box17503_13_gram639_left.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram639_left :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram639_left

private def box17503_13_gram640_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram639_left 0 0 8 10 (-26946558760065) false).map Grid.toRows)
private def box17503_13_gram640_left : Option (Grid 11) := box17503_13_gram640_leftRows.map Grid.ofRows
private theorem box17503_13_gram640_left_eq : splitChild? row17503Orientation.signs box17503_13_gram639_left 0 0 8 10 (-26946558760065) false = box17503_13_gram640_left := by decide +kernel

private def box17503_13_gram640_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram639_left 0 0 8 10 (-26946558760065) true).map Grid.toRows)
private def box17503_13_gram640_right : Option (Grid 11) := box17503_13_gram640_rightRows.map Grid.ofRows
private theorem box17503_13_gram640_right_eq : splitChild? row17503Orientation.signs box17503_13_gram639_left 0 0 8 10 (-26946558760065) true = box17503_13_gram640_right := by decide +kernel

private theorem box17503_13_gram641_run : box17503_13_gram640_left.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram640_left :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram640_left

private def box17503_13_gram641_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram640_left 0 0 1 10 (76457783358413) false).map Grid.toRows)
private def box17503_13_gram641_left : Option (Grid 11) := box17503_13_gram641_leftRows.map Grid.ofRows
private theorem box17503_13_gram641_left_eq : splitChild? row17503Orientation.signs box17503_13_gram640_left 0 0 1 10 (76457783358413) false = box17503_13_gram641_left := by decide +kernel

private def box17503_13_gram641_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram640_left 0 0 1 10 (76457783358413) true).map Grid.toRows)
private def box17503_13_gram641_right : Option (Grid 11) := box17503_13_gram641_rightRows.map Grid.ofRows
private theorem box17503_13_gram641_right_eq : splitChild? row17503Orientation.signs box17503_13_gram640_left 0 0 1 10 (76457783358413) true = box17503_13_gram641_right := by decide +kernel

private def box17503_13_gram642_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram641_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_13_gram642_run0 : Option (Grid 11) := box17503_13_gram642_run0Rows.map Grid.ofRows
private theorem box17503_13_gram642_run0_eq : (box17503_13_gram641_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_13_gram642_run0 := by decide +kernel

private theorem box17503_13_gram642_run : box17503_13_gram641_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_13_gram642_run0 :=
  box17503_13_gram642_run0_eq

def box17503_13_gram642 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_13_gram642_checked : box17503_13_gram642.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram641_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram642_run (by decide +kernel)

private theorem box17503_13_gram643_run : box17503_13_gram641_right.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram641_right :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram641_right

private def box17503_13_gram643_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram641_right 0 0 1 8 (128102879811978) false).map Grid.toRows)
private def box17503_13_gram643_left : Option (Grid 11) := box17503_13_gram643_leftRows.map Grid.ofRows
private theorem box17503_13_gram643_left_eq : splitChild? row17503Orientation.signs box17503_13_gram641_right 0 0 1 8 (128102879811978) false = box17503_13_gram643_left := by decide +kernel

private def box17503_13_gram643_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram641_right 0 0 1 8 (128102879811978) true).map Grid.toRows)
private def box17503_13_gram643_right : Option (Grid 11) := box17503_13_gram643_rightRows.map Grid.ofRows
private theorem box17503_13_gram643_right_eq : splitChild? row17503Orientation.signs box17503_13_gram641_right 0 0 1 8 (128102879811978) true = box17503_13_gram643_right := by decide +kernel

private def box17503_13_gram644_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram643_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_13_gram644_run0 : Option (Grid 11) := box17503_13_gram644_run0Rows.map Grid.ofRows
private theorem box17503_13_gram644_run0_eq : (box17503_13_gram643_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_13_gram644_run0 := by decide +kernel

private theorem box17503_13_gram644_run : box17503_13_gram643_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_13_gram644_run0 :=
  box17503_13_gram644_run0_eq

def box17503_13_gram644 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_13_gram644_checked : box17503_13_gram644.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram643_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram644_run (by decide +kernel)

private def box17503_13_gram645_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram643_right.bind (run row17503Orientation.signs 4 0x817387a187a3a381))).map Grid.toRows)
private def box17503_13_gram645_run0 : Option (Grid 11) := box17503_13_gram645_run0Rows.map Grid.ofRows
private theorem box17503_13_gram645_run0_eq : (box17503_13_gram643_right.bind (run row17503Orientation.signs 4 0x817387a187a3a381)) = box17503_13_gram645_run0 := by decide +kernel

private theorem box17503_13_gram645_run : box17503_13_gram643_right.bind (run row17503Orientation.signs 4 0x817387a187a3a381) = box17503_13_gram645_run0 :=
  box17503_13_gram645_run0_eq

def box17503_13_gram645 : Tree 11 := .close 4 0x817387a187a3a381
private theorem box17503_13_gram645_checked : box17503_13_gram645.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram643_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram645_run (by decide +kernel)

def box17503_13_gram643 : Tree 11 := .split 0 0x0 1 8 (128102879811978) box17503_13_gram644 box17503_13_gram645
private theorem box17503_13_gram643_checked : box17503_13_gram643.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram641_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram643_run box17503_13_gram643_left_eq box17503_13_gram643_right_eq box17503_13_gram644_checked box17503_13_gram645_checked

def box17503_13_gram641 : Tree 11 := .split 0 0x0 1 10 (76457783358413) box17503_13_gram642 box17503_13_gram643
private theorem box17503_13_gram641_checked : box17503_13_gram641.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram640_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram641_run box17503_13_gram641_left_eq box17503_13_gram641_right_eq box17503_13_gram642_checked box17503_13_gram643_checked

private def box17503_13_gram646_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram640_right.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_13_gram646_run0 : Option (Grid 11) := box17503_13_gram646_run0Rows.map Grid.ofRows
private theorem box17503_13_gram646_run0_eq : (box17503_13_gram640_right.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_13_gram646_run0 := by decide +kernel

private theorem box17503_13_gram646_run : box17503_13_gram640_right.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_13_gram646_run0 :=
  box17503_13_gram646_run0_eq

def box17503_13_gram646 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_13_gram646_checked : box17503_13_gram646.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram640_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram646_run (by decide +kernel)

def box17503_13_gram640 : Tree 11 := .split 0 0x0 8 10 (-26946558760065) box17503_13_gram641 box17503_13_gram646
theorem box17503_13_gram640_checked : box17503_13_gram640.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram639_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram640_run box17503_13_gram640_left_eq box17503_13_gram640_right_eq box17503_13_gram641_checked box17503_13_gram646_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
