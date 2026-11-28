module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

/-! # Gram checks for row 17503 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_11_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram453_left.bind (run row17503Orientation.signs 3 0xa38787a18731))).map Grid.toRows)
private def box17503_11_gram454_run0 : Option (Grid 11) := box17503_11_gram454_run0Rows.map Grid.ofRows
private theorem box17503_11_gram454_run0_eq : (box17503_11_gram453_left.bind (run row17503Orientation.signs 3 0xa38787a18731)) = box17503_11_gram454_run0 := by decide +kernel

private theorem box17503_11_gram454_run : box17503_11_gram453_left.bind (run row17503Orientation.signs 3 0xa38787a18731) = box17503_11_gram454_run0 :=
  box17503_11_gram454_run0_eq

private def box17503_11_gram454_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram454_run0 0 0 1 10 (49660330265026) false).map Grid.toRows)
private def box17503_11_gram454_left : Option (Grid 11) := box17503_11_gram454_leftRows.map Grid.ofRows
private theorem box17503_11_gram454_left_eq : splitChild? row17503Orientation.signs box17503_11_gram454_run0 0 0 1 10 (49660330265026) false = box17503_11_gram454_left := by decide +kernel

private def box17503_11_gram454_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram454_run0 0 0 1 10 (49660330265026) true).map Grid.toRows)
private def box17503_11_gram454_right : Option (Grid 11) := box17503_11_gram454_rightRows.map Grid.ofRows
private theorem box17503_11_gram454_right_eq : splitChild? row17503Orientation.signs box17503_11_gram454_run0 0 0 1 10 (49660330265026) true = box17503_11_gram454_right := by decide +kernel

private def box17503_11_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram454_left.bind (run row17503Orientation.signs 6 0x81a787a3a87387a1a871a371))).map Grid.toRows)
private def box17503_11_gram455_run0 : Option (Grid 11) := box17503_11_gram455_run0Rows.map Grid.ofRows
private theorem box17503_11_gram455_run0_eq : (box17503_11_gram454_left.bind (run row17503Orientation.signs 6 0x81a787a3a87387a1a871a371)) = box17503_11_gram455_run0 := by decide +kernel

private theorem box17503_11_gram455_run : box17503_11_gram454_left.bind (run row17503Orientation.signs 6 0x81a787a3a87387a1a871a371) = box17503_11_gram455_run0 :=
  box17503_11_gram455_run0_eq

def box17503_11_gram455 : Tree 11 := .close 6 0x81a787a3a87387a1a871a371
private theorem box17503_11_gram455_checked : box17503_11_gram455.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram454_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram455_run (by decide +kernel)

private def box17503_11_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram454_right.bind (run row17503Orientation.signs 2 0xa387a871))).map Grid.toRows)
private def box17503_11_gram456_run0 : Option (Grid 11) := box17503_11_gram456_run0Rows.map Grid.ofRows
private theorem box17503_11_gram456_run0_eq : (box17503_11_gram454_right.bind (run row17503Orientation.signs 2 0xa387a871)) = box17503_11_gram456_run0 := by decide +kernel

private theorem box17503_11_gram456_run : box17503_11_gram454_right.bind (run row17503Orientation.signs 2 0xa387a871) = box17503_11_gram456_run0 :=
  box17503_11_gram456_run0_eq

private def box17503_11_gram456_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram456_run0 0 0 1 8 (54068895662763) false).map Grid.toRows)
private def box17503_11_gram456_left : Option (Grid 11) := box17503_11_gram456_leftRows.map Grid.ofRows
private theorem box17503_11_gram456_left_eq : splitChild? row17503Orientation.signs box17503_11_gram456_run0 0 0 1 8 (54068895662763) false = box17503_11_gram456_left := by decide +kernel

private def box17503_11_gram456_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram456_run0 0 0 1 8 (54068895662763) true).map Grid.toRows)
private def box17503_11_gram456_right : Option (Grid 11) := box17503_11_gram456_rightRows.map Grid.ofRows
private theorem box17503_11_gram456_right_eq : splitChild? row17503Orientation.signs box17503_11_gram456_run0 0 0 1 8 (54068895662763) true = box17503_11_gram456_right := by decide +kernel

private def box17503_11_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram456_left.bind (run row17503Orientation.signs 7 0xa073a320a0817081a04140314381))).map Grid.toRows)
private def box17503_11_gram457_run0 : Option (Grid 11) := box17503_11_gram457_run0Rows.map Grid.ofRows
private theorem box17503_11_gram457_run0_eq : (box17503_11_gram456_left.bind (run row17503Orientation.signs 7 0xa073a320a0817081a04140314381)) = box17503_11_gram457_run0 := by decide +kernel

private theorem box17503_11_gram457_run : box17503_11_gram456_left.bind (run row17503Orientation.signs 7 0xa073a320a0817081a04140314381) = box17503_11_gram457_run0 :=
  box17503_11_gram457_run0_eq

def box17503_11_gram457 : Tree 11 := .close 7 0xa073a320a0817081a04140314381
private theorem box17503_11_gram457_checked : box17503_11_gram457.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram456_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram457_run (by decide +kernel)

private def box17503_11_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram456_right.bind (run row17503Orientation.signs 6 0x81a787a3a87387a1a381a871))).map Grid.toRows)
private def box17503_11_gram458_run0 : Option (Grid 11) := box17503_11_gram458_run0Rows.map Grid.ofRows
private theorem box17503_11_gram458_run0_eq : (box17503_11_gram456_right.bind (run row17503Orientation.signs 6 0x81a787a3a87387a1a381a871)) = box17503_11_gram458_run0 := by decide +kernel

private theorem box17503_11_gram458_run : box17503_11_gram456_right.bind (run row17503Orientation.signs 6 0x81a787a3a87387a1a381a871) = box17503_11_gram458_run0 :=
  box17503_11_gram458_run0_eq

def box17503_11_gram458 : Tree 11 := .close 6 0x81a787a3a87387a1a381a871
private theorem box17503_11_gram458_checked : box17503_11_gram458.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram456_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram458_run (by decide +kernel)

def box17503_11_gram456 : Tree 11 := .split 2 0xa387a871 1 8 (54068895662763) box17503_11_gram457 box17503_11_gram458
private theorem box17503_11_gram456_checked : box17503_11_gram456.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram454_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram456_run box17503_11_gram456_left_eq box17503_11_gram456_right_eq box17503_11_gram457_checked box17503_11_gram458_checked

def box17503_11_gram454 : Tree 11 := .split 3 0xa38787a18731 1 10 (49660330265026) box17503_11_gram455 box17503_11_gram456
theorem box17503_11_gram454_checked : box17503_11_gram454.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram453_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram454_run box17503_11_gram454_left_eq box17503_11_gram454_right_eq box17503_11_gram455_checked box17503_11_gram456_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
