module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

/-! # Gram checks for row 17503 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_12_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram471_left.bind (run row17503Orientation.signs 4 0xa387a87187a18731))).map Grid.toRows)
private def box17503_12_gram472_run0 : Option (Grid 11) := box17503_12_gram472_run0Rows.map Grid.ofRows
private theorem box17503_12_gram472_run0_eq : (box17503_12_gram471_left.bind (run row17503Orientation.signs 4 0xa387a87187a18731)) = box17503_12_gram472_run0 := by decide +kernel

private theorem box17503_12_gram472_run : box17503_12_gram471_left.bind (run row17503Orientation.signs 4 0xa387a87187a18731) = box17503_12_gram472_run0 :=
  box17503_12_gram472_run0_eq

private def box17503_12_gram472_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram472_run0 0 0 1 10 (50680265935300) false).map Grid.toRows)
private def box17503_12_gram472_left : Option (Grid 11) := box17503_12_gram472_leftRows.map Grid.ofRows
private theorem box17503_12_gram472_left_eq : splitChild? row17503Orientation.signs box17503_12_gram472_run0 0 0 1 10 (50680265935300) false = box17503_12_gram472_left := by decide +kernel

private def box17503_12_gram472_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram472_run0 0 0 1 10 (50680265935300) true).map Grid.toRows)
private def box17503_12_gram472_right : Option (Grid 11) := box17503_12_gram472_rightRows.map Grid.ofRows
private theorem box17503_12_gram472_right_eq : splitChild? row17503Orientation.signs box17503_12_gram472_run0 0 0 1 10 (50680265935300) true = box17503_12_gram472_right := by decide +kernel

private def box17503_12_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram472_left.bind (run row17503Orientation.signs 5 0x81a787a3a87387a1a871))).map Grid.toRows)
private def box17503_12_gram473_run0 : Option (Grid 11) := box17503_12_gram473_run0Rows.map Grid.ofRows
private theorem box17503_12_gram473_run0_eq : (box17503_12_gram472_left.bind (run row17503Orientation.signs 5 0x81a787a3a87387a1a871)) = box17503_12_gram473_run0 := by decide +kernel

private theorem box17503_12_gram473_run : box17503_12_gram472_left.bind (run row17503Orientation.signs 5 0x81a787a3a87387a1a871) = box17503_12_gram473_run0 :=
  box17503_12_gram473_run0_eq

def box17503_12_gram473 : Tree 11 := .close 5 0x81a787a3a87387a1a871
private theorem box17503_12_gram473_checked : box17503_12_gram473.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram472_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram473_run (by decide +kernel)

private theorem box17503_12_gram474_run : box17503_12_gram472_right.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram472_right :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram472_right

private def box17503_12_gram474_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram472_right 0 0 1 8 (55018027423748) false).map Grid.toRows)
private def box17503_12_gram474_left : Option (Grid 11) := box17503_12_gram474_leftRows.map Grid.ofRows
private theorem box17503_12_gram474_left_eq : splitChild? row17503Orientation.signs box17503_12_gram472_right 0 0 1 8 (55018027423748) false = box17503_12_gram474_left := by decide +kernel

private def box17503_12_gram474_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram472_right 0 0 1 8 (55018027423748) true).map Grid.toRows)
private def box17503_12_gram474_right : Option (Grid 11) := box17503_12_gram474_rightRows.map Grid.ofRows
private theorem box17503_12_gram474_right_eq : splitChild? row17503Orientation.signs box17503_12_gram472_right 0 0 1 8 (55018027423748) true = box17503_12_gram474_right := by decide +kernel

private def box17503_12_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram474_left.bind (run row17503Orientation.signs 7 0xa073a320a0817081a04140314381))).map Grid.toRows)
private def box17503_12_gram475_run0 : Option (Grid 11) := box17503_12_gram475_run0Rows.map Grid.ofRows
private theorem box17503_12_gram475_run0_eq : (box17503_12_gram474_left.bind (run row17503Orientation.signs 7 0xa073a320a0817081a04140314381)) = box17503_12_gram475_run0 := by decide +kernel

private theorem box17503_12_gram475_run : box17503_12_gram474_left.bind (run row17503Orientation.signs 7 0xa073a320a0817081a04140314381) = box17503_12_gram475_run0 :=
  box17503_12_gram475_run0_eq

def box17503_12_gram475 : Tree 11 := .close 7 0xa073a320a0817081a04140314381
private theorem box17503_12_gram475_checked : box17503_12_gram475.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram474_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram475_run (by decide +kernel)

private def box17503_12_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram474_right.bind (run row17503Orientation.signs 8 0x81a787a3a873a381a87387a1a381a871))).map Grid.toRows)
private def box17503_12_gram476_run0 : Option (Grid 11) := box17503_12_gram476_run0Rows.map Grid.ofRows
private theorem box17503_12_gram476_run0_eq : (box17503_12_gram474_right.bind (run row17503Orientation.signs 8 0x81a787a3a873a381a87387a1a381a871)) = box17503_12_gram476_run0 := by decide +kernel

private theorem box17503_12_gram476_run : box17503_12_gram474_right.bind (run row17503Orientation.signs 8 0x81a787a3a873a381a87387a1a381a871) = box17503_12_gram476_run0 :=
  box17503_12_gram476_run0_eq

def box17503_12_gram476 : Tree 11 := .close 8 0x81a787a3a873a381a87387a1a381a871
private theorem box17503_12_gram476_checked : box17503_12_gram476.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram474_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram476_run (by decide +kernel)

def box17503_12_gram474 : Tree 11 := .split 0 0x0 1 8 (55018027423748) box17503_12_gram475 box17503_12_gram476
private theorem box17503_12_gram474_checked : box17503_12_gram474.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram472_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram474_run box17503_12_gram474_left_eq box17503_12_gram474_right_eq box17503_12_gram475_checked box17503_12_gram476_checked

def box17503_12_gram472 : Tree 11 := .split 4 0xa387a87187a18731 1 10 (50680265935300) box17503_12_gram473 box17503_12_gram474
theorem box17503_12_gram472_checked : box17503_12_gram472.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram471_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram472_run box17503_12_gram472_left_eq box17503_12_gram472_right_eq box17503_12_gram473_checked box17503_12_gram474_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
