module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

/-! # Gram checks for row 17503 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_15_gram556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram555_left.bind (run row17503Orientation.signs 3 0xa38787a18731))).map Grid.toRows)
private def box17503_15_gram556_run0 : Option (Grid 11) := box17503_15_gram556_run0Rows.map Grid.ofRows
private theorem box17503_15_gram556_run0_eq : (box17503_15_gram555_left.bind (run row17503Orientation.signs 3 0xa38787a18731)) = box17503_15_gram556_run0 := by decide +kernel

private theorem box17503_15_gram556_run : box17503_15_gram555_left.bind (run row17503Orientation.signs 3 0xa38787a18731) = box17503_15_gram556_run0 :=
  box17503_15_gram556_run0_eq

private def box17503_15_gram556_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram556_run0 0 0 1 10 (53751889668118) false).map Grid.toRows)
private def box17503_15_gram556_left : Option (Grid 11) := box17503_15_gram556_leftRows.map Grid.ofRows
private theorem box17503_15_gram556_left_eq : splitChild? row17503Orientation.signs box17503_15_gram556_run0 0 0 1 10 (53751889668118) false = box17503_15_gram556_left := by decide +kernel

private def box17503_15_gram556_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram556_run0 0 0 1 10 (53751889668118) true).map Grid.toRows)
private def box17503_15_gram556_right : Option (Grid 11) := box17503_15_gram556_rightRows.map Grid.ofRows
private theorem box17503_15_gram556_right_eq : splitChild? row17503Orientation.signs box17503_15_gram556_run0 0 0 1 10 (53751889668118) true = box17503_15_gram556_right := by decide +kernel

private def box17503_15_gram557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram556_left.bind (run row17503Orientation.signs 8 0x80418431803181a787a3a87387a1a871a387a87387a1a871))).map Grid.toRows)
private def box17503_15_gram557_run0 : Option (Grid 11) := box17503_15_gram557_run0Rows.map Grid.ofRows
private theorem box17503_15_gram557_run0_eq : (box17503_15_gram556_left.bind (run row17503Orientation.signs 8 0x80418431803181a787a3a87387a1a871a387a87387a1a871)) = box17503_15_gram557_run0 := by decide +kernel

private def box17503_15_gram557_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram557_run0.bind (run row17503Orientation.signs 4 0x80418431803181a7))).map Grid.toRows)
private def box17503_15_gram557_run8 : Option (Grid 11) := box17503_15_gram557_run8Rows.map Grid.ofRows
private theorem box17503_15_gram557_run8_eq : (box17503_15_gram557_run0.bind (run row17503Orientation.signs 4 0x80418431803181a7)) = box17503_15_gram557_run8 := by decide +kernel

private theorem box17503_15_gram557_run : box17503_15_gram556_left.bind (run row17503Orientation.signs 12 0x80418431803181a787a3a87387a1a871a387a87387a1a871) = box17503_15_gram557_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x80418431803181a787a3a87387a1a871a387a87387a1a871 box17503_15_gram557_run0_eq (box17503_15_gram557_run8_eq)

def box17503_15_gram557 : Tree 11 := .close 12 0x80418431803181a787a3a87387a1a871a387a87387a1a871
private theorem box17503_15_gram557_checked : box17503_15_gram557.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram556_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram557_run (by decide +kernel)

private theorem box17503_15_gram558_run : box17503_15_gram556_right.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram556_right :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram556_right

private def box17503_15_gram558_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram556_right 0 0 8 10 (-53751889668118) false).map Grid.toRows)
private def box17503_15_gram558_left : Option (Grid 11) := box17503_15_gram558_leftRows.map Grid.ofRows
private theorem box17503_15_gram558_left_eq : splitChild? row17503Orientation.signs box17503_15_gram556_right 0 0 8 10 (-53751889668118) false = box17503_15_gram558_left := by decide +kernel

private def box17503_15_gram558_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram556_right 0 0 8 10 (-53751889668118) true).map Grid.toRows)
private def box17503_15_gram558_right : Option (Grid 11) := box17503_15_gram558_rightRows.map Grid.ofRows
private theorem box17503_15_gram558_right_eq : splitChild? row17503Orientation.signs box17503_15_gram556_right 0 0 8 10 (-53751889668118) true = box17503_15_gram558_right := by decide +kernel

private def box17503_15_gram559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram558_left.bind (run row17503Orientation.signs 7 0x312021a8a28582a181a7a87187a1))).map Grid.toRows)
private def box17503_15_gram559_run0 : Option (Grid 11) := box17503_15_gram559_run0Rows.map Grid.ofRows
private theorem box17503_15_gram559_run0_eq : (box17503_15_gram558_left.bind (run row17503Orientation.signs 7 0x312021a8a28582a181a7a87187a1)) = box17503_15_gram559_run0 := by decide +kernel

private theorem box17503_15_gram559_run : box17503_15_gram558_left.bind (run row17503Orientation.signs 7 0x312021a8a28582a181a7a87187a1) = box17503_15_gram559_run0 :=
  box17503_15_gram559_run0_eq

def box17503_15_gram559 : Tree 11 := .close 7 0x312021a8a28582a181a7a87187a1
private theorem box17503_15_gram559_checked : box17503_15_gram559.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram558_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram559_run (by decide +kernel)

private def box17503_15_gram560_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram558_right.bind (run row17503Orientation.signs 6 0x708187a3a38787a3a38787a1))).map Grid.toRows)
private def box17503_15_gram560_run0 : Option (Grid 11) := box17503_15_gram560_run0Rows.map Grid.ofRows
private theorem box17503_15_gram560_run0_eq : (box17503_15_gram558_right.bind (run row17503Orientation.signs 6 0x708187a3a38787a3a38787a1)) = box17503_15_gram560_run0 := by decide +kernel

private theorem box17503_15_gram560_run : box17503_15_gram558_right.bind (run row17503Orientation.signs 6 0x708187a3a38787a3a38787a1) = box17503_15_gram560_run0 :=
  box17503_15_gram560_run0_eq

private def box17503_15_gram560_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram560_run0 0 0 1 8 (57881936604164) false).map Grid.toRows)
private def box17503_15_gram560_left : Option (Grid 11) := box17503_15_gram560_leftRows.map Grid.ofRows
private theorem box17503_15_gram560_left_eq : splitChild? row17503Orientation.signs box17503_15_gram560_run0 0 0 1 8 (57881936604164) false = box17503_15_gram560_left := by decide +kernel

private def box17503_15_gram560_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram560_run0 0 0 1 8 (57881936604164) true).map Grid.toRows)
private def box17503_15_gram560_right : Option (Grid 11) := box17503_15_gram560_rightRows.map Grid.ofRows
private theorem box17503_15_gram560_right_eq : splitChild? row17503Orientation.signs box17503_15_gram560_run0 0 0 1 8 (57881936604164) true = box17503_15_gram560_right := by decide +kernel

private def box17503_15_gram561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram560_left.bind (run row17503Orientation.signs 4 0xa073a320a081a071))).map Grid.toRows)
private def box17503_15_gram561_run0 : Option (Grid 11) := box17503_15_gram561_run0Rows.map Grid.ofRows
private theorem box17503_15_gram561_run0_eq : (box17503_15_gram560_left.bind (run row17503Orientation.signs 4 0xa073a320a081a071)) = box17503_15_gram561_run0 := by decide +kernel

private theorem box17503_15_gram561_run : box17503_15_gram560_left.bind (run row17503Orientation.signs 4 0xa073a320a081a071) = box17503_15_gram561_run0 :=
  box17503_15_gram561_run0_eq

def box17503_15_gram561 : Tree 11 := .close 4 0xa073a320a081a071
private theorem box17503_15_gram561_checked : box17503_15_gram561.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram560_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram561_run (by decide +kernel)

private def box17503_15_gram562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram560_right.bind (run row17503Orientation.signs 8 0xa073a381a08181a7a38787a3a871a38787a387a1a381a871))).map Grid.toRows)
private def box17503_15_gram562_run0 : Option (Grid 11) := box17503_15_gram562_run0Rows.map Grid.ofRows
private theorem box17503_15_gram562_run0_eq : (box17503_15_gram560_right.bind (run row17503Orientation.signs 8 0xa073a381a08181a7a38787a3a871a38787a387a1a381a871)) = box17503_15_gram562_run0 := by decide +kernel

private def box17503_15_gram562_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram562_run0.bind (run row17503Orientation.signs 4 0xa073a381a08181a7))).map Grid.toRows)
private def box17503_15_gram562_run8 : Option (Grid 11) := box17503_15_gram562_run8Rows.map Grid.ofRows
private theorem box17503_15_gram562_run8_eq : (box17503_15_gram562_run0.bind (run row17503Orientation.signs 4 0xa073a381a08181a7)) = box17503_15_gram562_run8 := by decide +kernel

private theorem box17503_15_gram562_run : box17503_15_gram560_right.bind (run row17503Orientation.signs 12 0xa073a381a08181a7a38787a3a871a38787a387a1a381a871) = box17503_15_gram562_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa073a381a08181a7a38787a3a871a38787a387a1a381a871 box17503_15_gram562_run0_eq (box17503_15_gram562_run8_eq)

def box17503_15_gram562 : Tree 11 := .close 12 0xa073a381a08181a7a38787a3a871a38787a387a1a381a871
private theorem box17503_15_gram562_checked : box17503_15_gram562.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram560_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram562_run (by decide +kernel)

def box17503_15_gram560 : Tree 11 := .split 6 0x708187a3a38787a3a38787a1 1 8 (57881936604164) box17503_15_gram561 box17503_15_gram562
private theorem box17503_15_gram560_checked : box17503_15_gram560.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram558_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram560_run box17503_15_gram560_left_eq box17503_15_gram560_right_eq box17503_15_gram561_checked box17503_15_gram562_checked

def box17503_15_gram558 : Tree 11 := .split 0 0x0 8 10 (-53751889668118) box17503_15_gram559 box17503_15_gram560
private theorem box17503_15_gram558_checked : box17503_15_gram558.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram556_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram558_run box17503_15_gram558_left_eq box17503_15_gram558_right_eq box17503_15_gram559_checked box17503_15_gram560_checked

def box17503_15_gram556 : Tree 11 := .split 3 0xa38787a18731 1 10 (53751889668118) box17503_15_gram557 box17503_15_gram558
theorem box17503_15_gram556_checked : box17503_15_gram556.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram555_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram556_run box17503_15_gram556_left_eq box17503_15_gram556_right_eq box17503_15_gram557_checked box17503_15_gram558_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
