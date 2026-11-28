module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box15.Bounds

/-! # Gram checks for row 21998 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21998_15_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_15_gram129_left.bind (run row21998Orientation.signs 32 0x215353212190321092832153532121903210928321535321219032109283215353212190321092832153532121903210928321535321219032109283219091303210218592839083325185318521918021808130))).map Grid.toRows)
private def box21998_15_gram130_run0 : Option (Grid 12) := box21998_15_gram130_run0Rows.map Grid.ofRows
private theorem box21998_15_gram130_run0_eq : (box21998_15_gram129_left.bind (run row21998Orientation.signs 32 0x215353212190321092832153532121903210928321535321219032109283215353212190321092832153532121903210928321535321219032109283219091303210218592839083325185318521918021808130)) = box21998_15_gram130_run0 := by decide +kernel

private def box21998_15_gram130_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_15_gram130_run0.bind (run row21998Orientation.signs 10 0x2153532121903210928321535321219032109283))).map Grid.toRows)
private def box21998_15_gram130_run32 : Option (Grid 12) := box21998_15_gram130_run32Rows.map Grid.ofRows
private theorem box21998_15_gram130_run32_eq : (box21998_15_gram130_run0.bind (run row21998Orientation.signs 10 0x2153532121903210928321535321219032109283)) = box21998_15_gram130_run32 := by decide +kernel

private theorem box21998_15_gram130_run : box21998_15_gram129_left.bind (run row21998Orientation.signs 42 0x215353212190321092832153532121903210928321535321219032109283215353212190321092832153532121903210928321535321219032109283219091303210218592839083325185318521918021808130) = box21998_15_gram130_run32 :=
  run_from_eq row21998Orientation.signs 32 10 0x215353212190321092832153532121903210928321535321219032109283215353212190321092832153532121903210928321535321219032109283219091303210218592839083325185318521918021808130 box21998_15_gram130_run0_eq (box21998_15_gram130_run32_eq)

private def box21998_15_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_15_gram130_run32 0 0 2 8 (137693495172110) false).map Grid.toRows)
private def box21998_15_gram130_left : Option (Grid 12) := box21998_15_gram130_leftRows.map Grid.ofRows
private theorem box21998_15_gram130_left_eq : splitChild? row21998Orientation.signs box21998_15_gram130_run32 0 0 2 8 (137693495172110) false = box21998_15_gram130_left := by decide +kernel

private def box21998_15_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_15_gram130_run32 0 0 2 8 (137693495172110) true).map Grid.toRows)
private def box21998_15_gram130_right : Option (Grid 12) := box21998_15_gram130_rightRows.map Grid.ofRows
private theorem box21998_15_gram130_right_eq : splitChild? row21998Orientation.signs box21998_15_gram130_run32 0 0 2 8 (137693495172110) true = box21998_15_gram130_right := by decide +kernel

private theorem box21998_15_gram131_run : box21998_15_gram130_left.bind (run row21998Orientation.signs 0 0x0) = box21998_15_gram130_left :=
  run_from_zero row21998Orientation.signs 0 box21998_15_gram130_left

private def box21998_15_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_15_gram130_left 0 0 0 8 (176709175010836) false).map Grid.toRows)
private def box21998_15_gram131_left : Option (Grid 12) := box21998_15_gram131_leftRows.map Grid.ofRows
private theorem box21998_15_gram131_left_eq : splitChild? row21998Orientation.signs box21998_15_gram130_left 0 0 0 8 (176709175010836) false = box21998_15_gram131_left := by decide +kernel

private def box21998_15_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_15_gram130_left 0 0 0 8 (176709175010836) true).map Grid.toRows)
private def box21998_15_gram131_right : Option (Grid 12) := box21998_15_gram131_rightRows.map Grid.ofRows
private theorem box21998_15_gram131_right_eq : splitChild? row21998Orientation.signs box21998_15_gram130_left 0 0 0 8 (176709175010836) true = box21998_15_gram131_right := by decide +kernel

private def box21998_15_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_15_gram131_left.bind (run row21998Orientation.signs 5 0x85318521218081308120))).map Grid.toRows)
private def box21998_15_gram132_run0 : Option (Grid 12) := box21998_15_gram132_run0Rows.map Grid.ofRows
private theorem box21998_15_gram132_run0_eq : (box21998_15_gram131_left.bind (run row21998Orientation.signs 5 0x85318521218081308120)) = box21998_15_gram132_run0 := by decide +kernel

private theorem box21998_15_gram132_run : box21998_15_gram131_left.bind (run row21998Orientation.signs 5 0x85318521218081308120) = box21998_15_gram132_run0 :=
  box21998_15_gram132_run0_eq

def box21998_15_gram132 : Tree 12 := .close 5 0x85318521218081308120
private theorem box21998_15_gram132_checked : box21998_15_gram132.checkToFrom row21998Orientation.signs (fun _ => false) box21998_15_gram131_left = true :=
  Tree.checkToFrom_close_eq box21998_15_gram132_run (by decide +kernel)

private def box21998_15_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_15_gram131_right.bind (run row21998Orientation.signs 11 0x83218120321021858531812021858531852121808130))).map Grid.toRows)
private def box21998_15_gram133_run0 : Option (Grid 12) := box21998_15_gram133_run0Rows.map Grid.ofRows
private theorem box21998_15_gram133_run0_eq : (box21998_15_gram131_right.bind (run row21998Orientation.signs 11 0x83218120321021858531812021858531852121808130)) = box21998_15_gram133_run0 := by decide +kernel

private theorem box21998_15_gram133_run : box21998_15_gram131_right.bind (run row21998Orientation.signs 11 0x83218120321021858531812021858531852121808130) = box21998_15_gram133_run0 :=
  box21998_15_gram133_run0_eq

def box21998_15_gram133 : Tree 12 := .close 11 0x83218120321021858531812021858531852121808130
private theorem box21998_15_gram133_checked : box21998_15_gram133.checkToFrom row21998Orientation.signs (fun _ => false) box21998_15_gram131_right = true :=
  Tree.checkToFrom_close_eq box21998_15_gram133_run (by decide +kernel)

def box21998_15_gram131 : Tree 12 := .split 0 0x0 0 8 (176709175010836) box21998_15_gram132 box21998_15_gram133
private theorem box21998_15_gram131_checked : box21998_15_gram131.checkToFrom row21998Orientation.signs (fun _ => false) box21998_15_gram130_left = true :=
  Tree.checkToFrom_split_eq box21998_15_gram131_run box21998_15_gram131_left_eq box21998_15_gram131_right_eq box21998_15_gram132_checked box21998_15_gram133_checked

private def box21998_15_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_15_gram130_right.bind (run row21998Orientation.signs 9 0x853253813281825132518531852121808120))).map Grid.toRows)
private def box21998_15_gram134_run0 : Option (Grid 12) := box21998_15_gram134_run0Rows.map Grid.ofRows
private theorem box21998_15_gram134_run0_eq : (box21998_15_gram130_right.bind (run row21998Orientation.signs 9 0x853253813281825132518531852121808120)) = box21998_15_gram134_run0 := by decide +kernel

private theorem box21998_15_gram134_run : box21998_15_gram130_right.bind (run row21998Orientation.signs 9 0x853253813281825132518531852121808120) = box21998_15_gram134_run0 :=
  box21998_15_gram134_run0_eq

def box21998_15_gram134 : Tree 12 := .close 9 0x853253813281825132518531852121808120
private theorem box21998_15_gram134_checked : box21998_15_gram134.checkToFrom row21998Orientation.signs (fun _ => false) box21998_15_gram130_right = true :=
  Tree.checkToFrom_close_eq box21998_15_gram134_run (by decide +kernel)

def box21998_15_gram130 : Tree 12 := .split 42 0x215353212190321092832153532121903210928321535321219032109283215353212190321092832153532121903210928321535321219032109283219091303210218592839083325185318521918021808130 2 8 (137693495172110) box21998_15_gram131 box21998_15_gram134
theorem box21998_15_gram130_checked : box21998_15_gram130.checkToFrom row21998Orientation.signs (fun _ => false) box21998_15_gram129_left = true :=
  Tree.checkToFrom_split_eq box21998_15_gram130_run box21998_15_gram130_left_eq box21998_15_gram130_right_eq box21998_15_gram131_checked box21998_15_gram134_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
