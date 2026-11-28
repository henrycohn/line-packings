module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box07.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box07.Bounds

/-! # Gram checks for row 17503 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_7_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram315_left.bind (run row17503Orientation.signs 1 0x8731))).map Grid.toRows)
private def box17503_7_gram316_run0 : Option (Grid 11) := box17503_7_gram316_run0Rows.map Grid.ofRows
private theorem box17503_7_gram316_run0_eq : (box17503_7_gram315_left.bind (run row17503Orientation.signs 1 0x8731)) = box17503_7_gram316_run0 := by decide +kernel

private theorem box17503_7_gram316_run : box17503_7_gram315_left.bind (run row17503Orientation.signs 1 0x8731) = box17503_7_gram316_run0 :=
  box17503_7_gram316_run0_eq

private def box17503_7_gram316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram316_run0 0 0 1 10 (45600282120599) false).map Grid.toRows)
private def box17503_7_gram316_left : Option (Grid 11) := box17503_7_gram316_leftRows.map Grid.ofRows
private theorem box17503_7_gram316_left_eq : splitChild? row17503Orientation.signs box17503_7_gram316_run0 0 0 1 10 (45600282120599) false = box17503_7_gram316_left := by decide +kernel

private def box17503_7_gram316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram316_run0 0 0 1 10 (45600282120599) true).map Grid.toRows)
private def box17503_7_gram316_right : Option (Grid 11) := box17503_7_gram316_rightRows.map Grid.ofRows
private theorem box17503_7_gram316_right_eq : splitChild? row17503Orientation.signs box17503_7_gram316_run0 0 0 1 10 (45600282120599) true = box17503_7_gram316_right := by decide +kernel

private def box17503_7_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram316_left.bind (run row17503Orientation.signs 4 0xa87387a1a871a371))).map Grid.toRows)
private def box17503_7_gram317_run0 : Option (Grid 11) := box17503_7_gram317_run0Rows.map Grid.ofRows
private theorem box17503_7_gram317_run0_eq : (box17503_7_gram316_left.bind (run row17503Orientation.signs 4 0xa87387a1a871a371)) = box17503_7_gram317_run0 := by decide +kernel

private theorem box17503_7_gram317_run : box17503_7_gram316_left.bind (run row17503Orientation.signs 4 0xa87387a1a871a371) = box17503_7_gram317_run0 :=
  box17503_7_gram317_run0_eq

def box17503_7_gram317 : Tree 11 := .close 4 0xa87387a1a871a371
private theorem box17503_7_gram317_checked : box17503_7_gram317.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram316_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram317_run (by decide +kernel)

private def box17503_7_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram316_right.bind (run row17503Orientation.signs 2 0xa38787a1))).map Grid.toRows)
private def box17503_7_gram318_run0 : Option (Grid 11) := box17503_7_gram318_run0Rows.map Grid.ofRows
private theorem box17503_7_gram318_run0_eq : (box17503_7_gram316_right.bind (run row17503Orientation.signs 2 0xa38787a1)) = box17503_7_gram318_run0 := by decide +kernel

private theorem box17503_7_gram318_run : box17503_7_gram316_right.bind (run row17503Orientation.signs 2 0xa38787a1) = box17503_7_gram318_run0 :=
  box17503_7_gram318_run0_eq

private def box17503_7_gram318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram318_run0 0 0 1 8 (50300022876450) false).map Grid.toRows)
private def box17503_7_gram318_left : Option (Grid 11) := box17503_7_gram318_leftRows.map Grid.ofRows
private theorem box17503_7_gram318_left_eq : splitChild? row17503Orientation.signs box17503_7_gram318_run0 0 0 1 8 (50300022876450) false = box17503_7_gram318_left := by decide +kernel

private def box17503_7_gram318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram318_run0 0 0 1 8 (50300022876450) true).map Grid.toRows)
private def box17503_7_gram318_right : Option (Grid 11) := box17503_7_gram318_rightRows.map Grid.ofRows
private theorem box17503_7_gram318_right_eq : splitChild? row17503Orientation.signs box17503_7_gram318_run0 0 0 1 8 (50300022876450) true = box17503_7_gram318_right := by decide +kernel

private def box17503_7_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram318_left.bind (run row17503Orientation.signs 8 0xa32032102197a387728591a487a3a9819781a081a87175a8a387a087918487a387a184a182a17081a871))).map Grid.toRows)
private def box17503_7_gram319_run0 : Option (Grid 11) := box17503_7_gram319_run0Rows.map Grid.ofRows
private theorem box17503_7_gram319_run0_eq : (box17503_7_gram318_left.bind (run row17503Orientation.signs 8 0xa32032102197a387728591a487a3a9819781a081a87175a8a387a087918487a387a184a182a17081a871)) = box17503_7_gram319_run0 := by decide +kernel

private def box17503_7_gram319_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram319_run0.bind (run row17503Orientation.signs 8 0xa32032102197a387728591a487a3a9819781a081a87175a8a387))).map Grid.toRows)
private def box17503_7_gram319_run8 : Option (Grid 11) := box17503_7_gram319_run8Rows.map Grid.ofRows
private theorem box17503_7_gram319_run8_eq : (box17503_7_gram319_run0.bind (run row17503Orientation.signs 8 0xa32032102197a387728591a487a3a9819781a081a87175a8a387)) = box17503_7_gram319_run8 := by decide +kernel

private def box17503_7_gram319_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram319_run8.bind (run row17503Orientation.signs 5 0xa32032102197a3877285))).map Grid.toRows)
private def box17503_7_gram319_run16 : Option (Grid 11) := box17503_7_gram319_run16Rows.map Grid.ofRows
private theorem box17503_7_gram319_run16_eq : (box17503_7_gram319_run8.bind (run row17503Orientation.signs 5 0xa32032102197a3877285)) = box17503_7_gram319_run16 := by decide +kernel

private theorem box17503_7_gram319_run : box17503_7_gram318_left.bind (run row17503Orientation.signs 21 0xa32032102197a387728591a487a3a9819781a081a87175a8a387a087918487a387a184a182a17081a871) = box17503_7_gram319_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa32032102197a387728591a487a3a9819781a081a87175a8a387a087918487a387a184a182a17081a871 box17503_7_gram319_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa32032102197a387728591a487a3a9819781a081a87175a8a387 box17503_7_gram319_run8_eq (box17503_7_gram319_run16_eq))

def box17503_7_gram319 : Tree 11 := .close 21 0xa32032102197a387728591a487a3a9819781a081a87175a8a387a087918487a387a184a182a17081a871
private theorem box17503_7_gram319_checked : box17503_7_gram319.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram318_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram319_run (by decide +kernel)

private def box17503_7_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram318_right.bind (run row17503Orientation.signs 4 0xa87387a1a381a871))).map Grid.toRows)
private def box17503_7_gram320_run0 : Option (Grid 11) := box17503_7_gram320_run0Rows.map Grid.ofRows
private theorem box17503_7_gram320_run0_eq : (box17503_7_gram318_right.bind (run row17503Orientation.signs 4 0xa87387a1a381a871)) = box17503_7_gram320_run0 := by decide +kernel

private theorem box17503_7_gram320_run : box17503_7_gram318_right.bind (run row17503Orientation.signs 4 0xa87387a1a381a871) = box17503_7_gram320_run0 :=
  box17503_7_gram320_run0_eq

def box17503_7_gram320 : Tree 11 := .close 4 0xa87387a1a381a871
private theorem box17503_7_gram320_checked : box17503_7_gram320.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram318_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram320_run (by decide +kernel)

def box17503_7_gram318 : Tree 11 := .split 2 0xa38787a1 1 8 (50300022876450) box17503_7_gram319 box17503_7_gram320
private theorem box17503_7_gram318_checked : box17503_7_gram318.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram316_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram318_run box17503_7_gram318_left_eq box17503_7_gram318_right_eq box17503_7_gram319_checked box17503_7_gram320_checked

def box17503_7_gram316 : Tree 11 := .split 1 0x8731 1 10 (45600282120599) box17503_7_gram317 box17503_7_gram318
theorem box17503_7_gram316_checked : box17503_7_gram316.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram315_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram316_run box17503_7_gram316_left_eq box17503_7_gram316_right_eq box17503_7_gram317_checked box17503_7_gram318_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
