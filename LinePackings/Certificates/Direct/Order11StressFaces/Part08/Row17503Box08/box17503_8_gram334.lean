module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

/-! # Gram checks for row 17503 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_8_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram333_left.bind (run row17503Orientation.signs 2 0x87a18731))).map Grid.toRows)
private def box17503_8_gram334_run0 : Option (Grid 11) := box17503_8_gram334_run0Rows.map Grid.ofRows
private theorem box17503_8_gram334_run0_eq : (box17503_8_gram333_left.bind (run row17503Orientation.signs 2 0x87a18731)) = box17503_8_gram334_run0 := by decide +kernel

private theorem box17503_8_gram334_run : box17503_8_gram333_left.bind (run row17503Orientation.signs 2 0x87a18731) = box17503_8_gram334_run0 :=
  box17503_8_gram334_run0_eq

private def box17503_8_gram334_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram334_run0 0 0 1 10 (46612339976207) false).map Grid.toRows)
private def box17503_8_gram334_left : Option (Grid 11) := box17503_8_gram334_leftRows.map Grid.ofRows
private theorem box17503_8_gram334_left_eq : splitChild? row17503Orientation.signs box17503_8_gram334_run0 0 0 1 10 (46612339976207) false = box17503_8_gram334_left := by decide +kernel

private def box17503_8_gram334_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram334_run0 0 0 1 10 (46612339976207) true).map Grid.toRows)
private def box17503_8_gram334_right : Option (Grid 11) := box17503_8_gram334_rightRows.map Grid.ofRows
private theorem box17503_8_gram334_right_eq : splitChild? row17503Orientation.signs box17503_8_gram334_run0 0 0 1 10 (46612339976207) true = box17503_8_gram334_right := by decide +kernel

private def box17503_8_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram334_left.bind (run row17503Orientation.signs 4 0xa87387a1a871a371))).map Grid.toRows)
private def box17503_8_gram335_run0 : Option (Grid 11) := box17503_8_gram335_run0Rows.map Grid.ofRows
private theorem box17503_8_gram335_run0_eq : (box17503_8_gram334_left.bind (run row17503Orientation.signs 4 0xa87387a1a871a371)) = box17503_8_gram335_run0 := by decide +kernel

private theorem box17503_8_gram335_run : box17503_8_gram334_left.bind (run row17503Orientation.signs 4 0xa87387a1a871a371) = box17503_8_gram335_run0 :=
  box17503_8_gram335_run0_eq

def box17503_8_gram335 : Tree 11 := .close 4 0xa87387a1a871a371
private theorem box17503_8_gram335_checked : box17503_8_gram335.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram334_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram335_run (by decide +kernel)

private def box17503_8_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram334_right.bind (run row17503Orientation.signs 2 0xa387a871))).map Grid.toRows)
private def box17503_8_gram336_run0 : Option (Grid 11) := box17503_8_gram336_run0Rows.map Grid.ofRows
private theorem box17503_8_gram336_run0_eq : (box17503_8_gram334_right.bind (run row17503Orientation.signs 2 0xa387a871)) = box17503_8_gram336_run0 := by decide +kernel

private theorem box17503_8_gram336_run : box17503_8_gram334_right.bind (run row17503Orientation.signs 2 0xa387a871) = box17503_8_gram336_run0 :=
  box17503_8_gram336_run0_eq

private def box17503_8_gram336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram336_run0 0 0 1 8 (51238083071855) false).map Grid.toRows)
private def box17503_8_gram336_left : Option (Grid 11) := box17503_8_gram336_leftRows.map Grid.ofRows
private theorem box17503_8_gram336_left_eq : splitChild? row17503Orientation.signs box17503_8_gram336_run0 0 0 1 8 (51238083071855) false = box17503_8_gram336_left := by decide +kernel

private def box17503_8_gram336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram336_run0 0 0 1 8 (51238083071855) true).map Grid.toRows)
private def box17503_8_gram336_right : Option (Grid 11) := box17503_8_gram336_rightRows.map Grid.ofRows
private theorem box17503_8_gram336_right_eq : splitChild? row17503Orientation.signs box17503_8_gram336_run0 0 0 1 8 (51238083071855) true = box17503_8_gram336_right := by decide +kernel

private def box17503_8_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram336_left.bind (run row17503Orientation.signs 8 0xa32032102197a387728591a487a387a1a9819781a081a87175a8a387a087918487a387a184a182a17081a871))).map Grid.toRows)
private def box17503_8_gram337_run0 : Option (Grid 11) := box17503_8_gram337_run0Rows.map Grid.ofRows
private theorem box17503_8_gram337_run0_eq : (box17503_8_gram336_left.bind (run row17503Orientation.signs 8 0xa32032102197a387728591a487a387a1a9819781a081a87175a8a387a087918487a387a184a182a17081a871)) = box17503_8_gram337_run0 := by decide +kernel

private def box17503_8_gram337_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram337_run0.bind (run row17503Orientation.signs 8 0xa32032102197a387728591a487a387a1a9819781a081a87175a8a387))).map Grid.toRows)
private def box17503_8_gram337_run8 : Option (Grid 11) := box17503_8_gram337_run8Rows.map Grid.ofRows
private theorem box17503_8_gram337_run8_eq : (box17503_8_gram337_run0.bind (run row17503Orientation.signs 8 0xa32032102197a387728591a487a387a1a9819781a081a87175a8a387)) = box17503_8_gram337_run8 := by decide +kernel

private def box17503_8_gram337_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram337_run8.bind (run row17503Orientation.signs 6 0xa32032102197a387728591a4))).map Grid.toRows)
private def box17503_8_gram337_run16 : Option (Grid 11) := box17503_8_gram337_run16Rows.map Grid.ofRows
private theorem box17503_8_gram337_run16_eq : (box17503_8_gram337_run8.bind (run row17503Orientation.signs 6 0xa32032102197a387728591a4)) = box17503_8_gram337_run16 := by decide +kernel

private theorem box17503_8_gram337_run : box17503_8_gram336_left.bind (run row17503Orientation.signs 22 0xa32032102197a387728591a487a387a1a9819781a081a87175a8a387a087918487a387a184a182a17081a871) = box17503_8_gram337_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa32032102197a387728591a487a387a1a9819781a081a87175a8a387a087918487a387a184a182a17081a871 box17503_8_gram337_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa32032102197a387728591a487a387a1a9819781a081a87175a8a387 box17503_8_gram337_run8_eq (box17503_8_gram337_run16_eq))

def box17503_8_gram337 : Tree 11 := .close 22 0xa32032102197a387728591a487a387a1a9819781a081a87175a8a387a087918487a387a184a182a17081a871
private theorem box17503_8_gram337_checked : box17503_8_gram337.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram336_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram337_run (by decide +kernel)

private def box17503_8_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram336_right.bind (run row17503Orientation.signs 4 0x81a7a87387a1a381))).map Grid.toRows)
private def box17503_8_gram338_run0 : Option (Grid 11) := box17503_8_gram338_run0Rows.map Grid.ofRows
private theorem box17503_8_gram338_run0_eq : (box17503_8_gram336_right.bind (run row17503Orientation.signs 4 0x81a7a87387a1a381)) = box17503_8_gram338_run0 := by decide +kernel

private theorem box17503_8_gram338_run : box17503_8_gram336_right.bind (run row17503Orientation.signs 4 0x81a7a87387a1a381) = box17503_8_gram338_run0 :=
  box17503_8_gram338_run0_eq

def box17503_8_gram338 : Tree 11 := .close 4 0x81a7a87387a1a381
private theorem box17503_8_gram338_checked : box17503_8_gram338.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram336_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram338_run (by decide +kernel)

def box17503_8_gram336 : Tree 11 := .split 2 0xa387a871 1 8 (51238083071855) box17503_8_gram337 box17503_8_gram338
private theorem box17503_8_gram336_checked : box17503_8_gram336.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram334_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram336_run box17503_8_gram336_left_eq box17503_8_gram336_right_eq box17503_8_gram337_checked box17503_8_gram338_checked

def box17503_8_gram334 : Tree 11 := .split 2 0x87a18731 1 10 (46612339976207) box17503_8_gram335 box17503_8_gram336
theorem box17503_8_gram334_checked : box17503_8_gram334.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram333_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram334_run box17503_8_gram334_left_eq box17503_8_gram334_right_eq box17503_8_gram335_checked box17503_8_gram336_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
