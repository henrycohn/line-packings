module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box10.Bounds

/-! # Gram checks for row 21998 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21998_10_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_10_gram45_left.bind (run row21998Orientation.signs 13 0x2153321021533251532121909281913090832153918021808130))).map Grid.toRows)
private def box21998_10_gram46_run0 : Option (Grid 12) := box21998_10_gram46_run0Rows.map Grid.ofRows
private theorem box21998_10_gram46_run0_eq : (box21998_10_gram45_left.bind (run row21998Orientation.signs 13 0x2153321021533251532121909281913090832153918021808130)) = box21998_10_gram46_run0 := by decide +kernel

private theorem box21998_10_gram46_run : box21998_10_gram45_left.bind (run row21998Orientation.signs 13 0x2153321021533251532121909281913090832153918021808130) = box21998_10_gram46_run0 :=
  box21998_10_gram46_run0_eq

private def box21998_10_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_10_gram46_run0 0 0 2 8 (135391115131510) false).map Grid.toRows)
private def box21998_10_gram46_left : Option (Grid 12) := box21998_10_gram46_leftRows.map Grid.ofRows
private theorem box21998_10_gram46_left_eq : splitChild? row21998Orientation.signs box21998_10_gram46_run0 0 0 2 8 (135391115131510) false = box21998_10_gram46_left := by decide +kernel

private def box21998_10_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_10_gram46_run0 0 0 2 8 (135391115131510) true).map Grid.toRows)
private def box21998_10_gram46_right : Option (Grid 12) := box21998_10_gram46_rightRows.map Grid.ofRows
private theorem box21998_10_gram46_right_eq : splitChild? row21998Orientation.signs box21998_10_gram46_run0 0 0 2 8 (135391115131510) true = box21998_10_gram46_right := by decide +kernel

private theorem box21998_10_gram47_run : box21998_10_gram46_left.bind (run row21998Orientation.signs 0 0x0) = box21998_10_gram46_left :=
  run_from_zero row21998Orientation.signs 0 box21998_10_gram46_left

private def box21998_10_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_10_gram46_left 0 0 0 8 (174241647293318) false).map Grid.toRows)
private def box21998_10_gram47_left : Option (Grid 12) := box21998_10_gram47_leftRows.map Grid.ofRows
private theorem box21998_10_gram47_left_eq : splitChild? row21998Orientation.signs box21998_10_gram46_left 0 0 0 8 (174241647293318) false = box21998_10_gram47_left := by decide +kernel

private def box21998_10_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_10_gram46_left 0 0 0 8 (174241647293318) true).map Grid.toRows)
private def box21998_10_gram47_right : Option (Grid 12) := box21998_10_gram47_rightRows.map Grid.ofRows
private theorem box21998_10_gram47_right_eq : splitChild? row21998Orientation.signs box21998_10_gram46_left 0 0 0 8 (174241647293318) true = box21998_10_gram47_right := by decide +kernel

private def box21998_10_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_10_gram47_left.bind (run row21998Orientation.signs 5 0x85318521218081308120))).map Grid.toRows)
private def box21998_10_gram48_run0 : Option (Grid 12) := box21998_10_gram48_run0Rows.map Grid.ofRows
private theorem box21998_10_gram48_run0_eq : (box21998_10_gram47_left.bind (run row21998Orientation.signs 5 0x85318521218081308120)) = box21998_10_gram48_run0 := by decide +kernel

private theorem box21998_10_gram48_run : box21998_10_gram47_left.bind (run row21998Orientation.signs 5 0x85318521218081308120) = box21998_10_gram48_run0 :=
  box21998_10_gram48_run0_eq

def box21998_10_gram48 : Tree 12 := .close 5 0x85318521218081308120
private theorem box21998_10_gram48_checked : box21998_10_gram48.checkToFrom row21998Orientation.signs (fun _ => false) box21998_10_gram47_left = true :=
  Tree.checkToFrom_close_eq box21998_10_gram48_run (by decide +kernel)

private def box21998_10_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_10_gram47_right.bind (run row21998Orientation.signs 11 0x83218120321021858531812021858531852121808130))).map Grid.toRows)
private def box21998_10_gram49_run0 : Option (Grid 12) := box21998_10_gram49_run0Rows.map Grid.ofRows
private theorem box21998_10_gram49_run0_eq : (box21998_10_gram47_right.bind (run row21998Orientation.signs 11 0x83218120321021858531812021858531852121808130)) = box21998_10_gram49_run0 := by decide +kernel

private theorem box21998_10_gram49_run : box21998_10_gram47_right.bind (run row21998Orientation.signs 11 0x83218120321021858531812021858531852121808130) = box21998_10_gram49_run0 :=
  box21998_10_gram49_run0_eq

def box21998_10_gram49 : Tree 12 := .close 11 0x83218120321021858531812021858531852121808130
private theorem box21998_10_gram49_checked : box21998_10_gram49.checkToFrom row21998Orientation.signs (fun _ => false) box21998_10_gram47_right = true :=
  Tree.checkToFrom_close_eq box21998_10_gram49_run (by decide +kernel)

def box21998_10_gram47 : Tree 12 := .split 0 0x0 0 8 (174241647293318) box21998_10_gram48 box21998_10_gram49
private theorem box21998_10_gram47_checked : box21998_10_gram47.checkToFrom row21998Orientation.signs (fun _ => false) box21998_10_gram46_left = true :=
  Tree.checkToFrom_split_eq box21998_10_gram47_run box21998_10_gram47_left_eq box21998_10_gram47_right_eq box21998_10_gram48_checked box21998_10_gram49_checked

private def box21998_10_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_10_gram46_right.bind (run row21998Orientation.signs 9 0x853253813281825132518531852121808120))).map Grid.toRows)
private def box21998_10_gram50_run0 : Option (Grid 12) := box21998_10_gram50_run0Rows.map Grid.ofRows
private theorem box21998_10_gram50_run0_eq : (box21998_10_gram46_right.bind (run row21998Orientation.signs 9 0x853253813281825132518531852121808120)) = box21998_10_gram50_run0 := by decide +kernel

private theorem box21998_10_gram50_run : box21998_10_gram46_right.bind (run row21998Orientation.signs 9 0x853253813281825132518531852121808120) = box21998_10_gram50_run0 :=
  box21998_10_gram50_run0_eq

def box21998_10_gram50 : Tree 12 := .close 9 0x853253813281825132518531852121808120
private theorem box21998_10_gram50_checked : box21998_10_gram50.checkToFrom row21998Orientation.signs (fun _ => false) box21998_10_gram46_right = true :=
  Tree.checkToFrom_close_eq box21998_10_gram50_run (by decide +kernel)

def box21998_10_gram46 : Tree 12 := .split 13 0x2153321021533251532121909281913090832153918021808130 2 8 (135391115131510) box21998_10_gram47 box21998_10_gram50
theorem box21998_10_gram46_checked : box21998_10_gram46.checkToFrom row21998Orientation.signs (fun _ => false) box21998_10_gram45_left = true :=
  Tree.checkToFrom_split_eq box21998_10_gram46_run box21998_10_gram46_left_eq box21998_10_gram46_right_eq box21998_10_gram47_checked box21998_10_gram50_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
