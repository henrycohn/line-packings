module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box14.Bounds

/-! # Gram checks for row 30312 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30312_14_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_14_gram0_right.bind (run row30312Orientation.signs 17 0x615265a1657121a6615265a1657121a6615265a1657121a6615265a16571615265a1))).map Grid.toRows)
private def box30312_14_gram56_run0 : Option (Grid 12) := box30312_14_gram56_run0Rows.map Grid.ofRows
private theorem box30312_14_gram56_run0_eq : (box30312_14_gram0_right.bind (run row30312Orientation.signs 17 0x615265a1657121a6615265a1657121a6615265a1657121a6615265a16571615265a1)) = box30312_14_gram56_run0 := by decide +kernel

private theorem box30312_14_gram56_run : box30312_14_gram0_right.bind (run row30312Orientation.signs 17 0x615265a1657121a6615265a1657121a6615265a1657121a6615265a16571615265a1) = box30312_14_gram56_run0 :=
  box30312_14_gram56_run0_eq

private def box30312_14_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_14_gram56_run0 0 0 5 11 (-106878883476340) false).map Grid.toRows)
private def box30312_14_gram56_left : Option (Grid 12) := box30312_14_gram56_leftRows.map Grid.ofRows
private theorem box30312_14_gram56_left_eq : splitChild? row30312Orientation.signs box30312_14_gram56_run0 0 0 5 11 (-106878883476340) false = box30312_14_gram56_left := by decide +kernel

private def box30312_14_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_14_gram56_run0 0 0 5 11 (-106878883476340) true).map Grid.toRows)
private def box30312_14_gram56_right : Option (Grid 12) := box30312_14_gram56_rightRows.map Grid.ofRows
private theorem box30312_14_gram56_right_eq : splitChild? row30312Orientation.signs box30312_14_gram56_run0 0 0 5 11 (-106878883476340) true = box30312_14_gram56_right := by decide +kernel

private def box30312_14_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_14_gram56_left.bind (run row30312Orientation.signs 22 0x615265a1652121a6a2b5a1b5b195615265b1b5a165a1b2a9b1a9b1a591a5b195ba75a975615265a16571a761))).map Grid.toRows)
private def box30312_14_gram57_run0 : Option (Grid 12) := box30312_14_gram57_run0Rows.map Grid.ofRows
private theorem box30312_14_gram57_run0_eq : (box30312_14_gram56_left.bind (run row30312Orientation.signs 22 0x615265a1652121a6a2b5a1b5b195615265b1b5a165a1b2a9b1a9b1a591a5b195ba75a975615265a16571a761)) = box30312_14_gram57_run0 := by decide +kernel

private theorem box30312_14_gram57_run : box30312_14_gram56_left.bind (run row30312Orientation.signs 22 0x615265a1652121a6a2b5a1b5b195615265b1b5a165a1b2a9b1a9b1a591a5b195ba75a975615265a16571a761) = box30312_14_gram57_run0 :=
  box30312_14_gram57_run0_eq

def box30312_14_gram57 : Tree 12 := .close 22 0x615265a1652121a6a2b5a1b5b195615265b1b5a165a1b2a9b1a9b1a591a5b195ba75a975615265a16571a761
private theorem box30312_14_gram57_checked : box30312_14_gram57.checkToFrom row30312Orientation.signs (fun _ => false) box30312_14_gram56_left = true :=
  Tree.checkToFrom_close_eq box30312_14_gram57_run (by decide +kernel)

private def box30312_14_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_14_gram56_right.bind (run row30312Orientation.signs 10 0x615265a1657121a6615265a16571615265a16571))).map Grid.toRows)
private def box30312_14_gram58_run0 : Option (Grid 12) := box30312_14_gram58_run0Rows.map Grid.ofRows
private theorem box30312_14_gram58_run0_eq : (box30312_14_gram56_right.bind (run row30312Orientation.signs 10 0x615265a1657121a6615265a16571615265a16571)) = box30312_14_gram58_run0 := by decide +kernel

private theorem box30312_14_gram58_run : box30312_14_gram56_right.bind (run row30312Orientation.signs 10 0x615265a1657121a6615265a16571615265a16571) = box30312_14_gram58_run0 :=
  box30312_14_gram58_run0_eq

private def box30312_14_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_14_gram58_run0 0 0 5 6 (107069339450953) false).map Grid.toRows)
private def box30312_14_gram58_left : Option (Grid 12) := box30312_14_gram58_leftRows.map Grid.ofRows
private theorem box30312_14_gram58_left_eq : splitChild? row30312Orientation.signs box30312_14_gram58_run0 0 0 5 6 (107069339450953) false = box30312_14_gram58_left := by decide +kernel

private def box30312_14_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_14_gram58_run0 0 0 5 6 (107069339450953) true).map Grid.toRows)
private def box30312_14_gram58_right : Option (Grid 12) := box30312_14_gram58_rightRows.map Grid.ofRows
private theorem box30312_14_gram58_right_eq : splitChild? row30312Orientation.signs box30312_14_gram58_run0 0 0 5 6 (107069339450953) true = box30312_14_gram58_right := by decide +kernel

private def box30312_14_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_14_gram58_left.bind (run row30312Orientation.signs 2 0x51626152))).map Grid.toRows)
private def box30312_14_gram59_run0 : Option (Grid 12) := box30312_14_gram59_run0Rows.map Grid.ofRows
private theorem box30312_14_gram59_run0_eq : (box30312_14_gram58_left.bind (run row30312Orientation.signs 2 0x51626152)) = box30312_14_gram59_run0 := by decide +kernel

private theorem box30312_14_gram59_run : box30312_14_gram58_left.bind (run row30312Orientation.signs 2 0x51626152) = box30312_14_gram59_run0 :=
  box30312_14_gram59_run0_eq

def box30312_14_gram59 : Tree 12 := .close 2 0x51626152
private theorem box30312_14_gram59_checked : box30312_14_gram59.checkToFrom row30312Orientation.signs (fun _ => false) box30312_14_gram58_left = true :=
  Tree.checkToFrom_close_eq box30312_14_gram59_run (by decide +kernel)

private def box30312_14_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_14_gram58_right.bind (run row30312Orientation.signs 2 0x61526521))).map Grid.toRows)
private def box30312_14_gram60_run0 : Option (Grid 12) := box30312_14_gram60_run0Rows.map Grid.ofRows
private theorem box30312_14_gram60_run0_eq : (box30312_14_gram58_right.bind (run row30312Orientation.signs 2 0x61526521)) = box30312_14_gram60_run0 := by decide +kernel

private theorem box30312_14_gram60_run : box30312_14_gram58_right.bind (run row30312Orientation.signs 2 0x61526521) = box30312_14_gram60_run0 :=
  box30312_14_gram60_run0_eq

def box30312_14_gram60 : Tree 12 := .close 2 0x61526521
private theorem box30312_14_gram60_checked : box30312_14_gram60.checkToFrom row30312Orientation.signs (fun _ => false) box30312_14_gram58_right = true :=
  Tree.checkToFrom_close_eq box30312_14_gram60_run (by decide +kernel)

def box30312_14_gram58 : Tree 12 := .split 10 0x615265a1657121a6615265a16571615265a16571 5 6 (107069339450953) box30312_14_gram59 box30312_14_gram60
private theorem box30312_14_gram58_checked : box30312_14_gram58.checkToFrom row30312Orientation.signs (fun _ => false) box30312_14_gram56_right = true :=
  Tree.checkToFrom_split_eq box30312_14_gram58_run box30312_14_gram58_left_eq box30312_14_gram58_right_eq box30312_14_gram59_checked box30312_14_gram60_checked

def box30312_14_gram56 : Tree 12 := .split 17 0x615265a1657121a6615265a1657121a6615265a1657121a6615265a16571615265a1 5 11 (-106878883476340) box30312_14_gram57 box30312_14_gram58
theorem box30312_14_gram56_checked : box30312_14_gram56.checkToFrom row30312Orientation.signs (fun _ => false) box30312_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box30312_14_gram56_run box30312_14_gram56_left_eq box30312_14_gram56_right_eq box30312_14_gram57_checked box30312_14_gram58_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
