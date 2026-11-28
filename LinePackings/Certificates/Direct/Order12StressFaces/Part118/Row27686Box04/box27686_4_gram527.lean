module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.Bounds

/-! # Gram checks for row 27686 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_4_gram527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram526_left.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_4_gram527_run0 : Option (Grid 12) := box27686_4_gram527_run0Rows.map Grid.ofRows
private theorem box27686_4_gram527_run0_eq : (box27686_4_gram526_left.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_4_gram527_run0 := by decide +kernel

private theorem box27686_4_gram527_run : box27686_4_gram526_left.bind (run row27686Orientation.signs 2 0x84717031) = box27686_4_gram527_run0 :=
  box27686_4_gram527_run0_eq

private def box27686_4_gram527_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram527_run0 0 0 1 10 (86612758542120) false).map Grid.toRows)
private def box27686_4_gram527_left : Option (Grid 12) := box27686_4_gram527_leftRows.map Grid.ofRows
private theorem box27686_4_gram527_left_eq : splitChild? row27686Orientation.signs box27686_4_gram527_run0 0 0 1 10 (86612758542120) false = box27686_4_gram527_left := by decide +kernel

private def box27686_4_gram527_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram527_run0 0 0 1 10 (86612758542120) true).map Grid.toRows)
private def box27686_4_gram527_right : Option (Grid 12) := box27686_4_gram527_rightRows.map Grid.ofRows
private theorem box27686_4_gram527_right_eq : splitChild? row27686Orientation.signs box27686_4_gram527_run0 0 0 1 10 (86612758542120) true = box27686_4_gram527_right := by decide +kernel

private def box27686_4_gram528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram527_left.bind (run row27686Orientation.signs 14 0x87a187418490817484a1a48140818490983084a78173807387a1a471))).map Grid.toRows)
private def box27686_4_gram528_run0 : Option (Grid 12) := box27686_4_gram528_run0Rows.map Grid.ofRows
private theorem box27686_4_gram528_run0_eq : (box27686_4_gram527_left.bind (run row27686Orientation.signs 14 0x87a187418490817484a1a48140818490983084a78173807387a1a471)) = box27686_4_gram528_run0 := by decide +kernel

private theorem box27686_4_gram528_run : box27686_4_gram527_left.bind (run row27686Orientation.signs 14 0x87a187418490817484a1a48140818490983084a78173807387a1a471) = box27686_4_gram528_run0 :=
  box27686_4_gram528_run0_eq

def box27686_4_gram528 : Tree 12 := .close 14 0x87a187418490817484a1a48140818490983084a78173807387a1a471
private theorem box27686_4_gram528_checked : box27686_4_gram528.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram527_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram528_run (by decide +kernel)

private def box27686_4_gram529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram527_right.bind (run row27686Orientation.signs 5 0x917497839830807387a1))).map Grid.toRows)
private def box27686_4_gram529_run0 : Option (Grid 12) := box27686_4_gram529_run0Rows.map Grid.ofRows
private theorem box27686_4_gram529_run0_eq : (box27686_4_gram527_right.bind (run row27686Orientation.signs 5 0x917497839830807387a1)) = box27686_4_gram529_run0 := by decide +kernel

private theorem box27686_4_gram529_run : box27686_4_gram527_right.bind (run row27686Orientation.signs 5 0x917497839830807387a1) = box27686_4_gram529_run0 :=
  box27686_4_gram529_run0_eq

private def box27686_4_gram529_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram529_run0 0 0 3 7 (95779963080124) false).map Grid.toRows)
private def box27686_4_gram529_left : Option (Grid 12) := box27686_4_gram529_leftRows.map Grid.ofRows
private theorem box27686_4_gram529_left_eq : splitChild? row27686Orientation.signs box27686_4_gram529_run0 0 0 3 7 (95779963080124) false = box27686_4_gram529_left := by decide +kernel

private def box27686_4_gram529_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram529_run0 0 0 3 7 (95779963080124) true).map Grid.toRows)
private def box27686_4_gram529_right : Option (Grid 12) := box27686_4_gram529_rightRows.map Grid.ofRows
private theorem box27686_4_gram529_right_eq : splitChild? row27686Orientation.signs box27686_4_gram529_run0 0 0 3 7 (95779963080124) true = box27686_4_gram529_right := by decide +kernel

private def box27686_4_gram530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram529_left.bind (run row27686Orientation.signs 20 0x9183817387a17194917481939783917387a198718731917481939783917398719731918091749783))).map Grid.toRows)
private def box27686_4_gram530_run0 : Option (Grid 12) := box27686_4_gram530_run0Rows.map Grid.ofRows
private theorem box27686_4_gram530_run0_eq : (box27686_4_gram529_left.bind (run row27686Orientation.signs 20 0x9183817387a17194917481939783917387a198718731917481939783917398719731918091749783)) = box27686_4_gram530_run0 := by decide +kernel

private theorem box27686_4_gram530_run : box27686_4_gram529_left.bind (run row27686Orientation.signs 20 0x9183817387a17194917481939783917387a198718731917481939783917398719731918091749783) = box27686_4_gram530_run0 :=
  box27686_4_gram530_run0_eq

def box27686_4_gram530 : Tree 12 := .close 20 0x9183817387a17194917481939783917387a198718731917481939783917398719731918091749783
private theorem box27686_4_gram530_checked : box27686_4_gram530.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram529_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram530_run (by decide +kernel)

private def box27686_4_gram531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram529_right.bind (run row27686Orientation.signs 25 0x87a1873171948193978391839173817387a198109174819397838173807387a1873198309174819397839173807387317031))).map Grid.toRows)
private def box27686_4_gram531_run0 : Option (Grid 12) := box27686_4_gram531_run0Rows.map Grid.ofRows
private theorem box27686_4_gram531_run0_eq : (box27686_4_gram529_right.bind (run row27686Orientation.signs 25 0x87a1873171948193978391839173817387a198109174819397838173807387a1873198309174819397839173807387317031)) = box27686_4_gram531_run0 := by decide +kernel

private theorem box27686_4_gram531_run : box27686_4_gram529_right.bind (run row27686Orientation.signs 25 0x87a1873171948193978391839173817387a198109174819397838173807387a1873198309174819397839173807387317031) = box27686_4_gram531_run0 :=
  box27686_4_gram531_run0_eq

def box27686_4_gram531 : Tree 12 := .close 25 0x87a1873171948193978391839173817387a198109174819397838173807387a1873198309174819397839173807387317031
private theorem box27686_4_gram531_checked : box27686_4_gram531.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram529_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram531_run (by decide +kernel)

def box27686_4_gram529 : Tree 12 := .split 5 0x917497839830807387a1 3 7 (95779963080124) box27686_4_gram530 box27686_4_gram531
private theorem box27686_4_gram529_checked : box27686_4_gram529.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram527_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram529_run box27686_4_gram529_left_eq box27686_4_gram529_right_eq box27686_4_gram530_checked box27686_4_gram531_checked

def box27686_4_gram527 : Tree 12 := .split 2 0x84717031 1 10 (86612758542120) box27686_4_gram528 box27686_4_gram529
theorem box27686_4_gram527_checked : box27686_4_gram527.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram526_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram527_run box27686_4_gram527_left_eq box27686_4_gram527_right_eq box27686_4_gram528_checked box27686_4_gram529_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
