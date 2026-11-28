module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box11.Bounds

/-! # Gram checks for row 8141 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box8141_11_gram65_run : box8141_11_gram31_right.bind (run row8141Orientation.signs 0 0x0) = box8141_11_gram31_right :=
  run_from_zero row8141Orientation.signs 0 box8141_11_gram31_right

private def box8141_11_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_11_gram31_right 0 0 1 7 (47406271206566) false).map Grid.toRows)
private def box8141_11_gram65_left : Option (Grid 12) := box8141_11_gram65_leftRows.map Grid.ofRows
private theorem box8141_11_gram65_left_eq : splitChild? row8141Orientation.signs box8141_11_gram31_right 0 0 1 7 (47406271206566) false = box8141_11_gram65_left := by decide +kernel

private def box8141_11_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_11_gram31_right 0 0 1 7 (47406271206566) true).map Grid.toRows)
private def box8141_11_gram65_right : Option (Grid 12) := box8141_11_gram65_rightRows.map Grid.ofRows
private theorem box8141_11_gram65_right_eq : splitChild? row8141Orientation.signs box8141_11_gram31_right 0 0 1 7 (47406271206566) true = box8141_11_gram65_right := by decide +kernel

private theorem box8141_11_gram66_run : box8141_11_gram65_left.bind (run row8141Orientation.signs 0 0x0) = box8141_11_gram65_left :=
  run_from_zero row8141Orientation.signs 0 box8141_11_gram65_left

private def box8141_11_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_11_gram65_left 0 0 1 9 (183979236479363) false).map Grid.toRows)
private def box8141_11_gram66_left : Option (Grid 12) := box8141_11_gram66_leftRows.map Grid.ofRows
private theorem box8141_11_gram66_left_eq : splitChild? row8141Orientation.signs box8141_11_gram65_left 0 0 1 9 (183979236479363) false = box8141_11_gram66_left := by decide +kernel

private def box8141_11_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_11_gram65_left 0 0 1 9 (183979236479363) true).map Grid.toRows)
private def box8141_11_gram66_right : Option (Grid 12) := box8141_11_gram66_rightRows.map Grid.ofRows
private theorem box8141_11_gram66_right_eq : splitChild? row8141Orientation.signs box8141_11_gram65_left 0 0 1 9 (183979236479363) true = box8141_11_gram66_right := by decide +kernel

private theorem box8141_11_gram67_run : box8141_11_gram66_left.bind (run row8141Orientation.signs 0 0x0) = box8141_11_gram66_left :=
  run_from_zero row8141Orientation.signs 0 box8141_11_gram66_left

private def box8141_11_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_11_gram66_left 0 0 1 7 (36451120805832) false).map Grid.toRows)
private def box8141_11_gram67_left : Option (Grid 12) := box8141_11_gram67_leftRows.map Grid.ofRows
private theorem box8141_11_gram67_left_eq : splitChild? row8141Orientation.signs box8141_11_gram66_left 0 0 1 7 (36451120805832) false = box8141_11_gram67_left := by decide +kernel

private def box8141_11_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_11_gram66_left 0 0 1 7 (36451120805832) true).map Grid.toRows)
private def box8141_11_gram67_right : Option (Grid 12) := box8141_11_gram67_rightRows.map Grid.ofRows
private theorem box8141_11_gram67_right_eq : splitChild? row8141Orientation.signs box8141_11_gram66_left 0 0 1 7 (36451120805832) true = box8141_11_gram67_right := by decide +kernel

private def box8141_11_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram67_left.bind (run row8141Orientation.signs 1 0xb197))).map Grid.toRows)
private def box8141_11_gram68_run0 : Option (Grid 12) := box8141_11_gram68_run0Rows.map Grid.ofRows
private theorem box8141_11_gram68_run0_eq : (box8141_11_gram67_left.bind (run row8141Orientation.signs 1 0xb197)) = box8141_11_gram68_run0 := by decide +kernel

private theorem box8141_11_gram68_run : box8141_11_gram67_left.bind (run row8141Orientation.signs 1 0xb197) = box8141_11_gram68_run0 :=
  box8141_11_gram68_run0_eq

private def box8141_11_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_11_gram68_run0 0 0 1 9 (173664316387949) false).map Grid.toRows)
private def box8141_11_gram68_left : Option (Grid 12) := box8141_11_gram68_leftRows.map Grid.ofRows
private theorem box8141_11_gram68_left_eq : splitChild? row8141Orientation.signs box8141_11_gram68_run0 0 0 1 9 (173664316387949) false = box8141_11_gram68_left := by decide +kernel

private def box8141_11_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_11_gram68_run0 0 0 1 9 (173664316387949) true).map Grid.toRows)
private def box8141_11_gram68_right : Option (Grid 12) := box8141_11_gram68_rightRows.map Grid.ofRows
private theorem box8141_11_gram68_right_eq : splitChild? row8141Orientation.signs box8141_11_gram68_run0 0 0 1 9 (173664316387949) true = box8141_11_gram68_right := by decide +kernel

private def box8141_11_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram68_left.bind (run row8141Orientation.signs 29 0x64a8a671a1b88196a1b5b1949674b47151b874a896b781968764816476b1617476b1b1946174b471b49696b776b1b194b49696b776b1b1947491))).map Grid.toRows)
private def box8141_11_gram69_run0 : Option (Grid 12) := box8141_11_gram69_run0Rows.map Grid.ofRows
private theorem box8141_11_gram69_run0_eq : (box8141_11_gram68_left.bind (run row8141Orientation.signs 29 0x64a8a671a1b88196a1b5b1949674b47151b874a896b781968764816476b1617476b1b1946174b471b49696b776b1b194b49696b776b1b1947491)) = box8141_11_gram69_run0 := by decide +kernel

private theorem box8141_11_gram69_run : box8141_11_gram68_left.bind (run row8141Orientation.signs 29 0x64a8a671a1b88196a1b5b1949674b47151b874a896b781968764816476b1617476b1b1946174b471b49696b776b1b194b49696b776b1b1947491) = box8141_11_gram69_run0 :=
  box8141_11_gram69_run0_eq

def box8141_11_gram69 : Tree 12 := .close 29 0x64a8a671a1b88196a1b5b1949674b47151b874a896b781968764816476b1617476b1b1946174b471b49696b776b1b194b49696b776b1b1947491
private theorem box8141_11_gram69_checked : box8141_11_gram69.checkToFrom row8141Orientation.signs (fun _ => false) box8141_11_gram68_left = true :=
  Tree.checkToFrom_close_eq box8141_11_gram69_run (by decide +kernel)

private def box8141_11_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram68_right.bind (run row8141Orientation.signs 1 0x9031))).map Grid.toRows)
private def box8141_11_gram70_run0 : Option (Grid 12) := box8141_11_gram70_run0Rows.map Grid.ofRows
private theorem box8141_11_gram70_run0_eq : (box8141_11_gram68_right.bind (run row8141Orientation.signs 1 0x9031)) = box8141_11_gram70_run0 := by decide +kernel

private theorem box8141_11_gram70_run : box8141_11_gram68_right.bind (run row8141Orientation.signs 1 0x9031) = box8141_11_gram70_run0 :=
  box8141_11_gram70_run0_eq

def box8141_11_gram70 : Tree 12 := .close 1 0x9031
private theorem box8141_11_gram70_checked : box8141_11_gram70.checkToFrom row8141Orientation.signs (fun _ => false) box8141_11_gram68_right = true :=
  Tree.checkToFrom_close_eq box8141_11_gram70_run (by decide +kernel)

def box8141_11_gram68 : Tree 12 := .split 1 0xb197 1 9 (173664316387949) box8141_11_gram69 box8141_11_gram70
private theorem box8141_11_gram68_checked : box8141_11_gram68.checkToFrom row8141Orientation.signs (fun _ => false) box8141_11_gram67_left = true :=
  Tree.checkToFrom_split_eq box8141_11_gram68_run box8141_11_gram68_left_eq box8141_11_gram68_right_eq box8141_11_gram69_checked box8141_11_gram70_checked

private def box8141_11_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram67_right.bind (run row8141Orientation.signs 1 0x9071))).map Grid.toRows)
private def box8141_11_gram71_run0 : Option (Grid 12) := box8141_11_gram71_run0Rows.map Grid.ofRows
private theorem box8141_11_gram71_run0_eq : (box8141_11_gram67_right.bind (run row8141Orientation.signs 1 0x9071)) = box8141_11_gram71_run0 := by decide +kernel

private theorem box8141_11_gram71_run : box8141_11_gram67_right.bind (run row8141Orientation.signs 1 0x9071) = box8141_11_gram71_run0 :=
  box8141_11_gram71_run0_eq

def box8141_11_gram71 : Tree 12 := .close 1 0x9071
private theorem box8141_11_gram71_checked : box8141_11_gram71.checkToFrom row8141Orientation.signs (fun _ => false) box8141_11_gram67_right = true :=
  Tree.checkToFrom_close_eq box8141_11_gram71_run (by decide +kernel)

def box8141_11_gram67 : Tree 12 := .split 0 0x0 1 7 (36451120805832) box8141_11_gram68 box8141_11_gram71
private theorem box8141_11_gram67_checked : box8141_11_gram67.checkToFrom row8141Orientation.signs (fun _ => false) box8141_11_gram66_left = true :=
  Tree.checkToFrom_split_eq box8141_11_gram67_run box8141_11_gram67_left_eq box8141_11_gram67_right_eq box8141_11_gram68_checked box8141_11_gram71_checked

private def box8141_11_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram66_right.bind (run row8141Orientation.signs 1 0x9031))).map Grid.toRows)
private def box8141_11_gram72_run0 : Option (Grid 12) := box8141_11_gram72_run0Rows.map Grid.ofRows
private theorem box8141_11_gram72_run0_eq : (box8141_11_gram66_right.bind (run row8141Orientation.signs 1 0x9031)) = box8141_11_gram72_run0 := by decide +kernel

private theorem box8141_11_gram72_run : box8141_11_gram66_right.bind (run row8141Orientation.signs 1 0x9031) = box8141_11_gram72_run0 :=
  box8141_11_gram72_run0_eq

def box8141_11_gram72 : Tree 12 := .close 1 0x9031
private theorem box8141_11_gram72_checked : box8141_11_gram72.checkToFrom row8141Orientation.signs (fun _ => false) box8141_11_gram66_right = true :=
  Tree.checkToFrom_close_eq box8141_11_gram72_run (by decide +kernel)

def box8141_11_gram66 : Tree 12 := .split 0 0x0 1 9 (183979236479363) box8141_11_gram67 box8141_11_gram72
private theorem box8141_11_gram66_checked : box8141_11_gram66.checkToFrom row8141Orientation.signs (fun _ => false) box8141_11_gram65_left = true :=
  Tree.checkToFrom_split_eq box8141_11_gram66_run box8141_11_gram66_left_eq box8141_11_gram66_right_eq box8141_11_gram67_checked box8141_11_gram72_checked

private def box8141_11_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_11_gram65_right.bind (run row8141Orientation.signs 1 0x9071))).map Grid.toRows)
private def box8141_11_gram73_run0 : Option (Grid 12) := box8141_11_gram73_run0Rows.map Grid.ofRows
private theorem box8141_11_gram73_run0_eq : (box8141_11_gram65_right.bind (run row8141Orientation.signs 1 0x9071)) = box8141_11_gram73_run0 := by decide +kernel

private theorem box8141_11_gram73_run : box8141_11_gram65_right.bind (run row8141Orientation.signs 1 0x9071) = box8141_11_gram73_run0 :=
  box8141_11_gram73_run0_eq

def box8141_11_gram73 : Tree 12 := .close 1 0x9071
private theorem box8141_11_gram73_checked : box8141_11_gram73.checkToFrom row8141Orientation.signs (fun _ => false) box8141_11_gram65_right = true :=
  Tree.checkToFrom_close_eq box8141_11_gram73_run (by decide +kernel)

def box8141_11_gram65 : Tree 12 := .split 0 0x0 1 7 (47406271206566) box8141_11_gram66 box8141_11_gram73
theorem box8141_11_gram65_checked : box8141_11_gram65.checkToFrom row8141Orientation.signs (fun _ => false) box8141_11_gram31_right = true :=
  Tree.checkToFrom_split_eq box8141_11_gram65_run box8141_11_gram65_left_eq box8141_11_gram65_right_eq box8141_11_gram66_checked box8141_11_gram73_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
