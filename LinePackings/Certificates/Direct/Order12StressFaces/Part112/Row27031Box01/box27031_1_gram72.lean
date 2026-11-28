module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box01.Bounds

/-! # Gram checks for row 27031 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27031_1_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram2_right.bind (run row27031Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27031_1_gram72_run0 : Option (Grid 12) := box27031_1_gram72_run0Rows.map Grid.ofRows
private theorem box27031_1_gram72_run0_eq : (box27031_1_gram2_right.bind (run row27031Orientation.signs 1 0x7320)) = box27031_1_gram72_run0 := by decide +kernel

private theorem box27031_1_gram72_run : box27031_1_gram2_right.bind (run row27031Orientation.signs 1 0x7320) = box27031_1_gram72_run0 :=
  box27031_1_gram72_run0_eq

private def box27031_1_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram72_run0 0 0 4 7 (-109603744591010) false).map Grid.toRows)
private def box27031_1_gram72_left : Option (Grid 12) := box27031_1_gram72_leftRows.map Grid.ofRows
private theorem box27031_1_gram72_left_eq : splitChild? row27031Orientation.signs box27031_1_gram72_run0 0 0 4 7 (-109603744591010) false = box27031_1_gram72_left := by decide +kernel

private def box27031_1_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram72_run0 0 0 4 7 (-109603744591010) true).map Grid.toRows)
private def box27031_1_gram72_right : Option (Grid 12) := box27031_1_gram72_rightRows.map Grid.ofRows
private theorem box27031_1_gram72_right_eq : splitChild? row27031Orientation.signs box27031_1_gram72_run0 0 0 4 7 (-109603744591010) true = box27031_1_gram72_right := by decide +kernel

private def box27031_1_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram72_left.bind (run row27031Orientation.signs 1 0x7194))).map Grid.toRows)
private def box27031_1_gram73_run0 : Option (Grid 12) := box27031_1_gram73_run0Rows.map Grid.ofRows
private theorem box27031_1_gram73_run0_eq : (box27031_1_gram72_left.bind (run row27031Orientation.signs 1 0x7194)) = box27031_1_gram73_run0 := by decide +kernel

private theorem box27031_1_gram73_run : box27031_1_gram72_left.bind (run row27031Orientation.signs 1 0x7194) = box27031_1_gram73_run0 :=
  box27031_1_gram73_run0_eq

private def box27031_1_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram73_run0 0 0 0 10 (-156737484685074) false).map Grid.toRows)
private def box27031_1_gram73_left : Option (Grid 12) := box27031_1_gram73_leftRows.map Grid.ofRows
private theorem box27031_1_gram73_left_eq : splitChild? row27031Orientation.signs box27031_1_gram73_run0 0 0 0 10 (-156737484685074) false = box27031_1_gram73_left := by decide +kernel

private def box27031_1_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram73_run0 0 0 0 10 (-156737484685074) true).map Grid.toRows)
private def box27031_1_gram73_right : Option (Grid 12) := box27031_1_gram73_rightRows.map Grid.ofRows
private theorem box27031_1_gram73_right_eq : splitChild? row27031Orientation.signs box27031_1_gram73_run0 0 0 0 10 (-156737484685074) true = box27031_1_gram73_right := by decide +kernel

private def box27031_1_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram73_left.bind (run row27031Orientation.signs 1 0xa410))).map Grid.toRows)
private def box27031_1_gram74_run0 : Option (Grid 12) := box27031_1_gram74_run0Rows.map Grid.ofRows
private theorem box27031_1_gram74_run0_eq : (box27031_1_gram73_left.bind (run row27031Orientation.signs 1 0xa410)) = box27031_1_gram74_run0 := by decide +kernel

private theorem box27031_1_gram74_run : box27031_1_gram73_left.bind (run row27031Orientation.signs 1 0xa410) = box27031_1_gram74_run0 :=
  box27031_1_gram74_run0_eq

private def box27031_1_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram74_run0 0 0 0 7 (157065249771694) false).map Grid.toRows)
private def box27031_1_gram74_left : Option (Grid 12) := box27031_1_gram74_leftRows.map Grid.ofRows
private theorem box27031_1_gram74_left_eq : splitChild? row27031Orientation.signs box27031_1_gram74_run0 0 0 0 7 (157065249771694) false = box27031_1_gram74_left := by decide +kernel

private def box27031_1_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram74_run0 0 0 0 7 (157065249771694) true).map Grid.toRows)
private def box27031_1_gram74_right : Option (Grid 12) := box27031_1_gram74_rightRows.map Grid.ofRows
private theorem box27031_1_gram74_right_eq : splitChild? row27031Orientation.signs box27031_1_gram74_run0 0 0 0 7 (157065249771694) true = box27031_1_gram74_right := by decide +kernel

private def box27031_1_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram74_left.bind (run row27031Orientation.signs 2 0xa320a270))).map Grid.toRows)
private def box27031_1_gram75_run0 : Option (Grid 12) := box27031_1_gram75_run0Rows.map Grid.ofRows
private theorem box27031_1_gram75_run0_eq : (box27031_1_gram74_left.bind (run row27031Orientation.signs 2 0xa320a270)) = box27031_1_gram75_run0 := by decide +kernel

private theorem box27031_1_gram75_run : box27031_1_gram74_left.bind (run row27031Orientation.signs 2 0xa320a270) = box27031_1_gram75_run0 :=
  box27031_1_gram75_run0_eq

private def box27031_1_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram75_run0 0 0 4 7 (-157065249771695) false).map Grid.toRows)
private def box27031_1_gram75_left : Option (Grid 12) := box27031_1_gram75_leftRows.map Grid.ofRows
private theorem box27031_1_gram75_left_eq : splitChild? row27031Orientation.signs box27031_1_gram75_run0 0 0 4 7 (-157065249771695) false = box27031_1_gram75_left := by decide +kernel

private def box27031_1_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram75_run0 0 0 4 7 (-157065249771695) true).map Grid.toRows)
private def box27031_1_gram75_right : Option (Grid 12) := box27031_1_gram75_rightRows.map Grid.ofRows
private theorem box27031_1_gram75_right_eq : splitChild? row27031Orientation.signs box27031_1_gram75_run0 0 0 4 7 (-157065249771695) true = box27031_1_gram75_right := by decide +kernel

private def box27031_1_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram75_left.bind (run row27031Orientation.signs 3 0x917471947140))).map Grid.toRows)
private def box27031_1_gram76_run0 : Option (Grid 12) := box27031_1_gram76_run0Rows.map Grid.ofRows
private theorem box27031_1_gram76_run0_eq : (box27031_1_gram75_left.bind (run row27031Orientation.signs 3 0x917471947140)) = box27031_1_gram76_run0 := by decide +kernel

private theorem box27031_1_gram76_run : box27031_1_gram75_left.bind (run row27031Orientation.signs 3 0x917471947140) = box27031_1_gram76_run0 :=
  box27031_1_gram76_run0_eq

private def box27031_1_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram76_run0 0 0 0 10 (-180632119818727) false).map Grid.toRows)
private def box27031_1_gram76_left : Option (Grid 12) := box27031_1_gram76_leftRows.map Grid.ofRows
private theorem box27031_1_gram76_left_eq : splitChild? row27031Orientation.signs box27031_1_gram76_run0 0 0 0 10 (-180632119818727) false = box27031_1_gram76_left := by decide +kernel

private def box27031_1_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram76_run0 0 0 0 10 (-180632119818727) true).map Grid.toRows)
private def box27031_1_gram76_right : Option (Grid 12) := box27031_1_gram76_rightRows.map Grid.ofRows
private theorem box27031_1_gram76_right_eq : splitChild? row27031Orientation.signs box27031_1_gram76_run0 0 0 0 10 (-180632119818727) true = box27031_1_gram76_right := by decide +kernel

private def box27031_1_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram76_left.bind (run row27031Orientation.signs 1 0xa150))).map Grid.toRows)
private def box27031_1_gram77_run0 : Option (Grid 12) := box27031_1_gram77_run0Rows.map Grid.ofRows
private theorem box27031_1_gram77_run0_eq : (box27031_1_gram76_left.bind (run row27031Orientation.signs 1 0xa150)) = box27031_1_gram77_run0 := by decide +kernel

private theorem box27031_1_gram77_run : box27031_1_gram76_left.bind (run row27031Orientation.signs 1 0xa150) = box27031_1_gram77_run0 :=
  box27031_1_gram77_run0_eq

def box27031_1_gram77 : Tree 12 := .close 1 0xa150
private theorem box27031_1_gram77_checked : box27031_1_gram77.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram76_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram77_run (by decide +kernel)

private def box27031_1_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram76_right.bind (run row27031Orientation.signs 23 0x2140213032104297214392a132402130421021433240429792a142312130a97132a0a130a32042a7a270a230a310))).map Grid.toRows)
private def box27031_1_gram78_run0 : Option (Grid 12) := box27031_1_gram78_run0Rows.map Grid.ofRows
private theorem box27031_1_gram78_run0_eq : (box27031_1_gram76_right.bind (run row27031Orientation.signs 23 0x2140213032104297214392a132402130421021433240429792a142312130a97132a0a130a32042a7a270a230a310)) = box27031_1_gram78_run0 := by decide +kernel

private theorem box27031_1_gram78_run : box27031_1_gram76_right.bind (run row27031Orientation.signs 23 0x2140213032104297214392a132402130421021433240429792a142312130a97132a0a130a32042a7a270a230a310) = box27031_1_gram78_run0 :=
  box27031_1_gram78_run0_eq

def box27031_1_gram78 : Tree 12 := .close 23 0x2140213032104297214392a132402130421021433240429792a142312130a97132a0a130a32042a7a270a230a310
private theorem box27031_1_gram78_checked : box27031_1_gram78.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram76_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram78_run (by decide +kernel)

def box27031_1_gram76 : Tree 12 := .split 3 0x917471947140 0 10 (-180632119818727) box27031_1_gram77 box27031_1_gram78
private theorem box27031_1_gram76_checked : box27031_1_gram76.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram75_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram76_run box27031_1_gram76_left_eq box27031_1_gram76_right_eq box27031_1_gram77_checked box27031_1_gram78_checked

private theorem box27031_1_gram79_run : box27031_1_gram75_right.bind (run row27031Orientation.signs 0 0x0) = box27031_1_gram75_right :=
  run_from_zero row27031Orientation.signs 0 box27031_1_gram75_right

private def box27031_1_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram75_right 0 0 0 10 (-180632119818727) false).map Grid.toRows)
private def box27031_1_gram79_left : Option (Grid 12) := box27031_1_gram79_leftRows.map Grid.ofRows
private theorem box27031_1_gram79_left_eq : splitChild? row27031Orientation.signs box27031_1_gram75_right 0 0 0 10 (-180632119818727) false = box27031_1_gram79_left := by decide +kernel

private def box27031_1_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram75_right 0 0 0 10 (-180632119818727) true).map Grid.toRows)
private def box27031_1_gram79_right : Option (Grid 12) := box27031_1_gram79_rightRows.map Grid.ofRows
private theorem box27031_1_gram79_right_eq : splitChild? row27031Orientation.signs box27031_1_gram75_right 0 0 0 10 (-180632119818727) true = box27031_1_gram79_right := by decide +kernel

private def box27031_1_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram79_left.bind (run row27031Orientation.signs 1 0xa150))).map Grid.toRows)
private def box27031_1_gram80_run0 : Option (Grid 12) := box27031_1_gram80_run0Rows.map Grid.ofRows
private theorem box27031_1_gram80_run0_eq : (box27031_1_gram79_left.bind (run row27031Orientation.signs 1 0xa150)) = box27031_1_gram80_run0 := by decide +kernel

private theorem box27031_1_gram80_run : box27031_1_gram79_left.bind (run row27031Orientation.signs 1 0xa150) = box27031_1_gram80_run0 :=
  box27031_1_gram80_run0_eq

def box27031_1_gram80 : Tree 12 := .close 1 0xa150
private theorem box27031_1_gram80_checked : box27031_1_gram80.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram79_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram80_run (by decide +kernel)

private def box27031_1_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram79_right.bind (run row27031Orientation.signs 13 0x7042423132a042302130a32042a732a0a470a270a430a230a310))).map Grid.toRows)
private def box27031_1_gram81_run0 : Option (Grid 12) := box27031_1_gram81_run0Rows.map Grid.ofRows
private theorem box27031_1_gram81_run0_eq : (box27031_1_gram79_right.bind (run row27031Orientation.signs 13 0x7042423132a042302130a32042a732a0a470a270a430a230a310)) = box27031_1_gram81_run0 := by decide +kernel

private theorem box27031_1_gram81_run : box27031_1_gram79_right.bind (run row27031Orientation.signs 13 0x7042423132a042302130a32042a732a0a470a270a430a230a310) = box27031_1_gram81_run0 :=
  box27031_1_gram81_run0_eq

def box27031_1_gram81 : Tree 12 := .close 13 0x7042423132a042302130a32042a732a0a470a270a430a230a310
private theorem box27031_1_gram81_checked : box27031_1_gram81.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram79_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram81_run (by decide +kernel)

def box27031_1_gram79 : Tree 12 := .split 0 0x0 0 10 (-180632119818727) box27031_1_gram80 box27031_1_gram81
private theorem box27031_1_gram79_checked : box27031_1_gram79.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram75_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram79_run box27031_1_gram79_left_eq box27031_1_gram79_right_eq box27031_1_gram80_checked box27031_1_gram81_checked

def box27031_1_gram75 : Tree 12 := .split 2 0xa320a270 4 7 (-157065249771695) box27031_1_gram76 box27031_1_gram79
private theorem box27031_1_gram75_checked : box27031_1_gram75.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram74_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram75_run box27031_1_gram75_left_eq box27031_1_gram75_right_eq box27031_1_gram76_checked box27031_1_gram79_checked

private def box27031_1_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram74_right.bind (run row27031Orientation.signs 11 0x2130321021a7a230a341a431a130a320a27071307320))).map Grid.toRows)
private def box27031_1_gram82_run0 : Option (Grid 12) := box27031_1_gram82_run0Rows.map Grid.ofRows
private theorem box27031_1_gram82_run0_eq : (box27031_1_gram74_right.bind (run row27031Orientation.signs 11 0x2130321021a7a230a341a431a130a320a27071307320)) = box27031_1_gram82_run0 := by decide +kernel

private theorem box27031_1_gram82_run : box27031_1_gram74_right.bind (run row27031Orientation.signs 11 0x2130321021a7a230a341a431a130a320a27071307320) = box27031_1_gram82_run0 :=
  box27031_1_gram82_run0_eq

private def box27031_1_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram82_run0 0 0 4 7 (-157065249771695) false).map Grid.toRows)
private def box27031_1_gram82_left : Option (Grid 12) := box27031_1_gram82_leftRows.map Grid.ofRows
private theorem box27031_1_gram82_left_eq : splitChild? row27031Orientation.signs box27031_1_gram82_run0 0 0 4 7 (-157065249771695) false = box27031_1_gram82_left := by decide +kernel

private def box27031_1_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram82_run0 0 0 4 7 (-157065249771695) true).map Grid.toRows)
private def box27031_1_gram82_right : Option (Grid 12) := box27031_1_gram82_rightRows.map Grid.ofRows
private theorem box27031_1_gram82_right_eq : splitChild? row27031Orientation.signs box27031_1_gram82_run0 0 0 4 7 (-157065249771695) true = box27031_1_gram82_right := by decide +kernel

private def box27031_1_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram82_left.bind (run row27031Orientation.signs 21 0x2140213042104297214392a1324042979174a27392a1a97142312130321021a771949174427373407140))).map Grid.toRows)
private def box27031_1_gram83_run0 : Option (Grid 12) := box27031_1_gram83_run0Rows.map Grid.ofRows
private theorem box27031_1_gram83_run0_eq : (box27031_1_gram82_left.bind (run row27031Orientation.signs 21 0x2140213042104297214392a1324042979174a27392a1a97142312130321021a771949174427373407140)) = box27031_1_gram83_run0 := by decide +kernel

private theorem box27031_1_gram83_run : box27031_1_gram82_left.bind (run row27031Orientation.signs 21 0x2140213042104297214392a1324042979174a27392a1a97142312130321021a771949174427373407140) = box27031_1_gram83_run0 :=
  box27031_1_gram83_run0_eq

def box27031_1_gram83 : Tree 12 := .close 21 0x2140213042104297214392a1324042979174a27392a1a97142312130321021a771949174427373407140
private theorem box27031_1_gram83_checked : box27031_1_gram83.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram82_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram83_run (by decide +kernel)

private def box27031_1_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram82_right.bind (run row27031Orientation.signs 11 0x3120214332414231214042302130321042a721a77140))).map Grid.toRows)
private def box27031_1_gram84_run0 : Option (Grid 12) := box27031_1_gram84_run0Rows.map Grid.ofRows
private theorem box27031_1_gram84_run0_eq : (box27031_1_gram82_right.bind (run row27031Orientation.signs 11 0x3120214332414231214042302130321042a721a77140)) = box27031_1_gram84_run0 := by decide +kernel

private theorem box27031_1_gram84_run : box27031_1_gram82_right.bind (run row27031Orientation.signs 11 0x3120214332414231214042302130321042a721a77140) = box27031_1_gram84_run0 :=
  box27031_1_gram84_run0_eq

def box27031_1_gram84 : Tree 12 := .close 11 0x3120214332414231214042302130321042a721a77140
private theorem box27031_1_gram84_checked : box27031_1_gram84.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram82_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram84_run (by decide +kernel)

def box27031_1_gram82 : Tree 12 := .split 11 0x2130321021a7a230a341a431a130a320a27071307320 4 7 (-157065249771695) box27031_1_gram83 box27031_1_gram84
private theorem box27031_1_gram82_checked : box27031_1_gram82.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram74_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram82_run box27031_1_gram82_left_eq box27031_1_gram82_right_eq box27031_1_gram83_checked box27031_1_gram84_checked

def box27031_1_gram74 : Tree 12 := .split 1 0xa410 0 7 (157065249771694) box27031_1_gram75 box27031_1_gram82
private theorem box27031_1_gram74_checked : box27031_1_gram74.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram73_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram74_run box27031_1_gram74_left_eq box27031_1_gram74_right_eq box27031_1_gram75_checked box27031_1_gram82_checked

private theorem box27031_1_gram85_run : box27031_1_gram73_right.bind (run row27031Orientation.signs 0 0x0) = box27031_1_gram73_right :=
  run_from_zero row27031Orientation.signs 0 box27031_1_gram73_right

private def box27031_1_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram73_right 0 0 0 7 (157065249771694) false).map Grid.toRows)
private def box27031_1_gram85_left : Option (Grid 12) := box27031_1_gram85_leftRows.map Grid.ofRows
private theorem box27031_1_gram85_left_eq : splitChild? row27031Orientation.signs box27031_1_gram73_right 0 0 0 7 (157065249771694) false = box27031_1_gram85_left := by decide +kernel

private def box27031_1_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram73_right 0 0 0 7 (157065249771694) true).map Grid.toRows)
private def box27031_1_gram85_right : Option (Grid 12) := box27031_1_gram85_rightRows.map Grid.ofRows
private theorem box27031_1_gram85_right_eq : splitChild? row27031Orientation.signs box27031_1_gram73_right 0 0 0 7 (157065249771694) true = box27031_1_gram85_right := by decide +kernel

private theorem box27031_1_gram86_run : box27031_1_gram85_left.bind (run row27031Orientation.signs 0 0x0) = box27031_1_gram85_left :=
  run_from_zero row27031Orientation.signs 0 box27031_1_gram85_left

private def box27031_1_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram85_left 0 0 4 7 (-157065249771695) false).map Grid.toRows)
private def box27031_1_gram86_left : Option (Grid 12) := box27031_1_gram86_leftRows.map Grid.ofRows
private theorem box27031_1_gram86_left_eq : splitChild? row27031Orientation.signs box27031_1_gram85_left 0 0 4 7 (-157065249771695) false = box27031_1_gram86_left := by decide +kernel

private def box27031_1_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram85_left 0 0 4 7 (-157065249771695) true).map Grid.toRows)
private def box27031_1_gram86_right : Option (Grid 12) := box27031_1_gram86_rightRows.map Grid.ofRows
private theorem box27031_1_gram86_right_eq : splitChild? row27031Orientation.signs box27031_1_gram85_left 0 0 4 7 (-157065249771695) true = box27031_1_gram86_right := by decide +kernel

private def box27031_1_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram86_left.bind (run row27031Orientation.signs 5 0x9174a497429771947140))).map Grid.toRows)
private def box27031_1_gram87_run0 : Option (Grid 12) := box27031_1_gram87_run0Rows.map Grid.ofRows
private theorem box27031_1_gram87_run0_eq : (box27031_1_gram86_left.bind (run row27031Orientation.signs 5 0x9174a497429771947140)) = box27031_1_gram87_run0 := by decide +kernel

private theorem box27031_1_gram87_run : box27031_1_gram86_left.bind (run row27031Orientation.signs 5 0x9174a497429771947140) = box27031_1_gram87_run0 :=
  box27031_1_gram87_run0_eq

private def box27031_1_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram87_run0 0 0 0 10 (-132842849551421) false).map Grid.toRows)
private def box27031_1_gram87_left : Option (Grid 12) := box27031_1_gram87_leftRows.map Grid.ofRows
private theorem box27031_1_gram87_left_eq : splitChild? row27031Orientation.signs box27031_1_gram87_run0 0 0 0 10 (-132842849551421) false = box27031_1_gram87_left := by decide +kernel

private def box27031_1_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram87_run0 0 0 0 10 (-132842849551421) true).map Grid.toRows)
private def box27031_1_gram87_right : Option (Grid 12) := box27031_1_gram87_rightRows.map Grid.ofRows
private theorem box27031_1_gram87_right_eq : splitChild? row27031Orientation.signs box27031_1_gram87_run0 0 0 0 10 (-132842849551421) true = box27031_1_gram87_right := by decide +kernel

private def box27031_1_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram87_left.bind (run row27031Orientation.signs 5 0x213032a0a130a320a270))).map Grid.toRows)
private def box27031_1_gram88_run0 : Option (Grid 12) := box27031_1_gram88_run0Rows.map Grid.ofRows
private theorem box27031_1_gram88_run0_eq : (box27031_1_gram87_left.bind (run row27031Orientation.signs 5 0x213032a0a130a320a270)) = box27031_1_gram88_run0 := by decide +kernel

private theorem box27031_1_gram88_run : box27031_1_gram87_left.bind (run row27031Orientation.signs 5 0x213032a0a130a320a270) = box27031_1_gram88_run0 :=
  box27031_1_gram88_run0_eq

private def box27031_1_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram88_run0 0 0 0 7 (133334497181351) false).map Grid.toRows)
private def box27031_1_gram88_left : Option (Grid 12) := box27031_1_gram88_leftRows.map Grid.ofRows
private theorem box27031_1_gram88_left_eq : splitChild? row27031Orientation.signs box27031_1_gram88_run0 0 0 0 7 (133334497181351) false = box27031_1_gram88_left := by decide +kernel

private def box27031_1_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram88_run0 0 0 0 7 (133334497181351) true).map Grid.toRows)
private def box27031_1_gram88_right : Option (Grid 12) := box27031_1_gram88_rightRows.map Grid.ofRows
private theorem box27031_1_gram88_right_eq : splitChild? row27031Orientation.signs box27031_1_gram88_run0 0 0 0 7 (133334497181351) true = box27031_1_gram88_right := by decide +kernel

private def box27031_1_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram88_left.bind (run row27031Orientation.signs 22 0x21402130421032104297214392a1a9713240429791a492a1a9714231a430a1302130a32032a0a370a2707140))).map Grid.toRows)
private def box27031_1_gram89_run0 : Option (Grid 12) := box27031_1_gram89_run0Rows.map Grid.ofRows
private theorem box27031_1_gram89_run0_eq : (box27031_1_gram88_left.bind (run row27031Orientation.signs 22 0x21402130421032104297214392a1a9713240429791a492a1a9714231a430a1302130a32032a0a370a2707140)) = box27031_1_gram89_run0 := by decide +kernel

private theorem box27031_1_gram89_run : box27031_1_gram88_left.bind (run row27031Orientation.signs 22 0x21402130421032104297214392a1a9713240429791a492a1a9714231a430a1302130a32032a0a370a2707140) = box27031_1_gram89_run0 :=
  box27031_1_gram89_run0_eq

def box27031_1_gram89 : Tree 12 := .close 22 0x21402130421032104297214392a1a9713240429791a492a1a9714231a430a1302130a32032a0a370a2707140
private theorem box27031_1_gram89_checked : box27031_1_gram89.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram88_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram89_run (by decide +kernel)

private def box27031_1_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram88_right.bind (run row27031Orientation.signs 19 0x2140213042104297214392a1a9713240a1204297917492a1a9714231a2703270734071407320))).map Grid.toRows)
private def box27031_1_gram90_run0 : Option (Grid 12) := box27031_1_gram90_run0Rows.map Grid.ofRows
private theorem box27031_1_gram90_run0_eq : (box27031_1_gram88_right.bind (run row27031Orientation.signs 19 0x2140213042104297214392a1a9713240a1204297917492a1a9714231a2703270734071407320)) = box27031_1_gram90_run0 := by decide +kernel

private theorem box27031_1_gram90_run : box27031_1_gram88_right.bind (run row27031Orientation.signs 19 0x2140213042104297214392a1a9713240a1204297917492a1a9714231a2703270734071407320) = box27031_1_gram90_run0 :=
  box27031_1_gram90_run0_eq

def box27031_1_gram90 : Tree 12 := .close 19 0x2140213042104297214392a1a9713240a1204297917492a1a9714231a2703270734071407320
private theorem box27031_1_gram90_checked : box27031_1_gram90.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram88_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram90_run (by decide +kernel)

def box27031_1_gram88 : Tree 12 := .split 5 0x213032a0a130a320a270 0 7 (133334497181351) box27031_1_gram89 box27031_1_gram90
private theorem box27031_1_gram88_checked : box27031_1_gram88.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram87_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram88_run box27031_1_gram88_left_eq box27031_1_gram88_right_eq box27031_1_gram89_checked box27031_1_gram90_checked

private def box27031_1_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram87_right.bind (run row27031Orientation.signs 6 0x213032a0a130a320a270a340))).map Grid.toRows)
private def box27031_1_gram91_run0 : Option (Grid 12) := box27031_1_gram91_run0Rows.map Grid.ofRows
private theorem box27031_1_gram91_run0_eq : (box27031_1_gram87_right.bind (run row27031Orientation.signs 6 0x213032a0a130a320a270a340)) = box27031_1_gram91_run0 := by decide +kernel

private theorem box27031_1_gram91_run : box27031_1_gram87_right.bind (run row27031Orientation.signs 6 0x213032a0a130a320a270a340) = box27031_1_gram91_run0 :=
  box27031_1_gram91_run0_eq

private def box27031_1_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram91_run0 0 0 0 7 (133334497181351) false).map Grid.toRows)
private def box27031_1_gram91_left : Option (Grid 12) := box27031_1_gram91_leftRows.map Grid.ofRows
private theorem box27031_1_gram91_left_eq : splitChild? row27031Orientation.signs box27031_1_gram91_run0 0 0 0 7 (133334497181351) false = box27031_1_gram91_left := by decide +kernel

private def box27031_1_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram91_run0 0 0 0 7 (133334497181351) true).map Grid.toRows)
private def box27031_1_gram91_right : Option (Grid 12) := box27031_1_gram91_rightRows.map Grid.ofRows
private theorem box27031_1_gram91_right_eq : splitChild? row27031Orientation.signs box27031_1_gram91_run0 0 0 0 7 (133334497181351) true = box27031_1_gram91_right := by decide +kernel

private def box27031_1_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram91_left.bind (run row27031Orientation.signs 17 0x31202140421021433240429792a1a971423132a0a1302130a320917432a0a2707140))).map Grid.toRows)
private def box27031_1_gram92_run0 : Option (Grid 12) := box27031_1_gram92_run0Rows.map Grid.ofRows
private theorem box27031_1_gram92_run0_eq : (box27031_1_gram91_left.bind (run row27031Orientation.signs 17 0x31202140421021433240429792a1a971423132a0a1302130a320917432a0a2707140)) = box27031_1_gram92_run0 := by decide +kernel

private theorem box27031_1_gram92_run : box27031_1_gram91_left.bind (run row27031Orientation.signs 17 0x31202140421021433240429792a1a971423132a0a1302130a320917432a0a2707140) = box27031_1_gram92_run0 :=
  box27031_1_gram92_run0_eq

def box27031_1_gram92 : Tree 12 := .close 17 0x31202140421021433240429792a1a971423132a0a1302130a320917432a0a2707140
private theorem box27031_1_gram92_checked : box27031_1_gram92.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram91_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram92_run (by decide +kernel)

private def box27031_1_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram91_right.bind (run row27031Orientation.signs 20 0x214021304210429792a42143a97142313240a4304297917492a1a971423132a0a370a27071407320))).map Grid.toRows)
private def box27031_1_gram93_run0 : Option (Grid 12) := box27031_1_gram93_run0Rows.map Grid.ofRows
private theorem box27031_1_gram93_run0_eq : (box27031_1_gram91_right.bind (run row27031Orientation.signs 20 0x214021304210429792a42143a97142313240a4304297917492a1a971423132a0a370a27071407320)) = box27031_1_gram93_run0 := by decide +kernel

private theorem box27031_1_gram93_run : box27031_1_gram91_right.bind (run row27031Orientation.signs 20 0x214021304210429792a42143a97142313240a4304297917492a1a971423132a0a370a27071407320) = box27031_1_gram93_run0 :=
  box27031_1_gram93_run0_eq

def box27031_1_gram93 : Tree 12 := .close 20 0x214021304210429792a42143a97142313240a4304297917492a1a971423132a0a370a27071407320
private theorem box27031_1_gram93_checked : box27031_1_gram93.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram91_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram93_run (by decide +kernel)

def box27031_1_gram91 : Tree 12 := .split 6 0x213032a0a130a320a270a340 0 7 (133334497181351) box27031_1_gram92 box27031_1_gram93
private theorem box27031_1_gram91_checked : box27031_1_gram91.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram87_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram91_run box27031_1_gram91_left_eq box27031_1_gram91_right_eq box27031_1_gram92_checked box27031_1_gram93_checked

def box27031_1_gram87 : Tree 12 := .split 5 0x9174a497429771947140 0 10 (-132842849551421) box27031_1_gram88 box27031_1_gram91
private theorem box27031_1_gram87_checked : box27031_1_gram87.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram86_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram87_run box27031_1_gram87_left_eq box27031_1_gram87_right_eq box27031_1_gram88_checked box27031_1_gram91_checked

private theorem box27031_1_gram94_run : box27031_1_gram86_right.bind (run row27031Orientation.signs 0 0x0) = box27031_1_gram86_right :=
  run_from_zero row27031Orientation.signs 0 box27031_1_gram86_right

private def box27031_1_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram86_right 0 0 0 10 (-132842849551421) false).map Grid.toRows)
private def box27031_1_gram94_left : Option (Grid 12) := box27031_1_gram94_leftRows.map Grid.ofRows
private theorem box27031_1_gram94_left_eq : splitChild? row27031Orientation.signs box27031_1_gram86_right 0 0 0 10 (-132842849551421) false = box27031_1_gram94_left := by decide +kernel

private def box27031_1_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram86_right 0 0 0 10 (-132842849551421) true).map Grid.toRows)
private def box27031_1_gram94_right : Option (Grid 12) := box27031_1_gram94_rightRows.map Grid.ofRows
private theorem box27031_1_gram94_right_eq : splitChild? row27031Orientation.signs box27031_1_gram86_right 0 0 0 10 (-132842849551421) true = box27031_1_gram94_right := by decide +kernel

private def box27031_1_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram94_left.bind (run row27031Orientation.signs 4 0x73a0a130a410a310))).map Grid.toRows)
private def box27031_1_gram95_run0 : Option (Grid 12) := box27031_1_gram95_run0Rows.map Grid.ofRows
private theorem box27031_1_gram95_run0_eq : (box27031_1_gram94_left.bind (run row27031Orientation.signs 4 0x73a0a130a410a310)) = box27031_1_gram95_run0 := by decide +kernel

private theorem box27031_1_gram95_run : box27031_1_gram94_left.bind (run row27031Orientation.signs 4 0x73a0a130a410a310) = box27031_1_gram95_run0 :=
  box27031_1_gram95_run0_eq

private def box27031_1_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram95_run0 0 0 0 7 (133334497181351) false).map Grid.toRows)
private def box27031_1_gram95_left : Option (Grid 12) := box27031_1_gram95_leftRows.map Grid.ofRows
private theorem box27031_1_gram95_left_eq : splitChild? row27031Orientation.signs box27031_1_gram95_run0 0 0 0 7 (133334497181351) false = box27031_1_gram95_left := by decide +kernel

private def box27031_1_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram95_run0 0 0 0 7 (133334497181351) true).map Grid.toRows)
private def box27031_1_gram95_right : Option (Grid 12) := box27031_1_gram95_rightRows.map Grid.ofRows
private theorem box27031_1_gram95_right_eq : splitChild? row27031Orientation.signs box27031_1_gram95_run0 0 0 0 7 (133334497181351) true = box27031_1_gram95_right := by decide +kernel

private def box27031_1_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram95_left.bind (run row27031Orientation.signs 4 0xa471a47071407130))).map Grid.toRows)
private def box27031_1_gram96_run0 : Option (Grid 12) := box27031_1_gram96_run0Rows.map Grid.ofRows
private theorem box27031_1_gram96_run0_eq : (box27031_1_gram95_left.bind (run row27031Orientation.signs 4 0xa471a47071407130)) = box27031_1_gram96_run0 := by decide +kernel

private theorem box27031_1_gram96_run : box27031_1_gram95_left.bind (run row27031Orientation.signs 4 0xa471a47071407130) = box27031_1_gram96_run0 :=
  box27031_1_gram96_run0_eq

def box27031_1_gram96 : Tree 12 := .close 4 0xa471a47071407130
private theorem box27031_1_gram96_checked : box27031_1_gram96.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram95_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram96_run (by decide +kernel)

private def box27031_1_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram95_right.bind (run row27031Orientation.signs 15 0xa094a974a074907292a1a971a470a4309174a370a2707340714071307320))).map Grid.toRows)
private def box27031_1_gram97_run0 : Option (Grid 12) := box27031_1_gram97_run0Rows.map Grid.ofRows
private theorem box27031_1_gram97_run0_eq : (box27031_1_gram95_right.bind (run row27031Orientation.signs 15 0xa094a974a074907292a1a971a470a4309174a370a2707340714071307320)) = box27031_1_gram97_run0 := by decide +kernel

private theorem box27031_1_gram97_run : box27031_1_gram95_right.bind (run row27031Orientation.signs 15 0xa094a974a074907292a1a971a470a4309174a370a2707340714071307320) = box27031_1_gram97_run0 :=
  box27031_1_gram97_run0_eq

def box27031_1_gram97 : Tree 12 := .close 15 0xa094a974a074907292a1a971a470a4309174a370a2707340714071307320
private theorem box27031_1_gram97_checked : box27031_1_gram97.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram95_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram97_run (by decide +kernel)

def box27031_1_gram95 : Tree 12 := .split 4 0x73a0a130a410a310 0 7 (133334497181351) box27031_1_gram96 box27031_1_gram97
private theorem box27031_1_gram95_checked : box27031_1_gram95.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram94_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram95_run box27031_1_gram95_left_eq box27031_1_gram95_right_eq box27031_1_gram96_checked box27031_1_gram97_checked

private def box27031_1_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram94_right.bind (run row27031Orientation.signs 8 0x42312130423073a032a0a270a410a310))).map Grid.toRows)
private def box27031_1_gram98_run0 : Option (Grid 12) := box27031_1_gram98_run0Rows.map Grid.ofRows
private theorem box27031_1_gram98_run0_eq : (box27031_1_gram94_right.bind (run row27031Orientation.signs 8 0x42312130423073a032a0a270a410a310)) = box27031_1_gram98_run0 := by decide +kernel

private theorem box27031_1_gram98_run : box27031_1_gram94_right.bind (run row27031Orientation.signs 8 0x42312130423073a032a0a270a410a310) = box27031_1_gram98_run0 :=
  box27031_1_gram98_run0_eq

private def box27031_1_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram98_run0 0 0 0 7 (133334497181351) false).map Grid.toRows)
private def box27031_1_gram98_left : Option (Grid 12) := box27031_1_gram98_leftRows.map Grid.ofRows
private theorem box27031_1_gram98_left_eq : splitChild? row27031Orientation.signs box27031_1_gram98_run0 0 0 0 7 (133334497181351) false = box27031_1_gram98_left := by decide +kernel

private def box27031_1_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram98_run0 0 0 0 7 (133334497181351) true).map Grid.toRows)
private def box27031_1_gram98_right : Option (Grid 12) := box27031_1_gram98_rightRows.map Grid.ofRows
private theorem box27031_1_gram98_right_eq : splitChild? row27031Orientation.signs box27031_1_gram98_run0 0 0 0 7 (133334497181351) true = box27031_1_gram98_right := by decide +kernel

private def box27031_1_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram98_left.bind (run row27031Orientation.signs 14 0x429792a1a97171402140a1307130a3209174a2704270734071407130))).map Grid.toRows)
private def box27031_1_gram99_run0 : Option (Grid 12) := box27031_1_gram99_run0Rows.map Grid.ofRows
private theorem box27031_1_gram99_run0_eq : (box27031_1_gram98_left.bind (run row27031Orientation.signs 14 0x429792a1a97171402140a1307130a3209174a2704270734071407130)) = box27031_1_gram99_run0 := by decide +kernel

private theorem box27031_1_gram99_run : box27031_1_gram98_left.bind (run row27031Orientation.signs 14 0x429792a1a97171402140a1307130a3209174a2704270734071407130) = box27031_1_gram99_run0 :=
  box27031_1_gram99_run0_eq

def box27031_1_gram99 : Tree 12 := .close 14 0x429792a1a97171402140a1307130a3209174a2704270734071407130
private theorem box27031_1_gram99_checked : box27031_1_gram99.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram98_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram99_run (by decide +kernel)

private def box27031_1_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram98_right.bind (run row27031Orientation.signs 16 0xa094907292a1a971a4707140a430a13071309174a370a2707340714071307320))).map Grid.toRows)
private def box27031_1_gram100_run0 : Option (Grid 12) := box27031_1_gram100_run0Rows.map Grid.ofRows
private theorem box27031_1_gram100_run0_eq : (box27031_1_gram98_right.bind (run row27031Orientation.signs 16 0xa094907292a1a971a4707140a430a13071309174a370a2707340714071307320)) = box27031_1_gram100_run0 := by decide +kernel

private theorem box27031_1_gram100_run : box27031_1_gram98_right.bind (run row27031Orientation.signs 16 0xa094907292a1a971a4707140a430a13071309174a370a2707340714071307320) = box27031_1_gram100_run0 :=
  box27031_1_gram100_run0_eq

def box27031_1_gram100 : Tree 12 := .close 16 0xa094907292a1a971a4707140a430a13071309174a370a2707340714071307320
private theorem box27031_1_gram100_checked : box27031_1_gram100.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram98_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram100_run (by decide +kernel)

def box27031_1_gram98 : Tree 12 := .split 8 0x42312130423073a032a0a270a410a310 0 7 (133334497181351) box27031_1_gram99 box27031_1_gram100
private theorem box27031_1_gram98_checked : box27031_1_gram98.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram94_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram98_run box27031_1_gram98_left_eq box27031_1_gram98_right_eq box27031_1_gram99_checked box27031_1_gram100_checked

def box27031_1_gram94 : Tree 12 := .split 0 0x0 0 10 (-132842849551421) box27031_1_gram95 box27031_1_gram98
private theorem box27031_1_gram94_checked : box27031_1_gram94.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram86_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram94_run box27031_1_gram94_left_eq box27031_1_gram94_right_eq box27031_1_gram95_checked box27031_1_gram98_checked

def box27031_1_gram86 : Tree 12 := .split 0 0x0 4 7 (-157065249771695) box27031_1_gram87 box27031_1_gram94
private theorem box27031_1_gram86_checked : box27031_1_gram86.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram85_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram86_run box27031_1_gram86_left_eq box27031_1_gram86_right_eq box27031_1_gram87_checked box27031_1_gram94_checked

private def box27031_1_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram85_right.bind (run row27031Orientation.signs 2 0xa2707320))).map Grid.toRows)
private def box27031_1_gram101_run0 : Option (Grid 12) := box27031_1_gram101_run0Rows.map Grid.ofRows
private theorem box27031_1_gram101_run0_eq : (box27031_1_gram85_right.bind (run row27031Orientation.signs 2 0xa2707320)) = box27031_1_gram101_run0 := by decide +kernel

private theorem box27031_1_gram101_run : box27031_1_gram85_right.bind (run row27031Orientation.signs 2 0xa2707320) = box27031_1_gram101_run0 :=
  box27031_1_gram101_run0_eq

private def box27031_1_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram101_run0 0 0 4 7 (-157065249771695) false).map Grid.toRows)
private def box27031_1_gram101_left : Option (Grid 12) := box27031_1_gram101_leftRows.map Grid.ofRows
private theorem box27031_1_gram101_left_eq : splitChild? row27031Orientation.signs box27031_1_gram101_run0 0 0 4 7 (-157065249771695) false = box27031_1_gram101_left := by decide +kernel

private def box27031_1_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram101_run0 0 0 4 7 (-157065249771695) true).map Grid.toRows)
private def box27031_1_gram101_right : Option (Grid 12) := box27031_1_gram101_rightRows.map Grid.ofRows
private theorem box27031_1_gram101_right_eq : splitChild? row27031Orientation.signs box27031_1_gram101_run0 0 0 4 7 (-157065249771695) true = box27031_1_gram101_right := by decide +kernel

private def box27031_1_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram101_left.bind (run row27031Orientation.signs 8 0x91742130a49771944270327073407140))).map Grid.toRows)
private def box27031_1_gram102_run0 : Option (Grid 12) := box27031_1_gram102_run0Rows.map Grid.ofRows
private theorem box27031_1_gram102_run0_eq : (box27031_1_gram101_left.bind (run row27031Orientation.signs 8 0x91742130a49771944270327073407140)) = box27031_1_gram102_run0 := by decide +kernel

private theorem box27031_1_gram102_run : box27031_1_gram101_left.bind (run row27031Orientation.signs 8 0x91742130a49771944270327073407140) = box27031_1_gram102_run0 :=
  box27031_1_gram102_run0_eq

private def box27031_1_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram102_run0 0 0 0 10 (-132842849551421) false).map Grid.toRows)
private def box27031_1_gram102_left : Option (Grid 12) := box27031_1_gram102_leftRows.map Grid.ofRows
private theorem box27031_1_gram102_left_eq : splitChild? row27031Orientation.signs box27031_1_gram102_run0 0 0 0 10 (-132842849551421) false = box27031_1_gram102_left := by decide +kernel

private def box27031_1_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram102_run0 0 0 0 10 (-132842849551421) true).map Grid.toRows)
private def box27031_1_gram102_right : Option (Grid 12) := box27031_1_gram102_rightRows.map Grid.ofRows
private theorem box27031_1_gram102_right_eq : splitChild? row27031Orientation.signs box27031_1_gram102_run0 0 0 0 10 (-132842849551421) true = box27031_1_gram102_right := by decide +kernel

private def box27031_1_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram102_left.bind (run row27031Orientation.signs 15 0x432132402140213032104297219792a1a971423132a021a0a270a130a320))).map Grid.toRows)
private def box27031_1_gram103_run0 : Option (Grid 12) := box27031_1_gram103_run0Rows.map Grid.ofRows
private theorem box27031_1_gram103_run0_eq : (box27031_1_gram102_left.bind (run row27031Orientation.signs 15 0x432132402140213032104297219792a1a971423132a021a0a270a130a320)) = box27031_1_gram103_run0 := by decide +kernel

private theorem box27031_1_gram103_run : box27031_1_gram102_left.bind (run row27031Orientation.signs 15 0x432132402140213032104297219792a1a971423132a021a0a270a130a320) = box27031_1_gram103_run0 :=
  box27031_1_gram103_run0_eq

def box27031_1_gram103 : Tree 12 := .close 15 0x432132402140213032104297219792a1a971423132a021a0a270a130a320
private theorem box27031_1_gram103_checked : box27031_1_gram103.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram102_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram103_run (by decide +kernel)

private def box27031_1_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram102_right.bind (run row27031Orientation.signs 14 0x432121402130429792a1a971423132a0a1302130a32032a0a270a340))).map Grid.toRows)
private def box27031_1_gram104_run0 : Option (Grid 12) := box27031_1_gram104_run0Rows.map Grid.ofRows
private theorem box27031_1_gram104_run0_eq : (box27031_1_gram102_right.bind (run row27031Orientation.signs 14 0x432121402130429792a1a971423132a0a1302130a32032a0a270a340)) = box27031_1_gram104_run0 := by decide +kernel

private theorem box27031_1_gram104_run : box27031_1_gram102_right.bind (run row27031Orientation.signs 14 0x432121402130429792a1a971423132a0a1302130a32032a0a270a340) = box27031_1_gram104_run0 :=
  box27031_1_gram104_run0_eq

def box27031_1_gram104 : Tree 12 := .close 14 0x432121402130429792a1a971423132a0a1302130a32032a0a270a340
private theorem box27031_1_gram104_checked : box27031_1_gram104.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram102_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram104_run (by decide +kernel)

def box27031_1_gram102 : Tree 12 := .split 8 0x91742130a49771944270327073407140 0 10 (-132842849551421) box27031_1_gram103 box27031_1_gram104
private theorem box27031_1_gram102_checked : box27031_1_gram102.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram101_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram102_run box27031_1_gram102_left_eq box27031_1_gram102_right_eq box27031_1_gram103_checked box27031_1_gram104_checked

private def box27031_1_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram101_right.bind (run row27031Orientation.signs 2 0x91747140))).map Grid.toRows)
private def box27031_1_gram105_run0 : Option (Grid 12) := box27031_1_gram105_run0Rows.map Grid.ofRows
private theorem box27031_1_gram105_run0_eq : (box27031_1_gram101_right.bind (run row27031Orientation.signs 2 0x91747140)) = box27031_1_gram105_run0 := by decide +kernel

private theorem box27031_1_gram105_run : box27031_1_gram101_right.bind (run row27031Orientation.signs 2 0x91747140) = box27031_1_gram105_run0 :=
  box27031_1_gram105_run0_eq

private def box27031_1_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram105_run0 0 0 0 10 (-132842849551421) false).map Grid.toRows)
private def box27031_1_gram105_left : Option (Grid 12) := box27031_1_gram105_leftRows.map Grid.ofRows
private theorem box27031_1_gram105_left_eq : splitChild? row27031Orientation.signs box27031_1_gram105_run0 0 0 0 10 (-132842849551421) false = box27031_1_gram105_left := by decide +kernel

private def box27031_1_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram105_run0 0 0 0 10 (-132842849551421) true).map Grid.toRows)
private def box27031_1_gram105_right : Option (Grid 12) := box27031_1_gram105_rightRows.map Grid.ofRows
private theorem box27031_1_gram105_right_eq : splitChild? row27031Orientation.signs box27031_1_gram105_run0 0 0 0 10 (-132842849551421) true = box27031_1_gram105_right := by decide +kernel

private def box27031_1_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram105_left.bind (run row27031Orientation.signs 29 0x2140213032104297214392a132402130429792a142313240213042313240429792a142312130a97432a0a4304230a130a32032a0a270a410a310))).map Grid.toRows)
private def box27031_1_gram106_run0 : Option (Grid 12) := box27031_1_gram106_run0Rows.map Grid.ofRows
private theorem box27031_1_gram106_run0_eq : (box27031_1_gram105_left.bind (run row27031Orientation.signs 29 0x2140213032104297214392a132402130429792a142313240213042313240429792a142312130a97432a0a4304230a130a32032a0a270a410a310)) = box27031_1_gram106_run0 := by decide +kernel

private theorem box27031_1_gram106_run : box27031_1_gram105_left.bind (run row27031Orientation.signs 29 0x2140213032104297214392a132402130429792a142313240213042313240429792a142312130a97432a0a4304230a130a32032a0a270a410a310) = box27031_1_gram106_run0 :=
  box27031_1_gram106_run0_eq

def box27031_1_gram106 : Tree 12 := .close 29 0x2140213032104297214392a132402130429792a142313240213042313240429792a142312130a97432a0a4304230a130a32032a0a270a410a310
private theorem box27031_1_gram106_checked : box27031_1_gram106.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram105_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram106_run (by decide +kernel)

private def box27031_1_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram105_right.bind (run row27031Orientation.signs 7 0x4231213032a04230a32032a0a270))).map Grid.toRows)
private def box27031_1_gram107_run0 : Option (Grid 12) := box27031_1_gram107_run0Rows.map Grid.ofRows
private theorem box27031_1_gram107_run0_eq : (box27031_1_gram105_right.bind (run row27031Orientation.signs 7 0x4231213032a04230a32032a0a270)) = box27031_1_gram107_run0 := by decide +kernel

private theorem box27031_1_gram107_run : box27031_1_gram105_right.bind (run row27031Orientation.signs 7 0x4231213032a04230a32032a0a270) = box27031_1_gram107_run0 :=
  box27031_1_gram107_run0_eq

private def box27031_1_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram107_run0 0 0 0 7 (180796002362036) false).map Grid.toRows)
private def box27031_1_gram107_left : Option (Grid 12) := box27031_1_gram107_leftRows.map Grid.ofRows
private theorem box27031_1_gram107_left_eq : splitChild? row27031Orientation.signs box27031_1_gram107_run0 0 0 0 7 (180796002362036) false = box27031_1_gram107_left := by decide +kernel

private def box27031_1_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram107_run0 0 0 0 7 (180796002362036) true).map Grid.toRows)
private def box27031_1_gram107_right : Option (Grid 12) := box27031_1_gram107_rightRows.map Grid.ofRows
private theorem box27031_1_gram107_right_eq : splitChild? row27031Orientation.signs box27031_1_gram107_run0 0 0 0 7 (180796002362036) true = box27031_1_gram107_right := by decide +kernel

private def box27031_1_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram107_left.bind (run row27031Orientation.signs 17 0x7420429792a1a971a1302130a320917432a07130a32032a0a370a270427073407140))).map Grid.toRows)
private def box27031_1_gram108_run0 : Option (Grid 12) := box27031_1_gram108_run0Rows.map Grid.ofRows
private theorem box27031_1_gram108_run0_eq : (box27031_1_gram107_left.bind (run row27031Orientation.signs 17 0x7420429792a1a971a1302130a320917432a07130a32032a0a370a270427073407140)) = box27031_1_gram108_run0 := by decide +kernel

private theorem box27031_1_gram108_run : box27031_1_gram107_left.bind (run row27031Orientation.signs 17 0x7420429792a1a971a1302130a320917432a07130a32032a0a370a270427073407140) = box27031_1_gram108_run0 :=
  box27031_1_gram108_run0_eq

def box27031_1_gram108 : Tree 12 := .close 17 0x7420429792a1a971a1302130a320917432a07130a32032a0a370a270427073407140
private theorem box27031_1_gram108_checked : box27031_1_gram108.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram107_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram108_run (by decide +kernel)

private def box27031_1_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram107_right.bind (run row27031Orientation.signs 14 0x43212140429792a1a971a1302130a3209174a2703270734071307320))).map Grid.toRows)
private def box27031_1_gram109_run0 : Option (Grid 12) := box27031_1_gram109_run0Rows.map Grid.ofRows
private theorem box27031_1_gram109_run0_eq : (box27031_1_gram107_right.bind (run row27031Orientation.signs 14 0x43212140429792a1a971a1302130a3209174a2703270734071307320)) = box27031_1_gram109_run0 := by decide +kernel

private theorem box27031_1_gram109_run : box27031_1_gram107_right.bind (run row27031Orientation.signs 14 0x43212140429792a1a971a1302130a3209174a2703270734071307320) = box27031_1_gram109_run0 :=
  box27031_1_gram109_run0_eq

def box27031_1_gram109 : Tree 12 := .close 14 0x43212140429792a1a971a1302130a3209174a2703270734071307320
private theorem box27031_1_gram109_checked : box27031_1_gram109.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram107_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram109_run (by decide +kernel)

def box27031_1_gram107 : Tree 12 := .split 7 0x4231213032a04230a32032a0a270 0 7 (180796002362036) box27031_1_gram108 box27031_1_gram109
private theorem box27031_1_gram107_checked : box27031_1_gram107.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram105_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram107_run box27031_1_gram107_left_eq box27031_1_gram107_right_eq box27031_1_gram108_checked box27031_1_gram109_checked

def box27031_1_gram105 : Tree 12 := .split 2 0x91747140 0 10 (-132842849551421) box27031_1_gram106 box27031_1_gram107
private theorem box27031_1_gram105_checked : box27031_1_gram105.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram101_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram105_run box27031_1_gram105_left_eq box27031_1_gram105_right_eq box27031_1_gram106_checked box27031_1_gram107_checked

def box27031_1_gram101 : Tree 12 := .split 2 0xa2707320 4 7 (-157065249771695) box27031_1_gram102 box27031_1_gram105
private theorem box27031_1_gram101_checked : box27031_1_gram101.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram85_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram101_run box27031_1_gram101_left_eq box27031_1_gram101_right_eq box27031_1_gram102_checked box27031_1_gram105_checked

def box27031_1_gram85 : Tree 12 := .split 0 0x0 0 7 (157065249771694) box27031_1_gram86 box27031_1_gram101
private theorem box27031_1_gram85_checked : box27031_1_gram85.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram73_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram85_run box27031_1_gram85_left_eq box27031_1_gram85_right_eq box27031_1_gram86_checked box27031_1_gram101_checked

def box27031_1_gram73 : Tree 12 := .split 1 0x7194 0 10 (-156737484685074) box27031_1_gram74 box27031_1_gram85
private theorem box27031_1_gram73_checked : box27031_1_gram73.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram72_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram73_run box27031_1_gram73_left_eq box27031_1_gram73_right_eq box27031_1_gram74_checked box27031_1_gram85_checked

private theorem box27031_1_gram110_run : box27031_1_gram72_right.bind (run row27031Orientation.signs 0 0x0) = box27031_1_gram72_right :=
  run_from_zero row27031Orientation.signs 0 box27031_1_gram72_right

private def box27031_1_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram72_right 0 0 0 10 (-156737484685074) false).map Grid.toRows)
private def box27031_1_gram110_left : Option (Grid 12) := box27031_1_gram110_leftRows.map Grid.ofRows
private theorem box27031_1_gram110_left_eq : splitChild? row27031Orientation.signs box27031_1_gram72_right 0 0 0 10 (-156737484685074) false = box27031_1_gram110_left := by decide +kernel

private def box27031_1_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram72_right 0 0 0 10 (-156737484685074) true).map Grid.toRows)
private def box27031_1_gram110_right : Option (Grid 12) := box27031_1_gram110_rightRows.map Grid.ofRows
private theorem box27031_1_gram110_right_eq : splitChild? row27031Orientation.signs box27031_1_gram72_right 0 0 0 10 (-156737484685074) true = box27031_1_gram110_right := by decide +kernel

private def box27031_1_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram110_left.bind (run row27031Orientation.signs 4 0xa230a341a130a410))).map Grid.toRows)
private def box27031_1_gram111_run0 : Option (Grid 12) := box27031_1_gram111_run0Rows.map Grid.ofRows
private theorem box27031_1_gram111_run0_eq : (box27031_1_gram110_left.bind (run row27031Orientation.signs 4 0xa230a341a130a410)) = box27031_1_gram111_run0 := by decide +kernel

private theorem box27031_1_gram111_run : box27031_1_gram110_left.bind (run row27031Orientation.signs 4 0xa230a341a130a410) = box27031_1_gram111_run0 :=
  box27031_1_gram111_run0_eq

private def box27031_1_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram111_run0 0 0 0 7 (157065249771694) false).map Grid.toRows)
private def box27031_1_gram111_left : Option (Grid 12) := box27031_1_gram111_leftRows.map Grid.ofRows
private theorem box27031_1_gram111_left_eq : splitChild? row27031Orientation.signs box27031_1_gram111_run0 0 0 0 7 (157065249771694) false = box27031_1_gram111_left := by decide +kernel

private def box27031_1_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram111_run0 0 0 0 7 (157065249771694) true).map Grid.toRows)
private def box27031_1_gram111_right : Option (Grid 12) := box27031_1_gram111_rightRows.map Grid.ofRows
private theorem box27031_1_gram111_right_eq : splitChild? row27031Orientation.signs box27031_1_gram111_run0 0 0 0 7 (157065249771694) true = box27031_1_gram111_right := by decide +kernel

private def box27031_1_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram111_left.bind (run row27031Orientation.signs 8 0x73a0a230a130a320a341a470a2707120))).map Grid.toRows)
private def box27031_1_gram112_run0 : Option (Grid 12) := box27031_1_gram112_run0Rows.map Grid.ofRows
private theorem box27031_1_gram112_run0_eq : (box27031_1_gram111_left.bind (run row27031Orientation.signs 8 0x73a0a230a130a320a341a470a2707120)) = box27031_1_gram112_run0 := by decide +kernel

private theorem box27031_1_gram112_run : box27031_1_gram111_left.bind (run row27031Orientation.signs 8 0x73a0a230a130a320a341a470a2707120) = box27031_1_gram112_run0 :=
  box27031_1_gram112_run0_eq

private def box27031_1_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram112_run0 0 0 4 7 (-62142239410325) false).map Grid.toRows)
private def box27031_1_gram112_left : Option (Grid 12) := box27031_1_gram112_leftRows.map Grid.ofRows
private theorem box27031_1_gram112_left_eq : splitChild? row27031Orientation.signs box27031_1_gram112_run0 0 0 4 7 (-62142239410325) false = box27031_1_gram112_left := by decide +kernel

private def box27031_1_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram112_run0 0 0 4 7 (-62142239410325) true).map Grid.toRows)
private def box27031_1_gram112_right : Option (Grid 12) := box27031_1_gram112_rightRows.map Grid.ofRows
private theorem box27031_1_gram112_right_eq : splitChild? row27031Orientation.signs box27031_1_gram112_run0 0 0 4 7 (-62142239410325) true = box27031_1_gram112_right := by decide +kernel

private def box27031_1_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram112_left.bind (run row27031Orientation.signs 5 0x423132402140427042a7))).map Grid.toRows)
private def box27031_1_gram113_run0 : Option (Grid 12) := box27031_1_gram113_run0Rows.map Grid.ofRows
private theorem box27031_1_gram113_run0_eq : (box27031_1_gram112_left.bind (run row27031Orientation.signs 5 0x423132402140427042a7)) = box27031_1_gram113_run0 := by decide +kernel

private theorem box27031_1_gram113_run : box27031_1_gram112_left.bind (run row27031Orientation.signs 5 0x423132402140427042a7) = box27031_1_gram113_run0 :=
  box27031_1_gram113_run0_eq

def box27031_1_gram113 : Tree 12 := .close 5 0x423132402140427042a7
private theorem box27031_1_gram113_checked : box27031_1_gram113.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram112_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram113_run (by decide +kernel)

private def box27031_1_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram112_right.bind (run row27031Orientation.signs 11 0x743173a0a3707140713071a4a471a3417341a4707140))).map Grid.toRows)
private def box27031_1_gram114_run0 : Option (Grid 12) := box27031_1_gram114_run0Rows.map Grid.ofRows
private theorem box27031_1_gram114_run0_eq : (box27031_1_gram112_right.bind (run row27031Orientation.signs 11 0x743173a0a3707140713071a4a471a3417341a4707140)) = box27031_1_gram114_run0 := by decide +kernel

private theorem box27031_1_gram114_run : box27031_1_gram112_right.bind (run row27031Orientation.signs 11 0x743173a0a3707140713071a4a471a3417341a4707140) = box27031_1_gram114_run0 :=
  box27031_1_gram114_run0_eq

def box27031_1_gram114 : Tree 12 := .close 11 0x743173a0a3707140713071a4a471a3417341a4707140
private theorem box27031_1_gram114_checked : box27031_1_gram114.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram112_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram114_run (by decide +kernel)

def box27031_1_gram112 : Tree 12 := .split 8 0x73a0a230a130a320a341a470a2707120 4 7 (-62142239410325) box27031_1_gram113 box27031_1_gram114
private theorem box27031_1_gram112_checked : box27031_1_gram112.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram111_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram112_run box27031_1_gram112_left_eq box27031_1_gram112_right_eq box27031_1_gram113_checked box27031_1_gram114_checked

private def box27031_1_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram111_right.bind (run row27031Orientation.signs 23 0x40323241423132a02140a23042302130a320321042a732402140a2304230742042a7a341a43132a0a130a320a270))).map Grid.toRows)
private def box27031_1_gram115_run0 : Option (Grid 12) := box27031_1_gram115_run0Rows.map Grid.ofRows
private theorem box27031_1_gram115_run0_eq : (box27031_1_gram111_right.bind (run row27031Orientation.signs 23 0x40323241423132a02140a23042302130a320321042a732402140a2304230742042a7a341a43132a0a130a320a270)) = box27031_1_gram115_run0 := by decide +kernel

private theorem box27031_1_gram115_run : box27031_1_gram111_right.bind (run row27031Orientation.signs 23 0x40323241423132a02140a23042302130a320321042a732402140a2304230742042a7a341a43132a0a130a320a270) = box27031_1_gram115_run0 :=
  box27031_1_gram115_run0_eq

def box27031_1_gram115 : Tree 12 := .close 23 0x40323241423132a02140a23042302130a320321042a732402140a2304230742042a7a341a43132a0a130a320a270
private theorem box27031_1_gram115_checked : box27031_1_gram115.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram111_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram115_run (by decide +kernel)

def box27031_1_gram111 : Tree 12 := .split 4 0xa230a341a130a410 0 7 (157065249771694) box27031_1_gram112 box27031_1_gram115
private theorem box27031_1_gram111_checked : box27031_1_gram111.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram110_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram111_run box27031_1_gram111_left_eq box27031_1_gram111_right_eq box27031_1_gram112_checked box27031_1_gram115_checked

private def box27031_1_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram110_right.bind (run row27031Orientation.signs 1 0xa410))).map Grid.toRows)
private def box27031_1_gram116_run0 : Option (Grid 12) := box27031_1_gram116_run0Rows.map Grid.ofRows
private theorem box27031_1_gram116_run0_eq : (box27031_1_gram110_right.bind (run row27031Orientation.signs 1 0xa410)) = box27031_1_gram116_run0 := by decide +kernel

private theorem box27031_1_gram116_run : box27031_1_gram110_right.bind (run row27031Orientation.signs 1 0xa410) = box27031_1_gram116_run0 :=
  box27031_1_gram116_run0_eq

private def box27031_1_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram116_run0 0 0 0 7 (157065249771694) false).map Grid.toRows)
private def box27031_1_gram116_left : Option (Grid 12) := box27031_1_gram116_leftRows.map Grid.ofRows
private theorem box27031_1_gram116_left_eq : splitChild? row27031Orientation.signs box27031_1_gram116_run0 0 0 0 7 (157065249771694) false = box27031_1_gram116_left := by decide +kernel

private def box27031_1_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram116_run0 0 0 0 7 (157065249771694) true).map Grid.toRows)
private def box27031_1_gram116_right : Option (Grid 12) := box27031_1_gram116_rightRows.map Grid.ofRows
private theorem box27031_1_gram116_right_eq : splitChild? row27031Orientation.signs box27031_1_gram116_run0 0 0 0 7 (157065249771694) true = box27031_1_gram116_right := by decide +kernel

private def box27031_1_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram116_left.bind (run row27031Orientation.signs 3 0x7120a2707340))).map Grid.toRows)
private def box27031_1_gram117_run0 : Option (Grid 12) := box27031_1_gram117_run0Rows.map Grid.ofRows
private theorem box27031_1_gram117_run0_eq : (box27031_1_gram116_left.bind (run row27031Orientation.signs 3 0x7120a2707340)) = box27031_1_gram117_run0 := by decide +kernel

private theorem box27031_1_gram117_run : box27031_1_gram116_left.bind (run row27031Orientation.signs 3 0x7120a2707340) = box27031_1_gram117_run0 :=
  box27031_1_gram117_run0_eq

private def box27031_1_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram117_run0 0 0 4 7 (-62142239410325) false).map Grid.toRows)
private def box27031_1_gram117_left : Option (Grid 12) := box27031_1_gram117_leftRows.map Grid.ofRows
private theorem box27031_1_gram117_left_eq : splitChild? row27031Orientation.signs box27031_1_gram117_run0 0 0 4 7 (-62142239410325) false = box27031_1_gram117_left := by decide +kernel

private def box27031_1_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram117_run0 0 0 4 7 (-62142239410325) true).map Grid.toRows)
private def box27031_1_gram117_right : Option (Grid 12) := box27031_1_gram117_rightRows.map Grid.ofRows
private theorem box27031_1_gram117_right_eq : splitChild? row27031Orientation.signs box27031_1_gram117_run0 0 0 4 7 (-62142239410325) true = box27031_1_gram117_right := by decide +kernel

private theorem box27031_1_gram118_run : box27031_1_gram117_left.bind (run row27031Orientation.signs 0 0x0) = box27031_1_gram117_left :=
  run_from_zero row27031Orientation.signs 0 box27031_1_gram117_left

private def box27031_1_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram117_left 0 0 0 10 (-132842849551421) false).map Grid.toRows)
private def box27031_1_gram118_left : Option (Grid 12) := box27031_1_gram118_leftRows.map Grid.ofRows
private theorem box27031_1_gram118_left_eq : splitChild? row27031Orientation.signs box27031_1_gram117_left 0 0 0 10 (-132842849551421) false = box27031_1_gram118_left := by decide +kernel

private def box27031_1_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram117_left 0 0 0 10 (-132842849551421) true).map Grid.toRows)
private def box27031_1_gram118_right : Option (Grid 12) := box27031_1_gram118_rightRows.map Grid.ofRows
private theorem box27031_1_gram118_right_eq : splitChild? row27031Orientation.signs box27031_1_gram117_left 0 0 0 10 (-132842849551421) true = box27031_1_gram118_right := by decide +kernel

private def box27031_1_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram118_left.bind (run row27031Orientation.signs 9 0x704242314230213042a732a0a470a320a410))).map Grid.toRows)
private def box27031_1_gram119_run0 : Option (Grid 12) := box27031_1_gram119_run0Rows.map Grid.ofRows
private theorem box27031_1_gram119_run0_eq : (box27031_1_gram118_left.bind (run row27031Orientation.signs 9 0x704242314230213042a732a0a470a320a410)) = box27031_1_gram119_run0 := by decide +kernel

private theorem box27031_1_gram119_run : box27031_1_gram118_left.bind (run row27031Orientation.signs 9 0x704242314230213042a732a0a470a320a410) = box27031_1_gram119_run0 :=
  box27031_1_gram119_run0_eq

def box27031_1_gram119 : Tree 12 := .close 9 0x704242314230213042a732a0a470a320a410
private theorem box27031_1_gram119_checked : box27031_1_gram119.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram118_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram119_run (by decide +kernel)

private def box27031_1_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram118_right.bind (run row27031Orientation.signs 14 0x7432423174a073a032a0a340a4304230a32042a732a0a470a270a410))).map Grid.toRows)
private def box27031_1_gram120_run0 : Option (Grid 12) := box27031_1_gram120_run0Rows.map Grid.ofRows
private theorem box27031_1_gram120_run0_eq : (box27031_1_gram118_right.bind (run row27031Orientation.signs 14 0x7432423174a073a032a0a340a4304230a32042a732a0a470a270a410)) = box27031_1_gram120_run0 := by decide +kernel

private theorem box27031_1_gram120_run : box27031_1_gram118_right.bind (run row27031Orientation.signs 14 0x7432423174a073a032a0a340a4304230a32042a732a0a470a270a410) = box27031_1_gram120_run0 :=
  box27031_1_gram120_run0_eq

def box27031_1_gram120 : Tree 12 := .close 14 0x7432423174a073a032a0a340a4304230a32042a732a0a470a270a410
private theorem box27031_1_gram120_checked : box27031_1_gram120.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram118_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram120_run (by decide +kernel)

def box27031_1_gram118 : Tree 12 := .split 0 0x0 0 10 (-132842849551421) box27031_1_gram119 box27031_1_gram120
private theorem box27031_1_gram118_checked : box27031_1_gram118.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram117_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram118_run box27031_1_gram118_left_eq box27031_1_gram118_right_eq box27031_1_gram119_checked box27031_1_gram120_checked

private def box27031_1_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram117_right.bind (run row27031Orientation.signs 8 0x743173a0a340714071307341a4707140))).map Grid.toRows)
private def box27031_1_gram121_run0 : Option (Grid 12) := box27031_1_gram121_run0Rows.map Grid.ofRows
private theorem box27031_1_gram121_run0_eq : (box27031_1_gram117_right.bind (run row27031Orientation.signs 8 0x743173a0a340714071307341a4707140)) = box27031_1_gram121_run0 := by decide +kernel

private theorem box27031_1_gram121_run : box27031_1_gram117_right.bind (run row27031Orientation.signs 8 0x743173a0a340714071307341a4707140) = box27031_1_gram121_run0 :=
  box27031_1_gram121_run0_eq

def box27031_1_gram121 : Tree 12 := .close 8 0x743173a0a340714071307341a4707140
private theorem box27031_1_gram121_checked : box27031_1_gram121.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram117_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram121_run (by decide +kernel)

def box27031_1_gram117 : Tree 12 := .split 3 0x7120a2707340 4 7 (-62142239410325) box27031_1_gram118 box27031_1_gram121
private theorem box27031_1_gram117_checked : box27031_1_gram117.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram116_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram117_run box27031_1_gram117_left_eq box27031_1_gram117_right_eq box27031_1_gram118_checked box27031_1_gram121_checked

private def box27031_1_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram116_right.bind (run row27031Orientation.signs 5 0x423032a0a320a2707320))).map Grid.toRows)
private def box27031_1_gram122_run0 : Option (Grid 12) := box27031_1_gram122_run0Rows.map Grid.ofRows
private theorem box27031_1_gram122_run0_eq : (box27031_1_gram116_right.bind (run row27031Orientation.signs 5 0x423032a0a320a2707320)) = box27031_1_gram122_run0 := by decide +kernel

private theorem box27031_1_gram122_run : box27031_1_gram116_right.bind (run row27031Orientation.signs 5 0x423032a0a320a2707320) = box27031_1_gram122_run0 :=
  box27031_1_gram122_run0_eq

private def box27031_1_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram122_run0 0 0 4 7 (-62142239410325) false).map Grid.toRows)
private def box27031_1_gram122_left : Option (Grid 12) := box27031_1_gram122_leftRows.map Grid.ofRows
private theorem box27031_1_gram122_left_eq : splitChild? row27031Orientation.signs box27031_1_gram122_run0 0 0 4 7 (-62142239410325) false = box27031_1_gram122_left := by decide +kernel

private def box27031_1_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram122_run0 0 0 4 7 (-62142239410325) true).map Grid.toRows)
private def box27031_1_gram122_right : Option (Grid 12) := box27031_1_gram122_rightRows.map Grid.ofRows
private theorem box27031_1_gram122_right_eq : splitChild? row27031Orientation.signs box27031_1_gram122_run0 0 0 4 7 (-62142239410325) true = box27031_1_gram122_right := by decide +kernel

private def box27031_1_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram122_left.bind (run row27031Orientation.signs 1 0x4297))).map Grid.toRows)
private def box27031_1_gram123_run0 : Option (Grid 12) := box27031_1_gram123_run0Rows.map Grid.ofRows
private theorem box27031_1_gram123_run0_eq : (box27031_1_gram122_left.bind (run row27031Orientation.signs 1 0x4297)) = box27031_1_gram123_run0 := by decide +kernel

private theorem box27031_1_gram123_run : box27031_1_gram122_left.bind (run row27031Orientation.signs 1 0x4297) = box27031_1_gram123_run0 :=
  box27031_1_gram123_run0_eq

private def box27031_1_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram123_run0 0 0 0 10 (-132842849551421) false).map Grid.toRows)
private def box27031_1_gram123_left : Option (Grid 12) := box27031_1_gram123_leftRows.map Grid.ofRows
private theorem box27031_1_gram123_left_eq : splitChild? row27031Orientation.signs box27031_1_gram123_run0 0 0 0 10 (-132842849551421) false = box27031_1_gram123_left := by decide +kernel

private def box27031_1_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram123_run0 0 0 0 10 (-132842849551421) true).map Grid.toRows)
private def box27031_1_gram123_right : Option (Grid 12) := box27031_1_gram123_rightRows.map Grid.ofRows
private theorem box27031_1_gram123_right_eq : splitChild? row27031Orientation.signs box27031_1_gram123_run0 0 0 0 10 (-132842849551421) true = box27031_1_gram123_right := by decide +kernel

private def box27031_1_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram123_left.bind (run row27031Orientation.signs 4 0xa130a32073a0a410))).map Grid.toRows)
private def box27031_1_gram124_run0 : Option (Grid 12) := box27031_1_gram124_run0Rows.map Grid.ofRows
private theorem box27031_1_gram124_run0_eq : (box27031_1_gram123_left.bind (run row27031Orientation.signs 4 0xa130a32073a0a410)) = box27031_1_gram124_run0 := by decide +kernel

private theorem box27031_1_gram124_run : box27031_1_gram123_left.bind (run row27031Orientation.signs 4 0xa130a32073a0a410) = box27031_1_gram124_run0 :=
  box27031_1_gram124_run0_eq

private def box27031_1_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram124_run0 0 0 0 7 (180796002362036) false).map Grid.toRows)
private def box27031_1_gram124_left : Option (Grid 12) := box27031_1_gram124_leftRows.map Grid.ofRows
private theorem box27031_1_gram124_left_eq : splitChild? row27031Orientation.signs box27031_1_gram124_run0 0 0 0 7 (180796002362036) false = box27031_1_gram124_left := by decide +kernel

private def box27031_1_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram124_run0 0 0 0 7 (180796002362036) true).map Grid.toRows)
private def box27031_1_gram124_right : Option (Grid 12) := box27031_1_gram124_rightRows.map Grid.ofRows
private theorem box27031_1_gram124_right_eq : splitChild? row27031Orientation.signs box27031_1_gram124_run0 0 0 0 7 (180796002362036) true = box27031_1_gram124_right := by decide +kernel

private def box27031_1_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram124_left.bind (run row27031Orientation.signs 4 0x43a0a470a3707340))).map Grid.toRows)
private def box27031_1_gram125_run0 : Option (Grid 12) := box27031_1_gram125_run0Rows.map Grid.ofRows
private theorem box27031_1_gram125_run0_eq : (box27031_1_gram124_left.bind (run row27031Orientation.signs 4 0x43a0a470a3707340)) = box27031_1_gram125_run0 := by decide +kernel

private theorem box27031_1_gram125_run : box27031_1_gram124_left.bind (run row27031Orientation.signs 4 0x43a0a470a3707340) = box27031_1_gram125_run0 :=
  box27031_1_gram125_run0_eq

def box27031_1_gram125 : Tree 12 := .close 4 0x43a0a470a3707340
private theorem box27031_1_gram125_checked : box27031_1_gram125.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram124_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram125_run (by decide +kernel)

private def box27031_1_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram124_right.bind (run row27031Orientation.signs 5 0xa074a471714071307320))).map Grid.toRows)
private def box27031_1_gram126_run0 : Option (Grid 12) := box27031_1_gram126_run0Rows.map Grid.ofRows
private theorem box27031_1_gram126_run0_eq : (box27031_1_gram124_right.bind (run row27031Orientation.signs 5 0xa074a471714071307320)) = box27031_1_gram126_run0 := by decide +kernel

private theorem box27031_1_gram126_run : box27031_1_gram124_right.bind (run row27031Orientation.signs 5 0xa074a471714071307320) = box27031_1_gram126_run0 :=
  box27031_1_gram126_run0_eq

def box27031_1_gram126 : Tree 12 := .close 5 0xa074a471714071307320
private theorem box27031_1_gram126_checked : box27031_1_gram126.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram124_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram126_run (by decide +kernel)

def box27031_1_gram124 : Tree 12 := .split 4 0xa130a32073a0a410 0 7 (180796002362036) box27031_1_gram125 box27031_1_gram126
private theorem box27031_1_gram124_checked : box27031_1_gram124.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram123_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram124_run box27031_1_gram124_left_eq box27031_1_gram124_right_eq box27031_1_gram125_checked box27031_1_gram126_checked

private def box27031_1_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram123_right.bind (run row27031Orientation.signs 4 0x4231423073a032a0))).map Grid.toRows)
private def box27031_1_gram127_run0 : Option (Grid 12) := box27031_1_gram127_run0Rows.map Grid.ofRows
private theorem box27031_1_gram127_run0_eq : (box27031_1_gram123_right.bind (run row27031Orientation.signs 4 0x4231423073a032a0)) = box27031_1_gram127_run0 := by decide +kernel

private theorem box27031_1_gram127_run : box27031_1_gram123_right.bind (run row27031Orientation.signs 4 0x4231423073a032a0) = box27031_1_gram127_run0 :=
  box27031_1_gram127_run0_eq

private def box27031_1_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram127_run0 0 0 0 7 (180796002362036) false).map Grid.toRows)
private def box27031_1_gram127_left : Option (Grid 12) := box27031_1_gram127_leftRows.map Grid.ofRows
private theorem box27031_1_gram127_left_eq : splitChild? row27031Orientation.signs box27031_1_gram127_run0 0 0 0 7 (180796002362036) false = box27031_1_gram127_left := by decide +kernel

private def box27031_1_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_1_gram127_run0 0 0 0 7 (180796002362036) true).map Grid.toRows)
private def box27031_1_gram127_right : Option (Grid 12) := box27031_1_gram127_rightRows.map Grid.ofRows
private theorem box27031_1_gram127_right_eq : splitChild? row27031Orientation.signs box27031_1_gram127_run0 0 0 0 7 (180796002362036) true = box27031_1_gram127_right := by decide +kernel

private def box27031_1_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram127_left.bind (run row27031Orientation.signs 4 0x7420429792744270))).map Grid.toRows)
private def box27031_1_gram128_run0 : Option (Grid 12) := box27031_1_gram128_run0Rows.map Grid.ofRows
private theorem box27031_1_gram128_run0_eq : (box27031_1_gram127_left.bind (run row27031Orientation.signs 4 0x7420429792744270)) = box27031_1_gram128_run0 := by decide +kernel

private theorem box27031_1_gram128_run : box27031_1_gram127_left.bind (run row27031Orientation.signs 4 0x7420429792744270) = box27031_1_gram128_run0 :=
  box27031_1_gram128_run0_eq

def box27031_1_gram128 : Tree 12 := .close 4 0x7420429792744270
private theorem box27031_1_gram128_checked : box27031_1_gram128.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram127_left = true :=
  Tree.checkToFrom_close_eq box27031_1_gram128_run (by decide +kernel)

private def box27031_1_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram127_right.bind (run row27031Orientation.signs 12 0x429792a1a971a13021309174a370a2704270714071307320))).map Grid.toRows)
private def box27031_1_gram129_run0 : Option (Grid 12) := box27031_1_gram129_run0Rows.map Grid.ofRows
private theorem box27031_1_gram129_run0_eq : (box27031_1_gram127_right.bind (run row27031Orientation.signs 12 0x429792a1a971a13021309174a370a2704270714071307320)) = box27031_1_gram129_run0 := by decide +kernel

private theorem box27031_1_gram129_run : box27031_1_gram127_right.bind (run row27031Orientation.signs 12 0x429792a1a971a13021309174a370a2704270714071307320) = box27031_1_gram129_run0 :=
  box27031_1_gram129_run0_eq

def box27031_1_gram129 : Tree 12 := .close 12 0x429792a1a971a13021309174a370a2704270714071307320
private theorem box27031_1_gram129_checked : box27031_1_gram129.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram127_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram129_run (by decide +kernel)

def box27031_1_gram127 : Tree 12 := .split 4 0x4231423073a032a0 0 7 (180796002362036) box27031_1_gram128 box27031_1_gram129
private theorem box27031_1_gram127_checked : box27031_1_gram127.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram123_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram127_run box27031_1_gram127_left_eq box27031_1_gram127_right_eq box27031_1_gram128_checked box27031_1_gram129_checked

def box27031_1_gram123 : Tree 12 := .split 1 0x4297 0 10 (-132842849551421) box27031_1_gram124 box27031_1_gram127
private theorem box27031_1_gram123_checked : box27031_1_gram123.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram122_left = true :=
  Tree.checkToFrom_split_eq box27031_1_gram123_run box27031_1_gram123_left_eq box27031_1_gram123_right_eq box27031_1_gram124_checked box27031_1_gram127_checked

private def box27031_1_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_1_gram122_right.bind (run row27031Orientation.signs 8 0x423132a04270a3403240214042a7a470))).map Grid.toRows)
private def box27031_1_gram130_run0 : Option (Grid 12) := box27031_1_gram130_run0Rows.map Grid.ofRows
private theorem box27031_1_gram130_run0_eq : (box27031_1_gram122_right.bind (run row27031Orientation.signs 8 0x423132a04270a3403240214042a7a470)) = box27031_1_gram130_run0 := by decide +kernel

private theorem box27031_1_gram130_run : box27031_1_gram122_right.bind (run row27031Orientation.signs 8 0x423132a04270a3403240214042a7a470) = box27031_1_gram130_run0 :=
  box27031_1_gram130_run0_eq

def box27031_1_gram130 : Tree 12 := .close 8 0x423132a04270a3403240214042a7a470
private theorem box27031_1_gram130_checked : box27031_1_gram130.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram122_right = true :=
  Tree.checkToFrom_close_eq box27031_1_gram130_run (by decide +kernel)

def box27031_1_gram122 : Tree 12 := .split 5 0x423032a0a320a2707320 4 7 (-62142239410325) box27031_1_gram123 box27031_1_gram130
private theorem box27031_1_gram122_checked : box27031_1_gram122.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram116_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram122_run box27031_1_gram122_left_eq box27031_1_gram122_right_eq box27031_1_gram123_checked box27031_1_gram130_checked

def box27031_1_gram116 : Tree 12 := .split 1 0xa410 0 7 (157065249771694) box27031_1_gram117 box27031_1_gram122
private theorem box27031_1_gram116_checked : box27031_1_gram116.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram110_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram116_run box27031_1_gram116_left_eq box27031_1_gram116_right_eq box27031_1_gram117_checked box27031_1_gram122_checked

def box27031_1_gram110 : Tree 12 := .split 0 0x0 0 10 (-156737484685074) box27031_1_gram111 box27031_1_gram116
private theorem box27031_1_gram110_checked : box27031_1_gram110.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram72_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram110_run box27031_1_gram110_left_eq box27031_1_gram110_right_eq box27031_1_gram111_checked box27031_1_gram116_checked

def box27031_1_gram72 : Tree 12 := .split 1 0x7320 4 7 (-109603744591010) box27031_1_gram73 box27031_1_gram110
theorem box27031_1_gram72_checked : box27031_1_gram72.checkToFrom row27031Orientation.signs (fun _ => false) box27031_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box27031_1_gram72_run box27031_1_gram72_left_eq box27031_1_gram72_right_eq box27031_1_gram73_checked box27031_1_gram110_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
