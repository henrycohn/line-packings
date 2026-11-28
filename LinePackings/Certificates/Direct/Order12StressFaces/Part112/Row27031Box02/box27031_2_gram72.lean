module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box02.Bounds

/-! # Gram checks for row 27031 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27031_2_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram2_right.bind (run row27031Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27031_2_gram72_run0 : Option (Grid 12) := box27031_2_gram72_run0Rows.map Grid.ofRows
private theorem box27031_2_gram72_run0_eq : (box27031_2_gram2_right.bind (run row27031Orientation.signs 1 0x7320)) = box27031_2_gram72_run0 := by decide +kernel

private theorem box27031_2_gram72_run : box27031_2_gram2_right.bind (run row27031Orientation.signs 1 0x7320) = box27031_2_gram72_run0 :=
  box27031_2_gram72_run0_eq

private def box27031_2_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram72_run0 0 0 4 7 (-110324860391599) false).map Grid.toRows)
private def box27031_2_gram72_left : Option (Grid 12) := box27031_2_gram72_leftRows.map Grid.ofRows
private theorem box27031_2_gram72_left_eq : splitChild? row27031Orientation.signs box27031_2_gram72_run0 0 0 4 7 (-110324860391599) false = box27031_2_gram72_left := by decide +kernel

private def box27031_2_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram72_run0 0 0 4 7 (-110324860391599) true).map Grid.toRows)
private def box27031_2_gram72_right : Option (Grid 12) := box27031_2_gram72_rightRows.map Grid.ofRows
private theorem box27031_2_gram72_right_eq : splitChild? row27031Orientation.signs box27031_2_gram72_run0 0 0 4 7 (-110324860391599) true = box27031_2_gram72_right := by decide +kernel

private def box27031_2_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram72_left.bind (run row27031Orientation.signs 1 0x7194))).map Grid.toRows)
private def box27031_2_gram73_run0 : Option (Grid 12) := box27031_2_gram73_run0Rows.map Grid.ofRows
private theorem box27031_2_gram73_run0_eq : (box27031_2_gram72_left.bind (run row27031Orientation.signs 1 0x7194)) = box27031_2_gram73_run0 := by decide +kernel

private theorem box27031_2_gram73_run : box27031_2_gram72_left.bind (run row27031Orientation.signs 1 0x7194) = box27031_2_gram73_run0 :=
  box27031_2_gram73_run0_eq

private def box27031_2_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram73_run0 0 0 0 10 (-157202243916072) false).map Grid.toRows)
private def box27031_2_gram73_left : Option (Grid 12) := box27031_2_gram73_leftRows.map Grid.ofRows
private theorem box27031_2_gram73_left_eq : splitChild? row27031Orientation.signs box27031_2_gram73_run0 0 0 0 10 (-157202243916072) false = box27031_2_gram73_left := by decide +kernel

private def box27031_2_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram73_run0 0 0 0 10 (-157202243916072) true).map Grid.toRows)
private def box27031_2_gram73_right : Option (Grid 12) := box27031_2_gram73_rightRows.map Grid.ofRows
private theorem box27031_2_gram73_right_eq : splitChild? row27031Orientation.signs box27031_2_gram73_run0 0 0 0 10 (-157202243916072) true = box27031_2_gram73_right := by decide +kernel

private def box27031_2_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram73_left.bind (run row27031Orientation.signs 1 0xa410))).map Grid.toRows)
private def box27031_2_gram74_run0 : Option (Grid 12) := box27031_2_gram74_run0Rows.map Grid.ofRows
private theorem box27031_2_gram74_run0_eq : (box27031_2_gram73_left.bind (run row27031Orientation.signs 1 0xa410)) = box27031_2_gram74_run0 := by decide +kernel

private theorem box27031_2_gram74_run : box27031_2_gram73_left.bind (run row27031Orientation.signs 1 0xa410) = box27031_2_gram74_run0 :=
  box27031_2_gram74_run0_eq

private def box27031_2_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram74_run0 0 0 0 7 (157610525625455) false).map Grid.toRows)
private def box27031_2_gram74_left : Option (Grid 12) := box27031_2_gram74_leftRows.map Grid.ofRows
private theorem box27031_2_gram74_left_eq : splitChild? row27031Orientation.signs box27031_2_gram74_run0 0 0 0 7 (157610525625455) false = box27031_2_gram74_left := by decide +kernel

private def box27031_2_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram74_run0 0 0 0 7 (157610525625455) true).map Grid.toRows)
private def box27031_2_gram74_right : Option (Grid 12) := box27031_2_gram74_rightRows.map Grid.ofRows
private theorem box27031_2_gram74_right_eq : splitChild? row27031Orientation.signs box27031_2_gram74_run0 0 0 0 7 (157610525625455) true = box27031_2_gram74_right := by decide +kernel

private def box27031_2_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram74_left.bind (run row27031Orientation.signs 1 0xa320))).map Grid.toRows)
private def box27031_2_gram75_run0 : Option (Grid 12) := box27031_2_gram75_run0Rows.map Grid.ofRows
private theorem box27031_2_gram75_run0_eq : (box27031_2_gram74_left.bind (run row27031Orientation.signs 1 0xa320)) = box27031_2_gram75_run0 := by decide +kernel

private theorem box27031_2_gram75_run : box27031_2_gram74_left.bind (run row27031Orientation.signs 1 0xa320) = box27031_2_gram75_run0 :=
  box27031_2_gram75_run0_eq

private def box27031_2_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram75_run0 0 0 4 7 (-157610525625456) false).map Grid.toRows)
private def box27031_2_gram75_left : Option (Grid 12) := box27031_2_gram75_leftRows.map Grid.ofRows
private theorem box27031_2_gram75_left_eq : splitChild? row27031Orientation.signs box27031_2_gram75_run0 0 0 4 7 (-157610525625456) false = box27031_2_gram75_left := by decide +kernel

private def box27031_2_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram75_run0 0 0 4 7 (-157610525625456) true).map Grid.toRows)
private def box27031_2_gram75_right : Option (Grid 12) := box27031_2_gram75_rightRows.map Grid.ofRows
private theorem box27031_2_gram75_right_eq : splitChild? row27031Orientation.signs box27031_2_gram75_run0 0 0 4 7 (-157610525625456) true = box27031_2_gram75_right := by decide +kernel

private def box27031_2_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram75_left.bind (run row27031Orientation.signs 3 0x917471947140))).map Grid.toRows)
private def box27031_2_gram76_run0 : Option (Grid 12) := box27031_2_gram76_run0Rows.map Grid.ofRows
private theorem box27031_2_gram76_run0_eq : (box27031_2_gram75_left.bind (run row27031Orientation.signs 3 0x917471947140)) = box27031_2_gram76_run0 := by decide +kernel

private theorem box27031_2_gram76_run : box27031_2_gram75_left.bind (run row27031Orientation.signs 3 0x917471947140) = box27031_2_gram76_run0 :=
  box27031_2_gram76_run0_eq

private def box27031_2_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram76_run0 0 0 0 10 (-181049217387692) false).map Grid.toRows)
private def box27031_2_gram76_left : Option (Grid 12) := box27031_2_gram76_leftRows.map Grid.ofRows
private theorem box27031_2_gram76_left_eq : splitChild? row27031Orientation.signs box27031_2_gram76_run0 0 0 0 10 (-181049217387692) false = box27031_2_gram76_left := by decide +kernel

private def box27031_2_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram76_run0 0 0 0 10 (-181049217387692) true).map Grid.toRows)
private def box27031_2_gram76_right : Option (Grid 12) := box27031_2_gram76_rightRows.map Grid.ofRows
private theorem box27031_2_gram76_right_eq : splitChild? row27031Orientation.signs box27031_2_gram76_run0 0 0 0 10 (-181049217387692) true = box27031_2_gram76_right := by decide +kernel

private def box27031_2_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram76_left.bind (run row27031Orientation.signs 1 0xa150))).map Grid.toRows)
private def box27031_2_gram77_run0 : Option (Grid 12) := box27031_2_gram77_run0Rows.map Grid.ofRows
private theorem box27031_2_gram77_run0_eq : (box27031_2_gram76_left.bind (run row27031Orientation.signs 1 0xa150)) = box27031_2_gram77_run0 := by decide +kernel

private theorem box27031_2_gram77_run : box27031_2_gram76_left.bind (run row27031Orientation.signs 1 0xa150) = box27031_2_gram77_run0 :=
  box27031_2_gram77_run0_eq

def box27031_2_gram77 : Tree 12 := .close 1 0xa150
private theorem box27031_2_gram77_checked : box27031_2_gram77.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram76_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram77_run (by decide +kernel)

private def box27031_2_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram76_right.bind (run row27031Orientation.signs 30 0x42979243937292a1423132402140213042104297214392a132402130421021433240429792a1423121304297a97173a032a0a130a320a270a230a310))).map Grid.toRows)
private def box27031_2_gram78_run0 : Option (Grid 12) := box27031_2_gram78_run0Rows.map Grid.ofRows
private theorem box27031_2_gram78_run0_eq : (box27031_2_gram76_right.bind (run row27031Orientation.signs 30 0x42979243937292a1423132402140213042104297214392a132402130421021433240429792a1423121304297a97173a032a0a130a320a270a230a310)) = box27031_2_gram78_run0 := by decide +kernel

private theorem box27031_2_gram78_run : box27031_2_gram76_right.bind (run row27031Orientation.signs 30 0x42979243937292a1423132402140213042104297214392a132402130421021433240429792a1423121304297a97173a032a0a130a320a270a230a310) = box27031_2_gram78_run0 :=
  box27031_2_gram78_run0_eq

def box27031_2_gram78 : Tree 12 := .close 30 0x42979243937292a1423132402140213042104297214392a132402130421021433240429792a1423121304297a97173a032a0a130a320a270a230a310
private theorem box27031_2_gram78_checked : box27031_2_gram78.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram76_right = true :=
  Tree.checkToFrom_close_eq box27031_2_gram78_run (by decide +kernel)

def box27031_2_gram76 : Tree 12 := .split 3 0x917471947140 0 10 (-181049217387692) box27031_2_gram77 box27031_2_gram78
private theorem box27031_2_gram76_checked : box27031_2_gram76.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram75_left = true :=
  Tree.checkToFrom_split_eq box27031_2_gram76_run box27031_2_gram76_left_eq box27031_2_gram76_right_eq box27031_2_gram77_checked box27031_2_gram78_checked

private theorem box27031_2_gram79_run : box27031_2_gram75_right.bind (run row27031Orientation.signs 0 0x0) = box27031_2_gram75_right :=
  run_from_zero row27031Orientation.signs 0 box27031_2_gram75_right

private def box27031_2_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram75_right 0 0 0 10 (-181049217387692) false).map Grid.toRows)
private def box27031_2_gram79_left : Option (Grid 12) := box27031_2_gram79_leftRows.map Grid.ofRows
private theorem box27031_2_gram79_left_eq : splitChild? row27031Orientation.signs box27031_2_gram75_right 0 0 0 10 (-181049217387692) false = box27031_2_gram79_left := by decide +kernel

private def box27031_2_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram75_right 0 0 0 10 (-181049217387692) true).map Grid.toRows)
private def box27031_2_gram79_right : Option (Grid 12) := box27031_2_gram79_rightRows.map Grid.ofRows
private theorem box27031_2_gram79_right_eq : splitChild? row27031Orientation.signs box27031_2_gram75_right 0 0 0 10 (-181049217387692) true = box27031_2_gram79_right := by decide +kernel

private def box27031_2_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram79_left.bind (run row27031Orientation.signs 1 0xa150))).map Grid.toRows)
private def box27031_2_gram80_run0 : Option (Grid 12) := box27031_2_gram80_run0Rows.map Grid.ofRows
private theorem box27031_2_gram80_run0_eq : (box27031_2_gram79_left.bind (run row27031Orientation.signs 1 0xa150)) = box27031_2_gram80_run0 := by decide +kernel

private theorem box27031_2_gram80_run : box27031_2_gram79_left.bind (run row27031Orientation.signs 1 0xa150) = box27031_2_gram80_run0 :=
  box27031_2_gram80_run0_eq

def box27031_2_gram80 : Tree 12 := .close 1 0xa150
private theorem box27031_2_gram80_checked : box27031_2_gram80.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram79_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram80_run (by decide +kernel)

private def box27031_2_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram79_right.bind (run row27031Orientation.signs 16 0x7042423132a02140a23042302130a32042a7a34132a0a470a270a230a130a310))).map Grid.toRows)
private def box27031_2_gram81_run0 : Option (Grid 12) := box27031_2_gram81_run0Rows.map Grid.ofRows
private theorem box27031_2_gram81_run0_eq : (box27031_2_gram79_right.bind (run row27031Orientation.signs 16 0x7042423132a02140a23042302130a32042a7a34132a0a470a270a230a130a310)) = box27031_2_gram81_run0 := by decide +kernel

private theorem box27031_2_gram81_run : box27031_2_gram79_right.bind (run row27031Orientation.signs 16 0x7042423132a02140a23042302130a32042a7a34132a0a470a270a230a130a310) = box27031_2_gram81_run0 :=
  box27031_2_gram81_run0_eq

def box27031_2_gram81 : Tree 12 := .close 16 0x7042423132a02140a23042302130a32042a7a34132a0a470a270a230a130a310
private theorem box27031_2_gram81_checked : box27031_2_gram81.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram79_right = true :=
  Tree.checkToFrom_close_eq box27031_2_gram81_run (by decide +kernel)

def box27031_2_gram79 : Tree 12 := .split 0 0x0 0 10 (-181049217387692) box27031_2_gram80 box27031_2_gram81
private theorem box27031_2_gram79_checked : box27031_2_gram79.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram75_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram79_run box27031_2_gram79_left_eq box27031_2_gram79_right_eq box27031_2_gram80_checked box27031_2_gram81_checked

def box27031_2_gram75 : Tree 12 := .split 1 0xa320 4 7 (-157610525625456) box27031_2_gram76 box27031_2_gram79
private theorem box27031_2_gram75_checked : box27031_2_gram75.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram74_left = true :=
  Tree.checkToFrom_split_eq box27031_2_gram75_run box27031_2_gram75_left_eq box27031_2_gram75_right_eq box27031_2_gram76_checked box27031_2_gram79_checked

private def box27031_2_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram74_right.bind (run row27031Orientation.signs 14 0x2130321042302130321021a7a230a341a431a130a320a27071307320))).map Grid.toRows)
private def box27031_2_gram82_run0 : Option (Grid 12) := box27031_2_gram82_run0Rows.map Grid.ofRows
private theorem box27031_2_gram82_run0_eq : (box27031_2_gram74_right.bind (run row27031Orientation.signs 14 0x2130321042302130321021a7a230a341a431a130a320a27071307320)) = box27031_2_gram82_run0 := by decide +kernel

private theorem box27031_2_gram82_run : box27031_2_gram74_right.bind (run row27031Orientation.signs 14 0x2130321042302130321021a7a230a341a431a130a320a27071307320) = box27031_2_gram82_run0 :=
  box27031_2_gram82_run0_eq

private def box27031_2_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram82_run0 0 0 4 7 (-157610525625456) false).map Grid.toRows)
private def box27031_2_gram82_left : Option (Grid 12) := box27031_2_gram82_leftRows.map Grid.ofRows
private theorem box27031_2_gram82_left_eq : splitChild? row27031Orientation.signs box27031_2_gram82_run0 0 0 4 7 (-157610525625456) false = box27031_2_gram82_left := by decide +kernel

private def box27031_2_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram82_run0 0 0 4 7 (-157610525625456) true).map Grid.toRows)
private def box27031_2_gram82_right : Option (Grid 12) := box27031_2_gram82_rightRows.map Grid.ofRows
private theorem box27031_2_gram82_right_eq : splitChild? row27031Orientation.signs box27031_2_gram82_run0 0 0 4 7 (-157610525625456) true = box27031_2_gram82_right := by decide +kernel

private def box27031_2_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram82_left.bind (run row27031Orientation.signs 21 0x4021214021304210321021a7429792a1a9714231a1302130a320321021a771949174a273734071403210))).map Grid.toRows)
private def box27031_2_gram83_run0 : Option (Grid 12) := box27031_2_gram83_run0Rows.map Grid.ofRows
private theorem box27031_2_gram83_run0_eq : (box27031_2_gram82_left.bind (run row27031Orientation.signs 21 0x4021214021304210321021a7429792a1a9714231a1302130a320321021a771949174a273734071403210)) = box27031_2_gram83_run0 := by decide +kernel

private theorem box27031_2_gram83_run : box27031_2_gram82_left.bind (run row27031Orientation.signs 21 0x4021214021304210321021a7429792a1a9714231a1302130a320321021a771949174a273734071403210) = box27031_2_gram83_run0 :=
  box27031_2_gram83_run0_eq

def box27031_2_gram83 : Tree 12 := .close 21 0x4021214021304210321021a7429792a1a9714231a1302130a320321021a771949174a273734071403210
private theorem box27031_2_gram83_checked : box27031_2_gram83.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram82_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram83_run (by decide +kernel)

private def box27031_2_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram82_right.bind (run row27031Orientation.signs 5 0x43213240214042a74231))).map Grid.toRows)
private def box27031_2_gram84_run0 : Option (Grid 12) := box27031_2_gram84_run0Rows.map Grid.ofRows
private theorem box27031_2_gram84_run0_eq : (box27031_2_gram82_right.bind (run row27031Orientation.signs 5 0x43213240214042a74231)) = box27031_2_gram84_run0 := by decide +kernel

private theorem box27031_2_gram84_run : box27031_2_gram82_right.bind (run row27031Orientation.signs 5 0x43213240214042a74231) = box27031_2_gram84_run0 :=
  box27031_2_gram84_run0_eq

def box27031_2_gram84 : Tree 12 := .close 5 0x43213240214042a74231
private theorem box27031_2_gram84_checked : box27031_2_gram84.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram82_right = true :=
  Tree.checkToFrom_close_eq box27031_2_gram84_run (by decide +kernel)

def box27031_2_gram82 : Tree 12 := .split 14 0x2130321042302130321021a7a230a341a431a130a320a27071307320 4 7 (-157610525625456) box27031_2_gram83 box27031_2_gram84
private theorem box27031_2_gram82_checked : box27031_2_gram82.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram74_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram82_run box27031_2_gram82_left_eq box27031_2_gram82_right_eq box27031_2_gram83_checked box27031_2_gram84_checked

def box27031_2_gram74 : Tree 12 := .split 1 0xa410 0 7 (157610525625455) box27031_2_gram75 box27031_2_gram82
private theorem box27031_2_gram74_checked : box27031_2_gram74.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram73_left = true :=
  Tree.checkToFrom_split_eq box27031_2_gram74_run box27031_2_gram74_left_eq box27031_2_gram74_right_eq box27031_2_gram75_checked box27031_2_gram82_checked

private theorem box27031_2_gram85_run : box27031_2_gram73_right.bind (run row27031Orientation.signs 0 0x0) = box27031_2_gram73_right :=
  run_from_zero row27031Orientation.signs 0 box27031_2_gram73_right

private def box27031_2_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram73_right 0 0 0 7 (157610525625455) false).map Grid.toRows)
private def box27031_2_gram85_left : Option (Grid 12) := box27031_2_gram85_leftRows.map Grid.ofRows
private theorem box27031_2_gram85_left_eq : splitChild? row27031Orientation.signs box27031_2_gram73_right 0 0 0 7 (157610525625455) false = box27031_2_gram85_left := by decide +kernel

private def box27031_2_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram73_right 0 0 0 7 (157610525625455) true).map Grid.toRows)
private def box27031_2_gram85_right : Option (Grid 12) := box27031_2_gram85_rightRows.map Grid.ofRows
private theorem box27031_2_gram85_right_eq : splitChild? row27031Orientation.signs box27031_2_gram73_right 0 0 0 7 (157610525625455) true = box27031_2_gram85_right := by decide +kernel

private def box27031_2_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram85_left.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_2_gram86_run0 : Option (Grid 12) := box27031_2_gram86_run0Rows.map Grid.ofRows
private theorem box27031_2_gram86_run0_eq : (box27031_2_gram85_left.bind (run row27031Orientation.signs 1 0xa270)) = box27031_2_gram86_run0 := by decide +kernel

private theorem box27031_2_gram86_run : box27031_2_gram85_left.bind (run row27031Orientation.signs 1 0xa270) = box27031_2_gram86_run0 :=
  box27031_2_gram86_run0_eq

private def box27031_2_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram86_run0 0 0 4 7 (-157610525625456) false).map Grid.toRows)
private def box27031_2_gram86_left : Option (Grid 12) := box27031_2_gram86_leftRows.map Grid.ofRows
private theorem box27031_2_gram86_left_eq : splitChild? row27031Orientation.signs box27031_2_gram86_run0 0 0 4 7 (-157610525625456) false = box27031_2_gram86_left := by decide +kernel

private def box27031_2_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram86_run0 0 0 4 7 (-157610525625456) true).map Grid.toRows)
private def box27031_2_gram86_right : Option (Grid 12) := box27031_2_gram86_rightRows.map Grid.ofRows
private theorem box27031_2_gram86_right_eq : splitChild? row27031Orientation.signs box27031_2_gram86_run0 0 0 4 7 (-157610525625456) true = box27031_2_gram86_right := by decide +kernel

private def box27031_2_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram86_left.bind (run row27031Orientation.signs 4 0x9174a49771947140))).map Grid.toRows)
private def box27031_2_gram87_run0 : Option (Grid 12) := box27031_2_gram87_run0Rows.map Grid.ofRows
private theorem box27031_2_gram87_run0_eq : (box27031_2_gram86_left.bind (run row27031Orientation.signs 4 0x9174a49771947140)) = box27031_2_gram87_run0 := by decide +kernel

private theorem box27031_2_gram87_run : box27031_2_gram86_left.bind (run row27031Orientation.signs 4 0x9174a49771947140) = box27031_2_gram87_run0 :=
  box27031_2_gram87_run0_eq

private def box27031_2_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram87_run0 0 0 0 10 (-133355270444452) false).map Grid.toRows)
private def box27031_2_gram87_left : Option (Grid 12) := box27031_2_gram87_leftRows.map Grid.ofRows
private theorem box27031_2_gram87_left_eq : splitChild? row27031Orientation.signs box27031_2_gram87_run0 0 0 0 10 (-133355270444452) false = box27031_2_gram87_left := by decide +kernel

private def box27031_2_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram87_run0 0 0 0 10 (-133355270444452) true).map Grid.toRows)
private def box27031_2_gram87_right : Option (Grid 12) := box27031_2_gram87_rightRows.map Grid.ofRows
private theorem box27031_2_gram87_right_eq : splitChild? row27031Orientation.signs box27031_2_gram87_run0 0 0 0 10 (-133355270444452) true = box27031_2_gram87_right := by decide +kernel

private def box27031_2_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram87_left.bind (run row27031Orientation.signs 6 0x2130429732a0a340a130a320))).map Grid.toRows)
private def box27031_2_gram88_run0 : Option (Grid 12) := box27031_2_gram88_run0Rows.map Grid.ofRows
private theorem box27031_2_gram88_run0_eq : (box27031_2_gram87_left.bind (run row27031Orientation.signs 6 0x2130429732a0a340a130a320)) = box27031_2_gram88_run0 := by decide +kernel

private theorem box27031_2_gram88_run : box27031_2_gram87_left.bind (run row27031Orientation.signs 6 0x2130429732a0a340a130a320) = box27031_2_gram88_run0 :=
  box27031_2_gram88_run0_eq

private def box27031_2_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram88_run0 0 0 0 7 (133967693008527) false).map Grid.toRows)
private def box27031_2_gram88_left : Option (Grid 12) := box27031_2_gram88_leftRows.map Grid.ofRows
private theorem box27031_2_gram88_left_eq : splitChild? row27031Orientation.signs box27031_2_gram88_run0 0 0 0 7 (133967693008527) false = box27031_2_gram88_left := by decide +kernel

private def box27031_2_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram88_run0 0 0 0 7 (133967693008527) true).map Grid.toRows)
private def box27031_2_gram88_right : Option (Grid 12) := box27031_2_gram88_rightRows.map Grid.ofRows
private theorem box27031_2_gram88_right_eq : splitChild? row27031Orientation.signs box27031_2_gram88_run0 0 0 0 7 (133967693008527) true = box27031_2_gram88_right := by decide +kernel

private def box27031_2_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram88_left.bind (run row27031Orientation.signs 17 0x21402130421032102143429792a1a971423132a0a1302130a32032a0a370a2707140))).map Grid.toRows)
private def box27031_2_gram89_run0 : Option (Grid 12) := box27031_2_gram89_run0Rows.map Grid.ofRows
private theorem box27031_2_gram89_run0_eq : (box27031_2_gram88_left.bind (run row27031Orientation.signs 17 0x21402130421032102143429792a1a971423132a0a1302130a32032a0a370a2707140)) = box27031_2_gram89_run0 := by decide +kernel

private theorem box27031_2_gram89_run : box27031_2_gram88_left.bind (run row27031Orientation.signs 17 0x21402130421032102143429792a1a971423132a0a1302130a32032a0a370a2707140) = box27031_2_gram89_run0 :=
  box27031_2_gram89_run0_eq

def box27031_2_gram89 : Tree 12 := .close 17 0x21402130421032102143429792a1a971423132a0a1302130a32032a0a370a2707140
private theorem box27031_2_gram89_checked : box27031_2_gram89.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram88_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram89_run (by decide +kernel)

private def box27031_2_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram88_right.bind (run row27031Orientation.signs 18 0x21402130421032104297214392a13240a120429792a1a9714231a2703270734071407320))).map Grid.toRows)
private def box27031_2_gram90_run0 : Option (Grid 12) := box27031_2_gram90_run0Rows.map Grid.ofRows
private theorem box27031_2_gram90_run0_eq : (box27031_2_gram88_right.bind (run row27031Orientation.signs 18 0x21402130421032104297214392a13240a120429792a1a9714231a2703270734071407320)) = box27031_2_gram90_run0 := by decide +kernel

private theorem box27031_2_gram90_run : box27031_2_gram88_right.bind (run row27031Orientation.signs 18 0x21402130421032104297214392a13240a120429792a1a9714231a2703270734071407320) = box27031_2_gram90_run0 :=
  box27031_2_gram90_run0_eq

def box27031_2_gram90 : Tree 12 := .close 18 0x21402130421032104297214392a13240a120429792a1a9714231a2703270734071407320
private theorem box27031_2_gram90_checked : box27031_2_gram90.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram88_right = true :=
  Tree.checkToFrom_close_eq box27031_2_gram90_run (by decide +kernel)

def box27031_2_gram88 : Tree 12 := .split 6 0x2130429732a0a340a130a320 0 7 (133967693008527) box27031_2_gram89 box27031_2_gram90
private theorem box27031_2_gram88_checked : box27031_2_gram88.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram87_left = true :=
  Tree.checkToFrom_split_eq box27031_2_gram88_run box27031_2_gram88_left_eq box27031_2_gram88_right_eq box27031_2_gram89_checked box27031_2_gram90_checked

private def box27031_2_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram87_right.bind (run row27031Orientation.signs 1 0xa340))).map Grid.toRows)
private def box27031_2_gram91_run0 : Option (Grid 12) := box27031_2_gram91_run0Rows.map Grid.ofRows
private theorem box27031_2_gram91_run0_eq : (box27031_2_gram87_right.bind (run row27031Orientation.signs 1 0xa340)) = box27031_2_gram91_run0 := by decide +kernel

private theorem box27031_2_gram91_run : box27031_2_gram87_right.bind (run row27031Orientation.signs 1 0xa340) = box27031_2_gram91_run0 :=
  box27031_2_gram91_run0_eq

private def box27031_2_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram91_run0 0 0 0 7 (133967693008527) false).map Grid.toRows)
private def box27031_2_gram91_left : Option (Grid 12) := box27031_2_gram91_leftRows.map Grid.ofRows
private theorem box27031_2_gram91_left_eq : splitChild? row27031Orientation.signs box27031_2_gram91_run0 0 0 0 7 (133967693008527) false = box27031_2_gram91_left := by decide +kernel

private def box27031_2_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram91_run0 0 0 0 7 (133967693008527) true).map Grid.toRows)
private def box27031_2_gram91_right : Option (Grid 12) := box27031_2_gram91_rightRows.map Grid.ofRows
private theorem box27031_2_gram91_right_eq : splitChild? row27031Orientation.signs box27031_2_gram91_run0 0 0 0 7 (133967693008527) true = box27031_2_gram91_right := by decide +kernel

private def box27031_2_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram91_left.bind (run row27031Orientation.signs 32 0x42979243937292a1a971423173403240714021307420712042104297214392a13240213042104297214392a132402130429792a1a971423132a0a1302130a3204297917432a0a370a2707140))).map Grid.toRows)
private def box27031_2_gram92_run0 : Option (Grid 12) := box27031_2_gram92_run0Rows.map Grid.ofRows
private theorem box27031_2_gram92_run0_eq : (box27031_2_gram91_left.bind (run row27031Orientation.signs 32 0x42979243937292a1a971423173403240714021307420712042104297214392a13240213042104297214392a132402130429792a1a971423132a0a1302130a3204297917432a0a370a2707140)) = box27031_2_gram92_run0 := by decide +kernel

private def box27031_2_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram92_run0.bind (run row27031Orientation.signs 6 0x42979243937292a1a9714231))).map Grid.toRows)
private def box27031_2_gram92_run32 : Option (Grid 12) := box27031_2_gram92_run32Rows.map Grid.ofRows
private theorem box27031_2_gram92_run32_eq : (box27031_2_gram92_run0.bind (run row27031Orientation.signs 6 0x42979243937292a1a9714231)) = box27031_2_gram92_run32 := by decide +kernel

private theorem box27031_2_gram92_run : box27031_2_gram91_left.bind (run row27031Orientation.signs 38 0x42979243937292a1a971423173403240714021307420712042104297214392a13240213042104297214392a132402130429792a1a971423132a0a1302130a3204297917432a0a370a2707140) = box27031_2_gram92_run32 :=
  run_from_eq row27031Orientation.signs 32 6 0x42979243937292a1a971423173403240714021307420712042104297214392a13240213042104297214392a132402130429792a1a971423132a0a1302130a3204297917432a0a370a2707140 box27031_2_gram92_run0_eq (box27031_2_gram92_run32_eq)

def box27031_2_gram92 : Tree 12 := .close 38 0x42979243937292a1a971423173403240714021307420712042104297214392a13240213042104297214392a132402130429792a1a971423132a0a1302130a3204297917432a0a370a2707140
private theorem box27031_2_gram92_checked : box27031_2_gram92.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram91_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram92_run (by decide +kernel)

private def box27031_2_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram91_right.bind (run row27031Orientation.signs 15 0x43212140429792a1a9714231a13021304297917432a0a370a27071307320))).map Grid.toRows)
private def box27031_2_gram93_run0 : Option (Grid 12) := box27031_2_gram93_run0Rows.map Grid.ofRows
private theorem box27031_2_gram93_run0_eq : (box27031_2_gram91_right.bind (run row27031Orientation.signs 15 0x43212140429792a1a9714231a13021304297917432a0a370a27071307320)) = box27031_2_gram93_run0 := by decide +kernel

private theorem box27031_2_gram93_run : box27031_2_gram91_right.bind (run row27031Orientation.signs 15 0x43212140429792a1a9714231a13021304297917432a0a370a27071307320) = box27031_2_gram93_run0 :=
  box27031_2_gram93_run0_eq

def box27031_2_gram93 : Tree 12 := .close 15 0x43212140429792a1a9714231a13021304297917432a0a370a27071307320
private theorem box27031_2_gram93_checked : box27031_2_gram93.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram91_right = true :=
  Tree.checkToFrom_close_eq box27031_2_gram93_run (by decide +kernel)

def box27031_2_gram91 : Tree 12 := .split 1 0xa340 0 7 (133967693008527) box27031_2_gram92 box27031_2_gram93
private theorem box27031_2_gram91_checked : box27031_2_gram91.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram87_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram91_run box27031_2_gram91_left_eq box27031_2_gram91_right_eq box27031_2_gram92_checked box27031_2_gram93_checked

def box27031_2_gram87 : Tree 12 := .split 4 0x9174a49771947140 0 10 (-133355270444452) box27031_2_gram88 box27031_2_gram91
private theorem box27031_2_gram87_checked : box27031_2_gram87.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram86_left = true :=
  Tree.checkToFrom_split_eq box27031_2_gram87_run box27031_2_gram87_left_eq box27031_2_gram87_right_eq box27031_2_gram88_checked box27031_2_gram91_checked

private theorem box27031_2_gram94_run : box27031_2_gram86_right.bind (run row27031Orientation.signs 0 0x0) = box27031_2_gram86_right :=
  run_from_zero row27031Orientation.signs 0 box27031_2_gram86_right

private def box27031_2_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram86_right 0 0 0 10 (-133355270444452) false).map Grid.toRows)
private def box27031_2_gram94_left : Option (Grid 12) := box27031_2_gram94_leftRows.map Grid.ofRows
private theorem box27031_2_gram94_left_eq : splitChild? row27031Orientation.signs box27031_2_gram86_right 0 0 0 10 (-133355270444452) false = box27031_2_gram94_left := by decide +kernel

private def box27031_2_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram86_right 0 0 0 10 (-133355270444452) true).map Grid.toRows)
private def box27031_2_gram94_right : Option (Grid 12) := box27031_2_gram94_rightRows.map Grid.ofRows
private theorem box27031_2_gram94_right_eq : splitChild? row27031Orientation.signs box27031_2_gram86_right 0 0 0 10 (-133355270444452) true = box27031_2_gram94_right := by decide +kernel

private def box27031_2_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram94_left.bind (run row27031Orientation.signs 8 0x423121304230a13032a0a320a410a310))).map Grid.toRows)
private def box27031_2_gram95_run0 : Option (Grid 12) := box27031_2_gram95_run0Rows.map Grid.ofRows
private theorem box27031_2_gram95_run0_eq : (box27031_2_gram94_left.bind (run row27031Orientation.signs 8 0x423121304230a13032a0a320a410a310)) = box27031_2_gram95_run0 := by decide +kernel

private theorem box27031_2_gram95_run : box27031_2_gram94_left.bind (run row27031Orientation.signs 8 0x423121304230a13032a0a320a410a310) = box27031_2_gram95_run0 :=
  box27031_2_gram95_run0_eq

private def box27031_2_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram95_run0 0 0 4 7 (-133967693008528) false).map Grid.toRows)
private def box27031_2_gram95_left : Option (Grid 12) := box27031_2_gram95_leftRows.map Grid.ofRows
private theorem box27031_2_gram95_left_eq : splitChild? row27031Orientation.signs box27031_2_gram95_run0 0 0 4 7 (-133967693008528) false = box27031_2_gram95_left := by decide +kernel

private def box27031_2_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram95_run0 0 0 4 7 (-133967693008528) true).map Grid.toRows)
private def box27031_2_gram95_right : Option (Grid 12) := box27031_2_gram95_rightRows.map Grid.ofRows
private theorem box27031_2_gram95_right_eq : splitChild? row27031Orientation.signs box27031_2_gram95_run0 0 0 4 7 (-133967693008528) true = box27031_2_gram95_right := by decide +kernel

private def box27031_2_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram95_left.bind (run row27031Orientation.signs 11 0x913093109074907292a1a97193419041917471947140))).map Grid.toRows)
private def box27031_2_gram96_run0 : Option (Grid 12) := box27031_2_gram96_run0Rows.map Grid.ofRows
private theorem box27031_2_gram96_run0_eq : (box27031_2_gram95_left.bind (run row27031Orientation.signs 11 0x913093109074907292a1a97193419041917471947140)) = box27031_2_gram96_run0 := by decide +kernel

private theorem box27031_2_gram96_run : box27031_2_gram95_left.bind (run row27031Orientation.signs 11 0x913093109074907292a1a97193419041917471947140) = box27031_2_gram96_run0 :=
  box27031_2_gram96_run0_eq

def box27031_2_gram96 : Tree 12 := .close 11 0x913093109074907292a1a97193419041917471947140
private theorem box27031_2_gram96_checked : box27031_2_gram96.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram95_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram96_run (by decide +kernel)

private def box27031_2_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram95_right.bind (run row27031Orientation.signs 4 0x742042a7a4704270))).map Grid.toRows)
private def box27031_2_gram97_run0 : Option (Grid 12) := box27031_2_gram97_run0Rows.map Grid.ofRows
private theorem box27031_2_gram97_run0_eq : (box27031_2_gram95_right.bind (run row27031Orientation.signs 4 0x742042a7a4704270)) = box27031_2_gram97_run0 := by decide +kernel

private theorem box27031_2_gram97_run : box27031_2_gram95_right.bind (run row27031Orientation.signs 4 0x742042a7a4704270) = box27031_2_gram97_run0 :=
  box27031_2_gram97_run0_eq

def box27031_2_gram97 : Tree 12 := .close 4 0x742042a7a4704270
private theorem box27031_2_gram97_checked : box27031_2_gram97.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram95_right = true :=
  Tree.checkToFrom_close_eq box27031_2_gram97_run (by decide +kernel)

def box27031_2_gram95 : Tree 12 := .split 8 0x423121304230a13032a0a320a410a310 4 7 (-133967693008528) box27031_2_gram96 box27031_2_gram97
private theorem box27031_2_gram95_checked : box27031_2_gram95.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram94_left = true :=
  Tree.checkToFrom_split_eq box27031_2_gram95_run box27031_2_gram95_left_eq box27031_2_gram95_right_eq box27031_2_gram96_checked box27031_2_gram97_checked

private def box27031_2_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram94_right.bind (run row27031Orientation.signs 4 0xa130a320a270a410))).map Grid.toRows)
private def box27031_2_gram98_run0 : Option (Grid 12) := box27031_2_gram98_run0Rows.map Grid.ofRows
private theorem box27031_2_gram98_run0_eq : (box27031_2_gram94_right.bind (run row27031Orientation.signs 4 0xa130a320a270a410)) = box27031_2_gram98_run0 := by decide +kernel

private theorem box27031_2_gram98_run : box27031_2_gram94_right.bind (run row27031Orientation.signs 4 0xa130a320a270a410) = box27031_2_gram98_run0 :=
  box27031_2_gram98_run0_eq

private def box27031_2_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram98_run0 0 0 4 7 (-133967693008528) false).map Grid.toRows)
private def box27031_2_gram98_left : Option (Grid 12) := box27031_2_gram98_leftRows.map Grid.ofRows
private theorem box27031_2_gram98_left_eq : splitChild? row27031Orientation.signs box27031_2_gram98_run0 0 0 4 7 (-133967693008528) false = box27031_2_gram98_left := by decide +kernel

private def box27031_2_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram98_run0 0 0 4 7 (-133967693008528) true).map Grid.toRows)
private def box27031_2_gram98_right : Option (Grid 12) := box27031_2_gram98_rightRows.map Grid.ofRows
private theorem box27031_2_gram98_right_eq : splitChild? row27031Orientation.signs box27031_2_gram98_run0 0 0 4 7 (-133967693008528) true = box27031_2_gram98_right := by decide +kernel

private def box27031_2_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram98_left.bind (run row27031Orientation.signs 15 0x913093109074907292a1a971934190412130917432a0a340a49771947140))).map Grid.toRows)
private def box27031_2_gram99_run0 : Option (Grid 12) := box27031_2_gram99_run0Rows.map Grid.ofRows
private theorem box27031_2_gram99_run0_eq : (box27031_2_gram98_left.bind (run row27031Orientation.signs 15 0x913093109074907292a1a971934190412130917432a0a340a49771947140)) = box27031_2_gram99_run0 := by decide +kernel

private theorem box27031_2_gram99_run : box27031_2_gram98_left.bind (run row27031Orientation.signs 15 0x913093109074907292a1a971934190412130917432a0a340a49771947140) = box27031_2_gram99_run0 :=
  box27031_2_gram99_run0_eq

def box27031_2_gram99 : Tree 12 := .close 15 0x913093109074907292a1a971934190412130917432a0a340a49771947140
private theorem box27031_2_gram99_checked : box27031_2_gram99.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram98_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram99_run (by decide +kernel)

private def box27031_2_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram98_right.bind (run row27031Orientation.signs 2 0x91747140))).map Grid.toRows)
private def box27031_2_gram100_run0 : Option (Grid 12) := box27031_2_gram100_run0Rows.map Grid.ofRows
private theorem box27031_2_gram100_run0_eq : (box27031_2_gram98_right.bind (run row27031Orientation.signs 2 0x91747140)) = box27031_2_gram100_run0 := by decide +kernel

private theorem box27031_2_gram100_run : box27031_2_gram98_right.bind (run row27031Orientation.signs 2 0x91747140) = box27031_2_gram100_run0 :=
  box27031_2_gram100_run0_eq

private def box27031_2_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram100_run0 0 0 0 7 (133967693008527) false).map Grid.toRows)
private def box27031_2_gram100_left : Option (Grid 12) := box27031_2_gram100_leftRows.map Grid.ofRows
private theorem box27031_2_gram100_left_eq : splitChild? row27031Orientation.signs box27031_2_gram100_run0 0 0 0 7 (133967693008527) false = box27031_2_gram100_left := by decide +kernel

private def box27031_2_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram100_run0 0 0 0 7 (133967693008527) true).map Grid.toRows)
private def box27031_2_gram100_right : Option (Grid 12) := box27031_2_gram100_rightRows.map Grid.ofRows
private theorem box27031_2_gram100_right_eq : splitChild? row27031Orientation.signs box27031_2_gram100_run0 0 0 0 7 (133967693008527) true = box27031_2_gram100_right := by decide +kernel

private def box27031_2_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram100_left.bind (run row27031Orientation.signs 4 0xa074a431a3707340))).map Grid.toRows)
private def box27031_2_gram101_run0 : Option (Grid 12) := box27031_2_gram101_run0Rows.map Grid.ofRows
private theorem box27031_2_gram101_run0_eq : (box27031_2_gram100_left.bind (run row27031Orientation.signs 4 0xa074a431a3707340)) = box27031_2_gram101_run0 := by decide +kernel

private theorem box27031_2_gram101_run : box27031_2_gram100_left.bind (run row27031Orientation.signs 4 0xa074a431a3707340) = box27031_2_gram101_run0 :=
  box27031_2_gram101_run0_eq

def box27031_2_gram101 : Tree 12 := .close 4 0xa074a431a3707340
private theorem box27031_2_gram101_checked : box27031_2_gram101.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram100_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram101_run (by decide +kernel)

private def box27031_2_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram100_right.bind (run row27031Orientation.signs 9 0xa0949074907292a1a971a4719071a2707140))).map Grid.toRows)
private def box27031_2_gram102_run0 : Option (Grid 12) := box27031_2_gram102_run0Rows.map Grid.ofRows
private theorem box27031_2_gram102_run0_eq : (box27031_2_gram100_right.bind (run row27031Orientation.signs 9 0xa0949074907292a1a971a4719071a2707140)) = box27031_2_gram102_run0 := by decide +kernel

private theorem box27031_2_gram102_run : box27031_2_gram100_right.bind (run row27031Orientation.signs 9 0xa0949074907292a1a971a4719071a2707140) = box27031_2_gram102_run0 :=
  box27031_2_gram102_run0_eq

def box27031_2_gram102 : Tree 12 := .close 9 0xa0949074907292a1a971a4719071a2707140
private theorem box27031_2_gram102_checked : box27031_2_gram102.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram100_right = true :=
  Tree.checkToFrom_close_eq box27031_2_gram102_run (by decide +kernel)

def box27031_2_gram100 : Tree 12 := .split 2 0x91747140 0 7 (133967693008527) box27031_2_gram101 box27031_2_gram102
private theorem box27031_2_gram100_checked : box27031_2_gram100.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram98_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram100_run box27031_2_gram100_left_eq box27031_2_gram100_right_eq box27031_2_gram101_checked box27031_2_gram102_checked

def box27031_2_gram98 : Tree 12 := .split 4 0xa130a320a270a410 4 7 (-133967693008528) box27031_2_gram99 box27031_2_gram100
private theorem box27031_2_gram98_checked : box27031_2_gram98.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram94_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram98_run box27031_2_gram98_left_eq box27031_2_gram98_right_eq box27031_2_gram99_checked box27031_2_gram100_checked

def box27031_2_gram94 : Tree 12 := .split 0 0x0 0 10 (-133355270444452) box27031_2_gram95 box27031_2_gram98
private theorem box27031_2_gram94_checked : box27031_2_gram94.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram86_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram94_run box27031_2_gram94_left_eq box27031_2_gram94_right_eq box27031_2_gram95_checked box27031_2_gram98_checked

def box27031_2_gram86 : Tree 12 := .split 1 0xa270 4 7 (-157610525625456) box27031_2_gram87 box27031_2_gram94
private theorem box27031_2_gram86_checked : box27031_2_gram86.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram85_left = true :=
  Tree.checkToFrom_split_eq box27031_2_gram86_run box27031_2_gram86_left_eq box27031_2_gram86_right_eq box27031_2_gram87_checked box27031_2_gram94_checked

private def box27031_2_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram85_right.bind (run row27031Orientation.signs 3 0xa320a2707320))).map Grid.toRows)
private def box27031_2_gram103_run0 : Option (Grid 12) := box27031_2_gram103_run0Rows.map Grid.ofRows
private theorem box27031_2_gram103_run0_eq : (box27031_2_gram85_right.bind (run row27031Orientation.signs 3 0xa320a2707320)) = box27031_2_gram103_run0 := by decide +kernel

private theorem box27031_2_gram103_run : box27031_2_gram85_right.bind (run row27031Orientation.signs 3 0xa320a2707320) = box27031_2_gram103_run0 :=
  box27031_2_gram103_run0_eq

private def box27031_2_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram103_run0 0 0 4 7 (-157610525625456) false).map Grid.toRows)
private def box27031_2_gram103_left : Option (Grid 12) := box27031_2_gram103_leftRows.map Grid.ofRows
private theorem box27031_2_gram103_left_eq : splitChild? row27031Orientation.signs box27031_2_gram103_run0 0 0 4 7 (-157610525625456) false = box27031_2_gram103_left := by decide +kernel

private def box27031_2_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram103_run0 0 0 4 7 (-157610525625456) true).map Grid.toRows)
private def box27031_2_gram103_right : Option (Grid 12) := box27031_2_gram103_rightRows.map Grid.ofRows
private theorem box27031_2_gram103_right_eq : splitChild? row27031Orientation.signs box27031_2_gram103_run0 0 0 4 7 (-157610525625456) true = box27031_2_gram103_right := by decide +kernel

private def box27031_2_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram103_left.bind (run row27031Orientation.signs 8 0x42972130917432a0a340a49771947140))).map Grid.toRows)
private def box27031_2_gram104_run0 : Option (Grid 12) := box27031_2_gram104_run0Rows.map Grid.ofRows
private theorem box27031_2_gram104_run0_eq : (box27031_2_gram103_left.bind (run row27031Orientation.signs 8 0x42972130917432a0a340a49771947140)) = box27031_2_gram104_run0 := by decide +kernel

private theorem box27031_2_gram104_run : box27031_2_gram103_left.bind (run row27031Orientation.signs 8 0x42972130917432a0a340a49771947140) = box27031_2_gram104_run0 :=
  box27031_2_gram104_run0_eq

private def box27031_2_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram104_run0 0 0 0 10 (-133355270444452) false).map Grid.toRows)
private def box27031_2_gram104_left : Option (Grid 12) := box27031_2_gram104_leftRows.map Grid.ofRows
private theorem box27031_2_gram104_left_eq : splitChild? row27031Orientation.signs box27031_2_gram104_run0 0 0 0 10 (-133355270444452) false = box27031_2_gram104_left := by decide +kernel

private def box27031_2_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram104_run0 0 0 0 10 (-133355270444452) true).map Grid.toRows)
private def box27031_2_gram104_right : Option (Grid 12) := box27031_2_gram104_rightRows.map Grid.ofRows
private theorem box27031_2_gram104_right_eq : splitChild? row27031Orientation.signs box27031_2_gram104_run0 0 0 0 10 (-133355270444452) true = box27031_2_gram104_right := by decide +kernel

private def box27031_2_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram104_left.bind (run row27031Orientation.signs 14 0x43212140213032104297219792a1a971423132a021a0a270a130a320))).map Grid.toRows)
private def box27031_2_gram105_run0 : Option (Grid 12) := box27031_2_gram105_run0Rows.map Grid.ofRows
private theorem box27031_2_gram105_run0_eq : (box27031_2_gram104_left.bind (run row27031Orientation.signs 14 0x43212140213032104297219792a1a971423132a021a0a270a130a320)) = box27031_2_gram105_run0 := by decide +kernel

private theorem box27031_2_gram105_run : box27031_2_gram104_left.bind (run row27031Orientation.signs 14 0x43212140213032104297219792a1a971423132a021a0a270a130a320) = box27031_2_gram105_run0 :=
  box27031_2_gram105_run0_eq

def box27031_2_gram105 : Tree 12 := .close 14 0x43212140213032104297219792a1a971423132a021a0a270a130a320
private theorem box27031_2_gram105_checked : box27031_2_gram105.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram104_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram105_run (by decide +kernel)

private def box27031_2_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram104_right.bind (run row27031Orientation.signs 12 0x43212140429792a1a9714231a1302130a32032a0a270a340))).map Grid.toRows)
private def box27031_2_gram106_run0 : Option (Grid 12) := box27031_2_gram106_run0Rows.map Grid.ofRows
private theorem box27031_2_gram106_run0_eq : (box27031_2_gram104_right.bind (run row27031Orientation.signs 12 0x43212140429792a1a9714231a1302130a32032a0a270a340)) = box27031_2_gram106_run0 := by decide +kernel

private theorem box27031_2_gram106_run : box27031_2_gram104_right.bind (run row27031Orientation.signs 12 0x43212140429792a1a9714231a1302130a32032a0a270a340) = box27031_2_gram106_run0 :=
  box27031_2_gram106_run0_eq

def box27031_2_gram106 : Tree 12 := .close 12 0x43212140429792a1a9714231a1302130a32032a0a270a340
private theorem box27031_2_gram106_checked : box27031_2_gram106.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram104_right = true :=
  Tree.checkToFrom_close_eq box27031_2_gram106_run (by decide +kernel)

def box27031_2_gram104 : Tree 12 := .split 8 0x42972130917432a0a340a49771947140 0 10 (-133355270444452) box27031_2_gram105 box27031_2_gram106
private theorem box27031_2_gram104_checked : box27031_2_gram104.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram103_left = true :=
  Tree.checkToFrom_split_eq box27031_2_gram104_run box27031_2_gram104_left_eq box27031_2_gram104_right_eq box27031_2_gram105_checked box27031_2_gram106_checked

private def box27031_2_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram103_right.bind (run row27031Orientation.signs 2 0x91747140))).map Grid.toRows)
private def box27031_2_gram107_run0 : Option (Grid 12) := box27031_2_gram107_run0Rows.map Grid.ofRows
private theorem box27031_2_gram107_run0_eq : (box27031_2_gram103_right.bind (run row27031Orientation.signs 2 0x91747140)) = box27031_2_gram107_run0 := by decide +kernel

private theorem box27031_2_gram107_run : box27031_2_gram103_right.bind (run row27031Orientation.signs 2 0x91747140) = box27031_2_gram107_run0 :=
  box27031_2_gram107_run0_eq

private def box27031_2_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram107_run0 0 0 0 10 (-133355270444452) false).map Grid.toRows)
private def box27031_2_gram107_left : Option (Grid 12) := box27031_2_gram107_leftRows.map Grid.ofRows
private theorem box27031_2_gram107_left_eq : splitChild? row27031Orientation.signs box27031_2_gram107_run0 0 0 0 10 (-133355270444452) false = box27031_2_gram107_left := by decide +kernel

private def box27031_2_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram107_run0 0 0 0 10 (-133355270444452) true).map Grid.toRows)
private def box27031_2_gram107_right : Option (Grid 12) := box27031_2_gram107_rightRows.map Grid.ofRows
private theorem box27031_2_gram107_right_eq : splitChild? row27031Orientation.signs box27031_2_gram107_run0 0 0 0 10 (-133355270444452) true = box27031_2_gram107_right := by decide +kernel

private def box27031_2_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram107_left.bind (run row27031Orientation.signs 30 0x2140213032104297214392a132402130429792a142313240213042313240429792a142312130a97432a021a0a4304230a130a32032a0a270a410a310))).map Grid.toRows)
private def box27031_2_gram108_run0 : Option (Grid 12) := box27031_2_gram108_run0Rows.map Grid.ofRows
private theorem box27031_2_gram108_run0_eq : (box27031_2_gram107_left.bind (run row27031Orientation.signs 30 0x2140213032104297214392a132402130429792a142313240213042313240429792a142312130a97432a021a0a4304230a130a32032a0a270a410a310)) = box27031_2_gram108_run0 := by decide +kernel

private theorem box27031_2_gram108_run : box27031_2_gram107_left.bind (run row27031Orientation.signs 30 0x2140213032104297214392a132402130429792a142313240213042313240429792a142312130a97432a021a0a4304230a130a32032a0a270a410a310) = box27031_2_gram108_run0 :=
  box27031_2_gram108_run0_eq

def box27031_2_gram108 : Tree 12 := .close 30 0x2140213032104297214392a132402130429792a142313240213042313240429792a142312130a97432a021a0a4304230a130a32032a0a270a410a310
private theorem box27031_2_gram108_checked : box27031_2_gram108.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram107_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram108_run (by decide +kernel)

private def box27031_2_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram107_right.bind (run row27031Orientation.signs 8 0x4231213032a04230a32032a0a270a310))).map Grid.toRows)
private def box27031_2_gram109_run0 : Option (Grid 12) := box27031_2_gram109_run0Rows.map Grid.ofRows
private theorem box27031_2_gram109_run0_eq : (box27031_2_gram107_right.bind (run row27031Orientation.signs 8 0x4231213032a04230a32032a0a270a310)) = box27031_2_gram109_run0 := by decide +kernel

private theorem box27031_2_gram109_run : box27031_2_gram107_right.bind (run row27031Orientation.signs 8 0x4231213032a04230a32032a0a270a310) = box27031_2_gram109_run0 :=
  box27031_2_gram109_run0_eq

private def box27031_2_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram109_run0 0 0 0 7 (181253358242383) false).map Grid.toRows)
private def box27031_2_gram109_left : Option (Grid 12) := box27031_2_gram109_leftRows.map Grid.ofRows
private theorem box27031_2_gram109_left_eq : splitChild? row27031Orientation.signs box27031_2_gram109_run0 0 0 0 7 (181253358242383) false = box27031_2_gram109_left := by decide +kernel

private def box27031_2_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram109_run0 0 0 0 7 (181253358242383) true).map Grid.toRows)
private def box27031_2_gram109_right : Option (Grid 12) := box27031_2_gram109_rightRows.map Grid.ofRows
private theorem box27031_2_gram109_right_eq : splitChild? row27031Orientation.signs box27031_2_gram109_run0 0 0 0 7 (181253358242383) true = box27031_2_gram109_right := by decide +kernel

private def box27031_2_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram109_left.bind (run row27031Orientation.signs 12 0x72407420429792a1a9719174a1307130a370a27042707340))).map Grid.toRows)
private def box27031_2_gram110_run0 : Option (Grid 12) := box27031_2_gram110_run0Rows.map Grid.ofRows
private theorem box27031_2_gram110_run0_eq : (box27031_2_gram109_left.bind (run row27031Orientation.signs 12 0x72407420429792a1a9719174a1307130a370a27042707340)) = box27031_2_gram110_run0 := by decide +kernel

private theorem box27031_2_gram110_run : box27031_2_gram109_left.bind (run row27031Orientation.signs 12 0x72407420429792a1a9719174a1307130a370a27042707340) = box27031_2_gram110_run0 :=
  box27031_2_gram110_run0_eq

def box27031_2_gram110 : Tree 12 := .close 12 0x72407420429792a1a9719174a1307130a370a27042707340
private theorem box27031_2_gram110_checked : box27031_2_gram110.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram109_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram110_run (by decide +kernel)

private def box27031_2_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram109_right.bind (run row27031Orientation.signs 12 0x432132402140429792a1a971a130a3209174a27071307320))).map Grid.toRows)
private def box27031_2_gram111_run0 : Option (Grid 12) := box27031_2_gram111_run0Rows.map Grid.ofRows
private theorem box27031_2_gram111_run0_eq : (box27031_2_gram109_right.bind (run row27031Orientation.signs 12 0x432132402140429792a1a971a130a3209174a27071307320)) = box27031_2_gram111_run0 := by decide +kernel

private theorem box27031_2_gram111_run : box27031_2_gram109_right.bind (run row27031Orientation.signs 12 0x432132402140429792a1a971a130a3209174a27071307320) = box27031_2_gram111_run0 :=
  box27031_2_gram111_run0_eq

def box27031_2_gram111 : Tree 12 := .close 12 0x432132402140429792a1a971a130a3209174a27071307320
private theorem box27031_2_gram111_checked : box27031_2_gram111.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram109_right = true :=
  Tree.checkToFrom_close_eq box27031_2_gram111_run (by decide +kernel)

def box27031_2_gram109 : Tree 12 := .split 8 0x4231213032a04230a32032a0a270a310 0 7 (181253358242383) box27031_2_gram110 box27031_2_gram111
private theorem box27031_2_gram109_checked : box27031_2_gram109.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram107_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram109_run box27031_2_gram109_left_eq box27031_2_gram109_right_eq box27031_2_gram110_checked box27031_2_gram111_checked

def box27031_2_gram107 : Tree 12 := .split 2 0x91747140 0 10 (-133355270444452) box27031_2_gram108 box27031_2_gram109
private theorem box27031_2_gram107_checked : box27031_2_gram107.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram103_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram107_run box27031_2_gram107_left_eq box27031_2_gram107_right_eq box27031_2_gram108_checked box27031_2_gram109_checked

def box27031_2_gram103 : Tree 12 := .split 3 0xa320a2707320 4 7 (-157610525625456) box27031_2_gram104 box27031_2_gram107
private theorem box27031_2_gram103_checked : box27031_2_gram103.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram85_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram103_run box27031_2_gram103_left_eq box27031_2_gram103_right_eq box27031_2_gram104_checked box27031_2_gram107_checked

def box27031_2_gram85 : Tree 12 := .split 0 0x0 0 7 (157610525625455) box27031_2_gram86 box27031_2_gram103
private theorem box27031_2_gram85_checked : box27031_2_gram85.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram73_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram85_run box27031_2_gram85_left_eq box27031_2_gram85_right_eq box27031_2_gram86_checked box27031_2_gram103_checked

def box27031_2_gram73 : Tree 12 := .split 1 0x7194 0 10 (-157202243916072) box27031_2_gram74 box27031_2_gram85
private theorem box27031_2_gram73_checked : box27031_2_gram73.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram72_left = true :=
  Tree.checkToFrom_split_eq box27031_2_gram73_run box27031_2_gram73_left_eq box27031_2_gram73_right_eq box27031_2_gram74_checked box27031_2_gram85_checked

private theorem box27031_2_gram112_run : box27031_2_gram72_right.bind (run row27031Orientation.signs 0 0x0) = box27031_2_gram72_right :=
  run_from_zero row27031Orientation.signs 0 box27031_2_gram72_right

private def box27031_2_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram72_right 0 0 0 10 (-157202243916072) false).map Grid.toRows)
private def box27031_2_gram112_left : Option (Grid 12) := box27031_2_gram112_leftRows.map Grid.ofRows
private theorem box27031_2_gram112_left_eq : splitChild? row27031Orientation.signs box27031_2_gram72_right 0 0 0 10 (-157202243916072) false = box27031_2_gram112_left := by decide +kernel

private def box27031_2_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram72_right 0 0 0 10 (-157202243916072) true).map Grid.toRows)
private def box27031_2_gram112_right : Option (Grid 12) := box27031_2_gram112_rightRows.map Grid.ofRows
private theorem box27031_2_gram112_right_eq : splitChild? row27031Orientation.signs box27031_2_gram72_right 0 0 0 10 (-157202243916072) true = box27031_2_gram112_right := by decide +kernel

private def box27031_2_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram112_left.bind (run row27031Orientation.signs 4 0xa230a341a130a410))).map Grid.toRows)
private def box27031_2_gram113_run0 : Option (Grid 12) := box27031_2_gram113_run0Rows.map Grid.ofRows
private theorem box27031_2_gram113_run0_eq : (box27031_2_gram112_left.bind (run row27031Orientation.signs 4 0xa230a341a130a410)) = box27031_2_gram113_run0 := by decide +kernel

private theorem box27031_2_gram113_run : box27031_2_gram112_left.bind (run row27031Orientation.signs 4 0xa230a341a130a410) = box27031_2_gram113_run0 :=
  box27031_2_gram113_run0_eq

private def box27031_2_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram113_run0 0 0 0 7 (157610525625455) false).map Grid.toRows)
private def box27031_2_gram113_left : Option (Grid 12) := box27031_2_gram113_leftRows.map Grid.ofRows
private theorem box27031_2_gram113_left_eq : splitChild? row27031Orientation.signs box27031_2_gram113_run0 0 0 0 7 (157610525625455) false = box27031_2_gram113_left := by decide +kernel

private def box27031_2_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram113_run0 0 0 0 7 (157610525625455) true).map Grid.toRows)
private def box27031_2_gram113_right : Option (Grid 12) := box27031_2_gram113_rightRows.map Grid.ofRows
private theorem box27031_2_gram113_right_eq : splitChild? row27031Orientation.signs box27031_2_gram113_run0 0 0 0 7 (157610525625455) true = box27031_2_gram113_right := by decide +kernel

private def box27031_2_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram113_left.bind (run row27031Orientation.signs 7 0xa230541050a1a341a130a320a270))).map Grid.toRows)
private def box27031_2_gram114_run0 : Option (Grid 12) := box27031_2_gram114_run0Rows.map Grid.ofRows
private theorem box27031_2_gram114_run0_eq : (box27031_2_gram113_left.bind (run row27031Orientation.signs 7 0xa230541050a1a341a130a320a270)) = box27031_2_gram114_run0 := by decide +kernel

private theorem box27031_2_gram114_run : box27031_2_gram113_left.bind (run row27031Orientation.signs 7 0xa230541050a1a341a130a320a270) = box27031_2_gram114_run0 :=
  box27031_2_gram114_run0_eq

private def box27031_2_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram114_run0 0 0 4 7 (-63039195157743) false).map Grid.toRows)
private def box27031_2_gram114_left : Option (Grid 12) := box27031_2_gram114_leftRows.map Grid.ofRows
private theorem box27031_2_gram114_left_eq : splitChild? row27031Orientation.signs box27031_2_gram114_run0 0 0 4 7 (-63039195157743) false = box27031_2_gram114_left := by decide +kernel

private def box27031_2_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram114_run0 0 0 4 7 (-63039195157743) true).map Grid.toRows)
private def box27031_2_gram114_right : Option (Grid 12) := box27031_2_gram114_rightRows.map Grid.ofRows
private theorem box27031_2_gram114_right_eq : splitChild? row27031Orientation.signs box27031_2_gram114_run0 0 0 4 7 (-63039195157743) true = box27031_2_gram114_right := by decide +kernel

private def box27031_2_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram114_left.bind (run row27031Orientation.signs 5 0x423132402140427042a7))).map Grid.toRows)
private def box27031_2_gram115_run0 : Option (Grid 12) := box27031_2_gram115_run0Rows.map Grid.ofRows
private theorem box27031_2_gram115_run0_eq : (box27031_2_gram114_left.bind (run row27031Orientation.signs 5 0x423132402140427042a7)) = box27031_2_gram115_run0 := by decide +kernel

private theorem box27031_2_gram115_run : box27031_2_gram114_left.bind (run row27031Orientation.signs 5 0x423132402140427042a7) = box27031_2_gram115_run0 :=
  box27031_2_gram115_run0_eq

def box27031_2_gram115 : Tree 12 := .close 5 0x423132402140427042a7
private theorem box27031_2_gram115_checked : box27031_2_gram115.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram114_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram115_run (by decide +kernel)

private def box27031_2_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram114_right.bind (run row27031Orientation.signs 4 0xa471714071a57540))).map Grid.toRows)
private def box27031_2_gram116_run0 : Option (Grid 12) := box27031_2_gram116_run0Rows.map Grid.ofRows
private theorem box27031_2_gram116_run0_eq : (box27031_2_gram114_right.bind (run row27031Orientation.signs 4 0xa471714071a57540)) = box27031_2_gram116_run0 := by decide +kernel

private theorem box27031_2_gram116_run : box27031_2_gram114_right.bind (run row27031Orientation.signs 4 0xa471714071a57540) = box27031_2_gram116_run0 :=
  box27031_2_gram116_run0_eq

def box27031_2_gram116 : Tree 12 := .close 4 0xa471714071a57540
private theorem box27031_2_gram116_checked : box27031_2_gram116.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram114_right = true :=
  Tree.checkToFrom_close_eq box27031_2_gram116_run (by decide +kernel)

def box27031_2_gram114 : Tree 12 := .split 7 0xa230541050a1a341a130a320a270 4 7 (-63039195157743) box27031_2_gram115 box27031_2_gram116
private theorem box27031_2_gram114_checked : box27031_2_gram114.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram113_left = true :=
  Tree.checkToFrom_split_eq box27031_2_gram114_run box27031_2_gram114_left_eq box27031_2_gram114_right_eq box27031_2_gram115_checked box27031_2_gram116_checked

private def box27031_2_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram113_right.bind (run row27031Orientation.signs 17 0x432132a0a23042302130a320321042a732402140a23042a7a341a431a130a320a270))).map Grid.toRows)
private def box27031_2_gram117_run0 : Option (Grid 12) := box27031_2_gram117_run0Rows.map Grid.ofRows
private theorem box27031_2_gram117_run0_eq : (box27031_2_gram113_right.bind (run row27031Orientation.signs 17 0x432132a0a23042302130a320321042a732402140a23042a7a341a431a130a320a270)) = box27031_2_gram117_run0 := by decide +kernel

private theorem box27031_2_gram117_run : box27031_2_gram113_right.bind (run row27031Orientation.signs 17 0x432132a0a23042302130a320321042a732402140a23042a7a341a431a130a320a270) = box27031_2_gram117_run0 :=
  box27031_2_gram117_run0_eq

def box27031_2_gram117 : Tree 12 := .close 17 0x432132a0a23042302130a320321042a732402140a23042a7a341a431a130a320a270
private theorem box27031_2_gram117_checked : box27031_2_gram117.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram113_right = true :=
  Tree.checkToFrom_close_eq box27031_2_gram117_run (by decide +kernel)

def box27031_2_gram113 : Tree 12 := .split 4 0xa230a341a130a410 0 7 (157610525625455) box27031_2_gram114 box27031_2_gram117
private theorem box27031_2_gram113_checked : box27031_2_gram113.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram112_left = true :=
  Tree.checkToFrom_split_eq box27031_2_gram113_run box27031_2_gram113_left_eq box27031_2_gram113_right_eq box27031_2_gram114_checked box27031_2_gram117_checked

private def box27031_2_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram112_right.bind (run row27031Orientation.signs 1 0xa410))).map Grid.toRows)
private def box27031_2_gram118_run0 : Option (Grid 12) := box27031_2_gram118_run0Rows.map Grid.ofRows
private theorem box27031_2_gram118_run0_eq : (box27031_2_gram112_right.bind (run row27031Orientation.signs 1 0xa410)) = box27031_2_gram118_run0 := by decide +kernel

private theorem box27031_2_gram118_run : box27031_2_gram112_right.bind (run row27031Orientation.signs 1 0xa410) = box27031_2_gram118_run0 :=
  box27031_2_gram118_run0_eq

private def box27031_2_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram118_run0 0 0 0 7 (157610525625455) false).map Grid.toRows)
private def box27031_2_gram118_left : Option (Grid 12) := box27031_2_gram118_leftRows.map Grid.ofRows
private theorem box27031_2_gram118_left_eq : splitChild? row27031Orientation.signs box27031_2_gram118_run0 0 0 0 7 (157610525625455) false = box27031_2_gram118_left := by decide +kernel

private def box27031_2_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram118_run0 0 0 0 7 (157610525625455) true).map Grid.toRows)
private def box27031_2_gram118_right : Option (Grid 12) := box27031_2_gram118_rightRows.map Grid.ofRows
private theorem box27031_2_gram118_right_eq : splitChild? row27031Orientation.signs box27031_2_gram118_run0 0 0 0 7 (157610525625455) true = box27031_2_gram118_right := by decide +kernel

private def box27031_2_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram118_left.bind (run row27031Orientation.signs 4 0x7120213032a0a270))).map Grid.toRows)
private def box27031_2_gram119_run0 : Option (Grid 12) := box27031_2_gram119_run0Rows.map Grid.ofRows
private theorem box27031_2_gram119_run0_eq : (box27031_2_gram118_left.bind (run row27031Orientation.signs 4 0x7120213032a0a270)) = box27031_2_gram119_run0 := by decide +kernel

private theorem box27031_2_gram119_run : box27031_2_gram118_left.bind (run row27031Orientation.signs 4 0x7120213032a0a270) = box27031_2_gram119_run0 :=
  box27031_2_gram119_run0_eq

private def box27031_2_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram119_run0 0 0 4 7 (-63039195157743) false).map Grid.toRows)
private def box27031_2_gram119_left : Option (Grid 12) := box27031_2_gram119_leftRows.map Grid.ofRows
private theorem box27031_2_gram119_left_eq : splitChild? row27031Orientation.signs box27031_2_gram119_run0 0 0 4 7 (-63039195157743) false = box27031_2_gram119_left := by decide +kernel

private def box27031_2_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram119_run0 0 0 4 7 (-63039195157743) true).map Grid.toRows)
private def box27031_2_gram119_right : Option (Grid 12) := box27031_2_gram119_rightRows.map Grid.ofRows
private theorem box27031_2_gram119_right_eq : splitChild? row27031Orientation.signs box27031_2_gram119_run0 0 0 4 7 (-63039195157743) true = box27031_2_gram119_right := by decide +kernel

private theorem box27031_2_gram120_run : box27031_2_gram119_left.bind (run row27031Orientation.signs 0 0x0) = box27031_2_gram119_left :=
  run_from_zero row27031Orientation.signs 0 box27031_2_gram119_left

private def box27031_2_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram119_left 0 0 0 10 (-133355270444452) false).map Grid.toRows)
private def box27031_2_gram120_left : Option (Grid 12) := box27031_2_gram120_leftRows.map Grid.ofRows
private theorem box27031_2_gram120_left_eq : splitChild? row27031Orientation.signs box27031_2_gram119_left 0 0 0 10 (-133355270444452) false = box27031_2_gram120_left := by decide +kernel

private def box27031_2_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram119_left 0 0 0 10 (-133355270444452) true).map Grid.toRows)
private def box27031_2_gram120_right : Option (Grid 12) := box27031_2_gram120_rightRows.map Grid.ofRows
private theorem box27031_2_gram120_right_eq : splitChild? row27031Orientation.signs box27031_2_gram119_left 0 0 0 10 (-133355270444452) true = box27031_2_gram120_right := by decide +kernel

private def box27031_2_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram120_left.bind (run row27031Orientation.signs 8 0x704242314230213042a732a0a470a320))).map Grid.toRows)
private def box27031_2_gram121_run0 : Option (Grid 12) := box27031_2_gram121_run0Rows.map Grid.ofRows
private theorem box27031_2_gram121_run0_eq : (box27031_2_gram120_left.bind (run row27031Orientation.signs 8 0x704242314230213042a732a0a470a320)) = box27031_2_gram121_run0 := by decide +kernel

private theorem box27031_2_gram121_run : box27031_2_gram120_left.bind (run row27031Orientation.signs 8 0x704242314230213042a732a0a470a320) = box27031_2_gram121_run0 :=
  box27031_2_gram121_run0_eq

def box27031_2_gram121 : Tree 12 := .close 8 0x704242314230213042a732a0a470a320
private theorem box27031_2_gram121_checked : box27031_2_gram121.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram120_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram121_run (by decide +kernel)

private def box27031_2_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram120_right.bind (run row27031Orientation.signs 14 0x7432423174a073a032a0a340a4304230a32042a732a0a470a270a410))).map Grid.toRows)
private def box27031_2_gram122_run0 : Option (Grid 12) := box27031_2_gram122_run0Rows.map Grid.ofRows
private theorem box27031_2_gram122_run0_eq : (box27031_2_gram120_right.bind (run row27031Orientation.signs 14 0x7432423174a073a032a0a340a4304230a32042a732a0a470a270a410)) = box27031_2_gram122_run0 := by decide +kernel

private theorem box27031_2_gram122_run : box27031_2_gram120_right.bind (run row27031Orientation.signs 14 0x7432423174a073a032a0a340a4304230a32042a732a0a470a270a410) = box27031_2_gram122_run0 :=
  box27031_2_gram122_run0_eq

def box27031_2_gram122 : Tree 12 := .close 14 0x7432423174a073a032a0a340a4304230a32042a732a0a470a270a410
private theorem box27031_2_gram122_checked : box27031_2_gram122.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram120_right = true :=
  Tree.checkToFrom_close_eq box27031_2_gram122_run (by decide +kernel)

def box27031_2_gram120 : Tree 12 := .split 0 0x0 0 10 (-133355270444452) box27031_2_gram121 box27031_2_gram122
private theorem box27031_2_gram120_checked : box27031_2_gram120.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram119_left = true :=
  Tree.checkToFrom_split_eq box27031_2_gram120_run box27031_2_gram120_left_eq box27031_2_gram120_right_eq box27031_2_gram121_checked box27031_2_gram122_checked

private def box27031_2_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram119_right.bind (run row27031Orientation.signs 9 0x743173a0a370a340714071307341a4707140))).map Grid.toRows)
private def box27031_2_gram123_run0 : Option (Grid 12) := box27031_2_gram123_run0Rows.map Grid.ofRows
private theorem box27031_2_gram123_run0_eq : (box27031_2_gram119_right.bind (run row27031Orientation.signs 9 0x743173a0a370a340714071307341a4707140)) = box27031_2_gram123_run0 := by decide +kernel

private theorem box27031_2_gram123_run : box27031_2_gram119_right.bind (run row27031Orientation.signs 9 0x743173a0a370a340714071307341a4707140) = box27031_2_gram123_run0 :=
  box27031_2_gram123_run0_eq

def box27031_2_gram123 : Tree 12 := .close 9 0x743173a0a370a340714071307341a4707140
private theorem box27031_2_gram123_checked : box27031_2_gram123.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram119_right = true :=
  Tree.checkToFrom_close_eq box27031_2_gram123_run (by decide +kernel)

def box27031_2_gram119 : Tree 12 := .split 4 0x7120213032a0a270 4 7 (-63039195157743) box27031_2_gram120 box27031_2_gram123
private theorem box27031_2_gram119_checked : box27031_2_gram119.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram118_left = true :=
  Tree.checkToFrom_split_eq box27031_2_gram119_run box27031_2_gram119_left_eq box27031_2_gram119_right_eq box27031_2_gram120_checked box27031_2_gram123_checked

private def box27031_2_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram118_right.bind (run row27031Orientation.signs 4 0x423032a0a2707320))).map Grid.toRows)
private def box27031_2_gram124_run0 : Option (Grid 12) := box27031_2_gram124_run0Rows.map Grid.ofRows
private theorem box27031_2_gram124_run0_eq : (box27031_2_gram118_right.bind (run row27031Orientation.signs 4 0x423032a0a2707320)) = box27031_2_gram124_run0 := by decide +kernel

private theorem box27031_2_gram124_run : box27031_2_gram118_right.bind (run row27031Orientation.signs 4 0x423032a0a2707320) = box27031_2_gram124_run0 :=
  box27031_2_gram124_run0_eq

private def box27031_2_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram124_run0 0 0 4 7 (-63039195157743) false).map Grid.toRows)
private def box27031_2_gram124_left : Option (Grid 12) := box27031_2_gram124_leftRows.map Grid.ofRows
private theorem box27031_2_gram124_left_eq : splitChild? row27031Orientation.signs box27031_2_gram124_run0 0 0 4 7 (-63039195157743) false = box27031_2_gram124_left := by decide +kernel

private def box27031_2_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram124_run0 0 0 4 7 (-63039195157743) true).map Grid.toRows)
private def box27031_2_gram124_right : Option (Grid 12) := box27031_2_gram124_rightRows.map Grid.ofRows
private theorem box27031_2_gram124_right_eq : splitChild? row27031Orientation.signs box27031_2_gram124_run0 0 0 4 7 (-63039195157743) true = box27031_2_gram124_right := by decide +kernel

private def box27031_2_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram124_left.bind (run row27031Orientation.signs 1 0x4297))).map Grid.toRows)
private def box27031_2_gram125_run0 : Option (Grid 12) := box27031_2_gram125_run0Rows.map Grid.ofRows
private theorem box27031_2_gram125_run0_eq : (box27031_2_gram124_left.bind (run row27031Orientation.signs 1 0x4297)) = box27031_2_gram125_run0 := by decide +kernel

private theorem box27031_2_gram125_run : box27031_2_gram124_left.bind (run row27031Orientation.signs 1 0x4297) = box27031_2_gram125_run0 :=
  box27031_2_gram125_run0_eq

private def box27031_2_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram125_run0 0 0 0 10 (-133355270444452) false).map Grid.toRows)
private def box27031_2_gram125_left : Option (Grid 12) := box27031_2_gram125_leftRows.map Grid.ofRows
private theorem box27031_2_gram125_left_eq : splitChild? row27031Orientation.signs box27031_2_gram125_run0 0 0 0 10 (-133355270444452) false = box27031_2_gram125_left := by decide +kernel

private def box27031_2_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram125_run0 0 0 0 10 (-133355270444452) true).map Grid.toRows)
private def box27031_2_gram125_right : Option (Grid 12) := box27031_2_gram125_rightRows.map Grid.ofRows
private theorem box27031_2_gram125_right_eq : splitChild? row27031Orientation.signs box27031_2_gram125_run0 0 0 0 10 (-133355270444452) true = box27031_2_gram125_right := by decide +kernel

private def box27031_2_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram125_left.bind (run row27031Orientation.signs 4 0xa130a32073a0a410))).map Grid.toRows)
private def box27031_2_gram126_run0 : Option (Grid 12) := box27031_2_gram126_run0Rows.map Grid.ofRows
private theorem box27031_2_gram126_run0_eq : (box27031_2_gram125_left.bind (run row27031Orientation.signs 4 0xa130a32073a0a410)) = box27031_2_gram126_run0 := by decide +kernel

private theorem box27031_2_gram126_run : box27031_2_gram125_left.bind (run row27031Orientation.signs 4 0xa130a32073a0a410) = box27031_2_gram126_run0 :=
  box27031_2_gram126_run0_eq

private def box27031_2_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram126_run0 0 0 0 7 (181253358242383) false).map Grid.toRows)
private def box27031_2_gram126_left : Option (Grid 12) := box27031_2_gram126_leftRows.map Grid.ofRows
private theorem box27031_2_gram126_left_eq : splitChild? row27031Orientation.signs box27031_2_gram126_run0 0 0 0 7 (181253358242383) false = box27031_2_gram126_left := by decide +kernel

private def box27031_2_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram126_run0 0 0 0 7 (181253358242383) true).map Grid.toRows)
private def box27031_2_gram126_right : Option (Grid 12) := box27031_2_gram126_rightRows.map Grid.ofRows
private theorem box27031_2_gram126_right_eq : splitChild? row27031Orientation.signs box27031_2_gram126_run0 0 0 0 7 (181253358242383) true = box27031_2_gram126_right := by decide +kernel

private def box27031_2_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram126_left.bind (run row27031Orientation.signs 4 0x43a0a470a3707340))).map Grid.toRows)
private def box27031_2_gram127_run0 : Option (Grid 12) := box27031_2_gram127_run0Rows.map Grid.ofRows
private theorem box27031_2_gram127_run0_eq : (box27031_2_gram126_left.bind (run row27031Orientation.signs 4 0x43a0a470a3707340)) = box27031_2_gram127_run0 := by decide +kernel

private theorem box27031_2_gram127_run : box27031_2_gram126_left.bind (run row27031Orientation.signs 4 0x43a0a470a3707340) = box27031_2_gram127_run0 :=
  box27031_2_gram127_run0_eq

def box27031_2_gram127 : Tree 12 := .close 4 0x43a0a470a3707340
private theorem box27031_2_gram127_checked : box27031_2_gram127.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram126_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram127_run (by decide +kernel)

private def box27031_2_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram126_right.bind (run row27031Orientation.signs 5 0xa074a471714071307320))).map Grid.toRows)
private def box27031_2_gram128_run0 : Option (Grid 12) := box27031_2_gram128_run0Rows.map Grid.ofRows
private theorem box27031_2_gram128_run0_eq : (box27031_2_gram126_right.bind (run row27031Orientation.signs 5 0xa074a471714071307320)) = box27031_2_gram128_run0 := by decide +kernel

private theorem box27031_2_gram128_run : box27031_2_gram126_right.bind (run row27031Orientation.signs 5 0xa074a471714071307320) = box27031_2_gram128_run0 :=
  box27031_2_gram128_run0_eq

def box27031_2_gram128 : Tree 12 := .close 5 0xa074a471714071307320
private theorem box27031_2_gram128_checked : box27031_2_gram128.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram126_right = true :=
  Tree.checkToFrom_close_eq box27031_2_gram128_run (by decide +kernel)

def box27031_2_gram126 : Tree 12 := .split 4 0xa130a32073a0a410 0 7 (181253358242383) box27031_2_gram127 box27031_2_gram128
private theorem box27031_2_gram126_checked : box27031_2_gram126.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram125_left = true :=
  Tree.checkToFrom_split_eq box27031_2_gram126_run box27031_2_gram126_left_eq box27031_2_gram126_right_eq box27031_2_gram127_checked box27031_2_gram128_checked

private def box27031_2_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram125_right.bind (run row27031Orientation.signs 5 0x4231423073a032a0a310))).map Grid.toRows)
private def box27031_2_gram129_run0 : Option (Grid 12) := box27031_2_gram129_run0Rows.map Grid.ofRows
private theorem box27031_2_gram129_run0_eq : (box27031_2_gram125_right.bind (run row27031Orientation.signs 5 0x4231423073a032a0a310)) = box27031_2_gram129_run0 := by decide +kernel

private theorem box27031_2_gram129_run : box27031_2_gram125_right.bind (run row27031Orientation.signs 5 0x4231423073a032a0a310) = box27031_2_gram129_run0 :=
  box27031_2_gram129_run0_eq

private def box27031_2_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram129_run0 0 0 0 7 (181253358242383) false).map Grid.toRows)
private def box27031_2_gram129_left : Option (Grid 12) := box27031_2_gram129_leftRows.map Grid.ofRows
private theorem box27031_2_gram129_left_eq : splitChild? row27031Orientation.signs box27031_2_gram129_run0 0 0 0 7 (181253358242383) false = box27031_2_gram129_left := by decide +kernel

private def box27031_2_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_2_gram129_run0 0 0 0 7 (181253358242383) true).map Grid.toRows)
private def box27031_2_gram129_right : Option (Grid 12) := box27031_2_gram129_rightRows.map Grid.ofRows
private theorem box27031_2_gram129_right_eq : splitChild? row27031Orientation.signs box27031_2_gram129_run0 0 0 0 7 (181253358242383) true = box27031_2_gram129_right := by decide +kernel

private def box27031_2_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram129_left.bind (run row27031Orientation.signs 5 0x72407420429792744270))).map Grid.toRows)
private def box27031_2_gram130_run0 : Option (Grid 12) := box27031_2_gram130_run0Rows.map Grid.ofRows
private theorem box27031_2_gram130_run0_eq : (box27031_2_gram129_left.bind (run row27031Orientation.signs 5 0x72407420429792744270)) = box27031_2_gram130_run0 := by decide +kernel

private theorem box27031_2_gram130_run : box27031_2_gram129_left.bind (run row27031Orientation.signs 5 0x72407420429792744270) = box27031_2_gram130_run0 :=
  box27031_2_gram130_run0_eq

def box27031_2_gram130 : Tree 12 := .close 5 0x72407420429792744270
private theorem box27031_2_gram130_checked : box27031_2_gram130.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram129_left = true :=
  Tree.checkToFrom_close_eq box27031_2_gram130_run (by decide +kernel)

private def box27031_2_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram129_right.bind (run row27031Orientation.signs 13 0x429792a1a971a1302130917432a0a370a2704270714071307320))).map Grid.toRows)
private def box27031_2_gram131_run0 : Option (Grid 12) := box27031_2_gram131_run0Rows.map Grid.ofRows
private theorem box27031_2_gram131_run0_eq : (box27031_2_gram129_right.bind (run row27031Orientation.signs 13 0x429792a1a971a1302130917432a0a370a2704270714071307320)) = box27031_2_gram131_run0 := by decide +kernel

private theorem box27031_2_gram131_run : box27031_2_gram129_right.bind (run row27031Orientation.signs 13 0x429792a1a971a1302130917432a0a370a2704270714071307320) = box27031_2_gram131_run0 :=
  box27031_2_gram131_run0_eq

def box27031_2_gram131 : Tree 12 := .close 13 0x429792a1a971a1302130917432a0a370a2704270714071307320
private theorem box27031_2_gram131_checked : box27031_2_gram131.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram129_right = true :=
  Tree.checkToFrom_close_eq box27031_2_gram131_run (by decide +kernel)

def box27031_2_gram129 : Tree 12 := .split 5 0x4231423073a032a0a310 0 7 (181253358242383) box27031_2_gram130 box27031_2_gram131
private theorem box27031_2_gram129_checked : box27031_2_gram129.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram125_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram129_run box27031_2_gram129_left_eq box27031_2_gram129_right_eq box27031_2_gram130_checked box27031_2_gram131_checked

def box27031_2_gram125 : Tree 12 := .split 1 0x4297 0 10 (-133355270444452) box27031_2_gram126 box27031_2_gram129
private theorem box27031_2_gram125_checked : box27031_2_gram125.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram124_left = true :=
  Tree.checkToFrom_split_eq box27031_2_gram125_run box27031_2_gram125_left_eq box27031_2_gram125_right_eq box27031_2_gram126_checked box27031_2_gram129_checked

private def box27031_2_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_2_gram124_right.bind (run row27031Orientation.signs 6 0x324142314270214042a7a470))).map Grid.toRows)
private def box27031_2_gram132_run0 : Option (Grid 12) := box27031_2_gram132_run0Rows.map Grid.ofRows
private theorem box27031_2_gram132_run0_eq : (box27031_2_gram124_right.bind (run row27031Orientation.signs 6 0x324142314270214042a7a470)) = box27031_2_gram132_run0 := by decide +kernel

private theorem box27031_2_gram132_run : box27031_2_gram124_right.bind (run row27031Orientation.signs 6 0x324142314270214042a7a470) = box27031_2_gram132_run0 :=
  box27031_2_gram132_run0_eq

def box27031_2_gram132 : Tree 12 := .close 6 0x324142314270214042a7a470
private theorem box27031_2_gram132_checked : box27031_2_gram132.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram124_right = true :=
  Tree.checkToFrom_close_eq box27031_2_gram132_run (by decide +kernel)

def box27031_2_gram124 : Tree 12 := .split 4 0x423032a0a2707320 4 7 (-63039195157743) box27031_2_gram125 box27031_2_gram132
private theorem box27031_2_gram124_checked : box27031_2_gram124.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram118_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram124_run box27031_2_gram124_left_eq box27031_2_gram124_right_eq box27031_2_gram125_checked box27031_2_gram132_checked

def box27031_2_gram118 : Tree 12 := .split 1 0xa410 0 7 (157610525625455) box27031_2_gram119 box27031_2_gram124
private theorem box27031_2_gram118_checked : box27031_2_gram118.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram112_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram118_run box27031_2_gram118_left_eq box27031_2_gram118_right_eq box27031_2_gram119_checked box27031_2_gram124_checked

def box27031_2_gram112 : Tree 12 := .split 0 0x0 0 10 (-157202243916072) box27031_2_gram113 box27031_2_gram118
private theorem box27031_2_gram112_checked : box27031_2_gram112.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram72_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram112_run box27031_2_gram112_left_eq box27031_2_gram112_right_eq box27031_2_gram113_checked box27031_2_gram118_checked

def box27031_2_gram72 : Tree 12 := .split 1 0x7320 4 7 (-110324860391599) box27031_2_gram73 box27031_2_gram112
theorem box27031_2_gram72_checked : box27031_2_gram72.checkToFrom row27031Orientation.signs (fun _ => false) box27031_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box27031_2_gram72_run box27031_2_gram72_left_eq box27031_2_gram72_right_eq box27031_2_gram73_checked box27031_2_gram112_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
