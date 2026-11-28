module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part25.Row11175Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part25.Row11175Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11175 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11175_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11175Pattern row11175Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box11175_6_start : Option (Grid 12) := box11175_6_startRows.map Grid.ofRows
private theorem box11175_6_start_eq : (some (angleStart row11175Pattern row11175Cuts (206004498580110, 206373934487043))) = box11175_6_start := by decide +kernel

private def box11175_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_6_start.bind (run row11175Orientation.signs 13 0x321072b9b285b3712140b19782b5b285b1a782b5b285b173b7a9))).map Grid.toRows)
private def box11175_6_gram0_run0 : Option (Grid 12) := box11175_6_gram0_run0Rows.map Grid.ofRows
private theorem box11175_6_gram0_run0_eq : (box11175_6_start.bind (run row11175Orientation.signs 13 0x321072b9b285b3712140b19782b5b285b1a782b5b285b173b7a9)) = box11175_6_gram0_run0 := by decide +kernel

private theorem box11175_6_gram0_run : box11175_6_start.bind (run row11175Orientation.signs 13 0x321072b9b285b3712140b19782b5b285b1a782b5b285b173b7a9) = box11175_6_gram0_run0 :=
  box11175_6_gram0_run0_eq

private def box11175_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_6_gram0_run0 0 0 3 6 (104489128397955) false).map Grid.toRows)
private def box11175_6_gram0_left : Option (Grid 12) := box11175_6_gram0_leftRows.map Grid.ofRows
private theorem box11175_6_gram0_left_eq : splitChild? row11175Orientation.signs box11175_6_gram0_run0 0 0 3 6 (104489128397955) false = box11175_6_gram0_left := by decide +kernel

private def box11175_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_6_gram0_run0 0 0 3 6 (104489128397955) true).map Grid.toRows)
private def box11175_6_gram0_right : Option (Grid 12) := box11175_6_gram0_rightRows.map Grid.ofRows
private theorem box11175_6_gram0_right_eq : splitChild? row11175Orientation.signs box11175_6_gram0_run0 0 0 3 6 (104489128397955) true = box11175_6_gram0_right := by decide +kernel

private theorem box11175_6_gram1_run : box11175_6_gram0_left.bind (run row11175Orientation.signs 0 0x0) = box11175_6_gram0_left :=
  run_from_zero row11175Orientation.signs 0 box11175_6_gram0_left

private def box11175_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_6_gram0_left 0 0 3 4 (101688156262597) false).map Grid.toRows)
private def box11175_6_gram1_left : Option (Grid 12) := box11175_6_gram1_leftRows.map Grid.ofRows
private theorem box11175_6_gram1_left_eq : splitChild? row11175Orientation.signs box11175_6_gram0_left 0 0 3 4 (101688156262597) false = box11175_6_gram1_left := by decide +kernel

private def box11175_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_6_gram0_left 0 0 3 4 (101688156262597) true).map Grid.toRows)
private def box11175_6_gram1_right : Option (Grid 12) := box11175_6_gram1_rightRows.map Grid.ofRows
private theorem box11175_6_gram1_right_eq : splitChild? row11175Orientation.signs box11175_6_gram0_left 0 0 3 4 (101688156262597) true = box11175_6_gram1_right := by decide +kernel

private theorem box11175_6_gram2_run : box11175_6_gram1_left.bind (run row11175Orientation.signs 0 0x0) = box11175_6_gram1_left :=
  run_from_zero row11175Orientation.signs 0 box11175_6_gram1_left

private def box11175_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_6_gram1_left 0 0 3 6 (62276618241966) false).map Grid.toRows)
private def box11175_6_gram2_left : Option (Grid 12) := box11175_6_gram2_leftRows.map Grid.ofRows
private theorem box11175_6_gram2_left_eq : splitChild? row11175Orientation.signs box11175_6_gram1_left 0 0 3 6 (62276618241966) false = box11175_6_gram2_left := by decide +kernel

private def box11175_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_6_gram1_left 0 0 3 6 (62276618241966) true).map Grid.toRows)
private def box11175_6_gram2_right : Option (Grid 12) := box11175_6_gram2_rightRows.map Grid.ofRows
private theorem box11175_6_gram2_right_eq : splitChild? row11175Orientation.signs box11175_6_gram1_left 0 0 3 6 (62276618241966) true = box11175_6_gram2_right := by decide +kernel

private def box11175_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_6_gram2_left.bind (run row11175Orientation.signs 1 0xb673))).map Grid.toRows)
private def box11175_6_gram3_run0 : Option (Grid 12) := box11175_6_gram3_run0Rows.map Grid.ofRows
private theorem box11175_6_gram3_run0_eq : (box11175_6_gram2_left.bind (run row11175Orientation.signs 1 0xb673)) = box11175_6_gram3_run0 := by decide +kernel

private theorem box11175_6_gram3_run : box11175_6_gram2_left.bind (run row11175Orientation.signs 1 0xb673) = box11175_6_gram3_run0 :=
  box11175_6_gram3_run0_eq

private def box11175_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_6_gram3_run0 0 0 3 4 (60876132174287) false).map Grid.toRows)
private def box11175_6_gram3_left : Option (Grid 12) := box11175_6_gram3_leftRows.map Grid.ofRows
private theorem box11175_6_gram3_left_eq : splitChild? row11175Orientation.signs box11175_6_gram3_run0 0 0 3 4 (60876132174287) false = box11175_6_gram3_left := by decide +kernel

private def box11175_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_6_gram3_run0 0 0 3 4 (60876132174287) true).map Grid.toRows)
private def box11175_6_gram3_right : Option (Grid 12) := box11175_6_gram3_rightRows.map Grid.ofRows
private theorem box11175_6_gram3_right_eq : splitChild? row11175Orientation.signs box11175_6_gram3_run0 0 0 3 4 (60876132174287) true = box11175_6_gram3_right := by decide +kernel

private def box11175_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_6_gram3_left.bind (run row11175Orientation.signs 2 0x32404031))).map Grid.toRows)
private def box11175_6_gram4_run0 : Option (Grid 12) := box11175_6_gram4_run0Rows.map Grid.ofRows
private theorem box11175_6_gram4_run0_eq : (box11175_6_gram3_left.bind (run row11175Orientation.signs 2 0x32404031)) = box11175_6_gram4_run0 := by decide +kernel

private theorem box11175_6_gram4_run : box11175_6_gram3_left.bind (run row11175Orientation.signs 2 0x32404031) = box11175_6_gram4_run0 :=
  box11175_6_gram4_run0_eq

private def box11175_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_6_gram4_run0 0 0 3 6 (41170363163972) false).map Grid.toRows)
private def box11175_6_gram4_left : Option (Grid 12) := box11175_6_gram4_leftRows.map Grid.ofRows
private theorem box11175_6_gram4_left_eq : splitChild? row11175Orientation.signs box11175_6_gram4_run0 0 0 3 6 (41170363163972) false = box11175_6_gram4_left := by decide +kernel

private def box11175_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_6_gram4_run0 0 0 3 6 (41170363163972) true).map Grid.toRows)
private def box11175_6_gram4_right : Option (Grid 12) := box11175_6_gram4_rightRows.map Grid.ofRows
private theorem box11175_6_gram4_right_eq : splitChild? row11175Orientation.signs box11175_6_gram4_run0 0 0 3 6 (41170363163972) true = box11175_6_gram4_right := by decide +kernel

private def box11175_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_6_gram4_left.bind (run row11175Orientation.signs 23 0x32b5b285b36582545463b263b6535462b6526532b671b3713210b17371632163326021303210b673216360326031))).map Grid.toRows)
private def box11175_6_gram5_run0 : Option (Grid 12) := box11175_6_gram5_run0Rows.map Grid.ofRows
private theorem box11175_6_gram5_run0_eq : (box11175_6_gram4_left.bind (run row11175Orientation.signs 23 0x32b5b285b36582545463b263b6535462b6526532b671b3713210b17371632163326021303210b673216360326031)) = box11175_6_gram5_run0 := by decide +kernel

private theorem box11175_6_gram5_run : box11175_6_gram4_left.bind (run row11175Orientation.signs 23 0x32b5b285b36582545463b263b6535462b6526532b671b3713210b17371632163326021303210b673216360326031) = box11175_6_gram5_run0 :=
  box11175_6_gram5_run0_eq

def box11175_6_gram5 : Tree 12 := .close 23 0x32b5b285b36582545463b263b6535462b6526532b671b3713210b17371632163326021303210b673216360326031
private theorem box11175_6_gram5_checked : box11175_6_gram5.checkToFrom row11175Orientation.signs (fun _ => false) box11175_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box11175_6_gram5_run (by decide +kernel)

private def box11175_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_6_gram4_right.bind (run row11175Orientation.signs 3 0x9364b6736031))).map Grid.toRows)
private def box11175_6_gram6_run0 : Option (Grid 12) := box11175_6_gram6_run0Rows.map Grid.ofRows
private theorem box11175_6_gram6_run0_eq : (box11175_6_gram4_right.bind (run row11175Orientation.signs 3 0x9364b6736031)) = box11175_6_gram6_run0 := by decide +kernel

private theorem box11175_6_gram6_run : box11175_6_gram4_right.bind (run row11175Orientation.signs 3 0x9364b6736031) = box11175_6_gram6_run0 :=
  box11175_6_gram6_run0_eq

private def box11175_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_6_gram6_run0 0 0 3 4 (40470120130132) false).map Grid.toRows)
private def box11175_6_gram6_left : Option (Grid 12) := box11175_6_gram6_leftRows.map Grid.ofRows
private theorem box11175_6_gram6_left_eq : splitChild? row11175Orientation.signs box11175_6_gram6_run0 0 0 3 4 (40470120130132) false = box11175_6_gram6_left := by decide +kernel

private def box11175_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_6_gram6_run0 0 0 3 4 (40470120130132) true).map Grid.toRows)
private def box11175_6_gram6_right : Option (Grid 12) := box11175_6_gram6_rightRows.map Grid.ofRows
private theorem box11175_6_gram6_right_eq : splitChild? row11175Orientation.signs box11175_6_gram6_run0 0 0 3 4 (40470120130132) true = box11175_6_gram6_right := by decide +kernel

private def box11175_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_6_gram6_left.bind (run row11175Orientation.signs 11 0x421021b7b28572632163824332608493604393414031))).map Grid.toRows)
private def box11175_6_gram7_run0 : Option (Grid 12) := box11175_6_gram7_run0Rows.map Grid.ofRows
private theorem box11175_6_gram7_run0_eq : (box11175_6_gram6_left.bind (run row11175Orientation.signs 11 0x421021b7b28572632163824332608493604393414031)) = box11175_6_gram7_run0 := by decide +kernel

private theorem box11175_6_gram7_run : box11175_6_gram6_left.bind (run row11175Orientation.signs 11 0x421021b7b28572632163824332608493604393414031) = box11175_6_gram7_run0 :=
  box11175_6_gram7_run0_eq

def box11175_6_gram7 : Tree 12 := .close 11 0x421021b7b28572632163824332608493604393414031
private theorem box11175_6_gram7_checked : box11175_6_gram7.checkToFrom row11175Orientation.signs (fun _ => false) box11175_6_gram6_left = true :=
  Tree.checkToFrom_close_eq box11175_6_gram7_run (by decide +kernel)

private def box11175_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_6_gram6_right.bind (run row11175Orientation.signs 6 0xb365b653b652653232404031))).map Grid.toRows)
private def box11175_6_gram8_run0 : Option (Grid 12) := box11175_6_gram8_run0Rows.map Grid.ofRows
private theorem box11175_6_gram8_run0_eq : (box11175_6_gram6_right.bind (run row11175Orientation.signs 6 0xb365b653b652653232404031)) = box11175_6_gram8_run0 := by decide +kernel

private theorem box11175_6_gram8_run : box11175_6_gram6_right.bind (run row11175Orientation.signs 6 0xb365b653b652653232404031) = box11175_6_gram8_run0 :=
  box11175_6_gram8_run0_eq

def box11175_6_gram8 : Tree 12 := .close 6 0xb365b653b652653232404031
private theorem box11175_6_gram8_checked : box11175_6_gram8.checkToFrom row11175Orientation.signs (fun _ => false) box11175_6_gram6_right = true :=
  Tree.checkToFrom_close_eq box11175_6_gram8_run (by decide +kernel)

def box11175_6_gram6 : Tree 12 := .split 3 0x9364b6736031 3 4 (40470120130132) box11175_6_gram7 box11175_6_gram8
private theorem box11175_6_gram6_checked : box11175_6_gram6.checkToFrom row11175Orientation.signs (fun _ => false) box11175_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box11175_6_gram6_run box11175_6_gram6_left_eq box11175_6_gram6_right_eq box11175_6_gram7_checked box11175_6_gram8_checked

def box11175_6_gram4 : Tree 12 := .split 2 0x32404031 3 6 (41170363163972) box11175_6_gram5 box11175_6_gram6
private theorem box11175_6_gram4_checked : box11175_6_gram4.checkToFrom row11175Orientation.signs (fun _ => false) box11175_6_gram3_left = true :=
  Tree.checkToFrom_split_eq box11175_6_gram4_run box11175_6_gram4_left_eq box11175_6_gram4_right_eq box11175_6_gram5_checked box11175_6_gram6_checked

private def box11175_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_6_gram3_right.bind (run row11175Orientation.signs 8 0x31b7b176b365b653b652653232404031))).map Grid.toRows)
private def box11175_6_gram9_run0 : Option (Grid 12) := box11175_6_gram9_run0Rows.map Grid.ofRows
private theorem box11175_6_gram9_run0_eq : (box11175_6_gram3_right.bind (run row11175Orientation.signs 8 0x31b7b176b365b653b652653232404031)) = box11175_6_gram9_run0 := by decide +kernel

private theorem box11175_6_gram9_run : box11175_6_gram3_right.bind (run row11175Orientation.signs 8 0x31b7b176b365b653b652653232404031) = box11175_6_gram9_run0 :=
  box11175_6_gram9_run0_eq

def box11175_6_gram9 : Tree 12 := .close 8 0x31b7b176b365b653b652653232404031
private theorem box11175_6_gram9_checked : box11175_6_gram9.checkToFrom row11175Orientation.signs (fun _ => false) box11175_6_gram3_right = true :=
  Tree.checkToFrom_close_eq box11175_6_gram9_run (by decide +kernel)

def box11175_6_gram3 : Tree 12 := .split 1 0xb673 3 4 (60876132174287) box11175_6_gram4 box11175_6_gram9
private theorem box11175_6_gram3_checked : box11175_6_gram3.checkToFrom row11175Orientation.signs (fun _ => false) box11175_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box11175_6_gram3_run box11175_6_gram3_left_eq box11175_6_gram3_right_eq box11175_6_gram4_checked box11175_6_gram9_checked

private theorem box11175_6_gram10_run : box11175_6_gram2_right.bind (run row11175Orientation.signs 0 0x0) = box11175_6_gram2_right :=
  run_from_zero row11175Orientation.signs 0 box11175_6_gram2_right

private def box11175_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_6_gram2_right 0 0 3 4 (60876132174287) false).map Grid.toRows)
private def box11175_6_gram10_left : Option (Grid 12) := box11175_6_gram10_leftRows.map Grid.ofRows
private theorem box11175_6_gram10_left_eq : splitChild? row11175Orientation.signs box11175_6_gram2_right 0 0 3 4 (60876132174287) false = box11175_6_gram10_left := by decide +kernel

private def box11175_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11175Orientation.signs box11175_6_gram2_right 0 0 3 4 (60876132174287) true).map Grid.toRows)
private def box11175_6_gram10_right : Option (Grid 12) := box11175_6_gram10_rightRows.map Grid.ofRows
private theorem box11175_6_gram10_right_eq : splitChild? row11175Orientation.signs box11175_6_gram2_right 0 0 3 4 (60876132174287) true = box11175_6_gram10_right := by decide +kernel

private def box11175_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_6_gram10_left.bind (run row11175Orientation.signs 27 0xb29892b7b297928682b5b27172612130327672b992b7b28582b5b285b27172b982b5b28582b5b271b173726332402140b39893644031))).map Grid.toRows)
private def box11175_6_gram11_run0 : Option (Grid 12) := box11175_6_gram11_run0Rows.map Grid.ofRows
private theorem box11175_6_gram11_run0_eq : (box11175_6_gram10_left.bind (run row11175Orientation.signs 27 0xb29892b7b297928682b5b27172612130327672b992b7b28582b5b285b27172b982b5b28582b5b271b173726332402140b39893644031)) = box11175_6_gram11_run0 := by decide +kernel

private theorem box11175_6_gram11_run : box11175_6_gram10_left.bind (run row11175Orientation.signs 27 0xb29892b7b297928682b5b27172612130327672b992b7b28582b5b285b27172b982b5b28582b5b271b173726332402140b39893644031) = box11175_6_gram11_run0 :=
  box11175_6_gram11_run0_eq

def box11175_6_gram11 : Tree 12 := .close 27 0xb29892b7b297928682b5b27172612130327672b992b7b28582b5b285b27172b982b5b28582b5b271b173726332402140b39893644031
private theorem box11175_6_gram11_checked : box11175_6_gram11.checkToFrom row11175Orientation.signs (fun _ => false) box11175_6_gram10_left = true :=
  Tree.checkToFrom_close_eq box11175_6_gram11_run (by decide +kernel)

private def box11175_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_6_gram10_right.bind (run row11175Orientation.signs 8 0xb685b673865365323240b39893644031))).map Grid.toRows)
private def box11175_6_gram12_run0 : Option (Grid 12) := box11175_6_gram12_run0Rows.map Grid.ofRows
private theorem box11175_6_gram12_run0_eq : (box11175_6_gram10_right.bind (run row11175Orientation.signs 8 0xb685b673865365323240b39893644031)) = box11175_6_gram12_run0 := by decide +kernel

private theorem box11175_6_gram12_run : box11175_6_gram10_right.bind (run row11175Orientation.signs 8 0xb685b673865365323240b39893644031) = box11175_6_gram12_run0 :=
  box11175_6_gram12_run0_eq

def box11175_6_gram12 : Tree 12 := .close 8 0xb685b673865365323240b39893644031
private theorem box11175_6_gram12_checked : box11175_6_gram12.checkToFrom row11175Orientation.signs (fun _ => false) box11175_6_gram10_right = true :=
  Tree.checkToFrom_close_eq box11175_6_gram12_run (by decide +kernel)

def box11175_6_gram10 : Tree 12 := .split 0 0x0 3 4 (60876132174287) box11175_6_gram11 box11175_6_gram12
private theorem box11175_6_gram10_checked : box11175_6_gram10.checkToFrom row11175Orientation.signs (fun _ => false) box11175_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box11175_6_gram10_run box11175_6_gram10_left_eq box11175_6_gram10_right_eq box11175_6_gram11_checked box11175_6_gram12_checked

def box11175_6_gram2 : Tree 12 := .split 0 0x0 3 6 (62276618241966) box11175_6_gram3 box11175_6_gram10
private theorem box11175_6_gram2_checked : box11175_6_gram2.checkToFrom row11175Orientation.signs (fun _ => false) box11175_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box11175_6_gram2_run box11175_6_gram2_left_eq box11175_6_gram2_right_eq box11175_6_gram3_checked box11175_6_gram10_checked

private def box11175_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_6_gram1_right.bind (run row11175Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11175_6_gram13_run0 : Option (Grid 12) := box11175_6_gram13_run0Rows.map Grid.ofRows
private theorem box11175_6_gram13_run0_eq : (box11175_6_gram1_right.bind (run row11175Orientation.signs 1 0x3041)) = box11175_6_gram13_run0 := by decide +kernel

private theorem box11175_6_gram13_run : box11175_6_gram1_right.bind (run row11175Orientation.signs 1 0x3041) = box11175_6_gram13_run0 :=
  box11175_6_gram13_run0_eq

def box11175_6_gram13 : Tree 12 := .close 1 0x3041
private theorem box11175_6_gram13_checked : box11175_6_gram13.checkToFrom row11175Orientation.signs (fun _ => false) box11175_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box11175_6_gram13_run (by decide +kernel)

def box11175_6_gram1 : Tree 12 := .split 0 0x0 3 4 (101688156262597) box11175_6_gram2 box11175_6_gram13
private theorem box11175_6_gram1_checked : box11175_6_gram1.checkToFrom row11175Orientation.signs (fun _ => false) box11175_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box11175_6_gram1_run box11175_6_gram1_left_eq box11175_6_gram1_right_eq box11175_6_gram2_checked box11175_6_gram13_checked

private def box11175_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11175_6_gram0_right.bind (run row11175Orientation.signs 10 0xb29892b7b297928682b5b2717261213032768631))).map Grid.toRows)
private def box11175_6_gram14_run0 : Option (Grid 12) := box11175_6_gram14_run0Rows.map Grid.ofRows
private theorem box11175_6_gram14_run0_eq : (box11175_6_gram0_right.bind (run row11175Orientation.signs 10 0xb29892b7b297928682b5b2717261213032768631)) = box11175_6_gram14_run0 := by decide +kernel

private theorem box11175_6_gram14_run : box11175_6_gram0_right.bind (run row11175Orientation.signs 10 0xb29892b7b297928682b5b2717261213032768631) = box11175_6_gram14_run0 :=
  box11175_6_gram14_run0_eq

def box11175_6_gram14 : Tree 12 := .close 10 0xb29892b7b297928682b5b2717261213032768631
private theorem box11175_6_gram14_checked : box11175_6_gram14.checkToFrom row11175Orientation.signs (fun _ => false) box11175_6_gram0_right = true :=
  Tree.checkToFrom_close_eq box11175_6_gram14_run (by decide +kernel)

def box11175_6_gram0 : Tree 12 := .split 13 0x321072b9b285b3712140b19782b5b285b1a782b5b285b173b7a9 3 6 (104489128397955) box11175_6_gram1 box11175_6_gram14
private theorem box11175_6_gram0_checked : box11175_6_gram0.checkToFrom row11175Orientation.signs (fun _ => false) box11175_6_start = true :=
  Tree.checkToFrom_split_eq box11175_6_gram0_run box11175_6_gram0_left_eq box11175_6_gram0_right_eq box11175_6_gram1_checked box11175_6_gram14_checked

def box11175_6 : CoherenceTree 12 := .box box11175_6_gram0

theorem box11175_6_checked : box11175_6.withAngles row11175Pattern row11175Orientation.signs row11175Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11175Pattern) (s := row11175Orientation.signs) (cuts := row11175Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box11175_6_gram0)
    box11175_6_start_eq box11175_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
