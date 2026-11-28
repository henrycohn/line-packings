module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box05.Bounds

/-! # Gram checks for row 27031 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27031_5_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram2_right.bind (run row27031Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27031_5_gram70_run0 : Option (Grid 12) := box27031_5_gram70_run0Rows.map Grid.ofRows
private theorem box27031_5_gram70_run0_eq : (box27031_5_gram2_right.bind (run row27031Orientation.signs 1 0x7320)) = box27031_5_gram70_run0 := by decide +kernel

private theorem box27031_5_gram70_run : box27031_5_gram2_right.bind (run row27031Orientation.signs 1 0x7320) = box27031_5_gram70_run0 :=
  box27031_5_gram70_run0_eq

private def box27031_5_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram70_run0 0 0 4 7 (-112494026408898) false).map Grid.toRows)
private def box27031_5_gram70_left : Option (Grid 12) := box27031_5_gram70_leftRows.map Grid.ofRows
private theorem box27031_5_gram70_left_eq : splitChild? row27031Orientation.signs box27031_5_gram70_run0 0 0 4 7 (-112494026408898) false = box27031_5_gram70_left := by decide +kernel

private def box27031_5_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram70_run0 0 0 4 7 (-112494026408898) true).map Grid.toRows)
private def box27031_5_gram70_right : Option (Grid 12) := box27031_5_gram70_rightRows.map Grid.ofRows
private theorem box27031_5_gram70_right_eq : splitChild? row27031Orientation.signs box27031_5_gram70_run0 0 0 4 7 (-112494026408898) true = box27031_5_gram70_right := by decide +kernel

private def box27031_5_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram70_left.bind (run row27031Orientation.signs 1 0x7194))).map Grid.toRows)
private def box27031_5_gram71_run0 : Option (Grid 12) := box27031_5_gram71_run0Rows.map Grid.ofRows
private theorem box27031_5_gram71_run0_eq : (box27031_5_gram70_left.bind (run row27031Orientation.signs 1 0x7194)) = box27031_5_gram71_run0 := by decide +kernel

private theorem box27031_5_gram71_run : box27031_5_gram70_left.bind (run row27031Orientation.signs 1 0x7194) = box27031_5_gram71_run0 :=
  box27031_5_gram71_run0_eq

private def box27031_5_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram71_run0 0 0 0 10 (-158603368043980) false).map Grid.toRows)
private def box27031_5_gram71_left : Option (Grid 12) := box27031_5_gram71_leftRows.map Grid.ofRows
private theorem box27031_5_gram71_left_eq : splitChild? row27031Orientation.signs box27031_5_gram71_run0 0 0 0 10 (-158603368043980) false = box27031_5_gram71_left := by decide +kernel

private def box27031_5_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram71_run0 0 0 0 10 (-158603368043980) true).map Grid.toRows)
private def box27031_5_gram71_right : Option (Grid 12) := box27031_5_gram71_rightRows.map Grid.ofRows
private theorem box27031_5_gram71_right_eq : splitChild? row27031Orientation.signs box27031_5_gram71_run0 0 0 0 10 (-158603368043980) true = box27031_5_gram71_right := by decide +kernel

private def box27031_5_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram71_left.bind (run row27031Orientation.signs 4 0xa230a341a130a410))).map Grid.toRows)
private def box27031_5_gram72_run0 : Option (Grid 12) := box27031_5_gram72_run0Rows.map Grid.ofRows
private theorem box27031_5_gram72_run0_eq : (box27031_5_gram71_left.bind (run row27031Orientation.signs 4 0xa230a341a130a410)) = box27031_5_gram72_run0 := by decide +kernel

private theorem box27031_5_gram72_run : box27031_5_gram71_left.bind (run row27031Orientation.signs 4 0xa230a341a130a410) = box27031_5_gram72_run0 :=
  box27031_5_gram72_run0_eq

private def box27031_5_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram72_run0 0 0 0 7 (159249262494504) false).map Grid.toRows)
private def box27031_5_gram72_left : Option (Grid 12) := box27031_5_gram72_leftRows.map Grid.ofRows
private theorem box27031_5_gram72_left_eq : splitChild? row27031Orientation.signs box27031_5_gram72_run0 0 0 0 7 (159249262494504) false = box27031_5_gram72_left := by decide +kernel

private def box27031_5_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram72_run0 0 0 0 7 (159249262494504) true).map Grid.toRows)
private def box27031_5_gram72_right : Option (Grid 12) := box27031_5_gram72_rightRows.map Grid.ofRows
private theorem box27031_5_gram72_right_eq : splitChild? row27031Orientation.signs box27031_5_gram72_run0 0 0 0 7 (159249262494504) true = box27031_5_gram72_right := by decide +kernel

private def box27031_5_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram72_left.bind (run row27031Orientation.signs 2 0xa320a270))).map Grid.toRows)
private def box27031_5_gram73_run0 : Option (Grid 12) := box27031_5_gram73_run0Rows.map Grid.ofRows
private theorem box27031_5_gram73_run0_eq : (box27031_5_gram72_left.bind (run row27031Orientation.signs 2 0xa320a270)) = box27031_5_gram73_run0 := by decide +kernel

private theorem box27031_5_gram73_run : box27031_5_gram72_left.bind (run row27031Orientation.signs 2 0xa320a270) = box27031_5_gram73_run0 :=
  box27031_5_gram73_run0_eq

private def box27031_5_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram73_run0 0 0 4 7 (-159249262494504) false).map Grid.toRows)
private def box27031_5_gram73_left : Option (Grid 12) := box27031_5_gram73_leftRows.map Grid.ofRows
private theorem box27031_5_gram73_left_eq : splitChild? row27031Orientation.signs box27031_5_gram73_run0 0 0 4 7 (-159249262494504) false = box27031_5_gram73_left := by decide +kernel

private def box27031_5_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram73_run0 0 0 4 7 (-159249262494504) true).map Grid.toRows)
private def box27031_5_gram73_right : Option (Grid 12) := box27031_5_gram73_rightRows.map Grid.ofRows
private theorem box27031_5_gram73_right_eq : splitChild? row27031Orientation.signs box27031_5_gram73_run0 0 0 4 7 (-159249262494504) true = box27031_5_gram73_right := by decide +kernel

private def box27031_5_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram73_left.bind (run row27031Orientation.signs 3 0x917471947140))).map Grid.toRows)
private def box27031_5_gram74_run0 : Option (Grid 12) := box27031_5_gram74_run0Rows.map Grid.ofRows
private theorem box27031_5_gram74_run0_eq : (box27031_5_gram73_left.bind (run row27031Orientation.signs 3 0x917471947140)) = box27031_5_gram74_run0 := by decide +kernel

private theorem box27031_5_gram74_run : box27031_5_gram73_left.bind (run row27031Orientation.signs 3 0x917471947140) = box27031_5_gram74_run0 :=
  box27031_5_gram74_run0_eq

private def box27031_5_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram74_run0 0 0 0 10 (-182303933312045) false).map Grid.toRows)
private def box27031_5_gram74_left : Option (Grid 12) := box27031_5_gram74_leftRows.map Grid.ofRows
private theorem box27031_5_gram74_left_eq : splitChild? row27031Orientation.signs box27031_5_gram74_run0 0 0 0 10 (-182303933312045) false = box27031_5_gram74_left := by decide +kernel

private def box27031_5_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram74_run0 0 0 0 10 (-182303933312045) true).map Grid.toRows)
private def box27031_5_gram74_right : Option (Grid 12) := box27031_5_gram74_rightRows.map Grid.ofRows
private theorem box27031_5_gram74_right_eq : splitChild? row27031Orientation.signs box27031_5_gram74_run0 0 0 0 10 (-182303933312045) true = box27031_5_gram74_right := by decide +kernel

private def box27031_5_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram74_left.bind (run row27031Orientation.signs 1 0xa210))).map Grid.toRows)
private def box27031_5_gram75_run0 : Option (Grid 12) := box27031_5_gram75_run0Rows.map Grid.ofRows
private theorem box27031_5_gram75_run0_eq : (box27031_5_gram74_left.bind (run row27031Orientation.signs 1 0xa210)) = box27031_5_gram75_run0 := by decide +kernel

private theorem box27031_5_gram75_run : box27031_5_gram74_left.bind (run row27031Orientation.signs 1 0xa210) = box27031_5_gram75_run0 :=
  box27031_5_gram75_run0_eq

def box27031_5_gram75 : Tree 12 := .close 1 0xa210
private theorem box27031_5_gram75_checked : box27031_5_gram75.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram74_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram75_run (by decide +kernel)

private def box27031_5_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram74_right.bind (run row27031Orientation.signs 32 0x42979243937292a1423173a03240214021304210321021433240429792a142313240213042313240429792a1423121502130429750a1a97132a0a130a320a270a230a310))).map Grid.toRows)
private def box27031_5_gram76_run0 : Option (Grid 12) := box27031_5_gram76_run0Rows.map Grid.ofRows
private theorem box27031_5_gram76_run0_eq : (box27031_5_gram74_right.bind (run row27031Orientation.signs 32 0x42979243937292a1423173a03240214021304210321021433240429792a142313240213042313240429792a1423121502130429750a1a97132a0a130a320a270a230a310)) = box27031_5_gram76_run0 := by decide +kernel

private def box27031_5_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram76_run0.bind (run row27031Orientation.signs 2 0x42979243))).map Grid.toRows)
private def box27031_5_gram76_run32 : Option (Grid 12) := box27031_5_gram76_run32Rows.map Grid.ofRows
private theorem box27031_5_gram76_run32_eq : (box27031_5_gram76_run0.bind (run row27031Orientation.signs 2 0x42979243)) = box27031_5_gram76_run32 := by decide +kernel

private theorem box27031_5_gram76_run : box27031_5_gram74_right.bind (run row27031Orientation.signs 34 0x42979243937292a1423173a03240214021304210321021433240429792a142313240213042313240429792a1423121502130429750a1a97132a0a130a320a270a230a310) = box27031_5_gram76_run32 :=
  run_from_eq row27031Orientation.signs 32 2 0x42979243937292a1423173a03240214021304210321021433240429792a142313240213042313240429792a1423121502130429750a1a97132a0a130a320a270a230a310 box27031_5_gram76_run0_eq (box27031_5_gram76_run32_eq)

def box27031_5_gram76 : Tree 12 := .close 34 0x42979243937292a1423173a03240214021304210321021433240429792a142313240213042313240429792a1423121502130429750a1a97132a0a130a320a270a230a310
private theorem box27031_5_gram76_checked : box27031_5_gram76.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram74_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram76_run (by decide +kernel)

def box27031_5_gram74 : Tree 12 := .split 3 0x917471947140 0 10 (-182303933312045) box27031_5_gram75 box27031_5_gram76
private theorem box27031_5_gram74_checked : box27031_5_gram74.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram73_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram74_run box27031_5_gram74_left_eq box27031_5_gram74_right_eq box27031_5_gram75_checked box27031_5_gram76_checked

private theorem box27031_5_gram77_run : box27031_5_gram73_right.bind (run row27031Orientation.signs 0 0x0) = box27031_5_gram73_right :=
  run_from_zero row27031Orientation.signs 0 box27031_5_gram73_right

private def box27031_5_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram73_right 0 0 0 10 (-182303933312045) false).map Grid.toRows)
private def box27031_5_gram77_left : Option (Grid 12) := box27031_5_gram77_leftRows.map Grid.ofRows
private theorem box27031_5_gram77_left_eq : splitChild? row27031Orientation.signs box27031_5_gram73_right 0 0 0 10 (-182303933312045) false = box27031_5_gram77_left := by decide +kernel

private def box27031_5_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram73_right 0 0 0 10 (-182303933312045) true).map Grid.toRows)
private def box27031_5_gram77_right : Option (Grid 12) := box27031_5_gram77_rightRows.map Grid.ofRows
private theorem box27031_5_gram77_right_eq : splitChild? row27031Orientation.signs box27031_5_gram73_right 0 0 0 10 (-182303933312045) true = box27031_5_gram77_right := by decide +kernel

private def box27031_5_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram77_left.bind (run row27031Orientation.signs 1 0xa210))).map Grid.toRows)
private def box27031_5_gram78_run0 : Option (Grid 12) := box27031_5_gram78_run0Rows.map Grid.ofRows
private theorem box27031_5_gram78_run0_eq : (box27031_5_gram77_left.bind (run row27031Orientation.signs 1 0xa210)) = box27031_5_gram78_run0 := by decide +kernel

private theorem box27031_5_gram78_run : box27031_5_gram77_left.bind (run row27031Orientation.signs 1 0xa210) = box27031_5_gram78_run0 :=
  box27031_5_gram78_run0_eq

def box27031_5_gram78 : Tree 12 := .close 1 0xa210
private theorem box27031_5_gram78_checked : box27031_5_gram78.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram77_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram78_run (by decide +kernel)

private def box27031_5_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram77_right.bind (run row27031Orientation.signs 20 0x324132a0215052402140a23042302130a320541042a750a1a341a43132a0a470a270a230a130a310))).map Grid.toRows)
private def box27031_5_gram79_run0 : Option (Grid 12) := box27031_5_gram79_run0Rows.map Grid.ofRows
private theorem box27031_5_gram79_run0_eq : (box27031_5_gram77_right.bind (run row27031Orientation.signs 20 0x324132a0215052402140a23042302130a320541042a750a1a341a43132a0a470a270a230a130a310)) = box27031_5_gram79_run0 := by decide +kernel

private theorem box27031_5_gram79_run : box27031_5_gram77_right.bind (run row27031Orientation.signs 20 0x324132a0215052402140a23042302130a320541042a750a1a341a43132a0a470a270a230a130a310) = box27031_5_gram79_run0 :=
  box27031_5_gram79_run0_eq

def box27031_5_gram79 : Tree 12 := .close 20 0x324132a0215052402140a23042302130a320541042a750a1a341a43132a0a470a270a230a130a310
private theorem box27031_5_gram79_checked : box27031_5_gram79.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram77_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram79_run (by decide +kernel)

def box27031_5_gram77 : Tree 12 := .split 0 0x0 0 10 (-182303933312045) box27031_5_gram78 box27031_5_gram79
private theorem box27031_5_gram77_checked : box27031_5_gram77.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram73_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram77_run box27031_5_gram77_left_eq box27031_5_gram77_right_eq box27031_5_gram78_checked box27031_5_gram79_checked

def box27031_5_gram73 : Tree 12 := .split 2 0xa320a270 4 7 (-159249262494504) box27031_5_gram74 box27031_5_gram77
private theorem box27031_5_gram73_checked : box27031_5_gram73.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram72_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram73_run box27031_5_gram73_left_eq box27031_5_gram73_right_eq box27031_5_gram74_checked box27031_5_gram77_checked

private def box27031_5_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram72_right.bind (run row27031Orientation.signs 14 0xa271a230a13071302130a320732032a7a341a130a320a27073407320))).map Grid.toRows)
private def box27031_5_gram80_run0 : Option (Grid 12) := box27031_5_gram80_run0Rows.map Grid.ofRows
private theorem box27031_5_gram80_run0_eq : (box27031_5_gram72_right.bind (run row27031Orientation.signs 14 0xa271a230a13071302130a320732032a7a341a130a320a27073407320)) = box27031_5_gram80_run0 := by decide +kernel

private theorem box27031_5_gram80_run : box27031_5_gram72_right.bind (run row27031Orientation.signs 14 0xa271a230a13071302130a320732032a7a341a130a320a27073407320) = box27031_5_gram80_run0 :=
  box27031_5_gram80_run0_eq

def box27031_5_gram80 : Tree 12 := .close 14 0xa271a230a13071302130a320732032a7a341a130a320a27073407320
private theorem box27031_5_gram80_checked : box27031_5_gram80.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram72_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram80_run (by decide +kernel)

def box27031_5_gram72 : Tree 12 := .split 4 0xa230a341a130a410 0 7 (159249262494504) box27031_5_gram73 box27031_5_gram80
private theorem box27031_5_gram72_checked : box27031_5_gram72.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram71_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram72_run box27031_5_gram72_left_eq box27031_5_gram72_right_eq box27031_5_gram73_checked box27031_5_gram80_checked

private theorem box27031_5_gram81_run : box27031_5_gram71_right.bind (run row27031Orientation.signs 0 0x0) = box27031_5_gram71_right :=
  run_from_zero row27031Orientation.signs 0 box27031_5_gram71_right

private def box27031_5_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram71_right 0 0 0 7 (159249262494504) false).map Grid.toRows)
private def box27031_5_gram81_left : Option (Grid 12) := box27031_5_gram81_leftRows.map Grid.ofRows
private theorem box27031_5_gram81_left_eq : splitChild? row27031Orientation.signs box27031_5_gram71_right 0 0 0 7 (159249262494504) false = box27031_5_gram81_left := by decide +kernel

private def box27031_5_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram71_right 0 0 0 7 (159249262494504) true).map Grid.toRows)
private def box27031_5_gram81_right : Option (Grid 12) := box27031_5_gram81_rightRows.map Grid.ofRows
private theorem box27031_5_gram81_right_eq : splitChild? row27031Orientation.signs box27031_5_gram71_right 0 0 0 7 (159249262494504) true = box27031_5_gram81_right := by decide +kernel

private theorem box27031_5_gram82_run : box27031_5_gram81_left.bind (run row27031Orientation.signs 0 0x0) = box27031_5_gram81_left :=
  run_from_zero row27031Orientation.signs 0 box27031_5_gram81_left

private def box27031_5_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram81_left 0 0 4 7 (-159249262494504) false).map Grid.toRows)
private def box27031_5_gram82_left : Option (Grid 12) := box27031_5_gram82_leftRows.map Grid.ofRows
private theorem box27031_5_gram82_left_eq : splitChild? row27031Orientation.signs box27031_5_gram81_left 0 0 4 7 (-159249262494504) false = box27031_5_gram82_left := by decide +kernel

private def box27031_5_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram81_left 0 0 4 7 (-159249262494504) true).map Grid.toRows)
private def box27031_5_gram82_right : Option (Grid 12) := box27031_5_gram82_rightRows.map Grid.ofRows
private theorem box27031_5_gram82_right_eq : splitChild? row27031Orientation.signs box27031_5_gram81_left 0 0 4 7 (-159249262494504) true = box27031_5_gram82_right := by decide +kernel

private def box27031_5_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram82_left.bind (run row27031Orientation.signs 4 0x9174a49771947140))).map Grid.toRows)
private def box27031_5_gram83_run0 : Option (Grid 12) := box27031_5_gram83_run0Rows.map Grid.ofRows
private theorem box27031_5_gram83_run0_eq : (box27031_5_gram82_left.bind (run row27031Orientation.signs 4 0x9174a49771947140)) = box27031_5_gram83_run0 := by decide +kernel

private theorem box27031_5_gram83_run : box27031_5_gram82_left.bind (run row27031Orientation.signs 4 0x9174a49771947140) = box27031_5_gram83_run0 :=
  box27031_5_gram83_run0_eq

private def box27031_5_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram83_run0 0 0 0 10 (-134902802775915) false).map Grid.toRows)
private def box27031_5_gram83_left : Option (Grid 12) := box27031_5_gram83_leftRows.map Grid.ofRows
private theorem box27031_5_gram83_left_eq : splitChild? row27031Orientation.signs box27031_5_gram83_run0 0 0 0 10 (-134902802775915) false = box27031_5_gram83_left := by decide +kernel

private def box27031_5_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram83_run0 0 0 0 10 (-134902802775915) true).map Grid.toRows)
private def box27031_5_gram83_right : Option (Grid 12) := box27031_5_gram83_rightRows.map Grid.ofRows
private theorem box27031_5_gram83_right_eq : splitChild? row27031Orientation.signs box27031_5_gram83_run0 0 0 0 10 (-134902802775915) true = box27031_5_gram83_right := by decide +kernel

private def box27031_5_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram83_left.bind (run row27031Orientation.signs 7 0x4297213032a0a130a320a270a340))).map Grid.toRows)
private def box27031_5_gram84_run0 : Option (Grid 12) := box27031_5_gram84_run0Rows.map Grid.ofRows
private theorem box27031_5_gram84_run0_eq : (box27031_5_gram83_left.bind (run row27031Orientation.signs 7 0x4297213032a0a130a320a270a340)) = box27031_5_gram84_run0 := by decide +kernel

private theorem box27031_5_gram84_run : box27031_5_gram83_left.bind (run row27031Orientation.signs 7 0x4297213032a0a130a320a270a340) = box27031_5_gram84_run0 :=
  box27031_5_gram84_run0_eq

private def box27031_5_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram84_run0 0 0 0 7 (135871644451701) false).map Grid.toRows)
private def box27031_5_gram84_left : Option (Grid 12) := box27031_5_gram84_leftRows.map Grid.ofRows
private theorem box27031_5_gram84_left_eq : splitChild? row27031Orientation.signs box27031_5_gram84_run0 0 0 0 7 (135871644451701) false = box27031_5_gram84_left := by decide +kernel

private def box27031_5_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram84_run0 0 0 0 7 (135871644451701) true).map Grid.toRows)
private def box27031_5_gram84_right : Option (Grid 12) := box27031_5_gram84_rightRows.map Grid.ofRows
private theorem box27031_5_gram84_right_eq : splitChild? row27031Orientation.signs box27031_5_gram84_run0 0 0 0 7 (135871644451701) true = box27031_5_gram84_right := by decide +kernel

private def box27031_5_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram84_left.bind (run row27031Orientation.signs 22 0x21402130421032104297214392a1a97132402130429791a492a1a971423132a0a430a1302130a32032a0a270))).map Grid.toRows)
private def box27031_5_gram85_run0 : Option (Grid 12) := box27031_5_gram85_run0Rows.map Grid.ofRows
private theorem box27031_5_gram85_run0_eq : (box27031_5_gram84_left.bind (run row27031Orientation.signs 22 0x21402130421032104297214392a1a97132402130429791a492a1a971423132a0a430a1302130a32032a0a270)) = box27031_5_gram85_run0 := by decide +kernel

private theorem box27031_5_gram85_run : box27031_5_gram84_left.bind (run row27031Orientation.signs 22 0x21402130421032104297214392a1a97132402130429791a492a1a971423132a0a430a1302130a32032a0a270) = box27031_5_gram85_run0 :=
  box27031_5_gram85_run0_eq

def box27031_5_gram85 : Tree 12 := .close 22 0x21402130421032104297214392a1a97132402130429791a492a1a971423132a0a430a1302130a32032a0a270
private theorem box27031_5_gram85_checked : box27031_5_gram85.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram84_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram85_run (by decide +kernel)

private def box27031_5_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram84_right.bind (run row27031Orientation.signs 20 0x2140213042104297214392a1a9713240a1204297917492a1a971423132a021a0a370a27071407320))).map Grid.toRows)
private def box27031_5_gram86_run0 : Option (Grid 12) := box27031_5_gram86_run0Rows.map Grid.ofRows
private theorem box27031_5_gram86_run0_eq : (box27031_5_gram84_right.bind (run row27031Orientation.signs 20 0x2140213042104297214392a1a9713240a1204297917492a1a971423132a021a0a370a27071407320)) = box27031_5_gram86_run0 := by decide +kernel

private theorem box27031_5_gram86_run : box27031_5_gram84_right.bind (run row27031Orientation.signs 20 0x2140213042104297214392a1a9713240a1204297917492a1a971423132a021a0a370a27071407320) = box27031_5_gram86_run0 :=
  box27031_5_gram86_run0_eq

def box27031_5_gram86 : Tree 12 := .close 20 0x2140213042104297214392a1a9713240a1204297917492a1a971423132a021a0a370a27071407320
private theorem box27031_5_gram86_checked : box27031_5_gram86.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram84_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram86_run (by decide +kernel)

def box27031_5_gram84 : Tree 12 := .split 7 0x4297213032a0a130a320a270a340 0 7 (135871644451701) box27031_5_gram85 box27031_5_gram86
private theorem box27031_5_gram84_checked : box27031_5_gram84.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram83_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram84_run box27031_5_gram84_left_eq box27031_5_gram84_right_eq box27031_5_gram85_checked box27031_5_gram86_checked

private def box27031_5_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram83_right.bind (run row27031Orientation.signs 1 0xa340))).map Grid.toRows)
private def box27031_5_gram87_run0 : Option (Grid 12) := box27031_5_gram87_run0Rows.map Grid.ofRows
private theorem box27031_5_gram87_run0_eq : (box27031_5_gram83_right.bind (run row27031Orientation.signs 1 0xa340)) = box27031_5_gram87_run0 := by decide +kernel

private theorem box27031_5_gram87_run : box27031_5_gram83_right.bind (run row27031Orientation.signs 1 0xa340) = box27031_5_gram87_run0 :=
  box27031_5_gram87_run0_eq

private def box27031_5_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram87_run0 0 0 0 7 (135871644451701) false).map Grid.toRows)
private def box27031_5_gram87_left : Option (Grid 12) := box27031_5_gram87_leftRows.map Grid.ofRows
private theorem box27031_5_gram87_left_eq : splitChild? row27031Orientation.signs box27031_5_gram87_run0 0 0 0 7 (135871644451701) false = box27031_5_gram87_left := by decide +kernel

private def box27031_5_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram87_run0 0 0 0 7 (135871644451701) true).map Grid.toRows)
private def box27031_5_gram87_right : Option (Grid 12) := box27031_5_gram87_rightRows.map Grid.ofRows
private theorem box27031_5_gram87_right_eq : splitChild? row27031Orientation.signs box27031_5_gram87_run0 0 0 0 7 (135871644451701) true = box27031_5_gram87_right := by decide +kernel

private def box27031_5_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram87_left.bind (run row27031Orientation.signs 32 0x31949372734292a1a971213074207120421032102140213042104297214392a13240213042104297214392a132402130429792a1423132402130214342313240429792a142312130a97132a0a130a32042979174a2707140))).map Grid.toRows)
private def box27031_5_gram88_run0 : Option (Grid 12) := box27031_5_gram88_run0Rows.map Grid.ofRows
private theorem box27031_5_gram88_run0_eq : (box27031_5_gram87_left.bind (run row27031Orientation.signs 32 0x31949372734292a1a971213074207120421032102140213042104297214392a13240213042104297214392a132402130429792a1423132402130214342313240429792a142312130a97132a0a130a32042979174a2707140)) = box27031_5_gram88_run0 := by decide +kernel

private def box27031_5_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram88_run0.bind (run row27031Orientation.signs 12 0x31949372734292a1a9712130742071204210321021402130))).map Grid.toRows)
private def box27031_5_gram88_run32 : Option (Grid 12) := box27031_5_gram88_run32Rows.map Grid.ofRows
private theorem box27031_5_gram88_run32_eq : (box27031_5_gram88_run0.bind (run row27031Orientation.signs 12 0x31949372734292a1a9712130742071204210321021402130)) = box27031_5_gram88_run32 := by decide +kernel

private theorem box27031_5_gram88_run : box27031_5_gram87_left.bind (run row27031Orientation.signs 44 0x31949372734292a1a971213074207120421032102140213042104297214392a13240213042104297214392a132402130429792a1423132402130214342313240429792a142312130a97132a0a130a32042979174a2707140) = box27031_5_gram88_run32 :=
  run_from_eq row27031Orientation.signs 32 12 0x31949372734292a1a971213074207120421032102140213042104297214392a13240213042104297214392a132402130429792a1423132402130214342313240429792a142312130a97132a0a130a32042979174a2707140 box27031_5_gram88_run0_eq (box27031_5_gram88_run32_eq)

def box27031_5_gram88 : Tree 12 := .close 44 0x31949372734292a1a971213074207120421032102140213042104297214392a13240213042104297214392a132402130429792a1423132402130214342313240429792a142312130a97132a0a130a32042979174a2707140
private theorem box27031_5_gram88_checked : box27031_5_gram88.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram87_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram88_run (by decide +kernel)

private def box27031_5_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram87_right.bind (run row27031Orientation.signs 16 0x43212140429792a1a9714231a1302130a3204297917432a0a370a27071407320))).map Grid.toRows)
private def box27031_5_gram89_run0 : Option (Grid 12) := box27031_5_gram89_run0Rows.map Grid.ofRows
private theorem box27031_5_gram89_run0_eq : (box27031_5_gram87_right.bind (run row27031Orientation.signs 16 0x43212140429792a1a9714231a1302130a3204297917432a0a370a27071407320)) = box27031_5_gram89_run0 := by decide +kernel

private theorem box27031_5_gram89_run : box27031_5_gram87_right.bind (run row27031Orientation.signs 16 0x43212140429792a1a9714231a1302130a3204297917432a0a370a27071407320) = box27031_5_gram89_run0 :=
  box27031_5_gram89_run0_eq

def box27031_5_gram89 : Tree 12 := .close 16 0x43212140429792a1a9714231a1302130a3204297917432a0a370a27071407320
private theorem box27031_5_gram89_checked : box27031_5_gram89.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram87_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram89_run (by decide +kernel)

def box27031_5_gram87 : Tree 12 := .split 1 0xa340 0 7 (135871644451701) box27031_5_gram88 box27031_5_gram89
private theorem box27031_5_gram87_checked : box27031_5_gram87.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram83_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram87_run box27031_5_gram87_left_eq box27031_5_gram87_right_eq box27031_5_gram88_checked box27031_5_gram89_checked

def box27031_5_gram83 : Tree 12 := .split 4 0x9174a49771947140 0 10 (-134902802775915) box27031_5_gram84 box27031_5_gram87
private theorem box27031_5_gram83_checked : box27031_5_gram83.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram82_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram83_run box27031_5_gram83_left_eq box27031_5_gram83_right_eq box27031_5_gram84_checked box27031_5_gram87_checked

private theorem box27031_5_gram90_run : box27031_5_gram82_right.bind (run row27031Orientation.signs 0 0x0) = box27031_5_gram82_right :=
  run_from_zero row27031Orientation.signs 0 box27031_5_gram82_right

private def box27031_5_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram82_right 0 0 0 10 (-134902802775915) false).map Grid.toRows)
private def box27031_5_gram90_left : Option (Grid 12) := box27031_5_gram90_leftRows.map Grid.ofRows
private theorem box27031_5_gram90_left_eq : splitChild? row27031Orientation.signs box27031_5_gram82_right 0 0 0 10 (-134902802775915) false = box27031_5_gram90_left := by decide +kernel

private def box27031_5_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram82_right 0 0 0 10 (-134902802775915) true).map Grid.toRows)
private def box27031_5_gram90_right : Option (Grid 12) := box27031_5_gram90_rightRows.map Grid.ofRows
private theorem box27031_5_gram90_right_eq : splitChild? row27031Orientation.signs box27031_5_gram82_right 0 0 0 10 (-134902802775915) true = box27031_5_gram90_right := by decide +kernel

private def box27031_5_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram90_left.bind (run row27031Orientation.signs 4 0x73a0a130a410a310))).map Grid.toRows)
private def box27031_5_gram91_run0 : Option (Grid 12) := box27031_5_gram91_run0Rows.map Grid.ofRows
private theorem box27031_5_gram91_run0_eq : (box27031_5_gram90_left.bind (run row27031Orientation.signs 4 0x73a0a130a410a310)) = box27031_5_gram91_run0 := by decide +kernel

private theorem box27031_5_gram91_run : box27031_5_gram90_left.bind (run row27031Orientation.signs 4 0x73a0a130a410a310) = box27031_5_gram91_run0 :=
  box27031_5_gram91_run0_eq

private def box27031_5_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram91_run0 0 0 0 7 (135871644451701) false).map Grid.toRows)
private def box27031_5_gram91_left : Option (Grid 12) := box27031_5_gram91_leftRows.map Grid.ofRows
private theorem box27031_5_gram91_left_eq : splitChild? row27031Orientation.signs box27031_5_gram91_run0 0 0 0 7 (135871644451701) false = box27031_5_gram91_left := by decide +kernel

private def box27031_5_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram91_run0 0 0 0 7 (135871644451701) true).map Grid.toRows)
private def box27031_5_gram91_right : Option (Grid 12) := box27031_5_gram91_rightRows.map Grid.ofRows
private theorem box27031_5_gram91_right_eq : splitChild? row27031Orientation.signs box27031_5_gram91_run0 0 0 0 7 (135871644451701) true = box27031_5_gram91_right := by decide +kernel

private def box27031_5_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram91_left.bind (run row27031Orientation.signs 4 0xa471a47071407130))).map Grid.toRows)
private def box27031_5_gram92_run0 : Option (Grid 12) := box27031_5_gram92_run0Rows.map Grid.ofRows
private theorem box27031_5_gram92_run0_eq : (box27031_5_gram91_left.bind (run row27031Orientation.signs 4 0xa471a47071407130)) = box27031_5_gram92_run0 := by decide +kernel

private theorem box27031_5_gram92_run : box27031_5_gram91_left.bind (run row27031Orientation.signs 4 0xa471a47071407130) = box27031_5_gram92_run0 :=
  box27031_5_gram92_run0_eq

def box27031_5_gram92 : Tree 12 := .close 4 0xa471a47071407130
private theorem box27031_5_gram92_checked : box27031_5_gram92.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram91_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram92_run (by decide +kernel)

private def box27031_5_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram91_right.bind (run row27031Orientation.signs 16 0xa094a974a074907292a1a97174a0a470a430a1309174a370a270734071307320))).map Grid.toRows)
private def box27031_5_gram93_run0 : Option (Grid 12) := box27031_5_gram93_run0Rows.map Grid.ofRows
private theorem box27031_5_gram93_run0_eq : (box27031_5_gram91_right.bind (run row27031Orientation.signs 16 0xa094a974a074907292a1a97174a0a470a430a1309174a370a270734071307320)) = box27031_5_gram93_run0 := by decide +kernel

private theorem box27031_5_gram93_run : box27031_5_gram91_right.bind (run row27031Orientation.signs 16 0xa094a974a074907292a1a97174a0a470a430a1309174a370a270734071307320) = box27031_5_gram93_run0 :=
  box27031_5_gram93_run0_eq

def box27031_5_gram93 : Tree 12 := .close 16 0xa094a974a074907292a1a97174a0a470a430a1309174a370a270734071307320
private theorem box27031_5_gram93_checked : box27031_5_gram93.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram91_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram93_run (by decide +kernel)

def box27031_5_gram91 : Tree 12 := .split 4 0x73a0a130a410a310 0 7 (135871644451701) box27031_5_gram92 box27031_5_gram93
private theorem box27031_5_gram91_checked : box27031_5_gram91.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram90_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram91_run box27031_5_gram91_left_eq box27031_5_gram91_right_eq box27031_5_gram92_checked box27031_5_gram93_checked

private def box27031_5_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram90_right.bind (run row27031Orientation.signs 8 0x42312130423073a032a0a270a410a310))).map Grid.toRows)
private def box27031_5_gram94_run0 : Option (Grid 12) := box27031_5_gram94_run0Rows.map Grid.ofRows
private theorem box27031_5_gram94_run0_eq : (box27031_5_gram90_right.bind (run row27031Orientation.signs 8 0x42312130423073a032a0a270a410a310)) = box27031_5_gram94_run0 := by decide +kernel

private theorem box27031_5_gram94_run : box27031_5_gram90_right.bind (run row27031Orientation.signs 8 0x42312130423073a032a0a270a410a310) = box27031_5_gram94_run0 :=
  box27031_5_gram94_run0_eq

private def box27031_5_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram94_run0 0 0 0 7 (135871644451701) false).map Grid.toRows)
private def box27031_5_gram94_left : Option (Grid 12) := box27031_5_gram94_leftRows.map Grid.ofRows
private theorem box27031_5_gram94_left_eq : splitChild? row27031Orientation.signs box27031_5_gram94_run0 0 0 0 7 (135871644451701) false = box27031_5_gram94_left := by decide +kernel

private def box27031_5_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram94_run0 0 0 0 7 (135871644451701) true).map Grid.toRows)
private def box27031_5_gram94_right : Option (Grid 12) := box27031_5_gram94_rightRows.map Grid.ofRows
private theorem box27031_5_gram94_right_eq : splitChild? row27031Orientation.signs box27031_5_gram94_run0 0 0 0 7 (135871644451701) true = box27031_5_gram94_right := by decide +kernel

private def box27031_5_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram94_left.bind (run row27031Orientation.signs 14 0x7420429792a1a9717140a1307130a320917473a0a270427071407130))).map Grid.toRows)
private def box27031_5_gram95_run0 : Option (Grid 12) := box27031_5_gram95_run0Rows.map Grid.ofRows
private theorem box27031_5_gram95_run0_eq : (box27031_5_gram94_left.bind (run row27031Orientation.signs 14 0x7420429792a1a9717140a1307130a320917473a0a270427071407130)) = box27031_5_gram95_run0 := by decide +kernel

private theorem box27031_5_gram95_run : box27031_5_gram94_left.bind (run row27031Orientation.signs 14 0x7420429792a1a9717140a1307130a320917473a0a270427071407130) = box27031_5_gram95_run0 :=
  box27031_5_gram95_run0_eq

def box27031_5_gram95 : Tree 12 := .close 14 0x7420429792a1a9717140a1307130a320917473a0a270427071407130
private theorem box27031_5_gram95_checked : box27031_5_gram95.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram94_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram95_run (by decide +kernel)

private def box27031_5_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram94_right.bind (run row27031Orientation.signs 18 0x90a4907292a1a971a4707140a430a130713021309174a370a27032707340714071307320))).map Grid.toRows)
private def box27031_5_gram96_run0 : Option (Grid 12) := box27031_5_gram96_run0Rows.map Grid.ofRows
private theorem box27031_5_gram96_run0_eq : (box27031_5_gram94_right.bind (run row27031Orientation.signs 18 0x90a4907292a1a971a4707140a430a130713021309174a370a27032707340714071307320)) = box27031_5_gram96_run0 := by decide +kernel

private theorem box27031_5_gram96_run : box27031_5_gram94_right.bind (run row27031Orientation.signs 18 0x90a4907292a1a971a4707140a430a130713021309174a370a27032707340714071307320) = box27031_5_gram96_run0 :=
  box27031_5_gram96_run0_eq

def box27031_5_gram96 : Tree 12 := .close 18 0x90a4907292a1a971a4707140a430a130713021309174a370a27032707340714071307320
private theorem box27031_5_gram96_checked : box27031_5_gram96.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram94_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram96_run (by decide +kernel)

def box27031_5_gram94 : Tree 12 := .split 8 0x42312130423073a032a0a270a410a310 0 7 (135871644451701) box27031_5_gram95 box27031_5_gram96
private theorem box27031_5_gram94_checked : box27031_5_gram94.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram90_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram94_run box27031_5_gram94_left_eq box27031_5_gram94_right_eq box27031_5_gram95_checked box27031_5_gram96_checked

def box27031_5_gram90 : Tree 12 := .split 0 0x0 0 10 (-134902802775915) box27031_5_gram91 box27031_5_gram94
private theorem box27031_5_gram90_checked : box27031_5_gram90.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram82_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram90_run box27031_5_gram90_left_eq box27031_5_gram90_right_eq box27031_5_gram91_checked box27031_5_gram94_checked

def box27031_5_gram82 : Tree 12 := .split 0 0x0 4 7 (-159249262494504) box27031_5_gram83 box27031_5_gram90
private theorem box27031_5_gram82_checked : box27031_5_gram82.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram81_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram82_run box27031_5_gram82_left_eq box27031_5_gram82_right_eq box27031_5_gram83_checked box27031_5_gram90_checked

private def box27031_5_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram81_right.bind (run row27031Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27031_5_gram97_run0 : Option (Grid 12) := box27031_5_gram97_run0Rows.map Grid.ofRows
private theorem box27031_5_gram97_run0_eq : (box27031_5_gram81_right.bind (run row27031Orientation.signs 1 0x7320)) = box27031_5_gram97_run0 := by decide +kernel

private theorem box27031_5_gram97_run : box27031_5_gram81_right.bind (run row27031Orientation.signs 1 0x7320) = box27031_5_gram97_run0 :=
  box27031_5_gram97_run0_eq

private def box27031_5_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram97_run0 0 0 4 7 (-159249262494504) false).map Grid.toRows)
private def box27031_5_gram97_left : Option (Grid 12) := box27031_5_gram97_leftRows.map Grid.ofRows
private theorem box27031_5_gram97_left_eq : splitChild? row27031Orientation.signs box27031_5_gram97_run0 0 0 4 7 (-159249262494504) false = box27031_5_gram97_left := by decide +kernel

private def box27031_5_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram97_run0 0 0 4 7 (-159249262494504) true).map Grid.toRows)
private def box27031_5_gram97_right : Option (Grid 12) := box27031_5_gram97_rightRows.map Grid.ofRows
private theorem box27031_5_gram97_right_eq : splitChild? row27031Orientation.signs box27031_5_gram97_run0 0 0 4 7 (-159249262494504) true = box27031_5_gram97_right := by decide +kernel

private def box27031_5_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram97_left.bind (run row27031Orientation.signs 32 0x21402130421032104297214392a1a9717431a2703240a13071302130a32042979174703292a1a97174314231a27073403240a13071302130a32042979174703292a1a97174314231a27032707340a13071302130a3204297917470327431a270327073407130703232707340703273407032327073407194703232707340))).map Grid.toRows)
private def box27031_5_gram98_run0 : Option (Grid 12) := box27031_5_gram98_run0Rows.map Grid.ofRows
private theorem box27031_5_gram98_run0_eq : (box27031_5_gram97_left.bind (run row27031Orientation.signs 32 0x21402130421032104297214392a1a9717431a2703240a13071302130a32042979174703292a1a97174314231a27073403240a13071302130a32042979174703292a1a97174314231a27032707340a13071302130a3204297917470327431a270327073407130703232707340703273407032327073407194703232707340)) = box27031_5_gram98_run0 := by decide +kernel

private def box27031_5_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram98_run0.bind (run row27031Orientation.signs 31 0x21402130421032104297214392a1a9717431a2703240a13071302130a32042979174703292a1a97174314231a27073403240a13071302130a32042979174))).map Grid.toRows)
private def box27031_5_gram98_run32 : Option (Grid 12) := box27031_5_gram98_run32Rows.map Grid.ofRows
private theorem box27031_5_gram98_run32_eq : (box27031_5_gram98_run0.bind (run row27031Orientation.signs 31 0x21402130421032104297214392a1a9717431a2703240a13071302130a32042979174703292a1a97174314231a27073403240a13071302130a32042979174)) = box27031_5_gram98_run32 := by decide +kernel

private theorem box27031_5_gram98_run : box27031_5_gram97_left.bind (run row27031Orientation.signs 63 0x21402130421032104297214392a1a9717431a2703240a13071302130a32042979174703292a1a97174314231a27073403240a13071302130a32042979174703292a1a97174314231a27032707340a13071302130a3204297917470327431a270327073407130703232707340703273407032327073407194703232707340) = box27031_5_gram98_run32 :=
  run_from_eq row27031Orientation.signs 32 31 0x21402130421032104297214392a1a9717431a2703240a13071302130a32042979174703292a1a97174314231a27073403240a13071302130a32042979174703292a1a97174314231a27032707340a13071302130a3204297917470327431a270327073407130703232707340703273407032327073407194703232707340 box27031_5_gram98_run0_eq (box27031_5_gram98_run32_eq)

def box27031_5_gram98 : Tree 12 := .close 63 0x21402130421032104297214392a1a9717431a2703240a13071302130a32042979174703292a1a97174314231a27073403240a13071302130a32042979174703292a1a97174314231a27032707340a13071302130a3204297917470327431a270327073407130703232707340703273407032327073407194703232707340
private theorem box27031_5_gram98_checked : box27031_5_gram98.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram97_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram98_run (by decide +kernel)

private def box27031_5_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram97_right.bind (run row27031Orientation.signs 2 0x91747140))).map Grid.toRows)
private def box27031_5_gram99_run0 : Option (Grid 12) := box27031_5_gram99_run0Rows.map Grid.ofRows
private theorem box27031_5_gram99_run0_eq : (box27031_5_gram97_right.bind (run row27031Orientation.signs 2 0x91747140)) = box27031_5_gram99_run0 := by decide +kernel

private theorem box27031_5_gram99_run : box27031_5_gram97_right.bind (run row27031Orientation.signs 2 0x91747140) = box27031_5_gram99_run0 :=
  box27031_5_gram99_run0_eq

private def box27031_5_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram99_run0 0 0 0 10 (-134902802775915) false).map Grid.toRows)
private def box27031_5_gram99_left : Option (Grid 12) := box27031_5_gram99_leftRows.map Grid.ofRows
private theorem box27031_5_gram99_left_eq : splitChild? row27031Orientation.signs box27031_5_gram99_run0 0 0 0 10 (-134902802775915) false = box27031_5_gram99_left := by decide +kernel

private def box27031_5_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram99_run0 0 0 0 10 (-134902802775915) true).map Grid.toRows)
private def box27031_5_gram99_right : Option (Grid 12) := box27031_5_gram99_rightRows.map Grid.ofRows
private theorem box27031_5_gram99_right_eq : splitChild? row27031Orientation.signs box27031_5_gram99_run0 0 0 0 10 (-134902802775915) true = box27031_5_gram99_right := by decide +kernel

private def box27031_5_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram99_left.bind (run row27031Orientation.signs 32 0x4210429792a121402130421032104297214392a132402130429792a142313240213042313240429792a142312130a97432a021a0a4304230a130a32032a0a270a410a310))).map Grid.toRows)
private def box27031_5_gram100_run0 : Option (Grid 12) := box27031_5_gram100_run0Rows.map Grid.ofRows
private theorem box27031_5_gram100_run0_eq : (box27031_5_gram99_left.bind (run row27031Orientation.signs 32 0x4210429792a121402130421032104297214392a132402130429792a142313240213042313240429792a142312130a97432a021a0a4304230a130a32032a0a270a410a310)) = box27031_5_gram100_run0 := by decide +kernel

private def box27031_5_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram100_run0.bind (run row27031Orientation.signs 2 0x42104297))).map Grid.toRows)
private def box27031_5_gram100_run32 : Option (Grid 12) := box27031_5_gram100_run32Rows.map Grid.ofRows
private theorem box27031_5_gram100_run32_eq : (box27031_5_gram100_run0.bind (run row27031Orientation.signs 2 0x42104297)) = box27031_5_gram100_run32 := by decide +kernel

private theorem box27031_5_gram100_run : box27031_5_gram99_left.bind (run row27031Orientation.signs 34 0x4210429792a121402130421032104297214392a132402130429792a142313240213042313240429792a142312130a97432a021a0a4304230a130a32032a0a270a410a310) = box27031_5_gram100_run32 :=
  run_from_eq row27031Orientation.signs 32 2 0x4210429792a121402130421032104297214392a132402130429792a142313240213042313240429792a142312130a97432a021a0a4304230a130a32032a0a270a410a310 box27031_5_gram100_run0_eq (box27031_5_gram100_run32_eq)

def box27031_5_gram100 : Tree 12 := .close 34 0x4210429792a121402130421032104297214392a132402130429792a142313240213042313240429792a142312130a97432a021a0a4304230a130a32032a0a270a410a310
private theorem box27031_5_gram100_checked : box27031_5_gram100.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram99_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram100_run (by decide +kernel)

private def box27031_5_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram99_right.bind (run row27031Orientation.signs 4 0x423032a0a270a410))).map Grid.toRows)
private def box27031_5_gram101_run0 : Option (Grid 12) := box27031_5_gram101_run0Rows.map Grid.ofRows
private theorem box27031_5_gram101_run0_eq : (box27031_5_gram99_right.bind (run row27031Orientation.signs 4 0x423032a0a270a410)) = box27031_5_gram101_run0 := by decide +kernel

private theorem box27031_5_gram101_run : box27031_5_gram99_right.bind (run row27031Orientation.signs 4 0x423032a0a270a410) = box27031_5_gram101_run0 :=
  box27031_5_gram101_run0_eq

private def box27031_5_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram101_run0 0 0 0 7 (182626880537307) false).map Grid.toRows)
private def box27031_5_gram101_left : Option (Grid 12) := box27031_5_gram101_leftRows.map Grid.ofRows
private theorem box27031_5_gram101_left_eq : splitChild? row27031Orientation.signs box27031_5_gram101_run0 0 0 0 7 (182626880537307) false = box27031_5_gram101_left := by decide +kernel

private def box27031_5_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram101_run0 0 0 0 7 (182626880537307) true).map Grid.toRows)
private def box27031_5_gram101_right : Option (Grid 12) := box27031_5_gram101_rightRows.map Grid.ofRows
private theorem box27031_5_gram101_right_eq : splitChild? row27031Orientation.signs box27031_5_gram101_run0 0 0 0 7 (182626880537307) true = box27031_5_gram101_right := by decide +kernel

private def box27031_5_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram101_left.bind (run row27031Orientation.signs 9 0x2130423132a0a430a1302130a32042a0a270))).map Grid.toRows)
private def box27031_5_gram102_run0 : Option (Grid 12) := box27031_5_gram102_run0Rows.map Grid.ofRows
private theorem box27031_5_gram102_run0_eq : (box27031_5_gram101_left.bind (run row27031Orientation.signs 9 0x2130423132a0a430a1302130a32042a0a270)) = box27031_5_gram102_run0 := by decide +kernel

private theorem box27031_5_gram102_run : box27031_5_gram101_left.bind (run row27031Orientation.signs 9 0x2130423132a0a430a1302130a32042a0a270) = box27031_5_gram102_run0 :=
  box27031_5_gram102_run0_eq

private def box27031_5_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram102_run0 0 0 4 7 (-135871644451701) false).map Grid.toRows)
private def box27031_5_gram102_left : Option (Grid 12) := box27031_5_gram102_leftRows.map Grid.ofRows
private theorem box27031_5_gram102_left_eq : splitChild? row27031Orientation.signs box27031_5_gram102_run0 0 0 4 7 (-135871644451701) false = box27031_5_gram102_left := by decide +kernel

private def box27031_5_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram102_run0 0 0 4 7 (-135871644451701) true).map Grid.toRows)
private def box27031_5_gram102_right : Option (Grid 12) := box27031_5_gram102_rightRows.map Grid.ofRows
private theorem box27031_5_gram102_right_eq : splitChild? row27031Orientation.signs box27031_5_gram102_run0 0 0 4 7 (-135871644451701) true = box27031_5_gram102_right := by decide +kernel

private def box27031_5_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram102_left.bind (run row27031Orientation.signs 9 0x421042972197917492a1a971719491747140))).map Grid.toRows)
private def box27031_5_gram103_run0 : Option (Grid 12) := box27031_5_gram103_run0Rows.map Grid.ofRows
private theorem box27031_5_gram103_run0_eq : (box27031_5_gram102_left.bind (run row27031Orientation.signs 9 0x421042972197917492a1a971719491747140)) = box27031_5_gram103_run0 := by decide +kernel

private theorem box27031_5_gram103_run : box27031_5_gram102_left.bind (run row27031Orientation.signs 9 0x421042972197917492a1a971719491747140) = box27031_5_gram103_run0 :=
  box27031_5_gram103_run0_eq

def box27031_5_gram103 : Tree 12 := .close 9 0x421042972197917492a1a971719491747140
private theorem box27031_5_gram103_checked : box27031_5_gram103.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram102_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram103_run (by decide +kernel)

private def box27031_5_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram102_right.bind (run row27031Orientation.signs 9 0x209792a490a4a974907292a1a971a4707140))).map Grid.toRows)
private def box27031_5_gram104_run0 : Option (Grid 12) := box27031_5_gram104_run0Rows.map Grid.ofRows
private theorem box27031_5_gram104_run0_eq : (box27031_5_gram102_right.bind (run row27031Orientation.signs 9 0x209792a490a4a974907292a1a971a4707140)) = box27031_5_gram104_run0 := by decide +kernel

private theorem box27031_5_gram104_run : box27031_5_gram102_right.bind (run row27031Orientation.signs 9 0x209792a490a4a974907292a1a971a4707140) = box27031_5_gram104_run0 :=
  box27031_5_gram104_run0_eq

def box27031_5_gram104 : Tree 12 := .close 9 0x209792a490a4a974907292a1a971a4707140
private theorem box27031_5_gram104_checked : box27031_5_gram104.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram102_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram104_run (by decide +kernel)

def box27031_5_gram102 : Tree 12 := .split 9 0x2130423132a0a430a1302130a32042a0a270 4 7 (-135871644451701) box27031_5_gram103 box27031_5_gram104
private theorem box27031_5_gram102_checked : box27031_5_gram102.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram101_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram102_run box27031_5_gram102_left_eq box27031_5_gram102_right_eq box27031_5_gram103_checked box27031_5_gram104_checked

private def box27031_5_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram101_right.bind (run row27031Orientation.signs 15 0x43212140429792a1a9714231a1302130a3209174a2703270734071307320))).map Grid.toRows)
private def box27031_5_gram105_run0 : Option (Grid 12) := box27031_5_gram105_run0Rows.map Grid.ofRows
private theorem box27031_5_gram105_run0_eq : (box27031_5_gram101_right.bind (run row27031Orientation.signs 15 0x43212140429792a1a9714231a1302130a3209174a2703270734071307320)) = box27031_5_gram105_run0 := by decide +kernel

private theorem box27031_5_gram105_run : box27031_5_gram101_right.bind (run row27031Orientation.signs 15 0x43212140429792a1a9714231a1302130a3209174a2703270734071307320) = box27031_5_gram105_run0 :=
  box27031_5_gram105_run0_eq

def box27031_5_gram105 : Tree 12 := .close 15 0x43212140429792a1a9714231a1302130a3209174a2703270734071307320
private theorem box27031_5_gram105_checked : box27031_5_gram105.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram101_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram105_run (by decide +kernel)

def box27031_5_gram101 : Tree 12 := .split 4 0x423032a0a270a410 0 7 (182626880537307) box27031_5_gram102 box27031_5_gram105
private theorem box27031_5_gram101_checked : box27031_5_gram101.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram99_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram101_run box27031_5_gram101_left_eq box27031_5_gram101_right_eq box27031_5_gram102_checked box27031_5_gram105_checked

def box27031_5_gram99 : Tree 12 := .split 2 0x91747140 0 10 (-134902802775915) box27031_5_gram100 box27031_5_gram101
private theorem box27031_5_gram99_checked : box27031_5_gram99.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram97_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram99_run box27031_5_gram99_left_eq box27031_5_gram99_right_eq box27031_5_gram100_checked box27031_5_gram101_checked

def box27031_5_gram97 : Tree 12 := .split 1 0x7320 4 7 (-159249262494504) box27031_5_gram98 box27031_5_gram99
private theorem box27031_5_gram97_checked : box27031_5_gram97.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram81_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram97_run box27031_5_gram97_left_eq box27031_5_gram97_right_eq box27031_5_gram98_checked box27031_5_gram99_checked

def box27031_5_gram81 : Tree 12 := .split 0 0x0 0 7 (159249262494504) box27031_5_gram82 box27031_5_gram97
private theorem box27031_5_gram81_checked : box27031_5_gram81.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram71_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram81_run box27031_5_gram81_left_eq box27031_5_gram81_right_eq box27031_5_gram82_checked box27031_5_gram97_checked

def box27031_5_gram71 : Tree 12 := .split 1 0x7194 0 10 (-158603368043980) box27031_5_gram72 box27031_5_gram81
private theorem box27031_5_gram71_checked : box27031_5_gram71.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram70_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram71_run box27031_5_gram71_left_eq box27031_5_gram71_right_eq box27031_5_gram72_checked box27031_5_gram81_checked

private theorem box27031_5_gram106_run : box27031_5_gram70_right.bind (run row27031Orientation.signs 0 0x0) = box27031_5_gram70_right :=
  run_from_zero row27031Orientation.signs 0 box27031_5_gram70_right

private def box27031_5_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram70_right 0 0 0 10 (-158603368043980) false).map Grid.toRows)
private def box27031_5_gram106_left : Option (Grid 12) := box27031_5_gram106_leftRows.map Grid.ofRows
private theorem box27031_5_gram106_left_eq : splitChild? row27031Orientation.signs box27031_5_gram70_right 0 0 0 10 (-158603368043980) false = box27031_5_gram106_left := by decide +kernel

private def box27031_5_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram70_right 0 0 0 10 (-158603368043980) true).map Grid.toRows)
private def box27031_5_gram106_right : Option (Grid 12) := box27031_5_gram106_rightRows.map Grid.ofRows
private theorem box27031_5_gram106_right_eq : splitChild? row27031Orientation.signs box27031_5_gram70_right 0 0 0 10 (-158603368043980) true = box27031_5_gram106_right := by decide +kernel

private def box27031_5_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram106_left.bind (run row27031Orientation.signs 4 0xa230a341a130a410))).map Grid.toRows)
private def box27031_5_gram107_run0 : Option (Grid 12) := box27031_5_gram107_run0Rows.map Grid.ofRows
private theorem box27031_5_gram107_run0_eq : (box27031_5_gram106_left.bind (run row27031Orientation.signs 4 0xa230a341a130a410)) = box27031_5_gram107_run0 := by decide +kernel

private theorem box27031_5_gram107_run : box27031_5_gram106_left.bind (run row27031Orientation.signs 4 0xa230a341a130a410) = box27031_5_gram107_run0 :=
  box27031_5_gram107_run0_eq

private def box27031_5_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram107_run0 0 0 0 7 (159249262494504) false).map Grid.toRows)
private def box27031_5_gram107_left : Option (Grid 12) := box27031_5_gram107_leftRows.map Grid.ofRows
private theorem box27031_5_gram107_left_eq : splitChild? row27031Orientation.signs box27031_5_gram107_run0 0 0 0 7 (159249262494504) false = box27031_5_gram107_left := by decide +kernel

private def box27031_5_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram107_run0 0 0 0 7 (159249262494504) true).map Grid.toRows)
private def box27031_5_gram107_right : Option (Grid 12) := box27031_5_gram107_rightRows.map Grid.ofRows
private theorem box27031_5_gram107_right_eq : splitChild? row27031Orientation.signs box27031_5_gram107_run0 0 0 0 7 (159249262494504) true = box27031_5_gram107_right := by decide +kernel

private def box27031_5_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram107_left.bind (run row27031Orientation.signs 24 0x3250712052102130325052102130325052102130325052102130325052a77540a230541050a1a341a431a130a320a270))).map Grid.toRows)
private def box27031_5_gram108_run0 : Option (Grid 12) := box27031_5_gram108_run0Rows.map Grid.ofRows
private theorem box27031_5_gram108_run0_eq : (box27031_5_gram107_left.bind (run row27031Orientation.signs 24 0x3250712052102130325052102130325052102130325052102130325052a77540a230541050a1a341a431a130a320a270)) = box27031_5_gram108_run0 := by decide +kernel

private theorem box27031_5_gram108_run : box27031_5_gram107_left.bind (run row27031Orientation.signs 24 0x3250712052102130325052102130325052102130325052102130325052a77540a230541050a1a341a431a130a320a270) = box27031_5_gram108_run0 :=
  box27031_5_gram108_run0_eq

private def box27031_5_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram108_run0 0 0 4 7 (-65738790323292) false).map Grid.toRows)
private def box27031_5_gram108_left : Option (Grid 12) := box27031_5_gram108_leftRows.map Grid.ofRows
private theorem box27031_5_gram108_left_eq : splitChild? row27031Orientation.signs box27031_5_gram108_run0 0 0 4 7 (-65738790323292) false = box27031_5_gram108_left := by decide +kernel

private def box27031_5_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram108_run0 0 0 4 7 (-65738790323292) true).map Grid.toRows)
private def box27031_5_gram108_right : Option (Grid 12) := box27031_5_gram108_rightRows.map Grid.ofRows
private theorem box27031_5_gram108_right_eq : splitChild? row27031Orientation.signs box27031_5_gram108_run0 0 0 4 7 (-65738790323292) true = box27031_5_gram108_right := by decide +kernel

private def box27031_5_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram108_left.bind (run row27031Orientation.signs 10 0x3241423142703250214052a742a7425175402130))).map Grid.toRows)
private def box27031_5_gram109_run0 : Option (Grid 12) := box27031_5_gram109_run0Rows.map Grid.ofRows
private theorem box27031_5_gram109_run0_eq : (box27031_5_gram108_left.bind (run row27031Orientation.signs 10 0x3241423142703250214052a742a7425175402130)) = box27031_5_gram109_run0 := by decide +kernel

private theorem box27031_5_gram109_run : box27031_5_gram108_left.bind (run row27031Orientation.signs 10 0x3241423142703250214052a742a7425175402130) = box27031_5_gram109_run0 :=
  box27031_5_gram109_run0_eq

def box27031_5_gram109 : Tree 12 := .close 10 0x3241423142703250214052a742a7425175402130
private theorem box27031_5_gram109_checked : box27031_5_gram109.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram108_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram109_run (by decide +kernel)

private def box27031_5_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram108_right.bind (run row27031Orientation.signs 11 0x4231427032503240214052a742a7a471425175407140))).map Grid.toRows)
private def box27031_5_gram110_run0 : Option (Grid 12) := box27031_5_gram110_run0Rows.map Grid.ofRows
private theorem box27031_5_gram110_run0_eq : (box27031_5_gram108_right.bind (run row27031Orientation.signs 11 0x4231427032503240214052a742a7a471425175407140)) = box27031_5_gram110_run0 := by decide +kernel

private theorem box27031_5_gram110_run : box27031_5_gram108_right.bind (run row27031Orientation.signs 11 0x4231427032503240214052a742a7a471425175407140) = box27031_5_gram110_run0 :=
  box27031_5_gram110_run0_eq

def box27031_5_gram110 : Tree 12 := .close 11 0x4231427032503240214052a742a7a471425175407140
private theorem box27031_5_gram110_checked : box27031_5_gram110.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram108_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram110_run (by decide +kernel)

def box27031_5_gram108 : Tree 12 := .split 24 0x3250712052102130325052102130325052102130325052102130325052a77540a230541050a1a341a431a130a320a270 4 7 (-65738790323292) box27031_5_gram109 box27031_5_gram110
private theorem box27031_5_gram108_checked : box27031_5_gram108.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram107_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram108_run box27031_5_gram108_left_eq box27031_5_gram108_right_eq box27031_5_gram109_checked box27031_5_gram110_checked

private def box27031_5_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram107_right.bind (run row27031Orientation.signs 16 0x432132a0a23042302130a32042a732a7a341a43173a032a0a130a320a2707320))).map Grid.toRows)
private def box27031_5_gram111_run0 : Option (Grid 12) := box27031_5_gram111_run0Rows.map Grid.ofRows
private theorem box27031_5_gram111_run0_eq : (box27031_5_gram107_right.bind (run row27031Orientation.signs 16 0x432132a0a23042302130a32042a732a7a341a43173a032a0a130a320a2707320)) = box27031_5_gram111_run0 := by decide +kernel

private theorem box27031_5_gram111_run : box27031_5_gram107_right.bind (run row27031Orientation.signs 16 0x432132a0a23042302130a32042a732a7a341a43173a032a0a130a320a2707320) = box27031_5_gram111_run0 :=
  box27031_5_gram111_run0_eq

def box27031_5_gram111 : Tree 12 := .close 16 0x432132a0a23042302130a32042a732a7a341a43173a032a0a130a320a2707320
private theorem box27031_5_gram111_checked : box27031_5_gram111.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram107_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram111_run (by decide +kernel)

def box27031_5_gram107 : Tree 12 := .split 4 0xa230a341a130a410 0 7 (159249262494504) box27031_5_gram108 box27031_5_gram111
private theorem box27031_5_gram107_checked : box27031_5_gram107.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram106_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram107_run box27031_5_gram107_left_eq box27031_5_gram107_right_eq box27031_5_gram108_checked box27031_5_gram111_checked

private def box27031_5_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram106_right.bind (run row27031Orientation.signs 1 0xa410))).map Grid.toRows)
private def box27031_5_gram112_run0 : Option (Grid 12) := box27031_5_gram112_run0Rows.map Grid.ofRows
private theorem box27031_5_gram112_run0_eq : (box27031_5_gram106_right.bind (run row27031Orientation.signs 1 0xa410)) = box27031_5_gram112_run0 := by decide +kernel

private theorem box27031_5_gram112_run : box27031_5_gram106_right.bind (run row27031Orientation.signs 1 0xa410) = box27031_5_gram112_run0 :=
  box27031_5_gram112_run0_eq

private def box27031_5_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram112_run0 0 0 0 7 (159249262494504) false).map Grid.toRows)
private def box27031_5_gram112_left : Option (Grid 12) := box27031_5_gram112_leftRows.map Grid.ofRows
private theorem box27031_5_gram112_left_eq : splitChild? row27031Orientation.signs box27031_5_gram112_run0 0 0 0 7 (159249262494504) false = box27031_5_gram112_left := by decide +kernel

private def box27031_5_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram112_run0 0 0 0 7 (159249262494504) true).map Grid.toRows)
private def box27031_5_gram112_right : Option (Grid 12) := box27031_5_gram112_rightRows.map Grid.ofRows
private theorem box27031_5_gram112_right_eq : splitChild? row27031Orientation.signs box27031_5_gram112_run0 0 0 0 7 (159249262494504) true = box27031_5_gram112_right := by decide +kernel

private def box27031_5_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram112_left.bind (run row27031Orientation.signs 3 0x423032a0a270))).map Grid.toRows)
private def box27031_5_gram113_run0 : Option (Grid 12) := box27031_5_gram113_run0Rows.map Grid.ofRows
private theorem box27031_5_gram113_run0_eq : (box27031_5_gram112_left.bind (run row27031Orientation.signs 3 0x423032a0a270)) = box27031_5_gram113_run0 := by decide +kernel

private theorem box27031_5_gram113_run : box27031_5_gram112_left.bind (run row27031Orientation.signs 3 0x423032a0a270) = box27031_5_gram113_run0 :=
  box27031_5_gram113_run0_eq

private def box27031_5_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram113_run0 0 0 4 7 (-65738790323292) false).map Grid.toRows)
private def box27031_5_gram113_left : Option (Grid 12) := box27031_5_gram113_leftRows.map Grid.ofRows
private theorem box27031_5_gram113_left_eq : splitChild? row27031Orientation.signs box27031_5_gram113_run0 0 0 4 7 (-65738790323292) false = box27031_5_gram113_left := by decide +kernel

private def box27031_5_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram113_run0 0 0 4 7 (-65738790323292) true).map Grid.toRows)
private def box27031_5_gram113_right : Option (Grid 12) := box27031_5_gram113_rightRows.map Grid.ofRows
private theorem box27031_5_gram113_right_eq : splitChild? row27031Orientation.signs box27031_5_gram113_run0 0 0 4 7 (-65738790323292) true = box27031_5_gram113_right := by decide +kernel

private theorem box27031_5_gram114_run : box27031_5_gram113_left.bind (run row27031Orientation.signs 0 0x0) = box27031_5_gram113_left :=
  run_from_zero row27031Orientation.signs 0 box27031_5_gram113_left

private def box27031_5_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram113_left 0 0 0 10 (-134902802775915) false).map Grid.toRows)
private def box27031_5_gram114_left : Option (Grid 12) := box27031_5_gram114_leftRows.map Grid.ofRows
private theorem box27031_5_gram114_left_eq : splitChild? row27031Orientation.signs box27031_5_gram113_left 0 0 0 10 (-134902802775915) false = box27031_5_gram114_left := by decide +kernel

private def box27031_5_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram113_left 0 0 0 10 (-134902802775915) true).map Grid.toRows)
private def box27031_5_gram114_right : Option (Grid 12) := box27031_5_gram114_rightRows.map Grid.ofRows
private theorem box27031_5_gram114_right_eq : splitChild? row27031Orientation.signs box27031_5_gram113_left 0 0 0 10 (-134902802775915) true = box27031_5_gram114_right := by decide +kernel

private def box27031_5_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram114_left.bind (run row27031Orientation.signs 9 0x704242314230213042a732a0a470a320a310))).map Grid.toRows)
private def box27031_5_gram115_run0 : Option (Grid 12) := box27031_5_gram115_run0Rows.map Grid.ofRows
private theorem box27031_5_gram115_run0_eq : (box27031_5_gram114_left.bind (run row27031Orientation.signs 9 0x704242314230213042a732a0a470a320a310)) = box27031_5_gram115_run0 := by decide +kernel

private theorem box27031_5_gram115_run : box27031_5_gram114_left.bind (run row27031Orientation.signs 9 0x704242314230213042a732a0a470a320a310) = box27031_5_gram115_run0 :=
  box27031_5_gram115_run0_eq

def box27031_5_gram115 : Tree 12 := .close 9 0x704242314230213042a732a0a470a320a310
private theorem box27031_5_gram115_checked : box27031_5_gram115.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram114_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram115_run (by decide +kernel)

private def box27031_5_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram114_right.bind (run row27031Orientation.signs 9 0x704242314230213042a732a0a470a410a310))).map Grid.toRows)
private def box27031_5_gram116_run0 : Option (Grid 12) := box27031_5_gram116_run0Rows.map Grid.ofRows
private theorem box27031_5_gram116_run0_eq : (box27031_5_gram114_right.bind (run row27031Orientation.signs 9 0x704242314230213042a732a0a470a410a310)) = box27031_5_gram116_run0 := by decide +kernel

private theorem box27031_5_gram116_run : box27031_5_gram114_right.bind (run row27031Orientation.signs 9 0x704242314230213042a732a0a470a410a310) = box27031_5_gram116_run0 :=
  box27031_5_gram116_run0_eq

def box27031_5_gram116 : Tree 12 := .close 9 0x704242314230213042a732a0a470a410a310
private theorem box27031_5_gram116_checked : box27031_5_gram116.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram114_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram116_run (by decide +kernel)

def box27031_5_gram114 : Tree 12 := .split 0 0x0 0 10 (-134902802775915) box27031_5_gram115 box27031_5_gram116
private theorem box27031_5_gram114_checked : box27031_5_gram114.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram113_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram114_run box27031_5_gram114_left_eq box27031_5_gram114_right_eq box27031_5_gram115_checked box27031_5_gram116_checked

private def box27031_5_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram113_right.bind (run row27031Orientation.signs 8 0x40323241423132a04270a34042a7a470))).map Grid.toRows)
private def box27031_5_gram117_run0 : Option (Grid 12) := box27031_5_gram117_run0Rows.map Grid.ofRows
private theorem box27031_5_gram117_run0_eq : (box27031_5_gram113_right.bind (run row27031Orientation.signs 8 0x40323241423132a04270a34042a7a470)) = box27031_5_gram117_run0 := by decide +kernel

private theorem box27031_5_gram117_run : box27031_5_gram113_right.bind (run row27031Orientation.signs 8 0x40323241423132a04270a34042a7a470) = box27031_5_gram117_run0 :=
  box27031_5_gram117_run0_eq

def box27031_5_gram117 : Tree 12 := .close 8 0x40323241423132a04270a34042a7a470
private theorem box27031_5_gram117_checked : box27031_5_gram117.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram113_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram117_run (by decide +kernel)

def box27031_5_gram113 : Tree 12 := .split 3 0x423032a0a270 4 7 (-65738790323292) box27031_5_gram114 box27031_5_gram117
private theorem box27031_5_gram113_checked : box27031_5_gram113.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram112_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram113_run box27031_5_gram113_left_eq box27031_5_gram113_right_eq box27031_5_gram114_checked box27031_5_gram117_checked

private def box27031_5_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram112_right.bind (run row27031Orientation.signs 4 0x423032a0a2707320))).map Grid.toRows)
private def box27031_5_gram118_run0 : Option (Grid 12) := box27031_5_gram118_run0Rows.map Grid.ofRows
private theorem box27031_5_gram118_run0_eq : (box27031_5_gram112_right.bind (run row27031Orientation.signs 4 0x423032a0a2707320)) = box27031_5_gram118_run0 := by decide +kernel

private theorem box27031_5_gram118_run : box27031_5_gram112_right.bind (run row27031Orientation.signs 4 0x423032a0a2707320) = box27031_5_gram118_run0 :=
  box27031_5_gram118_run0_eq

private def box27031_5_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram118_run0 0 0 4 7 (-65738790323292) false).map Grid.toRows)
private def box27031_5_gram118_left : Option (Grid 12) := box27031_5_gram118_leftRows.map Grid.ofRows
private theorem box27031_5_gram118_left_eq : splitChild? row27031Orientation.signs box27031_5_gram118_run0 0 0 4 7 (-65738790323292) false = box27031_5_gram118_left := by decide +kernel

private def box27031_5_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram118_run0 0 0 4 7 (-65738790323292) true).map Grid.toRows)
private def box27031_5_gram118_right : Option (Grid 12) := box27031_5_gram118_rightRows.map Grid.ofRows
private theorem box27031_5_gram118_right_eq : splitChild? row27031Orientation.signs box27031_5_gram118_run0 0 0 4 7 (-65738790323292) true = box27031_5_gram118_right := by decide +kernel

private theorem box27031_5_gram119_run : box27031_5_gram118_left.bind (run row27031Orientation.signs 0 0x0) = box27031_5_gram118_left :=
  run_from_zero row27031Orientation.signs 0 box27031_5_gram118_left

private def box27031_5_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram118_left 0 0 0 10 (-134902802775915) false).map Grid.toRows)
private def box27031_5_gram119_left : Option (Grid 12) := box27031_5_gram119_leftRows.map Grid.ofRows
private theorem box27031_5_gram119_left_eq : splitChild? row27031Orientation.signs box27031_5_gram118_left 0 0 0 10 (-134902802775915) false = box27031_5_gram119_left := by decide +kernel

private def box27031_5_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram118_left 0 0 0 10 (-134902802775915) true).map Grid.toRows)
private def box27031_5_gram119_right : Option (Grid 12) := box27031_5_gram119_rightRows.map Grid.ofRows
private theorem box27031_5_gram119_right_eq : splitChild? row27031Orientation.signs box27031_5_gram118_left 0 0 0 10 (-134902802775915) true = box27031_5_gram119_right := by decide +kernel

private def box27031_5_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram119_left.bind (run row27031Orientation.signs 1 0xa410))).map Grid.toRows)
private def box27031_5_gram120_run0 : Option (Grid 12) := box27031_5_gram120_run0Rows.map Grid.ofRows
private theorem box27031_5_gram120_run0_eq : (box27031_5_gram119_left.bind (run row27031Orientation.signs 1 0xa410)) = box27031_5_gram120_run0 := by decide +kernel

private theorem box27031_5_gram120_run : box27031_5_gram119_left.bind (run row27031Orientation.signs 1 0xa410) = box27031_5_gram120_run0 :=
  box27031_5_gram120_run0_eq

private def box27031_5_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram120_run0 0 0 0 7 (182626880537307) false).map Grid.toRows)
private def box27031_5_gram120_left : Option (Grid 12) := box27031_5_gram120_leftRows.map Grid.ofRows
private theorem box27031_5_gram120_left_eq : splitChild? row27031Orientation.signs box27031_5_gram120_run0 0 0 0 7 (182626880537307) false = box27031_5_gram120_left := by decide +kernel

private def box27031_5_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram120_run0 0 0 0 7 (182626880537307) true).map Grid.toRows)
private def box27031_5_gram120_right : Option (Grid 12) := box27031_5_gram120_rightRows.map Grid.ofRows
private theorem box27031_5_gram120_right_eq : splitChild? row27031Orientation.signs box27031_5_gram120_run0 0 0 0 7 (182626880537307) true = box27031_5_gram120_right := by decide +kernel

private def box27031_5_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram120_left.bind (run row27031Orientation.signs 4 0x43a0a470a3707340))).map Grid.toRows)
private def box27031_5_gram121_run0 : Option (Grid 12) := box27031_5_gram121_run0Rows.map Grid.ofRows
private theorem box27031_5_gram121_run0_eq : (box27031_5_gram120_left.bind (run row27031Orientation.signs 4 0x43a0a470a3707340)) = box27031_5_gram121_run0 := by decide +kernel

private theorem box27031_5_gram121_run : box27031_5_gram120_left.bind (run row27031Orientation.signs 4 0x43a0a470a3707340) = box27031_5_gram121_run0 :=
  box27031_5_gram121_run0_eq

def box27031_5_gram121 : Tree 12 := .close 4 0x43a0a470a3707340
private theorem box27031_5_gram121_checked : box27031_5_gram121.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram120_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram121_run (by decide +kernel)

private def box27031_5_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram120_right.bind (run row27031Orientation.signs 7 0xa07474a0a470a430a37073407320))).map Grid.toRows)
private def box27031_5_gram122_run0 : Option (Grid 12) := box27031_5_gram122_run0Rows.map Grid.ofRows
private theorem box27031_5_gram122_run0_eq : (box27031_5_gram120_right.bind (run row27031Orientation.signs 7 0xa07474a0a470a430a37073407320)) = box27031_5_gram122_run0 := by decide +kernel

private theorem box27031_5_gram122_run : box27031_5_gram120_right.bind (run row27031Orientation.signs 7 0xa07474a0a470a430a37073407320) = box27031_5_gram122_run0 :=
  box27031_5_gram122_run0_eq

def box27031_5_gram122 : Tree 12 := .close 7 0xa07474a0a470a430a37073407320
private theorem box27031_5_gram122_checked : box27031_5_gram122.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram120_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram122_run (by decide +kernel)

def box27031_5_gram120 : Tree 12 := .split 1 0xa410 0 7 (182626880537307) box27031_5_gram121 box27031_5_gram122
private theorem box27031_5_gram120_checked : box27031_5_gram120.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram119_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram120_run box27031_5_gram120_left_eq box27031_5_gram120_right_eq box27031_5_gram121_checked box27031_5_gram122_checked

private def box27031_5_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram119_right.bind (run row27031Orientation.signs 6 0x42314230a13073a032a0a410))).map Grid.toRows)
private def box27031_5_gram123_run0 : Option (Grid 12) := box27031_5_gram123_run0Rows.map Grid.ofRows
private theorem box27031_5_gram123_run0_eq : (box27031_5_gram119_right.bind (run row27031Orientation.signs 6 0x42314230a13073a032a0a410)) = box27031_5_gram123_run0 := by decide +kernel

private theorem box27031_5_gram123_run : box27031_5_gram119_right.bind (run row27031Orientation.signs 6 0x42314230a13073a032a0a410) = box27031_5_gram123_run0 :=
  box27031_5_gram123_run0_eq

private def box27031_5_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram123_run0 0 0 0 7 (182626880537307) false).map Grid.toRows)
private def box27031_5_gram123_left : Option (Grid 12) := box27031_5_gram123_leftRows.map Grid.ofRows
private theorem box27031_5_gram123_left_eq : splitChild? row27031Orientation.signs box27031_5_gram123_run0 0 0 0 7 (182626880537307) false = box27031_5_gram123_left := by decide +kernel

private def box27031_5_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram123_run0 0 0 0 7 (182626880537307) true).map Grid.toRows)
private def box27031_5_gram123_right : Option (Grid 12) := box27031_5_gram123_rightRows.map Grid.ofRows
private theorem box27031_5_gram123_right_eq : splitChild? row27031Orientation.signs box27031_5_gram123_run0 0 0 0 7 (182626880537307) true = box27031_5_gram123_right := by decide +kernel

private def box27031_5_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram123_left.bind (run row27031Orientation.signs 16 0xa94292a1a97142a071a021a0a470a270a1309174a074a471a370734071407130))).map Grid.toRows)
private def box27031_5_gram124_run0 : Option (Grid 12) := box27031_5_gram124_run0Rows.map Grid.ofRows
private theorem box27031_5_gram124_run0_eq : (box27031_5_gram123_left.bind (run row27031Orientation.signs 16 0xa94292a1a97142a071a021a0a470a270a1309174a074a471a370734071407130)) = box27031_5_gram124_run0 := by decide +kernel

private theorem box27031_5_gram124_run : box27031_5_gram123_left.bind (run row27031Orientation.signs 16 0xa94292a1a97142a071a021a0a470a270a1309174a074a471a370734071407130) = box27031_5_gram124_run0 :=
  box27031_5_gram124_run0_eq

def box27031_5_gram124 : Tree 12 := .close 16 0xa94292a1a97142a071a021a0a470a270a1309174a074a471a370734071407130
private theorem box27031_5_gram124_checked : box27031_5_gram124.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram123_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram124_run (by decide +kernel)

private def box27031_5_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram123_right.bind (run row27031Orientation.signs 16 0x7420429792a1a9717140a130713021309174a370a27042707340714071307320))).map Grid.toRows)
private def box27031_5_gram125_run0 : Option (Grid 12) := box27031_5_gram125_run0Rows.map Grid.ofRows
private theorem box27031_5_gram125_run0_eq : (box27031_5_gram123_right.bind (run row27031Orientation.signs 16 0x7420429792a1a9717140a130713021309174a370a27042707340714071307320)) = box27031_5_gram125_run0 := by decide +kernel

private theorem box27031_5_gram125_run : box27031_5_gram123_right.bind (run row27031Orientation.signs 16 0x7420429792a1a9717140a130713021309174a370a27042707340714071307320) = box27031_5_gram125_run0 :=
  box27031_5_gram125_run0_eq

def box27031_5_gram125 : Tree 12 := .close 16 0x7420429792a1a9717140a130713021309174a370a27042707340714071307320
private theorem box27031_5_gram125_checked : box27031_5_gram125.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram123_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram125_run (by decide +kernel)

def box27031_5_gram123 : Tree 12 := .split 6 0x42314230a13073a032a0a410 0 7 (182626880537307) box27031_5_gram124 box27031_5_gram125
private theorem box27031_5_gram123_checked : box27031_5_gram123.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram119_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram123_run box27031_5_gram123_left_eq box27031_5_gram123_right_eq box27031_5_gram124_checked box27031_5_gram125_checked

def box27031_5_gram119 : Tree 12 := .split 0 0x0 0 10 (-134902802775915) box27031_5_gram120 box27031_5_gram123
private theorem box27031_5_gram119_checked : box27031_5_gram119.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram118_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram119_run box27031_5_gram119_left_eq box27031_5_gram119_right_eq box27031_5_gram120_checked box27031_5_gram123_checked

private def box27031_5_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram118_right.bind (run row27031Orientation.signs 8 0x32414231427032402140742042a7a470))).map Grid.toRows)
private def box27031_5_gram126_run0 : Option (Grid 12) := box27031_5_gram126_run0Rows.map Grid.ofRows
private theorem box27031_5_gram126_run0_eq : (box27031_5_gram118_right.bind (run row27031Orientation.signs 8 0x32414231427032402140742042a7a470)) = box27031_5_gram126_run0 := by decide +kernel

private theorem box27031_5_gram126_run : box27031_5_gram118_right.bind (run row27031Orientation.signs 8 0x32414231427032402140742042a7a470) = box27031_5_gram126_run0 :=
  box27031_5_gram126_run0_eq

def box27031_5_gram126 : Tree 12 := .close 8 0x32414231427032402140742042a7a470
private theorem box27031_5_gram126_checked : box27031_5_gram126.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram118_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram126_run (by decide +kernel)

def box27031_5_gram118 : Tree 12 := .split 4 0x423032a0a2707320 4 7 (-65738790323292) box27031_5_gram119 box27031_5_gram126
private theorem box27031_5_gram118_checked : box27031_5_gram118.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram112_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram118_run box27031_5_gram118_left_eq box27031_5_gram118_right_eq box27031_5_gram119_checked box27031_5_gram126_checked

def box27031_5_gram112 : Tree 12 := .split 1 0xa410 0 7 (159249262494504) box27031_5_gram113 box27031_5_gram118
private theorem box27031_5_gram112_checked : box27031_5_gram112.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram106_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram112_run box27031_5_gram112_left_eq box27031_5_gram112_right_eq box27031_5_gram113_checked box27031_5_gram118_checked

def box27031_5_gram106 : Tree 12 := .split 0 0x0 0 10 (-158603368043980) box27031_5_gram107 box27031_5_gram112
private theorem box27031_5_gram106_checked : box27031_5_gram106.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram70_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram106_run box27031_5_gram106_left_eq box27031_5_gram106_right_eq box27031_5_gram107_checked box27031_5_gram112_checked

def box27031_5_gram70 : Tree 12 := .split 1 0x7320 4 7 (-112494026408898) box27031_5_gram71 box27031_5_gram106
theorem box27031_5_gram70_checked : box27031_5_gram70.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram70_run box27031_5_gram70_left_eq box27031_5_gram70_right_eq box27031_5_gram71_checked box27031_5_gram106_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
