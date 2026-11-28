module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box00.Bounds

/-! # Gram checks for row 27031 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27031_0_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram2_right.bind (run row27031Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27031_0_gram66_run0 : Option (Grid 12) := box27031_0_gram66_run0Rows.map Grid.ofRows
private theorem box27031_0_gram66_run0_eq : (box27031_0_gram2_right.bind (run row27031Orientation.signs 1 0x7320)) = box27031_0_gram66_run0 := by decide +kernel

private theorem box27031_0_gram66_run : box27031_0_gram2_right.bind (run row27031Orientation.signs 1 0x7320) = box27031_0_gram66_run0 :=
  box27031_0_gram66_run0_eq

private def box27031_0_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram66_run0 0 0 4 7 (-108883598559678) false).map Grid.toRows)
private def box27031_0_gram66_left : Option (Grid 12) := box27031_0_gram66_leftRows.map Grid.ofRows
private theorem box27031_0_gram66_left_eq : splitChild? row27031Orientation.signs box27031_0_gram66_run0 0 0 4 7 (-108883598559678) false = box27031_0_gram66_left := by decide +kernel

private def box27031_0_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram66_run0 0 0 4 7 (-108883598559678) true).map Grid.toRows)
private def box27031_0_gram66_right : Option (Grid 12) := box27031_0_gram66_rightRows.map Grid.ofRows
private theorem box27031_0_gram66_right_eq : splitChild? row27031Orientation.signs box27031_0_gram66_run0 0 0 4 7 (-108883598559678) true = box27031_0_gram66_right := by decide +kernel

private def box27031_0_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram66_left.bind (run row27031Orientation.signs 1 0x7194))).map Grid.toRows)
private def box27031_0_gram67_run0 : Option (Grid 12) := box27031_0_gram67_run0Rows.map Grid.ofRows
private theorem box27031_0_gram67_run0_eq : (box27031_0_gram66_left.bind (run row27031Orientation.signs 1 0x7194)) = box27031_0_gram67_run0 := by decide +kernel

private theorem box27031_0_gram67_run : box27031_0_gram66_left.bind (run row27031Orientation.signs 1 0x7194) = box27031_0_gram67_run0 :=
  box27031_0_gram67_run0_eq

private def box27031_0_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram67_run0 0 0 0 10 (-156273863400989) false).map Grid.toRows)
private def box27031_0_gram67_left : Option (Grid 12) := box27031_0_gram67_leftRows.map Grid.ofRows
private theorem box27031_0_gram67_left_eq : splitChild? row27031Orientation.signs box27031_0_gram67_run0 0 0 0 10 (-156273863400989) false = box27031_0_gram67_left := by decide +kernel

private def box27031_0_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram67_run0 0 0 0 10 (-156273863400989) true).map Grid.toRows)
private def box27031_0_gram67_right : Option (Grid 12) := box27031_0_gram67_rightRows.map Grid.ofRows
private theorem box27031_0_gram67_right_eq : splitChild? row27031Orientation.signs box27031_0_gram67_run0 0 0 0 10 (-156273863400989) true = box27031_0_gram67_right := by decide +kernel

private def box27031_0_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram67_left.bind (run row27031Orientation.signs 1 0xa410))).map Grid.toRows)
private def box27031_0_gram68_run0 : Option (Grid 12) := box27031_0_gram68_run0Rows.map Grid.ofRows
private theorem box27031_0_gram68_run0_eq : (box27031_0_gram67_left.bind (run row27031Orientation.signs 1 0xa410)) = box27031_0_gram68_run0 := by decide +kernel

private theorem box27031_0_gram68_run : box27031_0_gram67_left.bind (run row27031Orientation.signs 1 0xa410) = box27031_0_gram68_run0 :=
  box27031_0_gram68_run0_eq

private def box27031_0_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram68_run0 0 0 0 7 (156520458802562) false).map Grid.toRows)
private def box27031_0_gram68_left : Option (Grid 12) := box27031_0_gram68_leftRows.map Grid.ofRows
private theorem box27031_0_gram68_left_eq : splitChild? row27031Orientation.signs box27031_0_gram68_run0 0 0 0 7 (156520458802562) false = box27031_0_gram68_left := by decide +kernel

private def box27031_0_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram68_run0 0 0 0 7 (156520458802562) true).map Grid.toRows)
private def box27031_0_gram68_right : Option (Grid 12) := box27031_0_gram68_rightRows.map Grid.ofRows
private theorem box27031_0_gram68_right_eq : splitChild? row27031Orientation.signs box27031_0_gram68_run0 0 0 0 7 (156520458802562) true = box27031_0_gram68_right := by decide +kernel

private def box27031_0_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram68_left.bind (run row27031Orientation.signs 2 0xa320a270))).map Grid.toRows)
private def box27031_0_gram69_run0 : Option (Grid 12) := box27031_0_gram69_run0Rows.map Grid.ofRows
private theorem box27031_0_gram69_run0_eq : (box27031_0_gram68_left.bind (run row27031Orientation.signs 2 0xa320a270)) = box27031_0_gram69_run0 := by decide +kernel

private theorem box27031_0_gram69_run : box27031_0_gram68_left.bind (run row27031Orientation.signs 2 0xa320a270) = box27031_0_gram69_run0 :=
  box27031_0_gram69_run0_eq

private def box27031_0_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram69_run0 0 0 4 7 (-156520458802562) false).map Grid.toRows)
private def box27031_0_gram69_left : Option (Grid 12) := box27031_0_gram69_leftRows.map Grid.ofRows
private theorem box27031_0_gram69_left_eq : splitChild? row27031Orientation.signs box27031_0_gram69_run0 0 0 4 7 (-156520458802562) false = box27031_0_gram69_left := by decide +kernel

private def box27031_0_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram69_run0 0 0 4 7 (-156520458802562) true).map Grid.toRows)
private def box27031_0_gram69_right : Option (Grid 12) := box27031_0_gram69_rightRows.map Grid.ofRows
private theorem box27031_0_gram69_right_eq : splitChild? row27031Orientation.signs box27031_0_gram69_run0 0 0 4 7 (-156520458802562) true = box27031_0_gram69_right := by decide +kernel

private def box27031_0_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram69_left.bind (run row27031Orientation.signs 3 0x917471947140))).map Grid.toRows)
private def box27031_0_gram70_run0 : Option (Grid 12) := box27031_0_gram70_run0Rows.map Grid.ofRows
private theorem box27031_0_gram70_run0_eq : (box27031_0_gram69_left.bind (run row27031Orientation.signs 3 0x917471947140)) = box27031_0_gram70_run0 := by decide +kernel

private theorem box27031_0_gram70_run : box27031_0_gram69_left.bind (run row27031Orientation.signs 3 0x917471947140) = box27031_0_gram70_run0 :=
  box27031_0_gram70_run0_eq

private def box27031_0_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram70_run0 0 0 0 10 (-180215591223218) false).map Grid.toRows)
private def box27031_0_gram70_left : Option (Grid 12) := box27031_0_gram70_leftRows.map Grid.ofRows
private theorem box27031_0_gram70_left_eq : splitChild? row27031Orientation.signs box27031_0_gram70_run0 0 0 0 10 (-180215591223218) false = box27031_0_gram70_left := by decide +kernel

private def box27031_0_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram70_run0 0 0 0 10 (-180215591223218) true).map Grid.toRows)
private def box27031_0_gram70_right : Option (Grid 12) := box27031_0_gram70_rightRows.map Grid.ofRows
private theorem box27031_0_gram70_right_eq : splitChild? row27031Orientation.signs box27031_0_gram70_run0 0 0 0 10 (-180215591223218) true = box27031_0_gram70_right := by decide +kernel

private def box27031_0_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram70_left.bind (run row27031Orientation.signs 4 0x10a5a072a230a310))).map Grid.toRows)
private def box27031_0_gram71_run0 : Option (Grid 12) := box27031_0_gram71_run0Rows.map Grid.ofRows
private theorem box27031_0_gram71_run0_eq : (box27031_0_gram70_left.bind (run row27031Orientation.signs 4 0x10a5a072a230a310)) = box27031_0_gram71_run0 := by decide +kernel

private theorem box27031_0_gram71_run : box27031_0_gram70_left.bind (run row27031Orientation.signs 4 0x10a5a072a230a310) = box27031_0_gram71_run0 :=
  box27031_0_gram71_run0_eq

def box27031_0_gram71 : Tree 12 := .close 4 0x10a5a072a230a310
private theorem box27031_0_gram71_checked : box27031_0_gram71.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram70_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram71_run (by decide +kernel)

private def box27031_0_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram70_right.bind (run row27031Orientation.signs 26 0x3120214042104297214392a132402130429792a1423132402130429792a1a971423132a04230a1302130a32032a0a270a230a310))).map Grid.toRows)
private def box27031_0_gram72_run0 : Option (Grid 12) := box27031_0_gram72_run0Rows.map Grid.ofRows
private theorem box27031_0_gram72_run0_eq : (box27031_0_gram70_right.bind (run row27031Orientation.signs 26 0x3120214042104297214392a132402130429792a1423132402130429792a1a971423132a04230a1302130a32032a0a270a230a310)) = box27031_0_gram72_run0 := by decide +kernel

private theorem box27031_0_gram72_run : box27031_0_gram70_right.bind (run row27031Orientation.signs 26 0x3120214042104297214392a132402130429792a1423132402130429792a1a971423132a04230a1302130a32032a0a270a230a310) = box27031_0_gram72_run0 :=
  box27031_0_gram72_run0_eq

def box27031_0_gram72 : Tree 12 := .close 26 0x3120214042104297214392a132402130429792a1423132402130429792a1a971423132a04230a1302130a32032a0a270a230a310
private theorem box27031_0_gram72_checked : box27031_0_gram72.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram70_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram72_run (by decide +kernel)

def box27031_0_gram70 : Tree 12 := .split 3 0x917471947140 0 10 (-180215591223218) box27031_0_gram71 box27031_0_gram72
private theorem box27031_0_gram70_checked : box27031_0_gram70.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram69_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram70_run box27031_0_gram70_left_eq box27031_0_gram70_right_eq box27031_0_gram71_checked box27031_0_gram72_checked

private theorem box27031_0_gram73_run : box27031_0_gram69_right.bind (run row27031Orientation.signs 0 0x0) = box27031_0_gram69_right :=
  run_from_zero row27031Orientation.signs 0 box27031_0_gram69_right

private def box27031_0_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram69_right 0 0 0 10 (-180215591223218) false).map Grid.toRows)
private def box27031_0_gram73_left : Option (Grid 12) := box27031_0_gram73_leftRows.map Grid.ofRows
private theorem box27031_0_gram73_left_eq : splitChild? row27031Orientation.signs box27031_0_gram69_right 0 0 0 10 (-180215591223218) false = box27031_0_gram73_left := by decide +kernel

private def box27031_0_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram69_right 0 0 0 10 (-180215591223218) true).map Grid.toRows)
private def box27031_0_gram73_right : Option (Grid 12) := box27031_0_gram73_rightRows.map Grid.ofRows
private theorem box27031_0_gram73_right_eq : splitChild? row27031Orientation.signs box27031_0_gram69_right 0 0 0 10 (-180215591223218) true = box27031_0_gram73_right := by decide +kernel

private def box27031_0_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram73_left.bind (run row27031Orientation.signs 4 0x10a5a072a230a310))).map Grid.toRows)
private def box27031_0_gram74_run0 : Option (Grid 12) := box27031_0_gram74_run0Rows.map Grid.ofRows
private theorem box27031_0_gram74_run0_eq : (box27031_0_gram73_left.bind (run row27031Orientation.signs 4 0x10a5a072a230a310)) = box27031_0_gram74_run0 := by decide +kernel

private theorem box27031_0_gram74_run : box27031_0_gram73_left.bind (run row27031Orientation.signs 4 0x10a5a072a230a310) = box27031_0_gram74_run0 :=
  box27031_0_gram74_run0_eq

def box27031_0_gram74 : Tree 12 := .close 4 0x10a5a072a230a310
private theorem box27031_0_gram74_checked : box27031_0_gram74.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram73_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram74_run (by decide +kernel)

private def box27031_0_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram73_right.bind (run row27031Orientation.signs 13 0x7042423132a042302130a32042a732a0a470a270a430a230a310))).map Grid.toRows)
private def box27031_0_gram75_run0 : Option (Grid 12) := box27031_0_gram75_run0Rows.map Grid.ofRows
private theorem box27031_0_gram75_run0_eq : (box27031_0_gram73_right.bind (run row27031Orientation.signs 13 0x7042423132a042302130a32042a732a0a470a270a430a230a310)) = box27031_0_gram75_run0 := by decide +kernel

private theorem box27031_0_gram75_run : box27031_0_gram73_right.bind (run row27031Orientation.signs 13 0x7042423132a042302130a32042a732a0a470a270a430a230a310) = box27031_0_gram75_run0 :=
  box27031_0_gram75_run0_eq

def box27031_0_gram75 : Tree 12 := .close 13 0x7042423132a042302130a32042a732a0a470a270a430a230a310
private theorem box27031_0_gram75_checked : box27031_0_gram75.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram73_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram75_run (by decide +kernel)

def box27031_0_gram73 : Tree 12 := .split 0 0x0 0 10 (-180215591223218) box27031_0_gram74 box27031_0_gram75
private theorem box27031_0_gram73_checked : box27031_0_gram73.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram69_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram73_run box27031_0_gram73_left_eq box27031_0_gram73_right_eq box27031_0_gram74_checked box27031_0_gram75_checked

def box27031_0_gram69 : Tree 12 := .split 2 0xa320a270 4 7 (-156520458802562) box27031_0_gram70 box27031_0_gram73
private theorem box27031_0_gram69_checked : box27031_0_gram69.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram68_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram69_run box27031_0_gram69_left_eq box27031_0_gram69_right_eq box27031_0_gram70_checked box27031_0_gram73_checked

private def box27031_0_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram68_right.bind (run row27031Orientation.signs 7 0xa230a341a431a130a320a2707320))).map Grid.toRows)
private def box27031_0_gram76_run0 : Option (Grid 12) := box27031_0_gram76_run0Rows.map Grid.ofRows
private theorem box27031_0_gram76_run0_eq : (box27031_0_gram68_right.bind (run row27031Orientation.signs 7 0xa230a341a431a130a320a2707320)) = box27031_0_gram76_run0 := by decide +kernel

private theorem box27031_0_gram76_run : box27031_0_gram68_right.bind (run row27031Orientation.signs 7 0xa230a341a431a130a320a2707320) = box27031_0_gram76_run0 :=
  box27031_0_gram76_run0_eq

private def box27031_0_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram76_run0 0 0 4 7 (-156520458802562) false).map Grid.toRows)
private def box27031_0_gram76_left : Option (Grid 12) := box27031_0_gram76_leftRows.map Grid.ofRows
private theorem box27031_0_gram76_left_eq : splitChild? row27031Orientation.signs box27031_0_gram76_run0 0 0 4 7 (-156520458802562) false = box27031_0_gram76_left := by decide +kernel

private def box27031_0_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram76_run0 0 0 4 7 (-156520458802562) true).map Grid.toRows)
private def box27031_0_gram76_right : Option (Grid 12) := box27031_0_gram76_rightRows.map Grid.ofRows
private theorem box27031_0_gram76_right_eq : splitChild? row27031Orientation.signs box27031_0_gram76_run0 0 0 4 7 (-156520458802562) true = box27031_0_gram76_right := by decide +kernel

private def box27031_0_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram76_left.bind (run row27031Orientation.signs 25 0x43212140213032104297219792a1a1302130a3203210a2879174827387a1a97142312130321021a742977194917473407140))).map Grid.toRows)
private def box27031_0_gram77_run0 : Option (Grid 12) := box27031_0_gram77_run0Rows.map Grid.ofRows
private theorem box27031_0_gram77_run0_eq : (box27031_0_gram76_left.bind (run row27031Orientation.signs 25 0x43212140213032104297219792a1a1302130a3203210a2879174827387a1a97142312130321021a742977194917473407140)) = box27031_0_gram77_run0 := by decide +kernel

private theorem box27031_0_gram77_run : box27031_0_gram76_left.bind (run row27031Orientation.signs 25 0x43212140213032104297219792a1a1302130a3203210a2879174827387a1a97142312130321021a742977194917473407140) = box27031_0_gram77_run0 :=
  box27031_0_gram77_run0_eq

def box27031_0_gram77 : Tree 12 := .close 25 0x43212140213032104297219792a1a1302130a3203210a2879174827387a1a97142312130321021a742977194917473407140
private theorem box27031_0_gram77_checked : box27031_0_gram77.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram76_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram77_run (by decide +kernel)

private def box27031_0_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram76_right.bind (run row27031Orientation.signs 12 0x21402130421021433240423142302130321042a721a77140))).map Grid.toRows)
private def box27031_0_gram78_run0 : Option (Grid 12) := box27031_0_gram78_run0Rows.map Grid.ofRows
private theorem box27031_0_gram78_run0_eq : (box27031_0_gram76_right.bind (run row27031Orientation.signs 12 0x21402130421021433240423142302130321042a721a77140)) = box27031_0_gram78_run0 := by decide +kernel

private theorem box27031_0_gram78_run : box27031_0_gram76_right.bind (run row27031Orientation.signs 12 0x21402130421021433240423142302130321042a721a77140) = box27031_0_gram78_run0 :=
  box27031_0_gram78_run0_eq

def box27031_0_gram78 : Tree 12 := .close 12 0x21402130421021433240423142302130321042a721a77140
private theorem box27031_0_gram78_checked : box27031_0_gram78.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram76_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram78_run (by decide +kernel)

def box27031_0_gram76 : Tree 12 := .split 7 0xa230a341a431a130a320a2707320 4 7 (-156520458802562) box27031_0_gram77 box27031_0_gram78
private theorem box27031_0_gram76_checked : box27031_0_gram76.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram68_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram76_run box27031_0_gram76_left_eq box27031_0_gram76_right_eq box27031_0_gram77_checked box27031_0_gram78_checked

def box27031_0_gram68 : Tree 12 := .split 1 0xa410 0 7 (156520458802562) box27031_0_gram69 box27031_0_gram76
private theorem box27031_0_gram68_checked : box27031_0_gram68.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram67_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram68_run box27031_0_gram68_left_eq box27031_0_gram68_right_eq box27031_0_gram69_checked box27031_0_gram76_checked

private theorem box27031_0_gram79_run : box27031_0_gram67_right.bind (run row27031Orientation.signs 0 0x0) = box27031_0_gram67_right :=
  run_from_zero row27031Orientation.signs 0 box27031_0_gram67_right

private def box27031_0_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram67_right 0 0 0 7 (156520458802562) false).map Grid.toRows)
private def box27031_0_gram79_left : Option (Grid 12) := box27031_0_gram79_leftRows.map Grid.ofRows
private theorem box27031_0_gram79_left_eq : splitChild? row27031Orientation.signs box27031_0_gram67_right 0 0 0 7 (156520458802562) false = box27031_0_gram79_left := by decide +kernel

private def box27031_0_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram67_right 0 0 0 7 (156520458802562) true).map Grid.toRows)
private def box27031_0_gram79_right : Option (Grid 12) := box27031_0_gram79_rightRows.map Grid.ofRows
private theorem box27031_0_gram79_right_eq : splitChild? row27031Orientation.signs box27031_0_gram67_right 0 0 0 7 (156520458802562) true = box27031_0_gram79_right := by decide +kernel

private theorem box27031_0_gram80_run : box27031_0_gram79_left.bind (run row27031Orientation.signs 0 0x0) = box27031_0_gram79_left :=
  run_from_zero row27031Orientation.signs 0 box27031_0_gram79_left

private def box27031_0_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram79_left 0 0 4 7 (-156520458802562) false).map Grid.toRows)
private def box27031_0_gram80_left : Option (Grid 12) := box27031_0_gram80_leftRows.map Grid.ofRows
private theorem box27031_0_gram80_left_eq : splitChild? row27031Orientation.signs box27031_0_gram79_left 0 0 4 7 (-156520458802562) false = box27031_0_gram80_left := by decide +kernel

private def box27031_0_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram79_left 0 0 4 7 (-156520458802562) true).map Grid.toRows)
private def box27031_0_gram80_right : Option (Grid 12) := box27031_0_gram80_rightRows.map Grid.ofRows
private theorem box27031_0_gram80_right_eq : splitChild? row27031Orientation.signs box27031_0_gram79_left 0 0 4 7 (-156520458802562) true = box27031_0_gram80_right := by decide +kernel

private def box27031_0_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram80_left.bind (run row27031Orientation.signs 5 0x9174a497429771947140))).map Grid.toRows)
private def box27031_0_gram81_run0 : Option (Grid 12) := box27031_0_gram81_run0Rows.map Grid.ofRows
private theorem box27031_0_gram81_run0_eq : (box27031_0_gram80_left.bind (run row27031Orientation.signs 5 0x9174a497429771947140)) = box27031_0_gram81_run0 := by decide +kernel

private theorem box27031_0_gram81_run : box27031_0_gram80_left.bind (run row27031Orientation.signs 5 0x9174a497429771947140) = box27031_0_gram81_run0 :=
  box27031_0_gram81_run0_eq

private def box27031_0_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram81_run0 0 0 0 10 (-132332135578760) false).map Grid.toRows)
private def box27031_0_gram81_left : Option (Grid 12) := box27031_0_gram81_leftRows.map Grid.ofRows
private theorem box27031_0_gram81_left_eq : splitChild? row27031Orientation.signs box27031_0_gram81_run0 0 0 0 10 (-132332135578760) false = box27031_0_gram81_left := by decide +kernel

private def box27031_0_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram81_run0 0 0 0 10 (-132332135578760) true).map Grid.toRows)
private def box27031_0_gram81_right : Option (Grid 12) := box27031_0_gram81_rightRows.map Grid.ofRows
private theorem box27031_0_gram81_right_eq : splitChild? row27031Orientation.signs box27031_0_gram81_run0 0 0 0 10 (-132332135578760) true = box27031_0_gram81_right := by decide +kernel

private def box27031_0_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram81_left.bind (run row27031Orientation.signs 6 0x213032a0a130a320a270a340))).map Grid.toRows)
private def box27031_0_gram82_run0 : Option (Grid 12) := box27031_0_gram82_run0Rows.map Grid.ofRows
private theorem box27031_0_gram82_run0_eq : (box27031_0_gram81_left.bind (run row27031Orientation.signs 6 0x213032a0a130a320a270a340)) = box27031_0_gram82_run0 := by decide +kernel

private theorem box27031_0_gram82_run : box27031_0_gram81_left.bind (run row27031Orientation.signs 6 0x213032a0a130a320a270a340) = box27031_0_gram82_run0 :=
  box27031_0_gram82_run0_eq

private def box27031_0_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram82_run0 0 0 0 7 (132702028681120) false).map Grid.toRows)
private def box27031_0_gram82_left : Option (Grid 12) := box27031_0_gram82_leftRows.map Grid.ofRows
private theorem box27031_0_gram82_left_eq : splitChild? row27031Orientation.signs box27031_0_gram82_run0 0 0 0 7 (132702028681120) false = box27031_0_gram82_left := by decide +kernel

private def box27031_0_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram82_run0 0 0 0 7 (132702028681120) true).map Grid.toRows)
private def box27031_0_gram82_right : Option (Grid 12) := box27031_0_gram82_rightRows.map Grid.ofRows
private theorem box27031_0_gram82_right_eq : splitChild? row27031Orientation.signs box27031_0_gram82_run0 0 0 0 7 (132702028681120) true = box27031_0_gram82_right := by decide +kernel

private def box27031_0_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram82_left.bind (run row27031Orientation.signs 25 0x4210429792432143937292a1a971934173a0a340324071402130a420429792a1a971423132a0a1302130a32032a0a370a270))).map Grid.toRows)
private def box27031_0_gram83_run0 : Option (Grid 12) := box27031_0_gram83_run0Rows.map Grid.ofRows
private theorem box27031_0_gram83_run0_eq : (box27031_0_gram82_left.bind (run row27031Orientation.signs 25 0x4210429792432143937292a1a971934173a0a340324071402130a420429792a1a971423132a0a1302130a32032a0a370a270)) = box27031_0_gram83_run0 := by decide +kernel

private theorem box27031_0_gram83_run : box27031_0_gram82_left.bind (run row27031Orientation.signs 25 0x4210429792432143937292a1a971934173a0a340324071402130a420429792a1a971423132a0a1302130a32032a0a370a270) = box27031_0_gram83_run0 :=
  box27031_0_gram83_run0_eq

def box27031_0_gram83 : Tree 12 := .close 25 0x4210429792432143937292a1a971934173a0a340324071402130a420429792a1a971423132a0a1302130a32032a0a370a270
private theorem box27031_0_gram83_checked : box27031_0_gram83.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram82_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram83_run (by decide +kernel)

private def box27031_0_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram82_right.bind (run row27031Orientation.signs 14 0x214021304210321021434231429792a1a97132a0a370a27071407320))).map Grid.toRows)
private def box27031_0_gram84_run0 : Option (Grid 12) := box27031_0_gram84_run0Rows.map Grid.ofRows
private theorem box27031_0_gram84_run0_eq : (box27031_0_gram82_right.bind (run row27031Orientation.signs 14 0x214021304210321021434231429792a1a97132a0a370a27071407320)) = box27031_0_gram84_run0 := by decide +kernel

private theorem box27031_0_gram84_run : box27031_0_gram82_right.bind (run row27031Orientation.signs 14 0x214021304210321021434231429792a1a97132a0a370a27071407320) = box27031_0_gram84_run0 :=
  box27031_0_gram84_run0_eq

def box27031_0_gram84 : Tree 12 := .close 14 0x214021304210321021434231429792a1a97132a0a370a27071407320
private theorem box27031_0_gram84_checked : box27031_0_gram84.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram82_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram84_run (by decide +kernel)

def box27031_0_gram82 : Tree 12 := .split 6 0x213032a0a130a320a270a340 0 7 (132702028681120) box27031_0_gram83 box27031_0_gram84
private theorem box27031_0_gram82_checked : box27031_0_gram82.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram81_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram82_run box27031_0_gram82_left_eq box27031_0_gram82_right_eq box27031_0_gram83_checked box27031_0_gram84_checked

private def box27031_0_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram81_right.bind (run row27031Orientation.signs 6 0x213032a0a130a320a270a340))).map Grid.toRows)
private def box27031_0_gram85_run0 : Option (Grid 12) := box27031_0_gram85_run0Rows.map Grid.ofRows
private theorem box27031_0_gram85_run0_eq : (box27031_0_gram81_right.bind (run row27031Orientation.signs 6 0x213032a0a130a320a270a340)) = box27031_0_gram85_run0 := by decide +kernel

private theorem box27031_0_gram85_run : box27031_0_gram81_right.bind (run row27031Orientation.signs 6 0x213032a0a130a320a270a340) = box27031_0_gram85_run0 :=
  box27031_0_gram85_run0_eq

private def box27031_0_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram85_run0 0 0 0 7 (132702028681120) false).map Grid.toRows)
private def box27031_0_gram85_left : Option (Grid 12) := box27031_0_gram85_leftRows.map Grid.ofRows
private theorem box27031_0_gram85_left_eq : splitChild? row27031Orientation.signs box27031_0_gram85_run0 0 0 0 7 (132702028681120) false = box27031_0_gram85_left := by decide +kernel

private def box27031_0_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram85_run0 0 0 0 7 (132702028681120) true).map Grid.toRows)
private def box27031_0_gram85_right : Option (Grid 12) := box27031_0_gram85_rightRows.map Grid.ofRows
private theorem box27031_0_gram85_right_eq : splitChild? row27031Orientation.signs box27031_0_gram85_run0 0 0 0 7 (132702028681120) true = box27031_0_gram85_right := by decide +kernel

private def box27031_0_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram85_left.bind (run row27031Orientation.signs 32 0x42979243937292a1a9714231734032407140213074207120421032104297214392a132402130429792a1a971423132a0a1302130a320917432a0a370a2707140))).map Grid.toRows)
private def box27031_0_gram86_run0 : Option (Grid 12) := box27031_0_gram86_run0Rows.map Grid.ofRows
private theorem box27031_0_gram86_run0_eq : (box27031_0_gram85_left.bind (run row27031Orientation.signs 32 0x42979243937292a1a9714231734032407140213074207120421032104297214392a132402130429792a1a971423132a0a1302130a320917432a0a370a2707140)) = box27031_0_gram86_run0 := by decide +kernel

private theorem box27031_0_gram86_run : box27031_0_gram85_left.bind (run row27031Orientation.signs 32 0x42979243937292a1a9714231734032407140213074207120421032104297214392a132402130429792a1a971423132a0a1302130a320917432a0a370a2707140) = box27031_0_gram86_run0 :=
  box27031_0_gram86_run0_eq

def box27031_0_gram86 : Tree 12 := .close 32 0x42979243937292a1a9714231734032407140213074207120421032104297214392a132402130429792a1a971423132a0a1302130a320917432a0a370a2707140
private theorem box27031_0_gram86_checked : box27031_0_gram86.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram85_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram86_run (by decide +kernel)

private def box27031_0_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram85_right.bind (run row27031Orientation.signs 17 0x2140213042103210429792a421433240a430429792a1a9714231a370a27071407320))).map Grid.toRows)
private def box27031_0_gram87_run0 : Option (Grid 12) := box27031_0_gram87_run0Rows.map Grid.ofRows
private theorem box27031_0_gram87_run0_eq : (box27031_0_gram85_right.bind (run row27031Orientation.signs 17 0x2140213042103210429792a421433240a430429792a1a9714231a370a27071407320)) = box27031_0_gram87_run0 := by decide +kernel

private theorem box27031_0_gram87_run : box27031_0_gram85_right.bind (run row27031Orientation.signs 17 0x2140213042103210429792a421433240a430429792a1a9714231a370a27071407320) = box27031_0_gram87_run0 :=
  box27031_0_gram87_run0_eq

def box27031_0_gram87 : Tree 12 := .close 17 0x2140213042103210429792a421433240a430429792a1a9714231a370a27071407320
private theorem box27031_0_gram87_checked : box27031_0_gram87.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram85_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram87_run (by decide +kernel)

def box27031_0_gram85 : Tree 12 := .split 6 0x213032a0a130a320a270a340 0 7 (132702028681120) box27031_0_gram86 box27031_0_gram87
private theorem box27031_0_gram85_checked : box27031_0_gram85.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram81_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram85_run box27031_0_gram85_left_eq box27031_0_gram85_right_eq box27031_0_gram86_checked box27031_0_gram87_checked

def box27031_0_gram81 : Tree 12 := .split 5 0x9174a497429771947140 0 10 (-132332135578760) box27031_0_gram82 box27031_0_gram85
private theorem box27031_0_gram81_checked : box27031_0_gram81.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram80_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram81_run box27031_0_gram81_left_eq box27031_0_gram81_right_eq box27031_0_gram82_checked box27031_0_gram85_checked

private theorem box27031_0_gram88_run : box27031_0_gram80_right.bind (run row27031Orientation.signs 0 0x0) = box27031_0_gram80_right :=
  run_from_zero row27031Orientation.signs 0 box27031_0_gram80_right

private def box27031_0_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram80_right 0 0 0 10 (-132332135578760) false).map Grid.toRows)
private def box27031_0_gram88_left : Option (Grid 12) := box27031_0_gram88_leftRows.map Grid.ofRows
private theorem box27031_0_gram88_left_eq : splitChild? row27031Orientation.signs box27031_0_gram80_right 0 0 0 10 (-132332135578760) false = box27031_0_gram88_left := by decide +kernel

private def box27031_0_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram80_right 0 0 0 10 (-132332135578760) true).map Grid.toRows)
private def box27031_0_gram88_right : Option (Grid 12) := box27031_0_gram88_rightRows.map Grid.ofRows
private theorem box27031_0_gram88_right_eq : splitChild? row27031Orientation.signs box27031_0_gram80_right 0 0 0 10 (-132332135578760) true = box27031_0_gram88_right := by decide +kernel

private def box27031_0_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram88_left.bind (run row27031Orientation.signs 3 0x73a0a130a410))).map Grid.toRows)
private def box27031_0_gram89_run0 : Option (Grid 12) := box27031_0_gram89_run0Rows.map Grid.ofRows
private theorem box27031_0_gram89_run0_eq : (box27031_0_gram88_left.bind (run row27031Orientation.signs 3 0x73a0a130a410)) = box27031_0_gram89_run0 := by decide +kernel

private theorem box27031_0_gram89_run : box27031_0_gram88_left.bind (run row27031Orientation.signs 3 0x73a0a130a410) = box27031_0_gram89_run0 :=
  box27031_0_gram89_run0_eq

private def box27031_0_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram89_run0 0 0 0 7 (132702028681120) false).map Grid.toRows)
private def box27031_0_gram89_left : Option (Grid 12) := box27031_0_gram89_leftRows.map Grid.ofRows
private theorem box27031_0_gram89_left_eq : splitChild? row27031Orientation.signs box27031_0_gram89_run0 0 0 0 7 (132702028681120) false = box27031_0_gram89_left := by decide +kernel

private def box27031_0_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram89_run0 0 0 0 7 (132702028681120) true).map Grid.toRows)
private def box27031_0_gram89_right : Option (Grid 12) := box27031_0_gram89_rightRows.map Grid.ofRows
private theorem box27031_0_gram89_right_eq : splitChild? row27031Orientation.signs box27031_0_gram89_run0 0 0 0 7 (132702028681120) true = box27031_0_gram89_right := by decide +kernel

private def box27031_0_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram89_left.bind (run row27031Orientation.signs 4 0xa471a47071407130))).map Grid.toRows)
private def box27031_0_gram90_run0 : Option (Grid 12) := box27031_0_gram90_run0Rows.map Grid.ofRows
private theorem box27031_0_gram90_run0_eq : (box27031_0_gram89_left.bind (run row27031Orientation.signs 4 0xa471a47071407130)) = box27031_0_gram90_run0 := by decide +kernel

private theorem box27031_0_gram90_run : box27031_0_gram89_left.bind (run row27031Orientation.signs 4 0xa471a47071407130) = box27031_0_gram90_run0 :=
  box27031_0_gram90_run0_eq

def box27031_0_gram90 : Tree 12 := .close 4 0xa471a47071407130
private theorem box27031_0_gram90_checked : box27031_0_gram90.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram89_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram90_run (by decide +kernel)

private def box27031_0_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram89_right.bind (run row27031Orientation.signs 22 0x7094908490748043907298a184a192a1a97174a0a470a430a1309174807387a0a370a2707340714071307320))).map Grid.toRows)
private def box27031_0_gram91_run0 : Option (Grid 12) := box27031_0_gram91_run0Rows.map Grid.ofRows
private theorem box27031_0_gram91_run0_eq : (box27031_0_gram89_right.bind (run row27031Orientation.signs 22 0x7094908490748043907298a184a192a1a97174a0a470a430a1309174807387a0a370a2707340714071307320)) = box27031_0_gram91_run0 := by decide +kernel

private theorem box27031_0_gram91_run : box27031_0_gram89_right.bind (run row27031Orientation.signs 22 0x7094908490748043907298a184a192a1a97174a0a470a430a1309174807387a0a370a2707340714071307320) = box27031_0_gram91_run0 :=
  box27031_0_gram91_run0_eq

def box27031_0_gram91 : Tree 12 := .close 22 0x7094908490748043907298a184a192a1a97174a0a470a430a1309174807387a0a370a2707340714071307320
private theorem box27031_0_gram91_checked : box27031_0_gram91.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram89_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram91_run (by decide +kernel)

def box27031_0_gram89 : Tree 12 := .split 3 0x73a0a130a410 0 7 (132702028681120) box27031_0_gram90 box27031_0_gram91
private theorem box27031_0_gram89_checked : box27031_0_gram89.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram88_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram89_run box27031_0_gram89_left_eq box27031_0_gram89_right_eq box27031_0_gram90_checked box27031_0_gram91_checked

private def box27031_0_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram88_right.bind (run row27031Orientation.signs 7 0x42312130423073a032a0a270a410))).map Grid.toRows)
private def box27031_0_gram92_run0 : Option (Grid 12) := box27031_0_gram92_run0Rows.map Grid.ofRows
private theorem box27031_0_gram92_run0_eq : (box27031_0_gram88_right.bind (run row27031Orientation.signs 7 0x42312130423073a032a0a270a410)) = box27031_0_gram92_run0 := by decide +kernel

private theorem box27031_0_gram92_run : box27031_0_gram88_right.bind (run row27031Orientation.signs 7 0x42312130423073a032a0a270a410) = box27031_0_gram92_run0 :=
  box27031_0_gram92_run0_eq

private def box27031_0_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram92_run0 0 0 0 7 (132702028681120) false).map Grid.toRows)
private def box27031_0_gram92_left : Option (Grid 12) := box27031_0_gram92_leftRows.map Grid.ofRows
private theorem box27031_0_gram92_left_eq : splitChild? row27031Orientation.signs box27031_0_gram92_run0 0 0 0 7 (132702028681120) false = box27031_0_gram92_left := by decide +kernel

private def box27031_0_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram92_run0 0 0 0 7 (132702028681120) true).map Grid.toRows)
private def box27031_0_gram92_right : Option (Grid 12) := box27031_0_gram92_rightRows.map Grid.ofRows
private theorem box27031_0_gram92_right_eq : splitChild? row27031Orientation.signs box27031_0_gram92_run0 0 0 0 7 (132702028681120) true = box27031_0_gram92_right := by decide +kernel

private def box27031_0_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram92_left.bind (run row27031Orientation.signs 14 0x429792a1a97171402140a1307130a3209174a2704270734071407130))).map Grid.toRows)
private def box27031_0_gram93_run0 : Option (Grid 12) := box27031_0_gram93_run0Rows.map Grid.ofRows
private theorem box27031_0_gram93_run0_eq : (box27031_0_gram92_left.bind (run row27031Orientation.signs 14 0x429792a1a97171402140a1307130a3209174a2704270734071407130)) = box27031_0_gram93_run0 := by decide +kernel

private theorem box27031_0_gram93_run : box27031_0_gram92_left.bind (run row27031Orientation.signs 14 0x429792a1a97171402140a1307130a3209174a2704270734071407130) = box27031_0_gram93_run0 :=
  box27031_0_gram93_run0_eq

def box27031_0_gram93 : Tree 12 := .close 14 0x429792a1a97171402140a1307130a3209174a2704270734071407130
private theorem box27031_0_gram93_checked : box27031_0_gram93.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram92_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram93_run (by decide +kernel)

private def box27031_0_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram92_right.bind (run row27031Orientation.signs 17 0xa0949074907292a1a971a4707140a430a13071309174a370a2707340714071307320))).map Grid.toRows)
private def box27031_0_gram94_run0 : Option (Grid 12) := box27031_0_gram94_run0Rows.map Grid.ofRows
private theorem box27031_0_gram94_run0_eq : (box27031_0_gram92_right.bind (run row27031Orientation.signs 17 0xa0949074907292a1a971a4707140a430a13071309174a370a2707340714071307320)) = box27031_0_gram94_run0 := by decide +kernel

private theorem box27031_0_gram94_run : box27031_0_gram92_right.bind (run row27031Orientation.signs 17 0xa0949074907292a1a971a4707140a430a13071309174a370a2707340714071307320) = box27031_0_gram94_run0 :=
  box27031_0_gram94_run0_eq

def box27031_0_gram94 : Tree 12 := .close 17 0xa0949074907292a1a971a4707140a430a13071309174a370a2707340714071307320
private theorem box27031_0_gram94_checked : box27031_0_gram94.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram92_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram94_run (by decide +kernel)

def box27031_0_gram92 : Tree 12 := .split 7 0x42312130423073a032a0a270a410 0 7 (132702028681120) box27031_0_gram93 box27031_0_gram94
private theorem box27031_0_gram92_checked : box27031_0_gram92.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram88_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram92_run box27031_0_gram92_left_eq box27031_0_gram92_right_eq box27031_0_gram93_checked box27031_0_gram94_checked

def box27031_0_gram88 : Tree 12 := .split 0 0x0 0 10 (-132332135578760) box27031_0_gram89 box27031_0_gram92
private theorem box27031_0_gram88_checked : box27031_0_gram88.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram80_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram88_run box27031_0_gram88_left_eq box27031_0_gram88_right_eq box27031_0_gram89_checked box27031_0_gram92_checked

def box27031_0_gram80 : Tree 12 := .split 0 0x0 4 7 (-156520458802562) box27031_0_gram81 box27031_0_gram88
private theorem box27031_0_gram80_checked : box27031_0_gram80.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram79_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram80_run box27031_0_gram80_left_eq box27031_0_gram80_right_eq box27031_0_gram81_checked box27031_0_gram88_checked

private def box27031_0_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram79_right.bind (run row27031Orientation.signs 3 0xa320a2707320))).map Grid.toRows)
private def box27031_0_gram95_run0 : Option (Grid 12) := box27031_0_gram95_run0Rows.map Grid.ofRows
private theorem box27031_0_gram95_run0_eq : (box27031_0_gram79_right.bind (run row27031Orientation.signs 3 0xa320a2707320)) = box27031_0_gram95_run0 := by decide +kernel

private theorem box27031_0_gram95_run : box27031_0_gram79_right.bind (run row27031Orientation.signs 3 0xa320a2707320) = box27031_0_gram95_run0 :=
  box27031_0_gram95_run0_eq

private def box27031_0_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram95_run0 0 0 4 7 (-156520458802562) false).map Grid.toRows)
private def box27031_0_gram95_left : Option (Grid 12) := box27031_0_gram95_leftRows.map Grid.ofRows
private theorem box27031_0_gram95_left_eq : splitChild? row27031Orientation.signs box27031_0_gram95_run0 0 0 4 7 (-156520458802562) false = box27031_0_gram95_left := by decide +kernel

private def box27031_0_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram95_run0 0 0 4 7 (-156520458802562) true).map Grid.toRows)
private def box27031_0_gram95_right : Option (Grid 12) := box27031_0_gram95_rightRows.map Grid.ofRows
private theorem box27031_0_gram95_right_eq : splitChild? row27031Orientation.signs box27031_0_gram95_run0 0 0 4 7 (-156520458802562) true = box27031_0_gram95_right := by decide +kernel

private def box27031_0_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram95_left.bind (run row27031Orientation.signs 9 0x2130917432a0a340a4977194427373407140))).map Grid.toRows)
private def box27031_0_gram96_run0 : Option (Grid 12) := box27031_0_gram96_run0Rows.map Grid.ofRows
private theorem box27031_0_gram96_run0_eq : (box27031_0_gram95_left.bind (run row27031Orientation.signs 9 0x2130917432a0a340a4977194427373407140)) = box27031_0_gram96_run0 := by decide +kernel

private theorem box27031_0_gram96_run : box27031_0_gram95_left.bind (run row27031Orientation.signs 9 0x2130917432a0a340a4977194427373407140) = box27031_0_gram96_run0 :=
  box27031_0_gram96_run0_eq

private def box27031_0_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram96_run0 0 0 0 10 (-132332135578760) false).map Grid.toRows)
private def box27031_0_gram96_left : Option (Grid 12) := box27031_0_gram96_leftRows.map Grid.ofRows
private theorem box27031_0_gram96_left_eq : splitChild? row27031Orientation.signs box27031_0_gram96_run0 0 0 0 10 (-132332135578760) false = box27031_0_gram96_left := by decide +kernel

private def box27031_0_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram96_run0 0 0 0 10 (-132332135578760) true).map Grid.toRows)
private def box27031_0_gram96_right : Option (Grid 12) := box27031_0_gram96_rightRows.map Grid.ofRows
private theorem box27031_0_gram96_right_eq : splitChild? row27031Orientation.signs box27031_0_gram96_run0 0 0 0 10 (-132332135578760) true = box27031_0_gram96_right := by decide +kernel

private def box27031_0_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram96_left.bind (run row27031Orientation.signs 13 0x432132402140213032104297219792a1a971423132a0a130a320))).map Grid.toRows)
private def box27031_0_gram97_run0 : Option (Grid 12) := box27031_0_gram97_run0Rows.map Grid.ofRows
private theorem box27031_0_gram97_run0_eq : (box27031_0_gram96_left.bind (run row27031Orientation.signs 13 0x432132402140213032104297219792a1a971423132a0a130a320)) = box27031_0_gram97_run0 := by decide +kernel

private theorem box27031_0_gram97_run : box27031_0_gram96_left.bind (run row27031Orientation.signs 13 0x432132402140213032104297219792a1a971423132a0a130a320) = box27031_0_gram97_run0 :=
  box27031_0_gram97_run0_eq

def box27031_0_gram97 : Tree 12 := .close 13 0x432132402140213032104297219792a1a971423132a0a130a320
private theorem box27031_0_gram97_checked : box27031_0_gram97.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram96_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram97_run (by decide +kernel)

private def box27031_0_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram96_right.bind (run row27031Orientation.signs 18 0x40212140213042104297214392a1423132a02130a320429792a1a97132a0a270a340a130))).map Grid.toRows)
private def box27031_0_gram98_run0 : Option (Grid 12) := box27031_0_gram98_run0Rows.map Grid.ofRows
private theorem box27031_0_gram98_run0_eq : (box27031_0_gram96_right.bind (run row27031Orientation.signs 18 0x40212140213042104297214392a1423132a02130a320429792a1a97132a0a270a340a130)) = box27031_0_gram98_run0 := by decide +kernel

private theorem box27031_0_gram98_run : box27031_0_gram96_right.bind (run row27031Orientation.signs 18 0x40212140213042104297214392a1423132a02130a320429792a1a97132a0a270a340a130) = box27031_0_gram98_run0 :=
  box27031_0_gram98_run0_eq

def box27031_0_gram98 : Tree 12 := .close 18 0x40212140213042104297214392a1423132a02130a320429792a1a97132a0a270a340a130
private theorem box27031_0_gram98_checked : box27031_0_gram98.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram96_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram98_run (by decide +kernel)

def box27031_0_gram96 : Tree 12 := .split 9 0x2130917432a0a340a4977194427373407140 0 10 (-132332135578760) box27031_0_gram97 box27031_0_gram98
private theorem box27031_0_gram96_checked : box27031_0_gram96.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram95_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram96_run box27031_0_gram96_left_eq box27031_0_gram96_right_eq box27031_0_gram97_checked box27031_0_gram98_checked

private def box27031_0_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram95_right.bind (run row27031Orientation.signs 2 0x91747140))).map Grid.toRows)
private def box27031_0_gram99_run0 : Option (Grid 12) := box27031_0_gram99_run0Rows.map Grid.ofRows
private theorem box27031_0_gram99_run0_eq : (box27031_0_gram95_right.bind (run row27031Orientation.signs 2 0x91747140)) = box27031_0_gram99_run0 := by decide +kernel

private theorem box27031_0_gram99_run : box27031_0_gram95_right.bind (run row27031Orientation.signs 2 0x91747140) = box27031_0_gram99_run0 :=
  box27031_0_gram99_run0_eq

private def box27031_0_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram99_run0 0 0 0 10 (-132332135578760) false).map Grid.toRows)
private def box27031_0_gram99_left : Option (Grid 12) := box27031_0_gram99_leftRows.map Grid.ofRows
private theorem box27031_0_gram99_left_eq : splitChild? row27031Orientation.signs box27031_0_gram99_run0 0 0 0 10 (-132332135578760) false = box27031_0_gram99_left := by decide +kernel

private def box27031_0_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram99_run0 0 0 0 10 (-132332135578760) true).map Grid.toRows)
private def box27031_0_gram99_right : Option (Grid 12) := box27031_0_gram99_rightRows.map Grid.ofRows
private theorem box27031_0_gram99_right_eq : splitChild? row27031Orientation.signs box27031_0_gram99_run0 0 0 0 10 (-132332135578760) true = box27031_0_gram99_right := by decide +kernel

private def box27031_0_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram99_left.bind (run row27031Orientation.signs 27 0x214021304297214392a132402130423132402130214342313240429792a142312130a97432a0a4304230a130a32032a0a270a410a310))).map Grid.toRows)
private def box27031_0_gram100_run0 : Option (Grid 12) := box27031_0_gram100_run0Rows.map Grid.ofRows
private theorem box27031_0_gram100_run0_eq : (box27031_0_gram99_left.bind (run row27031Orientation.signs 27 0x214021304297214392a132402130423132402130214342313240429792a142312130a97432a0a4304230a130a32032a0a270a410a310)) = box27031_0_gram100_run0 := by decide +kernel

private theorem box27031_0_gram100_run : box27031_0_gram99_left.bind (run row27031Orientation.signs 27 0x214021304297214392a132402130423132402130214342313240429792a142312130a97432a0a4304230a130a32032a0a270a410a310) = box27031_0_gram100_run0 :=
  box27031_0_gram100_run0_eq

def box27031_0_gram100 : Tree 12 := .close 27 0x214021304297214392a132402130423132402130214342313240429792a142312130a97432a0a4304230a130a32032a0a270a410a310
private theorem box27031_0_gram100_checked : box27031_0_gram100.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram99_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram100_run (by decide +kernel)

private def box27031_0_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram99_right.bind (run row27031Orientation.signs 7 0x4231213032a04230a32032a0a270))).map Grid.toRows)
private def box27031_0_gram101_run0 : Option (Grid 12) := box27031_0_gram101_run0Rows.map Grid.ofRows
private theorem box27031_0_gram101_run0_eq : (box27031_0_gram99_right.bind (run row27031Orientation.signs 7 0x4231213032a04230a32032a0a270)) = box27031_0_gram101_run0 := by decide +kernel

private theorem box27031_0_gram101_run : box27031_0_gram99_right.bind (run row27031Orientation.signs 7 0x4231213032a04230a32032a0a270) = box27031_0_gram101_run0 :=
  box27031_0_gram101_run0_eq

private def box27031_0_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram101_run0 0 0 0 7 (180338888924004) false).map Grid.toRows)
private def box27031_0_gram101_left : Option (Grid 12) := box27031_0_gram101_leftRows.map Grid.ofRows
private theorem box27031_0_gram101_left_eq : splitChild? row27031Orientation.signs box27031_0_gram101_run0 0 0 0 7 (180338888924004) false = box27031_0_gram101_left := by decide +kernel

private def box27031_0_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram101_run0 0 0 0 7 (180338888924004) true).map Grid.toRows)
private def box27031_0_gram101_right : Option (Grid 12) := box27031_0_gram101_rightRows.map Grid.ofRows
private theorem box27031_0_gram101_right_eq : splitChild? row27031Orientation.signs box27031_0_gram101_run0 0 0 0 7 (180338888924004) true = box27031_0_gram101_right := by decide +kernel

private def box27031_0_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram101_left.bind (run row27031Orientation.signs 21 0x429792a1a9714270714074204297917492a1a971a13071302130a320917432a0a370a270427073407140))).map Grid.toRows)
private def box27031_0_gram102_run0 : Option (Grid 12) := box27031_0_gram102_run0Rows.map Grid.ofRows
private theorem box27031_0_gram102_run0_eq : (box27031_0_gram101_left.bind (run row27031Orientation.signs 21 0x429792a1a9714270714074204297917492a1a971a13071302130a320917432a0a370a270427073407140)) = box27031_0_gram102_run0 := by decide +kernel

private theorem box27031_0_gram102_run : box27031_0_gram101_left.bind (run row27031Orientation.signs 21 0x429792a1a9714270714074204297917492a1a971a13071302130a320917432a0a370a270427073407140) = box27031_0_gram102_run0 :=
  box27031_0_gram102_run0_eq

def box27031_0_gram102 : Tree 12 := .close 21 0x429792a1a9714270714074204297917492a1a971a13071302130a320917432a0a370a270427073407140
private theorem box27031_0_gram102_checked : box27031_0_gram102.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram101_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram102_run (by decide +kernel)

private def box27031_0_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram101_right.bind (run row27031Orientation.signs 12 0x432121a02140429792a1a971a130a3209174a27071307320))).map Grid.toRows)
private def box27031_0_gram103_run0 : Option (Grid 12) := box27031_0_gram103_run0Rows.map Grid.ofRows
private theorem box27031_0_gram103_run0_eq : (box27031_0_gram101_right.bind (run row27031Orientation.signs 12 0x432121a02140429792a1a971a130a3209174a27071307320)) = box27031_0_gram103_run0 := by decide +kernel

private theorem box27031_0_gram103_run : box27031_0_gram101_right.bind (run row27031Orientation.signs 12 0x432121a02140429792a1a971a130a3209174a27071307320) = box27031_0_gram103_run0 :=
  box27031_0_gram103_run0_eq

def box27031_0_gram103 : Tree 12 := .close 12 0x432121a02140429792a1a971a130a3209174a27071307320
private theorem box27031_0_gram103_checked : box27031_0_gram103.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram101_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram103_run (by decide +kernel)

def box27031_0_gram101 : Tree 12 := .split 7 0x4231213032a04230a32032a0a270 0 7 (180338888924004) box27031_0_gram102 box27031_0_gram103
private theorem box27031_0_gram101_checked : box27031_0_gram101.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram99_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram101_run box27031_0_gram101_left_eq box27031_0_gram101_right_eq box27031_0_gram102_checked box27031_0_gram103_checked

def box27031_0_gram99 : Tree 12 := .split 2 0x91747140 0 10 (-132332135578760) box27031_0_gram100 box27031_0_gram101
private theorem box27031_0_gram99_checked : box27031_0_gram99.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram95_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram99_run box27031_0_gram99_left_eq box27031_0_gram99_right_eq box27031_0_gram100_checked box27031_0_gram101_checked

def box27031_0_gram95 : Tree 12 := .split 3 0xa320a2707320 4 7 (-156520458802562) box27031_0_gram96 box27031_0_gram99
private theorem box27031_0_gram95_checked : box27031_0_gram95.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram79_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram95_run box27031_0_gram95_left_eq box27031_0_gram95_right_eq box27031_0_gram96_checked box27031_0_gram99_checked

def box27031_0_gram79 : Tree 12 := .split 0 0x0 0 7 (156520458802562) box27031_0_gram80 box27031_0_gram95
private theorem box27031_0_gram79_checked : box27031_0_gram79.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram67_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram79_run box27031_0_gram79_left_eq box27031_0_gram79_right_eq box27031_0_gram80_checked box27031_0_gram95_checked

def box27031_0_gram67 : Tree 12 := .split 1 0x7194 0 10 (-156273863400989) box27031_0_gram68 box27031_0_gram79
private theorem box27031_0_gram67_checked : box27031_0_gram67.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram66_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram67_run box27031_0_gram67_left_eq box27031_0_gram67_right_eq box27031_0_gram68_checked box27031_0_gram79_checked

private theorem box27031_0_gram104_run : box27031_0_gram66_right.bind (run row27031Orientation.signs 0 0x0) = box27031_0_gram66_right :=
  run_from_zero row27031Orientation.signs 0 box27031_0_gram66_right

private def box27031_0_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram66_right 0 0 0 10 (-156273863400989) false).map Grid.toRows)
private def box27031_0_gram104_left : Option (Grid 12) := box27031_0_gram104_leftRows.map Grid.ofRows
private theorem box27031_0_gram104_left_eq : splitChild? row27031Orientation.signs box27031_0_gram66_right 0 0 0 10 (-156273863400989) false = box27031_0_gram104_left := by decide +kernel

private def box27031_0_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram66_right 0 0 0 10 (-156273863400989) true).map Grid.toRows)
private def box27031_0_gram104_right : Option (Grid 12) := box27031_0_gram104_rightRows.map Grid.ofRows
private theorem box27031_0_gram104_right_eq : splitChild? row27031Orientation.signs box27031_0_gram66_right 0 0 0 10 (-156273863400989) true = box27031_0_gram104_right := by decide +kernel

private def box27031_0_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram104_left.bind (run row27031Orientation.signs 3 0xa230a410a310))).map Grid.toRows)
private def box27031_0_gram105_run0 : Option (Grid 12) := box27031_0_gram105_run0Rows.map Grid.ofRows
private theorem box27031_0_gram105_run0_eq : (box27031_0_gram104_left.bind (run row27031Orientation.signs 3 0xa230a410a310)) = box27031_0_gram105_run0 := by decide +kernel

private theorem box27031_0_gram105_run : box27031_0_gram104_left.bind (run row27031Orientation.signs 3 0xa230a410a310) = box27031_0_gram105_run0 :=
  box27031_0_gram105_run0_eq

private def box27031_0_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram105_run0 0 0 0 7 (156520458802562) false).map Grid.toRows)
private def box27031_0_gram105_left : Option (Grid 12) := box27031_0_gram105_leftRows.map Grid.ofRows
private theorem box27031_0_gram105_left_eq : splitChild? row27031Orientation.signs box27031_0_gram105_run0 0 0 0 7 (156520458802562) false = box27031_0_gram105_left := by decide +kernel

private def box27031_0_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram105_run0 0 0 0 7 (156520458802562) true).map Grid.toRows)
private def box27031_0_gram105_right : Option (Grid 12) := box27031_0_gram105_rightRows.map Grid.ofRows
private theorem box27031_0_gram105_right_eq : splitChild? row27031Orientation.signs box27031_0_gram105_run0 0 0 0 7 (156520458802562) true = box27031_0_gram105_right := by decide +kernel

private def box27031_0_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram105_left.bind (run row27031Orientation.signs 6 0xa230a341a130a320a2707120))).map Grid.toRows)
private def box27031_0_gram106_run0 : Option (Grid 12) := box27031_0_gram106_run0Rows.map Grid.ofRows
private theorem box27031_0_gram106_run0_eq : (box27031_0_gram105_left.bind (run row27031Orientation.signs 6 0xa230a341a130a320a2707120)) = box27031_0_gram106_run0 := by decide +kernel

private theorem box27031_0_gram106_run : box27031_0_gram105_left.bind (run row27031Orientation.signs 6 0xa230a341a130a320a2707120) = box27031_0_gram106_run0 :=
  box27031_0_gram106_run0_eq

private def box27031_0_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram106_run0 0 0 4 7 (-61246738316794) false).map Grid.toRows)
private def box27031_0_gram106_left : Option (Grid 12) := box27031_0_gram106_leftRows.map Grid.ofRows
private theorem box27031_0_gram106_left_eq : splitChild? row27031Orientation.signs box27031_0_gram106_run0 0 0 4 7 (-61246738316794) false = box27031_0_gram106_left := by decide +kernel

private def box27031_0_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram106_run0 0 0 4 7 (-61246738316794) true).map Grid.toRows)
private def box27031_0_gram106_right : Option (Grid 12) := box27031_0_gram106_rightRows.map Grid.ofRows
private theorem box27031_0_gram106_right_eq : splitChild? row27031Orientation.signs box27031_0_gram106_run0 0 0 4 7 (-61246738316794) true = box27031_0_gram106_right := by decide +kernel

private def box27031_0_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram106_left.bind (run row27031Orientation.signs 6 0x423132402140427042a7a470))).map Grid.toRows)
private def box27031_0_gram107_run0 : Option (Grid 12) := box27031_0_gram107_run0Rows.map Grid.ofRows
private theorem box27031_0_gram107_run0_eq : (box27031_0_gram106_left.bind (run row27031Orientation.signs 6 0x423132402140427042a7a470)) = box27031_0_gram107_run0 := by decide +kernel

private theorem box27031_0_gram107_run : box27031_0_gram106_left.bind (run row27031Orientation.signs 6 0x423132402140427042a7a470) = box27031_0_gram107_run0 :=
  box27031_0_gram107_run0_eq

def box27031_0_gram107 : Tree 12 := .close 6 0x423132402140427042a7a470
private theorem box27031_0_gram107_checked : box27031_0_gram107.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram106_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram107_run (by decide +kernel)

private def box27031_0_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram106_right.bind (run row27031Orientation.signs 10 0x743173a0a3707140713071a4a4717341a4707140))).map Grid.toRows)
private def box27031_0_gram108_run0 : Option (Grid 12) := box27031_0_gram108_run0Rows.map Grid.ofRows
private theorem box27031_0_gram108_run0_eq : (box27031_0_gram106_right.bind (run row27031Orientation.signs 10 0x743173a0a3707140713071a4a4717341a4707140)) = box27031_0_gram108_run0 := by decide +kernel

private theorem box27031_0_gram108_run : box27031_0_gram106_right.bind (run row27031Orientation.signs 10 0x743173a0a3707140713071a4a4717341a4707140) = box27031_0_gram108_run0 :=
  box27031_0_gram108_run0_eq

def box27031_0_gram108 : Tree 12 := .close 10 0x743173a0a3707140713071a4a4717341a4707140
private theorem box27031_0_gram108_checked : box27031_0_gram108.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram106_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram108_run (by decide +kernel)

def box27031_0_gram106 : Tree 12 := .split 6 0xa230a341a130a320a2707120 4 7 (-61246738316794) box27031_0_gram107 box27031_0_gram108
private theorem box27031_0_gram106_checked : box27031_0_gram106.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram105_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram106_run box27031_0_gram106_left_eq box27031_0_gram106_right_eq box27031_0_gram107_checked box27031_0_gram108_checked

private def box27031_0_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram105_right.bind (run row27031Orientation.signs 18 0x432132a0a23042302130a32032103240214042a7a230742042a7a341a431a130a320a270))).map Grid.toRows)
private def box27031_0_gram109_run0 : Option (Grid 12) := box27031_0_gram109_run0Rows.map Grid.ofRows
private theorem box27031_0_gram109_run0_eq : (box27031_0_gram105_right.bind (run row27031Orientation.signs 18 0x432132a0a23042302130a32032103240214042a7a230742042a7a341a431a130a320a270)) = box27031_0_gram109_run0 := by decide +kernel

private theorem box27031_0_gram109_run : box27031_0_gram105_right.bind (run row27031Orientation.signs 18 0x432132a0a23042302130a32032103240214042a7a230742042a7a341a431a130a320a270) = box27031_0_gram109_run0 :=
  box27031_0_gram109_run0_eq

def box27031_0_gram109 : Tree 12 := .close 18 0x432132a0a23042302130a32032103240214042a7a230742042a7a341a431a130a320a270
private theorem box27031_0_gram109_checked : box27031_0_gram109.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram105_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram109_run (by decide +kernel)

def box27031_0_gram105 : Tree 12 := .split 3 0xa230a410a310 0 7 (156520458802562) box27031_0_gram106 box27031_0_gram109
private theorem box27031_0_gram105_checked : box27031_0_gram105.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram104_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram105_run box27031_0_gram105_left_eq box27031_0_gram105_right_eq box27031_0_gram106_checked box27031_0_gram109_checked

private def box27031_0_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram104_right.bind (run row27031Orientation.signs 1 0xa410))).map Grid.toRows)
private def box27031_0_gram110_run0 : Option (Grid 12) := box27031_0_gram110_run0Rows.map Grid.ofRows
private theorem box27031_0_gram110_run0_eq : (box27031_0_gram104_right.bind (run row27031Orientation.signs 1 0xa410)) = box27031_0_gram110_run0 := by decide +kernel

private theorem box27031_0_gram110_run : box27031_0_gram104_right.bind (run row27031Orientation.signs 1 0xa410) = box27031_0_gram110_run0 :=
  box27031_0_gram110_run0_eq

private def box27031_0_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram110_run0 0 0 0 7 (156520458802562) false).map Grid.toRows)
private def box27031_0_gram110_left : Option (Grid 12) := box27031_0_gram110_leftRows.map Grid.ofRows
private theorem box27031_0_gram110_left_eq : splitChild? row27031Orientation.signs box27031_0_gram110_run0 0 0 0 7 (156520458802562) false = box27031_0_gram110_left := by decide +kernel

private def box27031_0_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram110_run0 0 0 0 7 (156520458802562) true).map Grid.toRows)
private def box27031_0_gram110_right : Option (Grid 12) := box27031_0_gram110_rightRows.map Grid.ofRows
private theorem box27031_0_gram110_right_eq : splitChild? row27031Orientation.signs box27031_0_gram110_run0 0 0 0 7 (156520458802562) true = box27031_0_gram110_right := by decide +kernel

private def box27031_0_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram110_left.bind (run row27031Orientation.signs 2 0x7120a270))).map Grid.toRows)
private def box27031_0_gram111_run0 : Option (Grid 12) := box27031_0_gram111_run0Rows.map Grid.ofRows
private theorem box27031_0_gram111_run0_eq : (box27031_0_gram110_left.bind (run row27031Orientation.signs 2 0x7120a270)) = box27031_0_gram111_run0 := by decide +kernel

private theorem box27031_0_gram111_run : box27031_0_gram110_left.bind (run row27031Orientation.signs 2 0x7120a270) = box27031_0_gram111_run0 :=
  box27031_0_gram111_run0_eq

private def box27031_0_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram111_run0 0 0 4 7 (-61246738316794) false).map Grid.toRows)
private def box27031_0_gram111_left : Option (Grid 12) := box27031_0_gram111_leftRows.map Grid.ofRows
private theorem box27031_0_gram111_left_eq : splitChild? row27031Orientation.signs box27031_0_gram111_run0 0 0 4 7 (-61246738316794) false = box27031_0_gram111_left := by decide +kernel

private def box27031_0_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram111_run0 0 0 4 7 (-61246738316794) true).map Grid.toRows)
private def box27031_0_gram111_right : Option (Grid 12) := box27031_0_gram111_rightRows.map Grid.ofRows
private theorem box27031_0_gram111_right_eq : splitChild? row27031Orientation.signs box27031_0_gram111_run0 0 0 4 7 (-61246738316794) true = box27031_0_gram111_right := by decide +kernel

private theorem box27031_0_gram112_run : box27031_0_gram111_left.bind (run row27031Orientation.signs 0 0x0) = box27031_0_gram111_left :=
  run_from_zero row27031Orientation.signs 0 box27031_0_gram111_left

private def box27031_0_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram111_left 0 0 0 10 (-132332135578760) false).map Grid.toRows)
private def box27031_0_gram112_left : Option (Grid 12) := box27031_0_gram112_leftRows.map Grid.ofRows
private theorem box27031_0_gram112_left_eq : splitChild? row27031Orientation.signs box27031_0_gram111_left 0 0 0 10 (-132332135578760) false = box27031_0_gram112_left := by decide +kernel

private def box27031_0_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram111_left 0 0 0 10 (-132332135578760) true).map Grid.toRows)
private def box27031_0_gram112_right : Option (Grid 12) := box27031_0_gram112_rightRows.map Grid.ofRows
private theorem box27031_0_gram112_right_eq : splitChild? row27031Orientation.signs box27031_0_gram111_left 0 0 0 10 (-132332135578760) true = box27031_0_gram112_right := by decide +kernel

private def box27031_0_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram112_left.bind (run row27031Orientation.signs 9 0x704242314230213042a732a0a470a320a410))).map Grid.toRows)
private def box27031_0_gram113_run0 : Option (Grid 12) := box27031_0_gram113_run0Rows.map Grid.ofRows
private theorem box27031_0_gram113_run0_eq : (box27031_0_gram112_left.bind (run row27031Orientation.signs 9 0x704242314230213042a732a0a470a320a410)) = box27031_0_gram113_run0 := by decide +kernel

private theorem box27031_0_gram113_run : box27031_0_gram112_left.bind (run row27031Orientation.signs 9 0x704242314230213042a732a0a470a320a410) = box27031_0_gram113_run0 :=
  box27031_0_gram113_run0_eq

def box27031_0_gram113 : Tree 12 := .close 9 0x704242314230213042a732a0a470a320a410
private theorem box27031_0_gram113_checked : box27031_0_gram113.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram112_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram113_run (by decide +kernel)

private def box27031_0_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram112_right.bind (run row27031Orientation.signs 16 0x74323241423173a032a0a340214042302130a32042a732a0a470a270a410a310))).map Grid.toRows)
private def box27031_0_gram114_run0 : Option (Grid 12) := box27031_0_gram114_run0Rows.map Grid.ofRows
private theorem box27031_0_gram114_run0_eq : (box27031_0_gram112_right.bind (run row27031Orientation.signs 16 0x74323241423173a032a0a340214042302130a32042a732a0a470a270a410a310)) = box27031_0_gram114_run0 := by decide +kernel

private theorem box27031_0_gram114_run : box27031_0_gram112_right.bind (run row27031Orientation.signs 16 0x74323241423173a032a0a340214042302130a32042a732a0a470a270a410a310) = box27031_0_gram114_run0 :=
  box27031_0_gram114_run0_eq

def box27031_0_gram114 : Tree 12 := .close 16 0x74323241423173a032a0a340214042302130a32042a732a0a470a270a410a310
private theorem box27031_0_gram114_checked : box27031_0_gram114.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram112_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram114_run (by decide +kernel)

def box27031_0_gram112 : Tree 12 := .split 0 0x0 0 10 (-132332135578760) box27031_0_gram113 box27031_0_gram114
private theorem box27031_0_gram112_checked : box27031_0_gram112.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram111_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram112_run box27031_0_gram112_left_eq box27031_0_gram112_right_eq box27031_0_gram113_checked box27031_0_gram114_checked

private def box27031_0_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram111_right.bind (run row27031Orientation.signs 8 0x743173a0a340714071307341a4707140))).map Grid.toRows)
private def box27031_0_gram115_run0 : Option (Grid 12) := box27031_0_gram115_run0Rows.map Grid.ofRows
private theorem box27031_0_gram115_run0_eq : (box27031_0_gram111_right.bind (run row27031Orientation.signs 8 0x743173a0a340714071307341a4707140)) = box27031_0_gram115_run0 := by decide +kernel

private theorem box27031_0_gram115_run : box27031_0_gram111_right.bind (run row27031Orientation.signs 8 0x743173a0a340714071307341a4707140) = box27031_0_gram115_run0 :=
  box27031_0_gram115_run0_eq

def box27031_0_gram115 : Tree 12 := .close 8 0x743173a0a340714071307341a4707140
private theorem box27031_0_gram115_checked : box27031_0_gram115.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram111_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram115_run (by decide +kernel)

def box27031_0_gram111 : Tree 12 := .split 2 0x7120a270 4 7 (-61246738316794) box27031_0_gram112 box27031_0_gram115
private theorem box27031_0_gram111_checked : box27031_0_gram111.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram110_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram111_run box27031_0_gram111_left_eq box27031_0_gram111_right_eq box27031_0_gram112_checked box27031_0_gram115_checked

private def box27031_0_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram110_right.bind (run row27031Orientation.signs 5 0x423032a0a320a2707320))).map Grid.toRows)
private def box27031_0_gram116_run0 : Option (Grid 12) := box27031_0_gram116_run0Rows.map Grid.ofRows
private theorem box27031_0_gram116_run0_eq : (box27031_0_gram110_right.bind (run row27031Orientation.signs 5 0x423032a0a320a2707320)) = box27031_0_gram116_run0 := by decide +kernel

private theorem box27031_0_gram116_run : box27031_0_gram110_right.bind (run row27031Orientation.signs 5 0x423032a0a320a2707320) = box27031_0_gram116_run0 :=
  box27031_0_gram116_run0_eq

private def box27031_0_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram116_run0 0 0 4 7 (-61246738316794) false).map Grid.toRows)
private def box27031_0_gram116_left : Option (Grid 12) := box27031_0_gram116_leftRows.map Grid.ofRows
private theorem box27031_0_gram116_left_eq : splitChild? row27031Orientation.signs box27031_0_gram116_run0 0 0 4 7 (-61246738316794) false = box27031_0_gram116_left := by decide +kernel

private def box27031_0_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram116_run0 0 0 4 7 (-61246738316794) true).map Grid.toRows)
private def box27031_0_gram116_right : Option (Grid 12) := box27031_0_gram116_rightRows.map Grid.ofRows
private theorem box27031_0_gram116_right_eq : splitChild? row27031Orientation.signs box27031_0_gram116_run0 0 0 4 7 (-61246738316794) true = box27031_0_gram116_right := by decide +kernel

private def box27031_0_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram116_left.bind (run row27031Orientation.signs 1 0x4297))).map Grid.toRows)
private def box27031_0_gram117_run0 : Option (Grid 12) := box27031_0_gram117_run0Rows.map Grid.ofRows
private theorem box27031_0_gram117_run0_eq : (box27031_0_gram116_left.bind (run row27031Orientation.signs 1 0x4297)) = box27031_0_gram117_run0 := by decide +kernel

private theorem box27031_0_gram117_run : box27031_0_gram116_left.bind (run row27031Orientation.signs 1 0x4297) = box27031_0_gram117_run0 :=
  box27031_0_gram117_run0_eq

private def box27031_0_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram117_run0 0 0 0 10 (-132332135578760) false).map Grid.toRows)
private def box27031_0_gram117_left : Option (Grid 12) := box27031_0_gram117_leftRows.map Grid.ofRows
private theorem box27031_0_gram117_left_eq : splitChild? row27031Orientation.signs box27031_0_gram117_run0 0 0 0 10 (-132332135578760) false = box27031_0_gram117_left := by decide +kernel

private def box27031_0_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram117_run0 0 0 0 10 (-132332135578760) true).map Grid.toRows)
private def box27031_0_gram117_right : Option (Grid 12) := box27031_0_gram117_rightRows.map Grid.ofRows
private theorem box27031_0_gram117_right_eq : splitChild? row27031Orientation.signs box27031_0_gram117_run0 0 0 0 10 (-132332135578760) true = box27031_0_gram117_right := by decide +kernel

private def box27031_0_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram117_left.bind (run row27031Orientation.signs 3 0xa130a320a410))).map Grid.toRows)
private def box27031_0_gram118_run0 : Option (Grid 12) := box27031_0_gram118_run0Rows.map Grid.ofRows
private theorem box27031_0_gram118_run0_eq : (box27031_0_gram117_left.bind (run row27031Orientation.signs 3 0xa130a320a410)) = box27031_0_gram118_run0 := by decide +kernel

private theorem box27031_0_gram118_run : box27031_0_gram117_left.bind (run row27031Orientation.signs 3 0xa130a320a410) = box27031_0_gram118_run0 :=
  box27031_0_gram118_run0_eq

private def box27031_0_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram118_run0 0 0 0 7 (180338888924004) false).map Grid.toRows)
private def box27031_0_gram118_left : Option (Grid 12) := box27031_0_gram118_leftRows.map Grid.ofRows
private theorem box27031_0_gram118_left_eq : splitChild? row27031Orientation.signs box27031_0_gram118_run0 0 0 0 7 (180338888924004) false = box27031_0_gram118_left := by decide +kernel

private def box27031_0_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram118_run0 0 0 0 7 (180338888924004) true).map Grid.toRows)
private def box27031_0_gram118_right : Option (Grid 12) := box27031_0_gram118_rightRows.map Grid.ofRows
private theorem box27031_0_gram118_right_eq : splitChild? row27031Orientation.signs box27031_0_gram118_run0 0 0 0 7 (180338888924004) true = box27031_0_gram118_right := by decide +kernel

private def box27031_0_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram118_left.bind (run row27031Orientation.signs 4 0x43a0a470a3707340))).map Grid.toRows)
private def box27031_0_gram119_run0 : Option (Grid 12) := box27031_0_gram119_run0Rows.map Grid.ofRows
private theorem box27031_0_gram119_run0_eq : (box27031_0_gram118_left.bind (run row27031Orientation.signs 4 0x43a0a470a3707340)) = box27031_0_gram119_run0 := by decide +kernel

private theorem box27031_0_gram119_run : box27031_0_gram118_left.bind (run row27031Orientation.signs 4 0x43a0a470a3707340) = box27031_0_gram119_run0 :=
  box27031_0_gram119_run0_eq

def box27031_0_gram119 : Tree 12 := .close 4 0x43a0a470a3707340
private theorem box27031_0_gram119_checked : box27031_0_gram119.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram118_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram119_run (by decide +kernel)

private def box27031_0_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram118_right.bind (run row27031Orientation.signs 5 0xa074a431a37073407320))).map Grid.toRows)
private def box27031_0_gram120_run0 : Option (Grid 12) := box27031_0_gram120_run0Rows.map Grid.ofRows
private theorem box27031_0_gram120_run0_eq : (box27031_0_gram118_right.bind (run row27031Orientation.signs 5 0xa074a431a37073407320)) = box27031_0_gram120_run0 := by decide +kernel

private theorem box27031_0_gram120_run : box27031_0_gram118_right.bind (run row27031Orientation.signs 5 0xa074a431a37073407320) = box27031_0_gram120_run0 :=
  box27031_0_gram120_run0_eq

def box27031_0_gram120 : Tree 12 := .close 5 0xa074a431a37073407320
private theorem box27031_0_gram120_checked : box27031_0_gram120.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram118_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram120_run (by decide +kernel)

def box27031_0_gram118 : Tree 12 := .split 3 0xa130a320a410 0 7 (180338888924004) box27031_0_gram119 box27031_0_gram120
private theorem box27031_0_gram118_checked : box27031_0_gram118.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram117_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram118_run box27031_0_gram118_left_eq box27031_0_gram118_right_eq box27031_0_gram119_checked box27031_0_gram120_checked

private def box27031_0_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram117_right.bind (run row27031Orientation.signs 3 0x4231423032a0))).map Grid.toRows)
private def box27031_0_gram121_run0 : Option (Grid 12) := box27031_0_gram121_run0Rows.map Grid.ofRows
private theorem box27031_0_gram121_run0_eq : (box27031_0_gram117_right.bind (run row27031Orientation.signs 3 0x4231423032a0)) = box27031_0_gram121_run0 := by decide +kernel

private theorem box27031_0_gram121_run : box27031_0_gram117_right.bind (run row27031Orientation.signs 3 0x4231423032a0) = box27031_0_gram121_run0 :=
  box27031_0_gram121_run0_eq

private def box27031_0_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram121_run0 0 0 0 7 (180338888924004) false).map Grid.toRows)
private def box27031_0_gram121_left : Option (Grid 12) := box27031_0_gram121_leftRows.map Grid.ofRows
private theorem box27031_0_gram121_left_eq : splitChild? row27031Orientation.signs box27031_0_gram121_run0 0 0 0 7 (180338888924004) false = box27031_0_gram121_left := by decide +kernel

private def box27031_0_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram121_run0 0 0 0 7 (180338888924004) true).map Grid.toRows)
private def box27031_0_gram121_right : Option (Grid 12) := box27031_0_gram121_rightRows.map Grid.ofRows
private theorem box27031_0_gram121_right_eq : splitChild? row27031Orientation.signs box27031_0_gram121_run0 0 0 0 7 (180338888924004) true = box27031_0_gram121_right := by decide +kernel

private def box27031_0_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram121_left.bind (run row27031Orientation.signs 4 0x7420429792744270))).map Grid.toRows)
private def box27031_0_gram122_run0 : Option (Grid 12) := box27031_0_gram122_run0Rows.map Grid.ofRows
private theorem box27031_0_gram122_run0_eq : (box27031_0_gram121_left.bind (run row27031Orientation.signs 4 0x7420429792744270)) = box27031_0_gram122_run0 := by decide +kernel

private theorem box27031_0_gram122_run : box27031_0_gram121_left.bind (run row27031Orientation.signs 4 0x7420429792744270) = box27031_0_gram122_run0 :=
  box27031_0_gram122_run0_eq

def box27031_0_gram122 : Tree 12 := .close 4 0x7420429792744270
private theorem box27031_0_gram122_checked : box27031_0_gram122.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram121_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram122_run (by decide +kernel)

private def box27031_0_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram121_right.bind (run row27031Orientation.signs 15 0x429792a142a0a470a430a13021309174a370a27032707340714071307320))).map Grid.toRows)
private def box27031_0_gram123_run0 : Option (Grid 12) := box27031_0_gram123_run0Rows.map Grid.ofRows
private theorem box27031_0_gram123_run0_eq : (box27031_0_gram121_right.bind (run row27031Orientation.signs 15 0x429792a142a0a470a430a13021309174a370a27032707340714071307320)) = box27031_0_gram123_run0 := by decide +kernel

private theorem box27031_0_gram123_run : box27031_0_gram121_right.bind (run row27031Orientation.signs 15 0x429792a142a0a470a430a13021309174a370a27032707340714071307320) = box27031_0_gram123_run0 :=
  box27031_0_gram123_run0_eq

def box27031_0_gram123 : Tree 12 := .close 15 0x429792a142a0a470a430a13021309174a370a27032707340714071307320
private theorem box27031_0_gram123_checked : box27031_0_gram123.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram121_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram123_run (by decide +kernel)

def box27031_0_gram121 : Tree 12 := .split 3 0x4231423032a0 0 7 (180338888924004) box27031_0_gram122 box27031_0_gram123
private theorem box27031_0_gram121_checked : box27031_0_gram121.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram117_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram121_run box27031_0_gram121_left_eq box27031_0_gram121_right_eq box27031_0_gram122_checked box27031_0_gram123_checked

def box27031_0_gram117 : Tree 12 := .split 1 0x4297 0 10 (-132332135578760) box27031_0_gram118 box27031_0_gram121
private theorem box27031_0_gram117_checked : box27031_0_gram117.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram116_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram117_run box27031_0_gram117_left_eq box27031_0_gram117_right_eq box27031_0_gram118_checked box27031_0_gram121_checked

private def box27031_0_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram116_right.bind (run row27031Orientation.signs 8 0x423132a04270a3403240214042a7a470))).map Grid.toRows)
private def box27031_0_gram124_run0 : Option (Grid 12) := box27031_0_gram124_run0Rows.map Grid.ofRows
private theorem box27031_0_gram124_run0_eq : (box27031_0_gram116_right.bind (run row27031Orientation.signs 8 0x423132a04270a3403240214042a7a470)) = box27031_0_gram124_run0 := by decide +kernel

private theorem box27031_0_gram124_run : box27031_0_gram116_right.bind (run row27031Orientation.signs 8 0x423132a04270a3403240214042a7a470) = box27031_0_gram124_run0 :=
  box27031_0_gram124_run0_eq

def box27031_0_gram124 : Tree 12 := .close 8 0x423132a04270a3403240214042a7a470
private theorem box27031_0_gram124_checked : box27031_0_gram124.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram116_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram124_run (by decide +kernel)

def box27031_0_gram116 : Tree 12 := .split 5 0x423032a0a320a2707320 4 7 (-61246738316794) box27031_0_gram117 box27031_0_gram124
private theorem box27031_0_gram116_checked : box27031_0_gram116.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram110_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram116_run box27031_0_gram116_left_eq box27031_0_gram116_right_eq box27031_0_gram117_checked box27031_0_gram124_checked

def box27031_0_gram110 : Tree 12 := .split 1 0xa410 0 7 (156520458802562) box27031_0_gram111 box27031_0_gram116
private theorem box27031_0_gram110_checked : box27031_0_gram110.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram104_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram110_run box27031_0_gram110_left_eq box27031_0_gram110_right_eq box27031_0_gram111_checked box27031_0_gram116_checked

def box27031_0_gram104 : Tree 12 := .split 0 0x0 0 10 (-156273863400989) box27031_0_gram105 box27031_0_gram110
private theorem box27031_0_gram104_checked : box27031_0_gram104.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram66_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram104_run box27031_0_gram104_left_eq box27031_0_gram104_right_eq box27031_0_gram105_checked box27031_0_gram110_checked

def box27031_0_gram66 : Tree 12 := .split 1 0x7320 4 7 (-108883598559678) box27031_0_gram67 box27031_0_gram104
theorem box27031_0_gram66_checked : box27031_0_gram66.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram66_run box27031_0_gram66_left_eq box27031_0_gram66_right_eq box27031_0_gram67_checked box27031_0_gram104_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
