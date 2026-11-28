module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

/-! # Gram checks for row 27686 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_28_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram35_right.bind (run row27686Orientation.signs 2 0x71307031))).map Grid.toRows)
private def box27686_28_gram67_run0 : Option (Grid 12) := box27686_28_gram67_run0Rows.map Grid.ofRows
private theorem box27686_28_gram67_run0_eq : (box27686_28_gram35_right.bind (run row27686Orientation.signs 2 0x71307031)) = box27686_28_gram67_run0 := by decide +kernel

private theorem box27686_28_gram67_run : box27686_28_gram35_right.bind (run row27686Orientation.signs 2 0x71307031) = box27686_28_gram67_run0 :=
  box27686_28_gram67_run0_eq

private def box27686_28_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram67_run0 0 0 1 10 (73869947641292) false).map Grid.toRows)
private def box27686_28_gram67_left : Option (Grid 12) := box27686_28_gram67_leftRows.map Grid.ofRows
private theorem box27686_28_gram67_left_eq : splitChild? row27686Orientation.signs box27686_28_gram67_run0 0 0 1 10 (73869947641292) false = box27686_28_gram67_left := by decide +kernel

private def box27686_28_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram67_run0 0 0 1 10 (73869947641292) true).map Grid.toRows)
private def box27686_28_gram67_right : Option (Grid 12) := box27686_28_gram67_rightRows.map Grid.ofRows
private theorem box27686_28_gram67_right_eq : splitChild? row27686Orientation.signs box27686_28_gram67_run0 0 0 1 10 (73869947641292) true = box27686_28_gram67_right := by decide +kernel

private theorem box27686_28_gram68_run : box27686_28_gram67_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram67_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram67_left

private def box27686_28_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram67_left 0 0 1 7 (-160095395963729) false).map Grid.toRows)
private def box27686_28_gram68_left : Option (Grid 12) := box27686_28_gram68_leftRows.map Grid.ofRows
private theorem box27686_28_gram68_left_eq : splitChild? row27686Orientation.signs box27686_28_gram67_left 0 0 1 7 (-160095395963729) false = box27686_28_gram68_left := by decide +kernel

private def box27686_28_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram67_left 0 0 1 7 (-160095395963729) true).map Grid.toRows)
private def box27686_28_gram68_right : Option (Grid 12) := box27686_28_gram68_rightRows.map Grid.ofRows
private theorem box27686_28_gram68_right_eq : splitChild? row27686Orientation.signs box27686_28_gram67_left 0 0 1 7 (-160095395963729) true = box27686_28_gram68_right := by decide +kernel

private def box27686_28_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram68_left.bind (run row27686Orientation.signs 2 0x517275a1))).map Grid.toRows)
private def box27686_28_gram69_run0 : Option (Grid 12) := box27686_28_gram69_run0Rows.map Grid.ofRows
private theorem box27686_28_gram69_run0_eq : (box27686_28_gram68_left.bind (run row27686Orientation.signs 2 0x517275a1)) = box27686_28_gram69_run0 := by decide +kernel

private theorem box27686_28_gram69_run : box27686_28_gram68_left.bind (run row27686Orientation.signs 2 0x517275a1) = box27686_28_gram69_run0 :=
  box27686_28_gram69_run0_eq

def box27686_28_gram69 : Tree 12 := .close 2 0x517275a1
private theorem box27686_28_gram69_checked : box27686_28_gram69.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram68_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram69_run (by decide +kernel)

private theorem box27686_28_gram70_run : box27686_28_gram68_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram68_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram68_right

private def box27686_28_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram68_right 0 0 3 7 (-2567969841817) false).map Grid.toRows)
private def box27686_28_gram70_left : Option (Grid 12) := box27686_28_gram70_leftRows.map Grid.ofRows
private theorem box27686_28_gram70_left_eq : splitChild? row27686Orientation.signs box27686_28_gram68_right 0 0 3 7 (-2567969841817) false = box27686_28_gram70_left := by decide +kernel

private def box27686_28_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram68_right 0 0 3 7 (-2567969841817) true).map Grid.toRows)
private def box27686_28_gram70_right : Option (Grid 12) := box27686_28_gram70_rightRows.map Grid.ofRows
private theorem box27686_28_gram70_right_eq : splitChild? row27686Orientation.signs box27686_28_gram68_right 0 0 3 7 (-2567969841817) true = box27686_28_gram70_right := by decide +kernel

private theorem box27686_28_gram71_run : box27686_28_gram70_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram70_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram70_left

private def box27686_28_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram70_left 0 0 1 10 (51324154950001) false).map Grid.toRows)
private def box27686_28_gram71_left : Option (Grid 12) := box27686_28_gram71_leftRows.map Grid.ofRows
private theorem box27686_28_gram71_left_eq : splitChild? row27686Orientation.signs box27686_28_gram70_left 0 0 1 10 (51324154950001) false = box27686_28_gram71_left := by decide +kernel

private def box27686_28_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram70_left 0 0 1 10 (51324154950001) true).map Grid.toRows)
private def box27686_28_gram71_right : Option (Grid 12) := box27686_28_gram71_rightRows.map Grid.ofRows
private theorem box27686_28_gram71_right_eq : splitChild? row27686Orientation.signs box27686_28_gram70_left 0 0 1 10 (51324154950001) true = box27686_28_gram71_right := by decide +kernel

private def box27686_28_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram71_left.bind (run row27686Orientation.signs 1 0x54a1))).map Grid.toRows)
private def box27686_28_gram72_run0 : Option (Grid 12) := box27686_28_gram72_run0Rows.map Grid.ofRows
private theorem box27686_28_gram72_run0_eq : (box27686_28_gram71_left.bind (run row27686Orientation.signs 1 0x54a1)) = box27686_28_gram72_run0 := by decide +kernel

private theorem box27686_28_gram72_run : box27686_28_gram71_left.bind (run row27686Orientation.signs 1 0x54a1) = box27686_28_gram72_run0 :=
  box27686_28_gram72_run0_eq

private def box27686_28_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram72_run0 0 0 1 7 (-139528464493802) false).map Grid.toRows)
private def box27686_28_gram72_left : Option (Grid 12) := box27686_28_gram72_leftRows.map Grid.ofRows
private theorem box27686_28_gram72_left_eq : splitChild? row27686Orientation.signs box27686_28_gram72_run0 0 0 1 7 (-139528464493802) false = box27686_28_gram72_left := by decide +kernel

private def box27686_28_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram72_run0 0 0 1 7 (-139528464493802) true).map Grid.toRows)
private def box27686_28_gram72_right : Option (Grid 12) := box27686_28_gram72_rightRows.map Grid.ofRows
private theorem box27686_28_gram72_right_eq : splitChild? row27686Orientation.signs box27686_28_gram72_run0 0 0 1 7 (-139528464493802) true = box27686_28_gram72_right := by decide +kernel

private def box27686_28_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram72_left.bind (run row27686Orientation.signs 2 0x705275a1))).map Grid.toRows)
private def box27686_28_gram73_run0 : Option (Grid 12) := box27686_28_gram73_run0Rows.map Grid.ofRows
private theorem box27686_28_gram73_run0_eq : (box27686_28_gram72_left.bind (run row27686Orientation.signs 2 0x705275a1)) = box27686_28_gram73_run0 := by decide +kernel

private theorem box27686_28_gram73_run : box27686_28_gram72_left.bind (run row27686Orientation.signs 2 0x705275a1) = box27686_28_gram73_run0 :=
  box27686_28_gram73_run0_eq

def box27686_28_gram73 : Tree 12 := .close 2 0x705275a1
private theorem box27686_28_gram73_checked : box27686_28_gram73.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram72_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram73_run (by decide +kernel)

private def box27686_28_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram72_right.bind (run row27686Orientation.signs 3 0x437575a15471))).map Grid.toRows)
private def box27686_28_gram74_run0 : Option (Grid 12) := box27686_28_gram74_run0Rows.map Grid.ofRows
private theorem box27686_28_gram74_run0_eq : (box27686_28_gram72_right.bind (run row27686Orientation.signs 3 0x437575a15471)) = box27686_28_gram74_run0 := by decide +kernel

private theorem box27686_28_gram74_run : box27686_28_gram72_right.bind (run row27686Orientation.signs 3 0x437575a15471) = box27686_28_gram74_run0 :=
  box27686_28_gram74_run0_eq

private def box27686_28_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram74_run0 0 0 3 7 (-14329785043531) false).map Grid.toRows)
private def box27686_28_gram74_left : Option (Grid 12) := box27686_28_gram74_leftRows.map Grid.ofRows
private theorem box27686_28_gram74_left_eq : splitChild? row27686Orientation.signs box27686_28_gram74_run0 0 0 3 7 (-14329785043531) false = box27686_28_gram74_left := by decide +kernel

private def box27686_28_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram74_run0 0 0 3 7 (-14329785043531) true).map Grid.toRows)
private def box27686_28_gram74_right : Option (Grid 12) := box27686_28_gram74_rightRows.map Grid.ofRows
private theorem box27686_28_gram74_right_eq : splitChild? row27686Orientation.signs box27686_28_gram74_run0 0 0 3 7 (-14329785043531) true = box27686_28_gram74_right := by decide +kernel

private def box27686_28_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram74_left.bind (run row27686Orientation.signs 12 0x90839873807387a1974087a39741a3419143a37143717031))).map Grid.toRows)
private def box27686_28_gram75_run0 : Option (Grid 12) := box27686_28_gram75_run0Rows.map Grid.ofRows
private theorem box27686_28_gram75_run0_eq : (box27686_28_gram74_left.bind (run row27686Orientation.signs 12 0x90839873807387a1974087a39741a3419143a37143717031)) = box27686_28_gram75_run0 := by decide +kernel

private theorem box27686_28_gram75_run : box27686_28_gram74_left.bind (run row27686Orientation.signs 12 0x90839873807387a1974087a39741a3419143a37143717031) = box27686_28_gram75_run0 :=
  box27686_28_gram75_run0_eq

def box27686_28_gram75 : Tree 12 := .close 12 0x90839873807387a1974087a39741a3419143a37143717031
private theorem box27686_28_gram75_checked : box27686_28_gram75.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram74_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram75_run (by decide +kernel)

private def box27686_28_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram74_right.bind (run row27686Orientation.signs 13 0x987387a19871974087a39741a341403191739143a37143717031))).map Grid.toRows)
private def box27686_28_gram76_run0 : Option (Grid 12) := box27686_28_gram76_run0Rows.map Grid.ofRows
private theorem box27686_28_gram76_run0_eq : (box27686_28_gram74_right.bind (run row27686Orientation.signs 13 0x987387a19871974087a39741a341403191739143a37143717031)) = box27686_28_gram76_run0 := by decide +kernel

private theorem box27686_28_gram76_run : box27686_28_gram74_right.bind (run row27686Orientation.signs 13 0x987387a19871974087a39741a341403191739143a37143717031) = box27686_28_gram76_run0 :=
  box27686_28_gram76_run0_eq

def box27686_28_gram76 : Tree 12 := .close 13 0x987387a19871974087a39741a341403191739143a37143717031
private theorem box27686_28_gram76_checked : box27686_28_gram76.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram74_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram76_run (by decide +kernel)

def box27686_28_gram74 : Tree 12 := .split 3 0x437575a15471 3 7 (-14329785043531) box27686_28_gram75 box27686_28_gram76
private theorem box27686_28_gram74_checked : box27686_28_gram74.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram72_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram74_run box27686_28_gram74_left_eq box27686_28_gram74_right_eq box27686_28_gram75_checked box27686_28_gram76_checked

def box27686_28_gram72 : Tree 12 := .split 1 0x54a1 1 7 (-139528464493802) box27686_28_gram73 box27686_28_gram74
private theorem box27686_28_gram72_checked : box27686_28_gram72.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram71_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram72_run box27686_28_gram72_left_eq box27686_28_gram72_right_eq box27686_28_gram73_checked box27686_28_gram74_checked

private def box27686_28_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram71_right.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
private def box27686_28_gram77_run0 : Option (Grid 12) := box27686_28_gram77_run0Rows.map Grid.ofRows
private theorem box27686_28_gram77_run0_eq : (box27686_28_gram71_right.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_28_gram77_run0 := by decide +kernel

private theorem box27686_28_gram77_run : box27686_28_gram71_right.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_28_gram77_run0 :=
  box27686_28_gram77_run0_eq

private def box27686_28_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram77_run0 0 0 1 7 (-139528464493802) false).map Grid.toRows)
private def box27686_28_gram77_left : Option (Grid 12) := box27686_28_gram77_leftRows.map Grid.ofRows
private theorem box27686_28_gram77_left_eq : splitChild? row27686Orientation.signs box27686_28_gram77_run0 0 0 1 7 (-139528464493802) false = box27686_28_gram77_left := by decide +kernel

private def box27686_28_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram77_run0 0 0 1 7 (-139528464493802) true).map Grid.toRows)
private def box27686_28_gram77_right : Option (Grid 12) := box27686_28_gram77_rightRows.map Grid.ofRows
private theorem box27686_28_gram77_right_eq : splitChild? row27686Orientation.signs box27686_28_gram77_run0 0 0 1 7 (-139528464493802) true = box27686_28_gram77_right := by decide +kernel

private def box27686_28_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram77_left.bind (run row27686Orientation.signs 14 0x987387a1987087a380a3a0739073a341a04143709740a47197417031))).map Grid.toRows)
private def box27686_28_gram78_run0 : Option (Grid 12) := box27686_28_gram78_run0Rows.map Grid.ofRows
private theorem box27686_28_gram78_run0_eq : (box27686_28_gram77_left.bind (run row27686Orientation.signs 14 0x987387a1987087a380a3a0739073a341a04143709740a47197417031)) = box27686_28_gram78_run0 := by decide +kernel

private theorem box27686_28_gram78_run : box27686_28_gram77_left.bind (run row27686Orientation.signs 14 0x987387a1987087a380a3a0739073a341a04143709740a47197417031) = box27686_28_gram78_run0 :=
  box27686_28_gram78_run0_eq

def box27686_28_gram78 : Tree 12 := .close 14 0x987387a1987087a380a3a0739073a341a04143709740a47197417031
private theorem box27686_28_gram78_checked : box27686_28_gram78.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram77_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram78_run (by decide +kernel)

private def box27686_28_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram77_right.bind (run row27686Orientation.signs 15 0x817484939840981084a78493807387a187a3a34191434371437575a1a471))).map Grid.toRows)
private def box27686_28_gram79_run0 : Option (Grid 12) := box27686_28_gram79_run0Rows.map Grid.ofRows
private theorem box27686_28_gram79_run0_eq : (box27686_28_gram77_right.bind (run row27686Orientation.signs 15 0x817484939840981084a78493807387a187a3a34191434371437575a1a471)) = box27686_28_gram79_run0 := by decide +kernel

private theorem box27686_28_gram79_run : box27686_28_gram77_right.bind (run row27686Orientation.signs 15 0x817484939840981084a78493807387a187a3a34191434371437575a1a471) = box27686_28_gram79_run0 :=
  box27686_28_gram79_run0_eq

def box27686_28_gram79 : Tree 12 := .close 15 0x817484939840981084a78493807387a187a3a34191434371437575a1a471
private theorem box27686_28_gram79_checked : box27686_28_gram79.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram77_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram79_run (by decide +kernel)

def box27686_28_gram77 : Tree 12 := .split 3 0x435154a1a471 1 7 (-139528464493802) box27686_28_gram78 box27686_28_gram79
private theorem box27686_28_gram77_checked : box27686_28_gram77.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram71_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram77_run box27686_28_gram77_left_eq box27686_28_gram77_right_eq box27686_28_gram78_checked box27686_28_gram79_checked

def box27686_28_gram71 : Tree 12 := .split 0 0x0 1 10 (51324154950001) box27686_28_gram72 box27686_28_gram77
private theorem box27686_28_gram71_checked : box27686_28_gram71.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram70_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram71_run box27686_28_gram71_left_eq box27686_28_gram71_right_eq box27686_28_gram72_checked box27686_28_gram77_checked

private def box27686_28_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram70_right.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
private def box27686_28_gram80_run0 : Option (Grid 12) := box27686_28_gram80_run0Rows.map Grid.ofRows
private theorem box27686_28_gram80_run0_eq : (box27686_28_gram70_right.bind (run row27686Orientation.signs 1 0x9173)) = box27686_28_gram80_run0 := by decide +kernel

private theorem box27686_28_gram80_run : box27686_28_gram70_right.bind (run row27686Orientation.signs 1 0x9173) = box27686_28_gram80_run0 :=
  box27686_28_gram80_run0_eq

private def box27686_28_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram80_run0 0 0 1 10 (51324154950001) false).map Grid.toRows)
private def box27686_28_gram80_left : Option (Grid 12) := box27686_28_gram80_leftRows.map Grid.ofRows
private theorem box27686_28_gram80_left_eq : splitChild? row27686Orientation.signs box27686_28_gram80_run0 0 0 1 10 (51324154950001) false = box27686_28_gram80_left := by decide +kernel

private def box27686_28_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram80_run0 0 0 1 10 (51324154950001) true).map Grid.toRows)
private def box27686_28_gram80_right : Option (Grid 12) := box27686_28_gram80_rightRows.map Grid.ofRows
private theorem box27686_28_gram80_right_eq : splitChild? row27686Orientation.signs box27686_28_gram80_run0 0 0 1 10 (51324154950001) true = box27686_28_gram80_right := by decide +kernel

private def box27686_28_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram80_left.bind (run row27686Orientation.signs 10 0x21a77653a2516320321021a7a25121a775a154a1))).map Grid.toRows)
private def box27686_28_gram81_run0 : Option (Grid 12) := box27686_28_gram81_run0Rows.map Grid.ofRows
private theorem box27686_28_gram81_run0_eq : (box27686_28_gram80_left.bind (run row27686Orientation.signs 10 0x21a77653a2516320321021a7a25121a775a154a1)) = box27686_28_gram81_run0 := by decide +kernel

private theorem box27686_28_gram81_run : box27686_28_gram80_left.bind (run row27686Orientation.signs 10 0x21a77653a2516320321021a7a25121a775a154a1) = box27686_28_gram81_run0 :=
  box27686_28_gram81_run0_eq

private def box27686_28_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram81_run0 0 0 1 7 (-139528464493802) false).map Grid.toRows)
private def box27686_28_gram81_left : Option (Grid 12) := box27686_28_gram81_leftRows.map Grid.ofRows
private theorem box27686_28_gram81_left_eq : splitChild? row27686Orientation.signs box27686_28_gram81_run0 0 0 1 7 (-139528464493802) false = box27686_28_gram81_left := by decide +kernel

private def box27686_28_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram81_run0 0 0 1 7 (-139528464493802) true).map Grid.toRows)
private def box27686_28_gram81_right : Option (Grid 12) := box27686_28_gram81_rightRows.map Grid.ofRows
private theorem box27686_28_gram81_right_eq : splitChild? row27686Orientation.signs box27686_28_gram81_run0 0 0 1 7 (-139528464493802) true = box27686_28_gram81_right := by decide +kernel

private def box27686_28_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram81_left.bind (run row27686Orientation.signs 2 0x705275a1))).map Grid.toRows)
private def box27686_28_gram82_run0 : Option (Grid 12) := box27686_28_gram82_run0Rows.map Grid.ofRows
private theorem box27686_28_gram82_run0_eq : (box27686_28_gram81_left.bind (run row27686Orientation.signs 2 0x705275a1)) = box27686_28_gram82_run0 := by decide +kernel

private theorem box27686_28_gram82_run : box27686_28_gram81_left.bind (run row27686Orientation.signs 2 0x705275a1) = box27686_28_gram82_run0 :=
  box27686_28_gram82_run0_eq

def box27686_28_gram82 : Tree 12 := .close 2 0x705275a1
private theorem box27686_28_gram82_checked : box27686_28_gram82.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram81_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram82_run (by decide +kernel)

private def box27686_28_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram81_right.bind (run row27686Orientation.signs 24 0x87418490984084a78493807387a187a3a34143714375756363706320321021a763757653607275a1a4715471a2517031))).map Grid.toRows)
private def box27686_28_gram83_run0 : Option (Grid 12) := box27686_28_gram83_run0Rows.map Grid.ofRows
private theorem box27686_28_gram83_run0_eq : (box27686_28_gram81_right.bind (run row27686Orientation.signs 24 0x87418490984084a78493807387a187a3a34143714375756363706320321021a763757653607275a1a4715471a2517031)) = box27686_28_gram83_run0 := by decide +kernel

private theorem box27686_28_gram83_run : box27686_28_gram81_right.bind (run row27686Orientation.signs 24 0x87418490984084a78493807387a187a3a34143714375756363706320321021a763757653607275a1a4715471a2517031) = box27686_28_gram83_run0 :=
  box27686_28_gram83_run0_eq

def box27686_28_gram83 : Tree 12 := .close 24 0x87418490984084a78493807387a187a3a34143714375756363706320321021a763757653607275a1a4715471a2517031
private theorem box27686_28_gram83_checked : box27686_28_gram83.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram81_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram83_run (by decide +kernel)

def box27686_28_gram81 : Tree 12 := .split 10 0x21a77653a2516320321021a7a25121a775a154a1 1 7 (-139528464493802) box27686_28_gram82 box27686_28_gram83
private theorem box27686_28_gram81_checked : box27686_28_gram81.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram80_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram81_run box27686_28_gram81_left_eq box27686_28_gram81_right_eq box27686_28_gram82_checked box27686_28_gram83_checked

private theorem box27686_28_gram84_run : box27686_28_gram80_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram80_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram80_right

private def box27686_28_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram80_right 0 0 1 7 (-139528464493802) false).map Grid.toRows)
private def box27686_28_gram84_left : Option (Grid 12) := box27686_28_gram84_leftRows.map Grid.ofRows
private theorem box27686_28_gram84_left_eq : splitChild? row27686Orientation.signs box27686_28_gram80_right 0 0 1 7 (-139528464493802) false = box27686_28_gram84_left := by decide +kernel

private def box27686_28_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram80_right 0 0 1 7 (-139528464493802) true).map Grid.toRows)
private def box27686_28_gram84_right : Option (Grid 12) := box27686_28_gram84_rightRows.map Grid.ofRows
private theorem box27686_28_gram84_right_eq : splitChild? row27686Orientation.signs box27686_28_gram80_right 0 0 1 7 (-139528464493802) true = box27686_28_gram84_right := by decide +kernel

private def box27686_28_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram84_left.bind (run row27686Orientation.signs 14 0x987387a19870974087a380a3a341a0414370a4714371a07197417031))).map Grid.toRows)
private def box27686_28_gram85_run0 : Option (Grid 12) := box27686_28_gram85_run0Rows.map Grid.ofRows
private theorem box27686_28_gram85_run0_eq : (box27686_28_gram84_left.bind (run row27686Orientation.signs 14 0x987387a19870974087a380a3a341a0414370a4714371a07197417031)) = box27686_28_gram85_run0 := by decide +kernel

private theorem box27686_28_gram85_run : box27686_28_gram84_left.bind (run row27686Orientation.signs 14 0x987387a19870974087a380a3a341a0414370a4714371a07197417031) = box27686_28_gram85_run0 :=
  box27686_28_gram85_run0_eq

def box27686_28_gram85 : Tree 12 := .close 14 0x987387a19870974087a380a3a341a0414370a4714371a07197417031
private theorem box27686_28_gram85_checked : box27686_28_gram85.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram84_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram85_run (by decide +kernel)

private def box27686_28_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram84_right.bind (run row27686Orientation.signs 5 0x435154a1a47197417031))).map Grid.toRows)
private def box27686_28_gram86_run0 : Option (Grid 12) := box27686_28_gram86_run0Rows.map Grid.ofRows
private theorem box27686_28_gram86_run0_eq : (box27686_28_gram84_right.bind (run row27686Orientation.signs 5 0x435154a1a47197417031)) = box27686_28_gram86_run0 := by decide +kernel

private theorem box27686_28_gram86_run : box27686_28_gram84_right.bind (run row27686Orientation.signs 5 0x435154a1a47197417031) = box27686_28_gram86_run0 :=
  box27686_28_gram86_run0_eq

private def box27686_28_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram86_run0 0 0 3 7 (9193845359897) false).map Grid.toRows)
private def box27686_28_gram86_left : Option (Grid 12) := box27686_28_gram86_leftRows.map Grid.ofRows
private theorem box27686_28_gram86_left_eq : splitChild? row27686Orientation.signs box27686_28_gram86_run0 0 0 3 7 (9193845359897) false = box27686_28_gram86_left := by decide +kernel

private def box27686_28_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram86_run0 0 0 3 7 (9193845359897) true).map Grid.toRows)
private def box27686_28_gram86_right : Option (Grid 12) := box27686_28_gram86_rightRows.map Grid.ofRows
private theorem box27686_28_gram86_right_eq : splitChild? row27686Orientation.signs box27686_28_gram86_run0 0 0 3 7 (9193845359897) true = box27686_28_gram86_right := by decide +kernel

private def box27686_28_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram86_left.bind (run row27686Orientation.signs 11 0x987387a19871974087a391739073a341974043717031))).map Grid.toRows)
private def box27686_28_gram87_run0 : Option (Grid 12) := box27686_28_gram87_run0Rows.map Grid.ofRows
private theorem box27686_28_gram87_run0_eq : (box27686_28_gram86_left.bind (run row27686Orientation.signs 11 0x987387a19871974087a391739073a341974043717031)) = box27686_28_gram87_run0 := by decide +kernel

private theorem box27686_28_gram87_run : box27686_28_gram86_left.bind (run row27686Orientation.signs 11 0x987387a19871974087a391739073a341974043717031) = box27686_28_gram87_run0 :=
  box27686_28_gram87_run0_eq

def box27686_28_gram87 : Tree 12 := .close 11 0x987387a19871974087a391739073a341974043717031
private theorem box27686_28_gram87_checked : box27686_28_gram87.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram86_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram87_run (by decide +kernel)

private def box27686_28_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram86_right.bind (run row27686Orientation.signs 15 0x87418490987084709740807387a1403184a787a38493a3714371a3414370))).map Grid.toRows)
private def box27686_28_gram88_run0 : Option (Grid 12) := box27686_28_gram88_run0Rows.map Grid.ofRows
private theorem box27686_28_gram88_run0_eq : (box27686_28_gram86_right.bind (run row27686Orientation.signs 15 0x87418490987084709740807387a1403184a787a38493a3714371a3414370)) = box27686_28_gram88_run0 := by decide +kernel

private theorem box27686_28_gram88_run : box27686_28_gram86_right.bind (run row27686Orientation.signs 15 0x87418490987084709740807387a1403184a787a38493a3714371a3414370) = box27686_28_gram88_run0 :=
  box27686_28_gram88_run0_eq

def box27686_28_gram88 : Tree 12 := .close 15 0x87418490987084709740807387a1403184a787a38493a3714371a3414370
private theorem box27686_28_gram88_checked : box27686_28_gram88.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram86_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram88_run (by decide +kernel)

def box27686_28_gram86 : Tree 12 := .split 5 0x435154a1a47197417031 3 7 (9193845359897) box27686_28_gram87 box27686_28_gram88
private theorem box27686_28_gram86_checked : box27686_28_gram86.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram84_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram86_run box27686_28_gram86_left_eq box27686_28_gram86_right_eq box27686_28_gram87_checked box27686_28_gram88_checked

def box27686_28_gram84 : Tree 12 := .split 0 0x0 1 7 (-139528464493802) box27686_28_gram85 box27686_28_gram86
private theorem box27686_28_gram84_checked : box27686_28_gram84.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram80_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram84_run box27686_28_gram84_left_eq box27686_28_gram84_right_eq box27686_28_gram85_checked box27686_28_gram86_checked

def box27686_28_gram80 : Tree 12 := .split 1 0x9173 1 10 (51324154950001) box27686_28_gram81 box27686_28_gram84
private theorem box27686_28_gram80_checked : box27686_28_gram80.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram70_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram80_run box27686_28_gram80_left_eq box27686_28_gram80_right_eq box27686_28_gram81_checked box27686_28_gram84_checked

def box27686_28_gram70 : Tree 12 := .split 0 0x0 3 7 (-2567969841817) box27686_28_gram71 box27686_28_gram80
private theorem box27686_28_gram70_checked : box27686_28_gram70.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram68_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram70_run box27686_28_gram70_left_eq box27686_28_gram70_right_eq box27686_28_gram71_checked box27686_28_gram80_checked

def box27686_28_gram68 : Tree 12 := .split 0 0x0 1 7 (-160095395963729) box27686_28_gram69 box27686_28_gram70
private theorem box27686_28_gram68_checked : box27686_28_gram68.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram67_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram68_run box27686_28_gram68_left_eq box27686_28_gram68_right_eq box27686_28_gram69_checked box27686_28_gram70_checked

private theorem box27686_28_gram89_run : box27686_28_gram67_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram67_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram67_right

private def box27686_28_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram67_right 0 0 1 7 (-160095395963729) false).map Grid.toRows)
private def box27686_28_gram89_left : Option (Grid 12) := box27686_28_gram89_leftRows.map Grid.ofRows
private theorem box27686_28_gram89_left_eq : splitChild? row27686Orientation.signs box27686_28_gram67_right 0 0 1 7 (-160095395963729) false = box27686_28_gram89_left := by decide +kernel

private def box27686_28_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram67_right 0 0 1 7 (-160095395963729) true).map Grid.toRows)
private def box27686_28_gram89_right : Option (Grid 12) := box27686_28_gram89_rightRows.map Grid.ofRows
private theorem box27686_28_gram89_right_eq : splitChild? row27686Orientation.signs box27686_28_gram67_right 0 0 1 7 (-160095395963729) true = box27686_28_gram89_right := by decide +kernel

private def box27686_28_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram89_left.bind (run row27686Orientation.signs 27 0x73a88793a372a271a2519821732191709740713021303210927391739073732170219740923071302130321021a78271327197417031))).map Grid.toRows)
private def box27686_28_gram90_run0 : Option (Grid 12) := box27686_28_gram90_run0Rows.map Grid.ofRows
private theorem box27686_28_gram90_run0_eq : (box27686_28_gram89_left.bind (run row27686Orientation.signs 27 0x73a88793a372a271a2519821732191709740713021303210927391739073732170219740923071302130321021a78271327197417031)) = box27686_28_gram90_run0 := by decide +kernel

private theorem box27686_28_gram90_run : box27686_28_gram89_left.bind (run row27686Orientation.signs 27 0x73a88793a372a271a2519821732191709740713021303210927391739073732170219740923071302130321021a78271327197417031) = box27686_28_gram90_run0 :=
  box27686_28_gram90_run0_eq

def box27686_28_gram90 : Tree 12 := .close 27 0x73a88793a372a271a2519821732191709740713021303210927391739073732170219740923071302130321021a78271327197417031
private theorem box27686_28_gram90_checked : box27686_28_gram90.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram89_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram90_run (by decide +kernel)

private def box27686_28_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram89_right.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_28_gram91_run0 : Option (Grid 12) := box27686_28_gram91_run0Rows.map Grid.ofRows
private theorem box27686_28_gram91_run0_eq : (box27686_28_gram89_right.bind (run row27686Orientation.signs 1 0xa471)) = box27686_28_gram91_run0 := by decide +kernel

private theorem box27686_28_gram91_run : box27686_28_gram89_right.bind (run row27686Orientation.signs 1 0xa471) = box27686_28_gram91_run0 :=
  box27686_28_gram91_run0_eq

private def box27686_28_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram91_run0 0 0 3 7 (-2567969841817) false).map Grid.toRows)
private def box27686_28_gram91_left : Option (Grid 12) := box27686_28_gram91_leftRows.map Grid.ofRows
private theorem box27686_28_gram91_left_eq : splitChild? row27686Orientation.signs box27686_28_gram91_run0 0 0 3 7 (-2567969841817) false = box27686_28_gram91_left := by decide +kernel

private def box27686_28_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram91_run0 0 0 3 7 (-2567969841817) true).map Grid.toRows)
private def box27686_28_gram91_right : Option (Grid 12) := box27686_28_gram91_rightRows.map Grid.ofRows
private theorem box27686_28_gram91_right_eq : splitChild? row27686Orientation.signs box27686_28_gram91_run0 0 0 3 7 (-2567969841817) true = box27686_28_gram91_right := by decide +kernel

private theorem box27686_28_gram92_run : box27686_28_gram91_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram91_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram91_left

private def box27686_28_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram91_left 0 0 1 10 (96415740332583) false).map Grid.toRows)
private def box27686_28_gram92_left : Option (Grid 12) := box27686_28_gram92_leftRows.map Grid.ofRows
private theorem box27686_28_gram92_left_eq : splitChild? row27686Orientation.signs box27686_28_gram91_left 0 0 1 10 (96415740332583) false = box27686_28_gram92_left := by decide +kernel

private def box27686_28_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram91_left 0 0 1 10 (96415740332583) true).map Grid.toRows)
private def box27686_28_gram92_right : Option (Grid 12) := box27686_28_gram92_rightRows.map Grid.ofRows
private theorem box27686_28_gram92_right_eq : splitChild? row27686Orientation.signs box27686_28_gram91_left 0 0 1 10 (96415740332583) true = box27686_28_gram92_right := by decide +kernel

private def box27686_28_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram92_left.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
private def box27686_28_gram93_run0 : Option (Grid 12) := box27686_28_gram93_run0Rows.map Grid.ofRows
private theorem box27686_28_gram93_run0_eq : (box27686_28_gram92_left.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_28_gram93_run0 := by decide +kernel

private theorem box27686_28_gram93_run : box27686_28_gram92_left.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_28_gram93_run0 :=
  box27686_28_gram93_run0_eq

private def box27686_28_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram93_run0 0 0 1 7 (-139528464493802) false).map Grid.toRows)
private def box27686_28_gram93_left : Option (Grid 12) := box27686_28_gram93_leftRows.map Grid.ofRows
private theorem box27686_28_gram93_left_eq : splitChild? row27686Orientation.signs box27686_28_gram93_run0 0 0 1 7 (-139528464493802) false = box27686_28_gram93_left := by decide +kernel

private def box27686_28_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram93_run0 0 0 1 7 (-139528464493802) true).map Grid.toRows)
private def box27686_28_gram93_right : Option (Grid 12) := box27686_28_gram93_rightRows.map Grid.ofRows
private theorem box27686_28_gram93_right_eq : splitChild? row27686Orientation.signs box27686_28_gram93_run0 0 0 1 7 (-139528464493802) true = box27686_28_gram93_right := by decide +kernel

private def box27686_28_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram93_left.bind (run row27686Orientation.signs 14 0x73a887939870974087a380a3a073a341a0414031a471437197417031))).map Grid.toRows)
private def box27686_28_gram94_run0 : Option (Grid 12) := box27686_28_gram94_run0Rows.map Grid.ofRows
private theorem box27686_28_gram94_run0_eq : (box27686_28_gram93_left.bind (run row27686Orientation.signs 14 0x73a887939870974087a380a3a073a341a0414031a471437197417031)) = box27686_28_gram94_run0 := by decide +kernel

private theorem box27686_28_gram94_run : box27686_28_gram93_left.bind (run row27686Orientation.signs 14 0x73a887939870974087a380a3a073a341a0414031a471437197417031) = box27686_28_gram94_run0 :=
  box27686_28_gram94_run0_eq

def box27686_28_gram94 : Tree 12 := .close 14 0x73a887939870974087a380a3a073a341a0414031a471437197417031
private theorem box27686_28_gram94_checked : box27686_28_gram94.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram93_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram94_run (by decide +kernel)

private def box27686_28_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram93_right.bind (run row27686Orientation.signs 9 0x974087a39741a34140319143a47143717031))).map Grid.toRows)
private def box27686_28_gram95_run0 : Option (Grid 12) := box27686_28_gram95_run0Rows.map Grid.ofRows
private theorem box27686_28_gram95_run0_eq : (box27686_28_gram93_right.bind (run row27686Orientation.signs 9 0x974087a39741a34140319143a47143717031)) = box27686_28_gram95_run0 := by decide +kernel

private theorem box27686_28_gram95_run : box27686_28_gram93_right.bind (run row27686Orientation.signs 9 0x974087a39741a34140319143a47143717031) = box27686_28_gram95_run0 :=
  box27686_28_gram95_run0_eq

private def box27686_28_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram95_run0 0 0 3 7 (-14329785043531) false).map Grid.toRows)
private def box27686_28_gram95_left : Option (Grid 12) := box27686_28_gram95_leftRows.map Grid.ofRows
private theorem box27686_28_gram95_left_eq : splitChild? row27686Orientation.signs box27686_28_gram95_run0 0 0 3 7 (-14329785043531) false = box27686_28_gram95_left := by decide +kernel

private def box27686_28_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram95_run0 0 0 3 7 (-14329785043531) true).map Grid.toRows)
private def box27686_28_gram95_right : Option (Grid 12) := box27686_28_gram95_rightRows.map Grid.ofRows
private theorem box27686_28_gram95_right_eq : splitChild? row27686Orientation.signs box27686_28_gram95_run0 0 0 3 7 (-14329785043531) true = box27686_28_gram95_right := by decide +kernel

private def box27686_28_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram95_left.bind (run row27686Orientation.signs 14 0x987387a18190981091749783807387a198719740914087a391737031))).map Grid.toRows)
private def box27686_28_gram96_run0 : Option (Grid 12) := box27686_28_gram96_run0Rows.map Grid.ofRows
private theorem box27686_28_gram96_run0_eq : (box27686_28_gram95_left.bind (run row27686Orientation.signs 14 0x987387a18190981091749783807387a198719740914087a391737031)) = box27686_28_gram96_run0 := by decide +kernel

private theorem box27686_28_gram96_run : box27686_28_gram95_left.bind (run row27686Orientation.signs 14 0x987387a18190981091749783807387a198719740914087a391737031) = box27686_28_gram96_run0 :=
  box27686_28_gram96_run0_eq

def box27686_28_gram96 : Tree 12 := .close 14 0x987387a18190981091749783807387a198719740914087a391737031
private theorem box27686_28_gram96_checked : box27686_28_gram96.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram95_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram96_run (by decide +kernel)

private def box27686_28_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram95_right.bind (run row27686Orientation.signs 16 0xa481849081909810917497839073807387a19870974087a390738073a3717031))).map Grid.toRows)
private def box27686_28_gram97_run0 : Option (Grid 12) := box27686_28_gram97_run0Rows.map Grid.ofRows
private theorem box27686_28_gram97_run0_eq : (box27686_28_gram95_right.bind (run row27686Orientation.signs 16 0xa481849081909810917497839073807387a19870974087a390738073a3717031)) = box27686_28_gram97_run0 := by decide +kernel

private theorem box27686_28_gram97_run : box27686_28_gram95_right.bind (run row27686Orientation.signs 16 0xa481849081909810917497839073807387a19870974087a390738073a3717031) = box27686_28_gram97_run0 :=
  box27686_28_gram97_run0_eq

def box27686_28_gram97 : Tree 12 := .close 16 0xa481849081909810917497839073807387a19870974087a390738073a3717031
private theorem box27686_28_gram97_checked : box27686_28_gram97.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram95_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram97_run (by decide +kernel)

def box27686_28_gram95 : Tree 12 := .split 9 0x974087a39741a34140319143a47143717031 3 7 (-14329785043531) box27686_28_gram96 box27686_28_gram97
private theorem box27686_28_gram95_checked : box27686_28_gram95.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram93_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram95_run box27686_28_gram95_left_eq box27686_28_gram95_right_eq box27686_28_gram96_checked box27686_28_gram97_checked

def box27686_28_gram93 : Tree 12 := .split 3 0x435154a1a471 1 7 (-139528464493802) box27686_28_gram94 box27686_28_gram95
private theorem box27686_28_gram93_checked : box27686_28_gram93.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram92_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram93_run box27686_28_gram93_left_eq box27686_28_gram93_right_eq box27686_28_gram94_checked box27686_28_gram95_checked

private def box27686_28_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram92_right.bind (run row27686Orientation.signs 4 0x437575a154a1a941))).map Grid.toRows)
private def box27686_28_gram98_run0 : Option (Grid 12) := box27686_28_gram98_run0Rows.map Grid.ofRows
private theorem box27686_28_gram98_run0_eq : (box27686_28_gram92_right.bind (run row27686Orientation.signs 4 0x437575a154a1a941)) = box27686_28_gram98_run0 := by decide +kernel

private theorem box27686_28_gram98_run : box27686_28_gram92_right.bind (run row27686Orientation.signs 4 0x437575a154a1a941) = box27686_28_gram98_run0 :=
  box27686_28_gram98_run0_eq

private def box27686_28_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram98_run0 0 0 1 7 (-139528464493802) false).map Grid.toRows)
private def box27686_28_gram98_left : Option (Grid 12) := box27686_28_gram98_leftRows.map Grid.ofRows
private theorem box27686_28_gram98_left_eq : splitChild? row27686Orientation.signs box27686_28_gram98_run0 0 0 1 7 (-139528464493802) false = box27686_28_gram98_left := by decide +kernel

private def box27686_28_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram98_run0 0 0 1 7 (-139528464493802) true).map Grid.toRows)
private def box27686_28_gram98_right : Option (Grid 12) := box27686_28_gram98_rightRows.map Grid.ofRows
private theorem box27686_28_gram98_right_eq : splitChild? row27686Orientation.signs box27686_28_gram98_run0 0 0 1 7 (-139528464493802) true = box27686_28_gram98_right := by decide +kernel

private def box27686_28_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram98_left.bind (run row27686Orientation.signs 11 0xa051a341a041504140319740a4715471437197417031))).map Grid.toRows)
private def box27686_28_gram99_run0 : Option (Grid 12) := box27686_28_gram99_run0Rows.map Grid.ofRows
private theorem box27686_28_gram99_run0_eq : (box27686_28_gram98_left.bind (run row27686Orientation.signs 11 0xa051a341a041504140319740a4715471437197417031)) = box27686_28_gram99_run0 := by decide +kernel

private theorem box27686_28_gram99_run : box27686_28_gram98_left.bind (run row27686Orientation.signs 11 0xa051a341a041504140319740a4715471437197417031) = box27686_28_gram99_run0 :=
  box27686_28_gram99_run0_eq

private def box27686_28_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram99_run0 0 0 3 7 (-14329785043531) false).map Grid.toRows)
private def box27686_28_gram99_left : Option (Grid 12) := box27686_28_gram99_leftRows.map Grid.ofRows
private theorem box27686_28_gram99_left_eq : splitChild? row27686Orientation.signs box27686_28_gram99_run0 0 0 3 7 (-14329785043531) false = box27686_28_gram99_left := by decide +kernel

private def box27686_28_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram99_run0 0 0 3 7 (-14329785043531) true).map Grid.toRows)
private def box27686_28_gram99_right : Option (Grid 12) := box27686_28_gram99_rightRows.map Grid.ofRows
private theorem box27686_28_gram99_right_eq : splitChild? row27686Orientation.signs box27686_28_gram99_run0 0 0 3 7 (-14329785043531) true = box27686_28_gram99_right := by decide +kernel

private def box27686_28_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram99_left.bind (run row27686Orientation.signs 32 0x73a88793a341a490987073a887a38793a9838073a341a490987087a3a9838073a341a490987087a3a983a083a341a490a983809198709173907380738091a940974087a391739073a341a0414031974043717031))).map Grid.toRows)
private def box27686_28_gram100_run0 : Option (Grid 12) := box27686_28_gram100_run0Rows.map Grid.ofRows
private theorem box27686_28_gram100_run0_eq : (box27686_28_gram99_left.bind (run row27686Orientation.signs 32 0x73a88793a341a490987073a887a38793a9838073a341a490987087a3a9838073a341a490987087a3a983a083a341a490a983809198709173907380738091a940974087a391739073a341a0414031974043717031)) = box27686_28_gram100_run0 := by decide +kernel

private def box27686_28_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram100_run0.bind (run row27686Orientation.signs 10 0x73a88793a341a490987073a887a38793a9838073))).map Grid.toRows)
private def box27686_28_gram100_run32 : Option (Grid 12) := box27686_28_gram100_run32Rows.map Grid.ofRows
private theorem box27686_28_gram100_run32_eq : (box27686_28_gram100_run0.bind (run row27686Orientation.signs 10 0x73a88793a341a490987073a887a38793a9838073)) = box27686_28_gram100_run32 := by decide +kernel

private theorem box27686_28_gram100_run : box27686_28_gram99_left.bind (run row27686Orientation.signs 42 0x73a88793a341a490987073a887a38793a9838073a341a490987087a3a9838073a341a490987087a3a983a083a341a490a983809198709173907380738091a940974087a391739073a341a0414031974043717031) = box27686_28_gram100_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x73a88793a341a490987073a887a38793a9838073a341a490987087a3a9838073a341a490987087a3a983a083a341a490a983809198709173907380738091a940974087a391739073a341a0414031974043717031 box27686_28_gram100_run0_eq (box27686_28_gram100_run32_eq)

def box27686_28_gram100 : Tree 12 := .close 42 0x73a88793a341a490987073a887a38793a9838073a341a490987087a3a9838073a341a490987087a3a983a083a341a490a983809198709173907380738091a940974087a391739073a341a0414031974043717031
private theorem box27686_28_gram100_checked : box27686_28_gram100.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram99_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram100_run (by decide +kernel)

private def box27686_28_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram99_right.bind (run row27686Orientation.signs 15 0x73a88793a341a49098708793a9839870a94090738073974087a390737031))).map Grid.toRows)
private def box27686_28_gram101_run0 : Option (Grid 12) := box27686_28_gram101_run0Rows.map Grid.ofRows
private theorem box27686_28_gram101_run0_eq : (box27686_28_gram99_right.bind (run row27686Orientation.signs 15 0x73a88793a341a49098708793a9839870a94090738073974087a390737031)) = box27686_28_gram101_run0 := by decide +kernel

private theorem box27686_28_gram101_run : box27686_28_gram99_right.bind (run row27686Orientation.signs 15 0x73a88793a341a49098708793a9839870a94090738073974087a390737031) = box27686_28_gram101_run0 :=
  box27686_28_gram101_run0_eq

def box27686_28_gram101 : Tree 12 := .close 15 0x73a88793a341a49098708793a9839870a94090738073974087a390737031
private theorem box27686_28_gram101_checked : box27686_28_gram101.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram99_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram101_run (by decide +kernel)

def box27686_28_gram99 : Tree 12 := .split 11 0xa051a341a041504140319740a4715471437197417031 3 7 (-14329785043531) box27686_28_gram100 box27686_28_gram101
private theorem box27686_28_gram99_checked : box27686_28_gram99.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram98_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram99_run box27686_28_gram99_left_eq box27686_28_gram99_right_eq box27686_28_gram100_checked box27686_28_gram101_checked

private def box27686_28_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram98_right.bind (run row27686Orientation.signs 5 0x973140319143a4714371))).map Grid.toRows)
private def box27686_28_gram102_run0 : Option (Grid 12) := box27686_28_gram102_run0Rows.map Grid.ofRows
private theorem box27686_28_gram102_run0_eq : (box27686_28_gram98_right.bind (run row27686Orientation.signs 5 0x973140319143a4714371)) = box27686_28_gram102_run0 := by decide +kernel

private theorem box27686_28_gram102_run : box27686_28_gram98_right.bind (run row27686Orientation.signs 5 0x973140319143a4714371) = box27686_28_gram102_run0 :=
  box27686_28_gram102_run0_eq

private def box27686_28_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram102_run0 0 0 3 7 (-14329785043531) false).map Grid.toRows)
private def box27686_28_gram102_left : Option (Grid 12) := box27686_28_gram102_leftRows.map Grid.ofRows
private theorem box27686_28_gram102_left_eq : splitChild? row27686Orientation.signs box27686_28_gram102_run0 0 0 3 7 (-14329785043531) false = box27686_28_gram102_left := by decide +kernel

private def box27686_28_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram102_run0 0 0 3 7 (-14329785043531) true).map Grid.toRows)
private def box27686_28_gram102_right : Option (Grid 12) := box27686_28_gram102_rightRows.map Grid.ofRows
private theorem box27686_28_gram102_right_eq : splitChild? row27686Orientation.signs box27686_28_gram102_run0 0 0 3 7 (-14329785043531) true = box27686_28_gram102_right := by decide +kernel

private def box27686_28_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram102_left.bind (run row27686Orientation.signs 8 0x91739073809140319740914343717031))).map Grid.toRows)
private def box27686_28_gram103_run0 : Option (Grid 12) := box27686_28_gram103_run0Rows.map Grid.ofRows
private theorem box27686_28_gram103_run0_eq : (box27686_28_gram102_left.bind (run row27686Orientation.signs 8 0x91739073809140319740914343717031)) = box27686_28_gram103_run0 := by decide +kernel

private theorem box27686_28_gram103_run : box27686_28_gram102_left.bind (run row27686Orientation.signs 8 0x91739073809140319740914343717031) = box27686_28_gram103_run0 :=
  box27686_28_gram103_run0_eq

private def box27686_28_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram103_run0 0 0 1 10 (107688636678228) false).map Grid.toRows)
private def box27686_28_gram103_left : Option (Grid 12) := box27686_28_gram103_leftRows.map Grid.ofRows
private theorem box27686_28_gram103_left_eq : splitChild? row27686Orientation.signs box27686_28_gram103_run0 0 0 1 10 (107688636678228) false = box27686_28_gram103_left := by decide +kernel

private def box27686_28_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram103_run0 0 0 1 10 (107688636678228) true).map Grid.toRows)
private def box27686_28_gram103_right : Option (Grid 12) := box27686_28_gram103_rightRows.map Grid.ofRows
private theorem box27686_28_gram103_right_eq : splitChild? row27686Orientation.signs box27686_28_gram103_run0 0 0 1 10 (107688636678228) true = box27686_28_gram103_right := by decide +kernel

private def box27686_28_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram103_left.bind (run row27686Orientation.signs 13 0xa094a983987387a1a341a041987087a380a3a083a471a341a041))).map Grid.toRows)
private def box27686_28_gram104_run0 : Option (Grid 12) := box27686_28_gram104_run0Rows.map Grid.ofRows
private theorem box27686_28_gram104_run0_eq : (box27686_28_gram103_left.bind (run row27686Orientation.signs 13 0xa094a983987387a1a341a041987087a380a3a083a471a341a041)) = box27686_28_gram104_run0 := by decide +kernel

private theorem box27686_28_gram104_run : box27686_28_gram103_left.bind (run row27686Orientation.signs 13 0xa094a983987387a1a341a041987087a380a3a083a471a341a041) = box27686_28_gram104_run0 :=
  box27686_28_gram104_run0_eq

def box27686_28_gram104 : Tree 12 := .close 13 0xa094a983987387a1a341a041987087a380a3a083a471a341a041
private theorem box27686_28_gram104_checked : box27686_28_gram104.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram103_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram104_run (by decide +kernel)

private def box27686_28_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram103_right.bind (run row27686Orientation.signs 22 0x40a880a4a0948493a9839873807387a1a341a4909870a94087a380a3a9839871a341a04187a3a073a471a341))).map Grid.toRows)
private def box27686_28_gram105_run0 : Option (Grid 12) := box27686_28_gram105_run0Rows.map Grid.ofRows
private theorem box27686_28_gram105_run0_eq : (box27686_28_gram103_right.bind (run row27686Orientation.signs 22 0x40a880a4a0948493a9839873807387a1a341a4909870a94087a380a3a9839871a341a04187a3a073a471a341)) = box27686_28_gram105_run0 := by decide +kernel

private theorem box27686_28_gram105_run : box27686_28_gram103_right.bind (run row27686Orientation.signs 22 0x40a880a4a0948493a9839873807387a1a341a4909870a94087a380a3a9839871a341a04187a3a073a471a341) = box27686_28_gram105_run0 :=
  box27686_28_gram105_run0_eq

def box27686_28_gram105 : Tree 12 := .close 22 0x40a880a4a0948493a9839873807387a1a341a4909870a94087a380a3a9839871a341a04187a3a073a471a341
private theorem box27686_28_gram105_checked : box27686_28_gram105.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram103_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram105_run (by decide +kernel)

def box27686_28_gram103 : Tree 12 := .split 8 0x91739073809140319740914343717031 1 10 (107688636678228) box27686_28_gram104 box27686_28_gram105
private theorem box27686_28_gram103_checked : box27686_28_gram103.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram102_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram103_run box27686_28_gram103_left_eq box27686_28_gram103_right_eq box27686_28_gram104_checked box27686_28_gram105_checked

private def box27686_28_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram102_right.bind (run row27686Orientation.signs 3 0x907397407031))).map Grid.toRows)
private def box27686_28_gram106_run0 : Option (Grid 12) := box27686_28_gram106_run0Rows.map Grid.ofRows
private theorem box27686_28_gram106_run0_eq : (box27686_28_gram102_right.bind (run row27686Orientation.signs 3 0x907397407031)) = box27686_28_gram106_run0 := by decide +kernel

private theorem box27686_28_gram106_run : box27686_28_gram102_right.bind (run row27686Orientation.signs 3 0x907397407031) = box27686_28_gram106_run0 :=
  box27686_28_gram106_run0_eq

private def box27686_28_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram106_run0 0 0 1 10 (107688636678228) false).map Grid.toRows)
private def box27686_28_gram106_left : Option (Grid 12) := box27686_28_gram106_leftRows.map Grid.ofRows
private theorem box27686_28_gram106_left_eq : splitChild? row27686Orientation.signs box27686_28_gram106_run0 0 0 1 10 (107688636678228) false = box27686_28_gram106_left := by decide +kernel

private def box27686_28_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram106_run0 0 0 1 10 (107688636678228) true).map Grid.toRows)
private def box27686_28_gram106_right : Option (Grid 12) := box27686_28_gram106_rightRows.map Grid.ofRows
private theorem box27686_28_gram106_right_eq : splitChild? row27686Orientation.signs box27686_28_gram106_run0 0 0 1 10 (107688636678228) true = box27686_28_gram106_right := by decide +kernel

private def box27686_28_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram106_left.bind (run row27686Orientation.signs 17 0x308780a4a094709487938493a98397839873a073807387a19871a04187a3a471a341))).map Grid.toRows)
private def box27686_28_gram107_run0 : Option (Grid 12) := box27686_28_gram107_run0Rows.map Grid.ofRows
private theorem box27686_28_gram107_run0_eq : (box27686_28_gram106_left.bind (run row27686Orientation.signs 17 0x308780a4a094709487938493a98397839873a073807387a19871a04187a3a471a341)) = box27686_28_gram107_run0 := by decide +kernel

private theorem box27686_28_gram107_run : box27686_28_gram106_left.bind (run row27686Orientation.signs 17 0x308780a4a094709487938493a98397839873a073807387a19871a04187a3a471a341) = box27686_28_gram107_run0 :=
  box27686_28_gram107_run0_eq

def box27686_28_gram107 : Tree 12 := .close 17 0x308780a4a094709487938493a98397839873a073807387a19871a04187a3a471a341
private theorem box27686_28_gram107_checked : box27686_28_gram107.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram106_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram107_run (by decide +kernel)

private def box27686_28_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram106_right.bind (run row27686Orientation.signs 24 0x30a7a387a09487a38793a9839873a341a490984084a787938493a9839870a94087a380a3a051a341a041504154a1a471))).map Grid.toRows)
private def box27686_28_gram108_run0 : Option (Grid 12) := box27686_28_gram108_run0Rows.map Grid.ofRows
private theorem box27686_28_gram108_run0_eq : (box27686_28_gram106_right.bind (run row27686Orientation.signs 24 0x30a7a387a09487a38793a9839873a341a490984084a787938493a9839870a94087a380a3a051a341a041504154a1a471)) = box27686_28_gram108_run0 := by decide +kernel

private theorem box27686_28_gram108_run : box27686_28_gram106_right.bind (run row27686Orientation.signs 24 0x30a7a387a09487a38793a9839873a341a490984084a787938493a9839870a94087a380a3a051a341a041504154a1a471) = box27686_28_gram108_run0 :=
  box27686_28_gram108_run0_eq

def box27686_28_gram108 : Tree 12 := .close 24 0x30a7a387a09487a38793a9839873a341a490984084a787938493a9839870a94087a380a3a051a341a041504154a1a471
private theorem box27686_28_gram108_checked : box27686_28_gram108.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram106_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram108_run (by decide +kernel)

def box27686_28_gram106 : Tree 12 := .split 3 0x907397407031 1 10 (107688636678228) box27686_28_gram107 box27686_28_gram108
private theorem box27686_28_gram106_checked : box27686_28_gram106.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram102_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram106_run box27686_28_gram106_left_eq box27686_28_gram106_right_eq box27686_28_gram107_checked box27686_28_gram108_checked

def box27686_28_gram102 : Tree 12 := .split 5 0x973140319143a4714371 3 7 (-14329785043531) box27686_28_gram103 box27686_28_gram106
private theorem box27686_28_gram102_checked : box27686_28_gram102.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram98_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram102_run box27686_28_gram102_left_eq box27686_28_gram102_right_eq box27686_28_gram103_checked box27686_28_gram106_checked

def box27686_28_gram98 : Tree 12 := .split 4 0x437575a154a1a941 1 7 (-139528464493802) box27686_28_gram99 box27686_28_gram102
private theorem box27686_28_gram98_checked : box27686_28_gram98.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram92_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram98_run box27686_28_gram98_left_eq box27686_28_gram98_right_eq box27686_28_gram99_checked box27686_28_gram102_checked

def box27686_28_gram92 : Tree 12 := .split 0 0x0 1 10 (96415740332583) box27686_28_gram93 box27686_28_gram98
private theorem box27686_28_gram92_checked : box27686_28_gram92.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram91_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram92_run box27686_28_gram92_left_eq box27686_28_gram92_right_eq box27686_28_gram93_checked box27686_28_gram98_checked

private def box27686_28_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram91_right.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
private def box27686_28_gram109_run0 : Option (Grid 12) := box27686_28_gram109_run0Rows.map Grid.ofRows
private theorem box27686_28_gram109_run0_eq : (box27686_28_gram91_right.bind (run row27686Orientation.signs 1 0x9173)) = box27686_28_gram109_run0 := by decide +kernel

private theorem box27686_28_gram109_run : box27686_28_gram91_right.bind (run row27686Orientation.signs 1 0x9173) = box27686_28_gram109_run0 :=
  box27686_28_gram109_run0_eq

private def box27686_28_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram109_run0 0 0 1 10 (96415740332583) false).map Grid.toRows)
private def box27686_28_gram109_left : Option (Grid 12) := box27686_28_gram109_leftRows.map Grid.ofRows
private theorem box27686_28_gram109_left_eq : splitChild? row27686Orientation.signs box27686_28_gram109_run0 0 0 1 10 (96415740332583) false = box27686_28_gram109_left := by decide +kernel

private def box27686_28_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram109_run0 0 0 1 10 (96415740332583) true).map Grid.toRows)
private def box27686_28_gram109_right : Option (Grid 12) := box27686_28_gram109_rightRows.map Grid.ofRows
private theorem box27686_28_gram109_right_eq : splitChild? row27686Orientation.signs box27686_28_gram109_run0 0 0 1 10 (96415740332583) true = box27686_28_gram109_right := by decide +kernel

private def box27686_28_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram109_left.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
private def box27686_28_gram110_run0 : Option (Grid 12) := box27686_28_gram110_run0Rows.map Grid.ofRows
private theorem box27686_28_gram110_run0_eq : (box27686_28_gram109_left.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_28_gram110_run0 := by decide +kernel

private theorem box27686_28_gram110_run : box27686_28_gram109_left.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_28_gram110_run0 :=
  box27686_28_gram110_run0_eq

private def box27686_28_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram110_run0 0 0 1 7 (-139528464493802) false).map Grid.toRows)
private def box27686_28_gram110_left : Option (Grid 12) := box27686_28_gram110_leftRows.map Grid.ofRows
private theorem box27686_28_gram110_left_eq : splitChild? row27686Orientation.signs box27686_28_gram110_run0 0 0 1 7 (-139528464493802) false = box27686_28_gram110_left := by decide +kernel

private def box27686_28_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram110_run0 0 0 1 7 (-139528464493802) true).map Grid.toRows)
private def box27686_28_gram110_right : Option (Grid 12) := box27686_28_gram110_rightRows.map Grid.ofRows
private theorem box27686_28_gram110_right_eq : splitChild? row27686Orientation.signs box27686_28_gram110_run0 0 0 1 7 (-139528464493802) true = box27686_28_gram110_right := by decide +kernel

private def box27686_28_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram110_left.bind (run row27686Orientation.signs 20 0xa094a983a073a341987080734031974087a390734371a941a341403143709740a471437197417031))).map Grid.toRows)
private def box27686_28_gram111_run0 : Option (Grid 12) := box27686_28_gram111_run0Rows.map Grid.ofRows
private theorem box27686_28_gram111_run0_eq : (box27686_28_gram110_left.bind (run row27686Orientation.signs 20 0xa094a983a073a341987080734031974087a390734371a941a341403143709740a471437197417031)) = box27686_28_gram111_run0 := by decide +kernel

private theorem box27686_28_gram111_run : box27686_28_gram110_left.bind (run row27686Orientation.signs 20 0xa094a983a073a341987080734031974087a390734371a941a341403143709740a471437197417031) = box27686_28_gram111_run0 :=
  box27686_28_gram111_run0_eq

def box27686_28_gram111 : Tree 12 := .close 20 0xa094a983a073a341987080734031974087a390734371a941a341403143709740a471437197417031
private theorem box27686_28_gram111_checked : box27686_28_gram111.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram110_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram111_run (by decide +kernel)

private def box27686_28_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram110_right.bind (run row27686Orientation.signs 15 0x81748490987084a78493807387a1974087a3a3414031a471437197417031))).map Grid.toRows)
private def box27686_28_gram112_run0 : Option (Grid 12) := box27686_28_gram112_run0Rows.map Grid.ofRows
private theorem box27686_28_gram112_run0_eq : (box27686_28_gram110_right.bind (run row27686Orientation.signs 15 0x81748490987084a78493807387a1974087a3a3414031a471437197417031)) = box27686_28_gram112_run0 := by decide +kernel

private theorem box27686_28_gram112_run : box27686_28_gram110_right.bind (run row27686Orientation.signs 15 0x81748490987084a78493807387a1974087a3a3414031a471437197417031) = box27686_28_gram112_run0 :=
  box27686_28_gram112_run0_eq

def box27686_28_gram112 : Tree 12 := .close 15 0x81748490987084a78493807387a1974087a3a3414031a471437197417031
private theorem box27686_28_gram112_checked : box27686_28_gram112.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram110_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram112_run (by decide +kernel)

def box27686_28_gram110 : Tree 12 := .split 3 0x435154a1a471 1 7 (-139528464493802) box27686_28_gram111 box27686_28_gram112
private theorem box27686_28_gram110_checked : box27686_28_gram110.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram109_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram110_run box27686_28_gram110_left_eq box27686_28_gram110_right_eq box27686_28_gram111_checked box27686_28_gram112_checked

private def box27686_28_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram109_right.bind (run row27686Orientation.signs 3 0x435154a1a941))).map Grid.toRows)
private def box27686_28_gram113_run0 : Option (Grid 12) := box27686_28_gram113_run0Rows.map Grid.ofRows
private theorem box27686_28_gram113_run0_eq : (box27686_28_gram109_right.bind (run row27686Orientation.signs 3 0x435154a1a941)) = box27686_28_gram113_run0 := by decide +kernel

private theorem box27686_28_gram113_run : box27686_28_gram109_right.bind (run row27686Orientation.signs 3 0x435154a1a941) = box27686_28_gram113_run0 :=
  box27686_28_gram113_run0_eq

private def box27686_28_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram113_run0 0 0 1 7 (-139528464493802) false).map Grid.toRows)
private def box27686_28_gram113_left : Option (Grid 12) := box27686_28_gram113_leftRows.map Grid.ofRows
private theorem box27686_28_gram113_left_eq : splitChild? row27686Orientation.signs box27686_28_gram113_run0 0 0 1 7 (-139528464493802) false = box27686_28_gram113_left := by decide +kernel

private def box27686_28_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram113_run0 0 0 1 7 (-139528464493802) true).map Grid.toRows)
private def box27686_28_gram113_right : Option (Grid 12) := box27686_28_gram113_rightRows.map Grid.ofRows
private theorem box27686_28_gram113_right_eq : splitChild? row27686Orientation.signs box27686_28_gram113_run0 0 0 1 7 (-139528464493802) true = box27686_28_gram113_right := by decide +kernel

private def box27686_28_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram113_left.bind (run row27686Orientation.signs 9 0x97409073974087a3a3414031a47143717031))).map Grid.toRows)
private def box27686_28_gram114_run0 : Option (Grid 12) := box27686_28_gram114_run0Rows.map Grid.ofRows
private theorem box27686_28_gram114_run0_eq : (box27686_28_gram113_left.bind (run row27686Orientation.signs 9 0x97409073974087a3a3414031a47143717031)) = box27686_28_gram114_run0 := by decide +kernel

private theorem box27686_28_gram114_run : box27686_28_gram113_left.bind (run row27686Orientation.signs 9 0x97409073974087a3a3414031a47143717031) = box27686_28_gram114_run0 :=
  box27686_28_gram114_run0_eq

private def box27686_28_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram114_run0 0 0 3 7 (9193845359897) false).map Grid.toRows)
private def box27686_28_gram114_left : Option (Grid 12) := box27686_28_gram114_leftRows.map Grid.ofRows
private theorem box27686_28_gram114_left_eq : splitChild? row27686Orientation.signs box27686_28_gram114_run0 0 0 3 7 (9193845359897) false = box27686_28_gram114_left := by decide +kernel

private def box27686_28_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram114_run0 0 0 3 7 (9193845359897) true).map Grid.toRows)
private def box27686_28_gram114_right : Option (Grid 12) := box27686_28_gram114_rightRows.map Grid.ofRows
private theorem box27686_28_gram114_right_eq : splitChild? row27686Orientation.signs box27686_28_gram114_run0 0 0 3 7 (9193845359897) true = box27686_28_gram114_right := by decide +kernel

private def box27686_28_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram114_left.bind (run row27686Orientation.signs 21 0xa094a983a073a341a490987087a38793a98390738073a34140319870974087a3a0739073807343717031))).map Grid.toRows)
private def box27686_28_gram115_run0 : Option (Grid 12) := box27686_28_gram115_run0Rows.map Grid.ofRows
private theorem box27686_28_gram115_run0_eq : (box27686_28_gram114_left.bind (run row27686Orientation.signs 21 0xa094a983a073a341a490987087a38793a98390738073a34140319870974087a3a0739073807343717031)) = box27686_28_gram115_run0 := by decide +kernel

private theorem box27686_28_gram115_run : box27686_28_gram114_left.bind (run row27686Orientation.signs 21 0xa094a983a073a341a490987087a38793a98390738073a34140319870974087a3a0739073807343717031) = box27686_28_gram115_run0 :=
  box27686_28_gram115_run0_eq

def box27686_28_gram115 : Tree 12 := .close 21 0xa094a983a073a341a490987087a38793a98390738073a34140319870974087a3a0739073807343717031
private theorem box27686_28_gram115_checked : box27686_28_gram115.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram114_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram115_run (by decide +kernel)

private def box27686_28_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram114_right.bind (run row27686Orientation.signs 10 0x73a88793a3419870974087a39073807343717031))).map Grid.toRows)
private def box27686_28_gram116_run0 : Option (Grid 12) := box27686_28_gram116_run0Rows.map Grid.ofRows
private theorem box27686_28_gram116_run0_eq : (box27686_28_gram114_right.bind (run row27686Orientation.signs 10 0x73a88793a3419870974087a39073807343717031)) = box27686_28_gram116_run0 := by decide +kernel

private theorem box27686_28_gram116_run : box27686_28_gram114_right.bind (run row27686Orientation.signs 10 0x73a88793a3419870974087a39073807343717031) = box27686_28_gram116_run0 :=
  box27686_28_gram116_run0_eq

def box27686_28_gram116 : Tree 12 := .close 10 0x73a88793a3419870974087a39073807343717031
private theorem box27686_28_gram116_checked : box27686_28_gram116.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram114_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram116_run (by decide +kernel)

def box27686_28_gram114 : Tree 12 := .split 9 0x97409073974087a3a3414031a47143717031 3 7 (9193845359897) box27686_28_gram115 box27686_28_gram116
private theorem box27686_28_gram114_checked : box27686_28_gram114.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram113_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram114_run box27686_28_gram114_left_eq box27686_28_gram114_right_eq box27686_28_gram115_checked box27686_28_gram116_checked

private def box27686_28_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram113_right.bind (run row27686Orientation.signs 4 0xa34175a1a4719741))).map Grid.toRows)
private def box27686_28_gram117_run0 : Option (Grid 12) := box27686_28_gram117_run0Rows.map Grid.ofRows
private theorem box27686_28_gram117_run0_eq : (box27686_28_gram113_right.bind (run row27686Orientation.signs 4 0xa34175a1a4719741)) = box27686_28_gram117_run0 := by decide +kernel

private theorem box27686_28_gram117_run : box27686_28_gram113_right.bind (run row27686Orientation.signs 4 0xa34175a1a4719741) = box27686_28_gram117_run0 :=
  box27686_28_gram117_run0_eq

private def box27686_28_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram117_run0 0 0 3 7 (9193845359897) false).map Grid.toRows)
private def box27686_28_gram117_left : Option (Grid 12) := box27686_28_gram117_leftRows.map Grid.ofRows
private theorem box27686_28_gram117_left_eq : splitChild? row27686Orientation.signs box27686_28_gram117_run0 0 0 3 7 (9193845359897) false = box27686_28_gram117_left := by decide +kernel

private def box27686_28_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram117_run0 0 0 3 7 (9193845359897) true).map Grid.toRows)
private def box27686_28_gram117_right : Option (Grid 12) := box27686_28_gram117_rightRows.map Grid.ofRows
private theorem box27686_28_gram117_right_eq : splitChild? row27686Orientation.signs box27686_28_gram117_run0 0 0 3 7 (9193845359897) true = box27686_28_gram117_right := by decide +kernel

private def box27686_28_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram117_left.bind (run row27686Orientation.signs 11 0x90739740907380734031974087a35073a37143717031))).map Grid.toRows)
private def box27686_28_gram118_run0 : Option (Grid 12) := box27686_28_gram118_run0Rows.map Grid.ofRows
private theorem box27686_28_gram118_run0_eq : (box27686_28_gram117_left.bind (run row27686Orientation.signs 11 0x90739740907380734031974087a35073a37143717031)) = box27686_28_gram118_run0 := by decide +kernel

private theorem box27686_28_gram118_run : box27686_28_gram117_left.bind (run row27686Orientation.signs 11 0x90739740907380734031974087a35073a37143717031) = box27686_28_gram118_run0 :=
  box27686_28_gram118_run0_eq

private def box27686_28_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram118_run0 0 0 1 10 (107688636678228) false).map Grid.toRows)
private def box27686_28_gram118_left : Option (Grid 12) := box27686_28_gram118_leftRows.map Grid.ofRows
private theorem box27686_28_gram118_left_eq : splitChild? row27686Orientation.signs box27686_28_gram118_run0 0 0 1 10 (107688636678228) false = box27686_28_gram118_left := by decide +kernel

private def box27686_28_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram118_run0 0 0 1 10 (107688636678228) true).map Grid.toRows)
private def box27686_28_gram118_right : Option (Grid 12) := box27686_28_gram118_rightRows.map Grid.ofRows
private theorem box27686_28_gram118_right_eq : splitChild? row27686Orientation.signs box27686_28_gram118_run0 0 0 1 10 (107688636678228) true = box27686_28_gram118_right := by decide +kernel

private def box27686_28_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram118_left.bind (run row27686Orientation.signs 9 0xa094a9839873a341987087a3a073a471a341))).map Grid.toRows)
private def box27686_28_gram119_run0 : Option (Grid 12) := box27686_28_gram119_run0Rows.map Grid.ofRows
private theorem box27686_28_gram119_run0_eq : (box27686_28_gram118_left.bind (run row27686Orientation.signs 9 0xa094a9839873a341987087a3a073a471a341)) = box27686_28_gram119_run0 := by decide +kernel

private theorem box27686_28_gram119_run : box27686_28_gram118_left.bind (run row27686Orientation.signs 9 0xa094a9839873a341987087a3a073a471a341) = box27686_28_gram119_run0 :=
  box27686_28_gram119_run0_eq

def box27686_28_gram119 : Tree 12 := .close 9 0xa094a9839873a341987087a3a073a471a341
private theorem box27686_28_gram119_checked : box27686_28_gram119.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram118_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram119_run (by decide +kernel)

private def box27686_28_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram118_right.bind (run row27686Orientation.signs 25 0xa087a09470948793a98397839873807387a1a341a490a940984084a787a387938493a983a073a341987087a3a471a051a341))).map Grid.toRows)
private def box27686_28_gram120_run0 : Option (Grid 12) := box27686_28_gram120_run0Rows.map Grid.ofRows
private theorem box27686_28_gram120_run0_eq : (box27686_28_gram118_right.bind (run row27686Orientation.signs 25 0xa087a09470948793a98397839873807387a1a341a490a940984084a787a387938493a983a073a341987087a3a471a051a341)) = box27686_28_gram120_run0 := by decide +kernel

private theorem box27686_28_gram120_run : box27686_28_gram118_right.bind (run row27686Orientation.signs 25 0xa087a09470948793a98397839873807387a1a341a490a940984084a787a387938493a983a073a341987087a3a471a051a341) = box27686_28_gram120_run0 :=
  box27686_28_gram120_run0_eq

def box27686_28_gram120 : Tree 12 := .close 25 0xa087a09470948793a98397839873807387a1a341a490a940984084a787a387938493a983a073a341987087a3a471a051a341
private theorem box27686_28_gram120_checked : box27686_28_gram120.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram118_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram120_run (by decide +kernel)

def box27686_28_gram118 : Tree 12 := .split 11 0x90739740907380734031974087a35073a37143717031 1 10 (107688636678228) box27686_28_gram119 box27686_28_gram120
private theorem box27686_28_gram118_checked : box27686_28_gram118.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram117_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram118_run box27686_28_gram118_left_eq box27686_28_gram118_right_eq box27686_28_gram119_checked box27686_28_gram120_checked

private def box27686_28_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram117_right.bind (run row27686Orientation.signs 23 0xa094a983a073a34198a0a490a983907380739870a940974087a3a0738073a051a341403187a35073a37143717031))).map Grid.toRows)
private def box27686_28_gram121_run0 : Option (Grid 12) := box27686_28_gram121_run0Rows.map Grid.ofRows
private theorem box27686_28_gram121_run0_eq : (box27686_28_gram117_right.bind (run row27686Orientation.signs 23 0xa094a983a073a34198a0a490a983907380739870a940974087a3a0738073a051a341403187a35073a37143717031)) = box27686_28_gram121_run0 := by decide +kernel

private theorem box27686_28_gram121_run : box27686_28_gram117_right.bind (run row27686Orientation.signs 23 0xa094a983a073a34198a0a490a983907380739870a940974087a3a0738073a051a341403187a35073a37143717031) = box27686_28_gram121_run0 :=
  box27686_28_gram121_run0_eq

def box27686_28_gram121 : Tree 12 := .close 23 0xa094a983a073a34198a0a490a983907380739870a940974087a3a0738073a051a341403187a35073a37143717031
private theorem box27686_28_gram121_checked : box27686_28_gram121.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram117_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram121_run (by decide +kernel)

def box27686_28_gram117 : Tree 12 := .split 4 0xa34175a1a4719741 3 7 (9193845359897) box27686_28_gram118 box27686_28_gram121
private theorem box27686_28_gram117_checked : box27686_28_gram117.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram113_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram117_run box27686_28_gram117_left_eq box27686_28_gram117_right_eq box27686_28_gram118_checked box27686_28_gram121_checked

def box27686_28_gram113 : Tree 12 := .split 3 0x435154a1a941 1 7 (-139528464493802) box27686_28_gram114 box27686_28_gram117
private theorem box27686_28_gram113_checked : box27686_28_gram113.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram109_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram113_run box27686_28_gram113_left_eq box27686_28_gram113_right_eq box27686_28_gram114_checked box27686_28_gram117_checked

def box27686_28_gram109 : Tree 12 := .split 1 0x9173 1 10 (96415740332583) box27686_28_gram110 box27686_28_gram113
private theorem box27686_28_gram109_checked : box27686_28_gram109.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram91_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram109_run box27686_28_gram109_left_eq box27686_28_gram109_right_eq box27686_28_gram110_checked box27686_28_gram113_checked

def box27686_28_gram91 : Tree 12 := .split 1 0xa471 3 7 (-2567969841817) box27686_28_gram92 box27686_28_gram109
private theorem box27686_28_gram91_checked : box27686_28_gram91.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram89_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram91_run box27686_28_gram91_left_eq box27686_28_gram91_right_eq box27686_28_gram92_checked box27686_28_gram109_checked

def box27686_28_gram89 : Tree 12 := .split 0 0x0 1 7 (-160095395963729) box27686_28_gram90 box27686_28_gram91
private theorem box27686_28_gram89_checked : box27686_28_gram89.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram67_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram89_run box27686_28_gram89_left_eq box27686_28_gram89_right_eq box27686_28_gram90_checked box27686_28_gram91_checked

def box27686_28_gram67 : Tree 12 := .split 2 0x71307031 1 10 (73869947641292) box27686_28_gram68 box27686_28_gram89
theorem box27686_28_gram67_checked : box27686_28_gram67.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram35_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram67_run box27686_28_gram67_left_eq box27686_28_gram67_right_eq box27686_28_gram68_checked box27686_28_gram89_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
