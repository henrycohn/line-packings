module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

/-! # Gram checks for row 27686 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_27_gram65_run : box27686_27_gram33_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram33_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram33_right

private def box27686_27_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram33_right 0 0 1 10 (73412560012546) false).map Grid.toRows)
private def box27686_27_gram65_left : Option (Grid 12) := box27686_27_gram65_leftRows.map Grid.ofRows
private theorem box27686_27_gram65_left_eq : splitChild? row27686Orientation.signs box27686_27_gram33_right 0 0 1 10 (73412560012546) false = box27686_27_gram65_left := by decide +kernel

private def box27686_27_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram33_right 0 0 1 10 (73412560012546) true).map Grid.toRows)
private def box27686_27_gram65_right : Option (Grid 12) := box27686_27_gram65_rightRows.map Grid.ofRows
private theorem box27686_27_gram65_right_eq : splitChild? row27686Orientation.signs box27686_27_gram33_right 0 0 1 10 (73412560012546) true = box27686_27_gram65_right := by decide +kernel

private theorem box27686_27_gram66_run : box27686_27_gram65_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram65_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram65_left

private def box27686_27_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram65_left 0 0 1 7 (-160479349897997) false).map Grid.toRows)
private def box27686_27_gram66_left : Option (Grid 12) := box27686_27_gram66_leftRows.map Grid.ofRows
private theorem box27686_27_gram66_left_eq : splitChild? row27686Orientation.signs box27686_27_gram65_left 0 0 1 7 (-160479349897997) false = box27686_27_gram66_left := by decide +kernel

private def box27686_27_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram65_left 0 0 1 7 (-160479349897997) true).map Grid.toRows)
private def box27686_27_gram66_right : Option (Grid 12) := box27686_27_gram66_rightRows.map Grid.ofRows
private theorem box27686_27_gram66_right_eq : splitChild? row27686Orientation.signs box27686_27_gram65_left 0 0 1 7 (-160479349897997) true = box27686_27_gram66_right := by decide +kernel

private def box27686_27_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram66_left.bind (run row27686Orientation.signs 10 0xa15252a1a271a25171302130321021a732717031))).map Grid.toRows)
private def box27686_27_gram67_run0 : Option (Grid 12) := box27686_27_gram67_run0Rows.map Grid.ofRows
private theorem box27686_27_gram67_run0_eq : (box27686_27_gram66_left.bind (run row27686Orientation.signs 10 0xa15252a1a271a25171302130321021a732717031)) = box27686_27_gram67_run0 := by decide +kernel

private theorem box27686_27_gram67_run : box27686_27_gram66_left.bind (run row27686Orientation.signs 10 0xa15252a1a271a25171302130321021a732717031) = box27686_27_gram67_run0 :=
  box27686_27_gram67_run0_eq

def box27686_27_gram67 : Tree 12 := .close 10 0xa15252a1a271a25171302130321021a732717031
private theorem box27686_27_gram67_checked : box27686_27_gram67.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram66_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram67_run (by decide +kernel)

private theorem box27686_27_gram68_run : box27686_27_gram66_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram66_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram66_right

private def box27686_27_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram66_right 0 0 3 7 (-3022811876381) false).map Grid.toRows)
private def box27686_27_gram68_left : Option (Grid 12) := box27686_27_gram68_leftRows.map Grid.ofRows
private theorem box27686_27_gram68_left_eq : splitChild? row27686Orientation.signs box27686_27_gram66_right 0 0 3 7 (-3022811876381) false = box27686_27_gram68_left := by decide +kernel

private def box27686_27_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram66_right 0 0 3 7 (-3022811876381) true).map Grid.toRows)
private def box27686_27_gram68_right : Option (Grid 12) := box27686_27_gram68_rightRows.map Grid.ofRows
private theorem box27686_27_gram68_right_eq : splitChild? row27686Orientation.signs box27686_27_gram66_right 0 0 3 7 (-3022811876381) true = box27686_27_gram68_right := by decide +kernel

private theorem box27686_27_gram69_run : box27686_27_gram68_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram68_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram68_left

private def box27686_27_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram68_left 0 0 1 10 (50821322375375) false).map Grid.toRows)
private def box27686_27_gram69_left : Option (Grid 12) := box27686_27_gram69_leftRows.map Grid.ofRows
private theorem box27686_27_gram69_left_eq : splitChild? row27686Orientation.signs box27686_27_gram68_left 0 0 1 10 (50821322375375) false = box27686_27_gram69_left := by decide +kernel

private def box27686_27_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram68_left 0 0 1 10 (50821322375375) true).map Grid.toRows)
private def box27686_27_gram69_right : Option (Grid 12) := box27686_27_gram69_rightRows.map Grid.ofRows
private theorem box27686_27_gram69_right_eq : splitChild? row27686Orientation.signs box27686_27_gram68_left 0 0 1 10 (50821322375375) true = box27686_27_gram69_right := by decide +kernel

private def box27686_27_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram69_left.bind (run row27686Orientation.signs 1 0x54a1))).map Grid.toRows)
private def box27686_27_gram70_run0 : Option (Grid 12) := box27686_27_gram70_run0Rows.map Grid.ofRows
private theorem box27686_27_gram70_run0_eq : (box27686_27_gram69_left.bind (run row27686Orientation.signs 1 0x54a1)) = box27686_27_gram70_run0 := by decide +kernel

private theorem box27686_27_gram70_run : box27686_27_gram69_left.bind (run row27686Orientation.signs 1 0x54a1) = box27686_27_gram70_run0 :=
  box27686_27_gram70_run0_eq

private def box27686_27_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram70_run0 0 0 1 7 (-139537192592443) false).map Grid.toRows)
private def box27686_27_gram70_left : Option (Grid 12) := box27686_27_gram70_leftRows.map Grid.ofRows
private theorem box27686_27_gram70_left_eq : splitChild? row27686Orientation.signs box27686_27_gram70_run0 0 0 1 7 (-139537192592443) false = box27686_27_gram70_left := by decide +kernel

private def box27686_27_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram70_run0 0 0 1 7 (-139537192592443) true).map Grid.toRows)
private def box27686_27_gram70_right : Option (Grid 12) := box27686_27_gram70_rightRows.map Grid.ofRows
private theorem box27686_27_gram70_right_eq : splitChild? row27686Orientation.signs box27686_27_gram70_run0 0 0 1 7 (-139537192592443) true = box27686_27_gram70_right := by decide +kernel

private def box27686_27_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram70_left.bind (run row27686Orientation.signs 2 0x705275a1))).map Grid.toRows)
private def box27686_27_gram71_run0 : Option (Grid 12) := box27686_27_gram71_run0Rows.map Grid.ofRows
private theorem box27686_27_gram71_run0_eq : (box27686_27_gram70_left.bind (run row27686Orientation.signs 2 0x705275a1)) = box27686_27_gram71_run0 := by decide +kernel

private theorem box27686_27_gram71_run : box27686_27_gram70_left.bind (run row27686Orientation.signs 2 0x705275a1) = box27686_27_gram71_run0 :=
  box27686_27_gram71_run0_eq

def box27686_27_gram71 : Tree 12 := .close 2 0x705275a1
private theorem box27686_27_gram71_checked : box27686_27_gram71.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram70_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram71_run (by decide +kernel)

private def box27686_27_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram70_right.bind (run row27686Orientation.signs 3 0x437575a15471))).map Grid.toRows)
private def box27686_27_gram72_run0 : Option (Grid 12) := box27686_27_gram72_run0Rows.map Grid.ofRows
private theorem box27686_27_gram72_run0_eq : (box27686_27_gram70_right.bind (run row27686Orientation.signs 3 0x437575a15471)) = box27686_27_gram72_run0 := by decide +kernel

private theorem box27686_27_gram72_run : box27686_27_gram70_right.bind (run row27686Orientation.signs 3 0x437575a15471) = box27686_27_gram72_run0 :=
  box27686_27_gram72_run0_eq

private def box27686_27_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram72_run0 0 0 3 7 (-14799633971490) false).map Grid.toRows)
private def box27686_27_gram72_left : Option (Grid 12) := box27686_27_gram72_leftRows.map Grid.ofRows
private theorem box27686_27_gram72_left_eq : splitChild? row27686Orientation.signs box27686_27_gram72_run0 0 0 3 7 (-14799633971490) false = box27686_27_gram72_left := by decide +kernel

private def box27686_27_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram72_run0 0 0 3 7 (-14799633971490) true).map Grid.toRows)
private def box27686_27_gram72_right : Option (Grid 12) := box27686_27_gram72_rightRows.map Grid.ofRows
private theorem box27686_27_gram72_right_eq : splitChild? row27686Orientation.signs box27686_27_gram72_run0 0 0 3 7 (-14799633971490) true = box27686_27_gram72_right := by decide +kernel

private def box27686_27_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram72_left.bind (run row27686Orientation.signs 12 0x90839873807387a1974087a39741a3419143a37143717031))).map Grid.toRows)
private def box27686_27_gram73_run0 : Option (Grid 12) := box27686_27_gram73_run0Rows.map Grid.ofRows
private theorem box27686_27_gram73_run0_eq : (box27686_27_gram72_left.bind (run row27686Orientation.signs 12 0x90839873807387a1974087a39741a3419143a37143717031)) = box27686_27_gram73_run0 := by decide +kernel

private theorem box27686_27_gram73_run : box27686_27_gram72_left.bind (run row27686Orientation.signs 12 0x90839873807387a1974087a39741a3419143a37143717031) = box27686_27_gram73_run0 :=
  box27686_27_gram73_run0_eq

def box27686_27_gram73 : Tree 12 := .close 12 0x90839873807387a1974087a39741a3419143a37143717031
private theorem box27686_27_gram73_checked : box27686_27_gram73.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram72_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram73_run (by decide +kernel)

private def box27686_27_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram72_right.bind (run row27686Orientation.signs 13 0x987387a19871974087a39741a341403191739143a37143717031))).map Grid.toRows)
private def box27686_27_gram74_run0 : Option (Grid 12) := box27686_27_gram74_run0Rows.map Grid.ofRows
private theorem box27686_27_gram74_run0_eq : (box27686_27_gram72_right.bind (run row27686Orientation.signs 13 0x987387a19871974087a39741a341403191739143a37143717031)) = box27686_27_gram74_run0 := by decide +kernel

private theorem box27686_27_gram74_run : box27686_27_gram72_right.bind (run row27686Orientation.signs 13 0x987387a19871974087a39741a341403191739143a37143717031) = box27686_27_gram74_run0 :=
  box27686_27_gram74_run0_eq

def box27686_27_gram74 : Tree 12 := .close 13 0x987387a19871974087a39741a341403191739143a37143717031
private theorem box27686_27_gram74_checked : box27686_27_gram74.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram72_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram74_run (by decide +kernel)

def box27686_27_gram72 : Tree 12 := .split 3 0x437575a15471 3 7 (-14799633971490) box27686_27_gram73 box27686_27_gram74
private theorem box27686_27_gram72_checked : box27686_27_gram72.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram70_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram72_run box27686_27_gram72_left_eq box27686_27_gram72_right_eq box27686_27_gram73_checked box27686_27_gram74_checked

def box27686_27_gram70 : Tree 12 := .split 1 0x54a1 1 7 (-139537192592443) box27686_27_gram71 box27686_27_gram72
private theorem box27686_27_gram70_checked : box27686_27_gram70.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram69_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram70_run box27686_27_gram70_left_eq box27686_27_gram70_right_eq box27686_27_gram71_checked box27686_27_gram72_checked

private def box27686_27_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram69_right.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
private def box27686_27_gram75_run0 : Option (Grid 12) := box27686_27_gram75_run0Rows.map Grid.ofRows
private theorem box27686_27_gram75_run0_eq : (box27686_27_gram69_right.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_27_gram75_run0 := by decide +kernel

private theorem box27686_27_gram75_run : box27686_27_gram69_right.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_27_gram75_run0 :=
  box27686_27_gram75_run0_eq

private def box27686_27_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram75_run0 0 0 1 7 (-139537192592443) false).map Grid.toRows)
private def box27686_27_gram75_left : Option (Grid 12) := box27686_27_gram75_leftRows.map Grid.ofRows
private theorem box27686_27_gram75_left_eq : splitChild? row27686Orientation.signs box27686_27_gram75_run0 0 0 1 7 (-139537192592443) false = box27686_27_gram75_left := by decide +kernel

private def box27686_27_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram75_run0 0 0 1 7 (-139537192592443) true).map Grid.toRows)
private def box27686_27_gram75_right : Option (Grid 12) := box27686_27_gram75_rightRows.map Grid.ofRows
private theorem box27686_27_gram75_right_eq : splitChild? row27686Orientation.signs box27686_27_gram75_run0 0 0 1 7 (-139537192592443) true = box27686_27_gram75_right := by decide +kernel

private def box27686_27_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram75_left.bind (run row27686Orientation.signs 14 0x987387a1987087a380a3a0739073a341a04143709740a47197417031))).map Grid.toRows)
private def box27686_27_gram76_run0 : Option (Grid 12) := box27686_27_gram76_run0Rows.map Grid.ofRows
private theorem box27686_27_gram76_run0_eq : (box27686_27_gram75_left.bind (run row27686Orientation.signs 14 0x987387a1987087a380a3a0739073a341a04143709740a47197417031)) = box27686_27_gram76_run0 := by decide +kernel

private theorem box27686_27_gram76_run : box27686_27_gram75_left.bind (run row27686Orientation.signs 14 0x987387a1987087a380a3a0739073a341a04143709740a47197417031) = box27686_27_gram76_run0 :=
  box27686_27_gram76_run0_eq

def box27686_27_gram76 : Tree 12 := .close 14 0x987387a1987087a380a3a0739073a341a04143709740a47197417031
private theorem box27686_27_gram76_checked : box27686_27_gram76.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram75_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram76_run (by decide +kernel)

private def box27686_27_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram75_right.bind (run row27686Orientation.signs 16 0x9074978387a198108173807387a187a39741a34191434371437575a1a4717031))).map Grid.toRows)
private def box27686_27_gram77_run0 : Option (Grid 12) := box27686_27_gram77_run0Rows.map Grid.ofRows
private theorem box27686_27_gram77_run0_eq : (box27686_27_gram75_right.bind (run row27686Orientation.signs 16 0x9074978387a198108173807387a187a39741a34191434371437575a1a4717031)) = box27686_27_gram77_run0 := by decide +kernel

private theorem box27686_27_gram77_run : box27686_27_gram75_right.bind (run row27686Orientation.signs 16 0x9074978387a198108173807387a187a39741a34191434371437575a1a4717031) = box27686_27_gram77_run0 :=
  box27686_27_gram77_run0_eq

def box27686_27_gram77 : Tree 12 := .close 16 0x9074978387a198108173807387a187a39741a34191434371437575a1a4717031
private theorem box27686_27_gram77_checked : box27686_27_gram77.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram75_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram77_run (by decide +kernel)

def box27686_27_gram75 : Tree 12 := .split 3 0x435154a1a471 1 7 (-139537192592443) box27686_27_gram76 box27686_27_gram77
private theorem box27686_27_gram75_checked : box27686_27_gram75.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram69_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram75_run box27686_27_gram75_left_eq box27686_27_gram75_right_eq box27686_27_gram76_checked box27686_27_gram77_checked

def box27686_27_gram69 : Tree 12 := .split 0 0x0 1 10 (50821322375375) box27686_27_gram70 box27686_27_gram75
private theorem box27686_27_gram69_checked : box27686_27_gram69.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram68_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram69_run box27686_27_gram69_left_eq box27686_27_gram69_right_eq box27686_27_gram70_checked box27686_27_gram75_checked

private def box27686_27_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram68_right.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
private def box27686_27_gram78_run0 : Option (Grid 12) := box27686_27_gram78_run0Rows.map Grid.ofRows
private theorem box27686_27_gram78_run0_eq : (box27686_27_gram68_right.bind (run row27686Orientation.signs 1 0x9173)) = box27686_27_gram78_run0 := by decide +kernel

private theorem box27686_27_gram78_run : box27686_27_gram68_right.bind (run row27686Orientation.signs 1 0x9173) = box27686_27_gram78_run0 :=
  box27686_27_gram78_run0_eq

private def box27686_27_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram78_run0 0 0 1 10 (50821322375375) false).map Grid.toRows)
private def box27686_27_gram78_left : Option (Grid 12) := box27686_27_gram78_leftRows.map Grid.ofRows
private theorem box27686_27_gram78_left_eq : splitChild? row27686Orientation.signs box27686_27_gram78_run0 0 0 1 10 (50821322375375) false = box27686_27_gram78_left := by decide +kernel

private def box27686_27_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram78_run0 0 0 1 10 (50821322375375) true).map Grid.toRows)
private def box27686_27_gram78_right : Option (Grid 12) := box27686_27_gram78_rightRows.map Grid.ofRows
private theorem box27686_27_gram78_right_eq : splitChild? row27686Orientation.signs box27686_27_gram78_run0 0 0 1 10 (50821322375375) true = box27686_27_gram78_right := by decide +kernel

private def box27686_27_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram78_left.bind (run row27686Orientation.signs 16 0x21a77653a2516320321021a7a25121a7a25121a7a25121a7a25121a775a154a1))).map Grid.toRows)
private def box27686_27_gram79_run0 : Option (Grid 12) := box27686_27_gram79_run0Rows.map Grid.ofRows
private theorem box27686_27_gram79_run0_eq : (box27686_27_gram78_left.bind (run row27686Orientation.signs 16 0x21a77653a2516320321021a7a25121a7a25121a7a25121a7a25121a775a154a1)) = box27686_27_gram79_run0 := by decide +kernel

private theorem box27686_27_gram79_run : box27686_27_gram78_left.bind (run row27686Orientation.signs 16 0x21a77653a2516320321021a7a25121a7a25121a7a25121a7a25121a775a154a1) = box27686_27_gram79_run0 :=
  box27686_27_gram79_run0_eq

private def box27686_27_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram79_run0 0 0 1 7 (-139537192592443) false).map Grid.toRows)
private def box27686_27_gram79_left : Option (Grid 12) := box27686_27_gram79_leftRows.map Grid.ofRows
private theorem box27686_27_gram79_left_eq : splitChild? row27686Orientation.signs box27686_27_gram79_run0 0 0 1 7 (-139537192592443) false = box27686_27_gram79_left := by decide +kernel

private def box27686_27_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram79_run0 0 0 1 7 (-139537192592443) true).map Grid.toRows)
private def box27686_27_gram79_right : Option (Grid 12) := box27686_27_gram79_rightRows.map Grid.ofRows
private theorem box27686_27_gram79_right_eq : splitChild? row27686Orientation.signs box27686_27_gram79_run0 0 0 1 7 (-139537192592443) true = box27686_27_gram79_right := by decide +kernel

private def box27686_27_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram79_left.bind (run row27686Orientation.signs 2 0x705275a1))).map Grid.toRows)
private def box27686_27_gram80_run0 : Option (Grid 12) := box27686_27_gram80_run0Rows.map Grid.ofRows
private theorem box27686_27_gram80_run0_eq : (box27686_27_gram79_left.bind (run row27686Orientation.signs 2 0x705275a1)) = box27686_27_gram80_run0 := by decide +kernel

private theorem box27686_27_gram80_run : box27686_27_gram79_left.bind (run row27686Orientation.signs 2 0x705275a1) = box27686_27_gram80_run0 :=
  box27686_27_gram80_run0_eq

def box27686_27_gram80 : Tree 12 := .close 2 0x705275a1
private theorem box27686_27_gram80_checked : box27686_27_gram80.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram79_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram80_run (by decide +kernel)

private def box27686_27_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram79_right.bind (run row27686Orientation.signs 25 0x87418490984084a78493807387a187a3a34143714375756363706320321021a763757653607275a1a4715471703163203210))).map Grid.toRows)
private def box27686_27_gram81_run0 : Option (Grid 12) := box27686_27_gram81_run0Rows.map Grid.ofRows
private theorem box27686_27_gram81_run0_eq : (box27686_27_gram79_right.bind (run row27686Orientation.signs 25 0x87418490984084a78493807387a187a3a34143714375756363706320321021a763757653607275a1a4715471703163203210)) = box27686_27_gram81_run0 := by decide +kernel

private theorem box27686_27_gram81_run : box27686_27_gram79_right.bind (run row27686Orientation.signs 25 0x87418490984084a78493807387a187a3a34143714375756363706320321021a763757653607275a1a4715471703163203210) = box27686_27_gram81_run0 :=
  box27686_27_gram81_run0_eq

def box27686_27_gram81 : Tree 12 := .close 25 0x87418490984084a78493807387a187a3a34143714375756363706320321021a763757653607275a1a4715471703163203210
private theorem box27686_27_gram81_checked : box27686_27_gram81.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram79_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram81_run (by decide +kernel)

def box27686_27_gram79 : Tree 12 := .split 16 0x21a77653a2516320321021a7a25121a7a25121a7a25121a7a25121a775a154a1 1 7 (-139537192592443) box27686_27_gram80 box27686_27_gram81
private theorem box27686_27_gram79_checked : box27686_27_gram79.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram78_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram79_run box27686_27_gram79_left_eq box27686_27_gram79_right_eq box27686_27_gram80_checked box27686_27_gram81_checked

private theorem box27686_27_gram82_run : box27686_27_gram78_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram78_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram78_right

private def box27686_27_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram78_right 0 0 1 7 (-139537192592443) false).map Grid.toRows)
private def box27686_27_gram82_left : Option (Grid 12) := box27686_27_gram82_leftRows.map Grid.ofRows
private theorem box27686_27_gram82_left_eq : splitChild? row27686Orientation.signs box27686_27_gram78_right 0 0 1 7 (-139537192592443) false = box27686_27_gram82_left := by decide +kernel

private def box27686_27_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram78_right 0 0 1 7 (-139537192592443) true).map Grid.toRows)
private def box27686_27_gram82_right : Option (Grid 12) := box27686_27_gram82_rightRows.map Grid.ofRows
private theorem box27686_27_gram82_right_eq : splitChild? row27686Orientation.signs box27686_27_gram78_right 0 0 1 7 (-139537192592443) true = box27686_27_gram82_right := by decide +kernel

private def box27686_27_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram82_left.bind (run row27686Orientation.signs 14 0x987387a19870974087a380a3a341a0414370a4714371a07197417031))).map Grid.toRows)
private def box27686_27_gram83_run0 : Option (Grid 12) := box27686_27_gram83_run0Rows.map Grid.ofRows
private theorem box27686_27_gram83_run0_eq : (box27686_27_gram82_left.bind (run row27686Orientation.signs 14 0x987387a19870974087a380a3a341a0414370a4714371a07197417031)) = box27686_27_gram83_run0 := by decide +kernel

private theorem box27686_27_gram83_run : box27686_27_gram82_left.bind (run row27686Orientation.signs 14 0x987387a19870974087a380a3a341a0414370a4714371a07197417031) = box27686_27_gram83_run0 :=
  box27686_27_gram83_run0_eq

def box27686_27_gram83 : Tree 12 := .close 14 0x987387a19870974087a380a3a341a0414370a4714371a07197417031
private theorem box27686_27_gram83_checked : box27686_27_gram83.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram82_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram83_run (by decide +kernel)

private def box27686_27_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram82_right.bind (run row27686Orientation.signs 5 0x435154a1a47197417031))).map Grid.toRows)
private def box27686_27_gram84_run0 : Option (Grid 12) := box27686_27_gram84_run0Rows.map Grid.ofRows
private theorem box27686_27_gram84_run0_eq : (box27686_27_gram82_right.bind (run row27686Orientation.signs 5 0x435154a1a47197417031)) = box27686_27_gram84_run0 := by decide +kernel

private theorem box27686_27_gram84_run : box27686_27_gram82_right.bind (run row27686Orientation.signs 5 0x435154a1a47197417031) = box27686_27_gram84_run0 :=
  box27686_27_gram84_run0_eq

private def box27686_27_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram84_run0 0 0 3 7 (8754010218727) false).map Grid.toRows)
private def box27686_27_gram84_left : Option (Grid 12) := box27686_27_gram84_leftRows.map Grid.ofRows
private theorem box27686_27_gram84_left_eq : splitChild? row27686Orientation.signs box27686_27_gram84_run0 0 0 3 7 (8754010218727) false = box27686_27_gram84_left := by decide +kernel

private def box27686_27_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram84_run0 0 0 3 7 (8754010218727) true).map Grid.toRows)
private def box27686_27_gram84_right : Option (Grid 12) := box27686_27_gram84_rightRows.map Grid.ofRows
private theorem box27686_27_gram84_right_eq : splitChild? row27686Orientation.signs box27686_27_gram84_run0 0 0 3 7 (8754010218727) true = box27686_27_gram84_right := by decide +kernel

private def box27686_27_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram84_left.bind (run row27686Orientation.signs 9 0x987387a19871974087a3a341914343717031))).map Grid.toRows)
private def box27686_27_gram85_run0 : Option (Grid 12) := box27686_27_gram85_run0Rows.map Grid.ofRows
private theorem box27686_27_gram85_run0_eq : (box27686_27_gram84_left.bind (run row27686Orientation.signs 9 0x987387a19871974087a3a341914343717031)) = box27686_27_gram85_run0 := by decide +kernel

private theorem box27686_27_gram85_run : box27686_27_gram84_left.bind (run row27686Orientation.signs 9 0x987387a19871974087a3a341914343717031) = box27686_27_gram85_run0 :=
  box27686_27_gram85_run0_eq

def box27686_27_gram85 : Tree 12 := .close 9 0x987387a19871974087a3a341914343717031
private theorem box27686_27_gram85_checked : box27686_27_gram85.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram84_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram85_run (by decide +kernel)

private def box27686_27_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram84_right.bind (run row27686Orientation.signs 14 0x87418490987084709073807387a1974084a787a3a371a34170314370))).map Grid.toRows)
private def box27686_27_gram86_run0 : Option (Grid 12) := box27686_27_gram86_run0Rows.map Grid.ofRows
private theorem box27686_27_gram86_run0_eq : (box27686_27_gram84_right.bind (run row27686Orientation.signs 14 0x87418490987084709073807387a1974084a787a3a371a34170314370)) = box27686_27_gram86_run0 := by decide +kernel

private theorem box27686_27_gram86_run : box27686_27_gram84_right.bind (run row27686Orientation.signs 14 0x87418490987084709073807387a1974084a787a3a371a34170314370) = box27686_27_gram86_run0 :=
  box27686_27_gram86_run0_eq

def box27686_27_gram86 : Tree 12 := .close 14 0x87418490987084709073807387a1974084a787a3a371a34170314370
private theorem box27686_27_gram86_checked : box27686_27_gram86.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram84_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram86_run (by decide +kernel)

def box27686_27_gram84 : Tree 12 := .split 5 0x435154a1a47197417031 3 7 (8754010218727) box27686_27_gram85 box27686_27_gram86
private theorem box27686_27_gram84_checked : box27686_27_gram84.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram82_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram84_run box27686_27_gram84_left_eq box27686_27_gram84_right_eq box27686_27_gram85_checked box27686_27_gram86_checked

def box27686_27_gram82 : Tree 12 := .split 0 0x0 1 7 (-139537192592443) box27686_27_gram83 box27686_27_gram84
private theorem box27686_27_gram82_checked : box27686_27_gram82.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram78_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram82_run box27686_27_gram82_left_eq box27686_27_gram82_right_eq box27686_27_gram83_checked box27686_27_gram84_checked

def box27686_27_gram78 : Tree 12 := .split 1 0x9173 1 10 (50821322375375) box27686_27_gram79 box27686_27_gram82
private theorem box27686_27_gram78_checked : box27686_27_gram78.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram68_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram78_run box27686_27_gram78_left_eq box27686_27_gram78_right_eq box27686_27_gram79_checked box27686_27_gram82_checked

def box27686_27_gram68 : Tree 12 := .split 0 0x0 3 7 (-3022811876381) box27686_27_gram69 box27686_27_gram78
private theorem box27686_27_gram68_checked : box27686_27_gram68.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram66_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram68_run box27686_27_gram68_left_eq box27686_27_gram68_right_eq box27686_27_gram69_checked box27686_27_gram78_checked

def box27686_27_gram66 : Tree 12 := .split 0 0x0 1 7 (-160479349897997) box27686_27_gram67 box27686_27_gram68
private theorem box27686_27_gram66_checked : box27686_27_gram66.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram65_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram66_run box27686_27_gram66_left_eq box27686_27_gram66_right_eq box27686_27_gram67_checked box27686_27_gram68_checked

private theorem box27686_27_gram87_run : box27686_27_gram65_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram65_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram65_right

private def box27686_27_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram65_right 0 0 1 7 (-160479349897997) false).map Grid.toRows)
private def box27686_27_gram87_left : Option (Grid 12) := box27686_27_gram87_leftRows.map Grid.ofRows
private theorem box27686_27_gram87_left_eq : splitChild? row27686Orientation.signs box27686_27_gram65_right 0 0 1 7 (-160479349897997) false = box27686_27_gram87_left := by decide +kernel

private def box27686_27_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram65_right 0 0 1 7 (-160479349897997) true).map Grid.toRows)
private def box27686_27_gram87_right : Option (Grid 12) := box27686_27_gram87_rightRows.map Grid.ofRows
private theorem box27686_27_gram87_right_eq : splitChild? row27686Orientation.signs box27686_27_gram65_right 0 0 1 7 (-160479349897997) true = box27686_27_gram87_right := by decide +kernel

private def box27686_27_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram87_left.bind (run row27686Orientation.signs 32 0xa983a372a271a25198217321a97097407130213032109273917390738263526371327321632153217021974071302130632061203210a051a94170216021502192302130321021a7a47182713271a071))).map Grid.toRows)
private def box27686_27_gram88_run0 : Option (Grid 12) := box27686_27_gram88_run0Rows.map Grid.ofRows
private theorem box27686_27_gram88_run0_eq : (box27686_27_gram87_left.bind (run row27686Orientation.signs 32 0xa983a372a271a25198217321a97097407130213032109273917390738263526371327321632153217021974071302130632061203210a051a94170216021502192302130321021a7a47182713271a071)) = box27686_27_gram88_run0 := by decide +kernel

private def box27686_27_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram88_run0.bind (run row27686Orientation.signs 8 0xa983a372a271a25198217321a9709740))).map Grid.toRows)
private def box27686_27_gram88_run32 : Option (Grid 12) := box27686_27_gram88_run32Rows.map Grid.ofRows
private theorem box27686_27_gram88_run32_eq : (box27686_27_gram88_run0.bind (run row27686Orientation.signs 8 0xa983a372a271a25198217321a9709740)) = box27686_27_gram88_run32 := by decide +kernel

private theorem box27686_27_gram88_run : box27686_27_gram87_left.bind (run row27686Orientation.signs 40 0xa983a372a271a25198217321a97097407130213032109273917390738263526371327321632153217021974071302130632061203210a051a94170216021502192302130321021a7a47182713271a071) = box27686_27_gram88_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0xa983a372a271a25198217321a97097407130213032109273917390738263526371327321632153217021974071302130632061203210a051a94170216021502192302130321021a7a47182713271a071 box27686_27_gram88_run0_eq (box27686_27_gram88_run32_eq)

def box27686_27_gram88 : Tree 12 := .close 40 0xa983a372a271a25198217321a97097407130213032109273917390738263526371327321632153217021974071302130632061203210a051a94170216021502192302130321021a7a47182713271a071
private theorem box27686_27_gram88_checked : box27686_27_gram88.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram87_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram88_run (by decide +kernel)

private def box27686_27_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram87_right.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_27_gram89_run0 : Option (Grid 12) := box27686_27_gram89_run0Rows.map Grid.ofRows
private theorem box27686_27_gram89_run0_eq : (box27686_27_gram87_right.bind (run row27686Orientation.signs 1 0xa471)) = box27686_27_gram89_run0 := by decide +kernel

private theorem box27686_27_gram89_run : box27686_27_gram87_right.bind (run row27686Orientation.signs 1 0xa471) = box27686_27_gram89_run0 :=
  box27686_27_gram89_run0_eq

private def box27686_27_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram89_run0 0 0 3 7 (-3022811876381) false).map Grid.toRows)
private def box27686_27_gram89_left : Option (Grid 12) := box27686_27_gram89_leftRows.map Grid.ofRows
private theorem box27686_27_gram89_left_eq : splitChild? row27686Orientation.signs box27686_27_gram89_run0 0 0 3 7 (-3022811876381) false = box27686_27_gram89_left := by decide +kernel

private def box27686_27_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram89_run0 0 0 3 7 (-3022811876381) true).map Grid.toRows)
private def box27686_27_gram89_right : Option (Grid 12) := box27686_27_gram89_rightRows.map Grid.ofRows
private theorem box27686_27_gram89_right_eq : splitChild? row27686Orientation.signs box27686_27_gram89_run0 0 0 3 7 (-3022811876381) true = box27686_27_gram89_right := by decide +kernel

private theorem box27686_27_gram90_run : box27686_27_gram89_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram89_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram89_left

private def box27686_27_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram89_left 0 0 1 10 (96003797649717) false).map Grid.toRows)
private def box27686_27_gram90_left : Option (Grid 12) := box27686_27_gram90_leftRows.map Grid.ofRows
private theorem box27686_27_gram90_left_eq : splitChild? row27686Orientation.signs box27686_27_gram89_left 0 0 1 10 (96003797649717) false = box27686_27_gram90_left := by decide +kernel

private def box27686_27_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram89_left 0 0 1 10 (96003797649717) true).map Grid.toRows)
private def box27686_27_gram90_right : Option (Grid 12) := box27686_27_gram90_rightRows.map Grid.ofRows
private theorem box27686_27_gram90_right_eq : splitChild? row27686Orientation.signs box27686_27_gram89_left 0 0 1 10 (96003797649717) true = box27686_27_gram90_right := by decide +kernel

private def box27686_27_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram90_left.bind (run row27686Orientation.signs 4 0x4351a94154a1a471))).map Grid.toRows)
private def box27686_27_gram91_run0 : Option (Grid 12) := box27686_27_gram91_run0Rows.map Grid.ofRows
private theorem box27686_27_gram91_run0_eq : (box27686_27_gram90_left.bind (run row27686Orientation.signs 4 0x4351a94154a1a471)) = box27686_27_gram91_run0 := by decide +kernel

private theorem box27686_27_gram91_run : box27686_27_gram90_left.bind (run row27686Orientation.signs 4 0x4351a94154a1a471) = box27686_27_gram91_run0 :=
  box27686_27_gram91_run0_eq

private def box27686_27_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram91_run0 0 0 1 7 (-139537192592443) false).map Grid.toRows)
private def box27686_27_gram91_left : Option (Grid 12) := box27686_27_gram91_leftRows.map Grid.ofRows
private theorem box27686_27_gram91_left_eq : splitChild? row27686Orientation.signs box27686_27_gram91_run0 0 0 1 7 (-139537192592443) false = box27686_27_gram91_left := by decide +kernel

private def box27686_27_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram91_run0 0 0 1 7 (-139537192592443) true).map Grid.toRows)
private def box27686_27_gram91_right : Option (Grid 12) := box27686_27_gram91_rightRows.map Grid.ofRows
private theorem box27686_27_gram91_right_eq : splitChild? row27686Orientation.signs box27686_27_gram91_run0 0 0 1 7 (-139537192592443) true = box27686_27_gram91_right := by decide +kernel

private def box27686_27_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram91_left.bind (run row27686Orientation.signs 22 0x30a880a7a097a0948793a98380739870a940974087a380a3a0739073a341a04140319740a471437197417031))).map Grid.toRows)
private def box27686_27_gram92_run0 : Option (Grid 12) := box27686_27_gram92_run0Rows.map Grid.ofRows
private theorem box27686_27_gram92_run0_eq : (box27686_27_gram91_left.bind (run row27686Orientation.signs 22 0x30a880a7a097a0948793a98380739870a940974087a380a3a0739073a341a04140319740a471437197417031)) = box27686_27_gram92_run0 := by decide +kernel

private theorem box27686_27_gram92_run : box27686_27_gram91_left.bind (run row27686Orientation.signs 22 0x30a880a7a097a0948793a98380739870a940974087a380a3a0739073a341a04140319740a471437197417031) = box27686_27_gram92_run0 :=
  box27686_27_gram92_run0_eq

def box27686_27_gram92 : Tree 12 := .close 22 0x30a880a7a097a0948793a98380739870a940974087a380a3a0739073a341a04140319740a471437197417031
private theorem box27686_27_gram92_checked : box27686_27_gram92.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram91_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram92_run (by decide +kernel)

private def box27686_27_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram91_right.bind (run row27686Orientation.signs 23 0xa1848174849384a1a48184718490987084938473807387a198719740914087a39741a34140319143a47143717031))).map Grid.toRows)
private def box27686_27_gram93_run0 : Option (Grid 12) := box27686_27_gram93_run0Rows.map Grid.ofRows
private theorem box27686_27_gram93_run0_eq : (box27686_27_gram91_right.bind (run row27686Orientation.signs 23 0xa1848174849384a1a48184718490987084938473807387a198719740914087a39741a34140319143a47143717031)) = box27686_27_gram93_run0 := by decide +kernel

private theorem box27686_27_gram93_run : box27686_27_gram91_right.bind (run row27686Orientation.signs 23 0xa1848174849384a1a48184718490987084938473807387a198719740914087a39741a34140319143a47143717031) = box27686_27_gram93_run0 :=
  box27686_27_gram93_run0_eq

def box27686_27_gram93 : Tree 12 := .close 23 0xa1848174849384a1a48184718490987084938473807387a198719740914087a39741a34140319143a47143717031
private theorem box27686_27_gram93_checked : box27686_27_gram93.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram91_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram93_run (by decide +kernel)

def box27686_27_gram91 : Tree 12 := .split 4 0x4351a94154a1a471 1 7 (-139537192592443) box27686_27_gram92 box27686_27_gram93
private theorem box27686_27_gram91_checked : box27686_27_gram91.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram90_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram91_run box27686_27_gram91_left_eq box27686_27_gram91_right_eq box27686_27_gram92_checked box27686_27_gram93_checked

private def box27686_27_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram90_right.bind (run row27686Orientation.signs 4 0x437575a154a1a941))).map Grid.toRows)
private def box27686_27_gram94_run0 : Option (Grid 12) := box27686_27_gram94_run0Rows.map Grid.ofRows
private theorem box27686_27_gram94_run0_eq : (box27686_27_gram90_right.bind (run row27686Orientation.signs 4 0x437575a154a1a941)) = box27686_27_gram94_run0 := by decide +kernel

private theorem box27686_27_gram94_run : box27686_27_gram90_right.bind (run row27686Orientation.signs 4 0x437575a154a1a941) = box27686_27_gram94_run0 :=
  box27686_27_gram94_run0_eq

private def box27686_27_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram94_run0 0 0 1 7 (-139537192592443) false).map Grid.toRows)
private def box27686_27_gram94_left : Option (Grid 12) := box27686_27_gram94_leftRows.map Grid.ofRows
private theorem box27686_27_gram94_left_eq : splitChild? row27686Orientation.signs box27686_27_gram94_run0 0 0 1 7 (-139537192592443) false = box27686_27_gram94_left := by decide +kernel

private def box27686_27_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram94_run0 0 0 1 7 (-139537192592443) true).map Grid.toRows)
private def box27686_27_gram94_right : Option (Grid 12) := box27686_27_gram94_rightRows.map Grid.ofRows
private theorem box27686_27_gram94_right_eq : splitChild? row27686Orientation.signs box27686_27_gram94_run0 0 0 1 7 (-139537192592443) true = box27686_27_gram94_right := by decide +kernel

private def box27686_27_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram94_left.bind (run row27686Orientation.signs 10 0x9740907387a3a34140319740a471437197417031))).map Grid.toRows)
private def box27686_27_gram95_run0 : Option (Grid 12) := box27686_27_gram95_run0Rows.map Grid.ofRows
private theorem box27686_27_gram95_run0_eq : (box27686_27_gram94_left.bind (run row27686Orientation.signs 10 0x9740907387a3a34140319740a471437197417031)) = box27686_27_gram95_run0 := by decide +kernel

private theorem box27686_27_gram95_run : box27686_27_gram94_left.bind (run row27686Orientation.signs 10 0x9740907387a3a34140319740a471437197417031) = box27686_27_gram95_run0 :=
  box27686_27_gram95_run0_eq

private def box27686_27_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram95_run0 0 0 3 7 (-14799633971490) false).map Grid.toRows)
private def box27686_27_gram95_left : Option (Grid 12) := box27686_27_gram95_leftRows.map Grid.ofRows
private theorem box27686_27_gram95_left_eq : splitChild? row27686Orientation.signs box27686_27_gram95_run0 0 0 3 7 (-14799633971490) false = box27686_27_gram95_left := by decide +kernel

private def box27686_27_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram95_run0 0 0 3 7 (-14799633971490) true).map Grid.toRows)
private def box27686_27_gram95_right : Option (Grid 12) := box27686_27_gram95_rightRows.map Grid.ofRows
private theorem box27686_27_gram95_right_eq : splitChild? row27686Orientation.signs box27686_27_gram95_run0 0 0 3 7 (-14799633971490) true = box27686_27_gram95_right := by decide +kernel

private def box27686_27_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram95_left.bind (run row27686Orientation.signs 32 0x30a880a7a097a387a09487a38793a98390738073a3417031a490987073a887a38793a983a0838073a341a490987087a380a3a983a0838091a341a4909870a940a983a08391739073807380919870974087a380a3917390738091a341a04140319740917343717031))).map Grid.toRows)
private def box27686_27_gram96_run0 : Option (Grid 12) := box27686_27_gram96_run0Rows.map Grid.ofRows
private theorem box27686_27_gram96_run0_eq : (box27686_27_gram95_left.bind (run row27686Orientation.signs 32 0x30a880a7a097a387a09487a38793a98390738073a3417031a490987073a887a38793a983a0838073a341a490987087a380a3a983a0838091a341a4909870a940a983a08391739073807380919870974087a380a3917390738091a341a04140319740917343717031)) = box27686_27_gram96_run0 := by decide +kernel

private def box27686_27_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram96_run0.bind (run row27686Orientation.signs 20 0x30a880a7a097a387a09487a38793a98390738073a3417031a490987073a887a38793a983a0838073))).map Grid.toRows)
private def box27686_27_gram96_run32 : Option (Grid 12) := box27686_27_gram96_run32Rows.map Grid.ofRows
private theorem box27686_27_gram96_run32_eq : (box27686_27_gram96_run0.bind (run row27686Orientation.signs 20 0x30a880a7a097a387a09487a38793a98390738073a3417031a490987073a887a38793a983a0838073)) = box27686_27_gram96_run32 := by decide +kernel

private theorem box27686_27_gram96_run : box27686_27_gram95_left.bind (run row27686Orientation.signs 52 0x30a880a7a097a387a09487a38793a98390738073a3417031a490987073a887a38793a983a0838073a341a490987087a380a3a983a0838091a341a4909870a940a983a08391739073807380919870974087a380a3917390738091a341a04140319740917343717031) = box27686_27_gram96_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x30a880a7a097a387a09487a38793a98390738073a3417031a490987073a887a38793a983a0838073a341a490987087a380a3a983a0838091a341a4909870a940a983a08391739073807380919870974087a380a3917390738091a341a04140319740917343717031 box27686_27_gram96_run0_eq (box27686_27_gram96_run32_eq)

def box27686_27_gram96 : Tree 12 := .close 52 0x30a880a7a097a387a09487a38793a98390738073a3417031a490987073a887a38793a983a0838073a341a490987087a380a3a983a0838091a341a4909870a940a983a08391739073807380919870974087a380a3917390738091a341a04140319740917343717031
private theorem box27686_27_gram96_checked : box27686_27_gram96.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram95_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram96_run (by decide +kernel)

private def box27686_27_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram95_right.bind (run row27686Orientation.signs 12 0x73a8879398708793907380739870974087a3907380737031))).map Grid.toRows)
private def box27686_27_gram97_run0 : Option (Grid 12) := box27686_27_gram97_run0Rows.map Grid.ofRows
private theorem box27686_27_gram97_run0_eq : (box27686_27_gram95_right.bind (run row27686Orientation.signs 12 0x73a8879398708793907380739870974087a3907380737031)) = box27686_27_gram97_run0 := by decide +kernel

private theorem box27686_27_gram97_run : box27686_27_gram95_right.bind (run row27686Orientation.signs 12 0x73a8879398708793907380739870974087a3907380737031) = box27686_27_gram97_run0 :=
  box27686_27_gram97_run0_eq

def box27686_27_gram97 : Tree 12 := .close 12 0x73a8879398708793907380739870974087a3907380737031
private theorem box27686_27_gram97_checked : box27686_27_gram97.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram95_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram97_run (by decide +kernel)

def box27686_27_gram95 : Tree 12 := .split 10 0x9740907387a3a34140319740a471437197417031 3 7 (-14799633971490) box27686_27_gram96 box27686_27_gram97
private theorem box27686_27_gram95_checked : box27686_27_gram95.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram94_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram95_run box27686_27_gram95_left_eq box27686_27_gram95_right_eq box27686_27_gram96_checked box27686_27_gram97_checked

private def box27686_27_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram94_right.bind (run row27686Orientation.signs 5 0x974140319143a4714371))).map Grid.toRows)
private def box27686_27_gram98_run0 : Option (Grid 12) := box27686_27_gram98_run0Rows.map Grid.ofRows
private theorem box27686_27_gram98_run0_eq : (box27686_27_gram94_right.bind (run row27686Orientation.signs 5 0x974140319143a4714371)) = box27686_27_gram98_run0 := by decide +kernel

private theorem box27686_27_gram98_run : box27686_27_gram94_right.bind (run row27686Orientation.signs 5 0x974140319143a4714371) = box27686_27_gram98_run0 :=
  box27686_27_gram98_run0_eq

private def box27686_27_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram98_run0 0 0 3 7 (-14799633971490) false).map Grid.toRows)
private def box27686_27_gram98_left : Option (Grid 12) := box27686_27_gram98_leftRows.map Grid.ofRows
private theorem box27686_27_gram98_left_eq : splitChild? row27686Orientation.signs box27686_27_gram98_run0 0 0 3 7 (-14799633971490) false = box27686_27_gram98_left := by decide +kernel

private def box27686_27_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram98_run0 0 0 3 7 (-14799633971490) true).map Grid.toRows)
private def box27686_27_gram98_right : Option (Grid 12) := box27686_27_gram98_rightRows.map Grid.ofRows
private theorem box27686_27_gram98_right_eq : splitChild? row27686Orientation.signs box27686_27_gram98_run0 0 0 3 7 (-14799633971490) true = box27686_27_gram98_right := by decide +kernel

private def box27686_27_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram98_left.bind (run row27686Orientation.signs 10 0x9173809197409173907340319740914043717031))).map Grid.toRows)
private def box27686_27_gram99_run0 : Option (Grid 12) := box27686_27_gram99_run0Rows.map Grid.ofRows
private theorem box27686_27_gram99_run0_eq : (box27686_27_gram98_left.bind (run row27686Orientation.signs 10 0x9173809197409173907340319740914043717031)) = box27686_27_gram99_run0 := by decide +kernel

private theorem box27686_27_gram99_run : box27686_27_gram98_left.bind (run row27686Orientation.signs 10 0x9173809197409173907340319740914043717031) = box27686_27_gram99_run0 :=
  box27686_27_gram99_run0_eq

private def box27686_27_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram99_run0 0 0 1 10 (107299416468302) false).map Grid.toRows)
private def box27686_27_gram99_left : Option (Grid 12) := box27686_27_gram99_leftRows.map Grid.ofRows
private theorem box27686_27_gram99_left_eq : splitChild? row27686Orientation.signs box27686_27_gram99_run0 0 0 1 10 (107299416468302) false = box27686_27_gram99_left := by decide +kernel

private def box27686_27_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram99_run0 0 0 1 10 (107299416468302) true).map Grid.toRows)
private def box27686_27_gram99_right : Option (Grid 12) := box27686_27_gram99_rightRows.map Grid.ofRows
private theorem box27686_27_gram99_right_eq : splitChild? row27686Orientation.signs box27686_27_gram99_run0 0 0 1 10 (107299416468302) true = box27686_27_gram99_right := by decide +kernel

private def box27686_27_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram99_left.bind (run row27686Orientation.signs 13 0xa094a983987387a1a341a041981087a380a3a083a471a341a041))).map Grid.toRows)
private def box27686_27_gram100_run0 : Option (Grid 12) := box27686_27_gram100_run0Rows.map Grid.ofRows
private theorem box27686_27_gram100_run0_eq : (box27686_27_gram99_left.bind (run row27686Orientation.signs 13 0xa094a983987387a1a341a041981087a380a3a083a471a341a041)) = box27686_27_gram100_run0 := by decide +kernel

private theorem box27686_27_gram100_run : box27686_27_gram99_left.bind (run row27686Orientation.signs 13 0xa094a983987387a1a341a041981087a380a3a083a471a341a041) = box27686_27_gram100_run0 :=
  box27686_27_gram100_run0_eq

def box27686_27_gram100 : Tree 12 := .close 13 0xa094a983987387a1a341a041981087a380a3a083a471a341a041
private theorem box27686_27_gram100_checked : box27686_27_gram100.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram99_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram100_run (by decide +kernel)

private def box27686_27_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram99_right.bind (run row27686Orientation.signs 31 0xa08780a4a094709497a387a380a387938493a983a08398739073a341a490a940981097a387a380a3a983a08380919871a341a041a94087a3a073a471a341))).map Grid.toRows)
private def box27686_27_gram101_run0 : Option (Grid 12) := box27686_27_gram101_run0Rows.map Grid.ofRows
private theorem box27686_27_gram101_run0_eq : (box27686_27_gram99_right.bind (run row27686Orientation.signs 31 0xa08780a4a094709497a387a380a387938493a983a08398739073a341a490a940981097a387a380a3a983a08380919871a341a041a94087a3a073a471a341)) = box27686_27_gram101_run0 := by decide +kernel

private theorem box27686_27_gram101_run : box27686_27_gram99_right.bind (run row27686Orientation.signs 31 0xa08780a4a094709497a387a380a387938493a983a08398739073a341a490a940981097a387a380a3a983a08380919871a341a041a94087a3a073a471a341) = box27686_27_gram101_run0 :=
  box27686_27_gram101_run0_eq

def box27686_27_gram101 : Tree 12 := .close 31 0xa08780a4a094709497a387a380a387938493a983a08398739073a341a490a940981097a387a380a3a983a08380919871a341a041a94087a3a073a471a341
private theorem box27686_27_gram101_checked : box27686_27_gram101.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram99_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram101_run (by decide +kernel)

def box27686_27_gram99 : Tree 12 := .split 10 0x9173809197409173907340319740914043717031 1 10 (107299416468302) box27686_27_gram100 box27686_27_gram101
private theorem box27686_27_gram99_checked : box27686_27_gram99.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram98_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram99_run box27686_27_gram99_left_eq box27686_27_gram99_right_eq box27686_27_gram100_checked box27686_27_gram101_checked

private def box27686_27_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram98_right.bind (run row27686Orientation.signs 2 0x97407031))).map Grid.toRows)
private def box27686_27_gram102_run0 : Option (Grid 12) := box27686_27_gram102_run0Rows.map Grid.ofRows
private theorem box27686_27_gram102_run0_eq : (box27686_27_gram98_right.bind (run row27686Orientation.signs 2 0x97407031)) = box27686_27_gram102_run0 := by decide +kernel

private theorem box27686_27_gram102_run : box27686_27_gram98_right.bind (run row27686Orientation.signs 2 0x97407031) = box27686_27_gram102_run0 :=
  box27686_27_gram102_run0_eq

private def box27686_27_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram102_run0 0 0 1 10 (107299416468302) false).map Grid.toRows)
private def box27686_27_gram102_left : Option (Grid 12) := box27686_27_gram102_leftRows.map Grid.ofRows
private theorem box27686_27_gram102_left_eq : splitChild? row27686Orientation.signs box27686_27_gram102_run0 0 0 1 10 (107299416468302) false = box27686_27_gram102_left := by decide +kernel

private def box27686_27_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram102_run0 0 0 1 10 (107299416468302) true).map Grid.toRows)
private def box27686_27_gram102_right : Option (Grid 12) := box27686_27_gram102_rightRows.map Grid.ofRows
private theorem box27686_27_gram102_right_eq : splitChild? row27686Orientation.signs box27686_27_gram102_run0 0 0 1 10 (107299416468302) true = box27686_27_gram102_right := by decide +kernel

private def box27686_27_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram102_left.bind (run row27686Orientation.signs 13 0xa0949074a98397839873a07387a19871a341a04187a3a471a341))).map Grid.toRows)
private def box27686_27_gram103_run0 : Option (Grid 12) := box27686_27_gram103_run0Rows.map Grid.ofRows
private theorem box27686_27_gram103_run0_eq : (box27686_27_gram102_left.bind (run row27686Orientation.signs 13 0xa0949074a98397839873a07387a19871a341a04187a3a471a341)) = box27686_27_gram103_run0 := by decide +kernel

private theorem box27686_27_gram103_run : box27686_27_gram102_left.bind (run row27686Orientation.signs 13 0xa0949074a98397839873a07387a19871a341a04187a3a471a341) = box27686_27_gram103_run0 :=
  box27686_27_gram103_run0_eq

def box27686_27_gram103 : Tree 12 := .close 13 0xa0949074a98397839873a07387a19871a341a04187a3a471a341
private theorem box27686_27_gram103_checked : box27686_27_gram103.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram102_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram103_run (by decide +kernel)

private def box27686_27_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram102_right.bind (run row27686Orientation.signs 17 0x40a880a7a09487938493a9839873807387a1987087a380a38073a341a041a471a051))).map Grid.toRows)
private def box27686_27_gram104_run0 : Option (Grid 12) := box27686_27_gram104_run0Rows.map Grid.ofRows
private theorem box27686_27_gram104_run0_eq : (box27686_27_gram102_right.bind (run row27686Orientation.signs 17 0x40a880a7a09487938493a9839873807387a1987087a380a38073a341a041a471a051)) = box27686_27_gram104_run0 := by decide +kernel

private theorem box27686_27_gram104_run : box27686_27_gram102_right.bind (run row27686Orientation.signs 17 0x40a880a7a09487938493a9839873807387a1987087a380a38073a341a041a471a051) = box27686_27_gram104_run0 :=
  box27686_27_gram104_run0_eq

def box27686_27_gram104 : Tree 12 := .close 17 0x40a880a7a09487938493a9839873807387a1987087a380a38073a341a041a471a051
private theorem box27686_27_gram104_checked : box27686_27_gram104.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram102_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram104_run (by decide +kernel)

def box27686_27_gram102 : Tree 12 := .split 2 0x97407031 1 10 (107299416468302) box27686_27_gram103 box27686_27_gram104
private theorem box27686_27_gram102_checked : box27686_27_gram102.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram98_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram102_run box27686_27_gram102_left_eq box27686_27_gram102_right_eq box27686_27_gram103_checked box27686_27_gram104_checked

def box27686_27_gram98 : Tree 12 := .split 5 0x974140319143a4714371 3 7 (-14799633971490) box27686_27_gram99 box27686_27_gram102
private theorem box27686_27_gram98_checked : box27686_27_gram98.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram94_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram98_run box27686_27_gram98_left_eq box27686_27_gram98_right_eq box27686_27_gram99_checked box27686_27_gram102_checked

def box27686_27_gram94 : Tree 12 := .split 4 0x437575a154a1a941 1 7 (-139537192592443) box27686_27_gram95 box27686_27_gram98
private theorem box27686_27_gram94_checked : box27686_27_gram94.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram90_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram94_run box27686_27_gram94_left_eq box27686_27_gram94_right_eq box27686_27_gram95_checked box27686_27_gram98_checked

def box27686_27_gram90 : Tree 12 := .split 0 0x0 1 10 (96003797649717) box27686_27_gram91 box27686_27_gram94
private theorem box27686_27_gram90_checked : box27686_27_gram90.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram89_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram90_run box27686_27_gram90_left_eq box27686_27_gram90_right_eq box27686_27_gram91_checked box27686_27_gram94_checked

private def box27686_27_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram89_right.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
private def box27686_27_gram105_run0 : Option (Grid 12) := box27686_27_gram105_run0Rows.map Grid.ofRows
private theorem box27686_27_gram105_run0_eq : (box27686_27_gram89_right.bind (run row27686Orientation.signs 1 0x9173)) = box27686_27_gram105_run0 := by decide +kernel

private theorem box27686_27_gram105_run : box27686_27_gram89_right.bind (run row27686Orientation.signs 1 0x9173) = box27686_27_gram105_run0 :=
  box27686_27_gram105_run0_eq

private def box27686_27_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram105_run0 0 0 1 10 (96003797649717) false).map Grid.toRows)
private def box27686_27_gram105_left : Option (Grid 12) := box27686_27_gram105_leftRows.map Grid.ofRows
private theorem box27686_27_gram105_left_eq : splitChild? row27686Orientation.signs box27686_27_gram105_run0 0 0 1 10 (96003797649717) false = box27686_27_gram105_left := by decide +kernel

private def box27686_27_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram105_run0 0 0 1 10 (96003797649717) true).map Grid.toRows)
private def box27686_27_gram105_right : Option (Grid 12) := box27686_27_gram105_rightRows.map Grid.ofRows
private theorem box27686_27_gram105_right_eq : splitChild? row27686Orientation.signs box27686_27_gram105_run0 0 0 1 10 (96003797649717) true = box27686_27_gram105_right := by decide +kernel

private def box27686_27_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram105_left.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
private def box27686_27_gram106_run0 : Option (Grid 12) := box27686_27_gram106_run0Rows.map Grid.ofRows
private theorem box27686_27_gram106_run0_eq : (box27686_27_gram105_left.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_27_gram106_run0 := by decide +kernel

private theorem box27686_27_gram106_run : box27686_27_gram105_left.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_27_gram106_run0 :=
  box27686_27_gram106_run0_eq

private def box27686_27_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram106_run0 0 0 1 7 (-139537192592443) false).map Grid.toRows)
private def box27686_27_gram106_left : Option (Grid 12) := box27686_27_gram106_leftRows.map Grid.ofRows
private theorem box27686_27_gram106_left_eq : splitChild? row27686Orientation.signs box27686_27_gram106_run0 0 0 1 7 (-139537192592443) false = box27686_27_gram106_left := by decide +kernel

private def box27686_27_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram106_run0 0 0 1 7 (-139537192592443) true).map Grid.toRows)
private def box27686_27_gram106_right : Option (Grid 12) := box27686_27_gram106_rightRows.map Grid.ofRows
private theorem box27686_27_gram106_right_eq : splitChild? row27686Orientation.signs box27686_27_gram106_run0 0 0 1 7 (-139537192592443) true = box27686_27_gram106_right := by decide +kernel

private def box27686_27_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram106_left.bind (run row27686Orientation.signs 19 0xa094a983a073a341987080734031974087a390734371a941a34143709740a471437197417031))).map Grid.toRows)
private def box27686_27_gram107_run0 : Option (Grid 12) := box27686_27_gram107_run0Rows.map Grid.ofRows
private theorem box27686_27_gram107_run0_eq : (box27686_27_gram106_left.bind (run row27686Orientation.signs 19 0xa094a983a073a341987080734031974087a390734371a941a34143709740a471437197417031)) = box27686_27_gram107_run0 := by decide +kernel

private theorem box27686_27_gram107_run : box27686_27_gram106_left.bind (run row27686Orientation.signs 19 0xa094a983a073a341987080734031974087a390734371a941a34143709740a471437197417031) = box27686_27_gram107_run0 :=
  box27686_27_gram107_run0_eq

def box27686_27_gram107 : Tree 12 := .close 19 0xa094a983a073a341987080734031974087a390734371a941a34143709740a471437197417031
private theorem box27686_27_gram107_checked : box27686_27_gram107.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram106_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram107_run (by decide +kernel)

private def box27686_27_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram106_right.bind (run row27686Orientation.signs 17 0x817484718741849098708473807387a1974087a3a34140318493a471437197417031))).map Grid.toRows)
private def box27686_27_gram108_run0 : Option (Grid 12) := box27686_27_gram108_run0Rows.map Grid.ofRows
private theorem box27686_27_gram108_run0_eq : (box27686_27_gram106_right.bind (run row27686Orientation.signs 17 0x817484718741849098708473807387a1974087a3a34140318493a471437197417031)) = box27686_27_gram108_run0 := by decide +kernel

private theorem box27686_27_gram108_run : box27686_27_gram106_right.bind (run row27686Orientation.signs 17 0x817484718741849098708473807387a1974087a3a34140318493a471437197417031) = box27686_27_gram108_run0 :=
  box27686_27_gram108_run0_eq

def box27686_27_gram108 : Tree 12 := .close 17 0x817484718741849098708473807387a1974087a3a34140318493a471437197417031
private theorem box27686_27_gram108_checked : box27686_27_gram108.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram106_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram108_run (by decide +kernel)

def box27686_27_gram106 : Tree 12 := .split 3 0x435154a1a471 1 7 (-139537192592443) box27686_27_gram107 box27686_27_gram108
private theorem box27686_27_gram106_checked : box27686_27_gram106.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram105_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram106_run box27686_27_gram106_left_eq box27686_27_gram106_right_eq box27686_27_gram107_checked box27686_27_gram108_checked

private def box27686_27_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram105_right.bind (run row27686Orientation.signs 3 0x435154a1a941))).map Grid.toRows)
private def box27686_27_gram109_run0 : Option (Grid 12) := box27686_27_gram109_run0Rows.map Grid.ofRows
private theorem box27686_27_gram109_run0_eq : (box27686_27_gram105_right.bind (run row27686Orientation.signs 3 0x435154a1a941)) = box27686_27_gram109_run0 := by decide +kernel

private theorem box27686_27_gram109_run : box27686_27_gram105_right.bind (run row27686Orientation.signs 3 0x435154a1a941) = box27686_27_gram109_run0 :=
  box27686_27_gram109_run0_eq

private def box27686_27_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram109_run0 0 0 1 7 (-139537192592443) false).map Grid.toRows)
private def box27686_27_gram109_left : Option (Grid 12) := box27686_27_gram109_leftRows.map Grid.ofRows
private theorem box27686_27_gram109_left_eq : splitChild? row27686Orientation.signs box27686_27_gram109_run0 0 0 1 7 (-139537192592443) false = box27686_27_gram109_left := by decide +kernel

private def box27686_27_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram109_run0 0 0 1 7 (-139537192592443) true).map Grid.toRows)
private def box27686_27_gram109_right : Option (Grid 12) := box27686_27_gram109_rightRows.map Grid.ofRows
private theorem box27686_27_gram109_right_eq : splitChild? row27686Orientation.signs box27686_27_gram109_run0 0 0 1 7 (-139537192592443) true = box27686_27_gram109_right := by decide +kernel

private def box27686_27_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram109_left.bind (run row27686Orientation.signs 11 0x974087a3a051a3414031507375a1a471437197417031))).map Grid.toRows)
private def box27686_27_gram110_run0 : Option (Grid 12) := box27686_27_gram110_run0Rows.map Grid.ofRows
private theorem box27686_27_gram110_run0_eq : (box27686_27_gram109_left.bind (run row27686Orientation.signs 11 0x974087a3a051a3414031507375a1a471437197417031)) = box27686_27_gram110_run0 := by decide +kernel

private theorem box27686_27_gram110_run : box27686_27_gram109_left.bind (run row27686Orientation.signs 11 0x974087a3a051a3414031507375a1a471437197417031) = box27686_27_gram110_run0 :=
  box27686_27_gram110_run0_eq

private def box27686_27_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram110_run0 0 0 3 7 (8754010218727) false).map Grid.toRows)
private def box27686_27_gram110_left : Option (Grid 12) := box27686_27_gram110_leftRows.map Grid.ofRows
private theorem box27686_27_gram110_left_eq : splitChild? row27686Orientation.signs box27686_27_gram110_run0 0 0 3 7 (8754010218727) false = box27686_27_gram110_left := by decide +kernel

private def box27686_27_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram110_run0 0 0 3 7 (8754010218727) true).map Grid.toRows)
private def box27686_27_gram110_right : Option (Grid 12) := box27686_27_gram110_rightRows.map Grid.ofRows
private theorem box27686_27_gram110_right_eq : splitChild? row27686Orientation.signs box27686_27_gram110_run0 0 0 3 7 (8754010218727) true = box27686_27_gram110_right := by decide +kernel

private def box27686_27_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram110_left.bind (run row27686Orientation.signs 20 0xa094a983a0739073a341a4909870a940974087a3a9838073a341987087a3a0739073807343717031))).map Grid.toRows)
private def box27686_27_gram111_run0 : Option (Grid 12) := box27686_27_gram111_run0Rows.map Grid.ofRows
private theorem box27686_27_gram111_run0_eq : (box27686_27_gram110_left.bind (run row27686Orientation.signs 20 0xa094a983a0739073a341a4909870a940974087a3a9838073a341987087a3a0739073807343717031)) = box27686_27_gram111_run0 := by decide +kernel

private theorem box27686_27_gram111_run : box27686_27_gram110_left.bind (run row27686Orientation.signs 20 0xa094a983a0739073a341a4909870a940974087a3a9838073a341987087a3a0739073807343717031) = box27686_27_gram111_run0 :=
  box27686_27_gram111_run0_eq

def box27686_27_gram111 : Tree 12 := .close 20 0xa094a983a0739073a341a4909870a940974087a3a9838073a341987087a3a0739073807343717031
private theorem box27686_27_gram111_checked : box27686_27_gram111.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram110_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram111_run (by decide +kernel)

private def box27686_27_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram110_right.bind (run row27686Orientation.signs 10 0x73a88793a3419870974087a39073807343717031))).map Grid.toRows)
private def box27686_27_gram112_run0 : Option (Grid 12) := box27686_27_gram112_run0Rows.map Grid.ofRows
private theorem box27686_27_gram112_run0_eq : (box27686_27_gram110_right.bind (run row27686Orientation.signs 10 0x73a88793a3419870974087a39073807343717031)) = box27686_27_gram112_run0 := by decide +kernel

private theorem box27686_27_gram112_run : box27686_27_gram110_right.bind (run row27686Orientation.signs 10 0x73a88793a3419870974087a39073807343717031) = box27686_27_gram112_run0 :=
  box27686_27_gram112_run0_eq

def box27686_27_gram112 : Tree 12 := .close 10 0x73a88793a3419870974087a39073807343717031
private theorem box27686_27_gram112_checked : box27686_27_gram112.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram110_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram112_run (by decide +kernel)

def box27686_27_gram110 : Tree 12 := .split 11 0x974087a3a051a3414031507375a1a471437197417031 3 7 (8754010218727) box27686_27_gram111 box27686_27_gram112
private theorem box27686_27_gram110_checked : box27686_27_gram110.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram109_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram110_run box27686_27_gram110_left_eq box27686_27_gram110_right_eq box27686_27_gram111_checked box27686_27_gram112_checked

private def box27686_27_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram109_right.bind (run row27686Orientation.signs 4 0xa34175a1a4719741))).map Grid.toRows)
private def box27686_27_gram113_run0 : Option (Grid 12) := box27686_27_gram113_run0Rows.map Grid.ofRows
private theorem box27686_27_gram113_run0_eq : (box27686_27_gram109_right.bind (run row27686Orientation.signs 4 0xa34175a1a4719741)) = box27686_27_gram113_run0 := by decide +kernel

private theorem box27686_27_gram113_run : box27686_27_gram109_right.bind (run row27686Orientation.signs 4 0xa34175a1a4719741) = box27686_27_gram113_run0 :=
  box27686_27_gram113_run0_eq

private def box27686_27_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram113_run0 0 0 3 7 (8754010218727) false).map Grid.toRows)
private def box27686_27_gram113_left : Option (Grid 12) := box27686_27_gram113_leftRows.map Grid.ofRows
private theorem box27686_27_gram113_left_eq : splitChild? row27686Orientation.signs box27686_27_gram113_run0 0 0 3 7 (8754010218727) false = box27686_27_gram113_left := by decide +kernel

private def box27686_27_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram113_run0 0 0 3 7 (8754010218727) true).map Grid.toRows)
private def box27686_27_gram113_right : Option (Grid 12) := box27686_27_gram113_rightRows.map Grid.ofRows
private theorem box27686_27_gram113_right_eq : splitChild? row27686Orientation.signs box27686_27_gram113_run0 0 0 3 7 (8754010218727) true = box27686_27_gram113_right := by decide +kernel

private def box27686_27_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram113_left.bind (run row27686Orientation.signs 6 0x974090734031974043717031))).map Grid.toRows)
private def box27686_27_gram114_run0 : Option (Grid 12) := box27686_27_gram114_run0Rows.map Grid.ofRows
private theorem box27686_27_gram114_run0_eq : (box27686_27_gram113_left.bind (run row27686Orientation.signs 6 0x974090734031974043717031)) = box27686_27_gram114_run0 := by decide +kernel

private theorem box27686_27_gram114_run : box27686_27_gram113_left.bind (run row27686Orientation.signs 6 0x974090734031974043717031) = box27686_27_gram114_run0 :=
  box27686_27_gram114_run0_eq

private def box27686_27_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram114_run0 0 0 1 10 (107299416468302) false).map Grid.toRows)
private def box27686_27_gram114_left : Option (Grid 12) := box27686_27_gram114_leftRows.map Grid.ofRows
private theorem box27686_27_gram114_left_eq : splitChild? row27686Orientation.signs box27686_27_gram114_run0 0 0 1 10 (107299416468302) false = box27686_27_gram114_left := by decide +kernel

private def box27686_27_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram114_run0 0 0 1 10 (107299416468302) true).map Grid.toRows)
private def box27686_27_gram114_right : Option (Grid 12) := box27686_27_gram114_rightRows.map Grid.ofRows
private theorem box27686_27_gram114_right_eq : splitChild? row27686Orientation.signs box27686_27_gram114_run0 0 0 1 10 (107299416468302) true = box27686_27_gram114_right := by decide +kernel

private def box27686_27_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram114_left.bind (run row27686Orientation.signs 11 0xa094a983987387a1a341987087a380a3a073a471a341))).map Grid.toRows)
private def box27686_27_gram115_run0 : Option (Grid 12) := box27686_27_gram115_run0Rows.map Grid.ofRows
private theorem box27686_27_gram115_run0_eq : (box27686_27_gram114_left.bind (run row27686Orientation.signs 11 0xa094a983987387a1a341987087a380a3a073a471a341)) = box27686_27_gram115_run0 := by decide +kernel

private theorem box27686_27_gram115_run : box27686_27_gram114_left.bind (run row27686Orientation.signs 11 0xa094a983987387a1a341987087a380a3a073a471a341) = box27686_27_gram115_run0 :=
  box27686_27_gram115_run0_eq

def box27686_27_gram115 : Tree 12 := .close 11 0xa094a983987387a1a341987087a380a3a073a471a341
private theorem box27686_27_gram115_checked : box27686_27_gram115.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram114_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram115_run (by decide +kernel)

private def box27686_27_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram114_right.bind (run row27686Orientation.signs 19 0x30a7a387a087a09470948793a98397839873a073807387a1987087a38073a34187a3a471a341))).map Grid.toRows)
private def box27686_27_gram116_run0 : Option (Grid 12) := box27686_27_gram116_run0Rows.map Grid.ofRows
private theorem box27686_27_gram116_run0_eq : (box27686_27_gram114_right.bind (run row27686Orientation.signs 19 0x30a7a387a087a09470948793a98397839873a073807387a1987087a38073a34187a3a471a341)) = box27686_27_gram116_run0 := by decide +kernel

private theorem box27686_27_gram116_run : box27686_27_gram114_right.bind (run row27686Orientation.signs 19 0x30a7a387a087a09470948793a98397839873a073807387a1987087a38073a34187a3a471a341) = box27686_27_gram116_run0 :=
  box27686_27_gram116_run0_eq

def box27686_27_gram116 : Tree 12 := .close 19 0x30a7a387a087a09470948793a98397839873a073807387a1987087a38073a34187a3a471a341
private theorem box27686_27_gram116_checked : box27686_27_gram116.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram114_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram116_run (by decide +kernel)

def box27686_27_gram114 : Tree 12 := .split 6 0x974090734031974043717031 1 10 (107299416468302) box27686_27_gram115 box27686_27_gram116
private theorem box27686_27_gram114_checked : box27686_27_gram114.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram113_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram114_run box27686_27_gram114_left_eq box27686_27_gram114_right_eq box27686_27_gram115_checked box27686_27_gram116_checked

private def box27686_27_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram113_right.bind (run row27686Orientation.signs 31 0xa08780a4a09487a387938493a9839873a073a34198a0a490a983907380739870a940974087a3a07390738073a051a3414031974087a35073a37143717031))).map Grid.toRows)
private def box27686_27_gram117_run0 : Option (Grid 12) := box27686_27_gram117_run0Rows.map Grid.ofRows
private theorem box27686_27_gram117_run0_eq : (box27686_27_gram113_right.bind (run row27686Orientation.signs 31 0xa08780a4a09487a387938493a9839873a073a34198a0a490a983907380739870a940974087a3a07390738073a051a3414031974087a35073a37143717031)) = box27686_27_gram117_run0 := by decide +kernel

private theorem box27686_27_gram117_run : box27686_27_gram113_right.bind (run row27686Orientation.signs 31 0xa08780a4a09487a387938493a9839873a073a34198a0a490a983907380739870a940974087a3a07390738073a051a3414031974087a35073a37143717031) = box27686_27_gram117_run0 :=
  box27686_27_gram117_run0_eq

def box27686_27_gram117 : Tree 12 := .close 31 0xa08780a4a09487a387938493a9839873a073a34198a0a490a983907380739870a940974087a3a07390738073a051a3414031974087a35073a37143717031
private theorem box27686_27_gram117_checked : box27686_27_gram117.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram113_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram117_run (by decide +kernel)

def box27686_27_gram113 : Tree 12 := .split 4 0xa34175a1a4719741 3 7 (8754010218727) box27686_27_gram114 box27686_27_gram117
private theorem box27686_27_gram113_checked : box27686_27_gram113.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram109_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram113_run box27686_27_gram113_left_eq box27686_27_gram113_right_eq box27686_27_gram114_checked box27686_27_gram117_checked

def box27686_27_gram109 : Tree 12 := .split 3 0x435154a1a941 1 7 (-139537192592443) box27686_27_gram110 box27686_27_gram113
private theorem box27686_27_gram109_checked : box27686_27_gram109.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram105_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram109_run box27686_27_gram109_left_eq box27686_27_gram109_right_eq box27686_27_gram110_checked box27686_27_gram113_checked

def box27686_27_gram105 : Tree 12 := .split 1 0x9173 1 10 (96003797649717) box27686_27_gram106 box27686_27_gram109
private theorem box27686_27_gram105_checked : box27686_27_gram105.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram89_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram105_run box27686_27_gram105_left_eq box27686_27_gram105_right_eq box27686_27_gram106_checked box27686_27_gram109_checked

def box27686_27_gram89 : Tree 12 := .split 1 0xa471 3 7 (-3022811876381) box27686_27_gram90 box27686_27_gram105
private theorem box27686_27_gram89_checked : box27686_27_gram89.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram87_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram89_run box27686_27_gram89_left_eq box27686_27_gram89_right_eq box27686_27_gram90_checked box27686_27_gram105_checked

def box27686_27_gram87 : Tree 12 := .split 0 0x0 1 7 (-160479349897997) box27686_27_gram88 box27686_27_gram89
private theorem box27686_27_gram87_checked : box27686_27_gram87.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram65_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram87_run box27686_27_gram87_left_eq box27686_27_gram87_right_eq box27686_27_gram88_checked box27686_27_gram89_checked

def box27686_27_gram65 : Tree 12 := .split 0 0x0 1 10 (73412560012546) box27686_27_gram66 box27686_27_gram87
theorem box27686_27_gram65_checked : box27686_27_gram65.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram33_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram65_run box27686_27_gram65_left_eq box27686_27_gram65_right_eq box27686_27_gram66_checked box27686_27_gram87_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
