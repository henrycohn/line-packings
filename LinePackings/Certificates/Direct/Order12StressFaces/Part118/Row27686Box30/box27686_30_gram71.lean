module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

/-! # Gram checks for row 27686 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_30_gram71_run : box27686_30_gram35_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram35_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram35_right

private def box27686_30_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram35_right 0 0 1 10 (74785813889194) false).map Grid.toRows)
private def box27686_30_gram71_left : Option (Grid 12) := box27686_30_gram71_leftRows.map Grid.ofRows
private theorem box27686_30_gram71_left_eq : splitChild? row27686Orientation.signs box27686_30_gram35_right 0 0 1 10 (74785813889194) false = box27686_30_gram71_left := by decide +kernel

private def box27686_30_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram35_right 0 0 1 10 (74785813889194) true).map Grid.toRows)
private def box27686_30_gram71_right : Option (Grid 12) := box27686_30_gram71_rightRows.map Grid.ofRows
private theorem box27686_30_gram71_right_eq : splitChild? row27686Orientation.signs box27686_30_gram35_right 0 0 1 10 (74785813889194) true = box27686_30_gram71_right := by decide +kernel

private theorem box27686_30_gram72_run : box27686_30_gram71_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram71_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram71_left

private def box27686_30_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram71_left 0 0 1 7 (-159317358948813) false).map Grid.toRows)
private def box27686_30_gram72_left : Option (Grid 12) := box27686_30_gram72_leftRows.map Grid.ofRows
private theorem box27686_30_gram72_left_eq : splitChild? row27686Orientation.signs box27686_30_gram71_left 0 0 1 7 (-159317358948813) false = box27686_30_gram72_left := by decide +kernel

private def box27686_30_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram71_left 0 0 1 7 (-159317358948813) true).map Grid.toRows)
private def box27686_30_gram72_right : Option (Grid 12) := box27686_30_gram72_rightRows.map Grid.ofRows
private theorem box27686_30_gram72_right_eq : splitChild? row27686Orientation.signs box27686_30_gram71_left 0 0 1 7 (-159317358948813) true = box27686_30_gram72_right := by decide +kernel

private def box27686_30_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram72_left.bind (run row27686Orientation.signs 2 0x517275a1))).map Grid.toRows)
private def box27686_30_gram73_run0 : Option (Grid 12) := box27686_30_gram73_run0Rows.map Grid.ofRows
private theorem box27686_30_gram73_run0_eq : (box27686_30_gram72_left.bind (run row27686Orientation.signs 2 0x517275a1)) = box27686_30_gram73_run0 := by decide +kernel

private theorem box27686_30_gram73_run : box27686_30_gram72_left.bind (run row27686Orientation.signs 2 0x517275a1) = box27686_30_gram73_run0 :=
  box27686_30_gram73_run0_eq

def box27686_30_gram73 : Tree 12 := .close 2 0x517275a1
private theorem box27686_30_gram73_checked : box27686_30_gram73.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram72_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram73_run (by decide +kernel)

private theorem box27686_30_gram74_run : box27686_30_gram72_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram72_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram72_right

private def box27686_30_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram72_right 0 0 3 7 (-1654642292265) false).map Grid.toRows)
private def box27686_30_gram74_left : Option (Grid 12) := box27686_30_gram74_leftRows.map Grid.ofRows
private theorem box27686_30_gram74_left_eq : splitChild? row27686Orientation.signs box27686_30_gram72_right 0 0 3 7 (-1654642292265) false = box27686_30_gram74_left := by decide +kernel

private def box27686_30_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram72_right 0 0 3 7 (-1654642292265) true).map Grid.toRows)
private def box27686_30_gram74_right : Option (Grid 12) := box27686_30_gram74_rightRows.map Grid.ofRows
private theorem box27686_30_gram74_right_eq : splitChild? row27686Orientation.signs box27686_30_gram72_right 0 0 3 7 (-1654642292265) true = box27686_30_gram74_right := by decide +kernel

private theorem box27686_30_gram75_run : box27686_30_gram74_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram74_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram74_left

private def box27686_30_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram74_left 0 0 1 10 (52331092921398) false).map Grid.toRows)
private def box27686_30_gram75_left : Option (Grid 12) := box27686_30_gram75_leftRows.map Grid.ofRows
private theorem box27686_30_gram75_left_eq : splitChild? row27686Orientation.signs box27686_30_gram74_left 0 0 1 10 (52331092921398) false = box27686_30_gram75_left := by decide +kernel

private def box27686_30_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram74_left 0 0 1 10 (52331092921398) true).map Grid.toRows)
private def box27686_30_gram75_right : Option (Grid 12) := box27686_30_gram75_rightRows.map Grid.ofRows
private theorem box27686_30_gram75_right_eq : splitChild? row27686Orientation.signs box27686_30_gram74_left 0 0 1 10 (52331092921398) true = box27686_30_gram75_right := by decide +kernel

private def box27686_30_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram75_left.bind (run row27686Orientation.signs 1 0x54a1))).map Grid.toRows)
private def box27686_30_gram76_run0 : Option (Grid 12) := box27686_30_gram76_run0Rows.map Grid.ofRows
private theorem box27686_30_gram76_run0_eq : (box27686_30_gram75_left.bind (run row27686Orientation.signs 1 0x54a1)) = box27686_30_gram76_run0 := by decide +kernel

private theorem box27686_30_gram76_run : box27686_30_gram75_left.bind (run row27686Orientation.signs 1 0x54a1) = box27686_30_gram76_run0 :=
  box27686_30_gram76_run0_eq

private def box27686_30_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram76_run0 0 0 1 7 (-139506307386800) false).map Grid.toRows)
private def box27686_30_gram76_left : Option (Grid 12) := box27686_30_gram76_leftRows.map Grid.ofRows
private theorem box27686_30_gram76_left_eq : splitChild? row27686Orientation.signs box27686_30_gram76_run0 0 0 1 7 (-139506307386800) false = box27686_30_gram76_left := by decide +kernel

private def box27686_30_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram76_run0 0 0 1 7 (-139506307386800) true).map Grid.toRows)
private def box27686_30_gram76_right : Option (Grid 12) := box27686_30_gram76_rightRows.map Grid.ofRows
private theorem box27686_30_gram76_right_eq : splitChild? row27686Orientation.signs box27686_30_gram76_run0 0 0 1 7 (-139506307386800) true = box27686_30_gram76_right := by decide +kernel

private def box27686_30_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram76_left.bind (run row27686Orientation.signs 2 0x705275a1))).map Grid.toRows)
private def box27686_30_gram77_run0 : Option (Grid 12) := box27686_30_gram77_run0Rows.map Grid.ofRows
private theorem box27686_30_gram77_run0_eq : (box27686_30_gram76_left.bind (run row27686Orientation.signs 2 0x705275a1)) = box27686_30_gram77_run0 := by decide +kernel

private theorem box27686_30_gram77_run : box27686_30_gram76_left.bind (run row27686Orientation.signs 2 0x705275a1) = box27686_30_gram77_run0 :=
  box27686_30_gram77_run0_eq

def box27686_30_gram77 : Tree 12 := .close 2 0x705275a1
private theorem box27686_30_gram77_checked : box27686_30_gram77.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram76_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram77_run (by decide +kernel)

private def box27686_30_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram76_right.bind (run row27686Orientation.signs 11 0x21a7a25121a7a25121a7a25121a7437575a1a4715471))).map Grid.toRows)
private def box27686_30_gram78_run0 : Option (Grid 12) := box27686_30_gram78_run0Rows.map Grid.ofRows
private theorem box27686_30_gram78_run0_eq : (box27686_30_gram76_right.bind (run row27686Orientation.signs 11 0x21a7a25121a7a25121a7a25121a7437575a1a4715471)) = box27686_30_gram78_run0 := by decide +kernel

private theorem box27686_30_gram78_run : box27686_30_gram76_right.bind (run row27686Orientation.signs 11 0x21a7a25121a7a25121a7a25121a7437575a1a4715471) = box27686_30_gram78_run0 :=
  box27686_30_gram78_run0_eq

private def box27686_30_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram78_run0 0 0 3 7 (-13386241291612) false).map Grid.toRows)
private def box27686_30_gram78_left : Option (Grid 12) := box27686_30_gram78_leftRows.map Grid.ofRows
private theorem box27686_30_gram78_left_eq : splitChild? row27686Orientation.signs box27686_30_gram78_run0 0 0 3 7 (-13386241291612) false = box27686_30_gram78_left := by decide +kernel

private def box27686_30_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram78_run0 0 0 3 7 (-13386241291612) true).map Grid.toRows)
private def box27686_30_gram78_right : Option (Grid 12) := box27686_30_gram78_rightRows.map Grid.ofRows
private theorem box27686_30_gram78_right_eq : splitChild? row27686Orientation.signs box27686_30_gram78_run0 0 0 3 7 (-13386241291612) true = box27686_30_gram78_right := by decide +kernel

private def box27686_30_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram78_left.bind (run row27686Orientation.signs 11 0x90839873807387a1974087a39741a341914343717031))).map Grid.toRows)
private def box27686_30_gram79_run0 : Option (Grid 12) := box27686_30_gram79_run0Rows.map Grid.ofRows
private theorem box27686_30_gram79_run0_eq : (box27686_30_gram78_left.bind (run row27686Orientation.signs 11 0x90839873807387a1974087a39741a341914343717031)) = box27686_30_gram79_run0 := by decide +kernel

private theorem box27686_30_gram79_run : box27686_30_gram78_left.bind (run row27686Orientation.signs 11 0x90839873807387a1974087a39741a341914343717031) = box27686_30_gram79_run0 :=
  box27686_30_gram79_run0_eq

def box27686_30_gram79 : Tree 12 := .close 11 0x90839873807387a1974087a39741a341914343717031
private theorem box27686_30_gram79_checked : box27686_30_gram79.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram78_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram79_run (by decide +kernel)

private def box27686_30_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram78_right.bind (run row27686Orientation.signs 19 0x987387a19870974087a380a3a072a2519741a341a041403121a79173a073a3714371a2517031))).map Grid.toRows)
private def box27686_30_gram80_run0 : Option (Grid 12) := box27686_30_gram80_run0Rows.map Grid.ofRows
private theorem box27686_30_gram80_run0_eq : (box27686_30_gram78_right.bind (run row27686Orientation.signs 19 0x987387a19870974087a380a3a072a2519741a341a041403121a79173a073a3714371a2517031)) = box27686_30_gram80_run0 := by decide +kernel

private theorem box27686_30_gram80_run : box27686_30_gram78_right.bind (run row27686Orientation.signs 19 0x987387a19870974087a380a3a072a2519741a341a041403121a79173a073a3714371a2517031) = box27686_30_gram80_run0 :=
  box27686_30_gram80_run0_eq

def box27686_30_gram80 : Tree 12 := .close 19 0x987387a19870974087a380a3a072a2519741a341a041403121a79173a073a3714371a2517031
private theorem box27686_30_gram80_checked : box27686_30_gram80.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram78_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram80_run (by decide +kernel)

def box27686_30_gram78 : Tree 12 := .split 11 0x21a7a25121a7a25121a7a25121a7437575a1a4715471 3 7 (-13386241291612) box27686_30_gram79 box27686_30_gram80
private theorem box27686_30_gram78_checked : box27686_30_gram78.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram76_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram78_run box27686_30_gram78_left_eq box27686_30_gram78_right_eq box27686_30_gram79_checked box27686_30_gram80_checked

def box27686_30_gram76 : Tree 12 := .split 1 0x54a1 1 7 (-139506307386800) box27686_30_gram77 box27686_30_gram78
private theorem box27686_30_gram76_checked : box27686_30_gram76.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram75_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram76_run box27686_30_gram76_left_eq box27686_30_gram76_right_eq box27686_30_gram77_checked box27686_30_gram78_checked

private def box27686_30_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram75_right.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
private def box27686_30_gram81_run0 : Option (Grid 12) := box27686_30_gram81_run0Rows.map Grid.ofRows
private theorem box27686_30_gram81_run0_eq : (box27686_30_gram75_right.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_30_gram81_run0 := by decide +kernel

private theorem box27686_30_gram81_run : box27686_30_gram75_right.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_30_gram81_run0 :=
  box27686_30_gram81_run0_eq

private def box27686_30_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram81_run0 0 0 1 7 (-139506307386800) false).map Grid.toRows)
private def box27686_30_gram81_left : Option (Grid 12) := box27686_30_gram81_leftRows.map Grid.ofRows
private theorem box27686_30_gram81_left_eq : splitChild? row27686Orientation.signs box27686_30_gram81_run0 0 0 1 7 (-139506307386800) false = box27686_30_gram81_left := by decide +kernel

private def box27686_30_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram81_run0 0 0 1 7 (-139506307386800) true).map Grid.toRows)
private def box27686_30_gram81_right : Option (Grid 12) := box27686_30_gram81_rightRows.map Grid.ofRows
private theorem box27686_30_gram81_right_eq : splitChild? row27686Orientation.signs box27686_30_gram81_run0 0 0 1 7 (-139506307386800) true = box27686_30_gram81_right := by decide +kernel

private def box27686_30_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram81_left.bind (run row27686Orientation.signs 14 0x987387a1987087a380a3a0739073a341a04143709740a47197417031))).map Grid.toRows)
private def box27686_30_gram82_run0 : Option (Grid 12) := box27686_30_gram82_run0Rows.map Grid.ofRows
private theorem box27686_30_gram82_run0_eq : (box27686_30_gram81_left.bind (run row27686Orientation.signs 14 0x987387a1987087a380a3a0739073a341a04143709740a47197417031)) = box27686_30_gram82_run0 := by decide +kernel

private theorem box27686_30_gram82_run : box27686_30_gram81_left.bind (run row27686Orientation.signs 14 0x987387a1987087a380a3a0739073a341a04143709740a47197417031) = box27686_30_gram82_run0 :=
  box27686_30_gram82_run0_eq

def box27686_30_gram82 : Tree 12 := .close 14 0x987387a1987087a380a3a0739073a341a04143709740a47197417031
private theorem box27686_30_gram82_checked : box27686_30_gram82.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram81_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram82_run (by decide +kernel)

private def box27686_30_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram81_right.bind (run row27686Orientation.signs 14 0x81748493981084a7807387a187a3a34191434371435154a1a4717031))).map Grid.toRows)
private def box27686_30_gram83_run0 : Option (Grid 12) := box27686_30_gram83_run0Rows.map Grid.ofRows
private theorem box27686_30_gram83_run0_eq : (box27686_30_gram81_right.bind (run row27686Orientation.signs 14 0x81748493981084a7807387a187a3a34191434371435154a1a4717031)) = box27686_30_gram83_run0 := by decide +kernel

private theorem box27686_30_gram83_run : box27686_30_gram81_right.bind (run row27686Orientation.signs 14 0x81748493981084a7807387a187a3a34191434371435154a1a4717031) = box27686_30_gram83_run0 :=
  box27686_30_gram83_run0_eq

def box27686_30_gram83 : Tree 12 := .close 14 0x81748493981084a7807387a187a3a34191434371435154a1a4717031
private theorem box27686_30_gram83_checked : box27686_30_gram83.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram81_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram83_run (by decide +kernel)

def box27686_30_gram81 : Tree 12 := .split 3 0x435154a1a471 1 7 (-139506307386800) box27686_30_gram82 box27686_30_gram83
private theorem box27686_30_gram81_checked : box27686_30_gram81.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram75_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram81_run box27686_30_gram81_left_eq box27686_30_gram81_right_eq box27686_30_gram82_checked box27686_30_gram83_checked

def box27686_30_gram75 : Tree 12 := .split 0 0x0 1 10 (52331092921398) box27686_30_gram76 box27686_30_gram81
private theorem box27686_30_gram75_checked : box27686_30_gram75.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram74_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram75_run box27686_30_gram75_left_eq box27686_30_gram75_right_eq box27686_30_gram76_checked box27686_30_gram81_checked

private def box27686_30_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram74_right.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
private def box27686_30_gram84_run0 : Option (Grid 12) := box27686_30_gram84_run0Rows.map Grid.ofRows
private theorem box27686_30_gram84_run0_eq : (box27686_30_gram74_right.bind (run row27686Orientation.signs 1 0x9173)) = box27686_30_gram84_run0 := by decide +kernel

private theorem box27686_30_gram84_run : box27686_30_gram74_right.bind (run row27686Orientation.signs 1 0x9173) = box27686_30_gram84_run0 :=
  box27686_30_gram84_run0_eq

private def box27686_30_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram84_run0 0 0 1 10 (52331092921398) false).map Grid.toRows)
private def box27686_30_gram84_left : Option (Grid 12) := box27686_30_gram84_leftRows.map Grid.ofRows
private theorem box27686_30_gram84_left_eq : splitChild? row27686Orientation.signs box27686_30_gram84_run0 0 0 1 10 (52331092921398) false = box27686_30_gram84_left := by decide +kernel

private def box27686_30_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram84_run0 0 0 1 10 (52331092921398) true).map Grid.toRows)
private def box27686_30_gram84_right : Option (Grid 12) := box27686_30_gram84_rightRows.map Grid.ofRows
private theorem box27686_30_gram84_right_eq : splitChild? row27686Orientation.signs box27686_30_gram84_run0 0 0 1 10 (52331092921398) true = box27686_30_gram84_right := by decide +kernel

private def box27686_30_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram84_left.bind (run row27686Orientation.signs 5 0x76536320321021a775a1))).map Grid.toRows)
private def box27686_30_gram85_run0 : Option (Grid 12) := box27686_30_gram85_run0Rows.map Grid.ofRows
private theorem box27686_30_gram85_run0_eq : (box27686_30_gram84_left.bind (run row27686Orientation.signs 5 0x76536320321021a775a1)) = box27686_30_gram85_run0 := by decide +kernel

private theorem box27686_30_gram85_run : box27686_30_gram84_left.bind (run row27686Orientation.signs 5 0x76536320321021a775a1) = box27686_30_gram85_run0 :=
  box27686_30_gram85_run0_eq

private def box27686_30_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram85_run0 0 0 1 7 (-139506307386800) false).map Grid.toRows)
private def box27686_30_gram85_left : Option (Grid 12) := box27686_30_gram85_leftRows.map Grid.ofRows
private theorem box27686_30_gram85_left_eq : splitChild? row27686Orientation.signs box27686_30_gram85_run0 0 0 1 7 (-139506307386800) false = box27686_30_gram85_left := by decide +kernel

private def box27686_30_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram85_run0 0 0 1 7 (-139506307386800) true).map Grid.toRows)
private def box27686_30_gram85_right : Option (Grid 12) := box27686_30_gram85_rightRows.map Grid.ofRows
private theorem box27686_30_gram85_right_eq : splitChild? row27686Orientation.signs box27686_30_gram85_run0 0 0 1 7 (-139506307386800) true = box27686_30_gram85_right := by decide +kernel

private def box27686_30_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram85_left.bind (run row27686Orientation.signs 2 0x705275a1))).map Grid.toRows)
private def box27686_30_gram86_run0 : Option (Grid 12) := box27686_30_gram86_run0Rows.map Grid.ofRows
private theorem box27686_30_gram86_run0_eq : (box27686_30_gram85_left.bind (run row27686Orientation.signs 2 0x705275a1)) = box27686_30_gram86_run0 := by decide +kernel

private theorem box27686_30_gram86_run : box27686_30_gram85_left.bind (run row27686Orientation.signs 2 0x705275a1) = box27686_30_gram86_run0 :=
  box27686_30_gram86_run0_eq

def box27686_30_gram86 : Tree 12 := .close 2 0x705275a1
private theorem box27686_30_gram86_checked : box27686_30_gram86.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram85_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram86_run (by decide +kernel)

private def box27686_30_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram85_right.bind (run row27686Orientation.signs 23 0x87418490984084a78493807387a187a3a34143714375756363706320321021a763757653607275a1a47154717031))).map Grid.toRows)
private def box27686_30_gram87_run0 : Option (Grid 12) := box27686_30_gram87_run0Rows.map Grid.ofRows
private theorem box27686_30_gram87_run0_eq : (box27686_30_gram85_right.bind (run row27686Orientation.signs 23 0x87418490984084a78493807387a187a3a34143714375756363706320321021a763757653607275a1a47154717031)) = box27686_30_gram87_run0 := by decide +kernel

private theorem box27686_30_gram87_run : box27686_30_gram85_right.bind (run row27686Orientation.signs 23 0x87418490984084a78493807387a187a3a34143714375756363706320321021a763757653607275a1a47154717031) = box27686_30_gram87_run0 :=
  box27686_30_gram87_run0_eq

def box27686_30_gram87 : Tree 12 := .close 23 0x87418490984084a78493807387a187a3a34143714375756363706320321021a763757653607275a1a47154717031
private theorem box27686_30_gram87_checked : box27686_30_gram87.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram85_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram87_run (by decide +kernel)

def box27686_30_gram85 : Tree 12 := .split 5 0x76536320321021a775a1 1 7 (-139506307386800) box27686_30_gram86 box27686_30_gram87
private theorem box27686_30_gram85_checked : box27686_30_gram85.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram84_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram85_run box27686_30_gram85_left_eq box27686_30_gram85_right_eq box27686_30_gram86_checked box27686_30_gram87_checked

private theorem box27686_30_gram88_run : box27686_30_gram84_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram84_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram84_right

private def box27686_30_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram84_right 0 0 1 7 (-139506307386800) false).map Grid.toRows)
private def box27686_30_gram88_left : Option (Grid 12) := box27686_30_gram88_leftRows.map Grid.ofRows
private theorem box27686_30_gram88_left_eq : splitChild? row27686Orientation.signs box27686_30_gram84_right 0 0 1 7 (-139506307386800) false = box27686_30_gram88_left := by decide +kernel

private def box27686_30_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram84_right 0 0 1 7 (-139506307386800) true).map Grid.toRows)
private def box27686_30_gram88_right : Option (Grid 12) := box27686_30_gram88_rightRows.map Grid.ofRows
private theorem box27686_30_gram88_right_eq : splitChild? row27686Orientation.signs box27686_30_gram84_right 0 0 1 7 (-139506307386800) true = box27686_30_gram88_right := by decide +kernel

private def box27686_30_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram88_left.bind (run row27686Orientation.signs 13 0x987387a19870974087a380a3a073a3414370a471437197417031))).map Grid.toRows)
private def box27686_30_gram89_run0 : Option (Grid 12) := box27686_30_gram89_run0Rows.map Grid.ofRows
private theorem box27686_30_gram89_run0_eq : (box27686_30_gram88_left.bind (run row27686Orientation.signs 13 0x987387a19870974087a380a3a073a3414370a471437197417031)) = box27686_30_gram89_run0 := by decide +kernel

private theorem box27686_30_gram89_run : box27686_30_gram88_left.bind (run row27686Orientation.signs 13 0x987387a19870974087a380a3a073a3414370a471437197417031) = box27686_30_gram89_run0 :=
  box27686_30_gram89_run0_eq

def box27686_30_gram89 : Tree 12 := .close 13 0x987387a19870974087a380a3a073a3414370a471437197417031
private theorem box27686_30_gram89_checked : box27686_30_gram89.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram88_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram89_run (by decide +kernel)

private def box27686_30_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram88_right.bind (run row27686Orientation.signs 21 0x874184908190981091749783807387a19871974087a3a3414031917343714351974054a1a47197417031))).map Grid.toRows)
private def box27686_30_gram90_run0 : Option (Grid 12) := box27686_30_gram90_run0Rows.map Grid.ofRows
private theorem box27686_30_gram90_run0_eq : (box27686_30_gram88_right.bind (run row27686Orientation.signs 21 0x874184908190981091749783807387a19871974087a3a3414031917343714351974054a1a47197417031)) = box27686_30_gram90_run0 := by decide +kernel

private theorem box27686_30_gram90_run : box27686_30_gram88_right.bind (run row27686Orientation.signs 21 0x874184908190981091749783807387a19871974087a3a3414031917343714351974054a1a47197417031) = box27686_30_gram90_run0 :=
  box27686_30_gram90_run0_eq

def box27686_30_gram90 : Tree 12 := .close 21 0x874184908190981091749783807387a19871974087a3a3414031917343714351974054a1a47197417031
private theorem box27686_30_gram90_checked : box27686_30_gram90.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram88_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram90_run (by decide +kernel)

def box27686_30_gram88 : Tree 12 := .split 0 0x0 1 7 (-139506307386800) box27686_30_gram89 box27686_30_gram90
private theorem box27686_30_gram88_checked : box27686_30_gram88.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram84_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram88_run box27686_30_gram88_left_eq box27686_30_gram88_right_eq box27686_30_gram89_checked box27686_30_gram90_checked

def box27686_30_gram84 : Tree 12 := .split 1 0x9173 1 10 (52331092921398) box27686_30_gram85 box27686_30_gram88
private theorem box27686_30_gram84_checked : box27686_30_gram84.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram74_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram84_run box27686_30_gram84_left_eq box27686_30_gram84_right_eq box27686_30_gram85_checked box27686_30_gram88_checked

def box27686_30_gram74 : Tree 12 := .split 0 0x0 3 7 (-1654642292265) box27686_30_gram75 box27686_30_gram84
private theorem box27686_30_gram74_checked : box27686_30_gram74.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram72_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram74_run box27686_30_gram74_left_eq box27686_30_gram74_right_eq box27686_30_gram75_checked box27686_30_gram84_checked

def box27686_30_gram72 : Tree 12 := .split 0 0x0 1 7 (-159317358948813) box27686_30_gram73 box27686_30_gram74
private theorem box27686_30_gram72_checked : box27686_30_gram72.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram71_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram72_run box27686_30_gram72_left_eq box27686_30_gram72_right_eq box27686_30_gram73_checked box27686_30_gram74_checked

private theorem box27686_30_gram91_run : box27686_30_gram71_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram71_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram71_right

private def box27686_30_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram71_right 0 0 1 7 (-159317358948813) false).map Grid.toRows)
private def box27686_30_gram91_left : Option (Grid 12) := box27686_30_gram91_leftRows.map Grid.ofRows
private theorem box27686_30_gram91_left_eq : splitChild? row27686Orientation.signs box27686_30_gram71_right 0 0 1 7 (-159317358948813) false = box27686_30_gram91_left := by decide +kernel

private def box27686_30_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram71_right 0 0 1 7 (-159317358948813) true).map Grid.toRows)
private def box27686_30_gram91_right : Option (Grid 12) := box27686_30_gram91_rightRows.map Grid.ofRows
private theorem box27686_30_gram91_right_eq : splitChild? row27686Orientation.signs box27686_30_gram71_right 0 0 1 7 (-159317358948813) true = box27686_30_gram91_right := by decide +kernel

private def box27686_30_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram91_left.bind (run row27686Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27686_30_gram92_run0 : Option (Grid 12) := box27686_30_gram92_run0Rows.map Grid.ofRows
private theorem box27686_30_gram92_run0_eq : (box27686_30_gram91_left.bind (run row27686Orientation.signs 2 0x31203271)) = box27686_30_gram92_run0 := by decide +kernel

private theorem box27686_30_gram92_run : box27686_30_gram91_left.bind (run row27686Orientation.signs 2 0x31203271) = box27686_30_gram92_run0 :=
  box27686_30_gram92_run0_eq

def box27686_30_gram92 : Tree 12 := .close 2 0x31203271
private theorem box27686_30_gram92_checked : box27686_30_gram92.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram91_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram92_run (by decide +kernel)

private def box27686_30_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram91_right.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_30_gram93_run0 : Option (Grid 12) := box27686_30_gram93_run0Rows.map Grid.ofRows
private theorem box27686_30_gram93_run0_eq : (box27686_30_gram91_right.bind (run row27686Orientation.signs 1 0xa471)) = box27686_30_gram93_run0 := by decide +kernel

private theorem box27686_30_gram93_run : box27686_30_gram91_right.bind (run row27686Orientation.signs 1 0xa471) = box27686_30_gram93_run0 :=
  box27686_30_gram93_run0_eq

private def box27686_30_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram93_run0 0 0 3 7 (-1654642292265) false).map Grid.toRows)
private def box27686_30_gram93_left : Option (Grid 12) := box27686_30_gram93_leftRows.map Grid.ofRows
private theorem box27686_30_gram93_left_eq : splitChild? row27686Orientation.signs box27686_30_gram93_run0 0 0 3 7 (-1654642292265) false = box27686_30_gram93_left := by decide +kernel

private def box27686_30_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram93_run0 0 0 3 7 (-1654642292265) true).map Grid.toRows)
private def box27686_30_gram93_right : Option (Grid 12) := box27686_30_gram93_rightRows.map Grid.ofRows
private theorem box27686_30_gram93_right_eq : splitChild? row27686Orientation.signs box27686_30_gram93_run0 0 0 3 7 (-1654642292265) true = box27686_30_gram93_right := by decide +kernel

private def box27686_30_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram93_left.bind (run row27686Orientation.signs 1 0x8073))).map Grid.toRows)
private def box27686_30_gram94_run0 : Option (Grid 12) := box27686_30_gram94_run0Rows.map Grid.ofRows
private theorem box27686_30_gram94_run0_eq : (box27686_30_gram93_left.bind (run row27686Orientation.signs 1 0x8073)) = box27686_30_gram94_run0 := by decide +kernel

private theorem box27686_30_gram94_run : box27686_30_gram93_left.bind (run row27686Orientation.signs 1 0x8073) = box27686_30_gram94_run0 :=
  box27686_30_gram94_run0_eq

private def box27686_30_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram94_run0 0 0 1 10 (97240534856990) false).map Grid.toRows)
private def box27686_30_gram94_left : Option (Grid 12) := box27686_30_gram94_leftRows.map Grid.ofRows
private theorem box27686_30_gram94_left_eq : splitChild? row27686Orientation.signs box27686_30_gram94_run0 0 0 1 10 (97240534856990) false = box27686_30_gram94_left := by decide +kernel

private def box27686_30_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram94_run0 0 0 1 10 (97240534856990) true).map Grid.toRows)
private def box27686_30_gram94_right : Option (Grid 12) := box27686_30_gram94_rightRows.map Grid.ofRows
private theorem box27686_30_gram94_right_eq : splitChild? row27686Orientation.signs box27686_30_gram94_run0 0 0 1 10 (97240534856990) true = box27686_30_gram94_right := by decide +kernel

private def box27686_30_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram94_left.bind (run row27686Orientation.signs 4 0x435154a1a471a941))).map Grid.toRows)
private def box27686_30_gram95_run0 : Option (Grid 12) := box27686_30_gram95_run0Rows.map Grid.ofRows
private theorem box27686_30_gram95_run0_eq : (box27686_30_gram94_left.bind (run row27686Orientation.signs 4 0x435154a1a471a941)) = box27686_30_gram95_run0 := by decide +kernel

private theorem box27686_30_gram95_run : box27686_30_gram94_left.bind (run row27686Orientation.signs 4 0x435154a1a471a941) = box27686_30_gram95_run0 :=
  box27686_30_gram95_run0_eq

private def box27686_30_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram95_run0 0 0 1 7 (-139506307386800) false).map Grid.toRows)
private def box27686_30_gram95_left : Option (Grid 12) := box27686_30_gram95_leftRows.map Grid.ofRows
private theorem box27686_30_gram95_left_eq : splitChild? row27686Orientation.signs box27686_30_gram95_run0 0 0 1 7 (-139506307386800) false = box27686_30_gram95_left := by decide +kernel

private def box27686_30_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram95_run0 0 0 1 7 (-139506307386800) true).map Grid.toRows)
private def box27686_30_gram95_right : Option (Grid 12) := box27686_30_gram95_rightRows.map Grid.ofRows
private theorem box27686_30_gram95_right_eq : splitChild? row27686Orientation.signs box27686_30_gram95_run0 0 0 1 7 (-139506307386800) true = box27686_30_gram95_right := by decide +kernel

private def box27686_30_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram95_left.bind (run row27686Orientation.signs 23 0x87a187a0873073a880a7a0948793a98380739870974087a380a3a0739073a341a04140319740a471437197417031))).map Grid.toRows)
private def box27686_30_gram96_run0 : Option (Grid 12) := box27686_30_gram96_run0Rows.map Grid.ofRows
private theorem box27686_30_gram96_run0_eq : (box27686_30_gram95_left.bind (run row27686Orientation.signs 23 0x87a187a0873073a880a7a0948793a98380739870974087a380a3a0739073a341a04140319740a471437197417031)) = box27686_30_gram96_run0 := by decide +kernel

private theorem box27686_30_gram96_run : box27686_30_gram95_left.bind (run row27686Orientation.signs 23 0x87a187a0873073a880a7a0948793a98380739870974087a380a3a0739073a341a04140319740a471437197417031) = box27686_30_gram96_run0 :=
  box27686_30_gram96_run0_eq

def box27686_30_gram96 : Tree 12 := .close 23 0x87a187a0873073a880a7a0948793a98380739870974087a380a3a0739073a341a04140319740a471437197417031
private theorem box27686_30_gram96_checked : box27686_30_gram96.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram95_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram96_run (by decide +kernel)

private def box27686_30_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram95_right.bind (run row27686Orientation.signs 9 0x974087a39741a34140319143a47143717031))).map Grid.toRows)
private def box27686_30_gram97_run0 : Option (Grid 12) := box27686_30_gram97_run0Rows.map Grid.ofRows
private theorem box27686_30_gram97_run0_eq : (box27686_30_gram95_right.bind (run row27686Orientation.signs 9 0x974087a39741a34140319143a47143717031)) = box27686_30_gram97_run0 := by decide +kernel

private theorem box27686_30_gram97_run : box27686_30_gram95_right.bind (run row27686Orientation.signs 9 0x974087a39741a34140319143a47143717031) = box27686_30_gram97_run0 :=
  box27686_30_gram97_run0_eq

private def box27686_30_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram97_run0 0 0 3 7 (-13386241291612) false).map Grid.toRows)
private def box27686_30_gram97_left : Option (Grid 12) := box27686_30_gram97_leftRows.map Grid.ofRows
private theorem box27686_30_gram97_left_eq : splitChild? row27686Orientation.signs box27686_30_gram97_run0 0 0 3 7 (-13386241291612) false = box27686_30_gram97_left := by decide +kernel

private def box27686_30_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram97_run0 0 0 3 7 (-13386241291612) true).map Grid.toRows)
private def box27686_30_gram97_right : Option (Grid 12) := box27686_30_gram97_rightRows.map Grid.ofRows
private theorem box27686_30_gram97_right_eq : splitChild? row27686Orientation.signs box27686_30_gram97_run0 0 0 3 7 (-13386241291612) true = box27686_30_gram97_right := by decide +kernel

private def box27686_30_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram97_left.bind (run row27686Orientation.signs 10 0x81748493987387a198108173807387a187a34371))).map Grid.toRows)
private def box27686_30_gram98_run0 : Option (Grid 12) := box27686_30_gram98_run0Rows.map Grid.ofRows
private theorem box27686_30_gram98_run0_eq : (box27686_30_gram97_left.bind (run row27686Orientation.signs 10 0x81748493987387a198108173807387a187a34371)) = box27686_30_gram98_run0 := by decide +kernel

private theorem box27686_30_gram98_run : box27686_30_gram97_left.bind (run row27686Orientation.signs 10 0x81748493987387a198108173807387a187a34371) = box27686_30_gram98_run0 :=
  box27686_30_gram98_run0_eq

def box27686_30_gram98 : Tree 12 := .close 10 0x81748493987387a198108173807387a187a34371
private theorem box27686_30_gram98_checked : box27686_30_gram98.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram97_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram98_run (by decide +kernel)

private def box27686_30_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram97_right.bind (run row27686Orientation.signs 18 0x87a1874184908190981084a7917497839073807387a19870974087a390738073a3717031))).map Grid.toRows)
private def box27686_30_gram99_run0 : Option (Grid 12) := box27686_30_gram99_run0Rows.map Grid.ofRows
private theorem box27686_30_gram99_run0_eq : (box27686_30_gram97_right.bind (run row27686Orientation.signs 18 0x87a1874184908190981084a7917497839073807387a19870974087a390738073a3717031)) = box27686_30_gram99_run0 := by decide +kernel

private theorem box27686_30_gram99_run : box27686_30_gram97_right.bind (run row27686Orientation.signs 18 0x87a1874184908190981084a7917497839073807387a19870974087a390738073a3717031) = box27686_30_gram99_run0 :=
  box27686_30_gram99_run0_eq

def box27686_30_gram99 : Tree 12 := .close 18 0x87a1874184908190981084a7917497839073807387a19870974087a390738073a3717031
private theorem box27686_30_gram99_checked : box27686_30_gram99.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram97_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram99_run (by decide +kernel)

def box27686_30_gram97 : Tree 12 := .split 9 0x974087a39741a34140319143a47143717031 3 7 (-13386241291612) box27686_30_gram98 box27686_30_gram99
private theorem box27686_30_gram97_checked : box27686_30_gram97.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram95_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram97_run box27686_30_gram97_left_eq box27686_30_gram97_right_eq box27686_30_gram98_checked box27686_30_gram99_checked

def box27686_30_gram95 : Tree 12 := .split 4 0x435154a1a471a941 1 7 (-139506307386800) box27686_30_gram96 box27686_30_gram97
private theorem box27686_30_gram95_checked : box27686_30_gram95.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram94_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram95_run box27686_30_gram95_left_eq box27686_30_gram95_right_eq box27686_30_gram96_checked box27686_30_gram97_checked

private def box27686_30_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram94_right.bind (run row27686Orientation.signs 4 0x437575a154a1a941))).map Grid.toRows)
private def box27686_30_gram100_run0 : Option (Grid 12) := box27686_30_gram100_run0Rows.map Grid.ofRows
private theorem box27686_30_gram100_run0_eq : (box27686_30_gram94_right.bind (run row27686Orientation.signs 4 0x437575a154a1a941)) = box27686_30_gram100_run0 := by decide +kernel

private theorem box27686_30_gram100_run : box27686_30_gram94_right.bind (run row27686Orientation.signs 4 0x437575a154a1a941) = box27686_30_gram100_run0 :=
  box27686_30_gram100_run0_eq

private def box27686_30_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram100_run0 0 0 1 7 (-139506307386800) false).map Grid.toRows)
private def box27686_30_gram100_left : Option (Grid 12) := box27686_30_gram100_leftRows.map Grid.ofRows
private theorem box27686_30_gram100_left_eq : splitChild? row27686Orientation.signs box27686_30_gram100_run0 0 0 1 7 (-139506307386800) false = box27686_30_gram100_left := by decide +kernel

private def box27686_30_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram100_run0 0 0 1 7 (-139506307386800) true).map Grid.toRows)
private def box27686_30_gram100_right : Option (Grid 12) := box27686_30_gram100_rightRows.map Grid.ofRows
private theorem box27686_30_gram100_right_eq : splitChild? row27686Orientation.signs box27686_30_gram100_run0 0 0 1 7 (-139506307386800) true = box27686_30_gram100_right := by decide +kernel

private def box27686_30_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram100_left.bind (run row27686Orientation.signs 11 0xa051a341a041504140319740a4715471437197417031))).map Grid.toRows)
private def box27686_30_gram101_run0 : Option (Grid 12) := box27686_30_gram101_run0Rows.map Grid.ofRows
private theorem box27686_30_gram101_run0_eq : (box27686_30_gram100_left.bind (run row27686Orientation.signs 11 0xa051a341a041504140319740a4715471437197417031)) = box27686_30_gram101_run0 := by decide +kernel

private theorem box27686_30_gram101_run : box27686_30_gram100_left.bind (run row27686Orientation.signs 11 0xa051a341a041504140319740a4715471437197417031) = box27686_30_gram101_run0 :=
  box27686_30_gram101_run0_eq

private def box27686_30_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram101_run0 0 0 3 7 (-13386241291612) false).map Grid.toRows)
private def box27686_30_gram101_left : Option (Grid 12) := box27686_30_gram101_leftRows.map Grid.ofRows
private theorem box27686_30_gram101_left_eq : splitChild? row27686Orientation.signs box27686_30_gram101_run0 0 0 3 7 (-13386241291612) false = box27686_30_gram101_left := by decide +kernel

private def box27686_30_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram101_run0 0 0 3 7 (-13386241291612) true).map Grid.toRows)
private def box27686_30_gram101_right : Option (Grid 12) := box27686_30_gram101_rightRows.map Grid.ofRows
private theorem box27686_30_gram101_right_eq : splitChild? row27686Orientation.signs box27686_30_gram101_run0 0 0 3 7 (-13386241291612) true = box27686_30_gram101_right := by decide +kernel

private def box27686_30_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram101_left.bind (run row27686Orientation.signs 6 0x9870974087a380a390737031))).map Grid.toRows)
private def box27686_30_gram102_run0 : Option (Grid 12) := box27686_30_gram102_run0Rows.map Grid.ofRows
private theorem box27686_30_gram102_run0_eq : (box27686_30_gram101_left.bind (run row27686Orientation.signs 6 0x9870974087a380a390737031)) = box27686_30_gram102_run0 := by decide +kernel

private theorem box27686_30_gram102_run : box27686_30_gram101_left.bind (run row27686Orientation.signs 6 0x9870974087a380a390737031) = box27686_30_gram102_run0 :=
  box27686_30_gram102_run0_eq

private def box27686_30_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram102_run0 0 0 1 10 (108467895340888) false).map Grid.toRows)
private def box27686_30_gram102_left : Option (Grid 12) := box27686_30_gram102_leftRows.map Grid.ofRows
private theorem box27686_30_gram102_left_eq : splitChild? row27686Orientation.signs box27686_30_gram102_run0 0 0 1 10 (108467895340888) false = box27686_30_gram102_left := by decide +kernel

private def box27686_30_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram102_run0 0 0 1 10 (108467895340888) true).map Grid.toRows)
private def box27686_30_gram102_right : Option (Grid 12) := box27686_30_gram102_rightRows.map Grid.ofRows
private theorem box27686_30_gram102_right_eq : splitChild? row27686Orientation.signs box27686_30_gram102_run0 0 0 1 10 (108467895340888) true = box27686_30_gram102_right := by decide +kernel

private def box27686_30_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram102_left.bind (run row27686Orientation.signs 5 0x987387a1987087a3a341))).map Grid.toRows)
private def box27686_30_gram103_run0 : Option (Grid 12) := box27686_30_gram103_run0Rows.map Grid.ofRows
private theorem box27686_30_gram103_run0_eq : (box27686_30_gram102_left.bind (run row27686Orientation.signs 5 0x987387a1987087a3a341)) = box27686_30_gram103_run0 := by decide +kernel

private theorem box27686_30_gram103_run : box27686_30_gram102_left.bind (run row27686Orientation.signs 5 0x987387a1987087a3a341) = box27686_30_gram103_run0 :=
  box27686_30_gram103_run0_eq

def box27686_30_gram103 : Tree 12 := .close 5 0x987387a1987087a3a341
private theorem box27686_30_gram103_checked : box27686_30_gram103.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram102_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram103_run (by decide +kernel)

private def box27686_30_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram102_right.bind (run row27686Orientation.signs 13 0xa094a983a341a4909870a94087a380a3a983a471a051a341a041))).map Grid.toRows)
private def box27686_30_gram104_run0 : Option (Grid 12) := box27686_30_gram104_run0Rows.map Grid.ofRows
private theorem box27686_30_gram104_run0_eq : (box27686_30_gram102_right.bind (run row27686Orientation.signs 13 0xa094a983a341a4909870a94087a380a3a983a471a051a341a041)) = box27686_30_gram104_run0 := by decide +kernel

private theorem box27686_30_gram104_run : box27686_30_gram102_right.bind (run row27686Orientation.signs 13 0xa094a983a341a4909870a94087a380a3a983a471a051a341a041) = box27686_30_gram104_run0 :=
  box27686_30_gram104_run0_eq

def box27686_30_gram104 : Tree 12 := .close 13 0xa094a983a341a4909870a94087a380a3a983a471a051a341a041
private theorem box27686_30_gram104_checked : box27686_30_gram104.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram102_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram104_run (by decide +kernel)

def box27686_30_gram102 : Tree 12 := .split 6 0x9870974087a380a390737031 1 10 (108467895340888) box27686_30_gram103 box27686_30_gram104
private theorem box27686_30_gram102_checked : box27686_30_gram102.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram101_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram102_run box27686_30_gram102_left_eq box27686_30_gram102_right_eq box27686_30_gram103_checked box27686_30_gram104_checked

private def box27686_30_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram101_right.bind (run row27686Orientation.signs 29 0x73a88793a341a490987073a887a38793a9838073a341a490987087a3a9838073a341a49098708793a9839870a94090738073974087a390737031))).map Grid.toRows)
private def box27686_30_gram105_run0 : Option (Grid 12) := box27686_30_gram105_run0Rows.map Grid.ofRows
private theorem box27686_30_gram105_run0_eq : (box27686_30_gram101_right.bind (run row27686Orientation.signs 29 0x73a88793a341a490987073a887a38793a9838073a341a490987087a3a9838073a341a49098708793a9839870a94090738073974087a390737031)) = box27686_30_gram105_run0 := by decide +kernel

private theorem box27686_30_gram105_run : box27686_30_gram101_right.bind (run row27686Orientation.signs 29 0x73a88793a341a490987073a887a38793a9838073a341a490987087a3a9838073a341a49098708793a9839870a94090738073974087a390737031) = box27686_30_gram105_run0 :=
  box27686_30_gram105_run0_eq

def box27686_30_gram105 : Tree 12 := .close 29 0x73a88793a341a490987073a887a38793a9838073a341a490987087a3a9838073a341a49098708793a9839870a94090738073974087a390737031
private theorem box27686_30_gram105_checked : box27686_30_gram105.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram101_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram105_run (by decide +kernel)

def box27686_30_gram101 : Tree 12 := .split 11 0xa051a341a041504140319740a4715471437197417031 3 7 (-13386241291612) box27686_30_gram102 box27686_30_gram105
private theorem box27686_30_gram101_checked : box27686_30_gram101.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram100_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram101_run box27686_30_gram101_left_eq box27686_30_gram101_right_eq box27686_30_gram102_checked box27686_30_gram105_checked

private def box27686_30_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram100_right.bind (run row27686Orientation.signs 6 0x97314031914375a1a4714371))).map Grid.toRows)
private def box27686_30_gram106_run0 : Option (Grid 12) := box27686_30_gram106_run0Rows.map Grid.ofRows
private theorem box27686_30_gram106_run0_eq : (box27686_30_gram100_right.bind (run row27686Orientation.signs 6 0x97314031914375a1a4714371)) = box27686_30_gram106_run0 := by decide +kernel

private theorem box27686_30_gram106_run : box27686_30_gram100_right.bind (run row27686Orientation.signs 6 0x97314031914375a1a4714371) = box27686_30_gram106_run0 :=
  box27686_30_gram106_run0_eq

private def box27686_30_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram106_run0 0 0 3 7 (-13386241291612) false).map Grid.toRows)
private def box27686_30_gram106_left : Option (Grid 12) := box27686_30_gram106_leftRows.map Grid.ofRows
private theorem box27686_30_gram106_left_eq : splitChild? row27686Orientation.signs box27686_30_gram106_run0 0 0 3 7 (-13386241291612) false = box27686_30_gram106_left := by decide +kernel

private def box27686_30_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram106_run0 0 0 3 7 (-13386241291612) true).map Grid.toRows)
private def box27686_30_gram106_right : Option (Grid 12) := box27686_30_gram106_rightRows.map Grid.ofRows
private theorem box27686_30_gram106_right_eq : splitChild? row27686Orientation.signs box27686_30_gram106_run0 0 0 3 7 (-13386241291612) true = box27686_30_gram106_right := by decide +kernel

private def box27686_30_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram106_left.bind (run row27686Orientation.signs 6 0x907380739173974043717031))).map Grid.toRows)
private def box27686_30_gram107_run0 : Option (Grid 12) := box27686_30_gram107_run0Rows.map Grid.ofRows
private theorem box27686_30_gram107_run0_eq : (box27686_30_gram106_left.bind (run row27686Orientation.signs 6 0x907380739173974043717031)) = box27686_30_gram107_run0 := by decide +kernel

private theorem box27686_30_gram107_run : box27686_30_gram106_left.bind (run row27686Orientation.signs 6 0x907380739173974043717031) = box27686_30_gram107_run0 :=
  box27686_30_gram107_run0_eq

private def box27686_30_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram107_run0 0 0 1 10 (108467895340888) false).map Grid.toRows)
private def box27686_30_gram107_left : Option (Grid 12) := box27686_30_gram107_leftRows.map Grid.ofRows
private theorem box27686_30_gram107_left_eq : splitChild? row27686Orientation.signs box27686_30_gram107_run0 0 0 1 10 (108467895340888) false = box27686_30_gram107_left := by decide +kernel

private def box27686_30_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram107_run0 0 0 1 10 (108467895340888) true).map Grid.toRows)
private def box27686_30_gram107_right : Option (Grid 12) := box27686_30_gram107_rightRows.map Grid.ofRows
private theorem box27686_30_gram107_right_eq : splitChild? row27686Orientation.signs box27686_30_gram107_run0 0 0 1 10 (108467895340888) true = box27686_30_gram107_right := by decide +kernel

private def box27686_30_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram107_left.bind (run row27686Orientation.signs 16 0x80a4a0948493a9839873807387a18091a341987087a380a3a083a471a341a041))).map Grid.toRows)
private def box27686_30_gram108_run0 : Option (Grid 12) := box27686_30_gram108_run0Rows.map Grid.ofRows
private theorem box27686_30_gram108_run0_eq : (box27686_30_gram107_left.bind (run row27686Orientation.signs 16 0x80a4a0948493a9839873807387a18091a341987087a380a3a083a471a341a041)) = box27686_30_gram108_run0 := by decide +kernel

private theorem box27686_30_gram108_run : box27686_30_gram107_left.bind (run row27686Orientation.signs 16 0x80a4a0948493a9839873807387a18091a341987087a380a3a083a471a341a041) = box27686_30_gram108_run0 :=
  box27686_30_gram108_run0_eq

def box27686_30_gram108 : Tree 12 := .close 16 0x80a4a0948493a9839873807387a18091a341987087a380a3a083a471a341a041
private theorem box27686_30_gram108_checked : box27686_30_gram108.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram107_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram108_run (by decide +kernel)

private def box27686_30_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram107_right.bind (run row27686Orientation.signs 11 0x73a887939873987087a380a3a0738091a341a041a471))).map Grid.toRows)
private def box27686_30_gram109_run0 : Option (Grid 12) := box27686_30_gram109_run0Rows.map Grid.ofRows
private theorem box27686_30_gram109_run0_eq : (box27686_30_gram107_right.bind (run row27686Orientation.signs 11 0x73a887939873987087a380a3a0738091a341a041a471)) = box27686_30_gram109_run0 := by decide +kernel

private theorem box27686_30_gram109_run : box27686_30_gram107_right.bind (run row27686Orientation.signs 11 0x73a887939873987087a380a3a0738091a341a041a471) = box27686_30_gram109_run0 :=
  box27686_30_gram109_run0_eq

def box27686_30_gram109 : Tree 12 := .close 11 0x73a887939873987087a380a3a0738091a341a041a471
private theorem box27686_30_gram109_checked : box27686_30_gram109.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram107_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram109_run (by decide +kernel)

def box27686_30_gram107 : Tree 12 := .split 6 0x907380739173974043717031 1 10 (108467895340888) box27686_30_gram108 box27686_30_gram109
private theorem box27686_30_gram107_checked : box27686_30_gram107.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram106_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram107_run box27686_30_gram107_left_eq box27686_30_gram107_right_eq box27686_30_gram108_checked box27686_30_gram109_checked

private def box27686_30_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram106_right.bind (run row27686Orientation.signs 5 0x97409073974050737031))).map Grid.toRows)
private def box27686_30_gram110_run0 : Option (Grid 12) := box27686_30_gram110_run0Rows.map Grid.ofRows
private theorem box27686_30_gram110_run0_eq : (box27686_30_gram106_right.bind (run row27686Orientation.signs 5 0x97409073974050737031)) = box27686_30_gram110_run0 := by decide +kernel

private theorem box27686_30_gram110_run : box27686_30_gram106_right.bind (run row27686Orientation.signs 5 0x97409073974050737031) = box27686_30_gram110_run0 :=
  box27686_30_gram110_run0_eq

private def box27686_30_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram110_run0 0 0 1 10 (108467895340888) false).map Grid.toRows)
private def box27686_30_gram110_left : Option (Grid 12) := box27686_30_gram110_leftRows.map Grid.ofRows
private theorem box27686_30_gram110_left_eq : splitChild? row27686Orientation.signs box27686_30_gram110_run0 0 0 1 10 (108467895340888) false = box27686_30_gram110_left := by decide +kernel

private def box27686_30_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram110_run0 0 0 1 10 (108467895340888) true).map Grid.toRows)
private def box27686_30_gram110_right : Option (Grid 12) := box27686_30_gram110_rightRows.map Grid.ofRows
private theorem box27686_30_gram110_right_eq : splitChild? row27686Orientation.signs box27686_30_gram110_run0 0 0 1 10 (108467895340888) true = box27686_30_gram110_right := by decide +kernel

private def box27686_30_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram110_left.bind (run row27686Orientation.signs 14 0xa087a0948793a9839873807387a1987087a380a3a073a471a371a341))).map Grid.toRows)
private def box27686_30_gram111_run0 : Option (Grid 12) := box27686_30_gram111_run0Rows.map Grid.ofRows
private theorem box27686_30_gram111_run0_eq : (box27686_30_gram110_left.bind (run row27686Orientation.signs 14 0xa087a0948793a9839873807387a1987087a380a3a073a471a371a341)) = box27686_30_gram111_run0 := by decide +kernel

private theorem box27686_30_gram111_run : box27686_30_gram110_left.bind (run row27686Orientation.signs 14 0xa087a0948793a9839873807387a1987087a380a3a073a471a371a341) = box27686_30_gram111_run0 :=
  box27686_30_gram111_run0_eq

def box27686_30_gram111 : Tree 12 := .close 14 0xa087a0948793a9839873807387a1987087a380a3a073a471a371a341
private theorem box27686_30_gram111_checked : box27686_30_gram111.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram110_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram111_run (by decide +kernel)

private def box27686_30_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram110_right.bind (run row27686Orientation.signs 25 0x87a0873073a870a880a7a0948793a983a341a490984084a787938493a98380739870a94087a380a38073a341a041a471a051))).map Grid.toRows)
private def box27686_30_gram112_run0 : Option (Grid 12) := box27686_30_gram112_run0Rows.map Grid.ofRows
private theorem box27686_30_gram112_run0_eq : (box27686_30_gram110_right.bind (run row27686Orientation.signs 25 0x87a0873073a870a880a7a0948793a983a341a490984084a787938493a98380739870a94087a380a38073a341a041a471a051)) = box27686_30_gram112_run0 := by decide +kernel

private theorem box27686_30_gram112_run : box27686_30_gram110_right.bind (run row27686Orientation.signs 25 0x87a0873073a870a880a7a0948793a983a341a490984084a787938493a98380739870a94087a380a38073a341a041a471a051) = box27686_30_gram112_run0 :=
  box27686_30_gram112_run0_eq

def box27686_30_gram112 : Tree 12 := .close 25 0x87a0873073a870a880a7a0948793a983a341a490984084a787938493a98380739870a94087a380a38073a341a041a471a051
private theorem box27686_30_gram112_checked : box27686_30_gram112.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram110_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram112_run (by decide +kernel)

def box27686_30_gram110 : Tree 12 := .split 5 0x97409073974050737031 1 10 (108467895340888) box27686_30_gram111 box27686_30_gram112
private theorem box27686_30_gram110_checked : box27686_30_gram110.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram106_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram110_run box27686_30_gram110_left_eq box27686_30_gram110_right_eq box27686_30_gram111_checked box27686_30_gram112_checked

def box27686_30_gram106 : Tree 12 := .split 6 0x97314031914375a1a4714371 3 7 (-13386241291612) box27686_30_gram107 box27686_30_gram110
private theorem box27686_30_gram106_checked : box27686_30_gram106.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram100_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram106_run box27686_30_gram106_left_eq box27686_30_gram106_right_eq box27686_30_gram107_checked box27686_30_gram110_checked

def box27686_30_gram100 : Tree 12 := .split 4 0x437575a154a1a941 1 7 (-139506307386800) box27686_30_gram101 box27686_30_gram106
private theorem box27686_30_gram100_checked : box27686_30_gram100.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram94_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram100_run box27686_30_gram100_left_eq box27686_30_gram100_right_eq box27686_30_gram101_checked box27686_30_gram106_checked

def box27686_30_gram94 : Tree 12 := .split 1 0x8073 1 10 (97240534856990) box27686_30_gram95 box27686_30_gram100
private theorem box27686_30_gram94_checked : box27686_30_gram94.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram93_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram94_run box27686_30_gram94_left_eq box27686_30_gram94_right_eq box27686_30_gram95_checked box27686_30_gram100_checked

private def box27686_30_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram93_right.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
private def box27686_30_gram113_run0 : Option (Grid 12) := box27686_30_gram113_run0Rows.map Grid.ofRows
private theorem box27686_30_gram113_run0_eq : (box27686_30_gram93_right.bind (run row27686Orientation.signs 1 0x9173)) = box27686_30_gram113_run0 := by decide +kernel

private theorem box27686_30_gram113_run : box27686_30_gram93_right.bind (run row27686Orientation.signs 1 0x9173) = box27686_30_gram113_run0 :=
  box27686_30_gram113_run0_eq

private def box27686_30_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram113_run0 0 0 1 10 (97240534856990) false).map Grid.toRows)
private def box27686_30_gram113_left : Option (Grid 12) := box27686_30_gram113_leftRows.map Grid.ofRows
private theorem box27686_30_gram113_left_eq : splitChild? row27686Orientation.signs box27686_30_gram113_run0 0 0 1 10 (97240534856990) false = box27686_30_gram113_left := by decide +kernel

private def box27686_30_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram113_run0 0 0 1 10 (97240534856990) true).map Grid.toRows)
private def box27686_30_gram113_right : Option (Grid 12) := box27686_30_gram113_rightRows.map Grid.ofRows
private theorem box27686_30_gram113_right_eq : splitChild? row27686Orientation.signs box27686_30_gram113_run0 0 0 1 10 (97240534856990) true = box27686_30_gram113_right := by decide +kernel

private def box27686_30_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram113_left.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
private def box27686_30_gram114_run0 : Option (Grid 12) := box27686_30_gram114_run0Rows.map Grid.ofRows
private theorem box27686_30_gram114_run0_eq : (box27686_30_gram113_left.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_30_gram114_run0 := by decide +kernel

private theorem box27686_30_gram114_run : box27686_30_gram113_left.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_30_gram114_run0 :=
  box27686_30_gram114_run0_eq

private def box27686_30_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram114_run0 0 0 1 7 (-139506307386800) false).map Grid.toRows)
private def box27686_30_gram114_left : Option (Grid 12) := box27686_30_gram114_leftRows.map Grid.ofRows
private theorem box27686_30_gram114_left_eq : splitChild? row27686Orientation.signs box27686_30_gram114_run0 0 0 1 7 (-139506307386800) false = box27686_30_gram114_left := by decide +kernel

private def box27686_30_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram114_run0 0 0 1 7 (-139506307386800) true).map Grid.toRows)
private def box27686_30_gram114_right : Option (Grid 12) := box27686_30_gram114_rightRows.map Grid.ofRows
private theorem box27686_30_gram114_right_eq : splitChild? row27686Orientation.signs box27686_30_gram114_run0 0 0 1 7 (-139506307386800) true = box27686_30_gram114_right := by decide +kernel

private def box27686_30_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram114_left.bind (run row27686Orientation.signs 15 0xa094a9839870974087a3a341403180a3a0734371a941a3414370a4717031))).map Grid.toRows)
private def box27686_30_gram115_run0 : Option (Grid 12) := box27686_30_gram115_run0Rows.map Grid.ofRows
private theorem box27686_30_gram115_run0_eq : (box27686_30_gram114_left.bind (run row27686Orientation.signs 15 0xa094a9839870974087a3a341403180a3a0734371a941a3414370a4717031)) = box27686_30_gram115_run0 := by decide +kernel

private theorem box27686_30_gram115_run : box27686_30_gram114_left.bind (run row27686Orientation.signs 15 0xa094a9839870974087a3a341403180a3a0734371a941a3414370a4717031) = box27686_30_gram115_run0 :=
  box27686_30_gram115_run0_eq

def box27686_30_gram115 : Tree 12 := .close 15 0xa094a9839870974087a3a341403180a3a0734371a941a3414370a4717031
private theorem box27686_30_gram115_checked : box27686_30_gram115.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram114_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram115_run (by decide +kernel)

private def box27686_30_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram114_right.bind (run row27686Orientation.signs 15 0x81748490987084a78493807387a1974087a3a3414031a471437197417031))).map Grid.toRows)
private def box27686_30_gram116_run0 : Option (Grid 12) := box27686_30_gram116_run0Rows.map Grid.ofRows
private theorem box27686_30_gram116_run0_eq : (box27686_30_gram114_right.bind (run row27686Orientation.signs 15 0x81748490987084a78493807387a1974087a3a3414031a471437197417031)) = box27686_30_gram116_run0 := by decide +kernel

private theorem box27686_30_gram116_run : box27686_30_gram114_right.bind (run row27686Orientation.signs 15 0x81748490987084a78493807387a1974087a3a3414031a471437197417031) = box27686_30_gram116_run0 :=
  box27686_30_gram116_run0_eq

def box27686_30_gram116 : Tree 12 := .close 15 0x81748490987084a78493807387a1974087a3a3414031a471437197417031
private theorem box27686_30_gram116_checked : box27686_30_gram116.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram114_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram116_run (by decide +kernel)

def box27686_30_gram114 : Tree 12 := .split 3 0x435154a1a471 1 7 (-139506307386800) box27686_30_gram115 box27686_30_gram116
private theorem box27686_30_gram114_checked : box27686_30_gram114.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram113_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram114_run box27686_30_gram114_left_eq box27686_30_gram114_right_eq box27686_30_gram115_checked box27686_30_gram116_checked

private def box27686_30_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram113_right.bind (run row27686Orientation.signs 3 0x435154a1a941))).map Grid.toRows)
private def box27686_30_gram117_run0 : Option (Grid 12) := box27686_30_gram117_run0Rows.map Grid.ofRows
private theorem box27686_30_gram117_run0_eq : (box27686_30_gram113_right.bind (run row27686Orientation.signs 3 0x435154a1a941)) = box27686_30_gram117_run0 := by decide +kernel

private theorem box27686_30_gram117_run : box27686_30_gram113_right.bind (run row27686Orientation.signs 3 0x435154a1a941) = box27686_30_gram117_run0 :=
  box27686_30_gram117_run0_eq

private def box27686_30_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram117_run0 0 0 1 7 (-139506307386800) false).map Grid.toRows)
private def box27686_30_gram117_left : Option (Grid 12) := box27686_30_gram117_leftRows.map Grid.ofRows
private theorem box27686_30_gram117_left_eq : splitChild? row27686Orientation.signs box27686_30_gram117_run0 0 0 1 7 (-139506307386800) false = box27686_30_gram117_left := by decide +kernel

private def box27686_30_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram117_run0 0 0 1 7 (-139506307386800) true).map Grid.toRows)
private def box27686_30_gram117_right : Option (Grid 12) := box27686_30_gram117_rightRows.map Grid.ofRows
private theorem box27686_30_gram117_right_eq : splitChild? row27686Orientation.signs box27686_30_gram117_run0 0 0 1 7 (-139506307386800) true = box27686_30_gram117_right := by decide +kernel

private def box27686_30_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram117_left.bind (run row27686Orientation.signs 14 0x321087a3a271a341403197402130321021a7a4714371327197417031))).map Grid.toRows)
private def box27686_30_gram118_run0 : Option (Grid 12) := box27686_30_gram118_run0Rows.map Grid.ofRows
private theorem box27686_30_gram118_run0_eq : (box27686_30_gram117_left.bind (run row27686Orientation.signs 14 0x321087a3a271a341403197402130321021a7a4714371327197417031)) = box27686_30_gram118_run0 := by decide +kernel

private theorem box27686_30_gram118_run : box27686_30_gram117_left.bind (run row27686Orientation.signs 14 0x321087a3a271a341403197402130321021a7a4714371327197417031) = box27686_30_gram118_run0 :=
  box27686_30_gram118_run0_eq

private def box27686_30_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram118_run0 0 0 3 7 (10076956707081) false).map Grid.toRows)
private def box27686_30_gram118_left : Option (Grid 12) := box27686_30_gram118_leftRows.map Grid.ofRows
private theorem box27686_30_gram118_left_eq : splitChild? row27686Orientation.signs box27686_30_gram118_run0 0 0 3 7 (10076956707081) false = box27686_30_gram118_left := by decide +kernel

private def box27686_30_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram118_run0 0 0 3 7 (10076956707081) true).map Grid.toRows)
private def box27686_30_gram118_right : Option (Grid 12) := box27686_30_gram118_rightRows.map Grid.ofRows
private theorem box27686_30_gram118_right_eq : splitChild? row27686Orientation.signs box27686_30_gram118_run0 0 0 3 7 (10076956707081) true = box27686_30_gram118_right := by decide +kernel

private def box27686_30_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram118_left.bind (run row27686Orientation.signs 20 0xa094a983a073a341a49098709740a98390738073a34140319870974087a3a0739073807343717031))).map Grid.toRows)
private def box27686_30_gram119_run0 : Option (Grid 12) := box27686_30_gram119_run0Rows.map Grid.ofRows
private theorem box27686_30_gram119_run0_eq : (box27686_30_gram118_left.bind (run row27686Orientation.signs 20 0xa094a983a073a341a49098709740a98390738073a34140319870974087a3a0739073807343717031)) = box27686_30_gram119_run0 := by decide +kernel

private theorem box27686_30_gram119_run : box27686_30_gram118_left.bind (run row27686Orientation.signs 20 0xa094a983a073a341a49098709740a98390738073a34140319870974087a3a0739073807343717031) = box27686_30_gram119_run0 :=
  box27686_30_gram119_run0_eq

def box27686_30_gram119 : Tree 12 := .close 20 0xa094a983a073a341a49098709740a98390738073a34140319870974087a3a0739073807343717031
private theorem box27686_30_gram119_checked : box27686_30_gram119.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram118_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram119_run (by decide +kernel)

private def box27686_30_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram118_right.bind (run row27686Orientation.signs 14 0x73a88793a321987097402130321087a3a27321739073807332717031))).map Grid.toRows)
private def box27686_30_gram120_run0 : Option (Grid 12) := box27686_30_gram120_run0Rows.map Grid.ofRows
private theorem box27686_30_gram120_run0_eq : (box27686_30_gram118_right.bind (run row27686Orientation.signs 14 0x73a88793a321987097402130321087a3a27321739073807332717031)) = box27686_30_gram120_run0 := by decide +kernel

private theorem box27686_30_gram120_run : box27686_30_gram118_right.bind (run row27686Orientation.signs 14 0x73a88793a321987097402130321087a3a27321739073807332717031) = box27686_30_gram120_run0 :=
  box27686_30_gram120_run0_eq

def box27686_30_gram120 : Tree 12 := .close 14 0x73a88793a321987097402130321087a3a27321739073807332717031
private theorem box27686_30_gram120_checked : box27686_30_gram120.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram118_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram120_run (by decide +kernel)

def box27686_30_gram118 : Tree 12 := .split 14 0x321087a3a271a341403197402130321021a7a4714371327197417031 3 7 (10076956707081) box27686_30_gram119 box27686_30_gram120
private theorem box27686_30_gram118_checked : box27686_30_gram118.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram117_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram118_run box27686_30_gram118_left_eq box27686_30_gram118_right_eq box27686_30_gram119_checked box27686_30_gram120_checked

private def box27686_30_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram117_right.bind (run row27686Orientation.signs 4 0xa341a47143719741))).map Grid.toRows)
private def box27686_30_gram121_run0 : Option (Grid 12) := box27686_30_gram121_run0Rows.map Grid.ofRows
private theorem box27686_30_gram121_run0_eq : (box27686_30_gram117_right.bind (run row27686Orientation.signs 4 0xa341a47143719741)) = box27686_30_gram121_run0 := by decide +kernel

private theorem box27686_30_gram121_run : box27686_30_gram117_right.bind (run row27686Orientation.signs 4 0xa341a47143719741) = box27686_30_gram121_run0 :=
  box27686_30_gram121_run0_eq

private def box27686_30_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram121_run0 0 0 3 7 (10076956707081) false).map Grid.toRows)
private def box27686_30_gram121_left : Option (Grid 12) := box27686_30_gram121_leftRows.map Grid.ofRows
private theorem box27686_30_gram121_left_eq : splitChild? row27686Orientation.signs box27686_30_gram121_run0 0 0 3 7 (10076956707081) false = box27686_30_gram121_left := by decide +kernel

private def box27686_30_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram121_run0 0 0 3 7 (10076956707081) true).map Grid.toRows)
private def box27686_30_gram121_right : Option (Grid 12) := box27686_30_gram121_rightRows.map Grid.ofRows
private theorem box27686_30_gram121_right_eq : splitChild? row27686Orientation.signs box27686_30_gram121_run0 0 0 3 7 (10076956707081) true = box27686_30_gram121_right := by decide +kernel

private def box27686_30_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram121_left.bind (run row27686Orientation.signs 4 0x9073974040317031))).map Grid.toRows)
private def box27686_30_gram122_run0 : Option (Grid 12) := box27686_30_gram122_run0Rows.map Grid.ofRows
private theorem box27686_30_gram122_run0_eq : (box27686_30_gram121_left.bind (run row27686Orientation.signs 4 0x9073974040317031)) = box27686_30_gram122_run0 := by decide +kernel

private theorem box27686_30_gram122_run : box27686_30_gram121_left.bind (run row27686Orientation.signs 4 0x9073974040317031) = box27686_30_gram122_run0 :=
  box27686_30_gram122_run0_eq

private def box27686_30_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram122_run0 0 0 1 10 (108467895340888) false).map Grid.toRows)
private def box27686_30_gram122_left : Option (Grid 12) := box27686_30_gram122_leftRows.map Grid.ofRows
private theorem box27686_30_gram122_left_eq : splitChild? row27686Orientation.signs box27686_30_gram122_run0 0 0 1 10 (108467895340888) false = box27686_30_gram122_left := by decide +kernel

private def box27686_30_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram122_run0 0 0 1 10 (108467895340888) true).map Grid.toRows)
private def box27686_30_gram122_right : Option (Grid 12) := box27686_30_gram122_rightRows.map Grid.ofRows
private theorem box27686_30_gram122_right_eq : splitChild? row27686Orientation.signs box27686_30_gram122_run0 0 0 1 10 (108467895340888) true = box27686_30_gram122_right := by decide +kernel

private def box27686_30_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram122_left.bind (run row27686Orientation.signs 9 0xa094a983a341987087a380a3a073a471a341))).map Grid.toRows)
private def box27686_30_gram123_run0 : Option (Grid 12) := box27686_30_gram123_run0Rows.map Grid.ofRows
private theorem box27686_30_gram123_run0_eq : (box27686_30_gram122_left.bind (run row27686Orientation.signs 9 0xa094a983a341987087a380a3a073a471a341)) = box27686_30_gram123_run0 := by decide +kernel

private theorem box27686_30_gram123_run : box27686_30_gram122_left.bind (run row27686Orientation.signs 9 0xa094a983a341987087a380a3a073a471a341) = box27686_30_gram123_run0 :=
  box27686_30_gram123_run0_eq

def box27686_30_gram123 : Tree 12 := .close 9 0xa094a983a341987087a380a3a073a471a341
private theorem box27686_30_gram123_checked : box27686_30_gram123.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram122_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram123_run (by decide +kernel)

private def box27686_30_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram122_right.bind (run row27686Orientation.signs 19 0xa094a983a073a341a4909810917497a3a983a0738073a3419870a94087a380a3a073a471a341))).map Grid.toRows)
private def box27686_30_gram124_run0 : Option (Grid 12) := box27686_30_gram124_run0Rows.map Grid.ofRows
private theorem box27686_30_gram124_run0_eq : (box27686_30_gram122_right.bind (run row27686Orientation.signs 19 0xa094a983a073a341a4909810917497a3a983a0738073a3419870a94087a380a3a073a471a341)) = box27686_30_gram124_run0 := by decide +kernel

private theorem box27686_30_gram124_run : box27686_30_gram122_right.bind (run row27686Orientation.signs 19 0xa094a983a073a341a4909810917497a3a983a0738073a3419870a94087a380a3a073a471a341) = box27686_30_gram124_run0 :=
  box27686_30_gram124_run0_eq

def box27686_30_gram124 : Tree 12 := .close 19 0xa094a983a073a341a4909810917497a3a983a0738073a3419870a94087a380a3a073a471a341
private theorem box27686_30_gram124_checked : box27686_30_gram124.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram122_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram124_run (by decide +kernel)

def box27686_30_gram122 : Tree 12 := .split 4 0x9073974040317031 1 10 (108467895340888) box27686_30_gram123 box27686_30_gram124
private theorem box27686_30_gram122_checked : box27686_30_gram122.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram121_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram122_run box27686_30_gram122_left_eq box27686_30_gram122_right_eq box27686_30_gram123_checked box27686_30_gram124_checked

private def box27686_30_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram121_right.bind (run row27686Orientation.signs 21 0xa094a9839873a073a341a4908793a98390739870974087a3a07390738073a3414031974087a343717031))).map Grid.toRows)
private def box27686_30_gram125_run0 : Option (Grid 12) := box27686_30_gram125_run0Rows.map Grid.ofRows
private theorem box27686_30_gram125_run0_eq : (box27686_30_gram121_right.bind (run row27686Orientation.signs 21 0xa094a9839873a073a341a4908793a98390739870974087a3a07390738073a3414031974087a343717031)) = box27686_30_gram125_run0 := by decide +kernel

private theorem box27686_30_gram125_run : box27686_30_gram121_right.bind (run row27686Orientation.signs 21 0xa094a9839873a073a341a4908793a98390739870974087a3a07390738073a3414031974087a343717031) = box27686_30_gram125_run0 :=
  box27686_30_gram125_run0_eq

def box27686_30_gram125 : Tree 12 := .close 21 0xa094a9839873a073a341a4908793a98390739870974087a3a07390738073a3414031974087a343717031
private theorem box27686_30_gram125_checked : box27686_30_gram125.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram121_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram125_run (by decide +kernel)

def box27686_30_gram121 : Tree 12 := .split 4 0xa341a47143719741 3 7 (10076956707081) box27686_30_gram122 box27686_30_gram125
private theorem box27686_30_gram121_checked : box27686_30_gram121.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram117_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram121_run box27686_30_gram121_left_eq box27686_30_gram121_right_eq box27686_30_gram122_checked box27686_30_gram125_checked

def box27686_30_gram117 : Tree 12 := .split 3 0x435154a1a941 1 7 (-139506307386800) box27686_30_gram118 box27686_30_gram121
private theorem box27686_30_gram117_checked : box27686_30_gram117.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram113_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram117_run box27686_30_gram117_left_eq box27686_30_gram117_right_eq box27686_30_gram118_checked box27686_30_gram121_checked

def box27686_30_gram113 : Tree 12 := .split 1 0x9173 1 10 (97240534856990) box27686_30_gram114 box27686_30_gram117
private theorem box27686_30_gram113_checked : box27686_30_gram113.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram93_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram113_run box27686_30_gram113_left_eq box27686_30_gram113_right_eq box27686_30_gram114_checked box27686_30_gram117_checked

def box27686_30_gram93 : Tree 12 := .split 1 0xa471 3 7 (-1654642292265) box27686_30_gram94 box27686_30_gram113
private theorem box27686_30_gram93_checked : box27686_30_gram93.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram91_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram93_run box27686_30_gram93_left_eq box27686_30_gram93_right_eq box27686_30_gram94_checked box27686_30_gram113_checked

def box27686_30_gram91 : Tree 12 := .split 0 0x0 1 7 (-159317358948813) box27686_30_gram92 box27686_30_gram93
private theorem box27686_30_gram91_checked : box27686_30_gram91.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram71_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram91_run box27686_30_gram91_left_eq box27686_30_gram91_right_eq box27686_30_gram92_checked box27686_30_gram93_checked

def box27686_30_gram71 : Tree 12 := .split 0 0x0 1 10 (74785813889194) box27686_30_gram72 box27686_30_gram91
theorem box27686_30_gram71_checked : box27686_30_gram71.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram35_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram71_run box27686_30_gram71_left_eq box27686_30_gram71_right_eq box27686_30_gram72_checked box27686_30_gram91_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
