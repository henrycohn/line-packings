module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box06.Bounds

/-! # Gram checks for row 30328 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_6_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram239_right.bind (run row30328Orientation.signs 2 0xa0522150))).map Grid.toRows)
private def box30328_6_gram251_run0 : Option (Grid 12) := box30328_6_gram251_run0Rows.map Grid.ofRows
private theorem box30328_6_gram251_run0_eq : (box30328_6_gram239_right.bind (run row30328Orientation.signs 2 0xa0522150)) = box30328_6_gram251_run0 := by decide +kernel

private theorem box30328_6_gram251_run : box30328_6_gram239_right.bind (run row30328Orientation.signs 2 0xa0522150) = box30328_6_gram251_run0 :=
  box30328_6_gram251_run0_eq

private def box30328_6_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram251_run0 0 0 0 7 (134486167441727) false).map Grid.toRows)
private def box30328_6_gram251_left : Option (Grid 12) := box30328_6_gram251_leftRows.map Grid.ofRows
private theorem box30328_6_gram251_left_eq : splitChild? row30328Orientation.signs box30328_6_gram251_run0 0 0 0 7 (134486167441727) false = box30328_6_gram251_left := by decide +kernel

private def box30328_6_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram251_run0 0 0 0 7 (134486167441727) true).map Grid.toRows)
private def box30328_6_gram251_right : Option (Grid 12) := box30328_6_gram251_rightRows.map Grid.ofRows
private theorem box30328_6_gram251_right_eq : splitChild? row30328Orientation.signs box30328_6_gram251_run0 0 0 0 7 (134486167441727) true = box30328_6_gram251_right := by decide +kernel

private def box30328_6_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram251_left.bind (run row30328Orientation.signs 3 0x6372327072a0))).map Grid.toRows)
private def box30328_6_gram252_run0 : Option (Grid 12) := box30328_6_gram252_run0Rows.map Grid.ofRows
private theorem box30328_6_gram252_run0_eq : (box30328_6_gram251_left.bind (run row30328Orientation.signs 3 0x6372327072a0)) = box30328_6_gram252_run0 := by decide +kernel

private theorem box30328_6_gram252_run : box30328_6_gram251_left.bind (run row30328Orientation.signs 3 0x6372327072a0) = box30328_6_gram252_run0 :=
  box30328_6_gram252_run0_eq

private def box30328_6_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram252_run0 0 0 5 7 (-137124678549732) false).map Grid.toRows)
private def box30328_6_gram252_left : Option (Grid 12) := box30328_6_gram252_leftRows.map Grid.ofRows
private theorem box30328_6_gram252_left_eq : splitChild? row30328Orientation.signs box30328_6_gram252_run0 0 0 5 7 (-137124678549732) false = box30328_6_gram252_left := by decide +kernel

private def box30328_6_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram252_run0 0 0 5 7 (-137124678549732) true).map Grid.toRows)
private def box30328_6_gram252_right : Option (Grid 12) := box30328_6_gram252_rightRows.map Grid.ofRows
private theorem box30328_6_gram252_right_eq : splitChild? row30328Orientation.signs box30328_6_gram252_run0 0 0 5 7 (-137124678549732) true = box30328_6_gram252_right := by decide +kernel

private def box30328_6_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram252_left.bind (run row30328Orientation.signs 32 0xa0b571a5b073a3723172b052a051a1b0b3a0b2a072a032a0a0b571a5b073a372b052a051a1b0b3a0b2a072a032a072b5a0b5b073a372b052a051a1b0b3a0b2a072a032a0a0b5b073b052b3a0b2a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073b052b3a0b2a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b052b2a072a0a0b5b052b2a5b0a5ba75))).map Grid.toRows)
private def box30328_6_gram253_run0 : Option (Grid 12) := box30328_6_gram253_run0Rows.map Grid.ofRows
private theorem box30328_6_gram253_run0_eq : (box30328_6_gram252_left.bind (run row30328Orientation.signs 32 0xa0b571a5b073a3723172b052a051a1b0b3a0b2a072a032a0a0b571a5b073a372b052a051a1b0b3a0b2a072a032a072b5a0b5b073a372b052a051a1b0b3a0b2a072a032a0a0b5b073b052b3a0b2a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073b052b3a0b2a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b052b2a072a0a0b5b052b2a5b0a5ba75)) = box30328_6_gram253_run0 := by decide +kernel

private def box30328_6_gram253_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram253_run0.bind (run row30328Orientation.signs 32 0xa0b571a5b073a3723172b052a051a1b0b3a0b2a072a032a0a0b571a5b073a372b052a051a1b0b3a0b2a072a032a072b5a0b5b073a372b052a051a1b0b3a0b2a072a032a0a0b5b073b052b3a0b2a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073b052b3a0b2a0))).map Grid.toRows)
private def box30328_6_gram253_run32 : Option (Grid 12) := box30328_6_gram253_run32Rows.map Grid.ofRows
private theorem box30328_6_gram253_run32_eq : (box30328_6_gram253_run0.bind (run row30328Orientation.signs 32 0xa0b571a5b073a3723172b052a051a1b0b3a0b2a072a032a0a0b571a5b073a372b052a051a1b0b3a0b2a072a032a072b5a0b5b073a372b052a051a1b0b3a0b2a072a032a0a0b5b073b052b3a0b2a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073b052b3a0b2a0)) = box30328_6_gram253_run32 := by decide +kernel

private def box30328_6_gram253_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram253_run32.bind (run row30328Orientation.signs 20 0xa0b571a5b073a3723172b052a051a1b0b3a0b2a072a032a0a0b571a5b073a372b052a051a1b0b3a0))).map Grid.toRows)
private def box30328_6_gram253_run64 : Option (Grid 12) := box30328_6_gram253_run64Rows.map Grid.ofRows
private theorem box30328_6_gram253_run64_eq : (box30328_6_gram253_run32.bind (run row30328Orientation.signs 20 0xa0b571a5b073a3723172b052a051a1b0b3a0b2a072a032a0a0b571a5b073a372b052a051a1b0b3a0)) = box30328_6_gram253_run64 := by decide +kernel

private theorem box30328_6_gram253_run : box30328_6_gram252_left.bind (run row30328Orientation.signs 84 0xa0b571a5b073a3723172b052a051a1b0b3a0b2a072a032a0a0b571a5b073a372b052a051a1b0b3a0b2a072a032a072b5a0b5b073a372b052a051a1b0b3a0b2a072a032a0a0b5b073b052b3a0b2a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073b052b3a0b2a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b052b2a072a0a0b5b052b2a5b0a5ba75) = box30328_6_gram253_run64 :=
  run_from_eq row30328Orientation.signs 32 52 0xa0b571a5b073a3723172b052a051a1b0b3a0b2a072a032a0a0b571a5b073a372b052a051a1b0b3a0b2a072a032a072b5a0b5b073a372b052a051a1b0b3a0b2a072a032a0a0b5b073b052b3a0b2a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073b052b3a0b2a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b052b2a072a0a0b5b052b2a5b0a5ba75 box30328_6_gram253_run0_eq (run_from_eq row30328Orientation.signs 32 20 0xa0b571a5b073a3723172b052a051a1b0b3a0b2a072a032a0a0b571a5b073a372b052a051a1b0b3a0b2a072a032a072b5a0b5b073a372b052a051a1b0b3a0b2a072a032a0a0b5b073b052b3a0b2a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073b052b3a0b2a0 box30328_6_gram253_run32_eq (box30328_6_gram253_run64_eq))

private def box30328_6_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram253_run64 0 0 0 5 (146251957670235) false).map Grid.toRows)
private def box30328_6_gram253_left : Option (Grid 12) := box30328_6_gram253_leftRows.map Grid.ofRows
private theorem box30328_6_gram253_left_eq : splitChild? row30328Orientation.signs box30328_6_gram253_run64 0 0 0 5 (146251957670235) false = box30328_6_gram253_left := by decide +kernel

private def box30328_6_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram253_run64 0 0 0 5 (146251957670235) true).map Grid.toRows)
private def box30328_6_gram253_right : Option (Grid 12) := box30328_6_gram253_rightRows.map Grid.ofRows
private theorem box30328_6_gram253_right_eq : splitChild? row30328Orientation.signs box30328_6_gram253_run64 0 0 0 5 (146251957670235) true = box30328_6_gram253_right := by decide +kernel

private def box30328_6_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram253_left.bind (run row30328Orientation.signs 32 0x87628732763272a063b882b686a08073a8538753a2538253a372a8b0823053103210a8b753b7b07380738753a672607272a0b370317071303120b310531053b7a0b5b0733172b052a051a1b0b3a072a032a021507130))).map Grid.toRows)
private def box30328_6_gram254_run0 : Option (Grid 12) := box30328_6_gram254_run0Rows.map Grid.ofRows
private theorem box30328_6_gram254_run0_eq : (box30328_6_gram253_left.bind (run row30328Orientation.signs 32 0x87628732763272a063b882b686a08073a8538753a2538253a372a8b0823053103210a8b753b7b07380738753a672607272a0b370317071303120b310531053b7a0b5b0733172b052a051a1b0b3a072a032a021507130)) = box30328_6_gram254_run0 := by decide +kernel

private def box30328_6_gram254_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram254_run0.bind (run row30328Orientation.signs 11 0x87628732763272a063b882b686a08073a8538753a253))).map Grid.toRows)
private def box30328_6_gram254_run32 : Option (Grid 12) := box30328_6_gram254_run32Rows.map Grid.ofRows
private theorem box30328_6_gram254_run32_eq : (box30328_6_gram254_run0.bind (run row30328Orientation.signs 11 0x87628732763272a063b882b686a08073a8538753a253)) = box30328_6_gram254_run32 := by decide +kernel

private theorem box30328_6_gram254_run : box30328_6_gram253_left.bind (run row30328Orientation.signs 43 0x87628732763272a063b882b686a08073a8538753a2538253a372a8b0823053103210a8b753b7b07380738753a672607272a0b370317071303120b310531053b7a0b5b0733172b052a051a1b0b3a072a032a021507130) = box30328_6_gram254_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x87628732763272a063b882b686a08073a8538753a2538253a372a8b0823053103210a8b753b7b07380738753a672607272a0b370317071303120b310531053b7a0b5b0733172b052a051a1b0b3a072a032a021507130 box30328_6_gram254_run0_eq (box30328_6_gram254_run32_eq)

def box30328_6_gram254 : Tree 12 := .close 43 0x87628732763272a063b882b686a08073a8538753a2538253a372a8b0823053103210a8b753b7b07380738753a672607272a0b370317071303120b310531053b7a0b5b0733172b052a051a1b0b3a072a032a021507130
private theorem box30328_6_gram254_checked : box30328_6_gram254.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram253_left = true :=
  Tree.checkToFrom_close_eq box30328_6_gram254_run (by decide +kernel)

private def box30328_6_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram253_right.bind (run row30328Orientation.signs 32 0x5386537663856583865353826372653272a032a063b882b6a2538253a37286a072a032a0a853a253a672a3726052a051a8b065b0a1b072a032a0a0b580738753a253a372b0526052a05165b0a1b0b2a072a08230652053103210a8b753b7a0b5b07380738753b0526052a05165b0a1b0b3a0b2a03170531053b7a0b53172b0526052b3a0b2a021507130))).map Grid.toRows)
private def box30328_6_gram255_run0 : Option (Grid 12) := box30328_6_gram255_run0Rows.map Grid.ofRows
private theorem box30328_6_gram255_run0_eq : (box30328_6_gram253_right.bind (run row30328Orientation.signs 32 0x5386537663856583865353826372653272a032a063b882b6a2538253a37286a072a032a0a853a253a672a3726052a051a8b065b0a1b072a032a0a0b580738753a253a372b0526052a05165b0a1b0b2a072a08230652053103210a8b753b7a0b5b07380738753b0526052a05165b0a1b0b3a0b2a03170531053b7a0b53172b0526052b3a0b2a021507130)) = box30328_6_gram255_run0 := by decide +kernel

private def box30328_6_gram255_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram255_run0.bind (run row30328Orientation.signs 32 0x5386537663856583865353826372653272a032a063b882b6a2538253a37286a072a032a0a853a253a672a3726052a051a8b065b0a1b072a032a0a0b580738753a253a372b0526052a051))).map Grid.toRows)
private def box30328_6_gram255_run32 : Option (Grid 12) := box30328_6_gram255_run32Rows.map Grid.ofRows
private theorem box30328_6_gram255_run32_eq : (box30328_6_gram255_run0.bind (run row30328Orientation.signs 32 0x5386537663856583865353826372653272a032a063b882b6a2538253a37286a072a032a0a853a253a672a3726052a051a8b065b0a1b072a032a0a0b580738753a253a372b0526052a051)) = box30328_6_gram255_run32 := by decide +kernel

private def box30328_6_gram255_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram255_run32.bind (run row30328Orientation.signs 5 0x53865376638565838653))).map Grid.toRows)
private def box30328_6_gram255_run64 : Option (Grid 12) := box30328_6_gram255_run64Rows.map Grid.ofRows
private theorem box30328_6_gram255_run64_eq : (box30328_6_gram255_run32.bind (run row30328Orientation.signs 5 0x53865376638565838653)) = box30328_6_gram255_run64 := by decide +kernel

private theorem box30328_6_gram255_run : box30328_6_gram253_right.bind (run row30328Orientation.signs 69 0x5386537663856583865353826372653272a032a063b882b6a2538253a37286a072a032a0a853a253a672a3726052a051a8b065b0a1b072a032a0a0b580738753a253a372b0526052a05165b0a1b0b2a072a08230652053103210a8b753b7a0b5b07380738753b0526052a05165b0a1b0b3a0b2a03170531053b7a0b53172b0526052b3a0b2a021507130) = box30328_6_gram255_run64 :=
  run_from_eq row30328Orientation.signs 32 37 0x5386537663856583865353826372653272a032a063b882b6a2538253a37286a072a032a0a853a253a672a3726052a051a8b065b0a1b072a032a0a0b580738753a253a372b0526052a05165b0a1b0b2a072a08230652053103210a8b753b7a0b5b07380738753b0526052a05165b0a1b0b3a0b2a03170531053b7a0b53172b0526052b3a0b2a021507130 box30328_6_gram255_run0_eq (run_from_eq row30328Orientation.signs 32 5 0x5386537663856583865353826372653272a032a063b882b6a2538253a37286a072a032a0a853a253a672a3726052a051a8b065b0a1b072a032a0a0b580738753a253a372b0526052a051 box30328_6_gram255_run32_eq (box30328_6_gram255_run64_eq))

def box30328_6_gram255 : Tree 12 := .close 69 0x5386537663856583865353826372653272a032a063b882b6a2538253a37286a072a032a0a853a253a672a3726052a051a8b065b0a1b072a032a0a0b580738753a253a372b0526052a05165b0a1b0b2a072a08230652053103210a8b753b7a0b5b07380738753b0526052a05165b0a1b0b3a0b2a03170531053b7a0b53172b0526052b3a0b2a021507130
private theorem box30328_6_gram255_checked : box30328_6_gram255.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram253_right = true :=
  Tree.checkToFrom_close_eq box30328_6_gram255_run (by decide +kernel)

def box30328_6_gram253 : Tree 12 := .split 84 0xa0b571a5b073a3723172b052a051a1b0b3a0b2a072a032a0a0b571a5b073a372b052a051a1b0b3a0b2a072a032a072b5a0b5b073a372b052a051a1b0b3a0b2a072a032a0a0b5b073b052b3a0b2a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073b052b3a0b2a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b052b2a072a0a0b5b052b2a5b0a5ba75 0 5 (146251957670235) box30328_6_gram254 box30328_6_gram255
private theorem box30328_6_gram253_checked : box30328_6_gram253.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram252_left = true :=
  Tree.checkToFrom_split_eq box30328_6_gram253_run box30328_6_gram253_left_eq box30328_6_gram253_right_eq box30328_6_gram254_checked box30328_6_gram255_checked

private def box30328_6_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram252_right.bind (run row30328Orientation.signs 23 0xb2a763b8b37672a063b8b376a0b5b052b2a772a086706370a0b571a58073605265b765a7b3a7b0a787b5a1b5ba75))).map Grid.toRows)
private def box30328_6_gram256_run0 : Option (Grid 12) := box30328_6_gram256_run0Rows.map Grid.ofRows
private theorem box30328_6_gram256_run0_eq : (box30328_6_gram252_right.bind (run row30328Orientation.signs 23 0xb2a763b8b37672a063b8b376a0b5b052b2a772a086706370a0b571a58073605265b765a7b3a7b0a787b5a1b5ba75)) = box30328_6_gram256_run0 := by decide +kernel

private theorem box30328_6_gram256_run : box30328_6_gram252_right.bind (run row30328Orientation.signs 23 0xb2a763b8b37672a063b8b376a0b5b052b2a772a086706370a0b571a58073605265b765a7b3a7b0a787b5a1b5ba75) = box30328_6_gram256_run0 :=
  box30328_6_gram256_run0_eq

private def box30328_6_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram256_run0 0 0 0 5 (146251957670235) false).map Grid.toRows)
private def box30328_6_gram256_left : Option (Grid 12) := box30328_6_gram256_leftRows.map Grid.ofRows
private theorem box30328_6_gram256_left_eq : splitChild? row30328Orientation.signs box30328_6_gram256_run0 0 0 0 5 (146251957670235) false = box30328_6_gram256_left := by decide +kernel

private def box30328_6_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram256_run0 0 0 0 5 (146251957670235) true).map Grid.toRows)
private def box30328_6_gram256_right : Option (Grid 12) := box30328_6_gram256_rightRows.map Grid.ofRows
private theorem box30328_6_gram256_right_eq : splitChild? row30328Orientation.signs box30328_6_gram256_run0 0 0 0 5 (146251957670235) true = box30328_6_gram256_right := by decide +kernel

private def box30328_6_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram256_left.bind (run row30328Orientation.signs 32 0x856386536372653265b072a032a0531063b8a3b753b731b7a0b7a2b572b5b3a5b1a571a5a17586736073a3726372b052a051a1b072a032a0b25071305310b21063b8a3b7a0b772b5b0733172b052a051a1b0b3a072a032a07130b210a0b771a5b073a3723172b052a051a1b0b3a0b2a072a032a0a0b771a5a372a172b05272a0327071203120b210a0b5b05286502150))).map Grid.toRows)
private def box30328_6_gram257_run0 : Option (Grid 12) := box30328_6_gram257_run0Rows.map Grid.ofRows
private theorem box30328_6_gram257_run0_eq : (box30328_6_gram256_left.bind (run row30328Orientation.signs 32 0x856386536372653265b072a032a0531063b8a3b753b731b7a0b7a2b572b5b3a5b1a571a5a17586736073a3726372b052a051a1b072a032a0b25071305310b21063b8a3b7a0b772b5b0733172b052a051a1b0b3a072a032a07130b210a0b771a5b073a3723172b052a051a1b0b3a0b2a072a032a0a0b771a5a372a172b05272a0327071203120b210a0b5b05286502150)) = box30328_6_gram257_run0 := by decide +kernel

private def box30328_6_gram257_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram257_run0.bind (run row30328Orientation.signs 32 0x856386536372653265b072a032a0531063b8a3b753b731b7a0b7a2b572b5b3a5b1a571a5a17586736073a3726372b052a051a1b072a032a0b25071305310b21063b8a3b7a0b772b5b0733172b052a051))).map Grid.toRows)
private def box30328_6_gram257_run32 : Option (Grid 12) := box30328_6_gram257_run32Rows.map Grid.ofRows
private theorem box30328_6_gram257_run32_eq : (box30328_6_gram257_run0.bind (run row30328Orientation.signs 32 0x856386536372653265b072a032a0531063b8a3b753b731b7a0b7a2b572b5b3a5b1a571a5a17586736073a3726372b052a051a1b072a032a0b25071305310b21063b8a3b7a0b772b5b0733172b052a051)) = box30328_6_gram257_run32 := by decide +kernel

private def box30328_6_gram257_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram257_run32.bind (run row30328Orientation.signs 8 0x856386536372653265b072a032a05310))).map Grid.toRows)
private def box30328_6_gram257_run64 : Option (Grid 12) := box30328_6_gram257_run64Rows.map Grid.ofRows
private theorem box30328_6_gram257_run64_eq : (box30328_6_gram257_run32.bind (run row30328Orientation.signs 8 0x856386536372653265b072a032a05310)) = box30328_6_gram257_run64 := by decide +kernel

private theorem box30328_6_gram257_run : box30328_6_gram256_left.bind (run row30328Orientation.signs 72 0x856386536372653265b072a032a0531063b8a3b753b731b7a0b7a2b572b5b3a5b1a571a5a17586736073a3726372b052a051a1b072a032a0b25071305310b21063b8a3b7a0b772b5b0733172b052a051a1b0b3a072a032a07130b210a0b771a5b073a3723172b052a051a1b0b3a0b2a072a032a0a0b771a5a372a172b05272a0327071203120b210a0b5b05286502150) = box30328_6_gram257_run64 :=
  run_from_eq row30328Orientation.signs 32 40 0x856386536372653265b072a032a0531063b8a3b753b731b7a0b7a2b572b5b3a5b1a571a5a17586736073a3726372b052a051a1b072a032a0b25071305310b21063b8a3b7a0b772b5b0733172b052a051a1b0b3a072a032a07130b210a0b771a5b073a3723172b052a051a1b0b3a0b2a072a032a0a0b771a5a372a172b05272a0327071203120b210a0b5b05286502150 box30328_6_gram257_run0_eq (run_from_eq row30328Orientation.signs 32 8 0x856386536372653265b072a032a0531063b8a3b753b731b7a0b7a2b572b5b3a5b1a571a5a17586736073a3726372b052a051a1b072a032a0b25071305310b21063b8a3b7a0b772b5b0733172b052a051 box30328_6_gram257_run32_eq (box30328_6_gram257_run64_eq))

def box30328_6_gram257 : Tree 12 := .close 72 0x856386536372653265b072a032a0531063b8a3b753b731b7a0b7a2b572b5b3a5b1a571a5a17586736073a3726372b052a051a1b072a032a0b25071305310b21063b8a3b7a0b772b5b0733172b052a051a1b0b3a072a032a07130b210a0b771a5b073a3723172b052a051a1b0b3a0b2a072a032a0a0b771a5a372a172b05272a0327071203120b210a0b5b05286502150
private theorem box30328_6_gram257_checked : box30328_6_gram257.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram256_left = true :=
  Tree.checkToFrom_close_eq box30328_6_gram257_run (by decide +kernel)

private def box30328_6_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram256_right.bind (run row30328Orientation.signs 32 0x87656583637087306520531063b853b76587b3a560738753a3723172805272a032a0531063b853b782b672b5a0b571a5a372a1723172b052b271b3a072a032a08670825087307130a0b571a5b073a372a1723172b0528052b2a072a032a08250713082b6b376a0b571a58673b073a372a1723172b0528052b2a072a032a082508230713063b882b6b376a0b571a58673b073a372a1723172b052b2a072a032a063707130312063b8b376a0b571a5b0a5a372a172b0526052b2a072a032a08670637065207120a0b571a5b0a5a372a152b052605232702150))).map Grid.toRows)
private def box30328_6_gram258_run0 : Option (Grid 12) := box30328_6_gram258_run0Rows.map Grid.ofRows
private theorem box30328_6_gram258_run0_eq : (box30328_6_gram256_right.bind (run row30328Orientation.signs 32 0x87656583637087306520531063b853b76587b3a560738753a3723172805272a032a0531063b853b782b672b5a0b571a5a372a1723172b052b271b3a072a032a08670825087307130a0b571a5b073a372a1723172b0528052b2a072a032a08250713082b6b376a0b571a58673b073a372a1723172b0528052b2a072a032a082508230713063b882b6b376a0b571a58673b073a372a1723172b052b2a072a032a063707130312063b8b376a0b571a5b0a5a372a172b0526052b2a072a032a08670637065207120a0b571a5b0a5a372a152b052605232702150)) = box30328_6_gram258_run0 := by decide +kernel

private def box30328_6_gram258_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram258_run0.bind (run row30328Orientation.signs 32 0x87656583637087306520531063b853b76587b3a560738753a3723172805272a032a0531063b853b782b672b5a0b571a5a372a1723172b052b271b3a072a032a08670825087307130a0b571a5b073a372a1723172b0528052b2a072a032a08250713082b6b376a0b571a58673b073a372a1723172b0528052b2a072a032a082508230713063b882b6b376a0b571a58673b073a372a1723172))).map Grid.toRows)
private def box30328_6_gram258_run32 : Option (Grid 12) := box30328_6_gram258_run32Rows.map Grid.ofRows
private theorem box30328_6_gram258_run32_eq : (box30328_6_gram258_run0.bind (run row30328Orientation.signs 32 0x87656583637087306520531063b853b76587b3a560738753a3723172805272a032a0531063b853b782b672b5a0b571a5a372a1723172b052b271b3a072a032a08670825087307130a0b571a5b073a372a1723172b0528052b2a072a032a08250713082b6b376a0b571a58673b073a372a1723172b0528052b2a072a032a082508230713063b882b6b376a0b571a58673b073a372a1723172)) = box30328_6_gram258_run32 := by decide +kernel

private def box30328_6_gram258_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram258_run32.bind (run row30328Orientation.signs 32 0x87656583637087306520531063b853b76587b3a560738753a3723172805272a032a0531063b853b782b672b5a0b571a5a372a1723172b052b271b3a072a032a08670825087307130a0b571a5b073a372a1723172b0528052))).map Grid.toRows)
private def box30328_6_gram258_run64 : Option (Grid 12) := box30328_6_gram258_run64Rows.map Grid.ofRows
private theorem box30328_6_gram258_run64_eq : (box30328_6_gram258_run32.bind (run row30328Orientation.signs 32 0x87656583637087306520531063b853b76587b3a560738753a3723172805272a032a0531063b853b782b672b5a0b571a5a372a1723172b052b271b3a072a032a08670825087307130a0b571a5b073a372a1723172b0528052)) = box30328_6_gram258_run64 := by decide +kernel

private def box30328_6_gram258_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram258_run64.bind (run row30328Orientation.signs 12 0x87656583637087306520531063b853b76587b3a560738753))).map Grid.toRows)
private def box30328_6_gram258_run96 : Option (Grid 12) := box30328_6_gram258_run96Rows.map Grid.ofRows
private theorem box30328_6_gram258_run96_eq : (box30328_6_gram258_run64.bind (run row30328Orientation.signs 12 0x87656583637087306520531063b853b76587b3a560738753)) = box30328_6_gram258_run96 := by decide +kernel

private theorem box30328_6_gram258_run : box30328_6_gram256_right.bind (run row30328Orientation.signs 108 0x87656583637087306520531063b853b76587b3a560738753a3723172805272a032a0531063b853b782b672b5a0b571a5a372a1723172b052b271b3a072a032a08670825087307130a0b571a5b073a372a1723172b0528052b2a072a032a08250713082b6b376a0b571a58673b073a372a1723172b0528052b2a072a032a082508230713063b882b6b376a0b571a58673b073a372a1723172b052b2a072a032a063707130312063b8b376a0b571a5b0a5a372a172b0526052b2a072a032a08670637065207120a0b571a5b0a5a372a152b052605232702150) = box30328_6_gram258_run96 :=
  run_from_eq row30328Orientation.signs 32 76 0x87656583637087306520531063b853b76587b3a560738753a3723172805272a032a0531063b853b782b672b5a0b571a5a372a1723172b052b271b3a072a032a08670825087307130a0b571a5b073a372a1723172b0528052b2a072a032a08250713082b6b376a0b571a58673b073a372a1723172b0528052b2a072a032a082508230713063b882b6b376a0b571a58673b073a372a1723172b052b2a072a032a063707130312063b8b376a0b571a5b0a5a372a172b0526052b2a072a032a08670637065207120a0b571a5b0a5a372a152b052605232702150 box30328_6_gram258_run0_eq (run_from_eq row30328Orientation.signs 32 44 0x87656583637087306520531063b853b76587b3a560738753a3723172805272a032a0531063b853b782b672b5a0b571a5a372a1723172b052b271b3a072a032a08670825087307130a0b571a5b073a372a1723172b0528052b2a072a032a08250713082b6b376a0b571a58673b073a372a1723172b0528052b2a072a032a082508230713063b882b6b376a0b571a58673b073a372a1723172 box30328_6_gram258_run32_eq (run_from_eq row30328Orientation.signs 32 12 0x87656583637087306520531063b853b76587b3a560738753a3723172805272a032a0531063b853b782b672b5a0b571a5a372a1723172b052b271b3a072a032a08670825087307130a0b571a5b073a372a1723172b0528052 box30328_6_gram258_run64_eq (box30328_6_gram258_run96_eq)))

def box30328_6_gram258 : Tree 12 := .close 108 0x87656583637087306520531063b853b76587b3a560738753a3723172805272a032a0531063b853b782b672b5a0b571a5a372a1723172b052b271b3a072a032a08670825087307130a0b571a5b073a372a1723172b0528052b2a072a032a08250713082b6b376a0b571a58673b073a372a1723172b0528052b2a072a032a082508230713063b882b6b376a0b571a58673b073a372a1723172b052b2a072a032a063707130312063b8b376a0b571a5b0a5a372a172b0526052b2a072a032a08670637065207120a0b571a5b0a5a372a152b052605232702150
private theorem box30328_6_gram258_checked : box30328_6_gram258.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram256_right = true :=
  Tree.checkToFrom_close_eq box30328_6_gram258_run (by decide +kernel)

def box30328_6_gram256 : Tree 12 := .split 23 0xb2a763b8b37672a063b8b376a0b5b052b2a772a086706370a0b571a58073605265b765a7b3a7b0a787b5a1b5ba75 0 5 (146251957670235) box30328_6_gram257 box30328_6_gram258
private theorem box30328_6_gram256_checked : box30328_6_gram256.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram252_right = true :=
  Tree.checkToFrom_split_eq box30328_6_gram256_run box30328_6_gram256_left_eq box30328_6_gram256_right_eq box30328_6_gram257_checked box30328_6_gram258_checked

def box30328_6_gram252 : Tree 12 := .split 3 0x6372327072a0 5 7 (-137124678549732) box30328_6_gram253 box30328_6_gram256
private theorem box30328_6_gram252_checked : box30328_6_gram252.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram251_left = true :=
  Tree.checkToFrom_split_eq box30328_6_gram252_run box30328_6_gram252_left_eq box30328_6_gram252_right_eq box30328_6_gram253_checked box30328_6_gram256_checked

private def box30328_6_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram251_right.bind (run row30328Orientation.signs 32 0x53a771a5a372a1723172a07272a032a0713071a5a1723172a07272a032a0713071a5a372a1723172a072713071a5a172317272a032a0713071a5a372a1723172a07272a032a0713071a5a372a1723172a07272a032a0713071a531a26572a372a172a07272a07130712031a2a372a072327072a0a07272a06372a07272a0a120a073807332707230))).map Grid.toRows)
private def box30328_6_gram259_run0 : Option (Grid 12) := box30328_6_gram259_run0Rows.map Grid.ofRows
private theorem box30328_6_gram259_run0_eq : (box30328_6_gram251_right.bind (run row30328Orientation.signs 32 0x53a771a5a372a1723172a07272a032a0713071a5a1723172a07272a032a0713071a5a372a1723172a072713071a5a172317272a032a0713071a5a372a1723172a07272a032a0713071a5a372a1723172a07272a032a0713071a531a26572a372a172a07272a07130712031a2a372a072327072a0a07272a06372a07272a0a120a073807332707230)) = box30328_6_gram259_run0 := by decide +kernel

private def box30328_6_gram259_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram259_run0.bind (run row30328Orientation.signs 32 0x53a771a5a372a1723172a07272a032a0713071a5a1723172a07272a032a0713071a5a372a1723172a072713071a5a172317272a032a0713071a5a372a1723172a07272a032a07130))).map Grid.toRows)
private def box30328_6_gram259_run32 : Option (Grid 12) := box30328_6_gram259_run32Rows.map Grid.ofRows
private theorem box30328_6_gram259_run32_eq : (box30328_6_gram259_run0.bind (run row30328Orientation.signs 32 0x53a771a5a372a1723172a07272a032a0713071a5a1723172a07272a032a0713071a5a372a1723172a072713071a5a172317272a032a0713071a5a372a1723172a07272a032a07130)) = box30328_6_gram259_run32 := by decide +kernel

private def box30328_6_gram259_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram259_run32.bind (run row30328Orientation.signs 4 0x53a771a5a372a172))).map Grid.toRows)
private def box30328_6_gram259_run64 : Option (Grid 12) := box30328_6_gram259_run64Rows.map Grid.ofRows
private theorem box30328_6_gram259_run64_eq : (box30328_6_gram259_run32.bind (run row30328Orientation.signs 4 0x53a771a5a372a172)) = box30328_6_gram259_run64 := by decide +kernel

private theorem box30328_6_gram259_run : box30328_6_gram251_right.bind (run row30328Orientation.signs 68 0x53a771a5a372a1723172a07272a032a0713071a5a1723172a07272a032a0713071a5a372a1723172a072713071a5a172317272a032a0713071a5a372a1723172a07272a032a0713071a5a372a1723172a07272a032a0713071a531a26572a372a172a07272a07130712031a2a372a072327072a0a07272a06372a07272a0a120a073807332707230) = box30328_6_gram259_run64 :=
  run_from_eq row30328Orientation.signs 32 36 0x53a771a5a372a1723172a07272a032a0713071a5a1723172a07272a032a0713071a5a372a1723172a072713071a5a172317272a032a0713071a5a372a1723172a07272a032a0713071a5a372a1723172a07272a032a0713071a531a26572a372a172a07272a07130712031a2a372a072327072a0a07272a06372a07272a0a120a073807332707230 box30328_6_gram259_run0_eq (run_from_eq row30328Orientation.signs 32 4 0x53a771a5a372a1723172a07272a032a0713071a5a1723172a07272a032a0713071a5a372a1723172a072713071a5a172317272a032a0713071a5a372a1723172a07272a032a07130 box30328_6_gram259_run32_eq (box30328_6_gram259_run64_eq))

private def box30328_6_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram259_run64 0 0 5 7 (-137124678549732) false).map Grid.toRows)
private def box30328_6_gram259_left : Option (Grid 12) := box30328_6_gram259_leftRows.map Grid.ofRows
private theorem box30328_6_gram259_left_eq : splitChild? row30328Orientation.signs box30328_6_gram259_run64 0 0 5 7 (-137124678549732) false = box30328_6_gram259_left := by decide +kernel

private def box30328_6_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram259_run64 0 0 5 7 (-137124678549732) true).map Grid.toRows)
private def box30328_6_gram259_right : Option (Grid 12) := box30328_6_gram259_rightRows.map Grid.ofRows
private theorem box30328_6_gram259_right_eq : splitChild? row30328Orientation.signs box30328_6_gram259_run64 0 0 5 7 (-137124678549732) true = box30328_6_gram259_right := by decide +kernel

private def box30328_6_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram259_left.bind (run row30328Orientation.signs 32 0x20b6b086b265658380736073538280526052653287b086b086a065a063a032a0531063b853b782b680b6a0b5a8538253a6726572a3723172b0526052a8b0a6b0b3a0b2a072a032a0865082306520531053b7a0b5b3a26572a3723172b052605286a0b2a072a032a0a8b7b2a7b0a7a0b571a5b0a5ba75a853a6726572a372a172b0526052b27172a032a071305310))).map Grid.toRows)
private def box30328_6_gram260_run0 : Option (Grid 12) := box30328_6_gram260_run0Rows.map Grid.ofRows
private theorem box30328_6_gram260_run0_eq : (box30328_6_gram259_left.bind (run row30328Orientation.signs 32 0x20b6b086b265658380736073538280526052653287b086b086a065a063a032a0531063b853b782b680b6a0b5a8538253a6726572a3723172b0526052a8b0a6b0b3a0b2a072a032a0865082306520531053b7a0b5b3a26572a3723172b052605286a0b2a072a032a0a8b7b2a7b0a7a0b571a5b0a5ba75a853a6726572a372a172b0526052b27172a032a071305310)) = box30328_6_gram260_run0 := by decide +kernel

private def box30328_6_gram260_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram260_run0.bind (run row30328Orientation.signs 32 0x20b6b086b265658380736073538280526052653287b086b086a065a063a032a0531063b853b782b680b6a0b5a8538253a6726572a3723172b0526052a8b0a6b0b3a0b2a072a032a0865082306520))).map Grid.toRows)
private def box30328_6_gram260_run32 : Option (Grid 12) := box30328_6_gram260_run32Rows.map Grid.ofRows
private theorem box30328_6_gram260_run32_eq : (box30328_6_gram260_run0.bind (run row30328Orientation.signs 32 0x20b6b086b265658380736073538280526052653287b086b086a065a063a032a0531063b853b782b680b6a0b5a8538253a6726572a3723172b0526052a8b0a6b0b3a0b2a072a032a0865082306520)) = box30328_6_gram260_run32 := by decide +kernel

private def box30328_6_gram260_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram260_run32.bind (run row30328Orientation.signs 7 0x20b6b086b2656583807360735382))).map Grid.toRows)
private def box30328_6_gram260_run64 : Option (Grid 12) := box30328_6_gram260_run64Rows.map Grid.ofRows
private theorem box30328_6_gram260_run64_eq : (box30328_6_gram260_run32.bind (run row30328Orientation.signs 7 0x20b6b086b2656583807360735382)) = box30328_6_gram260_run64 := by decide +kernel

private theorem box30328_6_gram260_run : box30328_6_gram259_left.bind (run row30328Orientation.signs 71 0x20b6b086b265658380736073538280526052653287b086b086a065a063a032a0531063b853b782b680b6a0b5a8538253a6726572a3723172b0526052a8b0a6b0b3a0b2a072a032a0865082306520531053b7a0b5b3a26572a3723172b052605286a0b2a072a032a0a8b7b2a7b0a7a0b571a5b0a5ba75a853a6726572a372a172b0526052b27172a032a071305310) = box30328_6_gram260_run64 :=
  run_from_eq row30328Orientation.signs 32 39 0x20b6b086b265658380736073538280526052653287b086b086a065a063a032a0531063b853b782b680b6a0b5a8538253a6726572a3723172b0526052a8b0a6b0b3a0b2a072a032a0865082306520531053b7a0b5b3a26572a3723172b052605286a0b2a072a032a0a8b7b2a7b0a7a0b571a5b0a5ba75a853a6726572a372a172b0526052b27172a032a071305310 box30328_6_gram260_run0_eq (run_from_eq row30328Orientation.signs 32 7 0x20b6b086b265658380736073538280526052653287b086b086a065a063a032a0531063b853b782b680b6a0b5a8538253a6726572a3723172b0526052a8b0a6b0b3a0b2a072a032a0865082306520 box30328_6_gram260_run32_eq (box30328_6_gram260_run64_eq))

def box30328_6_gram260 : Tree 12 := .close 71 0x20b6b086b265658380736073538280526052653287b086b086a065a063a032a0531063b853b782b680b6a0b5a8538253a6726572a3723172b0526052a8b0a6b0b3a0b2a072a032a0865082306520531053b7a0b5b3a26572a3723172b052605286a0b2a072a032a0a8b7b2a7b0a7a0b571a5b0a5ba75a853a6726572a372a172b0526052b27172a032a071305310
private theorem box30328_6_gram260_checked : box30328_6_gram260.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram259_left = true :=
  Tree.checkToFrom_close_eq box30328_6_gram260_run (by decide +kernel)

private def box30328_6_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram259_right.bind (run row30328Orientation.signs 20 0x7620607363b8b3a586a0637053108073a67231726052a8b0a8b7b3a787b571a5b0a5ba75b052b271))).map Grid.toRows)
private def box30328_6_gram261_run0 : Option (Grid 12) := box30328_6_gram261_run0Rows.map Grid.ofRows
private theorem box30328_6_gram261_run0_eq : (box30328_6_gram259_right.bind (run row30328Orientation.signs 20 0x7620607363b8b3a586a0637053108073a67231726052a8b0a8b7b3a787b571a5b0a5ba75b052b271)) = box30328_6_gram261_run0 := by decide +kernel

private theorem box30328_6_gram261_run : box30328_6_gram259_right.bind (run row30328Orientation.signs 20 0x7620607363b8b3a586a0637053108073a67231726052a8b0a8b7b3a787b571a5b0a5ba75b052b271) = box30328_6_gram261_run0 :=
  box30328_6_gram261_run0_eq

def box30328_6_gram261 : Tree 12 := .close 20 0x7620607363b8b3a586a0637053108073a67231726052a8b0a8b7b3a787b571a5b0a5ba75b052b271
private theorem box30328_6_gram261_checked : box30328_6_gram261.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram259_right = true :=
  Tree.checkToFrom_close_eq box30328_6_gram261_run (by decide +kernel)

def box30328_6_gram259 : Tree 12 := .split 68 0x53a771a5a372a1723172a07272a032a0713071a5a1723172a07272a032a0713071a5a372a1723172a072713071a5a172317272a032a0713071a5a372a1723172a07272a032a0713071a5a372a1723172a07272a032a0713071a531a26572a372a172a07272a07130712031a2a372a072327072a0a07272a06372a07272a0a120a073807332707230 5 7 (-137124678549732) box30328_6_gram260 box30328_6_gram261
private theorem box30328_6_gram259_checked : box30328_6_gram259.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram251_right = true :=
  Tree.checkToFrom_split_eq box30328_6_gram259_run box30328_6_gram259_left_eq box30328_6_gram259_right_eq box30328_6_gram260_checked box30328_6_gram261_checked

def box30328_6_gram251 : Tree 12 := .split 2 0xa0522150 0 7 (134486167441727) box30328_6_gram252 box30328_6_gram259
theorem box30328_6_gram251_checked : box30328_6_gram251.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram239_right = true :=
  Tree.checkToFrom_split_eq box30328_6_gram251_run box30328_6_gram251_left_eq box30328_6_gram251_right_eq box30328_6_gram252_checked box30328_6_gram259_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
