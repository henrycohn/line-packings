module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

/-! # Gram checks for row 17503 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_14_gram2023_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2003_right.bind (run row17503Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box17503_14_gram2023_run0 : Option (Grid 11) := box17503_14_gram2023_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2023_run0_eq : (box17503_14_gram2003_right.bind (run row17503Orientation.signs 1 0x91a4)) = box17503_14_gram2023_run0 := by decide +kernel

private theorem box17503_14_gram2023_run : box17503_14_gram2003_right.bind (run row17503Orientation.signs 1 0x91a4) = box17503_14_gram2023_run0 :=
  box17503_14_gram2023_run0_eq

private def box17503_14_gram2023_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2023_run0 0 0 8 10 (-40397740279893) false).map Grid.toRows)
private def box17503_14_gram2023_left : Option (Grid 11) := box17503_14_gram2023_leftRows.map Grid.ofRows
private theorem box17503_14_gram2023_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2023_run0 0 0 8 10 (-40397740279893) false = box17503_14_gram2023_left := by decide +kernel

private def box17503_14_gram2023_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2023_run0 0 0 8 10 (-40397740279893) true).map Grid.toRows)
private def box17503_14_gram2023_right : Option (Grid 11) := box17503_14_gram2023_rightRows.map Grid.ofRows
private theorem box17503_14_gram2023_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2023_run0 0 0 8 10 (-40397740279893) true = box17503_14_gram2023_right := by decide +kernel

private theorem box17503_14_gram2024_run : box17503_14_gram2023_left.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram2023_left :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram2023_left

private def box17503_14_gram2024_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2023_left 0 0 1 8 (164730420639040) false).map Grid.toRows)
private def box17503_14_gram2024_left : Option (Grid 11) := box17503_14_gram2024_leftRows.map Grid.ofRows
private theorem box17503_14_gram2024_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2023_left 0 0 1 8 (164730420639040) false = box17503_14_gram2024_left := by decide +kernel

private def box17503_14_gram2024_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2023_left 0 0 1 8 (164730420639040) true).map Grid.toRows)
private def box17503_14_gram2024_right : Option (Grid 11) := box17503_14_gram2024_rightRows.map Grid.ofRows
private theorem box17503_14_gram2024_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2023_left 0 0 1 8 (164730420639040) true = box17503_14_gram2024_right := by decide +kernel

private def box17503_14_gram2025_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2024_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a093814381a25153a851a89184918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_14_gram2025_run0 : Option (Grid 11) := box17503_14_gram2025_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2025_run0_eq : (box17503_14_gram2024_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a093814381a25153a851a89184918384a1a3819381a0818031)) = box17503_14_gram2025_run0 := by decide +kernel

private def box17503_14_gram2025_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2025_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a093814381a25153a8))).map Grid.toRows)
private def box17503_14_gram2025_run8 : Option (Grid 11) := box17503_14_gram2025_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2025_run8_eq : (box17503_14_gram2025_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a093814381a25153a8)) = box17503_14_gram2025_run8 := by decide +kernel

private def box17503_14_gram2025_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2025_run8.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0))).map Grid.toRows)
private def box17503_14_gram2025_run16 : Option (Grid 11) := box17503_14_gram2025_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2025_run16_eq : (box17503_14_gram2025_run8.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0)) = box17503_14_gram2025_run16 := by decide +kernel

private theorem box17503_14_gram2025_run : box17503_14_gram2024_left.bind (run row17503Orientation.signs 20 0xa28582a0a28582a0a28582a0a28582a093814381a25153a851a89184918384a1a3819381a0818031) = box17503_14_gram2025_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa28582a0a28582a0a28582a0a28582a093814381a25153a851a89184918384a1a3819381a0818031 box17503_14_gram2025_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa28582a0a28582a0a28582a0a28582a093814381a25153a8 box17503_14_gram2025_run8_eq (box17503_14_gram2025_run16_eq))

private def box17503_14_gram2025_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2025_run16 0 0 1 10 (145188335813993) false).map Grid.toRows)
private def box17503_14_gram2025_left : Option (Grid 11) := box17503_14_gram2025_leftRows.map Grid.ofRows
private theorem box17503_14_gram2025_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2025_run16 0 0 1 10 (145188335813993) false = box17503_14_gram2025_left := by decide +kernel

private def box17503_14_gram2025_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2025_run16 0 0 1 10 (145188335813993) true).map Grid.toRows)
private def box17503_14_gram2025_right : Option (Grid 11) := box17503_14_gram2025_rightRows.map Grid.ofRows
private theorem box17503_14_gram2025_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2025_run16 0 0 1 10 (145188335813993) true = box17503_14_gram2025_right := by decide +kernel

private def box17503_14_gram2026_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2025_left.bind (run row17503Orientation.signs 8 0x809490529285954354a19381438182a051a850a8918484a140a1a081))).map Grid.toRows)
private def box17503_14_gram2026_run0 : Option (Grid 11) := box17503_14_gram2026_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2026_run0_eq : (box17503_14_gram2025_left.bind (run row17503Orientation.signs 8 0x809490529285954354a19381438182a051a850a8918484a140a1a081)) = box17503_14_gram2026_run0 := by decide +kernel

private def box17503_14_gram2026_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2026_run0.bind (run row17503Orientation.signs 6 0x809490529285954354a19381))).map Grid.toRows)
private def box17503_14_gram2026_run8 : Option (Grid 11) := box17503_14_gram2026_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2026_run8_eq : (box17503_14_gram2026_run0.bind (run row17503Orientation.signs 6 0x809490529285954354a19381)) = box17503_14_gram2026_run8 := by decide +kernel

private theorem box17503_14_gram2026_run : box17503_14_gram2025_left.bind (run row17503Orientation.signs 14 0x809490529285954354a19381438182a051a850a8918484a140a1a081) = box17503_14_gram2026_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x809490529285954354a19381438182a051a850a8918484a140a1a081 box17503_14_gram2026_run0_eq (box17503_14_gram2026_run8_eq)

def box17503_14_gram2026 : Tree 11 := .close 14 0x809490529285954354a19381438182a051a850a8918484a140a1a081
private theorem box17503_14_gram2026_checked : box17503_14_gram2026.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2025_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2026_run (by decide +kernel)

private def box17503_14_gram2027_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2025_right.bind (run row17503Orientation.signs 8 0x84104098905292a850a8a2859285a943954384a154a140a1a981a381a08182a0))).map Grid.toRows)
private def box17503_14_gram2027_run0 : Option (Grid 11) := box17503_14_gram2027_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2027_run0_eq : (box17503_14_gram2025_right.bind (run row17503Orientation.signs 8 0x84104098905292a850a8a2859285a943954384a154a140a1a981a381a08182a0)) = box17503_14_gram2027_run0 := by decide +kernel

private def box17503_14_gram2027_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2027_run0.bind (run row17503Orientation.signs 8 0x84104098905292a850a8a2859285a943))).map Grid.toRows)
private def box17503_14_gram2027_run8 : Option (Grid 11) := box17503_14_gram2027_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2027_run8_eq : (box17503_14_gram2027_run0.bind (run row17503Orientation.signs 8 0x84104098905292a850a8a2859285a943)) = box17503_14_gram2027_run8 := by decide +kernel

private theorem box17503_14_gram2027_run : box17503_14_gram2025_right.bind (run row17503Orientation.signs 16 0x84104098905292a850a8a2859285a943954384a154a140a1a981a381a08182a0) = box17503_14_gram2027_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x84104098905292a850a8a2859285a943954384a154a140a1a981a381a08182a0 box17503_14_gram2027_run0_eq (box17503_14_gram2027_run8_eq)

def box17503_14_gram2027 : Tree 11 := .close 16 0x84104098905292a850a8a2859285a943954384a154a140a1a981a381a08182a0
private theorem box17503_14_gram2027_checked : box17503_14_gram2027.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2025_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2027_run (by decide +kernel)

def box17503_14_gram2025 : Tree 11 := .split 20 0xa28582a0a28582a0a28582a0a28582a093814381a25153a851a89184918384a1a3819381a0818031 1 10 (145188335813993) box17503_14_gram2026 box17503_14_gram2027
private theorem box17503_14_gram2025_checked : box17503_14_gram2025.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2024_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2025_run box17503_14_gram2025_left_eq box17503_14_gram2025_right_eq box17503_14_gram2026_checked box17503_14_gram2027_checked

private def box17503_14_gram2028_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2024_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a093814381a25191a851a884a1a0818031))).map Grid.toRows)
private def box17503_14_gram2028_run0 : Option (Grid 11) := box17503_14_gram2028_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2028_run0_eq : (box17503_14_gram2024_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a093814381a25191a851a884a1a0818031)) = box17503_14_gram2028_run0 := by decide +kernel

private def box17503_14_gram2028_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2028_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_14_gram2028_run8 : Option (Grid 11) := box17503_14_gram2028_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2028_run8_eq : (box17503_14_gram2028_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0)) = box17503_14_gram2028_run8 := by decide +kernel

private def box17503_14_gram2028_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2028_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_14_gram2028_run16 : Option (Grid 11) := box17503_14_gram2028_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2028_run16_eq : (box17503_14_gram2028_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0)) = box17503_14_gram2028_run16 := by decide +kernel

private def box17503_14_gram2028_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2028_run16.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0))).map Grid.toRows)
private def box17503_14_gram2028_run24 : Option (Grid 11) := box17503_14_gram2028_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2028_run24_eq : (box17503_14_gram2028_run16.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0)) = box17503_14_gram2028_run24 := by decide +kernel

private theorem box17503_14_gram2028_run : box17503_14_gram2024_right.bind (run row17503Orientation.signs 28 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a093814381a25191a851a884a1a0818031) = box17503_14_gram2028_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a093814381a25191a851a884a1a0818031 box17503_14_gram2028_run0_eq (run_from_eq row17503Orientation.signs 8 12 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0 box17503_14_gram2028_run8_eq (run_from_eq row17503Orientation.signs 8 4 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0 box17503_14_gram2028_run16_eq (box17503_14_gram2028_run24_eq)))

private def box17503_14_gram2028_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2028_run24 0 0 1 10 (145188335813993) false).map Grid.toRows)
private def box17503_14_gram2028_left : Option (Grid 11) := box17503_14_gram2028_leftRows.map Grid.ofRows
private theorem box17503_14_gram2028_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2028_run24 0 0 1 10 (145188335813993) false = box17503_14_gram2028_left := by decide +kernel

private def box17503_14_gram2028_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2028_run24 0 0 1 10 (145188335813993) true).map Grid.toRows)
private def box17503_14_gram2028_right : Option (Grid 11) := box17503_14_gram2028_rightRows.map Grid.ofRows
private theorem box17503_14_gram2028_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2028_run24 0 0 1 10 (145188335813993) true = box17503_14_gram2028_right := by decide +kernel

private def box17503_14_gram2029_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2028_left.bind (run row17503Orientation.signs 8 0x4098905295a89285a943954354a1438182a093a853a851a850a8a285a94384a140a1a381a081a94182a0))).map Grid.toRows)
private def box17503_14_gram2029_run0 : Option (Grid 11) := box17503_14_gram2029_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2029_run0_eq : (box17503_14_gram2028_left.bind (run row17503Orientation.signs 8 0x4098905295a89285a943954354a1438182a093a853a851a850a8a285a94384a140a1a381a081a94182a0)) = box17503_14_gram2029_run0 := by decide +kernel

private def box17503_14_gram2029_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2029_run0.bind (run row17503Orientation.signs 8 0x4098905295a89285a943954354a1438182a093a853a851a850a8))).map Grid.toRows)
private def box17503_14_gram2029_run8 : Option (Grid 11) := box17503_14_gram2029_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2029_run8_eq : (box17503_14_gram2029_run0.bind (run row17503Orientation.signs 8 0x4098905295a89285a943954354a1438182a093a853a851a850a8)) = box17503_14_gram2029_run8 := by decide +kernel

private def box17503_14_gram2029_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2029_run8.bind (run row17503Orientation.signs 5 0x4098905295a89285a943))).map Grid.toRows)
private def box17503_14_gram2029_run16 : Option (Grid 11) := box17503_14_gram2029_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2029_run16_eq : (box17503_14_gram2029_run8.bind (run row17503Orientation.signs 5 0x4098905295a89285a943)) = box17503_14_gram2029_run16 := by decide +kernel

private theorem box17503_14_gram2029_run : box17503_14_gram2028_left.bind (run row17503Orientation.signs 21 0x4098905295a89285a943954354a1438182a093a853a851a850a8a285a94384a140a1a381a081a94182a0) = box17503_14_gram2029_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x4098905295a89285a943954354a1438182a093a853a851a850a8a285a94384a140a1a381a081a94182a0 box17503_14_gram2029_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x4098905295a89285a943954354a1438182a093a853a851a850a8 box17503_14_gram2029_run8_eq (box17503_14_gram2029_run16_eq))

def box17503_14_gram2029 : Tree 11 := .close 21 0x4098905295a89285a943954354a1438182a093a853a851a850a8a285a94384a140a1a381a081a94182a0
private theorem box17503_14_gram2029_checked : box17503_14_gram2029.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2028_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2029_run (by decide +kernel)

private def box17503_14_gram2030_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2028_right.bind (run row17503Orientation.signs 8 0xa041409890529285954354a1438182a093a853a851a850a8a94384a1a381a081a941))).map Grid.toRows)
private def box17503_14_gram2030_run0 : Option (Grid 11) := box17503_14_gram2030_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2030_run0_eq : (box17503_14_gram2028_right.bind (run row17503Orientation.signs 8 0xa041409890529285954354a1438182a093a853a851a850a8a94384a1a381a081a941)) = box17503_14_gram2030_run0 := by decide +kernel

private def box17503_14_gram2030_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2030_run0.bind (run row17503Orientation.signs 8 0xa041409890529285954354a1438182a093a8))).map Grid.toRows)
private def box17503_14_gram2030_run8 : Option (Grid 11) := box17503_14_gram2030_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2030_run8_eq : (box17503_14_gram2030_run0.bind (run row17503Orientation.signs 8 0xa041409890529285954354a1438182a093a8)) = box17503_14_gram2030_run8 := by decide +kernel

private def box17503_14_gram2030_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2030_run8.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_14_gram2030_run16 : Option (Grid 11) := box17503_14_gram2030_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2030_run16_eq : (box17503_14_gram2030_run8.bind (run row17503Orientation.signs 1 0xa041)) = box17503_14_gram2030_run16 := by decide +kernel

private theorem box17503_14_gram2030_run : box17503_14_gram2028_right.bind (run row17503Orientation.signs 17 0xa041409890529285954354a1438182a093a853a851a850a8a94384a1a381a081a941) = box17503_14_gram2030_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa041409890529285954354a1438182a093a853a851a850a8a94384a1a381a081a941 box17503_14_gram2030_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa041409890529285954354a1438182a093a8 box17503_14_gram2030_run8_eq (box17503_14_gram2030_run16_eq))

def box17503_14_gram2030 : Tree 11 := .close 17 0xa041409890529285954354a1438182a093a853a851a850a8a94384a1a381a081a941
private theorem box17503_14_gram2030_checked : box17503_14_gram2030.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2028_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2030_run (by decide +kernel)

def box17503_14_gram2028 : Tree 11 := .split 28 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a093814381a25191a851a884a1a0818031 1 10 (145188335813993) box17503_14_gram2029 box17503_14_gram2030
private theorem box17503_14_gram2028_checked : box17503_14_gram2028.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2024_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2028_run box17503_14_gram2028_left_eq box17503_14_gram2028_right_eq box17503_14_gram2029_checked box17503_14_gram2030_checked

def box17503_14_gram2024 : Tree 11 := .split 0 0x0 1 8 (164730420639040) box17503_14_gram2025 box17503_14_gram2028
private theorem box17503_14_gram2024_checked : box17503_14_gram2024.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2023_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2024_run box17503_14_gram2024_left_eq box17503_14_gram2024_right_eq box17503_14_gram2025_checked box17503_14_gram2028_checked

private def box17503_14_gram2031_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2023_right.bind (run row17503Orientation.signs 3 0x904195a840a1))).map Grid.toRows)
private def box17503_14_gram2031_run0 : Option (Grid 11) := box17503_14_gram2031_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2031_run0_eq : (box17503_14_gram2023_right.bind (run row17503Orientation.signs 3 0x904195a840a1)) = box17503_14_gram2031_run0 := by decide +kernel

private theorem box17503_14_gram2031_run : box17503_14_gram2023_right.bind (run row17503Orientation.signs 3 0x904195a840a1) = box17503_14_gram2031_run0 :=
  box17503_14_gram2031_run0_eq

private def box17503_14_gram2031_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2031_run0 0 0 1 8 (164730420639040) false).map Grid.toRows)
private def box17503_14_gram2031_left : Option (Grid 11) := box17503_14_gram2031_leftRows.map Grid.ofRows
private theorem box17503_14_gram2031_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2031_run0 0 0 1 8 (164730420639040) false = box17503_14_gram2031_left := by decide +kernel

private def box17503_14_gram2031_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2031_run0 0 0 1 8 (164730420639040) true).map Grid.toRows)
private def box17503_14_gram2031_right : Option (Grid 11) := box17503_14_gram2031_rightRows.map Grid.ofRows
private theorem box17503_14_gram2031_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2031_run0 0 0 1 8 (164730420639040) true = box17503_14_gram2031_right := by decide +kernel

private def box17503_14_gram2032_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2031_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a091839381a25151a89184918384a19381a0818031))).map Grid.toRows)
private def box17503_14_gram2032_run0 : Option (Grid 11) := box17503_14_gram2032_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2032_run0_eq : (box17503_14_gram2031_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a091839381a25151a89184918384a19381a0818031)) = box17503_14_gram2032_run0 := by decide +kernel

private def box17503_14_gram2032_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2032_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a091839381))).map Grid.toRows)
private def box17503_14_gram2032_run8 : Option (Grid 11) := box17503_14_gram2032_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2032_run8_eq : (box17503_14_gram2032_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a091839381)) = box17503_14_gram2032_run8 := by decide +kernel

private def box17503_14_gram2032_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2032_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_14_gram2032_run16 : Option (Grid 11) := box17503_14_gram2032_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2032_run16_eq : (box17503_14_gram2032_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0)) = box17503_14_gram2032_run16 := by decide +kernel

private theorem box17503_14_gram2032_run : box17503_14_gram2031_left.bind (run row17503Orientation.signs 24 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a091839381a25151a89184918384a19381a0818031) = box17503_14_gram2032_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a091839381a25151a89184918384a19381a0818031 box17503_14_gram2032_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a091839381 box17503_14_gram2032_run8_eq (box17503_14_gram2032_run16_eq))

private def box17503_14_gram2032_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2032_run16 0 0 1 10 (145188335813993) false).map Grid.toRows)
private def box17503_14_gram2032_left : Option (Grid 11) := box17503_14_gram2032_leftRows.map Grid.ofRows
private theorem box17503_14_gram2032_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2032_run16 0 0 1 10 (145188335813993) false = box17503_14_gram2032_left := by decide +kernel

private def box17503_14_gram2032_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2032_run16 0 0 1 10 (145188335813993) true).map Grid.toRows)
private def box17503_14_gram2032_right : Option (Grid 11) := box17503_14_gram2032_rightRows.map Grid.ofRows
private theorem box17503_14_gram2032_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2032_run16 0 0 1 10 (145188335813993) true = box17503_14_gram2032_right := by decide +kernel

private def box17503_14_gram2033_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2032_left.bind (run row17503Orientation.signs 8 0x4210409821a442939052438184909580324093a842989285a94395435092905282a042a093a8a2859285954354a1a9819381438182a053a851a850a8a2859184908484a140a1a381a08182a0))).map Grid.toRows)
private def box17503_14_gram2033_run0 : Option (Grid 11) := box17503_14_gram2033_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2033_run0_eq : (box17503_14_gram2032_left.bind (run row17503Orientation.signs 8 0x4210409821a442939052438184909580324093a842989285a94395435092905282a042a093a8a2859285954354a1a9819381438182a053a851a850a8a2859184908484a140a1a381a08182a0)) = box17503_14_gram2033_run0 := by decide +kernel

private def box17503_14_gram2033_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2033_run0.bind (run row17503Orientation.signs 8 0x4210409821a442939052438184909580324093a842989285a94395435092905282a042a093a8a2859285954354a1a9819381438182a053a851a850a8))).map Grid.toRows)
private def box17503_14_gram2033_run8 : Option (Grid 11) := box17503_14_gram2033_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2033_run8_eq : (box17503_14_gram2033_run0.bind (run row17503Orientation.signs 8 0x4210409821a442939052438184909580324093a842989285a94395435092905282a042a093a8a2859285954354a1a9819381438182a053a851a850a8)) = box17503_14_gram2033_run8 := by decide +kernel

private def box17503_14_gram2033_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2033_run8.bind (run row17503Orientation.signs 8 0x4210409821a442939052438184909580324093a842989285a94395435092905282a042a093a8a28592859543))).map Grid.toRows)
private def box17503_14_gram2033_run16 : Option (Grid 11) := box17503_14_gram2033_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2033_run16_eq : (box17503_14_gram2033_run8.bind (run row17503Orientation.signs 8 0x4210409821a442939052438184909580324093a842989285a94395435092905282a042a093a8a28592859543)) = box17503_14_gram2033_run16 := by decide +kernel

private def box17503_14_gram2033_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2033_run16.bind (run row17503Orientation.signs 8 0x4210409821a442939052438184909580324093a842989285a9439543))).map Grid.toRows)
private def box17503_14_gram2033_run24 : Option (Grid 11) := box17503_14_gram2033_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2033_run24_eq : (box17503_14_gram2033_run16.bind (run row17503Orientation.signs 8 0x4210409821a442939052438184909580324093a842989285a9439543)) = box17503_14_gram2033_run24 := by decide +kernel

private def box17503_14_gram2033_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2033_run24.bind (run row17503Orientation.signs 6 0x4210409821a4429390524381))).map Grid.toRows)
private def box17503_14_gram2033_run32 : Option (Grid 11) := box17503_14_gram2033_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2033_run32_eq : (box17503_14_gram2033_run24.bind (run row17503Orientation.signs 6 0x4210409821a4429390524381)) = box17503_14_gram2033_run32 := by decide +kernel

private theorem box17503_14_gram2033_run : box17503_14_gram2032_left.bind (run row17503Orientation.signs 38 0x4210409821a442939052438184909580324093a842989285a94395435092905282a042a093a8a2859285954354a1a9819381438182a053a851a850a8a2859184908484a140a1a381a08182a0) = box17503_14_gram2033_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x4210409821a442939052438184909580324093a842989285a94395435092905282a042a093a8a2859285954354a1a9819381438182a053a851a850a8a2859184908484a140a1a381a08182a0 box17503_14_gram2033_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x4210409821a442939052438184909580324093a842989285a94395435092905282a042a093a8a2859285954354a1a9819381438182a053a851a850a8 box17503_14_gram2033_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x4210409821a442939052438184909580324093a842989285a94395435092905282a042a093a8a28592859543 box17503_14_gram2033_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x4210409821a442939052438184909580324093a842989285a9439543 box17503_14_gram2033_run24_eq (box17503_14_gram2033_run32_eq))))

def box17503_14_gram2033 : Tree 11 := .close 38 0x4210409821a442939052438184909580324093a842989285a94395435092905282a042a093a8a2859285954354a1a9819381438182a053a851a850a8a2859184908484a140a1a381a08182a0
private theorem box17503_14_gram2033_checked : box17503_14_gram2033.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2032_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2033_run (by decide +kernel)

private def box17503_14_gram2034_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2032_right.bind (run row17503Orientation.signs 8 0x54204210409821a442939052324093a892a84298a2859285a943954354a1438182a042a093a853a851a850a8a28584a140a1a981a381a08182a0))).map Grid.toRows)
private def box17503_14_gram2034_run0 : Option (Grid 11) := box17503_14_gram2034_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2034_run0_eq : (box17503_14_gram2032_right.bind (run row17503Orientation.signs 8 0x54204210409821a442939052324093a892a84298a2859285a943954354a1438182a042a093a853a851a850a8a28584a140a1a981a381a08182a0)) = box17503_14_gram2034_run0 := by decide +kernel

private def box17503_14_gram2034_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2034_run0.bind (run row17503Orientation.signs 8 0x54204210409821a442939052324093a892a84298a2859285a943954354a1438182a042a093a853a851a8))).map Grid.toRows)
private def box17503_14_gram2034_run8 : Option (Grid 11) := box17503_14_gram2034_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2034_run8_eq : (box17503_14_gram2034_run0.bind (run row17503Orientation.signs 8 0x54204210409821a442939052324093a892a84298a2859285a943954354a1438182a042a093a853a851a8)) = box17503_14_gram2034_run8 := by decide +kernel

private def box17503_14_gram2034_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2034_run8.bind (run row17503Orientation.signs 8 0x54204210409821a442939052324093a892a84298a2859285a943))).map Grid.toRows)
private def box17503_14_gram2034_run16 : Option (Grid 11) := box17503_14_gram2034_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2034_run16_eq : (box17503_14_gram2034_run8.bind (run row17503Orientation.signs 8 0x54204210409821a442939052324093a892a84298a2859285a943)) = box17503_14_gram2034_run16 := by decide +kernel

private def box17503_14_gram2034_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2034_run16.bind (run row17503Orientation.signs 5 0x54204210409821a44293))).map Grid.toRows)
private def box17503_14_gram2034_run24 : Option (Grid 11) := box17503_14_gram2034_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2034_run24_eq : (box17503_14_gram2034_run16.bind (run row17503Orientation.signs 5 0x54204210409821a44293)) = box17503_14_gram2034_run24 := by decide +kernel

private theorem box17503_14_gram2034_run : box17503_14_gram2032_right.bind (run row17503Orientation.signs 29 0x54204210409821a442939052324093a892a84298a2859285a943954354a1438182a042a093a853a851a850a8a28584a140a1a981a381a08182a0) = box17503_14_gram2034_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x54204210409821a442939052324093a892a84298a2859285a943954354a1438182a042a093a853a851a850a8a28584a140a1a981a381a08182a0 box17503_14_gram2034_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x54204210409821a442939052324093a892a84298a2859285a943954354a1438182a042a093a853a851a8 box17503_14_gram2034_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x54204210409821a442939052324093a892a84298a2859285a943 box17503_14_gram2034_run16_eq (box17503_14_gram2034_run24_eq)))

def box17503_14_gram2034 : Tree 11 := .close 29 0x54204210409821a442939052324093a892a84298a2859285a943954354a1438182a042a093a853a851a850a8a28584a140a1a981a381a08182a0
private theorem box17503_14_gram2034_checked : box17503_14_gram2034.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2032_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2034_run (by decide +kernel)

def box17503_14_gram2032 : Tree 11 := .split 24 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a091839381a25151a89184918384a19381a0818031 1 10 (145188335813993) box17503_14_gram2033 box17503_14_gram2034
private theorem box17503_14_gram2032_checked : box17503_14_gram2032.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2031_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2032_run box17503_14_gram2032_left_eq box17503_14_gram2032_right_eq box17503_14_gram2033_checked box17503_14_gram2034_checked

private def box17503_14_gram2035_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2031_right.bind (run row17503Orientation.signs 8 0x93a8a94191839381438151a89184918384a1a38193818031))).map Grid.toRows)
private def box17503_14_gram2035_run0 : Option (Grid 11) := box17503_14_gram2035_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2035_run0_eq : (box17503_14_gram2031_right.bind (run row17503Orientation.signs 8 0x93a8a94191839381438151a89184918384a1a38193818031)) = box17503_14_gram2035_run0 := by decide +kernel

private def box17503_14_gram2035_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2035_run0.bind (run row17503Orientation.signs 4 0x93a8a94191839381))).map Grid.toRows)
private def box17503_14_gram2035_run8 : Option (Grid 11) := box17503_14_gram2035_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2035_run8_eq : (box17503_14_gram2035_run0.bind (run row17503Orientation.signs 4 0x93a8a94191839381)) = box17503_14_gram2035_run8 := by decide +kernel

private theorem box17503_14_gram2035_run : box17503_14_gram2031_right.bind (run row17503Orientation.signs 12 0x93a8a94191839381438151a89184918384a1a38193818031) = box17503_14_gram2035_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x93a8a94191839381438151a89184918384a1a38193818031 box17503_14_gram2035_run0_eq (box17503_14_gram2035_run8_eq)

private def box17503_14_gram2035_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2035_run8 0 0 1 10 (145188335813993) false).map Grid.toRows)
private def box17503_14_gram2035_left : Option (Grid 11) := box17503_14_gram2035_leftRows.map Grid.ofRows
private theorem box17503_14_gram2035_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2035_run8 0 0 1 10 (145188335813993) false = box17503_14_gram2035_left := by decide +kernel

private def box17503_14_gram2035_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2035_run8 0 0 1 10 (145188335813993) true).map Grid.toRows)
private def box17503_14_gram2035_right : Option (Grid 11) := box17503_14_gram2035_rightRows.map Grid.ofRows
private theorem box17503_14_gram2035_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2035_run8 0 0 1 10 (145188335813993) true = box17503_14_gram2035_right := by decide +kernel

private def box17503_14_gram2036_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2035_left.bind (run row17503Orientation.signs 8 0x40988094905250a140a1a041849095a8409892859543905243818490a98095a893a89285905282a0a980a94095a8a2859285905282a0a980a2859285905282a0a285928582a0a28582a0a28582a0a28582a0a285954354a1438182a093a853a851a850a89084a94384a140a1a381a081a251))).map Grid.toRows)
private def box17503_14_gram2036_run0 : Option (Grid 11) := box17503_14_gram2036_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2036_run0_eq : (box17503_14_gram2035_left.bind (run row17503Orientation.signs 8 0x40988094905250a140a1a041849095a8409892859543905243818490a98095a893a89285905282a0a980a94095a8a2859285905282a0a980a2859285905282a0a285928582a0a28582a0a28582a0a28582a0a285954354a1438182a093a853a851a850a89084a94384a140a1a381a081a251)) = box17503_14_gram2036_run0 := by decide +kernel

private def box17503_14_gram2036_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2036_run0.bind (run row17503Orientation.signs 8 0x40988094905250a140a1a041849095a8409892859543905243818490a98095a893a89285905282a0a980a94095a8a2859285905282a0a980a2859285905282a0a285928582a0a28582a0a28582a0a28582a0a285954354a1438182a093a853a851a8))).map Grid.toRows)
private def box17503_14_gram2036_run8 : Option (Grid 11) := box17503_14_gram2036_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2036_run8_eq : (box17503_14_gram2036_run0.bind (run row17503Orientation.signs 8 0x40988094905250a140a1a041849095a8409892859543905243818490a98095a893a89285905282a0a980a94095a8a2859285905282a0a980a2859285905282a0a285928582a0a28582a0a28582a0a28582a0a285954354a1438182a093a853a851a8)) = box17503_14_gram2036_run8 := by decide +kernel

private def box17503_14_gram2036_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2036_run8.bind (run row17503Orientation.signs 8 0x40988094905250a140a1a041849095a8409892859543905243818490a98095a893a89285905282a0a980a94095a8a2859285905282a0a980a2859285905282a0a285928582a0a28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_14_gram2036_run16 : Option (Grid 11) := box17503_14_gram2036_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2036_run16_eq : (box17503_14_gram2036_run8.bind (run row17503Orientation.signs 8 0x40988094905250a140a1a041849095a8409892859543905243818490a98095a893a89285905282a0a980a94095a8a2859285905282a0a980a2859285905282a0a285928582a0a28582a0a28582a0a28582a0)) = box17503_14_gram2036_run16 := by decide +kernel

private def box17503_14_gram2036_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2036_run16.bind (run row17503Orientation.signs 8 0x40988094905250a140a1a041849095a8409892859543905243818490a98095a893a89285905282a0a980a94095a8a2859285905282a0a980a2859285905282a0a285))).map Grid.toRows)
private def box17503_14_gram2036_run24 : Option (Grid 11) := box17503_14_gram2036_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2036_run24_eq : (box17503_14_gram2036_run16.bind (run row17503Orientation.signs 8 0x40988094905250a140a1a041849095a8409892859543905243818490a98095a893a89285905282a0a980a94095a8a2859285905282a0a980a2859285905282a0a285)) = box17503_14_gram2036_run24 := by decide +kernel

private def box17503_14_gram2036_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2036_run24.bind (run row17503Orientation.signs 8 0x40988094905250a140a1a041849095a8409892859543905243818490a98095a893a89285905282a0a980a94095a8a2859285))).map Grid.toRows)
private def box17503_14_gram2036_run32 : Option (Grid 11) := box17503_14_gram2036_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2036_run32_eq : (box17503_14_gram2036_run24.bind (run row17503Orientation.signs 8 0x40988094905250a140a1a041849095a8409892859543905243818490a98095a893a89285905282a0a980a94095a8a2859285)) = box17503_14_gram2036_run32 := by decide +kernel

private def box17503_14_gram2036_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2036_run32.bind (run row17503Orientation.signs 8 0x40988094905250a140a1a041849095a8409892859543905243818490a98095a893a8))).map Grid.toRows)
private def box17503_14_gram2036_run40 : Option (Grid 11) := box17503_14_gram2036_run40Rows.map Grid.ofRows
private theorem box17503_14_gram2036_run40_eq : (box17503_14_gram2036_run32.bind (run row17503Orientation.signs 8 0x40988094905250a140a1a041849095a8409892859543905243818490a98095a893a8)) = box17503_14_gram2036_run40 := by decide +kernel

private def box17503_14_gram2036_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2036_run40.bind (run row17503Orientation.signs 8 0x40988094905250a140a1a041849095a84098))).map Grid.toRows)
private def box17503_14_gram2036_run48 : Option (Grid 11) := box17503_14_gram2036_run48Rows.map Grid.ofRows
private theorem box17503_14_gram2036_run48_eq : (box17503_14_gram2036_run40.bind (run row17503Orientation.signs 8 0x40988094905250a140a1a041849095a84098)) = box17503_14_gram2036_run48 := by decide +kernel

private def box17503_14_gram2036_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2036_run48.bind (run row17503Orientation.signs 1 0x4098))).map Grid.toRows)
private def box17503_14_gram2036_run56 : Option (Grid 11) := box17503_14_gram2036_run56Rows.map Grid.ofRows
private theorem box17503_14_gram2036_run56_eq : (box17503_14_gram2036_run48.bind (run row17503Orientation.signs 1 0x4098)) = box17503_14_gram2036_run56 := by decide +kernel

private theorem box17503_14_gram2036_run : box17503_14_gram2035_left.bind (run row17503Orientation.signs 57 0x40988094905250a140a1a041849095a8409892859543905243818490a98095a893a89285905282a0a980a94095a8a2859285905282a0a980a2859285905282a0a285928582a0a28582a0a28582a0a28582a0a285954354a1438182a093a853a851a850a89084a94384a140a1a381a081a251) = box17503_14_gram2036_run56 :=
  run_from_eq row17503Orientation.signs 8 49 0x40988094905250a140a1a041849095a8409892859543905243818490a98095a893a89285905282a0a980a94095a8a2859285905282a0a980a2859285905282a0a285928582a0a28582a0a28582a0a28582a0a285954354a1438182a093a853a851a850a89084a94384a140a1a381a081a251 box17503_14_gram2036_run0_eq (run_from_eq row17503Orientation.signs 8 41 0x40988094905250a140a1a041849095a8409892859543905243818490a98095a893a89285905282a0a980a94095a8a2859285905282a0a980a2859285905282a0a285928582a0a28582a0a28582a0a28582a0a285954354a1438182a093a853a851a8 box17503_14_gram2036_run8_eq (run_from_eq row17503Orientation.signs 8 33 0x40988094905250a140a1a041849095a8409892859543905243818490a98095a893a89285905282a0a980a94095a8a2859285905282a0a980a2859285905282a0a285928582a0a28582a0a28582a0a28582a0 box17503_14_gram2036_run16_eq (run_from_eq row17503Orientation.signs 8 25 0x40988094905250a140a1a041849095a8409892859543905243818490a98095a893a89285905282a0a980a94095a8a2859285905282a0a980a2859285905282a0a285 box17503_14_gram2036_run24_eq (run_from_eq row17503Orientation.signs 8 17 0x40988094905250a140a1a041849095a8409892859543905243818490a98095a893a89285905282a0a980a94095a8a2859285 box17503_14_gram2036_run32_eq (run_from_eq row17503Orientation.signs 8 9 0x40988094905250a140a1a041849095a8409892859543905243818490a98095a893a8 box17503_14_gram2036_run40_eq (run_from_eq row17503Orientation.signs 8 1 0x40988094905250a140a1a041849095a84098 box17503_14_gram2036_run48_eq (box17503_14_gram2036_run56_eq)))))))

def box17503_14_gram2036 : Tree 11 := .close 57 0x40988094905250a140a1a041849095a8409892859543905243818490a98095a893a89285905282a0a980a94095a8a2859285905282a0a980a2859285905282a0a285928582a0a28582a0a28582a0a28582a0a285954354a1438182a093a853a851a850a89084a94384a140a1a381a081a251
private theorem box17503_14_gram2036_checked : box17503_14_gram2036.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2035_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2036_run (by decide +kernel)

private def box17503_14_gram2037_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2035_right.bind (run row17503Orientation.signs 8 0x80944093905295a893a89285a943954343818490a9809052928582a0a28582a0a28582a0a28582a0954354a14381a251215093a853a851a890a850a8a94384a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram2037_run0 : Option (Grid 11) := box17503_14_gram2037_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2037_run0_eq : (box17503_14_gram2035_right.bind (run row17503Orientation.signs 8 0x80944093905295a893a89285a943954343818490a9809052928582a0a28582a0a28582a0a28582a0954354a14381a251215093a853a851a890a850a8a94384a140a1a381a081)) = box17503_14_gram2037_run0 := by decide +kernel

private def box17503_14_gram2037_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2037_run0.bind (run row17503Orientation.signs 8 0x80944093905295a893a89285a943954343818490a9809052928582a0a28582a0a28582a0a28582a0954354a14381a251215093a853a8))).map Grid.toRows)
private def box17503_14_gram2037_run8 : Option (Grid 11) := box17503_14_gram2037_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2037_run8_eq : (box17503_14_gram2037_run0.bind (run row17503Orientation.signs 8 0x80944093905295a893a89285a943954343818490a9809052928582a0a28582a0a28582a0a28582a0954354a14381a251215093a853a8)) = box17503_14_gram2037_run8 := by decide +kernel

private def box17503_14_gram2037_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2037_run8.bind (run row17503Orientation.signs 8 0x80944093905295a893a89285a943954343818490a9809052928582a0a28582a0a28582a0a285))).map Grid.toRows)
private def box17503_14_gram2037_run16 : Option (Grid 11) := box17503_14_gram2037_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2037_run16_eq : (box17503_14_gram2037_run8.bind (run row17503Orientation.signs 8 0x80944093905295a893a89285a943954343818490a9809052928582a0a28582a0a28582a0a285)) = box17503_14_gram2037_run16 := by decide +kernel

private def box17503_14_gram2037_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2037_run16.bind (run row17503Orientation.signs 8 0x80944093905295a893a89285a943954343818490a980))).map Grid.toRows)
private def box17503_14_gram2037_run24 : Option (Grid 11) := box17503_14_gram2037_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2037_run24_eq : (box17503_14_gram2037_run16.bind (run row17503Orientation.signs 8 0x80944093905295a893a89285a943954343818490a980)) = box17503_14_gram2037_run24 := by decide +kernel

private def box17503_14_gram2037_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2037_run24.bind (run row17503Orientation.signs 3 0x809440939052))).map Grid.toRows)
private def box17503_14_gram2037_run32 : Option (Grid 11) := box17503_14_gram2037_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2037_run32_eq : (box17503_14_gram2037_run24.bind (run row17503Orientation.signs 3 0x809440939052)) = box17503_14_gram2037_run32 := by decide +kernel

private theorem box17503_14_gram2037_run : box17503_14_gram2035_right.bind (run row17503Orientation.signs 35 0x80944093905295a893a89285a943954343818490a9809052928582a0a28582a0a28582a0a28582a0954354a14381a251215093a853a851a890a850a8a94384a140a1a381a081) = box17503_14_gram2037_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x80944093905295a893a89285a943954343818490a9809052928582a0a28582a0a28582a0a28582a0954354a14381a251215093a853a851a890a850a8a94384a140a1a381a081 box17503_14_gram2037_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x80944093905295a893a89285a943954343818490a9809052928582a0a28582a0a28582a0a28582a0954354a14381a251215093a853a8 box17503_14_gram2037_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x80944093905295a893a89285a943954343818490a9809052928582a0a28582a0a28582a0a285 box17503_14_gram2037_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x80944093905295a893a89285a943954343818490a980 box17503_14_gram2037_run24_eq (box17503_14_gram2037_run32_eq))))

def box17503_14_gram2037 : Tree 11 := .close 35 0x80944093905295a893a89285a943954343818490a9809052928582a0a28582a0a28582a0a28582a0954354a14381a251215093a853a851a890a850a8a94384a140a1a381a081
private theorem box17503_14_gram2037_checked : box17503_14_gram2037.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2035_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2037_run (by decide +kernel)

def box17503_14_gram2035 : Tree 11 := .split 12 0x93a8a94191839381438151a89184918384a1a38193818031 1 10 (145188335813993) box17503_14_gram2036 box17503_14_gram2037
private theorem box17503_14_gram2035_checked : box17503_14_gram2035.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2031_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2035_run box17503_14_gram2035_left_eq box17503_14_gram2035_right_eq box17503_14_gram2036_checked box17503_14_gram2037_checked

def box17503_14_gram2031 : Tree 11 := .split 3 0x904195a840a1 1 8 (164730420639040) box17503_14_gram2032 box17503_14_gram2035
private theorem box17503_14_gram2031_checked : box17503_14_gram2031.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2023_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2031_run box17503_14_gram2031_left_eq box17503_14_gram2031_right_eq box17503_14_gram2032_checked box17503_14_gram2035_checked

def box17503_14_gram2023 : Tree 11 := .split 1 0x91a4 8 10 (-40397740279893) box17503_14_gram2024 box17503_14_gram2031
theorem box17503_14_gram2023_checked : box17503_14_gram2023.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2003_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2023_run box17503_14_gram2023_left_eq box17503_14_gram2023_right_eq box17503_14_gram2024_checked box17503_14_gram2031_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
