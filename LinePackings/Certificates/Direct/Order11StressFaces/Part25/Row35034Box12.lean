module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part25.Row35034Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part25.Row35034Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 35034 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box35034_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row35034Pattern row35034Cuts (199376114722296, 199805979788291)))).map Grid.toRows)
private def box35034_12_start : Option (Grid 11) := box35034_12_startRows.map Grid.ofRows
private theorem box35034_12_start_eq : (some (angleStart row35034Pattern row35034Cuts (199376114722296, 199805979788291))) = box35034_12_start := by decide +kernel

private def box35034_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_start.bind (run row35034Orientation.signs 6 0x3210a4815021439021509140))).map Grid.toRows)
private def box35034_12_gram0_run0 : Option (Grid 11) := box35034_12_gram0_run0Rows.map Grid.ofRows
private theorem box35034_12_gram0_run0_eq : (box35034_12_start.bind (run row35034Orientation.signs 6 0x3210a4815021439021509140)) = box35034_12_gram0_run0 := by decide +kernel

private theorem box35034_12_gram0_run : box35034_12_start.bind (run row35034Orientation.signs 6 0x3210a4815021439021509140) = box35034_12_gram0_run0 :=
  box35034_12_gram0_run0_eq

private def box35034_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_12_gram0_run0 0 0 1 7 (-100388837219631) false).map Grid.toRows)
private def box35034_12_gram0_left : Option (Grid 11) := box35034_12_gram0_leftRows.map Grid.ofRows
private theorem box35034_12_gram0_left_eq : splitChild? row35034Orientation.signs box35034_12_gram0_run0 0 0 1 7 (-100388837219631) false = box35034_12_gram0_left := by decide +kernel

private def box35034_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_12_gram0_run0 0 0 1 7 (-100388837219631) true).map Grid.toRows)
private def box35034_12_gram0_right : Option (Grid 11) := box35034_12_gram0_rightRows.map Grid.ofRows
private theorem box35034_12_gram0_right_eq : splitChild? row35034Orientation.signs box35034_12_gram0_run0 0 0 1 7 (-100388837219631) true = box35034_12_gram0_right := by decide +kernel

private def box35034_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram0_left.bind (run row35034Orientation.signs 4 0x9174a78182717351))).map Grid.toRows)
private def box35034_12_gram1_run0 : Option (Grid 11) := box35034_12_gram1_run0Rows.map Grid.ofRows
private theorem box35034_12_gram1_run0_eq : (box35034_12_gram0_left.bind (run row35034Orientation.signs 4 0x9174a78182717351)) = box35034_12_gram1_run0 := by decide +kernel

private theorem box35034_12_gram1_run : box35034_12_gram0_left.bind (run row35034Orientation.signs 4 0x9174a78182717351) = box35034_12_gram1_run0 :=
  box35034_12_gram1_run0_eq

private def box35034_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_12_gram1_run0 0 0 3 7 (83480564102543) false).map Grid.toRows)
private def box35034_12_gram1_left : Option (Grid 11) := box35034_12_gram1_leftRows.map Grid.ofRows
private theorem box35034_12_gram1_left_eq : splitChild? row35034Orientation.signs box35034_12_gram1_run0 0 0 3 7 (83480564102543) false = box35034_12_gram1_left := by decide +kernel

private def box35034_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_12_gram1_run0 0 0 3 7 (83480564102543) true).map Grid.toRows)
private def box35034_12_gram1_right : Option (Grid 11) := box35034_12_gram1_rightRows.map Grid.ofRows
private theorem box35034_12_gram1_right_eq : splitChild? row35034Orientation.signs box35034_12_gram1_run0 0 0 3 7 (83480564102543) true = box35034_12_gram1_right := by decide +kernel

private theorem box35034_12_gram2_run : box35034_12_gram1_left.bind (run row35034Orientation.signs 0 0x0) = box35034_12_gram1_left :=
  run_from_zero row35034Orientation.signs 0 box35034_12_gram1_left

private def box35034_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_12_gram1_left 0 0 1 7 (-150097408503961) false).map Grid.toRows)
private def box35034_12_gram2_left : Option (Grid 11) := box35034_12_gram2_leftRows.map Grid.ofRows
private theorem box35034_12_gram2_left_eq : splitChild? row35034Orientation.signs box35034_12_gram1_left 0 0 1 7 (-150097408503961) false = box35034_12_gram2_left := by decide +kernel

private def box35034_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_12_gram1_left 0 0 1 7 (-150097408503961) true).map Grid.toRows)
private def box35034_12_gram2_right : Option (Grid 11) := box35034_12_gram2_rightRows.map Grid.ofRows
private theorem box35034_12_gram2_right_eq : splitChild? row35034Orientation.signs box35034_12_gram1_left 0 0 1 7 (-150097408503961) true = box35034_12_gram2_right := by decide +kernel

private def box35034_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram2_left.bind (run row35034Orientation.signs 8 0xa92121303210a9839253a281a321954021303210a1757193a281a75121303210a17595749174a751a45150219840974021303210a1752175a7815471827132717041))).map Grid.toRows)
private def box35034_12_gram3_run0 : Option (Grid 11) := box35034_12_gram3_run0Rows.map Grid.ofRows
private theorem box35034_12_gram3_run0_eq : (box35034_12_gram2_left.bind (run row35034Orientation.signs 8 0xa92121303210a9839253a281a321954021303210a1757193a281a75121303210a17595749174a751a45150219840974021303210a1752175a7815471827132717041)) = box35034_12_gram3_run0 := by decide +kernel

private def box35034_12_gram3_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram3_run0.bind (run row35034Orientation.signs 8 0xa92121303210a9839253a281a321954021303210a1757193a281a75121303210a17595749174a751a4515021984097402130))).map Grid.toRows)
private def box35034_12_gram3_run8 : Option (Grid 11) := box35034_12_gram3_run8Rows.map Grid.ofRows
private theorem box35034_12_gram3_run8_eq : (box35034_12_gram3_run0.bind (run row35034Orientation.signs 8 0xa92121303210a9839253a281a321954021303210a1757193a281a75121303210a17595749174a751a4515021984097402130)) = box35034_12_gram3_run8 := by decide +kernel

private def box35034_12_gram3_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram3_run8.bind (run row35034Orientation.signs 8 0xa92121303210a9839253a281a321954021303210a1757193a281a75121303210a175))).map Grid.toRows)
private def box35034_12_gram3_run16 : Option (Grid 11) := box35034_12_gram3_run16Rows.map Grid.ofRows
private theorem box35034_12_gram3_run16_eq : (box35034_12_gram3_run8.bind (run row35034Orientation.signs 8 0xa92121303210a9839253a281a321954021303210a1757193a281a75121303210a175)) = box35034_12_gram3_run16 := by decide +kernel

private def box35034_12_gram3_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram3_run16.bind (run row35034Orientation.signs 8 0xa92121303210a9839253a281a32195402130))).map Grid.toRows)
private def box35034_12_gram3_run24 : Option (Grid 11) := box35034_12_gram3_run24Rows.map Grid.ofRows
private theorem box35034_12_gram3_run24_eq : (box35034_12_gram3_run16.bind (run row35034Orientation.signs 8 0xa92121303210a9839253a281a32195402130)) = box35034_12_gram3_run24 := by decide +kernel

private def box35034_12_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram3_run24.bind (run row35034Orientation.signs 1 0xa921))).map Grid.toRows)
private def box35034_12_gram3_run32 : Option (Grid 11) := box35034_12_gram3_run32Rows.map Grid.ofRows
private theorem box35034_12_gram3_run32_eq : (box35034_12_gram3_run24.bind (run row35034Orientation.signs 1 0xa921)) = box35034_12_gram3_run32 := by decide +kernel

private theorem box35034_12_gram3_run : box35034_12_gram2_left.bind (run row35034Orientation.signs 33 0xa92121303210a9839253a281a321954021303210a1757193a281a75121303210a17595749174a751a45150219840974021303210a1752175a7815471827132717041) = box35034_12_gram3_run32 :=
  run_from_eq row35034Orientation.signs 8 25 0xa92121303210a9839253a281a321954021303210a1757193a281a75121303210a17595749174a751a45150219840974021303210a1752175a7815471827132717041 box35034_12_gram3_run0_eq (run_from_eq row35034Orientation.signs 8 17 0xa92121303210a9839253a281a321954021303210a1757193a281a75121303210a17595749174a751a4515021984097402130 box35034_12_gram3_run8_eq (run_from_eq row35034Orientation.signs 8 9 0xa92121303210a9839253a281a321954021303210a1757193a281a75121303210a175 box35034_12_gram3_run16_eq (run_from_eq row35034Orientation.signs 8 1 0xa92121303210a9839253a281a32195402130 box35034_12_gram3_run24_eq (box35034_12_gram3_run32_eq))))

private def box35034_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_12_gram3_run32 0 0 3 7 (42226129376756) false).map Grid.toRows)
private def box35034_12_gram3_left : Option (Grid 11) := box35034_12_gram3_leftRows.map Grid.ofRows
private theorem box35034_12_gram3_left_eq : splitChild? row35034Orientation.signs box35034_12_gram3_run32 0 0 3 7 (42226129376756) false = box35034_12_gram3_left := by decide +kernel

private def box35034_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_12_gram3_run32 0 0 3 7 (42226129376756) true).map Grid.toRows)
private def box35034_12_gram3_right : Option (Grid 11) := box35034_12_gram3_rightRows.map Grid.ofRows
private theorem box35034_12_gram3_right_eq : splitChild? row35034Orientation.signs box35034_12_gram3_run32 0 0 3 7 (42226129376756) true = box35034_12_gram3_right := by decide +kernel

private def box35034_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram3_left.bind (run row35034Orientation.signs 8 0x53219740a17595739273527391739073a751))).map Grid.toRows)
private def box35034_12_gram4_run0 : Option (Grid 11) := box35034_12_gram4_run0Rows.map Grid.ofRows
private theorem box35034_12_gram4_run0_eq : (box35034_12_gram3_left.bind (run row35034Orientation.signs 8 0x53219740a17595739273527391739073a751)) = box35034_12_gram4_run0 := by decide +kernel

private def box35034_12_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram4_run0.bind (run row35034Orientation.signs 1 0x5321))).map Grid.toRows)
private def box35034_12_gram4_run8 : Option (Grid 11) := box35034_12_gram4_run8Rows.map Grid.ofRows
private theorem box35034_12_gram4_run8_eq : (box35034_12_gram4_run0.bind (run row35034Orientation.signs 1 0x5321)) = box35034_12_gram4_run8 := by decide +kernel

private theorem box35034_12_gram4_run : box35034_12_gram3_left.bind (run row35034Orientation.signs 9 0x53219740a17595739273527391739073a751) = box35034_12_gram4_run8 :=
  run_from_eq row35034Orientation.signs 8 1 0x53219740a17595739273527391739073a751 box35034_12_gram4_run0_eq (box35034_12_gram4_run8_eq)

private def box35034_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_12_gram4_run8 0 0 1 7 (-174398134327983) false).map Grid.toRows)
private def box35034_12_gram4_left : Option (Grid 11) := box35034_12_gram4_leftRows.map Grid.ofRows
private theorem box35034_12_gram4_left_eq : splitChild? row35034Orientation.signs box35034_12_gram4_run8 0 0 1 7 (-174398134327983) false = box35034_12_gram4_left := by decide +kernel

private def box35034_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_12_gram4_run8 0 0 1 7 (-174398134327983) true).map Grid.toRows)
private def box35034_12_gram4_right : Option (Grid 11) := box35034_12_gram4_rightRows.map Grid.ofRows
private theorem box35034_12_gram4_right_eq : splitChild? row35034Orientation.signs box35034_12_gram4_run8 0 0 1 7 (-174398134327983) true = box35034_12_gram4_right := by decide +kernel

private def box35034_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram4_left.bind (run row35034Orientation.signs 8 0x40a9a496a075a094a083a97390735073645365a2a452a3526352a781a28154714371827132718071a7517031))).map Grid.toRows)
private def box35034_12_gram5_run0 : Option (Grid 11) := box35034_12_gram5_run0Rows.map Grid.ofRows
private theorem box35034_12_gram5_run0_eq : (box35034_12_gram4_left.bind (run row35034Orientation.signs 8 0x40a9a496a075a094a083a97390735073645365a2a452a3526352a781a28154714371827132718071a7517031)) = box35034_12_gram5_run0 := by decide +kernel

private def box35034_12_gram5_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram5_run0.bind (run row35034Orientation.signs 8 0x40a9a496a075a094a083a97390735073645365a2a452a3526352a781))).map Grid.toRows)
private def box35034_12_gram5_run8 : Option (Grid 11) := box35034_12_gram5_run8Rows.map Grid.ofRows
private theorem box35034_12_gram5_run8_eq : (box35034_12_gram5_run0.bind (run row35034Orientation.signs 8 0x40a9a496a075a094a083a97390735073645365a2a452a3526352a781)) = box35034_12_gram5_run8 := by decide +kernel

private def box35034_12_gram5_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram5_run8.bind (run row35034Orientation.signs 6 0x40a9a496a075a094a083a973))).map Grid.toRows)
private def box35034_12_gram5_run16 : Option (Grid 11) := box35034_12_gram5_run16Rows.map Grid.ofRows
private theorem box35034_12_gram5_run16_eq : (box35034_12_gram5_run8.bind (run row35034Orientation.signs 6 0x40a9a496a075a094a083a973)) = box35034_12_gram5_run16 := by decide +kernel

private theorem box35034_12_gram5_run : box35034_12_gram4_left.bind (run row35034Orientation.signs 22 0x40a9a496a075a094a083a97390735073645365a2a452a3526352a781a28154714371827132718071a7517031) = box35034_12_gram5_run16 :=
  run_from_eq row35034Orientation.signs 8 14 0x40a9a496a075a094a083a97390735073645365a2a452a3526352a781a28154714371827132718071a7517031 box35034_12_gram5_run0_eq (run_from_eq row35034Orientation.signs 8 6 0x40a9a496a075a094a083a97390735073645365a2a452a3526352a781 box35034_12_gram5_run8_eq (box35034_12_gram5_run16_eq))

def box35034_12_gram5 : Tree 11 := .close 22 0x40a9a496a075a094a083a97390735073645365a2a452a3526352a781a28154714371827132718071a7517031
private theorem box35034_12_gram5_checked : box35034_12_gram5.checkToFrom row35034Orientation.signs (fun _ => false) box35034_12_gram4_left = true :=
  Tree.checkToFrom_close_eq box35034_12_gram5_run (by decide +kernel)

private def box35034_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram4_right.bind (run row35034Orientation.signs 8 0x75415490509795a6657365a2769253215021321063972197a29692a590739253769292a16390a940974095406097a296a1759174907392537692a05292a1a481a281a971a751a0514051504197409540a17590735471a7517031))).map Grid.toRows)
private def box35034_12_gram6_run0 : Option (Grid 11) := box35034_12_gram6_run0Rows.map Grid.ofRows
private theorem box35034_12_gram6_run0_eq : (box35034_12_gram4_right.bind (run row35034Orientation.signs 8 0x75415490509795a6657365a2769253215021321063972197a29692a590739253769292a16390a940974095406097a296a1759174907392537692a05292a1a481a281a971a751a0514051504197409540a17590735471a7517031)) = box35034_12_gram6_run0 := by decide +kernel

private def box35034_12_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram6_run0.bind (run row35034Orientation.signs 8 0x75415490509795a6657365a2769253215021321063972197a29692a590739253769292a16390a940974095406097a296a1759174907392537692a05292a1a481a281a971a751a0514051))).map Grid.toRows)
private def box35034_12_gram6_run8 : Option (Grid 11) := box35034_12_gram6_run8Rows.map Grid.ofRows
private theorem box35034_12_gram6_run8_eq : (box35034_12_gram6_run0.bind (run row35034Orientation.signs 8 0x75415490509795a6657365a2769253215021321063972197a29692a590739253769292a16390a940974095406097a296a1759174907392537692a05292a1a481a281a971a751a0514051)) = box35034_12_gram6_run8 := by decide +kernel

private def box35034_12_gram6_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram6_run8.bind (run row35034Orientation.signs 8 0x75415490509795a6657365a2769253215021321063972197a29692a590739253769292a16390a940974095406097a296a1759174907392537692))).map Grid.toRows)
private def box35034_12_gram6_run16 : Option (Grid 11) := box35034_12_gram6_run16Rows.map Grid.ofRows
private theorem box35034_12_gram6_run16_eq : (box35034_12_gram6_run8.bind (run row35034Orientation.signs 8 0x75415490509795a6657365a2769253215021321063972197a29692a590739253769292a16390a940974095406097a296a1759174907392537692)) = box35034_12_gram6_run16 := by decide +kernel

private def box35034_12_gram6_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram6_run16.bind (run row35034Orientation.signs 8 0x75415490509795a6657365a2769253215021321063972197a29692a590739253769292a16390a9409740))).map Grid.toRows)
private def box35034_12_gram6_run24 : Option (Grid 11) := box35034_12_gram6_run24Rows.map Grid.ofRows
private theorem box35034_12_gram6_run24_eq : (box35034_12_gram6_run16.bind (run row35034Orientation.signs 8 0x75415490509795a6657365a2769253215021321063972197a29692a590739253769292a16390a9409740)) = box35034_12_gram6_run24 := by decide +kernel

private def box35034_12_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram6_run24.bind (run row35034Orientation.signs 8 0x75415490509795a6657365a2769253215021321063972197a296))).map Grid.toRows)
private def box35034_12_gram6_run32 : Option (Grid 11) := box35034_12_gram6_run32Rows.map Grid.ofRows
private theorem box35034_12_gram6_run32_eq : (box35034_12_gram6_run24.bind (run row35034Orientation.signs 8 0x75415490509795a6657365a2769253215021321063972197a296)) = box35034_12_gram6_run32 := by decide +kernel

private def box35034_12_gram6_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram6_run32.bind (run row35034Orientation.signs 5 0x75415490509795a66573))).map Grid.toRows)
private def box35034_12_gram6_run40 : Option (Grid 11) := box35034_12_gram6_run40Rows.map Grid.ofRows
private theorem box35034_12_gram6_run40_eq : (box35034_12_gram6_run32.bind (run row35034Orientation.signs 5 0x75415490509795a66573)) = box35034_12_gram6_run40 := by decide +kernel

private theorem box35034_12_gram6_run : box35034_12_gram4_right.bind (run row35034Orientation.signs 45 0x75415490509795a6657365a2769253215021321063972197a29692a590739253769292a16390a940974095406097a296a1759174907392537692a05292a1a481a281a971a751a0514051504197409540a17590735471a7517031) = box35034_12_gram6_run40 :=
  run_from_eq row35034Orientation.signs 8 37 0x75415490509795a6657365a2769253215021321063972197a29692a590739253769292a16390a940974095406097a296a1759174907392537692a05292a1a481a281a971a751a0514051504197409540a17590735471a7517031 box35034_12_gram6_run0_eq (run_from_eq row35034Orientation.signs 8 29 0x75415490509795a6657365a2769253215021321063972197a29692a590739253769292a16390a940974095406097a296a1759174907392537692a05292a1a481a281a971a751a0514051 box35034_12_gram6_run8_eq (run_from_eq row35034Orientation.signs 8 21 0x75415490509795a6657365a2769253215021321063972197a29692a590739253769292a16390a940974095406097a296a1759174907392537692 box35034_12_gram6_run16_eq (run_from_eq row35034Orientation.signs 8 13 0x75415490509795a6657365a2769253215021321063972197a29692a590739253769292a16390a9409740 box35034_12_gram6_run24_eq (run_from_eq row35034Orientation.signs 8 5 0x75415490509795a6657365a2769253215021321063972197a296 box35034_12_gram6_run32_eq (box35034_12_gram6_run40_eq)))))

def box35034_12_gram6 : Tree 11 := .close 45 0x75415490509795a6657365a2769253215021321063972197a29692a590739253769292a16390a940974095406097a296a1759174907392537692a05292a1a481a281a971a751a0514051504197409540a17590735471a7517031
private theorem box35034_12_gram6_checked : box35034_12_gram6.checkToFrom row35034Orientation.signs (fun _ => false) box35034_12_gram4_right = true :=
  Tree.checkToFrom_close_eq box35034_12_gram6_run (by decide +kernel)

def box35034_12_gram4 : Tree 11 := .split 9 0x53219740a17595739273527391739073a751 1 7 (-174398134327983) box35034_12_gram5 box35034_12_gram6
private theorem box35034_12_gram4_checked : box35034_12_gram4.checkToFrom row35034Orientation.signs (fun _ => false) box35034_12_gram3_left = true :=
  Tree.checkToFrom_split_eq box35034_12_gram4_run box35034_12_gram4_left_eq box35034_12_gram4_right_eq box35034_12_gram5_checked box35034_12_gram6_checked

private def box35034_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram3_right.bind (run row35034Orientation.signs 3 0x321021733271))).map Grid.toRows)
private def box35034_12_gram7_run0 : Option (Grid 11) := box35034_12_gram7_run0Rows.map Grid.ofRows
private theorem box35034_12_gram7_run0_eq : (box35034_12_gram3_right.bind (run row35034Orientation.signs 3 0x321021733271)) = box35034_12_gram7_run0 := by decide +kernel

private theorem box35034_12_gram7_run : box35034_12_gram3_right.bind (run row35034Orientation.signs 3 0x321021733271) = box35034_12_gram7_run0 :=
  box35034_12_gram7_run0_eq

def box35034_12_gram7 : Tree 11 := .close 3 0x321021733271
private theorem box35034_12_gram7_checked : box35034_12_gram7.checkToFrom row35034Orientation.signs (fun _ => false) box35034_12_gram3_right = true :=
  Tree.checkToFrom_close_eq box35034_12_gram7_run (by decide +kernel)

def box35034_12_gram3 : Tree 11 := .split 33 0xa92121303210a9839253a281a321954021303210a1757193a281a75121303210a17595749174a751a45150219840974021303210a1752175a7815471827132717041 3 7 (42226129376756) box35034_12_gram4 box35034_12_gram7
private theorem box35034_12_gram3_checked : box35034_12_gram3.checkToFrom row35034Orientation.signs (fun _ => false) box35034_12_gram2_left = true :=
  Tree.checkToFrom_split_eq box35034_12_gram3_run box35034_12_gram3_left_eq box35034_12_gram3_right_eq box35034_12_gram4_checked box35034_12_gram7_checked

private def box35034_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram2_right.bind (run row35034Orientation.signs 3 0x957454719741))).map Grid.toRows)
private def box35034_12_gram8_run0 : Option (Grid 11) := box35034_12_gram8_run0Rows.map Grid.ofRows
private theorem box35034_12_gram8_run0_eq : (box35034_12_gram2_right.bind (run row35034Orientation.signs 3 0x957454719741)) = box35034_12_gram8_run0 := by decide +kernel

private theorem box35034_12_gram8_run : box35034_12_gram2_right.bind (run row35034Orientation.signs 3 0x957454719741) = box35034_12_gram8_run0 :=
  box35034_12_gram8_run0_eq

private def box35034_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_12_gram8_run0 0 0 3 7 (42226129376756) false).map Grid.toRows)
private def box35034_12_gram8_left : Option (Grid 11) := box35034_12_gram8_leftRows.map Grid.ofRows
private theorem box35034_12_gram8_left_eq : splitChild? row35034Orientation.signs box35034_12_gram8_run0 0 0 3 7 (42226129376756) false = box35034_12_gram8_left := by decide +kernel

private def box35034_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_12_gram8_run0 0 0 3 7 (42226129376756) true).map Grid.toRows)
private def box35034_12_gram8_right : Option (Grid 11) := box35034_12_gram8_rightRows.map Grid.ofRows
private theorem box35034_12_gram8_right_eq : splitChild? row35034Orientation.signs box35034_12_gram8_run0 0 0 3 7 (42226129376756) true = box35034_12_gram8_right := by decide +kernel

private def box35034_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram8_left.bind (run row35034Orientation.signs 1 0x4375))).map Grid.toRows)
private def box35034_12_gram9_run0 : Option (Grid 11) := box35034_12_gram9_run0Rows.map Grid.ofRows
private theorem box35034_12_gram9_run0_eq : (box35034_12_gram8_left.bind (run row35034Orientation.signs 1 0x4375)) = box35034_12_gram9_run0 := by decide +kernel

private theorem box35034_12_gram9_run : box35034_12_gram8_left.bind (run row35034Orientation.signs 1 0x4375) = box35034_12_gram9_run0 :=
  box35034_12_gram9_run0_eq

private def box35034_12_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_12_gram9_run0 0 0 1 7 (-125243122861796) false).map Grid.toRows)
private def box35034_12_gram9_left : Option (Grid 11) := box35034_12_gram9_leftRows.map Grid.ofRows
private theorem box35034_12_gram9_left_eq : splitChild? row35034Orientation.signs box35034_12_gram9_run0 0 0 1 7 (-125243122861796) false = box35034_12_gram9_left := by decide +kernel

private def box35034_12_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_12_gram9_run0 0 0 1 7 (-125243122861796) true).map Grid.toRows)
private def box35034_12_gram9_right : Option (Grid 11) := box35034_12_gram9_rightRows.map Grid.ofRows
private theorem box35034_12_gram9_right_eq : splitChild? row35034Orientation.signs box35034_12_gram9_run0 0 0 1 7 (-125243122861796) true = box35034_12_gram9_right := by decide +kernel

private def box35034_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram9_left.bind (run row35034Orientation.signs 8 0xa481a971a45197404375a1759174a78154717031))).map Grid.toRows)
private def box35034_12_gram10_run0 : Option (Grid 11) := box35034_12_gram10_run0Rows.map Grid.ofRows
private theorem box35034_12_gram10_run0_eq : (box35034_12_gram9_left.bind (run row35034Orientation.signs 8 0xa481a971a45197404375a1759174a78154717031)) = box35034_12_gram10_run0 := by decide +kernel

private def box35034_12_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram10_run0.bind (run row35034Orientation.signs 2 0xa481a971))).map Grid.toRows)
private def box35034_12_gram10_run8 : Option (Grid 11) := box35034_12_gram10_run8Rows.map Grid.ofRows
private theorem box35034_12_gram10_run8_eq : (box35034_12_gram10_run0.bind (run row35034Orientation.signs 2 0xa481a971)) = box35034_12_gram10_run8 := by decide +kernel

private theorem box35034_12_gram10_run : box35034_12_gram9_left.bind (run row35034Orientation.signs 10 0xa481a971a45197404375a1759174a78154717031) = box35034_12_gram10_run8 :=
  run_from_eq row35034Orientation.signs 8 2 0xa481a971a45197404375a1759174a78154717031 box35034_12_gram10_run0_eq (box35034_12_gram10_run8_eq)

private def box35034_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_12_gram10_run8 0 0 3 7 (21598912013863) false).map Grid.toRows)
private def box35034_12_gram10_left : Option (Grid 11) := box35034_12_gram10_leftRows.map Grid.ofRows
private theorem box35034_12_gram10_left_eq : splitChild? row35034Orientation.signs box35034_12_gram10_run8 0 0 3 7 (21598912013863) false = box35034_12_gram10_left := by decide +kernel

private def box35034_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_12_gram10_run8 0 0 3 7 (21598912013863) true).map Grid.toRows)
private def box35034_12_gram10_right : Option (Grid 11) := box35034_12_gram10_rightRows.map Grid.ofRows
private theorem box35034_12_gram10_right_eq : splitChild? row35034Orientation.signs box35034_12_gram10_run8 0 0 3 7 (21598912013863) true = box35034_12_gram10_right := by decide +kernel

private def box35034_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram10_left.bind (run row35034Orientation.signs 8 0x92a6a9819173a94098409740a052a0849873907380737031))).map Grid.toRows)
private def box35034_12_gram11_run0 : Option (Grid 11) := box35034_12_gram11_run0Rows.map Grid.ofRows
private theorem box35034_12_gram11_run0_eq : (box35034_12_gram10_left.bind (run row35034Orientation.signs 8 0x92a6a9819173a94098409740a052a0849873907380737031)) = box35034_12_gram11_run0 := by decide +kernel

private def box35034_12_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram11_run0.bind (run row35034Orientation.signs 4 0x92a6a9819173a940))).map Grid.toRows)
private def box35034_12_gram11_run8 : Option (Grid 11) := box35034_12_gram11_run8Rows.map Grid.ofRows
private theorem box35034_12_gram11_run8_eq : (box35034_12_gram11_run0.bind (run row35034Orientation.signs 4 0x92a6a9819173a940)) = box35034_12_gram11_run8 := by decide +kernel

private theorem box35034_12_gram11_run : box35034_12_gram10_left.bind (run row35034Orientation.signs 12 0x92a6a9819173a94098409740a052a0849873907380737031) = box35034_12_gram11_run8 :=
  run_from_eq row35034Orientation.signs 8 4 0x92a6a9819173a94098409740a052a0849873907380737031 box35034_12_gram11_run0_eq (box35034_12_gram11_run8_eq)

private def box35034_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_12_gram11_run8 0 0 1 7 (-137670265682879) false).map Grid.toRows)
private def box35034_12_gram11_left : Option (Grid 11) := box35034_12_gram11_leftRows.map Grid.ofRows
private theorem box35034_12_gram11_left_eq : splitChild? row35034Orientation.signs box35034_12_gram11_run8 0 0 1 7 (-137670265682879) false = box35034_12_gram11_left := by decide +kernel

private def box35034_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_12_gram11_run8 0 0 1 7 (-137670265682879) true).map Grid.toRows)
private def box35034_12_gram11_right : Option (Grid 11) := box35034_12_gram11_rightRows.map Grid.ofRows
private theorem box35034_12_gram11_right_eq : splitChild? row35034Orientation.signs box35034_12_gram11_run8 0 0 1 7 (-137670265682879) true = box35034_12_gram11_right := by decide +kernel

private def box35034_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram11_left.bind (run row35034Orientation.signs 8 0x978398a1a971a1759173a791a781a7519740a175a781a7517031))).map Grid.toRows)
private def box35034_12_gram12_run0 : Option (Grid 11) := box35034_12_gram12_run0Rows.map Grid.ofRows
private theorem box35034_12_gram12_run0_eq : (box35034_12_gram11_left.bind (run row35034Orientation.signs 8 0x978398a1a971a1759173a791a781a7519740a175a781a7517031)) = box35034_12_gram12_run0 := by decide +kernel

private def box35034_12_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram12_run0.bind (run row35034Orientation.signs 5 0x978398a1a971a1759173))).map Grid.toRows)
private def box35034_12_gram12_run8 : Option (Grid 11) := box35034_12_gram12_run8Rows.map Grid.ofRows
private theorem box35034_12_gram12_run8_eq : (box35034_12_gram12_run0.bind (run row35034Orientation.signs 5 0x978398a1a971a1759173)) = box35034_12_gram12_run8 := by decide +kernel

private theorem box35034_12_gram12_run : box35034_12_gram11_left.bind (run row35034Orientation.signs 13 0x978398a1a971a1759173a791a781a7519740a175a781a7517031) = box35034_12_gram12_run8 :=
  run_from_eq row35034Orientation.signs 8 5 0x978398a1a971a1759173a791a781a7519740a175a781a7517031 box35034_12_gram12_run0_eq (box35034_12_gram12_run8_eq)

def box35034_12_gram12 : Tree 11 := .close 13 0x978398a1a971a1759173a791a781a7519740a175a781a7517031
private theorem box35034_12_gram12_checked : box35034_12_gram12.checkToFrom row35034Orientation.signs (fun _ => false) box35034_12_gram11_left = true :=
  Tree.checkToFrom_close_eq box35034_12_gram12_run (by decide +kernel)

private def box35034_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram11_right.bind (run row35034Orientation.signs 8 0x905454939073975395a2a95292a6a296957392735273a97153415041403132709740954091739073a78154714371a7517031))).map Grid.toRows)
private def box35034_12_gram13_run0 : Option (Grid 11) := box35034_12_gram13_run0Rows.map Grid.ofRows
private theorem box35034_12_gram13_run0_eq : (box35034_12_gram11_right.bind (run row35034Orientation.signs 8 0x905454939073975395a2a95292a6a296957392735273a97153415041403132709740954091739073a78154714371a7517031)) = box35034_12_gram13_run0 := by decide +kernel

private def box35034_12_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram13_run0.bind (run row35034Orientation.signs 8 0x905454939073975395a2a95292a6a296957392735273a97153415041403132709740))).map Grid.toRows)
private def box35034_12_gram13_run8 : Option (Grid 11) := box35034_12_gram13_run8Rows.map Grid.ofRows
private theorem box35034_12_gram13_run8_eq : (box35034_12_gram13_run0.bind (run row35034Orientation.signs 8 0x905454939073975395a2a95292a6a296957392735273a97153415041403132709740)) = box35034_12_gram13_run8 := by decide +kernel

private def box35034_12_gram13_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram13_run8.bind (run row35034Orientation.signs 8 0x905454939073975395a2a95292a6a2969573))).map Grid.toRows)
private def box35034_12_gram13_run16 : Option (Grid 11) := box35034_12_gram13_run16Rows.map Grid.ofRows
private theorem box35034_12_gram13_run16_eq : (box35034_12_gram13_run8.bind (run row35034Orientation.signs 8 0x905454939073975395a2a95292a6a2969573)) = box35034_12_gram13_run16 := by decide +kernel

private def box35034_12_gram13_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram13_run16.bind (run row35034Orientation.signs 1 0x9054))).map Grid.toRows)
private def box35034_12_gram13_run24 : Option (Grid 11) := box35034_12_gram13_run24Rows.map Grid.ofRows
private theorem box35034_12_gram13_run24_eq : (box35034_12_gram13_run16.bind (run row35034Orientation.signs 1 0x9054)) = box35034_12_gram13_run24 := by decide +kernel

private theorem box35034_12_gram13_run : box35034_12_gram11_right.bind (run row35034Orientation.signs 25 0x905454939073975395a2a95292a6a296957392735273a97153415041403132709740954091739073a78154714371a7517031) = box35034_12_gram13_run24 :=
  run_from_eq row35034Orientation.signs 8 17 0x905454939073975395a2a95292a6a296957392735273a97153415041403132709740954091739073a78154714371a7517031 box35034_12_gram13_run0_eq (run_from_eq row35034Orientation.signs 8 9 0x905454939073975395a2a95292a6a296957392735273a97153415041403132709740 box35034_12_gram13_run8_eq (run_from_eq row35034Orientation.signs 8 1 0x905454939073975395a2a95292a6a2969573 box35034_12_gram13_run16_eq (box35034_12_gram13_run24_eq)))

def box35034_12_gram13 : Tree 11 := .close 25 0x905454939073975395a2a95292a6a296957392735273a97153415041403132709740954091739073a78154714371a7517031
private theorem box35034_12_gram13_checked : box35034_12_gram13.checkToFrom row35034Orientation.signs (fun _ => false) box35034_12_gram11_right = true :=
  Tree.checkToFrom_close_eq box35034_12_gram13_run (by decide +kernel)

def box35034_12_gram11 : Tree 11 := .split 12 0x92a6a9819173a94098409740a052a0849873907380737031 1 7 (-137670265682879) box35034_12_gram12 box35034_12_gram13
private theorem box35034_12_gram11_checked : box35034_12_gram11.checkToFrom row35034Orientation.signs (fun _ => false) box35034_12_gram10_left = true :=
  Tree.checkToFrom_split_eq box35034_12_gram11_run box35034_12_gram11_left_eq box35034_12_gram11_right_eq box35034_12_gram12_checked box35034_12_gram13_checked

private def box35034_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram10_right.bind (run row35034Orientation.signs 8 0x98739840974040319073807343717031))).map Grid.toRows)
private def box35034_12_gram14_run0 : Option (Grid 11) := box35034_12_gram14_run0Rows.map Grid.ofRows
private theorem box35034_12_gram14_run0_eq : (box35034_12_gram10_right.bind (run row35034Orientation.signs 8 0x98739840974040319073807343717031)) = box35034_12_gram14_run0 := by decide +kernel

private theorem box35034_12_gram14_run : box35034_12_gram10_right.bind (run row35034Orientation.signs 8 0x98739840974040319073807343717031) = box35034_12_gram14_run0 :=
  box35034_12_gram14_run0_eq

private def box35034_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_12_gram14_run0 0 0 1 7 (-137670265682879) false).map Grid.toRows)
private def box35034_12_gram14_left : Option (Grid 11) := box35034_12_gram14_leftRows.map Grid.ofRows
private theorem box35034_12_gram14_left_eq : splitChild? row35034Orientation.signs box35034_12_gram14_run0 0 0 1 7 (-137670265682879) false = box35034_12_gram14_left := by decide +kernel

private def box35034_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_12_gram14_run0 0 0 1 7 (-137670265682879) true).map Grid.toRows)
private def box35034_12_gram14_right : Option (Grid 11) := box35034_12_gram14_rightRows.map Grid.ofRows
private theorem box35034_12_gram14_right_eq : splitChild? row35034Orientation.signs box35034_12_gram14_run0 0 0 1 7 (-137670265682879) true = box35034_12_gram14_right := by decide +kernel

private def box35034_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram14_left.bind (run row35034Orientation.signs 8 0xa98398a1a971a341a490a95095a8a398a097a7858193a0839873857391739073a971a051534150414031974095408540a375a17590738073a78154714371a7517031))).map Grid.toRows)
private def box35034_12_gram15_run0 : Option (Grid 11) := box35034_12_gram15_run0Rows.map Grid.ofRows
private theorem box35034_12_gram15_run0_eq : (box35034_12_gram14_left.bind (run row35034Orientation.signs 8 0xa98398a1a971a341a490a95095a8a398a097a7858193a0839873857391739073a971a051534150414031974095408540a375a17590738073a78154714371a7517031)) = box35034_12_gram15_run0 := by decide +kernel

private def box35034_12_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram15_run0.bind (run row35034Orientation.signs 8 0xa98398a1a971a341a490a95095a8a398a097a7858193a0839873857391739073a971a051534150414031974095408540a375))).map Grid.toRows)
private def box35034_12_gram15_run8 : Option (Grid 11) := box35034_12_gram15_run8Rows.map Grid.ofRows
private theorem box35034_12_gram15_run8_eq : (box35034_12_gram15_run0.bind (run row35034Orientation.signs 8 0xa98398a1a971a341a490a95095a8a398a097a7858193a0839873857391739073a971a051534150414031974095408540a375)) = box35034_12_gram15_run8 := by decide +kernel

private def box35034_12_gram15_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram15_run8.bind (run row35034Orientation.signs 8 0xa98398a1a971a341a490a95095a8a398a097a7858193a0839873857391739073a971))).map Grid.toRows)
private def box35034_12_gram15_run16 : Option (Grid 11) := box35034_12_gram15_run16Rows.map Grid.ofRows
private theorem box35034_12_gram15_run16_eq : (box35034_12_gram15_run8.bind (run row35034Orientation.signs 8 0xa98398a1a971a341a490a95095a8a398a097a7858193a0839873857391739073a971)) = box35034_12_gram15_run16 := by decide +kernel

private def box35034_12_gram15_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram15_run16.bind (run row35034Orientation.signs 8 0xa98398a1a971a341a490a95095a8a398a097))).map Grid.toRows)
private def box35034_12_gram15_run24 : Option (Grid 11) := box35034_12_gram15_run24Rows.map Grid.ofRows
private theorem box35034_12_gram15_run24_eq : (box35034_12_gram15_run16.bind (run row35034Orientation.signs 8 0xa98398a1a971a341a490a95095a8a398a097)) = box35034_12_gram15_run24 := by decide +kernel

private def box35034_12_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram15_run24.bind (run row35034Orientation.signs 1 0xa983))).map Grid.toRows)
private def box35034_12_gram15_run32 : Option (Grid 11) := box35034_12_gram15_run32Rows.map Grid.ofRows
private theorem box35034_12_gram15_run32_eq : (box35034_12_gram15_run24.bind (run row35034Orientation.signs 1 0xa983)) = box35034_12_gram15_run32 := by decide +kernel

private theorem box35034_12_gram15_run : box35034_12_gram14_left.bind (run row35034Orientation.signs 33 0xa98398a1a971a341a490a95095a8a398a097a7858193a0839873857391739073a971a051534150414031974095408540a375a17590738073a78154714371a7517031) = box35034_12_gram15_run32 :=
  run_from_eq row35034Orientation.signs 8 25 0xa98398a1a971a341a490a95095a8a398a097a7858193a0839873857391739073a971a051534150414031974095408540a375a17590738073a78154714371a7517031 box35034_12_gram15_run0_eq (run_from_eq row35034Orientation.signs 8 17 0xa98398a1a971a341a490a95095a8a398a097a7858193a0839873857391739073a971a051534150414031974095408540a375 box35034_12_gram15_run8_eq (run_from_eq row35034Orientation.signs 8 9 0xa98398a1a971a341a490a95095a8a398a097a7858193a0839873857391739073a971 box35034_12_gram15_run16_eq (run_from_eq row35034Orientation.signs 8 1 0xa98398a1a971a341a490a95095a8a398a097 box35034_12_gram15_run24_eq (box35034_12_gram15_run32_eq))))

def box35034_12_gram15 : Tree 11 := .close 33 0xa98398a1a971a341a490a95095a8a398a097a7858193a0839873857391739073a971a051534150414031974095408540a375a17590738073a78154714371a7517031
private theorem box35034_12_gram15_checked : box35034_12_gram15.checkToFrom row35034Orientation.signs (fun _ => false) box35034_12_gram14_left = true :=
  Tree.checkToFrom_close_eq box35034_12_gram15_run (by decide +kernel)

private def box35034_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram14_right.bind (run row35034Orientation.signs 8 0x917491549173975395a2a952a28195a892a6a2969873857392738273527321739253a981a9718541534132709740954091738173547143717031))).map Grid.toRows)
private def box35034_12_gram16_run0 : Option (Grid 11) := box35034_12_gram16_run0Rows.map Grid.ofRows
private theorem box35034_12_gram16_run0_eq : (box35034_12_gram14_right.bind (run row35034Orientation.signs 8 0x917491549173975395a2a952a28195a892a6a2969873857392738273527321739253a981a9718541534132709740954091738173547143717031)) = box35034_12_gram16_run0 := by decide +kernel

private def box35034_12_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram16_run0.bind (run row35034Orientation.signs 8 0x917491549173975395a2a952a28195a892a6a2969873857392738273527321739253a981a97185415341))).map Grid.toRows)
private def box35034_12_gram16_run8 : Option (Grid 11) := box35034_12_gram16_run8Rows.map Grid.ofRows
private theorem box35034_12_gram16_run8_eq : (box35034_12_gram16_run0.bind (run row35034Orientation.signs 8 0x917491549173975395a2a952a28195a892a6a2969873857392738273527321739253a981a97185415341)) = box35034_12_gram16_run8 := by decide +kernel

private def box35034_12_gram16_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram16_run8.bind (run row35034Orientation.signs 8 0x917491549173975395a2a952a28195a892a6a296987385739273))).map Grid.toRows)
private def box35034_12_gram16_run16 : Option (Grid 11) := box35034_12_gram16_run16Rows.map Grid.ofRows
private theorem box35034_12_gram16_run16_eq : (box35034_12_gram16_run8.bind (run row35034Orientation.signs 8 0x917491549173975395a2a952a28195a892a6a296987385739273)) = box35034_12_gram16_run16 := by decide +kernel

private def box35034_12_gram16_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram16_run16.bind (run row35034Orientation.signs 5 0x917491549173975395a2))).map Grid.toRows)
private def box35034_12_gram16_run24 : Option (Grid 11) := box35034_12_gram16_run24Rows.map Grid.ofRows
private theorem box35034_12_gram16_run24_eq : (box35034_12_gram16_run16.bind (run row35034Orientation.signs 5 0x917491549173975395a2)) = box35034_12_gram16_run24 := by decide +kernel

private theorem box35034_12_gram16_run : box35034_12_gram14_right.bind (run row35034Orientation.signs 29 0x917491549173975395a2a952a28195a892a6a2969873857392738273527321739253a981a9718541534132709740954091738173547143717031) = box35034_12_gram16_run24 :=
  run_from_eq row35034Orientation.signs 8 21 0x917491549173975395a2a952a28195a892a6a2969873857392738273527321739253a981a9718541534132709740954091738173547143717031 box35034_12_gram16_run0_eq (run_from_eq row35034Orientation.signs 8 13 0x917491549173975395a2a952a28195a892a6a2969873857392738273527321739253a981a97185415341 box35034_12_gram16_run8_eq (run_from_eq row35034Orientation.signs 8 5 0x917491549173975395a2a952a28195a892a6a296987385739273 box35034_12_gram16_run16_eq (box35034_12_gram16_run24_eq)))

def box35034_12_gram16 : Tree 11 := .close 29 0x917491549173975395a2a952a28195a892a6a2969873857392738273527321739253a981a9718541534132709740954091738173547143717031
private theorem box35034_12_gram16_checked : box35034_12_gram16.checkToFrom row35034Orientation.signs (fun _ => false) box35034_12_gram14_right = true :=
  Tree.checkToFrom_close_eq box35034_12_gram16_run (by decide +kernel)

def box35034_12_gram14 : Tree 11 := .split 8 0x98739840974040319073807343717031 1 7 (-137670265682879) box35034_12_gram15 box35034_12_gram16
private theorem box35034_12_gram14_checked : box35034_12_gram14.checkToFrom row35034Orientation.signs (fun _ => false) box35034_12_gram10_right = true :=
  Tree.checkToFrom_split_eq box35034_12_gram14_run box35034_12_gram14_left_eq box35034_12_gram14_right_eq box35034_12_gram15_checked box35034_12_gram16_checked

def box35034_12_gram10 : Tree 11 := .split 10 0xa481a971a45197404375a1759174a78154717031 3 7 (21598912013863) box35034_12_gram11 box35034_12_gram14
private theorem box35034_12_gram10_checked : box35034_12_gram10.checkToFrom row35034Orientation.signs (fun _ => false) box35034_12_gram9_left = true :=
  Tree.checkToFrom_split_eq box35034_12_gram10_run box35034_12_gram10_left_eq box35034_12_gram10_right_eq box35034_12_gram11_checked box35034_12_gram14_checked

private def box35034_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram9_right.bind (run row35034Orientation.signs 6 0x854153414031a47554714371))).map Grid.toRows)
private def box35034_12_gram17_run0 : Option (Grid 11) := box35034_12_gram17_run0Rows.map Grid.ofRows
private theorem box35034_12_gram17_run0_eq : (box35034_12_gram9_right.bind (run row35034Orientation.signs 6 0x854153414031a47554714371)) = box35034_12_gram17_run0 := by decide +kernel

private theorem box35034_12_gram17_run : box35034_12_gram9_right.bind (run row35034Orientation.signs 6 0x854153414031a47554714371) = box35034_12_gram17_run0 :=
  box35034_12_gram17_run0_eq

private def box35034_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_12_gram17_run0 0 0 3 7 (21598912013863) false).map Grid.toRows)
private def box35034_12_gram17_left : Option (Grid 11) := box35034_12_gram17_leftRows.map Grid.ofRows
private theorem box35034_12_gram17_left_eq : splitChild? row35034Orientation.signs box35034_12_gram17_run0 0 0 3 7 (21598912013863) false = box35034_12_gram17_left := by decide +kernel

private def box35034_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_12_gram17_run0 0 0 3 7 (21598912013863) true).map Grid.toRows)
private def box35034_12_gram17_right : Option (Grid 11) := box35034_12_gram17_rightRows.map Grid.ofRows
private theorem box35034_12_gram17_right_eq : splitChild? row35034Orientation.signs box35034_12_gram17_run0 0 0 3 7 (21598912013863) true = box35034_12_gram17_right := by decide +kernel

private def box35034_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram17_left.bind (run row35034Orientation.signs 8 0xa375857352739173403132709740987343717031))).map Grid.toRows)
private def box35034_12_gram18_run0 : Option (Grid 11) := box35034_12_gram18_run0Rows.map Grid.ofRows
private theorem box35034_12_gram18_run0_eq : (box35034_12_gram17_left.bind (run row35034Orientation.signs 8 0xa375857352739173403132709740987343717031)) = box35034_12_gram18_run0 := by decide +kernel

private def box35034_12_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram18_run0.bind (run row35034Orientation.signs 2 0xa3758573))).map Grid.toRows)
private def box35034_12_gram18_run8 : Option (Grid 11) := box35034_12_gram18_run8Rows.map Grid.ofRows
private theorem box35034_12_gram18_run8_eq : (box35034_12_gram18_run0.bind (run row35034Orientation.signs 2 0xa3758573)) = box35034_12_gram18_run8 := by decide +kernel

private theorem box35034_12_gram18_run : box35034_12_gram17_left.bind (run row35034Orientation.signs 10 0xa375857352739173403132709740987343717031) = box35034_12_gram18_run8 :=
  run_from_eq row35034Orientation.signs 8 2 0xa375857352739173403132709740987343717031 box35034_12_gram18_run0_eq (box35034_12_gram18_run8_eq)

private def box35034_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_12_gram18_run8 0 0 1 7 (-112815980040714) false).map Grid.toRows)
private def box35034_12_gram18_left : Option (Grid 11) := box35034_12_gram18_leftRows.map Grid.ofRows
private theorem box35034_12_gram18_left_eq : splitChild? row35034Orientation.signs box35034_12_gram18_run8 0 0 1 7 (-112815980040714) false = box35034_12_gram18_left := by decide +kernel

private def box35034_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_12_gram18_run8 0 0 1 7 (-112815980040714) true).map Grid.toRows)
private def box35034_12_gram18_right : Option (Grid 11) := box35034_12_gram18_rightRows.map Grid.ofRows
private theorem box35034_12_gram18_right_eq : splitChild? row35034Orientation.signs box35034_12_gram18_run8 0 0 1 7 (-112815980040714) true = box35034_12_gram18_right := by decide +kernel

private def box35034_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram18_left.bind (run row35034Orientation.signs 8 0x52a995a892a6a29692a598a3a983a3529540a296527390739253a981a9715341504140313270984097409540a785a175907380735073a7818571547143717031))).map Grid.toRows)
private def box35034_12_gram19_run0 : Option (Grid 11) := box35034_12_gram19_run0Rows.map Grid.ofRows
private theorem box35034_12_gram19_run0_eq : (box35034_12_gram18_left.bind (run row35034Orientation.signs 8 0x52a995a892a6a29692a598a3a983a3529540a296527390739253a981a9715341504140313270984097409540a785a175907380735073a7818571547143717031)) = box35034_12_gram19_run0 := by decide +kernel

private def box35034_12_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram19_run0.bind (run row35034Orientation.signs 8 0x52a995a892a6a29692a598a3a983a3529540a296527390739253a981a9715341504140313270984097409540a785a175))).map Grid.toRows)
private def box35034_12_gram19_run8 : Option (Grid 11) := box35034_12_gram19_run8Rows.map Grid.ofRows
private theorem box35034_12_gram19_run8_eq : (box35034_12_gram19_run0.bind (run row35034Orientation.signs 8 0x52a995a892a6a29692a598a3a983a3529540a296527390739253a981a9715341504140313270984097409540a785a175)) = box35034_12_gram19_run8 := by decide +kernel

private def box35034_12_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram19_run8.bind (run row35034Orientation.signs 8 0x52a995a892a6a29692a598a3a983a3529540a296527390739253a981a9715341))).map Grid.toRows)
private def box35034_12_gram19_run16 : Option (Grid 11) := box35034_12_gram19_run16Rows.map Grid.ofRows
private theorem box35034_12_gram19_run16_eq : (box35034_12_gram19_run8.bind (run row35034Orientation.signs 8 0x52a995a892a6a29692a598a3a983a3529540a296527390739253a981a9715341)) = box35034_12_gram19_run16 := by decide +kernel

private def box35034_12_gram19_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram19_run16.bind (run row35034Orientation.signs 8 0x52a995a892a6a29692a598a3a983a352))).map Grid.toRows)
private def box35034_12_gram19_run24 : Option (Grid 11) := box35034_12_gram19_run24Rows.map Grid.ofRows
private theorem box35034_12_gram19_run24_eq : (box35034_12_gram19_run16.bind (run row35034Orientation.signs 8 0x52a995a892a6a29692a598a3a983a352)) = box35034_12_gram19_run24 := by decide +kernel

private theorem box35034_12_gram19_run : box35034_12_gram18_left.bind (run row35034Orientation.signs 32 0x52a995a892a6a29692a598a3a983a3529540a296527390739253a981a9715341504140313270984097409540a785a175907380735073a7818571547143717031) = box35034_12_gram19_run24 :=
  run_from_eq row35034Orientation.signs 8 24 0x52a995a892a6a29692a598a3a983a3529540a296527390739253a981a9715341504140313270984097409540a785a175907380735073a7818571547143717031 box35034_12_gram19_run0_eq (run_from_eq row35034Orientation.signs 8 16 0x52a995a892a6a29692a598a3a983a3529540a296527390739253a981a9715341504140313270984097409540a785a175 box35034_12_gram19_run8_eq (run_from_eq row35034Orientation.signs 8 8 0x52a995a892a6a29692a598a3a983a3529540a296527390739253a981a9715341 box35034_12_gram19_run16_eq (box35034_12_gram19_run24_eq)))

def box35034_12_gram19 : Tree 11 := .close 32 0x52a995a892a6a29692a598a3a983a3529540a296527390739253a981a9715341504140313270984097409540a785a175907380735073a7818571547143717031
private theorem box35034_12_gram19_checked : box35034_12_gram19.checkToFrom row35034Orientation.signs (fun _ => false) box35034_12_gram18_left = true :=
  Tree.checkToFrom_close_eq box35034_12_gram19_run (by decide +kernel)

private def box35034_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram18_right.bind (run row35034Orientation.signs 8 0x92a6a29692a5a98352739253a352325098409540a29652739253905384715341504140313270a9409540a485a475a084a0838173807350738571547143717031))).map Grid.toRows)
private def box35034_12_gram20_run0 : Option (Grid 11) := box35034_12_gram20_run0Rows.map Grid.ofRows
private theorem box35034_12_gram20_run0_eq : (box35034_12_gram18_right.bind (run row35034Orientation.signs 8 0x92a6a29692a5a98352739253a352325098409540a29652739253905384715341504140313270a9409540a485a475a084a0838173807350738571547143717031)) = box35034_12_gram20_run0 := by decide +kernel

private def box35034_12_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram20_run0.bind (run row35034Orientation.signs 8 0x92a6a29692a5a98352739253a352325098409540a29652739253905384715341504140313270a9409540a485a475a084))).map Grid.toRows)
private def box35034_12_gram20_run8 : Option (Grid 11) := box35034_12_gram20_run8Rows.map Grid.ofRows
private theorem box35034_12_gram20_run8_eq : (box35034_12_gram20_run0.bind (run row35034Orientation.signs 8 0x92a6a29692a5a98352739253a352325098409540a29652739253905384715341504140313270a9409540a485a475a084)) = box35034_12_gram20_run8 := by decide +kernel

private def box35034_12_gram20_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram20_run8.bind (run row35034Orientation.signs 8 0x92a6a29692a5a98352739253a352325098409540a29652739253905384715341))).map Grid.toRows)
private def box35034_12_gram20_run16 : Option (Grid 11) := box35034_12_gram20_run16Rows.map Grid.ofRows
private theorem box35034_12_gram20_run16_eq : (box35034_12_gram20_run8.bind (run row35034Orientation.signs 8 0x92a6a29692a5a98352739253a352325098409540a29652739253905384715341)) = box35034_12_gram20_run16 := by decide +kernel

private def box35034_12_gram20_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram20_run16.bind (run row35034Orientation.signs 8 0x92a6a29692a5a98352739253a3523250))).map Grid.toRows)
private def box35034_12_gram20_run24 : Option (Grid 11) := box35034_12_gram20_run24Rows.map Grid.ofRows
private theorem box35034_12_gram20_run24_eq : (box35034_12_gram20_run16.bind (run row35034Orientation.signs 8 0x92a6a29692a5a98352739253a3523250)) = box35034_12_gram20_run24 := by decide +kernel

private theorem box35034_12_gram20_run : box35034_12_gram18_right.bind (run row35034Orientation.signs 32 0x92a6a29692a5a98352739253a352325098409540a29652739253905384715341504140313270a9409540a485a475a084a0838173807350738571547143717031) = box35034_12_gram20_run24 :=
  run_from_eq row35034Orientation.signs 8 24 0x92a6a29692a5a98352739253a352325098409540a29652739253905384715341504140313270a9409540a485a475a084a0838173807350738571547143717031 box35034_12_gram20_run0_eq (run_from_eq row35034Orientation.signs 8 16 0x92a6a29692a5a98352739253a352325098409540a29652739253905384715341504140313270a9409540a485a475a084 box35034_12_gram20_run8_eq (run_from_eq row35034Orientation.signs 8 8 0x92a6a29692a5a98352739253a352325098409540a29652739253905384715341 box35034_12_gram20_run16_eq (box35034_12_gram20_run24_eq)))

def box35034_12_gram20 : Tree 11 := .close 32 0x92a6a29692a5a98352739253a352325098409540a29652739253905384715341504140313270a9409540a485a475a084a0838173807350738571547143717031
private theorem box35034_12_gram20_checked : box35034_12_gram20.checkToFrom row35034Orientation.signs (fun _ => false) box35034_12_gram18_right = true :=
  Tree.checkToFrom_close_eq box35034_12_gram20_run (by decide +kernel)

def box35034_12_gram18 : Tree 11 := .split 10 0xa375857352739173403132709740987343717031 1 7 (-112815980040714) box35034_12_gram19 box35034_12_gram20
private theorem box35034_12_gram18_checked : box35034_12_gram18.checkToFrom row35034Orientation.signs (fun _ => false) box35034_12_gram17_left = true :=
  Tree.checkToFrom_split_eq box35034_12_gram18_run box35034_12_gram18_left_eq box35034_12_gram18_right_eq box35034_12_gram19_checked box35034_12_gram20_checked

private def box35034_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram17_right.bind (run row35034Orientation.signs 8 0x21a821a7a296a1759265a983a78382735273925395a265a2a352a152a281a72195402130328792a6a29682a5a375a175a983a7839273827352735073a352a152984097402130328792a6a29682a5a375a983a783857392735273a35292a6a296a983a35253415041403198409740a296a3754375a9839273a3525341403198409740a296a7854375a973857392735273a352534140319740a296a785a3754375a973857392735273a352534140319740a296a785a3754375a973857392735273a352a781a971534140319740a296a785a3754375857392735273a9715341403197409140a7854375a1758573827391735341403132709740a785437595738573817380737031))).map Grid.toRows)
private def box35034_12_gram21_run0 : Option (Grid 11) := box35034_12_gram21_run0Rows.map Grid.ofRows
private theorem box35034_12_gram21_run0_eq : (box35034_12_gram17_right.bind (run row35034Orientation.signs 8 0x21a821a7a296a1759265a983a78382735273925395a265a2a352a152a281a72195402130328792a6a29682a5a375a175a983a7839273827352735073a352a152984097402130328792a6a29682a5a375a983a783857392735273a35292a6a296a983a35253415041403198409740a296a3754375a9839273a3525341403198409740a296a7854375a973857392735273a352534140319740a296a785a3754375a973857392735273a352534140319740a296a785a3754375a973857392735273a352a781a971534140319740a296a785a3754375857392735273a9715341403197409140a7854375a1758573827391735341403132709740a785437595738573817380737031)) = box35034_12_gram21_run0 := by decide +kernel

private def box35034_12_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram21_run0.bind (run row35034Orientation.signs 8 0x21a821a7a296a1759265a983a78382735273925395a265a2a352a152a281a72195402130328792a6a29682a5a375a175a983a7839273827352735073a352a152984097402130328792a6a29682a5a375a983a783857392735273a35292a6a296a983a35253415041403198409740a296a3754375a9839273a3525341403198409740a296a7854375a973857392735273a352534140319740a296a785a3754375a973857392735273a352534140319740a296a785a3754375a973857392735273a352a781a971534140319740a296a785a3754375857392735273a9715341403197409140a7854375a175857382739173534140313270))).map Grid.toRows)
private def box35034_12_gram21_run8 : Option (Grid 11) := box35034_12_gram21_run8Rows.map Grid.ofRows
private theorem box35034_12_gram21_run8_eq : (box35034_12_gram21_run0.bind (run row35034Orientation.signs 8 0x21a821a7a296a1759265a983a78382735273925395a265a2a352a152a281a72195402130328792a6a29682a5a375a175a983a7839273827352735073a352a152984097402130328792a6a29682a5a375a983a783857392735273a35292a6a296a983a35253415041403198409740a296a3754375a9839273a3525341403198409740a296a7854375a973857392735273a352534140319740a296a785a3754375a973857392735273a352534140319740a296a785a3754375a973857392735273a352a781a971534140319740a296a785a3754375857392735273a9715341403197409140a7854375a175857382739173534140313270)) = box35034_12_gram21_run8 := by decide +kernel

private def box35034_12_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram21_run8.bind (run row35034Orientation.signs 8 0x21a821a7a296a1759265a983a78382735273925395a265a2a352a152a281a72195402130328792a6a29682a5a375a175a983a7839273827352735073a352a152984097402130328792a6a29682a5a375a983a783857392735273a35292a6a296a983a35253415041403198409740a296a3754375a9839273a3525341403198409740a296a7854375a973857392735273a352534140319740a296a785a3754375a973857392735273a352534140319740a296a785a3754375a973857392735273a352a781a971534140319740a296a785a3754375857392735273a9715341403197409140a785))).map Grid.toRows)
private def box35034_12_gram21_run16 : Option (Grid 11) := box35034_12_gram21_run16Rows.map Grid.ofRows
private theorem box35034_12_gram21_run16_eq : (box35034_12_gram21_run8.bind (run row35034Orientation.signs 8 0x21a821a7a296a1759265a983a78382735273925395a265a2a352a152a281a72195402130328792a6a29682a5a375a175a983a7839273827352735073a352a152984097402130328792a6a29682a5a375a983a783857392735273a35292a6a296a983a35253415041403198409740a296a3754375a9839273a3525341403198409740a296a7854375a973857392735273a352534140319740a296a785a3754375a973857392735273a352534140319740a296a785a3754375a973857392735273a352a781a971534140319740a296a785a3754375857392735273a9715341403197409140a785)) = box35034_12_gram21_run16 := by decide +kernel

private def box35034_12_gram21_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram21_run16.bind (run row35034Orientation.signs 8 0x21a821a7a296a1759265a983a78382735273925395a265a2a352a152a281a72195402130328792a6a29682a5a375a175a983a7839273827352735073a352a152984097402130328792a6a29682a5a375a983a783857392735273a35292a6a296a983a35253415041403198409740a296a3754375a9839273a3525341403198409740a296a7854375a973857392735273a352534140319740a296a785a3754375a973857392735273a352534140319740a296a785a3754375a973857392735273a352a781a971534140319740a296a785a37543758573))).map Grid.toRows)
private def box35034_12_gram21_run24 : Option (Grid 11) := box35034_12_gram21_run24Rows.map Grid.ofRows
private theorem box35034_12_gram21_run24_eq : (box35034_12_gram21_run16.bind (run row35034Orientation.signs 8 0x21a821a7a296a1759265a983a78382735273925395a265a2a352a152a281a72195402130328792a6a29682a5a375a175a983a7839273827352735073a352a152984097402130328792a6a29682a5a375a983a783857392735273a35292a6a296a983a35253415041403198409740a296a3754375a9839273a3525341403198409740a296a7854375a973857392735273a352534140319740a296a785a3754375a973857392735273a352534140319740a296a785a3754375a973857392735273a352a781a971534140319740a296a785a37543758573)) = box35034_12_gram21_run24 := by decide +kernel

private def box35034_12_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram21_run24.bind (run row35034Orientation.signs 8 0x21a821a7a296a1759265a983a78382735273925395a265a2a352a152a281a72195402130328792a6a29682a5a375a175a983a7839273827352735073a352a152984097402130328792a6a29682a5a375a983a783857392735273a35292a6a296a983a35253415041403198409740a296a3754375a9839273a3525341403198409740a296a7854375a973857392735273a352534140319740a296a785a3754375a973857392735273a352534140319740a296a785a3754375a973857392735273a352a781a971))).map Grid.toRows)
private def box35034_12_gram21_run32 : Option (Grid 11) := box35034_12_gram21_run32Rows.map Grid.ofRows
private theorem box35034_12_gram21_run32_eq : (box35034_12_gram21_run24.bind (run row35034Orientation.signs 8 0x21a821a7a296a1759265a983a78382735273925395a265a2a352a152a281a72195402130328792a6a29682a5a375a175a983a7839273827352735073a352a152984097402130328792a6a29682a5a375a983a783857392735273a35292a6a296a983a35253415041403198409740a296a3754375a9839273a3525341403198409740a296a7854375a973857392735273a352534140319740a296a785a3754375a973857392735273a352534140319740a296a785a3754375a973857392735273a352a781a971)) = box35034_12_gram21_run32 := by decide +kernel

private def box35034_12_gram21_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram21_run32.bind (run row35034Orientation.signs 8 0x21a821a7a296a1759265a983a78382735273925395a265a2a352a152a281a72195402130328792a6a29682a5a375a175a983a7839273827352735073a352a152984097402130328792a6a29682a5a375a983a783857392735273a35292a6a296a983a35253415041403198409740a296a3754375a9839273a3525341403198409740a296a7854375a973857392735273a352534140319740a296a785a3754375a973857392735273a352534140319740a296a785a375))).map Grid.toRows)
private def box35034_12_gram21_run40 : Option (Grid 11) := box35034_12_gram21_run40Rows.map Grid.ofRows
private theorem box35034_12_gram21_run40_eq : (box35034_12_gram21_run32.bind (run row35034Orientation.signs 8 0x21a821a7a296a1759265a983a78382735273925395a265a2a352a152a281a72195402130328792a6a29682a5a375a175a983a7839273827352735073a352a152984097402130328792a6a29682a5a375a983a783857392735273a35292a6a296a983a35253415041403198409740a296a3754375a9839273a3525341403198409740a296a7854375a973857392735273a352534140319740a296a785a3754375a973857392735273a352534140319740a296a785a375)) = box35034_12_gram21_run40 := by decide +kernel

private def box35034_12_gram21_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram21_run40.bind (run row35034Orientation.signs 8 0x21a821a7a296a1759265a983a78382735273925395a265a2a352a152a281a72195402130328792a6a29682a5a375a175a983a7839273827352735073a352a152984097402130328792a6a29682a5a375a983a783857392735273a35292a6a296a983a35253415041403198409740a296a3754375a9839273a3525341403198409740a296a7854375a973857392735273a352534140319740a296a785a3754375a97385739273))).map Grid.toRows)
private def box35034_12_gram21_run48 : Option (Grid 11) := box35034_12_gram21_run48Rows.map Grid.ofRows
private theorem box35034_12_gram21_run48_eq : (box35034_12_gram21_run40.bind (run row35034Orientation.signs 8 0x21a821a7a296a1759265a983a78382735273925395a265a2a352a152a281a72195402130328792a6a29682a5a375a175a983a7839273827352735073a352a152984097402130328792a6a29682a5a375a983a783857392735273a35292a6a296a983a35253415041403198409740a296a3754375a9839273a3525341403198409740a296a7854375a973857392735273a352534140319740a296a785a3754375a97385739273)) = box35034_12_gram21_run48 := by decide +kernel

private def box35034_12_gram21_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram21_run48.bind (run row35034Orientation.signs 8 0x21a821a7a296a1759265a983a78382735273925395a265a2a352a152a281a72195402130328792a6a29682a5a375a175a983a7839273827352735073a352a152984097402130328792a6a29682a5a375a983a783857392735273a35292a6a296a983a35253415041403198409740a296a3754375a9839273a3525341403198409740a296a7854375a973857392735273a35253414031))).map Grid.toRows)
private def box35034_12_gram21_run56 : Option (Grid 11) := box35034_12_gram21_run56Rows.map Grid.ofRows
private theorem box35034_12_gram21_run56_eq : (box35034_12_gram21_run48.bind (run row35034Orientation.signs 8 0x21a821a7a296a1759265a983a78382735273925395a265a2a352a152a281a72195402130328792a6a29682a5a375a175a983a7839273827352735073a352a152984097402130328792a6a29682a5a375a983a783857392735273a35292a6a296a983a35253415041403198409740a296a3754375a9839273a3525341403198409740a296a7854375a973857392735273a35253414031)) = box35034_12_gram21_run56 := by decide +kernel

private def box35034_12_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram21_run56.bind (run row35034Orientation.signs 8 0x21a821a7a296a1759265a983a78382735273925395a265a2a352a152a281a72195402130328792a6a29682a5a375a175a983a7839273827352735073a352a152984097402130328792a6a29682a5a375a983a783857392735273a35292a6a296a983a35253415041403198409740a296a3754375a9839273a3525341403198409740a296a785))).map Grid.toRows)
private def box35034_12_gram21_run64 : Option (Grid 11) := box35034_12_gram21_run64Rows.map Grid.ofRows
private theorem box35034_12_gram21_run64_eq : (box35034_12_gram21_run56.bind (run row35034Orientation.signs 8 0x21a821a7a296a1759265a983a78382735273925395a265a2a352a152a281a72195402130328792a6a29682a5a375a175a983a7839273827352735073a352a152984097402130328792a6a29682a5a375a983a783857392735273a35292a6a296a983a35253415041403198409740a296a3754375a9839273a3525341403198409740a296a785)) = box35034_12_gram21_run64 := by decide +kernel

private def box35034_12_gram21_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram21_run64.bind (run row35034Orientation.signs 8 0x21a821a7a296a1759265a983a78382735273925395a265a2a352a152a281a72195402130328792a6a29682a5a375a175a983a7839273827352735073a352a152984097402130328792a6a29682a5a375a983a783857392735273a35292a6a296a983a35253415041403198409740a296a3754375a983))).map Grid.toRows)
private def box35034_12_gram21_run72 : Option (Grid 11) := box35034_12_gram21_run72Rows.map Grid.ofRows
private theorem box35034_12_gram21_run72_eq : (box35034_12_gram21_run64.bind (run row35034Orientation.signs 8 0x21a821a7a296a1759265a983a78382735273925395a265a2a352a152a281a72195402130328792a6a29682a5a375a175a983a7839273827352735073a352a152984097402130328792a6a29682a5a375a983a783857392735273a35292a6a296a983a35253415041403198409740a296a3754375a983)) = box35034_12_gram21_run72 := by decide +kernel

private def box35034_12_gram21_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram21_run72.bind (run row35034Orientation.signs 8 0x21a821a7a296a1759265a983a78382735273925395a265a2a352a152a281a72195402130328792a6a29682a5a375a175a983a7839273827352735073a352a152984097402130328792a6a29682a5a375a983a783857392735273a35292a6a296a983a3525341))).map Grid.toRows)
private def box35034_12_gram21_run80 : Option (Grid 11) := box35034_12_gram21_run80Rows.map Grid.ofRows
private theorem box35034_12_gram21_run80_eq : (box35034_12_gram21_run72.bind (run row35034Orientation.signs 8 0x21a821a7a296a1759265a983a78382735273925395a265a2a352a152a281a72195402130328792a6a29682a5a375a175a983a7839273827352735073a352a152984097402130328792a6a29682a5a375a983a783857392735273a35292a6a296a983a3525341)) = box35034_12_gram21_run80 := by decide +kernel

private def box35034_12_gram21_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram21_run80.bind (run row35034Orientation.signs 8 0x21a821a7a296a1759265a983a78382735273925395a265a2a352a152a281a72195402130328792a6a29682a5a375a175a983a7839273827352735073a352a152984097402130328792a6a29682a5a375a983a7838573))).map Grid.toRows)
private def box35034_12_gram21_run88 : Option (Grid 11) := box35034_12_gram21_run88Rows.map Grid.ofRows
private theorem box35034_12_gram21_run88_eq : (box35034_12_gram21_run80.bind (run row35034Orientation.signs 8 0x21a821a7a296a1759265a983a78382735273925395a265a2a352a152a281a72195402130328792a6a29682a5a375a175a983a7839273827352735073a352a152984097402130328792a6a29682a5a375a983a7838573)) = box35034_12_gram21_run88 := by decide +kernel

private def box35034_12_gram21_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram21_run88.bind (run row35034Orientation.signs 8 0x21a821a7a296a1759265a983a78382735273925395a265a2a352a152a281a72195402130328792a6a29682a5a375a175a983a7839273827352735073a352a152984097402130))).map Grid.toRows)
private def box35034_12_gram21_run96 : Option (Grid 11) := box35034_12_gram21_run96Rows.map Grid.ofRows
private theorem box35034_12_gram21_run96_eq : (box35034_12_gram21_run88.bind (run row35034Orientation.signs 8 0x21a821a7a296a1759265a983a78382735273925395a265a2a352a152a281a72195402130328792a6a29682a5a375a175a983a7839273827352735073a352a152984097402130)) = box35034_12_gram21_run96 := by decide +kernel

private def box35034_12_gram21_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram21_run96.bind (run row35034Orientation.signs 8 0x21a821a7a296a1759265a983a78382735273925395a265a2a352a152a281a72195402130328792a6a29682a5a375a175a983a7839273))).map Grid.toRows)
private def box35034_12_gram21_run104 : Option (Grid 11) := box35034_12_gram21_run104Rows.map Grid.ofRows
private theorem box35034_12_gram21_run104_eq : (box35034_12_gram21_run96.bind (run row35034Orientation.signs 8 0x21a821a7a296a1759265a983a78382735273925395a265a2a352a152a281a72195402130328792a6a29682a5a375a175a983a7839273)) = box35034_12_gram21_run104 := by decide +kernel

private def box35034_12_gram21_run112Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram21_run104.bind (run row35034Orientation.signs 8 0x21a821a7a296a1759265a983a78382735273925395a265a2a352a152a281a721954021303287))).map Grid.toRows)
private def box35034_12_gram21_run112 : Option (Grid 11) := box35034_12_gram21_run112Rows.map Grid.ofRows
private theorem box35034_12_gram21_run112_eq : (box35034_12_gram21_run104.bind (run row35034Orientation.signs 8 0x21a821a7a296a1759265a983a78382735273925395a265a2a352a152a281a721954021303287)) = box35034_12_gram21_run112 := by decide +kernel

private def box35034_12_gram21_run120Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram21_run112.bind (run row35034Orientation.signs 8 0x21a821a7a296a1759265a983a78382735273925395a2))).map Grid.toRows)
private def box35034_12_gram21_run120 : Option (Grid 11) := box35034_12_gram21_run120Rows.map Grid.ofRows
private theorem box35034_12_gram21_run120_eq : (box35034_12_gram21_run112.bind (run row35034Orientation.signs 8 0x21a821a7a296a1759265a983a78382735273925395a2)) = box35034_12_gram21_run120 := by decide +kernel

private def box35034_12_gram21_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram21_run120.bind (run row35034Orientation.signs 3 0x21a821a7a296))).map Grid.toRows)
private def box35034_12_gram21_run128 : Option (Grid 11) := box35034_12_gram21_run128Rows.map Grid.ofRows
private theorem box35034_12_gram21_run128_eq : (box35034_12_gram21_run120.bind (run row35034Orientation.signs 3 0x21a821a7a296)) = box35034_12_gram21_run128 := by decide +kernel

private theorem box35034_12_gram21_run : box35034_12_gram17_right.bind (run row35034Orientation.signs 131 0x21a821a7a296a1759265a983a78382735273925395a265a2a352a152a281a72195402130328792a6a29682a5a375a175a983a7839273827352735073a352a152984097402130328792a6a29682a5a375a983a783857392735273a35292a6a296a983a35253415041403198409740a296a3754375a9839273a3525341403198409740a296a7854375a973857392735273a352534140319740a296a785a3754375a973857392735273a352534140319740a296a785a3754375a973857392735273a352a781a971534140319740a296a785a3754375857392735273a9715341403197409140a7854375a1758573827391735341403132709740a785437595738573817380737031) = box35034_12_gram21_run128 :=
  run_from_eq row35034Orientation.signs 8 123 0x21a821a7a296a1759265a983a78382735273925395a265a2a352a152a281a72195402130328792a6a29682a5a375a175a983a7839273827352735073a352a152984097402130328792a6a29682a5a375a983a783857392735273a35292a6a296a983a35253415041403198409740a296a3754375a9839273a3525341403198409740a296a7854375a973857392735273a352534140319740a296a785a3754375a973857392735273a352534140319740a296a785a3754375a973857392735273a352a781a971534140319740a296a785a3754375857392735273a9715341403197409140a7854375a1758573827391735341403132709740a785437595738573817380737031 box35034_12_gram21_run0_eq (run_from_eq row35034Orientation.signs 8 115 0x21a821a7a296a1759265a983a78382735273925395a265a2a352a152a281a72195402130328792a6a29682a5a375a175a983a7839273827352735073a352a152984097402130328792a6a29682a5a375a983a783857392735273a35292a6a296a983a35253415041403198409740a296a3754375a9839273a3525341403198409740a296a7854375a973857392735273a352534140319740a296a785a3754375a973857392735273a352534140319740a296a785a3754375a973857392735273a352a781a971534140319740a296a785a3754375857392735273a9715341403197409140a7854375a175857382739173534140313270 box35034_12_gram21_run8_eq (run_from_eq row35034Orientation.signs 8 107 0x21a821a7a296a1759265a983a78382735273925395a265a2a352a152a281a72195402130328792a6a29682a5a375a175a983a7839273827352735073a352a152984097402130328792a6a29682a5a375a983a783857392735273a35292a6a296a983a35253415041403198409740a296a3754375a9839273a3525341403198409740a296a7854375a973857392735273a352534140319740a296a785a3754375a973857392735273a352534140319740a296a785a3754375a973857392735273a352a781a971534140319740a296a785a3754375857392735273a9715341403197409140a785 box35034_12_gram21_run16_eq (run_from_eq row35034Orientation.signs 8 99 0x21a821a7a296a1759265a983a78382735273925395a265a2a352a152a281a72195402130328792a6a29682a5a375a175a983a7839273827352735073a352a152984097402130328792a6a29682a5a375a983a783857392735273a35292a6a296a983a35253415041403198409740a296a3754375a9839273a3525341403198409740a296a7854375a973857392735273a352534140319740a296a785a3754375a973857392735273a352534140319740a296a785a3754375a973857392735273a352a781a971534140319740a296a785a37543758573 box35034_12_gram21_run24_eq (run_from_eq row35034Orientation.signs 8 91 0x21a821a7a296a1759265a983a78382735273925395a265a2a352a152a281a72195402130328792a6a29682a5a375a175a983a7839273827352735073a352a152984097402130328792a6a29682a5a375a983a783857392735273a35292a6a296a983a35253415041403198409740a296a3754375a9839273a3525341403198409740a296a7854375a973857392735273a352534140319740a296a785a3754375a973857392735273a352534140319740a296a785a3754375a973857392735273a352a781a971 box35034_12_gram21_run32_eq (run_from_eq row35034Orientation.signs 8 83 0x21a821a7a296a1759265a983a78382735273925395a265a2a352a152a281a72195402130328792a6a29682a5a375a175a983a7839273827352735073a352a152984097402130328792a6a29682a5a375a983a783857392735273a35292a6a296a983a35253415041403198409740a296a3754375a9839273a3525341403198409740a296a7854375a973857392735273a352534140319740a296a785a3754375a973857392735273a352534140319740a296a785a375 box35034_12_gram21_run40_eq (run_from_eq row35034Orientation.signs 8 75 0x21a821a7a296a1759265a983a78382735273925395a265a2a352a152a281a72195402130328792a6a29682a5a375a175a983a7839273827352735073a352a152984097402130328792a6a29682a5a375a983a783857392735273a35292a6a296a983a35253415041403198409740a296a3754375a9839273a3525341403198409740a296a7854375a973857392735273a352534140319740a296a785a3754375a97385739273 box35034_12_gram21_run48_eq (run_from_eq row35034Orientation.signs 8 67 0x21a821a7a296a1759265a983a78382735273925395a265a2a352a152a281a72195402130328792a6a29682a5a375a175a983a7839273827352735073a352a152984097402130328792a6a29682a5a375a983a783857392735273a35292a6a296a983a35253415041403198409740a296a3754375a9839273a3525341403198409740a296a7854375a973857392735273a35253414031 box35034_12_gram21_run56_eq (run_from_eq row35034Orientation.signs 8 59 0x21a821a7a296a1759265a983a78382735273925395a265a2a352a152a281a72195402130328792a6a29682a5a375a175a983a7839273827352735073a352a152984097402130328792a6a29682a5a375a983a783857392735273a35292a6a296a983a35253415041403198409740a296a3754375a9839273a3525341403198409740a296a785 box35034_12_gram21_run64_eq (run_from_eq row35034Orientation.signs 8 51 0x21a821a7a296a1759265a983a78382735273925395a265a2a352a152a281a72195402130328792a6a29682a5a375a175a983a7839273827352735073a352a152984097402130328792a6a29682a5a375a983a783857392735273a35292a6a296a983a35253415041403198409740a296a3754375a983 box35034_12_gram21_run72_eq (run_from_eq row35034Orientation.signs 8 43 0x21a821a7a296a1759265a983a78382735273925395a265a2a352a152a281a72195402130328792a6a29682a5a375a175a983a7839273827352735073a352a152984097402130328792a6a29682a5a375a983a783857392735273a35292a6a296a983a3525341 box35034_12_gram21_run80_eq (run_from_eq row35034Orientation.signs 8 35 0x21a821a7a296a1759265a983a78382735273925395a265a2a352a152a281a72195402130328792a6a29682a5a375a175a983a7839273827352735073a352a152984097402130328792a6a29682a5a375a983a7838573 box35034_12_gram21_run88_eq (run_from_eq row35034Orientation.signs 8 27 0x21a821a7a296a1759265a983a78382735273925395a265a2a352a152a281a72195402130328792a6a29682a5a375a175a983a7839273827352735073a352a152984097402130 box35034_12_gram21_run96_eq (run_from_eq row35034Orientation.signs 8 19 0x21a821a7a296a1759265a983a78382735273925395a265a2a352a152a281a72195402130328792a6a29682a5a375a175a983a7839273 box35034_12_gram21_run104_eq (run_from_eq row35034Orientation.signs 8 11 0x21a821a7a296a1759265a983a78382735273925395a265a2a352a152a281a721954021303287 box35034_12_gram21_run112_eq (run_from_eq row35034Orientation.signs 8 3 0x21a821a7a296a1759265a983a78382735273925395a2 box35034_12_gram21_run120_eq (box35034_12_gram21_run128_eq))))))))))))))))

def box35034_12_gram21 : Tree 11 := .close 131 0x21a821a7a296a1759265a983a78382735273925395a265a2a352a152a281a72195402130328792a6a29682a5a375a175a983a7839273827352735073a352a152984097402130328792a6a29682a5a375a983a783857392735273a35292a6a296a983a35253415041403198409740a296a3754375a9839273a3525341403198409740a296a7854375a973857392735273a352534140319740a296a785a3754375a973857392735273a352534140319740a296a785a3754375a973857392735273a352a781a971534140319740a296a785a3754375857392735273a9715341403197409140a7854375a1758573827391735341403132709740a785437595738573817380737031
private theorem box35034_12_gram21_checked : box35034_12_gram21.checkToFrom row35034Orientation.signs (fun _ => false) box35034_12_gram17_right = true :=
  Tree.checkToFrom_close_eq box35034_12_gram21_run (by decide +kernel)

def box35034_12_gram17 : Tree 11 := .split 6 0x854153414031a47554714371 3 7 (21598912013863) box35034_12_gram18 box35034_12_gram21
private theorem box35034_12_gram17_checked : box35034_12_gram17.checkToFrom row35034Orientation.signs (fun _ => false) box35034_12_gram9_right = true :=
  Tree.checkToFrom_split_eq box35034_12_gram17_run box35034_12_gram17_left_eq box35034_12_gram17_right_eq box35034_12_gram18_checked box35034_12_gram21_checked

def box35034_12_gram9 : Tree 11 := .split 1 0x4375 1 7 (-125243122861796) box35034_12_gram10 box35034_12_gram17
private theorem box35034_12_gram9_checked : box35034_12_gram9.checkToFrom row35034Orientation.signs (fun _ => false) box35034_12_gram8_left = true :=
  Tree.checkToFrom_split_eq box35034_12_gram9_run box35034_12_gram9_left_eq box35034_12_gram9_right_eq box35034_12_gram10_checked box35034_12_gram17_checked

private def box35034_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram8_right.bind (run row35034Orientation.signs 1 0x9573))).map Grid.toRows)
private def box35034_12_gram22_run0 : Option (Grid 11) := box35034_12_gram22_run0Rows.map Grid.ofRows
private theorem box35034_12_gram22_run0_eq : (box35034_12_gram8_right.bind (run row35034Orientation.signs 1 0x9573)) = box35034_12_gram22_run0 := by decide +kernel

private theorem box35034_12_gram22_run : box35034_12_gram8_right.bind (run row35034Orientation.signs 1 0x9573) = box35034_12_gram22_run0 :=
  box35034_12_gram22_run0_eq

private def box35034_12_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_12_gram22_run0 0 0 1 7 (-125243122861796) false).map Grid.toRows)
private def box35034_12_gram22_left : Option (Grid 11) := box35034_12_gram22_leftRows.map Grid.ofRows
private theorem box35034_12_gram22_left_eq : splitChild? row35034Orientation.signs box35034_12_gram22_run0 0 0 1 7 (-125243122861796) false = box35034_12_gram22_left := by decide +kernel

private def box35034_12_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_12_gram22_run0 0 0 1 7 (-125243122861796) true).map Grid.toRows)
private def box35034_12_gram22_right : Option (Grid 11) := box35034_12_gram22_rightRows.map Grid.ofRows
private theorem box35034_12_gram22_right_eq : splitChild? row35034Orientation.signs box35034_12_gram22_run0 0 0 1 7 (-125243122861796) true = box35034_12_gram22_right := by decide +kernel

private def box35034_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram22_left.bind (run row35034Orientation.signs 8 0x9265925395a265a2a962a952a281532121303297528792a6a296a175857392738273a952a781a281a921532195403210528792a6a296857392738273a152a281a971532150219740213032105287a785857382735321213032105287857382738541854021303210a1759174917321738073a7815471827132717031))).map Grid.toRows)
private def box35034_12_gram23_run0 : Option (Grid 11) := box35034_12_gram23_run0Rows.map Grid.ofRows
private theorem box35034_12_gram23_run0_eq : (box35034_12_gram22_left.bind (run row35034Orientation.signs 8 0x9265925395a265a2a962a952a281532121303297528792a6a296a175857392738273a952a781a281a921532195403210528792a6a296857392738273a152a281a971532150219740213032105287a785857382735321213032105287857382738541854021303210a1759174917321738073a7815471827132717031)) = box35034_12_gram23_run0 := by decide +kernel

private def box35034_12_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram23_run0.bind (run row35034Orientation.signs 8 0x9265925395a265a2a962a952a281532121303297528792a6a296a175857392738273a952a781a281a921532195403210528792a6a296857392738273a152a281a971532150219740213032105287a785857382735321213032105287857382738541854021303210a1759174))).map Grid.toRows)
private def box35034_12_gram23_run8 : Option (Grid 11) := box35034_12_gram23_run8Rows.map Grid.ofRows
private theorem box35034_12_gram23_run8_eq : (box35034_12_gram23_run0.bind (run row35034Orientation.signs 8 0x9265925395a265a2a962a952a281532121303297528792a6a296a175857392738273a952a781a281a921532195403210528792a6a296857392738273a152a281a971532150219740213032105287a785857382735321213032105287857382738541854021303210a1759174)) = box35034_12_gram23_run8 := by decide +kernel

private def box35034_12_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram23_run8.bind (run row35034Orientation.signs 8 0x9265925395a265a2a962a952a281532121303297528792a6a296a175857392738273a952a781a281a921532195403210528792a6a296857392738273a152a281a971532150219740213032105287a785857382735321213032105287))).map Grid.toRows)
private def box35034_12_gram23_run16 : Option (Grid 11) := box35034_12_gram23_run16Rows.map Grid.ofRows
private theorem box35034_12_gram23_run16_eq : (box35034_12_gram23_run8.bind (run row35034Orientation.signs 8 0x9265925395a265a2a962a952a281532121303297528792a6a296a175857392738273a952a781a281a921532195403210528792a6a296857392738273a152a281a971532150219740213032105287a785857382735321213032105287)) = box35034_12_gram23_run16 := by decide +kernel

private def box35034_12_gram23_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram23_run16.bind (run row35034Orientation.signs 8 0x9265925395a265a2a962a952a281532121303297528792a6a296a175857392738273a952a781a281a921532195403210528792a6a296857392738273a152a281a97153215021974021303210))).map Grid.toRows)
private def box35034_12_gram23_run24 : Option (Grid 11) := box35034_12_gram23_run24Rows.map Grid.ofRows
private theorem box35034_12_gram23_run24_eq : (box35034_12_gram23_run16.bind (run row35034Orientation.signs 8 0x9265925395a265a2a962a952a281532121303297528792a6a296a175857392738273a952a781a281a921532195403210528792a6a296857392738273a152a281a97153215021974021303210)) = box35034_12_gram23_run24 := by decide +kernel

private def box35034_12_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram23_run24.bind (run row35034Orientation.signs 8 0x9265925395a265a2a962a952a281532121303297528792a6a296a175857392738273a952a781a281a921532195403210528792a6a296857392738273))).map Grid.toRows)
private def box35034_12_gram23_run32 : Option (Grid 11) := box35034_12_gram23_run32Rows.map Grid.ofRows
private theorem box35034_12_gram23_run32_eq : (box35034_12_gram23_run24.bind (run row35034Orientation.signs 8 0x9265925395a265a2a962a952a281532121303297528792a6a296a175857392738273a952a781a281a921532195403210528792a6a296857392738273)) = box35034_12_gram23_run32 := by decide +kernel

private def box35034_12_gram23_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram23_run32.bind (run row35034Orientation.signs 8 0x9265925395a265a2a962a952a281532121303297528792a6a296a175857392738273a952a781a281a9215321))).map Grid.toRows)
private def box35034_12_gram23_run40 : Option (Grid 11) := box35034_12_gram23_run40Rows.map Grid.ofRows
private theorem box35034_12_gram23_run40_eq : (box35034_12_gram23_run32.bind (run row35034Orientation.signs 8 0x9265925395a265a2a962a952a281532121303297528792a6a296a175857392738273a952a781a281a9215321)) = box35034_12_gram23_run40 := by decide +kernel

private def box35034_12_gram23_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram23_run40.bind (run row35034Orientation.signs 8 0x9265925395a265a2a962a952a281532121303297528792a6a296a175))).map Grid.toRows)
private def box35034_12_gram23_run48 : Option (Grid 11) := box35034_12_gram23_run48Rows.map Grid.ofRows
private theorem box35034_12_gram23_run48_eq : (box35034_12_gram23_run40.bind (run row35034Orientation.signs 8 0x9265925395a265a2a962a952a281532121303297528792a6a296a175)) = box35034_12_gram23_run48 := by decide +kernel

private def box35034_12_gram23_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram23_run48.bind (run row35034Orientation.signs 6 0x9265925395a265a2a962a952))).map Grid.toRows)
private def box35034_12_gram23_run56 : Option (Grid 11) := box35034_12_gram23_run56Rows.map Grid.ofRows
private theorem box35034_12_gram23_run56_eq : (box35034_12_gram23_run48.bind (run row35034Orientation.signs 6 0x9265925395a265a2a962a952)) = box35034_12_gram23_run56 := by decide +kernel

private theorem box35034_12_gram23_run : box35034_12_gram22_left.bind (run row35034Orientation.signs 62 0x9265925395a265a2a962a952a281532121303297528792a6a296a175857392738273a952a781a281a921532195403210528792a6a296857392738273a152a281a971532150219740213032105287a785857382735321213032105287857382738541854021303210a1759174917321738073a7815471827132717031) = box35034_12_gram23_run56 :=
  run_from_eq row35034Orientation.signs 8 54 0x9265925395a265a2a962a952a281532121303297528792a6a296a175857392738273a952a781a281a921532195403210528792a6a296857392738273a152a281a971532150219740213032105287a785857382735321213032105287857382738541854021303210a1759174917321738073a7815471827132717031 box35034_12_gram23_run0_eq (run_from_eq row35034Orientation.signs 8 46 0x9265925395a265a2a962a952a281532121303297528792a6a296a175857392738273a952a781a281a921532195403210528792a6a296857392738273a152a281a971532150219740213032105287a785857382735321213032105287857382738541854021303210a1759174 box35034_12_gram23_run8_eq (run_from_eq row35034Orientation.signs 8 38 0x9265925395a265a2a962a952a281532121303297528792a6a296a175857392738273a952a781a281a921532195403210528792a6a296857392738273a152a281a971532150219740213032105287a785857382735321213032105287 box35034_12_gram23_run16_eq (run_from_eq row35034Orientation.signs 8 30 0x9265925395a265a2a962a952a281532121303297528792a6a296a175857392738273a952a781a281a921532195403210528792a6a296857392738273a152a281a97153215021974021303210 box35034_12_gram23_run24_eq (run_from_eq row35034Orientation.signs 8 22 0x9265925395a265a2a962a952a281532121303297528792a6a296a175857392738273a952a781a281a921532195403210528792a6a296857392738273 box35034_12_gram23_run32_eq (run_from_eq row35034Orientation.signs 8 14 0x9265925395a265a2a962a952a281532121303297528792a6a296a175857392738273a952a781a281a9215321 box35034_12_gram23_run40_eq (run_from_eq row35034Orientation.signs 8 6 0x9265925395a265a2a962a952a281532121303297528792a6a296a175 box35034_12_gram23_run48_eq (box35034_12_gram23_run56_eq)))))))

def box35034_12_gram23 : Tree 11 := .close 62 0x9265925395a265a2a962a952a281532121303297528792a6a296a175857392738273a952a781a281a921532195403210528792a6a296857392738273a152a281a971532150219740213032105287a785857382735321213032105287857382738541854021303210a1759174917321738073a7815471827132717031
private theorem box35034_12_gram23_checked : box35034_12_gram23.checkToFrom row35034Orientation.signs (fun _ => false) box35034_12_gram22_left = true :=
  Tree.checkToFrom_close_eq box35034_12_gram23_run (by decide +kernel)

private def box35034_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram22_right.bind (run row35034Orientation.signs 2 0x85415471))).map Grid.toRows)
private def box35034_12_gram24_run0 : Option (Grid 11) := box35034_12_gram24_run0Rows.map Grid.ofRows
private theorem box35034_12_gram24_run0_eq : (box35034_12_gram22_right.bind (run row35034Orientation.signs 2 0x85415471)) = box35034_12_gram24_run0 := by decide +kernel

private theorem box35034_12_gram24_run : box35034_12_gram22_right.bind (run row35034Orientation.signs 2 0x85415471) = box35034_12_gram24_run0 :=
  box35034_12_gram24_run0_eq

private def box35034_12_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_12_gram24_run0 0 0 3 7 (62853346739649) false).map Grid.toRows)
private def box35034_12_gram24_left : Option (Grid 11) := box35034_12_gram24_leftRows.map Grid.ofRows
private theorem box35034_12_gram24_left_eq : splitChild? row35034Orientation.signs box35034_12_gram24_run0 0 0 3 7 (62853346739649) false = box35034_12_gram24_left := by decide +kernel

private def box35034_12_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_12_gram24_run0 0 0 3 7 (62853346739649) true).map Grid.toRows)
private def box35034_12_gram24_right : Option (Grid 11) := box35034_12_gram24_rightRows.map Grid.ofRows
private theorem box35034_12_gram24_right_eq : splitChild? row35034Orientation.signs box35034_12_gram24_run0 0 0 3 7 (62853346739649) true = box35034_12_gram24_right := by decide +kernel

private def box35034_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram24_left.bind (run row35034Orientation.signs 8 0xa1754031a78543758573534143714375))).map Grid.toRows)
private def box35034_12_gram25_run0 : Option (Grid 11) := box35034_12_gram25_run0Rows.map Grid.ofRows
private theorem box35034_12_gram25_run0_eq : (box35034_12_gram24_left.bind (run row35034Orientation.signs 8 0xa1754031a78543758573534143714375)) = box35034_12_gram25_run0 := by decide +kernel

private theorem box35034_12_gram25_run : box35034_12_gram24_left.bind (run row35034Orientation.signs 8 0xa1754031a78543758573534143714375) = box35034_12_gram25_run0 :=
  box35034_12_gram25_run0_eq

private def box35034_12_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_12_gram25_run0 0 0 1 7 (-112815980040714) false).map Grid.toRows)
private def box35034_12_gram25_left : Option (Grid 11) := box35034_12_gram25_leftRows.map Grid.ofRows
private theorem box35034_12_gram25_left_eq : splitChild? row35034Orientation.signs box35034_12_gram25_run0 0 0 1 7 (-112815980040714) false = box35034_12_gram25_left := by decide +kernel

private def box35034_12_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_12_gram25_run0 0 0 1 7 (-112815980040714) true).map Grid.toRows)
private def box35034_12_gram25_right : Option (Grid 11) := box35034_12_gram25_rightRows.map Grid.ofRows
private theorem box35034_12_gram25_right_eq : splitChild? row35034Orientation.signs box35034_12_gram25_run0 0 0 1 7 (-112815980040714) true = box35034_12_gram25_right := by decide +kernel

private def box35034_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram25_left.bind (run row35034Orientation.signs 8 0xa175a174a793a493a983a783a3529740a398a2969873927352739253a971534140313270984097409540a175917380739143a7815471437132717031))).map Grid.toRows)
private def box35034_12_gram26_run0 : Option (Grid 11) := box35034_12_gram26_run0Rows.map Grid.ofRows
private theorem box35034_12_gram26_run0_eq : (box35034_12_gram25_left.bind (run row35034Orientation.signs 8 0xa175a174a793a493a983a783a3529740a398a2969873927352739253a971534140313270984097409540a175917380739143a7815471437132717031)) = box35034_12_gram26_run0 := by decide +kernel

private def box35034_12_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram26_run0.bind (run row35034Orientation.signs 8 0xa175a174a793a493a983a783a3529740a398a2969873927352739253a971534140313270984097409540a175))).map Grid.toRows)
private def box35034_12_gram26_run8 : Option (Grid 11) := box35034_12_gram26_run8Rows.map Grid.ofRows
private theorem box35034_12_gram26_run8_eq : (box35034_12_gram26_run0.bind (run row35034Orientation.signs 8 0xa175a174a793a493a983a783a3529740a398a2969873927352739253a971534140313270984097409540a175)) = box35034_12_gram26_run8 := by decide +kernel

private def box35034_12_gram26_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram26_run8.bind (run row35034Orientation.signs 8 0xa175a174a793a493a983a783a3529740a398a2969873927352739253))).map Grid.toRows)
private def box35034_12_gram26_run16 : Option (Grid 11) := box35034_12_gram26_run16Rows.map Grid.ofRows
private theorem box35034_12_gram26_run16_eq : (box35034_12_gram26_run8.bind (run row35034Orientation.signs 8 0xa175a174a793a493a983a783a3529740a398a2969873927352739253)) = box35034_12_gram26_run16 := by decide +kernel

private def box35034_12_gram26_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram26_run16.bind (run row35034Orientation.signs 6 0xa175a174a793a493a983a783))).map Grid.toRows)
private def box35034_12_gram26_run24 : Option (Grid 11) := box35034_12_gram26_run24Rows.map Grid.ofRows
private theorem box35034_12_gram26_run24_eq : (box35034_12_gram26_run16.bind (run row35034Orientation.signs 6 0xa175a174a793a493a983a783)) = box35034_12_gram26_run24 := by decide +kernel

private theorem box35034_12_gram26_run : box35034_12_gram25_left.bind (run row35034Orientation.signs 30 0xa175a174a793a493a983a783a3529740a398a2969873927352739253a971534140313270984097409540a175917380739143a7815471437132717031) = box35034_12_gram26_run24 :=
  run_from_eq row35034Orientation.signs 8 22 0xa175a174a793a493a983a783a3529740a398a2969873927352739253a971534140313270984097409540a175917380739143a7815471437132717031 box35034_12_gram26_run0_eq (run_from_eq row35034Orientation.signs 8 14 0xa175a174a793a493a983a783a3529740a398a2969873927352739253a971534140313270984097409540a175 box35034_12_gram26_run8_eq (run_from_eq row35034Orientation.signs 8 6 0xa175a174a793a493a983a783a3529740a398a2969873927352739253 box35034_12_gram26_run16_eq (box35034_12_gram26_run24_eq)))

def box35034_12_gram26 : Tree 11 := .close 30 0xa175a174a793a493a983a783a3529740a398a2969873927352739253a971534140313270984097409540a175917380739143a7815471437132717031
private theorem box35034_12_gram26_checked : box35034_12_gram26.checkToFrom row35034Orientation.signs (fun _ => false) box35034_12_gram25_left = true :=
  Tree.checkToFrom_close_eq box35034_12_gram26_run (by decide +kernel)

private def box35034_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram25_right.bind (run row35034Orientation.signs 8 0xa962a952a2819540213052a8329792a6a296a285a175857392738273527390735073a781a971854153415041403132709740914081739143547143717031))).map Grid.toRows)
private def box35034_12_gram27_run0 : Option (Grid 11) := box35034_12_gram27_run0Rows.map Grid.ofRows
private theorem box35034_12_gram27_run0_eq : (box35034_12_gram25_right.bind (run row35034Orientation.signs 8 0xa962a952a2819540213052a8329792a6a296a285a175857392738273527390735073a781a971854153415041403132709740914081739143547143717031)) = box35034_12_gram27_run0 := by decide +kernel

private def box35034_12_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram27_run0.bind (run row35034Orientation.signs 8 0xa962a952a2819540213052a8329792a6a296a285a175857392738273527390735073a781a9718541534150414031))).map Grid.toRows)
private def box35034_12_gram27_run8 : Option (Grid 11) := box35034_12_gram27_run8Rows.map Grid.ofRows
private theorem box35034_12_gram27_run8_eq : (box35034_12_gram27_run0.bind (run row35034Orientation.signs 8 0xa962a952a2819540213052a8329792a6a296a285a175857392738273527390735073a781a9718541534150414031)) = box35034_12_gram27_run8 := by decide +kernel

private def box35034_12_gram27_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram27_run8.bind (run row35034Orientation.signs 8 0xa962a952a2819540213052a8329792a6a296a285a1758573927382735273))).map Grid.toRows)
private def box35034_12_gram27_run16 : Option (Grid 11) := box35034_12_gram27_run16Rows.map Grid.ofRows
private theorem box35034_12_gram27_run16_eq : (box35034_12_gram27_run8.bind (run row35034Orientation.signs 8 0xa962a952a2819540213052a8329792a6a296a285a1758573927382735273)) = box35034_12_gram27_run16 := by decide +kernel

private def box35034_12_gram27_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram27_run16.bind (run row35034Orientation.signs 7 0xa962a952a2819540213052a83297))).map Grid.toRows)
private def box35034_12_gram27_run24 : Option (Grid 11) := box35034_12_gram27_run24Rows.map Grid.ofRows
private theorem box35034_12_gram27_run24_eq : (box35034_12_gram27_run16.bind (run row35034Orientation.signs 7 0xa962a952a2819540213052a83297)) = box35034_12_gram27_run24 := by decide +kernel

private theorem box35034_12_gram27_run : box35034_12_gram25_right.bind (run row35034Orientation.signs 31 0xa962a952a2819540213052a8329792a6a296a285a175857392738273527390735073a781a971854153415041403132709740914081739143547143717031) = box35034_12_gram27_run24 :=
  run_from_eq row35034Orientation.signs 8 23 0xa962a952a2819540213052a8329792a6a296a285a175857392738273527390735073a781a971854153415041403132709740914081739143547143717031 box35034_12_gram27_run0_eq (run_from_eq row35034Orientation.signs 8 15 0xa962a952a2819540213052a8329792a6a296a285a175857392738273527390735073a781a9718541534150414031 box35034_12_gram27_run8_eq (run_from_eq row35034Orientation.signs 8 7 0xa962a952a2819540213052a8329792a6a296a285a1758573927382735273 box35034_12_gram27_run16_eq (box35034_12_gram27_run24_eq)))

def box35034_12_gram27 : Tree 11 := .close 31 0xa962a952a2819540213052a8329792a6a296a285a175857392738273527390735073a781a971854153415041403132709740914081739143547143717031
private theorem box35034_12_gram27_checked : box35034_12_gram27.checkToFrom row35034Orientation.signs (fun _ => false) box35034_12_gram25_right = true :=
  Tree.checkToFrom_close_eq box35034_12_gram27_run (by decide +kernel)

def box35034_12_gram25 : Tree 11 := .split 8 0xa1754031a78543758573534143714375 1 7 (-112815980040714) box35034_12_gram26 box35034_12_gram27
private theorem box35034_12_gram25_checked : box35034_12_gram25.checkToFrom row35034Orientation.signs (fun _ => false) box35034_12_gram24_left = true :=
  Tree.checkToFrom_split_eq box35034_12_gram25_run box35034_12_gram25_left_eq box35034_12_gram25_right_eq box35034_12_gram26_checked box35034_12_gram27_checked

private def box35034_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram24_right.bind (run row35034Orientation.signs 8 0xa152a2813210a17582732130321043502130321021303210a78595738573917321733271))).map Grid.toRows)
private def box35034_12_gram28_run0 : Option (Grid 11) := box35034_12_gram28_run0Rows.map Grid.ofRows
private theorem box35034_12_gram28_run0_eq : (box35034_12_gram24_right.bind (run row35034Orientation.signs 8 0xa152a2813210a17582732130321043502130321021303210a78595738573917321733271)) = box35034_12_gram28_run0 := by decide +kernel

private def box35034_12_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram28_run0.bind (run row35034Orientation.signs 8 0xa152a2813210a175827321303210435021303210))).map Grid.toRows)
private def box35034_12_gram28_run8 : Option (Grid 11) := box35034_12_gram28_run8Rows.map Grid.ofRows
private theorem box35034_12_gram28_run8_eq : (box35034_12_gram28_run0.bind (run row35034Orientation.signs 8 0xa152a2813210a175827321303210435021303210)) = box35034_12_gram28_run8 := by decide +kernel

private def box35034_12_gram28_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram28_run8.bind (run row35034Orientation.signs 2 0xa152a281))).map Grid.toRows)
private def box35034_12_gram28_run16 : Option (Grid 11) := box35034_12_gram28_run16Rows.map Grid.ofRows
private theorem box35034_12_gram28_run16_eq : (box35034_12_gram28_run8.bind (run row35034Orientation.signs 2 0xa152a281)) = box35034_12_gram28_run16 := by decide +kernel

private theorem box35034_12_gram28_run : box35034_12_gram24_right.bind (run row35034Orientation.signs 18 0xa152a2813210a17582732130321043502130321021303210a78595738573917321733271) = box35034_12_gram28_run16 :=
  run_from_eq row35034Orientation.signs 8 10 0xa152a2813210a17582732130321043502130321021303210a78595738573917321733271 box35034_12_gram28_run0_eq (run_from_eq row35034Orientation.signs 8 2 0xa152a2813210a175827321303210435021303210 box35034_12_gram28_run8_eq (box35034_12_gram28_run16_eq))

private def box35034_12_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_12_gram28_run16 0 0 1 7 (-112815980040714) false).map Grid.toRows)
private def box35034_12_gram28_left : Option (Grid 11) := box35034_12_gram28_leftRows.map Grid.ofRows
private theorem box35034_12_gram28_left_eq : splitChild? row35034Orientation.signs box35034_12_gram28_run16 0 0 1 7 (-112815980040714) false = box35034_12_gram28_left := by decide +kernel

private def box35034_12_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_12_gram28_run16 0 0 1 7 (-112815980040714) true).map Grid.toRows)
private def box35034_12_gram28_right : Option (Grid 11) := box35034_12_gram28_rightRows.map Grid.ofRows
private theorem box35034_12_gram28_right_eq : splitChild? row35034Orientation.signs box35034_12_gram28_run16 0 0 1 7 (-112815980040714) true = box35034_12_gram28_right := by decide +kernel

private def box35034_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram28_left.bind (run row35034Orientation.signs 8 0xa962a9529532a281527153219540213032103297528792a6a296819392738273a281a9719840974021303210a17591748273917321738073a781827132717031))).map Grid.toRows)
private def box35034_12_gram29_run0 : Option (Grid 11) := box35034_12_gram29_run0Rows.map Grid.ofRows
private theorem box35034_12_gram29_run0_eq : (box35034_12_gram28_left.bind (run row35034Orientation.signs 8 0xa962a9529532a281527153219540213032103297528792a6a296819392738273a281a9719840974021303210a17591748273917321738073a781827132717031)) = box35034_12_gram29_run0 := by decide +kernel

private def box35034_12_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram29_run0.bind (run row35034Orientation.signs 8 0xa962a9529532a281527153219540213032103297528792a6a296819392738273a281a9719840974021303210a1759174))).map Grid.toRows)
private def box35034_12_gram29_run8 : Option (Grid 11) := box35034_12_gram29_run8Rows.map Grid.ofRows
private theorem box35034_12_gram29_run8_eq : (box35034_12_gram29_run0.bind (run row35034Orientation.signs 8 0xa962a9529532a281527153219540213032103297528792a6a296819392738273a281a9719840974021303210a1759174)) = box35034_12_gram29_run8 := by decide +kernel

private def box35034_12_gram29_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram29_run8.bind (run row35034Orientation.signs 8 0xa962a9529532a281527153219540213032103297528792a6a296819392738273))).map Grid.toRows)
private def box35034_12_gram29_run16 : Option (Grid 11) := box35034_12_gram29_run16Rows.map Grid.ofRows
private theorem box35034_12_gram29_run16_eq : (box35034_12_gram29_run8.bind (run row35034Orientation.signs 8 0xa962a9529532a281527153219540213032103297528792a6a296819392738273)) = box35034_12_gram29_run16 := by decide +kernel

private def box35034_12_gram29_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram29_run16.bind (run row35034Orientation.signs 8 0xa962a9529532a2815271532195402130))).map Grid.toRows)
private def box35034_12_gram29_run24 : Option (Grid 11) := box35034_12_gram29_run24Rows.map Grid.ofRows
private theorem box35034_12_gram29_run24_eq : (box35034_12_gram29_run16.bind (run row35034Orientation.signs 8 0xa962a9529532a2815271532195402130)) = box35034_12_gram29_run24 := by decide +kernel

private theorem box35034_12_gram29_run : box35034_12_gram28_left.bind (run row35034Orientation.signs 32 0xa962a9529532a281527153219540213032103297528792a6a296819392738273a281a9719840974021303210a17591748273917321738073a781827132717031) = box35034_12_gram29_run24 :=
  run_from_eq row35034Orientation.signs 8 24 0xa962a9529532a281527153219540213032103297528792a6a296819392738273a281a9719840974021303210a17591748273917321738073a781827132717031 box35034_12_gram29_run0_eq (run_from_eq row35034Orientation.signs 8 16 0xa962a9529532a281527153219540213032103297528792a6a296819392738273a281a9719840974021303210a1759174 box35034_12_gram29_run8_eq (run_from_eq row35034Orientation.signs 8 8 0xa962a9529532a281527153219540213032103297528792a6a296819392738273 box35034_12_gram29_run16_eq (box35034_12_gram29_run24_eq)))

def box35034_12_gram29 : Tree 11 := .close 32 0xa962a9529532a281527153219540213032103297528792a6a296819392738273a281a9719840974021303210a17591748273917321738073a781827132717031
private theorem box35034_12_gram29_checked : box35034_12_gram29.checkToFrom row35034Orientation.signs (fun _ => false) box35034_12_gram28_left = true :=
  Tree.checkToFrom_close_eq box35034_12_gram29_run (by decide +kernel)

private def box35034_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram28_right.bind (run row35034Orientation.signs 8 0x95a2a962a952a281827195402130329792a6a296a175a9839873927352739073a352a78197403210a29652739253a152a281a9715341403150212180984097409540a785a17585735273817380739143a7815471537143717031))).map Grid.toRows)
private def box35034_12_gram30_run0 : Option (Grid 11) := box35034_12_gram30_run0Rows.map Grid.ofRows
private theorem box35034_12_gram30_run0_eq : (box35034_12_gram28_right.bind (run row35034Orientation.signs 8 0x95a2a962a952a281827195402130329792a6a296a175a9839873927352739073a352a78197403210a29652739253a152a281a9715341403150212180984097409540a785a17585735273817380739143a7815471537143717031)) = box35034_12_gram30_run0 := by decide +kernel

private def box35034_12_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram30_run0.bind (run row35034Orientation.signs 8 0x95a2a962a952a281827195402130329792a6a296a175a9839873927352739073a352a78197403210a29652739253a152a281a9715341403150212180984097409540a785a17585735273))).map Grid.toRows)
private def box35034_12_gram30_run8 : Option (Grid 11) := box35034_12_gram30_run8Rows.map Grid.ofRows
private theorem box35034_12_gram30_run8_eq : (box35034_12_gram30_run0.bind (run row35034Orientation.signs 8 0x95a2a962a952a281827195402130329792a6a296a175a9839873927352739073a352a78197403210a29652739253a152a281a9715341403150212180984097409540a785a17585735273)) = box35034_12_gram30_run8 := by decide +kernel

private def box35034_12_gram30_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram30_run8.bind (run row35034Orientation.signs 8 0x95a2a962a952a281827195402130329792a6a296a175a9839873927352739073a352a78197403210a29652739253a152a281a971534140315021))).map Grid.toRows)
private def box35034_12_gram30_run16 : Option (Grid 11) := box35034_12_gram30_run16Rows.map Grid.ofRows
private theorem box35034_12_gram30_run16_eq : (box35034_12_gram30_run8.bind (run row35034Orientation.signs 8 0x95a2a962a952a281827195402130329792a6a296a175a9839873927352739073a352a78197403210a29652739253a152a281a971534140315021)) = box35034_12_gram30_run16 := by decide +kernel

private def box35034_12_gram30_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram30_run16.bind (run row35034Orientation.signs 8 0x95a2a962a952a281827195402130329792a6a296a175a9839873927352739073a352a78197403210a296))).map Grid.toRows)
private def box35034_12_gram30_run24 : Option (Grid 11) := box35034_12_gram30_run24Rows.map Grid.ofRows
private theorem box35034_12_gram30_run24_eq : (box35034_12_gram30_run16.bind (run row35034Orientation.signs 8 0x95a2a962a952a281827195402130329792a6a296a175a9839873927352739073a352a78197403210a296)) = box35034_12_gram30_run24 := by decide +kernel

private def box35034_12_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram30_run24.bind (run row35034Orientation.signs 8 0x95a2a962a952a281827195402130329792a6a296a175a9839873))).map Grid.toRows)
private def box35034_12_gram30_run32 : Option (Grid 11) := box35034_12_gram30_run32Rows.map Grid.ofRows
private theorem box35034_12_gram30_run32_eq : (box35034_12_gram30_run24.bind (run row35034Orientation.signs 8 0x95a2a962a952a281827195402130329792a6a296a175a9839873)) = box35034_12_gram30_run32 := by decide +kernel

private def box35034_12_gram30_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram30_run32.bind (run row35034Orientation.signs 5 0x95a2a962a952a2818271))).map Grid.toRows)
private def box35034_12_gram30_run40 : Option (Grid 11) := box35034_12_gram30_run40Rows.map Grid.ofRows
private theorem box35034_12_gram30_run40_eq : (box35034_12_gram30_run32.bind (run row35034Orientation.signs 5 0x95a2a962a952a2818271)) = box35034_12_gram30_run40 := by decide +kernel

private theorem box35034_12_gram30_run : box35034_12_gram28_right.bind (run row35034Orientation.signs 45 0x95a2a962a952a281827195402130329792a6a296a175a9839873927352739073a352a78197403210a29652739253a152a281a9715341403150212180984097409540a785a17585735273817380739143a7815471537143717031) = box35034_12_gram30_run40 :=
  run_from_eq row35034Orientation.signs 8 37 0x95a2a962a952a281827195402130329792a6a296a175a9839873927352739073a352a78197403210a29652739253a152a281a9715341403150212180984097409540a785a17585735273817380739143a7815471537143717031 box35034_12_gram30_run0_eq (run_from_eq row35034Orientation.signs 8 29 0x95a2a962a952a281827195402130329792a6a296a175a9839873927352739073a352a78197403210a29652739253a152a281a9715341403150212180984097409540a785a17585735273 box35034_12_gram30_run8_eq (run_from_eq row35034Orientation.signs 8 21 0x95a2a962a952a281827195402130329792a6a296a175a9839873927352739073a352a78197403210a29652739253a152a281a971534140315021 box35034_12_gram30_run16_eq (run_from_eq row35034Orientation.signs 8 13 0x95a2a962a952a281827195402130329792a6a296a175a9839873927352739073a352a78197403210a296 box35034_12_gram30_run24_eq (run_from_eq row35034Orientation.signs 8 5 0x95a2a962a952a281827195402130329792a6a296a175a9839873 box35034_12_gram30_run32_eq (box35034_12_gram30_run40_eq)))))

def box35034_12_gram30 : Tree 11 := .close 45 0x95a2a962a952a281827195402130329792a6a296a175a9839873927352739073a352a78197403210a29652739253a152a281a9715341403150212180984097409540a785a17585735273817380739143a7815471537143717031
private theorem box35034_12_gram30_checked : box35034_12_gram30.checkToFrom row35034Orientation.signs (fun _ => false) box35034_12_gram28_right = true :=
  Tree.checkToFrom_close_eq box35034_12_gram30_run (by decide +kernel)

def box35034_12_gram28 : Tree 11 := .split 18 0xa152a2813210a17582732130321043502130321021303210a78595738573917321733271 1 7 (-112815980040714) box35034_12_gram29 box35034_12_gram30
private theorem box35034_12_gram28_checked : box35034_12_gram28.checkToFrom row35034Orientation.signs (fun _ => false) box35034_12_gram24_right = true :=
  Tree.checkToFrom_split_eq box35034_12_gram28_run box35034_12_gram28_left_eq box35034_12_gram28_right_eq box35034_12_gram29_checked box35034_12_gram30_checked

def box35034_12_gram24 : Tree 11 := .split 2 0x85415471 3 7 (62853346739649) box35034_12_gram25 box35034_12_gram28
private theorem box35034_12_gram24_checked : box35034_12_gram24.checkToFrom row35034Orientation.signs (fun _ => false) box35034_12_gram22_right = true :=
  Tree.checkToFrom_split_eq box35034_12_gram24_run box35034_12_gram24_left_eq box35034_12_gram24_right_eq box35034_12_gram25_checked box35034_12_gram28_checked

def box35034_12_gram22 : Tree 11 := .split 1 0x9573 1 7 (-125243122861796) box35034_12_gram23 box35034_12_gram24
private theorem box35034_12_gram22_checked : box35034_12_gram22.checkToFrom row35034Orientation.signs (fun _ => false) box35034_12_gram8_right = true :=
  Tree.checkToFrom_split_eq box35034_12_gram22_run box35034_12_gram22_left_eq box35034_12_gram22_right_eq box35034_12_gram23_checked box35034_12_gram24_checked

def box35034_12_gram8 : Tree 11 := .split 3 0x957454719741 3 7 (42226129376756) box35034_12_gram9 box35034_12_gram22
private theorem box35034_12_gram8_checked : box35034_12_gram8.checkToFrom row35034Orientation.signs (fun _ => false) box35034_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box35034_12_gram8_run box35034_12_gram8_left_eq box35034_12_gram8_right_eq box35034_12_gram9_checked box35034_12_gram22_checked

def box35034_12_gram2 : Tree 11 := .split 0 0x0 1 7 (-150097408503961) box35034_12_gram3 box35034_12_gram8
private theorem box35034_12_gram2_checked : box35034_12_gram2.checkToFrom row35034Orientation.signs (fun _ => false) box35034_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box35034_12_gram2_run box35034_12_gram2_left_eq box35034_12_gram2_right_eq box35034_12_gram3_checked box35034_12_gram8_checked

private def box35034_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram1_right.bind (run row35034Orientation.signs 8 0x9265925395a265a2a962a952a281a921954092a6a2969283957382738132a2814081a9715471732197403210a7858273917381327132408170318521732121303210819382739173807371327032503270317321984021303210a1758073715370317321532150212130321095745473217332719731))).map Grid.toRows)
private def box35034_12_gram31_run0 : Option (Grid 11) := box35034_12_gram31_run0Rows.map Grid.ofRows
private theorem box35034_12_gram31_run0_eq : (box35034_12_gram1_right.bind (run row35034Orientation.signs 8 0x9265925395a265a2a962a952a281a921954092a6a2969283957382738132a2814081a9715471732197403210a7858273917381327132408170318521732121303210819382739173807371327032503270317321984021303210a1758073715370317321532150212130321095745473217332719731)) = box35034_12_gram31_run0 := by decide +kernel

private def box35034_12_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram31_run0.bind (run row35034Orientation.signs 8 0x9265925395a265a2a962a952a281a921954092a6a2969283957382738132a2814081a9715471732197403210a7858273917381327132408170318521732121303210819382739173807371327032503270317321984021303210a17580737153703173215321))).map Grid.toRows)
private def box35034_12_gram31_run8 : Option (Grid 11) := box35034_12_gram31_run8Rows.map Grid.ofRows
private theorem box35034_12_gram31_run8_eq : (box35034_12_gram31_run0.bind (run row35034Orientation.signs 8 0x9265925395a265a2a962a952a281a921954092a6a2969283957382738132a2814081a9715471732197403210a7858273917381327132408170318521732121303210819382739173807371327032503270317321984021303210a17580737153703173215321)) = box35034_12_gram31_run8 := by decide +kernel

private def box35034_12_gram31_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram31_run8.bind (run row35034Orientation.signs 8 0x9265925395a265a2a962a952a281a921954092a6a2969283957382738132a2814081a9715471732197403210a78582739173813271324081703185217321213032108193827391738073713270325032703173219840))).map Grid.toRows)
private def box35034_12_gram31_run16 : Option (Grid 11) := box35034_12_gram31_run16Rows.map Grid.ofRows
private theorem box35034_12_gram31_run16_eq : (box35034_12_gram31_run8.bind (run row35034Orientation.signs 8 0x9265925395a265a2a962a952a281a921954092a6a2969283957382738132a2814081a9715471732197403210a78582739173813271324081703185217321213032108193827391738073713270325032703173219840)) = box35034_12_gram31_run16 := by decide +kernel

private def box35034_12_gram31_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram31_run16.bind (run row35034Orientation.signs 8 0x9265925395a265a2a962a952a281a921954092a6a2969283957382738132a2814081a9715471732197403210a785827391738132713240817031852173212130321081938273))).map Grid.toRows)
private def box35034_12_gram31_run24 : Option (Grid 11) := box35034_12_gram31_run24Rows.map Grid.ofRows
private theorem box35034_12_gram31_run24_eq : (box35034_12_gram31_run16.bind (run row35034Orientation.signs 8 0x9265925395a265a2a962a952a281a921954092a6a2969283957382738132a2814081a9715471732197403210a785827391738132713240817031852173212130321081938273)) = box35034_12_gram31_run24 := by decide +kernel

private def box35034_12_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram31_run24.bind (run row35034Orientation.signs 8 0x9265925395a265a2a962a952a281a921954092a6a2969283957382738132a2814081a9715471732197403210a7858273917381327132))).map Grid.toRows)
private def box35034_12_gram31_run32 : Option (Grid 11) := box35034_12_gram31_run32Rows.map Grid.ofRows
private theorem box35034_12_gram31_run32_eq : (box35034_12_gram31_run24.bind (run row35034Orientation.signs 8 0x9265925395a265a2a962a952a281a921954092a6a2969283957382738132a2814081a9715471732197403210a7858273917381327132)) = box35034_12_gram31_run32 := by decide +kernel

private def box35034_12_gram31_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram31_run32.bind (run row35034Orientation.signs 8 0x9265925395a265a2a962a952a281a921954092a6a2969283957382738132a2814081a9715471))).map Grid.toRows)
private def box35034_12_gram31_run40 : Option (Grid 11) := box35034_12_gram31_run40Rows.map Grid.ofRows
private theorem box35034_12_gram31_run40_eq : (box35034_12_gram31_run32.bind (run row35034Orientation.signs 8 0x9265925395a265a2a962a952a281a921954092a6a2969283957382738132a2814081a9715471)) = box35034_12_gram31_run40 := by decide +kernel

private def box35034_12_gram31_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram31_run40.bind (run row35034Orientation.signs 8 0x9265925395a265a2a962a952a281a921954092a6a296))).map Grid.toRows)
private def box35034_12_gram31_run48 : Option (Grid 11) := box35034_12_gram31_run48Rows.map Grid.ofRows
private theorem box35034_12_gram31_run48_eq : (box35034_12_gram31_run40.bind (run row35034Orientation.signs 8 0x9265925395a265a2a962a952a281a921954092a6a296)) = box35034_12_gram31_run48 := by decide +kernel

private def box35034_12_gram31_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram31_run48.bind (run row35034Orientation.signs 3 0x9265925395a2))).map Grid.toRows)
private def box35034_12_gram31_run56 : Option (Grid 11) := box35034_12_gram31_run56Rows.map Grid.ofRows
private theorem box35034_12_gram31_run56_eq : (box35034_12_gram31_run48.bind (run row35034Orientation.signs 3 0x9265925395a2)) = box35034_12_gram31_run56 := by decide +kernel

private theorem box35034_12_gram31_run : box35034_12_gram1_right.bind (run row35034Orientation.signs 59 0x9265925395a265a2a962a952a281a921954092a6a2969283957382738132a2814081a9715471732197403210a7858273917381327132408170318521732121303210819382739173807371327032503270317321984021303210a1758073715370317321532150212130321095745473217332719731) = box35034_12_gram31_run56 :=
  run_from_eq row35034Orientation.signs 8 51 0x9265925395a265a2a962a952a281a921954092a6a2969283957382738132a2814081a9715471732197403210a7858273917381327132408170318521732121303210819382739173807371327032503270317321984021303210a1758073715370317321532150212130321095745473217332719731 box35034_12_gram31_run0_eq (run_from_eq row35034Orientation.signs 8 43 0x9265925395a265a2a962a952a281a921954092a6a2969283957382738132a2814081a9715471732197403210a7858273917381327132408170318521732121303210819382739173807371327032503270317321984021303210a17580737153703173215321 box35034_12_gram31_run8_eq (run_from_eq row35034Orientation.signs 8 35 0x9265925395a265a2a962a952a281a921954092a6a2969283957382738132a2814081a9715471732197403210a78582739173813271324081703185217321213032108193827391738073713270325032703173219840 box35034_12_gram31_run16_eq (run_from_eq row35034Orientation.signs 8 27 0x9265925395a265a2a962a952a281a921954092a6a2969283957382738132a2814081a9715471732197403210a785827391738132713240817031852173212130321081938273 box35034_12_gram31_run24_eq (run_from_eq row35034Orientation.signs 8 19 0x9265925395a265a2a962a952a281a921954092a6a2969283957382738132a2814081a9715471732197403210a7858273917381327132 box35034_12_gram31_run32_eq (run_from_eq row35034Orientation.signs 8 11 0x9265925395a265a2a962a952a281a921954092a6a2969283957382738132a2814081a9715471 box35034_12_gram31_run40_eq (run_from_eq row35034Orientation.signs 8 3 0x9265925395a265a2a962a952a281a921954092a6a296 box35034_12_gram31_run48_eq (box35034_12_gram31_run56_eq)))))))

def box35034_12_gram31 : Tree 11 := .close 59 0x9265925395a265a2a962a952a281a921954092a6a2969283957382738132a2814081a9715471732197403210a7858273917381327132408170318521732121303210819382739173807371327032503270317321984021303210a1758073715370317321532150212130321095745473217332719731
private theorem box35034_12_gram31_checked : box35034_12_gram31.checkToFrom row35034Orientation.signs (fun _ => false) box35034_12_gram1_right = true :=
  Tree.checkToFrom_close_eq box35034_12_gram31_run (by decide +kernel)

def box35034_12_gram1 : Tree 11 := .split 4 0x9174a78182717351 3 7 (83480564102543) box35034_12_gram2 box35034_12_gram31
private theorem box35034_12_gram1_checked : box35034_12_gram1.checkToFrom row35034Orientation.signs (fun _ => false) box35034_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box35034_12_gram1_run box35034_12_gram1_left_eq box35034_12_gram1_right_eq box35034_12_gram2_checked box35034_12_gram31_checked

private def box35034_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram0_right.bind (run row35034Orientation.signs 2 0x95415471))).map Grid.toRows)
private def box35034_12_gram32_run0 : Option (Grid 11) := box35034_12_gram32_run0Rows.map Grid.ofRows
private theorem box35034_12_gram32_run0_eq : (box35034_12_gram0_right.bind (run row35034Orientation.signs 2 0x95415471)) = box35034_12_gram32_run0 := by decide +kernel

private theorem box35034_12_gram32_run : box35034_12_gram0_right.bind (run row35034Orientation.signs 2 0x95415471) = box35034_12_gram32_run0 :=
  box35034_12_gram32_run0_eq

private def box35034_12_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_12_gram32_run0 0 0 3 7 (100388837219630) false).map Grid.toRows)
private def box35034_12_gram32_left : Option (Grid 11) := box35034_12_gram32_leftRows.map Grid.ofRows
private theorem box35034_12_gram32_left_eq : splitChild? row35034Orientation.signs box35034_12_gram32_run0 0 0 3 7 (100388837219630) false = box35034_12_gram32_left := by decide +kernel

private def box35034_12_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_12_gram32_run0 0 0 3 7 (100388837219630) true).map Grid.toRows)
private def box35034_12_gram32_right : Option (Grid 11) := box35034_12_gram32_rightRows.map Grid.ofRows
private theorem box35034_12_gram32_right_eq : splitChild? row35034Orientation.signs box35034_12_gram32_run0 0 0 3 7 (100388837219630) true = box35034_12_gram32_right := by decide +kernel

private theorem box35034_12_gram33_run : box35034_12_gram32_left.bind (run row35034Orientation.signs 0 0x0) = box35034_12_gram32_left :=
  run_from_zero row35034Orientation.signs 0 box35034_12_gram32_left

private def box35034_12_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_12_gram32_left 0 0 1 7 (-50680265935301) false).map Grid.toRows)
private def box35034_12_gram33_left : Option (Grid 11) := box35034_12_gram33_leftRows.map Grid.ofRows
private theorem box35034_12_gram33_left_eq : splitChild? row35034Orientation.signs box35034_12_gram32_left 0 0 1 7 (-50680265935301) false = box35034_12_gram33_left := by decide +kernel

private def box35034_12_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_12_gram32_left 0 0 1 7 (-50680265935301) true).map Grid.toRows)
private def box35034_12_gram33_right : Option (Grid 11) := box35034_12_gram33_rightRows.map Grid.ofRows
private theorem box35034_12_gram33_right_eq : splitChild? row35034Orientation.signs box35034_12_gram32_left 0 0 1 7 (-50680265935301) true = box35034_12_gram33_right := by decide +kernel

private def box35034_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram33_left.bind (run row35034Orientation.signs 1 0x8541))).map Grid.toRows)
private def box35034_12_gram34_run0 : Option (Grid 11) := box35034_12_gram34_run0Rows.map Grid.ofRows
private theorem box35034_12_gram34_run0_eq : (box35034_12_gram33_left.bind (run row35034Orientation.signs 1 0x8541)) = box35034_12_gram34_run0 := by decide +kernel

private theorem box35034_12_gram34_run : box35034_12_gram33_left.bind (run row35034Orientation.signs 1 0x8541) = box35034_12_gram34_run0 :=
  box35034_12_gram34_run0_eq

private def box35034_12_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_12_gram34_run0 0 0 3 7 (50680265935300) false).map Grid.toRows)
private def box35034_12_gram34_left : Option (Grid 11) := box35034_12_gram34_leftRows.map Grid.ofRows
private theorem box35034_12_gram34_left_eq : splitChild? row35034Orientation.signs box35034_12_gram34_run0 0 0 3 7 (50680265935300) false = box35034_12_gram34_left := by decide +kernel

private def box35034_12_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_12_gram34_run0 0 0 3 7 (50680265935300) true).map Grid.toRows)
private def box35034_12_gram34_right : Option (Grid 11) := box35034_12_gram34_rightRows.map Grid.ofRows
private theorem box35034_12_gram34_right_eq : splitChild? row35034Orientation.signs box35034_12_gram34_run0 0 0 3 7 (50680265935300) true = box35034_12_gram34_right := by decide +kernel

private def box35034_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram34_left.bind (run row35034Orientation.signs 1 0x4375))).map Grid.toRows)
private def box35034_12_gram35_run0 : Option (Grid 11) := box35034_12_gram35_run0Rows.map Grid.ofRows
private theorem box35034_12_gram35_run0_eq : (box35034_12_gram34_left.bind (run row35034Orientation.signs 1 0x4375)) = box35034_12_gram35_run0 := by decide +kernel

private theorem box35034_12_gram35_run : box35034_12_gram34_left.bind (run row35034Orientation.signs 1 0x4375) = box35034_12_gram35_run0 :=
  box35034_12_gram35_run0_eq

private def box35034_12_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_12_gram35_run0 0 0 1 7 (-75534551577466) false).map Grid.toRows)
private def box35034_12_gram35_left : Option (Grid 11) := box35034_12_gram35_leftRows.map Grid.ofRows
private theorem box35034_12_gram35_left_eq : splitChild? row35034Orientation.signs box35034_12_gram35_run0 0 0 1 7 (-75534551577466) false = box35034_12_gram35_left := by decide +kernel

private def box35034_12_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_12_gram35_run0 0 0 1 7 (-75534551577466) true).map Grid.toRows)
private def box35034_12_gram35_right : Option (Grid 11) := box35034_12_gram35_rightRows.map Grid.ofRows
private theorem box35034_12_gram35_right_eq : splitChild? row35034Orientation.signs box35034_12_gram35_run0 0 0 1 7 (-75534551577466) true = box35034_12_gram35_right := by decide +kernel

private def box35034_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram35_left.bind (run row35034Orientation.signs 2 0x95405471))).map Grid.toRows)
private def box35034_12_gram36_run0 : Option (Grid 11) := box35034_12_gram36_run0Rows.map Grid.ofRows
private theorem box35034_12_gram36_run0_eq : (box35034_12_gram35_left.bind (run row35034Orientation.signs 2 0x95405471)) = box35034_12_gram36_run0 := by decide +kernel

private theorem box35034_12_gram36_run : box35034_12_gram35_left.bind (run row35034Orientation.signs 2 0x95405471) = box35034_12_gram36_run0 :=
  box35034_12_gram36_run0_eq

private def box35034_12_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_12_gram36_run0 0 0 3 7 (25825980293135) false).map Grid.toRows)
private def box35034_12_gram36_left : Option (Grid 11) := box35034_12_gram36_leftRows.map Grid.ofRows
private theorem box35034_12_gram36_left_eq : splitChild? row35034Orientation.signs box35034_12_gram36_run0 0 0 3 7 (25825980293135) false = box35034_12_gram36_left := by decide +kernel

private def box35034_12_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_12_gram36_run0 0 0 3 7 (25825980293135) true).map Grid.toRows)
private def box35034_12_gram36_right : Option (Grid 11) := box35034_12_gram36_rightRows.map Grid.ofRows
private theorem box35034_12_gram36_right_eq : splitChild? row35034Orientation.signs box35034_12_gram36_run0 0 0 3 7 (25825980293135) true = box35034_12_gram36_right := by decide +kernel

private def box35034_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram36_left.bind (run row35034Orientation.signs 8 0x2130a0523250a4755273a7813250a785527385715041403132508173507343717031))).map Grid.toRows)
private def box35034_12_gram37_run0 : Option (Grid 11) := box35034_12_gram37_run0Rows.map Grid.ofRows
private theorem box35034_12_gram37_run0_eq : (box35034_12_gram36_left.bind (run row35034Orientation.signs 8 0x2130a0523250a4755273a7813250a785527385715041403132508173507343717031)) = box35034_12_gram37_run0 := by decide +kernel

private def box35034_12_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram37_run0.bind (run row35034Orientation.signs 8 0x2130a0523250a4755273a7813250a7855273))).map Grid.toRows)
private def box35034_12_gram37_run8 : Option (Grid 11) := box35034_12_gram37_run8Rows.map Grid.ofRows
private theorem box35034_12_gram37_run8_eq : (box35034_12_gram37_run0.bind (run row35034Orientation.signs 8 0x2130a0523250a4755273a7813250a7855273)) = box35034_12_gram37_run8 := by decide +kernel

private def box35034_12_gram37_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram37_run8.bind (run row35034Orientation.signs 1 0x2130))).map Grid.toRows)
private def box35034_12_gram37_run16 : Option (Grid 11) := box35034_12_gram37_run16Rows.map Grid.ofRows
private theorem box35034_12_gram37_run16_eq : (box35034_12_gram37_run8.bind (run row35034Orientation.signs 1 0x2130)) = box35034_12_gram37_run16 := by decide +kernel

private theorem box35034_12_gram37_run : box35034_12_gram36_left.bind (run row35034Orientation.signs 17 0x2130a0523250a4755273a7813250a785527385715041403132508173507343717031) = box35034_12_gram37_run16 :=
  run_from_eq row35034Orientation.signs 8 9 0x2130a0523250a4755273a7813250a785527385715041403132508173507343717031 box35034_12_gram37_run0_eq (run_from_eq row35034Orientation.signs 8 1 0x2130a0523250a4755273a7813250a7855273 box35034_12_gram37_run8_eq (box35034_12_gram37_run16_eq))

private def box35034_12_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_12_gram37_run16 0 0 1 7 (-87961694398549) false).map Grid.toRows)
private def box35034_12_gram37_left : Option (Grid 11) := box35034_12_gram37_leftRows.map Grid.ofRows
private theorem box35034_12_gram37_left_eq : splitChild? row35034Orientation.signs box35034_12_gram37_run16 0 0 1 7 (-87961694398549) false = box35034_12_gram37_left := by decide +kernel

private def box35034_12_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_12_gram37_run16 0 0 1 7 (-87961694398549) true).map Grid.toRows)
private def box35034_12_gram37_right : Option (Grid 11) := box35034_12_gram37_rightRows.map Grid.ofRows
private theorem box35034_12_gram37_right_eq : splitChild? row35034Orientation.signs box35034_12_gram37_run16 0 0 1 7 (-87961694398549) true = box35034_12_gram37_right := by decide +kernel

private def box35034_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram37_left.bind (run row35034Orientation.signs 8 0x953295a0325092a6a983a0839053a352a29652739253a9715341504140313250984097409540a785a175527380739143a7818571847154715371437197417031))).map Grid.toRows)
private def box35034_12_gram38_run0 : Option (Grid 11) := box35034_12_gram38_run0Rows.map Grid.ofRows
private theorem box35034_12_gram38_run0_eq : (box35034_12_gram37_left.bind (run row35034Orientation.signs 8 0x953295a0325092a6a983a0839053a352a29652739253a9715341504140313250984097409540a785a175527380739143a7818571847154715371437197417031)) = box35034_12_gram38_run0 := by decide +kernel

private def box35034_12_gram38_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram38_run0.bind (run row35034Orientation.signs 8 0x953295a0325092a6a983a0839053a352a29652739253a9715341504140313250984097409540a785a175527380739143))).map Grid.toRows)
private def box35034_12_gram38_run8 : Option (Grid 11) := box35034_12_gram38_run8Rows.map Grid.ofRows
private theorem box35034_12_gram38_run8_eq : (box35034_12_gram38_run0.bind (run row35034Orientation.signs 8 0x953295a0325092a6a983a0839053a352a29652739253a9715341504140313250984097409540a785a175527380739143)) = box35034_12_gram38_run8 := by decide +kernel

private def box35034_12_gram38_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram38_run8.bind (run row35034Orientation.signs 8 0x953295a0325092a6a983a0839053a352a29652739253a9715341504140313250))).map Grid.toRows)
private def box35034_12_gram38_run16 : Option (Grid 11) := box35034_12_gram38_run16Rows.map Grid.ofRows
private theorem box35034_12_gram38_run16_eq : (box35034_12_gram38_run8.bind (run row35034Orientation.signs 8 0x953295a0325092a6a983a0839053a352a29652739253a9715341504140313250)) = box35034_12_gram38_run16 := by decide +kernel

private def box35034_12_gram38_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram38_run16.bind (run row35034Orientation.signs 8 0x953295a0325092a6a983a0839053a352))).map Grid.toRows)
private def box35034_12_gram38_run24 : Option (Grid 11) := box35034_12_gram38_run24Rows.map Grid.ofRows
private theorem box35034_12_gram38_run24_eq : (box35034_12_gram38_run16.bind (run row35034Orientation.signs 8 0x953295a0325092a6a983a0839053a352)) = box35034_12_gram38_run24 := by decide +kernel

private theorem box35034_12_gram38_run : box35034_12_gram37_left.bind (run row35034Orientation.signs 32 0x953295a0325092a6a983a0839053a352a29652739253a9715341504140313250984097409540a785a175527380739143a7818571847154715371437197417031) = box35034_12_gram38_run24 :=
  run_from_eq row35034Orientation.signs 8 24 0x953295a0325092a6a983a0839053a352a29652739253a9715341504140313250984097409540a785a175527380739143a7818571847154715371437197417031 box35034_12_gram38_run0_eq (run_from_eq row35034Orientation.signs 8 16 0x953295a0325092a6a983a0839053a352a29652739253a9715341504140313250984097409540a785a175527380739143 box35034_12_gram38_run8_eq (run_from_eq row35034Orientation.signs 8 8 0x953295a0325092a6a983a0839053a352a29652739253a9715341504140313250 box35034_12_gram38_run16_eq (box35034_12_gram38_run24_eq)))

def box35034_12_gram38 : Tree 11 := .close 32 0x953295a0325092a6a983a0839053a352a29652739253a9715341504140313250984097409540a785a175527380739143a7818571847154715371437197417031
private theorem box35034_12_gram38_checked : box35034_12_gram38.checkToFrom row35034Orientation.signs (fun _ => false) box35034_12_gram37_left = true :=
  Tree.checkToFrom_close_eq box35034_12_gram38_run (by decide +kernel)

private def box35034_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram37_right.bind (run row35034Orientation.signs 8 0x92a6a296a9839253a352325098409540a2965273925390538471534150414031a94095403210a475a084817321738073547143717031))).map Grid.toRows)
private def box35034_12_gram39_run0 : Option (Grid 11) := box35034_12_gram39_run0Rows.map Grid.ofRows
private theorem box35034_12_gram39_run0_eq : (box35034_12_gram37_right.bind (run row35034Orientation.signs 8 0x92a6a296a9839253a352325098409540a2965273925390538471534150414031a94095403210a475a084817321738073547143717031)) = box35034_12_gram39_run0 := by decide +kernel

private def box35034_12_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram39_run0.bind (run row35034Orientation.signs 8 0x92a6a296a9839253a352325098409540a2965273925390538471534150414031a94095403210))).map Grid.toRows)
private def box35034_12_gram39_run8 : Option (Grid 11) := box35034_12_gram39_run8Rows.map Grid.ofRows
private theorem box35034_12_gram39_run8_eq : (box35034_12_gram39_run0.bind (run row35034Orientation.signs 8 0x92a6a296a9839253a352325098409540a2965273925390538471534150414031a94095403210)) = box35034_12_gram39_run8 := by decide +kernel

private def box35034_12_gram39_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram39_run8.bind (run row35034Orientation.signs 8 0x92a6a296a9839253a352325098409540a29652739253))).map Grid.toRows)
private def box35034_12_gram39_run16 : Option (Grid 11) := box35034_12_gram39_run16Rows.map Grid.ofRows
private theorem box35034_12_gram39_run16_eq : (box35034_12_gram39_run8.bind (run row35034Orientation.signs 8 0x92a6a296a9839253a352325098409540a29652739253)) = box35034_12_gram39_run16 := by decide +kernel

private def box35034_12_gram39_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram39_run16.bind (run row35034Orientation.signs 3 0x92a6a296a983))).map Grid.toRows)
private def box35034_12_gram39_run24 : Option (Grid 11) := box35034_12_gram39_run24Rows.map Grid.ofRows
private theorem box35034_12_gram39_run24_eq : (box35034_12_gram39_run16.bind (run row35034Orientation.signs 3 0x92a6a296a983)) = box35034_12_gram39_run24 := by decide +kernel

private theorem box35034_12_gram39_run : box35034_12_gram37_right.bind (run row35034Orientation.signs 27 0x92a6a296a9839253a352325098409540a2965273925390538471534150414031a94095403210a475a084817321738073547143717031) = box35034_12_gram39_run24 :=
  run_from_eq row35034Orientation.signs 8 19 0x92a6a296a9839253a352325098409540a2965273925390538471534150414031a94095403210a475a084817321738073547143717031 box35034_12_gram39_run0_eq (run_from_eq row35034Orientation.signs 8 11 0x92a6a296a9839253a352325098409540a2965273925390538471534150414031a94095403210 box35034_12_gram39_run8_eq (run_from_eq row35034Orientation.signs 8 3 0x92a6a296a9839253a352325098409540a29652739253 box35034_12_gram39_run16_eq (box35034_12_gram39_run24_eq)))

def box35034_12_gram39 : Tree 11 := .close 27 0x92a6a296a9839253a352325098409540a2965273925390538471534150414031a94095403210a475a084817321738073547143717031
private theorem box35034_12_gram39_checked : box35034_12_gram39.checkToFrom row35034Orientation.signs (fun _ => false) box35034_12_gram37_right = true :=
  Tree.checkToFrom_close_eq box35034_12_gram39_run (by decide +kernel)

def box35034_12_gram37 : Tree 11 := .split 17 0x2130a0523250a4755273a7813250a785527385715041403132508173507343717031 1 7 (-87961694398549) box35034_12_gram38 box35034_12_gram39
private theorem box35034_12_gram37_checked : box35034_12_gram37.checkToFrom row35034Orientation.signs (fun _ => false) box35034_12_gram36_left = true :=
  Tree.checkToFrom_split_eq box35034_12_gram37_run box35034_12_gram37_left_eq box35034_12_gram37_right_eq box35034_12_gram38_checked box35034_12_gram39_checked

private def box35034_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram36_right.bind (run row35034Orientation.signs 3 0xa78132707031))).map Grid.toRows)
private def box35034_12_gram40_run0 : Option (Grid 11) := box35034_12_gram40_run0Rows.map Grid.ofRows
private theorem box35034_12_gram40_run0_eq : (box35034_12_gram36_right.bind (run row35034Orientation.signs 3 0xa78132707031)) = box35034_12_gram40_run0 := by decide +kernel

private theorem box35034_12_gram40_run : box35034_12_gram36_right.bind (run row35034Orientation.signs 3 0xa78132707031) = box35034_12_gram40_run0 :=
  box35034_12_gram40_run0_eq

private def box35034_12_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_12_gram40_run0 0 0 1 7 (-87961694398549) false).map Grid.toRows)
private def box35034_12_gram40_left : Option (Grid 11) := box35034_12_gram40_leftRows.map Grid.ofRows
private theorem box35034_12_gram40_left_eq : splitChild? row35034Orientation.signs box35034_12_gram40_run0 0 0 1 7 (-87961694398549) false = box35034_12_gram40_left := by decide +kernel

private def box35034_12_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_12_gram40_run0 0 0 1 7 (-87961694398549) true).map Grid.toRows)
private def box35034_12_gram40_right : Option (Grid 11) := box35034_12_gram40_rightRows.map Grid.ofRows
private theorem box35034_12_gram40_right_eq : splitChild? row35034Orientation.signs box35034_12_gram40_run0 0 0 1 7 (-87961694398549) true = box35034_12_gram40_right := by decide +kernel

private def box35034_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram40_left.bind (run row35034Orientation.signs 8 0x92a6a296a285a983827352739253a352325098409540a296857352739253a9718471534150414031327097409540a785a1758573527381738073507397539143a7815471537143717031))).map Grid.toRows)
private def box35034_12_gram41_run0 : Option (Grid 11) := box35034_12_gram41_run0Rows.map Grid.ofRows
private theorem box35034_12_gram41_run0_eq : (box35034_12_gram40_left.bind (run row35034Orientation.signs 8 0x92a6a296a285a983827352739253a352325098409540a296857352739253a9718471534150414031327097409540a785a1758573527381738073507397539143a7815471537143717031)) = box35034_12_gram41_run0 := by decide +kernel

private def box35034_12_gram41_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram41_run0.bind (run row35034Orientation.signs 8 0x92a6a296a285a983827352739253a352325098409540a296857352739253a9718471534150414031327097409540a785a1758573527381738073))).map Grid.toRows)
private def box35034_12_gram41_run8 : Option (Grid 11) := box35034_12_gram41_run8Rows.map Grid.ofRows
private theorem box35034_12_gram41_run8_eq : (box35034_12_gram41_run0.bind (run row35034Orientation.signs 8 0x92a6a296a285a983827352739253a352325098409540a296857352739253a9718471534150414031327097409540a785a1758573527381738073)) = box35034_12_gram41_run8 := by decide +kernel

private def box35034_12_gram41_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram41_run8.bind (run row35034Orientation.signs 8 0x92a6a296a285a983827352739253a352325098409540a296857352739253a97184715341504140313270))).map Grid.toRows)
private def box35034_12_gram41_run16 : Option (Grid 11) := box35034_12_gram41_run16Rows.map Grid.ofRows
private theorem box35034_12_gram41_run16_eq : (box35034_12_gram41_run8.bind (run row35034Orientation.signs 8 0x92a6a296a285a983827352739253a352325098409540a296857352739253a97184715341504140313270)) = box35034_12_gram41_run16 := by decide +kernel

private def box35034_12_gram41_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram41_run16.bind (run row35034Orientation.signs 8 0x92a6a296a285a983827352739253a352325098409540a2968573))).map Grid.toRows)
private def box35034_12_gram41_run24 : Option (Grid 11) := box35034_12_gram41_run24Rows.map Grid.ofRows
private theorem box35034_12_gram41_run24_eq : (box35034_12_gram41_run16.bind (run row35034Orientation.signs 8 0x92a6a296a285a983827352739253a352325098409540a2968573)) = box35034_12_gram41_run24 := by decide +kernel

private def box35034_12_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram41_run24.bind (run row35034Orientation.signs 5 0x92a6a296a285a9838273))).map Grid.toRows)
private def box35034_12_gram41_run32 : Option (Grid 11) := box35034_12_gram41_run32Rows.map Grid.ofRows
private theorem box35034_12_gram41_run32_eq : (box35034_12_gram41_run24.bind (run row35034Orientation.signs 5 0x92a6a296a285a9838273)) = box35034_12_gram41_run32 := by decide +kernel

private theorem box35034_12_gram41_run : box35034_12_gram40_left.bind (run row35034Orientation.signs 37 0x92a6a296a285a983827352739253a352325098409540a296857352739253a9718471534150414031327097409540a785a1758573527381738073507397539143a7815471537143717031) = box35034_12_gram41_run32 :=
  run_from_eq row35034Orientation.signs 8 29 0x92a6a296a285a983827352739253a352325098409540a296857352739253a9718471534150414031327097409540a785a1758573527381738073507397539143a7815471537143717031 box35034_12_gram41_run0_eq (run_from_eq row35034Orientation.signs 8 21 0x92a6a296a285a983827352739253a352325098409540a296857352739253a9718471534150414031327097409540a785a1758573527381738073 box35034_12_gram41_run8_eq (run_from_eq row35034Orientation.signs 8 13 0x92a6a296a285a983827352739253a352325098409540a296857352739253a97184715341504140313270 box35034_12_gram41_run16_eq (run_from_eq row35034Orientation.signs 8 5 0x92a6a296a285a983827352739253a352325098409540a2968573 box35034_12_gram41_run24_eq (box35034_12_gram41_run32_eq))))

def box35034_12_gram41 : Tree 11 := .close 37 0x92a6a296a285a983827352739253a352325098409540a296857352739253a9718471534150414031327097409540a785a1758573527381738073507397539143a7815471537143717031
private theorem box35034_12_gram41_checked : box35034_12_gram41.checkToFrom row35034Orientation.signs (fun _ => false) box35034_12_gram40_left = true :=
  Tree.checkToFrom_close_eq box35034_12_gram41_run (by decide +kernel)

private def box35034_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram40_right.bind (run row35034Orientation.signs 8 0x85a2a2968273527392533250a940a485a475a084857352739053a0525341504140319540a785a4758573807350735471537143717031))).map Grid.toRows)
private def box35034_12_gram42_run0 : Option (Grid 11) := box35034_12_gram42_run0Rows.map Grid.ofRows
private theorem box35034_12_gram42_run0_eq : (box35034_12_gram40_right.bind (run row35034Orientation.signs 8 0x85a2a2968273527392533250a940a485a475a084857352739053a0525341504140319540a785a4758573807350735471537143717031)) = box35034_12_gram42_run0 := by decide +kernel

private def box35034_12_gram42_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram42_run0.bind (run row35034Orientation.signs 8 0x85a2a2968273527392533250a940a485a475a084857352739053a0525341504140319540a785))).map Grid.toRows)
private def box35034_12_gram42_run8 : Option (Grid 11) := box35034_12_gram42_run8Rows.map Grid.ofRows
private theorem box35034_12_gram42_run8_eq : (box35034_12_gram42_run0.bind (run row35034Orientation.signs 8 0x85a2a2968273527392533250a940a485a475a084857352739053a0525341504140319540a785)) = box35034_12_gram42_run8 := by decide +kernel

private def box35034_12_gram42_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram42_run8.bind (run row35034Orientation.signs 8 0x85a2a2968273527392533250a940a485a475a0848573))).map Grid.toRows)
private def box35034_12_gram42_run16 : Option (Grid 11) := box35034_12_gram42_run16Rows.map Grid.ofRows
private theorem box35034_12_gram42_run16_eq : (box35034_12_gram42_run8.bind (run row35034Orientation.signs 8 0x85a2a2968273527392533250a940a485a475a0848573)) = box35034_12_gram42_run16 := by decide +kernel

private def box35034_12_gram42_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram42_run16.bind (run row35034Orientation.signs 3 0x85a2a2968273))).map Grid.toRows)
private def box35034_12_gram42_run24 : Option (Grid 11) := box35034_12_gram42_run24Rows.map Grid.ofRows
private theorem box35034_12_gram42_run24_eq : (box35034_12_gram42_run16.bind (run row35034Orientation.signs 3 0x85a2a2968273)) = box35034_12_gram42_run24 := by decide +kernel

private theorem box35034_12_gram42_run : box35034_12_gram40_right.bind (run row35034Orientation.signs 27 0x85a2a2968273527392533250a940a485a475a084857352739053a0525341504140319540a785a4758573807350735471537143717031) = box35034_12_gram42_run24 :=
  run_from_eq row35034Orientation.signs 8 19 0x85a2a2968273527392533250a940a485a475a084857352739053a0525341504140319540a785a4758573807350735471537143717031 box35034_12_gram42_run0_eq (run_from_eq row35034Orientation.signs 8 11 0x85a2a2968273527392533250a940a485a475a084857352739053a0525341504140319540a785 box35034_12_gram42_run8_eq (run_from_eq row35034Orientation.signs 8 3 0x85a2a2968273527392533250a940a485a475a0848573 box35034_12_gram42_run16_eq (box35034_12_gram42_run24_eq)))

def box35034_12_gram42 : Tree 11 := .close 27 0x85a2a2968273527392533250a940a485a475a084857352739053a0525341504140319540a785a4758573807350735471537143717031
private theorem box35034_12_gram42_checked : box35034_12_gram42.checkToFrom row35034Orientation.signs (fun _ => false) box35034_12_gram40_right = true :=
  Tree.checkToFrom_close_eq box35034_12_gram42_run (by decide +kernel)

def box35034_12_gram40 : Tree 11 := .split 3 0xa78132707031 1 7 (-87961694398549) box35034_12_gram41 box35034_12_gram42
private theorem box35034_12_gram40_checked : box35034_12_gram40.checkToFrom row35034Orientation.signs (fun _ => false) box35034_12_gram36_right = true :=
  Tree.checkToFrom_split_eq box35034_12_gram40_run box35034_12_gram40_left_eq box35034_12_gram40_right_eq box35034_12_gram41_checked box35034_12_gram42_checked

def box35034_12_gram36 : Tree 11 := .split 2 0x95405471 3 7 (25825980293135) box35034_12_gram37 box35034_12_gram40
private theorem box35034_12_gram36_checked : box35034_12_gram36.checkToFrom row35034Orientation.signs (fun _ => false) box35034_12_gram35_left = true :=
  Tree.checkToFrom_split_eq box35034_12_gram36_run box35034_12_gram36_left_eq box35034_12_gram36_right_eq box35034_12_gram37_checked box35034_12_gram40_checked

private def box35034_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram35_right.bind (run row35034Orientation.signs 8 0xa475a781325050414031a78550738571547143717031))).map Grid.toRows)
private def box35034_12_gram43_run0 : Option (Grid 11) := box35034_12_gram43_run0Rows.map Grid.ofRows
private theorem box35034_12_gram43_run0_eq : (box35034_12_gram35_right.bind (run row35034Orientation.signs 8 0xa475a781325050414031a78550738571547143717031)) = box35034_12_gram43_run0 := by decide +kernel

private def box35034_12_gram43_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram43_run0.bind (run row35034Orientation.signs 3 0xa475a7813250))).map Grid.toRows)
private def box35034_12_gram43_run8 : Option (Grid 11) := box35034_12_gram43_run8Rows.map Grid.ofRows
private theorem box35034_12_gram43_run8_eq : (box35034_12_gram43_run0.bind (run row35034Orientation.signs 3 0xa475a7813250)) = box35034_12_gram43_run8 := by decide +kernel

private theorem box35034_12_gram43_run : box35034_12_gram35_right.bind (run row35034Orientation.signs 11 0xa475a781325050414031a78550738571547143717031) = box35034_12_gram43_run8 :=
  run_from_eq row35034Orientation.signs 8 3 0xa475a781325050414031a78550738571547143717031 box35034_12_gram43_run0_eq (box35034_12_gram43_run8_eq)

private def box35034_12_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_12_gram43_run8 0 0 3 7 (25825980293135) false).map Grid.toRows)
private def box35034_12_gram43_left : Option (Grid 11) := box35034_12_gram43_leftRows.map Grid.ofRows
private theorem box35034_12_gram43_left_eq : splitChild? row35034Orientation.signs box35034_12_gram43_run8 0 0 3 7 (25825980293135) false = box35034_12_gram43_left := by decide +kernel

private def box35034_12_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_12_gram43_run8 0 0 3 7 (25825980293135) true).map Grid.toRows)
private def box35034_12_gram43_right : Option (Grid 11) := box35034_12_gram43_rightRows.map Grid.ofRows
private theorem box35034_12_gram43_right_eq : splitChild? row35034Orientation.signs box35034_12_gram43_run8 0 0 3 7 (25825980293135) true = box35034_12_gram43_right := by decide +kernel

private def box35034_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram43_left.bind (run row35034Orientation.signs 8 0x21a8a296a9832173a352a152827121303210a296527321739253a9409840954021303210a084527321738073a05270312130))).map Grid.toRows)
private def box35034_12_gram44_run0 : Option (Grid 11) := box35034_12_gram44_run0Rows.map Grid.ofRows
private theorem box35034_12_gram44_run0_eq : (box35034_12_gram43_left.bind (run row35034Orientation.signs 8 0x21a8a296a9832173a352a152827121303210a296527321739253a9409840954021303210a084527321738073a05270312130)) = box35034_12_gram44_run0 := by decide +kernel

private def box35034_12_gram44_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram44_run0.bind (run row35034Orientation.signs 8 0x21a8a296a9832173a352a152827121303210a296527321739253a940984095402130))).map Grid.toRows)
private def box35034_12_gram44_run8 : Option (Grid 11) := box35034_12_gram44_run8Rows.map Grid.ofRows
private theorem box35034_12_gram44_run8_eq : (box35034_12_gram44_run0.bind (run row35034Orientation.signs 8 0x21a8a296a9832173a352a152827121303210a296527321739253a940984095402130)) = box35034_12_gram44_run8 := by decide +kernel

private def box35034_12_gram44_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram44_run8.bind (run row35034Orientation.signs 8 0x21a8a296a9832173a352a152827121303210))).map Grid.toRows)
private def box35034_12_gram44_run16 : Option (Grid 11) := box35034_12_gram44_run16Rows.map Grid.ofRows
private theorem box35034_12_gram44_run16_eq : (box35034_12_gram44_run8.bind (run row35034Orientation.signs 8 0x21a8a296a9832173a352a152827121303210)) = box35034_12_gram44_run16 := by decide +kernel

private def box35034_12_gram44_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram44_run16.bind (run row35034Orientation.signs 1 0x21a8))).map Grid.toRows)
private def box35034_12_gram44_run24 : Option (Grid 11) := box35034_12_gram44_run24Rows.map Grid.ofRows
private theorem box35034_12_gram44_run24_eq : (box35034_12_gram44_run16.bind (run row35034Orientation.signs 1 0x21a8)) = box35034_12_gram44_run24 := by decide +kernel

private theorem box35034_12_gram44_run : box35034_12_gram43_left.bind (run row35034Orientation.signs 25 0x21a8a296a9832173a352a152827121303210a296527321739253a9409840954021303210a084527321738073a05270312130) = box35034_12_gram44_run24 :=
  run_from_eq row35034Orientation.signs 8 17 0x21a8a296a9832173a352a152827121303210a296527321739253a9409840954021303210a084527321738073a05270312130 box35034_12_gram44_run0_eq (run_from_eq row35034Orientation.signs 8 9 0x21a8a296a9832173a352a152827121303210a296527321739253a940984095402130 box35034_12_gram44_run8_eq (run_from_eq row35034Orientation.signs 8 1 0x21a8a296a9832173a352a152827121303210 box35034_12_gram44_run16_eq (box35034_12_gram44_run24_eq)))

def box35034_12_gram44 : Tree 11 := .close 25 0x21a8a296a9832173a352a152827121303210a296527321739253a9409840954021303210a084527321738073a05270312130
private theorem box35034_12_gram44_checked : box35034_12_gram44.checkToFrom row35034Orientation.signs (fun _ => false) box35034_12_gram43_left = true :=
  Tree.checkToFrom_close_eq box35034_12_gram44_run (by decide +kernel)

private def box35034_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram43_right.bind (run row35034Orientation.signs 4 0xa052321052732173))).map Grid.toRows)
private def box35034_12_gram45_run0 : Option (Grid 11) := box35034_12_gram45_run0Rows.map Grid.ofRows
private theorem box35034_12_gram45_run0_eq : (box35034_12_gram43_right.bind (run row35034Orientation.signs 4 0xa052321052732173)) = box35034_12_gram45_run0 := by decide +kernel

private theorem box35034_12_gram45_run : box35034_12_gram43_right.bind (run row35034Orientation.signs 4 0xa052321052732173) = box35034_12_gram45_run0 :=
  box35034_12_gram45_run0_eq

private def box35034_12_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_12_gram45_run0 0 0 1 7 (-63107408756384) false).map Grid.toRows)
private def box35034_12_gram45_left : Option (Grid 11) := box35034_12_gram45_leftRows.map Grid.ofRows
private theorem box35034_12_gram45_left_eq : splitChild? row35034Orientation.signs box35034_12_gram45_run0 0 0 1 7 (-63107408756384) false = box35034_12_gram45_left := by decide +kernel

private def box35034_12_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_12_gram45_run0 0 0 1 7 (-63107408756384) true).map Grid.toRows)
private def box35034_12_gram45_right : Option (Grid 11) := box35034_12_gram45_rightRows.map Grid.ofRows
private theorem box35034_12_gram45_right_eq : splitChild? row35034Orientation.signs box35034_12_gram45_run0 0 0 1 7 (-63107408756384) true = box35034_12_gram45_right := by decide +kernel

private def box35034_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram45_left.bind (run row35034Orientation.signs 8 0x92a6a983a28382739253a352325098409540a29652739253534150414031a9409540a475a08452738073a7815471537143717031))).map Grid.toRows)
private def box35034_12_gram46_run0 : Option (Grid 11) := box35034_12_gram46_run0Rows.map Grid.ofRows
private theorem box35034_12_gram46_run0_eq : (box35034_12_gram45_left.bind (run row35034Orientation.signs 8 0x92a6a983a28382739253a352325098409540a29652739253534150414031a9409540a475a08452738073a7815471537143717031)) = box35034_12_gram46_run0 := by decide +kernel

private def box35034_12_gram46_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram46_run0.bind (run row35034Orientation.signs 8 0x92a6a983a28382739253a352325098409540a29652739253534150414031a9409540a475))).map Grid.toRows)
private def box35034_12_gram46_run8 : Option (Grid 11) := box35034_12_gram46_run8Rows.map Grid.ofRows
private theorem box35034_12_gram46_run8_eq : (box35034_12_gram46_run0.bind (run row35034Orientation.signs 8 0x92a6a983a28382739253a352325098409540a29652739253534150414031a9409540a475)) = box35034_12_gram46_run8 := by decide +kernel

private def box35034_12_gram46_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram46_run8.bind (run row35034Orientation.signs 8 0x92a6a983a28382739253a352325098409540a296))).map Grid.toRows)
private def box35034_12_gram46_run16 : Option (Grid 11) := box35034_12_gram46_run16Rows.map Grid.ofRows
private theorem box35034_12_gram46_run16_eq : (box35034_12_gram46_run8.bind (run row35034Orientation.signs 8 0x92a6a983a28382739253a352325098409540a296)) = box35034_12_gram46_run16 := by decide +kernel

private def box35034_12_gram46_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram46_run16.bind (run row35034Orientation.signs 2 0x92a6a983))).map Grid.toRows)
private def box35034_12_gram46_run24 : Option (Grid 11) := box35034_12_gram46_run24Rows.map Grid.ofRows
private theorem box35034_12_gram46_run24_eq : (box35034_12_gram46_run16.bind (run row35034Orientation.signs 2 0x92a6a983)) = box35034_12_gram46_run24 := by decide +kernel

private theorem box35034_12_gram46_run : box35034_12_gram45_left.bind (run row35034Orientation.signs 26 0x92a6a983a28382739253a352325098409540a29652739253534150414031a9409540a475a08452738073a7815471537143717031) = box35034_12_gram46_run24 :=
  run_from_eq row35034Orientation.signs 8 18 0x92a6a983a28382739253a352325098409540a29652739253534150414031a9409540a475a08452738073a7815471537143717031 box35034_12_gram46_run0_eq (run_from_eq row35034Orientation.signs 8 10 0x92a6a983a28382739253a352325098409540a29652739253534150414031a9409540a475 box35034_12_gram46_run8_eq (run_from_eq row35034Orientation.signs 8 2 0x92a6a983a28382739253a352325098409540a296 box35034_12_gram46_run16_eq (box35034_12_gram46_run24_eq)))

def box35034_12_gram46 : Tree 11 := .close 26 0x92a6a983a28382739253a352325098409540a29652739253534150414031a9409540a475a08452738073a7815471537143717031
private theorem box35034_12_gram46_checked : box35034_12_gram46.checkToFrom row35034Orientation.signs (fun _ => false) box35034_12_gram45_left = true :=
  Tree.checkToFrom_close_eq box35034_12_gram46_run (by decide +kernel)

private def box35034_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram45_right.bind (run row35034Orientation.signs 8 0x92a6a28582739253a95032509540a0845273905353415041403195403210a47521738073857154714371))).map Grid.toRows)
private def box35034_12_gram47_run0 : Option (Grid 11) := box35034_12_gram47_run0Rows.map Grid.ofRows
private theorem box35034_12_gram47_run0_eq : (box35034_12_gram45_right.bind (run row35034Orientation.signs 8 0x92a6a28582739253a95032509540a0845273905353415041403195403210a47521738073857154714371)) = box35034_12_gram47_run0 := by decide +kernel

private def box35034_12_gram47_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram47_run0.bind (run row35034Orientation.signs 8 0x92a6a28582739253a95032509540a08452739053534150414031))).map Grid.toRows)
private def box35034_12_gram47_run8 : Option (Grid 11) := box35034_12_gram47_run8Rows.map Grid.ofRows
private theorem box35034_12_gram47_run8_eq : (box35034_12_gram47_run0.bind (run row35034Orientation.signs 8 0x92a6a28582739253a95032509540a08452739053534150414031)) = box35034_12_gram47_run8 := by decide +kernel

private def box35034_12_gram47_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram47_run8.bind (run row35034Orientation.signs 5 0x92a6a28582739253a950))).map Grid.toRows)
private def box35034_12_gram47_run16 : Option (Grid 11) := box35034_12_gram47_run16Rows.map Grid.ofRows
private theorem box35034_12_gram47_run16_eq : (box35034_12_gram47_run8.bind (run row35034Orientation.signs 5 0x92a6a28582739253a950)) = box35034_12_gram47_run16 := by decide +kernel

private theorem box35034_12_gram47_run : box35034_12_gram45_right.bind (run row35034Orientation.signs 21 0x92a6a28582739253a95032509540a0845273905353415041403195403210a47521738073857154714371) = box35034_12_gram47_run16 :=
  run_from_eq row35034Orientation.signs 8 13 0x92a6a28582739253a95032509540a0845273905353415041403195403210a47521738073857154714371 box35034_12_gram47_run0_eq (run_from_eq row35034Orientation.signs 8 5 0x92a6a28582739253a95032509540a08452739053534150414031 box35034_12_gram47_run8_eq (box35034_12_gram47_run16_eq))

def box35034_12_gram47 : Tree 11 := .close 21 0x92a6a28582739253a95032509540a0845273905353415041403195403210a47521738073857154714371
private theorem box35034_12_gram47_checked : box35034_12_gram47.checkToFrom row35034Orientation.signs (fun _ => false) box35034_12_gram45_right = true :=
  Tree.checkToFrom_close_eq box35034_12_gram47_run (by decide +kernel)

def box35034_12_gram45 : Tree 11 := .split 4 0xa052321052732173 1 7 (-63107408756384) box35034_12_gram46 box35034_12_gram47
private theorem box35034_12_gram45_checked : box35034_12_gram45.checkToFrom row35034Orientation.signs (fun _ => false) box35034_12_gram43_right = true :=
  Tree.checkToFrom_split_eq box35034_12_gram45_run box35034_12_gram45_left_eq box35034_12_gram45_right_eq box35034_12_gram46_checked box35034_12_gram47_checked

def box35034_12_gram43 : Tree 11 := .split 11 0xa475a781325050414031a78550738571547143717031 3 7 (25825980293135) box35034_12_gram44 box35034_12_gram45
private theorem box35034_12_gram43_checked : box35034_12_gram43.checkToFrom row35034Orientation.signs (fun _ => false) box35034_12_gram35_right = true :=
  Tree.checkToFrom_split_eq box35034_12_gram43_run box35034_12_gram43_left_eq box35034_12_gram43_right_eq box35034_12_gram44_checked box35034_12_gram45_checked

def box35034_12_gram35 : Tree 11 := .split 1 0x4375 1 7 (-75534551577466) box35034_12_gram36 box35034_12_gram43
private theorem box35034_12_gram35_checked : box35034_12_gram35.checkToFrom row35034Orientation.signs (fun _ => false) box35034_12_gram34_left = true :=
  Tree.checkToFrom_split_eq box35034_12_gram35_run box35034_12_gram35_left_eq box35034_12_gram35_right_eq box35034_12_gram36_checked box35034_12_gram43_checked

private theorem box35034_12_gram48_run : box35034_12_gram34_right.bind (run row35034Orientation.signs 0 0x0) = box35034_12_gram34_right :=
  run_from_zero row35034Orientation.signs 0 box35034_12_gram34_right

private def box35034_12_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_12_gram34_right 0 0 1 7 (-75534551577466) false).map Grid.toRows)
private def box35034_12_gram48_left : Option (Grid 11) := box35034_12_gram48_leftRows.map Grid.ofRows
private theorem box35034_12_gram48_left_eq : splitChild? row35034Orientation.signs box35034_12_gram34_right 0 0 1 7 (-75534551577466) false = box35034_12_gram48_left := by decide +kernel

private def box35034_12_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_12_gram34_right 0 0 1 7 (-75534551577466) true).map Grid.toRows)
private def box35034_12_gram48_right : Option (Grid 11) := box35034_12_gram48_rightRows.map Grid.ofRows
private theorem box35034_12_gram48_right_eq : splitChild? row35034Orientation.signs box35034_12_gram34_right 0 0 1 7 (-75534551577466) true = box35034_12_gram48_right := by decide +kernel

private def box35034_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram48_left.bind (run row35034Orientation.signs 3 0x9540a7815471))).map Grid.toRows)
private def box35034_12_gram49_run0 : Option (Grid 11) := box35034_12_gram49_run0Rows.map Grid.ofRows
private theorem box35034_12_gram49_run0_eq : (box35034_12_gram48_left.bind (run row35034Orientation.signs 3 0x9540a7815471)) = box35034_12_gram49_run0 := by decide +kernel

private theorem box35034_12_gram49_run : box35034_12_gram48_left.bind (run row35034Orientation.signs 3 0x9540a7815471) = box35034_12_gram49_run0 :=
  box35034_12_gram49_run0_eq

private def box35034_12_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_12_gram49_run0 0 0 3 7 (75534551577465) false).map Grid.toRows)
private def box35034_12_gram49_left : Option (Grid 11) := box35034_12_gram49_leftRows.map Grid.ofRows
private theorem box35034_12_gram49_left_eq : splitChild? row35034Orientation.signs box35034_12_gram49_run0 0 0 3 7 (75534551577465) false = box35034_12_gram49_left := by decide +kernel

private def box35034_12_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_12_gram49_run0 0 0 3 7 (75534551577465) true).map Grid.toRows)
private def box35034_12_gram49_right : Option (Grid 11) := box35034_12_gram49_rightRows.map Grid.ofRows
private theorem box35034_12_gram49_right_eq : splitChild? row35034Orientation.signs box35034_12_gram49_run0 0 0 3 7 (75534551577465) true = box35034_12_gram49_right := by decide +kernel

private def box35034_12_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram49_left.bind (run row35034Orientation.signs 8 0xa175a7858573534143713270437597537031))).map Grid.toRows)
private def box35034_12_gram50_run0 : Option (Grid 11) := box35034_12_gram50_run0Rows.map Grid.ofRows
private theorem box35034_12_gram50_run0_eq : (box35034_12_gram49_left.bind (run row35034Orientation.signs 8 0xa175a7858573534143713270437597537031)) = box35034_12_gram50_run0 := by decide +kernel

private def box35034_12_gram50_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram50_run0.bind (run row35034Orientation.signs 1 0xa175))).map Grid.toRows)
private def box35034_12_gram50_run8 : Option (Grid 11) := box35034_12_gram50_run8Rows.map Grid.ofRows
private theorem box35034_12_gram50_run8_eq : (box35034_12_gram50_run0.bind (run row35034Orientation.signs 1 0xa175)) = box35034_12_gram50_run8 := by decide +kernel

private theorem box35034_12_gram50_run : box35034_12_gram49_left.bind (run row35034Orientation.signs 9 0xa175a7858573534143713270437597537031) = box35034_12_gram50_run8 :=
  run_from_eq row35034Orientation.signs 8 1 0xa175a7858573534143713270437597537031 box35034_12_gram50_run0_eq (box35034_12_gram50_run8_eq)

private def box35034_12_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_12_gram50_run8 0 0 1 7 (-87961694398549) false).map Grid.toRows)
private def box35034_12_gram50_left : Option (Grid 11) := box35034_12_gram50_leftRows.map Grid.ofRows
private theorem box35034_12_gram50_left_eq : splitChild? row35034Orientation.signs box35034_12_gram50_run8 0 0 1 7 (-87961694398549) false = box35034_12_gram50_left := by decide +kernel

private def box35034_12_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_12_gram50_run8 0 0 1 7 (-87961694398549) true).map Grid.toRows)
private def box35034_12_gram50_right : Option (Grid 11) := box35034_12_gram50_rightRows.map Grid.ofRows
private theorem box35034_12_gram50_right_eq : splitChild? row35034Orientation.signs box35034_12_gram50_run8 0 0 1 7 (-87961694398549) true = box35034_12_gram50_right := by decide +kernel

private def box35034_12_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram50_left.bind (run row35034Orientation.signs 8 0xa9839873975395a2a962a952a3525341984092a6a296a285a37543758573827352739253a9718471534140313270974095409140a17552738173807350739143a7815471437170314031))).map Grid.toRows)
private def box35034_12_gram51_run0 : Option (Grid 11) := box35034_12_gram51_run0Rows.map Grid.ofRows
private theorem box35034_12_gram51_run0_eq : (box35034_12_gram50_left.bind (run row35034Orientation.signs 8 0xa9839873975395a2a962a952a3525341984092a6a296a285a37543758573827352739253a9718471534140313270974095409140a17552738173807350739143a7815471437170314031)) = box35034_12_gram51_run0 := by decide +kernel

private def box35034_12_gram51_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram51_run0.bind (run row35034Orientation.signs 8 0xa9839873975395a2a962a952a3525341984092a6a296a285a37543758573827352739253a9718471534140313270974095409140a17552738173))).map Grid.toRows)
private def box35034_12_gram51_run8 : Option (Grid 11) := box35034_12_gram51_run8Rows.map Grid.ofRows
private theorem box35034_12_gram51_run8_eq : (box35034_12_gram51_run0.bind (run row35034Orientation.signs 8 0xa9839873975395a2a962a952a3525341984092a6a296a285a37543758573827352739253a9718471534140313270974095409140a17552738173)) = box35034_12_gram51_run8 := by decide +kernel

private def box35034_12_gram51_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram51_run8.bind (run row35034Orientation.signs 8 0xa9839873975395a2a962a952a3525341984092a6a296a285a37543758573827352739253a97184715341))).map Grid.toRows)
private def box35034_12_gram51_run16 : Option (Grid 11) := box35034_12_gram51_run16Rows.map Grid.ofRows
private theorem box35034_12_gram51_run16_eq : (box35034_12_gram51_run8.bind (run row35034Orientation.signs 8 0xa9839873975395a2a962a952a3525341984092a6a296a285a37543758573827352739253a97184715341)) = box35034_12_gram51_run16 := by decide +kernel

private def box35034_12_gram51_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram51_run16.bind (run row35034Orientation.signs 8 0xa9839873975395a2a962a952a3525341984092a6a296a285a375))).map Grid.toRows)
private def box35034_12_gram51_run24 : Option (Grid 11) := box35034_12_gram51_run24Rows.map Grid.ofRows
private theorem box35034_12_gram51_run24_eq : (box35034_12_gram51_run16.bind (run row35034Orientation.signs 8 0xa9839873975395a2a962a952a3525341984092a6a296a285a375)) = box35034_12_gram51_run24 := by decide +kernel

private def box35034_12_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram51_run24.bind (run row35034Orientation.signs 5 0xa9839873975395a2a962))).map Grid.toRows)
private def box35034_12_gram51_run32 : Option (Grid 11) := box35034_12_gram51_run32Rows.map Grid.ofRows
private theorem box35034_12_gram51_run32_eq : (box35034_12_gram51_run24.bind (run row35034Orientation.signs 5 0xa9839873975395a2a962)) = box35034_12_gram51_run32 := by decide +kernel

private theorem box35034_12_gram51_run : box35034_12_gram50_left.bind (run row35034Orientation.signs 37 0xa9839873975395a2a962a952a3525341984092a6a296a285a37543758573827352739253a9718471534140313270974095409140a17552738173807350739143a7815471437170314031) = box35034_12_gram51_run32 :=
  run_from_eq row35034Orientation.signs 8 29 0xa9839873975395a2a962a952a3525341984092a6a296a285a37543758573827352739253a9718471534140313270974095409140a17552738173807350739143a7815471437170314031 box35034_12_gram51_run0_eq (run_from_eq row35034Orientation.signs 8 21 0xa9839873975395a2a962a952a3525341984092a6a296a285a37543758573827352739253a9718471534140313270974095409140a17552738173 box35034_12_gram51_run8_eq (run_from_eq row35034Orientation.signs 8 13 0xa9839873975395a2a962a952a3525341984092a6a296a285a37543758573827352739253a97184715341 box35034_12_gram51_run16_eq (run_from_eq row35034Orientation.signs 8 5 0xa9839873975395a2a962a952a3525341984092a6a296a285a375 box35034_12_gram51_run24_eq (box35034_12_gram51_run32_eq))))

def box35034_12_gram51 : Tree 11 := .close 37 0xa9839873975395a2a962a952a3525341984092a6a296a285a37543758573827352739253a9718471534140313270974095409140a17552738173807350739143a7815471437170314031
private theorem box35034_12_gram51_checked : box35034_12_gram51.checkToFrom row35034Orientation.signs (fun _ => false) box35034_12_gram50_left = true :=
  Tree.checkToFrom_close_eq box35034_12_gram51_run (by decide +kernel)

private def box35034_12_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram50_right.bind (run row35034Orientation.signs 8 0x92a6a9839253a962a3529840a296a285a3758573827352739253a971534140313270974095409140a1759143a78154714371507170314031))).map Grid.toRows)
private def box35034_12_gram52_run0 : Option (Grid 11) := box35034_12_gram52_run0Rows.map Grid.ofRows
private theorem box35034_12_gram52_run0_eq : (box35034_12_gram50_right.bind (run row35034Orientation.signs 8 0x92a6a9839253a962a3529840a296a285a3758573827352739253a971534140313270974095409140a1759143a78154714371507170314031)) = box35034_12_gram52_run0 := by decide +kernel

private def box35034_12_gram52_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram52_run0.bind (run row35034Orientation.signs 8 0x92a6a9839253a962a3529840a296a285a3758573827352739253a971534140313270974095409140))).map Grid.toRows)
private def box35034_12_gram52_run8 : Option (Grid 11) := box35034_12_gram52_run8Rows.map Grid.ofRows
private theorem box35034_12_gram52_run8_eq : (box35034_12_gram52_run0.bind (run row35034Orientation.signs 8 0x92a6a9839253a962a3529840a296a285a3758573827352739253a971534140313270974095409140)) = box35034_12_gram52_run8 := by decide +kernel

private def box35034_12_gram52_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram52_run8.bind (run row35034Orientation.signs 8 0x92a6a9839253a962a3529840a296a285a375857382735273))).map Grid.toRows)
private def box35034_12_gram52_run16 : Option (Grid 11) := box35034_12_gram52_run16Rows.map Grid.ofRows
private theorem box35034_12_gram52_run16_eq : (box35034_12_gram52_run8.bind (run row35034Orientation.signs 8 0x92a6a9839253a962a3529840a296a285a375857382735273)) = box35034_12_gram52_run16 := by decide +kernel

private def box35034_12_gram52_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram52_run16.bind (run row35034Orientation.signs 4 0x92a6a9839253a962))).map Grid.toRows)
private def box35034_12_gram52_run24 : Option (Grid 11) := box35034_12_gram52_run24Rows.map Grid.ofRows
private theorem box35034_12_gram52_run24_eq : (box35034_12_gram52_run16.bind (run row35034Orientation.signs 4 0x92a6a9839253a962)) = box35034_12_gram52_run24 := by decide +kernel

private theorem box35034_12_gram52_run : box35034_12_gram50_right.bind (run row35034Orientation.signs 28 0x92a6a9839253a962a3529840a296a285a3758573827352739253a971534140313270974095409140a1759143a78154714371507170314031) = box35034_12_gram52_run24 :=
  run_from_eq row35034Orientation.signs 8 20 0x92a6a9839253a962a3529840a296a285a3758573827352739253a971534140313270974095409140a1759143a78154714371507170314031 box35034_12_gram52_run0_eq (run_from_eq row35034Orientation.signs 8 12 0x92a6a9839253a962a3529840a296a285a3758573827352739253a971534140313270974095409140 box35034_12_gram52_run8_eq (run_from_eq row35034Orientation.signs 8 4 0x92a6a9839253a962a3529840a296a285a375857382735273 box35034_12_gram52_run16_eq (box35034_12_gram52_run24_eq)))

def box35034_12_gram52 : Tree 11 := .close 28 0x92a6a9839253a962a3529840a296a285a3758573827352739253a971534140313270974095409140a1759143a78154714371507170314031
private theorem box35034_12_gram52_checked : box35034_12_gram52.checkToFrom row35034Orientation.signs (fun _ => false) box35034_12_gram50_right = true :=
  Tree.checkToFrom_close_eq box35034_12_gram52_run (by decide +kernel)

def box35034_12_gram50 : Tree 11 := .split 9 0xa175a7858573534143713270437597537031 1 7 (-87961694398549) box35034_12_gram51 box35034_12_gram52
private theorem box35034_12_gram50_checked : box35034_12_gram50.checkToFrom row35034Orientation.signs (fun _ => false) box35034_12_gram49_left = true :=
  Tree.checkToFrom_split_eq box35034_12_gram50_run box35034_12_gram50_left_eq box35034_12_gram50_right_eq box35034_12_gram51_checked box35034_12_gram52_checked

private theorem box35034_12_gram53_run : box35034_12_gram49_right.bind (run row35034Orientation.signs 0 0x0) = box35034_12_gram49_right :=
  run_from_zero row35034Orientation.signs 0 box35034_12_gram49_right

private def box35034_12_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_12_gram49_right 0 0 1 7 (-87961694398549) false).map Grid.toRows)
private def box35034_12_gram53_left : Option (Grid 11) := box35034_12_gram53_leftRows.map Grid.ofRows
private theorem box35034_12_gram53_left_eq : splitChild? row35034Orientation.signs box35034_12_gram49_right 0 0 1 7 (-87961694398549) false = box35034_12_gram53_left := by decide +kernel

private def box35034_12_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_12_gram49_right 0 0 1 7 (-87961694398549) true).map Grid.toRows)
private def box35034_12_gram53_right : Option (Grid 11) := box35034_12_gram53_rightRows.map Grid.ofRows
private theorem box35034_12_gram53_right_eq : splitChild? row35034Orientation.signs box35034_12_gram49_right 0 0 1 7 (-87961694398549) true = box35034_12_gram53_right := by decide +kernel

private def box35034_12_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram53_left.bind (run row35034Orientation.signs 8 0x2180827332102180a1758273a7813210a175a78585735341403121804371437582738173807354715371827132717031))).map Grid.toRows)
private def box35034_12_gram54_run0 : Option (Grid 11) := box35034_12_gram54_run0Rows.map Grid.ofRows
private theorem box35034_12_gram54_run0_eq : (box35034_12_gram53_left.bind (run row35034Orientation.signs 8 0x2180827332102180a1758273a7813210a175a78585735341403121804371437582738173807354715371827132717031)) = box35034_12_gram54_run0 := by decide +kernel

private def box35034_12_gram54_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram54_run0.bind (run row35034Orientation.signs 8 0x2180827332102180a1758273a7813210a175a785857353414031218043714375))).map Grid.toRows)
private def box35034_12_gram54_run8 : Option (Grid 11) := box35034_12_gram54_run8Rows.map Grid.ofRows
private theorem box35034_12_gram54_run8_eq : (box35034_12_gram54_run0.bind (run row35034Orientation.signs 8 0x2180827332102180a1758273a7813210a175a785857353414031218043714375)) = box35034_12_gram54_run8 := by decide +kernel

private def box35034_12_gram54_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram54_run8.bind (run row35034Orientation.signs 8 0x2180827332102180a1758273a7813210))).map Grid.toRows)
private def box35034_12_gram54_run16 : Option (Grid 11) := box35034_12_gram54_run16Rows.map Grid.ofRows
private theorem box35034_12_gram54_run16_eq : (box35034_12_gram54_run8.bind (run row35034Orientation.signs 8 0x2180827332102180a1758273a7813210)) = box35034_12_gram54_run16 := by decide +kernel

private theorem box35034_12_gram54_run : box35034_12_gram53_left.bind (run row35034Orientation.signs 24 0x2180827332102180a1758273a7813210a175a78585735341403121804371437582738173807354715371827132717031) = box35034_12_gram54_run16 :=
  run_from_eq row35034Orientation.signs 8 16 0x2180827332102180a1758273a7813210a175a78585735341403121804371437582738173807354715371827132717031 box35034_12_gram54_run0_eq (run_from_eq row35034Orientation.signs 8 8 0x2180827332102180a1758273a7813210a175a785857353414031218043714375 box35034_12_gram54_run8_eq (box35034_12_gram54_run16_eq))

private def box35034_12_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_12_gram54_run16 0 0 3 7 (87961694398547) false).map Grid.toRows)
private def box35034_12_gram54_left : Option (Grid 11) := box35034_12_gram54_leftRows.map Grid.ofRows
private theorem box35034_12_gram54_left_eq : splitChild? row35034Orientation.signs box35034_12_gram54_run16 0 0 3 7 (87961694398547) false = box35034_12_gram54_left := by decide +kernel

private def box35034_12_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_12_gram54_run16 0 0 3 7 (87961694398547) true).map Grid.toRows)
private def box35034_12_gram54_right : Option (Grid 11) := box35034_12_gram54_rightRows.map Grid.ofRows
private theorem box35034_12_gram54_right_eq : splitChild? row35034Orientation.signs box35034_12_gram54_run16 0 0 3 7 (87961694398547) true = box35034_12_gram54_right := by decide +kernel

private def box35034_12_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram54_left.bind (run row35034Orientation.signs 8 0x21a821a7a296a785a17585739253a97182715341218032709740a785957385735273917381738073914343717031))).map Grid.toRows)
private def box35034_12_gram55_run0 : Option (Grid 11) := box35034_12_gram55_run0Rows.map Grid.ofRows
private theorem box35034_12_gram55_run0_eq : (box35034_12_gram54_left.bind (run row35034Orientation.signs 8 0x21a821a7a296a785a17585739253a97182715341218032709740a785957385735273917381738073914343717031)) = box35034_12_gram55_run0 := by decide +kernel

private def box35034_12_gram55_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram55_run0.bind (run row35034Orientation.signs 8 0x21a821a7a296a785a17585739253a97182715341218032709740a7859573))).map Grid.toRows)
private def box35034_12_gram55_run8 : Option (Grid 11) := box35034_12_gram55_run8Rows.map Grid.ofRows
private theorem box35034_12_gram55_run8_eq : (box35034_12_gram55_run0.bind (run row35034Orientation.signs 8 0x21a821a7a296a785a17585739253a97182715341218032709740a7859573)) = box35034_12_gram55_run8 := by decide +kernel

private def box35034_12_gram55_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram55_run8.bind (run row35034Orientation.signs 7 0x21a821a7a296a785a17585739253))).map Grid.toRows)
private def box35034_12_gram55_run16 : Option (Grid 11) := box35034_12_gram55_run16Rows.map Grid.ofRows
private theorem box35034_12_gram55_run16_eq : (box35034_12_gram55_run8.bind (run row35034Orientation.signs 7 0x21a821a7a296a785a17585739253)) = box35034_12_gram55_run16 := by decide +kernel

private theorem box35034_12_gram55_run : box35034_12_gram54_left.bind (run row35034Orientation.signs 23 0x21a821a7a296a785a17585739253a97182715341218032709740a785957385735273917381738073914343717031) = box35034_12_gram55_run16 :=
  run_from_eq row35034Orientation.signs 8 15 0x21a821a7a296a785a17585739253a97182715341218032709740a785957385735273917381738073914343717031 box35034_12_gram55_run0_eq (run_from_eq row35034Orientation.signs 8 7 0x21a821a7a296a785a17585739253a97182715341218032709740a7859573 box35034_12_gram55_run8_eq (box35034_12_gram55_run16_eq))

def box35034_12_gram55 : Tree 11 := .close 23 0x21a821a7a296a785a17585739253a97182715341218032709740a785957385735273917381738073914343717031
private theorem box35034_12_gram55_checked : box35034_12_gram55.checkToFrom row35034Orientation.signs (fun _ => false) box35034_12_gram54_left = true :=
  Tree.checkToFrom_close_eq box35034_12_gram55_run (by decide +kernel)

private def box35034_12_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram54_right.bind (run row35034Orientation.signs 8 0xa962a952a28182715271954021303210329792a6a2969253a281a9718271527121809740a78595738573827391738173807391434371327170313210))).map Grid.toRows)
private def box35034_12_gram56_run0 : Option (Grid 11) := box35034_12_gram56_run0Rows.map Grid.ofRows
private theorem box35034_12_gram56_run0_eq : (box35034_12_gram54_right.bind (run row35034Orientation.signs 8 0xa962a952a28182715271954021303210329792a6a2969253a281a9718271527121809740a78595738573827391738173807391434371327170313210)) = box35034_12_gram56_run0 := by decide +kernel

private def box35034_12_gram56_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram56_run0.bind (run row35034Orientation.signs 8 0xa962a952a28182715271954021303210329792a6a2969253a281a9718271527121809740a785957385738273))).map Grid.toRows)
private def box35034_12_gram56_run8 : Option (Grid 11) := box35034_12_gram56_run8Rows.map Grid.ofRows
private theorem box35034_12_gram56_run8_eq : (box35034_12_gram56_run0.bind (run row35034Orientation.signs 8 0xa962a952a28182715271954021303210329792a6a2969253a281a9718271527121809740a785957385738273)) = box35034_12_gram56_run8 := by decide +kernel

private def box35034_12_gram56_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram56_run8.bind (run row35034Orientation.signs 8 0xa962a952a28182715271954021303210329792a6a2969253a281a971))).map Grid.toRows)
private def box35034_12_gram56_run16 : Option (Grid 11) := box35034_12_gram56_run16Rows.map Grid.ofRows
private theorem box35034_12_gram56_run16_eq : (box35034_12_gram56_run8.bind (run row35034Orientation.signs 8 0xa962a952a28182715271954021303210329792a6a2969253a281a971)) = box35034_12_gram56_run16 := by decide +kernel

private def box35034_12_gram56_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram56_run16.bind (run row35034Orientation.signs 6 0xa962a952a281827152719540))).map Grid.toRows)
private def box35034_12_gram56_run24 : Option (Grid 11) := box35034_12_gram56_run24Rows.map Grid.ofRows
private theorem box35034_12_gram56_run24_eq : (box35034_12_gram56_run16.bind (run row35034Orientation.signs 6 0xa962a952a281827152719540)) = box35034_12_gram56_run24 := by decide +kernel

private theorem box35034_12_gram56_run : box35034_12_gram54_right.bind (run row35034Orientation.signs 30 0xa962a952a28182715271954021303210329792a6a2969253a281a9718271527121809740a78595738573827391738173807391434371327170313210) = box35034_12_gram56_run24 :=
  run_from_eq row35034Orientation.signs 8 22 0xa962a952a28182715271954021303210329792a6a2969253a281a9718271527121809740a78595738573827391738173807391434371327170313210 box35034_12_gram56_run0_eq (run_from_eq row35034Orientation.signs 8 14 0xa962a952a28182715271954021303210329792a6a2969253a281a9718271527121809740a785957385738273 box35034_12_gram56_run8_eq (run_from_eq row35034Orientation.signs 8 6 0xa962a952a28182715271954021303210329792a6a2969253a281a971 box35034_12_gram56_run16_eq (box35034_12_gram56_run24_eq)))

def box35034_12_gram56 : Tree 11 := .close 30 0xa962a952a28182715271954021303210329792a6a2969253a281a9718271527121809740a78595738573827391738173807391434371327170313210
private theorem box35034_12_gram56_checked : box35034_12_gram56.checkToFrom row35034Orientation.signs (fun _ => false) box35034_12_gram54_right = true :=
  Tree.checkToFrom_close_eq box35034_12_gram56_run (by decide +kernel)

def box35034_12_gram54 : Tree 11 := .split 24 0x2180827332102180a1758273a7813210a175a78585735341403121804371437582738173807354715371827132717031 3 7 (87961694398547) box35034_12_gram55 box35034_12_gram56
private theorem box35034_12_gram54_checked : box35034_12_gram54.checkToFrom row35034Orientation.signs (fun _ => false) box35034_12_gram53_left = true :=
  Tree.checkToFrom_split_eq box35034_12_gram54_run box35034_12_gram54_left_eq box35034_12_gram54_right_eq box35034_12_gram55_checked box35034_12_gram56_checked

private def box35034_12_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram53_right.bind (run row35034Orientation.signs 8 0xa572a752a2818271a721213052a832a7a3873287a29682a5a983a753a352a15282712180a296a983a35282712180a296a983a3528271a29692532180a9409540a475a084a7818271a45150212180a475a175a781827121809840a087a785a175857384715341504140313270a78585738273817380735471537143717031))).map Grid.toRows)
private def box35034_12_gram57_run0 : Option (Grid 11) := box35034_12_gram57_run0Rows.map Grid.ofRows
private theorem box35034_12_gram57_run0_eq : (box35034_12_gram53_right.bind (run row35034Orientation.signs 8 0xa572a752a2818271a721213052a832a7a3873287a29682a5a983a753a352a15282712180a296a983a35282712180a296a983a3528271a29692532180a9409540a475a084a7818271a45150212180a475a175a781827121809840a087a785a175857384715341504140313270a78585738273817380735471537143717031)) = box35034_12_gram57_run0 := by decide +kernel

private def box35034_12_gram57_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram57_run0.bind (run row35034Orientation.signs 8 0xa572a752a2818271a721213052a832a7a3873287a29682a5a983a753a352a15282712180a296a983a35282712180a296a983a3528271a29692532180a9409540a475a084a7818271a45150212180a475a175a781827121809840a087a785a175857384715341504140313270a785))).map Grid.toRows)
private def box35034_12_gram57_run8 : Option (Grid 11) := box35034_12_gram57_run8Rows.map Grid.ofRows
private theorem box35034_12_gram57_run8_eq : (box35034_12_gram57_run0.bind (run row35034Orientation.signs 8 0xa572a752a2818271a721213052a832a7a3873287a29682a5a983a753a352a15282712180a296a983a35282712180a296a983a3528271a29692532180a9409540a475a084a7818271a45150212180a475a175a781827121809840a087a785a175857384715341504140313270a785)) = box35034_12_gram57_run8 := by decide +kernel

private def box35034_12_gram57_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram57_run8.bind (run row35034Orientation.signs 8 0xa572a752a2818271a721213052a832a7a3873287a29682a5a983a753a352a15282712180a296a983a35282712180a296a983a3528271a29692532180a9409540a475a084a7818271a45150212180a475a175a781827121809840a087a785))).map Grid.toRows)
private def box35034_12_gram57_run16 : Option (Grid 11) := box35034_12_gram57_run16Rows.map Grid.ofRows
private theorem box35034_12_gram57_run16_eq : (box35034_12_gram57_run8.bind (run row35034Orientation.signs 8 0xa572a752a2818271a721213052a832a7a3873287a29682a5a983a753a352a15282712180a296a983a35282712180a296a983a3528271a29692532180a9409540a475a084a7818271a45150212180a475a175a781827121809840a087a785)) = box35034_12_gram57_run16 := by decide +kernel

private def box35034_12_gram57_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram57_run16.bind (run row35034Orientation.signs 8 0xa572a752a2818271a721213052a832a7a3873287a29682a5a983a753a352a15282712180a296a983a35282712180a296a983a3528271a29692532180a9409540a475a084a7818271a45150212180))).map Grid.toRows)
private def box35034_12_gram57_run24 : Option (Grid 11) := box35034_12_gram57_run24Rows.map Grid.ofRows
private theorem box35034_12_gram57_run24_eq : (box35034_12_gram57_run16.bind (run row35034Orientation.signs 8 0xa572a752a2818271a721213052a832a7a3873287a29682a5a983a753a352a15282712180a296a983a35282712180a296a983a3528271a29692532180a9409540a475a084a7818271a45150212180)) = box35034_12_gram57_run24 := by decide +kernel

private def box35034_12_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram57_run24.bind (run row35034Orientation.signs 8 0xa572a752a2818271a721213052a832a7a3873287a29682a5a983a753a352a15282712180a296a983a35282712180a296a983a3528271a29692532180a940))).map Grid.toRows)
private def box35034_12_gram57_run32 : Option (Grid 11) := box35034_12_gram57_run32Rows.map Grid.ofRows
private theorem box35034_12_gram57_run32_eq : (box35034_12_gram57_run24.bind (run row35034Orientation.signs 8 0xa572a752a2818271a721213052a832a7a3873287a29682a5a983a753a352a15282712180a296a983a35282712180a296a983a3528271a29692532180a940)) = box35034_12_gram57_run32 := by decide +kernel

private def box35034_12_gram57_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram57_run32.bind (run row35034Orientation.signs 8 0xa572a752a2818271a721213052a832a7a3873287a29682a5a983a753a352a15282712180a296a983a35282712180))).map Grid.toRows)
private def box35034_12_gram57_run40 : Option (Grid 11) := box35034_12_gram57_run40Rows.map Grid.ofRows
private theorem box35034_12_gram57_run40_eq : (box35034_12_gram57_run32.bind (run row35034Orientation.signs 8 0xa572a752a2818271a721213052a832a7a3873287a29682a5a983a753a352a15282712180a296a983a35282712180)) = box35034_12_gram57_run40 := by decide +kernel

private def box35034_12_gram57_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram57_run40.bind (run row35034Orientation.signs 8 0xa572a752a2818271a721213052a832a7a3873287a29682a5a983a753a352))).map Grid.toRows)
private def box35034_12_gram57_run48 : Option (Grid 11) := box35034_12_gram57_run48Rows.map Grid.ofRows
private theorem box35034_12_gram57_run48_eq : (box35034_12_gram57_run40.bind (run row35034Orientation.signs 8 0xa572a752a2818271a721213052a832a7a3873287a29682a5a983a753a352)) = box35034_12_gram57_run48 := by decide +kernel

private def box35034_12_gram57_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram57_run48.bind (run row35034Orientation.signs 7 0xa572a752a2818271a721213052a8))).map Grid.toRows)
private def box35034_12_gram57_run56 : Option (Grid 11) := box35034_12_gram57_run56Rows.map Grid.ofRows
private theorem box35034_12_gram57_run56_eq : (box35034_12_gram57_run48.bind (run row35034Orientation.signs 7 0xa572a752a2818271a721213052a8)) = box35034_12_gram57_run56 := by decide +kernel

private theorem box35034_12_gram57_run : box35034_12_gram53_right.bind (run row35034Orientation.signs 63 0xa572a752a2818271a721213052a832a7a3873287a29682a5a983a753a352a15282712180a296a983a35282712180a296a983a3528271a29692532180a9409540a475a084a7818271a45150212180a475a175a781827121809840a087a785a175857384715341504140313270a78585738273817380735471537143717031) = box35034_12_gram57_run56 :=
  run_from_eq row35034Orientation.signs 8 55 0xa572a752a2818271a721213052a832a7a3873287a29682a5a983a753a352a15282712180a296a983a35282712180a296a983a3528271a29692532180a9409540a475a084a7818271a45150212180a475a175a781827121809840a087a785a175857384715341504140313270a78585738273817380735471537143717031 box35034_12_gram57_run0_eq (run_from_eq row35034Orientation.signs 8 47 0xa572a752a2818271a721213052a832a7a3873287a29682a5a983a753a352a15282712180a296a983a35282712180a296a983a3528271a29692532180a9409540a475a084a7818271a45150212180a475a175a781827121809840a087a785a175857384715341504140313270a785 box35034_12_gram57_run8_eq (run_from_eq row35034Orientation.signs 8 39 0xa572a752a2818271a721213052a832a7a3873287a29682a5a983a753a352a15282712180a296a983a35282712180a296a983a3528271a29692532180a9409540a475a084a7818271a45150212180a475a175a781827121809840a087a785 box35034_12_gram57_run16_eq (run_from_eq row35034Orientation.signs 8 31 0xa572a752a2818271a721213052a832a7a3873287a29682a5a983a753a352a15282712180a296a983a35282712180a296a983a3528271a29692532180a9409540a475a084a7818271a45150212180 box35034_12_gram57_run24_eq (run_from_eq row35034Orientation.signs 8 23 0xa572a752a2818271a721213052a832a7a3873287a29682a5a983a753a352a15282712180a296a983a35282712180a296a983a3528271a29692532180a940 box35034_12_gram57_run32_eq (run_from_eq row35034Orientation.signs 8 15 0xa572a752a2818271a721213052a832a7a3873287a29682a5a983a753a352a15282712180a296a983a35282712180 box35034_12_gram57_run40_eq (run_from_eq row35034Orientation.signs 8 7 0xa572a752a2818271a721213052a832a7a3873287a29682a5a983a753a352 box35034_12_gram57_run48_eq (box35034_12_gram57_run56_eq)))))))

def box35034_12_gram57 : Tree 11 := .close 63 0xa572a752a2818271a721213052a832a7a3873287a29682a5a983a753a352a15282712180a296a983a35282712180a296a983a3528271a29692532180a9409540a475a084a7818271a45150212180a475a175a781827121809840a087a785a175857384715341504140313270a78585738273817380735471537143717031
private theorem box35034_12_gram57_checked : box35034_12_gram57.checkToFrom row35034Orientation.signs (fun _ => false) box35034_12_gram53_right = true :=
  Tree.checkToFrom_close_eq box35034_12_gram57_run (by decide +kernel)

def box35034_12_gram53 : Tree 11 := .split 0 0x0 1 7 (-87961694398549) box35034_12_gram54 box35034_12_gram57
private theorem box35034_12_gram53_checked : box35034_12_gram53.checkToFrom row35034Orientation.signs (fun _ => false) box35034_12_gram49_right = true :=
  Tree.checkToFrom_split_eq box35034_12_gram53_run box35034_12_gram53_left_eq box35034_12_gram53_right_eq box35034_12_gram54_checked box35034_12_gram57_checked

def box35034_12_gram49 : Tree 11 := .split 3 0x9540a7815471 3 7 (75534551577465) box35034_12_gram50 box35034_12_gram53
private theorem box35034_12_gram49_checked : box35034_12_gram49.checkToFrom row35034Orientation.signs (fun _ => false) box35034_12_gram48_left = true :=
  Tree.checkToFrom_split_eq box35034_12_gram49_run box35034_12_gram49_left_eq box35034_12_gram49_right_eq box35034_12_gram50_checked box35034_12_gram53_checked

private def box35034_12_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram48_right.bind (run row35034Orientation.signs 1 0x5471))).map Grid.toRows)
private def box35034_12_gram58_run0 : Option (Grid 11) := box35034_12_gram58_run0Rows.map Grid.ofRows
private theorem box35034_12_gram58_run0_eq : (box35034_12_gram48_right.bind (run row35034Orientation.signs 1 0x5471)) = box35034_12_gram58_run0 := by decide +kernel

private theorem box35034_12_gram58_run : box35034_12_gram48_right.bind (run row35034Orientation.signs 1 0x5471) = box35034_12_gram58_run0 :=
  box35034_12_gram58_run0_eq

private def box35034_12_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_12_gram58_run0 0 0 3 7 (75534551577465) false).map Grid.toRows)
private def box35034_12_gram58_left : Option (Grid 11) := box35034_12_gram58_leftRows.map Grid.ofRows
private theorem box35034_12_gram58_left_eq : splitChild? row35034Orientation.signs box35034_12_gram58_run0 0 0 3 7 (75534551577465) false = box35034_12_gram58_left := by decide +kernel

private def box35034_12_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_12_gram58_run0 0 0 3 7 (75534551577465) true).map Grid.toRows)
private def box35034_12_gram58_right : Option (Grid 11) := box35034_12_gram58_rightRows.map Grid.ofRows
private theorem box35034_12_gram58_right_eq : splitChild? row35034Orientation.signs box35034_12_gram58_run0 0 0 3 7 (75534551577465) true = box35034_12_gram58_right := by decide +kernel

private def box35034_12_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram58_left.bind (run row35034Orientation.signs 8 0xa475a781a175a052a78585735341403143714375))).map Grid.toRows)
private def box35034_12_gram59_run0 : Option (Grid 11) := box35034_12_gram59_run0Rows.map Grid.ofRows
private theorem box35034_12_gram59_run0_eq : (box35034_12_gram58_left.bind (run row35034Orientation.signs 8 0xa475a781a175a052a78585735341403143714375)) = box35034_12_gram59_run0 := by decide +kernel

private def box35034_12_gram59_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram59_run0.bind (run row35034Orientation.signs 2 0xa475a781))).map Grid.toRows)
private def box35034_12_gram59_run8 : Option (Grid 11) := box35034_12_gram59_run8Rows.map Grid.ofRows
private theorem box35034_12_gram59_run8_eq : (box35034_12_gram59_run0.bind (run row35034Orientation.signs 2 0xa475a781)) = box35034_12_gram59_run8 := by decide +kernel

private theorem box35034_12_gram59_run : box35034_12_gram58_left.bind (run row35034Orientation.signs 10 0xa475a781a175a052a78585735341403143714375) = box35034_12_gram59_run8 :=
  run_from_eq row35034Orientation.signs 8 2 0xa475a781a175a052a78585735341403143714375 box35034_12_gram59_run0_eq (box35034_12_gram59_run8_eq)

private def box35034_12_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_12_gram59_run8 0 0 1 7 (-63107408756384) false).map Grid.toRows)
private def box35034_12_gram59_left : Option (Grid 11) := box35034_12_gram59_leftRows.map Grid.ofRows
private theorem box35034_12_gram59_left_eq : splitChild? row35034Orientation.signs box35034_12_gram59_run8 0 0 1 7 (-63107408756384) false = box35034_12_gram59_left := by decide +kernel

private def box35034_12_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_12_gram59_run8 0 0 1 7 (-63107408756384) true).map Grid.toRows)
private def box35034_12_gram59_right : Option (Grid 11) := box35034_12_gram59_rightRows.map Grid.ofRows
private theorem box35034_12_gram59_right_eq : splitChild? row35034Orientation.signs box35034_12_gram59_run8 0 0 1 7 (-63107408756384) true = box35034_12_gram59_right := by decide +kernel

private def box35034_12_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram59_left.bind (run row35034Orientation.signs 8 0x92a6a9839253a3529840a296a2858573827352739253534140313270a9409540a475a08480735471437150717031))).map Grid.toRows)
private def box35034_12_gram60_run0 : Option (Grid 11) := box35034_12_gram60_run0Rows.map Grid.ofRows
private theorem box35034_12_gram60_run0_eq : (box35034_12_gram59_left.bind (run row35034Orientation.signs 8 0x92a6a9839253a3529840a296a2858573827352739253534140313270a9409540a475a08480735471437150717031)) = box35034_12_gram60_run0 := by decide +kernel

private def box35034_12_gram60_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram60_run0.bind (run row35034Orientation.signs 8 0x92a6a9839253a3529840a296a2858573827352739253534140313270a940))).map Grid.toRows)
private def box35034_12_gram60_run8 : Option (Grid 11) := box35034_12_gram60_run8Rows.map Grid.ofRows
private theorem box35034_12_gram60_run8_eq : (box35034_12_gram60_run0.bind (run row35034Orientation.signs 8 0x92a6a9839253a3529840a296a2858573827352739253534140313270a940)) = box35034_12_gram60_run8 := by decide +kernel

private def box35034_12_gram60_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram60_run8.bind (run row35034Orientation.signs 7 0x92a6a9839253a3529840a296a285))).map Grid.toRows)
private def box35034_12_gram60_run16 : Option (Grid 11) := box35034_12_gram60_run16Rows.map Grid.ofRows
private theorem box35034_12_gram60_run16_eq : (box35034_12_gram60_run8.bind (run row35034Orientation.signs 7 0x92a6a9839253a3529840a296a285)) = box35034_12_gram60_run16 := by decide +kernel

private theorem box35034_12_gram60_run : box35034_12_gram59_left.bind (run row35034Orientation.signs 23 0x92a6a9839253a3529840a296a2858573827352739253534140313270a9409540a475a08480735471437150717031) = box35034_12_gram60_run16 :=
  run_from_eq row35034Orientation.signs 8 15 0x92a6a9839253a3529840a296a2858573827352739253534140313270a9409540a475a08480735471437150717031 box35034_12_gram60_run0_eq (run_from_eq row35034Orientation.signs 8 7 0x92a6a9839253a3529840a296a2858573827352739253534140313270a940 box35034_12_gram60_run8_eq (box35034_12_gram60_run16_eq))

def box35034_12_gram60 : Tree 11 := .close 23 0x92a6a9839253a3529840a296a2858573827352739253534140313270a9409540a475a08480735471437150717031
private theorem box35034_12_gram60_checked : box35034_12_gram60.checkToFrom row35034Orientation.signs (fun _ => false) box35034_12_gram59_left = true :=
  Tree.checkToFrom_close_eq box35034_12_gram60_run (by decide +kernel)

private def box35034_12_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram59_right.bind (run row35034Orientation.signs 8 0x92a6a983a28382739253a35232509840a296527392535341504140313270a9409540a08480735471437150717031))).map Grid.toRows)
private def box35034_12_gram61_run0 : Option (Grid 11) := box35034_12_gram61_run0Rows.map Grid.ofRows
private theorem box35034_12_gram61_run0_eq : (box35034_12_gram59_right.bind (run row35034Orientation.signs 8 0x92a6a983a28382739253a35232509840a296527392535341504140313270a9409540a08480735471437150717031)) = box35034_12_gram61_run0 := by decide +kernel

private def box35034_12_gram61_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram61_run0.bind (run row35034Orientation.signs 8 0x92a6a983a28382739253a35232509840a296527392535341504140313270))).map Grid.toRows)
private def box35034_12_gram61_run8 : Option (Grid 11) := box35034_12_gram61_run8Rows.map Grid.ofRows
private theorem box35034_12_gram61_run8_eq : (box35034_12_gram61_run0.bind (run row35034Orientation.signs 8 0x92a6a983a28382739253a35232509840a296527392535341504140313270)) = box35034_12_gram61_run8 := by decide +kernel

private def box35034_12_gram61_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram61_run8.bind (run row35034Orientation.signs 7 0x92a6a983a28382739253a3523250))).map Grid.toRows)
private def box35034_12_gram61_run16 : Option (Grid 11) := box35034_12_gram61_run16Rows.map Grid.ofRows
private theorem box35034_12_gram61_run16_eq : (box35034_12_gram61_run8.bind (run row35034Orientation.signs 7 0x92a6a983a28382739253a3523250)) = box35034_12_gram61_run16 := by decide +kernel

private theorem box35034_12_gram61_run : box35034_12_gram59_right.bind (run row35034Orientation.signs 23 0x92a6a983a28382739253a35232509840a296527392535341504140313270a9409540a08480735471437150717031) = box35034_12_gram61_run16 :=
  run_from_eq row35034Orientation.signs 8 15 0x92a6a983a28382739253a35232509840a296527392535341504140313270a9409540a08480735471437150717031 box35034_12_gram61_run0_eq (run_from_eq row35034Orientation.signs 8 7 0x92a6a983a28382739253a35232509840a296527392535341504140313270 box35034_12_gram61_run8_eq (box35034_12_gram61_run16_eq))

def box35034_12_gram61 : Tree 11 := .close 23 0x92a6a983a28382739253a35232509840a296527392535341504140313270a9409540a08480735471437150717031
private theorem box35034_12_gram61_checked : box35034_12_gram61.checkToFrom row35034Orientation.signs (fun _ => false) box35034_12_gram59_right = true :=
  Tree.checkToFrom_close_eq box35034_12_gram61_run (by decide +kernel)

def box35034_12_gram59 : Tree 11 := .split 10 0xa475a781a175a052a78585735341403143714375 1 7 (-63107408756384) box35034_12_gram60 box35034_12_gram61
private theorem box35034_12_gram59_checked : box35034_12_gram59.checkToFrom row35034Orientation.signs (fun _ => false) box35034_12_gram58_left = true :=
  Tree.checkToFrom_split_eq box35034_12_gram59_run box35034_12_gram59_left_eq box35034_12_gram59_right_eq box35034_12_gram60_checked box35034_12_gram61_checked

private def box35034_12_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram58_right.bind (run row35034Orientation.signs 8 0xa475a785857353414031437143758173a7535371))).map Grid.toRows)
private def box35034_12_gram62_run0 : Option (Grid 11) := box35034_12_gram62_run0Rows.map Grid.ofRows
private theorem box35034_12_gram62_run0_eq : (box35034_12_gram58_right.bind (run row35034Orientation.signs 8 0xa475a785857353414031437143758173a7535371)) = box35034_12_gram62_run0 := by decide +kernel

private def box35034_12_gram62_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram62_run0.bind (run row35034Orientation.signs 2 0xa475a785))).map Grid.toRows)
private def box35034_12_gram62_run8 : Option (Grid 11) := box35034_12_gram62_run8Rows.map Grid.ofRows
private theorem box35034_12_gram62_run8_eq : (box35034_12_gram62_run0.bind (run row35034Orientation.signs 2 0xa475a785)) = box35034_12_gram62_run8 := by decide +kernel

private theorem box35034_12_gram62_run : box35034_12_gram58_right.bind (run row35034Orientation.signs 10 0xa475a785857353414031437143758173a7535371) = box35034_12_gram62_run8 :=
  run_from_eq row35034Orientation.signs 8 2 0xa475a785857353414031437143758173a7535371 box35034_12_gram62_run0_eq (box35034_12_gram62_run8_eq)

private def box35034_12_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_12_gram62_run8 0 0 1 7 (-63107408756384) false).map Grid.toRows)
private def box35034_12_gram62_left : Option (Grid 11) := box35034_12_gram62_leftRows.map Grid.ofRows
private theorem box35034_12_gram62_left_eq : splitChild? row35034Orientation.signs box35034_12_gram62_run8 0 0 1 7 (-63107408756384) false = box35034_12_gram62_left := by decide +kernel

private def box35034_12_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_12_gram62_run8 0 0 1 7 (-63107408756384) true).map Grid.toRows)
private def box35034_12_gram62_right : Option (Grid 11) := box35034_12_gram62_rightRows.map Grid.ofRows
private theorem box35034_12_gram62_right_eq : splitChild? row35034Orientation.signs box35034_12_gram62_run8 0 0 1 7 (-63107408756384) true = box35034_12_gram62_right := by decide +kernel

private def box35034_12_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram62_left.bind (run row35034Orientation.signs 8 0x32a832a7a387a296a983a753a352a296925382712180a94098409540a785a475a08485738273534140313270a087a785a47581738073857154714371827150717031))).map Grid.toRows)
private def box35034_12_gram63_run0 : Option (Grid 11) := box35034_12_gram63_run0Rows.map Grid.ofRows
private theorem box35034_12_gram63_run0_eq : (box35034_12_gram62_left.bind (run row35034Orientation.signs 8 0x32a832a7a387a296a983a753a352a296925382712180a94098409540a785a475a08485738273534140313270a087a785a47581738073857154714371827150717031)) = box35034_12_gram63_run0 := by decide +kernel

private def box35034_12_gram63_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram63_run0.bind (run row35034Orientation.signs 8 0x32a832a7a387a296a983a753a352a296925382712180a94098409540a785a475a08485738273534140313270a087a785a475))).map Grid.toRows)
private def box35034_12_gram63_run8 : Option (Grid 11) := box35034_12_gram63_run8Rows.map Grid.ofRows
private theorem box35034_12_gram63_run8_eq : (box35034_12_gram63_run0.bind (run row35034Orientation.signs 8 0x32a832a7a387a296a983a753a352a296925382712180a94098409540a785a475a08485738273534140313270a087a785a475)) = box35034_12_gram63_run8 := by decide +kernel

private def box35034_12_gram63_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram63_run8.bind (run row35034Orientation.signs 8 0x32a832a7a387a296a983a753a352a296925382712180a94098409540a785a475a084))).map Grid.toRows)
private def box35034_12_gram63_run16 : Option (Grid 11) := box35034_12_gram63_run16Rows.map Grid.ofRows
private theorem box35034_12_gram63_run16_eq : (box35034_12_gram63_run8.bind (run row35034Orientation.signs 8 0x32a832a7a387a296a983a753a352a296925382712180a94098409540a785a475a084)) = box35034_12_gram63_run16 := by decide +kernel

private def box35034_12_gram63_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram63_run16.bind (run row35034Orientation.signs 8 0x32a832a7a387a296a983a753a352a2969253))).map Grid.toRows)
private def box35034_12_gram63_run24 : Option (Grid 11) := box35034_12_gram63_run24Rows.map Grid.ofRows
private theorem box35034_12_gram63_run24_eq : (box35034_12_gram63_run16.bind (run row35034Orientation.signs 8 0x32a832a7a387a296a983a753a352a2969253)) = box35034_12_gram63_run24 := by decide +kernel

private def box35034_12_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram63_run24.bind (run row35034Orientation.signs 1 0x32a8))).map Grid.toRows)
private def box35034_12_gram63_run32 : Option (Grid 11) := box35034_12_gram63_run32Rows.map Grid.ofRows
private theorem box35034_12_gram63_run32_eq : (box35034_12_gram63_run24.bind (run row35034Orientation.signs 1 0x32a8)) = box35034_12_gram63_run32 := by decide +kernel

private theorem box35034_12_gram63_run : box35034_12_gram62_left.bind (run row35034Orientation.signs 33 0x32a832a7a387a296a983a753a352a296925382712180a94098409540a785a475a08485738273534140313270a087a785a47581738073857154714371827150717031) = box35034_12_gram63_run32 :=
  run_from_eq row35034Orientation.signs 8 25 0x32a832a7a387a296a983a753a352a296925382712180a94098409540a785a475a08485738273534140313270a087a785a47581738073857154714371827150717031 box35034_12_gram63_run0_eq (run_from_eq row35034Orientation.signs 8 17 0x32a832a7a387a296a983a753a352a296925382712180a94098409540a785a475a08485738273534140313270a087a785a475 box35034_12_gram63_run8_eq (run_from_eq row35034Orientation.signs 8 9 0x32a832a7a387a296a983a753a352a296925382712180a94098409540a785a475a084 box35034_12_gram63_run16_eq (run_from_eq row35034Orientation.signs 8 1 0x32a832a7a387a296a983a753a352a2969253 box35034_12_gram63_run24_eq (box35034_12_gram63_run32_eq))))

def box35034_12_gram63 : Tree 11 := .close 33 0x32a832a7a387a296a983a753a352a296925382712180a94098409540a785a475a08485738273534140313270a087a785a47581738073857154714371827150717031
private theorem box35034_12_gram63_checked : box35034_12_gram63.checkToFrom row35034Orientation.signs (fun _ => false) box35034_12_gram62_left = true :=
  Tree.checkToFrom_close_eq box35034_12_gram63_run (by decide +kernel)

private def box35034_12_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram62_right.bind (run row35034Orientation.signs 8 0x52a8a296a983a3529840a2968273925385718271534140313270a9409540a087a785a475a0848173807385715471437150717031))).map Grid.toRows)
private def box35034_12_gram64_run0 : Option (Grid 11) := box35034_12_gram64_run0Rows.map Grid.ofRows
private theorem box35034_12_gram64_run0_eq : (box35034_12_gram62_right.bind (run row35034Orientation.signs 8 0x52a8a296a983a3529840a2968273925385718271534140313270a9409540a087a785a475a0848173807385715471437150717031)) = box35034_12_gram64_run0 := by decide +kernel

private def box35034_12_gram64_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram64_run0.bind (run row35034Orientation.signs 8 0x52a8a296a983a3529840a2968273925385718271534140313270a9409540a087a785a475))).map Grid.toRows)
private def box35034_12_gram64_run8 : Option (Grid 11) := box35034_12_gram64_run8Rows.map Grid.ofRows
private theorem box35034_12_gram64_run8_eq : (box35034_12_gram64_run0.bind (run row35034Orientation.signs 8 0x52a8a296a983a3529840a2968273925385718271534140313270a9409540a087a785a475)) = box35034_12_gram64_run8 := by decide +kernel

private def box35034_12_gram64_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram64_run8.bind (run row35034Orientation.signs 8 0x52a8a296a983a3529840a2968273925385718271))).map Grid.toRows)
private def box35034_12_gram64_run16 : Option (Grid 11) := box35034_12_gram64_run16Rows.map Grid.ofRows
private theorem box35034_12_gram64_run16_eq : (box35034_12_gram64_run8.bind (run row35034Orientation.signs 8 0x52a8a296a983a3529840a2968273925385718271)) = box35034_12_gram64_run16 := by decide +kernel

private def box35034_12_gram64_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram64_run16.bind (run row35034Orientation.signs 2 0x52a8a296))).map Grid.toRows)
private def box35034_12_gram64_run24 : Option (Grid 11) := box35034_12_gram64_run24Rows.map Grid.ofRows
private theorem box35034_12_gram64_run24_eq : (box35034_12_gram64_run16.bind (run row35034Orientation.signs 2 0x52a8a296)) = box35034_12_gram64_run24 := by decide +kernel

private theorem box35034_12_gram64_run : box35034_12_gram62_right.bind (run row35034Orientation.signs 26 0x52a8a296a983a3529840a2968273925385718271534140313270a9409540a087a785a475a0848173807385715471437150717031) = box35034_12_gram64_run24 :=
  run_from_eq row35034Orientation.signs 8 18 0x52a8a296a983a3529840a2968273925385718271534140313270a9409540a087a785a475a0848173807385715471437150717031 box35034_12_gram64_run0_eq (run_from_eq row35034Orientation.signs 8 10 0x52a8a296a983a3529840a2968273925385718271534140313270a9409540a087a785a475 box35034_12_gram64_run8_eq (run_from_eq row35034Orientation.signs 8 2 0x52a8a296a983a3529840a2968273925385718271 box35034_12_gram64_run16_eq (box35034_12_gram64_run24_eq)))

def box35034_12_gram64 : Tree 11 := .close 26 0x52a8a296a983a3529840a2968273925385718271534140313270a9409540a087a785a475a0848173807385715471437150717031
private theorem box35034_12_gram64_checked : box35034_12_gram64.checkToFrom row35034Orientation.signs (fun _ => false) box35034_12_gram62_right = true :=
  Tree.checkToFrom_close_eq box35034_12_gram64_run (by decide +kernel)

def box35034_12_gram62 : Tree 11 := .split 10 0xa475a785857353414031437143758173a7535371 1 7 (-63107408756384) box35034_12_gram63 box35034_12_gram64
private theorem box35034_12_gram62_checked : box35034_12_gram62.checkToFrom row35034Orientation.signs (fun _ => false) box35034_12_gram58_right = true :=
  Tree.checkToFrom_split_eq box35034_12_gram62_run box35034_12_gram62_left_eq box35034_12_gram62_right_eq box35034_12_gram63_checked box35034_12_gram64_checked

def box35034_12_gram58 : Tree 11 := .split 1 0x5471 3 7 (75534551577465) box35034_12_gram59 box35034_12_gram62
private theorem box35034_12_gram58_checked : box35034_12_gram58.checkToFrom row35034Orientation.signs (fun _ => false) box35034_12_gram48_right = true :=
  Tree.checkToFrom_split_eq box35034_12_gram58_run box35034_12_gram58_left_eq box35034_12_gram58_right_eq box35034_12_gram59_checked box35034_12_gram62_checked

def box35034_12_gram48 : Tree 11 := .split 0 0x0 1 7 (-75534551577466) box35034_12_gram49 box35034_12_gram58
private theorem box35034_12_gram48_checked : box35034_12_gram48.checkToFrom row35034Orientation.signs (fun _ => false) box35034_12_gram34_right = true :=
  Tree.checkToFrom_split_eq box35034_12_gram48_run box35034_12_gram48_left_eq box35034_12_gram48_right_eq box35034_12_gram49_checked box35034_12_gram58_checked

def box35034_12_gram34 : Tree 11 := .split 1 0x8541 3 7 (50680265935300) box35034_12_gram35 box35034_12_gram48
private theorem box35034_12_gram34_checked : box35034_12_gram34.checkToFrom row35034Orientation.signs (fun _ => false) box35034_12_gram33_left = true :=
  Tree.checkToFrom_split_eq box35034_12_gram34_run box35034_12_gram34_left_eq box35034_12_gram34_right_eq box35034_12_gram35_checked box35034_12_gram48_checked

private def box35034_12_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram33_right.bind (run row35034Orientation.signs 8 0xa4754375a1757154a785a781738185715471715454717154547171545471854171545471))).map Grid.toRows)
private def box35034_12_gram65_run0 : Option (Grid 11) := box35034_12_gram65_run0Rows.map Grid.ofRows
private theorem box35034_12_gram65_run0_eq : (box35034_12_gram33_right.bind (run row35034Orientation.signs 8 0xa4754375a1757154a785a781738185715471715454717154547171545471854171545471)) = box35034_12_gram65_run0 := by decide +kernel

private def box35034_12_gram65_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram65_run0.bind (run row35034Orientation.signs 8 0xa4754375a1757154a785a7817381857154717154))).map Grid.toRows)
private def box35034_12_gram65_run8 : Option (Grid 11) := box35034_12_gram65_run8Rows.map Grid.ofRows
private theorem box35034_12_gram65_run8_eq : (box35034_12_gram65_run0.bind (run row35034Orientation.signs 8 0xa4754375a1757154a785a7817381857154717154)) = box35034_12_gram65_run8 := by decide +kernel

private def box35034_12_gram65_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram65_run8.bind (run row35034Orientation.signs 2 0xa4754375))).map Grid.toRows)
private def box35034_12_gram65_run16 : Option (Grid 11) := box35034_12_gram65_run16Rows.map Grid.ofRows
private theorem box35034_12_gram65_run16_eq : (box35034_12_gram65_run8.bind (run row35034Orientation.signs 2 0xa4754375)) = box35034_12_gram65_run16 := by decide +kernel

private theorem box35034_12_gram65_run : box35034_12_gram33_right.bind (run row35034Orientation.signs 18 0xa4754375a1757154a785a781738185715471715454717154547171545471854171545471) = box35034_12_gram65_run16 :=
  run_from_eq row35034Orientation.signs 8 10 0xa4754375a1757154a785a781738185715471715454717154547171545471854171545471 box35034_12_gram65_run0_eq (run_from_eq row35034Orientation.signs 8 2 0xa4754375a1757154a785a7817381857154717154 box35034_12_gram65_run8_eq (box35034_12_gram65_run16_eq))

private def box35034_12_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_12_gram65_run16 0 0 3 7 (51347374521311) false).map Grid.toRows)
private def box35034_12_gram65_left : Option (Grid 11) := box35034_12_gram65_leftRows.map Grid.ofRows
private theorem box35034_12_gram65_left_eq : splitChild? row35034Orientation.signs box35034_12_gram65_run16 0 0 3 7 (51347374521311) false = box35034_12_gram65_left := by decide +kernel

private def box35034_12_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_12_gram65_run16 0 0 3 7 (51347374521311) true).map Grid.toRows)
private def box35034_12_gram65_right : Option (Grid 11) := box35034_12_gram65_rightRows.map Grid.ofRows
private theorem box35034_12_gram65_right_eq : splitChild? row35034Orientation.signs box35034_12_gram65_run16 0 0 3 7 (51347374521311) true = box35034_12_gram65_right := by decide +kernel

private def box35034_12_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram65_left.bind (run row35034Orientation.signs 8 0x52a8a29682735273925385718271a9509540213032105087a084217380739053847153715071a05170319540))).map Grid.toRows)
private def box35034_12_gram66_run0 : Option (Grid 11) := box35034_12_gram66_run0Rows.map Grid.ofRows
private theorem box35034_12_gram66_run0_eq : (box35034_12_gram65_left.bind (run row35034Orientation.signs 8 0x52a8a29682735273925385718271a9509540213032105087a084217380739053847153715071a05170319540)) = box35034_12_gram66_run0 := by decide +kernel

private def box35034_12_gram66_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram66_run0.bind (run row35034Orientation.signs 8 0x52a8a29682735273925385718271a9509540213032105087a0842173))).map Grid.toRows)
private def box35034_12_gram66_run8 : Option (Grid 11) := box35034_12_gram66_run8Rows.map Grid.ofRows
private theorem box35034_12_gram66_run8_eq : (box35034_12_gram66_run0.bind (run row35034Orientation.signs 8 0x52a8a29682735273925385718271a9509540213032105087a0842173)) = box35034_12_gram66_run8 := by decide +kernel

private def box35034_12_gram66_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram66_run8.bind (run row35034Orientation.signs 6 0x52a8a2968273527392538571))).map Grid.toRows)
private def box35034_12_gram66_run16 : Option (Grid 11) := box35034_12_gram66_run16Rows.map Grid.ofRows
private theorem box35034_12_gram66_run16_eq : (box35034_12_gram66_run8.bind (run row35034Orientation.signs 6 0x52a8a2968273527392538571)) = box35034_12_gram66_run16 := by decide +kernel

private theorem box35034_12_gram66_run : box35034_12_gram65_left.bind (run row35034Orientation.signs 22 0x52a8a29682735273925385718271a9509540213032105087a084217380739053847153715071a05170319540) = box35034_12_gram66_run16 :=
  run_from_eq row35034Orientation.signs 8 14 0x52a8a29682735273925385718271a9509540213032105087a084217380739053847153715071a05170319540 box35034_12_gram66_run0_eq (run_from_eq row35034Orientation.signs 8 6 0x52a8a29682735273925385718271a9509540213032105087a0842173 box35034_12_gram66_run8_eq (box35034_12_gram66_run16_eq))

def box35034_12_gram66 : Tree 11 := .close 22 0x52a8a29682735273925385718271a9509540213032105087a084217380739053847153715071a05170319540
private theorem box35034_12_gram66_checked : box35034_12_gram66.checkToFrom row35034Orientation.signs (fun _ => false) box35034_12_gram65_left = true :=
  Tree.checkToFrom_close_eq box35034_12_gram66_run (by decide +kernel)

private def box35034_12_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram65_right.bind (run row35034Orientation.signs 8 0x745242714231213052a832a8528732872187a29682a5a983a35282712130a29692533250a94098409540a475a0849053a781857150715341703140319540a785a475a37571548073a78185718471547143715071a0517031))).map Grid.toRows)
private def box35034_12_gram67_run0 : Option (Grid 11) := box35034_12_gram67_run0Rows.map Grid.ofRows
private theorem box35034_12_gram67_run0_eq : (box35034_12_gram65_right.bind (run row35034Orientation.signs 8 0x745242714231213052a832a8528732872187a29682a5a983a35282712130a29692533250a94098409540a475a0849053a781857150715341703140319540a785a475a37571548073a78185718471547143715071a0517031)) = box35034_12_gram67_run0 := by decide +kernel

private def box35034_12_gram67_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram67_run0.bind (run row35034Orientation.signs 8 0x745242714231213052a832a8528732872187a29682a5a983a35282712130a29692533250a94098409540a475a0849053a781857150715341703140319540a785a475a37571548073))).map Grid.toRows)
private def box35034_12_gram67_run8 : Option (Grid 11) := box35034_12_gram67_run8Rows.map Grid.ofRows
private theorem box35034_12_gram67_run8_eq : (box35034_12_gram67_run0.bind (run row35034Orientation.signs 8 0x745242714231213052a832a8528732872187a29682a5a983a35282712130a29692533250a94098409540a475a0849053a781857150715341703140319540a785a475a37571548073)) = box35034_12_gram67_run8 := by decide +kernel

private def box35034_12_gram67_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram67_run8.bind (run row35034Orientation.signs 8 0x745242714231213052a832a8528732872187a29682a5a983a35282712130a29692533250a94098409540a475a0849053a781857150715341))).map Grid.toRows)
private def box35034_12_gram67_run16 : Option (Grid 11) := box35034_12_gram67_run16Rows.map Grid.ofRows
private theorem box35034_12_gram67_run16_eq : (box35034_12_gram67_run8.bind (run row35034Orientation.signs 8 0x745242714231213052a832a8528732872187a29682a5a983a35282712130a29692533250a94098409540a475a0849053a781857150715341)) = box35034_12_gram67_run16 := by decide +kernel

private def box35034_12_gram67_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram67_run16.bind (run row35034Orientation.signs 8 0x745242714231213052a832a8528732872187a29682a5a983a35282712130a29692533250a9409840))).map Grid.toRows)
private def box35034_12_gram67_run24 : Option (Grid 11) := box35034_12_gram67_run24Rows.map Grid.ofRows
private theorem box35034_12_gram67_run24_eq : (box35034_12_gram67_run16.bind (run row35034Orientation.signs 8 0x745242714231213052a832a8528732872187a29682a5a983a35282712130a29692533250a9409840)) = box35034_12_gram67_run24 := by decide +kernel

private def box35034_12_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram67_run24.bind (run row35034Orientation.signs 8 0x745242714231213052a832a8528732872187a29682a5a983))).map Grid.toRows)
private def box35034_12_gram67_run32 : Option (Grid 11) := box35034_12_gram67_run32Rows.map Grid.ofRows
private theorem box35034_12_gram67_run32_eq : (box35034_12_gram67_run24.bind (run row35034Orientation.signs 8 0x745242714231213052a832a8528732872187a29682a5a983)) = box35034_12_gram67_run32 := by decide +kernel

private def box35034_12_gram67_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram67_run32.bind (run row35034Orientation.signs 4 0x7452427142312130))).map Grid.toRows)
private def box35034_12_gram67_run40 : Option (Grid 11) := box35034_12_gram67_run40Rows.map Grid.ofRows
private theorem box35034_12_gram67_run40_eq : (box35034_12_gram67_run32.bind (run row35034Orientation.signs 4 0x7452427142312130)) = box35034_12_gram67_run40 := by decide +kernel

private theorem box35034_12_gram67_run : box35034_12_gram65_right.bind (run row35034Orientation.signs 44 0x745242714231213052a832a8528732872187a29682a5a983a35282712130a29692533250a94098409540a475a0849053a781857150715341703140319540a785a475a37571548073a78185718471547143715071a0517031) = box35034_12_gram67_run40 :=
  run_from_eq row35034Orientation.signs 8 36 0x745242714231213052a832a8528732872187a29682a5a983a35282712130a29692533250a94098409540a475a0849053a781857150715341703140319540a785a475a37571548073a78185718471547143715071a0517031 box35034_12_gram67_run0_eq (run_from_eq row35034Orientation.signs 8 28 0x745242714231213052a832a8528732872187a29682a5a983a35282712130a29692533250a94098409540a475a0849053a781857150715341703140319540a785a475a37571548073 box35034_12_gram67_run8_eq (run_from_eq row35034Orientation.signs 8 20 0x745242714231213052a832a8528732872187a29682a5a983a35282712130a29692533250a94098409540a475a0849053a781857150715341 box35034_12_gram67_run16_eq (run_from_eq row35034Orientation.signs 8 12 0x745242714231213052a832a8528732872187a29682a5a983a35282712130a29692533250a9409840 box35034_12_gram67_run24_eq (run_from_eq row35034Orientation.signs 8 4 0x745242714231213052a832a8528732872187a29682a5a983 box35034_12_gram67_run32_eq (box35034_12_gram67_run40_eq)))))

def box35034_12_gram67 : Tree 11 := .close 44 0x745242714231213052a832a8528732872187a29682a5a983a35282712130a29692533250a94098409540a475a0849053a781857150715341703140319540a785a475a37571548073a78185718471547143715071a0517031
private theorem box35034_12_gram67_checked : box35034_12_gram67.checkToFrom row35034Orientation.signs (fun _ => false) box35034_12_gram65_right = true :=
  Tree.checkToFrom_close_eq box35034_12_gram67_run (by decide +kernel)

def box35034_12_gram65 : Tree 11 := .split 18 0xa4754375a1757154a785a781738185715471715454717154547171545471854171545471 3 7 (51347374521311) box35034_12_gram66 box35034_12_gram67
private theorem box35034_12_gram65_checked : box35034_12_gram65.checkToFrom row35034Orientation.signs (fun _ => false) box35034_12_gram33_right = true :=
  Tree.checkToFrom_split_eq box35034_12_gram65_run box35034_12_gram65_left_eq box35034_12_gram65_right_eq box35034_12_gram66_checked box35034_12_gram67_checked

def box35034_12_gram33 : Tree 11 := .split 0 0x0 1 7 (-50680265935301) box35034_12_gram34 box35034_12_gram65
private theorem box35034_12_gram33_checked : box35034_12_gram33.checkToFrom row35034Orientation.signs (fun _ => false) box35034_12_gram32_left = true :=
  Tree.checkToFrom_split_eq box35034_12_gram33_run box35034_12_gram33_left_eq box35034_12_gram33_right_eq box35034_12_gram34_checked box35034_12_gram65_checked

private def box35034_12_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram32_right.bind (run row35034Orientation.signs 1 0xa753))).map Grid.toRows)
private def box35034_12_gram68_run0 : Option (Grid 11) := box35034_12_gram68_run0Rows.map Grid.ofRows
private theorem box35034_12_gram68_run0_eq : (box35034_12_gram32_right.bind (run row35034Orientation.signs 1 0xa753)) = box35034_12_gram68_run0 := by decide +kernel

private theorem box35034_12_gram68_run : box35034_12_gram32_right.bind (run row35034Orientation.signs 1 0xa753) = box35034_12_gram68_run0 :=
  box35034_12_gram68_run0_eq

private def box35034_12_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_12_gram68_run0 0 0 1 7 (-50680265935301) false).map Grid.toRows)
private def box35034_12_gram68_left : Option (Grid 11) := box35034_12_gram68_leftRows.map Grid.ofRows
private theorem box35034_12_gram68_left_eq : splitChild? row35034Orientation.signs box35034_12_gram68_run0 0 0 1 7 (-50680265935301) false = box35034_12_gram68_left := by decide +kernel

private def box35034_12_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_12_gram68_run0 0 0 1 7 (-50680265935301) true).map Grid.toRows)
private def box35034_12_gram68_right : Option (Grid 11) := box35034_12_gram68_rightRows.map Grid.ofRows
private theorem box35034_12_gram68_right_eq : splitChild? row35034Orientation.signs box35034_12_gram68_run0 0 0 1 7 (-50680265935301) true = box35034_12_gram68_right := by decide +kernel

private def box35034_12_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram68_left.bind (run row35034Orientation.signs 1 0x8541))).map Grid.toRows)
private def box35034_12_gram69_run0 : Option (Grid 11) := box35034_12_gram69_run0Rows.map Grid.ofRows
private theorem box35034_12_gram69_run0_eq : (box35034_12_gram68_left.bind (run row35034Orientation.signs 1 0x8541)) = box35034_12_gram69_run0 := by decide +kernel

private theorem box35034_12_gram69_run : box35034_12_gram68_left.bind (run row35034Orientation.signs 1 0x8541) = box35034_12_gram69_run0 :=
  box35034_12_gram69_run0_eq

private def box35034_12_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_12_gram69_run0 0 0 3 7 (150097408503960) false).map Grid.toRows)
private def box35034_12_gram69_left : Option (Grid 11) := box35034_12_gram69_leftRows.map Grid.ofRows
private theorem box35034_12_gram69_left_eq : splitChild? row35034Orientation.signs box35034_12_gram69_run0 0 0 3 7 (150097408503960) false = box35034_12_gram69_left := by decide +kernel

private def box35034_12_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_12_gram69_run0 0 0 3 7 (150097408503960) true).map Grid.toRows)
private def box35034_12_gram69_right : Option (Grid 11) := box35034_12_gram69_rightRows.map Grid.ofRows
private theorem box35034_12_gram69_right_eq : splitChild? row35034Orientation.signs box35034_12_gram69_run0 0 0 3 7 (150097408503960) true = box35034_12_gram69_right := by decide +kernel

private theorem box35034_12_gram70_run : box35034_12_gram69_left.bind (run row35034Orientation.signs 0 0x0) = box35034_12_gram69_left :=
  run_from_zero row35034Orientation.signs 0 box35034_12_gram69_left

private def box35034_12_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_12_gram69_left 0 0 1 7 (-75534551577466) false).map Grid.toRows)
private def box35034_12_gram70_left : Option (Grid 11) := box35034_12_gram70_leftRows.map Grid.ofRows
private theorem box35034_12_gram70_left_eq : splitChild? row35034Orientation.signs box35034_12_gram69_left 0 0 1 7 (-75534551577466) false = box35034_12_gram70_left := by decide +kernel

private def box35034_12_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_12_gram69_left 0 0 1 7 (-75534551577466) true).map Grid.toRows)
private def box35034_12_gram70_right : Option (Grid 11) := box35034_12_gram70_rightRows.map Grid.ofRows
private theorem box35034_12_gram70_right_eq : splitChild? row35034Orientation.signs box35034_12_gram69_left 0 0 1 7 (-75534551577466) true = box35034_12_gram70_right := by decide +kernel

private def box35034_12_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram70_left.bind (run row35034Orientation.signs 8 0x3210a785703285215321984095402130321021303210827380732130321021305471827132717031))).map Grid.toRows)
private def box35034_12_gram71_run0 : Option (Grid 11) := box35034_12_gram71_run0Rows.map Grid.ofRows
private theorem box35034_12_gram71_run0_eq : (box35034_12_gram70_left.bind (run row35034Orientation.signs 8 0x3210a785703285215321984095402130321021303210827380732130321021305471827132717031)) = box35034_12_gram71_run0 := by decide +kernel

private def box35034_12_gram71_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram71_run0.bind (run row35034Orientation.signs 8 0x3210a7857032852153219840954021303210213032108273))).map Grid.toRows)
private def box35034_12_gram71_run8 : Option (Grid 11) := box35034_12_gram71_run8Rows.map Grid.ofRows
private theorem box35034_12_gram71_run8_eq : (box35034_12_gram71_run0.bind (run row35034Orientation.signs 8 0x3210a7857032852153219840954021303210213032108273)) = box35034_12_gram71_run8 := by decide +kernel

private def box35034_12_gram71_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram71_run8.bind (run row35034Orientation.signs 4 0x3210a78570328521))).map Grid.toRows)
private def box35034_12_gram71_run16 : Option (Grid 11) := box35034_12_gram71_run16Rows.map Grid.ofRows
private theorem box35034_12_gram71_run16_eq : (box35034_12_gram71_run8.bind (run row35034Orientation.signs 4 0x3210a78570328521)) = box35034_12_gram71_run16 := by decide +kernel

private theorem box35034_12_gram71_run : box35034_12_gram70_left.bind (run row35034Orientation.signs 20 0x3210a785703285215321984095402130321021303210827380732130321021305471827132717031) = box35034_12_gram71_run16 :=
  run_from_eq row35034Orientation.signs 8 12 0x3210a785703285215321984095402130321021303210827380732130321021305471827132717031 box35034_12_gram71_run0_eq (run_from_eq row35034Orientation.signs 8 4 0x3210a7857032852153219840954021303210213032108273 box35034_12_gram71_run8_eq (box35034_12_gram71_run16_eq))

private def box35034_12_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_12_gram71_run16 0 0 3 7 (125243122861795) false).map Grid.toRows)
private def box35034_12_gram71_left : Option (Grid 11) := box35034_12_gram71_leftRows.map Grid.ofRows
private theorem box35034_12_gram71_left_eq : splitChild? row35034Orientation.signs box35034_12_gram71_run16 0 0 3 7 (125243122861795) false = box35034_12_gram71_left := by decide +kernel

private def box35034_12_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_12_gram71_run16 0 0 3 7 (125243122861795) true).map Grid.toRows)
private def box35034_12_gram71_right : Option (Grid 11) := box35034_12_gram71_rightRows.map Grid.ofRows
private theorem box35034_12_gram71_right_eq : splitChild? row35034Orientation.signs box35034_12_gram71_run16 0 0 3 7 (125243122861795) true = box35034_12_gram71_right := by decide +kernel

private def box35034_12_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram71_left.bind (run row35034Orientation.signs 5 0x81329573827380737031))).map Grid.toRows)
private def box35034_12_gram72_run0 : Option (Grid 11) := box35034_12_gram72_run0Rows.map Grid.ofRows
private theorem box35034_12_gram72_run0_eq : (box35034_12_gram71_left.bind (run row35034Orientation.signs 5 0x81329573827380737031)) = box35034_12_gram72_run0 := by decide +kernel

private theorem box35034_12_gram72_run : box35034_12_gram71_left.bind (run row35034Orientation.signs 5 0x81329573827380737031) = box35034_12_gram72_run0 :=
  box35034_12_gram72_run0_eq

private def box35034_12_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_12_gram72_run0 0 0 1 7 (-87961694398549) false).map Grid.toRows)
private def box35034_12_gram72_left : Option (Grid 11) := box35034_12_gram72_leftRows.map Grid.ofRows
private theorem box35034_12_gram72_left_eq : splitChild? row35034Orientation.signs box35034_12_gram72_run0 0 0 1 7 (-87961694398549) false = box35034_12_gram72_left := by decide +kernel

private def box35034_12_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_12_gram72_run0 0 0 1 7 (-87961694398549) true).map Grid.toRows)
private def box35034_12_gram72_right : Option (Grid 11) := box35034_12_gram72_rightRows.map Grid.ofRows
private theorem box35034_12_gram72_right_eq : splitChild? row35034Orientation.signs box35034_12_gram72_run0 0 0 1 7 (-87961694398549) true = box35034_12_gram72_right := by decide +kernel

private def box35034_12_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram72_left.bind (run row35034Orientation.signs 8 0x95a2a962a952a281954092a652a6a296925365928132a281a9715271405153215021974095402130a785a175917492838273917392535043853281324081547143718271527132717031))).map Grid.toRows)
private def box35034_12_gram73_run0 : Option (Grid 11) := box35034_12_gram73_run0Rows.map Grid.ofRows
private theorem box35034_12_gram73_run0_eq : (box35034_12_gram72_left.bind (run row35034Orientation.signs 8 0x95a2a962a952a281954092a652a6a296925365928132a281a9715271405153215021974095402130a785a175917492838273917392535043853281324081547143718271527132717031)) = box35034_12_gram73_run0 := by decide +kernel

private def box35034_12_gram73_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram73_run0.bind (run row35034Orientation.signs 8 0x95a2a962a952a281954092a652a6a296925365928132a281a9715271405153215021974095402130a785a1759174928382739173925350438532))).map Grid.toRows)
private def box35034_12_gram73_run8 : Option (Grid 11) := box35034_12_gram73_run8Rows.map Grid.ofRows
private theorem box35034_12_gram73_run8_eq : (box35034_12_gram73_run0.bind (run row35034Orientation.signs 8 0x95a2a962a952a281954092a652a6a296925365928132a281a9715271405153215021974095402130a785a1759174928382739173925350438532)) = box35034_12_gram73_run8 := by decide +kernel

private def box35034_12_gram73_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram73_run8.bind (run row35034Orientation.signs 8 0x95a2a962a952a281954092a652a6a296925365928132a281a9715271405153215021974095402130a785))).map Grid.toRows)
private def box35034_12_gram73_run16 : Option (Grid 11) := box35034_12_gram73_run16Rows.map Grid.ofRows
private theorem box35034_12_gram73_run16_eq : (box35034_12_gram73_run8.bind (run row35034Orientation.signs 8 0x95a2a962a952a281954092a652a6a296925365928132a281a9715271405153215021974095402130a785)) = box35034_12_gram73_run16 := by decide +kernel

private def box35034_12_gram73_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram73_run16.bind (run row35034Orientation.signs 8 0x95a2a962a952a281954092a652a6a296925365928132a281a971))).map Grid.toRows)
private def box35034_12_gram73_run24 : Option (Grid 11) := box35034_12_gram73_run24Rows.map Grid.ofRows
private theorem box35034_12_gram73_run24_eq : (box35034_12_gram73_run16.bind (run row35034Orientation.signs 8 0x95a2a962a952a281954092a652a6a296925365928132a281a971)) = box35034_12_gram73_run24 := by decide +kernel

private def box35034_12_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram73_run24.bind (run row35034Orientation.signs 5 0x95a2a962a952a2819540))).map Grid.toRows)
private def box35034_12_gram73_run32 : Option (Grid 11) := box35034_12_gram73_run32Rows.map Grid.ofRows
private theorem box35034_12_gram73_run32_eq : (box35034_12_gram73_run24.bind (run row35034Orientation.signs 5 0x95a2a962a952a2819540)) = box35034_12_gram73_run32 := by decide +kernel

private theorem box35034_12_gram73_run : box35034_12_gram72_left.bind (run row35034Orientation.signs 37 0x95a2a962a952a281954092a652a6a296925365928132a281a9715271405153215021974095402130a785a175917492838273917392535043853281324081547143718271527132717031) = box35034_12_gram73_run32 :=
  run_from_eq row35034Orientation.signs 8 29 0x95a2a962a952a281954092a652a6a296925365928132a281a9715271405153215021974095402130a785a175917492838273917392535043853281324081547143718271527132717031 box35034_12_gram73_run0_eq (run_from_eq row35034Orientation.signs 8 21 0x95a2a962a952a281954092a652a6a296925365928132a281a9715271405153215021974095402130a785a1759174928382739173925350438532 box35034_12_gram73_run8_eq (run_from_eq row35034Orientation.signs 8 13 0x95a2a962a952a281954092a652a6a296925365928132a281a9715271405153215021974095402130a785 box35034_12_gram73_run16_eq (run_from_eq row35034Orientation.signs 8 5 0x95a2a962a952a281954092a652a6a296925365928132a281a971 box35034_12_gram73_run24_eq (box35034_12_gram73_run32_eq))))

def box35034_12_gram73 : Tree 11 := .close 37 0x95a2a962a952a281954092a652a6a296925365928132a281a9715271405153215021974095402130a785a175917492838273917392535043853281324081547143718271527132717031
private theorem box35034_12_gram73_checked : box35034_12_gram73.checkToFrom row35034Orientation.signs (fun _ => false) box35034_12_gram72_left = true :=
  Tree.checkToFrom_close_eq box35034_12_gram73_run (by decide +kernel)

private def box35034_12_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram72_right.bind (run row35034Orientation.signs 5 0xa1754051504354714371))).map Grid.toRows)
private def box35034_12_gram74_run0 : Option (Grid 11) := box35034_12_gram74_run0Rows.map Grid.ofRows
private theorem box35034_12_gram74_run0_eq : (box35034_12_gram72_right.bind (run row35034Orientation.signs 5 0xa1754051504354714371)) = box35034_12_gram74_run0 := by decide +kernel

private theorem box35034_12_gram74_run : box35034_12_gram72_right.bind (run row35034Orientation.signs 5 0xa1754051504354714371) = box35034_12_gram74_run0 :=
  box35034_12_gram74_run0_eq

private def box35034_12_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_12_gram74_run0 0 0 3 7 (112815980040712) false).map Grid.toRows)
private def box35034_12_gram74_left : Option (Grid 11) := box35034_12_gram74_leftRows.map Grid.ofRows
private theorem box35034_12_gram74_left_eq : splitChild? row35034Orientation.signs box35034_12_gram74_run0 0 0 3 7 (112815980040712) false = box35034_12_gram74_left := by decide +kernel

private def box35034_12_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_12_gram74_run0 0 0 3 7 (112815980040712) true).map Grid.toRows)
private def box35034_12_gram74_right : Option (Grid 11) := box35034_12_gram74_rightRows.map Grid.ofRows
private theorem box35034_12_gram74_right_eq : splitChild? row35034Orientation.signs box35034_12_gram74_run0 0 0 3 7 (112815980040712) true = box35034_12_gram74_right := by decide +kernel

private def box35034_12_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram74_left.bind (run row35034Orientation.signs 8 0xa296a983a962a352a2969253a281a971827152715341218098409740a785857382739173817380739143537143717031))).map Grid.toRows)
private def box35034_12_gram75_run0 : Option (Grid 11) := box35034_12_gram75_run0Rows.map Grid.ofRows
private theorem box35034_12_gram75_run0_eq : (box35034_12_gram74_left.bind (run row35034Orientation.signs 8 0xa296a983a962a352a2969253a281a971827152715341218098409740a785857382739173817380739143537143717031)) = box35034_12_gram75_run0 := by decide +kernel

private def box35034_12_gram75_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram75_run0.bind (run row35034Orientation.signs 8 0xa296a983a962a352a2969253a281a971827152715341218098409740a7858573))).map Grid.toRows)
private def box35034_12_gram75_run8 : Option (Grid 11) := box35034_12_gram75_run8Rows.map Grid.ofRows
private theorem box35034_12_gram75_run8_eq : (box35034_12_gram75_run0.bind (run row35034Orientation.signs 8 0xa296a983a962a352a2969253a281a971827152715341218098409740a7858573)) = box35034_12_gram75_run8 := by decide +kernel

private def box35034_12_gram75_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram75_run8.bind (run row35034Orientation.signs 8 0xa296a983a962a352a2969253a281a971))).map Grid.toRows)
private def box35034_12_gram75_run16 : Option (Grid 11) := box35034_12_gram75_run16Rows.map Grid.ofRows
private theorem box35034_12_gram75_run16_eq : (box35034_12_gram75_run8.bind (run row35034Orientation.signs 8 0xa296a983a962a352a2969253a281a971)) = box35034_12_gram75_run16 := by decide +kernel

private theorem box35034_12_gram75_run : box35034_12_gram74_left.bind (run row35034Orientation.signs 24 0xa296a983a962a352a2969253a281a971827152715341218098409740a785857382739173817380739143537143717031) = box35034_12_gram75_run16 :=
  run_from_eq row35034Orientation.signs 8 16 0xa296a983a962a352a2969253a281a971827152715341218098409740a785857382739173817380739143537143717031 box35034_12_gram75_run0_eq (run_from_eq row35034Orientation.signs 8 8 0xa296a983a962a352a2969253a281a971827152715341218098409740a7858573 box35034_12_gram75_run8_eq (box35034_12_gram75_run16_eq))

def box35034_12_gram75 : Tree 11 := .close 24 0xa296a983a962a352a2969253a281a971827152715341218098409740a785857382739173817380739143537143717031
private theorem box35034_12_gram75_checked : box35034_12_gram75.checkToFrom row35034Orientation.signs (fun _ => false) box35034_12_gram74_left = true :=
  Tree.checkToFrom_close_eq box35034_12_gram75_run (by decide +kernel)

private def box35034_12_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram74_right.bind (run row35034Orientation.signs 8 0x21a8a296a97592538132a97152715321974095402130a785a175957385738273a75332717031))).map Grid.toRows)
private def box35034_12_gram76_run0 : Option (Grid 11) := box35034_12_gram76_run0Rows.map Grid.ofRows
private theorem box35034_12_gram76_run0_eq : (box35034_12_gram74_right.bind (run row35034Orientation.signs 8 0x21a8a296a97592538132a97152715321974095402130a785a175957385738273a75332717031)) = box35034_12_gram76_run0 := by decide +kernel

private def box35034_12_gram76_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram76_run0.bind (run row35034Orientation.signs 8 0x21a8a296a97592538132a97152715321974095402130))).map Grid.toRows)
private def box35034_12_gram76_run8 : Option (Grid 11) := box35034_12_gram76_run8Rows.map Grid.ofRows
private theorem box35034_12_gram76_run8_eq : (box35034_12_gram76_run0.bind (run row35034Orientation.signs 8 0x21a8a296a97592538132a97152715321974095402130)) = box35034_12_gram76_run8 := by decide +kernel

private def box35034_12_gram76_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram76_run8.bind (run row35034Orientation.signs 3 0x21a8a296a975))).map Grid.toRows)
private def box35034_12_gram76_run16 : Option (Grid 11) := box35034_12_gram76_run16Rows.map Grid.ofRows
private theorem box35034_12_gram76_run16_eq : (box35034_12_gram76_run8.bind (run row35034Orientation.signs 3 0x21a8a296a975)) = box35034_12_gram76_run16 := by decide +kernel

private theorem box35034_12_gram76_run : box35034_12_gram74_right.bind (run row35034Orientation.signs 19 0x21a8a296a97592538132a97152715321974095402130a785a175957385738273a75332717031) = box35034_12_gram76_run16 :=
  run_from_eq row35034Orientation.signs 8 11 0x21a8a296a97592538132a97152715321974095402130a785a175957385738273a75332717031 box35034_12_gram76_run0_eq (run_from_eq row35034Orientation.signs 8 3 0x21a8a296a97592538132a97152715321974095402130 box35034_12_gram76_run8_eq (box35034_12_gram76_run16_eq))

def box35034_12_gram76 : Tree 11 := .close 19 0x21a8a296a97592538132a97152715321974095402130a785a175957385738273a75332717031
private theorem box35034_12_gram76_checked : box35034_12_gram76.checkToFrom row35034Orientation.signs (fun _ => false) box35034_12_gram74_right = true :=
  Tree.checkToFrom_close_eq box35034_12_gram76_run (by decide +kernel)

def box35034_12_gram74 : Tree 11 := .split 5 0xa1754051504354714371 3 7 (112815980040712) box35034_12_gram75 box35034_12_gram76
private theorem box35034_12_gram74_checked : box35034_12_gram74.checkToFrom row35034Orientation.signs (fun _ => false) box35034_12_gram72_right = true :=
  Tree.checkToFrom_split_eq box35034_12_gram74_run box35034_12_gram74_left_eq box35034_12_gram74_right_eq box35034_12_gram75_checked box35034_12_gram76_checked

def box35034_12_gram72 : Tree 11 := .split 5 0x81329573827380737031 1 7 (-87961694398549) box35034_12_gram73 box35034_12_gram74
private theorem box35034_12_gram72_checked : box35034_12_gram72.checkToFrom row35034Orientation.signs (fun _ => false) box35034_12_gram71_left = true :=
  Tree.checkToFrom_split_eq box35034_12_gram72_run box35034_12_gram72_left_eq box35034_12_gram72_right_eq box35034_12_gram73_checked box35034_12_gram74_checked

private def box35034_12_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram71_right.bind (run row35034Orientation.signs 8 0x21a8a296a975a175928395738273a75397533271))).map Grid.toRows)
private def box35034_12_gram77_run0 : Option (Grid 11) := box35034_12_gram77_run0Rows.map Grid.ofRows
private theorem box35034_12_gram77_run0_eq : (box35034_12_gram71_right.bind (run row35034Orientation.signs 8 0x21a8a296a975a175928395738273a75397533271)) = box35034_12_gram77_run0 := by decide +kernel

private def box35034_12_gram77_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram77_run0.bind (run row35034Orientation.signs 2 0x21a8a296))).map Grid.toRows)
private def box35034_12_gram77_run8 : Option (Grid 11) := box35034_12_gram77_run8Rows.map Grid.ofRows
private theorem box35034_12_gram77_run8_eq : (box35034_12_gram77_run0.bind (run row35034Orientation.signs 2 0x21a8a296)) = box35034_12_gram77_run8 := by decide +kernel

private theorem box35034_12_gram77_run : box35034_12_gram71_right.bind (run row35034Orientation.signs 10 0x21a8a296a975a175928395738273a75397533271) = box35034_12_gram77_run8 :=
  run_from_eq row35034Orientation.signs 8 2 0x21a8a296a975a175928395738273a75397533271 box35034_12_gram77_run0_eq (box35034_12_gram77_run8_eq)

def box35034_12_gram77 : Tree 11 := .close 10 0x21a8a296a975a175928395738273a75397533271
private theorem box35034_12_gram77_checked : box35034_12_gram77.checkToFrom row35034Orientation.signs (fun _ => false) box35034_12_gram71_right = true :=
  Tree.checkToFrom_close_eq box35034_12_gram77_run (by decide +kernel)

def box35034_12_gram71 : Tree 11 := .split 20 0x3210a785703285215321984095402130321021303210827380732130321021305471827132717031 3 7 (125243122861795) box35034_12_gram72 box35034_12_gram77
private theorem box35034_12_gram71_checked : box35034_12_gram71.checkToFrom row35034Orientation.signs (fun _ => false) box35034_12_gram70_left = true :=
  Tree.checkToFrom_split_eq box35034_12_gram71_run box35034_12_gram71_left_eq box35034_12_gram71_right_eq box35034_12_gram72_checked box35034_12_gram77_checked

private theorem box35034_12_gram78_run : box35034_12_gram70_right.bind (run row35034Orientation.signs 0 0x0) = box35034_12_gram70_right :=
  run_from_zero row35034Orientation.signs 0 box35034_12_gram70_right

private def box35034_12_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_12_gram70_right 0 0 3 7 (125243122861795) false).map Grid.toRows)
private def box35034_12_gram78_left : Option (Grid 11) := box35034_12_gram78_leftRows.map Grid.ofRows
private theorem box35034_12_gram78_left_eq : splitChild? row35034Orientation.signs box35034_12_gram70_right 0 0 3 7 (125243122861795) false = box35034_12_gram78_left := by decide +kernel

private def box35034_12_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_12_gram70_right 0 0 3 7 (125243122861795) true).map Grid.toRows)
private def box35034_12_gram78_right : Option (Grid 11) := box35034_12_gram78_rightRows.map Grid.ofRows
private theorem box35034_12_gram78_right_eq : splitChild? row35034Orientation.signs box35034_12_gram70_right 0 0 3 7 (125243122861795) true = box35034_12_gram78_right := by decide +kernel

private def box35034_12_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram78_left.bind (run row35034Orientation.signs 3 0x827380737031))).map Grid.toRows)
private def box35034_12_gram79_run0 : Option (Grid 11) := box35034_12_gram79_run0Rows.map Grid.ofRows
private theorem box35034_12_gram79_run0_eq : (box35034_12_gram78_left.bind (run row35034Orientation.signs 3 0x827380737031)) = box35034_12_gram79_run0 := by decide +kernel

private theorem box35034_12_gram79_run : box35034_12_gram78_left.bind (run row35034Orientation.signs 3 0x827380737031) = box35034_12_gram79_run0 :=
  box35034_12_gram79_run0_eq

private def box35034_12_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_12_gram79_run0 0 0 1 7 (-63107408756384) false).map Grid.toRows)
private def box35034_12_gram79_left : Option (Grid 11) := box35034_12_gram79_leftRows.map Grid.ofRows
private theorem box35034_12_gram79_left_eq : splitChild? row35034Orientation.signs box35034_12_gram79_run0 0 0 1 7 (-63107408756384) false = box35034_12_gram79_left := by decide +kernel

private def box35034_12_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_12_gram79_run0 0 0 1 7 (-63107408756384) true).map Grid.toRows)
private def box35034_12_gram79_right : Option (Grid 11) := box35034_12_gram79_rightRows.map Grid.ofRows
private theorem box35034_12_gram79_right_eq : splitChild? row35034Orientation.signs box35034_12_gram79_run0 0 0 1 7 (-63107408756384) true = box35034_12_gram79_right := by decide +kernel

private def box35034_12_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram79_left.bind (run row35034Orientation.signs 8 0xa4758271a785408185712180a0838173807354717031))).map Grid.toRows)
private def box35034_12_gram80_run0 : Option (Grid 11) := box35034_12_gram80_run0Rows.map Grid.ofRows
private theorem box35034_12_gram80_run0_eq : (box35034_12_gram79_left.bind (run row35034Orientation.signs 8 0xa4758271a785408185712180a0838173807354717031)) = box35034_12_gram80_run0 := by decide +kernel

private def box35034_12_gram80_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram80_run0.bind (run row35034Orientation.signs 3 0xa4758271a785))).map Grid.toRows)
private def box35034_12_gram80_run8 : Option (Grid 11) := box35034_12_gram80_run8Rows.map Grid.ofRows
private theorem box35034_12_gram80_run8_eq : (box35034_12_gram80_run0.bind (run row35034Orientation.signs 3 0xa4758271a785)) = box35034_12_gram80_run8 := by decide +kernel

private theorem box35034_12_gram80_run : box35034_12_gram79_left.bind (run row35034Orientation.signs 11 0xa4758271a785408185712180a0838173807354717031) = box35034_12_gram80_run8 :=
  run_from_eq row35034Orientation.signs 8 3 0xa4758271a785408185712180a0838173807354717031 box35034_12_gram80_run0_eq (box35034_12_gram80_run8_eq)

private def box35034_12_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_12_gram80_run8 0 0 3 7 (112815980040712) false).map Grid.toRows)
private def box35034_12_gram80_left : Option (Grid 11) := box35034_12_gram80_leftRows.map Grid.ofRows
private theorem box35034_12_gram80_left_eq : splitChild? row35034Orientation.signs box35034_12_gram80_run8 0 0 3 7 (112815980040712) false = box35034_12_gram80_left := by decide +kernel

private def box35034_12_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_12_gram80_run8 0 0 3 7 (112815980040712) true).map Grid.toRows)
private def box35034_12_gram80_right : Option (Grid 11) := box35034_12_gram80_rightRows.map Grid.ofRows
private theorem box35034_12_gram80_right_eq : splitChild? row35034Orientation.signs box35034_12_gram80_run8 0 0 3 7 (112815980040712) true = box35034_12_gram80_right := by decide +kernel

private def box35034_12_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram80_left.bind (run row35034Orientation.signs 8 0x21a8a296a983a352a15221809840a296925382715341403121803270a9409540a08495738173807343717031))).map Grid.toRows)
private def box35034_12_gram81_run0 : Option (Grid 11) := box35034_12_gram81_run0Rows.map Grid.ofRows
private theorem box35034_12_gram81_run0_eq : (box35034_12_gram80_left.bind (run row35034Orientation.signs 8 0x21a8a296a983a352a15221809840a296925382715341403121803270a9409540a08495738173807343717031)) = box35034_12_gram81_run0 := by decide +kernel

private def box35034_12_gram81_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram81_run0.bind (run row35034Orientation.signs 8 0x21a8a296a983a352a15221809840a296925382715341403121803270))).map Grid.toRows)
private def box35034_12_gram81_run8 : Option (Grid 11) := box35034_12_gram81_run8Rows.map Grid.ofRows
private theorem box35034_12_gram81_run8_eq : (box35034_12_gram81_run0.bind (run row35034Orientation.signs 8 0x21a8a296a983a352a15221809840a296925382715341403121803270)) = box35034_12_gram81_run8 := by decide +kernel

private def box35034_12_gram81_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram81_run8.bind (run row35034Orientation.signs 6 0x21a8a296a983a352a1522180))).map Grid.toRows)
private def box35034_12_gram81_run16 : Option (Grid 11) := box35034_12_gram81_run16Rows.map Grid.ofRows
private theorem box35034_12_gram81_run16_eq : (box35034_12_gram81_run8.bind (run row35034Orientation.signs 6 0x21a8a296a983a352a1522180)) = box35034_12_gram81_run16 := by decide +kernel

private theorem box35034_12_gram81_run : box35034_12_gram80_left.bind (run row35034Orientation.signs 22 0x21a8a296a983a352a15221809840a296925382715341403121803270a9409540a08495738173807343717031) = box35034_12_gram81_run16 :=
  run_from_eq row35034Orientation.signs 8 14 0x21a8a296a983a352a15221809840a296925382715341403121803270a9409540a08495738173807343717031 box35034_12_gram81_run0_eq (run_from_eq row35034Orientation.signs 8 6 0x21a8a296a983a352a15221809840a296925382715341403121803270 box35034_12_gram81_run8_eq (box35034_12_gram81_run16_eq))

def box35034_12_gram81 : Tree 11 := .close 22 0x21a8a296a983a352a15221809840a296925382715341403121803270a9409540a08495738173807343717031
private theorem box35034_12_gram81_checked : box35034_12_gram81.checkToFrom row35034Orientation.signs (fun _ => false) box35034_12_gram80_left = true :=
  Tree.checkToFrom_close_eq box35034_12_gram81_run (by decide +kernel)

private def box35034_12_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram80_right.bind (run row35034Orientation.signs 8 0xa962a952a281827152712180954052a892a6a2969253a152a2818271a9403210a296a475a175a0849253403150212180a94095403210a785a475a08495738573827381738073a753537143713271703121803210))).map Grid.toRows)
private def box35034_12_gram82_run0 : Option (Grid 11) := box35034_12_gram82_run0Rows.map Grid.ofRows
private theorem box35034_12_gram82_run0_eq : (box35034_12_gram80_right.bind (run row35034Orientation.signs 8 0xa962a952a281827152712180954052a892a6a2969253a152a2818271a9403210a296a475a175a0849253403150212180a94095403210a785a475a08495738573827381738073a753537143713271703121803210)) = box35034_12_gram82_run0 := by decide +kernel

private def box35034_12_gram82_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram82_run0.bind (run row35034Orientation.signs 8 0xa962a952a281827152712180954052a892a6a2969253a152a2818271a9403210a296a475a175a0849253403150212180a94095403210a785a475a0849573857382738173))).map Grid.toRows)
private def box35034_12_gram82_run8 : Option (Grid 11) := box35034_12_gram82_run8Rows.map Grid.ofRows
private theorem box35034_12_gram82_run8_eq : (box35034_12_gram82_run0.bind (run row35034Orientation.signs 8 0xa962a952a281827152712180954052a892a6a2969253a152a2818271a9403210a296a475a175a0849253403150212180a94095403210a785a475a0849573857382738173)) = box35034_12_gram82_run8 := by decide +kernel

private def box35034_12_gram82_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram82_run8.bind (run row35034Orientation.signs 8 0xa962a952a281827152712180954052a892a6a2969253a152a2818271a9403210a296a475a175a0849253403150212180a9409540))).map Grid.toRows)
private def box35034_12_gram82_run16 : Option (Grid 11) := box35034_12_gram82_run16Rows.map Grid.ofRows
private theorem box35034_12_gram82_run16_eq : (box35034_12_gram82_run8.bind (run row35034Orientation.signs 8 0xa962a952a281827152712180954052a892a6a2969253a152a2818271a9403210a296a475a175a0849253403150212180a9409540)) = box35034_12_gram82_run16 := by decide +kernel

private def box35034_12_gram82_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram82_run16.bind (run row35034Orientation.signs 8 0xa962a952a281827152712180954052a892a6a2969253a152a2818271a9403210a296a475))).map Grid.toRows)
private def box35034_12_gram82_run24 : Option (Grid 11) := box35034_12_gram82_run24Rows.map Grid.ofRows
private theorem box35034_12_gram82_run24_eq : (box35034_12_gram82_run16.bind (run row35034Orientation.signs 8 0xa962a952a281827152712180954052a892a6a2969253a152a2818271a9403210a296a475)) = box35034_12_gram82_run24 := by decide +kernel

private def box35034_12_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram82_run24.bind (run row35034Orientation.signs 8 0xa962a952a281827152712180954052a892a6a296))).map Grid.toRows)
private def box35034_12_gram82_run32 : Option (Grid 11) := box35034_12_gram82_run32Rows.map Grid.ofRows
private theorem box35034_12_gram82_run32_eq : (box35034_12_gram82_run24.bind (run row35034Orientation.signs 8 0xa962a952a281827152712180954052a892a6a296)) = box35034_12_gram82_run32 := by decide +kernel

private def box35034_12_gram82_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram82_run32.bind (run row35034Orientation.signs 2 0xa962a952))).map Grid.toRows)
private def box35034_12_gram82_run40 : Option (Grid 11) := box35034_12_gram82_run40Rows.map Grid.ofRows
private theorem box35034_12_gram82_run40_eq : (box35034_12_gram82_run32.bind (run row35034Orientation.signs 2 0xa962a952)) = box35034_12_gram82_run40 := by decide +kernel

private theorem box35034_12_gram82_run : box35034_12_gram80_right.bind (run row35034Orientation.signs 42 0xa962a952a281827152712180954052a892a6a2969253a152a2818271a9403210a296a475a175a0849253403150212180a94095403210a785a475a08495738573827381738073a753537143713271703121803210) = box35034_12_gram82_run40 :=
  run_from_eq row35034Orientation.signs 8 34 0xa962a952a281827152712180954052a892a6a2969253a152a2818271a9403210a296a475a175a0849253403150212180a94095403210a785a475a08495738573827381738073a753537143713271703121803210 box35034_12_gram82_run0_eq (run_from_eq row35034Orientation.signs 8 26 0xa962a952a281827152712180954052a892a6a2969253a152a2818271a9403210a296a475a175a0849253403150212180a94095403210a785a475a0849573857382738173 box35034_12_gram82_run8_eq (run_from_eq row35034Orientation.signs 8 18 0xa962a952a281827152712180954052a892a6a2969253a152a2818271a9403210a296a475a175a0849253403150212180a9409540 box35034_12_gram82_run16_eq (run_from_eq row35034Orientation.signs 8 10 0xa962a952a281827152712180954052a892a6a2969253a152a2818271a9403210a296a475 box35034_12_gram82_run24_eq (run_from_eq row35034Orientation.signs 8 2 0xa962a952a281827152712180954052a892a6a296 box35034_12_gram82_run32_eq (box35034_12_gram82_run40_eq)))))

def box35034_12_gram82 : Tree 11 := .close 42 0xa962a952a281827152712180954052a892a6a2969253a152a2818271a9403210a296a475a175a0849253403150212180a94095403210a785a475a08495738573827381738073a753537143713271703121803210
private theorem box35034_12_gram82_checked : box35034_12_gram82.checkToFrom row35034Orientation.signs (fun _ => false) box35034_12_gram80_right = true :=
  Tree.checkToFrom_close_eq box35034_12_gram82_run (by decide +kernel)

def box35034_12_gram80 : Tree 11 := .split 11 0xa4758271a785408185712180a0838173807354717031 3 7 (112815980040712) box35034_12_gram81 box35034_12_gram82
private theorem box35034_12_gram80_checked : box35034_12_gram80.checkToFrom row35034Orientation.signs (fun _ => false) box35034_12_gram79_left = true :=
  Tree.checkToFrom_split_eq box35034_12_gram80_run box35034_12_gram80_left_eq box35034_12_gram80_right_eq box35034_12_gram81_checked box35034_12_gram82_checked

private def box35034_12_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram79_right.bind (run row35034Orientation.signs 8 0xa752a781a72152a8a296a983a352a152a296a983a352a2969253a9403210a475a0848271218098409540a785a285a47585718271534140312180a087a7858173807350438571547143718271507170312180))).map Grid.toRows)
private def box35034_12_gram83_run0 : Option (Grid 11) := box35034_12_gram83_run0Rows.map Grid.ofRows
private theorem box35034_12_gram83_run0_eq : (box35034_12_gram79_right.bind (run row35034Orientation.signs 8 0xa752a781a72152a8a296a983a352a152a296a983a352a2969253a9403210a475a0848271218098409540a785a285a47585718271534140312180a087a7858173807350438571547143718271507170312180)) = box35034_12_gram83_run0 := by decide +kernel

private def box35034_12_gram83_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram83_run0.bind (run row35034Orientation.signs 8 0xa752a781a72152a8a296a983a352a152a296a983a352a2969253a9403210a475a0848271218098409540a785a285a47585718271534140312180a087a78581738073))).map Grid.toRows)
private def box35034_12_gram83_run8 : Option (Grid 11) := box35034_12_gram83_run8Rows.map Grid.ofRows
private theorem box35034_12_gram83_run8_eq : (box35034_12_gram83_run0.bind (run row35034Orientation.signs 8 0xa752a781a72152a8a296a983a352a152a296a983a352a2969253a9403210a475a0848271218098409540a785a285a47585718271534140312180a087a78581738073)) = box35034_12_gram83_run8 := by decide +kernel

private def box35034_12_gram83_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram83_run8.bind (run row35034Orientation.signs 8 0xa752a781a72152a8a296a983a352a152a296a983a352a2969253a9403210a475a0848271218098409540a785a285a4758571))).map Grid.toRows)
private def box35034_12_gram83_run16 : Option (Grid 11) := box35034_12_gram83_run16Rows.map Grid.ofRows
private theorem box35034_12_gram83_run16_eq : (box35034_12_gram83_run8.bind (run row35034Orientation.signs 8 0xa752a781a72152a8a296a983a352a152a296a983a352a2969253a9403210a475a0848271218098409540a785a285a4758571)) = box35034_12_gram83_run16 := by decide +kernel

private def box35034_12_gram83_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram83_run16.bind (run row35034Orientation.signs 8 0xa752a781a72152a8a296a983a352a152a296a983a352a2969253a9403210a475a084))).map Grid.toRows)
private def box35034_12_gram83_run24 : Option (Grid 11) := box35034_12_gram83_run24Rows.map Grid.ofRows
private theorem box35034_12_gram83_run24_eq : (box35034_12_gram83_run16.bind (run row35034Orientation.signs 8 0xa752a781a72152a8a296a983a352a152a296a983a352a2969253a9403210a475a084)) = box35034_12_gram83_run24 := by decide +kernel

private def box35034_12_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram83_run24.bind (run row35034Orientation.signs 8 0xa752a781a72152a8a296a983a352a152a296))).map Grid.toRows)
private def box35034_12_gram83_run32 : Option (Grid 11) := box35034_12_gram83_run32Rows.map Grid.ofRows
private theorem box35034_12_gram83_run32_eq : (box35034_12_gram83_run24.bind (run row35034Orientation.signs 8 0xa752a781a72152a8a296a983a352a152a296)) = box35034_12_gram83_run32 := by decide +kernel

private def box35034_12_gram83_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram83_run32.bind (run row35034Orientation.signs 1 0xa752))).map Grid.toRows)
private def box35034_12_gram83_run40 : Option (Grid 11) := box35034_12_gram83_run40Rows.map Grid.ofRows
private theorem box35034_12_gram83_run40_eq : (box35034_12_gram83_run32.bind (run row35034Orientation.signs 1 0xa752)) = box35034_12_gram83_run40 := by decide +kernel

private theorem box35034_12_gram83_run : box35034_12_gram79_right.bind (run row35034Orientation.signs 41 0xa752a781a72152a8a296a983a352a152a296a983a352a2969253a9403210a475a0848271218098409540a785a285a47585718271534140312180a087a7858173807350438571547143718271507170312180) = box35034_12_gram83_run40 :=
  run_from_eq row35034Orientation.signs 8 33 0xa752a781a72152a8a296a983a352a152a296a983a352a2969253a9403210a475a0848271218098409540a785a285a47585718271534140312180a087a7858173807350438571547143718271507170312180 box35034_12_gram83_run0_eq (run_from_eq row35034Orientation.signs 8 25 0xa752a781a72152a8a296a983a352a152a296a983a352a2969253a9403210a475a0848271218098409540a785a285a47585718271534140312180a087a78581738073 box35034_12_gram83_run8_eq (run_from_eq row35034Orientation.signs 8 17 0xa752a781a72152a8a296a983a352a152a296a983a352a2969253a9403210a475a0848271218098409540a785a285a4758571 box35034_12_gram83_run16_eq (run_from_eq row35034Orientation.signs 8 9 0xa752a781a72152a8a296a983a352a152a296a983a352a2969253a9403210a475a084 box35034_12_gram83_run24_eq (run_from_eq row35034Orientation.signs 8 1 0xa752a781a72152a8a296a983a352a152a296 box35034_12_gram83_run32_eq (box35034_12_gram83_run40_eq)))))

def box35034_12_gram83 : Tree 11 := .close 41 0xa752a781a72152a8a296a983a352a152a296a983a352a2969253a9403210a475a0848271218098409540a785a285a47585718271534140312180a087a7858173807350438571547143718271507170312180
private theorem box35034_12_gram83_checked : box35034_12_gram83.checkToFrom row35034Orientation.signs (fun _ => false) box35034_12_gram79_right = true :=
  Tree.checkToFrom_close_eq box35034_12_gram83_run (by decide +kernel)

def box35034_12_gram79 : Tree 11 := .split 3 0x827380737031 1 7 (-63107408756384) box35034_12_gram80 box35034_12_gram83
private theorem box35034_12_gram79_checked : box35034_12_gram79.checkToFrom row35034Orientation.signs (fun _ => false) box35034_12_gram78_left = true :=
  Tree.checkToFrom_split_eq box35034_12_gram79_run box35034_12_gram79_left_eq box35034_12_gram79_right_eq box35034_12_gram80_checked box35034_12_gram83_checked

private def box35034_12_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram78_right.bind (run row35034Orientation.signs 8 0xa182a152813282a1a281a296a9839253a352a1528271a296a971a1759783a152a78198403210a296a97597839253a1528132408182715321984021303210a296a9759783925381324081827153219840213032108073703240812130321080739541213032107083957391732173a75332717031))).map Grid.toRows)
private def box35034_12_gram84_run0 : Option (Grid 11) := box35034_12_gram84_run0Rows.map Grid.ofRows
private theorem box35034_12_gram84_run0_eq : (box35034_12_gram78_right.bind (run row35034Orientation.signs 8 0xa182a152813282a1a281a296a9839253a352a1528271a296a971a1759783a152a78198403210a296a97597839253a1528132408182715321984021303210a296a9759783925381324081827153219840213032108073703240812130321080739541213032107083957391732173a75332717031)) = box35034_12_gram84_run0 := by decide +kernel

private def box35034_12_gram84_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram84_run0.bind (run row35034Orientation.signs 8 0xa182a152813282a1a281a296a9839253a352a1528271a296a971a1759783a152a78198403210a296a97597839253a1528132408182715321984021303210a296a97597839253813240818271532198402130321080737032408121303210807395412130))).map Grid.toRows)
private def box35034_12_gram84_run8 : Option (Grid 11) := box35034_12_gram84_run8Rows.map Grid.ofRows
private theorem box35034_12_gram84_run8_eq : (box35034_12_gram84_run0.bind (run row35034Orientation.signs 8 0xa182a152813282a1a281a296a9839253a352a1528271a296a971a1759783a152a78198403210a296a97597839253a1528132408182715321984021303210a296a97597839253813240818271532198402130321080737032408121303210807395412130)) = box35034_12_gram84_run8 := by decide +kernel

private def box35034_12_gram84_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram84_run8.bind (run row35034Orientation.signs 8 0xa182a152813282a1a281a296a9839253a352a1528271a296a971a1759783a152a78198403210a296a97597839253a1528132408182715321984021303210a296a975978392538132408182715321984021303210))).map Grid.toRows)
private def box35034_12_gram84_run16 : Option (Grid 11) := box35034_12_gram84_run16Rows.map Grid.ofRows
private theorem box35034_12_gram84_run16_eq : (box35034_12_gram84_run8.bind (run row35034Orientation.signs 8 0xa182a152813282a1a281a296a9839253a352a1528271a296a971a1759783a152a78198403210a296a97597839253a1528132408182715321984021303210a296a975978392538132408182715321984021303210)) = box35034_12_gram84_run16 := by decide +kernel

private def box35034_12_gram84_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram84_run16.bind (run row35034Orientation.signs 8 0xa182a152813282a1a281a296a9839253a352a1528271a296a971a1759783a152a78198403210a296a97597839253a1528132408182715321984021303210a296a9759783))).map Grid.toRows)
private def box35034_12_gram84_run24 : Option (Grid 11) := box35034_12_gram84_run24Rows.map Grid.ofRows
private theorem box35034_12_gram84_run24_eq : (box35034_12_gram84_run16.bind (run row35034Orientation.signs 8 0xa182a152813282a1a281a296a9839253a352a1528271a296a971a1759783a152a78198403210a296a97597839253a1528132408182715321984021303210a296a9759783)) = box35034_12_gram84_run24 := by decide +kernel

private def box35034_12_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram84_run24.bind (run row35034Orientation.signs 8 0xa182a152813282a1a281a296a9839253a352a1528271a296a971a1759783a152a78198403210a296a97597839253a15281324081))).map Grid.toRows)
private def box35034_12_gram84_run32 : Option (Grid 11) := box35034_12_gram84_run32Rows.map Grid.ofRows
private theorem box35034_12_gram84_run32_eq : (box35034_12_gram84_run24.bind (run row35034Orientation.signs 8 0xa182a152813282a1a281a296a9839253a352a1528271a296a971a1759783a152a78198403210a296a97597839253a15281324081)) = box35034_12_gram84_run32 := by decide +kernel

private def box35034_12_gram84_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram84_run32.bind (run row35034Orientation.signs 8 0xa182a152813282a1a281a296a9839253a352a1528271a296a971a1759783a152a7819840))).map Grid.toRows)
private def box35034_12_gram84_run40 : Option (Grid 11) := box35034_12_gram84_run40Rows.map Grid.ofRows
private theorem box35034_12_gram84_run40_eq : (box35034_12_gram84_run32.bind (run row35034Orientation.signs 8 0xa182a152813282a1a281a296a9839253a352a1528271a296a971a1759783a152a7819840)) = box35034_12_gram84_run40 := by decide +kernel

private def box35034_12_gram84_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram84_run40.bind (run row35034Orientation.signs 8 0xa182a152813282a1a281a296a9839253a352a152))).map Grid.toRows)
private def box35034_12_gram84_run48 : Option (Grid 11) := box35034_12_gram84_run48Rows.map Grid.ofRows
private theorem box35034_12_gram84_run48_eq : (box35034_12_gram84_run40.bind (run row35034Orientation.signs 8 0xa182a152813282a1a281a296a9839253a352a152)) = box35034_12_gram84_run48 := by decide +kernel

private def box35034_12_gram84_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram84_run48.bind (run row35034Orientation.signs 2 0xa182a152))).map Grid.toRows)
private def box35034_12_gram84_run56 : Option (Grid 11) := box35034_12_gram84_run56Rows.map Grid.ofRows
private theorem box35034_12_gram84_run56_eq : (box35034_12_gram84_run48.bind (run row35034Orientation.signs 2 0xa182a152)) = box35034_12_gram84_run56 := by decide +kernel

private theorem box35034_12_gram84_run : box35034_12_gram78_right.bind (run row35034Orientation.signs 58 0xa182a152813282a1a281a296a9839253a352a1528271a296a971a1759783a152a78198403210a296a97597839253a1528132408182715321984021303210a296a9759783925381324081827153219840213032108073703240812130321080739541213032107083957391732173a75332717031) = box35034_12_gram84_run56 :=
  run_from_eq row35034Orientation.signs 8 50 0xa182a152813282a1a281a296a9839253a352a1528271a296a971a1759783a152a78198403210a296a97597839253a1528132408182715321984021303210a296a9759783925381324081827153219840213032108073703240812130321080739541213032107083957391732173a75332717031 box35034_12_gram84_run0_eq (run_from_eq row35034Orientation.signs 8 42 0xa182a152813282a1a281a296a9839253a352a1528271a296a971a1759783a152a78198403210a296a97597839253a1528132408182715321984021303210a296a97597839253813240818271532198402130321080737032408121303210807395412130 box35034_12_gram84_run8_eq (run_from_eq row35034Orientation.signs 8 34 0xa182a152813282a1a281a296a9839253a352a1528271a296a971a1759783a152a78198403210a296a97597839253a1528132408182715321984021303210a296a975978392538132408182715321984021303210 box35034_12_gram84_run16_eq (run_from_eq row35034Orientation.signs 8 26 0xa182a152813282a1a281a296a9839253a352a1528271a296a971a1759783a152a78198403210a296a97597839253a1528132408182715321984021303210a296a9759783 box35034_12_gram84_run24_eq (run_from_eq row35034Orientation.signs 8 18 0xa182a152813282a1a281a296a9839253a352a1528271a296a971a1759783a152a78198403210a296a97597839253a15281324081 box35034_12_gram84_run32_eq (run_from_eq row35034Orientation.signs 8 10 0xa182a152813282a1a281a296a9839253a352a1528271a296a971a1759783a152a7819840 box35034_12_gram84_run40_eq (run_from_eq row35034Orientation.signs 8 2 0xa182a152813282a1a281a296a9839253a352a152 box35034_12_gram84_run48_eq (box35034_12_gram84_run56_eq)))))))

def box35034_12_gram84 : Tree 11 := .close 58 0xa182a152813282a1a281a296a9839253a352a1528271a296a971a1759783a152a78198403210a296a97597839253a1528132408182715321984021303210a296a9759783925381324081827153219840213032108073703240812130321080739541213032107083957391732173a75332717031
private theorem box35034_12_gram84_checked : box35034_12_gram84.checkToFrom row35034Orientation.signs (fun _ => false) box35034_12_gram78_right = true :=
  Tree.checkToFrom_close_eq box35034_12_gram84_run (by decide +kernel)

def box35034_12_gram78 : Tree 11 := .split 0 0x0 3 7 (125243122861795) box35034_12_gram79 box35034_12_gram84
private theorem box35034_12_gram78_checked : box35034_12_gram78.checkToFrom row35034Orientation.signs (fun _ => false) box35034_12_gram70_right = true :=
  Tree.checkToFrom_split_eq box35034_12_gram78_run box35034_12_gram78_left_eq box35034_12_gram78_right_eq box35034_12_gram79_checked box35034_12_gram84_checked

def box35034_12_gram70 : Tree 11 := .split 0 0x0 1 7 (-75534551577466) box35034_12_gram71 box35034_12_gram78
private theorem box35034_12_gram70_checked : box35034_12_gram70.checkToFrom row35034Orientation.signs (fun _ => false) box35034_12_gram69_left = true :=
  Tree.checkToFrom_split_eq box35034_12_gram70_run box35034_12_gram70_left_eq box35034_12_gram70_right_eq box35034_12_gram71_checked box35034_12_gram78_checked

private def box35034_12_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram69_right.bind (run row35034Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box35034_12_gram85_run0 : Option (Grid 11) := box35034_12_gram85_run0Rows.map Grid.ofRows
private theorem box35034_12_gram85_run0_eq : (box35034_12_gram69_right.bind (run row35034Orientation.signs 2 0x31203271)) = box35034_12_gram85_run0 := by decide +kernel

private theorem box35034_12_gram85_run : box35034_12_gram69_right.bind (run row35034Orientation.signs 2 0x31203271) = box35034_12_gram85_run0 :=
  box35034_12_gram85_run0_eq

def box35034_12_gram85 : Tree 11 := .close 2 0x31203271
private theorem box35034_12_gram85_checked : box35034_12_gram85.checkToFrom row35034Orientation.signs (fun _ => false) box35034_12_gram69_right = true :=
  Tree.checkToFrom_close_eq box35034_12_gram85_run (by decide +kernel)

def box35034_12_gram69 : Tree 11 := .split 1 0x8541 3 7 (150097408503960) box35034_12_gram70 box35034_12_gram85
private theorem box35034_12_gram69_checked : box35034_12_gram69.checkToFrom row35034Orientation.signs (fun _ => false) box35034_12_gram68_left = true :=
  Tree.checkToFrom_split_eq box35034_12_gram69_run box35034_12_gram69_left_eq box35034_12_gram69_right_eq box35034_12_gram70_checked box35034_12_gram85_checked

private def box35034_12_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram68_right.bind (run row35034Orientation.signs 8 0xa47571545471a785715454717154a0528571547171545471854171545471))).map Grid.toRows)
private def box35034_12_gram86_run0 : Option (Grid 11) := box35034_12_gram86_run0Rows.map Grid.ofRows
private theorem box35034_12_gram86_run0_eq : (box35034_12_gram68_right.bind (run row35034Orientation.signs 8 0xa47571545471a785715454717154a0528571547171545471854171545471)) = box35034_12_gram86_run0 := by decide +kernel

private def box35034_12_gram86_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram86_run0.bind (run row35034Orientation.signs 7 0xa47571545471a785715454717154))).map Grid.toRows)
private def box35034_12_gram86_run8 : Option (Grid 11) := box35034_12_gram86_run8Rows.map Grid.ofRows
private theorem box35034_12_gram86_run8_eq : (box35034_12_gram86_run0.bind (run row35034Orientation.signs 7 0xa47571545471a785715454717154)) = box35034_12_gram86_run8 := by decide +kernel

private theorem box35034_12_gram86_run : box35034_12_gram68_right.bind (run row35034Orientation.signs 15 0xa47571545471a785715454717154a0528571547171545471854171545471) = box35034_12_gram86_run8 :=
  run_from_eq row35034Orientation.signs 8 7 0xa47571545471a785715454717154a0528571547171545471854171545471 box35034_12_gram86_run0_eq (box35034_12_gram86_run8_eq)

private def box35034_12_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_12_gram86_run8 0 0 3 7 (147300933417442) false).map Grid.toRows)
private def box35034_12_gram86_left : Option (Grid 11) := box35034_12_gram86_leftRows.map Grid.ofRows
private theorem box35034_12_gram86_left_eq : splitChild? row35034Orientation.signs box35034_12_gram86_run8 0 0 3 7 (147300933417442) false = box35034_12_gram86_left := by decide +kernel

private def box35034_12_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_12_gram86_run8 0 0 3 7 (147300933417442) true).map Grid.toRows)
private def box35034_12_gram86_right : Option (Grid 11) := box35034_12_gram86_rightRows.map Grid.ofRows
private theorem box35034_12_gram86_right_eq : splitChild? row35034Orientation.signs box35034_12_gram86_run8 0 0 3 7 (147300933417442) true = box35034_12_gram86_right := by decide +kernel

private def box35034_12_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram86_left.bind (run row35034Orientation.signs 8 0x9540321021808271218082712180a940a475a375a0848043437182712150a785715480735043857154714371))).map Grid.toRows)
private def box35034_12_gram87_run0 : Option (Grid 11) := box35034_12_gram87_run0Rows.map Grid.ofRows
private theorem box35034_12_gram87_run0_eq : (box35034_12_gram86_left.bind (run row35034Orientation.signs 8 0x9540321021808271218082712180a940a475a375a0848043437182712150a785715480735043857154714371)) = box35034_12_gram87_run0 := by decide +kernel

private def box35034_12_gram87_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram87_run0.bind (run row35034Orientation.signs 8 0x9540321021808271218082712180a940a475a375a084804343718271))).map Grid.toRows)
private def box35034_12_gram87_run8 : Option (Grid 11) := box35034_12_gram87_run8Rows.map Grid.ofRows
private theorem box35034_12_gram87_run8_eq : (box35034_12_gram87_run0.bind (run row35034Orientation.signs 8 0x9540321021808271218082712180a940a475a375a084804343718271)) = box35034_12_gram87_run8 := by decide +kernel

private def box35034_12_gram87_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram87_run8.bind (run row35034Orientation.signs 6 0x954032102180827121808271))).map Grid.toRows)
private def box35034_12_gram87_run16 : Option (Grid 11) := box35034_12_gram87_run16Rows.map Grid.ofRows
private theorem box35034_12_gram87_run16_eq : (box35034_12_gram87_run8.bind (run row35034Orientation.signs 6 0x954032102180827121808271)) = box35034_12_gram87_run16 := by decide +kernel

private theorem box35034_12_gram87_run : box35034_12_gram86_left.bind (run row35034Orientation.signs 22 0x9540321021808271218082712180a940a475a375a0848043437182712150a785715480735043857154714371) = box35034_12_gram87_run16 :=
  run_from_eq row35034Orientation.signs 8 14 0x9540321021808271218082712180a940a475a375a0848043437182712150a785715480735043857154714371 box35034_12_gram87_run0_eq (run_from_eq row35034Orientation.signs 8 6 0x9540321021808271218082712180a940a475a375a084804343718271 box35034_12_gram87_run8_eq (box35034_12_gram87_run16_eq))

private def box35034_12_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_12_gram87_run16 0 0 3 7 (123844885318536) false).map Grid.toRows)
private def box35034_12_gram87_left : Option (Grid 11) := box35034_12_gram87_leftRows.map Grid.ofRows
private theorem box35034_12_gram87_left_eq : splitChild? row35034Orientation.signs box35034_12_gram87_run16 0 0 3 7 (123844885318536) false = box35034_12_gram87_left := by decide +kernel

private def box35034_12_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_12_gram87_run16 0 0 3 7 (123844885318536) true).map Grid.toRows)
private def box35034_12_gram87_right : Option (Grid 11) := box35034_12_gram87_rightRows.map Grid.ofRows
private theorem box35034_12_gram87_right_eq : splitChild? row35034Orientation.signs box35034_12_gram87_run16 0 0 3 7 (123844885318536) true = box35034_12_gram87_right := by decide +kernel

private def box35034_12_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram87_left.bind (run row35034Orientation.signs 8 0xa962a952a281954052a892a6a296a285a98392539053a182a352a15285718271534140312180327098409540a2968173807392539543804353714371327150717031))).map Grid.toRows)
private def box35034_12_gram88_run0 : Option (Grid 11) := box35034_12_gram88_run0Rows.map Grid.ofRows
private theorem box35034_12_gram88_run0_eq : (box35034_12_gram87_left.bind (run row35034Orientation.signs 8 0xa962a952a281954052a892a6a296a285a98392539053a182a352a15285718271534140312180327098409540a2968173807392539543804353714371327150717031)) = box35034_12_gram88_run0 := by decide +kernel

private def box35034_12_gram88_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram88_run0.bind (run row35034Orientation.signs 8 0xa962a952a281954052a892a6a296a285a98392539053a182a352a15285718271534140312180327098409540a29681738073))).map Grid.toRows)
private def box35034_12_gram88_run8 : Option (Grid 11) := box35034_12_gram88_run8Rows.map Grid.ofRows
private theorem box35034_12_gram88_run8_eq : (box35034_12_gram88_run0.bind (run row35034Orientation.signs 8 0xa962a952a281954052a892a6a296a285a98392539053a182a352a15285718271534140312180327098409540a29681738073)) = box35034_12_gram88_run8 := by decide +kernel

private def box35034_12_gram88_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram88_run8.bind (run row35034Orientation.signs 8 0xa962a952a281954052a892a6a296a285a98392539053a182a352a152857182715341))).map Grid.toRows)
private def box35034_12_gram88_run16 : Option (Grid 11) := box35034_12_gram88_run16Rows.map Grid.ofRows
private theorem box35034_12_gram88_run16_eq : (box35034_12_gram88_run8.bind (run row35034Orientation.signs 8 0xa962a952a281954052a892a6a296a285a98392539053a182a352a152857182715341)) = box35034_12_gram88_run16 := by decide +kernel

private def box35034_12_gram88_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram88_run16.bind (run row35034Orientation.signs 8 0xa962a952a281954052a892a6a296a285a983))).map Grid.toRows)
private def box35034_12_gram88_run24 : Option (Grid 11) := box35034_12_gram88_run24Rows.map Grid.ofRows
private theorem box35034_12_gram88_run24_eq : (box35034_12_gram88_run16.bind (run row35034Orientation.signs 8 0xa962a952a281954052a892a6a296a285a983)) = box35034_12_gram88_run24 := by decide +kernel

private def box35034_12_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram88_run24.bind (run row35034Orientation.signs 1 0xa962))).map Grid.toRows)
private def box35034_12_gram88_run32 : Option (Grid 11) := box35034_12_gram88_run32Rows.map Grid.ofRows
private theorem box35034_12_gram88_run32_eq : (box35034_12_gram88_run24.bind (run row35034Orientation.signs 1 0xa962)) = box35034_12_gram88_run32 := by decide +kernel

private theorem box35034_12_gram88_run : box35034_12_gram87_left.bind (run row35034Orientation.signs 33 0xa962a952a281954052a892a6a296a285a98392539053a182a352a15285718271534140312180327098409540a2968173807392539543804353714371327150717031) = box35034_12_gram88_run32 :=
  run_from_eq row35034Orientation.signs 8 25 0xa962a952a281954052a892a6a296a285a98392539053a182a352a15285718271534140312180327098409540a2968173807392539543804353714371327150717031 box35034_12_gram88_run0_eq (run_from_eq row35034Orientation.signs 8 17 0xa962a952a281954052a892a6a296a285a98392539053a182a352a15285718271534140312180327098409540a29681738073 box35034_12_gram88_run8_eq (run_from_eq row35034Orientation.signs 8 9 0xa962a952a281954052a892a6a296a285a98392539053a182a352a152857182715341 box35034_12_gram88_run16_eq (run_from_eq row35034Orientation.signs 8 1 0xa962a952a281954052a892a6a296a285a983 box35034_12_gram88_run24_eq (box35034_12_gram88_run32_eq))))

def box35034_12_gram88 : Tree 11 := .close 33 0xa962a952a281954052a892a6a296a285a98392539053a182a352a15285718271534140312180327098409540a2968173807392539543804353714371327150717031
private theorem box35034_12_gram88_checked : box35034_12_gram88.checkToFrom row35034Orientation.signs (fun _ => false) box35034_12_gram87_left = true :=
  Tree.checkToFrom_close_eq box35034_12_gram88_run (by decide +kernel)

private def box35034_12_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram87_right.bind (run row35034Orientation.signs 8 0xa962a952927121809540972052a892a6a296a9539753a25392539543537182714031532121809540a3848043437150717031))).map Grid.toRows)
private def box35034_12_gram89_run0 : Option (Grid 11) := box35034_12_gram89_run0Rows.map Grid.ofRows
private theorem box35034_12_gram89_run0_eq : (box35034_12_gram87_right.bind (run row35034Orientation.signs 8 0xa962a952927121809540972052a892a6a296a9539753a25392539543537182714031532121809540a3848043437150717031)) = box35034_12_gram89_run0 := by decide +kernel

private def box35034_12_gram89_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram89_run0.bind (run row35034Orientation.signs 8 0xa962a952927121809540972052a892a6a296a9539753a25392539543537182714031))).map Grid.toRows)
private def box35034_12_gram89_run8 : Option (Grid 11) := box35034_12_gram89_run8Rows.map Grid.ofRows
private theorem box35034_12_gram89_run8_eq : (box35034_12_gram89_run0.bind (run row35034Orientation.signs 8 0xa962a952927121809540972052a892a6a296a9539753a25392539543537182714031)) = box35034_12_gram89_run8 := by decide +kernel

private def box35034_12_gram89_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram89_run8.bind (run row35034Orientation.signs 8 0xa962a952927121809540972052a892a6a296))).map Grid.toRows)
private def box35034_12_gram89_run16 : Option (Grid 11) := box35034_12_gram89_run16Rows.map Grid.ofRows
private theorem box35034_12_gram89_run16_eq : (box35034_12_gram89_run8.bind (run row35034Orientation.signs 8 0xa962a952927121809540972052a892a6a296)) = box35034_12_gram89_run16 := by decide +kernel

private def box35034_12_gram89_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram89_run16.bind (run row35034Orientation.signs 1 0xa962))).map Grid.toRows)
private def box35034_12_gram89_run24 : Option (Grid 11) := box35034_12_gram89_run24Rows.map Grid.ofRows
private theorem box35034_12_gram89_run24_eq : (box35034_12_gram89_run16.bind (run row35034Orientation.signs 1 0xa962)) = box35034_12_gram89_run24 := by decide +kernel

private theorem box35034_12_gram89_run : box35034_12_gram87_right.bind (run row35034Orientation.signs 25 0xa962a952927121809540972052a892a6a296a9539753a25392539543537182714031532121809540a3848043437150717031) = box35034_12_gram89_run24 :=
  run_from_eq row35034Orientation.signs 8 17 0xa962a952927121809540972052a892a6a296a9539753a25392539543537182714031532121809540a3848043437150717031 box35034_12_gram89_run0_eq (run_from_eq row35034Orientation.signs 8 9 0xa962a952927121809540972052a892a6a296a9539753a25392539543537182714031 box35034_12_gram89_run8_eq (run_from_eq row35034Orientation.signs 8 1 0xa962a952927121809540972052a892a6a296 box35034_12_gram89_run16_eq (box35034_12_gram89_run24_eq)))

def box35034_12_gram89 : Tree 11 := .close 25 0xa962a952927121809540972052a892a6a296a9539753a25392539543537182714031532121809540a3848043437150717031
private theorem box35034_12_gram89_checked : box35034_12_gram89.checkToFrom row35034Orientation.signs (fun _ => false) box35034_12_gram87_right = true :=
  Tree.checkToFrom_close_eq box35034_12_gram89_run (by decide +kernel)

def box35034_12_gram87 : Tree 11 := .split 22 0x9540321021808271218082712180a940a475a375a0848043437182712150a785715480735043857154714371 3 7 (123844885318536) box35034_12_gram88 box35034_12_gram89
private theorem box35034_12_gram87_checked : box35034_12_gram87.checkToFrom row35034Orientation.signs (fun _ => false) box35034_12_gram86_left = true :=
  Tree.checkToFrom_split_eq box35034_12_gram87_run box35034_12_gram87_left_eq box35034_12_gram87_right_eq box35034_12_gram88_checked box35034_12_gram89_checked

private def box35034_12_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram86_right.bind (run row35034Orientation.signs 8 0xa296a953a253927195419731213032105387a3842173914343713271))).map Grid.toRows)
private def box35034_12_gram90_run0 : Option (Grid 11) := box35034_12_gram90_run0Rows.map Grid.ofRows
private theorem box35034_12_gram90_run0_eq : (box35034_12_gram86_right.bind (run row35034Orientation.signs 8 0xa296a953a253927195419731213032105387a3842173914343713271)) = box35034_12_gram90_run0 := by decide +kernel

private def box35034_12_gram90_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_12_gram90_run0.bind (run row35034Orientation.signs 6 0xa296a953a253927195419731))).map Grid.toRows)
private def box35034_12_gram90_run8 : Option (Grid 11) := box35034_12_gram90_run8Rows.map Grid.ofRows
private theorem box35034_12_gram90_run8_eq : (box35034_12_gram90_run0.bind (run row35034Orientation.signs 6 0xa296a953a253927195419731)) = box35034_12_gram90_run8 := by decide +kernel

private theorem box35034_12_gram90_run : box35034_12_gram86_right.bind (run row35034Orientation.signs 14 0xa296a953a253927195419731213032105387a3842173914343713271) = box35034_12_gram90_run8 :=
  run_from_eq row35034Orientation.signs 8 6 0xa296a953a253927195419731213032105387a3842173914343713271 box35034_12_gram90_run0_eq (box35034_12_gram90_run8_eq)

def box35034_12_gram90 : Tree 11 := .close 14 0xa296a953a253927195419731213032105387a3842173914343713271
private theorem box35034_12_gram90_checked : box35034_12_gram90.checkToFrom row35034Orientation.signs (fun _ => false) box35034_12_gram86_right = true :=
  Tree.checkToFrom_close_eq box35034_12_gram90_run (by decide +kernel)

def box35034_12_gram86 : Tree 11 := .split 15 0xa47571545471a785715454717154a0528571547171545471854171545471 3 7 (147300933417442) box35034_12_gram87 box35034_12_gram90
private theorem box35034_12_gram86_checked : box35034_12_gram86.checkToFrom row35034Orientation.signs (fun _ => false) box35034_12_gram68_right = true :=
  Tree.checkToFrom_split_eq box35034_12_gram86_run box35034_12_gram86_left_eq box35034_12_gram86_right_eq box35034_12_gram87_checked box35034_12_gram90_checked

def box35034_12_gram68 : Tree 11 := .split 1 0xa753 1 7 (-50680265935301) box35034_12_gram69 box35034_12_gram86
private theorem box35034_12_gram68_checked : box35034_12_gram68.checkToFrom row35034Orientation.signs (fun _ => false) box35034_12_gram32_right = true :=
  Tree.checkToFrom_split_eq box35034_12_gram68_run box35034_12_gram68_left_eq box35034_12_gram68_right_eq box35034_12_gram69_checked box35034_12_gram86_checked

def box35034_12_gram32 : Tree 11 := .split 2 0x95415471 3 7 (100388837219630) box35034_12_gram33 box35034_12_gram68
private theorem box35034_12_gram32_checked : box35034_12_gram32.checkToFrom row35034Orientation.signs (fun _ => false) box35034_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box35034_12_gram32_run box35034_12_gram32_left_eq box35034_12_gram32_right_eq box35034_12_gram33_checked box35034_12_gram68_checked

def box35034_12_gram0 : Tree 11 := .split 6 0x3210a4815021439021509140 1 7 (-100388837219631) box35034_12_gram1 box35034_12_gram32
private theorem box35034_12_gram0_checked : box35034_12_gram0.checkToFrom row35034Orientation.signs (fun _ => false) box35034_12_start = true :=
  Tree.checkToFrom_split_eq box35034_12_gram0_run box35034_12_gram0_left_eq box35034_12_gram0_right_eq box35034_12_gram1_checked box35034_12_gram32_checked

def box35034_12 : CoherenceTree 11 := .box box35034_12_gram0

theorem box35034_12_checked : box35034_12.withAngles row35034Pattern row35034Orientation.signs row35034Cuts
    (fun _ _ => false) (199376114722296, 199805979788291) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row35034Pattern) (s := row35034Orientation.signs) (cuts := row35034Cuts)
    (finish := (fun _ _ => false)) (b := (199376114722296, 199805979788291)) (t := box35034_12_gram0)
    box35034_12_start_eq box35034_12_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
