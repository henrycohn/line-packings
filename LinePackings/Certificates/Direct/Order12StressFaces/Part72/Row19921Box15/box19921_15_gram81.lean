module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box15.Bounds

/-! # Gram checks for row 19921 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19921_15_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram3_right.bind (run row19921Orientation.signs 24 0x21303210b3a8a8b7a1b521b587b3b2532130321021b5a5b3b25321303210b3a8a8b7a3b72130321063b821b587b3b253))).map Grid.toRows)
private def box19921_15_gram81_run0 : Option (Grid 12) := box19921_15_gram81_run0Rows.map Grid.ofRows
private theorem box19921_15_gram81_run0_eq : (box19921_15_gram3_right.bind (run row19921Orientation.signs 24 0x21303210b3a8a8b7a1b521b587b3b2532130321021b5a5b3b25321303210b3a8a8b7a3b72130321063b821b587b3b253)) = box19921_15_gram81_run0 := by decide +kernel

private theorem box19921_15_gram81_run : box19921_15_gram3_right.bind (run row19921Orientation.signs 24 0x21303210b3a8a8b7a1b521b587b3b2532130321021b5a5b3b25321303210b3a8a8b7a3b72130321063b821b587b3b253) = box19921_15_gram81_run0 :=
  box19921_15_gram81_run0_eq

private def box19921_15_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram81_run0 0 0 1 11 (93977199178329) false).map Grid.toRows)
private def box19921_15_gram81_left : Option (Grid 12) := box19921_15_gram81_leftRows.map Grid.ofRows
private theorem box19921_15_gram81_left_eq : splitChild? row19921Orientation.signs box19921_15_gram81_run0 0 0 1 11 (93977199178329) false = box19921_15_gram81_left := by decide +kernel

private def box19921_15_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram81_run0 0 0 1 11 (93977199178329) true).map Grid.toRows)
private def box19921_15_gram81_right : Option (Grid 12) := box19921_15_gram81_rightRows.map Grid.ofRows
private theorem box19921_15_gram81_right_eq : splitChild? row19921Orientation.signs box19921_15_gram81_run0 0 0 1 11 (93977199178329) true = box19921_15_gram81_right := by decide +kernel

private def box19921_15_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram81_left.bind (run row19921Orientation.signs 7 0xb25353b2b35253b132b1b2313210))).map Grid.toRows)
private def box19921_15_gram82_run0 : Option (Grid 12) := box19921_15_gram82_run0Rows.map Grid.ofRows
private theorem box19921_15_gram82_run0_eq : (box19921_15_gram81_left.bind (run row19921Orientation.signs 7 0xb25353b2b35253b132b1b2313210)) = box19921_15_gram82_run0 := by decide +kernel

private theorem box19921_15_gram82_run : box19921_15_gram81_left.bind (run row19921Orientation.signs 7 0xb25353b2b35253b132b1b2313210) = box19921_15_gram82_run0 :=
  box19921_15_gram82_run0_eq

def box19921_15_gram82 : Tree 12 := .close 7 0xb25353b2b35253b132b1b2313210
private theorem box19921_15_gram82_checked : box19921_15_gram82.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram81_left = true :=
  Tree.checkToFrom_close_eq box19921_15_gram82_run (by decide +kernel)

private def box19921_15_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram81_right.bind (run row19921Orientation.signs 4 0xa05170b842b1b051))).map Grid.toRows)
private def box19921_15_gram83_run0 : Option (Grid 12) := box19921_15_gram83_run0Rows.map Grid.ofRows
private theorem box19921_15_gram83_run0_eq : (box19921_15_gram81_right.bind (run row19921Orientation.signs 4 0xa05170b842b1b051)) = box19921_15_gram83_run0 := by decide +kernel

private theorem box19921_15_gram83_run : box19921_15_gram81_right.bind (run row19921Orientation.signs 4 0xa05170b842b1b051) = box19921_15_gram83_run0 :=
  box19921_15_gram83_run0_eq

private def box19921_15_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram83_run0 0 0 3 11 (-75483373428124) false).map Grid.toRows)
private def box19921_15_gram83_left : Option (Grid 12) := box19921_15_gram83_leftRows.map Grid.ofRows
private theorem box19921_15_gram83_left_eq : splitChild? row19921Orientation.signs box19921_15_gram83_run0 0 0 3 11 (-75483373428124) false = box19921_15_gram83_left := by decide +kernel

private def box19921_15_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram83_run0 0 0 3 11 (-75483373428124) true).map Grid.toRows)
private def box19921_15_gram83_right : Option (Grid 12) := box19921_15_gram83_rightRows.map Grid.ofRows
private theorem box19921_15_gram83_right_eq : splitChild? row19921Orientation.signs box19921_15_gram83_run0 0 0 3 11 (-75483373428124) true = box19921_15_gram83_right := by decide +kernel

private def box19921_15_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram83_left.bind (run row19921Orientation.signs 4 0x70a3a3b7a0b3b073))).map Grid.toRows)
private def box19921_15_gram84_run0 : Option (Grid 12) := box19921_15_gram84_run0Rows.map Grid.ofRows
private theorem box19921_15_gram84_run0_eq : (box19921_15_gram83_left.bind (run row19921Orientation.signs 4 0x70a3a3b7a0b3b073)) = box19921_15_gram84_run0 := by decide +kernel

private theorem box19921_15_gram84_run : box19921_15_gram83_left.bind (run row19921Orientation.signs 4 0x70a3a3b7a0b3b073) = box19921_15_gram84_run0 :=
  box19921_15_gram84_run0_eq

private def box19921_15_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram84_run0 0 0 1 11 (104660670382450) false).map Grid.toRows)
private def box19921_15_gram84_left : Option (Grid 12) := box19921_15_gram84_leftRows.map Grid.ofRows
private theorem box19921_15_gram84_left_eq : splitChild? row19921Orientation.signs box19921_15_gram84_run0 0 0 1 11 (104660670382450) false = box19921_15_gram84_left := by decide +kernel

private def box19921_15_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram84_run0 0 0 1 11 (104660670382450) true).map Grid.toRows)
private def box19921_15_gram84_right : Option (Grid 12) := box19921_15_gram84_rightRows.map Grid.ofRows
private theorem box19921_15_gram84_right_eq : splitChild? row19921Orientation.signs box19921_15_gram84_run0 0 0 1 11 (104660670382450) true = box19921_15_gram84_right := by decide +kernel

private def box19921_15_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram84_left.bind (run row19921Orientation.signs 8 0xb251b2312130321021b3b253215353b1))).map Grid.toRows)
private def box19921_15_gram85_run0 : Option (Grid 12) := box19921_15_gram85_run0Rows.map Grid.ofRows
private theorem box19921_15_gram85_run0_eq : (box19921_15_gram84_left.bind (run row19921Orientation.signs 8 0xb251b2312130321021b3b253215353b1)) = box19921_15_gram85_run0 := by decide +kernel

private theorem box19921_15_gram85_run : box19921_15_gram84_left.bind (run row19921Orientation.signs 8 0xb251b2312130321021b3b253215353b1) = box19921_15_gram85_run0 :=
  box19921_15_gram85_run0_eq

def box19921_15_gram85 : Tree 12 := .close 8 0xb251b2312130321021b3b253215353b1
private theorem box19921_15_gram85_checked : box19921_15_gram85.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram84_left = true :=
  Tree.checkToFrom_close_eq box19921_15_gram85_run (by decide +kernel)

private theorem box19921_15_gram86_run : box19921_15_gram84_right.bind (run row19921Orientation.signs 0 0x0) = box19921_15_gram84_right :=
  run_from_zero row19921Orientation.signs 0 box19921_15_gram84_right

private def box19921_15_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram84_right 0 0 3 11 (-82433467535068) false).map Grid.toRows)
private def box19921_15_gram86_left : Option (Grid 12) := box19921_15_gram86_leftRows.map Grid.ofRows
private theorem box19921_15_gram86_left_eq : splitChild? row19921Orientation.signs box19921_15_gram84_right 0 0 3 11 (-82433467535068) false = box19921_15_gram86_left := by decide +kernel

private def box19921_15_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram84_right 0 0 3 11 (-82433467535068) true).map Grid.toRows)
private def box19921_15_gram86_right : Option (Grid 12) := box19921_15_gram86_rightRows.map Grid.ofRows
private theorem box19921_15_gram86_right_eq : splitChild? row19921Orientation.signs box19921_15_gram84_right 0 0 3 11 (-82433467535068) true = box19921_15_gram86_right := by decide +kernel

private def box19921_15_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram86_left.bind (run row19921Orientation.signs 10 0x615221b561a4a173b25365b264a8a3b7a8b3b073))).map Grid.toRows)
private def box19921_15_gram87_run0 : Option (Grid 12) := box19921_15_gram87_run0Rows.map Grid.ofRows
private theorem box19921_15_gram87_run0_eq : (box19921_15_gram86_left.bind (run row19921Orientation.signs 10 0x615221b561a4a173b25365b264a8a3b7a8b3b073)) = box19921_15_gram87_run0 := by decide +kernel

private theorem box19921_15_gram87_run : box19921_15_gram86_left.bind (run row19921Orientation.signs 10 0x615221b561a4a173b25365b264a8a3b7a8b3b073) = box19921_15_gram87_run0 :=
  box19921_15_gram87_run0_eq

private def box19921_15_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram87_run0 0 0 1 11 (110002405984511) false).map Grid.toRows)
private def box19921_15_gram87_left : Option (Grid 12) := box19921_15_gram87_leftRows.map Grid.ofRows
private theorem box19921_15_gram87_left_eq : splitChild? row19921Orientation.signs box19921_15_gram87_run0 0 0 1 11 (110002405984511) false = box19921_15_gram87_left := by decide +kernel

private def box19921_15_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram87_run0 0 0 1 11 (110002405984511) true).map Grid.toRows)
private def box19921_15_gram87_right : Option (Grid 12) := box19921_15_gram87_rightRows.map Grid.ofRows
private theorem box19921_15_gram87_right_eq : splitChild? row19921Orientation.signs box19921_15_gram87_run0 0 0 1 11 (110002405984511) true = box19921_15_gram87_right := by decide +kernel

private def box19921_15_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram87_left.bind (run row19921Orientation.signs 28 0x64b1b2512130321021b561a4b25364b161b2b25161b0b4802130321021b5b253615221303210a1b7a1b521b565b2605260b150b1b251b051))).map Grid.toRows)
private def box19921_15_gram88_run0 : Option (Grid 12) := box19921_15_gram88_run0Rows.map Grid.ofRows
private theorem box19921_15_gram88_run0_eq : (box19921_15_gram87_left.bind (run row19921Orientation.signs 28 0x64b1b2512130321021b561a4b25364b161b2b25161b0b4802130321021b5b253615221303210a1b7a1b521b565b2605260b150b1b251b051)) = box19921_15_gram88_run0 := by decide +kernel

private theorem box19921_15_gram88_run : box19921_15_gram87_left.bind (run row19921Orientation.signs 28 0x64b1b2512130321021b561a4b25364b161b2b25161b0b4802130321021b5b253615221303210a1b7a1b521b565b2605260b150b1b251b051) = box19921_15_gram88_run0 :=
  box19921_15_gram88_run0_eq

private def box19921_15_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram88_run0 0 0 3 11 (-85908514588540) false).map Grid.toRows)
private def box19921_15_gram88_left : Option (Grid 12) := box19921_15_gram88_leftRows.map Grid.ofRows
private theorem box19921_15_gram88_left_eq : splitChild? row19921Orientation.signs box19921_15_gram88_run0 0 0 3 11 (-85908514588540) false = box19921_15_gram88_left := by decide +kernel

private def box19921_15_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram88_run0 0 0 3 11 (-85908514588540) true).map Grid.toRows)
private def box19921_15_gram88_right : Option (Grid 12) := box19921_15_gram88_rightRows.map Grid.ofRows
private theorem box19921_15_gram88_right_eq : splitChild? row19921Orientation.signs box19921_15_gram88_run0 0 0 3 11 (-85908514588540) true = box19921_15_gram88_right := by decide +kernel

private def box19921_15_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram88_left.bind (run row19921Orientation.signs 2 0xa3b7b073))).map Grid.toRows)
private def box19921_15_gram89_run0 : Option (Grid 12) := box19921_15_gram89_run0Rows.map Grid.ofRows
private theorem box19921_15_gram89_run0_eq : (box19921_15_gram88_left.bind (run row19921Orientation.signs 2 0xa3b7b073)) = box19921_15_gram89_run0 := by decide +kernel

private theorem box19921_15_gram89_run : box19921_15_gram88_left.bind (run row19921Orientation.signs 2 0xa3b7b073) = box19921_15_gram89_run0 :=
  box19921_15_gram89_run0_eq

private def box19921_15_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram89_run0 0 0 1 11 (107331538183480) false).map Grid.toRows)
private def box19921_15_gram89_left : Option (Grid 12) := box19921_15_gram89_leftRows.map Grid.ofRows
private theorem box19921_15_gram89_left_eq : splitChild? row19921Orientation.signs box19921_15_gram89_run0 0 0 1 11 (107331538183480) false = box19921_15_gram89_left := by decide +kernel

private def box19921_15_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram89_run0 0 0 1 11 (107331538183480) true).map Grid.toRows)
private def box19921_15_gram89_right : Option (Grid 12) := box19921_15_gram89_rightRows.map Grid.ofRows
private theorem box19921_15_gram89_right_eq : splitChild? row19921Orientation.signs box19921_15_gram89_run0 0 0 1 11 (107331538183480) true = box19921_15_gram89_right := by decide +kernel

private def box19921_15_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram89_left.bind (run row19921Orientation.signs 13 0x7241723071302130321042a621b5a2b372b370b3b25353b1b031))).map Grid.toRows)
private def box19921_15_gram90_run0 : Option (Grid 12) := box19921_15_gram90_run0Rows.map Grid.ofRows
private theorem box19921_15_gram90_run0_eq : (box19921_15_gram89_left.bind (run row19921Orientation.signs 13 0x7241723071302130321042a621b5a2b372b370b3b25353b1b031)) = box19921_15_gram90_run0 := by decide +kernel

private theorem box19921_15_gram90_run : box19921_15_gram89_left.bind (run row19921Orientation.signs 13 0x7241723071302130321042a621b5a2b372b370b3b25353b1b031) = box19921_15_gram90_run0 :=
  box19921_15_gram90_run0_eq

def box19921_15_gram90 : Tree 12 := .close 13 0x7241723071302130321042a621b5a2b372b370b3b25353b1b031
private theorem box19921_15_gram90_checked : box19921_15_gram90.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram89_left = true :=
  Tree.checkToFrom_close_eq box19921_15_gram90_run (by decide +kernel)

private def box19921_15_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram89_right.bind (run row19921Orientation.signs 19 0x54b1b421213042a6a263a25363b26320321021b560b161a464b1b4a1a1b5a5b3a1b3b25353b1))).map Grid.toRows)
private def box19921_15_gram91_run0 : Option (Grid 12) := box19921_15_gram91_run0Rows.map Grid.ofRows
private theorem box19921_15_gram91_run0_eq : (box19921_15_gram89_right.bind (run row19921Orientation.signs 19 0x54b1b421213042a6a263a25363b26320321021b560b161a464b1b4a1a1b5a5b3a1b3b25353b1)) = box19921_15_gram91_run0 := by decide +kernel

private theorem box19921_15_gram91_run : box19921_15_gram89_right.bind (run row19921Orientation.signs 19 0x54b1b421213042a6a263a25363b26320321021b560b161a464b1b4a1a1b5a5b3a1b3b25353b1) = box19921_15_gram91_run0 :=
  box19921_15_gram91_run0_eq

private def box19921_15_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram91_run0 0 0 3 11 (-87646038115276) false).map Grid.toRows)
private def box19921_15_gram91_left : Option (Grid 12) := box19921_15_gram91_leftRows.map Grid.ofRows
private theorem box19921_15_gram91_left_eq : splitChild? row19921Orientation.signs box19921_15_gram91_run0 0 0 3 11 (-87646038115276) false = box19921_15_gram91_left := by decide +kernel

private def box19921_15_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram91_run0 0 0 3 11 (-87646038115276) true).map Grid.toRows)
private def box19921_15_gram91_right : Option (Grid 12) := box19921_15_gram91_rightRows.map Grid.ofRows
private theorem box19921_15_gram91_right_eq : splitChild? row19921Orientation.signs box19921_15_gram91_run0 0 0 3 11 (-87646038115276) true = box19921_15_gram91_right := by decide +kernel

private def box19921_15_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram91_left.bind (run row19921Orientation.signs 32 0x743272413241423143212130321074ba43ba21a472b3a1b3b2a372a342a3a263a24363b1b4a14231b42143212130321043bab4a884b7a3b742a621b561a4a8b3a1b3b253a25353b143b1))).map Grid.toRows)
private def box19921_15_gram92_run0 : Option (Grid 12) := box19921_15_gram92_run0Rows.map Grid.ofRows
private theorem box19921_15_gram92_run0_eq : (box19921_15_gram91_left.bind (run row19921Orientation.signs 32 0x743272413241423143212130321074ba43ba21a472b3a1b3b2a372a342a3a263a24363b1b4a14231b42143212130321043bab4a884b7a3b742a621b561a4a8b3a1b3b253a25353b143b1)) = box19921_15_gram92_run0 := by decide +kernel

private def box19921_15_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram92_run0.bind (run row19921Orientation.signs 5 0x74327241324142314321))).map Grid.toRows)
private def box19921_15_gram92_run32 : Option (Grid 12) := box19921_15_gram92_run32Rows.map Grid.ofRows
private theorem box19921_15_gram92_run32_eq : (box19921_15_gram92_run0.bind (run row19921Orientation.signs 5 0x74327241324142314321)) = box19921_15_gram92_run32 := by decide +kernel

private theorem box19921_15_gram92_run : box19921_15_gram91_left.bind (run row19921Orientation.signs 37 0x743272413241423143212130321074ba43ba21a472b3a1b3b2a372a342a3a263a24363b1b4a14231b42143212130321043bab4a884b7a3b742a621b561a4a8b3a1b3b253a25353b143b1) = box19921_15_gram92_run32 :=
  run_from_eq row19921Orientation.signs 32 5 0x743272413241423143212130321074ba43ba21a472b3a1b3b2a372a342a3a263a24363b1b4a14231b42143212130321043bab4a884b7a3b742a621b561a4a8b3a1b3b253a25353b143b1 box19921_15_gram92_run0_eq (box19921_15_gram92_run32_eq)

def box19921_15_gram92 : Tree 12 := .close 37 0x743272413241423143212130321074ba43ba21a472b3a1b3b2a372a342a3a263a24363b1b4a14231b42143212130321043bab4a884b7a3b742a621b561a4a8b3a1b3b253a25353b143b1
private theorem box19921_15_gram92_checked : box19921_15_gram92.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram91_left = true :=
  Tree.checkToFrom_close_eq box19921_15_gram92_run (by decide +kernel)

private def box19921_15_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram91_right.bind (run row19921Orientation.signs 10 0x43212130321042a621b543a5a5b3a2b3b25353b1))).map Grid.toRows)
private def box19921_15_gram93_run0 : Option (Grid 12) := box19921_15_gram93_run0Rows.map Grid.ofRows
private theorem box19921_15_gram93_run0_eq : (box19921_15_gram91_right.bind (run row19921Orientation.signs 10 0x43212130321042a621b543a5a5b3a2b3b25353b1)) = box19921_15_gram93_run0 := by decide +kernel

private theorem box19921_15_gram93_run : box19921_15_gram91_right.bind (run row19921Orientation.signs 10 0x43212130321042a621b543a5a5b3a2b3b25353b1) = box19921_15_gram93_run0 :=
  box19921_15_gram93_run0_eq

def box19921_15_gram93 : Tree 12 := .close 10 0x43212130321042a621b543a5a5b3a2b3b25353b1
private theorem box19921_15_gram93_checked : box19921_15_gram93.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram91_right = true :=
  Tree.checkToFrom_close_eq box19921_15_gram93_run (by decide +kernel)

def box19921_15_gram91 : Tree 12 := .split 19 0x54b1b421213042a6a263a25363b26320321021b560b161a464b1b4a1a1b5a5b3a1b3b25353b1 3 11 (-87646038115276) box19921_15_gram92 box19921_15_gram93
private theorem box19921_15_gram91_checked : box19921_15_gram91.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram89_right = true :=
  Tree.checkToFrom_split_eq box19921_15_gram91_run box19921_15_gram91_left_eq box19921_15_gram91_right_eq box19921_15_gram92_checked box19921_15_gram93_checked

def box19921_15_gram89 : Tree 12 := .split 2 0xa3b7b073 1 11 (107331538183480) box19921_15_gram90 box19921_15_gram91
private theorem box19921_15_gram89_checked : box19921_15_gram89.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram88_left = true :=
  Tree.checkToFrom_split_eq box19921_15_gram89_run box19921_15_gram89_left_eq box19921_15_gram89_right_eq box19921_15_gram90_checked box19921_15_gram91_checked

private def box19921_15_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram88_right.bind (run row19921Orientation.signs 13 0x72417231723071302130321042a621b5a2b370b3b25353b1b031))).map Grid.toRows)
private def box19921_15_gram94_run0 : Option (Grid 12) := box19921_15_gram94_run0Rows.map Grid.ofRows
private theorem box19921_15_gram94_run0_eq : (box19921_15_gram88_right.bind (run row19921Orientation.signs 13 0x72417231723071302130321042a621b5a2b370b3b25353b1b031)) = box19921_15_gram94_run0 := by decide +kernel

private theorem box19921_15_gram94_run : box19921_15_gram88_right.bind (run row19921Orientation.signs 13 0x72417231723071302130321042a621b5a2b370b3b25353b1b031) = box19921_15_gram94_run0 :=
  box19921_15_gram94_run0_eq

def box19921_15_gram94 : Tree 12 := .close 13 0x72417231723071302130321042a621b5a2b370b3b25353b1b031
private theorem box19921_15_gram94_checked : box19921_15_gram94.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram88_right = true :=
  Tree.checkToFrom_close_eq box19921_15_gram94_run (by decide +kernel)

def box19921_15_gram88 : Tree 12 := .split 28 0x64b1b2512130321021b561a4b25364b161b2b25161b0b4802130321021b5b253615221303210a1b7a1b521b565b2605260b150b1b251b051 3 11 (-85908514588540) box19921_15_gram89 box19921_15_gram94
private theorem box19921_15_gram88_checked : box19921_15_gram88.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram87_left = true :=
  Tree.checkToFrom_split_eq box19921_15_gram88_run box19921_15_gram88_left_eq box19921_15_gram88_right_eq box19921_15_gram89_checked box19921_15_gram94_checked

private def box19921_15_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram87_right.bind (run row19921Orientation.signs 5 0xa1b561a4a5b3a1b3b051))).map Grid.toRows)
private def box19921_15_gram95_run0 : Option (Grid 12) := box19921_15_gram95_run0Rows.map Grid.ofRows
private theorem box19921_15_gram95_run0_eq : (box19921_15_gram87_right.bind (run row19921Orientation.signs 5 0xa1b561a4a5b3a1b3b051)) = box19921_15_gram95_run0 := by decide +kernel

private theorem box19921_15_gram95_run : box19921_15_gram87_right.bind (run row19921Orientation.signs 5 0xa1b561a4a5b3a1b3b051) = box19921_15_gram95_run0 :=
  box19921_15_gram95_run0_eq

private def box19921_15_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram95_run0 0 0 3 11 (-85908514588540) false).map Grid.toRows)
private def box19921_15_gram95_left : Option (Grid 12) := box19921_15_gram95_leftRows.map Grid.ofRows
private theorem box19921_15_gram95_left_eq : splitChild? row19921Orientation.signs box19921_15_gram95_run0 0 0 3 11 (-85908514588540) false = box19921_15_gram95_left := by decide +kernel

private def box19921_15_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram95_run0 0 0 3 11 (-85908514588540) true).map Grid.toRows)
private def box19921_15_gram95_right : Option (Grid 12) := box19921_15_gram95_rightRows.map Grid.ofRows
private theorem box19921_15_gram95_right_eq : splitChild? row19921Orientation.signs box19921_15_gram95_run0 0 0 3 11 (-85908514588540) true = box19921_15_gram95_right := by decide +kernel

private def box19921_15_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram95_left.bind (run row19921Orientation.signs 24 0x61a463b264b1b4a12130321043a721b5a1b3b25361b2b47161b021303210a3b7a1b5a5b371b3605253b160b150b1b031))).map Grid.toRows)
private def box19921_15_gram96_run0 : Option (Grid 12) := box19921_15_gram96_run0Rows.map Grid.ofRows
private theorem box19921_15_gram96_run0_eq : (box19921_15_gram95_left.bind (run row19921Orientation.signs 24 0x61a463b264b1b4a12130321043a721b5a1b3b25361b2b47161b021303210a3b7a1b5a5b371b3605253b160b150b1b031)) = box19921_15_gram96_run0 := by decide +kernel

private theorem box19921_15_gram96_run : box19921_15_gram95_left.bind (run row19921Orientation.signs 24 0x61a463b264b1b4a12130321043a721b5a1b3b25361b2b47161b021303210a3b7a1b5a5b371b3605253b160b150b1b031) = box19921_15_gram96_run0 :=
  box19921_15_gram96_run0_eq

private def box19921_15_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram96_run0 0 0 1 11 (112673273785541) false).map Grid.toRows)
private def box19921_15_gram96_left : Option (Grid 12) := box19921_15_gram96_leftRows.map Grid.ofRows
private theorem box19921_15_gram96_left_eq : splitChild? row19921Orientation.signs box19921_15_gram96_run0 0 0 1 11 (112673273785541) false = box19921_15_gram96_left := by decide +kernel

private def box19921_15_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram96_run0 0 0 1 11 (112673273785541) true).map Grid.toRows)
private def box19921_15_gram96_right : Option (Grid 12) := box19921_15_gram96_rightRows.map Grid.ofRows
private theorem box19921_15_gram96_right_eq : splitChild? row19921Orientation.signs box19921_15_gram96_run0 0 0 1 11 (112673273785541) true = box19921_15_gram96_right := by decide +kernel

private def box19921_15_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram96_left.bind (run row19921Orientation.signs 25 0x42a3423143212130321043ba42a6a263a253b4a1b42121306320321042a6a1b521b5a5b3a263b253a25363b153b160b1b031))).map Grid.toRows)
private def box19921_15_gram97_run0 : Option (Grid 12) := box19921_15_gram97_run0Rows.map Grid.ofRows
private theorem box19921_15_gram97_run0_eq : (box19921_15_gram96_left.bind (run row19921Orientation.signs 25 0x42a3423143212130321043ba42a6a263a253b4a1b42121306320321042a6a1b521b5a5b3a263b253a25363b153b160b1b031)) = box19921_15_gram97_run0 := by decide +kernel

private theorem box19921_15_gram97_run : box19921_15_gram96_left.bind (run row19921Orientation.signs 25 0x42a3423143212130321043ba42a6a263a253b4a1b42121306320321042a6a1b521b5a5b3a263b253a25363b153b160b1b031) = box19921_15_gram97_run0 :=
  box19921_15_gram97_run0_eq

def box19921_15_gram97 : Tree 12 := .close 25 0x42a3423143212130321043ba42a6a263a253b4a1b42121306320321042a6a1b521b5a5b3a263b253a25363b153b160b1b031
private theorem box19921_15_gram97_checked : box19921_15_gram97.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram96_left = true :=
  Tree.checkToFrom_close_eq box19921_15_gram97_run (by decide +kernel)

private def box19921_15_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram96_right.bind (run row19921Orientation.signs 16 0x504254b142b1b4a14031432142a643a5a1b3a263a25354b163b153b150b1b031))).map Grid.toRows)
private def box19921_15_gram98_run0 : Option (Grid 12) := box19921_15_gram98_run0Rows.map Grid.ofRows
private theorem box19921_15_gram98_run0_eq : (box19921_15_gram96_right.bind (run row19921Orientation.signs 16 0x504254b142b1b4a14031432142a643a5a1b3a263a25354b163b153b150b1b031)) = box19921_15_gram98_run0 := by decide +kernel

private theorem box19921_15_gram98_run : box19921_15_gram96_right.bind (run row19921Orientation.signs 16 0x504254b142b1b4a14031432142a643a5a1b3a263a25354b163b153b150b1b031) = box19921_15_gram98_run0 :=
  box19921_15_gram98_run0_eq

def box19921_15_gram98 : Tree 12 := .close 16 0x504254b142b1b4a14031432142a643a5a1b3a263a25354b163b153b150b1b031
private theorem box19921_15_gram98_checked : box19921_15_gram98.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram96_right = true :=
  Tree.checkToFrom_close_eq box19921_15_gram98_run (by decide +kernel)

def box19921_15_gram96 : Tree 12 := .split 24 0x61a463b264b1b4a12130321043a721b5a1b3b25361b2b47161b021303210a3b7a1b5a5b371b3605253b160b150b1b031 1 11 (112673273785541) box19921_15_gram97 box19921_15_gram98
private theorem box19921_15_gram96_checked : box19921_15_gram96.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram95_left = true :=
  Tree.checkToFrom_split_eq box19921_15_gram96_run box19921_15_gram96_left_eq box19921_15_gram96_right_eq box19921_15_gram97_checked box19921_15_gram98_checked

private def box19921_15_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram95_right.bind (run row19921Orientation.signs 19 0x61b261b0b480a1b380736152605260b150b121303210a3b7a1b521b561a487b3a5b3b073b253))).map Grid.toRows)
private def box19921_15_gram99_run0 : Option (Grid 12) := box19921_15_gram99_run0Rows.map Grid.ofRows
private theorem box19921_15_gram99_run0_eq : (box19921_15_gram95_right.bind (run row19921Orientation.signs 19 0x61b261b0b480a1b380736152605260b150b121303210a3b7a1b521b561a487b3a5b3b073b253)) = box19921_15_gram99_run0 := by decide +kernel

private theorem box19921_15_gram99_run : box19921_15_gram95_right.bind (run row19921Orientation.signs 19 0x61b261b0b480a1b380736152605260b150b121303210a3b7a1b521b561a487b3a5b3b073b253) = box19921_15_gram99_run0 :=
  box19921_15_gram99_run0_eq

private def box19921_15_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram99_run0 0 0 1 11 (112673273785541) false).map Grid.toRows)
private def box19921_15_gram99_left : Option (Grid 12) := box19921_15_gram99_leftRows.map Grid.ofRows
private theorem box19921_15_gram99_left_eq : splitChild? row19921Orientation.signs box19921_15_gram99_run0 0 0 1 11 (112673273785541) false = box19921_15_gram99_left := by decide +kernel

private def box19921_15_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram99_run0 0 0 1 11 (112673273785541) true).map Grid.toRows)
private def box19921_15_gram99_right : Option (Grid 12) := box19921_15_gram99_rightRows.map Grid.ofRows
private theorem box19921_15_gram99_right_eq : splitChild? row19921Orientation.signs box19921_15_gram99_run0 0 0 1 11 (112673273785541) true = box19921_15_gram99_right := by decide +kernel

private def box19921_15_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram99_left.bind (run row19921Orientation.signs 19 0xa43242b1b4a1a241423143212130321042a6a1b521b543a5a5b3a2b3b253a25364b154b153b1))).map Grid.toRows)
private def box19921_15_gram100_run0 : Option (Grid 12) := box19921_15_gram100_run0Rows.map Grid.ofRows
private theorem box19921_15_gram100_run0_eq : (box19921_15_gram99_left.bind (run row19921Orientation.signs 19 0xa43242b1b4a1a241423143212130321042a6a1b521b543a5a5b3a2b3b253a25364b154b153b1)) = box19921_15_gram100_run0 := by decide +kernel

private theorem box19921_15_gram100_run : box19921_15_gram99_left.bind (run row19921Orientation.signs 19 0xa43242b1b4a1a241423143212130321042a6a1b521b543a5a5b3a2b3b253a25364b154b153b1) = box19921_15_gram100_run0 :=
  box19921_15_gram100_run0_eq

def box19921_15_gram100 : Tree 12 := .close 19 0xa43242b1b4a1a241423143212130321042a6a1b521b543a5a5b3a2b3b253a25364b154b153b1
private theorem box19921_15_gram100_checked : box19921_15_gram100.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram99_left = true :=
  Tree.checkToFrom_close_eq box19921_15_gram100_run (by decide +kernel)

private def box19921_15_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram99_right.bind (run row19921Orientation.signs 32 0xa543543254b143212130321043ba42a6a263a253b42121306320321042a621b5a263b253a25363b264b163b160b1b4a12130321021b561a4a5b3a1b3b25364b153b1b471b051b031))).map Grid.toRows)
private def box19921_15_gram101_run0 : Option (Grid 12) := box19921_15_gram101_run0Rows.map Grid.ofRows
private theorem box19921_15_gram101_run0_eq : (box19921_15_gram99_right.bind (run row19921Orientation.signs 32 0xa543543254b143212130321043ba42a6a263a253b42121306320321042a621b5a263b253a25363b264b163b160b1b4a12130321021b561a4a5b3a1b3b25364b153b1b471b051b031)) = box19921_15_gram101_run0 := by decide +kernel

private def box19921_15_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram101_run0.bind (run row19921Orientation.signs 4 0xa543543254b14321))).map Grid.toRows)
private def box19921_15_gram101_run32 : Option (Grid 12) := box19921_15_gram101_run32Rows.map Grid.ofRows
private theorem box19921_15_gram101_run32_eq : (box19921_15_gram101_run0.bind (run row19921Orientation.signs 4 0xa543543254b14321)) = box19921_15_gram101_run32 := by decide +kernel

private theorem box19921_15_gram101_run : box19921_15_gram99_right.bind (run row19921Orientation.signs 36 0xa543543254b143212130321043ba42a6a263a253b42121306320321042a621b5a263b253a25363b264b163b160b1b4a12130321021b561a4a5b3a1b3b25364b153b1b471b051b031) = box19921_15_gram101_run32 :=
  run_from_eq row19921Orientation.signs 32 4 0xa543543254b143212130321043ba42a6a263a253b42121306320321042a621b5a263b253a25363b264b163b160b1b4a12130321021b561a4a5b3a1b3b25364b153b1b471b051b031 box19921_15_gram101_run0_eq (box19921_15_gram101_run32_eq)

def box19921_15_gram101 : Tree 12 := .close 36 0xa543543254b143212130321043ba42a6a263a253b42121306320321042a621b5a263b253a25363b264b163b160b1b4a12130321021b561a4a5b3a1b3b25364b153b1b471b051b031
private theorem box19921_15_gram101_checked : box19921_15_gram101.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram99_right = true :=
  Tree.checkToFrom_close_eq box19921_15_gram101_run (by decide +kernel)

def box19921_15_gram99 : Tree 12 := .split 19 0x61b261b0b480a1b380736152605260b150b121303210a3b7a1b521b561a487b3a5b3b073b253 1 11 (112673273785541) box19921_15_gram100 box19921_15_gram101
private theorem box19921_15_gram99_checked : box19921_15_gram99.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram95_right = true :=
  Tree.checkToFrom_split_eq box19921_15_gram99_run box19921_15_gram99_left_eq box19921_15_gram99_right_eq box19921_15_gram100_checked box19921_15_gram101_checked

def box19921_15_gram95 : Tree 12 := .split 5 0xa1b561a4a5b3a1b3b051 3 11 (-85908514588540) box19921_15_gram96 box19921_15_gram99
private theorem box19921_15_gram95_checked : box19921_15_gram95.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram87_right = true :=
  Tree.checkToFrom_split_eq box19921_15_gram95_run box19921_15_gram95_left_eq box19921_15_gram95_right_eq box19921_15_gram96_checked box19921_15_gram99_checked

def box19921_15_gram87 : Tree 12 := .split 10 0x615221b561a4a173b25365b264a8a3b7a8b3b073 1 11 (110002405984511) box19921_15_gram88 box19921_15_gram95
private theorem box19921_15_gram87_checked : box19921_15_gram87.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram86_left = true :=
  Tree.checkToFrom_split_eq box19921_15_gram87_run box19921_15_gram87_left_eq box19921_15_gram87_right_eq box19921_15_gram88_checked box19921_15_gram95_checked

private def box19921_15_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram86_right.bind (run row19921Orientation.signs 20 0x2130321021b561a461b26152a173b25365b2b251b4802130321064a8a3b7a1b521b5a8b3a5b3b253))).map Grid.toRows)
private def box19921_15_gram102_run0 : Option (Grid 12) := box19921_15_gram102_run0Rows.map Grid.ofRows
private theorem box19921_15_gram102_run0_eq : (box19921_15_gram86_right.bind (run row19921Orientation.signs 20 0x2130321021b561a461b26152a173b25365b2b251b4802130321064a8a3b7a1b521b5a8b3a5b3b253)) = box19921_15_gram102_run0 := by decide +kernel

private theorem box19921_15_gram102_run : box19921_15_gram86_right.bind (run row19921Orientation.signs 20 0x2130321021b561a461b26152a173b25365b2b251b4802130321064a8a3b7a1b521b5a8b3a5b3b253) = box19921_15_gram102_run0 :=
  box19921_15_gram102_run0_eq

private def box19921_15_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram102_run0 0 0 1 11 (110002405984511) false).map Grid.toRows)
private def box19921_15_gram102_left : Option (Grid 12) := box19921_15_gram102_leftRows.map Grid.ofRows
private theorem box19921_15_gram102_left_eq : splitChild? row19921Orientation.signs box19921_15_gram102_run0 0 0 1 11 (110002405984511) false = box19921_15_gram102_left := by decide +kernel

private def box19921_15_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_15_gram102_run0 0 0 1 11 (110002405984511) true).map Grid.toRows)
private def box19921_15_gram102_right : Option (Grid 12) := box19921_15_gram102_rightRows.map Grid.ofRows
private theorem box19921_15_gram102_right_eq : splitChild? row19921Orientation.signs box19921_15_gram102_run0 0 0 1 11 (110002405984511) true = box19921_15_gram102_right := by decide +kernel

private def box19921_15_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram102_left.bind (run row19921Orientation.signs 9 0x50212130321021b3b25353b150b1b251b031))).map Grid.toRows)
private def box19921_15_gram103_run0 : Option (Grid 12) := box19921_15_gram103_run0Rows.map Grid.ofRows
private theorem box19921_15_gram103_run0_eq : (box19921_15_gram102_left.bind (run row19921Orientation.signs 9 0x50212130321021b3b25353b150b1b251b031)) = box19921_15_gram103_run0 := by decide +kernel

private theorem box19921_15_gram103_run : box19921_15_gram102_left.bind (run row19921Orientation.signs 9 0x50212130321021b3b25353b150b1b251b031) = box19921_15_gram103_run0 :=
  box19921_15_gram103_run0_eq

def box19921_15_gram103 : Tree 12 := .close 9 0x50212130321021b3b25353b150b1b251b031
private theorem box19921_15_gram103_checked : box19921_15_gram103.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram102_left = true :=
  Tree.checkToFrom_close_eq box19921_15_gram103_run (by decide +kernel)

private def box19921_15_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram102_right.bind (run row19921Orientation.signs 16 0x84b3b4a384a3b42143212130321042a621b543a5a5b3a2b3b25364b153b1b251))).map Grid.toRows)
private def box19921_15_gram104_run0 : Option (Grid 12) := box19921_15_gram104_run0Rows.map Grid.ofRows
private theorem box19921_15_gram104_run0_eq : (box19921_15_gram102_right.bind (run row19921Orientation.signs 16 0x84b3b4a384a3b42143212130321042a621b543a5a5b3a2b3b25364b153b1b251)) = box19921_15_gram104_run0 := by decide +kernel

private theorem box19921_15_gram104_run : box19921_15_gram102_right.bind (run row19921Orientation.signs 16 0x84b3b4a384a3b42143212130321042a621b543a5a5b3a2b3b25364b153b1b251) = box19921_15_gram104_run0 :=
  box19921_15_gram104_run0_eq

def box19921_15_gram104 : Tree 12 := .close 16 0x84b3b4a384a3b42143212130321042a621b543a5a5b3a2b3b25364b153b1b251
private theorem box19921_15_gram104_checked : box19921_15_gram104.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram102_right = true :=
  Tree.checkToFrom_close_eq box19921_15_gram104_run (by decide +kernel)

def box19921_15_gram102 : Tree 12 := .split 20 0x2130321021b561a461b26152a173b25365b2b251b4802130321064a8a3b7a1b521b5a8b3a5b3b253 1 11 (110002405984511) box19921_15_gram103 box19921_15_gram104
private theorem box19921_15_gram102_checked : box19921_15_gram102.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram86_right = true :=
  Tree.checkToFrom_split_eq box19921_15_gram102_run box19921_15_gram102_left_eq box19921_15_gram102_right_eq box19921_15_gram103_checked box19921_15_gram104_checked

def box19921_15_gram86 : Tree 12 := .split 0 0x0 3 11 (-82433467535068) box19921_15_gram87 box19921_15_gram102
private theorem box19921_15_gram86_checked : box19921_15_gram86.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram84_right = true :=
  Tree.checkToFrom_split_eq box19921_15_gram86_run box19921_15_gram86_left_eq box19921_15_gram86_right_eq box19921_15_gram87_checked box19921_15_gram102_checked

def box19921_15_gram84 : Tree 12 := .split 4 0x70a3a3b7a0b3b073 1 11 (104660670382450) box19921_15_gram85 box19921_15_gram86
private theorem box19921_15_gram84_checked : box19921_15_gram84.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram83_left = true :=
  Tree.checkToFrom_split_eq box19921_15_gram84_run box19921_15_gram84_left_eq box19921_15_gram84_right_eq box19921_15_gram85_checked box19921_15_gram86_checked

private def box19921_15_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_15_gram83_right.bind (run row19921Orientation.signs 10 0xb251b231b1302130321021b5b083b25353b1b031))).map Grid.toRows)
private def box19921_15_gram105_run0 : Option (Grid 12) := box19921_15_gram105_run0Rows.map Grid.ofRows
private theorem box19921_15_gram105_run0_eq : (box19921_15_gram83_right.bind (run row19921Orientation.signs 10 0xb251b231b1302130321021b5b083b25353b1b031)) = box19921_15_gram105_run0 := by decide +kernel

private theorem box19921_15_gram105_run : box19921_15_gram83_right.bind (run row19921Orientation.signs 10 0xb251b231b1302130321021b5b083b25353b1b031) = box19921_15_gram105_run0 :=
  box19921_15_gram105_run0_eq

def box19921_15_gram105 : Tree 12 := .close 10 0xb251b231b1302130321021b5b083b25353b1b031
private theorem box19921_15_gram105_checked : box19921_15_gram105.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram83_right = true :=
  Tree.checkToFrom_close_eq box19921_15_gram105_run (by decide +kernel)

def box19921_15_gram83 : Tree 12 := .split 4 0xa05170b842b1b051 3 11 (-75483373428124) box19921_15_gram84 box19921_15_gram105
private theorem box19921_15_gram83_checked : box19921_15_gram83.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram81_right = true :=
  Tree.checkToFrom_split_eq box19921_15_gram83_run box19921_15_gram83_left_eq box19921_15_gram83_right_eq box19921_15_gram84_checked box19921_15_gram105_checked

def box19921_15_gram81 : Tree 12 := .split 24 0x21303210b3a8a8b7a1b521b587b3b2532130321021b5a5b3b25321303210b3a8a8b7a3b72130321063b821b587b3b253 1 11 (93977199178329) box19921_15_gram82 box19921_15_gram83
theorem box19921_15_gram81_checked : box19921_15_gram81.checkToFrom row19921Orientation.signs (fun _ => false) box19921_15_gram3_right = true :=
  Tree.checkToFrom_split_eq box19921_15_gram81_run box19921_15_gram81_left_eq box19921_15_gram81_right_eq box19921_15_gram82_checked box19921_15_gram83_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
