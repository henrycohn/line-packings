module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11394Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11394Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11394 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11394_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11394Pattern row11394Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box11394_14_start : Option (Grid 12) := box11394_14_startRows.map Grid.ofRows
private theorem box11394_14_start_eq : (some (angleStart row11394Pattern row11394Cuts (208959985835573, 209329421742506))) = box11394_14_start := by decide +kernel

private def box11394_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_14_start.bind (run row11394Orientation.signs 18 0x4031b4a98143a4b9b4a9a2b6b2764381a4b9b384a3849384a1848143b372a3726372b072))).map Grid.toRows)
private def box11394_14_gram0_run0 : Option (Grid 12) := box11394_14_gram0_run0Rows.map Grid.ofRows
private theorem box11394_14_gram0_run0_eq : (box11394_14_start.bind (run row11394Orientation.signs 18 0x4031b4a98143a4b9b4a9a2b6b2764381a4b9b384a3849384a1848143b372a3726372b072)) = box11394_14_gram0_run0 := by decide +kernel

private theorem box11394_14_gram0_run : box11394_14_start.bind (run row11394Orientation.signs 18 0x4031b4a98143a4b9b4a9a2b6b2764381a4b9b384a3849384a1848143b372a3726372b072) = box11394_14_gram0_run0 :=
  box11394_14_gram0_run0_eq

private def box11394_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_14_gram0_run0 0 0 5 11 (-98280749744206) false).map Grid.toRows)
private def box11394_14_gram0_left : Option (Grid 12) := box11394_14_gram0_leftRows.map Grid.ofRows
private theorem box11394_14_gram0_left_eq : splitChild? row11394Orientation.signs box11394_14_gram0_run0 0 0 5 11 (-98280749744206) false = box11394_14_gram0_left := by decide +kernel

private def box11394_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_14_gram0_run0 0 0 5 11 (-98280749744206) true).map Grid.toRows)
private def box11394_14_gram0_right : Option (Grid 12) := box11394_14_gram0_rightRows.map Grid.ofRows
private theorem box11394_14_gram0_right_eq : splitChild? row11394Orientation.signs box11394_14_gram0_run0 0 0 5 11 (-98280749744206) true = box11394_14_gram0_right := by decide +kernel

private def box11394_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_14_gram0_left.bind (run row11394Orientation.signs 2 0x425353b8))).map Grid.toRows)
private def box11394_14_gram1_run0 : Option (Grid 12) := box11394_14_gram1_run0Rows.map Grid.ofRows
private theorem box11394_14_gram1_run0_eq : (box11394_14_gram0_left.bind (run row11394Orientation.signs 2 0x425353b8)) = box11394_14_gram1_run0 := by decide +kernel

private theorem box11394_14_gram1_run : box11394_14_gram0_left.bind (run row11394Orientation.signs 2 0x425353b8) = box11394_14_gram1_run0 :=
  box11394_14_gram1_run0_eq

private def box11394_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_14_gram1_run0 0 0 5 10 (87692257526252) false).map Grid.toRows)
private def box11394_14_gram1_left : Option (Grid 12) := box11394_14_gram1_leftRows.map Grid.ofRows
private theorem box11394_14_gram1_left_eq : splitChild? row11394Orientation.signs box11394_14_gram1_run0 0 0 5 10 (87692257526252) false = box11394_14_gram1_left := by decide +kernel

private def box11394_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_14_gram1_run0 0 0 5 10 (87692257526252) true).map Grid.toRows)
private def box11394_14_gram1_right : Option (Grid 12) := box11394_14_gram1_rightRows.map Grid.ofRows
private theorem box11394_14_gram1_right_eq : splitChild? row11394Orientation.signs box11394_14_gram1_run0 0 0 5 10 (87692257526252) true = box11394_14_gram1_right := by decide +kernel

private def box11394_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_14_gram1_left.bind (run row11394Orientation.signs 32 0x3241403140212140213043203241403121304320324140312130432032414031213043203241403121304320324140312130432032414031213043203241213032412130))).map Grid.toRows)
private def box11394_14_gram2_run0 : Option (Grid 12) := box11394_14_gram2_run0Rows.map Grid.ofRows
private theorem box11394_14_gram2_run0_eq : (box11394_14_gram1_left.bind (run row11394Orientation.signs 32 0x3241403140212140213043203241403121304320324140312130432032414031213043203241403121304320324140312130432032414031213043203241213032412130)) = box11394_14_gram2_run0 := by decide +kernel

private def box11394_14_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_14_gram2_run0.bind (run row11394Orientation.signs 2 0x32414031))).map Grid.toRows)
private def box11394_14_gram2_run32 : Option (Grid 12) := box11394_14_gram2_run32Rows.map Grid.ofRows
private theorem box11394_14_gram2_run32_eq : (box11394_14_gram2_run0.bind (run row11394Orientation.signs 2 0x32414031)) = box11394_14_gram2_run32 := by decide +kernel

private theorem box11394_14_gram2_run : box11394_14_gram1_left.bind (run row11394Orientation.signs 34 0x3241403140212140213043203241403121304320324140312130432032414031213043203241403121304320324140312130432032414031213043203241213032412130) = box11394_14_gram2_run32 :=
  run_from_eq row11394Orientation.signs 32 2 0x3241403140212140213043203241403121304320324140312130432032414031213043203241403121304320324140312130432032414031213043203241213032412130 box11394_14_gram2_run0_eq (box11394_14_gram2_run32_eq)

private def box11394_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_14_gram2_run32 0 0 5 11 (-130631161790932) false).map Grid.toRows)
private def box11394_14_gram2_left : Option (Grid 12) := box11394_14_gram2_leftRows.map Grid.ofRows
private theorem box11394_14_gram2_left_eq : splitChild? row11394Orientation.signs box11394_14_gram2_run32 0 0 5 11 (-130631161790932) false = box11394_14_gram2_left := by decide +kernel

private def box11394_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_14_gram2_run32 0 0 5 11 (-130631161790932) true).map Grid.toRows)
private def box11394_14_gram2_right : Option (Grid 12) := box11394_14_gram2_rightRows.map Grid.ofRows
private theorem box11394_14_gram2_right_eq : splitChild? row11394Orientation.signs box11394_14_gram2_run32 0 0 5 11 (-130631161790932) true = box11394_14_gram2_right := by decide +kernel

private def box11394_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_14_gram2_left.bind (run row11394Orientation.signs 5 0x32a8a2b6b2a6a2b582b5))).map Grid.toRows)
private def box11394_14_gram3_run0 : Option (Grid 12) := box11394_14_gram3_run0Rows.map Grid.ofRows
private theorem box11394_14_gram3_run0_eq : (box11394_14_gram2_left.bind (run row11394Orientation.signs 5 0x32a8a2b6b2a6a2b582b5)) = box11394_14_gram3_run0 := by decide +kernel

private theorem box11394_14_gram3_run : box11394_14_gram2_left.bind (run row11394Orientation.signs 5 0x32a8a2b6b2a6a2b582b5) = box11394_14_gram3_run0 :=
  box11394_14_gram3_run0_eq

def box11394_14_gram3 : Tree 12 := .close 5 0x32a8a2b6b2a6a2b582b5
private theorem box11394_14_gram3_checked : box11394_14_gram3.checkToFrom row11394Orientation.signs (fun _ => false) box11394_14_gram2_left = true :=
  Tree.checkToFrom_close_eq box11394_14_gram3_run (by decide +kernel)

private def box11394_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_14_gram2_right.bind (run row11394Orientation.signs 13 0xb4a9a47574b5b4a9a47574b5b4a9a47574b5b4a9a47574b54210))).map Grid.toRows)
private def box11394_14_gram4_run0 : Option (Grid 12) := box11394_14_gram4_run0Rows.map Grid.ofRows
private theorem box11394_14_gram4_run0_eq : (box11394_14_gram2_right.bind (run row11394Orientation.signs 13 0xb4a9a47574b5b4a9a47574b5b4a9a47574b5b4a9a47574b54210)) = box11394_14_gram4_run0 := by decide +kernel

private theorem box11394_14_gram4_run : box11394_14_gram2_right.bind (run row11394Orientation.signs 13 0xb4a9a47574b5b4a9a47574b5b4a9a47574b5b4a9a47574b54210) = box11394_14_gram4_run0 :=
  box11394_14_gram4_run0_eq

private def box11394_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_14_gram4_run0 0 0 5 10 (58235309892481) false).map Grid.toRows)
private def box11394_14_gram4_left : Option (Grid 12) := box11394_14_gram4_leftRows.map Grid.ofRows
private theorem box11394_14_gram4_left_eq : splitChild? row11394Orientation.signs box11394_14_gram4_run0 0 0 5 10 (58235309892481) false = box11394_14_gram4_left := by decide +kernel

private def box11394_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_14_gram4_run0 0 0 5 10 (58235309892481) true).map Grid.toRows)
private def box11394_14_gram4_right : Option (Grid 12) := box11394_14_gram4_rightRows.map Grid.ofRows
private theorem box11394_14_gram4_right_eq : splitChild? row11394Orientation.signs box11394_14_gram4_run0 0 0 5 10 (58235309892481) true = box11394_14_gram4_right := by decide +kernel

private def box11394_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_14_gram4_left.bind (run row11394Orientation.signs 5 0x827350b887a5a085b084))).map Grid.toRows)
private def box11394_14_gram5_run0 : Option (Grid 12) := box11394_14_gram5_run0Rows.map Grid.ofRows
private theorem box11394_14_gram5_run0_eq : (box11394_14_gram4_left.bind (run row11394Orientation.signs 5 0x827350b887a5a085b084)) = box11394_14_gram5_run0 := by decide +kernel

private theorem box11394_14_gram5_run : box11394_14_gram4_left.bind (run row11394Orientation.signs 5 0x827350b887a5a085b084) = box11394_14_gram5_run0 :=
  box11394_14_gram5_run0_eq

private def box11394_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_14_gram5_run0 0 0 5 11 (-114455955767569) false).map Grid.toRows)
private def box11394_14_gram5_left : Option (Grid 12) := box11394_14_gram5_leftRows.map Grid.ofRows
private theorem box11394_14_gram5_left_eq : splitChild? row11394Orientation.signs box11394_14_gram5_run0 0 0 5 11 (-114455955767569) false = box11394_14_gram5_left := by decide +kernel

private def box11394_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_14_gram5_run0 0 0 5 11 (-114455955767569) true).map Grid.toRows)
private def box11394_14_gram5_right : Option (Grid 12) := box11394_14_gram5_rightRows.map Grid.ofRows
private theorem box11394_14_gram5_right_eq : splitChild? row11394Orientation.signs box11394_14_gram5_run0 0 0 5 11 (-114455955767569) true = box11394_14_gram5_right := by decide +kernel

private def box11394_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_14_gram5_left.bind (run row11394Orientation.signs 24 0x209690b560a5a08550a49254b054a0549054a043908295ba65ba92baa4b950b8a2b692b6b2a6a2b582b5a0b5b485b085))).map Grid.toRows)
private def box11394_14_gram6_run0 : Option (Grid 12) := box11394_14_gram6_run0Rows.map Grid.ofRows
private theorem box11394_14_gram6_run0_eq : (box11394_14_gram5_left.bind (run row11394Orientation.signs 24 0x209690b560a5a08550a49254b054a0549054a043908295ba65ba92baa4b950b8a2b692b6b2a6a2b582b5a0b5b485b085)) = box11394_14_gram6_run0 := by decide +kernel

private theorem box11394_14_gram6_run : box11394_14_gram5_left.bind (run row11394Orientation.signs 24 0x209690b560a5a08550a49254b054a0549054a043908295ba65ba92baa4b950b8a2b692b6b2a6a2b582b5a0b5b485b085) = box11394_14_gram6_run0 :=
  box11394_14_gram6_run0_eq

def box11394_14_gram6 : Tree 12 := .close 24 0x209690b560a5a08550a49254b054a0549054a043908295ba65ba92baa4b950b8a2b692b6b2a6a2b582b5a0b5b485b085
private theorem box11394_14_gram6_checked : box11394_14_gram6.checkToFrom row11394Orientation.signs (fun _ => false) box11394_14_gram5_left = true :=
  Tree.checkToFrom_close_eq box11394_14_gram6_run (by decide +kernel)

private def box11394_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_14_gram5_right.bind (run row11394Orientation.signs 23 0x92a6a2969254958092baa2b950b8a2b6b296b0849254958092bab4a9a2b692b6b285a4759054827395ba87b574b5))).map Grid.toRows)
private def box11394_14_gram7_run0 : Option (Grid 12) := box11394_14_gram7_run0Rows.map Grid.ofRows
private theorem box11394_14_gram7_run0_eq : (box11394_14_gram5_right.bind (run row11394Orientation.signs 23 0x92a6a2969254958092baa2b950b8a2b6b296b0849254958092bab4a9a2b692b6b285a4759054827395ba87b574b5)) = box11394_14_gram7_run0 := by decide +kernel

private theorem box11394_14_gram7_run : box11394_14_gram5_right.bind (run row11394Orientation.signs 23 0x92a6a2969254958092baa2b950b8a2b6b296b0849254958092bab4a9a2b692b6b285a4759054827395ba87b574b5) = box11394_14_gram7_run0 :=
  box11394_14_gram7_run0_eq

def box11394_14_gram7 : Tree 12 := .close 23 0x92a6a2969254958092baa2b950b8a2b6b296b0849254958092bab4a9a2b692b6b285a4759054827395ba87b574b5
private theorem box11394_14_gram7_checked : box11394_14_gram7.checkToFrom row11394Orientation.signs (fun _ => false) box11394_14_gram5_right = true :=
  Tree.checkToFrom_close_eq box11394_14_gram7_run (by decide +kernel)

def box11394_14_gram5 : Tree 12 := .split 5 0x827350b887a5a085b084 5 11 (-114455955767569) box11394_14_gram6 box11394_14_gram7
private theorem box11394_14_gram5_checked : box11394_14_gram5.checkToFrom row11394Orientation.signs (fun _ => false) box11394_14_gram4_left = true :=
  Tree.checkToFrom_split_eq box11394_14_gram5_run box11394_14_gram5_left_eq box11394_14_gram5_right_eq box11394_14_gram6_checked box11394_14_gram7_checked

private def box11394_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_14_gram4_right.bind (run row11394Orientation.signs 13 0xb4a9b47574a2a45242baa4b9b4a9a2b6b2a6a2b5b4a574a5a475))).map Grid.toRows)
private def box11394_14_gram8_run0 : Option (Grid 12) := box11394_14_gram8_run0Rows.map Grid.ofRows
private theorem box11394_14_gram8_run0_eq : (box11394_14_gram4_right.bind (run row11394Orientation.signs 13 0xb4a9b47574a2a45242baa4b9b4a9a2b6b2a6a2b5b4a574a5a475)) = box11394_14_gram8_run0 := by decide +kernel

private theorem box11394_14_gram8_run : box11394_14_gram4_right.bind (run row11394Orientation.signs 13 0xb4a9b47574a2a45242baa4b9b4a9a2b6b2a6a2b5b4a574a5a475) = box11394_14_gram8_run0 :=
  box11394_14_gram8_run0_eq

def box11394_14_gram8 : Tree 12 := .close 13 0xb4a9b47574a2a45242baa4b9b4a9a2b6b2a6a2b5b4a574a5a475
private theorem box11394_14_gram8_checked : box11394_14_gram8.checkToFrom row11394Orientation.signs (fun _ => false) box11394_14_gram4_right = true :=
  Tree.checkToFrom_close_eq box11394_14_gram8_run (by decide +kernel)

def box11394_14_gram4 : Tree 12 := .split 13 0xb4a9a47574b5b4a9a47574b5b4a9a47574b5b4a9a47574b54210 5 10 (58235309892481) box11394_14_gram5 box11394_14_gram8
private theorem box11394_14_gram4_checked : box11394_14_gram4.checkToFrom row11394Orientation.signs (fun _ => false) box11394_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box11394_14_gram4_run box11394_14_gram4_left_eq box11394_14_gram4_right_eq box11394_14_gram5_checked box11394_14_gram8_checked

def box11394_14_gram2 : Tree 12 := .split 34 0x3241403140212140213043203241403121304320324140312130432032414031213043203241403121304320324140312130432032414031213043203241213032412130 5 11 (-130631161790932) box11394_14_gram3 box11394_14_gram4
private theorem box11394_14_gram2_checked : box11394_14_gram2.checkToFrom row11394Orientation.signs (fun _ => false) box11394_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box11394_14_gram2_run box11394_14_gram2_left_eq box11394_14_gram2_right_eq box11394_14_gram3_checked box11394_14_gram4_checked

private def box11394_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_14_gram1_right.bind (run row11394Orientation.signs 3 0xa2b6b2a6a2b5))).map Grid.toRows)
private def box11394_14_gram9_run0 : Option (Grid 12) := box11394_14_gram9_run0Rows.map Grid.ofRows
private theorem box11394_14_gram9_run0_eq : (box11394_14_gram1_right.bind (run row11394Orientation.signs 3 0xa2b6b2a6a2b5)) = box11394_14_gram9_run0 := by decide +kernel

private theorem box11394_14_gram9_run : box11394_14_gram1_right.bind (run row11394Orientation.signs 3 0xa2b6b2a6a2b5) = box11394_14_gram9_run0 :=
  box11394_14_gram9_run0_eq

def box11394_14_gram9 : Tree 12 := .close 3 0xa2b6b2a6a2b5
private theorem box11394_14_gram9_checked : box11394_14_gram9.checkToFrom row11394Orientation.signs (fun _ => false) box11394_14_gram1_right = true :=
  Tree.checkToFrom_close_eq box11394_14_gram9_run (by decide +kernel)

def box11394_14_gram1 : Tree 12 := .split 2 0x425353b8 5 10 (87692257526252) box11394_14_gram2 box11394_14_gram9
private theorem box11394_14_gram1_checked : box11394_14_gram1.checkToFrom row11394Orientation.signs (fun _ => false) box11394_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box11394_14_gram1_run box11394_14_gram1_left_eq box11394_14_gram1_right_eq box11394_14_gram2_checked box11394_14_gram9_checked

private theorem box11394_14_gram10_run : box11394_14_gram0_right.bind (run row11394Orientation.signs 0 0x0) = box11394_14_gram0_right :=
  run_from_zero row11394Orientation.signs 0 box11394_14_gram0_right

private def box11394_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_14_gram0_right 0 0 5 10 (97999407865597) false).map Grid.toRows)
private def box11394_14_gram10_left : Option (Grid 12) := box11394_14_gram10_leftRows.map Grid.ofRows
private theorem box11394_14_gram10_left_eq : splitChild? row11394Orientation.signs box11394_14_gram0_right 0 0 5 10 (97999407865597) false = box11394_14_gram10_left := by decide +kernel

private def box11394_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_14_gram0_right 0 0 5 10 (97999407865597) true).map Grid.toRows)
private def box11394_14_gram10_right : Option (Grid 12) := box11394_14_gram10_rightRows.map Grid.ofRows
private theorem box11394_14_gram10_right_eq : splitChild? row11394Orientation.signs box11394_14_gram0_right 0 0 5 10 (97999407865597) true = box11394_14_gram10_right := by decide +kernel

private theorem box11394_14_gram11_run : box11394_14_gram10_left.bind (run row11394Orientation.signs 0 0x0) = box11394_14_gram10_left :=
  run_from_zero row11394Orientation.signs 0 box11394_14_gram10_left

private def box11394_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_14_gram10_left 0 0 5 11 (-63529556001458) false).map Grid.toRows)
private def box11394_14_gram11_left : Option (Grid 12) := box11394_14_gram11_leftRows.map Grid.ofRows
private theorem box11394_14_gram11_left_eq : splitChild? row11394Orientation.signs box11394_14_gram10_left 0 0 5 11 (-63529556001458) false = box11394_14_gram11_left := by decide +kernel

private def box11394_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_14_gram10_left 0 0 5 11 (-63529556001458) true).map Grid.toRows)
private def box11394_14_gram11_right : Option (Grid 12) := box11394_14_gram11_rightRows.map Grid.ofRows
private theorem box11394_14_gram11_right_eq : splitChild? row11394Orientation.signs box11394_14_gram10_left 0 0 5 11 (-63529556001458) true = box11394_14_gram11_right := by decide +kernel

private theorem box11394_14_gram12_run : box11394_14_gram11_left.bind (run row11394Orientation.signs 0 0x0) = box11394_14_gram11_left :=
  run_from_zero row11394Orientation.signs 0 box11394_14_gram11_left

private def box11394_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_14_gram11_left 0 0 5 10 (63388885062153) false).map Grid.toRows)
private def box11394_14_gram12_left : Option (Grid 12) := box11394_14_gram12_leftRows.map Grid.ofRows
private theorem box11394_14_gram12_left_eq : splitChild? row11394Orientation.signs box11394_14_gram11_left 0 0 5 10 (63388885062153) false = box11394_14_gram12_left := by decide +kernel

private def box11394_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_14_gram11_left 0 0 5 10 (63388885062153) true).map Grid.toRows)
private def box11394_14_gram12_right : Option (Grid 12) := box11394_14_gram12_rightRows.map Grid.ofRows
private theorem box11394_14_gram12_right_eq : splitChild? row11394Orientation.signs box11394_14_gram11_left 0 0 5 10 (63388885062153) true = box11394_14_gram12_right := by decide +kernel

private theorem box11394_14_gram13_run : box11394_14_gram12_left.bind (run row11394Orientation.signs 0 0x0) = box11394_14_gram12_left :=
  run_from_zero row11394Orientation.signs 0 box11394_14_gram12_left

private def box11394_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_14_gram12_left 0 0 5 11 (-80905152872832) false).map Grid.toRows)
private def box11394_14_gram13_left : Option (Grid 12) := box11394_14_gram13_leftRows.map Grid.ofRows
private theorem box11394_14_gram13_left_eq : splitChild? row11394Orientation.signs box11394_14_gram12_left 0 0 5 11 (-80905152872832) false = box11394_14_gram13_left := by decide +kernel

private def box11394_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_14_gram12_left 0 0 5 11 (-80905152872832) true).map Grid.toRows)
private def box11394_14_gram13_right : Option (Grid 12) := box11394_14_gram13_rightRows.map Grid.ofRows
private theorem box11394_14_gram13_right_eq : splitChild? row11394Orientation.signs box11394_14_gram12_left 0 0 5 11 (-80905152872832) true = box11394_14_gram13_right := by decide +kernel

private def box11394_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_14_gram13_left.bind (run row11394Orientation.signs 2 0x53b8b085))).map Grid.toRows)
private def box11394_14_gram14_run0 : Option (Grid 12) := box11394_14_gram14_run0Rows.map Grid.ofRows
private theorem box11394_14_gram14_run0_eq : (box11394_14_gram13_left.bind (run row11394Orientation.signs 2 0x53b8b085)) = box11394_14_gram14_run0 := by decide +kernel

private theorem box11394_14_gram14_run : box11394_14_gram13_left.bind (run row11394Orientation.signs 2 0x53b8b085) = box11394_14_gram14_run0 :=
  box11394_14_gram14_run0_eq

private def box11394_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_14_gram14_run0 0 0 5 10 (46083623660431) false).map Grid.toRows)
private def box11394_14_gram14_left : Option (Grid 12) := box11394_14_gram14_leftRows.map Grid.ofRows
private theorem box11394_14_gram14_left_eq : splitChild? row11394Orientation.signs box11394_14_gram14_run0 0 0 5 10 (46083623660431) false = box11394_14_gram14_left := by decide +kernel

private def box11394_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_14_gram14_run0 0 0 5 10 (46083623660431) true).map Grid.toRows)
private def box11394_14_gram14_right : Option (Grid 12) := box11394_14_gram14_rightRows.map Grid.ofRows
private theorem box11394_14_gram14_right_eq : splitChild? row11394Orientation.signs box11394_14_gram14_run0 0 0 5 10 (46083623660431) true = box11394_14_gram14_right := by decide +kernel

private def box11394_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_14_gram14_left.bind (run row11394Orientation.signs 32 0x70657694659495849764956464937692938263829862865264529321918093502130432064ba42b890b850b832a8b0988296928697b574b564b598a586a576a5b495b2859085a2659254915490548273425395ba65ba50b853a887a574a582a532a5b084))).map Grid.toRows)
private def box11394_14_gram15_run0 : Option (Grid 12) := box11394_14_gram15_run0Rows.map Grid.ofRows
private theorem box11394_14_gram15_run0_eq : (box11394_14_gram14_left.bind (run row11394Orientation.signs 32 0x70657694659495849764956464937692938263829862865264529321918093502130432064ba42b890b850b832a8b0988296928697b574b564b598a586a576a5b495b2859085a2659254915490548273425395ba65ba50b853a887a574a582a532a5b084)) = box11394_14_gram15_run0 := by decide +kernel

private def box11394_14_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_14_gram15_run0.bind (run row11394Orientation.signs 18 0x706576946594958497649564649376929382638298628652645293219180935021304320))).map Grid.toRows)
private def box11394_14_gram15_run32 : Option (Grid 12) := box11394_14_gram15_run32Rows.map Grid.ofRows
private theorem box11394_14_gram15_run32_eq : (box11394_14_gram15_run0.bind (run row11394Orientation.signs 18 0x706576946594958497649564649376929382638298628652645293219180935021304320)) = box11394_14_gram15_run32 := by decide +kernel

private theorem box11394_14_gram15_run : box11394_14_gram14_left.bind (run row11394Orientation.signs 50 0x70657694659495849764956464937692938263829862865264529321918093502130432064ba42b890b850b832a8b0988296928697b574b564b598a586a576a5b495b2859085a2659254915490548273425395ba65ba50b853a887a574a582a532a5b084) = box11394_14_gram15_run32 :=
  run_from_eq row11394Orientation.signs 32 18 0x70657694659495849764956464937692938263829862865264529321918093502130432064ba42b890b850b832a8b0988296928697b574b564b598a586a576a5b495b2859085a2659254915490548273425395ba65ba50b853a887a574a582a532a5b084 box11394_14_gram15_run0_eq (box11394_14_gram15_run32_eq)

def box11394_14_gram15 : Tree 12 := .close 50 0x70657694659495849764956464937692938263829862865264529321918093502130432064ba42b890b850b832a8b0988296928697b574b564b598a586a576a5b495b2859085a2659254915490548273425395ba65ba50b853a887a574a582a532a5b084
private theorem box11394_14_gram15_checked : box11394_14_gram15.checkToFrom row11394Orientation.signs (fun _ => false) box11394_14_gram14_left = true :=
  Tree.checkToFrom_close_eq box11394_14_gram15_run (by decide +kernel)

private def box11394_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_14_gram14_right.bind (run row11394Orientation.signs 9 0xa475647574b576a5b495a26595ba65baa7b5))).map Grid.toRows)
private def box11394_14_gram16_run0 : Option (Grid 12) := box11394_14_gram16_run0Rows.map Grid.ofRows
private theorem box11394_14_gram16_run0_eq : (box11394_14_gram14_right.bind (run row11394Orientation.signs 9 0xa475647574b576a5b495a26595ba65baa7b5)) = box11394_14_gram16_run0 := by decide +kernel

private theorem box11394_14_gram16_run : box11394_14_gram14_right.bind (run row11394Orientation.signs 9 0xa475647574b576a5b495a26595ba65baa7b5) = box11394_14_gram16_run0 :=
  box11394_14_gram16_run0_eq

private def box11394_14_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_14_gram16_run0 0 0 5 11 (-89592951308519) false).map Grid.toRows)
private def box11394_14_gram16_left : Option (Grid 12) := box11394_14_gram16_leftRows.map Grid.ofRows
private theorem box11394_14_gram16_left_eq : splitChild? row11394Orientation.signs box11394_14_gram16_run0 0 0 5 11 (-89592951308519) false = box11394_14_gram16_left := by decide +kernel

private def box11394_14_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_14_gram16_run0 0 0 5 11 (-89592951308519) true).map Grid.toRows)
private def box11394_14_gram16_right : Option (Grid 12) := box11394_14_gram16_rightRows.map Grid.ofRows
private theorem box11394_14_gram16_right_eq : splitChild? row11394Orientation.signs box11394_14_gram16_run0 0 0 5 11 (-89592951308519) true = box11394_14_gram16_right := by decide +kernel

private def box11394_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_14_gram16_left.bind (run row11394Orientation.signs 14 0x7065769465949564645295ba65ba64ba64a742a797b5a4b574b5b495))).map Grid.toRows)
private def box11394_14_gram17_run0 : Option (Grid 12) := box11394_14_gram17_run0Rows.map Grid.ofRows
private theorem box11394_14_gram17_run0_eq : (box11394_14_gram16_left.bind (run row11394Orientation.signs 14 0x7065769465949564645295ba65ba64ba64a742a797b5a4b574b5b495)) = box11394_14_gram17_run0 := by decide +kernel

private theorem box11394_14_gram17_run : box11394_14_gram16_left.bind (run row11394Orientation.signs 14 0x7065769465949564645295ba65ba64ba64a742a797b5a4b574b5b495) = box11394_14_gram17_run0 :=
  box11394_14_gram17_run0_eq

def box11394_14_gram17 : Tree 12 := .close 14 0x7065769465949564645295ba65ba64ba64a742a797b5a4b574b5b495
private theorem box11394_14_gram17_checked : box11394_14_gram17.checkToFrom row11394Orientation.signs (fun _ => false) box11394_14_gram16_left = true :=
  Tree.checkToFrom_close_eq box11394_14_gram17_run (by decide +kernel)

private def box11394_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_14_gram16_right.bind (run row11394Orientation.signs 14 0x7065769465949564645295ba65ba64ba64a742a7a7b597b574b5b495))).map Grid.toRows)
private def box11394_14_gram18_run0 : Option (Grid 12) := box11394_14_gram18_run0Rows.map Grid.ofRows
private theorem box11394_14_gram18_run0_eq : (box11394_14_gram16_right.bind (run row11394Orientation.signs 14 0x7065769465949564645295ba65ba64ba64a742a7a7b597b574b5b495)) = box11394_14_gram18_run0 := by decide +kernel

private theorem box11394_14_gram18_run : box11394_14_gram16_right.bind (run row11394Orientation.signs 14 0x7065769465949564645295ba65ba64ba64a742a7a7b597b574b5b495) = box11394_14_gram18_run0 :=
  box11394_14_gram18_run0_eq

def box11394_14_gram18 : Tree 12 := .close 14 0x7065769465949564645295ba65ba64ba64a742a7a7b597b574b5b495
private theorem box11394_14_gram18_checked : box11394_14_gram18.checkToFrom row11394Orientation.signs (fun _ => false) box11394_14_gram16_right = true :=
  Tree.checkToFrom_close_eq box11394_14_gram18_run (by decide +kernel)

def box11394_14_gram16 : Tree 12 := .split 9 0xa475647574b576a5b495a26595ba65baa7b5 5 11 (-89592951308519) box11394_14_gram17 box11394_14_gram18
private theorem box11394_14_gram16_checked : box11394_14_gram16.checkToFrom row11394Orientation.signs (fun _ => false) box11394_14_gram14_right = true :=
  Tree.checkToFrom_split_eq box11394_14_gram16_run box11394_14_gram16_left_eq box11394_14_gram16_right_eq box11394_14_gram17_checked box11394_14_gram18_checked

def box11394_14_gram14 : Tree 12 := .split 2 0x53b8b085 5 10 (46083623660431) box11394_14_gram15 box11394_14_gram16
private theorem box11394_14_gram14_checked : box11394_14_gram14.checkToFrom row11394Orientation.signs (fun _ => false) box11394_14_gram13_left = true :=
  Tree.checkToFrom_split_eq box11394_14_gram14_run box11394_14_gram14_left_eq box11394_14_gram14_right_eq box11394_14_gram15_checked box11394_14_gram16_checked

private theorem box11394_14_gram19_run : box11394_14_gram13_right.bind (run row11394Orientation.signs 0 0x0) = box11394_14_gram13_right :=
  run_from_zero row11394Orientation.signs 0 box11394_14_gram13_right

private def box11394_14_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_14_gram13_right 0 0 5 10 (46083623660431) false).map Grid.toRows)
private def box11394_14_gram19_left : Option (Grid 12) := box11394_14_gram19_leftRows.map Grid.ofRows
private theorem box11394_14_gram19_left_eq : splitChild? row11394Orientation.signs box11394_14_gram13_right 0 0 5 10 (46083623660431) false = box11394_14_gram19_left := by decide +kernel

private def box11394_14_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_14_gram13_right 0 0 5 10 (46083623660431) true).map Grid.toRows)
private def box11394_14_gram19_right : Option (Grid 12) := box11394_14_gram19_rightRows.map Grid.ofRows
private theorem box11394_14_gram19_right_eq : splitChild? row11394Orientation.signs box11394_14_gram13_right 0 0 5 10 (46083623660431) true = box11394_14_gram19_right := by decide +kernel

private def box11394_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_14_gram19_left.bind (run row11394Orientation.signs 19 0x62baa2b9b2a9b2a8a2968296928698a586a5a265925482734253327095ba65ba53a887a582a5))).map Grid.toRows)
private def box11394_14_gram20_run0 : Option (Grid 12) := box11394_14_gram20_run0Rows.map Grid.ofRows
private theorem box11394_14_gram20_run0_eq : (box11394_14_gram19_left.bind (run row11394Orientation.signs 19 0x62baa2b9b2a9b2a8a2968296928698a586a5a265925482734253327095ba65ba53a887a582a5)) = box11394_14_gram20_run0 := by decide +kernel

private theorem box11394_14_gram20_run : box11394_14_gram19_left.bind (run row11394Orientation.signs 19 0x62baa2b9b2a9b2a8a2968296928698a586a5a265925482734253327095ba65ba53a887a582a5) = box11394_14_gram20_run0 :=
  box11394_14_gram20_run0_eq

def box11394_14_gram20 : Tree 12 := .close 19 0x62baa2b9b2a9b2a8a2968296928698a586a5a265925482734253327095ba65ba53a887a582a5
private theorem box11394_14_gram20_checked : box11394_14_gram20.checkToFrom row11394Orientation.signs (fun _ => false) box11394_14_gram19_left = true :=
  Tree.checkToFrom_close_eq box11394_14_gram20_run (by decide +kernel)

private def box11394_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_14_gram19_right.bind (run row11394Orientation.signs 28 0x96549562645264ba92baa4b9b4a942a7a4b6b2a6b496a296a4759254645264ba92baa4b942a7a4b574b564b592a5b495a26595ba65baa7b5))).map Grid.toRows)
private def box11394_14_gram21_run0 : Option (Grid 12) := box11394_14_gram21_run0Rows.map Grid.ofRows
private theorem box11394_14_gram21_run0_eq : (box11394_14_gram19_right.bind (run row11394Orientation.signs 28 0x96549562645264ba92baa4b9b4a942a7a4b6b2a6b496a296a4759254645264ba92baa4b942a7a4b574b564b592a5b495a26595ba65baa7b5)) = box11394_14_gram21_run0 := by decide +kernel

private theorem box11394_14_gram21_run : box11394_14_gram19_right.bind (run row11394Orientation.signs 28 0x96549562645264ba92baa4b9b4a942a7a4b6b2a6b496a296a4759254645264ba92baa4b942a7a4b574b564b592a5b495a26595ba65baa7b5) = box11394_14_gram21_run0 :=
  box11394_14_gram21_run0_eq

def box11394_14_gram21 : Tree 12 := .close 28 0x96549562645264ba92baa4b9b4a942a7a4b6b2a6b496a296a4759254645264ba92baa4b942a7a4b574b564b592a5b495a26595ba65baa7b5
private theorem box11394_14_gram21_checked : box11394_14_gram21.checkToFrom row11394Orientation.signs (fun _ => false) box11394_14_gram19_right = true :=
  Tree.checkToFrom_close_eq box11394_14_gram21_run (by decide +kernel)

def box11394_14_gram19 : Tree 12 := .split 0 0x0 5 10 (46083623660431) box11394_14_gram20 box11394_14_gram21
private theorem box11394_14_gram19_checked : box11394_14_gram19.checkToFrom row11394Orientation.signs (fun _ => false) box11394_14_gram13_right = true :=
  Tree.checkToFrom_split_eq box11394_14_gram19_run box11394_14_gram19_left_eq box11394_14_gram19_right_eq box11394_14_gram20_checked box11394_14_gram21_checked

def box11394_14_gram13 : Tree 12 := .split 0 0x0 5 11 (-80905152872832) box11394_14_gram14 box11394_14_gram19
private theorem box11394_14_gram13_checked : box11394_14_gram13.checkToFrom row11394Orientation.signs (fun _ => false) box11394_14_gram12_left = true :=
  Tree.checkToFrom_split_eq box11394_14_gram13_run box11394_14_gram13_left_eq box11394_14_gram13_right_eq box11394_14_gram14_checked box11394_14_gram19_checked

private def box11394_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_14_gram12_right.bind (run row11394Orientation.signs 11 0x21303270703232707032327070323270708187a574a5))).map Grid.toRows)
private def box11394_14_gram22_run0 : Option (Grid 12) := box11394_14_gram22_run0Rows.map Grid.ofRows
private theorem box11394_14_gram22_run0_eq : (box11394_14_gram12_right.bind (run row11394Orientation.signs 11 0x21303270703232707032327070323270708187a574a5)) = box11394_14_gram22_run0 := by decide +kernel

private theorem box11394_14_gram22_run : box11394_14_gram12_right.bind (run row11394Orientation.signs 11 0x21303270703232707032327070323270708187a574a5) = box11394_14_gram22_run0 :=
  box11394_14_gram22_run0_eq

private def box11394_14_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_14_gram22_run0 0 0 5 11 (-80905152872832) false).map Grid.toRows)
private def box11394_14_gram22_left : Option (Grid 12) := box11394_14_gram22_leftRows.map Grid.ofRows
private theorem box11394_14_gram22_left_eq : splitChild? row11394Orientation.signs box11394_14_gram22_run0 0 0 5 11 (-80905152872832) false = box11394_14_gram22_left := by decide +kernel

private def box11394_14_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_14_gram22_run0 0 0 5 11 (-80905152872832) true).map Grid.toRows)
private def box11394_14_gram22_right : Option (Grid 12) := box11394_14_gram22_rightRows.map Grid.ofRows
private theorem box11394_14_gram22_right_eq : splitChild? row11394Orientation.signs box11394_14_gram22_run0 0 0 5 11 (-80905152872832) true = box11394_14_gram22_right := by decide +kernel

private def box11394_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_14_gram22_left.bind (run row11394Orientation.signs 32 0x84b2b8424210b4a942b8b2a6a274a4724031213043204210a4b9b4a942a7a2b6b2a674b582a53241403121304320a4b9b4a942a7a2b6b2a674b53241403121304320a4b9b4a942a7a2b6b2a674b5324140314320a4b9b4a942a7a2b6b2a674b5a4b9b4a9a2b6b2a6a4b5a2b582b5b4a5))).map Grid.toRows)
private def box11394_14_gram23_run0 : Option (Grid 12) := box11394_14_gram23_run0Rows.map Grid.ofRows
private theorem box11394_14_gram23_run0_eq : (box11394_14_gram22_left.bind (run row11394Orientation.signs 32 0x84b2b8424210b4a942b8b2a6a274a4724031213043204210a4b9b4a942a7a2b6b2a674b582a53241403121304320a4b9b4a942a7a2b6b2a674b53241403121304320a4b9b4a942a7a2b6b2a674b5324140314320a4b9b4a942a7a2b6b2a674b5a4b9b4a9a2b6b2a6a4b5a2b582b5b4a5)) = box11394_14_gram23_run0 := by decide +kernel

private def box11394_14_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_14_gram23_run0.bind (run row11394Orientation.signs 24 0x84b2b8424210b4a942b8b2a6a274a4724031213043204210a4b9b4a942a7a2b6b2a674b582a53241403121304320a4b9))).map Grid.toRows)
private def box11394_14_gram23_run32 : Option (Grid 12) := box11394_14_gram23_run32Rows.map Grid.ofRows
private theorem box11394_14_gram23_run32_eq : (box11394_14_gram23_run0.bind (run row11394Orientation.signs 24 0x84b2b8424210b4a942b8b2a6a274a4724031213043204210a4b9b4a942a7a2b6b2a674b582a53241403121304320a4b9)) = box11394_14_gram23_run32 := by decide +kernel

private theorem box11394_14_gram23_run : box11394_14_gram22_left.bind (run row11394Orientation.signs 56 0x84b2b8424210b4a942b8b2a6a274a4724031213043204210a4b9b4a942a7a2b6b2a674b582a53241403121304320a4b9b4a942a7a2b6b2a674b53241403121304320a4b9b4a942a7a2b6b2a674b5324140314320a4b9b4a942a7a2b6b2a674b5a4b9b4a9a2b6b2a6a4b5a2b582b5b4a5) = box11394_14_gram23_run32 :=
  run_from_eq row11394Orientation.signs 32 24 0x84b2b8424210b4a942b8b2a6a274a4724031213043204210a4b9b4a942a7a2b6b2a674b582a53241403121304320a4b9b4a942a7a2b6b2a674b53241403121304320a4b9b4a942a7a2b6b2a674b5324140314320a4b9b4a942a7a2b6b2a674b5a4b9b4a9a2b6b2a6a4b5a2b582b5b4a5 box11394_14_gram23_run0_eq (box11394_14_gram23_run32_eq)

def box11394_14_gram23 : Tree 12 := .close 56 0x84b2b8424210b4a942b8b2a6a274a4724031213043204210a4b9b4a942a7a2b6b2a674b582a53241403121304320a4b9b4a942a7a2b6b2a674b53241403121304320a4b9b4a942a7a2b6b2a674b5324140314320a4b9b4a942a7a2b6b2a674b5a4b9b4a9a2b6b2a6a4b5a2b582b5b4a5
private theorem box11394_14_gram23_checked : box11394_14_gram23.checkToFrom row11394Orientation.signs (fun _ => false) box11394_14_gram22_left = true :=
  Tree.checkToFrom_close_eq box11394_14_gram23_run (by decide +kernel)

private def box11394_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_14_gram22_right.bind (run row11394Orientation.signs 20 0xb4a9a47574b5b4a9a47574b5b4a9a47574b5b4a9a47574b5b4a9a2b6b27676b5a47565ba74b582b5))).map Grid.toRows)
private def box11394_14_gram24_run0 : Option (Grid 12) := box11394_14_gram24_run0Rows.map Grid.ofRows
private theorem box11394_14_gram24_run0_eq : (box11394_14_gram22_right.bind (run row11394Orientation.signs 20 0xb4a9a47574b5b4a9a47574b5b4a9a47574b5b4a9a47574b5b4a9a2b6b27676b5a47565ba74b582b5)) = box11394_14_gram24_run0 := by decide +kernel

private theorem box11394_14_gram24_run : box11394_14_gram22_right.bind (run row11394Orientation.signs 20 0xb4a9a47574b5b4a9a47574b5b4a9a47574b5b4a9a47574b5b4a9a2b6b27676b5a47565ba74b582b5) = box11394_14_gram24_run0 :=
  box11394_14_gram24_run0_eq

private def box11394_14_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_14_gram24_run0 0 0 5 10 (80694146463875) false).map Grid.toRows)
private def box11394_14_gram24_left : Option (Grid 12) := box11394_14_gram24_leftRows.map Grid.ofRows
private theorem box11394_14_gram24_left_eq : splitChild? row11394Orientation.signs box11394_14_gram24_run0 0 0 5 10 (80694146463875) false = box11394_14_gram24_left := by decide +kernel

private def box11394_14_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_14_gram24_run0 0 0 5 10 (80694146463875) true).map Grid.toRows)
private def box11394_14_gram24_right : Option (Grid 12) := box11394_14_gram24_rightRows.map Grid.ofRows
private theorem box11394_14_gram24_right_eq : splitChild? row11394Orientation.signs box11394_14_gram24_run0 0 0 5 10 (80694146463875) true = box11394_14_gram24_right := by decide +kernel

private def box11394_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_14_gram24_left.bind (run row11394Orientation.signs 3 0xa26595ba65ba))).map Grid.toRows)
private def box11394_14_gram25_run0 : Option (Grid 12) := box11394_14_gram25_run0Rows.map Grid.ofRows
private theorem box11394_14_gram25_run0_eq : (box11394_14_gram24_left.bind (run row11394Orientation.signs 3 0xa26595ba65ba)) = box11394_14_gram25_run0 := by decide +kernel

private theorem box11394_14_gram25_run : box11394_14_gram24_left.bind (run row11394Orientation.signs 3 0xa26595ba65ba) = box11394_14_gram25_run0 :=
  box11394_14_gram25_run0_eq

private def box11394_14_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_14_gram25_run0 0 0 5 11 (-72217354437145) false).map Grid.toRows)
private def box11394_14_gram25_left : Option (Grid 12) := box11394_14_gram25_leftRows.map Grid.ofRows
private theorem box11394_14_gram25_left_eq : splitChild? row11394Orientation.signs box11394_14_gram25_run0 0 0 5 11 (-72217354437145) false = box11394_14_gram25_left := by decide +kernel

private def box11394_14_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_14_gram25_run0 0 0 5 11 (-72217354437145) true).map Grid.toRows)
private def box11394_14_gram25_right : Option (Grid 12) := box11394_14_gram25_rightRows.map Grid.ofRows
private theorem box11394_14_gram25_right_eq : splitChild? row11394Orientation.signs box11394_14_gram25_run0 0 0 5 11 (-72217354437145) true = box11394_14_gram25_right := by decide +kernel

private def box11394_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_14_gram25_left.bind (run row11394Orientation.signs 21 0x749697b576b574b5b4956495647576946594645295ba65ba64ba42a7a7b597b5a4b574b564b5b4a5b495))).map Grid.toRows)
private def box11394_14_gram26_run0 : Option (Grid 12) := box11394_14_gram26_run0Rows.map Grid.ofRows
private theorem box11394_14_gram26_run0_eq : (box11394_14_gram25_left.bind (run row11394Orientation.signs 21 0x749697b576b574b5b4956495647576946594645295ba65ba64ba42a7a7b597b5a4b574b564b5b4a5b495)) = box11394_14_gram26_run0 := by decide +kernel

private theorem box11394_14_gram26_run : box11394_14_gram25_left.bind (run row11394Orientation.signs 21 0x749697b576b574b5b4956495647576946594645295ba65ba64ba42a7a7b597b5a4b574b564b5b4a5b495) = box11394_14_gram26_run0 :=
  box11394_14_gram26_run0_eq

def box11394_14_gram26 : Tree 12 := .close 21 0x749697b576b574b5b4956495647576946594645295ba65ba64ba42a7a7b597b5a4b574b564b5b4a5b495
private theorem box11394_14_gram26_checked : box11394_14_gram26.checkToFrom row11394Orientation.signs (fun _ => false) box11394_14_gram25_left = true :=
  Tree.checkToFrom_close_eq box11394_14_gram26_run (by decide +kernel)

private def box11394_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_14_gram25_right.bind (run row11394Orientation.signs 25 0xa29797b6a296928698b576b586a592a582a5a26576949254645295ba65ba64a742a7a7b597b576b5a4b574b564b5b8a5b495))).map Grid.toRows)
private def box11394_14_gram27_run0 : Option (Grid 12) := box11394_14_gram27_run0Rows.map Grid.ofRows
private theorem box11394_14_gram27_run0_eq : (box11394_14_gram25_right.bind (run row11394Orientation.signs 25 0xa29797b6a296928698b576b586a592a582a5a26576949254645295ba65ba64a742a7a7b597b576b5a4b574b564b5b8a5b495)) = box11394_14_gram27_run0 := by decide +kernel

private theorem box11394_14_gram27_run : box11394_14_gram25_right.bind (run row11394Orientation.signs 25 0xa29797b6a296928698b576b586a592a582a5a26576949254645295ba65ba64a742a7a7b597b576b5a4b574b564b5b8a5b495) = box11394_14_gram27_run0 :=
  box11394_14_gram27_run0_eq

def box11394_14_gram27 : Tree 12 := .close 25 0xa29797b6a296928698b576b586a592a582a5a26576949254645295ba65ba64a742a7a7b597b576b5a4b574b564b5b8a5b495
private theorem box11394_14_gram27_checked : box11394_14_gram27.checkToFrom row11394Orientation.signs (fun _ => false) box11394_14_gram25_right = true :=
  Tree.checkToFrom_close_eq box11394_14_gram27_run (by decide +kernel)

def box11394_14_gram25 : Tree 12 := .split 3 0xa26595ba65ba 5 11 (-72217354437145) box11394_14_gram26 box11394_14_gram27
private theorem box11394_14_gram25_checked : box11394_14_gram25.checkToFrom row11394Orientation.signs (fun _ => false) box11394_14_gram24_left = true :=
  Tree.checkToFrom_split_eq box11394_14_gram25_run box11394_14_gram25_left_eq box11394_14_gram25_right_eq box11394_14_gram26_checked box11394_14_gram27_checked

private def box11394_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_14_gram24_right.bind (run row11394Orientation.signs 20 0x9265659495649254645295ba65ba64ba92baa4b9b4a964a942b892b6b2a6a2b5b8a5b4a582a5a475))).map Grid.toRows)
private def box11394_14_gram28_run0 : Option (Grid 12) := box11394_14_gram28_run0Rows.map Grid.ofRows
private theorem box11394_14_gram28_run0_eq : (box11394_14_gram24_right.bind (run row11394Orientation.signs 20 0x9265659495649254645295ba65ba64ba92baa4b9b4a964a942b892b6b2a6a2b5b8a5b4a582a5a475)) = box11394_14_gram28_run0 := by decide +kernel

private theorem box11394_14_gram28_run : box11394_14_gram24_right.bind (run row11394Orientation.signs 20 0x9265659495649254645295ba65ba64ba92baa4b9b4a964a942b892b6b2a6a2b5b8a5b4a582a5a475) = box11394_14_gram28_run0 :=
  box11394_14_gram28_run0_eq

def box11394_14_gram28 : Tree 12 := .close 20 0x9265659495649254645295ba65ba64ba92baa4b9b4a964a942b892b6b2a6a2b5b8a5b4a582a5a475
private theorem box11394_14_gram28_checked : box11394_14_gram28.checkToFrom row11394Orientation.signs (fun _ => false) box11394_14_gram24_right = true :=
  Tree.checkToFrom_close_eq box11394_14_gram28_run (by decide +kernel)

def box11394_14_gram24 : Tree 12 := .split 20 0xb4a9a47574b5b4a9a47574b5b4a9a47574b5b4a9a47574b5b4a9a2b6b27676b5a47565ba74b582b5 5 10 (80694146463875) box11394_14_gram25 box11394_14_gram28
private theorem box11394_14_gram24_checked : box11394_14_gram24.checkToFrom row11394Orientation.signs (fun _ => false) box11394_14_gram22_right = true :=
  Tree.checkToFrom_split_eq box11394_14_gram24_run box11394_14_gram24_left_eq box11394_14_gram24_right_eq box11394_14_gram25_checked box11394_14_gram28_checked

def box11394_14_gram22 : Tree 12 := .split 11 0x21303270703232707032327070323270708187a574a5 5 11 (-80905152872832) box11394_14_gram23 box11394_14_gram24
private theorem box11394_14_gram22_checked : box11394_14_gram22.checkToFrom row11394Orientation.signs (fun _ => false) box11394_14_gram12_right = true :=
  Tree.checkToFrom_split_eq box11394_14_gram22_run box11394_14_gram22_left_eq box11394_14_gram22_right_eq box11394_14_gram23_checked box11394_14_gram24_checked

def box11394_14_gram12 : Tree 12 := .split 0 0x0 5 10 (63388885062153) box11394_14_gram13 box11394_14_gram22
private theorem box11394_14_gram12_checked : box11394_14_gram12.checkToFrom row11394Orientation.signs (fun _ => false) box11394_14_gram11_left = true :=
  Tree.checkToFrom_split_eq box11394_14_gram12_run box11394_14_gram12_left_eq box11394_14_gram12_right_eq box11394_14_gram13_checked box11394_14_gram22_checked

private def box11394_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_14_gram11_right.bind (run row11394Orientation.signs 10 0x32707032327070323270703232707081875087b5))).map Grid.toRows)
private def box11394_14_gram29_run0 : Option (Grid 12) := box11394_14_gram29_run0Rows.map Grid.ofRows
private theorem box11394_14_gram29_run0_eq : (box11394_14_gram11_right.bind (run row11394Orientation.signs 10 0x32707032327070323270703232707081875087b5)) = box11394_14_gram29_run0 := by decide +kernel

private theorem box11394_14_gram29_run : box11394_14_gram11_right.bind (run row11394Orientation.signs 10 0x32707032327070323270703232707081875087b5) = box11394_14_gram29_run0 :=
  box11394_14_gram29_run0_eq

private def box11394_14_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_14_gram29_run0 0 0 5 10 (63388885062153) false).map Grid.toRows)
private def box11394_14_gram29_left : Option (Grid 12) := box11394_14_gram29_leftRows.map Grid.ofRows
private theorem box11394_14_gram29_left_eq : splitChild? row11394Orientation.signs box11394_14_gram29_run0 0 0 5 10 (63388885062153) false = box11394_14_gram29_left := by decide +kernel

private def box11394_14_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_14_gram29_run0 0 0 5 10 (63388885062153) true).map Grid.toRows)
private def box11394_14_gram29_right : Option (Grid 12) := box11394_14_gram29_rightRows.map Grid.ofRows
private theorem box11394_14_gram29_right_eq : splitChild? row11394Orientation.signs box11394_14_gram29_run0 0 0 5 10 (63388885062153) true = box11394_14_gram29_right := by decide +kernel

private def box11394_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_14_gram29_left.bind (run row11394Orientation.signs 3 0x765265ba82a5))).map Grid.toRows)
private def box11394_14_gram30_run0 : Option (Grid 12) := box11394_14_gram30_run0Rows.map Grid.ofRows
private theorem box11394_14_gram30_run0_eq : (box11394_14_gram29_left.bind (run row11394Orientation.signs 3 0x765265ba82a5)) = box11394_14_gram30_run0 := by decide +kernel

private theorem box11394_14_gram30_run : box11394_14_gram29_left.bind (run row11394Orientation.signs 3 0x765265ba82a5) = box11394_14_gram30_run0 :=
  box11394_14_gram30_run0_eq

private def box11394_14_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_14_gram30_run0 0 0 5 11 (-46153959130084) false).map Grid.toRows)
private def box11394_14_gram30_left : Option (Grid 12) := box11394_14_gram30_leftRows.map Grid.ofRows
private theorem box11394_14_gram30_left_eq : splitChild? row11394Orientation.signs box11394_14_gram30_run0 0 0 5 11 (-46153959130084) false = box11394_14_gram30_left := by decide +kernel

private def box11394_14_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_14_gram30_run0 0 0 5 11 (-46153959130084) true).map Grid.toRows)
private def box11394_14_gram30_right : Option (Grid 12) := box11394_14_gram30_rightRows.map Grid.ofRows
private theorem box11394_14_gram30_right_eq : splitChild? row11394Orientation.signs box11394_14_gram30_run0 0 0 5 11 (-46153959130084) true = box11394_14_gram30_right := by decide +kernel

private def box11394_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_14_gram30_left.bind (run row11394Orientation.signs 14 0xb276b4959580985076b997b59054827350626072708195ba65ba87b5))).map Grid.toRows)
private def box11394_14_gram31_run0 : Option (Grid 12) := box11394_14_gram31_run0Rows.map Grid.ofRows
private theorem box11394_14_gram31_run0_eq : (box11394_14_gram30_left.bind (run row11394Orientation.signs 14 0xb276b4959580985076b997b59054827350626072708195ba65ba87b5)) = box11394_14_gram31_run0 := by decide +kernel

private theorem box11394_14_gram31_run : box11394_14_gram30_left.bind (run row11394Orientation.signs 14 0xb276b4959580985076b997b59054827350626072708195ba65ba87b5) = box11394_14_gram31_run0 :=
  box11394_14_gram31_run0_eq

private def box11394_14_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_14_gram31_run0 0 0 5 10 (46083623660431) false).map Grid.toRows)
private def box11394_14_gram31_left : Option (Grid 12) := box11394_14_gram31_leftRows.map Grid.ofRows
private theorem box11394_14_gram31_left_eq : splitChild? row11394Orientation.signs box11394_14_gram31_run0 0 0 5 10 (46083623660431) false = box11394_14_gram31_left := by decide +kernel

private def box11394_14_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_14_gram31_run0 0 0 5 10 (46083623660431) true).map Grid.toRows)
private def box11394_14_gram31_right : Option (Grid 12) := box11394_14_gram31_rightRows.map Grid.ofRows
private theorem box11394_14_gram31_right_eq : splitChild? row11394Orientation.signs box11394_14_gram31_run0 0 0 5 10 (46083623660431) true = box11394_14_gram31_right := by decide +kernel

private def box11394_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_14_gram31_left.bind (run row11394Orientation.signs 18 0x9085986490545062645286ba95ba65ba64baa4b964b942b8b49898a6a4b5b8a586a582a5))).map Grid.toRows)
private def box11394_14_gram32_run0 : Option (Grid 12) := box11394_14_gram32_run0Rows.map Grid.ofRows
private theorem box11394_14_gram32_run0_eq : (box11394_14_gram31_left.bind (run row11394Orientation.signs 18 0x9085986490545062645286ba95ba65ba64baa4b964b942b8b49898a6a4b5b8a586a582a5)) = box11394_14_gram32_run0 := by decide +kernel

private theorem box11394_14_gram32_run : box11394_14_gram31_left.bind (run row11394Orientation.signs 18 0x9085986490545062645286ba95ba65ba64baa4b964b942b8b49898a6a4b5b8a586a582a5) = box11394_14_gram32_run0 :=
  box11394_14_gram32_run0_eq

def box11394_14_gram32 : Tree 12 := .close 18 0x9085986490545062645286ba95ba65ba64baa4b964b942b8b49898a6a4b5b8a586a582a5
private theorem box11394_14_gram32_checked : box11394_14_gram32.checkToFrom row11394Orientation.signs (fun _ => false) box11394_14_gram31_left = true :=
  Tree.checkToFrom_close_eq box11394_14_gram32_run (by decide +kernel)

private def box11394_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_14_gram31_right.bind (run row11394Orientation.signs 24 0x70657694976476926592645264ba92baa4b942b8a296928674b564b586a592a582a5b495a2659254425395ba65ba53a8))).map Grid.toRows)
private def box11394_14_gram33_run0 : Option (Grid 12) := box11394_14_gram33_run0Rows.map Grid.ofRows
private theorem box11394_14_gram33_run0_eq : (box11394_14_gram31_right.bind (run row11394Orientation.signs 24 0x70657694976476926592645264ba92baa4b942b8a296928674b564b586a592a582a5b495a2659254425395ba65ba53a8)) = box11394_14_gram33_run0 := by decide +kernel

private theorem box11394_14_gram33_run : box11394_14_gram31_right.bind (run row11394Orientation.signs 24 0x70657694976476926592645264ba92baa4b942b8a296928674b564b586a592a582a5b495a2659254425395ba65ba53a8) = box11394_14_gram33_run0 :=
  box11394_14_gram33_run0_eq

def box11394_14_gram33 : Tree 12 := .close 24 0x70657694976476926592645264ba92baa4b942b8a296928674b564b586a592a582a5b495a2659254425395ba65ba53a8
private theorem box11394_14_gram33_checked : box11394_14_gram33.checkToFrom row11394Orientation.signs (fun _ => false) box11394_14_gram31_right = true :=
  Tree.checkToFrom_close_eq box11394_14_gram33_run (by decide +kernel)

def box11394_14_gram31 : Tree 12 := .split 14 0xb276b4959580985076b997b59054827350626072708195ba65ba87b5 5 10 (46083623660431) box11394_14_gram32 box11394_14_gram33
private theorem box11394_14_gram31_checked : box11394_14_gram31.checkToFrom row11394Orientation.signs (fun _ => false) box11394_14_gram30_left = true :=
  Tree.checkToFrom_split_eq box11394_14_gram31_run box11394_14_gram31_left_eq box11394_14_gram31_right_eq box11394_14_gram32_checked box11394_14_gram33_checked

private def box11394_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_14_gram30_right.bind (run row11394Orientation.signs 24 0x70657692659292bab2a6a2969286a27698b597b586a5928592548273425376ba95ba65ba95b753b798b5a7b587b576b5))).map Grid.toRows)
private def box11394_14_gram34_run0 : Option (Grid 12) := box11394_14_gram34_run0Rows.map Grid.ofRows
private theorem box11394_14_gram34_run0_eq : (box11394_14_gram30_right.bind (run row11394Orientation.signs 24 0x70657692659292bab2a6a2969286a27698b597b586a5928592548273425376ba95ba65ba95b753b798b5a7b587b576b5)) = box11394_14_gram34_run0 := by decide +kernel

private theorem box11394_14_gram34_run : box11394_14_gram30_right.bind (run row11394Orientation.signs 24 0x70657692659292bab2a6a2969286a27698b597b586a5928592548273425376ba95ba65ba95b753b798b5a7b587b576b5) = box11394_14_gram34_run0 :=
  box11394_14_gram34_run0_eq

def box11394_14_gram34 : Tree 12 := .close 24 0x70657692659292bab2a6a2969286a27698b597b586a5928592548273425376ba95ba65ba95b753b798b5a7b587b576b5
private theorem box11394_14_gram34_checked : box11394_14_gram34.checkToFrom row11394Orientation.signs (fun _ => false) box11394_14_gram30_right = true :=
  Tree.checkToFrom_close_eq box11394_14_gram34_run (by decide +kernel)

def box11394_14_gram30 : Tree 12 := .split 3 0x765265ba82a5 5 11 (-46153959130084) box11394_14_gram31 box11394_14_gram34
private theorem box11394_14_gram30_checked : box11394_14_gram30.checkToFrom row11394Orientation.signs (fun _ => false) box11394_14_gram29_left = true :=
  Tree.checkToFrom_split_eq box11394_14_gram30_run box11394_14_gram30_left_eq box11394_14_gram30_right_eq box11394_14_gram31_checked box11394_14_gram34_checked

private def box11394_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_14_gram29_right.bind (run row11394Orientation.signs 7 0x51a7a172a2b6b27676b565ba2130))).map Grid.toRows)
private def box11394_14_gram35_run0 : Option (Grid 12) := box11394_14_gram35_run0Rows.map Grid.ofRows
private theorem box11394_14_gram35_run0_eq : (box11394_14_gram29_right.bind (run row11394Orientation.signs 7 0x51a7a172a2b6b27676b565ba2130)) = box11394_14_gram35_run0 := by decide +kernel

private theorem box11394_14_gram35_run : box11394_14_gram29_right.bind (run row11394Orientation.signs 7 0x51a7a172a2b6b27676b565ba2130) = box11394_14_gram35_run0 :=
  box11394_14_gram35_run0_eq

private def box11394_14_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_14_gram35_run0 0 0 5 11 (-46153959130084) false).map Grid.toRows)
private def box11394_14_gram35_left : Option (Grid 12) := box11394_14_gram35_leftRows.map Grid.ofRows
private theorem box11394_14_gram35_left_eq : splitChild? row11394Orientation.signs box11394_14_gram35_run0 0 0 5 11 (-46153959130084) false = box11394_14_gram35_left := by decide +kernel

private def box11394_14_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_14_gram35_run0 0 0 5 11 (-46153959130084) true).map Grid.toRows)
private def box11394_14_gram35_right : Option (Grid 12) := box11394_14_gram35_rightRows.map Grid.ofRows
private theorem box11394_14_gram35_right_eq : splitChild? row11394Orientation.signs box11394_14_gram35_run0 0 0 5 11 (-46153959130084) true = box11394_14_gram35_right := by decide +kernel

private theorem box11394_14_gram36_run : box11394_14_gram35_left.bind (run row11394Orientation.signs 0 0x0) = box11394_14_gram35_left :=
  run_from_zero row11394Orientation.signs 0 box11394_14_gram35_left

private def box11394_14_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_14_gram35_left 0 0 5 10 (80694146463875) false).map Grid.toRows)
private def box11394_14_gram36_left : Option (Grid 12) := box11394_14_gram36_leftRows.map Grid.ofRows
private theorem box11394_14_gram36_left_eq : splitChild? row11394Orientation.signs box11394_14_gram35_left 0 0 5 10 (80694146463875) false = box11394_14_gram36_left := by decide +kernel

private def box11394_14_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_14_gram35_left 0 0 5 10 (80694146463875) true).map Grid.toRows)
private def box11394_14_gram36_right : Option (Grid 12) := box11394_14_gram36_rightRows.map Grid.ofRows
private theorem box11394_14_gram36_right_eq : splitChild? row11394Orientation.signs box11394_14_gram35_left 0 0 5 10 (80694146463875) true = box11394_14_gram36_right := by decide +kernel

private def box11394_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_14_gram36_left.bind (run row11394Orientation.signs 18 0x70657692659292bab2a6a296928698b597b586a592a582a5a2659254425395ba65ba53a7))).map Grid.toRows)
private def box11394_14_gram37_run0 : Option (Grid 12) := box11394_14_gram37_run0Rows.map Grid.ofRows
private theorem box11394_14_gram37_run0_eq : (box11394_14_gram36_left.bind (run row11394Orientation.signs 18 0x70657692659292bab2a6a296928698b597b586a592a582a5a2659254425395ba65ba53a7)) = box11394_14_gram37_run0 := by decide +kernel

private theorem box11394_14_gram37_run : box11394_14_gram36_left.bind (run row11394Orientation.signs 18 0x70657692659292bab2a6a296928698b597b586a592a582a5a2659254425395ba65ba53a7) = box11394_14_gram37_run0 :=
  box11394_14_gram37_run0_eq

def box11394_14_gram37 : Tree 12 := .close 18 0x70657692659292bab2a6a296928698b597b586a592a582a5a2659254425395ba65ba53a7
private theorem box11394_14_gram37_checked : box11394_14_gram37.checkToFrom row11394Orientation.signs (fun _ => false) box11394_14_gram36_left = true :=
  Tree.checkToFrom_close_eq box11394_14_gram37_run (by decide +kernel)

private def box11394_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_14_gram36_right.bind (run row11394Orientation.signs 9 0x928586a582a5a2659254425395ba65ba53a7))).map Grid.toRows)
private def box11394_14_gram38_run0 : Option (Grid 12) := box11394_14_gram38_run0Rows.map Grid.ofRows
private theorem box11394_14_gram38_run0_eq : (box11394_14_gram36_right.bind (run row11394Orientation.signs 9 0x928586a582a5a2659254425395ba65ba53a7)) = box11394_14_gram38_run0 := by decide +kernel

private theorem box11394_14_gram38_run : box11394_14_gram36_right.bind (run row11394Orientation.signs 9 0x928586a582a5a2659254425395ba65ba53a7) = box11394_14_gram38_run0 :=
  box11394_14_gram38_run0_eq

private def box11394_14_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_14_gram38_run0 0 0 5 11 (-54841757565771) false).map Grid.toRows)
private def box11394_14_gram38_left : Option (Grid 12) := box11394_14_gram38_leftRows.map Grid.ofRows
private theorem box11394_14_gram38_left_eq : splitChild? row11394Orientation.signs box11394_14_gram38_run0 0 0 5 11 (-54841757565771) false = box11394_14_gram38_left := by decide +kernel

private def box11394_14_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_14_gram38_run0 0 0 5 11 (-54841757565771) true).map Grid.toRows)
private def box11394_14_gram38_right : Option (Grid 12) := box11394_14_gram38_rightRows.map Grid.ofRows
private theorem box11394_14_gram38_right_eq : splitChild? row11394Orientation.signs box11394_14_gram38_run0 0 0 5 11 (-54841757565771) true = box11394_14_gram38_right := by decide +kernel

private def box11394_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_14_gram38_left.bind (run row11394Orientation.signs 10 0x965295ba92baa2b6b296928698b582b5b8a5b285))).map Grid.toRows)
private def box11394_14_gram39_run0 : Option (Grid 12) := box11394_14_gram39_run0Rows.map Grid.ofRows
private theorem box11394_14_gram39_run0_eq : (box11394_14_gram38_left.bind (run row11394Orientation.signs 10 0x965295ba92baa2b6b296928698b582b5b8a5b285)) = box11394_14_gram39_run0 := by decide +kernel

private theorem box11394_14_gram39_run : box11394_14_gram38_left.bind (run row11394Orientation.signs 10 0x965295ba92baa2b6b296928698b582b5b8a5b285) = box11394_14_gram39_run0 :=
  box11394_14_gram39_run0_eq

def box11394_14_gram39 : Tree 12 := .close 10 0x965295ba92baa2b6b296928698b582b5b8a5b285
private theorem box11394_14_gram39_checked : box11394_14_gram39.checkToFrom row11394Orientation.signs (fun _ => false) box11394_14_gram38_left = true :=
  Tree.checkToFrom_close_eq box11394_14_gram39_run (by decide +kernel)

private def box11394_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_14_gram38_right.bind (run row11394Orientation.signs 15 0x716576926592615295ba65ba51a72187928698b5a7b597b587b582b5b8a5))).map Grid.toRows)
private def box11394_14_gram40_run0 : Option (Grid 12) := box11394_14_gram40_run0Rows.map Grid.ofRows
private theorem box11394_14_gram40_run0_eq : (box11394_14_gram38_right.bind (run row11394Orientation.signs 15 0x716576926592615295ba65ba51a72187928698b5a7b597b587b582b5b8a5)) = box11394_14_gram40_run0 := by decide +kernel

private theorem box11394_14_gram40_run : box11394_14_gram38_right.bind (run row11394Orientation.signs 15 0x716576926592615295ba65ba51a72187928698b5a7b597b587b582b5b8a5) = box11394_14_gram40_run0 :=
  box11394_14_gram40_run0_eq

def box11394_14_gram40 : Tree 12 := .close 15 0x716576926592615295ba65ba51a72187928698b5a7b597b587b582b5b8a5
private theorem box11394_14_gram40_checked : box11394_14_gram40.checkToFrom row11394Orientation.signs (fun _ => false) box11394_14_gram38_right = true :=
  Tree.checkToFrom_close_eq box11394_14_gram40_run (by decide +kernel)

def box11394_14_gram38 : Tree 12 := .split 9 0x928586a582a5a2659254425395ba65ba53a7 5 11 (-54841757565771) box11394_14_gram39 box11394_14_gram40
private theorem box11394_14_gram38_checked : box11394_14_gram38.checkToFrom row11394Orientation.signs (fun _ => false) box11394_14_gram36_right = true :=
  Tree.checkToFrom_split_eq box11394_14_gram38_run box11394_14_gram38_left_eq box11394_14_gram38_right_eq box11394_14_gram39_checked box11394_14_gram40_checked

def box11394_14_gram36 : Tree 12 := .split 0 0x0 5 10 (80694146463875) box11394_14_gram37 box11394_14_gram38
private theorem box11394_14_gram36_checked : box11394_14_gram36.checkToFrom row11394Orientation.signs (fun _ => false) box11394_14_gram35_left = true :=
  Tree.checkToFrom_split_eq box11394_14_gram36_run box11394_14_gram36_left_eq box11394_14_gram36_right_eq box11394_14_gram37_checked box11394_14_gram38_checked

private def box11394_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_14_gram35_right.bind (run row11394Orientation.signs 32 0x93646493937264716351321021b843b751a77496a17682a5b1a5b475b375b1759764748381436452615265718271765121304320531051a76497b276a276a1767483506261527651324140312130432051a7a17661527651324140312130432064baa4b951a7a176b475647574836072615270816571324140312130432051a7a1766152324140312130432051a7a17661523241403176b951a7a17697b576b543756175925481734253615295ba65ba53b787b574b5))).map Grid.toRows)
private def box11394_14_gram41_run0 : Option (Grid 12) := box11394_14_gram41_run0Rows.map Grid.ofRows
private theorem box11394_14_gram41_run0_eq : (box11394_14_gram35_right.bind (run row11394Orientation.signs 32 0x93646493937264716351321021b843b751a77496a17682a5b1a5b475b375b1759764748381436452615265718271765121304320531051a76497b276a276a1767483506261527651324140312130432051a7a17661527651324140312130432064baa4b951a7a176b475647574836072615270816571324140312130432051a7a1766152324140312130432051a7a17661523241403176b951a7a17697b576b543756175925481734253615295ba65ba53b787b574b5)) = box11394_14_gram41_run0 := by decide +kernel

private def box11394_14_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_14_gram41_run0.bind (run row11394Orientation.signs 32 0x93646493937264716351321021b843b751a77496a17682a5b1a5b475b375b1759764748381436452615265718271765121304320531051a76497b276a276a1767483506261527651324140312130432051a7a17661527651324140312130432064baa4b951a7a176b475647574836072615270816571))).map Grid.toRows)
private def box11394_14_gram41_run32 : Option (Grid 12) := box11394_14_gram41_run32Rows.map Grid.ofRows
private theorem box11394_14_gram41_run32_eq : (box11394_14_gram41_run0.bind (run row11394Orientation.signs 32 0x93646493937264716351321021b843b751a77496a17682a5b1a5b475b375b1759764748381436452615265718271765121304320531051a76497b276a276a1767483506261527651324140312130432051a7a17661527651324140312130432064baa4b951a7a176b475647574836072615270816571)) = box11394_14_gram41_run32 := by decide +kernel

private def box11394_14_gram41_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_14_gram41_run32.bind (run row11394Orientation.signs 27 0x93646493937264716351321021b843b751a77496a17682a5b1a5b475b375b17597647483814364526152657182717651213043205310))).map Grid.toRows)
private def box11394_14_gram41_run64 : Option (Grid 12) := box11394_14_gram41_run64Rows.map Grid.ofRows
private theorem box11394_14_gram41_run64_eq : (box11394_14_gram41_run32.bind (run row11394Orientation.signs 27 0x93646493937264716351321021b843b751a77496a17682a5b1a5b475b375b17597647483814364526152657182717651213043205310)) = box11394_14_gram41_run64 := by decide +kernel

private theorem box11394_14_gram41_run : box11394_14_gram35_right.bind (run row11394Orientation.signs 91 0x93646493937264716351321021b843b751a77496a17682a5b1a5b475b375b1759764748381436452615265718271765121304320531051a76497b276a276a1767483506261527651324140312130432051a7a17661527651324140312130432064baa4b951a7a176b475647574836072615270816571324140312130432051a7a1766152324140312130432051a7a17661523241403176b951a7a17697b576b543756175925481734253615295ba65ba53b787b574b5) = box11394_14_gram41_run64 :=
  run_from_eq row11394Orientation.signs 32 59 0x93646493937264716351321021b843b751a77496a17682a5b1a5b475b375b1759764748381436452615265718271765121304320531051a76497b276a276a1767483506261527651324140312130432051a7a17661527651324140312130432064baa4b951a7a176b475647574836072615270816571324140312130432051a7a1766152324140312130432051a7a17661523241403176b951a7a17697b576b543756175925481734253615295ba65ba53b787b574b5 box11394_14_gram41_run0_eq (run_from_eq row11394Orientation.signs 32 27 0x93646493937264716351321021b843b751a77496a17682a5b1a5b475b375b1759764748381436452615265718271765121304320531051a76497b276a276a1767483506261527651324140312130432051a7a17661527651324140312130432064baa4b951a7a176b475647574836072615270816571 box11394_14_gram41_run32_eq (box11394_14_gram41_run64_eq))

def box11394_14_gram41 : Tree 12 := .close 91 0x93646493937264716351321021b843b751a77496a17682a5b1a5b475b375b1759764748381436452615265718271765121304320531051a76497b276a276a1767483506261527651324140312130432051a7a17661527651324140312130432064baa4b951a7a176b475647574836072615270816571324140312130432051a7a1766152324140312130432051a7a17661523241403176b951a7a17697b576b543756175925481734253615295ba65ba53b787b574b5
private theorem box11394_14_gram41_checked : box11394_14_gram41.checkToFrom row11394Orientation.signs (fun _ => false) box11394_14_gram35_right = true :=
  Tree.checkToFrom_close_eq box11394_14_gram41_run (by decide +kernel)

def box11394_14_gram35 : Tree 12 := .split 7 0x51a7a172a2b6b27676b565ba2130 5 11 (-46153959130084) box11394_14_gram36 box11394_14_gram41
private theorem box11394_14_gram35_checked : box11394_14_gram35.checkToFrom row11394Orientation.signs (fun _ => false) box11394_14_gram29_right = true :=
  Tree.checkToFrom_split_eq box11394_14_gram35_run box11394_14_gram35_left_eq box11394_14_gram35_right_eq box11394_14_gram36_checked box11394_14_gram41_checked

def box11394_14_gram29 : Tree 12 := .split 10 0x32707032327070323270703232707081875087b5 5 10 (63388885062153) box11394_14_gram30 box11394_14_gram35
private theorem box11394_14_gram29_checked : box11394_14_gram29.checkToFrom row11394Orientation.signs (fun _ => false) box11394_14_gram11_right = true :=
  Tree.checkToFrom_split_eq box11394_14_gram29_run box11394_14_gram29_left_eq box11394_14_gram29_right_eq box11394_14_gram30_checked box11394_14_gram35_checked

def box11394_14_gram11 : Tree 12 := .split 0 0x0 5 11 (-63529556001458) box11394_14_gram12 box11394_14_gram29
private theorem box11394_14_gram11_checked : box11394_14_gram11.checkToFrom row11394Orientation.signs (fun _ => false) box11394_14_gram10_left = true :=
  Tree.checkToFrom_split_eq box11394_14_gram11_run box11394_14_gram11_left_eq box11394_14_gram11_right_eq box11394_14_gram12_checked box11394_14_gram29_checked

private def box11394_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_14_gram10_right.bind (run row11394Orientation.signs 23 0xa1723241403121304320324140312130432032414031213043203241213032412130324121308753425353a853a7))).map Grid.toRows)
private def box11394_14_gram42_run0 : Option (Grid 12) := box11394_14_gram42_run0Rows.map Grid.ofRows
private theorem box11394_14_gram42_run0_eq : (box11394_14_gram10_right.bind (run row11394Orientation.signs 23 0xa1723241403121304320324140312130432032414031213043203241213032412130324121308753425353a853a7)) = box11394_14_gram42_run0 := by decide +kernel

private theorem box11394_14_gram42_run : box11394_14_gram10_right.bind (run row11394Orientation.signs 23 0xa1723241403121304320324140312130432032414031213043203241213032412130324121308753425353a853a7) = box11394_14_gram42_run0 :=
  box11394_14_gram42_run0_eq

private def box11394_14_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_14_gram42_run0 0 0 5 11 (-63529556001458) false).map Grid.toRows)
private def box11394_14_gram42_left : Option (Grid 12) := box11394_14_gram42_leftRows.map Grid.ofRows
private theorem box11394_14_gram42_left_eq : splitChild? row11394Orientation.signs box11394_14_gram42_run0 0 0 5 11 (-63529556001458) false = box11394_14_gram42_left := by decide +kernel

private def box11394_14_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_14_gram42_run0 0 0 5 11 (-63529556001458) true).map Grid.toRows)
private def box11394_14_gram42_right : Option (Grid 12) := box11394_14_gram42_rightRows.map Grid.ofRows
private theorem box11394_14_gram42_right_eq : splitChild? row11394Orientation.signs box11394_14_gram42_run0 0 0 5 11 (-63529556001458) true = box11394_14_gram42_right := by decide +kernel

private def box11394_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_14_gram42_left.bind (run row11394Orientation.signs 21 0x312021b8b2a682a5b1948143a5b29152b13295ba92bab4a951a7a2b692b6b2a6a4b5a2b5b4a5b1a5a571))).map Grid.toRows)
private def box11394_14_gram43_run0 : Option (Grid 12) := box11394_14_gram43_run0Rows.map Grid.ofRows
private theorem box11394_14_gram43_run0_eq : (box11394_14_gram42_left.bind (run row11394Orientation.signs 21 0x312021b8b2a682a5b1948143a5b29152b13295ba92bab4a951a7a2b692b6b2a6a4b5a2b5b4a5b1a5a571)) = box11394_14_gram43_run0 := by decide +kernel

private theorem box11394_14_gram43_run : box11394_14_gram42_left.bind (run row11394Orientation.signs 21 0x312021b8b2a682a5b1948143a5b29152b13295ba92bab4a951a7a2b692b6b2a6a4b5a2b5b4a5b1a5a571) = box11394_14_gram43_run0 :=
  box11394_14_gram43_run0_eq

def box11394_14_gram43 : Tree 12 := .close 21 0x312021b8b2a682a5b1948143a5b29152b13295ba92bab4a951a7a2b692b6b2a6a4b5a2b5b4a5b1a5a571
private theorem box11394_14_gram43_checked : box11394_14_gram43.checkToFrom row11394Orientation.signs (fun _ => false) box11394_14_gram42_left = true :=
  Tree.checkToFrom_close_eq box11394_14_gram43_run (by decide +kernel)

private def box11394_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_14_gram42_right.bind (run row11394Orientation.signs 31 0xb1522130321021b851a7b2a682a5b1a5a285a172a57182712130a2b6b2a6a285b1758143a172827132412130432051a787b58143a1723241403121304320))).map Grid.toRows)
private def box11394_14_gram44_run0 : Option (Grid 12) := box11394_14_gram44_run0Rows.map Grid.ofRows
private theorem box11394_14_gram44_run0_eq : (box11394_14_gram42_right.bind (run row11394Orientation.signs 31 0xb1522130321021b851a7b2a682a5b1a5a285a172a57182712130a2b6b2a6a285b1758143a172827132412130432051a787b58143a1723241403121304320)) = box11394_14_gram44_run0 := by decide +kernel

private theorem box11394_14_gram44_run : box11394_14_gram42_right.bind (run row11394Orientation.signs 31 0xb1522130321021b851a7b2a682a5b1a5a285a172a57182712130a2b6b2a6a285b1758143a172827132412130432051a787b58143a1723241403121304320) = box11394_14_gram44_run0 :=
  box11394_14_gram44_run0_eq

def box11394_14_gram44 : Tree 12 := .close 31 0xb1522130321021b851a7b2a682a5b1a5a285a172a57182712130a2b6b2a6a285b1758143a172827132412130432051a787b58143a1723241403121304320
private theorem box11394_14_gram44_checked : box11394_14_gram44.checkToFrom row11394Orientation.signs (fun _ => false) box11394_14_gram42_right = true :=
  Tree.checkToFrom_close_eq box11394_14_gram44_run (by decide +kernel)

def box11394_14_gram42 : Tree 12 := .split 23 0xa1723241403121304320324140312130432032414031213043203241213032412130324121308753425353a853a7 5 11 (-63529556001458) box11394_14_gram43 box11394_14_gram44
private theorem box11394_14_gram42_checked : box11394_14_gram42.checkToFrom row11394Orientation.signs (fun _ => false) box11394_14_gram10_right = true :=
  Tree.checkToFrom_split_eq box11394_14_gram42_run box11394_14_gram42_left_eq box11394_14_gram42_right_eq box11394_14_gram43_checked box11394_14_gram44_checked

def box11394_14_gram10 : Tree 12 := .split 0 0x0 5 10 (97999407865597) box11394_14_gram11 box11394_14_gram42
private theorem box11394_14_gram10_checked : box11394_14_gram10.checkToFrom row11394Orientation.signs (fun _ => false) box11394_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box11394_14_gram10_run box11394_14_gram10_left_eq box11394_14_gram10_right_eq box11394_14_gram11_checked box11394_14_gram42_checked

def box11394_14_gram0 : Tree 12 := .split 18 0x4031b4a98143a4b9b4a9a2b6b2764381a4b9b384a3849384a1848143b372a3726372b072 5 11 (-98280749744206) box11394_14_gram1 box11394_14_gram10
private theorem box11394_14_gram0_checked : box11394_14_gram0.checkToFrom row11394Orientation.signs (fun _ => false) box11394_14_start = true :=
  Tree.checkToFrom_split_eq box11394_14_gram0_run box11394_14_gram0_left_eq box11394_14_gram0_right_eq box11394_14_gram1_checked box11394_14_gram10_checked

def box11394_14 : CoherenceTree 12 := .box box11394_14_gram0

theorem box11394_14_checked : box11394_14.withAngles row11394Pattern row11394Orientation.signs row11394Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11394Pattern) (s := row11394Orientation.signs) (cuts := row11394Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box11394_14_gram0)
    box11394_14_start_eq box11394_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
