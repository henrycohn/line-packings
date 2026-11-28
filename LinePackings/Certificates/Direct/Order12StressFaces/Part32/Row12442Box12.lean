module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12442Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12442Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12442 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12442_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12442Pattern row12442Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box12442_12_start : Option (Grid 12) := box12442_12_startRows.map Grid.ofRows
private theorem box12442_12_start_eq : (some (angleStart row12442Pattern row12442Cuts (208221114021707, 208590549928640))) = box12442_12_start := by decide +kernel

private def box12442_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_12_start.bind (run row12442Orientation.signs 4 0x21303270b1a44253))).map Grid.toRows)
private def box12442_12_gram0_run0 : Option (Grid 12) := box12442_12_gram0_run0Rows.map Grid.ofRows
private theorem box12442_12_gram0_run0_eq : (box12442_12_start.bind (run row12442Orientation.signs 4 0x21303270b1a44253)) = box12442_12_gram0_run0 := by decide +kernel

private theorem box12442_12_gram0_run : box12442_12_start.bind (run row12442Orientation.signs 4 0x21303270b1a44253) = box12442_12_gram0_run0 :=
  box12442_12_gram0_run0_eq

private def box12442_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_12_gram0_run0 0 0 4 6 (-115134239152676) false).map Grid.toRows)
private def box12442_12_gram0_left : Option (Grid 12) := box12442_12_gram0_leftRows.map Grid.ofRows
private theorem box12442_12_gram0_left_eq : splitChild? row12442Orientation.signs box12442_12_gram0_run0 0 0 4 6 (-115134239152676) false = box12442_12_gram0_left := by decide +kernel

private def box12442_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_12_gram0_run0 0 0 4 6 (-115134239152676) true).map Grid.toRows)
private def box12442_12_gram0_right : Option (Grid 12) := box12442_12_gram0_rightRows.map Grid.ofRows
private theorem box12442_12_gram0_right_eq : splitChild? row12442Orientation.signs box12442_12_gram0_run0 0 0 4 6 (-115134239152676) true = box12442_12_gram0_right := by decide +kernel

private theorem box12442_12_gram1_run : box12442_12_gram0_left.bind (run row12442Orientation.signs 0 0x0) = box12442_12_gram0_left :=
  run_from_zero row12442Orientation.signs 0 box12442_12_gram0_left

private def box12442_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_12_gram0_left 0 0 5 6 (82617212734041) false).map Grid.toRows)
private def box12442_12_gram1_left : Option (Grid 12) := box12442_12_gram1_leftRows.map Grid.ofRows
private theorem box12442_12_gram1_left_eq : splitChild? row12442Orientation.signs box12442_12_gram0_left 0 0 5 6 (82617212734041) false = box12442_12_gram1_left := by decide +kernel

private def box12442_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_12_gram0_left 0 0 5 6 (82617212734041) true).map Grid.toRows)
private def box12442_12_gram1_right : Option (Grid 12) := box12442_12_gram1_rightRows.map Grid.ofRows
private theorem box12442_12_gram1_right_eq : splitChild? row12442Orientation.signs box12442_12_gram0_left 0 0 5 6 (82617212734041) true = box12442_12_gram1_right := by decide +kernel

private def box12442_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_12_gram1_left.bind (run row12442Orientation.signs 6 0x403143719765746565b2b265))).map Grid.toRows)
private def box12442_12_gram2_run0 : Option (Grid 12) := box12442_12_gram2_run0Rows.map Grid.ofRows
private theorem box12442_12_gram2_run0_eq : (box12442_12_gram1_left.bind (run row12442Orientation.signs 6 0x403143719765746565b2b265)) = box12442_12_gram2_run0 := by decide +kernel

private theorem box12442_12_gram2_run : box12442_12_gram1_left.bind (run row12442Orientation.signs 6 0x403143719765746565b2b265) = box12442_12_gram2_run0 :=
  box12442_12_gram2_run0_eq

private def box12442_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_12_gram2_run0 0 0 4 6 (-159407277986785) false).map Grid.toRows)
private def box12442_12_gram2_left : Option (Grid 12) := box12442_12_gram2_leftRows.map Grid.ofRows
private theorem box12442_12_gram2_left_eq : splitChild? row12442Orientation.signs box12442_12_gram2_run0 0 0 4 6 (-159407277986785) false = box12442_12_gram2_left := by decide +kernel

private def box12442_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_12_gram2_run0 0 0 4 6 (-159407277986785) true).map Grid.toRows)
private def box12442_12_gram2_right : Option (Grid 12) := box12442_12_gram2_rightRows.map Grid.ofRows
private theorem box12442_12_gram2_right_eq : splitChild? row12442Orientation.signs box12442_12_gram2_run0 0 0 4 6 (-159407277986785) true = box12442_12_gram2_right := by decide +kernel

private def box12442_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_12_gram2_left.bind (run row12442Orientation.signs 1 0x6042))).map Grid.toRows)
private def box12442_12_gram3_run0 : Option (Grid 12) := box12442_12_gram3_run0Rows.map Grid.ofRows
private theorem box12442_12_gram3_run0_eq : (box12442_12_gram2_left.bind (run row12442Orientation.signs 1 0x6042)) = box12442_12_gram3_run0 := by decide +kernel

private theorem box12442_12_gram3_run : box12442_12_gram2_left.bind (run row12442Orientation.signs 1 0x6042) = box12442_12_gram3_run0 :=
  box12442_12_gram3_run0_eq

def box12442_12_gram3 : Tree 12 := .close 1 0x6042
private theorem box12442_12_gram3_checked : box12442_12_gram3.checkToFrom row12442Orientation.signs (fun _ => false) box12442_12_gram2_left = true :=
  Tree.checkToFrom_close_eq box12442_12_gram3_run (by decide +kernel)

private def box12442_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_12_gram2_right.bind (run row12442Orientation.signs 4 0x6194917297a4a964))).map Grid.toRows)
private def box12442_12_gram4_run0 : Option (Grid 12) := box12442_12_gram4_run0Rows.map Grid.ofRows
private theorem box12442_12_gram4_run0_eq : (box12442_12_gram2_right.bind (run row12442Orientation.signs 4 0x6194917297a4a964)) = box12442_12_gram4_run0 := by decide +kernel

private theorem box12442_12_gram4_run : box12442_12_gram2_right.bind (run row12442Orientation.signs 4 0x6194917297a4a964) = box12442_12_gram4_run0 :=
  box12442_12_gram4_run0_eq

private def box12442_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_12_gram4_run0 0 0 5 6 (59162009392141) false).map Grid.toRows)
private def box12442_12_gram4_left : Option (Grid 12) := box12442_12_gram4_leftRows.map Grid.ofRows
private theorem box12442_12_gram4_left_eq : splitChild? row12442Orientation.signs box12442_12_gram4_run0 0 0 5 6 (59162009392141) false = box12442_12_gram4_left := by decide +kernel

private def box12442_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_12_gram4_run0 0 0 5 6 (59162009392141) true).map Grid.toRows)
private def box12442_12_gram4_right : Option (Grid 12) := box12442_12_gram4_rightRows.map Grid.ofRows
private theorem box12442_12_gram4_right_eq : splitChild? row12442Orientation.signs box12442_12_gram4_run0 0 0 5 6 (59162009392141) true = box12442_12_gram4_right := by decide +kernel

private def box12442_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_12_gram4_left.bind (run row12442Orientation.signs 1 0xb652))).map Grid.toRows)
private def box12442_12_gram5_run0 : Option (Grid 12) := box12442_12_gram5_run0Rows.map Grid.ofRows
private theorem box12442_12_gram5_run0_eq : (box12442_12_gram4_left.bind (run row12442Orientation.signs 1 0xb652)) = box12442_12_gram5_run0 := by decide +kernel

private theorem box12442_12_gram5_run : box12442_12_gram4_left.bind (run row12442Orientation.signs 1 0xb652) = box12442_12_gram5_run0 :=
  box12442_12_gram5_run0_eq

def box12442_12_gram5 : Tree 12 := .close 1 0xb652
private theorem box12442_12_gram5_checked : box12442_12_gram5.checkToFrom row12442Orientation.signs (fun _ => false) box12442_12_gram4_left = true :=
  Tree.checkToFrom_close_eq box12442_12_gram5_run (by decide +kernel)

private def box12442_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_12_gram4_right.bind (run row12442Orientation.signs 32 0xb432b46143213210b39821b661b4b9a2b16261529342a26143212130321021b6b1a261522130321021b6b1645164b1a2b152213021ba6194b1649172b1523240213097a461949172403132402130a276a96597a476a46154a57143714031324043a751a77465b2654265a5645164))).map Grid.toRows)
private def box12442_12_gram6_run0 : Option (Grid 12) := box12442_12_gram6_run0Rows.map Grid.ofRows
private theorem box12442_12_gram6_run0_eq : (box12442_12_gram4_right.bind (run row12442Orientation.signs 32 0xb432b46143213210b39821b661b4b9a2b16261529342a26143212130321021b6b1a261522130321021b6b1645164b1a2b152213021ba6194b1649172b1523240213097a461949172403132402130a276a96597a476a46154a57143714031324043a751a77465b2654265a5645164)) = box12442_12_gram6_run0 := by decide +kernel

private def box12442_12_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_12_gram6_run0.bind (run row12442Orientation.signs 23 0xb432b46143213210b39821b661b4b9a2b16261529342a26143212130321021b6b1a261522130321021b6b1645164))).map Grid.toRows)
private def box12442_12_gram6_run32 : Option (Grid 12) := box12442_12_gram6_run32Rows.map Grid.ofRows
private theorem box12442_12_gram6_run32_eq : (box12442_12_gram6_run0.bind (run row12442Orientation.signs 23 0xb432b46143213210b39821b661b4b9a2b16261529342a26143212130321021b6b1a261522130321021b6b1645164)) = box12442_12_gram6_run32 := by decide +kernel

private theorem box12442_12_gram6_run : box12442_12_gram4_right.bind (run row12442Orientation.signs 55 0xb432b46143213210b39821b661b4b9a2b16261529342a26143212130321021b6b1a261522130321021b6b1645164b1a2b152213021ba6194b1649172b1523240213097a461949172403132402130a276a96597a476a46154a57143714031324043a751a77465b2654265a5645164) = box12442_12_gram6_run32 :=
  run_from_eq row12442Orientation.signs 32 23 0xb432b46143213210b39821b661b4b9a2b16261529342a26143212130321021b6b1a261522130321021b6b1645164b1a2b152213021ba6194b1649172b1523240213097a461949172403132402130a276a96597a476a46154a57143714031324043a751a77465b2654265a5645164 box12442_12_gram6_run0_eq (box12442_12_gram6_run32_eq)

def box12442_12_gram6 : Tree 12 := .close 55 0xb432b46143213210b39821b661b4b9a2b16261529342a26143212130321021b6b1a261522130321021b6b1645164b1a2b152213021ba6194b1649172b1523240213097a461949172403132402130a276a96597a476a46154a57143714031324043a751a77465b2654265a5645164
private theorem box12442_12_gram6_checked : box12442_12_gram6.checkToFrom row12442Orientation.signs (fun _ => false) box12442_12_gram4_right = true :=
  Tree.checkToFrom_close_eq box12442_12_gram6_run (by decide +kernel)

def box12442_12_gram4 : Tree 12 := .split 4 0x6194917297a4a964 5 6 (59162009392141) box12442_12_gram5 box12442_12_gram6
private theorem box12442_12_gram4_checked : box12442_12_gram4.checkToFrom row12442Orientation.signs (fun _ => false) box12442_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box12442_12_gram4_run box12442_12_gram4_left_eq box12442_12_gram4_right_eq box12442_12_gram5_checked box12442_12_gram6_checked

def box12442_12_gram2 : Tree 12 := .split 6 0x403143719765746565b2b265 4 6 (-159407277986785) box12442_12_gram3 box12442_12_gram4
private theorem box12442_12_gram2_checked : box12442_12_gram2.checkToFrom row12442Orientation.signs (fun _ => false) box12442_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box12442_12_gram2_run box12442_12_gram2_left_eq box12442_12_gram2_right_eq box12442_12_gram3_checked box12442_12_gram4_checked

private def box12442_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_12_gram1_right.bind (run row12442Orientation.signs 2 0x70417465))).map Grid.toRows)
private def box12442_12_gram7_run0 : Option (Grid 12) := box12442_12_gram7_run0Rows.map Grid.ofRows
private theorem box12442_12_gram7_run0_eq : (box12442_12_gram1_right.bind (run row12442Orientation.signs 2 0x70417465)) = box12442_12_gram7_run0 := by decide +kernel

private theorem box12442_12_gram7_run : box12442_12_gram1_right.bind (run row12442Orientation.signs 2 0x70417465) = box12442_12_gram7_run0 :=
  box12442_12_gram7_run0_eq

def box12442_12_gram7 : Tree 12 := .close 2 0x70417465
private theorem box12442_12_gram7_checked : box12442_12_gram7.checkToFrom row12442Orientation.signs (fun _ => false) box12442_12_gram1_right = true :=
  Tree.checkToFrom_close_eq box12442_12_gram7_run (by decide +kernel)

def box12442_12_gram1 : Tree 12 := .split 0 0x0 5 6 (82617212734041) box12442_12_gram2 box12442_12_gram7
private theorem box12442_12_gram1_checked : box12442_12_gram1.checkToFrom row12442Orientation.signs (fun _ => false) box12442_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box12442_12_gram1_run box12442_12_gram1_left_eq box12442_12_gram1_right_eq box12442_12_gram2_checked box12442_12_gram7_checked

private theorem box12442_12_gram8_run : box12442_12_gram0_right.bind (run row12442Orientation.signs 0 0x0) = box12442_12_gram0_right :=
  run_from_zero row12442Orientation.signs 0 box12442_12_gram0_right

private def box12442_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_12_gram0_right 0 0 5 6 (115134239152676) false).map Grid.toRows)
private def box12442_12_gram8_left : Option (Grid 12) := box12442_12_gram8_leftRows.map Grid.ofRows
private theorem box12442_12_gram8_left_eq : splitChild? row12442Orientation.signs box12442_12_gram0_right 0 0 5 6 (115134239152676) false = box12442_12_gram8_left := by decide +kernel

private def box12442_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_12_gram0_right 0 0 5 6 (115134239152676) true).map Grid.toRows)
private def box12442_12_gram8_right : Option (Grid 12) := box12442_12_gram8_rightRows.map Grid.ofRows
private theorem box12442_12_gram8_right_eq : splitChild? row12442Orientation.signs box12442_12_gram0_right 0 0 5 6 (115134239152676) true = box12442_12_gram8_right := by decide +kernel

private theorem box12442_12_gram9_run : box12442_12_gram8_left.bind (run row12442Orientation.signs 0 0x0) = box12442_12_gram8_left :=
  run_from_zero row12442Orientation.signs 0 box12442_12_gram8_left

private def box12442_12_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_12_gram8_left 0 0 4 6 (-70861200318567) false).map Grid.toRows)
private def box12442_12_gram9_left : Option (Grid 12) := box12442_12_gram9_leftRows.map Grid.ofRows
private theorem box12442_12_gram9_left_eq : splitChild? row12442Orientation.signs box12442_12_gram8_left 0 0 4 6 (-70861200318567) false = box12442_12_gram9_left := by decide +kernel

private def box12442_12_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_12_gram8_left 0 0 4 6 (-70861200318567) true).map Grid.toRows)
private def box12442_12_gram9_right : Option (Grid 12) := box12442_12_gram9_rightRows.map Grid.ofRows
private theorem box12442_12_gram9_right_eq : splitChild? row12442Orientation.signs box12442_12_gram8_left 0 0 4 6 (-70861200318567) true = box12442_12_gram9_right := by decide +kernel

private def box12442_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_12_gram9_left.bind (run row12442Orientation.signs 2 0x86b4a964))).map Grid.toRows)
private def box12442_12_gram10_run0 : Option (Grid 12) := box12442_12_gram10_run0Rows.map Grid.ofRows
private theorem box12442_12_gram10_run0_eq : (box12442_12_gram9_left.bind (run row12442Orientation.signs 2 0x86b4a964)) = box12442_12_gram10_run0 := by decide +kernel

private theorem box12442_12_gram10_run : box12442_12_gram9_left.bind (run row12442Orientation.signs 2 0x86b4a964) = box12442_12_gram10_run0 :=
  box12442_12_gram10_run0_eq

private def box12442_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_12_gram10_run0 0 0 5 6 (70861200318567) false).map Grid.toRows)
private def box12442_12_gram10_left : Option (Grid 12) := box12442_12_gram10_leftRows.map Grid.ofRows
private theorem box12442_12_gram10_left_eq : splitChild? row12442Orientation.signs box12442_12_gram10_run0 0 0 5 6 (70861200318567) false = box12442_12_gram10_left := by decide +kernel

private def box12442_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_12_gram10_run0 0 0 5 6 (70861200318567) true).map Grid.toRows)
private def box12442_12_gram10_right : Option (Grid 12) := box12442_12_gram10_rightRows.map Grid.ofRows
private theorem box12442_12_gram10_right_eq : splitChild? row12442Orientation.signs box12442_12_gram10_run0 0 0 5 6 (70861200318567) true = box12442_12_gram10_right := by decide +kernel

private def box12442_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_12_gram10_left.bind (run row12442Orientation.signs 4 0xb652b26565b2b265))).map Grid.toRows)
private def box12442_12_gram11_run0 : Option (Grid 12) := box12442_12_gram11_run0Rows.map Grid.ofRows
private theorem box12442_12_gram11_run0_eq : (box12442_12_gram10_left.bind (run row12442Orientation.signs 4 0xb652b26565b2b265)) = box12442_12_gram11_run0 := by decide +kernel

private theorem box12442_12_gram11_run : box12442_12_gram10_left.bind (run row12442Orientation.signs 4 0xb652b26565b2b265) = box12442_12_gram11_run0 :=
  box12442_12_gram11_run0_eq

def box12442_12_gram11 : Tree 12 := .close 4 0xb652b26565b2b265
private theorem box12442_12_gram11_checked : box12442_12_gram11.checkToFrom row12442Orientation.signs (fun _ => false) box12442_12_gram10_left = true :=
  Tree.checkToFrom_close_eq box12442_12_gram11_run (by decide +kernel)

private def box12442_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_12_gram10_right.bind (run row12442Orientation.signs 4 0x917297a47465b265))).map Grid.toRows)
private def box12442_12_gram12_run0 : Option (Grid 12) := box12442_12_gram12_run0Rows.map Grid.ofRows
private theorem box12442_12_gram12_run0_eq : (box12442_12_gram10_right.bind (run row12442Orientation.signs 4 0x917297a47465b265)) = box12442_12_gram12_run0 := by decide +kernel

private theorem box12442_12_gram12_run : box12442_12_gram10_right.bind (run row12442Orientation.signs 4 0x917297a47465b265) = box12442_12_gram12_run0 :=
  box12442_12_gram12_run0_eq

private def box12442_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_12_gram12_run0 0 0 4 6 (-92997719735622) false).map Grid.toRows)
private def box12442_12_gram12_left : Option (Grid 12) := box12442_12_gram12_leftRows.map Grid.ofRows
private theorem box12442_12_gram12_left_eq : splitChild? row12442Orientation.signs box12442_12_gram12_run0 0 0 4 6 (-92997719735622) false = box12442_12_gram12_left := by decide +kernel

private def box12442_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_12_gram12_run0 0 0 4 6 (-92997719735622) true).map Grid.toRows)
private def box12442_12_gram12_right : Option (Grid 12) := box12442_12_gram12_rightRows.map Grid.ofRows
private theorem box12442_12_gram12_right_eq : splitChild? row12442Orientation.signs box12442_12_gram12_run0 0 0 4 6 (-92997719735622) true = box12442_12_gram12_right := by decide +kernel

private def box12442_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_12_gram12_left.bind (run row12442Orientation.signs 32 0x516261522130321021b6b1a2b152615221b6b1522130321021b6b1645164b15261522130321021baa1946194b16491645164b15261526194516491a6a27676a4a19461946154917251a7746597a4a964a564))).map Grid.toRows)
private def box12442_12_gram13_run0 : Option (Grid 12) := box12442_12_gram13_run0Rows.map Grid.ofRows
private theorem box12442_12_gram13_run0_eq : (box12442_12_gram12_left.bind (run row12442Orientation.signs 32 0x516261522130321021b6b1a2b152615221b6b1522130321021b6b1645164b15261522130321021baa1946194b16491645164b15261526194516491a6a27676a4a19461946154917251a7746597a4a964a564)) = box12442_12_gram13_run0 := by decide +kernel

private def box12442_12_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_12_gram13_run0.bind (run row12442Orientation.signs 9 0x516261522130321021b6b1a2b152615221b6))).map Grid.toRows)
private def box12442_12_gram13_run32 : Option (Grid 12) := box12442_12_gram13_run32Rows.map Grid.ofRows
private theorem box12442_12_gram13_run32_eq : (box12442_12_gram13_run0.bind (run row12442Orientation.signs 9 0x516261522130321021b6b1a2b152615221b6)) = box12442_12_gram13_run32 := by decide +kernel

private theorem box12442_12_gram13_run : box12442_12_gram12_left.bind (run row12442Orientation.signs 41 0x516261522130321021b6b1a2b152615221b6b1522130321021b6b1645164b15261522130321021baa1946194b16491645164b15261526194516491a6a27676a4a19461946154917251a7746597a4a964a564) = box12442_12_gram13_run32 :=
  run_from_eq row12442Orientation.signs 32 9 0x516261522130321021b6b1a2b152615221b6b1522130321021b6b1645164b15261522130321021baa1946194b16491645164b15261526194516491a6a27676a4a19461946154917251a7746597a4a964a564 box12442_12_gram13_run0_eq (box12442_12_gram13_run32_eq)

def box12442_12_gram13 : Tree 12 := .close 41 0x516261522130321021b6b1a2b152615221b6b1522130321021b6b1645164b15261522130321021baa1946194b16491645164b15261526194516491a6a27676a4a19461946154917251a7746597a4a964a564
private theorem box12442_12_gram13_checked : box12442_12_gram13.checkToFrom row12442Orientation.signs (fun _ => false) box12442_12_gram12_left = true :=
  Tree.checkToFrom_close_eq box12442_12_gram13_run (by decide +kernel)

private def box12442_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_12_gram12_right.bind (run row12442Orientation.signs 5 0x51a751a46194a964a564))).map Grid.toRows)
private def box12442_12_gram14_run0 : Option (Grid 12) := box12442_12_gram14_run0Rows.map Grid.ofRows
private theorem box12442_12_gram14_run0_eq : (box12442_12_gram12_right.bind (run row12442Orientation.signs 5 0x51a751a46194a964a564)) = box12442_12_gram14_run0 := by decide +kernel

private theorem box12442_12_gram14_run : box12442_12_gram12_right.bind (run row12442Orientation.signs 5 0x51a751a46194a964a564) = box12442_12_gram14_run0 :=
  box12442_12_gram14_run0_eq

private def box12442_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_12_gram14_run0 0 0 5 6 (92997719735621) false).map Grid.toRows)
private def box12442_12_gram14_left : Option (Grid 12) := box12442_12_gram14_leftRows.map Grid.ofRows
private theorem box12442_12_gram14_left_eq : splitChild? row12442Orientation.signs box12442_12_gram14_run0 0 0 5 6 (92997719735621) false = box12442_12_gram14_left := by decide +kernel

private def box12442_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_12_gram14_run0 0 0 5 6 (92997719735621) true).map Grid.toRows)
private def box12442_12_gram14_right : Option (Grid 12) := box12442_12_gram14_rightRows.map Grid.ofRows
private theorem box12442_12_gram14_right_eq : splitChild? row12442Orientation.signs box12442_12_gram14_run0 0 0 5 6 (92997719735621) true = box12442_12_gram14_right := by decide +kernel

private def box12442_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_12_gram14_left.bind (run row12442Orientation.signs 6 0x9172b9a497a4b4657465b265))).map Grid.toRows)
private def box12442_12_gram15_run0 : Option (Grid 12) := box12442_12_gram15_run0Rows.map Grid.ofRows
private theorem box12442_12_gram15_run0_eq : (box12442_12_gram14_left.bind (run row12442Orientation.signs 6 0x9172b9a497a4b4657465b265)) = box12442_12_gram15_run0 := by decide +kernel

private theorem box12442_12_gram15_run : box12442_12_gram14_left.bind (run row12442Orientation.signs 6 0x9172b9a497a4b4657465b265) = box12442_12_gram15_run0 :=
  box12442_12_gram15_run0_eq

private def box12442_12_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_12_gram15_run0 0 0 4 6 (-81929460027095) false).map Grid.toRows)
private def box12442_12_gram15_left : Option (Grid 12) := box12442_12_gram15_leftRows.map Grid.ofRows
private theorem box12442_12_gram15_left_eq : splitChild? row12442Orientation.signs box12442_12_gram15_run0 0 0 4 6 (-81929460027095) false = box12442_12_gram15_left := by decide +kernel

private def box12442_12_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_12_gram15_run0 0 0 4 6 (-81929460027095) true).map Grid.toRows)
private def box12442_12_gram15_right : Option (Grid 12) := box12442_12_gram15_rightRows.map Grid.ofRows
private theorem box12442_12_gram15_right_eq : splitChild? row12442Orientation.signs box12442_12_gram15_run0 0 0 4 6 (-81929460027095) true = box12442_12_gram15_right := by decide +kernel

private def box12442_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_12_gram15_left.bind (run row12442Orientation.signs 29 0x419691646154516261522130321021b66194b164916461522130321021b66194b16451649172b152615251a792b697a451a46194b964a964a564))).map Grid.toRows)
private def box12442_12_gram16_run0 : Option (Grid 12) := box12442_12_gram16_run0Rows.map Grid.ofRows
private theorem box12442_12_gram16_run0_eq : (box12442_12_gram15_left.bind (run row12442Orientation.signs 29 0x419691646154516261522130321021b66194b164916461522130321021b66194b16451649172b152615251a792b697a451a46194b964a964a564)) = box12442_12_gram16_run0 := by decide +kernel

private theorem box12442_12_gram16_run : box12442_12_gram15_left.bind (run row12442Orientation.signs 29 0x419691646154516261522130321021b66194b164916461522130321021b66194b16451649172b152615251a792b697a451a46194b964a964a564) = box12442_12_gram16_run0 :=
  box12442_12_gram16_run0_eq

def box12442_12_gram16 : Tree 12 := .close 29 0x419691646154516261522130321021b66194b164916461522130321021b66194b16451649172b152615251a792b697a451a46194b964a964a564
private theorem box12442_12_gram16_checked : box12442_12_gram16.checkToFrom row12442Orientation.signs (fun _ => false) box12442_12_gram15_left = true :=
  Tree.checkToFrom_close_eq box12442_12_gram16_run (by decide +kernel)

private def box12442_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_12_gram15_right.bind (run row12442Orientation.signs 32 0xa8b2a892b261a26182312130321082ba81ba21b6b164a154a89251626152a261a241823182302130321081ba21656194b1645164b152915261522130321082b6a8962154ba96426592b642b651a4b964a964a5649564))).map Grid.toRows)
private def box12442_12_gram17_run0 : Option (Grid 12) := box12442_12_gram17_run0Rows.map Grid.ofRows
private theorem box12442_12_gram17_run0_eq : (box12442_12_gram15_right.bind (run row12442Orientation.signs 32 0xa8b2a892b261a26182312130321082ba81ba21b6b164a154a89251626152a261a241823182302130321081ba21656194b1645164b152915261522130321082b6a8962154ba96426592b642b651a4b964a964a5649564)) = box12442_12_gram17_run0 := by decide +kernel

private def box12442_12_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_12_gram17_run0.bind (run row12442Orientation.signs 11 0xa8b2a892b261a26182312130321082ba81ba21b6b164))).map Grid.toRows)
private def box12442_12_gram17_run32 : Option (Grid 12) := box12442_12_gram17_run32Rows.map Grid.ofRows
private theorem box12442_12_gram17_run32_eq : (box12442_12_gram17_run0.bind (run row12442Orientation.signs 11 0xa8b2a892b261a26182312130321082ba81ba21b6b164)) = box12442_12_gram17_run32 := by decide +kernel

private theorem box12442_12_gram17_run : box12442_12_gram15_right.bind (run row12442Orientation.signs 43 0xa8b2a892b261a26182312130321082ba81ba21b6b164a154a89251626152a261a241823182302130321081ba21656194b1645164b152915261522130321082b6a8962154ba96426592b642b651a4b964a964a5649564) = box12442_12_gram17_run32 :=
  run_from_eq row12442Orientation.signs 32 11 0xa8b2a892b261a26182312130321082ba81ba21b6b164a154a89251626152a261a241823182302130321081ba21656194b1645164b152915261522130321082b6a8962154ba96426592b642b651a4b964a964a5649564 box12442_12_gram17_run0_eq (box12442_12_gram17_run32_eq)

def box12442_12_gram17 : Tree 12 := .close 43 0xa8b2a892b261a26182312130321082ba81ba21b6b164a154a89251626152a261a241823182302130321081ba21656194b1645164b152915261522130321082b6a8962154ba96426592b642b651a4b964a964a5649564
private theorem box12442_12_gram17_checked : box12442_12_gram17.checkToFrom row12442Orientation.signs (fun _ => false) box12442_12_gram15_right = true :=
  Tree.checkToFrom_close_eq box12442_12_gram17_run (by decide +kernel)

def box12442_12_gram15 : Tree 12 := .split 6 0x9172b9a497a4b4657465b265 4 6 (-81929460027095) box12442_12_gram16 box12442_12_gram17
private theorem box12442_12_gram15_checked : box12442_12_gram15.checkToFrom row12442Orientation.signs (fun _ => false) box12442_12_gram14_left = true :=
  Tree.checkToFrom_split_eq box12442_12_gram15_run box12442_12_gram15_left_eq box12442_12_gram15_right_eq box12442_12_gram16_checked box12442_12_gram17_checked

private def box12442_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_12_gram14_right.bind (run row12442Orientation.signs 18 0x312021b6b1a26152a2612130321021b66194b152615251a791a6a276b26551a4a5646152))).map Grid.toRows)
private def box12442_12_gram18_run0 : Option (Grid 12) := box12442_12_gram18_run0Rows.map Grid.ofRows
private theorem box12442_12_gram18_run0_eq : (box12442_12_gram14_right.bind (run row12442Orientation.signs 18 0x312021b6b1a26152a2612130321021b66194b152615251a791a6a276b26551a4a5646152)) = box12442_12_gram18_run0 := by decide +kernel

private theorem box12442_12_gram18_run : box12442_12_gram14_right.bind (run row12442Orientation.signs 18 0x312021b6b1a26152a2612130321021b66194b152615251a791a6a276b26551a4a5646152) = box12442_12_gram18_run0 :=
  box12442_12_gram18_run0_eq

def box12442_12_gram18 : Tree 12 := .close 18 0x312021b6b1a26152a2612130321021b66194b152615251a791a6a276b26551a4a5646152
private theorem box12442_12_gram18_checked : box12442_12_gram18.checkToFrom row12442Orientation.signs (fun _ => false) box12442_12_gram14_right = true :=
  Tree.checkToFrom_close_eq box12442_12_gram18_run (by decide +kernel)

def box12442_12_gram14 : Tree 12 := .split 5 0x51a751a46194a964a564 5 6 (92997719735621) box12442_12_gram15 box12442_12_gram18
private theorem box12442_12_gram14_checked : box12442_12_gram14.checkToFrom row12442Orientation.signs (fun _ => false) box12442_12_gram12_right = true :=
  Tree.checkToFrom_split_eq box12442_12_gram14_run box12442_12_gram14_left_eq box12442_12_gram14_right_eq box12442_12_gram15_checked box12442_12_gram18_checked

def box12442_12_gram12 : Tree 12 := .split 4 0x917297a47465b265 4 6 (-92997719735622) box12442_12_gram13 box12442_12_gram14
private theorem box12442_12_gram12_checked : box12442_12_gram12.checkToFrom row12442Orientation.signs (fun _ => false) box12442_12_gram10_right = true :=
  Tree.checkToFrom_split_eq box12442_12_gram12_run box12442_12_gram12_left_eq box12442_12_gram12_right_eq box12442_12_gram13_checked box12442_12_gram14_checked

def box12442_12_gram10 : Tree 12 := .split 2 0x86b4a964 5 6 (70861200318567) box12442_12_gram11 box12442_12_gram12
private theorem box12442_12_gram10_checked : box12442_12_gram10.checkToFrom row12442Orientation.signs (fun _ => false) box12442_12_gram9_left = true :=
  Tree.checkToFrom_split_eq box12442_12_gram10_run box12442_12_gram10_left_eq box12442_12_gram10_right_eq box12442_12_gram11_checked box12442_12_gram12_checked

private def box12442_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_12_gram9_right.bind (run row12442Orientation.signs 5 0xa96464a9a96464a9a964))).map Grid.toRows)
private def box12442_12_gram19_run0 : Option (Grid 12) := box12442_12_gram19_run0Rows.map Grid.ofRows
private theorem box12442_12_gram19_run0_eq : (box12442_12_gram9_right.bind (run row12442Orientation.signs 5 0xa96464a9a96464a9a964)) = box12442_12_gram19_run0 := by decide +kernel

private theorem box12442_12_gram19_run : box12442_12_gram9_right.bind (run row12442Orientation.signs 5 0xa96464a9a96464a9a964) = box12442_12_gram19_run0 :=
  box12442_12_gram19_run0_eq

def box12442_12_gram19 : Tree 12 := .close 5 0xa96464a9a96464a9a964
private theorem box12442_12_gram19_checked : box12442_12_gram19.checkToFrom row12442Orientation.signs (fun _ => false) box12442_12_gram9_right = true :=
  Tree.checkToFrom_close_eq box12442_12_gram19_run (by decide +kernel)

def box12442_12_gram9 : Tree 12 := .split 0 0x0 4 6 (-70861200318567) box12442_12_gram10 box12442_12_gram19
private theorem box12442_12_gram9_checked : box12442_12_gram9.checkToFrom row12442Orientation.signs (fun _ => false) box12442_12_gram8_left = true :=
  Tree.checkToFrom_split_eq box12442_12_gram9_run box12442_12_gram9_left_eq box12442_12_gram9_right_eq box12442_12_gram10_checked box12442_12_gram19_checked

private def box12442_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_12_gram8_right.bind (run row12442Orientation.signs 32 0x65212130321021b66175b265b16551a4b1a2b15261526571a56121303210a2765176b2652165615265715176617551a46152a59651767695a9656152a571659797a451a451a7a5b6a96597657465))).map Grid.toRows)
private def box12442_12_gram20_run0 : Option (Grid 12) := box12442_12_gram20_run0Rows.map Grid.ofRows
private theorem box12442_12_gram20_run0_eq : (box12442_12_gram8_right.bind (run row12442Orientation.signs 32 0x65212130321021b66175b265b16551a4b1a2b15261526571a56121303210a2765176b2652165615265715176617551a46152a59651767695a9656152a571659797a451a451a7a5b6a96597657465)) = box12442_12_gram20_run0 := by decide +kernel

private def box12442_12_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_12_gram20_run0.bind (run row12442Orientation.signs 7 0x65212130321021b66175b265b165))).map Grid.toRows)
private def box12442_12_gram20_run32 : Option (Grid 12) := box12442_12_gram20_run32Rows.map Grid.ofRows
private theorem box12442_12_gram20_run32_eq : (box12442_12_gram20_run0.bind (run row12442Orientation.signs 7 0x65212130321021b66175b265b165)) = box12442_12_gram20_run32 := by decide +kernel

private theorem box12442_12_gram20_run : box12442_12_gram8_right.bind (run row12442Orientation.signs 39 0x65212130321021b66175b265b16551a4b1a2b15261526571a56121303210a2765176b2652165615265715176617551a46152a59651767695a9656152a571659797a451a451a7a5b6a96597657465) = box12442_12_gram20_run32 :=
  run_from_eq row12442Orientation.signs 32 7 0x65212130321021b66175b265b16551a4b1a2b15261526571a56121303210a2765176b2652165615265715176617551a46152a59651767695a9656152a571659797a451a451a7a5b6a96597657465 box12442_12_gram20_run0_eq (box12442_12_gram20_run32_eq)

def box12442_12_gram20 : Tree 12 := .close 39 0x65212130321021b66175b265b16551a4b1a2b15261526571a56121303210a2765176b2652165615265715176617551a46152a59651767695a9656152a571659797a451a451a7a5b6a96597657465
private theorem box12442_12_gram20_checked : box12442_12_gram20.checkToFrom row12442Orientation.signs (fun _ => false) box12442_12_gram8_right = true :=
  Tree.checkToFrom_close_eq box12442_12_gram20_run (by decide +kernel)

def box12442_12_gram8 : Tree 12 := .split 0 0x0 5 6 (115134239152676) box12442_12_gram9 box12442_12_gram20
private theorem box12442_12_gram8_checked : box12442_12_gram8.checkToFrom row12442Orientation.signs (fun _ => false) box12442_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box12442_12_gram8_run box12442_12_gram8_left_eq box12442_12_gram8_right_eq box12442_12_gram9_checked box12442_12_gram20_checked

def box12442_12_gram0 : Tree 12 := .split 4 0x21303270b1a44253 4 6 (-115134239152676) box12442_12_gram1 box12442_12_gram8
private theorem box12442_12_gram0_checked : box12442_12_gram0.checkToFrom row12442Orientation.signs (fun _ => false) box12442_12_start = true :=
  Tree.checkToFrom_split_eq box12442_12_gram0_run box12442_12_gram0_left_eq box12442_12_gram0_right_eq box12442_12_gram1_checked box12442_12_gram8_checked

def box12442_12 : CoherenceTree 12 := .box box12442_12_gram0

theorem box12442_12_checked : box12442_12.withAngles row12442Pattern row12442Orientation.signs row12442Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12442Pattern) (s := row12442Orientation.signs) (cuts := row12442Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box12442_12_gram0)
    box12442_12_start_eq box12442_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
