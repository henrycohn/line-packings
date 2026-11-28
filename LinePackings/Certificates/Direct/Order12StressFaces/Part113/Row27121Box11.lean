module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27121Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27121Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27121 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27121_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27121Pattern row27121Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box27121_11_start : Option (Grid 12) := box27121_11_startRows.map Grid.ofRows
private theorem box27121_11_start_eq : (some (angleStart row27121Pattern row27121Cuts (207851678114774, 208221114021707))) = box27121_11_start := by decide +kernel

private def box27121_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_11_start.bind (run row27121Orientation.signs 19 0x21303210213032102130321042b6749573959275a9b4b16484a354a3b043a043908190418531))).map Grid.toRows)
private def box27121_11_gram0_run0 : Option (Grid 12) := box27121_11_gram0_run0Rows.map Grid.ofRows
private theorem box27121_11_gram0_run0_eq : (box27121_11_start.bind (run row27121Orientation.signs 19 0x21303210213032102130321042b6749573959275a9b4b16484a354a3b043a043908190418531)) = box27121_11_gram0_run0 := by decide +kernel

private theorem box27121_11_gram0_run : box27121_11_start.bind (run row27121Orientation.signs 19 0x21303210213032102130321042b6749573959275a9b4b16484a354a3b043a043908190418531) = box27121_11_gram0_run0 :=
  box27121_11_gram0_run0_eq

private def box27121_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_11_gram0_run0 0 0 0 7 (116858542213402) false).map Grid.toRows)
private def box27121_11_gram0_left : Option (Grid 12) := box27121_11_gram0_leftRows.map Grid.ofRows
private theorem box27121_11_gram0_left_eq : splitChild? row27121Orientation.signs box27121_11_gram0_run0 0 0 0 7 (116858542213402) false = box27121_11_gram0_left := by decide +kernel

private def box27121_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_11_gram0_run0 0 0 0 7 (116858542213402) true).map Grid.toRows)
private def box27121_11_gram0_right : Option (Grid 12) := box27121_11_gram0_rightRows.map Grid.ofRows
private theorem box27121_11_gram0_right_eq : splitChild? row27121Orientation.signs box27121_11_gram0_run0 0 0 0 7 (116858542213402) true = box27121_11_gram0_right := by decide +kernel

private def box27121_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_11_gram0_left.bind (run row27121Orientation.signs 1 0xb072))).map Grid.toRows)
private def box27121_11_gram1_run0 : Option (Grid 12) := box27121_11_gram1_run0Rows.map Grid.ofRows
private theorem box27121_11_gram1_run0_eq : (box27121_11_gram0_left.bind (run row27121Orientation.signs 1 0xb072)) = box27121_11_gram1_run0 := by decide +kernel

private theorem box27121_11_gram1_run : box27121_11_gram0_left.bind (run row27121Orientation.signs 1 0xb072) = box27121_11_gram1_run0 :=
  box27121_11_gram1_run0_eq

private def box27121_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_11_gram1_run0 0 0 4 7 (-128184864344514) false).map Grid.toRows)
private def box27121_11_gram1_left : Option (Grid 12) := box27121_11_gram1_leftRows.map Grid.ofRows
private theorem box27121_11_gram1_left_eq : splitChild? row27121Orientation.signs box27121_11_gram1_run0 0 0 4 7 (-128184864344514) false = box27121_11_gram1_left := by decide +kernel

private def box27121_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_11_gram1_run0 0 0 4 7 (-128184864344514) true).map Grid.toRows)
private def box27121_11_gram1_right : Option (Grid 12) := box27121_11_gram1_rightRows.map Grid.ofRows
private theorem box27121_11_gram1_right_eq : splitChild? row27121Orientation.signs box27121_11_gram1_run0 0 0 4 7 (-128184864344514) true = box27121_11_gram1_right := by decide +kernel

private theorem box27121_11_gram2_run : box27121_11_gram1_left.bind (run row27121Orientation.signs 0 0x0) = box27121_11_gram1_left :=
  run_from_zero row27121Orientation.signs 0 box27121_11_gram1_left

private def box27121_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_11_gram1_left 0 0 0 7 (71177256309250) false).map Grid.toRows)
private def box27121_11_gram2_left : Option (Grid 12) := box27121_11_gram2_leftRows.map Grid.ofRows
private theorem box27121_11_gram2_left_eq : splitChild? row27121Orientation.signs box27121_11_gram1_left 0 0 0 7 (71177256309250) false = box27121_11_gram2_left := by decide +kernel

private def box27121_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_11_gram1_left 0 0 0 7 (71177256309250) true).map Grid.toRows)
private def box27121_11_gram2_right : Option (Grid 12) := box27121_11_gram2_rightRows.map Grid.ofRows
private theorem box27121_11_gram2_right_eq : splitChild? row27121Orientation.signs box27121_11_gram1_left 0 0 0 7 (71177256309250) true = box27121_11_gram2_right := by decide +kernel

private def box27121_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_11_gram2_left.bind (run row27121Orientation.signs 5 0x70bab0a7a0b4b072b740))).map Grid.toRows)
private def box27121_11_gram3_run0 : Option (Grid 12) := box27121_11_gram3_run0Rows.map Grid.ofRows
private theorem box27121_11_gram3_run0_eq : (box27121_11_gram2_left.bind (run row27121Orientation.signs 5 0x70bab0a7a0b4b072b740)) = box27121_11_gram3_run0 := by decide +kernel

private theorem box27121_11_gram3_run : box27121_11_gram2_left.bind (run row27121Orientation.signs 5 0x70bab0a7a0b4b072b740) = box27121_11_gram3_run0 :=
  box27121_11_gram3_run0_eq

def box27121_11_gram3 : Tree 12 := .close 5 0x70bab0a7a0b4b072b740
private theorem box27121_11_gram3_checked : box27121_11_gram3.checkToFrom row27121Orientation.signs (fun _ => false) box27121_11_gram2_left = true :=
  Tree.checkToFrom_close_eq box27121_11_gram3_run (by decide +kernel)

private def box27121_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_11_gram2_right.bind (run row27121Orientation.signs 1 0x9072))).map Grid.toRows)
private def box27121_11_gram4_run0 : Option (Grid 12) := box27121_11_gram4_run0Rows.map Grid.ofRows
private theorem box27121_11_gram4_run0_eq : (box27121_11_gram2_right.bind (run row27121Orientation.signs 1 0x9072)) = box27121_11_gram4_run0 := by decide +kernel

private theorem box27121_11_gram4_run : box27121_11_gram2_right.bind (run row27121Orientation.signs 1 0x9072) = box27121_11_gram4_run0 :=
  box27121_11_gram4_run0_eq

private def box27121_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_11_gram4_run0 0 0 4 7 (-168202989183111) false).map Grid.toRows)
private def box27121_11_gram4_left : Option (Grid 12) := box27121_11_gram4_leftRows.map Grid.ofRows
private theorem box27121_11_gram4_left_eq : splitChild? row27121Orientation.signs box27121_11_gram4_run0 0 0 4 7 (-168202989183111) false = box27121_11_gram4_left := by decide +kernel

private def box27121_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_11_gram4_run0 0 0 4 7 (-168202989183111) true).map Grid.toRows)
private def box27121_11_gram4_right : Option (Grid 12) := box27121_11_gram4_rightRows.map Grid.ofRows
private theorem box27121_11_gram4_right_eq : splitChild? row27121Orientation.signs box27121_11_gram4_run0 0 0 4 7 (-168202989183111) true = box27121_11_gram4_right := by decide +kernel

private theorem box27121_11_gram5_run : box27121_11_gram4_left.bind (run row27121Orientation.signs 0 0x0) = box27121_11_gram4_left :=
  run_from_zero row27121Orientation.signs 0 box27121_11_gram4_left

private def box27121_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_11_gram4_left 0 0 0 7 (94017899261326) false).map Grid.toRows)
private def box27121_11_gram5_left : Option (Grid 12) := box27121_11_gram5_leftRows.map Grid.ofRows
private theorem box27121_11_gram5_left_eq : splitChild? row27121Orientation.signs box27121_11_gram4_left 0 0 0 7 (94017899261326) false = box27121_11_gram5_left := by decide +kernel

private def box27121_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_11_gram4_left 0 0 0 7 (94017899261326) true).map Grid.toRows)
private def box27121_11_gram5_right : Option (Grid 12) := box27121_11_gram5_rightRows.map Grid.ofRows
private theorem box27121_11_gram5_right_eq : splitChild? row27121Orientation.signs box27121_11_gram4_left 0 0 0 7 (94017899261326) true = box27121_11_gram5_right := by decide +kernel

private def box27121_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_11_gram5_left.bind (run row27121Orientation.signs 4 0x4097709490749072))).map Grid.toRows)
private def box27121_11_gram6_run0 : Option (Grid 12) := box27121_11_gram6_run0Rows.map Grid.ofRows
private theorem box27121_11_gram6_run0_eq : (box27121_11_gram5_left.bind (run row27121Orientation.signs 4 0x4097709490749072)) = box27121_11_gram6_run0 := by decide +kernel

private theorem box27121_11_gram6_run : box27121_11_gram5_left.bind (run row27121Orientation.signs 4 0x4097709490749072) = box27121_11_gram6_run0 :=
  box27121_11_gram6_run0_eq

def box27121_11_gram6 : Tree 12 := .close 4 0x4097709490749072
private theorem box27121_11_gram6_checked : box27121_11_gram6.checkToFrom row27121Orientation.signs (fun _ => false) box27121_11_gram5_left = true :=
  Tree.checkToFrom_close_eq box27121_11_gram6_run (by decide +kernel)

private def box27121_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_11_gram5_right.bind (run row27121Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27121_11_gram7_run0 : Option (Grid 12) := box27121_11_gram7_run0Rows.map Grid.ofRows
private theorem box27121_11_gram7_run0_eq : (box27121_11_gram5_right.bind (run row27121Orientation.signs 1 0x7320)) = box27121_11_gram7_run0 := by decide +kernel

private theorem box27121_11_gram7_run : box27121_11_gram5_right.bind (run row27121Orientation.signs 1 0x7320) = box27121_11_gram7_run0 :=
  box27121_11_gram7_run0_eq

private def box27121_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_11_gram7_run0 0 0 4 7 (-188212051602409) false).map Grid.toRows)
private def box27121_11_gram7_left : Option (Grid 12) := box27121_11_gram7_leftRows.map Grid.ofRows
private theorem box27121_11_gram7_left_eq : splitChild? row27121Orientation.signs box27121_11_gram7_run0 0 0 4 7 (-188212051602409) false = box27121_11_gram7_left := by decide +kernel

private def box27121_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_11_gram7_run0 0 0 4 7 (-188212051602409) true).map Grid.toRows)
private def box27121_11_gram7_right : Option (Grid 12) := box27121_11_gram7_rightRows.map Grid.ofRows
private theorem box27121_11_gram7_right_eq : splitChild? row27121Orientation.signs box27121_11_gram7_run0 0 0 4 7 (-188212051602409) true = box27121_11_gram7_right := by decide +kernel

private def box27121_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_11_gram7_left.bind (run row27121Orientation.signs 4 0x71a4a194a9747340))).map Grid.toRows)
private def box27121_11_gram8_run0 : Option (Grid 12) := box27121_11_gram8_run0Rows.map Grid.ofRows
private theorem box27121_11_gram8_run0_eq : (box27121_11_gram7_left.bind (run row27121Orientation.signs 4 0x71a4a194a9747340)) = box27121_11_gram8_run0 := by decide +kernel

private theorem box27121_11_gram8_run : box27121_11_gram7_left.bind (run row27121Orientation.signs 4 0x71a4a194a9747340) = box27121_11_gram8_run0 :=
  box27121_11_gram8_run0_eq

private def box27121_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_11_gram8_run0 0 0 0 7 (105438220737364) false).map Grid.toRows)
private def box27121_11_gram8_left : Option (Grid 12) := box27121_11_gram8_leftRows.map Grid.ofRows
private theorem box27121_11_gram8_left_eq : splitChild? row27121Orientation.signs box27121_11_gram8_run0 0 0 0 7 (105438220737364) false = box27121_11_gram8_left := by decide +kernel

private def box27121_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_11_gram8_run0 0 0 0 7 (105438220737364) true).map Grid.toRows)
private def box27121_11_gram8_right : Option (Grid 12) := box27121_11_gram8_rightRows.map Grid.ofRows
private theorem box27121_11_gram8_right_eq : splitChild? row27121Orientation.signs box27121_11_gram8_run0 0 0 0 7 (105438220737364) true = box27121_11_gram8_right := by decide +kernel

private def box27121_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_11_gram8_left.bind (run row27121Orientation.signs 3 0x317073407130))).map Grid.toRows)
private def box27121_11_gram9_run0 : Option (Grid 12) := box27121_11_gram9_run0Rows.map Grid.ofRows
private theorem box27121_11_gram9_run0_eq : (box27121_11_gram8_left.bind (run row27121Orientation.signs 3 0x317073407130)) = box27121_11_gram9_run0 := by decide +kernel

private theorem box27121_11_gram9_run : box27121_11_gram8_left.bind (run row27121Orientation.signs 3 0x317073407130) = box27121_11_gram9_run0 :=
  box27121_11_gram9_run0_eq

def box27121_11_gram9 : Tree 12 := .close 3 0x317073407130
private theorem box27121_11_gram9_checked : box27121_11_gram9.checkToFrom row27121Orientation.signs (fun _ => false) box27121_11_gram8_left = true :=
  Tree.checkToFrom_close_eq box27121_11_gram9_run (by decide +kernel)

private def box27121_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_11_gram8_right.bind (run row27121Orientation.signs 9 0xa2404297a07492a3a273a073327073407320))).map Grid.toRows)
private def box27121_11_gram10_run0 : Option (Grid 12) := box27121_11_gram10_run0Rows.map Grid.ofRows
private theorem box27121_11_gram10_run0_eq : (box27121_11_gram8_right.bind (run row27121Orientation.signs 9 0xa2404297a07492a3a273a073327073407320)) = box27121_11_gram10_run0 := by decide +kernel

private theorem box27121_11_gram10_run : box27121_11_gram8_right.bind (run row27121Orientation.signs 9 0xa2404297a07492a3a273a073327073407320) = box27121_11_gram10_run0 :=
  box27121_11_gram10_run0_eq

def box27121_11_gram10 : Tree 12 := .close 9 0xa2404297a07492a3a273a073327073407320
private theorem box27121_11_gram10_checked : box27121_11_gram10.checkToFrom row27121Orientation.signs (fun _ => false) box27121_11_gram8_right = true :=
  Tree.checkToFrom_close_eq box27121_11_gram10_run (by decide +kernel)

def box27121_11_gram8 : Tree 12 := .split 4 0x71a4a194a9747340 0 7 (105438220737364) box27121_11_gram9 box27121_11_gram10
private theorem box27121_11_gram8_checked : box27121_11_gram8.checkToFrom row27121Orientation.signs (fun _ => false) box27121_11_gram7_left = true :=
  Tree.checkToFrom_split_eq box27121_11_gram8_run box27121_11_gram8_left_eq box27121_11_gram8_right_eq box27121_11_gram9_checked box27121_11_gram10_checked

private def box27121_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_11_gram7_right.bind (run row27121Orientation.signs 2 0x70949074))).map Grid.toRows)
private def box27121_11_gram11_run0 : Option (Grid 12) := box27121_11_gram11_run0Rows.map Grid.ofRows
private theorem box27121_11_gram11_run0_eq : (box27121_11_gram7_right.bind (run row27121Orientation.signs 2 0x70949074)) = box27121_11_gram11_run0 := by decide +kernel

private theorem box27121_11_gram11_run : box27121_11_gram7_right.bind (run row27121Orientation.signs 2 0x70949074) = box27121_11_gram11_run0 :=
  box27121_11_gram11_run0_eq

def box27121_11_gram11 : Tree 12 := .close 2 0x70949074
private theorem box27121_11_gram11_checked : box27121_11_gram11.checkToFrom row27121Orientation.signs (fun _ => false) box27121_11_gram7_right = true :=
  Tree.checkToFrom_close_eq box27121_11_gram11_run (by decide +kernel)

def box27121_11_gram7 : Tree 12 := .split 1 0x7320 4 7 (-188212051602409) box27121_11_gram8 box27121_11_gram11
private theorem box27121_11_gram7_checked : box27121_11_gram7.checkToFrom row27121Orientation.signs (fun _ => false) box27121_11_gram5_right = true :=
  Tree.checkToFrom_split_eq box27121_11_gram7_run box27121_11_gram7_left_eq box27121_11_gram7_right_eq box27121_11_gram8_checked box27121_11_gram11_checked

def box27121_11_gram5 : Tree 12 := .split 0 0x0 0 7 (94017899261326) box27121_11_gram6 box27121_11_gram7
private theorem box27121_11_gram5_checked : box27121_11_gram5.checkToFrom row27121Orientation.signs (fun _ => false) box27121_11_gram4_left = true :=
  Tree.checkToFrom_split_eq box27121_11_gram5_run box27121_11_gram5_left_eq box27121_11_gram5_right_eq box27121_11_gram6_checked box27121_11_gram7_checked

private def box27121_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_11_gram4_right.bind (run row27121Orientation.signs 2 0x70949074))).map Grid.toRows)
private def box27121_11_gram12_run0 : Option (Grid 12) := box27121_11_gram12_run0Rows.map Grid.ofRows
private theorem box27121_11_gram12_run0_eq : (box27121_11_gram4_right.bind (run row27121Orientation.signs 2 0x70949074)) = box27121_11_gram12_run0 := by decide +kernel

private theorem box27121_11_gram12_run : box27121_11_gram4_right.bind (run row27121Orientation.signs 2 0x70949074) = box27121_11_gram12_run0 :=
  box27121_11_gram12_run0_eq

def box27121_11_gram12 : Tree 12 := .close 2 0x70949074
private theorem box27121_11_gram12_checked : box27121_11_gram12.checkToFrom row27121Orientation.signs (fun _ => false) box27121_11_gram4_right = true :=
  Tree.checkToFrom_close_eq box27121_11_gram12_run (by decide +kernel)

def box27121_11_gram4 : Tree 12 := .split 1 0x9072 4 7 (-168202989183111) box27121_11_gram5 box27121_11_gram12
private theorem box27121_11_gram4_checked : box27121_11_gram4.checkToFrom row27121Orientation.signs (fun _ => false) box27121_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box27121_11_gram4_run box27121_11_gram4_left_eq box27121_11_gram4_right_eq box27121_11_gram5_checked box27121_11_gram12_checked

def box27121_11_gram2 : Tree 12 := .split 0 0x0 0 7 (71177256309250) box27121_11_gram3 box27121_11_gram4
private theorem box27121_11_gram2_checked : box27121_11_gram2.checkToFrom row27121Orientation.signs (fun _ => false) box27121_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box27121_11_gram2_run box27121_11_gram2_left_eq box27121_11_gram2_right_eq box27121_11_gram3_checked box27121_11_gram4_checked

private def box27121_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_11_gram1_right.bind (run row27121Orientation.signs 11 0x40a7a097a0b490b470b4b794b974a974b074b072b740))).map Grid.toRows)
private def box27121_11_gram13_run0 : Option (Grid 12) := box27121_11_gram13_run0Rows.map Grid.ofRows
private theorem box27121_11_gram13_run0_eq : (box27121_11_gram1_right.bind (run row27121Orientation.signs 11 0x40a7a097a0b490b470b4b794b974a974b074b072b740)) = box27121_11_gram13_run0 := by decide +kernel

private theorem box27121_11_gram13_run : box27121_11_gram1_right.bind (run row27121Orientation.signs 11 0x40a7a097a0b490b470b4b794b974a974b074b072b740) = box27121_11_gram13_run0 :=
  box27121_11_gram13_run0_eq

def box27121_11_gram13 : Tree 12 := .close 11 0x40a7a097a0b490b470b4b794b974a974b074b072b740
private theorem box27121_11_gram13_checked : box27121_11_gram13.checkToFrom row27121Orientation.signs (fun _ => false) box27121_11_gram1_right = true :=
  Tree.checkToFrom_close_eq box27121_11_gram13_run (by decide +kernel)

def box27121_11_gram1 : Tree 12 := .split 1 0xb072 4 7 (-128184864344514) box27121_11_gram2 box27121_11_gram13
private theorem box27121_11_gram1_checked : box27121_11_gram1.checkToFrom row27121Orientation.signs (fun _ => false) box27121_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box27121_11_gram1_run box27121_11_gram1_left_eq box27121_11_gram1_right_eq box27121_11_gram2_checked box27121_11_gram13_checked

private def box27121_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_11_gram0_right.bind (run row27121Orientation.signs 16 0xb573b7a8b3a873a8a873859173a8a873857373a8a87373a8a87373a8a8737320))).map Grid.toRows)
private def box27121_11_gram14_run0 : Option (Grid 12) := box27121_11_gram14_run0Rows.map Grid.ofRows
private theorem box27121_11_gram14_run0_eq : (box27121_11_gram0_right.bind (run row27121Orientation.signs 16 0xb573b7a8b3a873a8a873859173a8a873857373a8a87373a8a87373a8a8737320)) = box27121_11_gram14_run0 := by decide +kernel

private theorem box27121_11_gram14_run : box27121_11_gram0_right.bind (run row27121Orientation.signs 16 0xb573b7a8b3a873a8a873859173a8a873857373a8a87373a8a87373a8a8737320) = box27121_11_gram14_run0 :=
  box27121_11_gram14_run0_eq

private def box27121_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_11_gram14_run0 0 0 4 7 (-128184864344514) false).map Grid.toRows)
private def box27121_11_gram14_left : Option (Grid 12) := box27121_11_gram14_leftRows.map Grid.ofRows
private theorem box27121_11_gram14_left_eq : splitChild? row27121Orientation.signs box27121_11_gram14_run0 0 0 4 7 (-128184864344514) false = box27121_11_gram14_left := by decide +kernel

private def box27121_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_11_gram14_run0 0 0 4 7 (-128184864344514) true).map Grid.toRows)
private def box27121_11_gram14_right : Option (Grid 12) := box27121_11_gram14_rightRows.map Grid.ofRows
private theorem box27121_11_gram14_right_eq : splitChild? row27121Orientation.signs box27121_11_gram14_run0 0 0 4 7 (-128184864344514) true = box27121_11_gram14_right := by decide +kernel

private theorem box27121_11_gram15_run : box27121_11_gram14_left.bind (run row27121Orientation.signs 0 0x0) = box27121_11_gram14_left :=
  run_from_zero row27121Orientation.signs 0 box27121_11_gram14_left

private def box27121_11_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_11_gram14_left 0 0 0 7 (162539828117554) false).map Grid.toRows)
private def box27121_11_gram15_left : Option (Grid 12) := box27121_11_gram15_leftRows.map Grid.ofRows
private theorem box27121_11_gram15_left_eq : splitChild? row27121Orientation.signs box27121_11_gram14_left 0 0 0 7 (162539828117554) false = box27121_11_gram15_left := by decide +kernel

private def box27121_11_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_11_gram14_left 0 0 0 7 (162539828117554) true).map Grid.toRows)
private def box27121_11_gram15_right : Option (Grid 12) := box27121_11_gram15_rightRows.map Grid.ofRows
private theorem box27121_11_gram15_right_eq : splitChild? row27121Orientation.signs box27121_11_gram14_left 0 0 0 7 (162539828117554) true = box27121_11_gram15_right := by decide +kernel

private theorem box27121_11_gram16_run : box27121_11_gram15_left.bind (run row27121Orientation.signs 0 0x0) = box27121_11_gram15_left :=
  run_from_zero row27121Orientation.signs 0 box27121_11_gram15_left

private def box27121_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_11_gram15_left 0 0 4 7 (-168202989183111) false).map Grid.toRows)
private def box27121_11_gram16_left : Option (Grid 12) := box27121_11_gram16_leftRows.map Grid.ofRows
private theorem box27121_11_gram16_left_eq : splitChild? row27121Orientation.signs box27121_11_gram15_left 0 0 4 7 (-168202989183111) false = box27121_11_gram16_left := by decide +kernel

private def box27121_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_11_gram15_left 0 0 4 7 (-168202989183111) true).map Grid.toRows)
private def box27121_11_gram16_right : Option (Grid 12) := box27121_11_gram16_rightRows.map Grid.ofRows
private theorem box27121_11_gram16_right_eq : splitChild? row27121Orientation.signs box27121_11_gram15_left 0 0 4 7 (-168202989183111) true = box27121_11_gram16_right := by decide +kernel

private def box27121_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_11_gram16_left.bind (run row27121Orientation.signs 14 0x85b6869585b68695b573b7a8b3a8719573a471a4a194a974a8737340))).map Grid.toRows)
private def box27121_11_gram17_run0 : Option (Grid 12) := box27121_11_gram17_run0Rows.map Grid.ofRows
private theorem box27121_11_gram17_run0_eq : (box27121_11_gram16_left.bind (run row27121Orientation.signs 14 0x85b6869585b68695b573b7a8b3a8719573a471a4a194a974a8737340)) = box27121_11_gram17_run0 := by decide +kernel

private theorem box27121_11_gram17_run : box27121_11_gram16_left.bind (run row27121Orientation.signs 14 0x85b6869585b68695b573b7a8b3a8719573a471a4a194a974a8737340) = box27121_11_gram17_run0 :=
  box27121_11_gram17_run0_eq

private def box27121_11_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_11_gram17_run0 0 0 0 7 (139699185165478) false).map Grid.toRows)
private def box27121_11_gram17_left : Option (Grid 12) := box27121_11_gram17_leftRows.map Grid.ofRows
private theorem box27121_11_gram17_left_eq : splitChild? row27121Orientation.signs box27121_11_gram17_run0 0 0 0 7 (139699185165478) false = box27121_11_gram17_left := by decide +kernel

private def box27121_11_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_11_gram17_run0 0 0 0 7 (139699185165478) true).map Grid.toRows)
private def box27121_11_gram17_right : Option (Grid 12) := box27121_11_gram17_rightRows.map Grid.ofRows
private theorem box27121_11_gram17_right_eq : splitChild? row27121Orientation.signs box27121_11_gram17_run0 0 0 0 7 (139699185165478) true = box27121_11_gram17_right := by decide +kernel

private def box27121_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_11_gram17_left.bind (run row27121Orientation.signs 32 0x5073504154315490539885b67394907286425091423192a084909340324093104297829686959072928190818571423192a0827084307130213085b6829686959275b573a27382735273a073807390728571327073407130))).map Grid.toRows)
private def box27121_11_gram18_run0 : Option (Grid 12) := box27121_11_gram18_run0Rows.map Grid.ofRows
private theorem box27121_11_gram18_run0_eq : (box27121_11_gram17_left.bind (run row27121Orientation.signs 32 0x5073504154315490539885b67394907286425091423192a084909340324093104297829686959072928190818571423192a0827084307130213085b6829686959275b573a27382735273a073807390728571327073407130)) = box27121_11_gram18_run0 := by decide +kernel

private def box27121_11_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_11_gram18_run0.bind (run row27121Orientation.signs 12 0x5073504154315490539885b67394907286425091423192a0))).map Grid.toRows)
private def box27121_11_gram18_run32 : Option (Grid 12) := box27121_11_gram18_run32Rows.map Grid.ofRows
private theorem box27121_11_gram18_run32_eq : (box27121_11_gram18_run0.bind (run row27121Orientation.signs 12 0x5073504154315490539885b67394907286425091423192a0)) = box27121_11_gram18_run32 := by decide +kernel

private theorem box27121_11_gram18_run : box27121_11_gram17_left.bind (run row27121Orientation.signs 44 0x5073504154315490539885b67394907286425091423192a084909340324093104297829686959072928190818571423192a0827084307130213085b6829686959275b573a27382735273a073807390728571327073407130) = box27121_11_gram18_run32 :=
  run_from_eq row27121Orientation.signs 32 12 0x5073504154315490539885b67394907286425091423192a084909340324093104297829686959072928190818571423192a0827084307130213085b6829686959275b573a27382735273a073807390728571327073407130 box27121_11_gram18_run0_eq (box27121_11_gram18_run32_eq)

def box27121_11_gram18 : Tree 12 := .close 44 0x5073504154315490539885b67394907286425091423192a084909340324093104297829686959072928190818571423192a0827084307130213085b6829686959275b573a27382735273a073807390728571327073407130
private theorem box27121_11_gram18_checked : box27121_11_gram18.checkToFrom row27121Orientation.signs (fun _ => false) box27121_11_gram17_left = true :=
  Tree.checkToFrom_close_eq box27121_11_gram18_run (by decide +kernel)

private def box27121_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_11_gram17_right.bind (run row27121Orientation.signs 32 0x214021304210321021b8429782969276b1a5b57382738143b7a276328640a140a1302130632063b8b3a5b5738473a2734273a073807376b2a0726072b732327073407320))).map Grid.toRows)
private def box27121_11_gram19_run0 : Option (Grid 12) := box27121_11_gram19_run0Rows.map Grid.ofRows
private theorem box27121_11_gram19_run0_eq : (box27121_11_gram17_right.bind (run row27121Orientation.signs 32 0x214021304210321021b8429782969276b1a5b57382738143b7a276328640a140a1302130632063b8b3a5b5738473a2734273a073807376b2a0726072b732327073407320)) = box27121_11_gram19_run0 := by decide +kernel

private def box27121_11_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_11_gram19_run0.bind (run row27121Orientation.signs 2 0x21402130))).map Grid.toRows)
private def box27121_11_gram19_run32 : Option (Grid 12) := box27121_11_gram19_run32Rows.map Grid.ofRows
private theorem box27121_11_gram19_run32_eq : (box27121_11_gram19_run0.bind (run row27121Orientation.signs 2 0x21402130)) = box27121_11_gram19_run32 := by decide +kernel

private theorem box27121_11_gram19_run : box27121_11_gram17_right.bind (run row27121Orientation.signs 34 0x214021304210321021b8429782969276b1a5b57382738143b7a276328640a140a1302130632063b8b3a5b5738473a2734273a073807376b2a0726072b732327073407320) = box27121_11_gram19_run32 :=
  run_from_eq row27121Orientation.signs 32 2 0x214021304210321021b8429782969276b1a5b57382738143b7a276328640a140a1302130632063b8b3a5b5738473a2734273a073807376b2a0726072b732327073407320 box27121_11_gram19_run0_eq (box27121_11_gram19_run32_eq)

def box27121_11_gram19 : Tree 12 := .close 34 0x214021304210321021b8429782969276b1a5b57382738143b7a276328640a140a1302130632063b8b3a5b5738473a2734273a073807376b2a0726072b732327073407320
private theorem box27121_11_gram19_checked : box27121_11_gram19.checkToFrom row27121Orientation.signs (fun _ => false) box27121_11_gram17_right = true :=
  Tree.checkToFrom_close_eq box27121_11_gram19_run (by decide +kernel)

def box27121_11_gram17 : Tree 12 := .split 14 0x85b6869585b68695b573b7a8b3a8719573a471a4a194a974a8737340 0 7 (139699185165478) box27121_11_gram18 box27121_11_gram19
private theorem box27121_11_gram17_checked : box27121_11_gram17.checkToFrom row27121Orientation.signs (fun _ => false) box27121_11_gram16_left = true :=
  Tree.checkToFrom_split_eq box27121_11_gram17_run box27121_11_gram17_left_eq box27121_11_gram17_right_eq box27121_11_gram18_checked box27121_11_gram19_checked

private def box27121_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_11_gram16_right.bind (run row27121Orientation.signs 2 0x84a7a974))).map Grid.toRows)
private def box27121_11_gram20_run0 : Option (Grid 12) := box27121_11_gram20_run0Rows.map Grid.ofRows
private theorem box27121_11_gram20_run0_eq : (box27121_11_gram16_right.bind (run row27121Orientation.signs 2 0x84a7a974)) = box27121_11_gram20_run0 := by decide +kernel

private theorem box27121_11_gram20_run : box27121_11_gram16_right.bind (run row27121Orientation.signs 2 0x84a7a974) = box27121_11_gram20_run0 :=
  box27121_11_gram20_run0_eq

private def box27121_11_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_11_gram20_run0 0 0 0 7 (139699185165478) false).map Grid.toRows)
private def box27121_11_gram20_left : Option (Grid 12) := box27121_11_gram20_leftRows.map Grid.ofRows
private theorem box27121_11_gram20_left_eq : splitChild? row27121Orientation.signs box27121_11_gram20_run0 0 0 0 7 (139699185165478) false = box27121_11_gram20_left := by decide +kernel

private def box27121_11_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_11_gram20_run0 0 0 0 7 (139699185165478) true).map Grid.toRows)
private def box27121_11_gram20_right : Option (Grid 12) := box27121_11_gram20_rightRows.map Grid.ofRows
private theorem box27121_11_gram20_right_eq : splitChild? row27121Orientation.signs box27121_11_gram20_run0 0 0 0 7 (139699185165478) true = box27121_11_gram20_right := by decide +kernel

private def box27121_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_11_gram20_left.bind (run row27121Orientation.signs 8 0x42a7a27342313270213073a03270a073))).map Grid.toRows)
private def box27121_11_gram21_run0 : Option (Grid 12) := box27121_11_gram21_run0Rows.map Grid.ofRows
private theorem box27121_11_gram21_run0_eq : (box27121_11_gram20_left.bind (run row27121Orientation.signs 8 0x42a7a27342313270213073a03270a073)) = box27121_11_gram21_run0 := by decide +kernel

private theorem box27121_11_gram21_run : box27121_11_gram20_left.bind (run row27121Orientation.signs 8 0x42a7a27342313270213073a03270a073) = box27121_11_gram21_run0 :=
  box27121_11_gram21_run0_eq

private def box27121_11_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_11_gram21_run0 0 0 4 7 (-148193926763813) false).map Grid.toRows)
private def box27121_11_gram21_left : Option (Grid 12) := box27121_11_gram21_leftRows.map Grid.ofRows
private theorem box27121_11_gram21_left_eq : splitChild? row27121Orientation.signs box27121_11_gram21_run0 0 0 4 7 (-148193926763813) false = box27121_11_gram21_left := by decide +kernel

private def box27121_11_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_11_gram21_run0 0 0 4 7 (-148193926763813) true).map Grid.toRows)
private def box27121_11_gram21_right : Option (Grid 12) := box27121_11_gram21_rightRows.map Grid.ofRows
private theorem box27121_11_gram21_right_eq : splitChild? row27121Orientation.signs box27121_11_gram21_run0 0 0 4 7 (-148193926763813) true = box27121_11_gram21_right := by decide +kernel

private def box27121_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_11_gram21_left.bind (run row27121Orientation.signs 5 0xa074a073a043a3707340))).map Grid.toRows)
private def box27121_11_gram22_run0 : Option (Grid 12) := box27121_11_gram22_run0Rows.map Grid.ofRows
private theorem box27121_11_gram22_run0_eq : (box27121_11_gram21_left.bind (run row27121Orientation.signs 5 0xa074a073a043a3707340)) = box27121_11_gram22_run0 := by decide +kernel

private theorem box27121_11_gram22_run : box27121_11_gram21_left.bind (run row27121Orientation.signs 5 0xa074a073a043a3707340) = box27121_11_gram22_run0 :=
  box27121_11_gram22_run0_eq

def box27121_11_gram22 : Tree 12 := .close 5 0xa074a073a043a3707340
private theorem box27121_11_gram22_checked : box27121_11_gram22.checkToFrom row27121Orientation.signs (fun _ => false) box27121_11_gram21_left = true :=
  Tree.checkToFrom_close_eq box27121_11_gram22_run (by decide +kernel)

private def box27121_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_11_gram21_right.bind (run row27121Orientation.signs 2 0x70424270))).map Grid.toRows)
private def box27121_11_gram23_run0 : Option (Grid 12) := box27121_11_gram23_run0Rows.map Grid.ofRows
private theorem box27121_11_gram23_run0_eq : (box27121_11_gram21_right.bind (run row27121Orientation.signs 2 0x70424270)) = box27121_11_gram23_run0 := by decide +kernel

private theorem box27121_11_gram23_run : box27121_11_gram21_right.bind (run row27121Orientation.signs 2 0x70424270) = box27121_11_gram23_run0 :=
  box27121_11_gram23_run0_eq

def box27121_11_gram23 : Tree 12 := .close 2 0x70424270
private theorem box27121_11_gram23_checked : box27121_11_gram23.checkToFrom row27121Orientation.signs (fun _ => false) box27121_11_gram21_right = true :=
  Tree.checkToFrom_close_eq box27121_11_gram23_run (by decide +kernel)

def box27121_11_gram21 : Tree 12 := .split 8 0x42a7a27342313270213073a03270a073 4 7 (-148193926763813) box27121_11_gram22 box27121_11_gram23
private theorem box27121_11_gram21_checked : box27121_11_gram21.checkToFrom row27121Orientation.signs (fun _ => false) box27121_11_gram20_left = true :=
  Tree.checkToFrom_split_eq box27121_11_gram21_run box27121_11_gram21_left_eq box27121_11_gram21_right_eq box27121_11_gram22_checked box27121_11_gram23_checked

private def box27121_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_11_gram20_right.bind (run row27121Orientation.signs 32 0x21402130421042972187829692a471a4a2738273a132423173a086403240a140843071302130429792a4a273a0738073604242313270213073a842979275a8735273a072607232707320))).map Grid.toRows)
private def box27121_11_gram24_run0 : Option (Grid 12) := box27121_11_gram24_run0Rows.map Grid.ofRows
private theorem box27121_11_gram24_run0_eq : (box27121_11_gram20_right.bind (run row27121Orientation.signs 32 0x21402130421042972187829692a471a4a2738273a132423173a086403240a140843071302130429792a4a273a0738073604242313270213073a842979275a8735273a072607232707320)) = box27121_11_gram24_run0 := by decide +kernel

private def box27121_11_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_11_gram24_run0.bind (run row27121Orientation.signs 5 0x21402130421042972187))).map Grid.toRows)
private def box27121_11_gram24_run32 : Option (Grid 12) := box27121_11_gram24_run32Rows.map Grid.ofRows
private theorem box27121_11_gram24_run32_eq : (box27121_11_gram24_run0.bind (run row27121Orientation.signs 5 0x21402130421042972187)) = box27121_11_gram24_run32 := by decide +kernel

private theorem box27121_11_gram24_run : box27121_11_gram20_right.bind (run row27121Orientation.signs 37 0x21402130421042972187829692a471a4a2738273a132423173a086403240a140843071302130429792a4a273a0738073604242313270213073a842979275a8735273a072607232707320) = box27121_11_gram24_run32 :=
  run_from_eq row27121Orientation.signs 32 5 0x21402130421042972187829692a471a4a2738273a132423173a086403240a140843071302130429792a4a273a0738073604242313270213073a842979275a8735273a072607232707320 box27121_11_gram24_run0_eq (box27121_11_gram24_run32_eq)

def box27121_11_gram24 : Tree 12 := .close 37 0x21402130421042972187829692a471a4a2738273a132423173a086403240a140843071302130429792a4a273a0738073604242313270213073a842979275a8735273a072607232707320
private theorem box27121_11_gram24_checked : box27121_11_gram24.checkToFrom row27121Orientation.signs (fun _ => false) box27121_11_gram20_right = true :=
  Tree.checkToFrom_close_eq box27121_11_gram24_run (by decide +kernel)

def box27121_11_gram20 : Tree 12 := .split 2 0x84a7a974 0 7 (139699185165478) box27121_11_gram21 box27121_11_gram24
private theorem box27121_11_gram20_checked : box27121_11_gram20.checkToFrom row27121Orientation.signs (fun _ => false) box27121_11_gram16_right = true :=
  Tree.checkToFrom_split_eq box27121_11_gram20_run box27121_11_gram20_left_eq box27121_11_gram20_right_eq box27121_11_gram21_checked box27121_11_gram24_checked

def box27121_11_gram16 : Tree 12 := .split 0 0x0 4 7 (-168202989183111) box27121_11_gram17 box27121_11_gram20
private theorem box27121_11_gram16_checked : box27121_11_gram16.checkToFrom row27121Orientation.signs (fun _ => false) box27121_11_gram15_left = true :=
  Tree.checkToFrom_split_eq box27121_11_gram16_run box27121_11_gram16_left_eq box27121_11_gram16_right_eq box27121_11_gram17_checked box27121_11_gram20_checked

private def box27121_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_11_gram15_right.bind (run row27121Orientation.signs 7 0x732073a832a7a873a27332707320))).map Grid.toRows)
private def box27121_11_gram25_run0 : Option (Grid 12) := box27121_11_gram25_run0Rows.map Grid.ofRows
private theorem box27121_11_gram25_run0_eq : (box27121_11_gram15_right.bind (run row27121Orientation.signs 7 0x732073a832a7a873a27332707320)) = box27121_11_gram25_run0 := by decide +kernel

private theorem box27121_11_gram25_run : box27121_11_gram15_right.bind (run row27121Orientation.signs 7 0x732073a832a7a873a27332707320) = box27121_11_gram25_run0 :=
  box27121_11_gram25_run0_eq

def box27121_11_gram25 : Tree 12 := .close 7 0x732073a832a7a873a27332707320
private theorem box27121_11_gram25_checked : box27121_11_gram25.checkToFrom row27121Orientation.signs (fun _ => false) box27121_11_gram15_right = true :=
  Tree.checkToFrom_close_eq box27121_11_gram25_run (by decide +kernel)

def box27121_11_gram15 : Tree 12 := .split 0 0x0 0 7 (162539828117554) box27121_11_gram16 box27121_11_gram25
private theorem box27121_11_gram15_checked : box27121_11_gram15.checkToFrom row27121Orientation.signs (fun _ => false) box27121_11_gram14_left = true :=
  Tree.checkToFrom_split_eq box27121_11_gram15_run box27121_11_gram15_left_eq box27121_11_gram15_right_eq box27121_11_gram16_checked box27121_11_gram25_checked

private def box27121_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_11_gram14_right.bind (run row27121Orientation.signs 17 0x403232414231214042302130321021b442a7a29792b642a6b9a5b1a5a695a195a974))).map Grid.toRows)
private def box27121_11_gram26_run0 : Option (Grid 12) := box27121_11_gram26_run0Rows.map Grid.ofRows
private theorem box27121_11_gram26_run0_eq : (box27121_11_gram14_right.bind (run row27121Orientation.signs 17 0x403232414231214042302130321021b442a7a29792b642a6b9a5b1a5a695a195a974)) = box27121_11_gram26_run0 := by decide +kernel

private theorem box27121_11_gram26_run : box27121_11_gram14_right.bind (run row27121Orientation.signs 17 0x403232414231214042302130321021b442a7a29792b642a6b9a5b1a5a695a195a974) = box27121_11_gram26_run0 :=
  box27121_11_gram26_run0_eq

def box27121_11_gram26 : Tree 12 := .close 17 0x403232414231214042302130321021b442a7a29792b642a6b9a5b1a5a695a195a974
private theorem box27121_11_gram26_checked : box27121_11_gram26.checkToFrom row27121Orientation.signs (fun _ => false) box27121_11_gram14_right = true :=
  Tree.checkToFrom_close_eq box27121_11_gram26_run (by decide +kernel)

def box27121_11_gram14 : Tree 12 := .split 16 0xb573b7a8b3a873a8a873859173a8a873857373a8a87373a8a87373a8a8737320 4 7 (-128184864344514) box27121_11_gram15 box27121_11_gram26
private theorem box27121_11_gram14_checked : box27121_11_gram14.checkToFrom row27121Orientation.signs (fun _ => false) box27121_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box27121_11_gram14_run box27121_11_gram14_left_eq box27121_11_gram14_right_eq box27121_11_gram15_checked box27121_11_gram26_checked

def box27121_11_gram0 : Tree 12 := .split 19 0x21303210213032102130321042b6749573959275a9b4b16484a354a3b043a043908190418531 0 7 (116858542213402) box27121_11_gram1 box27121_11_gram14
private theorem box27121_11_gram0_checked : box27121_11_gram0.checkToFrom row27121Orientation.signs (fun _ => false) box27121_11_start = true :=
  Tree.checkToFrom_split_eq box27121_11_gram0_run box27121_11_gram0_left_eq box27121_11_gram0_right_eq box27121_11_gram1_checked box27121_11_gram14_checked

def box27121_11 : CoherenceTree 12 := .box box27121_11_gram0

theorem box27121_11_checked : box27121_11.withAngles row27121Pattern row27121Orientation.signs row27121Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27121Pattern) (s := row27121Orientation.signs) (cuts := row27121Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box27121_11_gram0)
    box27121_11_start_eq box27121_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
