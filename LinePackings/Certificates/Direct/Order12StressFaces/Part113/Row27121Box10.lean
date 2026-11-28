module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27121Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27121Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27121 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27121_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27121Pattern row27121Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box27121_10_start : Option (Grid 12) := box27121_10_startRows.map Grid.ofRows
private theorem box27121_10_start_eq : (some (angleStart row27121Pattern row27121Cuts (207482242207841, 207851678114774))) = box27121_10_start := by decide +kernel

private def box27121_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_10_start.bind (run row27121Orientation.signs 13 0x42b674959275a9b4b16454a3b043a04354919041853121303210))).map Grid.toRows)
private def box27121_10_gram0_run0 : Option (Grid 12) := box27121_10_gram0_run0Rows.map Grid.ofRows
private theorem box27121_10_gram0_run0_eq : (box27121_10_start.bind (run row27121Orientation.signs 13 0x42b674959275a9b4b16454a3b043a04354919041853121303210)) = box27121_10_gram0_run0 := by decide +kernel

private theorem box27121_10_gram0_run : box27121_10_start.bind (run row27121Orientation.signs 13 0x42b674959275a9b4b16454a3b043a04354919041853121303210) = box27121_10_gram0_run0 :=
  box27121_10_gram0_run0_eq

private def box27121_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_10_gram0_run0 0 0 0 7 (116128698489512) false).map Grid.toRows)
private def box27121_10_gram0_left : Option (Grid 12) := box27121_10_gram0_leftRows.map Grid.ofRows
private theorem box27121_10_gram0_left_eq : splitChild? row27121Orientation.signs box27121_10_gram0_run0 0 0 0 7 (116128698489512) false = box27121_10_gram0_left := by decide +kernel

private def box27121_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_10_gram0_run0 0 0 0 7 (116128698489512) true).map Grid.toRows)
private def box27121_10_gram0_right : Option (Grid 12) := box27121_10_gram0_rightRows.map Grid.ofRows
private theorem box27121_10_gram0_right_eq : splitChild? row27121Orientation.signs box27121_10_gram0_run0 0 0 0 7 (116128698489512) true = box27121_10_gram0_right := by decide +kernel

private def box27121_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_10_gram0_left.bind (run row27121Orientation.signs 1 0xb072))).map Grid.toRows)
private def box27121_10_gram1_run0 : Option (Grid 12) := box27121_10_gram1_run0Rows.map Grid.ofRows
private theorem box27121_10_gram1_run0_eq : (box27121_10_gram0_left.bind (run row27121Orientation.signs 1 0xb072)) = box27121_10_gram1_run0 := by decide +kernel

private theorem box27121_10_gram1_run : box27121_10_gram0_left.bind (run row27121Orientation.signs 1 0xb072) = box27121_10_gram1_run0 :=
  box27121_10_gram1_run0_eq

private def box27121_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_10_gram1_run0 0 0 4 7 (-126746536451952) false).map Grid.toRows)
private def box27121_10_gram1_left : Option (Grid 12) := box27121_10_gram1_leftRows.map Grid.ofRows
private theorem box27121_10_gram1_left_eq : splitChild? row27121Orientation.signs box27121_10_gram1_run0 0 0 4 7 (-126746536451952) false = box27121_10_gram1_left := by decide +kernel

private def box27121_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_10_gram1_run0 0 0 4 7 (-126746536451952) true).map Grid.toRows)
private def box27121_10_gram1_right : Option (Grid 12) := box27121_10_gram1_rightRows.map Grid.ofRows
private theorem box27121_10_gram1_right_eq : splitChild? row27121Orientation.signs box27121_10_gram1_run0 0 0 4 7 (-126746536451952) true = box27121_10_gram1_right := by decide +kernel

private theorem box27121_10_gram2_run : box27121_10_gram1_left.bind (run row27121Orientation.signs 0 0x0) = box27121_10_gram1_left :=
  run_from_zero row27121Orientation.signs 0 box27121_10_gram1_left

private def box27121_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_10_gram1_left 0 0 0 7 (70267208676881) false).map Grid.toRows)
private def box27121_10_gram2_left : Option (Grid 12) := box27121_10_gram2_leftRows.map Grid.ofRows
private theorem box27121_10_gram2_left_eq : splitChild? row27121Orientation.signs box27121_10_gram1_left 0 0 0 7 (70267208676881) false = box27121_10_gram2_left := by decide +kernel

private def box27121_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_10_gram1_left 0 0 0 7 (70267208676881) true).map Grid.toRows)
private def box27121_10_gram2_right : Option (Grid 12) := box27121_10_gram2_rightRows.map Grid.ofRows
private theorem box27121_10_gram2_right_eq : splitChild? row27121Orientation.signs box27121_10_gram1_left 0 0 0 7 (70267208676881) true = box27121_10_gram2_right := by decide +kernel

private def box27121_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_10_gram2_left.bind (run row27121Orientation.signs 4 0xb0a7a0b4b072b740))).map Grid.toRows)
private def box27121_10_gram3_run0 : Option (Grid 12) := box27121_10_gram3_run0Rows.map Grid.ofRows
private theorem box27121_10_gram3_run0_eq : (box27121_10_gram2_left.bind (run row27121Orientation.signs 4 0xb0a7a0b4b072b740)) = box27121_10_gram3_run0 := by decide +kernel

private theorem box27121_10_gram3_run : box27121_10_gram2_left.bind (run row27121Orientation.signs 4 0xb0a7a0b4b072b740) = box27121_10_gram3_run0 :=
  box27121_10_gram3_run0_eq

def box27121_10_gram3 : Tree 12 := .close 4 0xb0a7a0b4b072b740
private theorem box27121_10_gram3_checked : box27121_10_gram3.checkToFrom row27121Orientation.signs (fun _ => false) box27121_10_gram2_left = true :=
  Tree.checkToFrom_close_eq box27121_10_gram3_run (by decide +kernel)

private def box27121_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_10_gram2_right.bind (run row27121Orientation.signs 1 0x9072))).map Grid.toRows)
private def box27121_10_gram4_run0 : Option (Grid 12) := box27121_10_gram4_run0Rows.map Grid.ofRows
private theorem box27121_10_gram4_run0_eq : (box27121_10_gram2_right.bind (run row27121Orientation.signs 1 0x9072)) = box27121_10_gram4_run0 := by decide +kernel

private theorem box27121_10_gram4_run : box27121_10_gram2_right.bind (run row27121Orientation.signs 1 0x9072) = box27121_10_gram4_run0 :=
  box27121_10_gram4_run0_eq

private def box27121_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_10_gram4_run0 0 0 4 7 (-167299107283363) false).map Grid.toRows)
private def box27121_10_gram4_left : Option (Grid 12) := box27121_10_gram4_leftRows.map Grid.ofRows
private theorem box27121_10_gram4_left_eq : splitChild? row27121Orientation.signs box27121_10_gram4_run0 0 0 4 7 (-167299107283363) false = box27121_10_gram4_left := by decide +kernel

private def box27121_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_10_gram4_run0 0 0 4 7 (-167299107283363) true).map Grid.toRows)
private def box27121_10_gram4_right : Option (Grid 12) := box27121_10_gram4_rightRows.map Grid.ofRows
private theorem box27121_10_gram4_right_eq : splitChild? row27121Orientation.signs box27121_10_gram4_run0 0 0 4 7 (-167299107283363) true = box27121_10_gram4_right := by decide +kernel

private theorem box27121_10_gram5_run : box27121_10_gram4_left.bind (run row27121Orientation.signs 0 0x0) = box27121_10_gram4_left :=
  run_from_zero row27121Orientation.signs 0 box27121_10_gram4_left

private def box27121_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_10_gram4_left 0 0 0 7 (93197953583196) false).map Grid.toRows)
private def box27121_10_gram5_left : Option (Grid 12) := box27121_10_gram5_leftRows.map Grid.ofRows
private theorem box27121_10_gram5_left_eq : splitChild? row27121Orientation.signs box27121_10_gram4_left 0 0 0 7 (93197953583196) false = box27121_10_gram5_left := by decide +kernel

private def box27121_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_10_gram4_left 0 0 0 7 (93197953583196) true).map Grid.toRows)
private def box27121_10_gram5_right : Option (Grid 12) := box27121_10_gram5_rightRows.map Grid.ofRows
private theorem box27121_10_gram5_right_eq : splitChild? row27121Orientation.signs box27121_10_gram4_left 0 0 0 7 (93197953583196) true = box27121_10_gram5_right := by decide +kernel

private def box27121_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_10_gram5_left.bind (run row27121Orientation.signs 3 0x709490749072))).map Grid.toRows)
private def box27121_10_gram6_run0 : Option (Grid 12) := box27121_10_gram6_run0Rows.map Grid.ofRows
private theorem box27121_10_gram6_run0_eq : (box27121_10_gram5_left.bind (run row27121Orientation.signs 3 0x709490749072)) = box27121_10_gram6_run0 := by decide +kernel

private theorem box27121_10_gram6_run : box27121_10_gram5_left.bind (run row27121Orientation.signs 3 0x709490749072) = box27121_10_gram6_run0 :=
  box27121_10_gram6_run0_eq

def box27121_10_gram6 : Tree 12 := .close 3 0x709490749072
private theorem box27121_10_gram6_checked : box27121_10_gram6.checkToFrom row27121Orientation.signs (fun _ => false) box27121_10_gram5_left = true :=
  Tree.checkToFrom_close_eq box27121_10_gram6_run (by decide +kernel)

private def box27121_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_10_gram5_right.bind (run row27121Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27121_10_gram7_run0 : Option (Grid 12) := box27121_10_gram7_run0Rows.map Grid.ofRows
private theorem box27121_10_gram7_run0_eq : (box27121_10_gram5_right.bind (run row27121Orientation.signs 1 0x7320)) = box27121_10_gram7_run0 := by decide +kernel

private theorem box27121_10_gram7_run : box27121_10_gram5_right.bind (run row27121Orientation.signs 1 0x7320) = box27121_10_gram7_run0 :=
  box27121_10_gram7_run0_eq

private def box27121_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_10_gram7_run0 0 0 4 7 (-187575392699069) false).map Grid.toRows)
private def box27121_10_gram7_left : Option (Grid 12) := box27121_10_gram7_leftRows.map Grid.ofRows
private theorem box27121_10_gram7_left_eq : splitChild? row27121Orientation.signs box27121_10_gram7_run0 0 0 4 7 (-187575392699069) false = box27121_10_gram7_left := by decide +kernel

private def box27121_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_10_gram7_run0 0 0 4 7 (-187575392699069) true).map Grid.toRows)
private def box27121_10_gram7_right : Option (Grid 12) := box27121_10_gram7_rightRows.map Grid.ofRows
private theorem box27121_10_gram7_right_eq : splitChild? row27121Orientation.signs box27121_10_gram7_run0 0 0 4 7 (-187575392699069) true = box27121_10_gram7_right := by decide +kernel

private def box27121_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_10_gram7_left.bind (run row27121Orientation.signs 22 0x829692a086958273a07385b6869580739072b532879185717130b3a892a771a4a194a97475a3a27332707340))).map Grid.toRows)
private def box27121_10_gram8_run0 : Option (Grid 12) := box27121_10_gram8_run0Rows.map Grid.ofRows
private theorem box27121_10_gram8_run0_eq : (box27121_10_gram7_left.bind (run row27121Orientation.signs 22 0x829692a086958273a07385b6869580739072b532879185717130b3a892a771a4a194a97475a3a27332707340)) = box27121_10_gram8_run0 := by decide +kernel

private theorem box27121_10_gram8_run : box27121_10_gram7_left.bind (run row27121Orientation.signs 22 0x829692a086958273a07385b6869580739072b532879185717130b3a892a771a4a194a97475a3a27332707340) = box27121_10_gram8_run0 :=
  box27121_10_gram8_run0_eq

private def box27121_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_10_gram8_run0 0 0 0 7 (104663326036354) false).map Grid.toRows)
private def box27121_10_gram8_left : Option (Grid 12) := box27121_10_gram8_leftRows.map Grid.ofRows
private theorem box27121_10_gram8_left_eq : splitChild? row27121Orientation.signs box27121_10_gram8_run0 0 0 0 7 (104663326036354) false = box27121_10_gram8_left := by decide +kernel

private def box27121_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_10_gram8_run0 0 0 0 7 (104663326036354) true).map Grid.toRows)
private def box27121_10_gram8_right : Option (Grid 12) := box27121_10_gram8_rightRows.map Grid.ofRows
private theorem box27121_10_gram8_right_eq : splitChild? row27121Orientation.signs box27121_10_gram8_run0 0 0 0 7 (104663326036354) true = box27121_10_gram8_right := by decide +kernel

private def box27121_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_10_gram8_left.bind (run row27121Orientation.signs 3 0x317073407130))).map Grid.toRows)
private def box27121_10_gram9_run0 : Option (Grid 12) := box27121_10_gram9_run0Rows.map Grid.ofRows
private theorem box27121_10_gram9_run0_eq : (box27121_10_gram8_left.bind (run row27121Orientation.signs 3 0x317073407130)) = box27121_10_gram9_run0 := by decide +kernel

private theorem box27121_10_gram9_run : box27121_10_gram8_left.bind (run row27121Orientation.signs 3 0x317073407130) = box27121_10_gram9_run0 :=
  box27121_10_gram9_run0_eq

def box27121_10_gram9 : Tree 12 := .close 3 0x317073407130
private theorem box27121_10_gram9_checked : box27121_10_gram9.checkToFrom row27121Orientation.signs (fun _ => false) box27121_10_gram8_left = true :=
  Tree.checkToFrom_close_eq box27121_10_gram9_run (by decide +kernel)

private def box27121_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_10_gram8_right.bind (run row27121Orientation.signs 6 0x709490749072928182702130))).map Grid.toRows)
private def box27121_10_gram10_run0 : Option (Grid 12) := box27121_10_gram10_run0Rows.map Grid.ofRows
private theorem box27121_10_gram10_run0_eq : (box27121_10_gram8_right.bind (run row27121Orientation.signs 6 0x709490749072928182702130)) = box27121_10_gram10_run0 := by decide +kernel

private theorem box27121_10_gram10_run : box27121_10_gram8_right.bind (run row27121Orientation.signs 6 0x709490749072928182702130) = box27121_10_gram10_run0 :=
  box27121_10_gram10_run0_eq

def box27121_10_gram10 : Tree 12 := .close 6 0x709490749072928182702130
private theorem box27121_10_gram10_checked : box27121_10_gram10.checkToFrom row27121Orientation.signs (fun _ => false) box27121_10_gram8_right = true :=
  Tree.checkToFrom_close_eq box27121_10_gram10_run (by decide +kernel)

def box27121_10_gram8 : Tree 12 := .split 22 0x829692a086958273a07385b6869580739072b532879185717130b3a892a771a4a194a97475a3a27332707340 0 7 (104663326036354) box27121_10_gram9 box27121_10_gram10
private theorem box27121_10_gram8_checked : box27121_10_gram8.checkToFrom row27121Orientation.signs (fun _ => false) box27121_10_gram7_left = true :=
  Tree.checkToFrom_split_eq box27121_10_gram8_run box27121_10_gram8_left_eq box27121_10_gram8_right_eq box27121_10_gram9_checked box27121_10_gram10_checked

private def box27121_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_10_gram7_right.bind (run row27121Orientation.signs 2 0x70949074))).map Grid.toRows)
private def box27121_10_gram11_run0 : Option (Grid 12) := box27121_10_gram11_run0Rows.map Grid.ofRows
private theorem box27121_10_gram11_run0_eq : (box27121_10_gram7_right.bind (run row27121Orientation.signs 2 0x70949074)) = box27121_10_gram11_run0 := by decide +kernel

private theorem box27121_10_gram11_run : box27121_10_gram7_right.bind (run row27121Orientation.signs 2 0x70949074) = box27121_10_gram11_run0 :=
  box27121_10_gram11_run0_eq

def box27121_10_gram11 : Tree 12 := .close 2 0x70949074
private theorem box27121_10_gram11_checked : box27121_10_gram11.checkToFrom row27121Orientation.signs (fun _ => false) box27121_10_gram7_right = true :=
  Tree.checkToFrom_close_eq box27121_10_gram11_run (by decide +kernel)

def box27121_10_gram7 : Tree 12 := .split 1 0x7320 4 7 (-187575392699069) box27121_10_gram8 box27121_10_gram11
private theorem box27121_10_gram7_checked : box27121_10_gram7.checkToFrom row27121Orientation.signs (fun _ => false) box27121_10_gram5_right = true :=
  Tree.checkToFrom_split_eq box27121_10_gram7_run box27121_10_gram7_left_eq box27121_10_gram7_right_eq box27121_10_gram8_checked box27121_10_gram11_checked

def box27121_10_gram5 : Tree 12 := .split 0 0x0 0 7 (93197953583196) box27121_10_gram6 box27121_10_gram7
private theorem box27121_10_gram5_checked : box27121_10_gram5.checkToFrom row27121Orientation.signs (fun _ => false) box27121_10_gram4_left = true :=
  Tree.checkToFrom_split_eq box27121_10_gram5_run box27121_10_gram5_left_eq box27121_10_gram5_right_eq box27121_10_gram6_checked box27121_10_gram7_checked

private def box27121_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_10_gram4_right.bind (run row27121Orientation.signs 2 0x70949074))).map Grid.toRows)
private def box27121_10_gram12_run0 : Option (Grid 12) := box27121_10_gram12_run0Rows.map Grid.ofRows
private theorem box27121_10_gram12_run0_eq : (box27121_10_gram4_right.bind (run row27121Orientation.signs 2 0x70949074)) = box27121_10_gram12_run0 := by decide +kernel

private theorem box27121_10_gram12_run : box27121_10_gram4_right.bind (run row27121Orientation.signs 2 0x70949074) = box27121_10_gram12_run0 :=
  box27121_10_gram12_run0_eq

def box27121_10_gram12 : Tree 12 := .close 2 0x70949074
private theorem box27121_10_gram12_checked : box27121_10_gram12.checkToFrom row27121Orientation.signs (fun _ => false) box27121_10_gram4_right = true :=
  Tree.checkToFrom_close_eq box27121_10_gram12_run (by decide +kernel)

def box27121_10_gram4 : Tree 12 := .split 1 0x9072 4 7 (-167299107283363) box27121_10_gram5 box27121_10_gram12
private theorem box27121_10_gram4_checked : box27121_10_gram4.checkToFrom row27121Orientation.signs (fun _ => false) box27121_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box27121_10_gram4_run box27121_10_gram4_left_eq box27121_10_gram4_right_eq box27121_10_gram5_checked box27121_10_gram12_checked

def box27121_10_gram2 : Tree 12 := .split 0 0x0 0 7 (70267208676881) box27121_10_gram3 box27121_10_gram4
private theorem box27121_10_gram2_checked : box27121_10_gram2.checkToFrom row27121Orientation.signs (fun _ => false) box27121_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box27121_10_gram2_run box27121_10_gram2_left_eq box27121_10_gram2_right_eq box27121_10_gram3_checked box27121_10_gram4_checked

private def box27121_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_10_gram1_right.bind (run row27121Orientation.signs 13 0x40a7a0979087a0b490b470b4b794b974a974b0748074b072b740))).map Grid.toRows)
private def box27121_10_gram13_run0 : Option (Grid 12) := box27121_10_gram13_run0Rows.map Grid.ofRows
private theorem box27121_10_gram13_run0_eq : (box27121_10_gram1_right.bind (run row27121Orientation.signs 13 0x40a7a0979087a0b490b470b4b794b974a974b0748074b072b740)) = box27121_10_gram13_run0 := by decide +kernel

private theorem box27121_10_gram13_run : box27121_10_gram1_right.bind (run row27121Orientation.signs 13 0x40a7a0979087a0b490b470b4b794b974a974b0748074b072b740) = box27121_10_gram13_run0 :=
  box27121_10_gram13_run0_eq

def box27121_10_gram13 : Tree 12 := .close 13 0x40a7a0979087a0b490b470b4b794b974a974b0748074b072b740
private theorem box27121_10_gram13_checked : box27121_10_gram13.checkToFrom row27121Orientation.signs (fun _ => false) box27121_10_gram1_right = true :=
  Tree.checkToFrom_close_eq box27121_10_gram13_run (by decide +kernel)

def box27121_10_gram1 : Tree 12 := .split 1 0xb072 4 7 (-126746536451952) box27121_10_gram2 box27121_10_gram13
private theorem box27121_10_gram1_checked : box27121_10_gram1.checkToFrom row27121Orientation.signs (fun _ => false) box27121_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box27121_10_gram1_run box27121_10_gram1_left_eq box27121_10_gram1_right_eq box27121_10_gram2_checked box27121_10_gram13_checked

private def box27121_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_10_gram0_right.bind (run row27121Orientation.signs 14 0xb7a8a87373a8a87373a8a87373a8a87373a8a87373a8a87373a87320))).map Grid.toRows)
private def box27121_10_gram14_run0 : Option (Grid 12) := box27121_10_gram14_run0Rows.map Grid.ofRows
private theorem box27121_10_gram14_run0_eq : (box27121_10_gram0_right.bind (run row27121Orientation.signs 14 0xb7a8a87373a8a87373a8a87373a8a87373a8a87373a8a87373a87320)) = box27121_10_gram14_run0 := by decide +kernel

private theorem box27121_10_gram14_run : box27121_10_gram0_right.bind (run row27121Orientation.signs 14 0xb7a8a87373a8a87373a8a87373a8a87373a8a87373a8a87373a87320) = box27121_10_gram14_run0 :=
  box27121_10_gram14_run0_eq

private def box27121_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_10_gram14_run0 0 0 4 7 (-126746536451952) false).map Grid.toRows)
private def box27121_10_gram14_left : Option (Grid 12) := box27121_10_gram14_leftRows.map Grid.ofRows
private theorem box27121_10_gram14_left_eq : splitChild? row27121Orientation.signs box27121_10_gram14_run0 0 0 4 7 (-126746536451952) false = box27121_10_gram14_left := by decide +kernel

private def box27121_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_10_gram14_run0 0 0 4 7 (-126746536451952) true).map Grid.toRows)
private def box27121_10_gram14_right : Option (Grid 12) := box27121_10_gram14_rightRows.map Grid.ofRows
private theorem box27121_10_gram14_right_eq : splitChild? row27121Orientation.signs box27121_10_gram14_run0 0 0 4 7 (-126746536451952) true = box27121_10_gram14_right := by decide +kernel

private theorem box27121_10_gram15_run : box27121_10_gram14_left.bind (run row27121Orientation.signs 0 0x0) = box27121_10_gram14_left :=
  run_from_zero row27121Orientation.signs 0 box27121_10_gram14_left

private def box27121_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_10_gram14_left 0 0 0 7 (161990188302143) false).map Grid.toRows)
private def box27121_10_gram15_left : Option (Grid 12) := box27121_10_gram15_leftRows.map Grid.ofRows
private theorem box27121_10_gram15_left_eq : splitChild? row27121Orientation.signs box27121_10_gram14_left 0 0 0 7 (161990188302143) false = box27121_10_gram15_left := by decide +kernel

private def box27121_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_10_gram14_left 0 0 0 7 (161990188302143) true).map Grid.toRows)
private def box27121_10_gram15_right : Option (Grid 12) := box27121_10_gram15_rightRows.map Grid.ofRows
private theorem box27121_10_gram15_right_eq : splitChild? row27121Orientation.signs box27121_10_gram14_left 0 0 0 7 (161990188302143) true = box27121_10_gram15_right := by decide +kernel

private theorem box27121_10_gram16_run : box27121_10_gram15_left.bind (run row27121Orientation.signs 0 0x0) = box27121_10_gram15_left :=
  run_from_zero row27121Orientation.signs 0 box27121_10_gram15_left

private def box27121_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_10_gram15_left 0 0 4 7 (-167299107283363) false).map Grid.toRows)
private def box27121_10_gram16_left : Option (Grid 12) := box27121_10_gram16_leftRows.map Grid.ofRows
private theorem box27121_10_gram16_left_eq : splitChild? row27121Orientation.signs box27121_10_gram15_left 0 0 4 7 (-167299107283363) false = box27121_10_gram16_left := by decide +kernel

private def box27121_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_10_gram15_left 0 0 4 7 (-167299107283363) true).map Grid.toRows)
private def box27121_10_gram16_right : Option (Grid 12) := box27121_10_gram16_rightRows.map Grid.ofRows
private theorem box27121_10_gram16_right_eq : splitChild? row27121Orientation.signs box27121_10_gram15_left 0 0 4 7 (-167299107283363) true = box27121_10_gram16_right := by decide +kernel

private def box27121_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_10_gram16_left.bind (run row27121Orientation.signs 9 0x85b68695b573b3a8a9748591857173407140))).map Grid.toRows)
private def box27121_10_gram17_run0 : Option (Grid 12) := box27121_10_gram17_run0Rows.map Grid.ofRows
private theorem box27121_10_gram17_run0_eq : (box27121_10_gram16_left.bind (run row27121Orientation.signs 9 0x85b68695b573b3a8a9748591857173407140)) = box27121_10_gram17_run0 := by decide +kernel

private theorem box27121_10_gram17_run : box27121_10_gram16_left.bind (run row27121Orientation.signs 9 0x85b68695b573b3a8a9748591857173407140) = box27121_10_gram17_run0 :=
  box27121_10_gram17_run0_eq

private def box27121_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_10_gram17_run0 0 0 0 7 (139059443395827) false).map Grid.toRows)
private def box27121_10_gram17_left : Option (Grid 12) := box27121_10_gram17_leftRows.map Grid.ofRows
private theorem box27121_10_gram17_left_eq : splitChild? row27121Orientation.signs box27121_10_gram17_run0 0 0 0 7 (139059443395827) false = box27121_10_gram17_left := by decide +kernel

private def box27121_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_10_gram17_run0 0 0 0 7 (139059443395827) true).map Grid.toRows)
private def box27121_10_gram17_right : Option (Grid 12) := box27121_10_gram17_rightRows.map Grid.ofRows
private theorem box27121_10_gram17_right_eq : splitChild? row27121Orientation.signs box27121_10_gram17_run0 0 0 0 7 (139059443395827) true = box27121_10_gram17_right := by decide +kernel

private def box27121_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_10_gram17_left.bind (run row27121Orientation.signs 32 0x50315398509885b6907286425091423192a08490a94093403240931042978296b573b7a2907292819081423192a082702130829686959275a27382735273a0738073907232707340))).map Grid.toRows)
private def box27121_10_gram18_run0 : Option (Grid 12) := box27121_10_gram18_run0Rows.map Grid.ofRows
private theorem box27121_10_gram18_run0_eq : (box27121_10_gram17_left.bind (run row27121Orientation.signs 32 0x50315398509885b6907286425091423192a08490a94093403240931042978296b573b7a2907292819081423192a082702130829686959275a27382735273a0738073907232707340)) = box27121_10_gram18_run0 := by decide +kernel

private def box27121_10_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_10_gram18_run0.bind (run row27121Orientation.signs 4 0x50315398509885b6))).map Grid.toRows)
private def box27121_10_gram18_run32 : Option (Grid 12) := box27121_10_gram18_run32Rows.map Grid.ofRows
private theorem box27121_10_gram18_run32_eq : (box27121_10_gram18_run0.bind (run row27121Orientation.signs 4 0x50315398509885b6)) = box27121_10_gram18_run32 := by decide +kernel

private theorem box27121_10_gram18_run : box27121_10_gram17_left.bind (run row27121Orientation.signs 36 0x50315398509885b6907286425091423192a08490a94093403240931042978296b573b7a2907292819081423192a082702130829686959275a27382735273a0738073907232707340) = box27121_10_gram18_run32 :=
  run_from_eq row27121Orientation.signs 32 4 0x50315398509885b6907286425091423192a08490a94093403240931042978296b573b7a2907292819081423192a082702130829686959275a27382735273a0738073907232707340 box27121_10_gram18_run0_eq (box27121_10_gram18_run32_eq)

def box27121_10_gram18 : Tree 12 := .close 36 0x50315398509885b6907286425091423192a08490a94093403240931042978296b573b7a2907292819081423192a082702130829686959275a27382735273a0738073907232707340
private theorem box27121_10_gram18_checked : box27121_10_gram18.checkToFrom row27121Orientation.signs (fun _ => false) box27121_10_gram17_left = true :=
  Tree.checkToFrom_close_eq box27121_10_gram18_run (by decide +kernel)

private def box27121_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_10_gram17_right.bind (run row27121Orientation.signs 28 0x214021304210321042972197927671a476324231a140a13071302130632063b8b3a586b4b5738473a07376b2a0726072b732327073407320))).map Grid.toRows)
private def box27121_10_gram19_run0 : Option (Grid 12) := box27121_10_gram19_run0Rows.map Grid.ofRows
private theorem box27121_10_gram19_run0_eq : (box27121_10_gram17_right.bind (run row27121Orientation.signs 28 0x214021304210321042972197927671a476324231a140a13071302130632063b8b3a586b4b5738473a07376b2a0726072b732327073407320)) = box27121_10_gram19_run0 := by decide +kernel

private theorem box27121_10_gram19_run : box27121_10_gram17_right.bind (run row27121Orientation.signs 28 0x214021304210321042972197927671a476324231a140a13071302130632063b8b3a586b4b5738473a07376b2a0726072b732327073407320) = box27121_10_gram19_run0 :=
  box27121_10_gram19_run0_eq

def box27121_10_gram19 : Tree 12 := .close 28 0x214021304210321042972197927671a476324231a140a13071302130632063b8b3a586b4b5738473a07376b2a0726072b732327073407320
private theorem box27121_10_gram19_checked : box27121_10_gram19.checkToFrom row27121Orientation.signs (fun _ => false) box27121_10_gram17_right = true :=
  Tree.checkToFrom_close_eq box27121_10_gram19_run (by decide +kernel)

def box27121_10_gram17 : Tree 12 := .split 9 0x85b68695b573b3a8a9748591857173407140 0 7 (139059443395827) box27121_10_gram18 box27121_10_gram19
private theorem box27121_10_gram17_checked : box27121_10_gram17.checkToFrom row27121Orientation.signs (fun _ => false) box27121_10_gram16_left = true :=
  Tree.checkToFrom_split_eq box27121_10_gram17_run box27121_10_gram17_left_eq box27121_10_gram17_right_eq box27121_10_gram18_checked box27121_10_gram19_checked

private def box27121_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_10_gram16_right.bind (run row27121Orientation.signs 3 0x84a7a9747140))).map Grid.toRows)
private def box27121_10_gram20_run0 : Option (Grid 12) := box27121_10_gram20_run0Rows.map Grid.ofRows
private theorem box27121_10_gram20_run0_eq : (box27121_10_gram16_right.bind (run row27121Orientation.signs 3 0x84a7a9747140)) = box27121_10_gram20_run0 := by decide +kernel

private theorem box27121_10_gram20_run : box27121_10_gram16_right.bind (run row27121Orientation.signs 3 0x84a7a9747140) = box27121_10_gram20_run0 :=
  box27121_10_gram20_run0_eq

private def box27121_10_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_10_gram20_run0 0 0 0 7 (139059443395827) false).map Grid.toRows)
private def box27121_10_gram20_left : Option (Grid 12) := box27121_10_gram20_leftRows.map Grid.ofRows
private theorem box27121_10_gram20_left_eq : splitChild? row27121Orientation.signs box27121_10_gram20_run0 0 0 0 7 (139059443395827) false = box27121_10_gram20_left := by decide +kernel

private def box27121_10_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_10_gram20_run0 0 0 0 7 (139059443395827) true).map Grid.toRows)
private def box27121_10_gram20_right : Option (Grid 12) := box27121_10_gram20_rightRows.map Grid.ofRows
private theorem box27121_10_gram20_right_eq : splitChild? row27121Orientation.signs box27121_10_gram20_run0 0 0 0 7 (139059443395827) true = box27121_10_gram20_right := by decide +kernel

private def box27121_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_10_gram20_left.bind (run row27121Orientation.signs 32 0x8751874184907180874085b686b471a48074b57381438043907273a084708430b7a8b3a8a1979287a873a073807373a082707130a073807373a08273a07332707340))).map Grid.toRows)
private def box27121_10_gram21_run0 : Option (Grid 12) := box27121_10_gram21_run0Rows.map Grid.ofRows
private theorem box27121_10_gram21_run0_eq : (box27121_10_gram20_left.bind (run row27121Orientation.signs 32 0x8751874184907180874085b686b471a48074b57381438043907273a084708430b7a8b3a8a1979287a873a073807373a082707130a073807373a08273a07332707340)) = box27121_10_gram21_run0 := by decide +kernel

private def box27121_10_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_10_gram21_run0.bind (run row27121Orientation.signs 1 0x8751))).map Grid.toRows)
private def box27121_10_gram21_run32 : Option (Grid 12) := box27121_10_gram21_run32Rows.map Grid.ofRows
private theorem box27121_10_gram21_run32_eq : (box27121_10_gram21_run0.bind (run row27121Orientation.signs 1 0x8751)) = box27121_10_gram21_run32 := by decide +kernel

private theorem box27121_10_gram21_run : box27121_10_gram20_left.bind (run row27121Orientation.signs 33 0x8751874184907180874085b686b471a48074b57381438043907273a084708430b7a8b3a8a1979287a873a073807373a082707130a073807373a08273a07332707340) = box27121_10_gram21_run32 :=
  run_from_eq row27121Orientation.signs 32 1 0x8751874184907180874085b686b471a48074b57381438043907273a084708430b7a8b3a8a1979287a873a073807373a082707130a073807373a08273a07332707340 box27121_10_gram21_run0_eq (box27121_10_gram21_run32_eq)

def box27121_10_gram21 : Tree 12 := .close 33 0x8751874184907180874085b686b471a48074b57381438043907273a084708430b7a8b3a8a1979287a873a073807373a082707130a073807373a08273a07332707340
private theorem box27121_10_gram21_checked : box27121_10_gram21.checkToFrom row27121Orientation.signs (fun _ => false) box27121_10_gram20_left = true :=
  Tree.checkToFrom_close_eq box27121_10_gram21_run (by decide +kernel)

private def box27121_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_10_gram20_right.bind (run row27121Orientation.signs 25 0x214042104297219792a471a4a273a132423173a03270a1407130213073a842979275a873a2735273a073a072327073407320))).map Grid.toRows)
private def box27121_10_gram22_run0 : Option (Grid 12) := box27121_10_gram22_run0Rows.map Grid.ofRows
private theorem box27121_10_gram22_run0_eq : (box27121_10_gram20_right.bind (run row27121Orientation.signs 25 0x214042104297219792a471a4a273a132423173a03270a1407130213073a842979275a873a2735273a073a072327073407320)) = box27121_10_gram22_run0 := by decide +kernel

private theorem box27121_10_gram22_run : box27121_10_gram20_right.bind (run row27121Orientation.signs 25 0x214042104297219792a471a4a273a132423173a03270a1407130213073a842979275a873a2735273a073a072327073407320) = box27121_10_gram22_run0 :=
  box27121_10_gram22_run0_eq

def box27121_10_gram22 : Tree 12 := .close 25 0x214042104297219792a471a4a273a132423173a03270a1407130213073a842979275a873a2735273a073a072327073407320
private theorem box27121_10_gram22_checked : box27121_10_gram22.checkToFrom row27121Orientation.signs (fun _ => false) box27121_10_gram20_right = true :=
  Tree.checkToFrom_close_eq box27121_10_gram22_run (by decide +kernel)

def box27121_10_gram20 : Tree 12 := .split 3 0x84a7a9747140 0 7 (139059443395827) box27121_10_gram21 box27121_10_gram22
private theorem box27121_10_gram20_checked : box27121_10_gram20.checkToFrom row27121Orientation.signs (fun _ => false) box27121_10_gram16_right = true :=
  Tree.checkToFrom_split_eq box27121_10_gram20_run box27121_10_gram20_left_eq box27121_10_gram20_right_eq box27121_10_gram21_checked box27121_10_gram22_checked

def box27121_10_gram16 : Tree 12 := .split 0 0x0 4 7 (-167299107283363) box27121_10_gram17 box27121_10_gram20
private theorem box27121_10_gram16_checked : box27121_10_gram16.checkToFrom row27121Orientation.signs (fun _ => false) box27121_10_gram15_left = true :=
  Tree.checkToFrom_split_eq box27121_10_gram16_run box27121_10_gram16_left_eq box27121_10_gram16_right_eq box27121_10_gram17_checked box27121_10_gram20_checked

private def box27121_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_10_gram15_right.bind (run row27121Orientation.signs 7 0xa3723270732032a7a27332707320))).map Grid.toRows)
private def box27121_10_gram23_run0 : Option (Grid 12) := box27121_10_gram23_run0Rows.map Grid.ofRows
private theorem box27121_10_gram23_run0_eq : (box27121_10_gram15_right.bind (run row27121Orientation.signs 7 0xa3723270732032a7a27332707320)) = box27121_10_gram23_run0 := by decide +kernel

private theorem box27121_10_gram23_run : box27121_10_gram15_right.bind (run row27121Orientation.signs 7 0xa3723270732032a7a27332707320) = box27121_10_gram23_run0 :=
  box27121_10_gram23_run0_eq

def box27121_10_gram23 : Tree 12 := .close 7 0xa3723270732032a7a27332707320
private theorem box27121_10_gram23_checked : box27121_10_gram23.checkToFrom row27121Orientation.signs (fun _ => false) box27121_10_gram15_right = true :=
  Tree.checkToFrom_close_eq box27121_10_gram23_run (by decide +kernel)

def box27121_10_gram15 : Tree 12 := .split 0 0x0 0 7 (161990188302143) box27121_10_gram16 box27121_10_gram23
private theorem box27121_10_gram15_checked : box27121_10_gram15.checkToFrom row27121Orientation.signs (fun _ => false) box27121_10_gram14_left = true :=
  Tree.checkToFrom_split_eq box27121_10_gram15_run box27121_10_gram15_left_eq box27121_10_gram15_right_eq box27121_10_gram16_checked box27121_10_gram23_checked

private def box27121_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_10_gram14_right.bind (run row27121Orientation.signs 16 0x704270323241423121402130321021b442a7a29792b6b9a5b1a5a195a974b574))).map Grid.toRows)
private def box27121_10_gram24_run0 : Option (Grid 12) := box27121_10_gram24_run0Rows.map Grid.ofRows
private theorem box27121_10_gram24_run0_eq : (box27121_10_gram14_right.bind (run row27121Orientation.signs 16 0x704270323241423121402130321021b442a7a29792b6b9a5b1a5a195a974b574)) = box27121_10_gram24_run0 := by decide +kernel

private theorem box27121_10_gram24_run : box27121_10_gram14_right.bind (run row27121Orientation.signs 16 0x704270323241423121402130321021b442a7a29792b6b9a5b1a5a195a974b574) = box27121_10_gram24_run0 :=
  box27121_10_gram24_run0_eq

def box27121_10_gram24 : Tree 12 := .close 16 0x704270323241423121402130321021b442a7a29792b6b9a5b1a5a195a974b574
private theorem box27121_10_gram24_checked : box27121_10_gram24.checkToFrom row27121Orientation.signs (fun _ => false) box27121_10_gram14_right = true :=
  Tree.checkToFrom_close_eq box27121_10_gram24_run (by decide +kernel)

def box27121_10_gram14 : Tree 12 := .split 14 0xb7a8a87373a8a87373a8a87373a8a87373a8a87373a8a87373a87320 4 7 (-126746536451952) box27121_10_gram15 box27121_10_gram24
private theorem box27121_10_gram14_checked : box27121_10_gram14.checkToFrom row27121Orientation.signs (fun _ => false) box27121_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box27121_10_gram14_run box27121_10_gram14_left_eq box27121_10_gram14_right_eq box27121_10_gram15_checked box27121_10_gram24_checked

def box27121_10_gram0 : Tree 12 := .split 13 0x42b674959275a9b4b16454a3b043a04354919041853121303210 0 7 (116128698489512) box27121_10_gram1 box27121_10_gram14
private theorem box27121_10_gram0_checked : box27121_10_gram0.checkToFrom row27121Orientation.signs (fun _ => false) box27121_10_start = true :=
  Tree.checkToFrom_split_eq box27121_10_gram0_run box27121_10_gram0_left_eq box27121_10_gram0_right_eq box27121_10_gram1_checked box27121_10_gram14_checked

def box27121_10 : CoherenceTree 12 := .box box27121_10_gram0

theorem box27121_10_checked : box27121_10.withAngles row27121Pattern row27121Orientation.signs row27121Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27121Pattern) (s := row27121Orientation.signs) (cuts := row27121Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box27121_10_gram0)
    box27121_10_start_eq box27121_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
