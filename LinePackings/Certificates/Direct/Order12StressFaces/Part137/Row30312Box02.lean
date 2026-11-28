module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30312 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30312_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30312Pattern row30312Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box30312_2_start : Option (Grid 12) := box30312_2_startRows.map Grid.ofRows
private theorem box30312_2_start_eq : (some (angleStart row30312Pattern row30312Cuts (204526754952379, 204896190859312))) = box30312_2_start := by decide +kernel

private def box30312_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_2_start.bind (run row30312Orientation.signs 7 0x98a4a49898a46172615276a16120))).map Grid.toRows)
private def box30312_2_gram0_run0 : Option (Grid 12) := box30312_2_gram0_run0Rows.map Grid.ofRows
private theorem box30312_2_gram0_run0_eq : (box30312_2_start.bind (run row30312Orientation.signs 7 0x98a4a49898a46172615276a16120)) = box30312_2_gram0_run0 := by decide +kernel

private theorem box30312_2_gram0_run : box30312_2_start.bind (run row30312Orientation.signs 7 0x98a4a49898a46172615276a16120) = box30312_2_gram0_run0 :=
  box30312_2_gram0_run0_eq

private def box30312_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_2_gram0_run0 0 0 1 6 (39167591846571) false).map Grid.toRows)
private def box30312_2_gram0_left : Option (Grid 12) := box30312_2_gram0_leftRows.map Grid.ofRows
private theorem box30312_2_gram0_left_eq : splitChild? row30312Orientation.signs box30312_2_gram0_run0 0 0 1 6 (39167591846571) false = box30312_2_gram0_left := by decide +kernel

private def box30312_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_2_gram0_run0 0 0 1 6 (39167591846571) true).map Grid.toRows)
private def box30312_2_gram0_right : Option (Grid 12) := box30312_2_gram0_rightRows.map Grid.ofRows
private theorem box30312_2_gram0_right_eq : splitChild? row30312Orientation.signs box30312_2_gram0_run0 0 0 1 6 (39167591846571) true = box30312_2_gram0_right := by decide +kernel

private theorem box30312_2_gram1_run : box30312_2_gram0_left.bind (run row30312Orientation.signs 0 0x0) = box30312_2_gram0_left :=
  run_from_zero row30312Orientation.signs 0 box30312_2_gram0_left

private def box30312_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_2_gram0_left 0 0 5 11 (-110324860391599) false).map Grid.toRows)
private def box30312_2_gram1_left : Option (Grid 12) := box30312_2_gram1_leftRows.map Grid.ofRows
private theorem box30312_2_gram1_left_eq : splitChild? row30312Orientation.signs box30312_2_gram0_left 0 0 5 11 (-110324860391599) false = box30312_2_gram1_left := by decide +kernel

private def box30312_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_2_gram0_left 0 0 5 11 (-110324860391599) true).map Grid.toRows)
private def box30312_2_gram1_right : Option (Grid 12) := box30312_2_gram1_rightRows.map Grid.ofRows
private theorem box30312_2_gram1_right_eq : splitChild? row30312Orientation.signs box30312_2_gram0_left 0 0 5 11 (-110324860391599) true = box30312_2_gram1_right := by decide +kernel

private def box30312_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_2_gram1_left.bind (run row30312Orientation.signs 13 0xa1b9a1b5a975a7b1b5a1ba5197b5b195b5a1b1a9b1a5b195ba75))).map Grid.toRows)
private def box30312_2_gram2_run0 : Option (Grid 12) := box30312_2_gram2_run0Rows.map Grid.ofRows
private theorem box30312_2_gram2_run0_eq : (box30312_2_gram1_left.bind (run row30312Orientation.signs 13 0xa1b9a1b5a975a7b1b5a1ba5197b5b195b5a1b1a9b1a5b195ba75)) = box30312_2_gram2_run0 := by decide +kernel

private theorem box30312_2_gram2_run : box30312_2_gram1_left.bind (run row30312Orientation.signs 13 0xa1b9a1b5a975a7b1b5a1ba5197b5b195b5a1b1a9b1a5b195ba75) = box30312_2_gram2_run0 :=
  box30312_2_gram2_run0_eq

def box30312_2_gram2 : Tree 12 := .close 13 0xa1b9a1b5a975a7b1b5a1ba5197b5b195b5a1b1a9b1a5b195ba75
private theorem box30312_2_gram2_checked : box30312_2_gram2.checkToFrom row30312Orientation.signs (fun _ => false) box30312_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box30312_2_gram2_run (by decide +kernel)

private theorem box30312_2_gram3_run : box30312_2_gram1_right.bind (run row30312Orientation.signs 0 0x0) = box30312_2_gram1_right :=
  run_from_zero row30312Orientation.signs 0 box30312_2_gram1_right

private def box30312_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_2_gram1_right 0 0 1 6 (-39839997351507) false).map Grid.toRows)
private def box30312_2_gram3_left : Option (Grid 12) := box30312_2_gram3_leftRows.map Grid.ofRows
private theorem box30312_2_gram3_left_eq : splitChild? row30312Orientation.signs box30312_2_gram1_right 0 0 1 6 (-39839997351507) false = box30312_2_gram3_left := by decide +kernel

private def box30312_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_2_gram1_right 0 0 1 6 (-39839997351507) true).map Grid.toRows)
private def box30312_2_gram3_right : Option (Grid 12) := box30312_2_gram3_rightRows.map Grid.ofRows
private theorem box30312_2_gram3_right_eq : splitChild? row30312Orientation.signs box30312_2_gram1_right 0 0 1 6 (-39839997351507) true = box30312_2_gram3_right := by decide +kernel

private def box30312_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_2_gram3_left.bind (run row30312Orientation.signs 4 0xb276a26565717651))).map Grid.toRows)
private def box30312_2_gram4_run0 : Option (Grid 12) := box30312_2_gram4_run0Rows.map Grid.ofRows
private theorem box30312_2_gram4_run0_eq : (box30312_2_gram3_left.bind (run row30312Orientation.signs 4 0xb276a26565717651)) = box30312_2_gram4_run0 := by decide +kernel

private theorem box30312_2_gram4_run : box30312_2_gram3_left.bind (run row30312Orientation.signs 4 0xb276a26565717651) = box30312_2_gram4_run0 :=
  box30312_2_gram4_run0_eq

private def box30312_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_2_gram4_run0 0 0 5 11 (-63039195157743) false).map Grid.toRows)
private def box30312_2_gram4_left : Option (Grid 12) := box30312_2_gram4_leftRows.map Grid.ofRows
private theorem box30312_2_gram4_left_eq : splitChild? row30312Orientation.signs box30312_2_gram4_run0 0 0 5 11 (-63039195157743) false = box30312_2_gram4_left := by decide +kernel

private def box30312_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_2_gram4_run0 0 0 5 11 (-63039195157743) true).map Grid.toRows)
private def box30312_2_gram4_right : Option (Grid 12) := box30312_2_gram4_rightRows.map Grid.ofRows
private theorem box30312_2_gram4_right_eq : splitChild? row30312Orientation.signs box30312_2_gram4_run0 0 0 5 11 (-63039195157743) true = box30312_2_gram4_right := by decide +kernel

private def box30312_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_2_gram4_left.bind (run row30312Orientation.signs 4 0x21b6b271b195b165))).map Grid.toRows)
private def box30312_2_gram5_run0 : Option (Grid 12) := box30312_2_gram5_run0Rows.map Grid.ofRows
private theorem box30312_2_gram5_run0_eq : (box30312_2_gram4_left.bind (run row30312Orientation.signs 4 0x21b6b271b195b165)) = box30312_2_gram5_run0 := by decide +kernel

private theorem box30312_2_gram5_run : box30312_2_gram4_left.bind (run row30312Orientation.signs 4 0x21b6b271b195b165) = box30312_2_gram5_run0 :=
  box30312_2_gram5_run0_eq

private def box30312_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_2_gram5_run0 0 0 1 6 (-79343791950546) false).map Grid.toRows)
private def box30312_2_gram5_left : Option (Grid 12) := box30312_2_gram5_leftRows.map Grid.ofRows
private theorem box30312_2_gram5_left_eq : splitChild? row30312Orientation.signs box30312_2_gram5_run0 0 0 1 6 (-79343791950546) false = box30312_2_gram5_left := by decide +kernel

private def box30312_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_2_gram5_run0 0 0 1 6 (-79343791950546) true).map Grid.toRows)
private def box30312_2_gram5_right : Option (Grid 12) := box30312_2_gram5_rightRows.map Grid.ofRows
private theorem box30312_2_gram5_right_eq : splitChild? row30312Orientation.signs box30312_2_gram5_run0 0 0 1 6 (-79343791950546) true = box30312_2_gram5_right := by decide +kernel

private def box30312_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_2_gram5_left.bind (run row30312Orientation.signs 7 0xb2a6a26565a2ba626571b261a261))).map Grid.toRows)
private def box30312_2_gram6_run0 : Option (Grid 12) := box30312_2_gram6_run0Rows.map Grid.ofRows
private theorem box30312_2_gram6_run0_eq : (box30312_2_gram5_left.bind (run row30312Orientation.signs 7 0xb2a6a26565a2ba626571b261a261)) = box30312_2_gram6_run0 := by decide +kernel

private theorem box30312_2_gram6_run : box30312_2_gram5_left.bind (run row30312Orientation.signs 7 0xb2a6a26565a2ba626571b261a261) = box30312_2_gram6_run0 :=
  box30312_2_gram6_run0_eq

def box30312_2_gram6 : Tree 12 := .close 7 0xb2a6a26565a2ba626571b261a261
private theorem box30312_2_gram6_checked : box30312_2_gram6.checkToFrom row30312Orientation.signs (fun _ => false) box30312_2_gram5_left = true :=
  Tree.checkToFrom_close_eq box30312_2_gram6_run (by decide +kernel)

private def box30312_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_2_gram5_right.bind (run row30312Orientation.signs 1 0x6571))).map Grid.toRows)
private def box30312_2_gram7_run0 : Option (Grid 12) := box30312_2_gram7_run0Rows.map Grid.ofRows
private theorem box30312_2_gram7_run0_eq : (box30312_2_gram5_right.bind (run row30312Orientation.signs 1 0x6571)) = box30312_2_gram7_run0 := by decide +kernel

private theorem box30312_2_gram7_run : box30312_2_gram5_right.bind (run row30312Orientation.signs 1 0x6571) = box30312_2_gram7_run0 :=
  box30312_2_gram7_run0_eq

private def box30312_2_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_2_gram7_run0 0 0 5 6 (51691312464954) false).map Grid.toRows)
private def box30312_2_gram7_left : Option (Grid 12) := box30312_2_gram7_leftRows.map Grid.ofRows
private theorem box30312_2_gram7_left_eq : splitChild? row30312Orientation.signs box30312_2_gram7_run0 0 0 5 6 (51691312464954) false = box30312_2_gram7_left := by decide +kernel

private def box30312_2_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_2_gram7_run0 0 0 5 6 (51691312464954) true).map Grid.toRows)
private def box30312_2_gram7_right : Option (Grid 12) := box30312_2_gram7_rightRows.map Grid.ofRows
private theorem box30312_2_gram7_right_eq : splitChild? row30312Orientation.signs box30312_2_gram7_run0 0 0 5 6 (51691312464954) true = box30312_2_gram7_right := by decide +kernel

private def box30312_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_2_gram7_left.bind (run row30312Orientation.signs 1 0xa652))).map Grid.toRows)
private def box30312_2_gram8_run0 : Option (Grid 12) := box30312_2_gram8_run0Rows.map Grid.ofRows
private theorem box30312_2_gram8_run0_eq : (box30312_2_gram7_left.bind (run row30312Orientation.signs 1 0xa652)) = box30312_2_gram8_run0 := by decide +kernel

private theorem box30312_2_gram8_run : box30312_2_gram7_left.bind (run row30312Orientation.signs 1 0xa652) = box30312_2_gram8_run0 :=
  box30312_2_gram8_run0_eq

def box30312_2_gram8 : Tree 12 := .close 1 0xa652
private theorem box30312_2_gram8_checked : box30312_2_gram8.checkToFrom row30312Orientation.signs (fun _ => false) box30312_2_gram7_left = true :=
  Tree.checkToFrom_close_eq box30312_2_gram8_run (by decide +kernel)

private def box30312_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_2_gram7_right.bind (run row30312Orientation.signs 32 0xa9b696416194916496a16471765196ba74b9b4a691757165619496a165716471ba619751765174b9a498b4a6b165716598a46194647174b9b4a696a1a491649165716471975196ba74b964a9a4989175716598a496a1a4916571ba619751765191756175b1657165))).map Grid.toRows)
private def box30312_2_gram9_run0 : Option (Grid 12) := box30312_2_gram9_run0Rows.map Grid.ofRows
private theorem box30312_2_gram9_run0_eq : (box30312_2_gram7_right.bind (run row30312Orientation.signs 32 0xa9b696416194916496a16471765196ba74b9b4a691757165619496a165716471ba619751765174b9a498b4a6b165716598a46194647174b9b4a696a1a491649165716471975196ba74b964a9a4989175716598a496a1a4916571ba619751765191756175b1657165)) = box30312_2_gram9_run0 := by decide +kernel

private def box30312_2_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_2_gram9_run0.bind (run row30312Orientation.signs 20 0xa9b696416194916496a16471765196ba74b9b4a691757165619496a165716471ba619751765174b9))).map Grid.toRows)
private def box30312_2_gram9_run32 : Option (Grid 12) := box30312_2_gram9_run32Rows.map Grid.ofRows
private theorem box30312_2_gram9_run32_eq : (box30312_2_gram9_run0.bind (run row30312Orientation.signs 20 0xa9b696416194916496a16471765196ba74b9b4a691757165619496a165716471ba619751765174b9)) = box30312_2_gram9_run32 := by decide +kernel

private theorem box30312_2_gram9_run : box30312_2_gram7_right.bind (run row30312Orientation.signs 52 0xa9b696416194916496a16471765196ba74b9b4a691757165619496a165716471ba619751765174b9a498b4a6b165716598a46194647174b9b4a696a1a491649165716471975196ba74b964a9a4989175716598a496a1a4916571ba619751765191756175b1657165) = box30312_2_gram9_run32 :=
  run_from_eq row30312Orientation.signs 32 20 0xa9b696416194916496a16471765196ba74b9b4a691757165619496a165716471ba619751765174b9a498b4a6b165716598a46194647174b9b4a696a1a491649165716471975196ba74b964a9a4989175716598a496a1a4916571ba619751765191756175b1657165 box30312_2_gram9_run0_eq (box30312_2_gram9_run32_eq)

def box30312_2_gram9 : Tree 12 := .close 52 0xa9b696416194916496a16471765196ba74b9b4a691757165619496a165716471ba619751765174b9a498b4a6b165716598a46194647174b9b4a696a1a491649165716471975196ba74b964a9a4989175716598a496a1a4916571ba619751765191756175b1657165
private theorem box30312_2_gram9_checked : box30312_2_gram9.checkToFrom row30312Orientation.signs (fun _ => false) box30312_2_gram7_right = true :=
  Tree.checkToFrom_close_eq box30312_2_gram9_run (by decide +kernel)

def box30312_2_gram7 : Tree 12 := .split 1 0x6571 5 6 (51691312464954) box30312_2_gram8 box30312_2_gram9
private theorem box30312_2_gram7_checked : box30312_2_gram7.checkToFrom row30312Orientation.signs (fun _ => false) box30312_2_gram5_right = true :=
  Tree.checkToFrom_split_eq box30312_2_gram7_run box30312_2_gram7_left_eq box30312_2_gram7_right_eq box30312_2_gram8_checked box30312_2_gram9_checked

def box30312_2_gram5 : Tree 12 := .split 4 0x21b6b271b195b165 1 6 (-79343791950546) box30312_2_gram6 box30312_2_gram7
private theorem box30312_2_gram5_checked : box30312_2_gram5.checkToFrom row30312Orientation.signs (fun _ => false) box30312_2_gram4_left = true :=
  Tree.checkToFrom_split_eq box30312_2_gram5_run box30312_2_gram5_left_eq box30312_2_gram5_right_eq box30312_2_gram6_checked box30312_2_gram7_checked

private def box30312_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_2_gram4_right.bind (run row30312Orientation.signs 14 0xa2b5b2a5a2b1b2a1ba21b597a1b2b1a2ba62b162b29721b697b5b175))).map Grid.toRows)
private def box30312_2_gram10_run0 : Option (Grid 12) := box30312_2_gram10_run0Rows.map Grid.ofRows
private theorem box30312_2_gram10_run0_eq : (box30312_2_gram4_right.bind (run row30312Orientation.signs 14 0xa2b5b2a5a2b1b2a1ba21b597a1b2b1a2ba62b162b29721b697b5b175)) = box30312_2_gram10_run0 := by decide +kernel

private theorem box30312_2_gram10_run : box30312_2_gram4_right.bind (run row30312Orientation.signs 14 0xa2b5b2a5a2b1b2a1ba21b597a1b2b1a2ba62b162b29721b697b5b175) = box30312_2_gram10_run0 :=
  box30312_2_gram10_run0_eq

def box30312_2_gram10 : Tree 12 := .close 14 0xa2b5b2a5a2b1b2a1ba21b597a1b2b1a2ba62b162b29721b697b5b175
private theorem box30312_2_gram10_checked : box30312_2_gram10.checkToFrom row30312Orientation.signs (fun _ => false) box30312_2_gram4_right = true :=
  Tree.checkToFrom_close_eq box30312_2_gram10_run (by decide +kernel)

def box30312_2_gram4 : Tree 12 := .split 4 0xb276a26565717651 5 11 (-63039195157743) box30312_2_gram5 box30312_2_gram10
private theorem box30312_2_gram4_checked : box30312_2_gram4.checkToFrom row30312Orientation.signs (fun _ => false) box30312_2_gram3_left = true :=
  Tree.checkToFrom_split_eq box30312_2_gram4_run box30312_2_gram4_left_eq box30312_2_gram4_right_eq box30312_2_gram5_checked box30312_2_gram10_checked

private theorem box30312_2_gram11_run : box30312_2_gram3_right.bind (run row30312Orientation.signs 0 0x0) = box30312_2_gram3_right :=
  run_from_zero row30312Orientation.signs 0 box30312_2_gram3_right

private def box30312_2_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_2_gram3_right 0 0 5 6 (78131399532633) false).map Grid.toRows)
private def box30312_2_gram11_left : Option (Grid 12) := box30312_2_gram11_leftRows.map Grid.ofRows
private theorem box30312_2_gram11_left_eq : splitChild? row30312Orientation.signs box30312_2_gram3_right 0 0 5 6 (78131399532633) false = box30312_2_gram11_left := by decide +kernel

private def box30312_2_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_2_gram3_right 0 0 5 6 (78131399532633) true).map Grid.toRows)
private def box30312_2_gram11_right : Option (Grid 12) := box30312_2_gram11_rightRows.map Grid.ofRows
private theorem box30312_2_gram11_right_eq : splitChild? row30312Orientation.signs box30312_2_gram3_right 0 0 5 6 (78131399532633) true = box30312_2_gram11_right := by decide +kernel

private def box30312_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_2_gram11_left.bind (run row30312Orientation.signs 1 0xa265))).map Grid.toRows)
private def box30312_2_gram12_run0 : Option (Grid 12) := box30312_2_gram12_run0Rows.map Grid.ofRows
private theorem box30312_2_gram12_run0_eq : (box30312_2_gram11_left.bind (run row30312Orientation.signs 1 0xa265)) = box30312_2_gram12_run0 := by decide +kernel

private theorem box30312_2_gram12_run : box30312_2_gram11_left.bind (run row30312Orientation.signs 1 0xa265) = box30312_2_gram12_run0 :=
  box30312_2_gram12_run0_eq

private def box30312_2_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_2_gram12_run0 0 0 5 11 (-63039195157743) false).map Grid.toRows)
private def box30312_2_gram12_left : Option (Grid 12) := box30312_2_gram12_leftRows.map Grid.ofRows
private theorem box30312_2_gram12_left_eq : splitChild? row30312Orientation.signs box30312_2_gram12_run0 0 0 5 11 (-63039195157743) false = box30312_2_gram12_left := by decide +kernel

private def box30312_2_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_2_gram12_run0 0 0 5 11 (-63039195157743) true).map Grid.toRows)
private def box30312_2_gram12_right : Option (Grid 12) := box30312_2_gram12_rightRows.map Grid.ofRows
private theorem box30312_2_gram12_right_eq : splitChild? row30312Orientation.signs box30312_2_gram12_run0 0 0 5 11 (-63039195157743) true = box30312_2_gram12_right := by decide +kernel

private def box30312_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_2_gram12_left.bind (run row30312Orientation.signs 2 0xb1a5b195))).map Grid.toRows)
private def box30312_2_gram13_run0 : Option (Grid 12) := box30312_2_gram13_run0Rows.map Grid.ofRows
private theorem box30312_2_gram13_run0_eq : (box30312_2_gram12_left.bind (run row30312Orientation.signs 2 0xb1a5b195)) = box30312_2_gram13_run0 := by decide +kernel

private theorem box30312_2_gram13_run : box30312_2_gram12_left.bind (run row30312Orientation.signs 2 0xb1a5b195) = box30312_2_gram13_run0 :=
  box30312_2_gram13_run0_eq

private def box30312_2_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_2_gram13_run0 0 0 1 6 (-336202752468) false).map Grid.toRows)
private def box30312_2_gram13_left : Option (Grid 12) := box30312_2_gram13_leftRows.map Grid.ofRows
private theorem box30312_2_gram13_left_eq : splitChild? row30312Orientation.signs box30312_2_gram13_run0 0 0 1 6 (-336202752468) false = box30312_2_gram13_left := by decide +kernel

private def box30312_2_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_2_gram13_run0 0 0 1 6 (-336202752468) true).map Grid.toRows)
private def box30312_2_gram13_right : Option (Grid 12) := box30312_2_gram13_rightRows.map Grid.ofRows
private theorem box30312_2_gram13_right_eq : splitChild? row30312Orientation.signs box30312_2_gram13_run0 0 0 1 6 (-336202752468) true = box30312_2_gram13_right := by decide +kernel

private theorem box30312_2_gram14_run : box30312_2_gram13_left.bind (run row30312Orientation.signs 0 0x0) = box30312_2_gram13_left :=
  run_from_zero row30312Orientation.signs 0 box30312_2_gram13_left

private def box30312_2_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_2_gram13_left 0 0 5 6 (47525979777445) false).map Grid.toRows)
private def box30312_2_gram14_left : Option (Grid 12) := box30312_2_gram14_leftRows.map Grid.ofRows
private theorem box30312_2_gram14_left_eq : splitChild? row30312Orientation.signs box30312_2_gram13_left 0 0 5 6 (47525979777445) false = box30312_2_gram14_left := by decide +kernel

private def box30312_2_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_2_gram13_left 0 0 5 6 (47525979777445) true).map Grid.toRows)
private def box30312_2_gram14_right : Option (Grid 12) := box30312_2_gram14_rightRows.map Grid.ofRows
private theorem box30312_2_gram14_right_eq : splitChild? row30312Orientation.signs box30312_2_gram13_left 0 0 5 6 (47525979777445) true = box30312_2_gram14_right := by decide +kernel

private def box30312_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_2_gram14_left.bind (run row30312Orientation.signs 1 0xa652))).map Grid.toRows)
private def box30312_2_gram15_run0 : Option (Grid 12) := box30312_2_gram15_run0Rows.map Grid.ofRows
private theorem box30312_2_gram15_run0_eq : (box30312_2_gram14_left.bind (run row30312Orientation.signs 1 0xa652)) = box30312_2_gram15_run0 := by decide +kernel

private theorem box30312_2_gram15_run : box30312_2_gram14_left.bind (run row30312Orientation.signs 1 0xa652) = box30312_2_gram15_run0 :=
  box30312_2_gram15_run0_eq

def box30312_2_gram15 : Tree 12 := .close 1 0xa652
private theorem box30312_2_gram15_checked : box30312_2_gram15.checkToFrom row30312Orientation.signs (fun _ => false) box30312_2_gram14_left = true :=
  Tree.checkToFrom_close_eq box30312_2_gram15_run (by decide +kernel)

private def box30312_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_2_gram14_right.bind (run row30312Orientation.signs 5 0xb372b2a9ba61a265b165))).map Grid.toRows)
private def box30312_2_gram16_run0 : Option (Grid 12) := box30312_2_gram16_run0Rows.map Grid.ofRows
private theorem box30312_2_gram16_run0_eq : (box30312_2_gram14_right.bind (run row30312Orientation.signs 5 0xb372b2a9ba61a265b165)) = box30312_2_gram16_run0 := by decide +kernel

private theorem box30312_2_gram16_run : box30312_2_gram14_right.bind (run row30312Orientation.signs 5 0xb372b2a9ba61a265b165) = box30312_2_gram16_run0 :=
  box30312_2_gram16_run0_eq

private def box30312_2_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_2_gram16_run0 0 0 5 11 (-86682027774671) false).map Grid.toRows)
private def box30312_2_gram16_left : Option (Grid 12) := box30312_2_gram16_leftRows.map Grid.ofRows
private theorem box30312_2_gram16_left_eq : splitChild? row30312Orientation.signs box30312_2_gram16_run0 0 0 5 11 (-86682027774671) false = box30312_2_gram16_left := by decide +kernel

private def box30312_2_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_2_gram16_run0 0 0 5 11 (-86682027774671) true).map Grid.toRows)
private def box30312_2_gram16_right : Option (Grid 12) := box30312_2_gram16_rightRows.map Grid.ofRows
private theorem box30312_2_gram16_right_eq : splitChild? row30312Orientation.signs box30312_2_gram16_run0 0 0 5 11 (-86682027774671) true = box30312_2_gram16_right := by decide +kernel

private def box30312_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_2_gram16_left.bind (run row30312Orientation.signs 31 0x9184987281728732321082a982a6317672a5a97598a46372a7b176b1a4b13120321086a9b4a931b796b521a57195a975ba61965197b5a1b591b5b195b165))).map Grid.toRows)
private def box30312_2_gram17_run0 : Option (Grid 12) := box30312_2_gram17_run0Rows.map Grid.ofRows
private theorem box30312_2_gram17_run0_eq : (box30312_2_gram16_left.bind (run row30312Orientation.signs 31 0x9184987281728732321082a982a6317672a5a97598a46372a7b176b1a4b13120321086a9b4a931b796b521a57195a975ba61965197b5a1b591b5b195b165)) = box30312_2_gram17_run0 := by decide +kernel

private theorem box30312_2_gram17_run : box30312_2_gram16_left.bind (run row30312Orientation.signs 31 0x9184987281728732321082a982a6317672a5a97598a46372a7b176b1a4b13120321086a9b4a931b796b521a57195a975ba61965197b5a1b591b5b195b165) = box30312_2_gram17_run0 :=
  box30312_2_gram17_run0_eq

def box30312_2_gram17 : Tree 12 := .close 31 0x9184987281728732321082a982a6317672a5a97598a46372a7b176b1a4b13120321086a9b4a931b796b521a57195a975ba61965197b5a1b591b5b195b165
private theorem box30312_2_gram17_checked : box30312_2_gram17.checkToFrom row30312Orientation.signs (fun _ => false) box30312_2_gram16_left = true :=
  Tree.checkToFrom_close_eq box30312_2_gram17_run (by decide +kernel)

private def box30312_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_2_gram16_right.bind (run row30312Orientation.signs 6 0x327082a686a996a197b5b195))).map Grid.toRows)
private def box30312_2_gram18_run0 : Option (Grid 12) := box30312_2_gram18_run0Rows.map Grid.ofRows
private theorem box30312_2_gram18_run0_eq : (box30312_2_gram16_right.bind (run row30312Orientation.signs 6 0x327082a686a996a197b5b195)) = box30312_2_gram18_run0 := by decide +kernel

private theorem box30312_2_gram18_run : box30312_2_gram16_right.bind (run row30312Orientation.signs 6 0x327082a686a996a197b5b195) = box30312_2_gram18_run0 :=
  box30312_2_gram18_run0_eq

private def box30312_2_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_2_gram18_run0 0 0 1 6 (-20088100051988) false).map Grid.toRows)
private def box30312_2_gram18_left : Option (Grid 12) := box30312_2_gram18_leftRows.map Grid.ofRows
private theorem box30312_2_gram18_left_eq : splitChild? row30312Orientation.signs box30312_2_gram18_run0 0 0 1 6 (-20088100051988) false = box30312_2_gram18_left := by decide +kernel

private def box30312_2_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_2_gram18_run0 0 0 1 6 (-20088100051988) true).map Grid.toRows)
private def box30312_2_gram18_right : Option (Grid 12) := box30312_2_gram18_rightRows.map Grid.ofRows
private theorem box30312_2_gram18_right_eq : splitChild? row30312Orientation.signs box30312_2_gram18_run0 0 0 1 6 (-20088100051988) true = box30312_2_gram18_right := by decide +kernel

private def box30312_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_2_gram18_left.bind (run row30312Orientation.signs 9 0xb37293b7b265b2a5ba6164a99175b1657165))).map Grid.toRows)
private def box30312_2_gram19_run0 : Option (Grid 12) := box30312_2_gram19_run0Rows.map Grid.ofRows
private theorem box30312_2_gram19_run0_eq : (box30312_2_gram18_left.bind (run row30312Orientation.signs 9 0xb37293b7b265b2a5ba6164a99175b1657165)) = box30312_2_gram19_run0 := by decide +kernel

private theorem box30312_2_gram19_run : box30312_2_gram18_left.bind (run row30312Orientation.signs 9 0xb37293b7b265b2a5ba6164a99175b1657165) = box30312_2_gram19_run0 :=
  box30312_2_gram19_run0_eq

private def box30312_2_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_2_gram19_run0 0 0 5 6 (62828689655039) false).map Grid.toRows)
private def box30312_2_gram19_left : Option (Grid 12) := box30312_2_gram19_leftRows.map Grid.ofRows
private theorem box30312_2_gram19_left_eq : splitChild? row30312Orientation.signs box30312_2_gram19_run0 0 0 5 6 (62828689655039) false = box30312_2_gram19_left := by decide +kernel

private def box30312_2_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_2_gram19_run0 0 0 5 6 (62828689655039) true).map Grid.toRows)
private def box30312_2_gram19_right : Option (Grid 12) := box30312_2_gram19_rightRows.map Grid.ofRows
private theorem box30312_2_gram19_right_eq : splitChild? row30312Orientation.signs box30312_2_gram19_run0 0 0 5 6 (62828689655039) true = box30312_2_gram19_right := by decide +kernel

private def box30312_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_2_gram19_left.bind (run row30312Orientation.signs 3 0xa2b6b265a265))).map Grid.toRows)
private def box30312_2_gram20_run0 : Option (Grid 12) := box30312_2_gram20_run0Rows.map Grid.ofRows
private theorem box30312_2_gram20_run0_eq : (box30312_2_gram19_left.bind (run row30312Orientation.signs 3 0xa2b6b265a265)) = box30312_2_gram20_run0 := by decide +kernel

private theorem box30312_2_gram20_run : box30312_2_gram19_left.bind (run row30312Orientation.signs 3 0xa2b6b265a265) = box30312_2_gram20_run0 :=
  box30312_2_gram20_run0_eq

def box30312_2_gram20 : Tree 12 := .close 3 0xa2b6b265a265
private theorem box30312_2_gram20_checked : box30312_2_gram20.checkToFrom row30312Orientation.signs (fun _ => false) box30312_2_gram19_left = true :=
  Tree.checkToFrom_close_eq box30312_2_gram20_run (by decide +kernel)

private def box30312_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_2_gram19_right.bind (run row30312Orientation.signs 32 0x964343929382438293726372647142719841321042ba81ba74b9b4a982a943a8a49892b621b6b2a6317672a5a392637276b1b4a1a4914271ba6198413120321096ba81bab8a9a49831b7a2b696b572a5a9759175ba65a765b265a265b165a165716521658194))).map Grid.toRows)
private def box30312_2_gram21_run0 : Option (Grid 12) := box30312_2_gram21_run0Rows.map Grid.ofRows
private theorem box30312_2_gram21_run0_eq : (box30312_2_gram19_right.bind (run row30312Orientation.signs 32 0x964343929382438293726372647142719841321042ba81ba74b9b4a982a943a8a49892b621b6b2a6317672a5a392637276b1b4a1a4914271ba6198413120321096ba81bab8a9a49831b7a2b696b572a5a9759175ba65a765b265a265b165a165716521658194)) = box30312_2_gram21_run0 := by decide +kernel

private def box30312_2_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_2_gram21_run0.bind (run row30312Orientation.signs 19 0x964343929382438293726372647142719841321042ba81ba74b9b4a982a943a8a49892b621b6))).map Grid.toRows)
private def box30312_2_gram21_run32 : Option (Grid 12) := box30312_2_gram21_run32Rows.map Grid.ofRows
private theorem box30312_2_gram21_run32_eq : (box30312_2_gram21_run0.bind (run row30312Orientation.signs 19 0x964343929382438293726372647142719841321042ba81ba74b9b4a982a943a8a49892b621b6)) = box30312_2_gram21_run32 := by decide +kernel

private theorem box30312_2_gram21_run : box30312_2_gram19_right.bind (run row30312Orientation.signs 51 0x964343929382438293726372647142719841321042ba81ba74b9b4a982a943a8a49892b621b6b2a6317672a5a392637276b1b4a1a4914271ba6198413120321096ba81bab8a9a49831b7a2b696b572a5a9759175ba65a765b265a265b165a165716521658194) = box30312_2_gram21_run32 :=
  run_from_eq row30312Orientation.signs 32 19 0x964343929382438293726372647142719841321042ba81ba74b9b4a982a943a8a49892b621b6b2a6317672a5a392637276b1b4a1a4914271ba6198413120321096ba81bab8a9a49831b7a2b696b572a5a9759175ba65a765b265a265b165a165716521658194 box30312_2_gram21_run0_eq (box30312_2_gram21_run32_eq)

def box30312_2_gram21 : Tree 12 := .close 51 0x964343929382438293726372647142719841321042ba81ba74b9b4a982a943a8a49892b621b6b2a6317672a5a392637276b1b4a1a4914271ba6198413120321096ba81bab8a9a49831b7a2b696b572a5a9759175ba65a765b265a265b165a165716521658194
private theorem box30312_2_gram21_checked : box30312_2_gram21.checkToFrom row30312Orientation.signs (fun _ => false) box30312_2_gram19_right = true :=
  Tree.checkToFrom_close_eq box30312_2_gram21_run (by decide +kernel)

def box30312_2_gram19 : Tree 12 := .split 9 0xb37293b7b265b2a5ba6164a99175b1657165 5 6 (62828689655039) box30312_2_gram20 box30312_2_gram21
private theorem box30312_2_gram19_checked : box30312_2_gram19.checkToFrom row30312Orientation.signs (fun _ => false) box30312_2_gram18_left = true :=
  Tree.checkToFrom_split_eq box30312_2_gram19_run box30312_2_gram19_left_eq box30312_2_gram19_right_eq box30312_2_gram20_checked box30312_2_gram21_checked

private def box30312_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_2_gram18_right.bind (run row30312Orientation.signs 32 0x86a18671819498328732321082a68293937231728631321063723172321031723210317681946372321093b7917631766372312096ba81bab8a982a921a672a5a97576b1ba61a761))).map Grid.toRows)
private def box30312_2_gram22_run0 : Option (Grid 12) := box30312_2_gram22_run0Rows.map Grid.ofRows
private theorem box30312_2_gram22_run0_eq : (box30312_2_gram18_right.bind (run row30312Orientation.signs 32 0x86a18671819498328732321082a68293937231728631321063723172321031723210317681946372321093b7917631766372312096ba81bab8a982a921a672a5a97576b1ba61a761)) = box30312_2_gram22_run0 := by decide +kernel

private def box30312_2_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_2_gram22_run0.bind (run row30312Orientation.signs 4 0x86a1867181949832))).map Grid.toRows)
private def box30312_2_gram22_run32 : Option (Grid 12) := box30312_2_gram22_run32Rows.map Grid.ofRows
private theorem box30312_2_gram22_run32_eq : (box30312_2_gram22_run0.bind (run row30312Orientation.signs 4 0x86a1867181949832)) = box30312_2_gram22_run32 := by decide +kernel

private theorem box30312_2_gram22_run : box30312_2_gram18_right.bind (run row30312Orientation.signs 36 0x86a18671819498328732321082a68293937231728631321063723172321031723210317681946372321093b7917631766372312096ba81bab8a982a921a672a5a97576b1ba61a761) = box30312_2_gram22_run32 :=
  run_from_eq row30312Orientation.signs 32 4 0x86a18671819498328732321082a68293937231728631321063723172321031723210317681946372321093b7917631766372312096ba81bab8a982a921a672a5a97576b1ba61a761 box30312_2_gram22_run0_eq (box30312_2_gram22_run32_eq)

def box30312_2_gram22 : Tree 12 := .close 36 0x86a18671819498328732321082a68293937231728631321063723172321031723210317681946372321093b7917631766372312096ba81bab8a982a921a672a5a97576b1ba61a761
private theorem box30312_2_gram22_checked : box30312_2_gram22.checkToFrom row30312Orientation.signs (fun _ => false) box30312_2_gram18_right = true :=
  Tree.checkToFrom_close_eq box30312_2_gram22_run (by decide +kernel)

def box30312_2_gram18 : Tree 12 := .split 6 0x327082a686a996a197b5b195 1 6 (-20088100051988) box30312_2_gram19 box30312_2_gram22
private theorem box30312_2_gram18_checked : box30312_2_gram18.checkToFrom row30312Orientation.signs (fun _ => false) box30312_2_gram16_right = true :=
  Tree.checkToFrom_split_eq box30312_2_gram18_run box30312_2_gram18_left_eq box30312_2_gram18_right_eq box30312_2_gram19_checked box30312_2_gram22_checked

def box30312_2_gram16 : Tree 12 := .split 5 0xb372b2a9ba61a265b165 5 11 (-86682027774671) box30312_2_gram17 box30312_2_gram18
private theorem box30312_2_gram16_checked : box30312_2_gram16.checkToFrom row30312Orientation.signs (fun _ => false) box30312_2_gram14_right = true :=
  Tree.checkToFrom_split_eq box30312_2_gram16_run box30312_2_gram16_left_eq box30312_2_gram16_right_eq box30312_2_gram17_checked box30312_2_gram18_checked

def box30312_2_gram14 : Tree 12 := .split 0 0x0 5 6 (47525979777445) box30312_2_gram15 box30312_2_gram16
private theorem box30312_2_gram14_checked : box30312_2_gram14.checkToFrom row30312Orientation.signs (fun _ => false) box30312_2_gram13_left = true :=
  Tree.checkToFrom_split_eq box30312_2_gram14_run box30312_2_gram14_left_eq box30312_2_gram14_right_eq box30312_2_gram15_checked box30312_2_gram16_checked

private def box30312_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_2_gram13_right.bind (run row30312Orientation.signs 7 0x327070323270702121a672a5a761))).map Grid.toRows)
private def box30312_2_gram23_run0 : Option (Grid 12) := box30312_2_gram23_run0Rows.map Grid.ofRows
private theorem box30312_2_gram23_run0_eq : (box30312_2_gram13_right.bind (run row30312Orientation.signs 7 0x327070323270702121a672a5a761)) = box30312_2_gram23_run0 := by decide +kernel

private theorem box30312_2_gram23_run : box30312_2_gram13_right.bind (run row30312Orientation.signs 7 0x327070323270702121a672a5a761) = box30312_2_gram23_run0 :=
  box30312_2_gram23_run0_eq

private def box30312_2_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_2_gram23_run0 0 0 5 11 (-86682027774671) false).map Grid.toRows)
private def box30312_2_gram23_left : Option (Grid 12) := box30312_2_gram23_leftRows.map Grid.ofRows
private theorem box30312_2_gram23_left_eq : splitChild? row30312Orientation.signs box30312_2_gram23_run0 0 0 5 11 (-86682027774671) false = box30312_2_gram23_left := by decide +kernel

private def box30312_2_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_2_gram23_run0 0 0 5 11 (-86682027774671) true).map Grid.toRows)
private def box30312_2_gram23_right : Option (Grid 12) := box30312_2_gram23_rightRows.map Grid.ofRows
private theorem box30312_2_gram23_right_eq : splitChild? row30312Orientation.signs box30312_2_gram23_run0 0 0 5 11 (-86682027774671) true = box30312_2_gram23_right := by decide +kernel

private def box30312_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_2_gram23_left.bind (run row30312Orientation.signs 26 0x43a8a384a39243929372a4b14251321042ba54b9b4a9b27631767195a975637276b154914271ba61312093b797b591b5b1a5b195))).map Grid.toRows)
private def box30312_2_gram24_run0 : Option (Grid 12) := box30312_2_gram24_run0Rows.map Grid.ofRows
private theorem box30312_2_gram24_run0_eq : (box30312_2_gram23_left.bind (run row30312Orientation.signs 26 0x43a8a384a39243929372a4b14251321042ba54b9b4a9b27631767195a975637276b154914271ba61312093b797b591b5b1a5b195)) = box30312_2_gram24_run0 := by decide +kernel

private theorem box30312_2_gram24_run : box30312_2_gram23_left.bind (run row30312Orientation.signs 26 0x43a8a384a39243929372a4b14251321042ba54b9b4a9b27631767195a975637276b154914271ba61312093b797b591b5b1a5b195) = box30312_2_gram24_run0 :=
  box30312_2_gram24_run0_eq

def box30312_2_gram24 : Tree 12 := .close 26 0x43a8a384a39243929372a4b14251321042ba54b9b4a9b27631767195a975637276b154914271ba61312093b797b591b5b1a5b195
private theorem box30312_2_gram24_checked : box30312_2_gram24.checkToFrom row30312Orientation.signs (fun _ => false) box30312_2_gram23_left = true :=
  Tree.checkToFrom_close_eq box30312_2_gram24_run (by decide +kernel)

private def box30312_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_2_gram23_right.bind (run row30312Orientation.signs 4 0xb2a576b1ba6197b5))).map Grid.toRows)
private def box30312_2_gram25_run0 : Option (Grid 12) := box30312_2_gram25_run0Rows.map Grid.ofRows
private theorem box30312_2_gram25_run0_eq : (box30312_2_gram23_right.bind (run row30312Orientation.signs 4 0xb2a576b1ba6197b5)) = box30312_2_gram25_run0 := by decide +kernel

private theorem box30312_2_gram25_run : box30312_2_gram23_right.bind (run row30312Orientation.signs 4 0xb2a576b1ba6197b5) = box30312_2_gram25_run0 :=
  box30312_2_gram25_run0_eq

private def box30312_2_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_2_gram25_run0 0 0 5 6 (56123155192682) false).map Grid.toRows)
private def box30312_2_gram25_left : Option (Grid 12) := box30312_2_gram25_leftRows.map Grid.ofRows
private theorem box30312_2_gram25_left_eq : splitChild? row30312Orientation.signs box30312_2_gram25_run0 0 0 5 6 (56123155192682) false = box30312_2_gram25_left := by decide +kernel

private def box30312_2_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_2_gram25_run0 0 0 5 6 (56123155192682) true).map Grid.toRows)
private def box30312_2_gram25_right : Option (Grid 12) := box30312_2_gram25_rightRows.map Grid.ofRows
private theorem box30312_2_gram25_right_eq : splitChild? row30312Orientation.signs box30312_2_gram25_run0 0 0 5 6 (56123155192682) true = box30312_2_gram25_right := by decide +kernel

private def box30312_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_2_gram25_left.bind (run row30312Orientation.signs 1 0xa265))).map Grid.toRows)
private def box30312_2_gram26_run0 : Option (Grid 12) := box30312_2_gram26_run0Rows.map Grid.ofRows
private theorem box30312_2_gram26_run0_eq : (box30312_2_gram25_left.bind (run row30312Orientation.signs 1 0xa265)) = box30312_2_gram26_run0 := by decide +kernel

private theorem box30312_2_gram26_run : box30312_2_gram25_left.bind (run row30312Orientation.signs 1 0xa265) = box30312_2_gram26_run0 :=
  box30312_2_gram26_run0_eq

def box30312_2_gram26 : Tree 12 := .close 1 0xa265
private theorem box30312_2_gram26_checked : box30312_2_gram26.checkToFrom row30312Orientation.signs (fun _ => false) box30312_2_gram25_left = true :=
  Tree.checkToFrom_close_eq box30312_2_gram26_run (by decide +kernel)

private def box30312_2_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_2_gram25_right.bind (run row30312Orientation.signs 32 0xba81b871ba61b861873161a831a881a6b195719581949184a3929832867182a6819493729832873286313120321082a682939372637231728631312032103172637131203210317231203210637231723120321092b6317681946372321096ba81bab8a982a9b2a6317672a591a5a9756372ba61a761312096b576b59675b265a265b165a16521656152))).map Grid.toRows)
private def box30312_2_gram27_run0 : Option (Grid 12) := box30312_2_gram27_run0Rows.map Grid.ofRows
private theorem box30312_2_gram27_run0_eq : (box30312_2_gram25_right.bind (run row30312Orientation.signs 32 0xba81b871ba61b861873161a831a881a6b195719581949184a3929832867182a6819493729832873286313120321082a682939372637231728631312032103172637131203210317231203210637231723120321092b6317681946372321096ba81bab8a982a9b2a6317672a591a5a9756372ba61a761312096b576b59675b265a265b165a16521656152)) = box30312_2_gram27_run0 := by decide +kernel

private def box30312_2_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_2_gram27_run0.bind (run row30312Orientation.signs 32 0xba81b871ba61b861873161a831a881a6b195719581949184a3929832867182a6819493729832873286313120321082a68293937263723172863131203210317263713120321031723120))).map Grid.toRows)
private def box30312_2_gram27_run32 : Option (Grid 12) := box30312_2_gram27_run32Rows.map Grid.ofRows
private theorem box30312_2_gram27_run32_eq : (box30312_2_gram27_run0.bind (run row30312Orientation.signs 32 0xba81b871ba61b861873161a831a881a6b195719581949184a3929832867182a6819493729832873286313120321082a68293937263723172863131203210317263713120321031723120)) = box30312_2_gram27_run32 := by decide +kernel

private def box30312_2_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_2_gram27_run32.bind (run row30312Orientation.signs 5 0xba81b871ba61b8618731))).map Grid.toRows)
private def box30312_2_gram27_run64 : Option (Grid 12) := box30312_2_gram27_run64Rows.map Grid.ofRows
private theorem box30312_2_gram27_run64_eq : (box30312_2_gram27_run32.bind (run row30312Orientation.signs 5 0xba81b871ba61b8618731)) = box30312_2_gram27_run64 := by decide +kernel

private theorem box30312_2_gram27_run : box30312_2_gram25_right.bind (run row30312Orientation.signs 69 0xba81b871ba61b861873161a831a881a6b195719581949184a3929832867182a6819493729832873286313120321082a682939372637231728631312032103172637131203210317231203210637231723120321092b6317681946372321096ba81bab8a982a9b2a6317672a591a5a9756372ba61a761312096b576b59675b265a265b165a16521656152) = box30312_2_gram27_run64 :=
  run_from_eq row30312Orientation.signs 32 37 0xba81b871ba61b861873161a831a881a6b195719581949184a3929832867182a6819493729832873286313120321082a682939372637231728631312032103172637131203210317231203210637231723120321092b6317681946372321096ba81bab8a982a9b2a6317672a591a5a9756372ba61a761312096b576b59675b265a265b165a16521656152 box30312_2_gram27_run0_eq (run_from_eq row30312Orientation.signs 32 5 0xba81b871ba61b861873161a831a881a6b195719581949184a3929832867182a6819493729832873286313120321082a68293937263723172863131203210317263713120321031723120 box30312_2_gram27_run32_eq (box30312_2_gram27_run64_eq))

def box30312_2_gram27 : Tree 12 := .close 69 0xba81b871ba61b861873161a831a881a6b195719581949184a3929832867182a6819493729832873286313120321082a682939372637231728631312032103172637131203210317231203210637231723120321092b6317681946372321096ba81bab8a982a9b2a6317672a591a5a9756372ba61a761312096b576b59675b265a265b165a16521656152
private theorem box30312_2_gram27_checked : box30312_2_gram27.checkToFrom row30312Orientation.signs (fun _ => false) box30312_2_gram25_right = true :=
  Tree.checkToFrom_close_eq box30312_2_gram27_run (by decide +kernel)

def box30312_2_gram25 : Tree 12 := .split 4 0xb2a576b1ba6197b5 5 6 (56123155192682) box30312_2_gram26 box30312_2_gram27
private theorem box30312_2_gram25_checked : box30312_2_gram25.checkToFrom row30312Orientation.signs (fun _ => false) box30312_2_gram23_right = true :=
  Tree.checkToFrom_split_eq box30312_2_gram25_run box30312_2_gram25_left_eq box30312_2_gram25_right_eq box30312_2_gram26_checked box30312_2_gram27_checked

def box30312_2_gram23 : Tree 12 := .split 7 0x327070323270702121a672a5a761 5 11 (-86682027774671) box30312_2_gram24 box30312_2_gram25
private theorem box30312_2_gram23_checked : box30312_2_gram23.checkToFrom row30312Orientation.signs (fun _ => false) box30312_2_gram13_right = true :=
  Tree.checkToFrom_split_eq box30312_2_gram23_run box30312_2_gram23_left_eq box30312_2_gram23_right_eq box30312_2_gram24_checked box30312_2_gram25_checked

def box30312_2_gram13 : Tree 12 := .split 2 0xb1a5b195 1 6 (-336202752468) box30312_2_gram14 box30312_2_gram23
private theorem box30312_2_gram13_checked : box30312_2_gram13.checkToFrom row30312Orientation.signs (fun _ => false) box30312_2_gram12_left = true :=
  Tree.checkToFrom_split_eq box30312_2_gram13_run box30312_2_gram13_left_eq box30312_2_gram13_right_eq box30312_2_gram14_checked box30312_2_gram23_checked

private def box30312_2_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_2_gram12_right.bind (run row30312Orientation.signs 19 0xa2b5a26565b2ba6265b7b597b297b27697b576b572a576b1b597a7b597b5b1a5b195b59797b5))).map Grid.toRows)
private def box30312_2_gram28_run0 : Option (Grid 12) := box30312_2_gram28_run0Rows.map Grid.ofRows
private theorem box30312_2_gram28_run0_eq : (box30312_2_gram12_right.bind (run row30312Orientation.signs 19 0xa2b5a26565b2ba6265b7b597b297b27697b576b572a576b1b597a7b597b5b1a5b195b59797b5)) = box30312_2_gram28_run0 := by decide +kernel

private theorem box30312_2_gram28_run : box30312_2_gram12_right.bind (run row30312Orientation.signs 19 0xa2b5a26565b2ba6265b7b597b297b27697b576b572a576b1b597a7b597b5b1a5b195b59797b5) = box30312_2_gram28_run0 :=
  box30312_2_gram28_run0_eq

def box30312_2_gram28 : Tree 12 := .close 19 0xa2b5a26565b2ba6265b7b597b297b27697b576b572a576b1b597a7b597b5b1a5b195b59797b5
private theorem box30312_2_gram28_checked : box30312_2_gram28.checkToFrom row30312Orientation.signs (fun _ => false) box30312_2_gram12_right = true :=
  Tree.checkToFrom_close_eq box30312_2_gram28_run (by decide +kernel)

def box30312_2_gram12 : Tree 12 := .split 1 0xa265 5 11 (-63039195157743) box30312_2_gram13 box30312_2_gram28
private theorem box30312_2_gram12_checked : box30312_2_gram12.checkToFrom row30312Orientation.signs (fun _ => false) box30312_2_gram11_left = true :=
  Tree.checkToFrom_split_eq box30312_2_gram12_run box30312_2_gram12_left_eq box30312_2_gram12_right_eq box30312_2_gram13_checked box30312_2_gram28_checked

private def box30312_2_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_2_gram11_right.bind (run row30312Orientation.signs 3 0xb27661757651))).map Grid.toRows)
private def box30312_2_gram29_run0 : Option (Grid 12) := box30312_2_gram29_run0Rows.map Grid.ofRows
private theorem box30312_2_gram29_run0_eq : (box30312_2_gram11_right.bind (run row30312Orientation.signs 3 0xb27661757651)) = box30312_2_gram29_run0 := by decide +kernel

private theorem box30312_2_gram29_run : box30312_2_gram11_right.bind (run row30312Orientation.signs 3 0xb27661757651) = box30312_2_gram29_run0 :=
  box30312_2_gram29_run0_eq

private def box30312_2_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_2_gram29_run0 0 0 5 11 (-63039195157743) false).map Grid.toRows)
private def box30312_2_gram29_left : Option (Grid 12) := box30312_2_gram29_leftRows.map Grid.ofRows
private theorem box30312_2_gram29_left_eq : splitChild? row30312Orientation.signs box30312_2_gram29_run0 0 0 5 11 (-63039195157743) false = box30312_2_gram29_left := by decide +kernel

private def box30312_2_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_2_gram29_run0 0 0 5 11 (-63039195157743) true).map Grid.toRows)
private def box30312_2_gram29_right : Option (Grid 12) := box30312_2_gram29_rightRows.map Grid.ofRows
private theorem box30312_2_gram29_right_eq : splitChild? row30312Orientation.signs box30312_2_gram29_run0 0 0 5 11 (-63039195157743) true = box30312_2_gram29_right := by decide +kernel

private def box30312_2_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_2_gram29_left.bind (run row30312Orientation.signs 2 0xb1a5b195))).map Grid.toRows)
private def box30312_2_gram30_run0 : Option (Grid 12) := box30312_2_gram30_run0Rows.map Grid.ofRows
private theorem box30312_2_gram30_run0_eq : (box30312_2_gram29_left.bind (run row30312Orientation.signs 2 0xb1a5b195)) = box30312_2_gram30_run0 := by decide +kernel

private theorem box30312_2_gram30_run : box30312_2_gram29_left.bind (run row30312Orientation.signs 2 0xb1a5b195) = box30312_2_gram30_run0 :=
  box30312_2_gram30_run0_eq

private def box30312_2_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_2_gram30_run0 0 0 1 6 (5120751047712) false).map Grid.toRows)
private def box30312_2_gram30_left : Option (Grid 12) := box30312_2_gram30_leftRows.map Grid.ofRows
private theorem box30312_2_gram30_left_eq : splitChild? row30312Orientation.signs box30312_2_gram30_run0 0 0 1 6 (5120751047712) false = box30312_2_gram30_left := by decide +kernel

private def box30312_2_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_2_gram30_run0 0 0 1 6 (5120751047712) true).map Grid.toRows)
private def box30312_2_gram30_right : Option (Grid 12) := box30312_2_gram30_rightRows.map Grid.ofRows
private theorem box30312_2_gram30_right_eq : splitChild? row30312Orientation.signs box30312_2_gram30_run0 0 0 1 6 (5120751047712) true = box30312_2_gram30_right := by decide +kernel

private def box30312_2_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_2_gram30_left.bind (run row30312Orientation.signs 32 0x429342834392438282a6427642938273749293729342743242718761863164313120321042ba81bab8a9b4a943a8a498b2763176217698a481947492a39243929372637276b1a4914271936197513120321096ba42bab2a9b1a93176217672a54295a975a265b1659372637276b1a491549165714271ba61a761745131203210b4a964a9b1a9a49893b7b2763176217672a5a9759175a265b165716598a474929672b372637276b1a491549165714271ba61a7619751425132703120217672a59175a265b1657165706260526571a76150617651))).map Grid.toRows)
private def box30312_2_gram31_run0 : Option (Grid 12) := box30312_2_gram31_run0Rows.map Grid.ofRows
private theorem box30312_2_gram31_run0_eq : (box30312_2_gram30_left.bind (run row30312Orientation.signs 32 0x429342834392438282a6427642938273749293729342743242718761863164313120321042ba81bab8a9b4a943a8a498b2763176217698a481947492a39243929372637276b1a4914271936197513120321096ba42bab2a9b1a93176217672a54295a975a265b1659372637276b1a491549165714271ba61a761745131203210b4a964a9b1a9a49893b7b2763176217672a5a9759175a265b165716598a474929672b372637276b1a491549165714271ba61a7619751425132703120217672a59175a265b1657165706260526571a76150617651)) = box30312_2_gram31_run0 := by decide +kernel

private def box30312_2_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_2_gram31_run0.bind (run row30312Orientation.signs 32 0x429342834392438282a6427642938273749293729342743242718761863164313120321042ba81bab8a9b4a943a8a498b2763176217698a481947492a39243929372637276b1a4914271936197513120321096ba42bab2a9b1a93176217672a54295a975a265b1659372637276b1a491549165714271ba61a761745131203210b4a964a9b1a9a49893b7b2763176217672a5a975))).map Grid.toRows)
private def box30312_2_gram31_run32 : Option (Grid 12) := box30312_2_gram31_run32Rows.map Grid.ofRows
private theorem box30312_2_gram31_run32_eq : (box30312_2_gram31_run0.bind (run row30312Orientation.signs 32 0x429342834392438282a6427642938273749293729342743242718761863164313120321042ba81bab8a9b4a943a8a498b2763176217698a481947492a39243929372637276b1a4914271936197513120321096ba42bab2a9b1a93176217672a54295a975a265b1659372637276b1a491549165714271ba61a761745131203210b4a964a9b1a9a49893b7b2763176217672a5a975)) = box30312_2_gram31_run32 := by decide +kernel

private def box30312_2_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_2_gram31_run32.bind (run row30312Orientation.signs 32 0x429342834392438282a6427642938273749293729342743242718761863164313120321042ba81bab8a9b4a943a8a498b2763176217698a481947492a39243929372637276b1a4914271936197513120321096ba))).map Grid.toRows)
private def box30312_2_gram31_run64 : Option (Grid 12) := box30312_2_gram31_run64Rows.map Grid.ofRows
private theorem box30312_2_gram31_run64_eq : (box30312_2_gram31_run32.bind (run row30312Orientation.signs 32 0x429342834392438282a6427642938273749293729342743242718761863164313120321042ba81bab8a9b4a943a8a498b2763176217698a481947492a39243929372637276b1a4914271936197513120321096ba)) = box30312_2_gram31_run64 := by decide +kernel

private def box30312_2_gram31_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_2_gram31_run64.bind (run row30312Orientation.signs 10 0x429342834392438282a642764293827374929372))).map Grid.toRows)
private def box30312_2_gram31_run96 : Option (Grid 12) := box30312_2_gram31_run96Rows.map Grid.ofRows
private theorem box30312_2_gram31_run96_eq : (box30312_2_gram31_run64.bind (run row30312Orientation.signs 10 0x429342834392438282a642764293827374929372)) = box30312_2_gram31_run96 := by decide +kernel

private theorem box30312_2_gram31_run : box30312_2_gram30_left.bind (run row30312Orientation.signs 106 0x429342834392438282a6427642938273749293729342743242718761863164313120321042ba81bab8a9b4a943a8a498b2763176217698a481947492a39243929372637276b1a4914271936197513120321096ba42bab2a9b1a93176217672a54295a975a265b1659372637276b1a491549165714271ba61a761745131203210b4a964a9b1a9a49893b7b2763176217672a5a9759175a265b165716598a474929672b372637276b1a491549165714271ba61a7619751425132703120217672a59175a265b1657165706260526571a76150617651) = box30312_2_gram31_run96 :=
  run_from_eq row30312Orientation.signs 32 74 0x429342834392438282a6427642938273749293729342743242718761863164313120321042ba81bab8a9b4a943a8a498b2763176217698a481947492a39243929372637276b1a4914271936197513120321096ba42bab2a9b1a93176217672a54295a975a265b1659372637276b1a491549165714271ba61a761745131203210b4a964a9b1a9a49893b7b2763176217672a5a9759175a265b165716598a474929672b372637276b1a491549165714271ba61a7619751425132703120217672a59175a265b1657165706260526571a76150617651 box30312_2_gram31_run0_eq (run_from_eq row30312Orientation.signs 32 42 0x429342834392438282a6427642938273749293729342743242718761863164313120321042ba81bab8a9b4a943a8a498b2763176217698a481947492a39243929372637276b1a4914271936197513120321096ba42bab2a9b1a93176217672a54295a975a265b1659372637276b1a491549165714271ba61a761745131203210b4a964a9b1a9a49893b7b2763176217672a5a975 box30312_2_gram31_run32_eq (run_from_eq row30312Orientation.signs 32 10 0x429342834392438282a6427642938273749293729342743242718761863164313120321042ba81bab8a9b4a943a8a498b2763176217698a481947492a39243929372637276b1a4914271936197513120321096ba box30312_2_gram31_run64_eq (box30312_2_gram31_run96_eq)))

def box30312_2_gram31 : Tree 12 := .close 106 0x429342834392438282a6427642938273749293729342743242718761863164313120321042ba81bab8a9b4a943a8a498b2763176217698a481947492a39243929372637276b1a4914271936197513120321096ba42bab2a9b1a93176217672a54295a975a265b1659372637276b1a491549165714271ba61a761745131203210b4a964a9b1a9a49893b7b2763176217672a5a9759175a265b165716598a474929672b372637276b1a491549165714271ba61a7619751425132703120217672a59175a265b1657165706260526571a76150617651
private theorem box30312_2_gram31_checked : box30312_2_gram31.checkToFrom row30312Orientation.signs (fun _ => false) box30312_2_gram30_left = true :=
  Tree.checkToFrom_close_eq box30312_2_gram31_run (by decide +kernel)

private def box30312_2_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_2_gram30_right.bind (run row30312Orientation.signs 20 0x32707032ba613270b1a97032ba613270b1a9ba617021b1a921a672a591a5a295a9756571ba61a761))).map Grid.toRows)
private def box30312_2_gram32_run0 : Option (Grid 12) := box30312_2_gram32_run0Rows.map Grid.ofRows
private theorem box30312_2_gram32_run0_eq : (box30312_2_gram30_right.bind (run row30312Orientation.signs 20 0x32707032ba613270b1a97032ba613270b1a9ba617021b1a921a672a591a5a295a9756571ba61a761)) = box30312_2_gram32_run0 := by decide +kernel

private theorem box30312_2_gram32_run : box30312_2_gram30_right.bind (run row30312Orientation.signs 20 0x32707032ba613270b1a97032ba613270b1a9ba617021b1a921a672a591a5a295a9756571ba61a761) = box30312_2_gram32_run0 :=
  box30312_2_gram32_run0_eq

private def box30312_2_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_2_gram32_run0 0 0 5 6 (106522489018232) false).map Grid.toRows)
private def box30312_2_gram32_left : Option (Grid 12) := box30312_2_gram32_leftRows.map Grid.ofRows
private theorem box30312_2_gram32_left_eq : splitChild? row30312Orientation.signs box30312_2_gram32_run0 0 0 5 6 (106522489018232) false = box30312_2_gram32_left := by decide +kernel

private def box30312_2_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_2_gram32_run0 0 0 5 6 (106522489018232) true).map Grid.toRows)
private def box30312_2_gram32_right : Option (Grid 12) := box30312_2_gram32_rightRows.map Grid.ofRows
private theorem box30312_2_gram32_right_eq : splitChild? row30312Orientation.signs box30312_2_gram32_run0 0 0 5 6 (106522489018232) true = box30312_2_gram32_right := by decide +kernel

private def box30312_2_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_2_gram32_left.bind (run row30312Orientation.signs 32 0xba81ba61b861b831863131203210b8a9b1a931a881a681949184a392b3729832ba61936186313120321096ba81bab1a982a6b27693726372317276b1ba6186313120321081bab8a9b1a96372317276b1ba6131203210b1a993b7317672a5a9758194b372637276b1ba61a7613120b1a972a59175a265b165716521656152))).map Grid.toRows)
private def box30312_2_gram33_run0 : Option (Grid 12) := box30312_2_gram33_run0Rows.map Grid.ofRows
private theorem box30312_2_gram33_run0_eq : (box30312_2_gram32_left.bind (run row30312Orientation.signs 32 0xba81ba61b861b831863131203210b8a9b1a931a881a681949184a392b3729832ba61936186313120321096ba81bab1a982a6b27693726372317276b1ba6186313120321081bab8a9b1a96372317276b1ba6131203210b1a993b7317672a5a9758194b372637276b1ba61a7613120b1a972a59175a265b165716521656152)) = box30312_2_gram33_run0 := by decide +kernel

private def box30312_2_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_2_gram33_run0.bind (run row30312Orientation.signs 31 0xba81ba61b861b831863131203210b8a9b1a931a881a681949184a392b3729832ba61936186313120321096ba81bab1a982a6b27693726372317276b1ba61))).map Grid.toRows)
private def box30312_2_gram33_run32 : Option (Grid 12) := box30312_2_gram33_run32Rows.map Grid.ofRows
private theorem box30312_2_gram33_run32_eq : (box30312_2_gram33_run0.bind (run row30312Orientation.signs 31 0xba81ba61b861b831863131203210b8a9b1a931a881a681949184a392b3729832ba61936186313120321096ba81bab1a982a6b27693726372317276b1ba61)) = box30312_2_gram33_run32 := by decide +kernel

private theorem box30312_2_gram33_run : box30312_2_gram32_left.bind (run row30312Orientation.signs 63 0xba81ba61b861b831863131203210b8a9b1a931a881a681949184a392b3729832ba61936186313120321096ba81bab1a982a6b27693726372317276b1ba6186313120321081bab8a9b1a96372317276b1ba6131203210b1a993b7317672a5a9758194b372637276b1ba61a7613120b1a972a59175a265b165716521656152) = box30312_2_gram33_run32 :=
  run_from_eq row30312Orientation.signs 32 31 0xba81ba61b861b831863131203210b8a9b1a931a881a681949184a392b3729832ba61936186313120321096ba81bab1a982a6b27693726372317276b1ba6186313120321081bab8a9b1a96372317276b1ba6131203210b1a993b7317672a5a9758194b372637276b1ba61a7613120b1a972a59175a265b165716521656152 box30312_2_gram33_run0_eq (box30312_2_gram33_run32_eq)

def box30312_2_gram33 : Tree 12 := .close 63 0xba81ba61b861b831863131203210b8a9b1a931a881a681949184a392b3729832ba61936186313120321096ba81bab1a982a6b27693726372317276b1ba6186313120321081bab8a9b1a96372317276b1ba6131203210b1a993b7317672a5a9758194b372637276b1ba61a7613120b1a972a59175a265b165716521656152
private theorem box30312_2_gram33_checked : box30312_2_gram33.checkToFrom row30312Orientation.signs (fun _ => false) box30312_2_gram32_left = true :=
  Tree.checkToFrom_close_eq box30312_2_gram33_run (by decide +kernel)

private def box30312_2_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_2_gram32_right.bind (run row30312Orientation.signs 10 0x765272617651217672a56175a265716561527651))).map Grid.toRows)
private def box30312_2_gram34_run0 : Option (Grid 12) := box30312_2_gram34_run0Rows.map Grid.ofRows
private theorem box30312_2_gram34_run0_eq : (box30312_2_gram32_right.bind (run row30312Orientation.signs 10 0x765272617651217672a56175a265716561527651)) = box30312_2_gram34_run0 := by decide +kernel

private theorem box30312_2_gram34_run : box30312_2_gram32_right.bind (run row30312Orientation.signs 10 0x765272617651217672a56175a265716561527651) = box30312_2_gram34_run0 :=
  box30312_2_gram34_run0_eq

def box30312_2_gram34 : Tree 12 := .close 10 0x765272617651217672a56175a265716561527651
private theorem box30312_2_gram34_checked : box30312_2_gram34.checkToFrom row30312Orientation.signs (fun _ => false) box30312_2_gram32_right = true :=
  Tree.checkToFrom_close_eq box30312_2_gram34_run (by decide +kernel)

def box30312_2_gram32 : Tree 12 := .split 20 0x32707032ba613270b1a97032ba613270b1a9ba617021b1a921a672a591a5a295a9756571ba61a761 5 6 (106522489018232) box30312_2_gram33 box30312_2_gram34
private theorem box30312_2_gram32_checked : box30312_2_gram32.checkToFrom row30312Orientation.signs (fun _ => false) box30312_2_gram30_right = true :=
  Tree.checkToFrom_split_eq box30312_2_gram32_run box30312_2_gram32_left_eq box30312_2_gram32_right_eq box30312_2_gram33_checked box30312_2_gram34_checked

def box30312_2_gram30 : Tree 12 := .split 2 0xb1a5b195 1 6 (5120751047712) box30312_2_gram31 box30312_2_gram32
private theorem box30312_2_gram30_checked : box30312_2_gram30.checkToFrom row30312Orientation.signs (fun _ => false) box30312_2_gram29_left = true :=
  Tree.checkToFrom_split_eq box30312_2_gram30_run box30312_2_gram30_left_eq box30312_2_gram30_right_eq box30312_2_gram31_checked box30312_2_gram32_checked

private def box30312_2_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_2_gram29_right.bind (run row30312Orientation.signs 32 0x7432427132713120321072b943a8b27692b572b571b521b5219576b2a4927492a3929372b172317242713120321092b7b597b297a2b621a6b276317697b5a2b572b5a975a275617576b265b2749263724271ba6142513270312076b974b954b9b4a9b597b297b276a7b597b596b572b5b1a5a295a975217565b2967276b1b597b297a7b597b572a5b1a5ba6193b7b597a7b597b5b1a5b59797b5b175))).map Grid.toRows)
private def box30312_2_gram35_run0 : Option (Grid 12) := box30312_2_gram35_run0Rows.map Grid.ofRows
private theorem box30312_2_gram35_run0_eq : (box30312_2_gram29_right.bind (run row30312Orientation.signs 32 0x7432427132713120321072b943a8b27692b572b571b521b5219576b2a4927492a3929372b172317242713120321092b7b597b297a2b621a6b276317697b5a2b572b5a975a275617576b265b2749263724271ba6142513270312076b974b954b9b4a9b597b297b276a7b597b596b572b5b1a5a295a975217565b2967276b1b597b297a7b597b572a5b1a5ba6193b7b597a7b597b5b1a5b59797b5b175)) = box30312_2_gram35_run0 := by decide +kernel

private def box30312_2_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_2_gram35_run0.bind (run row30312Orientation.signs 32 0x7432427132713120321072b943a8b27692b572b571b521b5219576b2a4927492a3929372b172317242713120321092b7b597b297a2b621a6b276317697b5a2b572b5a975a275617576b265b2749263724271ba6142513270312076b9))).map Grid.toRows)
private def box30312_2_gram35_run32 : Option (Grid 12) := box30312_2_gram35_run32Rows.map Grid.ofRows
private theorem box30312_2_gram35_run32_eq : (box30312_2_gram35_run0.bind (run row30312Orientation.signs 32 0x7432427132713120321072b943a8b27692b572b571b521b5219576b2a4927492a3929372b172317242713120321092b7b597b297a2b621a6b276317697b5a2b572b5a975a275617576b265b2749263724271ba6142513270312076b9)) = box30312_2_gram35_run32 := by decide +kernel

private def box30312_2_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_2_gram35_run32.bind (run row30312Orientation.signs 14 0x7432427132713120321072b943a8b27692b572b571b521b5219576b2))).map Grid.toRows)
private def box30312_2_gram35_run64 : Option (Grid 12) := box30312_2_gram35_run64Rows.map Grid.ofRows
private theorem box30312_2_gram35_run64_eq : (box30312_2_gram35_run32.bind (run row30312Orientation.signs 14 0x7432427132713120321072b943a8b27692b572b571b521b5219576b2)) = box30312_2_gram35_run64 := by decide +kernel

private theorem box30312_2_gram35_run : box30312_2_gram29_right.bind (run row30312Orientation.signs 78 0x7432427132713120321072b943a8b27692b572b571b521b5219576b2a4927492a3929372b172317242713120321092b7b597b297a2b621a6b276317697b5a2b572b5a975a275617576b265b2749263724271ba6142513270312076b974b954b9b4a9b597b297b276a7b597b596b572b5b1a5a295a975217565b2967276b1b597b297a7b597b572a5b1a5ba6193b7b597a7b597b5b1a5b59797b5b175) = box30312_2_gram35_run64 :=
  run_from_eq row30312Orientation.signs 32 46 0x7432427132713120321072b943a8b27692b572b571b521b5219576b2a4927492a3929372b172317242713120321092b7b597b297a2b621a6b276317697b5a2b572b5a975a275617576b265b2749263724271ba6142513270312076b974b954b9b4a9b597b297b276a7b597b596b572b5b1a5a295a975217565b2967276b1b597b297a7b597b572a5b1a5ba6193b7b597a7b597b5b1a5b59797b5b175 box30312_2_gram35_run0_eq (run_from_eq row30312Orientation.signs 32 14 0x7432427132713120321072b943a8b27692b572b571b521b5219576b2a4927492a3929372b172317242713120321092b7b597b297a2b621a6b276317697b5a2b572b5a975a275617576b265b2749263724271ba6142513270312076b9 box30312_2_gram35_run32_eq (box30312_2_gram35_run64_eq))

def box30312_2_gram35 : Tree 12 := .close 78 0x7432427132713120321072b943a8b27692b572b571b521b5219576b2a4927492a3929372b172317242713120321092b7b597b297a2b621a6b276317697b5a2b572b5a975a275617576b265b2749263724271ba6142513270312076b974b954b9b4a9b597b297b276a7b597b596b572b5b1a5a295a975217565b2967276b1b597b297a7b597b572a5b1a5ba6193b7b597a7b597b5b1a5b59797b5b175
private theorem box30312_2_gram35_checked : box30312_2_gram35.checkToFrom row30312Orientation.signs (fun _ => false) box30312_2_gram29_right = true :=
  Tree.checkToFrom_close_eq box30312_2_gram35_run (by decide +kernel)

def box30312_2_gram29 : Tree 12 := .split 3 0xb27661757651 5 11 (-63039195157743) box30312_2_gram30 box30312_2_gram35
private theorem box30312_2_gram29_checked : box30312_2_gram29.checkToFrom row30312Orientation.signs (fun _ => false) box30312_2_gram11_right = true :=
  Tree.checkToFrom_split_eq box30312_2_gram29_run box30312_2_gram29_left_eq box30312_2_gram29_right_eq box30312_2_gram30_checked box30312_2_gram35_checked

def box30312_2_gram11 : Tree 12 := .split 0 0x0 5 6 (78131399532633) box30312_2_gram12 box30312_2_gram29
private theorem box30312_2_gram11_checked : box30312_2_gram11.checkToFrom row30312Orientation.signs (fun _ => false) box30312_2_gram3_right = true :=
  Tree.checkToFrom_split_eq box30312_2_gram11_run box30312_2_gram11_left_eq box30312_2_gram11_right_eq box30312_2_gram12_checked box30312_2_gram29_checked

def box30312_2_gram3 : Tree 12 := .split 0 0x0 1 6 (-39839997351507) box30312_2_gram4 box30312_2_gram11
private theorem box30312_2_gram3_checked : box30312_2_gram3.checkToFrom row30312Orientation.signs (fun _ => false) box30312_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box30312_2_gram3_run box30312_2_gram3_left_eq box30312_2_gram3_right_eq box30312_2_gram4_checked box30312_2_gram11_checked

def box30312_2_gram1 : Tree 12 := .split 0 0x0 5 11 (-110324860391599) box30312_2_gram2 box30312_2_gram3
private theorem box30312_2_gram1_checked : box30312_2_gram1.checkToFrom row30312Orientation.signs (fun _ => false) box30312_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box30312_2_gram1_run box30312_2_gram1_left_eq box30312_2_gram1_right_eq box30312_2_gram2_checked box30312_2_gram3_checked

private def box30312_2_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_2_gram0_right.bind (run row30312Orientation.signs 32 0x21a6615265a1a16221a6a295a97561526571a761762121a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761615265a1657121a6615265a1657121a6615265a1657121a6615265a1657121a66172615276a165a1))).map Grid.toRows)
private def box30312_2_gram36_run0 : Option (Grid 12) := box30312_2_gram36_run0Rows.map Grid.ofRows
private theorem box30312_2_gram36_run0_eq : (box30312_2_gram0_right.bind (run row30312Orientation.signs 32 0x21a6615265a1a16221a6a295a97561526571a761762121a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761615265a1657121a6615265a1657121a6615265a1657121a6615265a1657121a66172615276a165a1)) = box30312_2_gram36_run0 := by decide +kernel

private def box30312_2_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_2_gram36_run0.bind (run row30312Orientation.signs 26 0x21a6615265a1a16221a6a295a97561526571a761762121a672a5615265a16571a761762121a672a5615265a16571a761762121a6))).map Grid.toRows)
private def box30312_2_gram36_run32 : Option (Grid 12) := box30312_2_gram36_run32Rows.map Grid.ofRows
private theorem box30312_2_gram36_run32_eq : (box30312_2_gram36_run0.bind (run row30312Orientation.signs 26 0x21a6615265a1a16221a6a295a97561526571a761762121a672a5615265a16571a761762121a672a5615265a16571a761762121a6)) = box30312_2_gram36_run32 := by decide +kernel

private theorem box30312_2_gram36_run : box30312_2_gram0_right.bind (run row30312Orientation.signs 58 0x21a6615265a1a16221a6a295a97561526571a761762121a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761615265a1657121a6615265a1657121a6615265a1657121a6615265a1657121a66172615276a165a1) = box30312_2_gram36_run32 :=
  run_from_eq row30312Orientation.signs 32 26 0x21a6615265a1a16221a6a295a97561526571a761762121a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761615265a1657121a6615265a1657121a6615265a1657121a6615265a1657121a66172615276a165a1 box30312_2_gram36_run0_eq (box30312_2_gram36_run32_eq)

private def box30312_2_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_2_gram36_run32 0 0 5 11 (-107262172379022) false).map Grid.toRows)
private def box30312_2_gram36_left : Option (Grid 12) := box30312_2_gram36_leftRows.map Grid.ofRows
private theorem box30312_2_gram36_left_eq : splitChild? row30312Orientation.signs box30312_2_gram36_run32 0 0 5 11 (-107262172379022) false = box30312_2_gram36_left := by decide +kernel

private def box30312_2_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_2_gram36_run32 0 0 5 11 (-107262172379022) true).map Grid.toRows)
private def box30312_2_gram36_right : Option (Grid 12) := box30312_2_gram36_rightRows.map Grid.ofRows
private theorem box30312_2_gram36_right_eq : splitChild? row30312Orientation.signs box30312_2_gram36_run32 0 0 5 11 (-107262172379022) true = box30312_2_gram36_right := by decide +kernel

private def box30312_2_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_2_gram36_left.bind (run row30312Orientation.signs 1 0x6521))).map Grid.toRows)
private def box30312_2_gram37_run0 : Option (Grid 12) := box30312_2_gram37_run0Rows.map Grid.ofRows
private theorem box30312_2_gram37_run0_eq : (box30312_2_gram36_left.bind (run row30312Orientation.signs 1 0x6521)) = box30312_2_gram37_run0 := by decide +kernel

private theorem box30312_2_gram37_run : box30312_2_gram36_left.bind (run row30312Orientation.signs 1 0x6521) = box30312_2_gram37_run0 :=
  box30312_2_gram37_run0_eq

def box30312_2_gram37 : Tree 12 := .close 1 0x6521
private theorem box30312_2_gram37_checked : box30312_2_gram37.checkToFrom row30312Orientation.signs (fun _ => false) box30312_2_gram36_left = true :=
  Tree.checkToFrom_close_eq box30312_2_gram37_run (by decide +kernel)

private def box30312_2_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_2_gram36_right.bind (run row30312Orientation.signs 1 0x6521))).map Grid.toRows)
private def box30312_2_gram38_run0 : Option (Grid 12) := box30312_2_gram38_run0Rows.map Grid.ofRows
private theorem box30312_2_gram38_run0_eq : (box30312_2_gram36_right.bind (run row30312Orientation.signs 1 0x6521)) = box30312_2_gram38_run0 := by decide +kernel

private theorem box30312_2_gram38_run : box30312_2_gram36_right.bind (run row30312Orientation.signs 1 0x6521) = box30312_2_gram38_run0 :=
  box30312_2_gram38_run0_eq

def box30312_2_gram38 : Tree 12 := .close 1 0x6521
private theorem box30312_2_gram38_checked : box30312_2_gram38.checkToFrom row30312Orientation.signs (fun _ => false) box30312_2_gram36_right = true :=
  Tree.checkToFrom_close_eq box30312_2_gram38_run (by decide +kernel)

def box30312_2_gram36 : Tree 12 := .split 58 0x21a6615265a1a16221a6a295a97561526571a761762121a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761615265a1657121a6615265a1657121a6615265a1657121a6615265a1657121a66172615276a165a1 5 11 (-107262172379022) box30312_2_gram37 box30312_2_gram38
private theorem box30312_2_gram36_checked : box30312_2_gram36.checkToFrom row30312Orientation.signs (fun _ => false) box30312_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box30312_2_gram36_run box30312_2_gram36_left_eq box30312_2_gram36_right_eq box30312_2_gram37_checked box30312_2_gram38_checked

def box30312_2_gram0 : Tree 12 := .split 7 0x98a4a49898a46172615276a16120 1 6 (39167591846571) box30312_2_gram1 box30312_2_gram36
private theorem box30312_2_gram0_checked : box30312_2_gram0.checkToFrom row30312Orientation.signs (fun _ => false) box30312_2_start = true :=
  Tree.checkToFrom_split_eq box30312_2_gram0_run box30312_2_gram0_left_eq box30312_2_gram0_right_eq box30312_2_gram1_checked box30312_2_gram36_checked

def box30312_2 : CoherenceTree 12 := .box box30312_2_gram0

theorem box30312_2_checked : box30312_2.withAngles row30312Pattern row30312Orientation.signs row30312Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30312Pattern) (s := row30312Orientation.signs) (cuts := row30312Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box30312_2_gram0)
    box30312_2_start_eq box30312_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
