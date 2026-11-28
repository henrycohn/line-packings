module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27038Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27038Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27038 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27038_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27038Pattern row27038Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box27038_4_start : Option (Grid 12) := box27038_4_startRows.map Grid.ofRows
private theorem box27038_4_start_eq : (some (angleStart row27038Pattern row27038Cuts (205265626766245, 205635062673177))) = box27038_4_start := by decide +kernel

private def box27038_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27038_4_start.bind (run row27038Orientation.signs 7 0x21303210607221303210b0512130))).map Grid.toRows)
private def box27038_4_gram0_run0 : Option (Grid 12) := box27038_4_gram0_run0Rows.map Grid.ofRows
private theorem box27038_4_gram0_run0_eq : (box27038_4_start.bind (run row27038Orientation.signs 7 0x21303210607221303210b0512130)) = box27038_4_gram0_run0 := by decide +kernel

private theorem box27038_4_gram0_run : box27038_4_start.bind (run row27038Orientation.signs 7 0x21303210607221303210b0512130) = box27038_4_gram0_run0 :=
  box27038_4_gram0_run0_eq

private def box27038_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27038Orientation.signs box27038_4_gram0_run0 0 0 0 11 (15635546878044) false).map Grid.toRows)
private def box27038_4_gram0_left : Option (Grid 12) := box27038_4_gram0_leftRows.map Grid.ofRows
private theorem box27038_4_gram0_left_eq : splitChild? row27038Orientation.signs box27038_4_gram0_run0 0 0 0 11 (15635546878044) false = box27038_4_gram0_left := by decide +kernel

private def box27038_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27038Orientation.signs box27038_4_gram0_run0 0 0 0 11 (15635546878044) true).map Grid.toRows)
private def box27038_4_gram0_right : Option (Grid 12) := box27038_4_gram0_rightRows.map Grid.ofRows
private theorem box27038_4_gram0_right_eq : splitChild? row27038Orientation.signs box27038_4_gram0_run0 0 0 0 11 (15635546878044) true = box27038_4_gram0_right := by decide +kernel

private def box27038_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27038_4_gram0_left.bind (run row27038Orientation.signs 2 0x706260b2))).map Grid.toRows)
private def box27038_4_gram1_run0 : Option (Grid 12) := box27038_4_gram1_run0Rows.map Grid.ofRows
private theorem box27038_4_gram1_run0_eq : (box27038_4_gram0_left.bind (run row27038Orientation.signs 2 0x706260b2)) = box27038_4_gram1_run0 := by decide +kernel

private theorem box27038_4_gram1_run : box27038_4_gram0_left.bind (run row27038Orientation.signs 2 0x706260b2) = box27038_4_gram1_run0 :=
  box27038_4_gram1_run0_eq

private def box27038_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27038Orientation.signs box27038_4_gram1_run0 0 0 0 11 (-79364211019522) false).map Grid.toRows)
private def box27038_4_gram1_left : Option (Grid 12) := box27038_4_gram1_leftRows.map Grid.ofRows
private theorem box27038_4_gram1_left_eq : splitChild? row27038Orientation.signs box27038_4_gram1_run0 0 0 0 11 (-79364211019522) false = box27038_4_gram1_left := by decide +kernel

private def box27038_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27038Orientation.signs box27038_4_gram1_run0 0 0 0 11 (-79364211019522) true).map Grid.toRows)
private def box27038_4_gram1_right : Option (Grid 12) := box27038_4_gram1_rightRows.map Grid.ofRows
private theorem box27038_4_gram1_right_eq : splitChild? row27038Orientation.signs box27038_4_gram1_run0 0 0 0 11 (-79364211019522) true = box27038_4_gram1_right := by decide +kernel

private def box27038_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27038_4_gram1_left.bind (run row27038Orientation.signs 32 0xb472423174602130b210321064974297b496749674926492b9627062423121b02130b210321064977496b083804360b274926492423121b02130b320321064b984b3b962b04121b042302130b320b410b2103210b483b0412130b3203210b4832130b320321021b0))).map Grid.toRows)
private def box27038_4_gram2_run0 : Option (Grid 12) := box27038_4_gram2_run0Rows.map Grid.ofRows
private theorem box27038_4_gram2_run0_eq : (box27038_4_gram1_left.bind (run row27038Orientation.signs 32 0xb472423174602130b210321064974297b496749674926492b9627062423121b02130b210321064977496b083804360b274926492423121b02130b320321064b984b3b962b04121b042302130b320b410b2103210b483b0412130b3203210b4832130b320321021b0)) = box27038_4_gram2_run0 := by decide +kernel

private def box27038_4_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27038_4_gram2_run0.bind (run row27038Orientation.signs 20 0xb472423174602130b210321064974297b496749674926492b9627062423121b02130b21032106497))).map Grid.toRows)
private def box27038_4_gram2_run32 : Option (Grid 12) := box27038_4_gram2_run32Rows.map Grid.ofRows
private theorem box27038_4_gram2_run32_eq : (box27038_4_gram2_run0.bind (run row27038Orientation.signs 20 0xb472423174602130b210321064974297b496749674926492b9627062423121b02130b21032106497)) = box27038_4_gram2_run32 := by decide +kernel

private theorem box27038_4_gram2_run : box27038_4_gram1_left.bind (run row27038Orientation.signs 52 0xb472423174602130b210321064974297b496749674926492b9627062423121b02130b210321064977496b083804360b274926492423121b02130b320321064b984b3b962b04121b042302130b320b410b2103210b483b0412130b3203210b4832130b320321021b0) = box27038_4_gram2_run32 :=
  run_from_eq row27038Orientation.signs 32 20 0xb472423174602130b210321064974297b496749674926492b9627062423121b02130b210321064977496b083804360b274926492423121b02130b320321064b984b3b962b04121b042302130b320b410b2103210b483b0412130b3203210b4832130b320321021b0 box27038_4_gram2_run0_eq (box27038_4_gram2_run32_eq)

def box27038_4_gram2 : Tree 12 := .close 52 0xb472423174602130b210321064974297b496749674926492b9627062423121b02130b210321064977496b083804360b274926492423121b02130b320321064b984b3b962b04121b042302130b320b410b2103210b483b0412130b3203210b4832130b320321021b0
private theorem box27038_4_gram2_checked : box27038_4_gram2.checkToFrom row27038Orientation.signs (fun _ => false) box27038_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box27038_4_gram2_run (by decide +kernel)

private def box27038_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27038_4_gram1_right.bind (run row27038Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27038_4_gram3_run0 : Option (Grid 12) := box27038_4_gram3_run0Rows.map Grid.ofRows
private theorem box27038_4_gram3_run0_eq : (box27038_4_gram1_right.bind (run row27038Orientation.signs 1 0xb410)) = box27038_4_gram3_run0 := by decide +kernel

private theorem box27038_4_gram3_run : box27038_4_gram1_right.bind (run row27038Orientation.signs 1 0xb410) = box27038_4_gram3_run0 :=
  box27038_4_gram3_run0_eq

private def box27038_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27038Orientation.signs box27038_4_gram3_run0 0 0 4 6 (-111770001300544) false).map Grid.toRows)
private def box27038_4_gram3_left : Option (Grid 12) := box27038_4_gram3_leftRows.map Grid.ofRows
private theorem box27038_4_gram3_left_eq : splitChild? row27038Orientation.signs box27038_4_gram3_run0 0 0 4 6 (-111770001300544) false = box27038_4_gram3_left := by decide +kernel

private def box27038_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27038Orientation.signs box27038_4_gram3_run0 0 0 4 6 (-111770001300544) true).map Grid.toRows)
private def box27038_4_gram3_right : Option (Grid 12) := box27038_4_gram3_rightRows.map Grid.ofRows
private theorem box27038_4_gram3_right_eq : splitChild? row27038Orientation.signs box27038_4_gram3_run0 0 0 4 6 (-111770001300544) true = box27038_4_gram3_right := by decide +kernel

private def box27038_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27038_4_gram3_left.bind (run row27038Orientation.signs 4 0x6497749674b0b460))).map Grid.toRows)
private def box27038_4_gram4_run0 : Option (Grid 12) := box27038_4_gram4_run0Rows.map Grid.ofRows
private theorem box27038_4_gram4_run0_eq : (box27038_4_gram3_left.bind (run row27038Orientation.signs 4 0x6497749674b0b460)) = box27038_4_gram4_run0 := by decide +kernel

private theorem box27038_4_gram4_run : box27038_4_gram3_left.bind (run row27038Orientation.signs 4 0x6497749674b0b460) = box27038_4_gram4_run0 :=
  box27038_4_gram4_run0_eq

def box27038_4_gram4 : Tree 12 := .close 4 0x6497749674b0b460
private theorem box27038_4_gram4_checked : box27038_4_gram4.checkToFrom row27038Orientation.signs (fun _ => false) box27038_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box27038_4_gram4_run (by decide +kernel)

private def box27038_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27038_4_gram3_right.bind (run row27038Orientation.signs 2 0x74964296))).map Grid.toRows)
private def box27038_4_gram5_run0 : Option (Grid 12) := box27038_4_gram5_run0Rows.map Grid.ofRows
private theorem box27038_4_gram5_run0_eq : (box27038_4_gram3_right.bind (run row27038Orientation.signs 2 0x74964296)) = box27038_4_gram5_run0 := by decide +kernel

private theorem box27038_4_gram5_run : box27038_4_gram3_right.bind (run row27038Orientation.signs 2 0x74964296) = box27038_4_gram5_run0 :=
  box27038_4_gram5_run0_eq

private def box27038_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27038Orientation.signs box27038_4_gram5_run0 0 0 0 6 (83991231814174) false).map Grid.toRows)
private def box27038_4_gram5_left : Option (Grid 12) := box27038_4_gram5_leftRows.map Grid.ofRows
private theorem box27038_4_gram5_left_eq : splitChild? row27038Orientation.signs box27038_4_gram5_run0 0 0 0 6 (83991231814174) false = box27038_4_gram5_left := by decide +kernel

private def box27038_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27038Orientation.signs box27038_4_gram5_run0 0 0 0 6 (83991231814174) true).map Grid.toRows)
private def box27038_4_gram5_right : Option (Grid 12) := box27038_4_gram5_rightRows.map Grid.ofRows
private theorem box27038_4_gram5_right_eq : splitChild? row27038Orientation.signs box27038_4_gram5_run0 0 0 0 6 (83991231814174) true = box27038_4_gram5_right := by decide +kernel

private def box27038_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27038_4_gram5_left.bind (run row27038Orientation.signs 7 0x2143324132402140429742767460))).map Grid.toRows)
private def box27038_4_gram6_run0 : Option (Grid 12) := box27038_4_gram6_run0Rows.map Grid.ofRows
private theorem box27038_4_gram6_run0_eq : (box27038_4_gram5_left.bind (run row27038Orientation.signs 7 0x2143324132402140429742767460)) = box27038_4_gram6_run0 := by decide +kernel

private theorem box27038_4_gram6_run : box27038_4_gram5_left.bind (run row27038Orientation.signs 7 0x2143324132402140429742767460) = box27038_4_gram6_run0 :=
  box27038_4_gram6_run0_eq

def box27038_4_gram6 : Tree 12 := .close 7 0x2143324132402140429742767460
private theorem box27038_4_gram6_checked : box27038_4_gram6.checkToFrom row27038Orientation.signs (fun _ => false) box27038_4_gram5_left = true :=
  Tree.checkToFrom_close_eq box27038_4_gram6_run (by decide +kernel)

private def box27038_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27038_4_gram5_right.bind (run row27038Orientation.signs 3 0x407660727062))).map Grid.toRows)
private def box27038_4_gram7_run0 : Option (Grid 12) := box27038_4_gram7_run0Rows.map Grid.ofRows
private theorem box27038_4_gram7_run0_eq : (box27038_4_gram5_right.bind (run row27038Orientation.signs 3 0x407660727062)) = box27038_4_gram7_run0 := by decide +kernel

private theorem box27038_4_gram7_run : box27038_4_gram5_right.bind (run row27038Orientation.signs 3 0x407660727062) = box27038_4_gram7_run0 :=
  box27038_4_gram7_run0_eq

def box27038_4_gram7 : Tree 12 := .close 3 0x407660727062
private theorem box27038_4_gram7_checked : box27038_4_gram7.checkToFrom row27038Orientation.signs (fun _ => false) box27038_4_gram5_right = true :=
  Tree.checkToFrom_close_eq box27038_4_gram7_run (by decide +kernel)

def box27038_4_gram5 : Tree 12 := .split 2 0x74964296 0 6 (83991231814174) box27038_4_gram6 box27038_4_gram7
private theorem box27038_4_gram5_checked : box27038_4_gram5.checkToFrom row27038Orientation.signs (fun _ => false) box27038_4_gram3_right = true :=
  Tree.checkToFrom_split_eq box27038_4_gram5_run box27038_4_gram5_left_eq box27038_4_gram5_right_eq box27038_4_gram6_checked box27038_4_gram7_checked

def box27038_4_gram3 : Tree 12 := .split 1 0xb410 4 6 (-111770001300544) box27038_4_gram4 box27038_4_gram5
private theorem box27038_4_gram3_checked : box27038_4_gram3.checkToFrom row27038Orientation.signs (fun _ => false) box27038_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box27038_4_gram3_run box27038_4_gram3_left_eq box27038_4_gram3_right_eq box27038_4_gram4_checked box27038_4_gram5_checked

def box27038_4_gram1 : Tree 12 := .split 2 0x706260b2 0 11 (-79364211019522) box27038_4_gram2 box27038_4_gram3
private theorem box27038_4_gram1_checked : box27038_4_gram1.checkToFrom row27038Orientation.signs (fun _ => false) box27038_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box27038_4_gram1_run box27038_4_gram1_left_eq box27038_4_gram1_right_eq box27038_4_gram2_checked box27038_4_gram3_checked

private theorem box27038_4_gram8_run : box27038_4_gram0_right.bind (run row27038Orientation.signs 0 0x0) = box27038_4_gram0_right :=
  run_from_zero row27038Orientation.signs 0 box27038_4_gram0_right

private def box27038_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27038Orientation.signs box27038_4_gram0_right 0 0 0 11 (110635304775610) false).map Grid.toRows)
private def box27038_4_gram8_left : Option (Grid 12) := box27038_4_gram8_leftRows.map Grid.ofRows
private theorem box27038_4_gram8_left_eq : splitChild? row27038Orientation.signs box27038_4_gram0_right 0 0 0 11 (110635304775610) false = box27038_4_gram8_left := by decide +kernel

private def box27038_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27038Orientation.signs box27038_4_gram0_right 0 0 0 11 (110635304775610) true).map Grid.toRows)
private def box27038_4_gram8_right : Option (Grid 12) := box27038_4_gram8_rightRows.map Grid.ofRows
private theorem box27038_4_gram8_right_eq : splitChild? row27038Orientation.signs box27038_4_gram0_right 0 0 0 11 (110635304775610) true = box27038_4_gram8_right := by decide +kernel

private theorem box27038_4_gram9_run : box27038_4_gram8_left.bind (run row27038Orientation.signs 0 0x0) = box27038_4_gram8_left :=
  run_from_zero row27038Orientation.signs 0 box27038_4_gram8_left

private def box27038_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27038Orientation.signs box27038_4_gram8_left 0 0 4 6 (-111770001300544) false).map Grid.toRows)
private def box27038_4_gram9_left : Option (Grid 12) := box27038_4_gram9_leftRows.map Grid.ofRows
private theorem box27038_4_gram9_left_eq : splitChild? row27038Orientation.signs box27038_4_gram8_left 0 0 4 6 (-111770001300544) false = box27038_4_gram9_left := by decide +kernel

private def box27038_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27038Orientation.signs box27038_4_gram8_left 0 0 4 6 (-111770001300544) true).map Grid.toRows)
private def box27038_4_gram9_right : Option (Grid 12) := box27038_4_gram9_rightRows.map Grid.ofRows
private theorem box27038_4_gram9_right_eq : splitChild? row27038Orientation.signs box27038_4_gram8_left 0 0 4 6 (-111770001300544) true = box27038_4_gram9_right := by decide +kernel

private def box27038_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27038_4_gram9_left.bind (run row27038Orientation.signs 6 0x432121404296649742977496))).map Grid.toRows)
private def box27038_4_gram10_run0 : Option (Grid 12) := box27038_4_gram10_run0Rows.map Grid.ofRows
private theorem box27038_4_gram10_run0_eq : (box27038_4_gram9_left.bind (run row27038Orientation.signs 6 0x432121404296649742977496)) = box27038_4_gram10_run0 := by decide +kernel

private theorem box27038_4_gram10_run : box27038_4_gram9_left.bind (run row27038Orientation.signs 6 0x432121404296649742977496) = box27038_4_gram10_run0 :=
  box27038_4_gram10_run0_eq

def box27038_4_gram10 : Tree 12 := .close 6 0x432121404296649742977496
private theorem box27038_4_gram10_checked : box27038_4_gram10.checkToFrom row27038Orientation.signs (fun _ => false) box27038_4_gram9_left = true :=
  Tree.checkToFrom_close_eq box27038_4_gram10_run (by decide +kernel)

private def box27038_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27038_4_gram9_right.bind (run row27038Orientation.signs 1 0x7496))).map Grid.toRows)
private def box27038_4_gram11_run0 : Option (Grid 12) := box27038_4_gram11_run0Rows.map Grid.ofRows
private theorem box27038_4_gram11_run0_eq : (box27038_4_gram9_right.bind (run row27038Orientation.signs 1 0x7496)) = box27038_4_gram11_run0 := by decide +kernel

private theorem box27038_4_gram11_run : box27038_4_gram9_right.bind (run row27038Orientation.signs 1 0x7496) = box27038_4_gram11_run0 :=
  box27038_4_gram11_run0_eq

private def box27038_4_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27038Orientation.signs box27038_4_gram11_run0 0 0 0 6 (84267444761791) false).map Grid.toRows)
private def box27038_4_gram11_left : Option (Grid 12) := box27038_4_gram11_leftRows.map Grid.ofRows
private theorem box27038_4_gram11_left_eq : splitChild? row27038Orientation.signs box27038_4_gram11_run0 0 0 0 6 (84267444761791) false = box27038_4_gram11_left := by decide +kernel

private def box27038_4_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27038Orientation.signs box27038_4_gram11_run0 0 0 0 6 (84267444761791) true).map Grid.toRows)
private def box27038_4_gram11_right : Option (Grid 12) := box27038_4_gram11_rightRows.map Grid.ofRows
private theorem box27038_4_gram11_right_eq : splitChild? row27038Orientation.signs box27038_4_gram11_run0 0 0 0 6 (84267444761791) true = box27038_4_gram11_right := by decide +kernel

private def box27038_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27038_4_gram11_left.bind (run row27038Orientation.signs 6 0x319493409140907690627062))).map Grid.toRows)
private def box27038_4_gram12_run0 : Option (Grid 12) := box27038_4_gram12_run0Rows.map Grid.ofRows
private theorem box27038_4_gram12_run0_eq : (box27038_4_gram11_left.bind (run row27038Orientation.signs 6 0x319493409140907690627062)) = box27038_4_gram12_run0 := by decide +kernel

private theorem box27038_4_gram12_run : box27038_4_gram11_left.bind (run row27038Orientation.signs 6 0x319493409140907690627062) = box27038_4_gram12_run0 :=
  box27038_4_gram12_run0_eq

def box27038_4_gram12 : Tree 12 := .close 6 0x319493409140907690627062
private theorem box27038_4_gram12_checked : box27038_4_gram12.checkToFrom row27038Orientation.signs (fun _ => false) box27038_4_gram11_left = true :=
  Tree.checkToFrom_close_eq box27038_4_gram12_run (by decide +kernel)

private def box27038_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27038_4_gram11_right.bind (run row27038Orientation.signs 3 0x407660727062))).map Grid.toRows)
private def box27038_4_gram13_run0 : Option (Grid 12) := box27038_4_gram13_run0Rows.map Grid.ofRows
private theorem box27038_4_gram13_run0_eq : (box27038_4_gram11_right.bind (run row27038Orientation.signs 3 0x407660727062)) = box27038_4_gram13_run0 := by decide +kernel

private theorem box27038_4_gram13_run : box27038_4_gram11_right.bind (run row27038Orientation.signs 3 0x407660727062) = box27038_4_gram13_run0 :=
  box27038_4_gram13_run0_eq

def box27038_4_gram13 : Tree 12 := .close 3 0x407660727062
private theorem box27038_4_gram13_checked : box27038_4_gram13.checkToFrom row27038Orientation.signs (fun _ => false) box27038_4_gram11_right = true :=
  Tree.checkToFrom_close_eq box27038_4_gram13_run (by decide +kernel)

def box27038_4_gram11 : Tree 12 := .split 1 0x7496 0 6 (84267444761791) box27038_4_gram12 box27038_4_gram13
private theorem box27038_4_gram11_checked : box27038_4_gram11.checkToFrom row27038Orientation.signs (fun _ => false) box27038_4_gram9_right = true :=
  Tree.checkToFrom_split_eq box27038_4_gram11_run box27038_4_gram11_left_eq box27038_4_gram11_right_eq box27038_4_gram12_checked box27038_4_gram13_checked

def box27038_4_gram9 : Tree 12 := .split 0 0x0 4 6 (-111770001300544) box27038_4_gram10 box27038_4_gram11
private theorem box27038_4_gram9_checked : box27038_4_gram9.checkToFrom row27038Orientation.signs (fun _ => false) box27038_4_gram8_left = true :=
  Tree.checkToFrom_split_eq box27038_4_gram9_run box27038_4_gram9_left_eq box27038_4_gram9_right_eq box27038_4_gram10_checked box27038_4_gram11_checked

private theorem box27038_4_gram14_run : box27038_4_gram8_right.bind (run row27038Orientation.signs 0 0x0) = box27038_4_gram8_right :=
  run_from_zero row27038Orientation.signs 0 box27038_4_gram8_right

private def box27038_4_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27038Orientation.signs box27038_4_gram8_right 0 0 4 6 (-111770001300544) false).map Grid.toRows)
private def box27038_4_gram14_left : Option (Grid 12) := box27038_4_gram14_leftRows.map Grid.ofRows
private theorem box27038_4_gram14_left_eq : splitChild? row27038Orientation.signs box27038_4_gram8_right 0 0 4 6 (-111770001300544) false = box27038_4_gram14_left := by decide +kernel

private def box27038_4_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27038Orientation.signs box27038_4_gram8_right 0 0 4 6 (-111770001300544) true).map Grid.toRows)
private def box27038_4_gram14_right : Option (Grid 12) := box27038_4_gram14_rightRows.map Grid.ofRows
private theorem box27038_4_gram14_right_eq : splitChild? row27038Orientation.signs box27038_4_gram8_right 0 0 4 6 (-111770001300544) true = box27038_4_gram14_right := by decide +kernel

private def box27038_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27038_4_gram14_left.bind (run row27038Orientation.signs 6 0x432121404296649742977496))).map Grid.toRows)
private def box27038_4_gram15_run0 : Option (Grid 12) := box27038_4_gram15_run0Rows.map Grid.ofRows
private theorem box27038_4_gram15_run0_eq : (box27038_4_gram14_left.bind (run row27038Orientation.signs 6 0x432121404296649742977496)) = box27038_4_gram15_run0 := by decide +kernel

private theorem box27038_4_gram15_run : box27038_4_gram14_left.bind (run row27038Orientation.signs 6 0x432121404296649742977496) = box27038_4_gram15_run0 :=
  box27038_4_gram15_run0_eq

def box27038_4_gram15 : Tree 12 := .close 6 0x432121404296649742977496
private theorem box27038_4_gram15_checked : box27038_4_gram15.checkToFrom row27038Orientation.signs (fun _ => false) box27038_4_gram14_left = true :=
  Tree.checkToFrom_close_eq box27038_4_gram15_run (by decide +kernel)

private def box27038_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27038_4_gram14_right.bind (run row27038Orientation.signs 1 0x7496))).map Grid.toRows)
private def box27038_4_gram16_run0 : Option (Grid 12) := box27038_4_gram16_run0Rows.map Grid.ofRows
private theorem box27038_4_gram16_run0_eq : (box27038_4_gram14_right.bind (run row27038Orientation.signs 1 0x7496)) = box27038_4_gram16_run0 := by decide +kernel

private theorem box27038_4_gram16_run : box27038_4_gram14_right.bind (run row27038Orientation.signs 1 0x7496) = box27038_4_gram16_run0 :=
  box27038_4_gram16_run0_eq

private def box27038_4_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27038Orientation.signs box27038_4_gram16_run0 0 0 0 6 (84267444761791) false).map Grid.toRows)
private def box27038_4_gram16_left : Option (Grid 12) := box27038_4_gram16_leftRows.map Grid.ofRows
private theorem box27038_4_gram16_left_eq : splitChild? row27038Orientation.signs box27038_4_gram16_run0 0 0 0 6 (84267444761791) false = box27038_4_gram16_left := by decide +kernel

private def box27038_4_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27038Orientation.signs box27038_4_gram16_run0 0 0 0 6 (84267444761791) true).map Grid.toRows)
private def box27038_4_gram16_right : Option (Grid 12) := box27038_4_gram16_rightRows.map Grid.ofRows
private theorem box27038_4_gram16_right_eq : splitChild? row27038Orientation.signs box27038_4_gram16_run0 0 0 0 6 (84267444761791) true = box27038_4_gram16_right := by decide +kernel

private def box27038_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27038_4_gram16_left.bind (run row27038Orientation.signs 6 0x319493409140907690627062))).map Grid.toRows)
private def box27038_4_gram17_run0 : Option (Grid 12) := box27038_4_gram17_run0Rows.map Grid.ofRows
private theorem box27038_4_gram17_run0_eq : (box27038_4_gram16_left.bind (run row27038Orientation.signs 6 0x319493409140907690627062)) = box27038_4_gram17_run0 := by decide +kernel

private theorem box27038_4_gram17_run : box27038_4_gram16_left.bind (run row27038Orientation.signs 6 0x319493409140907690627062) = box27038_4_gram17_run0 :=
  box27038_4_gram17_run0_eq

def box27038_4_gram17 : Tree 12 := .close 6 0x319493409140907690627062
private theorem box27038_4_gram17_checked : box27038_4_gram17.checkToFrom row27038Orientation.signs (fun _ => false) box27038_4_gram16_left = true :=
  Tree.checkToFrom_close_eq box27038_4_gram17_run (by decide +kernel)

private def box27038_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27038_4_gram16_right.bind (run row27038Orientation.signs 3 0x407660727062))).map Grid.toRows)
private def box27038_4_gram18_run0 : Option (Grid 12) := box27038_4_gram18_run0Rows.map Grid.ofRows
private theorem box27038_4_gram18_run0_eq : (box27038_4_gram16_right.bind (run row27038Orientation.signs 3 0x407660727062)) = box27038_4_gram18_run0 := by decide +kernel

private theorem box27038_4_gram18_run : box27038_4_gram16_right.bind (run row27038Orientation.signs 3 0x407660727062) = box27038_4_gram18_run0 :=
  box27038_4_gram18_run0_eq

def box27038_4_gram18 : Tree 12 := .close 3 0x407660727062
private theorem box27038_4_gram18_checked : box27038_4_gram18.checkToFrom row27038Orientation.signs (fun _ => false) box27038_4_gram16_right = true :=
  Tree.checkToFrom_close_eq box27038_4_gram18_run (by decide +kernel)

def box27038_4_gram16 : Tree 12 := .split 1 0x7496 0 6 (84267444761791) box27038_4_gram17 box27038_4_gram18
private theorem box27038_4_gram16_checked : box27038_4_gram16.checkToFrom row27038Orientation.signs (fun _ => false) box27038_4_gram14_right = true :=
  Tree.checkToFrom_split_eq box27038_4_gram16_run box27038_4_gram16_left_eq box27038_4_gram16_right_eq box27038_4_gram17_checked box27038_4_gram18_checked

def box27038_4_gram14 : Tree 12 := .split 0 0x0 4 6 (-111770001300544) box27038_4_gram15 box27038_4_gram16
private theorem box27038_4_gram14_checked : box27038_4_gram14.checkToFrom row27038Orientation.signs (fun _ => false) box27038_4_gram8_right = true :=
  Tree.checkToFrom_split_eq box27038_4_gram14_run box27038_4_gram14_left_eq box27038_4_gram14_right_eq box27038_4_gram15_checked box27038_4_gram16_checked

def box27038_4_gram8 : Tree 12 := .split 0 0x0 0 11 (110635304775610) box27038_4_gram9 box27038_4_gram14
private theorem box27038_4_gram8_checked : box27038_4_gram8.checkToFrom row27038Orientation.signs (fun _ => false) box27038_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box27038_4_gram8_run box27038_4_gram8_left_eq box27038_4_gram8_right_eq box27038_4_gram9_checked box27038_4_gram14_checked

def box27038_4_gram0 : Tree 12 := .split 7 0x21303210607221303210b0512130 0 11 (15635546878044) box27038_4_gram1 box27038_4_gram8
private theorem box27038_4_gram0_checked : box27038_4_gram0.checkToFrom row27038Orientation.signs (fun _ => false) box27038_4_start = true :=
  Tree.checkToFrom_split_eq box27038_4_gram0_run box27038_4_gram0_left_eq box27038_4_gram0_right_eq box27038_4_gram1_checked box27038_4_gram8_checked

def box27038_4 : CoherenceTree 12 := .box box27038_4_gram0

theorem box27038_4_checked : box27038_4.withAngles row27038Pattern row27038Orientation.signs row27038Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27038Pattern) (s := row27038Orientation.signs) (cuts := row27038Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box27038_4_gram0)
    box27038_4_start_eq box27038_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
