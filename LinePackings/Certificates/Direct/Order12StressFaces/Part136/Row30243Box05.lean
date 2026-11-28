module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30243Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30243Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30243 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30243_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30243Pattern row30243Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box30243_5_start : Option (Grid 12) := box30243_5_startRows.map Grid.ofRows
private theorem box30243_5_start_eq : (some (angleStart row30243Pattern row30243Cuts (205635062673177, 206004498580110))) = box30243_5_start := by decide +kernel

private def box30243_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_5_start.bind (run row30243Orientation.signs 10 0x2153328782656582826531806153805360534381))).map Grid.toRows)
private def box30243_5_gram0_run0 : Option (Grid 12) := box30243_5_gram0_run0Rows.map Grid.ofRows
private theorem box30243_5_gram0_run0_eq : (box30243_5_start.bind (run row30243Orientation.signs 10 0x2153328782656582826531806153805360534381)) = box30243_5_gram0_run0 := by decide +kernel

private theorem box30243_5_gram0_run : box30243_5_start.bind (run row30243Orientation.signs 10 0x2153328782656582826531806153805360534381) = box30243_5_gram0_run0 :=
  box30243_5_gram0_run0_eq

private def box30243_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_5_gram0_run0 0 0 3 4 (55545836594040) false).map Grid.toRows)
private def box30243_5_gram0_left : Option (Grid 12) := box30243_5_gram0_leftRows.map Grid.ofRows
private theorem box30243_5_gram0_left_eq : splitChild? row30243Orientation.signs box30243_5_gram0_run0 0 0 3 4 (55545836594040) false = box30243_5_gram0_left := by decide +kernel

private def box30243_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_5_gram0_run0 0 0 3 4 (55545836594040) true).map Grid.toRows)
private def box30243_5_gram0_right : Option (Grid 12) := box30243_5_gram0_rightRows.map Grid.ofRows
private theorem box30243_5_gram0_right_eq : splitChild? row30243Orientation.signs box30243_5_gram0_run0 0 0 3 4 (55545836594040) true = box30243_5_gram0_right := by decide +kernel

private theorem box30243_5_gram1_run : box30243_5_gram0_left.bind (run row30243Orientation.signs 0 0x0) = box30243_5_gram0_left :=
  run_from_zero row30243Orientation.signs 0 box30243_5_gram0_left

private def box30243_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_5_gram0_left 0 0 3 4 (-19683494398995) false).map Grid.toRows)
private def box30243_5_gram1_left : Option (Grid 12) := box30243_5_gram1_leftRows.map Grid.ofRows
private theorem box30243_5_gram1_left_eq : splitChild? row30243Orientation.signs box30243_5_gram0_left 0 0 3 4 (-19683494398995) false = box30243_5_gram1_left := by decide +kernel

private def box30243_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_5_gram0_left 0 0 3 4 (-19683494398995) true).map Grid.toRows)
private def box30243_5_gram1_right : Option (Grid 12) := box30243_5_gram1_rightRows.map Grid.ofRows
private theorem box30243_5_gram1_right_eq : splitChild? row30243Orientation.signs box30243_5_gram0_left 0 0 3 4 (-19683494398995) true = box30243_5_gram1_right := by decide +kernel

private def box30243_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_5_gram1_left.bind (run row30243Orientation.signs 9 0x64816430613061a8a1843184548384534031))).map Grid.toRows)
private def box30243_5_gram2_run0 : Option (Grid 12) := box30243_5_gram2_run0Rows.map Grid.ofRows
private theorem box30243_5_gram2_run0_eq : (box30243_5_gram1_left.bind (run row30243Orientation.signs 9 0x64816430613061a8a1843184548384534031)) = box30243_5_gram2_run0 := by decide +kernel

private theorem box30243_5_gram2_run : box30243_5_gram1_left.bind (run row30243Orientation.signs 9 0x64816430613061a8a1843184548384534031) = box30243_5_gram2_run0 :=
  box30243_5_gram2_run0_eq

private def box30243_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_5_gram2_run0 0 0 1 3 (58999870364232) false).map Grid.toRows)
private def box30243_5_gram2_left : Option (Grid 12) := box30243_5_gram2_leftRows.map Grid.ofRows
private theorem box30243_5_gram2_left_eq : splitChild? row30243Orientation.signs box30243_5_gram2_run0 0 0 1 3 (58999870364232) false = box30243_5_gram2_left := by decide +kernel

private def box30243_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_5_gram2_run0 0 0 1 3 (58999870364232) true).map Grid.toRows)
private def box30243_5_gram2_right : Option (Grid 12) := box30243_5_gram2_rightRows.map Grid.ofRows
private theorem box30243_5_gram2_right_eq : splitChild? row30243Orientation.signs box30243_5_gram2_run0 0 0 1 3 (58999870364232) true = box30243_5_gram2_right := by decide +kernel

private def box30243_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_5_gram2_left.bind (run row30243Orientation.signs 32 0x4361643164a861a8a18484536152a681438186316531217061a8a1868175a184845371536152a68164814381653161a821858175a184718384538153715354316130))).map Grid.toRows)
private def box30243_5_gram3_run0 : Option (Grid 12) := box30243_5_gram3_run0Rows.map Grid.ofRows
private theorem box30243_5_gram3_run0_eq : (box30243_5_gram2_left.bind (run row30243Orientation.signs 32 0x4361643164a861a8a18484536152a681438186316531217061a8a1868175a184845371536152a68164814381653161a821858175a184718384538153715354316130)) = box30243_5_gram3_run0 := by decide +kernel

private def box30243_5_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_5_gram3_run0.bind (run row30243Orientation.signs 1 0x4361))).map Grid.toRows)
private def box30243_5_gram3_run32 : Option (Grid 12) := box30243_5_gram3_run32Rows.map Grid.ofRows
private theorem box30243_5_gram3_run32_eq : (box30243_5_gram3_run0.bind (run row30243Orientation.signs 1 0x4361)) = box30243_5_gram3_run32 := by decide +kernel

private theorem box30243_5_gram3_run : box30243_5_gram2_left.bind (run row30243Orientation.signs 33 0x4361643164a861a8a18484536152a681438186316531217061a8a1868175a184845371536152a68164814381653161a821858175a184718384538153715354316130) = box30243_5_gram3_run32 :=
  run_from_eq row30243Orientation.signs 32 1 0x4361643164a861a8a18484536152a681438186316531217061a8a1868175a184845371536152a68164814381653161a821858175a184718384538153715354316130 box30243_5_gram3_run0_eq (box30243_5_gram3_run32_eq)

def box30243_5_gram3 : Tree 12 := .close 33 0x4361643164a861a8a18484536152a681438186316531217061a8a1868175a184845371536152a68164814381653161a821858175a184718384538153715354316130
private theorem box30243_5_gram3_checked : box30243_5_gram3.checkToFrom row30243Orientation.signs (fun _ => false) box30243_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box30243_5_gram3_run (by decide +kernel)

private def box30243_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_5_gram2_right.bind (run row30243Orientation.signs 8 0x86a484536453a6814381653154316130))).map Grid.toRows)
private def box30243_5_gram4_run0 : Option (Grid 12) := box30243_5_gram4_run0Rows.map Grid.ofRows
private theorem box30243_5_gram4_run0_eq : (box30243_5_gram2_right.bind (run row30243Orientation.signs 8 0x86a484536453a6814381653154316130)) = box30243_5_gram4_run0 := by decide +kernel

private theorem box30243_5_gram4_run : box30243_5_gram2_right.bind (run row30243Orientation.signs 8 0x86a484536453a6814381653154316130) = box30243_5_gram4_run0 :=
  box30243_5_gram4_run0_eq

def box30243_5_gram4 : Tree 12 := .close 8 0x86a484536453a6814381653154316130
private theorem box30243_5_gram4_checked : box30243_5_gram4.checkToFrom row30243Orientation.signs (fun _ => false) box30243_5_gram2_right = true :=
  Tree.checkToFrom_close_eq box30243_5_gram4_run (by decide +kernel)

def box30243_5_gram2 : Tree 12 := .split 9 0x64816430613061a8a1843184548384534031 1 3 (58999870364232) box30243_5_gram3 box30243_5_gram4
private theorem box30243_5_gram2_checked : box30243_5_gram2.checkToFrom row30243Orientation.signs (fun _ => false) box30243_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box30243_5_gram2_run box30243_5_gram2_left_eq box30243_5_gram2_right_eq box30243_5_gram3_checked box30243_5_gram4_checked

private theorem box30243_5_gram5_run : box30243_5_gram1_right.bind (run row30243Orientation.signs 0 0x0) = box30243_5_gram1_right :=
  run_from_zero row30243Orientation.signs 0 box30243_5_gram1_right

private def box30243_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_5_gram1_right 0 0 1 3 (80002275859960) false).map Grid.toRows)
private def box30243_5_gram5_left : Option (Grid 12) := box30243_5_gram5_leftRows.map Grid.ofRows
private theorem box30243_5_gram5_left_eq : splitChild? row30243Orientation.signs box30243_5_gram1_right 0 0 1 3 (80002275859960) false = box30243_5_gram5_left := by decide +kernel

private def box30243_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_5_gram1_right 0 0 1 3 (80002275859960) true).map Grid.toRows)
private def box30243_5_gram5_right : Option (Grid 12) := box30243_5_gram5_rightRows.map Grid.ofRows
private theorem box30243_5_gram5_right_eq : splitChild? row30243Orientation.signs box30243_5_gram1_right 0 0 1 3 (80002275859960) true = box30243_5_gram5_right := by decide +kernel

private def box30243_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_5_gram5_left.bind (run row30243Orientation.signs 4 0x8175715371835431))).map Grid.toRows)
private def box30243_5_gram6_run0 : Option (Grid 12) := box30243_5_gram6_run0Rows.map Grid.ofRows
private theorem box30243_5_gram6_run0_eq : (box30243_5_gram5_left.bind (run row30243Orientation.signs 4 0x8175715371835431)) = box30243_5_gram6_run0 := by decide +kernel

private theorem box30243_5_gram6_run : box30243_5_gram5_left.bind (run row30243Orientation.signs 4 0x8175715371835431) = box30243_5_gram6_run0 :=
  box30243_5_gram6_run0_eq

private def box30243_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_5_gram6_run0 0 0 3 4 (17931171097522) false).map Grid.toRows)
private def box30243_5_gram6_left : Option (Grid 12) := box30243_5_gram6_leftRows.map Grid.ofRows
private theorem box30243_5_gram6_left_eq : splitChild? row30243Orientation.signs box30243_5_gram6_run0 0 0 3 4 (17931171097522) false = box30243_5_gram6_left := by decide +kernel

private def box30243_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_5_gram6_run0 0 0 3 4 (17931171097522) true).map Grid.toRows)
private def box30243_5_gram6_right : Option (Grid 12) := box30243_5_gram6_rightRows.map Grid.ofRows
private theorem box30243_5_gram6_right_eq : splitChild? row30243Orientation.signs box30243_5_gram6_run0 0 0 3 4 (17931171097522) true = box30243_5_gram6_right := by decide +kernel

private def box30243_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_5_gram6_left.bind (run row30243Orientation.signs 4 0x6430605350434031))).map Grid.toRows)
private def box30243_5_gram7_run0 : Option (Grid 12) := box30243_5_gram7_run0Rows.map Grid.ofRows
private theorem box30243_5_gram7_run0_eq : (box30243_5_gram6_left.bind (run row30243Orientation.signs 4 0x6430605350434031)) = box30243_5_gram7_run0 := by decide +kernel

private theorem box30243_5_gram7_run : box30243_5_gram6_left.bind (run row30243Orientation.signs 4 0x6430605350434031) = box30243_5_gram7_run0 :=
  box30243_5_gram7_run0_eq

private def box30243_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_5_gram7_run0 0 0 1 3 (49492915048823) false).map Grid.toRows)
private def box30243_5_gram7_left : Option (Grid 12) := box30243_5_gram7_leftRows.map Grid.ofRows
private theorem box30243_5_gram7_left_eq : splitChild? row30243Orientation.signs box30243_5_gram7_run0 0 0 1 3 (49492915048823) false = box30243_5_gram7_left := by decide +kernel

private def box30243_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_5_gram7_run0 0 0 1 3 (49492915048823) true).map Grid.toRows)
private def box30243_5_gram7_right : Option (Grid 12) := box30243_5_gram7_rightRows.map Grid.ofRows
private theorem box30243_5_gram7_right_eq : splitChild? row30243Orientation.signs box30243_5_gram7_run0 0 0 1 3 (49492915048823) true = box30243_5_gram7_right := by decide +kernel

private def box30243_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_5_gram7_left.bind (run row30243Orientation.signs 32 0x64baa6b9b4a9a9b6a981a68196818631643196ba61a8a9b6a18691436152a981a6819681938186316531a186654391436143615293818631643164ba65439143a681938164ba61a8a186a1849143a68193812170b4978175a1849184a174845374538153715354316130))).map Grid.toRows)
private def box30243_5_gram8_run0 : Option (Grid 12) := box30243_5_gram8_run0Rows.map Grid.ofRows
private theorem box30243_5_gram8_run0_eq : (box30243_5_gram7_left.bind (run row30243Orientation.signs 32 0x64baa6b9b4a9a9b6a981a68196818631643196ba61a8a9b6a18691436152a981a6819681938186316531a186654391436143615293818631643164ba65439143a681938164ba61a8a186a1849143a68193812170b4978175a1849184a174845374538153715354316130)) = box30243_5_gram8_run0 := by decide +kernel

private def box30243_5_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_5_gram8_run0.bind (run row30243Orientation.signs 21 0x64baa6b9b4a9a9b6a981a68196818631643196ba61a8a9b6a18691436152a981a6819681938186316531))).map Grid.toRows)
private def box30243_5_gram8_run32 : Option (Grid 12) := box30243_5_gram8_run32Rows.map Grid.ofRows
private theorem box30243_5_gram8_run32_eq : (box30243_5_gram8_run0.bind (run row30243Orientation.signs 21 0x64baa6b9b4a9a9b6a981a68196818631643196ba61a8a9b6a18691436152a981a6819681938186316531)) = box30243_5_gram8_run32 := by decide +kernel

private theorem box30243_5_gram8_run : box30243_5_gram7_left.bind (run row30243Orientation.signs 53 0x64baa6b9b4a9a9b6a981a68196818631643196ba61a8a9b6a18691436152a981a6819681938186316531a186654391436143615293818631643164ba65439143a681938164ba61a8a186a1849143a68193812170b4978175a1849184a174845374538153715354316130) = box30243_5_gram8_run32 :=
  run_from_eq row30243Orientation.signs 32 21 0x64baa6b9b4a9a9b6a981a68196818631643196ba61a8a9b6a18691436152a981a6819681938186316531a186654391436143615293818631643164ba65439143a681938164ba61a8a186a1849143a68193812170b4978175a1849184a174845374538153715354316130 box30243_5_gram8_run0_eq (box30243_5_gram8_run32_eq)

def box30243_5_gram8 : Tree 12 := .close 53 0x64baa6b9b4a9a9b6a981a68196818631643196ba61a8a9b6a18691436152a981a6819681938186316531a186654391436143615293818631643164ba65439143a681938164ba61a8a186a1849143a68193812170b4978175a1849184a174845374538153715354316130
private theorem box30243_5_gram8_checked : box30243_5_gram8.checkToFrom row30243Orientation.signs (fun _ => false) box30243_5_gram7_left = true :=
  Tree.checkToFrom_close_eq box30243_5_gram8_run (by decide +kernel)

private def box30243_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_5_gram7_right.bind (run row30243Orientation.signs 26 0x87637653764386a174a1a681a84165316431613064ba61a8b497a1868175a184845374538153715360535043a681543140316130))).map Grid.toRows)
private def box30243_5_gram9_run0 : Option (Grid 12) := box30243_5_gram9_run0Rows.map Grid.ofRows
private theorem box30243_5_gram9_run0_eq : (box30243_5_gram7_right.bind (run row30243Orientation.signs 26 0x87637653764386a174a1a681a84165316431613064ba61a8b497a1868175a184845374538153715360535043a681543140316130)) = box30243_5_gram9_run0 := by decide +kernel

private theorem box30243_5_gram9_run : box30243_5_gram7_right.bind (run row30243Orientation.signs 26 0x87637653764386a174a1a681a84165316431613064ba61a8b497a1868175a184845374538153715360535043a681543140316130) = box30243_5_gram9_run0 :=
  box30243_5_gram9_run0_eq

def box30243_5_gram9 : Tree 12 := .close 26 0x87637653764386a174a1a681a84165316431613064ba61a8b497a1868175a184845374538153715360535043a681543140316130
private theorem box30243_5_gram9_checked : box30243_5_gram9.checkToFrom row30243Orientation.signs (fun _ => false) box30243_5_gram7_right = true :=
  Tree.checkToFrom_close_eq box30243_5_gram9_run (by decide +kernel)

def box30243_5_gram7 : Tree 12 := .split 4 0x6430605350434031 1 3 (49492915048823) box30243_5_gram8 box30243_5_gram9
private theorem box30243_5_gram7_checked : box30243_5_gram7.checkToFrom row30243Orientation.signs (fun _ => false) box30243_5_gram6_left = true :=
  Tree.checkToFrom_split_eq box30243_5_gram7_run box30243_5_gram7_left_eq box30243_5_gram7_right_eq box30243_5_gram8_checked box30243_5_gram9_checked

private theorem box30243_5_gram10_run : box30243_5_gram6_right.bind (run row30243Orientation.signs 0 0x0) = box30243_5_gram6_right :=
  run_from_zero row30243Orientation.signs 0 box30243_5_gram6_right

private def box30243_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_5_gram6_right 0 0 1 3 (49492915048823) false).map Grid.toRows)
private def box30243_5_gram10_left : Option (Grid 12) := box30243_5_gram10_leftRows.map Grid.ofRows
private theorem box30243_5_gram10_left_eq : splitChild? row30243Orientation.signs box30243_5_gram6_right 0 0 1 3 (49492915048823) false = box30243_5_gram10_left := by decide +kernel

private def box30243_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_5_gram6_right 0 0 1 3 (49492915048823) true).map Grid.toRows)
private def box30243_5_gram10_right : Option (Grid 12) := box30243_5_gram10_rightRows.map Grid.ofRows
private theorem box30243_5_gram10_right_eq : splitChild? row30243Orientation.signs box30243_5_gram6_right 0 0 1 3 (49492915048823) true = box30243_5_gram10_right := by decide +kernel

private def box30243_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_5_gram10_left.bind (run row30243Orientation.signs 13 0x9143938191439381914393819143817593848453715354316130))).map Grid.toRows)
private def box30243_5_gram11_run0 : Option (Grid 12) := box30243_5_gram11_run0Rows.map Grid.ofRows
private theorem box30243_5_gram11_run0_eq : (box30243_5_gram10_left.bind (run row30243Orientation.signs 13 0x9143938191439381914393819143817593848453715354316130)) = box30243_5_gram11_run0 := by decide +kernel

private theorem box30243_5_gram11_run : box30243_5_gram10_left.bind (run row30243Orientation.signs 13 0x9143938191439381914393819143817593848453715354316130) = box30243_5_gram11_run0 :=
  box30243_5_gram11_run0_eq

private def box30243_5_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_5_gram11_run0 0 0 3 4 (36738503845781) false).map Grid.toRows)
private def box30243_5_gram11_left : Option (Grid 12) := box30243_5_gram11_leftRows.map Grid.ofRows
private theorem box30243_5_gram11_left_eq : splitChild? row30243Orientation.signs box30243_5_gram11_run0 0 0 3 4 (36738503845781) false = box30243_5_gram11_left := by decide +kernel

private def box30243_5_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_5_gram11_run0 0 0 3 4 (36738503845781) true).map Grid.toRows)
private def box30243_5_gram11_right : Option (Grid 12) := box30243_5_gram11_rightRows.map Grid.ofRows
private theorem box30243_5_gram11_right_eq : splitChild? row30243Orientation.signs box30243_5_gram11_run0 0 0 3 4 (36738503845781) true = box30243_5_gram11_right := by decide +kernel

private def box30243_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_5_gram11_left.bind (run row30243Orientation.signs 20 0xa198a197a9b6963196baa6b9a9b69143a981a68196819381963161a8a174a1547453914393815431))).map Grid.toRows)
private def box30243_5_gram12_run0 : Option (Grid 12) := box30243_5_gram12_run0Rows.map Grid.ofRows
private theorem box30243_5_gram12_run0_eq : (box30243_5_gram11_left.bind (run row30243Orientation.signs 20 0xa198a197a9b6963196baa6b9a9b69143a981a68196819381963161a8a174a1547453914393815431)) = box30243_5_gram12_run0 := by decide +kernel

private theorem box30243_5_gram12_run : box30243_5_gram11_left.bind (run row30243Orientation.signs 20 0xa198a197a9b6963196baa6b9a9b69143a981a68196819381963161a8a174a1547453914393815431) = box30243_5_gram12_run0 :=
  box30243_5_gram12_run0_eq

def box30243_5_gram12 : Tree 12 := .close 20 0xa198a197a9b6963196baa6b9a9b69143a981a68196819381963161a8a174a1547453914393815431
private theorem box30243_5_gram12_checked : box30243_5_gram12.checkToFrom row30243Orientation.signs (fun _ => false) box30243_5_gram11_left = true :=
  Tree.checkToFrom_close_eq box30243_5_gram12_run (by decide +kernel)

private def box30243_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_5_gram11_right.bind (run row30243Orientation.signs 32 0x9631612096baa6b961b9b1a960a8a9b6a186b194a974a973a6819381a04196318631217096baa6b961a8a9b6a186a354a973a573a06391439381963196baa6b961a8a9b6a354914380438491a981a6819381a341963161a8a574a174a154845374539143938154314031))).map Grid.toRows)
private def box30243_5_gram13_run0 : Option (Grid 12) := box30243_5_gram13_run0Rows.map Grid.ofRows
private theorem box30243_5_gram13_run0_eq : (box30243_5_gram11_right.bind (run row30243Orientation.signs 32 0x9631612096baa6b961b9b1a960a8a9b6a186b194a974a973a6819381a04196318631217096baa6b961a8a9b6a186a354a973a573a06391439381963196baa6b961a8a9b6a354914380438491a981a6819381a341963161a8a574a174a154845374539143938154314031)) = box30243_5_gram13_run0 := by decide +kernel

private def box30243_5_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_5_gram13_run0.bind (run row30243Orientation.signs 21 0x9631612096baa6b961b9b1a960a8a9b6a186b194a974a973a6819381a04196318631217096baa6b961a8))).map Grid.toRows)
private def box30243_5_gram13_run32 : Option (Grid 12) := box30243_5_gram13_run32Rows.map Grid.ofRows
private theorem box30243_5_gram13_run32_eq : (box30243_5_gram13_run0.bind (run row30243Orientation.signs 21 0x9631612096baa6b961b9b1a960a8a9b6a186b194a974a973a6819381a04196318631217096baa6b961a8)) = box30243_5_gram13_run32 := by decide +kernel

private theorem box30243_5_gram13_run : box30243_5_gram11_right.bind (run row30243Orientation.signs 53 0x9631612096baa6b961b9b1a960a8a9b6a186b194a974a973a6819381a04196318631217096baa6b961a8a9b6a186a354a973a573a06391439381963196baa6b961a8a9b6a354914380438491a981a6819381a341963161a8a574a174a154845374539143938154314031) = box30243_5_gram13_run32 :=
  run_from_eq row30243Orientation.signs 32 21 0x9631612096baa6b961b9b1a960a8a9b6a186b194a974a973a6819381a04196318631217096baa6b961a8a9b6a186a354a973a573a06391439381963196baa6b961a8a9b6a354914380438491a981a6819381a341963161a8a574a174a154845374539143938154314031 box30243_5_gram13_run0_eq (box30243_5_gram13_run32_eq)

def box30243_5_gram13 : Tree 12 := .close 53 0x9631612096baa6b961b9b1a960a8a9b6a186b194a974a973a6819381a04196318631217096baa6b961a8a9b6a186a354a973a573a06391439381963196baa6b961a8a9b6a354914380438491a981a6819381a341963161a8a574a174a154845374539143938154314031
private theorem box30243_5_gram13_checked : box30243_5_gram13.checkToFrom row30243Orientation.signs (fun _ => false) box30243_5_gram11_right = true :=
  Tree.checkToFrom_close_eq box30243_5_gram13_run (by decide +kernel)

def box30243_5_gram11 : Tree 12 := .split 13 0x9143938191439381914393819143817593848453715354316130 3 4 (36738503845781) box30243_5_gram12 box30243_5_gram13
private theorem box30243_5_gram11_checked : box30243_5_gram11.checkToFrom row30243Orientation.signs (fun _ => false) box30243_5_gram10_left = true :=
  Tree.checkToFrom_split_eq box30243_5_gram11_run box30243_5_gram11_left_eq box30243_5_gram11_right_eq box30243_5_gram12_checked box30243_5_gram13_checked

private def box30243_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_5_gram10_right.bind (run row30243Orientation.signs 32 0xa097a9b696a490a470a4a974a0749072a6819681643174a0a97092706430613064ba40a7a0869285a6738673706376539543904360529381a08190816081a341a041653180315031768082706130b497a18681759184a17484537453815371536153605350435431803140316130))).map Grid.toRows)
private def box30243_5_gram14_run0 : Option (Grid 12) := box30243_5_gram14_run0Rows.map Grid.ofRows
private theorem box30243_5_gram14_run0_eq : (box30243_5_gram10_right.bind (run row30243Orientation.signs 32 0xa097a9b696a490a470a4a974a0749072a6819681643174a0a97092706430613064ba40a7a0869285a6738673706376539543904360529381a08190816081a341a041653180315031768082706130b497a18681759184a17484537453815371536153605350435431803140316130)) = box30243_5_gram14_run0 := by decide +kernel

private def box30243_5_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_5_gram14_run0.bind (run row30243Orientation.signs 23 0xa097a9b696a490a470a4a974a0749072a6819681643174a0a97092706430613064ba40a7a0869285a67386737063))).map Grid.toRows)
private def box30243_5_gram14_run32 : Option (Grid 12) := box30243_5_gram14_run32Rows.map Grid.ofRows
private theorem box30243_5_gram14_run32_eq : (box30243_5_gram14_run0.bind (run row30243Orientation.signs 23 0xa097a9b696a490a470a4a974a0749072a6819681643174a0a97092706430613064ba40a7a0869285a67386737063)) = box30243_5_gram14_run32 := by decide +kernel

private theorem box30243_5_gram14_run : box30243_5_gram10_right.bind (run row30243Orientation.signs 55 0xa097a9b696a490a470a4a974a0749072a6819681643174a0a97092706430613064ba40a7a0869285a6738673706376539543904360529381a08190816081a341a041653180315031768082706130b497a18681759184a17484537453815371536153605350435431803140316130) = box30243_5_gram14_run32 :=
  run_from_eq row30243Orientation.signs 32 23 0xa097a9b696a490a470a4a974a0749072a6819681643174a0a97092706430613064ba40a7a0869285a6738673706376539543904360529381a08190816081a341a041653180315031768082706130b497a18681759184a17484537453815371536153605350435431803140316130 box30243_5_gram14_run0_eq (box30243_5_gram14_run32_eq)

def box30243_5_gram14 : Tree 12 := .close 55 0xa097a9b696a490a470a4a974a0749072a6819681643174a0a97092706430613064ba40a7a0869285a6738673706376539543904360529381a08190816081a341a041653180315031768082706130b497a18681759184a17484537453815371536153605350435431803140316130
private theorem box30243_5_gram14_checked : box30243_5_gram14.checkToFrom row30243Orientation.signs (fun _ => false) box30243_5_gram10_right = true :=
  Tree.checkToFrom_close_eq box30243_5_gram14_run (by decide +kernel)

def box30243_5_gram10 : Tree 12 := .split 0 0x0 1 3 (49492915048823) box30243_5_gram11 box30243_5_gram14
private theorem box30243_5_gram10_checked : box30243_5_gram10.checkToFrom row30243Orientation.signs (fun _ => false) box30243_5_gram6_right = true :=
  Tree.checkToFrom_split_eq box30243_5_gram10_run box30243_5_gram10_left_eq box30243_5_gram10_right_eq box30243_5_gram11_checked box30243_5_gram14_checked

def box30243_5_gram6 : Tree 12 := .split 4 0x8175715371835431 3 4 (17931171097522) box30243_5_gram7 box30243_5_gram10
private theorem box30243_5_gram6_checked : box30243_5_gram6.checkToFrom row30243Orientation.signs (fun _ => false) box30243_5_gram5_left = true :=
  Tree.checkToFrom_split_eq box30243_5_gram6_run box30243_5_gram6_left_eq box30243_5_gram6_right_eq box30243_5_gram7_checked box30243_5_gram10_checked

private def box30243_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_5_gram5_right.bind (run row30243Orientation.signs 11 0x53626531613032103165215360326531613021303210))).map Grid.toRows)
private def box30243_5_gram15_run0 : Option (Grid 12) := box30243_5_gram15_run0Rows.map Grid.ofRows
private theorem box30243_5_gram15_run0_eq : (box30243_5_gram5_right.bind (run row30243Orientation.signs 11 0x53626531613032103165215360326531613021303210)) = box30243_5_gram15_run0 := by decide +kernel

private theorem box30243_5_gram15_run : box30243_5_gram5_right.bind (run row30243Orientation.signs 11 0x53626531613032103165215360326531613021303210) = box30243_5_gram15_run0 :=
  box30243_5_gram15_run0_eq

def box30243_5_gram15 : Tree 12 := .close 11 0x53626531613032103165215360326531613021303210
private theorem box30243_5_gram15_checked : box30243_5_gram15.checkToFrom row30243Orientation.signs (fun _ => false) box30243_5_gram5_right = true :=
  Tree.checkToFrom_close_eq box30243_5_gram15_run (by decide +kernel)

def box30243_5_gram5 : Tree 12 := .split 0 0x0 1 3 (80002275859960) box30243_5_gram6 box30243_5_gram15
private theorem box30243_5_gram5_checked : box30243_5_gram5.checkToFrom row30243Orientation.signs (fun _ => false) box30243_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box30243_5_gram5_run box30243_5_gram5_left_eq box30243_5_gram5_right_eq box30243_5_gram6_checked box30243_5_gram15_checked

def box30243_5_gram1 : Tree 12 := .split 0 0x0 3 4 (-19683494398995) box30243_5_gram2 box30243_5_gram5
private theorem box30243_5_gram1_checked : box30243_5_gram1.checkToFrom row30243Orientation.signs (fun _ => false) box30243_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box30243_5_gram1_run box30243_5_gram1_left_eq box30243_5_gram1_right_eq box30243_5_gram2_checked box30243_5_gram5_checked

private theorem box30243_5_gram16_run : box30243_5_gram0_right.bind (run row30243Orientation.signs 0 0x0) = box30243_5_gram0_right :=
  run_from_zero row30243Orientation.signs 0 box30243_5_gram0_right

private def box30243_5_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_5_gram0_right 0 0 3 4 (130775167587075) false).map Grid.toRows)
private def box30243_5_gram16_left : Option (Grid 12) := box30243_5_gram16_leftRows.map Grid.ofRows
private theorem box30243_5_gram16_left_eq : splitChild? row30243Orientation.signs box30243_5_gram0_right 0 0 3 4 (130775167587075) false = box30243_5_gram16_left := by decide +kernel

private def box30243_5_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_5_gram0_right 0 0 3 4 (130775167587075) true).map Grid.toRows)
private def box30243_5_gram16_right : Option (Grid 12) := box30243_5_gram16_rightRows.map Grid.ofRows
private theorem box30243_5_gram16_right_eq : splitChild? row30243Orientation.signs box30243_5_gram0_right 0 0 3 4 (130775167587075) true = box30243_5_gram16_right := by decide +kernel

private theorem box30243_5_gram17_run : box30243_5_gram16_left.bind (run row30243Orientation.signs 0 0x0) = box30243_5_gram16_left :=
  run_from_zero row30243Orientation.signs 0 box30243_5_gram16_left

private def box30243_5_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_5_gram16_left 0 0 1 3 (80002275859960) false).map Grid.toRows)
private def box30243_5_gram17_left : Option (Grid 12) := box30243_5_gram17_leftRows.map Grid.ofRows
private theorem box30243_5_gram17_left_eq : splitChild? row30243Orientation.signs box30243_5_gram16_left 0 0 1 3 (80002275859960) false = box30243_5_gram17_left := by decide +kernel

private def box30243_5_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_5_gram16_left 0 0 1 3 (80002275859960) true).map Grid.toRows)
private def box30243_5_gram17_right : Option (Grid 12) := box30243_5_gram17_rightRows.map Grid.ofRows
private theorem box30243_5_gram17_right_eq : splitChild? row30243Orientation.signs box30243_5_gram16_left 0 0 1 3 (80002275859960) true = box30243_5_gram17_right := by decide +kernel

private def box30243_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_5_gram17_left.bind (run row30243Orientation.signs 3 0x817571537183))).map Grid.toRows)
private def box30243_5_gram18_run0 : Option (Grid 12) := box30243_5_gram18_run0Rows.map Grid.ofRows
private theorem box30243_5_gram18_run0_eq : (box30243_5_gram17_left.bind (run row30243Orientation.signs 3 0x817571537183)) = box30243_5_gram18_run0 := by decide +kernel

private theorem box30243_5_gram18_run : box30243_5_gram17_left.bind (run row30243Orientation.signs 3 0x817571537183) = box30243_5_gram18_run0 :=
  box30243_5_gram18_run0_eq

private def box30243_5_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_5_gram18_run0 0 0 3 4 (93160502090557) false).map Grid.toRows)
private def box30243_5_gram18_left : Option (Grid 12) := box30243_5_gram18_leftRows.map Grid.ofRows
private theorem box30243_5_gram18_left_eq : splitChild? row30243Orientation.signs box30243_5_gram18_run0 0 0 3 4 (93160502090557) false = box30243_5_gram18_left := by decide +kernel

private def box30243_5_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_5_gram18_run0 0 0 3 4 (93160502090557) true).map Grid.toRows)
private def box30243_5_gram18_right : Option (Grid 12) := box30243_5_gram18_rightRows.map Grid.ofRows
private theorem box30243_5_gram18_right_eq : splitChild? row30243Orientation.signs box30243_5_gram18_run0 0 0 3 4 (93160502090557) true = box30243_5_gram18_right := by decide +kernel

private theorem box30243_5_gram19_run : box30243_5_gram18_left.bind (run row30243Orientation.signs 0 0x0) = box30243_5_gram18_left :=
  run_from_zero row30243Orientation.signs 0 box30243_5_gram18_left

private def box30243_5_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_5_gram18_left 0 0 1 3 (49492915048823) false).map Grid.toRows)
private def box30243_5_gram19_left : Option (Grid 12) := box30243_5_gram19_leftRows.map Grid.ofRows
private theorem box30243_5_gram19_left_eq : splitChild? row30243Orientation.signs box30243_5_gram18_left 0 0 1 3 (49492915048823) false = box30243_5_gram19_left := by decide +kernel

private def box30243_5_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_5_gram18_left 0 0 1 3 (49492915048823) true).map Grid.toRows)
private def box30243_5_gram19_right : Option (Grid 12) := box30243_5_gram19_rightRows.map Grid.ofRows
private theorem box30243_5_gram19_right_eq : splitChild? row30243Orientation.signs box30243_5_gram18_left 0 0 1 3 (49492915048823) true = box30243_5_gram19_right := by decide +kernel

private def box30243_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_5_gram19_left.bind (run row30243Orientation.signs 10 0x9381914393819143938191439381817571539143))).map Grid.toRows)
private def box30243_5_gram20_run0 : Option (Grid 12) := box30243_5_gram20_run0Rows.map Grid.ofRows
private theorem box30243_5_gram20_run0_eq : (box30243_5_gram19_left.bind (run row30243Orientation.signs 10 0x9381914393819143938191439381817571539143)) = box30243_5_gram20_run0 := by decide +kernel

private theorem box30243_5_gram20_run : box30243_5_gram19_left.bind (run row30243Orientation.signs 10 0x9381914393819143938191439381817571539143) = box30243_5_gram20_run0 :=
  box30243_5_gram20_run0_eq

private def box30243_5_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_5_gram20_run0 0 0 3 4 (74353169342298) false).map Grid.toRows)
private def box30243_5_gram20_left : Option (Grid 12) := box30243_5_gram20_leftRows.map Grid.ofRows
private theorem box30243_5_gram20_left_eq : splitChild? row30243Orientation.signs box30243_5_gram20_run0 0 0 3 4 (74353169342298) false = box30243_5_gram20_left := by decide +kernel

private def box30243_5_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_5_gram20_run0 0 0 3 4 (74353169342298) true).map Grid.toRows)
private def box30243_5_gram20_right : Option (Grid 12) := box30243_5_gram20_rightRows.map Grid.ofRows
private theorem box30243_5_gram20_right_eq : splitChild? row30243Orientation.signs box30243_5_gram20_run0 0 0 3 4 (74353169342298) true = box30243_5_gram20_right := by decide +kernel

private def box30243_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_5_gram20_left.bind (run row30243Orientation.signs 16 0x9143938191439381a354914393816430a574a174745360539143504354314031))).map Grid.toRows)
private def box30243_5_gram21_run0 : Option (Grid 12) := box30243_5_gram21_run0Rows.map Grid.ofRows
private theorem box30243_5_gram21_run0_eq : (box30243_5_gram20_left.bind (run row30243Orientation.signs 16 0x9143938191439381a354914393816430a574a174745360539143504354314031)) = box30243_5_gram21_run0 := by decide +kernel

private theorem box30243_5_gram21_run : box30243_5_gram20_left.bind (run row30243Orientation.signs 16 0x9143938191439381a354914393816430a574a174745360539143504354314031) = box30243_5_gram21_run0 :=
  box30243_5_gram21_run0_eq

private def box30243_5_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_5_gram21_run0 0 0 1 3 (34238234643254) false).map Grid.toRows)
private def box30243_5_gram21_left : Option (Grid 12) := box30243_5_gram21_leftRows.map Grid.ofRows
private theorem box30243_5_gram21_left_eq : splitChild? row30243Orientation.signs box30243_5_gram21_run0 0 0 1 3 (34238234643254) false = box30243_5_gram21_left := by decide +kernel

private def box30243_5_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_5_gram21_run0 0 0 1 3 (34238234643254) true).map Grid.toRows)
private def box30243_5_gram21_right : Option (Grid 12) := box30243_5_gram21_rightRows.map Grid.ofRows
private theorem box30243_5_gram21_right_eq : splitChild? row30243Orientation.signs box30243_5_gram21_run0 0 0 1 3 (34238234643254) true = box30243_5_gram21_right := by decide +kernel

private def box30243_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_5_gram21_left.bind (run row30243Orientation.signs 32 0x9163615391436143654293819341643154314270421096ba64baa6b9b4a8a9b681753194a97470939783a9739753845374537153954391439043a68193819341904196318631543140316130))).map Grid.toRows)
private def box30243_5_gram22_run0 : Option (Grid 12) := box30243_5_gram22_run0Rows.map Grid.ofRows
private theorem box30243_5_gram22_run0_eq : (box30243_5_gram21_left.bind (run row30243Orientation.signs 32 0x9163615391436143654293819341643154314270421096ba64baa6b9b4a8a9b681753194a97470939783a9739753845374537153954391439043a68193819341904196318631543140316130)) = box30243_5_gram22_run0 := by decide +kernel

private def box30243_5_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_5_gram22_run0.bind (run row30243Orientation.signs 6 0x916361539143614365429381))).map Grid.toRows)
private def box30243_5_gram22_run32 : Option (Grid 12) := box30243_5_gram22_run32Rows.map Grid.ofRows
private theorem box30243_5_gram22_run32_eq : (box30243_5_gram22_run0.bind (run row30243Orientation.signs 6 0x916361539143614365429381)) = box30243_5_gram22_run32 := by decide +kernel

private theorem box30243_5_gram22_run : box30243_5_gram21_left.bind (run row30243Orientation.signs 38 0x9163615391436143654293819341643154314270421096ba64baa6b9b4a8a9b681753194a97470939783a9739753845374537153954391439043a68193819341904196318631543140316130) = box30243_5_gram22_run32 :=
  run_from_eq row30243Orientation.signs 32 6 0x9163615391436143654293819341643154314270421096ba64baa6b9b4a8a9b681753194a97470939783a9739753845374537153954391439043a68193819341904196318631543140316130 box30243_5_gram22_run0_eq (box30243_5_gram22_run32_eq)

def box30243_5_gram22 : Tree 12 := .close 38 0x9163615391436143654293819341643154314270421096ba64baa6b9b4a8a9b681753194a97470939783a9739753845374537153954391439043a68193819341904196318631543140316130
private theorem box30243_5_gram22_checked : box30243_5_gram22.checkToFrom row30243Orientation.signs (fun _ => false) box30243_5_gram21_left = true :=
  Tree.checkToFrom_close_eq box30243_5_gram22_run (by decide +kernel)

private def box30243_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_5_gram21_right.bind (run row30243Orientation.signs 22 0x61b9b1a9b198a197a9b6a18697858175a973a673967386737653715376439543914393819531653164316130))).map Grid.toRows)
private def box30243_5_gram23_run0 : Option (Grid 12) := box30243_5_gram23_run0Rows.map Grid.ofRows
private theorem box30243_5_gram23_run0_eq : (box30243_5_gram21_right.bind (run row30243Orientation.signs 22 0x61b9b1a9b198a197a9b6a18697858175a973a673967386737653715376439543914393819531653164316130)) = box30243_5_gram23_run0 := by decide +kernel

private theorem box30243_5_gram23_run : box30243_5_gram21_right.bind (run row30243Orientation.signs 22 0x61b9b1a9b198a197a9b6a18697858175a973a673967386737653715376439543914393819531653164316130) = box30243_5_gram23_run0 :=
  box30243_5_gram23_run0_eq

def box30243_5_gram23 : Tree 12 := .close 22 0x61b9b1a9b198a197a9b6a18697858175a973a673967386737653715376439543914393819531653164316130
private theorem box30243_5_gram23_checked : box30243_5_gram23.checkToFrom row30243Orientation.signs (fun _ => false) box30243_5_gram21_right = true :=
  Tree.checkToFrom_close_eq box30243_5_gram23_run (by decide +kernel)

def box30243_5_gram21 : Tree 12 := .split 16 0x9143938191439381a354914393816430a574a174745360539143504354314031 1 3 (34238234643254) box30243_5_gram22 box30243_5_gram23
private theorem box30243_5_gram21_checked : box30243_5_gram21.checkToFrom row30243Orientation.signs (fun _ => false) box30243_5_gram20_left = true :=
  Tree.checkToFrom_split_eq box30243_5_gram21_run box30243_5_gram21_left_eq box30243_5_gram21_right_eq box30243_5_gram22_checked box30243_5_gram23_checked

private def box30243_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_5_gram20_right.bind (run row30243Orientation.signs 32 0xa197a9b69785a194a974978395837483a97396737453715395438491a681a381934196315431613097859385a39481943194a1749583845374536053954391435043934154314031))).map Grid.toRows)
private def box30243_5_gram24_run0 : Option (Grid 12) := box30243_5_gram24_run0Rows.map Grid.ofRows
private theorem box30243_5_gram24_run0_eq : (box30243_5_gram20_right.bind (run row30243Orientation.signs 32 0xa197a9b69785a194a974978395837483a97396737453715395438491a681a381934196315431613097859385a39481943194a1749583845374536053954391435043934154314031)) = box30243_5_gram24_run0 := by decide +kernel

private def box30243_5_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_5_gram24_run0.bind (run row30243Orientation.signs 4 0xa197a9b69785a194))).map Grid.toRows)
private def box30243_5_gram24_run32 : Option (Grid 12) := box30243_5_gram24_run32Rows.map Grid.ofRows
private theorem box30243_5_gram24_run32_eq : (box30243_5_gram24_run0.bind (run row30243Orientation.signs 4 0xa197a9b69785a194)) = box30243_5_gram24_run32 := by decide +kernel

private theorem box30243_5_gram24_run : box30243_5_gram20_right.bind (run row30243Orientation.signs 36 0xa197a9b69785a194a974978395837483a97396737453715395438491a681a381934196315431613097859385a39481943194a1749583845374536053954391435043934154314031) = box30243_5_gram24_run32 :=
  run_from_eq row30243Orientation.signs 32 4 0xa197a9b69785a194a974978395837483a97396737453715395438491a681a381934196315431613097859385a39481943194a1749583845374536053954391435043934154314031 box30243_5_gram24_run0_eq (box30243_5_gram24_run32_eq)

def box30243_5_gram24 : Tree 12 := .close 36 0xa197a9b69785a194a974978395837483a97396737453715395438491a681a381934196315431613097859385a39481943194a1749583845374536053954391435043934154314031
private theorem box30243_5_gram24_checked : box30243_5_gram24.checkToFrom row30243Orientation.signs (fun _ => false) box30243_5_gram20_right = true :=
  Tree.checkToFrom_close_eq box30243_5_gram24_run (by decide +kernel)

def box30243_5_gram20 : Tree 12 := .split 10 0x9381914393819143938191439381817571539143 3 4 (74353169342298) box30243_5_gram21 box30243_5_gram24
private theorem box30243_5_gram20_checked : box30243_5_gram20.checkToFrom row30243Orientation.signs (fun _ => false) box30243_5_gram19_left = true :=
  Tree.checkToFrom_split_eq box30243_5_gram20_run box30243_5_gram20_left_eq box30243_5_gram20_right_eq box30243_5_gram21_checked box30243_5_gram24_checked

private def box30243_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_5_gram19_right.bind (run row30243Orientation.signs 29 0x86b9867376539681b86165316130b1a8a186b1948673765391436052768193816081503181759384845371536153504365315431803140316130))).map Grid.toRows)
private def box30243_5_gram25_run0 : Option (Grid 12) := box30243_5_gram25_run0Rows.map Grid.ofRows
private theorem box30243_5_gram25_run0_eq : (box30243_5_gram19_right.bind (run row30243Orientation.signs 29 0x86b9867376539681b86165316130b1a8a186b1948673765391436052768193816081503181759384845371536153504365315431803140316130)) = box30243_5_gram25_run0 := by decide +kernel

private theorem box30243_5_gram25_run : box30243_5_gram19_right.bind (run row30243Orientation.signs 29 0x86b9867376539681b86165316130b1a8a186b1948673765391436052768193816081503181759384845371536153504365315431803140316130) = box30243_5_gram25_run0 :=
  box30243_5_gram25_run0_eq

def box30243_5_gram25 : Tree 12 := .close 29 0x86b9867376539681b86165316130b1a8a186b1948673765391436052768193816081503181759384845371536153504365315431803140316130
private theorem box30243_5_gram25_checked : box30243_5_gram25.checkToFrom row30243Orientation.signs (fun _ => false) box30243_5_gram19_right = true :=
  Tree.checkToFrom_close_eq box30243_5_gram25_run (by decide +kernel)

def box30243_5_gram19 : Tree 12 := .split 0 0x0 1 3 (49492915048823) box30243_5_gram20 box30243_5_gram25
private theorem box30243_5_gram19_checked : box30243_5_gram19.checkToFrom row30243Orientation.signs (fun _ => false) box30243_5_gram18_left = true :=
  Tree.checkToFrom_split_eq box30243_5_gram19_run box30243_5_gram19_left_eq box30243_5_gram19_right_eq box30243_5_gram20_checked box30243_5_gram25_checked

private def box30243_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_5_gram18_right.bind (run row30243Orientation.signs 4 0x9184548384538431))).map Grid.toRows)
private def box30243_5_gram26_run0 : Option (Grid 12) := box30243_5_gram26_run0Rows.map Grid.ofRows
private theorem box30243_5_gram26_run0_eq : (box30243_5_gram18_right.bind (run row30243Orientation.signs 4 0x9184548384538431)) = box30243_5_gram26_run0 := by decide +kernel

private theorem box30243_5_gram26_run : box30243_5_gram18_right.bind (run row30243Orientation.signs 4 0x9184548384538431) = box30243_5_gram26_run0 :=
  box30243_5_gram26_run0_eq

private def box30243_5_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_5_gram26_run0 0 0 1 3 (49492915048823) false).map Grid.toRows)
private def box30243_5_gram26_left : Option (Grid 12) := box30243_5_gram26_leftRows.map Grid.ofRows
private theorem box30243_5_gram26_left_eq : splitChild? row30243Orientation.signs box30243_5_gram26_run0 0 0 1 3 (49492915048823) false = box30243_5_gram26_left := by decide +kernel

private def box30243_5_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_5_gram26_run0 0 0 1 3 (49492915048823) true).map Grid.toRows)
private def box30243_5_gram26_right : Option (Grid 12) := box30243_5_gram26_rightRows.map Grid.ofRows
private theorem box30243_5_gram26_right_eq : splitChild? row30243Orientation.signs box30243_5_gram26_run0 0 0 1 3 (49492915048823) true = box30243_5_gram26_right := by decide +kernel

private def box30243_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_5_gram26_left.bind (run row30243Orientation.signs 9 0x319491839381934191439381934191439381))).map Grid.toRows)
private def box30243_5_gram27_run0 : Option (Grid 12) := box30243_5_gram27_run0Rows.map Grid.ofRows
private theorem box30243_5_gram27_run0_eq : (box30243_5_gram26_left.bind (run row30243Orientation.signs 9 0x319491839381934191439381934191439381)) = box30243_5_gram27_run0 := by decide +kernel

private theorem box30243_5_gram27_run : box30243_5_gram26_left.bind (run row30243Orientation.signs 9 0x319491839381934191439381934191439381) = box30243_5_gram27_run0 :=
  box30243_5_gram27_run0_eq

def box30243_5_gram27 : Tree 12 := .close 9 0x319491839381934191439381934191439381
private theorem box30243_5_gram27_checked : box30243_5_gram27.checkToFrom row30243Orientation.signs (fun _ => false) box30243_5_gram26_left = true :=
  Tree.checkToFrom_close_eq box30243_5_gram27_run (by decide +kernel)

private def box30243_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_5_gram26_right.bind (run row30243Orientation.signs 32 0x61b9b1a991a8b198a197a9b691a49673a68196819381b8619341a9706130b1a8a9b6a186a086b194967386737063765391436052a681968176819381a081908160819341a0416531503161305087a186817591746083745371535431803140316130))).map Grid.toRows)
private def box30243_5_gram28_run0 : Option (Grid 12) := box30243_5_gram28_run0Rows.map Grid.ofRows
private theorem box30243_5_gram28_run0_eq : (box30243_5_gram26_right.bind (run row30243Orientation.signs 32 0x61b9b1a991a8b198a197a9b691a49673a68196819381b8619341a9706130b1a8a9b6a186a086b194967386737063765391436052a681968176819381a081908160819341a0416531503161305087a186817591746083745371535431803140316130)) = box30243_5_gram28_run0 := by decide +kernel

private def box30243_5_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_5_gram28_run0.bind (run row30243Orientation.signs 17 0x61b9b1a991a8b198a197a9b691a49673a68196819381b8619341a9706130b1a8a9b6))).map Grid.toRows)
private def box30243_5_gram28_run32 : Option (Grid 12) := box30243_5_gram28_run32Rows.map Grid.ofRows
private theorem box30243_5_gram28_run32_eq : (box30243_5_gram28_run0.bind (run row30243Orientation.signs 17 0x61b9b1a991a8b198a197a9b691a49673a68196819381b8619341a9706130b1a8a9b6)) = box30243_5_gram28_run32 := by decide +kernel

private theorem box30243_5_gram28_run : box30243_5_gram26_right.bind (run row30243Orientation.signs 49 0x61b9b1a991a8b198a197a9b691a49673a68196819381b8619341a9706130b1a8a9b6a186a086b194967386737063765391436052a681968176819381a081908160819341a0416531503161305087a186817591746083745371535431803140316130) = box30243_5_gram28_run32 :=
  run_from_eq row30243Orientation.signs 32 17 0x61b9b1a991a8b198a197a9b691a49673a68196819381b8619341a9706130b1a8a9b6a186a086b194967386737063765391436052a681968176819381a081908160819341a0416531503161305087a186817591746083745371535431803140316130 box30243_5_gram28_run0_eq (box30243_5_gram28_run32_eq)

def box30243_5_gram28 : Tree 12 := .close 49 0x61b9b1a991a8b198a197a9b691a49673a68196819381b8619341a9706130b1a8a9b6a186a086b194967386737063765391436052a681968176819381a081908160819341a0416531503161305087a186817591746083745371535431803140316130
private theorem box30243_5_gram28_checked : box30243_5_gram28.checkToFrom row30243Orientation.signs (fun _ => false) box30243_5_gram26_right = true :=
  Tree.checkToFrom_close_eq box30243_5_gram28_run (by decide +kernel)

def box30243_5_gram26 : Tree 12 := .split 4 0x9184548384538431 1 3 (49492915048823) box30243_5_gram27 box30243_5_gram28
private theorem box30243_5_gram26_checked : box30243_5_gram26.checkToFrom row30243Orientation.signs (fun _ => false) box30243_5_gram18_right = true :=
  Tree.checkToFrom_split_eq box30243_5_gram26_run box30243_5_gram26_left_eq box30243_5_gram26_right_eq box30243_5_gram27_checked box30243_5_gram28_checked

def box30243_5_gram18 : Tree 12 := .split 3 0x817571537183 3 4 (93160502090557) box30243_5_gram19 box30243_5_gram26
private theorem box30243_5_gram18_checked : box30243_5_gram18.checkToFrom row30243Orientation.signs (fun _ => false) box30243_5_gram17_left = true :=
  Tree.checkToFrom_split_eq box30243_5_gram18_run box30243_5_gram18_left_eq box30243_5_gram18_right_eq box30243_5_gram19_checked box30243_5_gram26_checked

private def box30243_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_5_gram17_right.bind (run row30243Orientation.signs 11 0x53626531613032103165215360326531613021303210))).map Grid.toRows)
private def box30243_5_gram29_run0 : Option (Grid 12) := box30243_5_gram29_run0Rows.map Grid.ofRows
private theorem box30243_5_gram29_run0_eq : (box30243_5_gram17_right.bind (run row30243Orientation.signs 11 0x53626531613032103165215360326531613021303210)) = box30243_5_gram29_run0 := by decide +kernel

private theorem box30243_5_gram29_run : box30243_5_gram17_right.bind (run row30243Orientation.signs 11 0x53626531613032103165215360326531613021303210) = box30243_5_gram29_run0 :=
  box30243_5_gram29_run0_eq

def box30243_5_gram29 : Tree 12 := .close 11 0x53626531613032103165215360326531613021303210
private theorem box30243_5_gram29_checked : box30243_5_gram29.checkToFrom row30243Orientation.signs (fun _ => false) box30243_5_gram17_right = true :=
  Tree.checkToFrom_close_eq box30243_5_gram29_run (by decide +kernel)

def box30243_5_gram17 : Tree 12 := .split 0 0x0 1 3 (80002275859960) box30243_5_gram18 box30243_5_gram29
private theorem box30243_5_gram17_checked : box30243_5_gram17.checkToFrom row30243Orientation.signs (fun _ => false) box30243_5_gram16_left = true :=
  Tree.checkToFrom_split_eq box30243_5_gram17_run box30243_5_gram17_left_eq box30243_5_gram17_right_eq box30243_5_gram18_checked box30243_5_gram29_checked

private theorem box30243_5_gram30_run : box30243_5_gram16_right.bind (run row30243Orientation.signs 0 0x0) = box30243_5_gram16_right :=
  run_from_zero row30243Orientation.signs 0 box30243_5_gram16_right

private def box30243_5_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_5_gram16_right 0 0 1 3 (80002275859960) false).map Grid.toRows)
private def box30243_5_gram30_left : Option (Grid 12) := box30243_5_gram30_leftRows.map Grid.ofRows
private theorem box30243_5_gram30_left_eq : splitChild? row30243Orientation.signs box30243_5_gram16_right 0 0 1 3 (80002275859960) false = box30243_5_gram30_left := by decide +kernel

private def box30243_5_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_5_gram16_right 0 0 1 3 (80002275859960) true).map Grid.toRows)
private def box30243_5_gram30_right : Option (Grid 12) := box30243_5_gram30_rightRows.map Grid.ofRows
private theorem box30243_5_gram30_right_eq : splitChild? row30243Orientation.signs box30243_5_gram16_right 0 0 1 3 (80002275859960) true = box30243_5_gram30_right := by decide +kernel

private def box30243_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_5_gram30_left.bind (run row30243Orientation.signs 3 0x918471537183))).map Grid.toRows)
private def box30243_5_gram31_run0 : Option (Grid 12) := box30243_5_gram31_run0Rows.map Grid.ofRows
private theorem box30243_5_gram31_run0_eq : (box30243_5_gram30_left.bind (run row30243Orientation.signs 3 0x918471537183)) = box30243_5_gram31_run0 := by decide +kernel

private theorem box30243_5_gram31_run : box30243_5_gram30_left.bind (run row30243Orientation.signs 3 0x918471537183) = box30243_5_gram31_run0 :=
  box30243_5_gram31_run0_eq

private def box30243_5_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_5_gram31_run0 0 0 3 4 (168389833083592) false).map Grid.toRows)
private def box30243_5_gram31_left : Option (Grid 12) := box30243_5_gram31_leftRows.map Grid.ofRows
private theorem box30243_5_gram31_left_eq : splitChild? row30243Orientation.signs box30243_5_gram31_run0 0 0 3 4 (168389833083592) false = box30243_5_gram31_left := by decide +kernel

private def box30243_5_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_5_gram31_run0 0 0 3 4 (168389833083592) true).map Grid.toRows)
private def box30243_5_gram31_right : Option (Grid 12) := box30243_5_gram31_rightRows.map Grid.ofRows
private theorem box30243_5_gram31_right_eq : splitChild? row30243Orientation.signs box30243_5_gram31_run0 0 0 3 4 (168389833083592) true = box30243_5_gram31_right := by decide +kernel

private def box30243_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_5_gram31_left.bind (run row30243Orientation.signs 5 0x54719184748384538431))).map Grid.toRows)
private def box30243_5_gram32_run0 : Option (Grid 12) := box30243_5_gram32_run0Rows.map Grid.ofRows
private theorem box30243_5_gram32_run0_eq : (box30243_5_gram31_left.bind (run row30243Orientation.signs 5 0x54719184748384538431)) = box30243_5_gram32_run0 := by decide +kernel

private theorem box30243_5_gram32_run : box30243_5_gram31_left.bind (run row30243Orientation.signs 5 0x54719184748384538431) = box30243_5_gram32_run0 :=
  box30243_5_gram32_run0_eq

private def box30243_5_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_5_gram32_run0 0 0 1 3 (49492915048823) false).map Grid.toRows)
private def box30243_5_gram32_left : Option (Grid 12) := box30243_5_gram32_leftRows.map Grid.ofRows
private theorem box30243_5_gram32_left_eq : splitChild? row30243Orientation.signs box30243_5_gram32_run0 0 0 1 3 (49492915048823) false = box30243_5_gram32_left := by decide +kernel

private def box30243_5_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_5_gram32_run0 0 0 1 3 (49492915048823) true).map Grid.toRows)
private def box30243_5_gram32_right : Option (Grid 12) := box30243_5_gram32_rightRows.map Grid.ofRows
private theorem box30243_5_gram32_right_eq : splitChild? row30243Orientation.signs box30243_5_gram32_run0 0 0 1 3 (49492915048823) true = box30243_5_gram32_right := by decide +kernel

private def box30243_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_5_gram32_left.bind (run row30243Orientation.signs 5 0x31949183815393819341))).map Grid.toRows)
private def box30243_5_gram33_run0 : Option (Grid 12) := box30243_5_gram33_run0Rows.map Grid.ofRows
private theorem box30243_5_gram33_run0_eq : (box30243_5_gram32_left.bind (run row30243Orientation.signs 5 0x31949183815393819341)) = box30243_5_gram33_run0 := by decide +kernel

private theorem box30243_5_gram33_run : box30243_5_gram32_left.bind (run row30243Orientation.signs 5 0x31949183815393819341) = box30243_5_gram33_run0 :=
  box30243_5_gram33_run0_eq

def box30243_5_gram33 : Tree 12 := .close 5 0x31949183815393819341
private theorem box30243_5_gram33_checked : box30243_5_gram33.checkToFrom row30243Orientation.signs (fun _ => false) box30243_5_gram32_left = true :=
  Tree.checkToFrom_close_eq box30243_5_gram33_run (by decide +kernel)

private def box30243_5_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_5_gram32_right.bind (run row30243Orientation.signs 7 0x3194938181759174745371535431))).map Grid.toRows)
private def box30243_5_gram34_run0 : Option (Grid 12) := box30243_5_gram34_run0Rows.map Grid.ofRows
private theorem box30243_5_gram34_run0_eq : (box30243_5_gram32_right.bind (run row30243Orientation.signs 7 0x3194938181759174745371535431)) = box30243_5_gram34_run0 := by decide +kernel

private theorem box30243_5_gram34_run : box30243_5_gram32_right.bind (run row30243Orientation.signs 7 0x3194938181759174745371535431) = box30243_5_gram34_run0 :=
  box30243_5_gram34_run0_eq

def box30243_5_gram34 : Tree 12 := .close 7 0x3194938181759174745371535431
private theorem box30243_5_gram34_checked : box30243_5_gram34.checkToFrom row30243Orientation.signs (fun _ => false) box30243_5_gram32_right = true :=
  Tree.checkToFrom_close_eq box30243_5_gram34_run (by decide +kernel)

def box30243_5_gram32 : Tree 12 := .split 5 0x54719184748384538431 1 3 (49492915048823) box30243_5_gram33 box30243_5_gram34
private theorem box30243_5_gram32_checked : box30243_5_gram32.checkToFrom row30243Orientation.signs (fun _ => false) box30243_5_gram31_left = true :=
  Tree.checkToFrom_split_eq box30243_5_gram32_run box30243_5_gram32_left_eq box30243_5_gram32_right_eq box30243_5_gram33_checked box30243_5_gram34_checked

private def box30243_5_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_5_gram31_right.bind (run row30243Orientation.signs 9 0x319881759374917471547483547354717430))).map Grid.toRows)
private def box30243_5_gram35_run0 : Option (Grid 12) := box30243_5_gram35_run0Rows.map Grid.ofRows
private theorem box30243_5_gram35_run0_eq : (box30243_5_gram31_right.bind (run row30243Orientation.signs 9 0x319881759374917471547483547354717430)) = box30243_5_gram35_run0 := by decide +kernel

private theorem box30243_5_gram35_run : box30243_5_gram31_right.bind (run row30243Orientation.signs 9 0x319881759374917471547483547354717430) = box30243_5_gram35_run0 :=
  box30243_5_gram35_run0_eq

def box30243_5_gram35 : Tree 12 := .close 9 0x319881759374917471547483547354717430
private theorem box30243_5_gram35_checked : box30243_5_gram35.checkToFrom row30243Orientation.signs (fun _ => false) box30243_5_gram31_right = true :=
  Tree.checkToFrom_close_eq box30243_5_gram35_run (by decide +kernel)

def box30243_5_gram31 : Tree 12 := .split 3 0x918471537183 3 4 (168389833083592) box30243_5_gram32 box30243_5_gram35
private theorem box30243_5_gram31_checked : box30243_5_gram31.checkToFrom row30243Orientation.signs (fun _ => false) box30243_5_gram30_left = true :=
  Tree.checkToFrom_split_eq box30243_5_gram31_run box30243_5_gram31_left_eq box30243_5_gram31_right_eq box30243_5_gram32_checked box30243_5_gram35_checked

private def box30243_5_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_5_gram30_right.bind (run row30243Orientation.signs 11 0x53626531613032103165215360326531613021303210))).map Grid.toRows)
private def box30243_5_gram36_run0 : Option (Grid 12) := box30243_5_gram36_run0Rows.map Grid.ofRows
private theorem box30243_5_gram36_run0_eq : (box30243_5_gram30_right.bind (run row30243Orientation.signs 11 0x53626531613032103165215360326531613021303210)) = box30243_5_gram36_run0 := by decide +kernel

private theorem box30243_5_gram36_run : box30243_5_gram30_right.bind (run row30243Orientation.signs 11 0x53626531613032103165215360326531613021303210) = box30243_5_gram36_run0 :=
  box30243_5_gram36_run0_eq

def box30243_5_gram36 : Tree 12 := .close 11 0x53626531613032103165215360326531613021303210
private theorem box30243_5_gram36_checked : box30243_5_gram36.checkToFrom row30243Orientation.signs (fun _ => false) box30243_5_gram30_right = true :=
  Tree.checkToFrom_close_eq box30243_5_gram36_run (by decide +kernel)

def box30243_5_gram30 : Tree 12 := .split 0 0x0 1 3 (80002275859960) box30243_5_gram31 box30243_5_gram36
private theorem box30243_5_gram30_checked : box30243_5_gram30.checkToFrom row30243Orientation.signs (fun _ => false) box30243_5_gram16_right = true :=
  Tree.checkToFrom_split_eq box30243_5_gram30_run box30243_5_gram30_left_eq box30243_5_gram30_right_eq box30243_5_gram31_checked box30243_5_gram36_checked

def box30243_5_gram16 : Tree 12 := .split 0 0x0 3 4 (130775167587075) box30243_5_gram17 box30243_5_gram30
private theorem box30243_5_gram16_checked : box30243_5_gram16.checkToFrom row30243Orientation.signs (fun _ => false) box30243_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box30243_5_gram16_run box30243_5_gram16_left_eq box30243_5_gram16_right_eq box30243_5_gram17_checked box30243_5_gram30_checked

def box30243_5_gram0 : Tree 12 := .split 10 0x2153328782656582826531806153805360534381 3 4 (55545836594040) box30243_5_gram1 box30243_5_gram16
private theorem box30243_5_gram0_checked : box30243_5_gram0.checkToFrom row30243Orientation.signs (fun _ => false) box30243_5_start = true :=
  Tree.checkToFrom_split_eq box30243_5_gram0_run box30243_5_gram0_left_eq box30243_5_gram0_right_eq box30243_5_gram1_checked box30243_5_gram16_checked

def box30243_5 : CoherenceTree 12 := .box box30243_5_gram0

theorem box30243_5_checked : box30243_5.withAngles row30243Pattern row30243Orientation.signs row30243Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30243Pattern) (s := row30243Orientation.signs) (cuts := row30243Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box30243_5_gram0)
    box30243_5_start_eq box30243_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
