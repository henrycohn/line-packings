module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26356Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26356Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26356 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26356_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26356Pattern row26356Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box26356_5_start : Option (Grid 12) := box26356_5_startRows.map Grid.ofRows
private theorem box26356_5_start_eq : (some (angleStart row26356Pattern row26356Cuts (205635062673177, 206004498580110))) = box26356_5_start := by decide +kernel

private def box26356_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_5_start.bind (run row26356Orientation.signs 8 0x86b4549350939153b043904352618531))).map Grid.toRows)
private def box26356_5_gram0_run0 : Option (Grid 12) := box26356_5_gram0_run0Rows.map Grid.ofRows
private theorem box26356_5_gram0_run0_eq : (box26356_5_start.bind (run row26356Orientation.signs 8 0x86b4549350939153b043904352618531)) = box26356_5_gram0_run0 := by decide +kernel

private theorem box26356_5_gram0_run : box26356_5_start.bind (run row26356Orientation.signs 8 0x86b4549350939153b043904352618531) = box26356_5_gram0_run0 :=
  box26356_5_gram0_run0_eq

private def box26356_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_5_gram0_run0 0 0 0 7 (112494026408898) false).map Grid.toRows)
private def box26356_5_gram0_left : Option (Grid 12) := box26356_5_gram0_leftRows.map Grid.ofRows
private theorem box26356_5_gram0_left_eq : splitChild? row26356Orientation.signs box26356_5_gram0_run0 0 0 0 7 (112494026408898) false = box26356_5_gram0_left := by decide +kernel

private def box26356_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_5_gram0_run0 0 0 0 7 (112494026408898) true).map Grid.toRows)
private def box26356_5_gram0_right : Option (Grid 12) := box26356_5_gram0_rightRows.map Grid.ofRows
private theorem box26356_5_gram0_right_eq : splitChild? row26356Orientation.signs box26356_5_gram0_run0 0 0 0 7 (112494026408898) true = box26356_5_gram0_right := by decide +kernel

private theorem box26356_5_gram1_run : box26356_5_gram0_left.bind (run row26356Orientation.signs 0 0x0) = box26356_5_gram0_left :=
  run_from_zero row26356Orientation.signs 0 box26356_5_gram0_left

private def box26356_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_5_gram0_left 0 0 4 7 (-114756288986715) false).map Grid.toRows)
private def box26356_5_gram1_left : Option (Grid 12) := box26356_5_gram1_leftRows.map Grid.ofRows
private theorem box26356_5_gram1_left_eq : splitChild? row26356Orientation.signs box26356_5_gram0_left 0 0 4 7 (-114756288986715) false = box26356_5_gram1_left := by decide +kernel

private def box26356_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_5_gram0_left 0 0 4 7 (-114756288986715) true).map Grid.toRows)
private def box26356_5_gram1_right : Option (Grid 12) := box26356_5_gram1_rightRows.map Grid.ofRows
private theorem box26356_5_gram1_right_eq : splitChild? row26356Orientation.signs box26356_5_gram0_left 0 0 4 7 (-114756288986715) true = box26356_5_gram1_right := by decide +kernel

private def box26356_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_5_gram1_left.bind (run row26356Orientation.signs 21 0x40b880b7b097b08784757094b7848074b054905450735041749073407430541070949053543050737340))).map Grid.toRows)
private def box26356_5_gram2_run0 : Option (Grid 12) := box26356_5_gram2_run0Rows.map Grid.ofRows
private theorem box26356_5_gram2_run0_eq : (box26356_5_gram1_left.bind (run row26356Orientation.signs 21 0x40b880b7b097b08784757094b7848074b054905450735041749073407430541070949053543050737340)) = box26356_5_gram2_run0 := by decide +kernel

private theorem box26356_5_gram2_run : box26356_5_gram1_left.bind (run row26356Orientation.signs 21 0x40b880b7b097b08784757094b7848074b054905450735041749073407430541070949053543050737340) = box26356_5_gram2_run0 :=
  box26356_5_gram2_run0_eq

def box26356_5_gram2 : Tree 12 := .close 21 0x40b880b7b097b08784757094b7848074b054905450735041749073407430541070949053543050737340
private theorem box26356_5_gram2_checked : box26356_5_gram2.checkToFrom row26356Orientation.signs (fun _ => false) box26356_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box26356_5_gram2_run (by decide +kernel)

private def box26356_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_5_gram1_right.bind (run row26356Orientation.signs 3 0x507450415470))).map Grid.toRows)
private def box26356_5_gram3_run0 : Option (Grid 12) := box26356_5_gram3_run0Rows.map Grid.ofRows
private theorem box26356_5_gram3_run0_eq : (box26356_5_gram1_right.bind (run row26356Orientation.signs 3 0x507450415470)) = box26356_5_gram3_run0 := by decide +kernel

private theorem box26356_5_gram3_run : box26356_5_gram1_right.bind (run row26356Orientation.signs 3 0x507450415470) = box26356_5_gram3_run0 :=
  box26356_5_gram3_run0_eq

def box26356_5_gram3 : Tree 12 := .close 3 0x507450415470
private theorem box26356_5_gram3_checked : box26356_5_gram3.checkToFrom row26356Orientation.signs (fun _ => false) box26356_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box26356_5_gram3_run (by decide +kernel)

def box26356_5_gram1 : Tree 12 := .split 0 0x0 4 7 (-114756288986715) box26356_5_gram2 box26356_5_gram3
private theorem box26356_5_gram1_checked : box26356_5_gram1.checkToFrom row26356Orientation.signs (fun _ => false) box26356_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box26356_5_gram1_run box26356_5_gram1_left_eq box26356_5_gram1_right_eq box26356_5_gram2_checked box26356_5_gram3_checked

private theorem box26356_5_gram4_run : box26356_5_gram0_right.bind (run row26356Orientation.signs 0 0x0) = box26356_5_gram0_right :=
  run_from_zero row26356Orientation.signs 0 box26356_5_gram0_right

private def box26356_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_5_gram0_right 0 0 4 7 (-114756288986715) false).map Grid.toRows)
private def box26356_5_gram4_left : Option (Grid 12) := box26356_5_gram4_leftRows.map Grid.ofRows
private theorem box26356_5_gram4_left_eq : splitChild? row26356Orientation.signs box26356_5_gram0_right 0 0 4 7 (-114756288986715) false = box26356_5_gram4_left := by decide +kernel

private def box26356_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_5_gram0_right 0 0 4 7 (-114756288986715) true).map Grid.toRows)
private def box26356_5_gram4_right : Option (Grid 12) := box26356_5_gram4_rightRows.map Grid.ofRows
private theorem box26356_5_gram4_right_eq : splitChild? row26356Orientation.signs box26356_5_gram0_right 0 0 4 7 (-114756288986715) true = box26356_5_gram4_right := by decide +kernel

private def box26356_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_5_gram4_left.bind (run row26356Orientation.signs 1 0xb784))).map Grid.toRows)
private def box26356_5_gram5_run0 : Option (Grid 12) := box26356_5_gram5_run0Rows.map Grid.ofRows
private theorem box26356_5_gram5_run0_eq : (box26356_5_gram4_left.bind (run row26356Orientation.signs 1 0xb784)) = box26356_5_gram5_run0 := by decide +kernel

private theorem box26356_5_gram5_run : box26356_5_gram4_left.bind (run row26356Orientation.signs 1 0xb784) = box26356_5_gram5_run0 :=
  box26356_5_gram5_run0_eq

private def box26356_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_5_gram5_run0 0 0 0 7 (159249262494504) false).map Grid.toRows)
private def box26356_5_gram5_left : Option (Grid 12) := box26356_5_gram5_leftRows.map Grid.ofRows
private theorem box26356_5_gram5_left_eq : splitChild? row26356Orientation.signs box26356_5_gram5_run0 0 0 0 7 (159249262494504) false = box26356_5_gram5_left := by decide +kernel

private def box26356_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_5_gram5_run0 0 0 0 7 (159249262494504) true).map Grid.toRows)
private def box26356_5_gram5_right : Option (Grid 12) := box26356_5_gram5_rightRows.map Grid.ofRows
private theorem box26356_5_gram5_right_eq : splitChild? row26356Orientation.signs box26356_5_gram5_run0 0 0 0 7 (159249262494504) true = box26356_5_gram5_right := by decide +kernel

private def box26356_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_5_gram5_left.bind (run row26356Orientation.signs 3 0x527332707340))).map Grid.toRows)
private def box26356_5_gram6_run0 : Option (Grid 12) := box26356_5_gram6_run0Rows.map Grid.ofRows
private theorem box26356_5_gram6_run0_eq : (box26356_5_gram5_left.bind (run row26356Orientation.signs 3 0x527332707340)) = box26356_5_gram6_run0 := by decide +kernel

private theorem box26356_5_gram6_run : box26356_5_gram5_left.bind (run row26356Orientation.signs 3 0x527332707340) = box26356_5_gram6_run0 :=
  box26356_5_gram6_run0_eq

private def box26356_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_5_gram6_run0 0 0 4 7 (-160380393783413) false).map Grid.toRows)
private def box26356_5_gram6_left : Option (Grid 12) := box26356_5_gram6_leftRows.map Grid.ofRows
private theorem box26356_5_gram6_left_eq : splitChild? row26356Orientation.signs box26356_5_gram6_run0 0 0 4 7 (-160380393783413) false = box26356_5_gram6_left := by decide +kernel

private def box26356_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_5_gram6_run0 0 0 4 7 (-160380393783413) true).map Grid.toRows)
private def box26356_5_gram6_right : Option (Grid 12) := box26356_5_gram6_rightRows.map Grid.ofRows
private theorem box26356_5_gram6_right_eq : splitChild? row26356Orientation.signs box26356_5_gram6_run0 0 0 4 7 (-160380393783413) true = box26356_5_gram6_right := by decide +kernel

private def box26356_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_5_gram6_left.bind (run row26356Orientation.signs 32 0xb083804384b1b341b041b140b187b195914071b8b587b195b04390728541914085b9b5875487b084857384739273807390729841854132907364b57384739273b397548776947364854196406340914063105487607291328541904121305487769471949132854132909640907260722130b0877694b784b38484739273925332707340))).map Grid.toRows)
private def box26356_5_gram7_run0 : Option (Grid 12) := box26356_5_gram7_run0Rows.map Grid.ofRows
private theorem box26356_5_gram7_run0_eq : (box26356_5_gram6_left.bind (run row26356Orientation.signs 32 0xb083804384b1b341b041b140b187b195914071b8b587b195b04390728541914085b9b5875487b084857384739273807390729841854132907364b57384739273b397548776947364854196406340914063105487607291328541904121305487769471949132854132909640907260722130b0877694b784b38484739273925332707340)) = box26356_5_gram7_run0 := by decide +kernel

private def box26356_5_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_5_gram7_run0.bind (run row26356Orientation.signs 32 0xb083804384b1b341b041b140b187b195914071b8b587b195b04390728541914085b9b5875487b084857384739273807390729841854132907364b57384739273b3975487))).map Grid.toRows)
private def box26356_5_gram7_run32 : Option (Grid 12) := box26356_5_gram7_run32Rows.map Grid.ofRows
private theorem box26356_5_gram7_run32_eq : (box26356_5_gram7_run0.bind (run row26356Orientation.signs 32 0xb083804384b1b341b041b140b187b195914071b8b587b195b04390728541914085b9b5875487b084857384739273807390729841854132907364b57384739273b3975487)) = box26356_5_gram7_run32 := by decide +kernel

private def box26356_5_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_5_gram7_run32.bind (run row26356Orientation.signs 2 0xb0838043))).map Grid.toRows)
private def box26356_5_gram7_run64 : Option (Grid 12) := box26356_5_gram7_run64Rows.map Grid.ofRows
private theorem box26356_5_gram7_run64_eq : (box26356_5_gram7_run32.bind (run row26356Orientation.signs 2 0xb0838043)) = box26356_5_gram7_run64 := by decide +kernel

private theorem box26356_5_gram7_run : box26356_5_gram6_left.bind (run row26356Orientation.signs 66 0xb083804384b1b341b041b140b187b195914071b8b587b195b04390728541914085b9b5875487b084857384739273807390729841854132907364b57384739273b397548776947364854196406340914063105487607291328541904121305487769471949132854132909640907260722130b0877694b784b38484739273925332707340) = box26356_5_gram7_run64 :=
  run_from_eq row26356Orientation.signs 32 34 0xb083804384b1b341b041b140b187b195914071b8b587b195b04390728541914085b9b5875487b084857384739273807390729841854132907364b57384739273b397548776947364854196406340914063105487607291328541904121305487769471949132854132909640907260722130b0877694b784b38484739273925332707340 box26356_5_gram7_run0_eq (run_from_eq row26356Orientation.signs 32 2 0xb083804384b1b341b041b140b187b195914071b8b587b195b04390728541914085b9b5875487b084857384739273807390729841854132907364b57384739273b3975487 box26356_5_gram7_run32_eq (box26356_5_gram7_run64_eq))

def box26356_5_gram7 : Tree 12 := .close 66 0xb083804384b1b341b041b140b187b195914071b8b587b195b04390728541914085b9b5875487b084857384739273807390729841854132907364b57384739273b397548776947364854196406340914063105487607291328541904121305487769471949132854132909640907260722130b0877694b784b38484739273925332707340
private theorem box26356_5_gram7_checked : box26356_5_gram7.checkToFrom row26356Orientation.signs (fun _ => false) box26356_5_gram6_left = true :=
  Tree.checkToFrom_close_eq box26356_5_gram7_run (by decide +kernel)

private def box26356_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_5_gram6_right.bind (run row26356Orientation.signs 1 0x7194))).map Grid.toRows)
private def box26356_5_gram8_run0 : Option (Grid 12) := box26356_5_gram8_run0Rows.map Grid.ofRows
private theorem box26356_5_gram8_run0_eq : (box26356_5_gram6_right.bind (run row26356Orientation.signs 1 0x7194)) = box26356_5_gram8_run0 := by decide +kernel

private theorem box26356_5_gram8_run : box26356_5_gram6_right.bind (run row26356Orientation.signs 1 0x7194) = box26356_5_gram8_run0 :=
  box26356_5_gram8_run0_eq

private def box26356_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_5_gram8_run0 0 0 0 7 (135871644451701) false).map Grid.toRows)
private def box26356_5_gram8_left : Option (Grid 12) := box26356_5_gram8_leftRows.map Grid.ofRows
private theorem box26356_5_gram8_left_eq : splitChild? row26356Orientation.signs box26356_5_gram8_run0 0 0 0 7 (135871644451701) false = box26356_5_gram8_left := by decide +kernel

private def box26356_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_5_gram8_run0 0 0 0 7 (135871644451701) true).map Grid.toRows)
private def box26356_5_gram8_right : Option (Grid 12) := box26356_5_gram8_rightRows.map Grid.ofRows
private theorem box26356_5_gram8_right_eq : splitChild? row26356Orientation.signs box26356_5_gram8_run0 0 0 0 7 (135871644451701) true = box26356_5_gram8_right := by decide +kernel

private def box26356_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_5_gram8_left.bind (run row26356Orientation.signs 9 0x709490749054547154305073734071407130))).map Grid.toRows)
private def box26356_5_gram9_run0 : Option (Grid 12) := box26356_5_gram9_run0Rows.map Grid.ofRows
private theorem box26356_5_gram9_run0_eq : (box26356_5_gram8_left.bind (run row26356Orientation.signs 9 0x709490749054547154305073734071407130)) = box26356_5_gram9_run0 := by decide +kernel

private theorem box26356_5_gram9_run : box26356_5_gram8_left.bind (run row26356Orientation.signs 9 0x709490749054547154305073734071407130) = box26356_5_gram9_run0 :=
  box26356_5_gram9_run0_eq

def box26356_5_gram9 : Tree 12 := .close 9 0x709490749054547154305073734071407130
private theorem box26356_5_gram9_checked : box26356_5_gram9.checkToFrom row26356Orientation.signs (fun _ => false) box26356_5_gram8_left = true :=
  Tree.checkToFrom_close_eq box26356_5_gram9_run (by decide +kernel)

private def box26356_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_5_gram8_right.bind (run row26356Orientation.signs 9 0x719491329273925321305273327073407130))).map Grid.toRows)
private def box26356_5_gram10_run0 : Option (Grid 12) := box26356_5_gram10_run0Rows.map Grid.ofRows
private theorem box26356_5_gram10_run0_eq : (box26356_5_gram8_right.bind (run row26356Orientation.signs 9 0x719491329273925321305273327073407130)) = box26356_5_gram10_run0 := by decide +kernel

private theorem box26356_5_gram10_run : box26356_5_gram8_right.bind (run row26356Orientation.signs 9 0x719491329273925321305273327073407130) = box26356_5_gram10_run0 :=
  box26356_5_gram10_run0_eq

private def box26356_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_5_gram10_run0 0 0 4 7 (-137568341385064) false).map Grid.toRows)
private def box26356_5_gram10_left : Option (Grid 12) := box26356_5_gram10_leftRows.map Grid.ofRows
private theorem box26356_5_gram10_left_eq : splitChild? row26356Orientation.signs box26356_5_gram10_run0 0 0 4 7 (-137568341385064) false = box26356_5_gram10_left := by decide +kernel

private def box26356_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_5_gram10_run0 0 0 4 7 (-137568341385064) true).map Grid.toRows)
private def box26356_5_gram10_right : Option (Grid 12) := box26356_5_gram10_rightRows.map Grid.ofRows
private theorem box26356_5_gram10_right_eq : splitChild? row26356Orientation.signs box26356_5_gram10_run0 0 0 4 7 (-137568341385064) true = box26356_5_gram10_right := by decide +kernel

private def box26356_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_5_gram10_left.bind (run row26356Orientation.signs 7 0x9470709490749054504354717140))).map Grid.toRows)
private def box26356_5_gram11_run0 : Option (Grid 12) := box26356_5_gram11_run0Rows.map Grid.ofRows
private theorem box26356_5_gram11_run0_eq : (box26356_5_gram10_left.bind (run row26356Orientation.signs 7 0x9470709490749054504354717140)) = box26356_5_gram11_run0 := by decide +kernel

private theorem box26356_5_gram11_run : box26356_5_gram10_left.bind (run row26356Orientation.signs 7 0x9470709490749054504354717140) = box26356_5_gram11_run0 :=
  box26356_5_gram11_run0_eq

def box26356_5_gram11 : Tree 12 := .close 7 0x9470709490749054504354717140
private theorem box26356_5_gram11_checked : box26356_5_gram11.checkToFrom row26356Orientation.signs (fun _ => false) box26356_5_gram10_left = true :=
  Tree.checkToFrom_close_eq box26356_5_gram11_run (by decide +kernel)

private def box26356_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_5_gram10_right.bind (run row26356Orientation.signs 5 0x70949074905454717140))).map Grid.toRows)
private def box26356_5_gram12_run0 : Option (Grid 12) := box26356_5_gram12_run0Rows.map Grid.ofRows
private theorem box26356_5_gram12_run0_eq : (box26356_5_gram10_right.bind (run row26356Orientation.signs 5 0x70949074905454717140)) = box26356_5_gram12_run0 := by decide +kernel

private theorem box26356_5_gram12_run : box26356_5_gram10_right.bind (run row26356Orientation.signs 5 0x70949074905454717140) = box26356_5_gram12_run0 :=
  box26356_5_gram12_run0_eq

def box26356_5_gram12 : Tree 12 := .close 5 0x70949074905454717140
private theorem box26356_5_gram12_checked : box26356_5_gram12.checkToFrom row26356Orientation.signs (fun _ => false) box26356_5_gram10_right = true :=
  Tree.checkToFrom_close_eq box26356_5_gram12_run (by decide +kernel)

def box26356_5_gram10 : Tree 12 := .split 9 0x719491329273925321305273327073407130 4 7 (-137568341385064) box26356_5_gram11 box26356_5_gram12
private theorem box26356_5_gram10_checked : box26356_5_gram10.checkToFrom row26356Orientation.signs (fun _ => false) box26356_5_gram8_right = true :=
  Tree.checkToFrom_split_eq box26356_5_gram10_run box26356_5_gram10_left_eq box26356_5_gram10_right_eq box26356_5_gram11_checked box26356_5_gram12_checked

def box26356_5_gram8 : Tree 12 := .split 1 0x7194 0 7 (135871644451701) box26356_5_gram9 box26356_5_gram10
private theorem box26356_5_gram8_checked : box26356_5_gram8.checkToFrom row26356Orientation.signs (fun _ => false) box26356_5_gram6_right = true :=
  Tree.checkToFrom_split_eq box26356_5_gram8_run box26356_5_gram8_left_eq box26356_5_gram8_right_eq box26356_5_gram9_checked box26356_5_gram10_checked

def box26356_5_gram6 : Tree 12 := .split 3 0x527332707340 4 7 (-160380393783413) box26356_5_gram7 box26356_5_gram8
private theorem box26356_5_gram6_checked : box26356_5_gram6.checkToFrom row26356Orientation.signs (fun _ => false) box26356_5_gram5_left = true :=
  Tree.checkToFrom_split_eq box26356_5_gram6_run box26356_5_gram6_left_eq box26356_5_gram6_right_eq box26356_5_gram7_checked box26356_5_gram8_checked

private def box26356_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_5_gram5_right.bind (run row26356Orientation.signs 1 0x7320))).map Grid.toRows)
private def box26356_5_gram13_run0 : Option (Grid 12) := box26356_5_gram13_run0Rows.map Grid.ofRows
private theorem box26356_5_gram13_run0_eq : (box26356_5_gram5_right.bind (run row26356Orientation.signs 1 0x7320)) = box26356_5_gram13_run0 := by decide +kernel

private theorem box26356_5_gram13_run : box26356_5_gram5_right.bind (run row26356Orientation.signs 1 0x7320) = box26356_5_gram13_run0 :=
  box26356_5_gram13_run0_eq

private def box26356_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_5_gram13_run0 0 0 4 7 (-160380393783413) false).map Grid.toRows)
private def box26356_5_gram13_left : Option (Grid 12) := box26356_5_gram13_leftRows.map Grid.ofRows
private theorem box26356_5_gram13_left_eq : splitChild? row26356Orientation.signs box26356_5_gram13_run0 0 0 4 7 (-160380393783413) false = box26356_5_gram13_left := by decide +kernel

private def box26356_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_5_gram13_run0 0 0 4 7 (-160380393783413) true).map Grid.toRows)
private def box26356_5_gram13_right : Option (Grid 12) := box26356_5_gram13_rightRows.map Grid.ofRows
private theorem box26356_5_gram13_right_eq : splitChild? row26356Orientation.signs box26356_5_gram13_run0 0 0 4 7 (-160380393783413) true = box26356_5_gram13_right := by decide +kernel

private def box26356_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_5_gram13_left.bind (run row26356Orientation.signs 32 0x816585b46184b59354818671b571857165715371756176518640b1406140b1307130762065bab397b5875487b195b684b3847184b08470847364b1649164b573607270328571854174803280864073406340843082308130713076206310b784b384718496748074847360727032327076407340))).map Grid.toRows)
private def box26356_5_gram14_run0 : Option (Grid 12) := box26356_5_gram14_run0Rows.map Grid.ofRows
private theorem box26356_5_gram14_run0_eq : (box26356_5_gram13_left.bind (run row26356Orientation.signs 32 0x816585b46184b59354818671b571857165715371756176518640b1406140b1307130762065bab397b5875487b195b684b3847184b08470847364b1649164b573607270328571854174803280864073406340843082308130713076206310b784b384718496748074847360727032327076407340)) = box26356_5_gram14_run0 := by decide +kernel

private def box26356_5_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_5_gram14_run0.bind (run row26356Orientation.signs 26 0x816585b46184b59354818671b571857165715371756176518640b1406140b1307130762065bab397b5875487b195b684b3847184))).map Grid.toRows)
private def box26356_5_gram14_run32 : Option (Grid 12) := box26356_5_gram14_run32Rows.map Grid.ofRows
private theorem box26356_5_gram14_run32_eq : (box26356_5_gram14_run0.bind (run row26356Orientation.signs 26 0x816585b46184b59354818671b571857165715371756176518640b1406140b1307130762065bab397b5875487b195b684b3847184)) = box26356_5_gram14_run32 := by decide +kernel

private theorem box26356_5_gram14_run : box26356_5_gram13_left.bind (run row26356Orientation.signs 58 0x816585b46184b59354818671b571857165715371756176518640b1406140b1307130762065bab397b5875487b195b684b3847184b08470847364b1649164b573607270328571854174803280864073406340843082308130713076206310b784b384718496748074847360727032327076407340) = box26356_5_gram14_run32 :=
  run_from_eq row26356Orientation.signs 32 26 0x816585b46184b59354818671b571857165715371756176518640b1406140b1307130762065bab397b5875487b195b684b3847184b08470847364b1649164b573607270328571854174803280864073406340843082308130713076206310b784b384718496748074847360727032327076407340 box26356_5_gram14_run0_eq (box26356_5_gram14_run32_eq)

def box26356_5_gram14 : Tree 12 := .close 58 0x816585b46184b59354818671b571857165715371756176518640b1406140b1307130762065bab397b5875487b195b684b3847184b08470847364b1649164b573607270328571854174803280864073406340843082308130713076206310b784b384718496748074847360727032327076407340
private theorem box26356_5_gram14_checked : box26356_5_gram14.checkToFrom row26356Orientation.signs (fun _ => false) box26356_5_gram13_left = true :=
  Tree.checkToFrom_close_eq box26356_5_gram14_run (by decide +kernel)

private theorem box26356_5_gram15_run : box26356_5_gram13_right.bind (run row26356Orientation.signs 0 0x0) = box26356_5_gram13_right :=
  run_from_zero row26356Orientation.signs 0 box26356_5_gram13_right

private def box26356_5_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_5_gram13_right 0 0 0 7 (182626880537307) false).map Grid.toRows)
private def box26356_5_gram15_left : Option (Grid 12) := box26356_5_gram15_leftRows.map Grid.ofRows
private theorem box26356_5_gram15_left_eq : splitChild? row26356Orientation.signs box26356_5_gram13_right 0 0 0 7 (182626880537307) false = box26356_5_gram15_left := by decide +kernel

private def box26356_5_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_5_gram13_right 0 0 0 7 (182626880537307) true).map Grid.toRows)
private def box26356_5_gram15_right : Option (Grid 12) := box26356_5_gram15_rightRows.map Grid.ofRows
private theorem box26356_5_gram15_right_eq : splitChild? row26356Orientation.signs box26356_5_gram13_right 0 0 0 7 (182626880537307) true = box26356_5_gram15_right := by decide +kernel

private def box26356_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_5_gram15_left.bind (run row26356Orientation.signs 5 0x92537130527332707340))).map Grid.toRows)
private def box26356_5_gram16_run0 : Option (Grid 12) := box26356_5_gram16_run0Rows.map Grid.ofRows
private theorem box26356_5_gram16_run0_eq : (box26356_5_gram15_left.bind (run row26356Orientation.signs 5 0x92537130527332707340)) = box26356_5_gram16_run0 := by decide +kernel

private theorem box26356_5_gram16_run : box26356_5_gram15_left.bind (run row26356Orientation.signs 5 0x92537130527332707340) = box26356_5_gram16_run0 :=
  box26356_5_gram16_run0_eq

private def box26356_5_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_5_gram16_run0 0 0 4 7 (-137568341385064) false).map Grid.toRows)
private def box26356_5_gram16_left : Option (Grid 12) := box26356_5_gram16_leftRows.map Grid.ofRows
private theorem box26356_5_gram16_left_eq : splitChild? row26356Orientation.signs box26356_5_gram16_run0 0 0 4 7 (-137568341385064) false = box26356_5_gram16_left := by decide +kernel

private def box26356_5_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_5_gram16_run0 0 0 4 7 (-137568341385064) true).map Grid.toRows)
private def box26356_5_gram16_right : Option (Grid 12) := box26356_5_gram16_rightRows.map Grid.ofRows
private theorem box26356_5_gram16_right_eq : splitChild? row26356Orientation.signs box26356_5_gram16_run0 0 0 4 7 (-137568341385064) true = box26356_5_gram16_right := by decide +kernel

private def box26356_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_5_gram16_left.bind (run row26356Orientation.signs 18 0xb195b573b384b1848471b1877194b143913271302130b784b38492738471327073407140))).map Grid.toRows)
private def box26356_5_gram17_run0 : Option (Grid 12) := box26356_5_gram17_run0Rows.map Grid.ofRows
private theorem box26356_5_gram17_run0_eq : (box26356_5_gram16_left.bind (run row26356Orientation.signs 18 0xb195b573b384b1848471b1877194b143913271302130b784b38492738471327073407140)) = box26356_5_gram17_run0 := by decide +kernel

private theorem box26356_5_gram17_run : box26356_5_gram16_left.bind (run row26356Orientation.signs 18 0xb195b573b384b1848471b1877194b143913271302130b784b38492738471327073407140) = box26356_5_gram17_run0 :=
  box26356_5_gram17_run0_eq

private def box26356_5_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_5_gram17_run0 0 0 0 7 (170938071515905) false).map Grid.toRows)
private def box26356_5_gram17_left : Option (Grid 12) := box26356_5_gram17_leftRows.map Grid.ofRows
private theorem box26356_5_gram17_left_eq : splitChild? row26356Orientation.signs box26356_5_gram17_run0 0 0 0 7 (170938071515905) false = box26356_5_gram17_left := by decide +kernel

private def box26356_5_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_5_gram17_run0 0 0 0 7 (170938071515905) true).map Grid.toRows)
private def box26356_5_gram17_right : Option (Grid 12) := box26356_5_gram17_rightRows.map Grid.ofRows
private theorem box26356_5_gram17_right_eq : splitChild? row26356Orientation.signs box26356_5_gram17_run0 0 0 0 7 (170938071515905) true = box26356_5_gram17_right := by decide +kernel

private def box26356_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_5_gram17_left.bind (run row26356Orientation.signs 8 0x804384b1b1958073b571734071407130))).map Grid.toRows)
private def box26356_5_gram18_run0 : Option (Grid 12) := box26356_5_gram18_run0Rows.map Grid.ofRows
private theorem box26356_5_gram18_run0_eq : (box26356_5_gram17_left.bind (run row26356Orientation.signs 8 0x804384b1b1958073b571734071407130)) = box26356_5_gram18_run0 := by decide +kernel

private theorem box26356_5_gram18_run : box26356_5_gram17_left.bind (run row26356Orientation.signs 8 0x804384b1b1958073b571734071407130) = box26356_5_gram18_run0 :=
  box26356_5_gram18_run0_eq

def box26356_5_gram18 : Tree 12 := .close 8 0x804384b1b1958073b571734071407130
private theorem box26356_5_gram18_checked : box26356_5_gram18.checkToFrom row26356Orientation.signs (fun _ => false) box26356_5_gram17_left = true :=
  Tree.checkToFrom_close_eq box26356_5_gram18_run (by decide +kernel)

private def box26356_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_5_gram17_right.bind (run row26356Orientation.signs 16 0xb481b195b184b57184307130b195b184b5738073847153717340714071307320))).map Grid.toRows)
private def box26356_5_gram19_run0 : Option (Grid 12) := box26356_5_gram19_run0Rows.map Grid.ofRows
private theorem box26356_5_gram19_run0_eq : (box26356_5_gram17_right.bind (run row26356Orientation.signs 16 0xb481b195b184b57184307130b195b184b5738073847153717340714071307320)) = box26356_5_gram19_run0 := by decide +kernel

private theorem box26356_5_gram19_run : box26356_5_gram17_right.bind (run row26356Orientation.signs 16 0xb481b195b184b57184307130b195b184b5738073847153717340714071307320) = box26356_5_gram19_run0 :=
  box26356_5_gram19_run0_eq

def box26356_5_gram19 : Tree 12 := .close 16 0xb481b195b184b57184307130b195b184b5738073847153717340714071307320
private theorem box26356_5_gram19_checked : box26356_5_gram19.checkToFrom row26356Orientation.signs (fun _ => false) box26356_5_gram17_right = true :=
  Tree.checkToFrom_close_eq box26356_5_gram19_run (by decide +kernel)

def box26356_5_gram17 : Tree 12 := .split 18 0xb195b573b384b1848471b1877194b143913271302130b784b38492738471327073407140 0 7 (170938071515905) box26356_5_gram18 box26356_5_gram19
private theorem box26356_5_gram17_checked : box26356_5_gram17.checkToFrom row26356Orientation.signs (fun _ => false) box26356_5_gram16_left = true :=
  Tree.checkToFrom_split_eq box26356_5_gram17_run box26356_5_gram17_left_eq box26356_5_gram17_right_eq box26356_5_gram18_checked box26356_5_gram19_checked

private def box26356_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_5_gram16_right.bind (run row26356Orientation.signs 11 0xb781b74171b8b187b1957194b574b754915454717140))).map Grid.toRows)
private def box26356_5_gram20_run0 : Option (Grid 12) := box26356_5_gram20_run0Rows.map Grid.ofRows
private theorem box26356_5_gram20_run0_eq : (box26356_5_gram16_right.bind (run row26356Orientation.signs 11 0xb781b74171b8b187b1957194b574b754915454717140)) = box26356_5_gram20_run0 := by decide +kernel

private theorem box26356_5_gram20_run : box26356_5_gram16_right.bind (run row26356Orientation.signs 11 0xb781b74171b8b187b1957194b574b754915454717140) = box26356_5_gram20_run0 :=
  box26356_5_gram20_run0_eq

def box26356_5_gram20 : Tree 12 := .close 11 0xb781b74171b8b187b1957194b574b754915454717140
private theorem box26356_5_gram20_checked : box26356_5_gram20.checkToFrom row26356Orientation.signs (fun _ => false) box26356_5_gram16_right = true :=
  Tree.checkToFrom_close_eq box26356_5_gram20_run (by decide +kernel)

def box26356_5_gram16 : Tree 12 := .split 5 0x92537130527332707340 4 7 (-137568341385064) box26356_5_gram17 box26356_5_gram20
private theorem box26356_5_gram16_checked : box26356_5_gram16.checkToFrom row26356Orientation.signs (fun _ => false) box26356_5_gram15_left = true :=
  Tree.checkToFrom_split_eq box26356_5_gram16_run box26356_5_gram16_left_eq box26356_5_gram16_right_eq box26356_5_gram17_checked box26356_5_gram20_checked

private def box26356_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_5_gram15_right.bind (run row26356Orientation.signs 11 0x92739253b1432130b384527384713270734071307320))).map Grid.toRows)
private def box26356_5_gram21_run0 : Option (Grid 12) := box26356_5_gram21_run0Rows.map Grid.ofRows
private theorem box26356_5_gram21_run0_eq : (box26356_5_gram15_right.bind (run row26356Orientation.signs 11 0x92739253b1432130b384527384713270734071307320)) = box26356_5_gram21_run0 := by decide +kernel

private theorem box26356_5_gram21_run : box26356_5_gram15_right.bind (run row26356Orientation.signs 11 0x92739253b1432130b384527384713270734071307320) = box26356_5_gram21_run0 :=
  box26356_5_gram21_run0_eq

private def box26356_5_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_5_gram21_run0 0 0 4 7 (-137568341385064) false).map Grid.toRows)
private def box26356_5_gram21_left : Option (Grid 12) := box26356_5_gram21_leftRows.map Grid.ofRows
private theorem box26356_5_gram21_left_eq : splitChild? row26356Orientation.signs box26356_5_gram21_run0 0 0 4 7 (-137568341385064) false = box26356_5_gram21_left := by decide +kernel

private def box26356_5_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_5_gram21_run0 0 0 4 7 (-137568341385064) true).map Grid.toRows)
private def box26356_5_gram21_right : Option (Grid 12) := box26356_5_gram21_rightRows.map Grid.ofRows
private theorem box26356_5_gram21_right_eq : splitChild? row26356Orientation.signs box26356_5_gram21_run0 0 0 4 7 (-137568341385064) true = box26356_5_gram21_right := by decide +kernel

private def box26356_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_5_gram21_left.bind (run row26356Orientation.signs 23 0xb481b45154b8b587b195b184b5738573547391325371734084307130b387b187b784807492737143703232707340))).map Grid.toRows)
private def box26356_5_gram22_run0 : Option (Grid 12) := box26356_5_gram22_run0Rows.map Grid.ofRows
private theorem box26356_5_gram22_run0_eq : (box26356_5_gram21_left.bind (run row26356Orientation.signs 23 0xb481b45154b8b587b195b184b5738573547391325371734084307130b387b187b784807492737143703232707340)) = box26356_5_gram22_run0 := by decide +kernel

private theorem box26356_5_gram22_run : box26356_5_gram21_left.bind (run row26356Orientation.signs 23 0xb481b45154b8b587b195b184b5738573547391325371734084307130b387b187b784807492737143703232707340) = box26356_5_gram22_run0 :=
  box26356_5_gram22_run0_eq

def box26356_5_gram22 : Tree 12 := .close 23 0xb481b45154b8b587b195b184b5738573547391325371734084307130b387b187b784807492737143703232707340
private theorem box26356_5_gram22_checked : box26356_5_gram22.checkToFrom row26356Orientation.signs (fun _ => false) box26356_5_gram21_left = true :=
  Tree.checkToFrom_close_eq box26356_5_gram22_run (by decide +kernel)

private theorem box26356_5_gram23_run : box26356_5_gram21_right.bind (run row26356Orientation.signs 0 0x0) = box26356_5_gram21_right :=
  run_from_zero row26356Orientation.signs 0 box26356_5_gram21_right

private def box26356_5_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_5_gram21_right 0 0 0 7 (194315689558708) false).map Grid.toRows)
private def box26356_5_gram23_left : Option (Grid 12) := box26356_5_gram23_leftRows.map Grid.ofRows
private theorem box26356_5_gram23_left_eq : splitChild? row26356Orientation.signs box26356_5_gram21_right 0 0 0 7 (194315689558708) false = box26356_5_gram23_left := by decide +kernel

private def box26356_5_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_5_gram21_right 0 0 0 7 (194315689558708) true).map Grid.toRows)
private def box26356_5_gram23_right : Option (Grid 12) := box26356_5_gram23_rightRows.map Grid.ofRows
private theorem box26356_5_gram23_right_eq : splitChild? row26356Orientation.signs box26356_5_gram21_right 0 0 0 7 (194315689558708) true = box26356_5_gram23_right := by decide +kernel

private def box26356_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_5_gram23_left.bind (run row26356Orientation.signs 13 0xb17575b471b4b174b781b187b195b57491749132547171407130))).map Grid.toRows)
private def box26356_5_gram24_run0 : Option (Grid 12) := box26356_5_gram24_run0Rows.map Grid.ofRows
private theorem box26356_5_gram24_run0_eq : (box26356_5_gram23_left.bind (run row26356Orientation.signs 13 0xb17575b471b4b174b781b187b195b57491749132547171407130)) = box26356_5_gram24_run0 := by decide +kernel

private theorem box26356_5_gram24_run : box26356_5_gram23_left.bind (run row26356Orientation.signs 13 0xb17575b471b4b174b781b187b195b57491749132547171407130) = box26356_5_gram24_run0 :=
  box26356_5_gram24_run0_eq

def box26356_5_gram24 : Tree 12 := .close 13 0xb17575b471b4b174b781b187b195b57491749132547171407130
private theorem box26356_5_gram24_checked : box26356_5_gram24.checkToFrom row26356Orientation.signs (fun _ => false) box26356_5_gram23_left = true :=
  Tree.checkToFrom_close_eq box26356_5_gram24_run (by decide +kernel)

private def box26356_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_5_gram23_right.bind (run row26356Orientation.signs 28 0xb781b751b587b195b184b5749174b78354718430713085b9b187b395b384b574807398329132857184715471537182713270734071307320))).map Grid.toRows)
private def box26356_5_gram25_run0 : Option (Grid 12) := box26356_5_gram25_run0Rows.map Grid.ofRows
private theorem box26356_5_gram25_run0_eq : (box26356_5_gram23_right.bind (run row26356Orientation.signs 28 0xb781b751b587b195b184b5749174b78354718430713085b9b187b395b384b574807398329132857184715471537182713270734071307320)) = box26356_5_gram25_run0 := by decide +kernel

private theorem box26356_5_gram25_run : box26356_5_gram23_right.bind (run row26356Orientation.signs 28 0xb781b751b587b195b184b5749174b78354718430713085b9b187b395b384b574807398329132857184715471537182713270734071307320) = box26356_5_gram25_run0 :=
  box26356_5_gram25_run0_eq

def box26356_5_gram25 : Tree 12 := .close 28 0xb781b751b587b195b184b5749174b78354718430713085b9b187b395b384b574807398329132857184715471537182713270734071307320
private theorem box26356_5_gram25_checked : box26356_5_gram25.checkToFrom row26356Orientation.signs (fun _ => false) box26356_5_gram23_right = true :=
  Tree.checkToFrom_close_eq box26356_5_gram25_run (by decide +kernel)

def box26356_5_gram23 : Tree 12 := .split 0 0x0 0 7 (194315689558708) box26356_5_gram24 box26356_5_gram25
private theorem box26356_5_gram23_checked : box26356_5_gram23.checkToFrom row26356Orientation.signs (fun _ => false) box26356_5_gram21_right = true :=
  Tree.checkToFrom_split_eq box26356_5_gram23_run box26356_5_gram23_left_eq box26356_5_gram23_right_eq box26356_5_gram24_checked box26356_5_gram25_checked

def box26356_5_gram21 : Tree 12 := .split 11 0x92739253b1432130b384527384713270734071307320 4 7 (-137568341385064) box26356_5_gram22 box26356_5_gram23
private theorem box26356_5_gram21_checked : box26356_5_gram21.checkToFrom row26356Orientation.signs (fun _ => false) box26356_5_gram15_right = true :=
  Tree.checkToFrom_split_eq box26356_5_gram21_run box26356_5_gram21_left_eq box26356_5_gram21_right_eq box26356_5_gram22_checked box26356_5_gram23_checked

def box26356_5_gram15 : Tree 12 := .split 0 0x0 0 7 (182626880537307) box26356_5_gram16 box26356_5_gram21
private theorem box26356_5_gram15_checked : box26356_5_gram15.checkToFrom row26356Orientation.signs (fun _ => false) box26356_5_gram13_right = true :=
  Tree.checkToFrom_split_eq box26356_5_gram15_run box26356_5_gram15_left_eq box26356_5_gram15_right_eq box26356_5_gram16_checked box26356_5_gram21_checked

def box26356_5_gram13 : Tree 12 := .split 1 0x7320 4 7 (-160380393783413) box26356_5_gram14 box26356_5_gram15
private theorem box26356_5_gram13_checked : box26356_5_gram13.checkToFrom row26356Orientation.signs (fun _ => false) box26356_5_gram5_right = true :=
  Tree.checkToFrom_split_eq box26356_5_gram13_run box26356_5_gram13_left_eq box26356_5_gram13_right_eq box26356_5_gram14_checked box26356_5_gram15_checked

def box26356_5_gram5 : Tree 12 := .split 1 0xb784 0 7 (159249262494504) box26356_5_gram6 box26356_5_gram13
private theorem box26356_5_gram5_checked : box26356_5_gram5.checkToFrom row26356Orientation.signs (fun _ => false) box26356_5_gram4_left = true :=
  Tree.checkToFrom_split_eq box26356_5_gram5_run box26356_5_gram5_left_eq box26356_5_gram5_right_eq box26356_5_gram6_checked box26356_5_gram13_checked

private def box26356_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_5_gram4_right.bind (run row26356Orientation.signs 1 0x5497))).map Grid.toRows)
private def box26356_5_gram26_run0 : Option (Grid 12) := box26356_5_gram26_run0Rows.map Grid.ofRows
private theorem box26356_5_gram26_run0_eq : (box26356_5_gram4_right.bind (run row26356Orientation.signs 1 0x5497)) = box26356_5_gram26_run0 := by decide +kernel

private theorem box26356_5_gram26_run : box26356_5_gram4_right.bind (run row26356Orientation.signs 1 0x5497) = box26356_5_gram26_run0 :=
  box26356_5_gram26_run0_eq

private def box26356_5_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_5_gram26_run0 0 0 0 7 (159249262494504) false).map Grid.toRows)
private def box26356_5_gram26_left : Option (Grid 12) := box26356_5_gram26_leftRows.map Grid.ofRows
private theorem box26356_5_gram26_left_eq : splitChild? row26356Orientation.signs box26356_5_gram26_run0 0 0 0 7 (159249262494504) false = box26356_5_gram26_left := by decide +kernel

private def box26356_5_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_5_gram26_run0 0 0 0 7 (159249262494504) true).map Grid.toRows)
private def box26356_5_gram26_right : Option (Grid 12) := box26356_5_gram26_rightRows.map Grid.ofRows
private theorem box26356_5_gram26_right_eq : splitChild? row26356Orientation.signs box26356_5_gram26_run0 0 0 0 7 (159249262494504) true = box26356_5_gram26_right := by decide +kernel

private def box26356_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_5_gram26_left.bind (run row26356Orientation.signs 2 0x71307340))).map Grid.toRows)
private def box26356_5_gram27_run0 : Option (Grid 12) := box26356_5_gram27_run0Rows.map Grid.ofRows
private theorem box26356_5_gram27_run0_eq : (box26356_5_gram26_left.bind (run row26356Orientation.signs 2 0x71307340)) = box26356_5_gram27_run0 := by decide +kernel

private theorem box26356_5_gram27_run : box26356_5_gram26_left.bind (run row26356Orientation.signs 2 0x71307340) = box26356_5_gram27_run0 :=
  box26356_5_gram27_run0_eq

private def box26356_5_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_5_gram27_run0 0 0 4 7 (-69132184190017) false).map Grid.toRows)
private def box26356_5_gram27_left : Option (Grid 12) := box26356_5_gram27_leftRows.map Grid.ofRows
private theorem box26356_5_gram27_left_eq : splitChild? row26356Orientation.signs box26356_5_gram27_run0 0 0 4 7 (-69132184190017) false = box26356_5_gram27_left := by decide +kernel

private def box26356_5_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_5_gram27_run0 0 0 4 7 (-69132184190017) true).map Grid.toRows)
private def box26356_5_gram27_right : Option (Grid 12) := box26356_5_gram27_rightRows.map Grid.ofRows
private theorem box26356_5_gram27_right_eq : splitChild? row26356Orientation.signs box26356_5_gram27_run0 0 0 4 7 (-69132184190017) true = box26356_5_gram27_right := by decide +kernel

private def box26356_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_5_gram27_left.bind (run row26356Orientation.signs 16 0x739093709340734073b8b387b3957094b5749074b75490545043547173407140))).map Grid.toRows)
private def box26356_5_gram28_run0 : Option (Grid 12) := box26356_5_gram28_run0Rows.map Grid.ofRows
private theorem box26356_5_gram28_run0_eq : (box26356_5_gram27_left.bind (run row26356Orientation.signs 16 0x739093709340734073b8b387b3957094b5749074b75490545043547173407140)) = box26356_5_gram28_run0 := by decide +kernel

private theorem box26356_5_gram28_run : box26356_5_gram27_left.bind (run row26356Orientation.signs 16 0x739093709340734073b8b387b3957094b5749074b75490545043547173407140) = box26356_5_gram28_run0 :=
  box26356_5_gram28_run0_eq

def box26356_5_gram28 : Tree 12 := .close 16 0x739093709340734073b8b387b3957094b5749074b75490545043547173407140
private theorem box26356_5_gram28_checked : box26356_5_gram28.checkToFrom row26356Orientation.signs (fun _ => false) box26356_5_gram27_left = true :=
  Tree.checkToFrom_close_eq box26356_5_gram28_run (by decide +kernel)

private def box26356_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_5_gram27_right.bind (run row26356Orientation.signs 5 0x97545471745175417140))).map Grid.toRows)
private def box26356_5_gram29_run0 : Option (Grid 12) := box26356_5_gram29_run0Rows.map Grid.ofRows
private theorem box26356_5_gram29_run0_eq : (box26356_5_gram27_right.bind (run row26356Orientation.signs 5 0x97545471745175417140)) = box26356_5_gram29_run0 := by decide +kernel

private theorem box26356_5_gram29_run : box26356_5_gram27_right.bind (run row26356Orientation.signs 5 0x97545471745175417140) = box26356_5_gram29_run0 :=
  box26356_5_gram29_run0_eq

def box26356_5_gram29 : Tree 12 := .close 5 0x97545471745175417140
private theorem box26356_5_gram29_checked : box26356_5_gram29.checkToFrom row26356Orientation.signs (fun _ => false) box26356_5_gram27_right = true :=
  Tree.checkToFrom_close_eq box26356_5_gram29_run (by decide +kernel)

def box26356_5_gram27 : Tree 12 := .split 2 0x71307340 4 7 (-69132184190017) box26356_5_gram28 box26356_5_gram29
private theorem box26356_5_gram27_checked : box26356_5_gram27.checkToFrom row26356Orientation.signs (fun _ => false) box26356_5_gram26_left = true :=
  Tree.checkToFrom_split_eq box26356_5_gram27_run box26356_5_gram27_left_eq box26356_5_gram27_right_eq box26356_5_gram28_checked box26356_5_gram29_checked

private def box26356_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_5_gram26_right.bind (run row26356Orientation.signs 1 0x7320))).map Grid.toRows)
private def box26356_5_gram30_run0 : Option (Grid 12) := box26356_5_gram30_run0Rows.map Grid.ofRows
private theorem box26356_5_gram30_run0_eq : (box26356_5_gram26_right.bind (run row26356Orientation.signs 1 0x7320)) = box26356_5_gram30_run0 := by decide +kernel

private theorem box26356_5_gram30_run : box26356_5_gram26_right.bind (run row26356Orientation.signs 1 0x7320) = box26356_5_gram30_run0 :=
  box26356_5_gram30_run0_eq

private def box26356_5_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_5_gram30_run0 0 0 4 7 (-69132184190017) false).map Grid.toRows)
private def box26356_5_gram30_left : Option (Grid 12) := box26356_5_gram30_leftRows.map Grid.ofRows
private theorem box26356_5_gram30_left_eq : splitChild? row26356Orientation.signs box26356_5_gram30_run0 0 0 4 7 (-69132184190017) false = box26356_5_gram30_left := by decide +kernel

private def box26356_5_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_5_gram30_run0 0 0 4 7 (-69132184190017) true).map Grid.toRows)
private def box26356_5_gram30_right : Option (Grid 12) := box26356_5_gram30_rightRows.map Grid.ofRows
private theorem box26356_5_gram30_right_eq : splitChild? row26356Orientation.signs box26356_5_gram30_run0 0 0 4 7 (-69132184190017) true = box26356_5_gram30_right := by decide +kernel

private def box26356_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_5_gram30_left.bind (run row26356Orientation.signs 2 0x54977340))).map Grid.toRows)
private def box26356_5_gram31_run0 : Option (Grid 12) := box26356_5_gram31_run0Rows.map Grid.ofRows
private theorem box26356_5_gram31_run0_eq : (box26356_5_gram30_left.bind (run row26356Orientation.signs 2 0x54977340)) = box26356_5_gram31_run0 := by decide +kernel

private theorem box26356_5_gram31_run : box26356_5_gram30_left.bind (run row26356Orientation.signs 2 0x54977340) = box26356_5_gram31_run0 :=
  box26356_5_gram31_run0_eq

private def box26356_5_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_5_gram31_run0 0 0 0 7 (182626880537307) false).map Grid.toRows)
private def box26356_5_gram31_left : Option (Grid 12) := box26356_5_gram31_leftRows.map Grid.ofRows
private theorem box26356_5_gram31_left_eq : splitChild? row26356Orientation.signs box26356_5_gram31_run0 0 0 0 7 (182626880537307) false = box26356_5_gram31_left := by decide +kernel

private def box26356_5_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_5_gram31_run0 0 0 0 7 (182626880537307) true).map Grid.toRows)
private def box26356_5_gram31_right : Option (Grid 12) := box26356_5_gram31_rightRows.map Grid.ofRows
private theorem box26356_5_gram31_right_eq : splitChild? row26356Orientation.signs box26356_5_gram31_run0 0 0 0 7 (182626880537307) true = box26356_5_gram31_right := by decide +kernel

private def box26356_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_5_gram31_left.bind (run row26356Orientation.signs 14 0x7431713073b871b8b387b395b195b574b75491545471734071407130))).map Grid.toRows)
private def box26356_5_gram32_run0 : Option (Grid 12) := box26356_5_gram32_run0Rows.map Grid.ofRows
private theorem box26356_5_gram32_run0_eq : (box26356_5_gram31_left.bind (run row26356Orientation.signs 14 0x7431713073b871b8b387b395b195b574b75491545471734071407130)) = box26356_5_gram32_run0 := by decide +kernel

private theorem box26356_5_gram32_run : box26356_5_gram31_left.bind (run row26356Orientation.signs 14 0x7431713073b871b8b387b395b195b574b75491545471734071407130) = box26356_5_gram32_run0 :=
  box26356_5_gram32_run0_eq

def box26356_5_gram32 : Tree 12 := .close 14 0x7431713073b871b8b387b395b195b574b75491545471734071407130
private theorem box26356_5_gram32_checked : box26356_5_gram32.checkToFrom row26356Orientation.signs (fun _ => false) box26356_5_gram31_left = true :=
  Tree.checkToFrom_close_eq box26356_5_gram32_run (by decide +kernel)

private def box26356_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_5_gram31_right.bind (run row26356Orientation.signs 28 0xb17575b471b4b574b174b781547171b8b187b195b5749154b783b143b387b395b574b78373b8b387b395b574b75454717140713073407320))).map Grid.toRows)
private def box26356_5_gram33_run0 : Option (Grid 12) := box26356_5_gram33_run0Rows.map Grid.ofRows
private theorem box26356_5_gram33_run0_eq : (box26356_5_gram31_right.bind (run row26356Orientation.signs 28 0xb17575b471b4b574b174b781547171b8b187b195b5749154b783b143b387b395b574b78373b8b387b395b574b75454717140713073407320)) = box26356_5_gram33_run0 := by decide +kernel

private theorem box26356_5_gram33_run : box26356_5_gram31_right.bind (run row26356Orientation.signs 28 0xb17575b471b4b574b174b781547171b8b187b195b5749154b783b143b387b395b574b78373b8b387b395b574b75454717140713073407320) = box26356_5_gram33_run0 :=
  box26356_5_gram33_run0_eq

def box26356_5_gram33 : Tree 12 := .close 28 0xb17575b471b4b574b174b781547171b8b187b195b5749154b783b143b387b395b574b78373b8b387b395b574b75454717140713073407320
private theorem box26356_5_gram33_checked : box26356_5_gram33.checkToFrom row26356Orientation.signs (fun _ => false) box26356_5_gram31_right = true :=
  Tree.checkToFrom_close_eq box26356_5_gram33_run (by decide +kernel)

def box26356_5_gram31 : Tree 12 := .split 2 0x54977340 0 7 (182626880537307) box26356_5_gram32 box26356_5_gram33
private theorem box26356_5_gram31_checked : box26356_5_gram31.checkToFrom row26356Orientation.signs (fun _ => false) box26356_5_gram30_left = true :=
  Tree.checkToFrom_split_eq box26356_5_gram31_run box26356_5_gram31_left_eq box26356_5_gram31_right_eq box26356_5_gram32_checked box26356_5_gram33_checked

private def box26356_5_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_5_gram30_right.bind (run row26356Orientation.signs 5 0x75405410507450415497))).map Grid.toRows)
private def box26356_5_gram34_run0 : Option (Grid 12) := box26356_5_gram34_run0Rows.map Grid.ofRows
private theorem box26356_5_gram34_run0_eq : (box26356_5_gram30_right.bind (run row26356Orientation.signs 5 0x75405410507450415497)) = box26356_5_gram34_run0 := by decide +kernel

private theorem box26356_5_gram34_run : box26356_5_gram30_right.bind (run row26356Orientation.signs 5 0x75405410507450415497) = box26356_5_gram34_run0 :=
  box26356_5_gram34_run0_eq

def box26356_5_gram34 : Tree 12 := .close 5 0x75405410507450415497
private theorem box26356_5_gram34_checked : box26356_5_gram34.checkToFrom row26356Orientation.signs (fun _ => false) box26356_5_gram30_right = true :=
  Tree.checkToFrom_close_eq box26356_5_gram34_run (by decide +kernel)

def box26356_5_gram30 : Tree 12 := .split 1 0x7320 4 7 (-69132184190017) box26356_5_gram31 box26356_5_gram34
private theorem box26356_5_gram30_checked : box26356_5_gram30.checkToFrom row26356Orientation.signs (fun _ => false) box26356_5_gram26_right = true :=
  Tree.checkToFrom_split_eq box26356_5_gram30_run box26356_5_gram30_left_eq box26356_5_gram30_right_eq box26356_5_gram31_checked box26356_5_gram34_checked

def box26356_5_gram26 : Tree 12 := .split 1 0x5497 0 7 (159249262494504) box26356_5_gram27 box26356_5_gram30
private theorem box26356_5_gram26_checked : box26356_5_gram26.checkToFrom row26356Orientation.signs (fun _ => false) box26356_5_gram4_right = true :=
  Tree.checkToFrom_split_eq box26356_5_gram26_run box26356_5_gram26_left_eq box26356_5_gram26_right_eq box26356_5_gram27_checked box26356_5_gram30_checked

def box26356_5_gram4 : Tree 12 := .split 0 0x0 4 7 (-114756288986715) box26356_5_gram5 box26356_5_gram26
private theorem box26356_5_gram4_checked : box26356_5_gram4.checkToFrom row26356Orientation.signs (fun _ => false) box26356_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box26356_5_gram4_run box26356_5_gram4_left_eq box26356_5_gram4_right_eq box26356_5_gram5_checked box26356_5_gram26_checked

def box26356_5_gram0 : Tree 12 := .split 8 0x86b4549350939153b043904352618531 0 7 (112494026408898) box26356_5_gram1 box26356_5_gram4
private theorem box26356_5_gram0_checked : box26356_5_gram0.checkToFrom row26356Orientation.signs (fun _ => false) box26356_5_start = true :=
  Tree.checkToFrom_split_eq box26356_5_gram0_run box26356_5_gram0_left_eq box26356_5_gram0_right_eq box26356_5_gram1_checked box26356_5_gram4_checked

def box26356_5 : CoherenceTree 12 := .box box26356_5_gram0

theorem box26356_5_checked : box26356_5.withAngles row26356Pattern row26356Orientation.signs row26356Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26356Pattern) (s := row26356Orientation.signs) (cuts := row26356Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box26356_5_gram0)
    box26356_5_start_eq box26356_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
