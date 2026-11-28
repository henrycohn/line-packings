module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27121Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27121Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27121 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27121_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27121Pattern row27121Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box27121_4_start : Option (Grid 12) := box27121_4_startRows.map Grid.ofRows
private theorem box27121_4_start_eq : (some (angleStart row27121Pattern row27121Cuts (205265626766245, 205635062673177))) = box27121_4_start := by decide +kernel

private def box27121_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_4_start.bind (run row27121Orientation.signs 15 0x321021303210a2b742b67495927554a350a3a153b043a043904185312130))).map Grid.toRows)
private def box27121_4_gram0_run0 : Option (Grid 12) := box27121_4_gram0_run0Rows.map Grid.ofRows
private theorem box27121_4_gram0_run0_eq : (box27121_4_start.bind (run row27121Orientation.signs 15 0x321021303210a2b742b67495927554a350a3a153b043a043904185312130)) = box27121_4_gram0_run0 := by decide +kernel

private theorem box27121_4_gram0_run : box27121_4_start.bind (run row27121Orientation.signs 15 0x321021303210a2b742b67495927554a350a3a153b043a043904185312130) = box27121_4_gram0_run0 :=
  box27121_4_gram0_run0_eq

private def box27121_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_4_gram0_run0 0 0 0 7 (111770001300543) false).map Grid.toRows)
private def box27121_4_gram0_left : Option (Grid 12) := box27121_4_gram0_leftRows.map Grid.ofRows
private theorem box27121_4_gram0_left_eq : splitChild? row27121Orientation.signs box27121_4_gram0_run0 0 0 0 7 (111770001300543) false = box27121_4_gram0_left := by decide +kernel

private def box27121_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_4_gram0_run0 0 0 0 7 (111770001300543) true).map Grid.toRows)
private def box27121_4_gram0_right : Option (Grid 12) := box27121_4_gram0_rightRows.map Grid.ofRows
private theorem box27121_4_gram0_right_eq : splitChild? row27121Orientation.signs box27121_4_gram0_run0 0 0 0 7 (111770001300543) true = box27121_4_gram0_right := by decide +kernel

private def box27121_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_4_gram0_left.bind (run row27121Orientation.signs 1 0xb072))).map Grid.toRows)
private def box27121_4_gram1_run0 : Option (Grid 12) := box27121_4_gram1_run0Rows.map Grid.ofRows
private theorem box27121_4_gram1_run0_eq : (box27121_4_gram0_left.bind (run row27121Orientation.signs 1 0xb072)) = box27121_4_gram1_run0 := by decide +kernel

private theorem box27121_4_gram1_run : box27121_4_gram0_left.bind (run row27121Orientation.signs 1 0xb072) = box27121_4_gram1_run0 :=
  box27121_4_gram1_run0_eq

private def box27121_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_4_gram1_run0 0 0 4 7 (-118672753043192) false).map Grid.toRows)
private def box27121_4_gram1_left : Option (Grid 12) := box27121_4_gram1_leftRows.map Grid.ofRows
private theorem box27121_4_gram1_left_eq : splitChild? row27121Orientation.signs box27121_4_gram1_run0 0 0 4 7 (-118672753043192) false = box27121_4_gram1_left := by decide +kernel

private def box27121_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_4_gram1_run0 0 0 4 7 (-118672753043192) true).map Grid.toRows)
private def box27121_4_gram1_right : Option (Grid 12) := box27121_4_gram1_rightRows.map Grid.ofRows
private theorem box27121_4_gram1_right_eq : splitChild? row27121Orientation.signs box27121_4_gram1_run0 0 0 4 7 (-118672753043192) true = box27121_4_gram1_right := by decide +kernel

private theorem box27121_4_gram2_run : box27121_4_gram1_left.bind (run row27121Orientation.signs 0 0x0) = box27121_4_gram1_left :=
  run_from_zero row27121Orientation.signs 0 box27121_4_gram1_left

private def box27121_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_4_gram1_left 0 0 0 7 (64837470614226) false).map Grid.toRows)
private def box27121_4_gram2_left : Option (Grid 12) := box27121_4_gram2_leftRows.map Grid.ofRows
private theorem box27121_4_gram2_left_eq : splitChild? row27121Orientation.signs box27121_4_gram1_left 0 0 0 7 (64837470614226) false = box27121_4_gram2_left := by decide +kernel

private def box27121_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_4_gram1_left 0 0 0 7 (64837470614226) true).map Grid.toRows)
private def box27121_4_gram2_right : Option (Grid 12) := box27121_4_gram2_rightRows.map Grid.ofRows
private theorem box27121_4_gram2_right_eq : splitChild? row27121Orientation.signs box27121_4_gram1_left 0 0 0 7 (64837470614226) true = box27121_4_gram2_right := by decide +kernel

private def box27121_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_4_gram2_left.bind (run row27121Orientation.signs 5 0x70bab0a7b072a072b740))).map Grid.toRows)
private def box27121_4_gram3_run0 : Option (Grid 12) := box27121_4_gram3_run0Rows.map Grid.ofRows
private theorem box27121_4_gram3_run0_eq : (box27121_4_gram2_left.bind (run row27121Orientation.signs 5 0x70bab0a7b072a072b740)) = box27121_4_gram3_run0 := by decide +kernel

private theorem box27121_4_gram3_run : box27121_4_gram2_left.bind (run row27121Orientation.signs 5 0x70bab0a7b072a072b740) = box27121_4_gram3_run0 :=
  box27121_4_gram3_run0_eq

def box27121_4_gram3 : Tree 12 := .close 5 0x70bab0a7b072a072b740
private theorem box27121_4_gram3_checked : box27121_4_gram3.checkToFrom row27121Orientation.signs (fun _ => false) box27121_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box27121_4_gram3_run (by decide +kernel)

private def box27121_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_4_gram2_right.bind (run row27121Orientation.signs 6 0x709490747490907550919072))).map Grid.toRows)
private def box27121_4_gram4_run0 : Option (Grid 12) := box27121_4_gram4_run0Rows.map Grid.ofRows
private theorem box27121_4_gram4_run0_eq : (box27121_4_gram2_right.bind (run row27121Orientation.signs 6 0x709490747490907550919072)) = box27121_4_gram4_run0 := by decide +kernel

private theorem box27121_4_gram4_run : box27121_4_gram2_right.bind (run row27121Orientation.signs 6 0x709490747490907550919072) = box27121_4_gram4_run0 :=
  box27121_4_gram4_run0_eq

def box27121_4_gram4 : Tree 12 := .close 6 0x709490747490907550919072
private theorem box27121_4_gram4_checked : box27121_4_gram4.checkToFrom row27121Orientation.signs (fun _ => false) box27121_4_gram2_right = true :=
  Tree.checkToFrom_close_eq box27121_4_gram4_run (by decide +kernel)

def box27121_4_gram2 : Tree 12 := .split 0 0x0 0 7 (64837470614226) box27121_4_gram3 box27121_4_gram4
private theorem box27121_4_gram2_checked : box27121_4_gram2.checkToFrom row27121Orientation.signs (fun _ => false) box27121_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box27121_4_gram2_run box27121_4_gram2_left_eq box27121_4_gram2_right_eq box27121_4_gram3_checked box27121_4_gram4_checked

private def box27121_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_4_gram1_right.bind (run row27121Orientation.signs 3 0x507450415470))).map Grid.toRows)
private def box27121_4_gram5_run0 : Option (Grid 12) := box27121_4_gram5_run0Rows.map Grid.ofRows
private theorem box27121_4_gram5_run0_eq : (box27121_4_gram1_right.bind (run row27121Orientation.signs 3 0x507450415470)) = box27121_4_gram5_run0 := by decide +kernel

private theorem box27121_4_gram5_run : box27121_4_gram1_right.bind (run row27121Orientation.signs 3 0x507450415470) = box27121_4_gram5_run0 :=
  box27121_4_gram5_run0_eq

def box27121_4_gram5 : Tree 12 := .close 3 0x507450415470
private theorem box27121_4_gram5_checked : box27121_4_gram5.checkToFrom row27121Orientation.signs (fun _ => false) box27121_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box27121_4_gram5_run (by decide +kernel)

def box27121_4_gram1 : Tree 12 := .split 1 0xb072 4 7 (-118672753043192) box27121_4_gram2 box27121_4_gram5
private theorem box27121_4_gram1_checked : box27121_4_gram1.checkToFrom row27121Orientation.signs (fun _ => false) box27121_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box27121_4_gram1_run box27121_4_gram1_left_eq box27121_4_gram1_right_eq box27121_4_gram2_checked box27121_4_gram5_checked

private def box27121_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_4_gram0_right.bind (run row27121Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27121_4_gram6_run0 : Option (Grid 12) := box27121_4_gram6_run0Rows.map Grid.ofRows
private theorem box27121_4_gram6_run0_eq : (box27121_4_gram0_right.bind (run row27121Orientation.signs 1 0x7320)) = box27121_4_gram6_run0 := by decide +kernel

private theorem box27121_4_gram6_run : box27121_4_gram0_right.bind (run row27121Orientation.signs 1 0x7320) = box27121_4_gram6_run0 :=
  box27121_4_gram6_run0_eq

private def box27121_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_4_gram6_run0 0 0 4 7 (-118672753043192) false).map Grid.toRows)
private def box27121_4_gram6_left : Option (Grid 12) := box27121_4_gram6_leftRows.map Grid.ofRows
private theorem box27121_4_gram6_left_eq : splitChild? row27121Orientation.signs box27121_4_gram6_run0 0 0 4 7 (-118672753043192) false = box27121_4_gram6_left := by decide +kernel

private def box27121_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_4_gram6_run0 0 0 4 7 (-118672753043192) true).map Grid.toRows)
private def box27121_4_gram6_right : Option (Grid 12) := box27121_4_gram6_rightRows.map Grid.ofRows
private theorem box27121_4_gram6_right_eq : splitChild? row27121Orientation.signs box27121_4_gram6_run0 0 0 4 7 (-118672753043192) true = box27121_4_gram6_right := by decide +kernel

private theorem box27121_4_gram7_run : box27121_4_gram6_left.bind (run row27121Orientation.signs 0 0x0) = box27121_4_gram6_left :=
  run_from_zero row27121Orientation.signs 0 box27121_4_gram6_left

private def box27121_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_4_gram6_left 0 0 0 7 (158702531986860) false).map Grid.toRows)
private def box27121_4_gram7_left : Option (Grid 12) := box27121_4_gram7_leftRows.map Grid.ofRows
private theorem box27121_4_gram7_left_eq : splitChild? row27121Orientation.signs box27121_4_gram6_left 0 0 0 7 (158702531986860) false = box27121_4_gram7_left := by decide +kernel

private def box27121_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_4_gram6_left 0 0 0 7 (158702531986860) true).map Grid.toRows)
private def box27121_4_gram7_right : Option (Grid 12) := box27121_4_gram7_rightRows.map Grid.ofRows
private theorem box27121_4_gram7_right_eq : splitChild? row27121Orientation.signs box27121_4_gram6_left 0 0 0 7 (158702531986860) true = box27121_4_gram7_right := by decide +kernel

private def box27121_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_4_gram7_left.bind (run row27121Orientation.signs 2 0xb3a87340))).map Grid.toRows)
private def box27121_4_gram8_run0 : Option (Grid 12) := box27121_4_gram8_run0Rows.map Grid.ofRows
private theorem box27121_4_gram8_run0_eq : (box27121_4_gram7_left.bind (run row27121Orientation.signs 2 0xb3a87340)) = box27121_4_gram8_run0 := by decide +kernel

private theorem box27121_4_gram8_run : box27121_4_gram7_left.bind (run row27121Orientation.signs 2 0xb3a87340) = box27121_4_gram8_run0 :=
  box27121_4_gram8_run0_eq

private def box27121_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_4_gram8_run0 0 0 4 7 (-162153907858185) false).map Grid.toRows)
private def box27121_4_gram8_left : Option (Grid 12) := box27121_4_gram8_leftRows.map Grid.ofRows
private theorem box27121_4_gram8_left_eq : splitChild? row27121Orientation.signs box27121_4_gram8_run0 0 0 4 7 (-162153907858185) false = box27121_4_gram8_left := by decide +kernel

private def box27121_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_4_gram8_run0 0 0 4 7 (-162153907858185) true).map Grid.toRows)
private def box27121_4_gram8_right : Option (Grid 12) := box27121_4_gram8_rightRows.map Grid.ofRows
private theorem box27121_4_gram8_right_eq : splitChild? row27121Orientation.signs box27121_4_gram8_run0 0 0 4 7 (-162153907858185) true = box27121_4_gram8_right := by decide +kernel

private def box27121_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_4_gram8_left.bind (run row27121Orientation.signs 8 0x7350504150435497719571a4a194a974))).map Grid.toRows)
private def box27121_4_gram9_run0 : Option (Grid 12) := box27121_4_gram9_run0Rows.map Grid.ofRows
private theorem box27121_4_gram9_run0_eq : (box27121_4_gram8_left.bind (run row27121Orientation.signs 8 0x7350504150435497719571a4a194a974)) = box27121_4_gram9_run0 := by decide +kernel

private theorem box27121_4_gram9_run : box27121_4_gram8_left.bind (run row27121Orientation.signs 8 0x7350504150435497719571a4a194a974) = box27121_4_gram9_run0 :=
  box27121_4_gram9_run0_eq

private def box27121_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_4_gram9_run0 0 0 0 7 (135236266643701) false).map Grid.toRows)
private def box27121_4_gram9_left : Option (Grid 12) := box27121_4_gram9_leftRows.map Grid.ofRows
private theorem box27121_4_gram9_left_eq : splitChild? row27121Orientation.signs box27121_4_gram9_run0 0 0 0 7 (135236266643701) false = box27121_4_gram9_left := by decide +kernel

private def box27121_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_4_gram9_run0 0 0 0 7 (135236266643701) true).map Grid.toRows)
private def box27121_4_gram9_right : Option (Grid 12) := box27121_4_gram9_rightRows.map Grid.ofRows
private theorem box27121_4_gram9_right_eq : splitChild? row27121Orientation.signs box27121_4_gram9_run0 0 0 0 7 (135236266643701) true = box27121_4_gram9_right := by decide +kernel

private def box27121_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_4_gram9_left.bind (run row27121Orientation.signs 11 0x538785b6869575a38573b53287915371327073507130))).map Grid.toRows)
private def box27121_4_gram10_run0 : Option (Grid 12) := box27121_4_gram10_run0Rows.map Grid.ofRows
private theorem box27121_4_gram10_run0_eq : (box27121_4_gram9_left.bind (run row27121Orientation.signs 11 0x538785b6869575a38573b53287915371327073507130)) = box27121_4_gram10_run0 := by decide +kernel

private theorem box27121_4_gram10_run : box27121_4_gram9_left.bind (run row27121Orientation.signs 11 0x538785b6869575a38573b53287915371327073507130) = box27121_4_gram10_run0 :=
  box27121_4_gram10_run0_eq

def box27121_4_gram10 : Tree 12 := .close 11 0x538785b6869575a38573b53287915371327073507130
private theorem box27121_4_gram10_checked : box27121_4_gram10.checkToFrom row27121Orientation.signs (fun _ => false) box27121_4_gram9_left = true :=
  Tree.checkToFrom_close_eq box27121_4_gram10_run (by decide +kernel)

private def box27121_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_4_gram9_right.bind (run row27121Orientation.signs 14 0x21402130421032104297219792878273879142314270327071307320))).map Grid.toRows)
private def box27121_4_gram11_run0 : Option (Grid 12) := box27121_4_gram11_run0Rows.map Grid.ofRows
private theorem box27121_4_gram11_run0_eq : (box27121_4_gram9_right.bind (run row27121Orientation.signs 14 0x21402130421032104297219792878273879142314270327071307320)) = box27121_4_gram11_run0 := by decide +kernel

private theorem box27121_4_gram11_run : box27121_4_gram9_right.bind (run row27121Orientation.signs 14 0x21402130421032104297219792878273879142314270327071307320) = box27121_4_gram11_run0 :=
  box27121_4_gram11_run0_eq

def box27121_4_gram11 : Tree 12 := .close 14 0x21402130421032104297219792878273879142314270327071307320
private theorem box27121_4_gram11_checked : box27121_4_gram11.checkToFrom row27121Orientation.signs (fun _ => false) box27121_4_gram9_right = true :=
  Tree.checkToFrom_close_eq box27121_4_gram11_run (by decide +kernel)

def box27121_4_gram9 : Tree 12 := .split 8 0x7350504150435497719571a4a194a974 0 7 (135236266643701) box27121_4_gram10 box27121_4_gram11
private theorem box27121_4_gram9_checked : box27121_4_gram9.checkToFrom row27121Orientation.signs (fun _ => false) box27121_4_gram8_left = true :=
  Tree.checkToFrom_split_eq box27121_4_gram9_run box27121_4_gram9_left_eq box27121_4_gram9_right_eq box27121_4_gram10_checked box27121_4_gram11_checked

private def box27121_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_4_gram8_right.bind (run row27121Orientation.signs 3 0x719571a4a974))).map Grid.toRows)
private def box27121_4_gram12_run0 : Option (Grid 12) := box27121_4_gram12_run0Rows.map Grid.ofRows
private theorem box27121_4_gram12_run0_eq : (box27121_4_gram8_right.bind (run row27121Orientation.signs 3 0x719571a4a974)) = box27121_4_gram12_run0 := by decide +kernel

private theorem box27121_4_gram12_run : box27121_4_gram8_right.bind (run row27121Orientation.signs 3 0x719571a4a974) = box27121_4_gram12_run0 :=
  box27121_4_gram12_run0_eq

private def box27121_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_4_gram12_run0 0 0 0 7 (135236266643701) false).map Grid.toRows)
private def box27121_4_gram12_left : Option (Grid 12) := box27121_4_gram12_leftRows.map Grid.ofRows
private theorem box27121_4_gram12_left_eq : splitChild? row27121Orientation.signs box27121_4_gram12_run0 0 0 0 7 (135236266643701) false = box27121_4_gram12_left := by decide +kernel

private def box27121_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_4_gram12_run0 0 0 0 7 (135236266643701) true).map Grid.toRows)
private def box27121_4_gram12_right : Option (Grid 12) := box27121_4_gram12_rightRows.map Grid.ofRows
private theorem box27121_4_gram12_right_eq : splitChild? row27121Orientation.signs box27121_4_gram12_run0 0 0 0 7 (135236266643701) true = box27121_4_gram12_right := by decide +kernel

private def box27121_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_4_gram12_left.bind (run row27121Orientation.signs 17 0x409790859075807480435091847090a785b686958073b53287918571327073407130))).map Grid.toRows)
private def box27121_4_gram13_run0 : Option (Grid 12) := box27121_4_gram13_run0Rows.map Grid.ofRows
private theorem box27121_4_gram13_run0_eq : (box27121_4_gram12_left.bind (run row27121Orientation.signs 17 0x409790859075807480435091847090a785b686958073b53287918571327073407130)) = box27121_4_gram13_run0 := by decide +kernel

private theorem box27121_4_gram13_run : box27121_4_gram12_left.bind (run row27121Orientation.signs 17 0x409790859075807480435091847090a785b686958073b53287918571327073407130) = box27121_4_gram13_run0 :=
  box27121_4_gram13_run0_eq

def box27121_4_gram13 : Tree 12 := .close 17 0x409790859075807480435091847090a785b686958073b53287918571327073407130
private theorem box27121_4_gram13_checked : box27121_4_gram13.checkToFrom row27121Orientation.signs (fun _ => false) box27121_4_gram12_left = true :=
  Tree.checkToFrom_close_eq box27121_4_gram13_run (by decide +kernel)

private def box27121_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_4_gram12_right.bind (run row27121Orientation.signs 23 0x432132a0a370a230213032a742979287218782968695a2738273a0739253a372a072857193713270734071307320))).map Grid.toRows)
private def box27121_4_gram14_run0 : Option (Grid 12) := box27121_4_gram14_run0Rows.map Grid.ofRows
private theorem box27121_4_gram14_run0_eq : (box27121_4_gram12_right.bind (run row27121Orientation.signs 23 0x432132a0a370a230213032a742979287218782968695a2738273a0739253a372a072857193713270734071307320)) = box27121_4_gram14_run0 := by decide +kernel

private theorem box27121_4_gram14_run : box27121_4_gram12_right.bind (run row27121Orientation.signs 23 0x432132a0a370a230213032a742979287218782968695a2738273a0739253a372a072857193713270734071307320) = box27121_4_gram14_run0 :=
  box27121_4_gram14_run0_eq

def box27121_4_gram14 : Tree 12 := .close 23 0x432132a0a370a230213032a742979287218782968695a2738273a0739253a372a072857193713270734071307320
private theorem box27121_4_gram14_checked : box27121_4_gram14.checkToFrom row27121Orientation.signs (fun _ => false) box27121_4_gram12_right = true :=
  Tree.checkToFrom_close_eq box27121_4_gram14_run (by decide +kernel)

def box27121_4_gram12 : Tree 12 := .split 3 0x719571a4a974 0 7 (135236266643701) box27121_4_gram13 box27121_4_gram14
private theorem box27121_4_gram12_checked : box27121_4_gram12.checkToFrom row27121Orientation.signs (fun _ => false) box27121_4_gram8_right = true :=
  Tree.checkToFrom_split_eq box27121_4_gram12_run box27121_4_gram12_left_eq box27121_4_gram12_right_eq box27121_4_gram13_checked box27121_4_gram14_checked

def box27121_4_gram8 : Tree 12 := .split 2 0xb3a87340 4 7 (-162153907858185) box27121_4_gram9 box27121_4_gram12
private theorem box27121_4_gram8_checked : box27121_4_gram8.checkToFrom row27121Orientation.signs (fun _ => false) box27121_4_gram7_left = true :=
  Tree.checkToFrom_split_eq box27121_4_gram8_run box27121_4_gram8_left_eq box27121_4_gram8_right_eq box27121_4_gram9_checked box27121_4_gram12_checked

private def box27121_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_4_gram7_right.bind (run row27121Orientation.signs 13 0x732073a832a7a873a273a3723270732073a832a7a87373407320))).map Grid.toRows)
private def box27121_4_gram15_run0 : Option (Grid 12) := box27121_4_gram15_run0Rows.map Grid.ofRows
private theorem box27121_4_gram15_run0_eq : (box27121_4_gram7_right.bind (run row27121Orientation.signs 13 0x732073a832a7a873a273a3723270732073a832a7a87373407320)) = box27121_4_gram15_run0 := by decide +kernel

private theorem box27121_4_gram15_run : box27121_4_gram7_right.bind (run row27121Orientation.signs 13 0x732073a832a7a873a273a3723270732073a832a7a87373407320) = box27121_4_gram15_run0 :=
  box27121_4_gram15_run0_eq

def box27121_4_gram15 : Tree 12 := .close 13 0x732073a832a7a873a273a3723270732073a832a7a87373407320
private theorem box27121_4_gram15_checked : box27121_4_gram15.checkToFrom row27121Orientation.signs (fun _ => false) box27121_4_gram7_right = true :=
  Tree.checkToFrom_close_eq box27121_4_gram15_run (by decide +kernel)

def box27121_4_gram7 : Tree 12 := .split 0 0x0 0 7 (158702531986860) box27121_4_gram8 box27121_4_gram15
private theorem box27121_4_gram7_checked : box27121_4_gram7.checkToFrom row27121Orientation.signs (fun _ => false) box27121_4_gram6_left = true :=
  Tree.checkToFrom_split_eq box27121_4_gram7_run box27121_4_gram7_left_eq box27121_4_gram7_right_eq box27121_4_gram8_checked box27121_4_gram15_checked

private def box27121_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_4_gram6_right.bind (run row27121Orientation.signs 21 0x43212130321021878296867482733240214073a884a792a742a7a897a29792b6b9a5719576a47194a974))).map Grid.toRows)
private def box27121_4_gram16_run0 : Option (Grid 12) := box27121_4_gram16_run0Rows.map Grid.ofRows
private theorem box27121_4_gram16_run0_eq : (box27121_4_gram6_right.bind (run row27121Orientation.signs 21 0x43212130321021878296867482733240214073a884a792a742a7a897a29792b6b9a5719576a47194a974)) = box27121_4_gram16_run0 := by decide +kernel

private theorem box27121_4_gram16_run : box27121_4_gram6_right.bind (run row27121Orientation.signs 21 0x43212130321021878296867482733240214073a884a792a742a7a897a29792b6b9a5719576a47194a974) = box27121_4_gram16_run0 :=
  box27121_4_gram16_run0_eq

def box27121_4_gram16 : Tree 12 := .close 21 0x43212130321021878296867482733240214073a884a792a742a7a897a29792b6b9a5719576a47194a974
private theorem box27121_4_gram16_checked : box27121_4_gram16.checkToFrom row27121Orientation.signs (fun _ => false) box27121_4_gram6_right = true :=
  Tree.checkToFrom_close_eq box27121_4_gram16_run (by decide +kernel)

def box27121_4_gram6 : Tree 12 := .split 1 0x7320 4 7 (-118672753043192) box27121_4_gram7 box27121_4_gram16
private theorem box27121_4_gram6_checked : box27121_4_gram6.checkToFrom row27121Orientation.signs (fun _ => false) box27121_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box27121_4_gram6_run box27121_4_gram6_left_eq box27121_4_gram6_right_eq box27121_4_gram7_checked box27121_4_gram16_checked

def box27121_4_gram0 : Tree 12 := .split 15 0x321021303210a2b742b67495927554a350a3a153b043a043904185312130 0 7 (111770001300543) box27121_4_gram1 box27121_4_gram6
private theorem box27121_4_gram0_checked : box27121_4_gram0.checkToFrom row27121Orientation.signs (fun _ => false) box27121_4_start = true :=
  Tree.checkToFrom_split_eq box27121_4_gram0_run box27121_4_gram0_left_eq box27121_4_gram0_right_eq box27121_4_gram1_checked box27121_4_gram6_checked

def box27121_4 : CoherenceTree 12 := .box box27121_4_gram0

theorem box27121_4_checked : box27121_4.withAngles row27121Pattern row27121Orientation.signs row27121Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27121Pattern) (s := row27121Orientation.signs) (cuts := row27121Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box27121_4_gram0)
    box27121_4_start_eq box27121_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
