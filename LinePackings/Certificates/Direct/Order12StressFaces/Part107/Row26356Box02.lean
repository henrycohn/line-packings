module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26356Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26356Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26356 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26356_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26356Pattern row26356Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box26356_2_start : Option (Grid 12) := box26356_2_startRows.map Grid.ofRows
private theorem box26356_2_start_eq : (some (angleStart row26356Pattern row26356Cuts (204526754952379, 204896190859312))) = box26356_2_start := by decide +kernel

private def box26356_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_2_start.bind (run row26356Orientation.signs 7 0x86b454935093b043904352618531))).map Grid.toRows)
private def box26356_2_gram0_run0 : Option (Grid 12) := box26356_2_gram0_run0Rows.map Grid.ofRows
private theorem box26356_2_gram0_run0_eq : (box26356_2_start.bind (run row26356Orientation.signs 7 0x86b454935093b043904352618531)) = box26356_2_gram0_run0 := by decide +kernel

private theorem box26356_2_gram0_run : box26356_2_start.bind (run row26356Orientation.signs 7 0x86b454935093b043904352618531) = box26356_2_gram0_run0 :=
  box26356_2_gram0_run0_eq

private def box26356_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_2_gram0_run0 0 0 0 7 (110324860391599) false).map Grid.toRows)
private def box26356_2_gram0_left : Option (Grid 12) := box26356_2_gram0_leftRows.map Grid.ofRows
private theorem box26356_2_gram0_left_eq : splitChild? row26356Orientation.signs box26356_2_gram0_run0 0 0 0 7 (110324860391599) false = box26356_2_gram0_left := by decide +kernel

private def box26356_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_2_gram0_run0 0 0 0 7 (110324860391599) true).map Grid.toRows)
private def box26356_2_gram0_right : Option (Grid 12) := box26356_2_gram0_rightRows.map Grid.ofRows
private theorem box26356_2_gram0_right_eq : splitChild? row26356Orientation.signs box26356_2_gram0_run0 0 0 0 7 (110324860391599) true = box26356_2_gram0_right := by decide +kernel

private theorem box26356_2_gram1_run : box26356_2_gram0_left.bind (run row26356Orientation.signs 0 0x0) = box26356_2_gram0_left :=
  run_from_zero row26356Orientation.signs 0 box26356_2_gram0_left

private def box26356_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_2_gram0_left 0 0 4 7 (-112690954108126) false).map Grid.toRows)
private def box26356_2_gram1_left : Option (Grid 12) := box26356_2_gram1_leftRows.map Grid.ofRows
private theorem box26356_2_gram1_left_eq : splitChild? row26356Orientation.signs box26356_2_gram0_left 0 0 4 7 (-112690954108126) false = box26356_2_gram1_left := by decide +kernel

private def box26356_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_2_gram0_left 0 0 4 7 (-112690954108126) true).map Grid.toRows)
private def box26356_2_gram1_right : Option (Grid 12) := box26356_2_gram1_rightRows.map Grid.ofRows
private theorem box26356_2_gram1_right_eq : splitChild? row26356Orientation.signs box26356_2_gram0_left 0 0 4 7 (-112690954108126) true = box26356_2_gram1_right := by decide +kernel

private def box26356_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_2_gram1_left.bind (run row26356Orientation.signs 7 0x7043749073907094905350737340))).map Grid.toRows)
private def box26356_2_gram2_run0 : Option (Grid 12) := box26356_2_gram2_run0Rows.map Grid.ofRows
private theorem box26356_2_gram2_run0_eq : (box26356_2_gram1_left.bind (run row26356Orientation.signs 7 0x7043749073907094905350737340)) = box26356_2_gram2_run0 := by decide +kernel

private theorem box26356_2_gram2_run : box26356_2_gram1_left.bind (run row26356Orientation.signs 7 0x7043749073907094905350737340) = box26356_2_gram2_run0 :=
  box26356_2_gram2_run0_eq

def box26356_2_gram2 : Tree 12 := .close 7 0x7043749073907094905350737340
private theorem box26356_2_gram2_checked : box26356_2_gram2.checkToFrom row26356Orientation.signs (fun _ => false) box26356_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box26356_2_gram2_run (by decide +kernel)

private def box26356_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_2_gram1_right.bind (run row26356Orientation.signs 3 0x507450415470))).map Grid.toRows)
private def box26356_2_gram3_run0 : Option (Grid 12) := box26356_2_gram3_run0Rows.map Grid.ofRows
private theorem box26356_2_gram3_run0_eq : (box26356_2_gram1_right.bind (run row26356Orientation.signs 3 0x507450415470)) = box26356_2_gram3_run0 := by decide +kernel

private theorem box26356_2_gram3_run : box26356_2_gram1_right.bind (run row26356Orientation.signs 3 0x507450415470) = box26356_2_gram3_run0 :=
  box26356_2_gram3_run0_eq

def box26356_2_gram3 : Tree 12 := .close 3 0x507450415470
private theorem box26356_2_gram3_checked : box26356_2_gram3.checkToFrom row26356Orientation.signs (fun _ => false) box26356_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box26356_2_gram3_run (by decide +kernel)

def box26356_2_gram1 : Tree 12 := .split 0 0x0 4 7 (-112690954108126) box26356_2_gram2 box26356_2_gram3
private theorem box26356_2_gram1_checked : box26356_2_gram1.checkToFrom row26356Orientation.signs (fun _ => false) box26356_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box26356_2_gram1_run box26356_2_gram1_left_eq box26356_2_gram1_right_eq box26356_2_gram2_checked box26356_2_gram3_checked

private theorem box26356_2_gram4_run : box26356_2_gram0_right.bind (run row26356Orientation.signs 0 0x0) = box26356_2_gram0_right :=
  run_from_zero row26356Orientation.signs 0 box26356_2_gram0_right

private def box26356_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_2_gram0_right 0 0 4 7 (-112690954108126) false).map Grid.toRows)
private def box26356_2_gram4_left : Option (Grid 12) := box26356_2_gram4_leftRows.map Grid.ofRows
private theorem box26356_2_gram4_left_eq : splitChild? row26356Orientation.signs box26356_2_gram0_right 0 0 4 7 (-112690954108126) false = box26356_2_gram4_left := by decide +kernel

private def box26356_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_2_gram0_right 0 0 4 7 (-112690954108126) true).map Grid.toRows)
private def box26356_2_gram4_right : Option (Grid 12) := box26356_2_gram4_rightRows.map Grid.ofRows
private theorem box26356_2_gram4_right_eq : splitChild? row26356Orientation.signs box26356_2_gram0_right 0 0 4 7 (-112690954108126) true = box26356_2_gram4_right := by decide +kernel

private def box26356_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_2_gram4_left.bind (run row26356Orientation.signs 1 0xb784))).map Grid.toRows)
private def box26356_2_gram5_run0 : Option (Grid 12) := box26356_2_gram5_run0Rows.map Grid.ofRows
private theorem box26356_2_gram5_run0_eq : (box26356_2_gram4_left.bind (run row26356Orientation.signs 1 0xb784)) = box26356_2_gram5_run0 := by decide +kernel

private theorem box26356_2_gram5_run : box26356_2_gram4_left.bind (run row26356Orientation.signs 1 0xb784) = box26356_2_gram5_run0 :=
  box26356_2_gram5_run0_eq

private def box26356_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_2_gram5_run0 0 0 0 7 (157610525625455) false).map Grid.toRows)
private def box26356_2_gram5_left : Option (Grid 12) := box26356_2_gram5_leftRows.map Grid.ofRows
private theorem box26356_2_gram5_left_eq : splitChild? row26356Orientation.signs box26356_2_gram5_run0 0 0 0 7 (157610525625455) false = box26356_2_gram5_left := by decide +kernel

private def box26356_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_2_gram5_run0 0 0 0 7 (157610525625455) true).map Grid.toRows)
private def box26356_2_gram5_right : Option (Grid 12) := box26356_2_gram5_rightRows.map Grid.ofRows
private theorem box26356_2_gram5_right_eq : splitChild? row26356Orientation.signs box26356_2_gram5_run0 0 0 0 7 (157610525625455) true = box26356_2_gram5_right := by decide +kernel

private def box26356_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_2_gram5_left.bind (run row26356Orientation.signs 1 0x7340))).map Grid.toRows)
private def box26356_2_gram6_run0 : Option (Grid 12) := box26356_2_gram6_run0Rows.map Grid.ofRows
private theorem box26356_2_gram6_run0_eq : (box26356_2_gram5_left.bind (run row26356Orientation.signs 1 0x7340)) = box26356_2_gram6_run0 := by decide +kernel

private theorem box26356_2_gram6_run : box26356_2_gram5_left.bind (run row26356Orientation.signs 1 0x7340) = box26356_2_gram6_run0 :=
  box26356_2_gram6_run0_eq

private def box26356_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_2_gram6_run0 0 0 4 7 (-158793572483719) false).map Grid.toRows)
private def box26356_2_gram6_left : Option (Grid 12) := box26356_2_gram6_leftRows.map Grid.ofRows
private theorem box26356_2_gram6_left_eq : splitChild? row26356Orientation.signs box26356_2_gram6_run0 0 0 4 7 (-158793572483719) false = box26356_2_gram6_left := by decide +kernel

private def box26356_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_2_gram6_run0 0 0 4 7 (-158793572483719) true).map Grid.toRows)
private def box26356_2_gram6_right : Option (Grid 12) := box26356_2_gram6_rightRows.map Grid.ofRows
private theorem box26356_2_gram6_right_eq : splitChild? row26356Orientation.signs box26356_2_gram6_run0 0 0 4 7 (-158793572483719) true = box26356_2_gram6_right := by decide +kernel

private def box26356_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_2_gram6_left.bind (run row26356Orientation.signs 32 0x864384b1b481867176516340b14065ba71b8b587b187b195b084b04360728541b6408497b5875487b3957694b084b0838073984185419640543085b98497b587b395b384b5735073b04360729841914085b98497b395769490729841854196408497b3847364b57392736072984191408497769473649072984132909640634091406310b3849273607284719041329076947194907291329640927392536072713021307694b784527332707340))).map Grid.toRows)
private def box26356_2_gram7_run0 : Option (Grid 12) := box26356_2_gram7_run0Rows.map Grid.ofRows
private theorem box26356_2_gram7_run0_eq : (box26356_2_gram6_left.bind (run row26356Orientation.signs 32 0x864384b1b481867176516340b14065ba71b8b587b187b195b084b04360728541b6408497b5875487b3957694b084b0838073984185419640543085b98497b587b395b384b5735073b04360729841914085b98497b395769490729841854196408497b3847364b57392736072984191408497769473649072984132909640634091406310b3849273607284719041329076947194907291329640927392536072713021307694b784527332707340)) = box26356_2_gram7_run0 := by decide +kernel

private def box26356_2_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_2_gram7_run0.bind (run row26356Orientation.signs 32 0x864384b1b481867176516340b14065ba71b8b587b187b195b084b04360728541b6408497b5875487b3957694b084b0838073984185419640543085b98497b587b395b384b5735073b04360729841914085b98497b395769490729841854196408497b3847364b573927360729841))).map Grid.toRows)
private def box26356_2_gram7_run32 : Option (Grid 12) := box26356_2_gram7_run32Rows.map Grid.ofRows
private theorem box26356_2_gram7_run32_eq : (box26356_2_gram7_run0.bind (run row26356Orientation.signs 32 0x864384b1b481867176516340b14065ba71b8b587b187b195b084b04360728541b6408497b5875487b3957694b084b0838073984185419640543085b98497b587b395b384b5735073b04360729841914085b98497b395769490729841854196408497b3847364b573927360729841)) = box26356_2_gram7_run32 := by decide +kernel

private def box26356_2_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_2_gram7_run32.bind (run row26356Orientation.signs 23 0x864384b1b481867176516340b14065ba71b8b587b187b195b084b04360728541b6408497b5875487b3957694b084))).map Grid.toRows)
private def box26356_2_gram7_run64 : Option (Grid 12) := box26356_2_gram7_run64Rows.map Grid.ofRows
private theorem box26356_2_gram7_run64_eq : (box26356_2_gram7_run32.bind (run row26356Orientation.signs 23 0x864384b1b481867176516340b14065ba71b8b587b187b195b084b04360728541b6408497b5875487b3957694b084)) = box26356_2_gram7_run64 := by decide +kernel

private theorem box26356_2_gram7_run : box26356_2_gram6_left.bind (run row26356Orientation.signs 87 0x864384b1b481867176516340b14065ba71b8b587b187b195b084b04360728541b6408497b5875487b3957694b084b0838073984185419640543085b98497b587b395b384b5735073b04360729841914085b98497b395769490729841854196408497b3847364b57392736072984191408497769473649072984132909640634091406310b3849273607284719041329076947194907291329640927392536072713021307694b784527332707340) = box26356_2_gram7_run64 :=
  run_from_eq row26356Orientation.signs 32 55 0x864384b1b481867176516340b14065ba71b8b587b187b195b084b04360728541b6408497b5875487b3957694b084b0838073984185419640543085b98497b587b395b384b5735073b04360729841914085b98497b395769490729841854196408497b3847364b57392736072984191408497769473649072984132909640634091406310b3849273607284719041329076947194907291329640927392536072713021307694b784527332707340 box26356_2_gram7_run0_eq (run_from_eq row26356Orientation.signs 32 23 0x864384b1b481867176516340b14065ba71b8b587b187b195b084b04360728541b6408497b5875487b3957694b084b0838073984185419640543085b98497b587b395b384b5735073b04360729841914085b98497b395769490729841854196408497b3847364b573927360729841 box26356_2_gram7_run32_eq (box26356_2_gram7_run64_eq))

def box26356_2_gram7 : Tree 12 := .close 87 0x864384b1b481867176516340b14065ba71b8b587b187b195b084b04360728541b6408497b5875487b3957694b084b0838073984185419640543085b98497b587b395b384b5735073b04360729841914085b98497b395769490729841854196408497b3847364b57392736072984191408497769473649072984132909640634091406310b3849273607284719041329076947194907291329640927392536072713021307694b784527332707340
private theorem box26356_2_gram7_checked : box26356_2_gram7.checkToFrom row26356Orientation.signs (fun _ => false) box26356_2_gram6_left = true :=
  Tree.checkToFrom_close_eq box26356_2_gram7_run (by decide +kernel)

private theorem box26356_2_gram8_run : box26356_2_gram6_right.bind (run row26356Orientation.signs 0 0x0) = box26356_2_gram6_right :=
  run_from_zero row26356Orientation.signs 0 box26356_2_gram6_right

private def box26356_2_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_2_gram6_right 0 0 0 7 (133967693008527) false).map Grid.toRows)
private def box26356_2_gram8_left : Option (Grid 12) := box26356_2_gram8_leftRows.map Grid.ofRows
private theorem box26356_2_gram8_left_eq : splitChild? row26356Orientation.signs box26356_2_gram6_right 0 0 0 7 (133967693008527) false = box26356_2_gram8_left := by decide +kernel

private def box26356_2_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_2_gram6_right 0 0 0 7 (133967693008527) true).map Grid.toRows)
private def box26356_2_gram8_right : Option (Grid 12) := box26356_2_gram8_rightRows.map Grid.ofRows
private theorem box26356_2_gram8_right_eq : splitChild? row26356Orientation.signs box26356_2_gram6_right 0 0 0 7 (133967693008527) true = box26356_2_gram8_right := by decide +kernel

private def box26356_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_2_gram8_left.bind (run row26356Orientation.signs 9 0x709490749054547154305073734071407130))).map Grid.toRows)
private def box26356_2_gram9_run0 : Option (Grid 12) := box26356_2_gram9_run0Rows.map Grid.ofRows
private theorem box26356_2_gram9_run0_eq : (box26356_2_gram8_left.bind (run row26356Orientation.signs 9 0x709490749054547154305073734071407130)) = box26356_2_gram9_run0 := by decide +kernel

private theorem box26356_2_gram9_run : box26356_2_gram8_left.bind (run row26356Orientation.signs 9 0x709490749054547154305073734071407130) = box26356_2_gram9_run0 :=
  box26356_2_gram9_run0_eq

def box26356_2_gram9 : Tree 12 := .close 9 0x709490749054547154305073734071407130
private theorem box26356_2_gram9_checked : box26356_2_gram9.checkToFrom row26356Orientation.signs (fun _ => false) box26356_2_gram8_left = true :=
  Tree.checkToFrom_close_eq box26356_2_gram9_run (by decide +kernel)

private def box26356_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_2_gram8_right.bind (run row26356Orientation.signs 25 0xb410b195b574b074b054b781b187b087b19571945094b574b754915454717194913292739253213052733270734071407130))).map Grid.toRows)
private def box26356_2_gram10_run0 : Option (Grid 12) := box26356_2_gram10_run0Rows.map Grid.ofRows
private theorem box26356_2_gram10_run0_eq : (box26356_2_gram8_right.bind (run row26356Orientation.signs 25 0xb410b195b574b074b054b781b187b087b19571945094b574b754915454717194913292739253213052733270734071407130)) = box26356_2_gram10_run0 := by decide +kernel

private theorem box26356_2_gram10_run : box26356_2_gram8_right.bind (run row26356Orientation.signs 25 0xb410b195b574b074b054b781b187b087b19571945094b574b754915454717194913292739253213052733270734071407130) = box26356_2_gram10_run0 :=
  box26356_2_gram10_run0_eq

def box26356_2_gram10 : Tree 12 := .close 25 0xb410b195b574b074b054b781b187b087b19571945094b574b754915454717194913292739253213052733270734071407130
private theorem box26356_2_gram10_checked : box26356_2_gram10.checkToFrom row26356Orientation.signs (fun _ => false) box26356_2_gram8_right = true :=
  Tree.checkToFrom_close_eq box26356_2_gram10_run (by decide +kernel)

def box26356_2_gram8 : Tree 12 := .split 0 0x0 0 7 (133967693008527) box26356_2_gram9 box26356_2_gram10
private theorem box26356_2_gram8_checked : box26356_2_gram8.checkToFrom row26356Orientation.signs (fun _ => false) box26356_2_gram6_right = true :=
  Tree.checkToFrom_split_eq box26356_2_gram8_run box26356_2_gram8_left_eq box26356_2_gram8_right_eq box26356_2_gram9_checked box26356_2_gram10_checked

def box26356_2_gram6 : Tree 12 := .split 1 0x7340 4 7 (-158793572483719) box26356_2_gram7 box26356_2_gram8
private theorem box26356_2_gram6_checked : box26356_2_gram6.checkToFrom row26356Orientation.signs (fun _ => false) box26356_2_gram5_left = true :=
  Tree.checkToFrom_split_eq box26356_2_gram6_run box26356_2_gram6_left_eq box26356_2_gram6_right_eq box26356_2_gram7_checked box26356_2_gram8_checked

private def box26356_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_2_gram5_right.bind (run row26356Orientation.signs 1 0x7320))).map Grid.toRows)
private def box26356_2_gram11_run0 : Option (Grid 12) := box26356_2_gram11_run0Rows.map Grid.ofRows
private theorem box26356_2_gram11_run0_eq : (box26356_2_gram5_right.bind (run row26356Orientation.signs 1 0x7320)) = box26356_2_gram11_run0 := by decide +kernel

private theorem box26356_2_gram11_run : box26356_2_gram5_right.bind (run row26356Orientation.signs 1 0x7320) = box26356_2_gram11_run0 :=
  box26356_2_gram11_run0_eq

private def box26356_2_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_2_gram11_run0 0 0 4 7 (-158793572483719) false).map Grid.toRows)
private def box26356_2_gram11_left : Option (Grid 12) := box26356_2_gram11_leftRows.map Grid.ofRows
private theorem box26356_2_gram11_left_eq : splitChild? row26356Orientation.signs box26356_2_gram11_run0 0 0 4 7 (-158793572483719) false = box26356_2_gram11_left := by decide +kernel

private def box26356_2_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_2_gram11_run0 0 0 4 7 (-158793572483719) true).map Grid.toRows)
private def box26356_2_gram11_right : Option (Grid 12) := box26356_2_gram11_rightRows.map Grid.ofRows
private theorem box26356_2_gram11_right_eq : splitChild? row26356Orientation.signs box26356_2_gram11_run0 0 0 4 7 (-158793572483719) true = box26356_2_gram11_right := by decide +kernel

private def box26356_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_2_gram11_left.bind (run row26356Orientation.signs 29 0x70627651614065bab587b5736072b6407130762085b99875b3847184b084b573857360727032854184307394b784b38480748473327076407340))).map Grid.toRows)
private def box26356_2_gram12_run0 : Option (Grid 12) := box26356_2_gram12_run0Rows.map Grid.ofRows
private theorem box26356_2_gram12_run0_eq : (box26356_2_gram11_left.bind (run row26356Orientation.signs 29 0x70627651614065bab587b5736072b6407130762085b99875b3847184b084b573857360727032854184307394b784b38480748473327076407340)) = box26356_2_gram12_run0 := by decide +kernel

private theorem box26356_2_gram12_run : box26356_2_gram11_left.bind (run row26356Orientation.signs 29 0x70627651614065bab587b5736072b6407130762085b99875b3847184b084b573857360727032854184307394b784b38480748473327076407340) = box26356_2_gram12_run0 :=
  box26356_2_gram12_run0_eq

def box26356_2_gram12 : Tree 12 := .close 29 0x70627651614065bab587b5736072b6407130762085b99875b3847184b084b573857360727032854184307394b784b38480748473327076407340
private theorem box26356_2_gram12_checked : box26356_2_gram12.checkToFrom row26356Orientation.signs (fun _ => false) box26356_2_gram11_left = true :=
  Tree.checkToFrom_close_eq box26356_2_gram12_run (by decide +kernel)

private theorem box26356_2_gram13_run : box26356_2_gram11_right.bind (run row26356Orientation.signs 0 0x0) = box26356_2_gram11_right :=
  run_from_zero row26356Orientation.signs 0 box26356_2_gram11_right

private def box26356_2_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_2_gram11_right 0 0 0 7 (181253358242383) false).map Grid.toRows)
private def box26356_2_gram13_left : Option (Grid 12) := box26356_2_gram13_leftRows.map Grid.ofRows
private theorem box26356_2_gram13_left_eq : splitChild? row26356Orientation.signs box26356_2_gram11_right 0 0 0 7 (181253358242383) false = box26356_2_gram13_left := by decide +kernel

private def box26356_2_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_2_gram11_right 0 0 0 7 (181253358242383) true).map Grid.toRows)
private def box26356_2_gram13_right : Option (Grid 12) := box26356_2_gram13_rightRows.map Grid.ofRows
private theorem box26356_2_gram13_right_eq : splitChild? row26356Orientation.signs box26356_2_gram11_right 0 0 0 7 (181253358242383) true = box26356_2_gram13_right := by decide +kernel

private def box26356_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_2_gram13_left.bind (run row26356Orientation.signs 5 0x92537130527332707340))).map Grid.toRows)
private def box26356_2_gram14_run0 : Option (Grid 12) := box26356_2_gram14_run0Rows.map Grid.ofRows
private theorem box26356_2_gram14_run0_eq : (box26356_2_gram13_left.bind (run row26356Orientation.signs 5 0x92537130527332707340)) = box26356_2_gram14_run0 := by decide +kernel

private theorem box26356_2_gram14_run : box26356_2_gram13_left.bind (run row26356Orientation.signs 5 0x92537130527332707340) = box26356_2_gram14_run0 :=
  box26356_2_gram14_run0_eq

private def box26356_2_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_2_gram14_run0 0 0 4 7 (-135742263295923) false).map Grid.toRows)
private def box26356_2_gram14_left : Option (Grid 12) := box26356_2_gram14_leftRows.map Grid.ofRows
private theorem box26356_2_gram14_left_eq : splitChild? row26356Orientation.signs box26356_2_gram14_run0 0 0 4 7 (-135742263295923) false = box26356_2_gram14_left := by decide +kernel

private def box26356_2_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_2_gram14_run0 0 0 4 7 (-135742263295923) true).map Grid.toRows)
private def box26356_2_gram14_right : Option (Grid 12) := box26356_2_gram14_rightRows.map Grid.ofRows
private theorem box26356_2_gram14_right_eq : splitChild? row26356Orientation.signs box26356_2_gram14_run0 0 0 4 7 (-135742263295923) true = box26356_2_gram14_right := by decide +kernel

private def box26356_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_2_gram14_left.bind (run row26356Orientation.signs 23 0x7083804384b1b195b541b195b573b751b184b187b195b573b143b38484717194913271302130b784927332707340))).map Grid.toRows)
private def box26356_2_gram15_run0 : Option (Grid 12) := box26356_2_gram15_run0Rows.map Grid.ofRows
private theorem box26356_2_gram15_run0_eq : (box26356_2_gram14_left.bind (run row26356Orientation.signs 23 0x7083804384b1b195b541b195b573b751b184b187b195b573b143b38484717194913271302130b784927332707340)) = box26356_2_gram15_run0 := by decide +kernel

private theorem box26356_2_gram15_run : box26356_2_gram14_left.bind (run row26356Orientation.signs 23 0x7083804384b1b195b541b195b573b751b184b187b195b573b143b38484717194913271302130b784927332707340) = box26356_2_gram15_run0 :=
  box26356_2_gram15_run0_eq

def box26356_2_gram15 : Tree 12 := .close 23 0x7083804384b1b195b541b195b573b751b184b187b195b573b143b38484717194913271302130b784927332707340
private theorem box26356_2_gram15_checked : box26356_2_gram15.checkToFrom row26356Orientation.signs (fun _ => false) box26356_2_gram14_left = true :=
  Tree.checkToFrom_close_eq box26356_2_gram15_run (by decide +kernel)

private def box26356_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_2_gram14_right.bind (run row26356Orientation.signs 8 0x71b8b1957194b574b754915454717140))).map Grid.toRows)
private def box26356_2_gram16_run0 : Option (Grid 12) := box26356_2_gram16_run0Rows.map Grid.ofRows
private theorem box26356_2_gram16_run0_eq : (box26356_2_gram14_right.bind (run row26356Orientation.signs 8 0x71b8b1957194b574b754915454717140)) = box26356_2_gram16_run0 := by decide +kernel

private theorem box26356_2_gram16_run : box26356_2_gram14_right.bind (run row26356Orientation.signs 8 0x71b8b1957194b574b754915454717140) = box26356_2_gram16_run0 :=
  box26356_2_gram16_run0_eq

def box26356_2_gram16 : Tree 12 := .close 8 0x71b8b1957194b574b754915454717140
private theorem box26356_2_gram16_checked : box26356_2_gram16.checkToFrom row26356Orientation.signs (fun _ => false) box26356_2_gram14_right = true :=
  Tree.checkToFrom_close_eq box26356_2_gram16_run (by decide +kernel)

def box26356_2_gram14 : Tree 12 := .split 5 0x92537130527332707340 4 7 (-135742263295923) box26356_2_gram15 box26356_2_gram16
private theorem box26356_2_gram14_checked : box26356_2_gram14.checkToFrom row26356Orientation.signs (fun _ => false) box26356_2_gram13_left = true :=
  Tree.checkToFrom_split_eq box26356_2_gram14_run box26356_2_gram14_left_eq box26356_2_gram14_right_eq box26356_2_gram15_checked box26356_2_gram16_checked

private def box26356_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_2_gram13_right.bind (run row26356Orientation.signs 16 0x60727620927392536072713021307620b0875273807360723270764073407320))).map Grid.toRows)
private def box26356_2_gram17_run0 : Option (Grid 12) := box26356_2_gram17_run0Rows.map Grid.ofRows
private theorem box26356_2_gram17_run0_eq : (box26356_2_gram13_right.bind (run row26356Orientation.signs 16 0x60727620927392536072713021307620b0875273807360723270764073407320)) = box26356_2_gram17_run0 := by decide +kernel

private theorem box26356_2_gram17_run : box26356_2_gram13_right.bind (run row26356Orientation.signs 16 0x60727620927392536072713021307620b0875273807360723270764073407320) = box26356_2_gram17_run0 :=
  box26356_2_gram17_run0_eq

private def box26356_2_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_2_gram17_run0 0 0 4 7 (-135742263295923) false).map Grid.toRows)
private def box26356_2_gram17_left : Option (Grid 12) := box26356_2_gram17_leftRows.map Grid.ofRows
private theorem box26356_2_gram17_left_eq : splitChild? row26356Orientation.signs box26356_2_gram17_run0 0 0 4 7 (-135742263295923) false = box26356_2_gram17_left := by decide +kernel

private def box26356_2_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_2_gram17_run0 0 0 4 7 (-135742263295923) true).map Grid.toRows)
private def box26356_2_gram17_right : Option (Grid 12) := box26356_2_gram17_rightRows.map Grid.ofRows
private theorem box26356_2_gram17_right_eq : splitChild? row26356Orientation.signs box26356_2_gram17_run0 0 0 4 7 (-135742263295923) true = box26356_2_gram17_right := by decide +kernel

private def box26356_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_2_gram17_left.bind (run row26356Orientation.signs 32 0x75b8b5a6b6a5b783b6818671b57185716571b751b3418640b1406140762065ba85b971b8b187b195b3847184b0847364b573b143607298329132867153718271b64063408430213076206310b784b3847184b084807492736072847132707640734071407620))).map Grid.toRows)
private def box26356_2_gram18_run0 : Option (Grid 12) := box26356_2_gram18_run0Rows.map Grid.ofRows
private theorem box26356_2_gram18_run0_eq : (box26356_2_gram17_left.bind (run row26356Orientation.signs 32 0x75b8b5a6b6a5b783b6818671b57185716571b751b3418640b1406140762065ba85b971b8b187b195b3847184b0847364b573b143607298329132867153718271b64063408430213076206310b784b3847184b084807492736072847132707640734071407620)) = box26356_2_gram18_run0 := by decide +kernel

private def box26356_2_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_2_gram18_run0.bind (run row26356Orientation.signs 19 0x75b8b5a6b6a5b783b6818671b57185716571b751b3418640b1406140762065ba85b971b8b187))).map Grid.toRows)
private def box26356_2_gram18_run32 : Option (Grid 12) := box26356_2_gram18_run32Rows.map Grid.ofRows
private theorem box26356_2_gram18_run32_eq : (box26356_2_gram18_run0.bind (run row26356Orientation.signs 19 0x75b8b5a6b6a5b783b6818671b57185716571b751b3418640b1406140762065ba85b971b8b187)) = box26356_2_gram18_run32 := by decide +kernel

private theorem box26356_2_gram18_run : box26356_2_gram17_left.bind (run row26356Orientation.signs 51 0x75b8b5a6b6a5b783b6818671b57185716571b751b3418640b1406140762065ba85b971b8b187b195b3847184b0847364b573b143607298329132867153718271b64063408430213076206310b784b3847184b084807492736072847132707640734071407620) = box26356_2_gram18_run32 :=
  run_from_eq row26356Orientation.signs 32 19 0x75b8b5a6b6a5b783b6818671b57185716571b751b3418640b1406140762065ba85b971b8b187b195b3847184b0847364b573b143607298329132867153718271b64063408430213076206310b784b3847184b084807492736072847132707640734071407620 box26356_2_gram18_run0_eq (box26356_2_gram18_run32_eq)

def box26356_2_gram18 : Tree 12 := .close 51 0x75b8b5a6b6a5b783b6818671b57185716571b751b3418640b1406140762065ba85b971b8b187b195b3847184b0847364b573b143607298329132867153718271b64063408430213076206310b784b3847184b084807492736072847132707640734071407620
private theorem box26356_2_gram18_checked : box26356_2_gram18.checkToFrom row26356Orientation.signs (fun _ => false) box26356_2_gram17_left = true :=
  Tree.checkToFrom_close_eq box26356_2_gram18_run (by decide +kernel)

private theorem box26356_2_gram19_run : box26356_2_gram17_right.bind (run row26356Orientation.signs 0 0x0) = box26356_2_gram17_right :=
  run_from_zero row26356Orientation.signs 0 box26356_2_gram17_right

private def box26356_2_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_2_gram17_right 0 0 0 7 (193074774550847) false).map Grid.toRows)
private def box26356_2_gram19_left : Option (Grid 12) := box26356_2_gram19_leftRows.map Grid.ofRows
private theorem box26356_2_gram19_left_eq : splitChild? row26356Orientation.signs box26356_2_gram17_right 0 0 0 7 (193074774550847) false = box26356_2_gram19_left := by decide +kernel

private def box26356_2_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_2_gram17_right 0 0 0 7 (193074774550847) true).map Grid.toRows)
private def box26356_2_gram19_right : Option (Grid 12) := box26356_2_gram19_rightRows.map Grid.ofRows
private theorem box26356_2_gram19_right_eq : splitChild? row26356Orientation.signs box26356_2_gram17_right 0 0 0 7 (193074774550847) true = box26356_2_gram19_right := by decide +kernel

private def box26356_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_2_gram19_left.bind (run row26356Orientation.signs 8 0x721071b8b195b574b754915454717140))).map Grid.toRows)
private def box26356_2_gram20_run0 : Option (Grid 12) := box26356_2_gram20_run0Rows.map Grid.ofRows
private theorem box26356_2_gram20_run0_eq : (box26356_2_gram19_left.bind (run row26356Orientation.signs 8 0x721071b8b195b574b754915454717140)) = box26356_2_gram20_run0 := by decide +kernel

private theorem box26356_2_gram20_run : box26356_2_gram19_left.bind (run row26356Orientation.signs 8 0x721071b8b195b574b754915454717140) = box26356_2_gram20_run0 :=
  box26356_2_gram20_run0_eq

def box26356_2_gram20 : Tree 12 := .close 8 0x721071b8b195b574b754915454717140
private theorem box26356_2_gram20_checked : box26356_2_gram20.checkToFrom row26356Orientation.signs (fun _ => false) box26356_2_gram19_left = true :=
  Tree.checkToFrom_close_eq box26356_2_gram20_run (by decide +kernel)

private def box26356_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_2_gram19_right.bind (run row26356Orientation.signs 30 0x71b5b785718585b4b184b574b783548185718430713085b9b187b395b195b384b5749174807398329132847154715371827132707340714071307320))).map Grid.toRows)
private def box26356_2_gram21_run0 : Option (Grid 12) := box26356_2_gram21_run0Rows.map Grid.ofRows
private theorem box26356_2_gram21_run0_eq : (box26356_2_gram19_right.bind (run row26356Orientation.signs 30 0x71b5b785718585b4b184b574b783548185718430713085b9b187b395b195b384b5749174807398329132847154715371827132707340714071307320)) = box26356_2_gram21_run0 := by decide +kernel

private theorem box26356_2_gram21_run : box26356_2_gram19_right.bind (run row26356Orientation.signs 30 0x71b5b785718585b4b184b574b783548185718430713085b9b187b395b195b384b5749174807398329132847154715371827132707340714071307320) = box26356_2_gram21_run0 :=
  box26356_2_gram21_run0_eq

def box26356_2_gram21 : Tree 12 := .close 30 0x71b5b785718585b4b184b574b783548185718430713085b9b187b395b195b384b5749174807398329132847154715371827132707340714071307320
private theorem box26356_2_gram21_checked : box26356_2_gram21.checkToFrom row26356Orientation.signs (fun _ => false) box26356_2_gram19_right = true :=
  Tree.checkToFrom_close_eq box26356_2_gram21_run (by decide +kernel)

def box26356_2_gram19 : Tree 12 := .split 0 0x0 0 7 (193074774550847) box26356_2_gram20 box26356_2_gram21
private theorem box26356_2_gram19_checked : box26356_2_gram19.checkToFrom row26356Orientation.signs (fun _ => false) box26356_2_gram17_right = true :=
  Tree.checkToFrom_split_eq box26356_2_gram19_run box26356_2_gram19_left_eq box26356_2_gram19_right_eq box26356_2_gram20_checked box26356_2_gram21_checked

def box26356_2_gram17 : Tree 12 := .split 16 0x60727620927392536072713021307620b0875273807360723270764073407320 4 7 (-135742263295923) box26356_2_gram18 box26356_2_gram19
private theorem box26356_2_gram17_checked : box26356_2_gram17.checkToFrom row26356Orientation.signs (fun _ => false) box26356_2_gram13_right = true :=
  Tree.checkToFrom_split_eq box26356_2_gram17_run box26356_2_gram17_left_eq box26356_2_gram17_right_eq box26356_2_gram18_checked box26356_2_gram19_checked

def box26356_2_gram13 : Tree 12 := .split 0 0x0 0 7 (181253358242383) box26356_2_gram14 box26356_2_gram17
private theorem box26356_2_gram13_checked : box26356_2_gram13.checkToFrom row26356Orientation.signs (fun _ => false) box26356_2_gram11_right = true :=
  Tree.checkToFrom_split_eq box26356_2_gram13_run box26356_2_gram13_left_eq box26356_2_gram13_right_eq box26356_2_gram14_checked box26356_2_gram17_checked

def box26356_2_gram11 : Tree 12 := .split 1 0x7320 4 7 (-158793572483719) box26356_2_gram12 box26356_2_gram13
private theorem box26356_2_gram11_checked : box26356_2_gram11.checkToFrom row26356Orientation.signs (fun _ => false) box26356_2_gram5_right = true :=
  Tree.checkToFrom_split_eq box26356_2_gram11_run box26356_2_gram11_left_eq box26356_2_gram11_right_eq box26356_2_gram12_checked box26356_2_gram13_checked

def box26356_2_gram5 : Tree 12 := .split 1 0xb784 0 7 (157610525625455) box26356_2_gram6 box26356_2_gram11
private theorem box26356_2_gram5_checked : box26356_2_gram5.checkToFrom row26356Orientation.signs (fun _ => false) box26356_2_gram4_left = true :=
  Tree.checkToFrom_split_eq box26356_2_gram5_run box26356_2_gram5_left_eq box26356_2_gram5_right_eq box26356_2_gram6_checked box26356_2_gram11_checked

private def box26356_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_2_gram4_right.bind (run row26356Orientation.signs 1 0x5497))).map Grid.toRows)
private def box26356_2_gram22_run0 : Option (Grid 12) := box26356_2_gram22_run0Rows.map Grid.ofRows
private theorem box26356_2_gram22_run0_eq : (box26356_2_gram4_right.bind (run row26356Orientation.signs 1 0x5497)) = box26356_2_gram22_run0 := by decide +kernel

private theorem box26356_2_gram22_run : box26356_2_gram4_right.bind (run row26356Orientation.signs 1 0x5497) = box26356_2_gram22_run0 :=
  box26356_2_gram22_run0_eq

private def box26356_2_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_2_gram22_run0 0 0 0 7 (157610525625455) false).map Grid.toRows)
private def box26356_2_gram22_left : Option (Grid 12) := box26356_2_gram22_leftRows.map Grid.ofRows
private theorem box26356_2_gram22_left_eq : splitChild? row26356Orientation.signs box26356_2_gram22_run0 0 0 0 7 (157610525625455) false = box26356_2_gram22_left := by decide +kernel

private def box26356_2_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_2_gram22_run0 0 0 0 7 (157610525625455) true).map Grid.toRows)
private def box26356_2_gram22_right : Option (Grid 12) := box26356_2_gram22_rightRows.map Grid.ofRows
private theorem box26356_2_gram22_right_eq : splitChild? row26356Orientation.signs box26356_2_gram22_run0 0 0 0 7 (157610525625455) true = box26356_2_gram22_right := by decide +kernel

private def box26356_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_2_gram22_left.bind (run row26356Orientation.signs 21 0x754171b8b195b574b7549154547171405430507474517140543054975074745171405430713050747340))).map Grid.toRows)
private def box26356_2_gram23_run0 : Option (Grid 12) := box26356_2_gram23_run0Rows.map Grid.ofRows
private theorem box26356_2_gram23_run0_eq : (box26356_2_gram22_left.bind (run row26356Orientation.signs 21 0x754171b8b195b574b7549154547171405430507474517140543054975074745171405430713050747340)) = box26356_2_gram23_run0 := by decide +kernel

private theorem box26356_2_gram23_run : box26356_2_gram22_left.bind (run row26356Orientation.signs 21 0x754171b8b195b574b7549154547171405430507474517140543054975074745171405430713050747340) = box26356_2_gram23_run0 :=
  box26356_2_gram23_run0_eq

def box26356_2_gram23 : Tree 12 := .close 21 0x754171b8b195b574b7549154547171405430507474517140543054975074745171405430713050747340
private theorem box26356_2_gram23_checked : box26356_2_gram23.checkToFrom row26356Orientation.signs (fun _ => false) box26356_2_gram22_left = true :=
  Tree.checkToFrom_close_eq box26356_2_gram23_run (by decide +kernel)

private def box26356_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_2_gram22_right.bind (run row26356Orientation.signs 1 0x7320))).map Grid.toRows)
private def box26356_2_gram24_run0 : Option (Grid 12) := box26356_2_gram24_run0Rows.map Grid.ofRows
private theorem box26356_2_gram24_run0_eq : (box26356_2_gram22_right.bind (run row26356Orientation.signs 1 0x7320)) = box26356_2_gram24_run0 := by decide +kernel

private theorem box26356_2_gram24_run : box26356_2_gram22_right.bind (run row26356Orientation.signs 1 0x7320) = box26356_2_gram24_run0 :=
  box26356_2_gram24_run0_eq

private def box26356_2_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_2_gram24_run0 0 0 4 7 (-66588335732533) false).map Grid.toRows)
private def box26356_2_gram24_left : Option (Grid 12) := box26356_2_gram24_leftRows.map Grid.ofRows
private theorem box26356_2_gram24_left_eq : splitChild? row26356Orientation.signs box26356_2_gram24_run0 0 0 4 7 (-66588335732533) false = box26356_2_gram24_left := by decide +kernel

private def box26356_2_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_2_gram24_run0 0 0 4 7 (-66588335732533) true).map Grid.toRows)
private def box26356_2_gram24_right : Option (Grid 12) := box26356_2_gram24_rightRows.map Grid.ofRows
private theorem box26356_2_gram24_right_eq : splitChild? row26356Orientation.signs box26356_2_gram24_run0 0 0 4 7 (-66588335732533) true = box26356_2_gram24_right := by decide +kernel

private def box26356_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_2_gram24_left.bind (run row26356Orientation.signs 1 0x7340))).map Grid.toRows)
private def box26356_2_gram25_run0 : Option (Grid 12) := box26356_2_gram25_run0Rows.map Grid.ofRows
private theorem box26356_2_gram25_run0_eq : (box26356_2_gram24_left.bind (run row26356Orientation.signs 1 0x7340)) = box26356_2_gram25_run0 := by decide +kernel

private theorem box26356_2_gram25_run : box26356_2_gram24_left.bind (run row26356Orientation.signs 1 0x7340) = box26356_2_gram25_run0 :=
  box26356_2_gram25_run0_eq

private def box26356_2_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_2_gram25_run0 0 0 0 7 (181253358242383) false).map Grid.toRows)
private def box26356_2_gram25_left : Option (Grid 12) := box26356_2_gram25_leftRows.map Grid.ofRows
private theorem box26356_2_gram25_left_eq : splitChild? row26356Orientation.signs box26356_2_gram25_run0 0 0 0 7 (181253358242383) false = box26356_2_gram25_left := by decide +kernel

private def box26356_2_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_2_gram25_run0 0 0 0 7 (181253358242383) true).map Grid.toRows)
private def box26356_2_gram25_right : Option (Grid 12) := box26356_2_gram25_rightRows.map Grid.ofRows
private theorem box26356_2_gram25_right_eq : splitChild? row26356Orientation.signs box26356_2_gram25_run0 0 0 0 7 (181253358242383) true = box26356_2_gram25_right := by decide +kernel

private def box26356_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_2_gram25_left.bind (run row26356Orientation.signs 8 0x71b8b195b574b7549154547171407130))).map Grid.toRows)
private def box26356_2_gram26_run0 : Option (Grid 12) := box26356_2_gram26_run0Rows.map Grid.ofRows
private theorem box26356_2_gram26_run0_eq : (box26356_2_gram25_left.bind (run row26356Orientation.signs 8 0x71b8b195b574b7549154547171407130)) = box26356_2_gram26_run0 := by decide +kernel

private theorem box26356_2_gram26_run : box26356_2_gram25_left.bind (run row26356Orientation.signs 8 0x71b8b195b574b7549154547171407130) = box26356_2_gram26_run0 :=
  box26356_2_gram26_run0_eq

def box26356_2_gram26 : Tree 12 := .close 8 0x71b8b195b574b7549154547171407130
private theorem box26356_2_gram26_checked : box26356_2_gram26.checkToFrom row26356Orientation.signs (fun _ => false) box26356_2_gram25_left = true :=
  Tree.checkToFrom_close_eq box26356_2_gram26_run (by decide +kernel)

private def box26356_2_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_2_gram25_right.bind (run row26356Orientation.signs 15 0xb781b741713073b8b187b395b195b574b754915454717140713073407320))).map Grid.toRows)
private def box26356_2_gram27_run0 : Option (Grid 12) := box26356_2_gram27_run0Rows.map Grid.ofRows
private theorem box26356_2_gram27_run0_eq : (box26356_2_gram25_right.bind (run row26356Orientation.signs 15 0xb781b741713073b8b187b395b195b574b754915454717140713073407320)) = box26356_2_gram27_run0 := by decide +kernel

private theorem box26356_2_gram27_run : box26356_2_gram25_right.bind (run row26356Orientation.signs 15 0xb781b741713073b8b187b395b195b574b754915454717140713073407320) = box26356_2_gram27_run0 :=
  box26356_2_gram27_run0_eq

def box26356_2_gram27 : Tree 12 := .close 15 0xb781b741713073b8b187b395b195b574b754915454717140713073407320
private theorem box26356_2_gram27_checked : box26356_2_gram27.checkToFrom row26356Orientation.signs (fun _ => false) box26356_2_gram25_right = true :=
  Tree.checkToFrom_close_eq box26356_2_gram27_run (by decide +kernel)

def box26356_2_gram25 : Tree 12 := .split 1 0x7340 0 7 (181253358242383) box26356_2_gram26 box26356_2_gram27
private theorem box26356_2_gram25_checked : box26356_2_gram25.checkToFrom row26356Orientation.signs (fun _ => false) box26356_2_gram24_left = true :=
  Tree.checkToFrom_split_eq box26356_2_gram25_run box26356_2_gram25_left_eq box26356_2_gram25_right_eq box26356_2_gram26_checked box26356_2_gram27_checked

private def box26356_2_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_2_gram24_right.bind (run row26356Orientation.signs 8 0x743173407140713073b8b395b794b574))).map Grid.toRows)
private def box26356_2_gram28_run0 : Option (Grid 12) := box26356_2_gram28_run0Rows.map Grid.ofRows
private theorem box26356_2_gram28_run0_eq : (box26356_2_gram24_right.bind (run row26356Orientation.signs 8 0x743173407140713073b8b395b794b574)) = box26356_2_gram28_run0 := by decide +kernel

private theorem box26356_2_gram28_run : box26356_2_gram24_right.bind (run row26356Orientation.signs 8 0x743173407140713073b8b395b794b574) = box26356_2_gram28_run0 :=
  box26356_2_gram28_run0_eq

def box26356_2_gram28 : Tree 12 := .close 8 0x743173407140713073b8b395b794b574
private theorem box26356_2_gram28_checked : box26356_2_gram28.checkToFrom row26356Orientation.signs (fun _ => false) box26356_2_gram24_right = true :=
  Tree.checkToFrom_close_eq box26356_2_gram28_run (by decide +kernel)

def box26356_2_gram24 : Tree 12 := .split 1 0x7320 4 7 (-66588335732533) box26356_2_gram25 box26356_2_gram28
private theorem box26356_2_gram24_checked : box26356_2_gram24.checkToFrom row26356Orientation.signs (fun _ => false) box26356_2_gram22_right = true :=
  Tree.checkToFrom_split_eq box26356_2_gram24_run box26356_2_gram24_left_eq box26356_2_gram24_right_eq box26356_2_gram25_checked box26356_2_gram28_checked

def box26356_2_gram22 : Tree 12 := .split 1 0x5497 0 7 (157610525625455) box26356_2_gram23 box26356_2_gram24
private theorem box26356_2_gram22_checked : box26356_2_gram22.checkToFrom row26356Orientation.signs (fun _ => false) box26356_2_gram4_right = true :=
  Tree.checkToFrom_split_eq box26356_2_gram22_run box26356_2_gram22_left_eq box26356_2_gram22_right_eq box26356_2_gram23_checked box26356_2_gram24_checked

def box26356_2_gram4 : Tree 12 := .split 0 0x0 4 7 (-112690954108126) box26356_2_gram5 box26356_2_gram22
private theorem box26356_2_gram4_checked : box26356_2_gram4.checkToFrom row26356Orientation.signs (fun _ => false) box26356_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box26356_2_gram4_run box26356_2_gram4_left_eq box26356_2_gram4_right_eq box26356_2_gram5_checked box26356_2_gram22_checked

def box26356_2_gram0 : Tree 12 := .split 7 0x86b454935093b043904352618531 0 7 (110324860391599) box26356_2_gram1 box26356_2_gram4
private theorem box26356_2_gram0_checked : box26356_2_gram0.checkToFrom row26356Orientation.signs (fun _ => false) box26356_2_start = true :=
  Tree.checkToFrom_split_eq box26356_2_gram0_run box26356_2_gram0_left_eq box26356_2_gram0_right_eq box26356_2_gram1_checked box26356_2_gram4_checked

def box26356_2 : CoherenceTree 12 := .box box26356_2_gram0

theorem box26356_2_checked : box26356_2.withAngles row26356Pattern row26356Orientation.signs row26356Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26356Pattern) (s := row26356Orientation.signs) (cuts := row26356Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box26356_2_gram0)
    box26356_2_start_eq box26356_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
