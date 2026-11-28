module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26376 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26376_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26376Pattern row26376Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box26376_6_start : Option (Grid 12) := box26376_6_startRows.map Grid.ofRows
private theorem box26376_6_start_eq : (some (angleStart row26376Pattern row26376Cuts (206004498580110, 206373934487043))) = box26376_6_start := by decide +kernel

private def box26376_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_6_start.bind (run row26376Orientation.signs 3 0xb3959043a651))).map Grid.toRows)
private def box26376_6_gram0_run0 : Option (Grid 12) := box26376_6_gram0_run0Rows.map Grid.ofRows
private theorem box26376_6_gram0_run0_eq : (box26376_6_start.bind (run row26376Orientation.signs 3 0xb3959043a651)) = box26376_6_gram0_run0 := by decide +kernel

private theorem box26376_6_gram0_run : box26376_6_start.bind (run row26376Orientation.signs 3 0xb3959043a651) = box26376_6_gram0_run0 :=
  box26376_6_gram0_run0_eq

private def box26376_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_6_gram0_run0 0 0 3 11 (-103617387801500) false).map Grid.toRows)
private def box26376_6_gram0_left : Option (Grid 12) := box26376_6_gram0_leftRows.map Grid.ofRows
private theorem box26376_6_gram0_left_eq : splitChild? row26376Orientation.signs box26376_6_gram0_run0 0 0 3 11 (-103617387801500) false = box26376_6_gram0_left := by decide +kernel

private def box26376_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_6_gram0_run0 0 0 3 11 (-103617387801500) true).map Grid.toRows)
private def box26376_6_gram0_right : Option (Grid 12) := box26376_6_gram0_rightRows.map Grid.ofRows
private theorem box26376_6_gram0_right_eq : splitChild? row26376Orientation.signs box26376_6_gram0_run0 0 0 3 11 (-103617387801500) true = box26376_6_gram0_right := by decide +kernel

private def box26376_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_6_gram0_left.bind (run row26376Orientation.signs 3 0xa3b8ba53b143))).map Grid.toRows)
private def box26376_6_gram1_run0 : Option (Grid 12) := box26376_6_gram1_run0Rows.map Grid.ofRows
private theorem box26376_6_gram1_run0_eq : (box26376_6_gram0_left.bind (run row26376Orientation.signs 3 0xa3b8ba53b143)) = box26376_6_gram1_run0 := by decide +kernel

private theorem box26376_6_gram1_run : box26376_6_gram0_left.bind (run row26376Orientation.signs 3 0xa3b8ba53b143) = box26376_6_gram1_run0 :=
  box26376_6_gram1_run0_eq

private def box26376_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_6_gram1_run0 0 0 1 11 (80692933940212) false).map Grid.toRows)
private def box26376_6_gram1_left : Option (Grid 12) := box26376_6_gram1_leftRows.map Grid.ofRows
private theorem box26376_6_gram1_left_eq : splitChild? row26376Orientation.signs box26376_6_gram1_run0 0 0 1 11 (80692933940212) false = box26376_6_gram1_left := by decide +kernel

private def box26376_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_6_gram1_run0 0 0 1 11 (80692933940212) true).map Grid.toRows)
private def box26376_6_gram1_right : Option (Grid 12) := box26376_6_gram1_rightRows.map Grid.ofRows
private theorem box26376_6_gram1_right_eq : splitChild? row26376Orientation.signs box26376_6_gram1_run0 0 0 1 11 (80692933940212) true = box26376_6_gram1_right := by decide +kernel

private def box26376_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_6_gram1_left.bind (run row26376Orientation.signs 4 0xb3a8a395a9b1ba51))).map Grid.toRows)
private def box26376_6_gram2_run0 : Option (Grid 12) := box26376_6_gram2_run0Rows.map Grid.ofRows
private theorem box26376_6_gram2_run0_eq : (box26376_6_gram1_left.bind (run row26376Orientation.signs 4 0xb3a8a395a9b1ba51)) = box26376_6_gram2_run0 := by decide +kernel

private theorem box26376_6_gram2_run : box26376_6_gram1_left.bind (run row26376Orientation.signs 4 0xb3a8a395a9b1ba51) = box26376_6_gram2_run0 :=
  box26376_6_gram2_run0_eq

def box26376_6_gram2 : Tree 12 := .close 4 0xb3a8a395a9b1ba51
private theorem box26376_6_gram2_checked : box26376_6_gram2.checkToFrom row26376Orientation.signs (fun _ => false) box26376_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box26376_6_gram2_run (by decide +kernel)

private def box26376_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_6_gram1_right.bind (run row26376Orientation.signs 19 0xa953a3b8a395a9b3ba83ba53a395a9b3a9b1b31091b5b043b431b310b143b043b381b041b431))).map Grid.toRows)
private def box26376_6_gram3_run0 : Option (Grid 12) := box26376_6_gram3_run0Rows.map Grid.ofRows
private theorem box26376_6_gram3_run0_eq : (box26376_6_gram1_right.bind (run row26376Orientation.signs 19 0xa953a3b8a395a9b3ba83ba53a395a9b3a9b1b31091b5b043b431b310b143b043b381b041b431)) = box26376_6_gram3_run0 := by decide +kernel

private theorem box26376_6_gram3_run : box26376_6_gram1_right.bind (run row26376Orientation.signs 19 0xa953a3b8a395a9b3ba83ba53a395a9b3a9b1b31091b5b043b431b310b143b043b381b041b431) = box26376_6_gram3_run0 :=
  box26376_6_gram3_run0_eq

def box26376_6_gram3 : Tree 12 := .close 19 0xa953a3b8a395a9b3ba83ba53a395a9b3a9b1b31091b5b043b431b310b143b043b381b041b431
private theorem box26376_6_gram3_checked : box26376_6_gram3.checkToFrom row26376Orientation.signs (fun _ => false) box26376_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box26376_6_gram3_run (by decide +kernel)

def box26376_6_gram1 : Tree 12 := .split 3 0xa3b8ba53b143 1 11 (80692933940212) box26376_6_gram2 box26376_6_gram3
private theorem box26376_6_gram1_checked : box26376_6_gram1.checkToFrom row26376Orientation.signs (fun _ => false) box26376_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box26376_6_gram1_run box26376_6_gram1_left_eq box26376_6_gram1_right_eq box26376_6_gram2_checked box26376_6_gram3_checked

private theorem box26376_6_gram4_run : box26376_6_gram0_right.bind (run row26376Orientation.signs 0 0x0) = box26376_6_gram0_right :=
  run_from_zero row26376Orientation.signs 0 box26376_6_gram0_right

private def box26376_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_6_gram0_right 0 0 1 11 (83992751592246) false).map Grid.toRows)
private def box26376_6_gram4_left : Option (Grid 12) := box26376_6_gram4_leftRows.map Grid.ofRows
private theorem box26376_6_gram4_left_eq : splitChild? row26376Orientation.signs box26376_6_gram0_right 0 0 1 11 (83992751592246) false = box26376_6_gram4_left := by decide +kernel

private def box26376_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_6_gram0_right 0 0 1 11 (83992751592246) true).map Grid.toRows)
private def box26376_6_gram4_right : Option (Grid 12) := box26376_6_gram4_rightRows.map Grid.ofRows
private theorem box26376_6_gram4_right_eq : splitChild? row26376Orientation.signs box26376_6_gram0_right 0 0 1 11 (83992751592246) true = box26376_6_gram4_right := by decide +kernel

private def box26376_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_6_gram4_left.bind (run row26376Orientation.signs 32 0x409790877094706287a176a187a074a0a4907190a620a420a410a297a09742b6b293706276a1a0813290321071b992a7a29771a56094809396b1a0b1b7a1b431b031216071b975a9b3a892a7a297b9a598a5b7a5a495a39560945493b09398b196b185a15491a951b0519341904185bab9a598a591a5a9b1a6b185b1ba51a03185ba91baa6b892a7a1b5b1a5a395a9b1ba81ba51))).map Grid.toRows)
private def box26376_6_gram5_run0 : Option (Grid 12) := box26376_6_gram5_run0Rows.map Grid.ofRows
private theorem box26376_6_gram5_run0_eq : (box26376_6_gram4_left.bind (run row26376Orientation.signs 32 0x409790877094706287a176a187a074a0a4907190a620a420a410a297a09742b6b293706276a1a0813290321071b992a7a29771a56094809396b1a0b1b7a1b431b031216071b975a9b3a892a7a297b9a598a5b7a5a495a39560945493b09398b196b185a15491a951b0519341904185bab9a598a591a5a9b1a6b185b1ba51a03185ba91baa6b892a7a1b5b1a5a395a9b1ba81ba51)) = box26376_6_gram5_run0 := by decide +kernel

private def box26376_6_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_6_gram5_run0.bind (run row26376Orientation.signs 32 0x409790877094706287a176a187a074a0a4907190a620a420a410a297a09742b6b293706276a1a0813290321071b992a7a29771a56094809396b1a0b1b7a1b431b031216071b975a9b3a892a7a297b9a598a5b7a5))).map Grid.toRows)
private def box26376_6_gram5_run32 : Option (Grid 12) := box26376_6_gram5_run32Rows.map Grid.ofRows
private theorem box26376_6_gram5_run32_eq : (box26376_6_gram5_run0.bind (run row26376Orientation.signs 32 0x409790877094706287a176a187a074a0a4907190a620a420a410a297a09742b6b293706276a1a0813290321071b992a7a29771a56094809396b1a0b1b7a1b431b031216071b975a9b3a892a7a297b9a598a5b7a5)) = box26376_6_gram5_run32 := by decide +kernel

private def box26376_6_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_6_gram5_run32.bind (run row26376Orientation.signs 10 0x409790877094706287a176a187a074a0a4907190))).map Grid.toRows)
private def box26376_6_gram5_run64 : Option (Grid 12) := box26376_6_gram5_run64Rows.map Grid.ofRows
private theorem box26376_6_gram5_run64_eq : (box26376_6_gram5_run32.bind (run row26376Orientation.signs 10 0x409790877094706287a176a187a074a0a4907190)) = box26376_6_gram5_run64 := by decide +kernel

private theorem box26376_6_gram5_run : box26376_6_gram4_left.bind (run row26376Orientation.signs 74 0x409790877094706287a176a187a074a0a4907190a620a420a410a297a09742b6b293706276a1a0813290321071b992a7a29771a56094809396b1a0b1b7a1b431b031216071b975a9b3a892a7a297b9a598a5b7a5a495a39560945493b09398b196b185a15491a951b0519341904185bab9a598a591a5a9b1a6b185b1ba51a03185ba91baa6b892a7a1b5b1a5a395a9b1ba81ba51) = box26376_6_gram5_run64 :=
  run_from_eq row26376Orientation.signs 32 42 0x409790877094706287a176a187a074a0a4907190a620a420a410a297a09742b6b293706276a1a0813290321071b992a7a29771a56094809396b1a0b1b7a1b431b031216071b975a9b3a892a7a297b9a598a5b7a5a495a39560945493b09398b196b185a15491a951b0519341904185bab9a598a591a5a9b1a6b185b1ba51a03185ba91baa6b892a7a1b5b1a5a395a9b1ba81ba51 box26376_6_gram5_run0_eq (run_from_eq row26376Orientation.signs 32 10 0x409790877094706287a176a187a074a0a4907190a620a420a410a297a09742b6b293706276a1a0813290321071b992a7a29771a56094809396b1a0b1b7a1b431b031216071b975a9b3a892a7a297b9a598a5b7a5 box26376_6_gram5_run32_eq (box26376_6_gram5_run64_eq))

def box26376_6_gram5 : Tree 12 := .close 74 0x409790877094706287a176a187a074a0a4907190a620a420a410a297a09742b6b293706276a1a0813290321071b992a7a29771a56094809396b1a0b1b7a1b431b031216071b975a9b3a892a7a297b9a598a5b7a5a495a39560945493b09398b196b185a15491a951b0519341904185bab9a598a591a5a9b1a6b185b1ba51a03185ba91baa6b892a7a1b5b1a5a395a9b1ba81ba51
private theorem box26376_6_gram5_checked : box26376_6_gram5.checkToFrom row26376Orientation.signs (fun _ => false) box26376_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box26376_6_gram5_run (by decide +kernel)

private def box26376_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_6_gram4_right.bind (run row26376Orientation.signs 2 0xba81b041))).map Grid.toRows)
private def box26376_6_gram6_run0 : Option (Grid 12) := box26376_6_gram6_run0Rows.map Grid.ofRows
private theorem box26376_6_gram6_run0_eq : (box26376_6_gram4_right.bind (run row26376Orientation.signs 2 0xba81b041)) = box26376_6_gram6_run0 := by decide +kernel

private theorem box26376_6_gram6_run : box26376_6_gram4_right.bind (run row26376Orientation.signs 2 0xba81b041) = box26376_6_gram6_run0 :=
  box26376_6_gram6_run0_eq

private def box26376_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_6_gram6_run0 0 0 3 11 (-61840747943739) false).map Grid.toRows)
private def box26376_6_gram6_left : Option (Grid 12) := box26376_6_gram6_leftRows.map Grid.ofRows
private theorem box26376_6_gram6_left_eq : splitChild? row26376Orientation.signs box26376_6_gram6_run0 0 0 3 11 (-61840747943739) false = box26376_6_gram6_left := by decide +kernel

private def box26376_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_6_gram6_run0 0 0 3 11 (-61840747943739) true).map Grid.toRows)
private def box26376_6_gram6_right : Option (Grid 12) := box26376_6_gram6_rightRows.map Grid.ofRows
private theorem box26376_6_gram6_right_eq : splitChild? row26376Orientation.signs box26376_6_gram6_run0 0 0 3 11 (-61840747943739) true = box26376_6_gram6_right := by decide +kernel

private def box26376_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_6_gram6_left.bind (run row26376Orientation.signs 1 0xa3b8))).map Grid.toRows)
private def box26376_6_gram7_run0 : Option (Grid 12) := box26376_6_gram7_run0Rows.map Grid.ofRows
private theorem box26376_6_gram7_run0_eq : (box26376_6_gram6_left.bind (run row26376Orientation.signs 1 0xa3b8)) = box26376_6_gram7_run0 := by decide +kernel

private theorem box26376_6_gram7_run : box26376_6_gram6_left.bind (run row26376Orientation.signs 1 0xa3b8) = box26376_6_gram7_run0 :=
  box26376_6_gram7_run0_eq

private def box26376_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_6_gram7_run0 0 0 1 11 (111642438320396) false).map Grid.toRows)
private def box26376_6_gram7_left : Option (Grid 12) := box26376_6_gram7_leftRows.map Grid.ofRows
private theorem box26376_6_gram7_left_eq : splitChild? row26376Orientation.signs box26376_6_gram7_run0 0 0 1 11 (111642438320396) false = box26376_6_gram7_left := by decide +kernel

private def box26376_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_6_gram7_run0 0 0 1 11 (111642438320396) true).map Grid.toRows)
private def box26376_6_gram7_right : Option (Grid 12) := box26376_6_gram7_rightRows.map Grid.ofRows
private theorem box26376_6_gram7_right_eq : splitChild? row26376Orientation.signs box26376_6_gram7_run0 0 0 1 11 (111642438320396) true = box26376_6_gram7_right := by decide +kernel

private def box26376_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_6_gram7_left.bind (run row26376Orientation.signs 21 0xb3a8ba93a95393baa3b8b3a8b9a5a9b3ba93ba83a3b8b3a8a395a9b3ba83ba53a3b8a395a9b3ba81ba51))).map Grid.toRows)
private def box26376_6_gram8_run0 : Option (Grid 12) := box26376_6_gram8_run0Rows.map Grid.ofRows
private theorem box26376_6_gram8_run0_eq : (box26376_6_gram7_left.bind (run row26376Orientation.signs 21 0xb3a8ba93a95393baa3b8b3a8b9a5a9b3ba93ba83a3b8b3a8a395a9b3ba83ba53a3b8a395a9b3ba81ba51)) = box26376_6_gram8_run0 := by decide +kernel

private theorem box26376_6_gram8_run : box26376_6_gram7_left.bind (run row26376Orientation.signs 21 0xb3a8ba93a95393baa3b8b3a8b9a5a9b3ba93ba83a3b8b3a8a395a9b3ba83ba53a3b8a395a9b3ba81ba51) = box26376_6_gram8_run0 :=
  box26376_6_gram8_run0_eq

def box26376_6_gram8 : Tree 12 := .close 21 0xb3a8ba93a95393baa3b8b3a8b9a5a9b3ba93ba83a3b8b3a8a395a9b3ba83ba53a3b8a395a9b3ba81ba51
private theorem box26376_6_gram8_checked : box26376_6_gram8.checkToFrom row26376Orientation.signs (fun _ => false) box26376_6_gram7_left = true :=
  Tree.checkToFrom_close_eq box26376_6_gram8_run (by decide +kernel)

private def box26376_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_6_gram7_right.bind (run row26376Orientation.signs 18 0xb3a9a3b8b3a8b9a5a9b3ba93a3b8b3a8a9b3ba83ba53a395a9b3ba83a3b8a395a9b3ba81))).map Grid.toRows)
private def box26376_6_gram9_run0 : Option (Grid 12) := box26376_6_gram9_run0Rows.map Grid.ofRows
private theorem box26376_6_gram9_run0_eq : (box26376_6_gram7_right.bind (run row26376Orientation.signs 18 0xb3a9a3b8b3a8b9a5a9b3ba93a3b8b3a8a9b3ba83ba53a395a9b3ba83a3b8a395a9b3ba81)) = box26376_6_gram9_run0 := by decide +kernel

private theorem box26376_6_gram9_run : box26376_6_gram7_right.bind (run row26376Orientation.signs 18 0xb3a9a3b8b3a8b9a5a9b3ba93a3b8b3a8a9b3ba83ba53a395a9b3ba83a3b8a395a9b3ba81) = box26376_6_gram9_run0 :=
  box26376_6_gram9_run0_eq

def box26376_6_gram9 : Tree 12 := .close 18 0xb3a9a3b8b3a8b9a5a9b3ba93a3b8b3a8a9b3ba83ba53a395a9b3ba83a3b8a395a9b3ba81
private theorem box26376_6_gram9_checked : box26376_6_gram9.checkToFrom row26376Orientation.signs (fun _ => false) box26376_6_gram7_right = true :=
  Tree.checkToFrom_close_eq box26376_6_gram9_run (by decide +kernel)

def box26376_6_gram7 : Tree 12 := .split 1 0xa3b8 1 11 (111642438320396) box26376_6_gram8 box26376_6_gram9
private theorem box26376_6_gram7_checked : box26376_6_gram7.checkToFrom row26376Orientation.signs (fun _ => false) box26376_6_gram6_left = true :=
  Tree.checkToFrom_split_eq box26376_6_gram7_run box26376_6_gram7_left_eq box26376_6_gram7_right_eq box26376_6_gram8_checked box26376_6_gram9_checked

private theorem box26376_6_gram10_run : box26376_6_gram6_right.bind (run row26376Orientation.signs 0 0x0) = box26376_6_gram6_right :=
  run_from_zero row26376Orientation.signs 0 box26376_6_gram6_right

private def box26376_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_6_gram6_right 0 0 1 11 (111642438320396) false).map Grid.toRows)
private def box26376_6_gram10_left : Option (Grid 12) := box26376_6_gram10_leftRows.map Grid.ofRows
private theorem box26376_6_gram10_left_eq : splitChild? row26376Orientation.signs box26376_6_gram6_right 0 0 1 11 (111642438320396) false = box26376_6_gram10_left := by decide +kernel

private def box26376_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_6_gram6_right 0 0 1 11 (111642438320396) true).map Grid.toRows)
private def box26376_6_gram10_right : Option (Grid 12) := box26376_6_gram10_rightRows.map Grid.ofRows
private theorem box26376_6_gram10_right_eq : splitChild? row26376Orientation.signs box26376_6_gram6_right 0 0 1 11 (111642438320396) true = box26376_6_gram10_right := by decide +kernel

private theorem box26376_6_gram11_run : box26376_6_gram10_left.bind (run row26376Orientation.signs 0 0x0) = box26376_6_gram10_left :=
  run_from_zero row26376Orientation.signs 0 box26376_6_gram10_left

private def box26376_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_6_gram10_left 0 0 3 11 (-40952428014859) false).map Grid.toRows)
private def box26376_6_gram11_left : Option (Grid 12) := box26376_6_gram11_leftRows.map Grid.ofRows
private theorem box26376_6_gram11_left_eq : splitChild? row26376Orientation.signs box26376_6_gram10_left 0 0 3 11 (-40952428014859) false = box26376_6_gram11_left := by decide +kernel

private def box26376_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_6_gram10_left 0 0 3 11 (-40952428014859) true).map Grid.toRows)
private def box26376_6_gram11_right : Option (Grid 12) := box26376_6_gram11_rightRows.map Grid.ofRows
private theorem box26376_6_gram11_right_eq : splitChild? row26376Orientation.signs box26376_6_gram10_left 0 0 3 11 (-40952428014859) true = box26376_6_gram11_right := by decide +kernel

private def box26376_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_6_gram11_left.bind (run row26376Orientation.signs 3 0xa9b1ba8181b3))).map Grid.toRows)
private def box26376_6_gram12_run0 : Option (Grid 12) := box26376_6_gram12_run0Rows.map Grid.ofRows
private theorem box26376_6_gram12_run0_eq : (box26376_6_gram11_left.bind (run row26376Orientation.signs 3 0xa9b1ba8181b3)) = box26376_6_gram12_run0 := by decide +kernel

private theorem box26376_6_gram12_run : box26376_6_gram11_left.bind (run row26376Orientation.signs 3 0xa9b1ba8181b3) = box26376_6_gram12_run0 :=
  box26376_6_gram12_run0_eq

private def box26376_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_6_gram12_run0 0 0 1 11 (97817594956321) false).map Grid.toRows)
private def box26376_6_gram12_left : Option (Grid 12) := box26376_6_gram12_leftRows.map Grid.ofRows
private theorem box26376_6_gram12_left_eq : splitChild? row26376Orientation.signs box26376_6_gram12_run0 0 0 1 11 (97817594956321) false = box26376_6_gram12_left := by decide +kernel

private def box26376_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_6_gram12_run0 0 0 1 11 (97817594956321) true).map Grid.toRows)
private def box26376_6_gram12_right : Option (Grid 12) := box26376_6_gram12_rightRows.map Grid.ofRows
private theorem box26376_6_gram12_right_eq : splitChild? row26376Orientation.signs box26376_6_gram12_run0 0 0 1 11 (97817594956321) true = box26376_6_gram12_right := by decide +kernel

private def box26376_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_6_gram12_left.bind (run row26376Orientation.signs 24 0xb932b26132902130321032b992a7a297a9b1a2b192b1ba81b261ba51904121b0b210a1b591b381b3b95353b1ba81b031))).map Grid.toRows)
private def box26376_6_gram13_run0 : Option (Grid 12) := box26376_6_gram13_run0Rows.map Grid.ofRows
private theorem box26376_6_gram13_run0_eq : (box26376_6_gram12_left.bind (run row26376Orientation.signs 24 0xb932b26132902130321032b992a7a297a9b1a2b192b1ba81b261ba51904121b0b210a1b591b381b3b95353b1ba81b031)) = box26376_6_gram13_run0 := by decide +kernel

private theorem box26376_6_gram13_run : box26376_6_gram12_left.bind (run row26376Orientation.signs 24 0xb932b26132902130321032b992a7a297a9b1a2b192b1ba81b261ba51904121b0b210a1b591b381b3b95353b1ba81b031) = box26376_6_gram13_run0 :=
  box26376_6_gram13_run0_eq

def box26376_6_gram13 : Tree 12 := .close 24 0xb932b26132902130321032b992a7a297a9b1a2b192b1ba81b261ba51904121b0b210a1b591b381b3b95353b1ba81b031
private theorem box26376_6_gram13_checked : box26376_6_gram13.checkToFrom row26376Orientation.signs (fun _ => false) box26376_6_gram12_left = true :=
  Tree.checkToFrom_close_eq box26376_6_gram13_run (by decide +kernel)

private def box26376_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_6_gram12_right.bind (run row26376Orientation.signs 15 0x92a7a297a9b3ba833210a3b8ba5321b061b5a39563b4b95353b1b431b031))).map Grid.toRows)
private def box26376_6_gram14_run0 : Option (Grid 12) := box26376_6_gram14_run0Rows.map Grid.ofRows
private theorem box26376_6_gram14_run0_eq : (box26376_6_gram12_right.bind (run row26376Orientation.signs 15 0x92a7a297a9b3ba833210a3b8ba5321b061b5a39563b4b95353b1b431b031)) = box26376_6_gram14_run0 := by decide +kernel

private theorem box26376_6_gram14_run : box26376_6_gram12_right.bind (run row26376Orientation.signs 15 0x92a7a297a9b3ba833210a3b8ba5321b061b5a39563b4b95353b1b431b031) = box26376_6_gram14_run0 :=
  box26376_6_gram14_run0_eq

private def box26376_6_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_6_gram14_run0 0 0 3 11 (-51396587979299) false).map Grid.toRows)
private def box26376_6_gram14_left : Option (Grid 12) := box26376_6_gram14_leftRows.map Grid.ofRows
private theorem box26376_6_gram14_left_eq : splitChild? row26376Orientation.signs box26376_6_gram14_run0 0 0 3 11 (-51396587979299) false = box26376_6_gram14_left := by decide +kernel

private def box26376_6_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_6_gram14_run0 0 0 3 11 (-51396587979299) true).map Grid.toRows)
private def box26376_6_gram14_right : Option (Grid 12) := box26376_6_gram14_rightRows.map Grid.ofRows
private theorem box26376_6_gram14_right_eq : splitChild? row26376Orientation.signs box26376_6_gram14_run0 0 0 3 11 (-51396587979299) true = box26376_6_gram14_right := by decide +kernel

private def box26376_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_6_gram14_left.bind (run row26376Orientation.signs 26 0x312032b921b992a7a297b9a5a9b3ba83ba53b2a1a26121b0a3b892a7a297a6b5a1b5a395a9b365b3ba83ba53a65363b153b1b031))).map Grid.toRows)
private def box26376_6_gram15_run0 : Option (Grid 12) := box26376_6_gram15_run0Rows.map Grid.ofRows
private theorem box26376_6_gram15_run0_eq : (box26376_6_gram14_left.bind (run row26376Orientation.signs 26 0x312032b921b992a7a297b9a5a9b3ba83ba53b2a1a26121b0a3b892a7a297a6b5a1b5a395a9b365b3ba83ba53a65363b153b1b031)) = box26376_6_gram15_run0 := by decide +kernel

private theorem box26376_6_gram15_run : box26376_6_gram14_left.bind (run row26376Orientation.signs 26 0x312032b921b992a7a297b9a5a9b3ba83ba53b2a1a26121b0a3b892a7a297a6b5a1b5a395a9b365b3ba83ba53a65363b153b1b031) = box26376_6_gram15_run0 :=
  box26376_6_gram15_run0_eq

def box26376_6_gram15 : Tree 12 := .close 26 0x312032b921b992a7a297b9a5a9b3ba83ba53b2a1a26121b0a3b892a7a297a6b5a1b5a395a9b365b3ba83ba53a65363b153b1b031
private theorem box26376_6_gram15_checked : box26376_6_gram15.checkToFrom row26376Orientation.signs (fun _ => false) box26376_6_gram14_left = true :=
  Tree.checkToFrom_close_eq box26376_6_gram15_run (by decide +kernel)

private def box26376_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_6_gram14_right.bind (run row26376Orientation.signs 20 0x321032b921b992a7a29792b1b261a261213032b6a6b563b4a9b365b391b3b293ba83b95353b1b431))).map Grid.toRows)
private def box26376_6_gram16_run0 : Option (Grid 12) := box26376_6_gram16_run0Rows.map Grid.ofRows
private theorem box26376_6_gram16_run0_eq : (box26376_6_gram14_right.bind (run row26376Orientation.signs 20 0x321032b921b992a7a29792b1b261a261213032b6a6b563b4a9b365b391b3b293ba83b95353b1b431)) = box26376_6_gram16_run0 := by decide +kernel

private theorem box26376_6_gram16_run : box26376_6_gram14_right.bind (run row26376Orientation.signs 20 0x321032b921b992a7a29792b1b261a261213032b6a6b563b4a9b365b391b3b293ba83b95353b1b431) = box26376_6_gram16_run0 :=
  box26376_6_gram16_run0_eq

def box26376_6_gram16 : Tree 12 := .close 20 0x321032b921b992a7a29792b1b261a261213032b6a6b563b4a9b365b391b3b293ba83b95353b1b431
private theorem box26376_6_gram16_checked : box26376_6_gram16.checkToFrom row26376Orientation.signs (fun _ => false) box26376_6_gram14_right = true :=
  Tree.checkToFrom_close_eq box26376_6_gram16_run (by decide +kernel)

def box26376_6_gram14 : Tree 12 := .split 15 0x92a7a297a9b3ba833210a3b8ba5321b061b5a39563b4b95353b1b431b031 3 11 (-51396587979299) box26376_6_gram15 box26376_6_gram16
private theorem box26376_6_gram14_checked : box26376_6_gram14.checkToFrom row26376Orientation.signs (fun _ => false) box26376_6_gram12_right = true :=
  Tree.checkToFrom_split_eq box26376_6_gram14_run box26376_6_gram14_left_eq box26376_6_gram14_right_eq box26376_6_gram15_checked box26376_6_gram16_checked

def box26376_6_gram12 : Tree 12 := .split 3 0xa9b1ba8181b3 1 11 (97817594956321) box26376_6_gram13 box26376_6_gram14
private theorem box26376_6_gram12_checked : box26376_6_gram12.checkToFrom row26376Orientation.signs (fun _ => false) box26376_6_gram11_left = true :=
  Tree.checkToFrom_split_eq box26376_6_gram12_run box26376_6_gram12_left_eq box26376_6_gram12_right_eq box26376_6_gram13_checked box26376_6_gram14_checked

private def box26376_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_6_gram11_right.bind (run row26376Orientation.signs 5 0x21b063b491b3b431b031))).map Grid.toRows)
private def box26376_6_gram17_run0 : Option (Grid 12) := box26376_6_gram17_run0Rows.map Grid.ofRows
private theorem box26376_6_gram17_run0_eq : (box26376_6_gram11_right.bind (run row26376Orientation.signs 5 0x21b063b491b3b431b031)) = box26376_6_gram17_run0 := by decide +kernel

private theorem box26376_6_gram17_run : box26376_6_gram11_right.bind (run row26376Orientation.signs 5 0x21b063b491b3b431b031) = box26376_6_gram17_run0 :=
  box26376_6_gram17_run0_eq

private def box26376_6_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_6_gram17_run0 0 0 1 11 (97817594956321) false).map Grid.toRows)
private def box26376_6_gram17_left : Option (Grid 12) := box26376_6_gram17_leftRows.map Grid.ofRows
private theorem box26376_6_gram17_left_eq : splitChild? row26376Orientation.signs box26376_6_gram17_run0 0 0 1 11 (97817594956321) false = box26376_6_gram17_left := by decide +kernel

private def box26376_6_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_6_gram17_run0 0 0 1 11 (97817594956321) true).map Grid.toRows)
private def box26376_6_gram17_right : Option (Grid 12) := box26376_6_gram17_rightRows.map Grid.ofRows
private theorem box26376_6_gram17_right_eq : splitChild? row26376Orientation.signs box26376_6_gram17_run0 0 0 1 11 (97817594956321) true = box26376_6_gram17_right := by decide +kernel

private def box26376_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_6_gram17_left.bind (run row26376Orientation.signs 32 0xa972a9b1a2b1b261ba5192402140923042302130b210321092a7a29742b632b6a1b563b490b4619496b391b3b953a9b163b153b1ba81ba51b431b03121b0b210))).map Grid.toRows)
private def box26376_6_gram18_run0 : Option (Grid 12) := box26376_6_gram18_run0Rows.map Grid.ofRows
private theorem box26376_6_gram18_run0_eq : (box26376_6_gram17_left.bind (run row26376Orientation.signs 32 0xa972a9b1a2b1b261ba5192402140923042302130b210321092a7a29742b632b6a1b563b490b4619496b391b3b953a9b163b153b1ba81ba51b431b03121b0b210)) = box26376_6_gram18_run0 := by decide +kernel

private theorem box26376_6_gram18_run : box26376_6_gram17_left.bind (run row26376Orientation.signs 32 0xa972a9b1a2b1b261ba5192402140923042302130b210321092a7a29742b632b6a1b563b490b4619496b391b3b953a9b163b153b1ba81ba51b431b03121b0b210) = box26376_6_gram18_run0 :=
  box26376_6_gram18_run0_eq

def box26376_6_gram18 : Tree 12 := .close 32 0xa972a9b1a2b1b261ba5192402140923042302130b210321092a7a29742b632b6a1b563b490b4619496b391b3b953a9b163b153b1ba81ba51b431b03121b0b210
private theorem box26376_6_gram18_checked : box26376_6_gram18.checkToFrom row26376Orientation.signs (fun _ => false) box26376_6_gram17_left = true :=
  Tree.checkToFrom_close_eq box26376_6_gram18_run (by decide +kernel)

private def box26376_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_6_gram17_right.bind (run row26376Orientation.signs 30 0x329032409230932032b992a7b261a261a621214021303210a29742b632b6a6b565b3a9b192b1904121b0b21061b563b491b3b95353b1ba81b431b031))).map Grid.toRows)
private def box26376_6_gram19_run0 : Option (Grid 12) := box26376_6_gram19_run0Rows.map Grid.ofRows
private theorem box26376_6_gram19_run0_eq : (box26376_6_gram17_right.bind (run row26376Orientation.signs 30 0x329032409230932032b992a7b261a261a621214021303210a29742b632b6a6b565b3a9b192b1904121b0b21061b563b491b3b95353b1ba81b431b031)) = box26376_6_gram19_run0 := by decide +kernel

private theorem box26376_6_gram19_run : box26376_6_gram17_right.bind (run row26376Orientation.signs 30 0x329032409230932032b992a7b261a261a621214021303210a29742b632b6a6b565b3a9b192b1904121b0b21061b563b491b3b95353b1ba81b431b031) = box26376_6_gram19_run0 :=
  box26376_6_gram19_run0_eq

def box26376_6_gram19 : Tree 12 := .close 30 0x329032409230932032b992a7b261a261a621214021303210a29742b632b6a6b565b3a9b192b1904121b0b21061b563b491b3b95353b1ba81b431b031
private theorem box26376_6_gram19_checked : box26376_6_gram19.checkToFrom row26376Orientation.signs (fun _ => false) box26376_6_gram17_right = true :=
  Tree.checkToFrom_close_eq box26376_6_gram19_run (by decide +kernel)

def box26376_6_gram17 : Tree 12 := .split 5 0x21b063b491b3b431b031 1 11 (97817594956321) box26376_6_gram18 box26376_6_gram19
private theorem box26376_6_gram17_checked : box26376_6_gram17.checkToFrom row26376Orientation.signs (fun _ => false) box26376_6_gram11_right = true :=
  Tree.checkToFrom_split_eq box26376_6_gram17_run box26376_6_gram17_left_eq box26376_6_gram17_right_eq box26376_6_gram18_checked box26376_6_gram19_checked

def box26376_6_gram11 : Tree 12 := .split 0 0x0 3 11 (-40952428014859) box26376_6_gram12 box26376_6_gram17
private theorem box26376_6_gram11_checked : box26376_6_gram11.checkToFrom row26376Orientation.signs (fun _ => false) box26376_6_gram10_left = true :=
  Tree.checkToFrom_split_eq box26376_6_gram11_run box26376_6_gram11_left_eq box26376_6_gram11_right_eq box26376_6_gram12_checked box26376_6_gram17_checked

private def box26376_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_6_gram10_right.bind (run row26376Orientation.signs 16 0xb16565b1b16565b1b16565b1b16565b1a6b882b691b561b5b16586b1ba81b261))).map Grid.toRows)
private def box26376_6_gram20_run0 : Option (Grid 12) := box26376_6_gram20_run0Rows.map Grid.ofRows
private theorem box26376_6_gram20_run0_eq : (box26376_6_gram10_right.bind (run row26376Orientation.signs 16 0xb16565b1b16565b1b16565b1b16565b1a6b882b691b561b5b16586b1ba81b261)) = box26376_6_gram20_run0 := by decide +kernel

private theorem box26376_6_gram20_run : box26376_6_gram10_right.bind (run row26376Orientation.signs 16 0xb16565b1b16565b1b16565b1b16565b1a6b882b691b561b5b16586b1ba81b261) = box26376_6_gram20_run0 :=
  box26376_6_gram20_run0_eq

private def box26376_6_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_6_gram20_run0 0 0 3 11 (-40952428014859) false).map Grid.toRows)
private def box26376_6_gram20_left : Option (Grid 12) := box26376_6_gram20_leftRows.map Grid.ofRows
private theorem box26376_6_gram20_left_eq : splitChild? row26376Orientation.signs box26376_6_gram20_run0 0 0 3 11 (-40952428014859) false = box26376_6_gram20_left := by decide +kernel

private def box26376_6_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_6_gram20_run0 0 0 3 11 (-40952428014859) true).map Grid.toRows)
private def box26376_6_gram20_right : Option (Grid 12) := box26376_6_gram20_rightRows.map Grid.ofRows
private theorem box26376_6_gram20_right_eq : splitChild? row26376Orientation.signs box26376_6_gram20_run0 0 0 3 11 (-40952428014859) true = box26376_6_gram20_right := by decide +kernel

private def box26376_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_6_gram20_left.bind (run row26376Orientation.signs 1 0xa3b8))).map Grid.toRows)
private def box26376_6_gram21_run0 : Option (Grid 12) := box26376_6_gram21_run0Rows.map Grid.ofRows
private theorem box26376_6_gram21_run0_eq : (box26376_6_gram20_left.bind (run row26376Orientation.signs 1 0xa3b8)) = box26376_6_gram21_run0 := by decide +kernel

private theorem box26376_6_gram21_run : box26376_6_gram20_left.bind (run row26376Orientation.signs 1 0xa3b8) = box26376_6_gram21_run0 :=
  box26376_6_gram21_run0_eq

private def box26376_6_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_6_gram21_run0 0 0 3 11 (-51396587979299) false).map Grid.toRows)
private def box26376_6_gram21_left : Option (Grid 12) := box26376_6_gram21_leftRows.map Grid.ofRows
private theorem box26376_6_gram21_left_eq : splitChild? row26376Orientation.signs box26376_6_gram21_run0 0 0 3 11 (-51396587979299) false = box26376_6_gram21_left := by decide +kernel

private def box26376_6_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_6_gram21_run0 0 0 3 11 (-51396587979299) true).map Grid.toRows)
private def box26376_6_gram21_right : Option (Grid 12) := box26376_6_gram21_rightRows.map Grid.ofRows
private theorem box26376_6_gram21_right_eq : splitChild? row26376Orientation.signs box26376_6_gram21_run0 0 0 3 11 (-51396587979299) true = box26376_6_gram21_right := by decide +kernel

private def box26376_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_6_gram21_left.bind (run row26376Orientation.signs 32 0x312032b921b992a7a297b9a5a9b3a2b392b3b293ba83ba5391433250a3b892a7a297b9a5a395a9b35293ba83ba539253526153413290216093b892a7a29798a5a395609485b354b390535341504132a0549096b8a3b892a7a297a083ba5390438043a0419041a4b9ba9892a7a297a1b5b9a5a395a9b398b3ba839143a3b893b892a7b9a598a5a9b398b385b3ba83ba5386b185619841a395a9b381b3ba83814350b16031a3b8a495a3959864a9b384b354b391b3b04363b153b1b431))).map Grid.toRows)
private def box26376_6_gram22_run0 : Option (Grid 12) := box26376_6_gram22_run0Rows.map Grid.ofRows
private theorem box26376_6_gram22_run0_eq : (box26376_6_gram21_left.bind (run row26376Orientation.signs 32 0x312032b921b992a7a297b9a5a9b3a2b392b3b293ba83ba5391433250a3b892a7a297b9a5a395a9b35293ba83ba539253526153413290216093b892a7a29798a5a395609485b354b390535341504132a0549096b8a3b892a7a297a083ba5390438043a0419041a4b9ba9892a7a297a1b5b9a5a395a9b398b3ba839143a3b893b892a7b9a598a5a9b398b385b3ba83ba5386b185619841a395a9b381b3ba83814350b16031a3b8a495a3959864a9b384b354b391b3b04363b153b1b431)) = box26376_6_gram22_run0 := by decide +kernel

private def box26376_6_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_6_gram22_run0.bind (run row26376Orientation.signs 32 0x312032b921b992a7a297b9a5a9b3a2b392b3b293ba83ba5391433250a3b892a7a297b9a5a395a9b35293ba83ba539253526153413290216093b892a7a29798a5a395609485b354b390535341504132a0549096b8a3b892a7a297a083ba5390438043a0419041a4b9ba9892a7a297a1b5b9a5a395a9b398b3ba839143))).map Grid.toRows)
private def box26376_6_gram22_run32 : Option (Grid 12) := box26376_6_gram22_run32Rows.map Grid.ofRows
private theorem box26376_6_gram22_run32_eq : (box26376_6_gram22_run0.bind (run row26376Orientation.signs 32 0x312032b921b992a7a297b9a5a9b3a2b392b3b293ba83ba5391433250a3b892a7a297b9a5a395a9b35293ba83ba539253526153413290216093b892a7a29798a5a395609485b354b390535341504132a0549096b8a3b892a7a297a083ba5390438043a0419041a4b9ba9892a7a297a1b5b9a5a395a9b398b3ba839143)) = box26376_6_gram22_run32 := by decide +kernel

private def box26376_6_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_6_gram22_run32.bind (run row26376Orientation.signs 30 0x312032b921b992a7a297b9a5a9b3a2b392b3b293ba83ba5391433250a3b892a7a297b9a5a395a9b35293ba83ba539253526153413290216093b892a7))).map Grid.toRows)
private def box26376_6_gram22_run64 : Option (Grid 12) := box26376_6_gram22_run64Rows.map Grid.ofRows
private theorem box26376_6_gram22_run64_eq : (box26376_6_gram22_run32.bind (run row26376Orientation.signs 30 0x312032b921b992a7a297b9a5a9b3a2b392b3b293ba83ba5391433250a3b892a7a297b9a5a395a9b35293ba83ba539253526153413290216093b892a7)) = box26376_6_gram22_run64 := by decide +kernel

private theorem box26376_6_gram22_run : box26376_6_gram21_left.bind (run row26376Orientation.signs 94 0x312032b921b992a7a297b9a5a9b3a2b392b3b293ba83ba5391433250a3b892a7a297b9a5a395a9b35293ba83ba539253526153413290216093b892a7a29798a5a395609485b354b390535341504132a0549096b8a3b892a7a297a083ba5390438043a0419041a4b9ba9892a7a297a1b5b9a5a395a9b398b3ba839143a3b893b892a7b9a598a5a9b398b385b3ba83ba5386b185619841a395a9b381b3ba83814350b16031a3b8a495a3959864a9b384b354b391b3b04363b153b1b431) = box26376_6_gram22_run64 :=
  run_from_eq row26376Orientation.signs 32 62 0x312032b921b992a7a297b9a5a9b3a2b392b3b293ba83ba5391433250a3b892a7a297b9a5a395a9b35293ba83ba539253526153413290216093b892a7a29798a5a395609485b354b390535341504132a0549096b8a3b892a7a297a083ba5390438043a0419041a4b9ba9892a7a297a1b5b9a5a395a9b398b3ba839143a3b893b892a7b9a598a5a9b398b385b3ba83ba5386b185619841a395a9b381b3ba83814350b16031a3b8a495a3959864a9b384b354b391b3b04363b153b1b431 box26376_6_gram22_run0_eq (run_from_eq row26376Orientation.signs 32 30 0x312032b921b992a7a297b9a5a9b3a2b392b3b293ba83ba5391433250a3b892a7a297b9a5a395a9b35293ba83ba539253526153413290216093b892a7a29798a5a395609485b354b390535341504132a0549096b8a3b892a7a297a083ba5390438043a0419041a4b9ba9892a7a297a1b5b9a5a395a9b398b3ba839143 box26376_6_gram22_run32_eq (box26376_6_gram22_run64_eq))

def box26376_6_gram22 : Tree 12 := .close 94 0x312032b921b992a7a297b9a5a9b3a2b392b3b293ba83ba5391433250a3b892a7a297b9a5a395a9b35293ba83ba539253526153413290216093b892a7a29798a5a395609485b354b390535341504132a0549096b8a3b892a7a297a083ba5390438043a0419041a4b9ba9892a7a297a1b5b9a5a395a9b398b3ba839143a3b893b892a7b9a598a5a9b398b385b3ba83ba5386b185619841a395a9b381b3ba83814350b16031a3b8a495a3959864a9b384b354b391b3b04363b153b1b431
private theorem box26376_6_gram22_checked : box26376_6_gram22.checkToFrom row26376Orientation.signs (fun _ => false) box26376_6_gram21_left = true :=
  Tree.checkToFrom_close_eq box26376_6_gram22_run (by decide +kernel)

private def box26376_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_6_gram21_right.bind (run row26376Orientation.signs 21 0x92a7a9b3ba8385613210a395a9b381b3ba838143526198412160a395a9b398b384b391b3b95353b1b431))).map Grid.toRows)
private def box26376_6_gram23_run0 : Option (Grid 12) := box26376_6_gram23_run0Rows.map Grid.ofRows
private theorem box26376_6_gram23_run0_eq : (box26376_6_gram21_right.bind (run row26376Orientation.signs 21 0x92a7a9b3ba8385613210a395a9b381b3ba838143526198412160a395a9b398b384b391b3b95353b1b431)) = box26376_6_gram23_run0 := by decide +kernel

private theorem box26376_6_gram23_run : box26376_6_gram21_right.bind (run row26376Orientation.signs 21 0x92a7a9b3ba8385613210a395a9b381b3ba838143526198412160a395a9b398b384b391b3b95353b1b431) = box26376_6_gram23_run0 :=
  box26376_6_gram23_run0_eq

private def box26376_6_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_6_gram23_run0 0 0 1 11 (121637808940584) false).map Grid.toRows)
private def box26376_6_gram23_left : Option (Grid 12) := box26376_6_gram23_leftRows.map Grid.ofRows
private theorem box26376_6_gram23_left_eq : splitChild? row26376Orientation.signs box26376_6_gram23_run0 0 0 1 11 (121637808940584) false = box26376_6_gram23_left := by decide +kernel

private def box26376_6_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_6_gram23_run0 0 0 1 11 (121637808940584) true).map Grid.toRows)
private def box26376_6_gram23_right : Option (Grid 12) := box26376_6_gram23_rightRows.map Grid.ofRows
private theorem box26376_6_gram23_right_eq : splitChild? row26376Orientation.signs box26376_6_gram23_run0 0 0 1 11 (121637808940584) true = box26376_6_gram23_right := by decide +kernel

private def box26376_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_6_gram23_left.bind (run row26376Orientation.signs 29 0x209892a790538043906292b182a1a281b2618261603121b096b892a7a29798a5a98563b498b385b384b391b381b398b186b153b150b1b431b031))).map Grid.toRows)
private def box26376_6_gram24_run0 : Option (Grid 12) := box26376_6_gram24_run0Rows.map Grid.ofRows
private theorem box26376_6_gram24_run0_eq : (box26376_6_gram23_left.bind (run row26376Orientation.signs 29 0x209892a790538043906292b182a1a281b2618261603121b096b892a7a29798a5a98563b498b385b384b391b381b398b186b153b150b1b431b031)) = box26376_6_gram24_run0 := by decide +kernel

private theorem box26376_6_gram24_run : box26376_6_gram23_left.bind (run row26376Orientation.signs 29 0x209892a790538043906292b182a1a281b2618261603121b096b892a7a29798a5a98563b498b385b384b391b381b398b186b153b150b1b431b031) = box26376_6_gram24_run0 :=
  box26376_6_gram24_run0_eq

def box26376_6_gram24 : Tree 12 := .close 29 0x209892a790538043906292b182a1a281b2618261603121b096b892a7a29798a5a98563b498b385b384b391b381b398b186b153b150b1b431b031
private theorem box26376_6_gram24_checked : box26376_6_gram24.checkToFrom row26376Orientation.signs (fun _ => false) box26376_6_gram23_left = true :=
  Tree.checkToFrom_close_eq box26376_6_gram24_run (by decide +kernel)

private def box26376_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_6_gram23_right.bind (run row26376Orientation.signs 29 0x92a7a297a9b392b3ba83ba53b95353b1b261a261a65121b03250a3b892a7a297a6b5a1b561b5a395b16593b4b95365b153b150b1ba81b431b031))).map Grid.toRows)
private def box26376_6_gram25_run0 : Option (Grid 12) := box26376_6_gram25_run0Rows.map Grid.ofRows
private theorem box26376_6_gram25_run0_eq : (box26376_6_gram23_right.bind (run row26376Orientation.signs 29 0x92a7a297a9b392b3ba83ba53b95353b1b261a261a65121b03250a3b892a7a297a6b5a1b561b5a395b16593b4b95365b153b150b1ba81b431b031)) = box26376_6_gram25_run0 := by decide +kernel

private theorem box26376_6_gram25_run : box26376_6_gram23_right.bind (run row26376Orientation.signs 29 0x92a7a297a9b392b3ba83ba53b95353b1b261a261a65121b03250a3b892a7a297a6b5a1b561b5a395b16593b4b95365b153b150b1ba81b431b031) = box26376_6_gram25_run0 :=
  box26376_6_gram25_run0_eq

def box26376_6_gram25 : Tree 12 := .close 29 0x92a7a297a9b392b3ba83ba53b95353b1b261a261a65121b03250a3b892a7a297a6b5a1b561b5a395b16593b4b95365b153b150b1ba81b431b031
private theorem box26376_6_gram25_checked : box26376_6_gram25.checkToFrom row26376Orientation.signs (fun _ => false) box26376_6_gram23_right = true :=
  Tree.checkToFrom_close_eq box26376_6_gram25_run (by decide +kernel)

def box26376_6_gram23 : Tree 12 := .split 21 0x92a7a9b3ba8385613210a395a9b381b3ba838143526198412160a395a9b398b384b391b3b95353b1b431 1 11 (121637808940584) box26376_6_gram24 box26376_6_gram25
private theorem box26376_6_gram23_checked : box26376_6_gram23.checkToFrom row26376Orientation.signs (fun _ => false) box26376_6_gram21_right = true :=
  Tree.checkToFrom_split_eq box26376_6_gram23_run box26376_6_gram23_left_eq box26376_6_gram23_right_eq box26376_6_gram24_checked box26376_6_gram25_checked

def box26376_6_gram21 : Tree 12 := .split 1 0xa3b8 3 11 (-51396587979299) box26376_6_gram22 box26376_6_gram23
private theorem box26376_6_gram21_checked : box26376_6_gram21.checkToFrom row26376Orientation.signs (fun _ => false) box26376_6_gram20_left = true :=
  Tree.checkToFrom_split_eq box26376_6_gram21_run box26376_6_gram21_left_eq box26376_6_gram21_right_eq box26376_6_gram22_checked box26376_6_gram23_checked

private def box26376_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_6_gram20_right.bind (run row26376Orientation.signs 2 0x32102160))).map Grid.toRows)
private def box26376_6_gram26_run0 : Option (Grid 12) := box26376_6_gram26_run0Rows.map Grid.ofRows
private theorem box26376_6_gram26_run0_eq : (box26376_6_gram20_right.bind (run row26376Orientation.signs 2 0x32102160)) = box26376_6_gram26_run0 := by decide +kernel

private theorem box26376_6_gram26_run : box26376_6_gram20_right.bind (run row26376Orientation.signs 2 0x32102160) = box26376_6_gram26_run0 :=
  box26376_6_gram26_run0_eq

private def box26376_6_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_6_gram26_run0 0 0 3 11 (-30508268050419) false).map Grid.toRows)
private def box26376_6_gram26_left : Option (Grid 12) := box26376_6_gram26_leftRows.map Grid.ofRows
private theorem box26376_6_gram26_left_eq : splitChild? row26376Orientation.signs box26376_6_gram26_run0 0 0 3 11 (-30508268050419) false = box26376_6_gram26_left := by decide +kernel

private def box26376_6_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_6_gram26_run0 0 0 3 11 (-30508268050419) true).map Grid.toRows)
private def box26376_6_gram26_right : Option (Grid 12) := box26376_6_gram26_rightRows.map Grid.ofRows
private theorem box26376_6_gram26_right_eq : splitChild? row26376Orientation.signs box26376_6_gram26_run0 0 0 3 11 (-30508268050419) true = box26376_6_gram26_right := by decide +kernel

private def box26376_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_6_gram26_left.bind (run row26376Orientation.signs 32 0x312032b992a721a6a165a9b365b3a681ba61b261a261a6212180a297a9b386b3b953925363b153b1a6818261526121803210a3b581b3ba8382612180a3b5a395b165a9b381b3ba83804382612180a395a9b386b365b384b3b953804363b153b1ba818261b43121b0a3b5a395b16586b365b384b381b3a9b163b153b1ba81b431b031b16565b381b3814363b163b484b391b353b1b431))).map Grid.toRows)
private def box26376_6_gram27_run0 : Option (Grid 12) := box26376_6_gram27_run0Rows.map Grid.ofRows
private theorem box26376_6_gram27_run0_eq : (box26376_6_gram26_left.bind (run row26376Orientation.signs 32 0x312032b992a721a6a165a9b365b3a681ba61b261a261a6212180a297a9b386b3b953925363b153b1a6818261526121803210a3b581b3ba8382612180a3b5a395b165a9b381b3ba83804382612180a395a9b386b365b384b3b953804363b153b1ba818261b43121b0a3b5a395b16586b365b384b381b3a9b163b153b1ba81b431b031b16565b381b3814363b163b484b391b353b1b431)) = box26376_6_gram27_run0 := by decide +kernel

private def box26376_6_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_6_gram27_run0.bind (run row26376Orientation.signs 32 0x312032b992a721a6a165a9b365b3a681ba61b261a261a6212180a297a9b386b3b953925363b153b1a6818261526121803210a3b581b3ba8382612180a3b5a395b165a9b381b3ba83804382612180a395a9b386b365b3))).map Grid.toRows)
private def box26376_6_gram27_run32 : Option (Grid 12) := box26376_6_gram27_run32Rows.map Grid.ofRows
private theorem box26376_6_gram27_run32_eq : (box26376_6_gram27_run0.bind (run row26376Orientation.signs 32 0x312032b992a721a6a165a9b365b3a681ba61b261a261a6212180a297a9b386b3b953925363b153b1a6818261526121803210a3b581b3ba8382612180a3b5a395b165a9b381b3ba83804382612180a395a9b386b365b3)) = box26376_6_gram27_run32 := by decide +kernel

private def box26376_6_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_6_gram27_run32.bind (run row26376Orientation.signs 11 0x312032b992a721a6a165a9b365b3a681ba61b261a261))).map Grid.toRows)
private def box26376_6_gram27_run64 : Option (Grid 12) := box26376_6_gram27_run64Rows.map Grid.ofRows
private theorem box26376_6_gram27_run64_eq : (box26376_6_gram27_run32.bind (run row26376Orientation.signs 11 0x312032b992a721a6a165a9b365b3a681ba61b261a261)) = box26376_6_gram27_run64 := by decide +kernel

private theorem box26376_6_gram27_run : box26376_6_gram26_left.bind (run row26376Orientation.signs 75 0x312032b992a721a6a165a9b365b3a681ba61b261a261a6212180a297a9b386b3b953925363b153b1a6818261526121803210a3b581b3ba8382612180a3b5a395b165a9b381b3ba83804382612180a395a9b386b365b384b3b953804363b153b1ba818261b43121b0a3b5a395b16586b365b384b381b3a9b163b153b1ba81b431b031b16565b381b3814363b163b484b391b353b1b431) = box26376_6_gram27_run64 :=
  run_from_eq row26376Orientation.signs 32 43 0x312032b992a721a6a165a9b365b3a681ba61b261a261a6212180a297a9b386b3b953925363b153b1a6818261526121803210a3b581b3ba8382612180a3b5a395b165a9b381b3ba83804382612180a395a9b386b365b384b3b953804363b153b1ba818261b43121b0a3b5a395b16586b365b384b381b3a9b163b153b1ba81b431b031b16565b381b3814363b163b484b391b353b1b431 box26376_6_gram27_run0_eq (run_from_eq row26376Orientation.signs 32 11 0x312032b992a721a6a165a9b365b3a681ba61b261a261a6212180a297a9b386b3b953925363b153b1a6818261526121803210a3b581b3ba8382612180a3b5a395b165a9b381b3ba83804382612180a395a9b386b365b3 box26376_6_gram27_run32_eq (box26376_6_gram27_run64_eq))

def box26376_6_gram27 : Tree 12 := .close 75 0x312032b992a721a6a165a9b365b3a681ba61b261a261a6212180a297a9b386b3b953925363b153b1a6818261526121803210a3b581b3ba8382612180a3b5a395b165a9b381b3ba83804382612180a395a9b386b365b384b3b953804363b153b1ba818261b43121b0a3b5a395b16586b365b384b381b3a9b163b153b1ba81b431b031b16565b381b3814363b163b484b391b353b1b431
private theorem box26376_6_gram27_checked : box26376_6_gram27.checkToFrom row26376Orientation.signs (fun _ => false) box26376_6_gram26_left = true :=
  Tree.checkToFrom_close_eq box26376_6_gram27_run (by decide +kernel)

private def box26376_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_6_gram26_right.bind (run row26376Orientation.signs 32 0x906496b390a260a2a972a062a681a081a261a0616031a62160212130321032b992a7a297a16565b392b3b953a082a9b163b186a182a1b261a261a6212180321092a7a297b16565b392b381438043a9b163b153b182a1b261a2618261a62121803210a29784b392b382b3a681b2618261b43121803210b16565b381438043a9b163b1826121b063b484b382b391b380b3b95353b1b431b031))).map Grid.toRows)
private def box26376_6_gram28_run0 : Option (Grid 12) := box26376_6_gram28_run0Rows.map Grid.ofRows
private theorem box26376_6_gram28_run0_eq : (box26376_6_gram26_right.bind (run row26376Orientation.signs 32 0x906496b390a260a2a972a062a681a081a261a0616031a62160212130321032b992a7a297a16565b392b3b953a082a9b163b186a182a1b261a261a6212180321092a7a297b16565b392b381438043a9b163b153b182a1b261a2618261a62121803210a29784b392b382b3a681b2618261b43121803210b16565b381438043a9b163b1826121b063b484b382b391b380b3b95353b1b431b031)) = box26376_6_gram28_run0 := by decide +kernel

private def box26376_6_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_6_gram28_run0.bind (run row26376Orientation.signs 32 0x906496b390a260a2a972a062a681a081a261a0616031a62160212130321032b992a7a297a16565b392b3b953a082a9b163b186a182a1b261a261a6212180321092a7a297b16565b392b381438043a9b163b153b182a1b261))).map Grid.toRows)
private def box26376_6_gram28_run32 : Option (Grid 12) := box26376_6_gram28_run32Rows.map Grid.ofRows
private theorem box26376_6_gram28_run32_eq : (box26376_6_gram28_run0.bind (run row26376Orientation.signs 32 0x906496b390a260a2a972a062a681a081a261a0616031a62160212130321032b992a7a297a16565b392b3b953a082a9b163b186a182a1b261a261a6212180321092a7a297b16565b392b381438043a9b163b153b182a1b261)) = box26376_6_gram28_run32 := by decide +kernel

private def box26376_6_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_6_gram28_run32.bind (run row26376Orientation.signs 12 0x906496b390a260a2a972a062a681a081a261a0616031a621))).map Grid.toRows)
private def box26376_6_gram28_run64 : Option (Grid 12) := box26376_6_gram28_run64Rows.map Grid.ofRows
private theorem box26376_6_gram28_run64_eq : (box26376_6_gram28_run32.bind (run row26376Orientation.signs 12 0x906496b390a260a2a972a062a681a081a261a0616031a621)) = box26376_6_gram28_run64 := by decide +kernel

private theorem box26376_6_gram28_run : box26376_6_gram26_right.bind (run row26376Orientation.signs 76 0x906496b390a260a2a972a062a681a081a261a0616031a62160212130321032b992a7a297a16565b392b3b953a082a9b163b186a182a1b261a261a6212180321092a7a297b16565b392b381438043a9b163b153b182a1b261a2618261a62121803210a29784b392b382b3a681b2618261b43121803210b16565b381438043a9b163b1826121b063b484b382b391b380b3b95353b1b431b031) = box26376_6_gram28_run64 :=
  run_from_eq row26376Orientation.signs 32 44 0x906496b390a260a2a972a062a681a081a261a0616031a62160212130321032b992a7a297a16565b392b3b953a082a9b163b186a182a1b261a261a6212180321092a7a297b16565b392b381438043a9b163b153b182a1b261a2618261a62121803210a29784b392b382b3a681b2618261b43121803210b16565b381438043a9b163b1826121b063b484b382b391b380b3b95353b1b431b031 box26376_6_gram28_run0_eq (run_from_eq row26376Orientation.signs 32 12 0x906496b390a260a2a972a062a681a081a261a0616031a62160212130321032b992a7a297a16565b392b3b953a082a9b163b186a182a1b261a261a6212180321092a7a297b16565b392b381438043a9b163b153b182a1b261 box26376_6_gram28_run32_eq (box26376_6_gram28_run64_eq))

def box26376_6_gram28 : Tree 12 := .close 76 0x906496b390a260a2a972a062a681a081a261a0616031a62160212130321032b992a7a297a16565b392b3b953a082a9b163b186a182a1b261a261a6212180321092a7a297b16565b392b381438043a9b163b153b182a1b261a2618261a62121803210a29784b392b382b3a681b2618261b43121803210b16565b381438043a9b163b1826121b063b484b382b391b380b3b95353b1b431b031
private theorem box26376_6_gram28_checked : box26376_6_gram28.checkToFrom row26376Orientation.signs (fun _ => false) box26376_6_gram26_right = true :=
  Tree.checkToFrom_close_eq box26376_6_gram28_run (by decide +kernel)

def box26376_6_gram26 : Tree 12 := .split 2 0x32102160 3 11 (-30508268050419) box26376_6_gram27 box26376_6_gram28
private theorem box26376_6_gram26_checked : box26376_6_gram26.checkToFrom row26376Orientation.signs (fun _ => false) box26376_6_gram20_right = true :=
  Tree.checkToFrom_split_eq box26376_6_gram26_run box26376_6_gram26_left_eq box26376_6_gram26_right_eq box26376_6_gram27_checked box26376_6_gram28_checked

def box26376_6_gram20 : Tree 12 := .split 16 0xb16565b1b16565b1b16565b1b16565b1a6b882b691b561b5b16586b1ba81b261 3 11 (-40952428014859) box26376_6_gram21 box26376_6_gram26
private theorem box26376_6_gram20_checked : box26376_6_gram20.checkToFrom row26376Orientation.signs (fun _ => false) box26376_6_gram10_right = true :=
  Tree.checkToFrom_split_eq box26376_6_gram20_run box26376_6_gram20_left_eq box26376_6_gram20_right_eq box26376_6_gram21_checked box26376_6_gram26_checked

def box26376_6_gram10 : Tree 12 := .split 0 0x0 1 11 (111642438320396) box26376_6_gram11 box26376_6_gram20
private theorem box26376_6_gram10_checked : box26376_6_gram10.checkToFrom row26376Orientation.signs (fun _ => false) box26376_6_gram6_right = true :=
  Tree.checkToFrom_split_eq box26376_6_gram10_run box26376_6_gram10_left_eq box26376_6_gram10_right_eq box26376_6_gram11_checked box26376_6_gram20_checked

def box26376_6_gram6 : Tree 12 := .split 2 0xba81b041 3 11 (-61840747943739) box26376_6_gram7 box26376_6_gram10
private theorem box26376_6_gram6_checked : box26376_6_gram6.checkToFrom row26376Orientation.signs (fun _ => false) box26376_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box26376_6_gram6_run box26376_6_gram6_left_eq box26376_6_gram6_right_eq box26376_6_gram7_checked box26376_6_gram10_checked

def box26376_6_gram4 : Tree 12 := .split 0 0x0 1 11 (83992751592246) box26376_6_gram5 box26376_6_gram6
private theorem box26376_6_gram4_checked : box26376_6_gram4.checkToFrom row26376Orientation.signs (fun _ => false) box26376_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box26376_6_gram4_run box26376_6_gram4_left_eq box26376_6_gram4_right_eq box26376_6_gram5_checked box26376_6_gram6_checked

def box26376_6_gram0 : Tree 12 := .split 3 0xb3959043a651 3 11 (-103617387801500) box26376_6_gram1 box26376_6_gram4
private theorem box26376_6_gram0_checked : box26376_6_gram0.checkToFrom row26376Orientation.signs (fun _ => false) box26376_6_start = true :=
  Tree.checkToFrom_split_eq box26376_6_gram0_run box26376_6_gram0_left_eq box26376_6_gram0_right_eq box26376_6_gram1_checked box26376_6_gram4_checked

def box26376_6 : CoherenceTree 12 := .box box26376_6_gram0

theorem box26376_6_checked : box26376_6.withAngles row26376Pattern row26376Orientation.signs row26376Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26376Pattern) (s := row26376Orientation.signs) (cuts := row26376Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box26376_6_gram0)
    box26376_6_start_eq box26376_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
