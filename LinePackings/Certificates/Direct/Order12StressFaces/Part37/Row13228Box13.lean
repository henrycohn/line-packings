module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13228Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13228Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13228 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13228_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13228Pattern row13228Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box13228_13_start : Option (Grid 12) := box13228_13_startRows.map Grid.ofRows
private theorem box13228_13_start_eq : (some (angleStart row13228Pattern row13228Cuts (208590549928640, 208959985835573))) = box13228_13_start := by decide +kernel

private def box13228_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_13_start.bind (run row13228Orientation.signs 9 0x321021303210a1b451b4b17484b9b1a74371))).map Grid.toRows)
private def box13228_13_gram0_run0 : Option (Grid 12) := box13228_13_gram0_run0Rows.map Grid.ofRows
private theorem box13228_13_gram0_run0_eq : (box13228_13_start.bind (run row13228Orientation.signs 9 0x321021303210a1b451b4b17484b9b1a74371)) = box13228_13_gram0_run0 := by decide +kernel

private theorem box13228_13_gram0_run : box13228_13_start.bind (run row13228Orientation.signs 9 0x321021303210a1b451b4b17484b9b1a74371) = box13228_13_gram0_run0 :=
  box13228_13_gram0_run0_eq

private def box13228_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_13_gram0_run0 0 0 4 8 (115210183657349) false).map Grid.toRows)
private def box13228_13_gram0_left : Option (Grid 12) := box13228_13_gram0_leftRows.map Grid.ofRows
private theorem box13228_13_gram0_left_eq : splitChild? row13228Orientation.signs box13228_13_gram0_run0 0 0 4 8 (115210183657349) false = box13228_13_gram0_left := by decide +kernel

private def box13228_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_13_gram0_run0 0 0 4 8 (115210183657349) true).map Grid.toRows)
private def box13228_13_gram0_right : Option (Grid 12) := box13228_13_gram0_rightRows.map Grid.ofRows
private theorem box13228_13_gram0_right_eq : splitChild? row13228Orientation.signs box13228_13_gram0_run0 0 0 4 8 (115210183657349) true = box13228_13_gram0_right := by decide +kernel

private theorem box13228_13_gram1_run : box13228_13_gram0_left.bind (run row13228Orientation.signs 0 0x0) = box13228_13_gram0_left :=
  run_from_zero row13228Orientation.signs 0 box13228_13_gram0_left

private def box13228_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_13_gram0_left 0 0 3 4 (97791840338740) false).map Grid.toRows)
private def box13228_13_gram1_left : Option (Grid 12) := box13228_13_gram1_leftRows.map Grid.ofRows
private theorem box13228_13_gram1_left_eq : splitChild? row13228Orientation.signs box13228_13_gram0_left 0 0 3 4 (97791840338740) false = box13228_13_gram1_left := by decide +kernel

private def box13228_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_13_gram0_left 0 0 3 4 (97791840338740) true).map Grid.toRows)
private def box13228_13_gram1_right : Option (Grid 12) := box13228_13_gram1_rightRows.map Grid.ofRows
private theorem box13228_13_gram1_right_eq : splitChild? row13228Orientation.signs box13228_13_gram0_left 0 0 3 4 (97791840338740) true = box13228_13_gram1_right := by decide +kernel

private def box13228_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_13_gram1_left.bind (run row13228Orientation.signs 2 0xa3b7b341))).map Grid.toRows)
private def box13228_13_gram2_run0 : Option (Grid 12) := box13228_13_gram2_run0Rows.map Grid.ofRows
private theorem box13228_13_gram2_run0_eq : (box13228_13_gram1_left.bind (run row13228Orientation.signs 2 0xa3b7b341)) = box13228_13_gram2_run0 := by decide +kernel

private theorem box13228_13_gram2_run : box13228_13_gram1_left.bind (run row13228Orientation.signs 2 0xa3b7b341) = box13228_13_gram2_run0 :=
  box13228_13_gram2_run0_eq

private def box13228_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_13_gram2_run0 0 0 4 8 (71446237879838) false).map Grid.toRows)
private def box13228_13_gram2_left : Option (Grid 12) := box13228_13_gram2_leftRows.map Grid.ofRows
private theorem box13228_13_gram2_left_eq : splitChild? row13228Orientation.signs box13228_13_gram2_run0 0 0 4 8 (71446237879838) false = box13228_13_gram2_left := by decide +kernel

private def box13228_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_13_gram2_run0 0 0 4 8 (71446237879838) true).map Grid.toRows)
private def box13228_13_gram2_right : Option (Grid 12) := box13228_13_gram2_rightRows.map Grid.ofRows
private theorem box13228_13_gram2_right_eq : splitChild? row13228Orientation.signs box13228_13_gram2_run0 0 0 4 8 (71446237879838) true = box13228_13_gram2_right := by decide +kernel

private theorem box13228_13_gram3_run : box13228_13_gram2_left.bind (run row13228Orientation.signs 0 0x0) = box13228_13_gram2_left :=
  run_from_zero row13228Orientation.signs 0 box13228_13_gram2_left

private def box13228_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_13_gram2_left 0 0 3 4 (62737066220534) false).map Grid.toRows)
private def box13228_13_gram3_left : Option (Grid 12) := box13228_13_gram3_leftRows.map Grid.ofRows
private theorem box13228_13_gram3_left_eq : splitChild? row13228Orientation.signs box13228_13_gram2_left 0 0 3 4 (62737066220534) false = box13228_13_gram3_left := by decide +kernel

private def box13228_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_13_gram2_left 0 0 3 4 (62737066220534) true).map Grid.toRows)
private def box13228_13_gram3_right : Option (Grid 12) := box13228_13_gram3_rightRows.map Grid.ofRows
private theorem box13228_13_gram3_right_eq : splitChild? row13228Orientation.signs box13228_13_gram2_left 0 0 3 4 (62737066220534) true = box13228_13_gram3_right := by decide +kernel

private def box13228_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_13_gram3_left.bind (run row13228Orientation.signs 10 0xb3a4b384a384b874a874b374b873a8738743b341))).map Grid.toRows)
private def box13228_13_gram4_run0 : Option (Grid 12) := box13228_13_gram4_run0Rows.map Grid.ofRows
private theorem box13228_13_gram4_run0_eq : (box13228_13_gram3_left.bind (run row13228Orientation.signs 10 0xb3a4b384a384b874a874b374b873a8738743b341)) = box13228_13_gram4_run0 := by decide +kernel

private theorem box13228_13_gram4_run : box13228_13_gram3_left.bind (run row13228Orientation.signs 10 0xb3a4b384a384b874a874b374b873a8738743b341) = box13228_13_gram4_run0 :=
  box13228_13_gram4_run0_eq

def box13228_13_gram4 : Tree 12 := .close 10 0xb3a4b384a384b874a874b374b873a8738743b341
private theorem box13228_13_gram4_checked : box13228_13_gram4.checkToFrom row13228Orientation.signs (fun _ => false) box13228_13_gram3_left = true :=
  Tree.checkToFrom_close_eq box13228_13_gram4_run (by decide +kernel)

private def box13228_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_13_gram3_right.bind (run row13228Orientation.signs 3 0x807470434031))).map Grid.toRows)
private def box13228_13_gram5_run0 : Option (Grid 12) := box13228_13_gram5_run0Rows.map Grid.ofRows
private theorem box13228_13_gram5_run0_eq : (box13228_13_gram3_right.bind (run row13228Orientation.signs 3 0x807470434031)) = box13228_13_gram5_run0 := by decide +kernel

private theorem box13228_13_gram5_run : box13228_13_gram3_right.bind (run row13228Orientation.signs 3 0x807470434031) = box13228_13_gram5_run0 :=
  box13228_13_gram5_run0_eq

def box13228_13_gram5 : Tree 12 := .close 3 0x807470434031
private theorem box13228_13_gram5_checked : box13228_13_gram5.checkToFrom row13228Orientation.signs (fun _ => false) box13228_13_gram3_right = true :=
  Tree.checkToFrom_close_eq box13228_13_gram5_run (by decide +kernel)

def box13228_13_gram3 : Tree 12 := .split 0 0x0 3 4 (62737066220534) box13228_13_gram4 box13228_13_gram5
private theorem box13228_13_gram3_checked : box13228_13_gram3.checkToFrom row13228Orientation.signs (fun _ => false) box13228_13_gram2_left = true :=
  Tree.checkToFrom_split_eq box13228_13_gram3_run box13228_13_gram3_left_eq box13228_13_gram3_right_eq box13228_13_gram4_checked box13228_13_gram5_checked

private theorem box13228_13_gram6_run : box13228_13_gram2_right.bind (run row13228Orientation.signs 0 0x0) = box13228_13_gram2_right :=
  run_from_zero row13228Orientation.signs 0 box13228_13_gram2_right

private def box13228_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_13_gram2_right 0 0 3 4 (62737066220534) false).map Grid.toRows)
private def box13228_13_gram6_left : Option (Grid 12) := box13228_13_gram6_leftRows.map Grid.ofRows
private theorem box13228_13_gram6_left_eq : splitChild? row13228Orientation.signs box13228_13_gram2_right 0 0 3 4 (62737066220534) false = box13228_13_gram6_left := by decide +kernel

private def box13228_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_13_gram2_right 0 0 3 4 (62737066220534) true).map Grid.toRows)
private def box13228_13_gram6_right : Option (Grid 12) := box13228_13_gram6_rightRows.map Grid.ofRows
private theorem box13228_13_gram6_right_eq : splitChild? row13228Orientation.signs box13228_13_gram2_right 0 0 3 4 (62737066220534) true = box13228_13_gram6_right := by decide +kernel

private def box13228_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_13_gram6_left.bind (run row13228Orientation.signs 5 0x43baa3b7a3b4b374b341))).map Grid.toRows)
private def box13228_13_gram7_run0 : Option (Grid 12) := box13228_13_gram7_run0Rows.map Grid.ofRows
private theorem box13228_13_gram7_run0_eq : (box13228_13_gram6_left.bind (run row13228Orientation.signs 5 0x43baa3b7a3b4b374b341)) = box13228_13_gram7_run0 := by decide +kernel

private theorem box13228_13_gram7_run : box13228_13_gram6_left.bind (run row13228Orientation.signs 5 0x43baa3b7a3b4b374b341) = box13228_13_gram7_run0 :=
  box13228_13_gram7_run0_eq

def box13228_13_gram7 : Tree 12 := .close 5 0x43baa3b7a3b4b374b341
private theorem box13228_13_gram7_checked : box13228_13_gram7.checkToFrom row13228Orientation.signs (fun _ => false) box13228_13_gram6_left = true :=
  Tree.checkToFrom_close_eq box13228_13_gram7_run (by decide +kernel)

private def box13228_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_13_gram6_right.bind (run row13228Orientation.signs 32 0x932121b092a032a0b2909170a260b940a9409340a2302130321060b9a3b7b3a7219792a690a6a0b497a4a9849784938491849084a374b174b074a9b372b372a370a360a3a8738473a073b263874381437143a031403163a032a0a230213043ba63b9a3b7b3a7a374a031a3b763a7a3b4b3748740b340a1b4a0b49384b174b074714380437043b04190414031))).map Grid.toRows)
private def box13228_13_gram8_run0 : Option (Grid 12) := box13228_13_gram8_run0Rows.map Grid.ofRows
private theorem box13228_13_gram8_run0_eq : (box13228_13_gram6_right.bind (run row13228Orientation.signs 32 0x932121b092a032a0b2909170a260b940a9409340a2302130321060b9a3b7b3a7219792a690a6a0b497a4a9849784938491849084a374b174b074a9b372b372a370a360a3a8738473a073b263874381437143a031403163a032a0a230213043ba63b9a3b7b3a7a374a031a3b763a7a3b4b3748740b340a1b4a0b49384b174b074714380437043b04190414031)) = box13228_13_gram8_run0 := by decide +kernel

private def box13228_13_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_13_gram8_run0.bind (run row13228Orientation.signs 32 0x932121b092a032a0b2909170a260b940a9409340a2302130321060b9a3b7b3a7219792a690a6a0b497a4a9849784938491849084a374b174b074a9b372b372a370a360a3a8738473a073b263))).map Grid.toRows)
private def box13228_13_gram8_run32 : Option (Grid 12) := box13228_13_gram8_run32Rows.map Grid.ofRows
private theorem box13228_13_gram8_run32_eq : (box13228_13_gram8_run0.bind (run row13228Orientation.signs 32 0x932121b092a032a0b2909170a260b940a9409340a2302130321060b9a3b7b3a7219792a690a6a0b497a4a9849784938491849084a374b174b074a9b372b372a370a360a3a8738473a073b263)) = box13228_13_gram8_run32 := by decide +kernel

private def box13228_13_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_13_gram8_run32.bind (run row13228Orientation.signs 6 0x932121b092a032a0b2909170))).map Grid.toRows)
private def box13228_13_gram8_run64 : Option (Grid 12) := box13228_13_gram8_run64Rows.map Grid.ofRows
private theorem box13228_13_gram8_run64_eq : (box13228_13_gram8_run32.bind (run row13228Orientation.signs 6 0x932121b092a032a0b2909170)) = box13228_13_gram8_run64 := by decide +kernel

private theorem box13228_13_gram8_run : box13228_13_gram6_right.bind (run row13228Orientation.signs 70 0x932121b092a032a0b2909170a260b940a9409340a2302130321060b9a3b7b3a7219792a690a6a0b497a4a9849784938491849084a374b174b074a9b372b372a370a360a3a8738473a073b263874381437143a031403163a032a0a230213043ba63b9a3b7b3a7a374a031a3b763a7a3b4b3748740b340a1b4a0b49384b174b074714380437043b04190414031) = box13228_13_gram8_run64 :=
  run_from_eq row13228Orientation.signs 32 38 0x932121b092a032a0b2909170a260b940a9409340a2302130321060b9a3b7b3a7219792a690a6a0b497a4a9849784938491849084a374b174b074a9b372b372a370a360a3a8738473a073b263874381437143a031403163a032a0a230213043ba63b9a3b7b3a7a374a031a3b763a7a3b4b3748740b340a1b4a0b49384b174b074714380437043b04190414031 box13228_13_gram8_run0_eq (run_from_eq row13228Orientation.signs 32 6 0x932121b092a032a0b2909170a260b940a9409340a2302130321060b9a3b7b3a7219792a690a6a0b497a4a9849784938491849084a374b174b074a9b372b372a370a360a3a8738473a073b263 box13228_13_gram8_run32_eq (box13228_13_gram8_run64_eq))

def box13228_13_gram8 : Tree 12 := .close 70 0x932121b092a032a0b2909170a260b940a9409340a2302130321060b9a3b7b3a7219792a690a6a0b497a4a9849784938491849084a374b174b074a9b372b372a370a360a3a8738473a073b263874381437143a031403163a032a0a230213043ba63b9a3b7b3a7a374a031a3b763a7a3b4b3748740b340a1b4a0b49384b174b074714380437043b04190414031
private theorem box13228_13_gram8_checked : box13228_13_gram8.checkToFrom row13228Orientation.signs (fun _ => false) box13228_13_gram6_right = true :=
  Tree.checkToFrom_close_eq box13228_13_gram8_run (by decide +kernel)

def box13228_13_gram6 : Tree 12 := .split 0 0x0 3 4 (62737066220534) box13228_13_gram7 box13228_13_gram8
private theorem box13228_13_gram6_checked : box13228_13_gram6.checkToFrom row13228Orientation.signs (fun _ => false) box13228_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box13228_13_gram6_run box13228_13_gram6_left_eq box13228_13_gram6_right_eq box13228_13_gram7_checked box13228_13_gram8_checked

def box13228_13_gram2 : Tree 12 := .split 2 0xa3b7b341 4 8 (71446237879838) box13228_13_gram3 box13228_13_gram6
private theorem box13228_13_gram2_checked : box13228_13_gram2.checkToFrom row13228Orientation.signs (fun _ => false) box13228_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box13228_13_gram2_run box13228_13_gram2_left_eq box13228_13_gram2_right_eq box13228_13_gram3_checked box13228_13_gram6_checked

private def box13228_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_13_gram1_right.bind (run row13228Orientation.signs 32 0xa26161b021b0a260a23021306120321061b960b932a6a0b46394938491849084a374b174b07484738073874381437143b0437043a3419041403164b021b063a0a23021308710431061ba60baa1b4a0b4a374b174b07481437143b0437043403132404310421042b3b34140314310b0414031))).map Grid.toRows)
private def box13228_13_gram9_run0 : Option (Grid 12) := box13228_13_gram9_run0Rows.map Grid.ofRows
private theorem box13228_13_gram9_run0_eq : (box13228_13_gram1_right.bind (run row13228Orientation.signs 32 0xa26161b021b0a260a23021306120321061b960b932a6a0b46394938491849084a374b174b07484738073874381437143b0437043a3419041403164b021b063a0a23021308710431061ba60baa1b4a0b4a374b174b07481437143b0437043403132404310421042b3b34140314310b0414031)) = box13228_13_gram9_run0 := by decide +kernel

private def box13228_13_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_13_gram9_run0.bind (run row13228Orientation.signs 25 0xa26161b021b0a260a23021306120321061b960b932a6a0b46394938491849084a374b174b07484738073874381437143b043))).map Grid.toRows)
private def box13228_13_gram9_run32 : Option (Grid 12) := box13228_13_gram9_run32Rows.map Grid.ofRows
private theorem box13228_13_gram9_run32_eq : (box13228_13_gram9_run0.bind (run row13228Orientation.signs 25 0xa26161b021b0a260a23021306120321061b960b932a6a0b46394938491849084a374b174b07484738073874381437143b043)) = box13228_13_gram9_run32 := by decide +kernel

private theorem box13228_13_gram9_run : box13228_13_gram1_right.bind (run row13228Orientation.signs 57 0xa26161b021b0a260a23021306120321061b960b932a6a0b46394938491849084a374b174b07484738073874381437143b0437043a3419041403164b021b063a0a23021308710431061ba60baa1b4a0b4a374b174b07481437143b0437043403132404310421042b3b34140314310b0414031) = box13228_13_gram9_run32 :=
  run_from_eq row13228Orientation.signs 32 25 0xa26161b021b0a260a23021306120321061b960b932a6a0b46394938491849084a374b174b07484738073874381437143b0437043a3419041403164b021b063a0a23021308710431061ba60baa1b4a0b4a374b174b07481437143b0437043403132404310421042b3b34140314310b0414031 box13228_13_gram9_run0_eq (box13228_13_gram9_run32_eq)

def box13228_13_gram9 : Tree 12 := .close 57 0xa26161b021b0a260a23021306120321061b960b932a6a0b46394938491849084a374b174b07484738073874381437143b0437043a3419041403164b021b063a0a23021308710431061ba60baa1b4a0b4a374b174b07481437143b0437043403132404310421042b3b34140314310b0414031
private theorem box13228_13_gram9_checked : box13228_13_gram9.checkToFrom row13228Orientation.signs (fun _ => false) box13228_13_gram1_right = true :=
  Tree.checkToFrom_close_eq box13228_13_gram9_run (by decide +kernel)

def box13228_13_gram1 : Tree 12 := .split 0 0x0 3 4 (97791840338740) box13228_13_gram2 box13228_13_gram9
private theorem box13228_13_gram1_checked : box13228_13_gram1.checkToFrom row13228Orientation.signs (fun _ => false) box13228_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box13228_13_gram1_run box13228_13_gram1_left_eq box13228_13_gram1_right_eq box13228_13_gram2_checked box13228_13_gram9_checked

private theorem box13228_13_gram10_run : box13228_13_gram0_right.bind (run row13228Orientation.signs 0 0x0) = box13228_13_gram0_right :=
  run_from_zero row13228Orientation.signs 0 box13228_13_gram0_right

private def box13228_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_13_gram0_right 0 0 3 4 (97791840338740) false).map Grid.toRows)
private def box13228_13_gram10_left : Option (Grid 12) := box13228_13_gram10_leftRows.map Grid.ofRows
private theorem box13228_13_gram10_left_eq : splitChild? row13228Orientation.signs box13228_13_gram0_right 0 0 3 4 (97791840338740) false = box13228_13_gram10_left := by decide +kernel

private def box13228_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_13_gram0_right 0 0 3 4 (97791840338740) true).map Grid.toRows)
private def box13228_13_gram10_right : Option (Grid 12) := box13228_13_gram10_rightRows.map Grid.ofRows
private theorem box13228_13_gram10_right_eq : splitChild? row13228Orientation.signs box13228_13_gram0_right 0 0 3 4 (97791840338740) true = box13228_13_gram10_right := by decide +kernel

private theorem box13228_13_gram11_run : box13228_13_gram10_left.bind (run row13228Orientation.signs 0 0x0) = box13228_13_gram10_left :=
  run_from_zero row13228Orientation.signs 0 box13228_13_gram10_left

private def box13228_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_13_gram10_left 0 0 4 8 (158974129434860) false).map Grid.toRows)
private def box13228_13_gram11_left : Option (Grid 12) := box13228_13_gram11_leftRows.map Grid.ofRows
private theorem box13228_13_gram11_left_eq : splitChild? row13228Orientation.signs box13228_13_gram10_left 0 0 4 8 (158974129434860) false = box13228_13_gram11_left := by decide +kernel

private def box13228_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_13_gram10_left 0 0 4 8 (158974129434860) true).map Grid.toRows)
private def box13228_13_gram11_right : Option (Grid 12) := box13228_13_gram11_rightRows.map Grid.ofRows
private theorem box13228_13_gram11_right_eq : splitChild? row13228Orientation.signs box13228_13_gram10_left 0 0 4 8 (158974129434860) true = box13228_13_gram11_right := by decide +kernel

private theorem box13228_13_gram12_run : box13228_13_gram11_left.bind (run row13228Orientation.signs 0 0x0) = box13228_13_gram11_left :=
  run_from_zero row13228Orientation.signs 0 box13228_13_gram11_left

private def box13228_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_13_gram11_left 0 0 3 4 (62737066220534) false).map Grid.toRows)
private def box13228_13_gram12_left : Option (Grid 12) := box13228_13_gram12_leftRows.map Grid.ofRows
private theorem box13228_13_gram12_left_eq : splitChild? row13228Orientation.signs box13228_13_gram11_left 0 0 3 4 (62737066220534) false = box13228_13_gram12_left := by decide +kernel

private def box13228_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_13_gram11_left 0 0 3 4 (62737066220534) true).map Grid.toRows)
private def box13228_13_gram12_right : Option (Grid 12) := box13228_13_gram12_rightRows.map Grid.ofRows
private theorem box13228_13_gram12_right_eq : splitChild? row13228Orientation.signs box13228_13_gram11_left 0 0 3 4 (62737066220534) true = box13228_13_gram12_right := by decide +kernel

private def box13228_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_13_gram12_left.bind (run row13228Orientation.signs 5 0x43baa3b7a3b4b374b341))).map Grid.toRows)
private def box13228_13_gram13_run0 : Option (Grid 12) := box13228_13_gram13_run0Rows.map Grid.ofRows
private theorem box13228_13_gram13_run0_eq : (box13228_13_gram12_left.bind (run row13228Orientation.signs 5 0x43baa3b7a3b4b374b341)) = box13228_13_gram13_run0 := by decide +kernel

private theorem box13228_13_gram13_run : box13228_13_gram12_left.bind (run row13228Orientation.signs 5 0x43baa3b7a3b4b374b341) = box13228_13_gram13_run0 :=
  box13228_13_gram13_run0_eq

def box13228_13_gram13 : Tree 12 := .close 5 0x43baa3b7a3b4b374b341
private theorem box13228_13_gram13_checked : box13228_13_gram13.checkToFrom row13228Orientation.signs (fun _ => false) box13228_13_gram12_left = true :=
  Tree.checkToFrom_close_eq box13228_13_gram13_run (by decide +kernel)

private def box13228_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_13_gram12_right.bind (run row13228Orientation.signs 28 0x409890a660a3a07380437043a031403163a0a3b7b3a743a7a374a9b363b9a3b7a3b4b374b340a0b463949384b074a0747043b041a0414031))).map Grid.toRows)
private def box13228_13_gram14_run0 : Option (Grid 12) := box13228_13_gram14_run0Rows.map Grid.ofRows
private theorem box13228_13_gram14_run0_eq : (box13228_13_gram12_right.bind (run row13228Orientation.signs 28 0x409890a660a3a07380437043a031403163a0a3b7b3a743a7a374a9b363b9a3b7a3b4b374b340a0b463949384b074a0747043b041a0414031)) = box13228_13_gram14_run0 := by decide +kernel

private theorem box13228_13_gram14_run : box13228_13_gram12_right.bind (run row13228Orientation.signs 28 0x409890a660a3a07380437043a031403163a0a3b7b3a743a7a374a9b363b9a3b7a3b4b374b340a0b463949384b074a0747043b041a0414031) = box13228_13_gram14_run0 :=
  box13228_13_gram14_run0_eq

def box13228_13_gram14 : Tree 12 := .close 28 0x409890a660a3a07380437043a031403163a0a3b7b3a743a7a374a9b363b9a3b7a3b4b374b340a0b463949384b074a0747043b041a0414031
private theorem box13228_13_gram14_checked : box13228_13_gram14.checkToFrom row13228Orientation.signs (fun _ => false) box13228_13_gram12_right = true :=
  Tree.checkToFrom_close_eq box13228_13_gram14_run (by decide +kernel)

def box13228_13_gram12 : Tree 12 := .split 0 0x0 3 4 (62737066220534) box13228_13_gram13 box13228_13_gram14
private theorem box13228_13_gram12_checked : box13228_13_gram12.checkToFrom row13228Orientation.signs (fun _ => false) box13228_13_gram11_left = true :=
  Tree.checkToFrom_split_eq box13228_13_gram12_run box13228_13_gram12_left_eq box13228_13_gram12_right_eq box13228_13_gram13_checked box13228_13_gram14_checked

private def box13228_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_13_gram11_right.bind (run row13228Orientation.signs 6 0x75a15183538454b8b8948143))).map Grid.toRows)
private def box13228_13_gram15_run0 : Option (Grid 12) := box13228_13_gram15_run0Rows.map Grid.ofRows
private theorem box13228_13_gram15_run0_eq : (box13228_13_gram11_right.bind (run row13228Orientation.signs 6 0x75a15183538454b8b8948143)) = box13228_13_gram15_run0 := by decide +kernel

private theorem box13228_13_gram15_run : box13228_13_gram11_right.bind (run row13228Orientation.signs 6 0x75a15183538454b8b8948143) = box13228_13_gram15_run0 :=
  box13228_13_gram15_run0_eq

private def box13228_13_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_13_gram15_run0 0 0 3 4 (62737066220534) false).map Grid.toRows)
private def box13228_13_gram15_left : Option (Grid 12) := box13228_13_gram15_leftRows.map Grid.ofRows
private theorem box13228_13_gram15_left_eq : splitChild? row13228Orientation.signs box13228_13_gram15_run0 0 0 3 4 (62737066220534) false = box13228_13_gram15_left := by decide +kernel

private def box13228_13_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_13_gram15_run0 0 0 3 4 (62737066220534) true).map Grid.toRows)
private def box13228_13_gram15_right : Option (Grid 12) := box13228_13_gram15_rightRows.map Grid.ofRows
private theorem box13228_13_gram15_right_eq : splitChild? row13228Orientation.signs box13228_13_gram15_run0 0 0 3 4 (62737066220534) true = box13228_13_gram15_right := by decide +kernel

private def box13228_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_13_gram15_left.bind (run row13228Orientation.signs 2 0x41858143))).map Grid.toRows)
private def box13228_13_gram16_run0 : Option (Grid 12) := box13228_13_gram16_run0Rows.map Grid.ofRows
private theorem box13228_13_gram16_run0_eq : (box13228_13_gram15_left.bind (run row13228Orientation.signs 2 0x41858143)) = box13228_13_gram16_run0 := by decide +kernel

private theorem box13228_13_gram16_run : box13228_13_gram15_left.bind (run row13228Orientation.signs 2 0x41858143) = box13228_13_gram16_run0 :=
  box13228_13_gram16_run0_eq

def box13228_13_gram16 : Tree 12 := .close 2 0x41858143
private theorem box13228_13_gram16_checked : box13228_13_gram16.checkToFrom row13228Orientation.signs (fun _ => false) box13228_13_gram15_left = true :=
  Tree.checkToFrom_close_eq box13228_13_gram16_run (by decide +kernel)

private def box13228_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_13_gram15_right.bind (run row13228Orientation.signs 6 0x403143104085507470434031))).map Grid.toRows)
private def box13228_13_gram17_run0 : Option (Grid 12) := box13228_13_gram17_run0Rows.map Grid.ofRows
private theorem box13228_13_gram17_run0_eq : (box13228_13_gram15_right.bind (run row13228Orientation.signs 6 0x403143104085507470434031)) = box13228_13_gram17_run0 := by decide +kernel

private theorem box13228_13_gram17_run : box13228_13_gram15_right.bind (run row13228Orientation.signs 6 0x403143104085507470434031) = box13228_13_gram17_run0 :=
  box13228_13_gram17_run0_eq

def box13228_13_gram17 : Tree 12 := .close 6 0x403143104085507470434031
private theorem box13228_13_gram17_checked : box13228_13_gram17.checkToFrom row13228Orientation.signs (fun _ => false) box13228_13_gram15_right = true :=
  Tree.checkToFrom_close_eq box13228_13_gram17_run (by decide +kernel)

def box13228_13_gram15 : Tree 12 := .split 6 0x75a15183538454b8b8948143 3 4 (62737066220534) box13228_13_gram16 box13228_13_gram17
private theorem box13228_13_gram15_checked : box13228_13_gram15.checkToFrom row13228Orientation.signs (fun _ => false) box13228_13_gram11_right = true :=
  Tree.checkToFrom_split_eq box13228_13_gram15_run box13228_13_gram15_left_eq box13228_13_gram15_right_eq box13228_13_gram16_checked box13228_13_gram17_checked

def box13228_13_gram11 : Tree 12 := .split 0 0x0 4 8 (158974129434860) box13228_13_gram12 box13228_13_gram15
private theorem box13228_13_gram11_checked : box13228_13_gram11.checkToFrom row13228Orientation.signs (fun _ => false) box13228_13_gram10_left = true :=
  Tree.checkToFrom_split_eq box13228_13_gram11_run box13228_13_gram11_left_eq box13228_13_gram11_right_eq box13228_13_gram12_checked box13228_13_gram15_checked

private def box13228_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_13_gram10_right.bind (run row13228Orientation.signs 32 0x9342423142b032a0b290a2602130321060b993b892a690a6a0b49084a374b074a9b3b04380437043b2a1b341a3419041403184b021b0b840a23021304310a1b4a0b493849184a374b174b07481437143b04380437043403184b04310b04340314310b0414031))).map Grid.toRows)
private def box13228_13_gram18_run0 : Option (Grid 12) := box13228_13_gram18_run0Rows.map Grid.ofRows
private theorem box13228_13_gram18_run0_eq : (box13228_13_gram10_right.bind (run row13228Orientation.signs 32 0x9342423142b032a0b290a2602130321060b993b892a690a6a0b49084a374b074a9b3b04380437043b2a1b341a3419041403184b021b0b840a23021304310a1b4a0b493849184a374b174b07481437143b04380437043403184b04310b04340314310b0414031)) = box13228_13_gram18_run0 := by decide +kernel

private def box13228_13_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_13_gram18_run0.bind (run row13228Orientation.signs 19 0x9342423142b032a0b290a2602130321060b993b892a690a6a0b49084a374b074a9b3b0438043))).map Grid.toRows)
private def box13228_13_gram18_run32 : Option (Grid 12) := box13228_13_gram18_run32Rows.map Grid.ofRows
private theorem box13228_13_gram18_run32_eq : (box13228_13_gram18_run0.bind (run row13228Orientation.signs 19 0x9342423142b032a0b290a2602130321060b993b892a690a6a0b49084a374b074a9b3b0438043)) = box13228_13_gram18_run32 := by decide +kernel

private theorem box13228_13_gram18_run : box13228_13_gram10_right.bind (run row13228Orientation.signs 51 0x9342423142b032a0b290a2602130321060b993b892a690a6a0b49084a374b074a9b3b04380437043b2a1b341a3419041403184b021b0b840a23021304310a1b4a0b493849184a374b174b07481437143b04380437043403184b04310b04340314310b0414031) = box13228_13_gram18_run32 :=
  run_from_eq row13228Orientation.signs 32 19 0x9342423142b032a0b290a2602130321060b993b892a690a6a0b49084a374b074a9b3b04380437043b2a1b341a3419041403184b021b0b840a23021304310a1b4a0b493849184a374b174b07481437143b04380437043403184b04310b04340314310b0414031 box13228_13_gram18_run0_eq (box13228_13_gram18_run32_eq)

def box13228_13_gram18 : Tree 12 := .close 51 0x9342423142b032a0b290a2602130321060b993b892a690a6a0b49084a374b074a9b3b04380437043b2a1b341a3419041403184b021b0b840a23021304310a1b4a0b493849184a374b174b07481437143b04380437043403184b04310b04340314310b0414031
private theorem box13228_13_gram18_checked : box13228_13_gram18.checkToFrom row13228Orientation.signs (fun _ => false) box13228_13_gram10_right = true :=
  Tree.checkToFrom_close_eq box13228_13_gram18_run (by decide +kernel)

def box13228_13_gram10 : Tree 12 := .split 0 0x0 3 4 (97791840338740) box13228_13_gram11 box13228_13_gram18
private theorem box13228_13_gram10_checked : box13228_13_gram10.checkToFrom row13228Orientation.signs (fun _ => false) box13228_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box13228_13_gram10_run box13228_13_gram10_left_eq box13228_13_gram10_right_eq box13228_13_gram11_checked box13228_13_gram18_checked

def box13228_13_gram0 : Tree 12 := .split 9 0x321021303210a1b451b4b17484b9b1a74371 4 8 (115210183657349) box13228_13_gram1 box13228_13_gram10
private theorem box13228_13_gram0_checked : box13228_13_gram0.checkToFrom row13228Orientation.signs (fun _ => false) box13228_13_start = true :=
  Tree.checkToFrom_split_eq box13228_13_gram0_run box13228_13_gram0_left_eq box13228_13_gram0_right_eq box13228_13_gram1_checked box13228_13_gram10_checked

def box13228_13 : CoherenceTree 12 := .box box13228_13_gram0

theorem box13228_13_checked : box13228_13.withAngles row13228Pattern row13228Orientation.signs row13228Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13228Pattern) (s := row13228Orientation.signs) (cuts := row13228Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box13228_13_gram0)
    box13228_13_start_eq box13228_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
