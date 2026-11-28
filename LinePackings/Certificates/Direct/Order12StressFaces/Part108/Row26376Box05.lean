module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26376 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26376_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26376Pattern row26376Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box26376_5_start : Option (Grid 12) := box26376_5_startRows.map Grid.ofRows
private theorem box26376_5_start_eq : (some (angleStart row26376Pattern row26376Cuts (205635062673177, 206004498580110))) = box26376_5_start := by decide +kernel

private def box26376_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_5_start.bind (run row26376Orientation.signs 4 0x321021609043a651))).map Grid.toRows)
private def box26376_5_gram0_run0 : Option (Grid 12) := box26376_5_gram0_run0Rows.map Grid.ofRows
private theorem box26376_5_gram0_run0_eq : (box26376_5_start.bind (run row26376Orientation.signs 4 0x321021609043a651)) = box26376_5_gram0_run0 := by decide +kernel

private theorem box26376_5_gram0_run : box26376_5_start.bind (run row26376Orientation.signs 4 0x321021609043a651) = box26376_5_gram0_run0 :=
  box26376_5_gram0_run0_eq

private def box26376_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_5_gram0_run0 0 0 3 11 (-103507788362766) false).map Grid.toRows)
private def box26376_5_gram0_left : Option (Grid 12) := box26376_5_gram0_leftRows.map Grid.ofRows
private theorem box26376_5_gram0_left_eq : splitChild? row26376Orientation.signs box26376_5_gram0_run0 0 0 3 11 (-103507788362766) false = box26376_5_gram0_left := by decide +kernel

private def box26376_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_5_gram0_run0 0 0 3 11 (-103507788362766) true).map Grid.toRows)
private def box26376_5_gram0_right : Option (Grid 12) := box26376_5_gram0_rightRows.map Grid.ofRows
private theorem box26376_5_gram0_right_eq : splitChild? row26376Orientation.signs box26376_5_gram0_run0 0 0 3 11 (-103507788362766) true = box26376_5_gram0_right := by decide +kernel

private def box26376_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_5_gram0_left.bind (run row26376Orientation.signs 2 0xa3b8ba53))).map Grid.toRows)
private def box26376_5_gram1_run0 : Option (Grid 12) := box26376_5_gram1_run0Rows.map Grid.ofRows
private theorem box26376_5_gram1_run0_eq : (box26376_5_gram0_left.bind (run row26376Orientation.signs 2 0xa3b8ba53)) = box26376_5_gram1_run0 := by decide +kernel

private theorem box26376_5_gram1_run : box26376_5_gram0_left.bind (run row26376Orientation.signs 2 0xa3b8ba53) = box26376_5_gram1_run0 :=
  box26376_5_gram1_run0_eq

private def box26376_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_5_gram1_run0 0 0 1 11 (80776666781197) false).map Grid.toRows)
private def box26376_5_gram1_left : Option (Grid 12) := box26376_5_gram1_leftRows.map Grid.ofRows
private theorem box26376_5_gram1_left_eq : splitChild? row26376Orientation.signs box26376_5_gram1_run0 0 0 1 11 (80776666781197) false = box26376_5_gram1_left := by decide +kernel

private def box26376_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_5_gram1_run0 0 0 1 11 (80776666781197) true).map Grid.toRows)
private def box26376_5_gram1_right : Option (Grid 12) := box26376_5_gram1_rightRows.map Grid.ofRows
private theorem box26376_5_gram1_right_eq : splitChild? row26376Orientation.signs box26376_5_gram1_run0 0 0 1 11 (80776666781197) true = box26376_5_gram1_right := by decide +kernel

private def box26376_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_5_gram1_left.bind (run row26376Orientation.signs 4 0xb3a8a395a9b1ba51))).map Grid.toRows)
private def box26376_5_gram2_run0 : Option (Grid 12) := box26376_5_gram2_run0Rows.map Grid.ofRows
private theorem box26376_5_gram2_run0_eq : (box26376_5_gram1_left.bind (run row26376Orientation.signs 4 0xb3a8a395a9b1ba51)) = box26376_5_gram2_run0 := by decide +kernel

private theorem box26376_5_gram2_run : box26376_5_gram1_left.bind (run row26376Orientation.signs 4 0xb3a8a395a9b1ba51) = box26376_5_gram2_run0 :=
  box26376_5_gram2_run0_eq

def box26376_5_gram2 : Tree 12 := .close 4 0xb3a8a395a9b1ba51
private theorem box26376_5_gram2_checked : box26376_5_gram2.checkToFrom row26376Orientation.signs (fun _ => false) box26376_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box26376_5_gram2_run (by decide +kernel)

private theorem box26376_5_gram3_run : box26376_5_gram1_right.bind (run row26376Orientation.signs 0 0x0) = box26376_5_gram1_right :=
  run_from_zero row26376Orientation.signs 0 box26376_5_gram1_right

private def box26376_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_5_gram1_right 0 0 3 11 (-142291599140948) false).map Grid.toRows)
private def box26376_5_gram3_left : Option (Grid 12) := box26376_5_gram3_leftRows.map Grid.ofRows
private theorem box26376_5_gram3_left_eq : splitChild? row26376Orientation.signs box26376_5_gram1_right 0 0 3 11 (-142291599140948) false = box26376_5_gram3_left := by decide +kernel

private def box26376_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_5_gram1_right 0 0 3 11 (-142291599140948) true).map Grid.toRows)
private def box26376_5_gram3_right : Option (Grid 12) := box26376_5_gram3_rightRows.map Grid.ofRows
private theorem box26376_5_gram3_right_eq : splitChild? row26376Orientation.signs box26376_5_gram1_right 0 0 3 11 (-142291599140948) true = box26376_5_gram3_right := by decide +kernel

private def box26376_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_5_gram3_left.bind (run row26376Orientation.signs 1 0xb031))).map Grid.toRows)
private def box26376_5_gram4_run0 : Option (Grid 12) := box26376_5_gram4_run0Rows.map Grid.ofRows
private theorem box26376_5_gram4_run0_eq : (box26376_5_gram3_left.bind (run row26376Orientation.signs 1 0xb031)) = box26376_5_gram4_run0 := by decide +kernel

private theorem box26376_5_gram4_run : box26376_5_gram3_left.bind (run row26376Orientation.signs 1 0xb031) = box26376_5_gram4_run0 :=
  box26376_5_gram4_run0_eq

def box26376_5_gram4 : Tree 12 := .close 1 0xb031
private theorem box26376_5_gram4_checked : box26376_5_gram4.checkToFrom row26376Orientation.signs (fun _ => false) box26376_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box26376_5_gram4_run (by decide +kernel)

private def box26376_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_5_gram3_right.bind (run row26376Orientation.signs 4 0xb3a8a395a9b3ba93))).map Grid.toRows)
private def box26376_5_gram5_run0 : Option (Grid 12) := box26376_5_gram5_run0Rows.map Grid.ofRows
private theorem box26376_5_gram5_run0_eq : (box26376_5_gram3_right.bind (run row26376Orientation.signs 4 0xb3a8a395a9b3ba93)) = box26376_5_gram5_run0 := by decide +kernel

private theorem box26376_5_gram5_run : box26376_5_gram3_right.bind (run row26376Orientation.signs 4 0xb3a8a395a9b3ba93) = box26376_5_gram5_run0 :=
  box26376_5_gram5_run0_eq

def box26376_5_gram5 : Tree 12 := .close 4 0xb3a8a395a9b3ba93
private theorem box26376_5_gram5_checked : box26376_5_gram5.checkToFrom row26376Orientation.signs (fun _ => false) box26376_5_gram3_right = true :=
  Tree.checkToFrom_close_eq box26376_5_gram5_run (by decide +kernel)

def box26376_5_gram3 : Tree 12 := .split 0 0x0 3 11 (-142291599140948) box26376_5_gram4 box26376_5_gram5
private theorem box26376_5_gram3_checked : box26376_5_gram3.checkToFrom row26376Orientation.signs (fun _ => false) box26376_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box26376_5_gram3_run box26376_5_gram3_left_eq box26376_5_gram3_right_eq box26376_5_gram4_checked box26376_5_gram5_checked

def box26376_5_gram1 : Tree 12 := .split 2 0xa3b8ba53 1 11 (80776666781197) box26376_5_gram2 box26376_5_gram3
private theorem box26376_5_gram1_checked : box26376_5_gram1.checkToFrom row26376Orientation.signs (fun _ => false) box26376_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box26376_5_gram1_run box26376_5_gram1_left_eq box26376_5_gram1_right_eq box26376_5_gram2_checked box26376_5_gram3_checked

private theorem box26376_5_gram6_run : box26376_5_gram0_right.bind (run row26376Orientation.signs 0 0x0) = box26376_5_gram0_right :=
  run_from_zero row26376Orientation.signs 0 box26376_5_gram0_right

private def box26376_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_5_gram0_right 0 0 1 11 (83461729086466) false).map Grid.toRows)
private def box26376_5_gram6_left : Option (Grid 12) := box26376_5_gram6_leftRows.map Grid.ofRows
private theorem box26376_5_gram6_left_eq : splitChild? row26376Orientation.signs box26376_5_gram0_right 0 0 1 11 (83461729086466) false = box26376_5_gram6_left := by decide +kernel

private def box26376_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_5_gram0_right 0 0 1 11 (83461729086466) true).map Grid.toRows)
private def box26376_5_gram6_right : Option (Grid 12) := box26376_5_gram6_rightRows.map Grid.ofRows
private theorem box26376_5_gram6_right_eq : splitChild? row26376Orientation.signs box26376_5_gram0_right 0 0 1 11 (83461729086466) true = box26376_5_gram6_right := by decide +kernel

private def box26376_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_5_gram6_left.bind (run row26376Orientation.signs 32 0x925092405240541090a750a7a09742b6b29352937062a0b150b176a15261b431b031329071b975a9b3a8b79892a7a297b9a598a571a5a3956094b09398b196b1a951b0519341904198ba85ba75a992a7a297b9a591a5a9b1a6b185a1ba51a03185ba91ba92a7a6b5a1b5b1a5a395a9b1ba81ba51))).map Grid.toRows)
private def box26376_5_gram7_run0 : Option (Grid 12) := box26376_5_gram7_run0Rows.map Grid.ofRows
private theorem box26376_5_gram7_run0_eq : (box26376_5_gram6_left.bind (run row26376Orientation.signs 32 0x925092405240541090a750a7a09742b6b29352937062a0b150b176a15261b431b031329071b975a9b3a8b79892a7a297b9a598a571a5a3956094b09398b196b1a951b0519341904198ba85ba75a992a7a297b9a591a5a9b1a6b185a1ba51a03185ba91ba92a7a6b5a1b5b1a5a395a9b1ba81ba51)) = box26376_5_gram7_run0 := by decide +kernel

private def box26376_5_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_5_gram7_run0.bind (run row26376Orientation.signs 26 0x925092405240541090a750a7a09742b6b29352937062a0b150b176a15261b431b031329071b975a9b3a8b79892a7a297b9a598a5))).map Grid.toRows)
private def box26376_5_gram7_run32 : Option (Grid 12) := box26376_5_gram7_run32Rows.map Grid.ofRows
private theorem box26376_5_gram7_run32_eq : (box26376_5_gram7_run0.bind (run row26376Orientation.signs 26 0x925092405240541090a750a7a09742b6b29352937062a0b150b176a15261b431b031329071b975a9b3a8b79892a7a297b9a598a5)) = box26376_5_gram7_run32 := by decide +kernel

private theorem box26376_5_gram7_run : box26376_5_gram6_left.bind (run row26376Orientation.signs 58 0x925092405240541090a750a7a09742b6b29352937062a0b150b176a15261b431b031329071b975a9b3a8b79892a7a297b9a598a571a5a3956094b09398b196b1a951b0519341904198ba85ba75a992a7a297b9a591a5a9b1a6b185a1ba51a03185ba91ba92a7a6b5a1b5b1a5a395a9b1ba81ba51) = box26376_5_gram7_run32 :=
  run_from_eq row26376Orientation.signs 32 26 0x925092405240541090a750a7a09742b6b29352937062a0b150b176a15261b431b031329071b975a9b3a8b79892a7a297b9a598a571a5a3956094b09398b196b1a951b0519341904198ba85ba75a992a7a297b9a591a5a9b1a6b185a1ba51a03185ba91ba92a7a6b5a1b5b1a5a395a9b1ba81ba51 box26376_5_gram7_run0_eq (box26376_5_gram7_run32_eq)

def box26376_5_gram7 : Tree 12 := .close 58 0x925092405240541090a750a7a09742b6b29352937062a0b150b176a15261b431b031329071b975a9b3a8b79892a7a297b9a598a571a5a3956094b09398b196b1a951b0519341904198ba85ba75a992a7a297b9a591a5a9b1a6b185a1ba51a03185ba91ba92a7a6b5a1b5b1a5a395a9b1ba81ba51
private theorem box26376_5_gram7_checked : box26376_5_gram7.checkToFrom row26376Orientation.signs (fun _ => false) box26376_5_gram6_left = true :=
  Tree.checkToFrom_close_eq box26376_5_gram7_run (by decide +kernel)

private def box26376_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_5_gram6_right.bind (run row26376Orientation.signs 2 0xba81b041))).map Grid.toRows)
private def box26376_5_gram8_run0 : Option (Grid 12) := box26376_5_gram8_run0Rows.map Grid.ofRows
private theorem box26376_5_gram8_run0_eq : (box26376_5_gram6_right.bind (run row26376Orientation.signs 2 0xba81b041)) = box26376_5_gram8_run0 := by decide +kernel

private theorem box26376_5_gram8_run : box26376_5_gram6_right.bind (run row26376Orientation.signs 2 0xba81b041) = box26376_5_gram8_run0 :=
  box26376_5_gram8_run0_eq

private def box26376_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_5_gram8_run0 0 0 3 11 (-61245671300226) false).map Grid.toRows)
private def box26376_5_gram8_left : Option (Grid 12) := box26376_5_gram8_leftRows.map Grid.ofRows
private theorem box26376_5_gram8_left_eq : splitChild? row26376Orientation.signs box26376_5_gram8_run0 0 0 3 11 (-61245671300226) false = box26376_5_gram8_left := by decide +kernel

private def box26376_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_5_gram8_run0 0 0 3 11 (-61245671300226) true).map Grid.toRows)
private def box26376_5_gram8_right : Option (Grid 12) := box26376_5_gram8_rightRows.map Grid.ofRows
private theorem box26376_5_gram8_right_eq : splitChild? row26376Orientation.signs box26376_5_gram8_run0 0 0 3 11 (-61245671300226) true = box26376_5_gram8_right := by decide +kernel

private def box26376_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_5_gram8_left.bind (run row26376Orientation.signs 1 0xa3b8))).map Grid.toRows)
private def box26376_5_gram9_run0 : Option (Grid 12) := box26376_5_gram9_run0Rows.map Grid.ofRows
private theorem box26376_5_gram9_run0_eq : (box26376_5_gram8_left.bind (run row26376Orientation.signs 1 0xa3b8)) = box26376_5_gram9_run0 := by decide +kernel

private theorem box26376_5_gram9_run : box26376_5_gram8_left.bind (run row26376Orientation.signs 1 0xa3b8) = box26376_5_gram9_run0 :=
  box26376_5_gram9_run0_eq

private def box26376_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_5_gram9_run0 0 0 1 11 (111471085369405) false).map Grid.toRows)
private def box26376_5_gram9_left : Option (Grid 12) := box26376_5_gram9_leftRows.map Grid.ofRows
private theorem box26376_5_gram9_left_eq : splitChild? row26376Orientation.signs box26376_5_gram9_run0 0 0 1 11 (111471085369405) false = box26376_5_gram9_left := by decide +kernel

private def box26376_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_5_gram9_run0 0 0 1 11 (111471085369405) true).map Grid.toRows)
private def box26376_5_gram9_right : Option (Grid 12) := box26376_5_gram9_rightRows.map Grid.ofRows
private theorem box26376_5_gram9_right_eq : splitChild? row26376Orientation.signs box26376_5_gram9_run0 0 0 1 11 (111471085369405) true = box26376_5_gram9_right := by decide +kernel

private def box26376_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_5_gram9_left.bind (run row26376Orientation.signs 14 0xb3a9a3b8b3a8b9a5a9b3ba93a3b8ba83ba53a3b8a395a9b3ba81ba51))).map Grid.toRows)
private def box26376_5_gram10_run0 : Option (Grid 12) := box26376_5_gram10_run0Rows.map Grid.ofRows
private theorem box26376_5_gram10_run0_eq : (box26376_5_gram9_left.bind (run row26376Orientation.signs 14 0xb3a9a3b8b3a8b9a5a9b3ba93a3b8ba83ba53a3b8a395a9b3ba81ba51)) = box26376_5_gram10_run0 := by decide +kernel

private theorem box26376_5_gram10_run : box26376_5_gram9_left.bind (run row26376Orientation.signs 14 0xb3a9a3b8b3a8b9a5a9b3ba93a3b8ba83ba53a3b8a395a9b3ba81ba51) = box26376_5_gram10_run0 :=
  box26376_5_gram10_run0_eq

def box26376_5_gram10 : Tree 12 := .close 14 0xb3a9a3b8b3a8b9a5a9b3ba93a3b8ba83ba53a3b8a395a9b3ba81ba51
private theorem box26376_5_gram10_checked : box26376_5_gram10.checkToFrom row26376Orientation.signs (fun _ => false) box26376_5_gram9_left = true :=
  Tree.checkToFrom_close_eq box26376_5_gram10_run (by decide +kernel)

private def box26376_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_5_gram9_right.bind (run row26376Orientation.signs 16 0xb3a9a3b8b3a8b9a5a9b3ba93a3b8ba83ba53a395a9b3ba83a3b8a395a9b3ba81))).map Grid.toRows)
private def box26376_5_gram11_run0 : Option (Grid 12) := box26376_5_gram11_run0Rows.map Grid.ofRows
private theorem box26376_5_gram11_run0_eq : (box26376_5_gram9_right.bind (run row26376Orientation.signs 16 0xb3a9a3b8b3a8b9a5a9b3ba93a3b8ba83ba53a395a9b3ba83a3b8a395a9b3ba81)) = box26376_5_gram11_run0 := by decide +kernel

private theorem box26376_5_gram11_run : box26376_5_gram9_right.bind (run row26376Orientation.signs 16 0xb3a9a3b8b3a8b9a5a9b3ba93a3b8ba83ba53a395a9b3ba83a3b8a395a9b3ba81) = box26376_5_gram11_run0 :=
  box26376_5_gram11_run0_eq

def box26376_5_gram11 : Tree 12 := .close 16 0xb3a9a3b8b3a8b9a5a9b3ba93a3b8ba83ba53a395a9b3ba83a3b8a395a9b3ba81
private theorem box26376_5_gram11_checked : box26376_5_gram11.checkToFrom row26376Orientation.signs (fun _ => false) box26376_5_gram9_right = true :=
  Tree.checkToFrom_close_eq box26376_5_gram11_run (by decide +kernel)

def box26376_5_gram9 : Tree 12 := .split 1 0xa3b8 1 11 (111471085369405) box26376_5_gram10 box26376_5_gram11
private theorem box26376_5_gram9_checked : box26376_5_gram9.checkToFrom row26376Orientation.signs (fun _ => false) box26376_5_gram8_left = true :=
  Tree.checkToFrom_split_eq box26376_5_gram9_run box26376_5_gram9_left_eq box26376_5_gram9_right_eq box26376_5_gram10_checked box26376_5_gram11_checked

private theorem box26376_5_gram12_run : box26376_5_gram8_right.bind (run row26376Orientation.signs 0 0x0) = box26376_5_gram8_right :=
  run_from_zero row26376Orientation.signs 0 box26376_5_gram8_right

private def box26376_5_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_5_gram8_right 0 0 1 11 (111471085369405) false).map Grid.toRows)
private def box26376_5_gram12_left : Option (Grid 12) := box26376_5_gram12_leftRows.map Grid.ofRows
private theorem box26376_5_gram12_left_eq : splitChild? row26376Orientation.signs box26376_5_gram8_right 0 0 1 11 (111471085369405) false = box26376_5_gram12_left := by decide +kernel

private def box26376_5_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_5_gram8_right 0 0 1 11 (111471085369405) true).map Grid.toRows)
private def box26376_5_gram12_right : Option (Grid 12) := box26376_5_gram12_rightRows.map Grid.ofRows
private theorem box26376_5_gram12_right_eq : splitChild? row26376Orientation.signs box26376_5_gram8_right 0 0 1 11 (111471085369405) true = box26376_5_gram12_right := by decide +kernel

private def box26376_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_5_gram12_left.bind (run row26376Orientation.signs 1 0xba81))).map Grid.toRows)
private def box26376_5_gram13_run0 : Option (Grid 12) := box26376_5_gram13_run0Rows.map Grid.ofRows
private theorem box26376_5_gram13_run0_eq : (box26376_5_gram12_left.bind (run row26376Orientation.signs 1 0xba81)) = box26376_5_gram13_run0 := by decide +kernel

private theorem box26376_5_gram13_run : box26376_5_gram12_left.bind (run row26376Orientation.signs 1 0xba81) = box26376_5_gram13_run0 :=
  box26376_5_gram13_run0_eq

private def box26376_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_5_gram13_run0 0 0 3 11 (-40114612768956) false).map Grid.toRows)
private def box26376_5_gram13_left : Option (Grid 12) := box26376_5_gram13_leftRows.map Grid.ofRows
private theorem box26376_5_gram13_left_eq : splitChild? row26376Orientation.signs box26376_5_gram13_run0 0 0 3 11 (-40114612768956) false = box26376_5_gram13_left := by decide +kernel

private def box26376_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_5_gram13_run0 0 0 3 11 (-40114612768956) true).map Grid.toRows)
private def box26376_5_gram13_right : Option (Grid 12) := box26376_5_gram13_rightRows.map Grid.ofRows
private theorem box26376_5_gram13_right_eq : splitChild? row26376Orientation.signs box26376_5_gram13_run0 0 0 3 11 (-40114612768956) true = box26376_5_gram13_right := by decide +kernel

private def box26376_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_5_gram13_left.bind (run row26376Orientation.signs 2 0xa9b191b3))).map Grid.toRows)
private def box26376_5_gram14_run0 : Option (Grid 12) := box26376_5_gram14_run0Rows.map Grid.ofRows
private theorem box26376_5_gram14_run0_eq : (box26376_5_gram13_left.bind (run row26376Orientation.signs 2 0xa9b191b3)) = box26376_5_gram14_run0 := by decide +kernel

private theorem box26376_5_gram14_run : box26376_5_gram13_left.bind (run row26376Orientation.signs 2 0xa9b191b3) = box26376_5_gram14_run0 :=
  box26376_5_gram14_run0_eq

private def box26376_5_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_5_gram14_run0 0 0 1 11 (97466407227935) false).map Grid.toRows)
private def box26376_5_gram14_left : Option (Grid 12) := box26376_5_gram14_leftRows.map Grid.ofRows
private theorem box26376_5_gram14_left_eq : splitChild? row26376Orientation.signs box26376_5_gram14_run0 0 0 1 11 (97466407227935) false = box26376_5_gram14_left := by decide +kernel

private def box26376_5_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_5_gram14_run0 0 0 1 11 (97466407227935) true).map Grid.toRows)
private def box26376_5_gram14_right : Option (Grid 12) := box26376_5_gram14_rightRows.map Grid.ofRows
private theorem box26376_5_gram14_right_eq : splitChild? row26376Orientation.signs box26376_5_gram14_run0 0 0 1 11 (97466407227935) true = box26376_5_gram14_right := by decide +kernel

private def box26376_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_5_gram14_left.bind (run row26376Orientation.signs 17 0x321032b921b992a7a297a9b1a2b1ba81b261ba5121b0b21091b381b3b95353b1b031))).map Grid.toRows)
private def box26376_5_gram15_run0 : Option (Grid 12) := box26376_5_gram15_run0Rows.map Grid.ofRows
private theorem box26376_5_gram15_run0_eq : (box26376_5_gram14_left.bind (run row26376Orientation.signs 17 0x321032b921b992a7a297a9b1a2b1ba81b261ba5121b0b21091b381b3b95353b1b031)) = box26376_5_gram15_run0 := by decide +kernel

private theorem box26376_5_gram15_run : box26376_5_gram14_left.bind (run row26376Orientation.signs 17 0x321032b921b992a7a297a9b1a2b1ba81b261ba5121b0b21091b381b3b95353b1b031) = box26376_5_gram15_run0 :=
  box26376_5_gram15_run0_eq

def box26376_5_gram15 : Tree 12 := .close 17 0x321032b921b992a7a297a9b1a2b1ba81b261ba5121b0b21091b381b3b95353b1b031
private theorem box26376_5_gram15_checked : box26376_5_gram15.checkToFrom row26376Orientation.signs (fun _ => false) box26376_5_gram14_left = true :=
  Tree.checkToFrom_close_eq box26376_5_gram15_run (by decide +kernel)

private def box26376_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_5_gram14_right.bind (run row26376Orientation.signs 21 0x92a7a297a9b3ba833210a3b892a7ba53a9b185b1ba81856121b061b5a39581b3b95386b165b153b1b031))).map Grid.toRows)
private def box26376_5_gram16_run0 : Option (Grid 12) := box26376_5_gram16_run0Rows.map Grid.ofRows
private theorem box26376_5_gram16_run0_eq : (box26376_5_gram14_right.bind (run row26376Orientation.signs 21 0x92a7a297a9b3ba833210a3b892a7ba53a9b185b1ba81856121b061b5a39581b3b95386b165b153b1b031)) = box26376_5_gram16_run0 := by decide +kernel

private theorem box26376_5_gram16_run : box26376_5_gram14_right.bind (run row26376Orientation.signs 21 0x92a7a297a9b3ba833210a3b892a7ba53a9b185b1ba81856121b061b5a39581b3b95386b165b153b1b031) = box26376_5_gram16_run0 :=
  box26376_5_gram16_run0_eq

private def box26376_5_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_5_gram16_run0 0 0 3 11 (-50680142034591) false).map Grid.toRows)
private def box26376_5_gram16_left : Option (Grid 12) := box26376_5_gram16_leftRows.map Grid.ofRows
private theorem box26376_5_gram16_left_eq : splitChild? row26376Orientation.signs box26376_5_gram16_run0 0 0 3 11 (-50680142034591) false = box26376_5_gram16_left := by decide +kernel

private def box26376_5_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_5_gram16_run0 0 0 3 11 (-50680142034591) true).map Grid.toRows)
private def box26376_5_gram16_right : Option (Grid 12) := box26376_5_gram16_rightRows.map Grid.ofRows
private theorem box26376_5_gram16_right_eq : splitChild? row26376Orientation.signs box26376_5_gram16_run0 0 0 3 11 (-50680142034591) true = box26376_5_gram16_right := by decide +kernel

private def box26376_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_5_gram16_left.bind (run row26376Orientation.signs 12 0xb3a9a3b8a9b3ba83ba53a3b893b898a5a39585b3ba5353b1))).map Grid.toRows)
private def box26376_5_gram17_run0 : Option (Grid 12) := box26376_5_gram17_run0Rows.map Grid.ofRows
private theorem box26376_5_gram17_run0_eq : (box26376_5_gram16_left.bind (run row26376Orientation.signs 12 0xb3a9a3b8a9b3ba83ba53a3b893b898a5a39585b3ba5353b1)) = box26376_5_gram17_run0 := by decide +kernel

private theorem box26376_5_gram17_run : box26376_5_gram16_left.bind (run row26376Orientation.signs 12 0xb3a9a3b8a9b3ba83ba53a3b893b898a5a39585b3ba5353b1) = box26376_5_gram17_run0 :=
  box26376_5_gram17_run0_eq

def box26376_5_gram17 : Tree 12 := .close 12 0xb3a9a3b8a9b3ba83ba53a3b893b898a5a39585b3ba5353b1
private theorem box26376_5_gram17_checked : box26376_5_gram17.checkToFrom row26376Orientation.signs (fun _ => false) box26376_5_gram16_left = true :=
  Tree.checkToFrom_close_eq box26376_5_gram17_run (by decide +kernel)

private def box26376_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_5_gram16_right.bind (run row26376Orientation.signs 16 0xa97292b1b261a261a6212130a29732b6a6b563b4a9b3b293ba83b95353b1b431))).map Grid.toRows)
private def box26376_5_gram18_run0 : Option (Grid 12) := box26376_5_gram18_run0Rows.map Grid.ofRows
private theorem box26376_5_gram18_run0_eq : (box26376_5_gram16_right.bind (run row26376Orientation.signs 16 0xa97292b1b261a261a6212130a29732b6a6b563b4a9b3b293ba83b95353b1b431)) = box26376_5_gram18_run0 := by decide +kernel

private theorem box26376_5_gram18_run : box26376_5_gram16_right.bind (run row26376Orientation.signs 16 0xa97292b1b261a261a6212130a29732b6a6b563b4a9b3b293ba83b95353b1b431) = box26376_5_gram18_run0 :=
  box26376_5_gram18_run0_eq

def box26376_5_gram18 : Tree 12 := .close 16 0xa97292b1b261a261a6212130a29732b6a6b563b4a9b3b293ba83b95353b1b431
private theorem box26376_5_gram18_checked : box26376_5_gram18.checkToFrom row26376Orientation.signs (fun _ => false) box26376_5_gram16_right = true :=
  Tree.checkToFrom_close_eq box26376_5_gram18_run (by decide +kernel)

def box26376_5_gram16 : Tree 12 := .split 21 0x92a7a297a9b3ba833210a3b892a7ba53a9b185b1ba81856121b061b5a39581b3b95386b165b153b1b031 3 11 (-50680142034591) box26376_5_gram17 box26376_5_gram18
private theorem box26376_5_gram16_checked : box26376_5_gram16.checkToFrom row26376Orientation.signs (fun _ => false) box26376_5_gram14_right = true :=
  Tree.checkToFrom_split_eq box26376_5_gram16_run box26376_5_gram16_left_eq box26376_5_gram16_right_eq box26376_5_gram17_checked box26376_5_gram18_checked

def box26376_5_gram14 : Tree 12 := .split 2 0xa9b191b3 1 11 (97466407227935) box26376_5_gram15 box26376_5_gram16
private theorem box26376_5_gram14_checked : box26376_5_gram14.checkToFrom row26376Orientation.signs (fun _ => false) box26376_5_gram13_left = true :=
  Tree.checkToFrom_split_eq box26376_5_gram14_run box26376_5_gram14_left_eq box26376_5_gram14_right_eq box26376_5_gram15_checked box26376_5_gram16_checked

private def box26376_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_5_gram13_right.bind (run row26376Orientation.signs 1 0xb031))).map Grid.toRows)
private def box26376_5_gram19_run0 : Option (Grid 12) := box26376_5_gram19_run0Rows.map Grid.ofRows
private theorem box26376_5_gram19_run0_eq : (box26376_5_gram13_right.bind (run row26376Orientation.signs 1 0xb031)) = box26376_5_gram19_run0 := by decide +kernel

private theorem box26376_5_gram19_run : box26376_5_gram13_right.bind (run row26376Orientation.signs 1 0xb031) = box26376_5_gram19_run0 :=
  box26376_5_gram19_run0_eq

private def box26376_5_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_5_gram19_run0 0 0 1 11 (97466407227935) false).map Grid.toRows)
private def box26376_5_gram19_left : Option (Grid 12) := box26376_5_gram19_leftRows.map Grid.ofRows
private theorem box26376_5_gram19_left_eq : splitChild? row26376Orientation.signs box26376_5_gram19_run0 0 0 1 11 (97466407227935) false = box26376_5_gram19_left := by decide +kernel

private def box26376_5_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_5_gram19_run0 0 0 1 11 (97466407227935) true).map Grid.toRows)
private def box26376_5_gram19_right : Option (Grid 12) := box26376_5_gram19_rightRows.map Grid.ofRows
private theorem box26376_5_gram19_right_eq : splitChild? row26376Orientation.signs box26376_5_gram19_run0 0 0 1 11 (97466407227935) true = box26376_5_gram19_right := by decide +kernel

private def box26376_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_5_gram19_left.bind (run row26376Orientation.signs 23 0xa972a9b1a2b1b2619240923042302130321092a7a29742b632b6a1b563b490b491b3a9b1ba81b431b03121b0b210))).map Grid.toRows)
private def box26376_5_gram20_run0 : Option (Grid 12) := box26376_5_gram20_run0Rows.map Grid.ofRows
private theorem box26376_5_gram20_run0_eq : (box26376_5_gram19_left.bind (run row26376Orientation.signs 23 0xa972a9b1a2b1b2619240923042302130321092a7a29742b632b6a1b563b490b491b3a9b1ba81b431b03121b0b210)) = box26376_5_gram20_run0 := by decide +kernel

private theorem box26376_5_gram20_run : box26376_5_gram19_left.bind (run row26376Orientation.signs 23 0xa972a9b1a2b1b2619240923042302130321092a7a29742b632b6a1b563b490b491b3a9b1ba81b431b03121b0b210) = box26376_5_gram20_run0 :=
  box26376_5_gram20_run0_eq

def box26376_5_gram20 : Tree 12 := .close 23 0xa972a9b1a2b1b2619240923042302130321092a7a29742b632b6a1b563b490b491b3a9b1ba81b431b03121b0b210
private theorem box26376_5_gram20_checked : box26376_5_gram20.checkToFrom row26376Orientation.signs (fun _ => false) box26376_5_gram19_left = true :=
  Tree.checkToFrom_close_eq box26376_5_gram20_run (by decide +kernel)

private def box26376_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_5_gram19_right.bind (run row26376Orientation.signs 25 0xa297a97292b1b261a261a621214042303210a29742b632b6a6b565b3a9b192b121b0b21061b563b491b3b95353b1b431b031))).map Grid.toRows)
private def box26376_5_gram21_run0 : Option (Grid 12) := box26376_5_gram21_run0Rows.map Grid.ofRows
private theorem box26376_5_gram21_run0_eq : (box26376_5_gram19_right.bind (run row26376Orientation.signs 25 0xa297a97292b1b261a261a621214042303210a29742b632b6a6b565b3a9b192b121b0b21061b563b491b3b95353b1b431b031)) = box26376_5_gram21_run0 := by decide +kernel

private theorem box26376_5_gram21_run : box26376_5_gram19_right.bind (run row26376Orientation.signs 25 0xa297a97292b1b261a261a621214042303210a29742b632b6a6b565b3a9b192b121b0b21061b563b491b3b95353b1b431b031) = box26376_5_gram21_run0 :=
  box26376_5_gram21_run0_eq

def box26376_5_gram21 : Tree 12 := .close 25 0xa297a97292b1b261a261a621214042303210a29742b632b6a6b565b3a9b192b121b0b21061b563b491b3b95353b1b431b031
private theorem box26376_5_gram21_checked : box26376_5_gram21.checkToFrom row26376Orientation.signs (fun _ => false) box26376_5_gram19_right = true :=
  Tree.checkToFrom_close_eq box26376_5_gram21_run (by decide +kernel)

def box26376_5_gram19 : Tree 12 := .split 1 0xb031 1 11 (97466407227935) box26376_5_gram20 box26376_5_gram21
private theorem box26376_5_gram19_checked : box26376_5_gram19.checkToFrom row26376Orientation.signs (fun _ => false) box26376_5_gram13_right = true :=
  Tree.checkToFrom_split_eq box26376_5_gram19_run box26376_5_gram19_left_eq box26376_5_gram19_right_eq box26376_5_gram20_checked box26376_5_gram21_checked

def box26376_5_gram13 : Tree 12 := .split 1 0xba81 3 11 (-40114612768956) box26376_5_gram14 box26376_5_gram19
private theorem box26376_5_gram13_checked : box26376_5_gram13.checkToFrom row26376Orientation.signs (fun _ => false) box26376_5_gram12_left = true :=
  Tree.checkToFrom_split_eq box26376_5_gram13_run box26376_5_gram13_left_eq box26376_5_gram13_right_eq box26376_5_gram14_checked box26376_5_gram19_checked

private def box26376_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_5_gram12_right.bind (run row26376Orientation.signs 14 0xb16565b1b16565b1b16565b1a6b882b691b561b5b16586b1ba81b261))).map Grid.toRows)
private def box26376_5_gram22_run0 : Option (Grid 12) := box26376_5_gram22_run0Rows.map Grid.ofRows
private theorem box26376_5_gram22_run0_eq : (box26376_5_gram12_right.bind (run row26376Orientation.signs 14 0xb16565b1b16565b1b16565b1a6b882b691b561b5b16586b1ba81b261)) = box26376_5_gram22_run0 := by decide +kernel

private theorem box26376_5_gram22_run : box26376_5_gram12_right.bind (run row26376Orientation.signs 14 0xb16565b1b16565b1b16565b1a6b882b691b561b5b16586b1ba81b261) = box26376_5_gram22_run0 :=
  box26376_5_gram22_run0_eq

private def box26376_5_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_5_gram22_run0 0 0 3 11 (-40114612768956) false).map Grid.toRows)
private def box26376_5_gram22_left : Option (Grid 12) := box26376_5_gram22_leftRows.map Grid.ofRows
private theorem box26376_5_gram22_left_eq : splitChild? row26376Orientation.signs box26376_5_gram22_run0 0 0 3 11 (-40114612768956) false = box26376_5_gram22_left := by decide +kernel

private def box26376_5_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_5_gram22_run0 0 0 3 11 (-40114612768956) true).map Grid.toRows)
private def box26376_5_gram22_right : Option (Grid 12) := box26376_5_gram22_rightRows.map Grid.ofRows
private theorem box26376_5_gram22_right_eq : splitChild? row26376Orientation.signs box26376_5_gram22_run0 0 0 3 11 (-40114612768956) true = box26376_5_gram22_right := by decide +kernel

private def box26376_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_5_gram22_left.bind (run row26376Orientation.signs 1 0xa3b8))).map Grid.toRows)
private def box26376_5_gram23_run0 : Option (Grid 12) := box26376_5_gram23_run0Rows.map Grid.ofRows
private theorem box26376_5_gram23_run0_eq : (box26376_5_gram22_left.bind (run row26376Orientation.signs 1 0xa3b8)) = box26376_5_gram23_run0 := by decide +kernel

private theorem box26376_5_gram23_run : box26376_5_gram22_left.bind (run row26376Orientation.signs 1 0xa3b8) = box26376_5_gram23_run0 :=
  box26376_5_gram23_run0_eq

private def box26376_5_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_5_gram23_run0 0 0 3 11 (-50680142034591) false).map Grid.toRows)
private def box26376_5_gram23_left : Option (Grid 12) := box26376_5_gram23_leftRows.map Grid.ofRows
private theorem box26376_5_gram23_left_eq : splitChild? row26376Orientation.signs box26376_5_gram23_run0 0 0 3 11 (-50680142034591) false = box26376_5_gram23_left := by decide +kernel

private def box26376_5_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_5_gram23_run0 0 0 3 11 (-50680142034591) true).map Grid.toRows)
private def box26376_5_gram23_right : Option (Grid 12) := box26376_5_gram23_rightRows.map Grid.ofRows
private theorem box26376_5_gram23_right_eq : splitChild? row26376Orientation.signs box26376_5_gram23_run0 0 0 3 11 (-50680142034591) true = box26376_5_gram23_right := by decide +kernel

private def box26376_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_5_gram23_left.bind (run row26376Orientation.signs 32 0x92baa2b9ba9892a7a297b9a598a5a9b398b385b3a2b392b3b293ba83ba53534154903250a3b893b892a7a297b9a598a5a395a9b385b35293ba83ba5392539043a2615261534132902160a3b893b8a6b598a5a395609485b354b3ba5390535341504132a0549096b8ba9892a7a297b9a5a9b398b39043a0b1a681a0419041a4b9ba9892a7a297a1b5b9a5a395a9b398b3ba839143a3b893b892a7a297b9a598a5a9b398b385b3ba83a083ba5386b185619841a395a9b381b3ba83814350b16031a3b8a495a3959864a9b384b354b391b3b04363b153b1b431))).map Grid.toRows)
private def box26376_5_gram24_run0 : Option (Grid 12) := box26376_5_gram24_run0Rows.map Grid.ofRows
private theorem box26376_5_gram24_run0_eq : (box26376_5_gram23_left.bind (run row26376Orientation.signs 32 0x92baa2b9ba9892a7a297b9a598a5a9b398b385b3a2b392b3b293ba83ba53534154903250a3b893b892a7a297b9a598a5a395a9b385b35293ba83ba5392539043a2615261534132902160a3b893b8a6b598a5a395609485b354b3ba5390535341504132a0549096b8ba9892a7a297b9a5a9b398b39043a0b1a681a0419041a4b9ba9892a7a297a1b5b9a5a395a9b398b3ba839143a3b893b892a7a297b9a598a5a9b398b385b3ba83a083ba5386b185619841a395a9b381b3ba83814350b16031a3b8a495a3959864a9b384b354b391b3b04363b153b1b431)) = box26376_5_gram24_run0 := by decide +kernel

private def box26376_5_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_5_gram24_run0.bind (run row26376Orientation.signs 32 0x92baa2b9ba9892a7a297b9a598a5a9b398b385b3a2b392b3b293ba83ba53534154903250a3b893b892a7a297b9a598a5a395a9b385b35293ba83ba5392539043a2615261534132902160a3b893b8a6b598a5a395609485b354b3ba5390535341504132a0549096b8ba9892a7a297b9a5a9b398b39043a0b1a681a0419041a4b9ba9892a7a297a1b5b9a5a395a9b398b3ba839143a3b893b8))).map Grid.toRows)
private def box26376_5_gram24_run32 : Option (Grid 12) := box26376_5_gram24_run32Rows.map Grid.ofRows
private theorem box26376_5_gram24_run32_eq : (box26376_5_gram24_run0.bind (run row26376Orientation.signs 32 0x92baa2b9ba9892a7a297b9a598a5a9b398b385b3a2b392b3b293ba83ba53534154903250a3b893b892a7a297b9a598a5a395a9b385b35293ba83ba5392539043a2615261534132902160a3b893b8a6b598a5a395609485b354b3ba5390535341504132a0549096b8ba9892a7a297b9a5a9b398b39043a0b1a681a0419041a4b9ba9892a7a297a1b5b9a5a395a9b398b3ba839143a3b893b8)) = box26376_5_gram24_run32 := by decide +kernel

private def box26376_5_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_5_gram24_run32.bind (run row26376Orientation.signs 32 0x92baa2b9ba9892a7a297b9a598a5a9b398b385b3a2b392b3b293ba83ba53534154903250a3b893b892a7a297b9a598a5a395a9b385b35293ba83ba5392539043a2615261534132902160a3b893b8a6b598a5a395609485b3))).map Grid.toRows)
private def box26376_5_gram24_run64 : Option (Grid 12) := box26376_5_gram24_run64Rows.map Grid.ofRows
private theorem box26376_5_gram24_run64_eq : (box26376_5_gram24_run32.bind (run row26376Orientation.signs 32 0x92baa2b9ba9892a7a297b9a598a5a9b398b385b3a2b392b3b293ba83ba53534154903250a3b893b892a7a297b9a598a5a395a9b385b35293ba83ba5392539043a2615261534132902160a3b893b8a6b598a5a395609485b3)) = box26376_5_gram24_run64 := by decide +kernel

private def box26376_5_gram24_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_5_gram24_run64.bind (run row26376Orientation.signs 12 0x92baa2b9ba9892a7a297b9a598a5a9b398b385b3a2b392b3))).map Grid.toRows)
private def box26376_5_gram24_run96 : Option (Grid 12) := box26376_5_gram24_run96Rows.map Grid.ofRows
private theorem box26376_5_gram24_run96_eq : (box26376_5_gram24_run64.bind (run row26376Orientation.signs 12 0x92baa2b9ba9892a7a297b9a598a5a9b398b385b3a2b392b3)) = box26376_5_gram24_run96 := by decide +kernel

private theorem box26376_5_gram24_run : box26376_5_gram23_left.bind (run row26376Orientation.signs 108 0x92baa2b9ba9892a7a297b9a598a5a9b398b385b3a2b392b3b293ba83ba53534154903250a3b893b892a7a297b9a598a5a395a9b385b35293ba83ba5392539043a2615261534132902160a3b893b8a6b598a5a395609485b354b3ba5390535341504132a0549096b8ba9892a7a297b9a5a9b398b39043a0b1a681a0419041a4b9ba9892a7a297a1b5b9a5a395a9b398b3ba839143a3b893b892a7a297b9a598a5a9b398b385b3ba83a083ba5386b185619841a395a9b381b3ba83814350b16031a3b8a495a3959864a9b384b354b391b3b04363b153b1b431) = box26376_5_gram24_run96 :=
  run_from_eq row26376Orientation.signs 32 76 0x92baa2b9ba9892a7a297b9a598a5a9b398b385b3a2b392b3b293ba83ba53534154903250a3b893b892a7a297b9a598a5a395a9b385b35293ba83ba5392539043a2615261534132902160a3b893b8a6b598a5a395609485b354b3ba5390535341504132a0549096b8ba9892a7a297b9a5a9b398b39043a0b1a681a0419041a4b9ba9892a7a297a1b5b9a5a395a9b398b3ba839143a3b893b892a7a297b9a598a5a9b398b385b3ba83a083ba5386b185619841a395a9b381b3ba83814350b16031a3b8a495a3959864a9b384b354b391b3b04363b153b1b431 box26376_5_gram24_run0_eq (run_from_eq row26376Orientation.signs 32 44 0x92baa2b9ba9892a7a297b9a598a5a9b398b385b3a2b392b3b293ba83ba53534154903250a3b893b892a7a297b9a598a5a395a9b385b35293ba83ba5392539043a2615261534132902160a3b893b8a6b598a5a395609485b354b3ba5390535341504132a0549096b8ba9892a7a297b9a5a9b398b39043a0b1a681a0419041a4b9ba9892a7a297a1b5b9a5a395a9b398b3ba839143a3b893b8 box26376_5_gram24_run32_eq (run_from_eq row26376Orientation.signs 32 12 0x92baa2b9ba9892a7a297b9a598a5a9b398b385b3a2b392b3b293ba83ba53534154903250a3b893b892a7a297b9a598a5a395a9b385b35293ba83ba5392539043a2615261534132902160a3b893b8a6b598a5a395609485b3 box26376_5_gram24_run64_eq (box26376_5_gram24_run96_eq)))

def box26376_5_gram24 : Tree 12 := .close 108 0x92baa2b9ba9892a7a297b9a598a5a9b398b385b3a2b392b3b293ba83ba53534154903250a3b893b892a7a297b9a598a5a395a9b385b35293ba83ba5392539043a2615261534132902160a3b893b8a6b598a5a395609485b354b3ba5390535341504132a0549096b8ba9892a7a297b9a5a9b398b39043a0b1a681a0419041a4b9ba9892a7a297a1b5b9a5a395a9b398b3ba839143a3b893b892a7a297b9a598a5a9b398b385b3ba83a083ba5386b185619841a395a9b381b3ba83814350b16031a3b8a495a3959864a9b384b354b391b3b04363b153b1b431
private theorem box26376_5_gram24_checked : box26376_5_gram24.checkToFrom row26376Orientation.signs (fun _ => false) box26376_5_gram23_left = true :=
  Tree.checkToFrom_close_eq box26376_5_gram24_run (by decide +kernel)

private def box26376_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_5_gram23_right.bind (run row26376Orientation.signs 18 0xba83a3b8ba53a395a9b3ba83a395a9b381b3ba8381435261a395a9b384b353b1b431b031))).map Grid.toRows)
private def box26376_5_gram25_run0 : Option (Grid 12) := box26376_5_gram25_run0Rows.map Grid.ofRows
private theorem box26376_5_gram25_run0_eq : (box26376_5_gram23_right.bind (run row26376Orientation.signs 18 0xba83a3b8ba53a395a9b3ba83a395a9b381b3ba8381435261a395a9b384b353b1b431b031)) = box26376_5_gram25_run0 := by decide +kernel

private theorem box26376_5_gram25_run : box26376_5_gram23_right.bind (run row26376Orientation.signs 18 0xba83a3b8ba53a395a9b3ba83a395a9b381b3ba8381435261a395a9b384b353b1b431b031) = box26376_5_gram25_run0 :=
  box26376_5_gram25_run0_eq

private def box26376_5_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_5_gram25_run0 0 0 1 11 (121882045212027) false).map Grid.toRows)
private def box26376_5_gram25_left : Option (Grid 12) := box26376_5_gram25_leftRows.map Grid.ofRows
private theorem box26376_5_gram25_left_eq : splitChild? row26376Orientation.signs box26376_5_gram25_run0 0 0 1 11 (121882045212027) false = box26376_5_gram25_left := by decide +kernel

private def box26376_5_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_5_gram25_run0 0 0 1 11 (121882045212027) true).map Grid.toRows)
private def box26376_5_gram25_right : Option (Grid 12) := box26376_5_gram25_rightRows.map Grid.ofRows
private theorem box26376_5_gram25_right_eq : splitChild? row26376Orientation.signs box26376_5_gram25_run0 0 0 1 11 (121882045212027) true = box26376_5_gram25_right := by decide +kernel

private def box26376_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_5_gram25_left.bind (run row26376Orientation.signs 18 0x92a7a297a9b3ba83b9539253a2818261526121b03210a39581b386b165b153b1b03121b0))).map Grid.toRows)
private def box26376_5_gram26_run0 : Option (Grid 12) := box26376_5_gram26_run0Rows.map Grid.ofRows
private theorem box26376_5_gram26_run0_eq : (box26376_5_gram25_left.bind (run row26376Orientation.signs 18 0x92a7a297a9b3ba83b9539253a2818261526121b03210a39581b386b165b153b1b03121b0)) = box26376_5_gram26_run0 := by decide +kernel

private theorem box26376_5_gram26_run : box26376_5_gram25_left.bind (run row26376Orientation.signs 18 0x92a7a297a9b3ba83b9539253a2818261526121b03210a39581b386b165b153b1b03121b0) = box26376_5_gram26_run0 :=
  box26376_5_gram26_run0_eq

def box26376_5_gram26 : Tree 12 := .close 18 0x92a7a297a9b3ba83b9539253a2818261526121b03210a39581b386b165b153b1b03121b0
private theorem box26376_5_gram26_checked : box26376_5_gram26.checkToFrom row26376Orientation.signs (fun _ => false) box26376_5_gram25_left = true :=
  Tree.checkToFrom_close_eq box26376_5_gram26_run (by decide +kernel)

private def box26376_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_5_gram25_right.bind (run row26376Orientation.signs 23 0x92a7a297a9b392b3b95353b1b261a26121b03250a3b8a6b5a1b561b5b16593b4b95365b153b150b1ba81b431b031))).map Grid.toRows)
private def box26376_5_gram27_run0 : Option (Grid 12) := box26376_5_gram27_run0Rows.map Grid.ofRows
private theorem box26376_5_gram27_run0_eq : (box26376_5_gram25_right.bind (run row26376Orientation.signs 23 0x92a7a297a9b392b3b95353b1b261a26121b03250a3b8a6b5a1b561b5b16593b4b95365b153b150b1ba81b431b031)) = box26376_5_gram27_run0 := by decide +kernel

private theorem box26376_5_gram27_run : box26376_5_gram25_right.bind (run row26376Orientation.signs 23 0x92a7a297a9b392b3b95353b1b261a26121b03250a3b8a6b5a1b561b5b16593b4b95365b153b150b1ba81b431b031) = box26376_5_gram27_run0 :=
  box26376_5_gram27_run0_eq

def box26376_5_gram27 : Tree 12 := .close 23 0x92a7a297a9b392b3b95353b1b261a26121b03250a3b8a6b5a1b561b5b16593b4b95365b153b150b1ba81b431b031
private theorem box26376_5_gram27_checked : box26376_5_gram27.checkToFrom row26376Orientation.signs (fun _ => false) box26376_5_gram25_right = true :=
  Tree.checkToFrom_close_eq box26376_5_gram27_run (by decide +kernel)

def box26376_5_gram25 : Tree 12 := .split 18 0xba83a3b8ba53a395a9b3ba83a395a9b381b3ba8381435261a395a9b384b353b1b431b031 1 11 (121882045212027) box26376_5_gram26 box26376_5_gram27
private theorem box26376_5_gram25_checked : box26376_5_gram25.checkToFrom row26376Orientation.signs (fun _ => false) box26376_5_gram23_right = true :=
  Tree.checkToFrom_split_eq box26376_5_gram25_run box26376_5_gram25_left_eq box26376_5_gram25_right_eq box26376_5_gram26_checked box26376_5_gram27_checked

def box26376_5_gram23 : Tree 12 := .split 1 0xa3b8 3 11 (-50680142034591) box26376_5_gram24 box26376_5_gram25
private theorem box26376_5_gram23_checked : box26376_5_gram23.checkToFrom row26376Orientation.signs (fun _ => false) box26376_5_gram22_left = true :=
  Tree.checkToFrom_split_eq box26376_5_gram23_run box26376_5_gram23_left_eq box26376_5_gram23_right_eq box26376_5_gram24_checked box26376_5_gram25_checked

private theorem box26376_5_gram28_run : box26376_5_gram22_right.bind (run row26376Orientation.signs 0 0x0) = box26376_5_gram22_right :=
  run_from_zero row26376Orientation.signs 0 box26376_5_gram22_right

private def box26376_5_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_5_gram22_right 0 0 3 11 (-29549083503321) false).map Grid.toRows)
private def box26376_5_gram28_left : Option (Grid 12) := box26376_5_gram28_leftRows.map Grid.ofRows
private theorem box26376_5_gram28_left_eq : splitChild? row26376Orientation.signs box26376_5_gram22_right 0 0 3 11 (-29549083503321) false = box26376_5_gram28_left := by decide +kernel

private def box26376_5_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_5_gram22_right 0 0 3 11 (-29549083503321) true).map Grid.toRows)
private def box26376_5_gram28_right : Option (Grid 12) := box26376_5_gram28_rightRows.map Grid.ofRows
private theorem box26376_5_gram28_right_eq : splitChild? row26376Orientation.signs box26376_5_gram22_right 0 0 3 11 (-29549083503321) true = box26376_5_gram28_right := by decide +kernel

private def box26376_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_5_gram28_left.bind (run row26376Orientation.signs 32 0x312032b921b9b29892a7a9b3ba83b95382a1ba61b261a2618261a6212180a297a3b598a5a395a9b39253804353b1ba81a681a2618261526121803210a395a9b386b384b381b3b9539853804363b18261b4312180a3b5b16586b385b365b384b385b163b153b1ba81a68185618261b43121b0b16565b381b38143804363b163b484b353b1b431b031))).map Grid.toRows)
private def box26376_5_gram29_run0 : Option (Grid 12) := box26376_5_gram29_run0Rows.map Grid.ofRows
private theorem box26376_5_gram29_run0_eq : (box26376_5_gram28_left.bind (run row26376Orientation.signs 32 0x312032b921b9b29892a7a9b3ba83b95382a1ba61b261a2618261a6212180a297a3b598a5a395a9b39253804353b1ba81a681a2618261526121803210a395a9b386b384b381b3b9539853804363b18261b4312180a3b5b16586b385b365b384b385b163b153b1ba81a68185618261b43121b0b16565b381b38143804363b163b484b353b1b431b031)) = box26376_5_gram29_run0 := by decide +kernel

private def box26376_5_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_5_gram29_run0.bind (run row26376Orientation.signs 32 0x312032b921b9b29892a7a9b3ba83b95382a1ba61b261a2618261a6212180a297a3b598a5a395a9b39253804353b1ba81a681a2618261526121803210a395a9b386b384b381b3b953))).map Grid.toRows)
private def box26376_5_gram29_run32 : Option (Grid 12) := box26376_5_gram29_run32Rows.map Grid.ofRows
private theorem box26376_5_gram29_run32_eq : (box26376_5_gram29_run0.bind (run row26376Orientation.signs 32 0x312032b921b9b29892a7a9b3ba83b95382a1ba61b261a2618261a6212180a297a3b598a5a395a9b39253804353b1ba81a681a2618261526121803210a395a9b386b384b381b3b953)) = box26376_5_gram29_run32 := by decide +kernel

private def box26376_5_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_5_gram29_run32.bind (run row26376Orientation.signs 4 0x312032b921b9b298))).map Grid.toRows)
private def box26376_5_gram29_run64 : Option (Grid 12) := box26376_5_gram29_run64Rows.map Grid.ofRows
private theorem box26376_5_gram29_run64_eq : (box26376_5_gram29_run32.bind (run row26376Orientation.signs 4 0x312032b921b9b298)) = box26376_5_gram29_run64 := by decide +kernel

private theorem box26376_5_gram29_run : box26376_5_gram28_left.bind (run row26376Orientation.signs 68 0x312032b921b9b29892a7a9b3ba83b95382a1ba61b261a2618261a6212180a297a3b598a5a395a9b39253804353b1ba81a681a2618261526121803210a395a9b386b384b381b3b9539853804363b18261b4312180a3b5b16586b385b365b384b385b163b153b1ba81a68185618261b43121b0b16565b381b38143804363b163b484b353b1b431b031) = box26376_5_gram29_run64 :=
  run_from_eq row26376Orientation.signs 32 36 0x312032b921b9b29892a7a9b3ba83b95382a1ba61b261a2618261a6212180a297a3b598a5a395a9b39253804353b1ba81a681a2618261526121803210a395a9b386b384b381b3b9539853804363b18261b4312180a3b5b16586b385b365b384b385b163b153b1ba81a68185618261b43121b0b16565b381b38143804363b163b484b353b1b431b031 box26376_5_gram29_run0_eq (run_from_eq row26376Orientation.signs 32 4 0x312032b921b9b29892a7a9b3ba83b95382a1ba61b261a2618261a6212180a297a3b598a5a395a9b39253804353b1ba81a681a2618261526121803210a395a9b386b384b381b3b953 box26376_5_gram29_run32_eq (box26376_5_gram29_run64_eq))

def box26376_5_gram29 : Tree 12 := .close 68 0x312032b921b9b29892a7a9b3ba83b95382a1ba61b261a2618261a6212180a297a3b598a5a395a9b39253804353b1ba81a681a2618261526121803210a395a9b386b384b381b3b9539853804363b18261b4312180a3b5b16586b385b365b384b385b163b153b1ba81a68185618261b43121b0b16565b381b38143804363b163b484b353b1b431b031
private theorem box26376_5_gram29_checked : box26376_5_gram29.checkToFrom row26376Orientation.signs (fun _ => false) box26376_5_gram28_left = true :=
  Tree.checkToFrom_close_eq box26376_5_gram29_run (by decide +kernel)

private def box26376_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_5_gram28_right.bind (run row26376Orientation.signs 32 0x321032b921a892a7a29782b6a16565b392b3b293a9b163b186a1b261a261a6212180321092a7a297b165a16565b392b382a1b261a2618261a62121803210a29792b382b391b3b953a9b163b153b1a681b261826121803210b16586b365b38143804363b1826121b063b484b382b391b380b3b95353b1b431b031))).map Grid.toRows)
private def box26376_5_gram30_run0 : Option (Grid 12) := box26376_5_gram30_run0Rows.map Grid.ofRows
private theorem box26376_5_gram30_run0_eq : (box26376_5_gram28_right.bind (run row26376Orientation.signs 32 0x321032b921a892a7a29782b6a16565b392b3b293a9b163b186a1b261a261a6212180321092a7a297b165a16565b392b382a1b261a2618261a62121803210a29792b382b391b3b953a9b163b153b1a681b261826121803210b16586b365b38143804363b1826121b063b484b382b391b380b3b95353b1b431b031)) = box26376_5_gram30_run0 := by decide +kernel

private def box26376_5_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_5_gram30_run0.bind (run row26376Orientation.signs 29 0x321032b921a892a7a29782b6a16565b392b3b293a9b163b186a1b261a261a6212180321092a7a297b165a16565b392b382a1b261a2618261a621))).map Grid.toRows)
private def box26376_5_gram30_run32 : Option (Grid 12) := box26376_5_gram30_run32Rows.map Grid.ofRows
private theorem box26376_5_gram30_run32_eq : (box26376_5_gram30_run0.bind (run row26376Orientation.signs 29 0x321032b921a892a7a29782b6a16565b392b3b293a9b163b186a1b261a261a6212180321092a7a297b165a16565b392b382a1b261a2618261a621)) = box26376_5_gram30_run32 := by decide +kernel

private theorem box26376_5_gram30_run : box26376_5_gram28_right.bind (run row26376Orientation.signs 61 0x321032b921a892a7a29782b6a16565b392b3b293a9b163b186a1b261a261a6212180321092a7a297b165a16565b392b382a1b261a2618261a62121803210a29792b382b391b3b953a9b163b153b1a681b261826121803210b16586b365b38143804363b1826121b063b484b382b391b380b3b95353b1b431b031) = box26376_5_gram30_run32 :=
  run_from_eq row26376Orientation.signs 32 29 0x321032b921a892a7a29782b6a16565b392b3b293a9b163b186a1b261a261a6212180321092a7a297b165a16565b392b382a1b261a2618261a62121803210a29792b382b391b3b953a9b163b153b1a681b261826121803210b16586b365b38143804363b1826121b063b484b382b391b380b3b95353b1b431b031 box26376_5_gram30_run0_eq (box26376_5_gram30_run32_eq)

def box26376_5_gram30 : Tree 12 := .close 61 0x321032b921a892a7a29782b6a16565b392b3b293a9b163b186a1b261a261a6212180321092a7a297b165a16565b392b382a1b261a2618261a62121803210a29792b382b391b3b953a9b163b153b1a681b261826121803210b16586b365b38143804363b1826121b063b484b382b391b380b3b95353b1b431b031
private theorem box26376_5_gram30_checked : box26376_5_gram30.checkToFrom row26376Orientation.signs (fun _ => false) box26376_5_gram28_right = true :=
  Tree.checkToFrom_close_eq box26376_5_gram30_run (by decide +kernel)

def box26376_5_gram28 : Tree 12 := .split 0 0x0 3 11 (-29549083503321) box26376_5_gram29 box26376_5_gram30
private theorem box26376_5_gram28_checked : box26376_5_gram28.checkToFrom row26376Orientation.signs (fun _ => false) box26376_5_gram22_right = true :=
  Tree.checkToFrom_split_eq box26376_5_gram28_run box26376_5_gram28_left_eq box26376_5_gram28_right_eq box26376_5_gram29_checked box26376_5_gram30_checked

def box26376_5_gram22 : Tree 12 := .split 14 0xb16565b1b16565b1b16565b1a6b882b691b561b5b16586b1ba81b261 3 11 (-40114612768956) box26376_5_gram23 box26376_5_gram28
private theorem box26376_5_gram22_checked : box26376_5_gram22.checkToFrom row26376Orientation.signs (fun _ => false) box26376_5_gram12_right = true :=
  Tree.checkToFrom_split_eq box26376_5_gram22_run box26376_5_gram22_left_eq box26376_5_gram22_right_eq box26376_5_gram23_checked box26376_5_gram28_checked

def box26376_5_gram12 : Tree 12 := .split 0 0x0 1 11 (111471085369405) box26376_5_gram13 box26376_5_gram22
private theorem box26376_5_gram12_checked : box26376_5_gram12.checkToFrom row26376Orientation.signs (fun _ => false) box26376_5_gram8_right = true :=
  Tree.checkToFrom_split_eq box26376_5_gram12_run box26376_5_gram12_left_eq box26376_5_gram12_right_eq box26376_5_gram13_checked box26376_5_gram22_checked

def box26376_5_gram8 : Tree 12 := .split 2 0xba81b041 3 11 (-61245671300226) box26376_5_gram9 box26376_5_gram12
private theorem box26376_5_gram8_checked : box26376_5_gram8.checkToFrom row26376Orientation.signs (fun _ => false) box26376_5_gram6_right = true :=
  Tree.checkToFrom_split_eq box26376_5_gram8_run box26376_5_gram8_left_eq box26376_5_gram8_right_eq box26376_5_gram9_checked box26376_5_gram12_checked

def box26376_5_gram6 : Tree 12 := .split 0 0x0 1 11 (83461729086466) box26376_5_gram7 box26376_5_gram8
private theorem box26376_5_gram6_checked : box26376_5_gram6.checkToFrom row26376Orientation.signs (fun _ => false) box26376_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box26376_5_gram6_run box26376_5_gram6_left_eq box26376_5_gram6_right_eq box26376_5_gram7_checked box26376_5_gram8_checked

def box26376_5_gram0 : Tree 12 := .split 4 0x321021609043a651 3 11 (-103507788362766) box26376_5_gram1 box26376_5_gram6
private theorem box26376_5_gram0_checked : box26376_5_gram0.checkToFrom row26376Orientation.signs (fun _ => false) box26376_5_start = true :=
  Tree.checkToFrom_split_eq box26376_5_gram0_run box26376_5_gram0_left_eq box26376_5_gram0_right_eq box26376_5_gram1_checked box26376_5_gram6_checked

def box26376_5 : CoherenceTree 12 := .box box26376_5_gram0

theorem box26376_5_checked : box26376_5.withAngles row26376Pattern row26376Orientation.signs row26376Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26376Pattern) (s := row26376Orientation.signs) (cuts := row26376Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box26376_5_gram0)
    box26376_5_start_eq box26376_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
