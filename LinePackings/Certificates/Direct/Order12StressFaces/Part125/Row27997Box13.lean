module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27997Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27997Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27997 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27997_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27997Pattern row27997Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box27997_13_start : Option (Grid 12) := box27997_13_startRows.map Grid.ofRows
private theorem box27997_13_start_eq : (some (angleStart row27997Pattern row27997Cuts (208590549928640, 208959985835573))) = box27997_13_start := by decide +kernel

private def box27997_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_13_start.bind (run row27997Orientation.signs 8 0x71407032327063409764a27360317640))).map Grid.toRows)
private def box27997_13_gram0_run0 : Option (Grid 12) := box27997_13_gram0_run0Rows.map Grid.ofRows
private theorem box27997_13_gram0_run0_eq : (box27997_13_start.bind (run row27997Orientation.signs 8 0x71407032327063409764a27360317640)) = box27997_13_gram0_run0 := by decide +kernel

private theorem box27997_13_gram0_run : box27997_13_start.bind (run row27997Orientation.signs 8 0x71407032327063409764a27360317640) = box27997_13_gram0_run0 :=
  box27997_13_gram0_run0_eq

private def box27997_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_13_gram0_run0 0 0 3 11 (-118321138968951) false).map Grid.toRows)
private def box27997_13_gram0_left : Option (Grid 12) := box27997_13_gram0_leftRows.map Grid.ofRows
private theorem box27997_13_gram0_left_eq : splitChild? row27997Orientation.signs box27997_13_gram0_run0 0 0 3 11 (-118321138968951) false = box27997_13_gram0_left := by decide +kernel

private def box27997_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_13_gram0_run0 0 0 3 11 (-118321138968951) true).map Grid.toRows)
private def box27997_13_gram0_right : Option (Grid 12) := box27997_13_gram0_rightRows.map Grid.ofRows
private theorem box27997_13_gram0_right_eq : splitChild? row27997Orientation.signs box27997_13_gram0_run0 0 0 3 11 (-118321138968951) true = box27997_13_gram0_right := by decide +kernel

private def box27997_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_13_gram0_left.bind (run row27997Orientation.signs 4 0x87a3a3b8b493ba53))).map Grid.toRows)
private def box27997_13_gram1_run0 : Option (Grid 12) := box27997_13_gram1_run0Rows.map Grid.ofRows
private theorem box27997_13_gram1_run0_eq : (box27997_13_gram0_left.bind (run row27997Orientation.signs 4 0x87a3a3b8b493ba53)) = box27997_13_gram1_run0 := by decide +kernel

private theorem box27997_13_gram1_run : box27997_13_gram0_left.bind (run row27997Orientation.signs 4 0x87a3a3b8b493ba53) = box27997_13_gram1_run0 :=
  box27997_13_gram1_run0_eq

private def box27997_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_13_gram1_run0 0 0 1 11 (78737998230136) false).map Grid.toRows)
private def box27997_13_gram1_left : Option (Grid 12) := box27997_13_gram1_leftRows.map Grid.ofRows
private theorem box27997_13_gram1_left_eq : splitChild? row27997Orientation.signs box27997_13_gram1_run0 0 0 1 11 (78737998230136) false = box27997_13_gram1_left := by decide +kernel

private def box27997_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_13_gram1_run0 0 0 1 11 (78737998230136) true).map Grid.toRows)
private def box27997_13_gram1_right : Option (Grid 12) := box27997_13_gram1_rightRows.map Grid.ofRows
private theorem box27997_13_gram1_right_eq : splitChild? row27997Orientation.signs box27997_13_gram1_run0 0 0 1 11 (78737998230136) true = box27997_13_gram1_right := by decide +kernel

private def box27997_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_13_gram1_left.bind (run row27997Orientation.signs 21 0xb496b47676b4b674b7647691b48197b0b4909410b7a8b784b0848793849397839183908398b1b691b091))).map Grid.toRows)
private def box27997_13_gram2_run0 : Option (Grid 12) := box27997_13_gram2_run0Rows.map Grid.ofRows
private theorem box27997_13_gram2_run0_eq : (box27997_13_gram1_left.bind (run row27997Orientation.signs 21 0xb496b47676b4b674b7647691b48197b0b4909410b7a8b784b0848793849397839183908398b1b691b091)) = box27997_13_gram2_run0 := by decide +kernel

private theorem box27997_13_gram2_run : box27997_13_gram1_left.bind (run row27997Orientation.signs 21 0xb496b47676b4b674b7647691b48197b0b4909410b7a8b784b0848793849397839183908398b1b691b091) = box27997_13_gram2_run0 :=
  box27997_13_gram2_run0_eq

def box27997_13_gram2 : Tree 12 := .close 21 0xb496b47676b4b674b7647691b48197b0b4909410b7a8b784b0848793849397839183908398b1b691b091
private theorem box27997_13_gram2_checked : box27997_13_gram2.checkToFrom row27997Orientation.signs (fun _ => false) box27997_13_gram1_left = true :=
  Tree.checkToFrom_close_eq box27997_13_gram2_run (by decide +kernel)

private theorem box27997_13_gram3_run : box27997_13_gram1_right.bind (run row27997Orientation.signs 0 0x0) = box27997_13_gram1_right :=
  run_from_zero row27997Orientation.signs 0 box27997_13_gram1_right

private def box27997_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_13_gram1_right 0 0 3 11 (-148946893823443) false).map Grid.toRows)
private def box27997_13_gram3_left : Option (Grid 12) := box27997_13_gram3_leftRows.map Grid.ofRows
private theorem box27997_13_gram3_left_eq : splitChild? row27997Orientation.signs box27997_13_gram1_right 0 0 3 11 (-148946893823443) false = box27997_13_gram3_left := by decide +kernel

private def box27997_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_13_gram1_right 0 0 3 11 (-148946893823443) true).map Grid.toRows)
private def box27997_13_gram3_right : Option (Grid 12) := box27997_13_gram3_rightRows.map Grid.ofRows
private theorem box27997_13_gram3_right_eq : splitChild? row27997Orientation.signs box27997_13_gram1_right 0 0 3 11 (-148946893823443) true = box27997_13_gram3_right := by decide +kernel

private def box27997_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_13_gram3_left.bind (run row27997Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27997_13_gram4_run0 : Option (Grid 12) := box27997_13_gram4_run0Rows.map Grid.ofRows
private theorem box27997_13_gram4_run0_eq : (box27997_13_gram3_left.bind (run row27997Orientation.signs 1 0xb031)) = box27997_13_gram4_run0 := by decide +kernel

private theorem box27997_13_gram4_run : box27997_13_gram3_left.bind (run row27997Orientation.signs 1 0xb031) = box27997_13_gram4_run0 :=
  box27997_13_gram4_run0_eq

def box27997_13_gram4 : Tree 12 := .close 1 0xb031
private theorem box27997_13_gram4_checked : box27997_13_gram4.checkToFrom row27997Orientation.signs (fun _ => false) box27997_13_gram3_left = true :=
  Tree.checkToFrom_close_eq box27997_13_gram4_run (by decide +kernel)

private def box27997_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_13_gram3_right.bind (run row27997Orientation.signs 16 0xb3979764b7939483769197b09430b7a8b784879397839083b04398b3b493b083))).map Grid.toRows)
private def box27997_13_gram5_run0 : Option (Grid 12) := box27997_13_gram5_run0Rows.map Grid.ofRows
private theorem box27997_13_gram5_run0_eq : (box27997_13_gram3_right.bind (run row27997Orientation.signs 16 0xb3979764b7939483769197b09430b7a8b784879397839083b04398b3b493b083)) = box27997_13_gram5_run0 := by decide +kernel

private theorem box27997_13_gram5_run : box27997_13_gram3_right.bind (run row27997Orientation.signs 16 0xb3979764b7939483769197b09430b7a8b784879397839083b04398b3b493b083) = box27997_13_gram5_run0 :=
  box27997_13_gram5_run0_eq

def box27997_13_gram5 : Tree 12 := .close 16 0xb3979764b7939483769197b09430b7a8b784879397839083b04398b3b493b083
private theorem box27997_13_gram5_checked : box27997_13_gram5.checkToFrom row27997Orientation.signs (fun _ => false) box27997_13_gram3_right = true :=
  Tree.checkToFrom_close_eq box27997_13_gram5_run (by decide +kernel)

def box27997_13_gram3 : Tree 12 := .split 0 0x0 3 11 (-148946893823443) box27997_13_gram4 box27997_13_gram5
private theorem box27997_13_gram3_checked : box27997_13_gram3.checkToFrom row27997Orientation.signs (fun _ => false) box27997_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box27997_13_gram3_run box27997_13_gram3_left_eq box27997_13_gram3_right_eq box27997_13_gram4_checked box27997_13_gram5_checked

def box27997_13_gram1 : Tree 12 := .split 4 0x87a3a3b8b493ba53 1 11 (78737998230136) box27997_13_gram2 box27997_13_gram3
private theorem box27997_13_gram1_checked : box27997_13_gram1.checkToFrom row27997Orientation.signs (fun _ => false) box27997_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box27997_13_gram1_run box27997_13_gram1_left_eq box27997_13_gram1_right_eq box27997_13_gram2_checked box27997_13_gram3_checked

private def box27997_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_13_gram0_right.bind (run row27997Orientation.signs 1 0xb493))).map Grid.toRows)
private def box27997_13_gram6_run0 : Option (Grid 12) := box27997_13_gram6_run0Rows.map Grid.ofRows
private theorem box27997_13_gram6_run0_eq : (box27997_13_gram0_right.bind (run row27997Orientation.signs 1 0xb493)) = box27997_13_gram6_run0 := by decide +kernel

private theorem box27997_13_gram6_run : box27997_13_gram0_right.bind (run row27997Orientation.signs 1 0xb493) = box27997_13_gram6_run0 :=
  box27997_13_gram6_run0_eq

private def box27997_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_13_gram6_run0 0 0 1 11 (85816210832091) false).map Grid.toRows)
private def box27997_13_gram6_left : Option (Grid 12) := box27997_13_gram6_leftRows.map Grid.ofRows
private theorem box27997_13_gram6_left_eq : splitChild? row27997Orientation.signs box27997_13_gram6_run0 0 0 1 11 (85816210832091) false = box27997_13_gram6_left := by decide +kernel

private def box27997_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_13_gram6_run0 0 0 1 11 (85816210832091) true).map Grid.toRows)
private def box27997_13_gram6_right : Option (Grid 12) := box27997_13_gram6_rightRows.map Grid.ofRows
private theorem box27997_13_gram6_right_eq : splitChild? row27997Orientation.signs box27997_13_gram6_run0 0 0 1 11 (85816210832091) true = box27997_13_gram6_right := by decide +kernel

private def box27997_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_13_gram6_left.bind (run row27997Orientation.signs 32 0x70a8a09780b470b497648793b043706297b094b0b470b7a873a876b470b460b487937062b691b48197b0a9b8b7a873a876b460b498b387938193a083ba5397b076b0b790b490b190b340a3b8b7a8976498b38793ba537062b691b09160917640b340b13060b4b78497649143b0438043b481b4909430879384938193b09397839183908398b1b691b091))).map Grid.toRows)
private def box27997_13_gram7_run0 : Option (Grid 12) := box27997_13_gram7_run0Rows.map Grid.ofRows
private theorem box27997_13_gram7_run0_eq : (box27997_13_gram6_left.bind (run row27997Orientation.signs 32 0x70a8a09780b470b497648793b043706297b094b0b470b7a873a876b470b460b487937062b691b48197b0a9b8b7a873a876b460b498b387938193a083ba5397b076b0b790b490b190b340a3b8b7a8976498b38793ba537062b691b09160917640b340b13060b4b78497649143b0438043b481b4909430879384938193b09397839183908398b1b691b091)) = box27997_13_gram7_run0 := by decide +kernel

private def box27997_13_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_13_gram7_run0.bind (run row27997Orientation.signs 32 0x70a8a09780b470b497648793b043706297b094b0b470b7a873a876b470b460b487937062b691b48197b0a9b8b7a873a876b460b498b387938193a083ba5397b076b0b790b490b190b340))).map Grid.toRows)
private def box27997_13_gram7_run32 : Option (Grid 12) := box27997_13_gram7_run32Rows.map Grid.ofRows
private theorem box27997_13_gram7_run32_eq : (box27997_13_gram7_run0.bind (run row27997Orientation.signs 32 0x70a8a09780b470b497648793b043706297b094b0b470b7a873a876b470b460b487937062b691b48197b0a9b8b7a873a876b460b498b387938193a083ba5397b076b0b790b490b190b340)) = box27997_13_gram7_run32 := by decide +kernel

private def box27997_13_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_13_gram7_run32.bind (run row27997Orientation.signs 5 0x70a8a09780b470b49764))).map Grid.toRows)
private def box27997_13_gram7_run64 : Option (Grid 12) := box27997_13_gram7_run64Rows.map Grid.ofRows
private theorem box27997_13_gram7_run64_eq : (box27997_13_gram7_run32.bind (run row27997Orientation.signs 5 0x70a8a09780b470b49764)) = box27997_13_gram7_run64 := by decide +kernel

private theorem box27997_13_gram7_run : box27997_13_gram6_left.bind (run row27997Orientation.signs 69 0x70a8a09780b470b497648793b043706297b094b0b470b7a873a876b470b460b487937062b691b48197b0a9b8b7a873a876b460b498b387938193a083ba5397b076b0b790b490b190b340a3b8b7a8976498b38793ba537062b691b09160917640b340b13060b4b78497649143b0438043b481b4909430879384938193b09397839183908398b1b691b091) = box27997_13_gram7_run64 :=
  run_from_eq row27997Orientation.signs 32 37 0x70a8a09780b470b497648793b043706297b094b0b470b7a873a876b470b460b487937062b691b48197b0a9b8b7a873a876b460b498b387938193a083ba5397b076b0b790b490b190b340a3b8b7a8976498b38793ba537062b691b09160917640b340b13060b4b78497649143b0438043b481b4909430879384938193b09397839183908398b1b691b091 box27997_13_gram7_run0_eq (run_from_eq row27997Orientation.signs 32 5 0x70a8a09780b470b497648793b043706297b094b0b470b7a873a876b470b460b487937062b691b48197b0a9b8b7a873a876b460b498b387938193a083ba5397b076b0b790b490b190b340 box27997_13_gram7_run32_eq (box27997_13_gram7_run64_eq))

def box27997_13_gram7 : Tree 12 := .close 69 0x70a8a09780b470b497648793b043706297b094b0b470b7a873a876b470b460b487937062b691b48197b0a9b8b7a873a876b460b498b387938193a083ba5397b076b0b790b490b190b340a3b8b7a8976498b38793ba537062b691b09160917640b340b13060b4b78497649143b0438043b481b4909430879384938193b09397839183908398b1b691b091
private theorem box27997_13_gram7_checked : box27997_13_gram7.checkToFrom row27997Orientation.signs (fun _ => false) box27997_13_gram6_left = true :=
  Tree.checkToFrom_close_eq box27997_13_gram7_run (by decide +kernel)

private def box27997_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_13_gram6_right.bind (run row27997Orientation.signs 2 0xa1b5ba81))).map Grid.toRows)
private def box27997_13_gram8_run0 : Option (Grid 12) := box27997_13_gram8_run0Rows.map Grid.ofRows
private theorem box27997_13_gram8_run0_eq : (box27997_13_gram6_right.bind (run row27997Orientation.signs 2 0xa1b5ba81)) = box27997_13_gram8_run0 := by decide +kernel

private theorem box27997_13_gram8_run : box27997_13_gram6_right.bind (run row27997Orientation.signs 2 0xa1b5ba81) = box27997_13_gram8_run0 :=
  box27997_13_gram8_run0_eq

private def box27997_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_13_gram8_run0 0 0 3 11 (-73001715535640) false).map Grid.toRows)
private def box27997_13_gram8_left : Option (Grid 12) := box27997_13_gram8_leftRows.map Grid.ofRows
private theorem box27997_13_gram8_left_eq : splitChild? row27997Orientation.signs box27997_13_gram8_run0 0 0 3 11 (-73001715535640) false = box27997_13_gram8_left := by decide +kernel

private def box27997_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_13_gram8_run0 0 0 3 11 (-73001715535640) true).map Grid.toRows)
private def box27997_13_gram8_right : Option (Grid 12) := box27997_13_gram8_rightRows.map Grid.ofRows
private theorem box27997_13_gram8_right_eq : splitChild? row27997Orientation.signs box27997_13_gram8_run0 0 0 3 11 (-73001715535640) true = box27997_13_gram8_right := by decide +kernel

private theorem box27997_13_gram9_run : box27997_13_gram8_left.bind (run row27997Orientation.signs 0 0x0) = box27997_13_gram8_left :=
  run_from_zero row27997Orientation.signs 0 box27997_13_gram8_left

private def box27997_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_13_gram8_left 0 0 1 11 (110765735329454) false).map Grid.toRows)
private def box27997_13_gram9_left : Option (Grid 12) := box27997_13_gram9_leftRows.map Grid.ofRows
private theorem box27997_13_gram9_left_eq : splitChild? row27997Orientation.signs box27997_13_gram8_left 0 0 1 11 (110765735329454) false = box27997_13_gram9_left := by decide +kernel

private def box27997_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_13_gram8_left 0 0 1 11 (110765735329454) true).map Grid.toRows)
private def box27997_13_gram9_right : Option (Grid 12) := box27997_13_gram9_rightRows.map Grid.ofRows
private theorem box27997_13_gram9_right_eq : splitChild? row27997Orientation.signs box27997_13_gram8_left 0 0 1 11 (110765735329454) true = box27997_13_gram9_right := by decide +kernel

private def box27997_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_13_gram9_left.bind (run row27997Orientation.signs 7 0xa6b1a65165b1659195b1b691b091))).map Grid.toRows)
private def box27997_13_gram10_run0 : Option (Grid 12) := box27997_13_gram10_run0Rows.map Grid.ofRows
private theorem box27997_13_gram10_run0_eq : (box27997_13_gram9_left.bind (run row27997Orientation.signs 7 0xa6b1a65165b1659195b1b691b091)) = box27997_13_gram10_run0 := by decide +kernel

private theorem box27997_13_gram10_run : box27997_13_gram9_left.bind (run row27997Orientation.signs 7 0xa6b1a65165b1659195b1b691b091) = box27997_13_gram10_run0 :=
  box27997_13_gram10_run0_eq

private def box27997_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_13_gram10_run0 0 0 3 11 (-95661427252296) false).map Grid.toRows)
private def box27997_13_gram10_left : Option (Grid 12) := box27997_13_gram10_leftRows.map Grid.ofRows
private theorem box27997_13_gram10_left_eq : splitChild? row27997Orientation.signs box27997_13_gram10_run0 0 0 3 11 (-95661427252296) false = box27997_13_gram10_left := by decide +kernel

private def box27997_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_13_gram10_run0 0 0 3 11 (-95661427252296) true).map Grid.toRows)
private def box27997_13_gram10_right : Option (Grid 12) := box27997_13_gram10_rightRows.map Grid.ofRows
private theorem box27997_13_gram10_right_eq : splitChild? row27997Orientation.signs box27997_13_gram10_run0 0 0 3 11 (-95661427252296) true = box27997_13_gram10_right := by decide +kernel

private def box27997_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_13_gram10_left.bind (run row27997Orientation.signs 12 0x87939783943087a384939083b043a3b898b3b493b083ba53))).map Grid.toRows)
private def box27997_13_gram11_run0 : Option (Grid 12) := box27997_13_gram11_run0Rows.map Grid.ofRows
private theorem box27997_13_gram11_run0_eq : (box27997_13_gram10_left.bind (run row27997Orientation.signs 12 0x87939783943087a384939083b043a3b898b3b493b083ba53)) = box27997_13_gram11_run0 := by decide +kernel

private theorem box27997_13_gram11_run : box27997_13_gram10_left.bind (run row27997Orientation.signs 12 0x87939783943087a384939083b043a3b898b3b493b083ba53) = box27997_13_gram11_run0 :=
  box27997_13_gram11_run0_eq

private def box27997_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_13_gram11_run0 0 0 1 11 (98290973080772) false).map Grid.toRows)
private def box27997_13_gram11_left : Option (Grid 12) := box27997_13_gram11_leftRows.map Grid.ofRows
private theorem box27997_13_gram11_left_eq : splitChild? row27997Orientation.signs box27997_13_gram11_run0 0 0 1 11 (98290973080772) false = box27997_13_gram11_left := by decide +kernel

private def box27997_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_13_gram11_run0 0 0 1 11 (98290973080772) true).map Grid.toRows)
private def box27997_13_gram11_right : Option (Grid 12) := box27997_13_gram11_rightRows.map Grid.ofRows
private theorem box27997_13_gram11_right_eq : splitChild? row27997Orientation.signs box27997_13_gram11_run0 0 0 1 11 (98290973080772) true = box27997_13_gram11_right := by decide +kernel

private def box27997_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_13_gram11_left.bind (run row27997Orientation.signs 32 0x7653b7a575a887939783a9617590a674976487a37653a6917590a9b8a4b8a3b875a8a1b565749764ba53765385415341504185b154b185417590541063b963b494b395b165b150b1b691b091b481))).map Grid.toRows)
private def box27997_13_gram12_run0 : Option (Grid 12) := box27997_13_gram12_run0Rows.map Grid.ofRows
private theorem box27997_13_gram12_run0_eq : (box27997_13_gram11_left.bind (run row27997Orientation.signs 32 0x7653b7a575a887939783a9617590a674976487a37653a6917590a9b8a4b8a3b875a8a1b565749764ba53765385415341504185b154b185417590541063b963b494b395b165b150b1b691b091b481)) = box27997_13_gram12_run0 := by decide +kernel

private def box27997_13_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_13_gram12_run0.bind (run row27997Orientation.signs 7 0x7653b7a575a887939783a9617590))).map Grid.toRows)
private def box27997_13_gram12_run32 : Option (Grid 12) := box27997_13_gram12_run32Rows.map Grid.ofRows
private theorem box27997_13_gram12_run32_eq : (box27997_13_gram12_run0.bind (run row27997Orientation.signs 7 0x7653b7a575a887939783a9617590)) = box27997_13_gram12_run32 := by decide +kernel

private theorem box27997_13_gram12_run : box27997_13_gram11_left.bind (run row27997Orientation.signs 39 0x7653b7a575a887939783a9617590a674976487a37653a6917590a9b8a4b8a3b875a8a1b565749764ba53765385415341504185b154b185417590541063b963b494b395b165b150b1b691b091b481) = box27997_13_gram12_run32 :=
  run_from_eq row27997Orientation.signs 32 7 0x7653b7a575a887939783a9617590a674976487a37653a6917590a9b8a4b8a3b875a8a1b565749764ba53765385415341504185b154b185417590541063b963b494b395b165b150b1b691b091b481 box27997_13_gram12_run0_eq (box27997_13_gram12_run32_eq)

private def box27997_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_13_gram12_run32 0 0 3 11 (-106991283110624) false).map Grid.toRows)
private def box27997_13_gram12_left : Option (Grid 12) := box27997_13_gram12_leftRows.map Grid.ofRows
private theorem box27997_13_gram12_left_eq : splitChild? row27997Orientation.signs box27997_13_gram12_run32 0 0 3 11 (-106991283110624) false = box27997_13_gram12_left := by decide +kernel

private def box27997_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_13_gram12_run32 0 0 3 11 (-106991283110624) true).map Grid.toRows)
private def box27997_13_gram12_right : Option (Grid 12) := box27997_13_gram12_rightRows.map Grid.ofRows
private theorem box27997_13_gram12_right_eq : splitChild? row27997Orientation.signs box27997_13_gram12_run32 0 0 3 11 (-106991283110624) true = box27997_13_gram12_right := by decide +kernel

private def box27997_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_13_gram12_left.bind (run row27997Orientation.signs 18 0x716561846574715475a3849354b18691754171a9a9b8a3b8a1b5976498b394b3b493ba53))).map Grid.toRows)
private def box27997_13_gram13_run0 : Option (Grid 12) := box27997_13_gram13_run0Rows.map Grid.ofRows
private theorem box27997_13_gram13_run0_eq : (box27997_13_gram12_left.bind (run row27997Orientation.signs 18 0x716561846574715475a3849354b18691754171a9a9b8a3b8a1b5976498b394b3b493ba53)) = box27997_13_gram13_run0 := by decide +kernel

private theorem box27997_13_gram13_run : box27997_13_gram12_left.bind (run row27997Orientation.signs 18 0x716561846574715475a3849354b18691754171a9a9b8a3b8a1b5976498b394b3b493ba53) = box27997_13_gram13_run0 :=
  box27997_13_gram13_run0_eq

def box27997_13_gram13 : Tree 12 := .close 18 0x716561846574715475a3849354b18691754171a9a9b8a3b8a1b5976498b394b3b493ba53
private theorem box27997_13_gram13_checked : box27997_13_gram13.checkToFrom row27997Orientation.signs (fun _ => false) box27997_13_gram12_left = true :=
  Tree.checkToFrom_close_eq box27997_13_gram13_run (by decide +kernel)

private def box27997_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_13_gram12_right.bind (run row27997Orientation.signs 22 0xb793b7539753534173b975a9b7a875a897a587a575b3b793879354b197b0a9b8b784976498b394b3b493b083))).map Grid.toRows)
private def box27997_13_gram14_run0 : Option (Grid 12) := box27997_13_gram14_run0Rows.map Grid.ofRows
private theorem box27997_13_gram14_run0_eq : (box27997_13_gram12_right.bind (run row27997Orientation.signs 22 0xb793b7539753534173b975a9b7a875a897a587a575b3b793879354b197b0a9b8b784976498b394b3b493b083)) = box27997_13_gram14_run0 := by decide +kernel

private theorem box27997_13_gram14_run : box27997_13_gram12_right.bind (run row27997Orientation.signs 22 0xb793b7539753534173b975a9b7a875a897a587a575b3b793879354b197b0a9b8b784976498b394b3b493b083) = box27997_13_gram14_run0 :=
  box27997_13_gram14_run0_eq

def box27997_13_gram14 : Tree 12 := .close 22 0xb793b7539753534173b975a9b7a875a897a587a575b3b793879354b197b0a9b8b784976498b394b3b493b083
private theorem box27997_13_gram14_checked : box27997_13_gram14.checkToFrom row27997Orientation.signs (fun _ => false) box27997_13_gram12_right = true :=
  Tree.checkToFrom_close_eq box27997_13_gram14_run (by decide +kernel)

def box27997_13_gram12 : Tree 12 := .split 39 0x7653b7a575a887939783a9617590a674976487a37653a6917590a9b8a4b8a3b875a8a1b565749764ba53765385415341504185b154b185417590541063b963b494b395b165b150b1b691b091b481 3 11 (-106991283110624) box27997_13_gram13 box27997_13_gram14
private theorem box27997_13_gram12_checked : box27997_13_gram12.checkToFrom row27997Orientation.signs (fun _ => false) box27997_13_gram11_left = true :=
  Tree.checkToFrom_split_eq box27997_13_gram12_run box27997_13_gram12_left_eq box27997_13_gram12_right_eq box27997_13_gram13_checked box27997_13_gram14_checked

private def box27997_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_13_gram11_right.bind (run row27997Orientation.signs 32 0x754175a9a9b875a871a885a77196a1b597a587a38793ba739753a981ba61a9617590a3b875a8a1b56184a6749764b7938793a49386a17691ba61a96197a56184a674976486a15091a481a961854176b07590a4b8b7a860b4a674976487a38493765395b185b165b154b1b691a691869165916391b09160915091a481b4518541943175905410a9b8a3b8a1b591b595b150b1ba81b781b051))).map Grid.toRows)
private def box27997_13_gram15_run0 : Option (Grid 12) := box27997_13_gram15_run0Rows.map Grid.ofRows
private theorem box27997_13_gram15_run0_eq : (box27997_13_gram11_right.bind (run row27997Orientation.signs 32 0x754175a9a9b875a871a885a77196a1b597a587a38793ba739753a981ba61a9617590a3b875a8a1b56184a6749764b7938793a49386a17691ba61a96197a56184a674976486a15091a481a961854176b07590a4b8b7a860b4a674976487a38493765395b185b165b154b1b691a691869165916391b09160915091a481b4518541943175905410a9b8a3b8a1b591b595b150b1ba81b781b051)) = box27997_13_gram15_run0 := by decide +kernel

private def box27997_13_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_13_gram15_run0.bind (run row27997Orientation.signs 32 0x754175a9a9b875a871a885a77196a1b597a587a38793ba739753a981ba61a9617590a3b875a8a1b56184a6749764b7938793a49386a17691ba61a96197a56184a674976486a15091a481a961854176b07590a4b8b7a860b4))).map Grid.toRows)
private def box27997_13_gram15_run32 : Option (Grid 12) := box27997_13_gram15_run32Rows.map Grid.ofRows
private theorem box27997_13_gram15_run32_eq : (box27997_13_gram15_run0.bind (run row27997Orientation.signs 32 0x754175a9a9b875a871a885a77196a1b597a587a38793ba739753a981ba61a9617590a3b875a8a1b56184a6749764b7938793a49386a17691ba61a96197a56184a674976486a15091a481a961854176b07590a4b8b7a860b4)) = box27997_13_gram15_run32 := by decide +kernel

private def box27997_13_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_13_gram15_run32.bind (run row27997Orientation.signs 12 0x754175a9a9b875a871a885a77196a1b597a587a38793ba73))).map Grid.toRows)
private def box27997_13_gram15_run64 : Option (Grid 12) := box27997_13_gram15_run64Rows.map Grid.ofRows
private theorem box27997_13_gram15_run64_eq : (box27997_13_gram15_run32.bind (run row27997Orientation.signs 12 0x754175a9a9b875a871a885a77196a1b597a587a38793ba73)) = box27997_13_gram15_run64 := by decide +kernel

private theorem box27997_13_gram15_run : box27997_13_gram11_right.bind (run row27997Orientation.signs 76 0x754175a9a9b875a871a885a77196a1b597a587a38793ba739753a981ba61a9617590a3b875a8a1b56184a6749764b7938793a49386a17691ba61a96197a56184a674976486a15091a481a961854176b07590a4b8b7a860b4a674976487a38493765395b185b165b154b1b691a691869165916391b09160915091a481b4518541943175905410a9b8a3b8a1b591b595b150b1ba81b781b051) = box27997_13_gram15_run64 :=
  run_from_eq row27997Orientation.signs 32 44 0x754175a9a9b875a871a885a77196a1b597a587a38793ba739753a981ba61a9617590a3b875a8a1b56184a6749764b7938793a49386a17691ba61a96197a56184a674976486a15091a481a961854176b07590a4b8b7a860b4a674976487a38493765395b185b165b154b1b691a691869165916391b09160915091a481b4518541943175905410a9b8a3b8a1b591b595b150b1ba81b781b051 box27997_13_gram15_run0_eq (run_from_eq row27997Orientation.signs 32 12 0x754175a9a9b875a871a885a77196a1b597a587a38793ba739753a981ba61a9617590a3b875a8a1b56184a6749764b7938793a49386a17691ba61a96197a56184a674976486a15091a481a961854176b07590a4b8b7a860b4 box27997_13_gram15_run32_eq (box27997_13_gram15_run64_eq))

def box27997_13_gram15 : Tree 12 := .close 76 0x754175a9a9b875a871a885a77196a1b597a587a38793ba739753a981ba61a9617590a3b875a8a1b56184a6749764b7938793a49386a17691ba61a96197a56184a674976486a15091a481a961854176b07590a4b8b7a860b4a674976487a38493765395b185b165b154b1b691a691869165916391b09160915091a481b4518541943175905410a9b8a3b8a1b591b595b150b1ba81b781b051
private theorem box27997_13_gram15_checked : box27997_13_gram15.checkToFrom row27997Orientation.signs (fun _ => false) box27997_13_gram11_right = true :=
  Tree.checkToFrom_close_eq box27997_13_gram15_run (by decide +kernel)

def box27997_13_gram11 : Tree 12 := .split 12 0x87939783943087a384939083b043a3b898b3b493b083ba53 1 11 (98290973080772) box27997_13_gram12 box27997_13_gram15
private theorem box27997_13_gram11_checked : box27997_13_gram11.checkToFrom row27997Orientation.signs (fun _ => false) box27997_13_gram10_left = true :=
  Tree.checkToFrom_split_eq box27997_13_gram11_run box27997_13_gram11_left_eq box27997_13_gram11_right_eq box27997_13_gram12_checked box27997_13_gram15_checked

private def box27997_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_13_gram10_right.bind (run row27997Orientation.signs 5 0x6184869198b3b493b083))).map Grid.toRows)
private def box27997_13_gram16_run0 : Option (Grid 12) := box27997_13_gram16_run0Rows.map Grid.ofRows
private theorem box27997_13_gram16_run0_eq : (box27997_13_gram10_right.bind (run row27997Orientation.signs 5 0x6184869198b3b493b083)) = box27997_13_gram16_run0 := by decide +kernel

private theorem box27997_13_gram16_run : box27997_13_gram10_right.bind (run row27997Orientation.signs 5 0x6184869198b3b493b083) = box27997_13_gram16_run0 :=
  box27997_13_gram16_run0_eq

private def box27997_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_13_gram16_run0 0 0 1 11 (98290973080772) false).map Grid.toRows)
private def box27997_13_gram16_left : Option (Grid 12) := box27997_13_gram16_leftRows.map Grid.ofRows
private theorem box27997_13_gram16_left_eq : splitChild? row27997Orientation.signs box27997_13_gram16_run0 0 0 1 11 (98290973080772) false = box27997_13_gram16_left := by decide +kernel

private def box27997_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_13_gram16_run0 0 0 1 11 (98290973080772) true).map Grid.toRows)
private def box27997_13_gram16_right : Option (Grid 12) := box27997_13_gram16_rightRows.map Grid.ofRows
private theorem box27997_13_gram16_right_eq : splitChild? row27997Orientation.signs box27997_13_gram16_run0 0 0 1 11 (98290973080772) true = box27997_13_gram16_right := by decide +kernel

private def box27997_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_13_gram16_left.bind (run row27997Orientation.signs 4 0xb031b05350b1b091))).map Grid.toRows)
private def box27997_13_gram17_run0 : Option (Grid 12) := box27997_13_gram17_run0Rows.map Grid.ofRows
private theorem box27997_13_gram17_run0_eq : (box27997_13_gram16_left.bind (run row27997Orientation.signs 4 0xb031b05350b1b091)) = box27997_13_gram17_run0 := by decide +kernel

private theorem box27997_13_gram17_run : box27997_13_gram16_left.bind (run row27997Orientation.signs 4 0xb031b05350b1b091) = box27997_13_gram17_run0 :=
  box27997_13_gram17_run0_eq

def box27997_13_gram17 : Tree 12 := .close 4 0xb031b05350b1b091
private theorem box27997_13_gram17_checked : box27997_13_gram17.checkToFrom row27997Orientation.signs (fun _ => false) box27997_13_gram16_left = true :=
  Tree.checkToFrom_close_eq box27997_13_gram17_run (by decide +kernel)

private def box27997_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_13_gram16_right.bind (run row27997Orientation.signs 32 0xb7a575b3b764b79097a597647653b781a961759063b9b7a563b461849764876494b375637653a67265b1b691a691869165915091b45185417590b43085b963b461847653b05395b165b154b1b691869165916391b0915091b4515410a9b8a1b591b550b1ba81b051))).map Grid.toRows)
private def box27997_13_gram18_run0 : Option (Grid 12) := box27997_13_gram18_run0Rows.map Grid.ofRows
private theorem box27997_13_gram18_run0_eq : (box27997_13_gram16_right.bind (run row27997Orientation.signs 32 0xb7a575b3b764b79097a597647653b781a961759063b9b7a563b461849764876494b375637653a67265b1b691a691869165915091b45185417590b43085b963b461847653b05395b165b154b1b691869165916391b0915091b4515410a9b8a1b591b550b1ba81b051)) = box27997_13_gram18_run0 := by decide +kernel

private def box27997_13_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_13_gram18_run0.bind (run row27997Orientation.signs 20 0xb7a575b3b764b79097a597647653b781a961759063b9b7a563b461849764876494b375637653a672))).map Grid.toRows)
private def box27997_13_gram18_run32 : Option (Grid 12) := box27997_13_gram18_run32Rows.map Grid.ofRows
private theorem box27997_13_gram18_run32_eq : (box27997_13_gram18_run0.bind (run row27997Orientation.signs 20 0xb7a575b3b764b79097a597647653b781a961759063b9b7a563b461849764876494b375637653a672)) = box27997_13_gram18_run32 := by decide +kernel

private theorem box27997_13_gram18_run : box27997_13_gram16_right.bind (run row27997Orientation.signs 52 0xb7a575b3b764b79097a597647653b781a961759063b9b7a563b461849764876494b375637653a67265b1b691a691869165915091b45185417590b43085b963b461847653b05395b165b154b1b691869165916391b0915091b4515410a9b8a1b591b550b1ba81b051) = box27997_13_gram18_run32 :=
  run_from_eq row27997Orientation.signs 32 20 0xb7a575b3b764b79097a597647653b781a961759063b9b7a563b461849764876494b375637653a67265b1b691a691869165915091b45185417590b43085b963b461847653b05395b165b154b1b691869165916391b0915091b4515410a9b8a1b591b550b1ba81b051 box27997_13_gram18_run0_eq (box27997_13_gram18_run32_eq)

private def box27997_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_13_gram18_run32 0 0 3 11 (-84331571393968) false).map Grid.toRows)
private def box27997_13_gram18_left : Option (Grid 12) := box27997_13_gram18_leftRows.map Grid.ofRows
private theorem box27997_13_gram18_left_eq : splitChild? row27997Orientation.signs box27997_13_gram18_run32 0 0 3 11 (-84331571393968) false = box27997_13_gram18_left := by decide +kernel

private def box27997_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_13_gram18_run32 0 0 3 11 (-84331571393968) true).map Grid.toRows)
private def box27997_13_gram18_right : Option (Grid 12) := box27997_13_gram18_rightRows.map Grid.ofRows
private theorem box27997_13_gram18_right_eq : splitChild? row27997Orientation.signs box27997_13_gram18_run32 0 0 3 11 (-84331571393968) true = box27997_13_gram18_right := by decide +kernel

private def box27997_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_13_gram18_left.bind (run row27997Orientation.signs 32 0x754175a971a975a885a7719697a587a5876475b3b7938493914354b18691a97185b9a9b875a8b7a597a587a576b471b49764876498b376b385b375b394b3b793b493))).map Grid.toRows)
private def box27997_13_gram19_run0 : Option (Grid 12) := box27997_13_gram19_run0Rows.map Grid.ofRows
private theorem box27997_13_gram19_run0_eq : (box27997_13_gram18_left.bind (run row27997Orientation.signs 32 0x754175a971a975a885a7719697a587a5876475b3b7938493914354b18691a97185b9a9b875a8b7a597a587a576b471b49764876498b376b385b375b394b3b793b493)) = box27997_13_gram19_run0 := by decide +kernel

private def box27997_13_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_13_gram19_run0.bind (run row27997Orientation.signs 1 0x7541))).map Grid.toRows)
private def box27997_13_gram19_run32 : Option (Grid 12) := box27997_13_gram19_run32Rows.map Grid.ofRows
private theorem box27997_13_gram19_run32_eq : (box27997_13_gram19_run0.bind (run row27997Orientation.signs 1 0x7541)) = box27997_13_gram19_run32 := by decide +kernel

private theorem box27997_13_gram19_run : box27997_13_gram18_left.bind (run row27997Orientation.signs 33 0x754175a971a975a885a7719697a587a5876475b3b7938493914354b18691a97185b9a9b875a8b7a597a587a576b471b49764876498b376b385b375b394b3b793b493) = box27997_13_gram19_run32 :=
  run_from_eq row27997Orientation.signs 32 1 0x754175a971a975a885a7719697a587a5876475b3b7938493914354b18691a97185b9a9b875a8b7a597a587a576b471b49764876498b376b385b375b394b3b793b493 box27997_13_gram19_run0_eq (box27997_13_gram19_run32_eq)

def box27997_13_gram19 : Tree 12 := .close 33 0x754175a971a975a885a7719697a587a5876475b3b7938493914354b18691a97185b9a9b875a8b7a597a587a576b471b49764876498b376b385b375b394b3b793b493
private theorem box27997_13_gram19_checked : box27997_13_gram19.checkToFrom row27997Orientation.signs (fun _ => false) box27997_13_gram18_left = true :=
  Tree.checkToFrom_close_eq box27997_13_gram19_run (by decide +kernel)

private def box27997_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_13_gram18_right.bind (run row27997Orientation.signs 3 0xb041b431b031))).map Grid.toRows)
private def box27997_13_gram20_run0 : Option (Grid 12) := box27997_13_gram20_run0Rows.map Grid.ofRows
private theorem box27997_13_gram20_run0_eq : (box27997_13_gram18_right.bind (run row27997Orientation.signs 3 0xb041b431b031)) = box27997_13_gram20_run0 := by decide +kernel

private theorem box27997_13_gram20_run : box27997_13_gram18_right.bind (run row27997Orientation.signs 3 0xb041b431b031) = box27997_13_gram20_run0 :=
  box27997_13_gram20_run0_eq

def box27997_13_gram20 : Tree 12 := .close 3 0xb041b431b031
private theorem box27997_13_gram20_checked : box27997_13_gram20.checkToFrom row27997Orientation.signs (fun _ => false) box27997_13_gram18_right = true :=
  Tree.checkToFrom_close_eq box27997_13_gram20_run (by decide +kernel)

def box27997_13_gram18 : Tree 12 := .split 52 0xb7a575b3b764b79097a597647653b781a961759063b9b7a563b461849764876494b375637653a67265b1b691a691869165915091b45185417590b43085b963b461847653b05395b165b154b1b691869165916391b0915091b4515410a9b8a1b591b550b1ba81b051 3 11 (-84331571393968) box27997_13_gram19 box27997_13_gram20
private theorem box27997_13_gram18_checked : box27997_13_gram18.checkToFrom row27997Orientation.signs (fun _ => false) box27997_13_gram16_right = true :=
  Tree.checkToFrom_split_eq box27997_13_gram18_run box27997_13_gram18_left_eq box27997_13_gram18_right_eq box27997_13_gram19_checked box27997_13_gram20_checked

def box27997_13_gram16 : Tree 12 := .split 5 0x6184869198b3b493b083 1 11 (98290973080772) box27997_13_gram17 box27997_13_gram18
private theorem box27997_13_gram16_checked : box27997_13_gram16.checkToFrom row27997Orientation.signs (fun _ => false) box27997_13_gram10_right = true :=
  Tree.checkToFrom_split_eq box27997_13_gram16_run box27997_13_gram16_left_eq box27997_13_gram16_right_eq box27997_13_gram17_checked box27997_13_gram18_checked

def box27997_13_gram10 : Tree 12 := .split 7 0xa6b1a65165b1659195b1b691b091 3 11 (-95661427252296) box27997_13_gram11 box27997_13_gram16
private theorem box27997_13_gram10_checked : box27997_13_gram10.checkToFrom row27997Orientation.signs (fun _ => false) box27997_13_gram9_left = true :=
  Tree.checkToFrom_split_eq box27997_13_gram10_run box27997_13_gram10_left_eq box27997_13_gram10_right_eq box27997_13_gram11_checked box27997_13_gram16_checked

private def box27997_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_13_gram9_right.bind (run row27997Orientation.signs 13 0xa174a48171a997648493a981a9319431a9b8a1b591b5b195ba81))).map Grid.toRows)
private def box27997_13_gram21_run0 : Option (Grid 12) := box27997_13_gram21_run0Rows.map Grid.ofRows
private theorem box27997_13_gram21_run0_eq : (box27997_13_gram9_right.bind (run row27997Orientation.signs 13 0xa174a48171a997648493a981a9319431a9b8a1b591b5b195ba81)) = box27997_13_gram21_run0 := by decide +kernel

private theorem box27997_13_gram21_run : box27997_13_gram9_right.bind (run row27997Orientation.signs 13 0xa174a48171a997648493a981a9319431a9b8a1b591b5b195ba81) = box27997_13_gram21_run0 :=
  box27997_13_gram21_run0_eq

def box27997_13_gram21 : Tree 12 := .close 13 0xa174a48171a997648493a981a9319431a9b8a1b591b5b195ba81
private theorem box27997_13_gram21_checked : box27997_13_gram21.checkToFrom row27997Orientation.signs (fun _ => false) box27997_13_gram9_right = true :=
  Tree.checkToFrom_close_eq box27997_13_gram21_run (by decide +kernel)

def box27997_13_gram9 : Tree 12 := .split 0 0x0 1 11 (110765735329454) box27997_13_gram10 box27997_13_gram21
private theorem box27997_13_gram9_checked : box27997_13_gram9.checkToFrom row27997Orientation.signs (fun _ => false) box27997_13_gram8_left = true :=
  Tree.checkToFrom_split_eq box27997_13_gram9_run box27997_13_gram9_left_eq box27997_13_gram9_right_eq box27997_13_gram10_checked box27997_13_gram21_checked

private def box27997_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_13_gram8_right.bind (run row27997Orientation.signs 11 0x98b3b39898b3b39898b3b39898b3b39898b3b39898b3))).map Grid.toRows)
private def box27997_13_gram22_run0 : Option (Grid 12) := box27997_13_gram22_run0Rows.map Grid.ofRows
private theorem box27997_13_gram22_run0_eq : (box27997_13_gram8_right.bind (run row27997Orientation.signs 11 0x98b3b39898b3b39898b3b39898b3b39898b3b39898b3)) = box27997_13_gram22_run0 := by decide +kernel

private theorem box27997_13_gram22_run : box27997_13_gram8_right.bind (run row27997Orientation.signs 11 0x98b3b39898b3b39898b3b39898b3b39898b3b39898b3) = box27997_13_gram22_run0 :=
  box27997_13_gram22_run0_eq

def box27997_13_gram22 : Tree 12 := .close 11 0x98b3b39898b3b39898b3b39898b3b39898b3b39898b3
private theorem box27997_13_gram22_checked : box27997_13_gram22.checkToFrom row27997Orientation.signs (fun _ => false) box27997_13_gram8_right = true :=
  Tree.checkToFrom_close_eq box27997_13_gram22_run (by decide +kernel)

def box27997_13_gram8 : Tree 12 := .split 2 0xa1b5ba81 3 11 (-73001715535640) box27997_13_gram9 box27997_13_gram22
private theorem box27997_13_gram8_checked : box27997_13_gram8.checkToFrom row27997Orientation.signs (fun _ => false) box27997_13_gram6_right = true :=
  Tree.checkToFrom_split_eq box27997_13_gram8_run box27997_13_gram8_left_eq box27997_13_gram8_right_eq box27997_13_gram9_checked box27997_13_gram22_checked

def box27997_13_gram6 : Tree 12 := .split 1 0xb493 1 11 (85816210832091) box27997_13_gram7 box27997_13_gram8
private theorem box27997_13_gram6_checked : box27997_13_gram6.checkToFrom row27997Orientation.signs (fun _ => false) box27997_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box27997_13_gram6_run box27997_13_gram6_left_eq box27997_13_gram6_right_eq box27997_13_gram7_checked box27997_13_gram8_checked

def box27997_13_gram0 : Tree 12 := .split 8 0x71407032327063409764a27360317640 3 11 (-118321138968951) box27997_13_gram1 box27997_13_gram6
private theorem box27997_13_gram0_checked : box27997_13_gram0.checkToFrom row27997Orientation.signs (fun _ => false) box27997_13_start = true :=
  Tree.checkToFrom_split_eq box27997_13_gram0_run box27997_13_gram0_left_eq box27997_13_gram0_right_eq box27997_13_gram1_checked box27997_13_gram6_checked

def box27997_13 : CoherenceTree 12 := .box box27997_13_gram0

theorem box27997_13_checked : box27997_13.withAngles row27997Pattern row27997Orientation.signs row27997Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27997Pattern) (s := row27997Orientation.signs) (cuts := row27997Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box27997_13_gram0)
    box27997_13_start_eq box27997_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
