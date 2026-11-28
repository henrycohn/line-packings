module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13228Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13228Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13228 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13228_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13228Pattern row13228Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box13228_7_start : Option (Grid 12) := box13228_7_startRows.map Grid.ofRows
private theorem box13228_7_start_eq : (some (angleStart row13228Pattern row13228Cuts (206373934487043, 206743370393976))) = box13228_7_start := by decide +kernel

private def box13228_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_7_start.bind (run row13228Orientation.signs 6 0x61baa1b4b174b1a7a9b64371))).map Grid.toRows)
private def box13228_7_gram0_run0 : Option (Grid 12) := box13228_7_gram0_run0Rows.map Grid.ofRows
private theorem box13228_7_gram0_run0_eq : (box13228_7_start.bind (run row13228Orientation.signs 6 0x61baa1b4b174b1a7a9b64371)) = box13228_7_gram0_run0 := by decide +kernel

private theorem box13228_7_gram0_run : box13228_7_start.bind (run row13228Orientation.signs 6 0x61baa1b4b174b1a7a9b64371) = box13228_7_gram0_run0 :=
  box13228_7_gram0_run0_eq

private def box13228_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_7_gram0_run0 0 0 4 8 (113944985933378) false).map Grid.toRows)
private def box13228_7_gram0_left : Option (Grid 12) := box13228_7_gram0_leftRows.map Grid.ofRows
private theorem box13228_7_gram0_left_eq : splitChild? row13228Orientation.signs box13228_7_gram0_run0 0 0 4 8 (113944985933378) false = box13228_7_gram0_left := by decide +kernel

private def box13228_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_7_gram0_run0 0 0 4 8 (113944985933378) true).map Grid.toRows)
private def box13228_7_gram0_right : Option (Grid 12) := box13228_7_gram0_rightRows.map Grid.ofRows
private theorem box13228_7_gram0_right_eq : splitChild? row13228Orientation.signs box13228_7_gram0_run0 0 0 4 8 (113944985933378) true = box13228_7_gram0_right := by decide +kernel

private theorem box13228_7_gram1_run : box13228_7_gram0_left.bind (run row13228Orientation.signs 0 0x0) = box13228_7_gram0_left :=
  run_from_zero row13228Orientation.signs 0 box13228_7_gram0_left

private def box13228_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_7_gram0_left 0 0 3 4 (97716260934052) false).map Grid.toRows)
private def box13228_7_gram1_left : Option (Grid 12) := box13228_7_gram1_leftRows.map Grid.ofRows
private theorem box13228_7_gram1_left_eq : splitChild? row13228Orientation.signs box13228_7_gram0_left 0 0 3 4 (97716260934052) false = box13228_7_gram1_left := by decide +kernel

private def box13228_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_7_gram0_left 0 0 3 4 (97716260934052) true).map Grid.toRows)
private def box13228_7_gram1_right : Option (Grid 12) := box13228_7_gram1_rightRows.map Grid.ofRows
private theorem box13228_7_gram1_right_eq : splitChild? row13228Orientation.signs box13228_7_gram0_left 0 0 3 4 (97716260934052) true = box13228_7_gram1_right := by decide +kernel

private def box13228_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_7_gram1_left.bind (run row13228Orientation.signs 2 0xa3b74031))).map Grid.toRows)
private def box13228_7_gram2_run0 : Option (Grid 12) := box13228_7_gram2_run0Rows.map Grid.ofRows
private theorem box13228_7_gram2_run0_eq : (box13228_7_gram1_left.bind (run row13228Orientation.signs 2 0xa3b74031)) = box13228_7_gram2_run0 := by decide +kernel

private theorem box13228_7_gram2_run : box13228_7_gram1_left.bind (run row13228Orientation.signs 2 0xa3b74031) = box13228_7_gram2_run0 :=
  box13228_7_gram2_run0_eq

private def box13228_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_7_gram2_run0 0 0 4 8 (67545793703079) false).map Grid.toRows)
private def box13228_7_gram2_left : Option (Grid 12) := box13228_7_gram2_leftRows.map Grid.ofRows
private theorem box13228_7_gram2_left_eq : splitChild? row13228Orientation.signs box13228_7_gram2_run0 0 0 4 8 (67545793703079) false = box13228_7_gram2_left := by decide +kernel

private def box13228_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_7_gram2_run0 0 0 4 8 (67545793703079) true).map Grid.toRows)
private def box13228_7_gram2_right : Option (Grid 12) := box13228_7_gram2_rightRows.map Grid.ofRows
private theorem box13228_7_gram2_right_eq : splitChild? row13228Orientation.signs box13228_7_gram2_run0 0 0 4 8 (67545793703079) true = box13228_7_gram2_right := by decide +kernel

private def box13228_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_7_gram2_left.bind (run row13228Orientation.signs 1 0x7084))).map Grid.toRows)
private def box13228_7_gram3_run0 : Option (Grid 12) := box13228_7_gram3_run0Rows.map Grid.ofRows
private theorem box13228_7_gram3_run0_eq : (box13228_7_gram2_left.bind (run row13228Orientation.signs 1 0x7084)) = box13228_7_gram3_run0 := by decide +kernel

private theorem box13228_7_gram3_run : box13228_7_gram2_left.bind (run row13228Orientation.signs 1 0x7084) = box13228_7_gram3_run0 :=
  box13228_7_gram3_run0_eq

private def box13228_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_7_gram3_run0 0 0 3 4 (59431431203416) false).map Grid.toRows)
private def box13228_7_gram3_left : Option (Grid 12) := box13228_7_gram3_leftRows.map Grid.ofRows
private theorem box13228_7_gram3_left_eq : splitChild? row13228Orientation.signs box13228_7_gram3_run0 0 0 3 4 (59431431203416) false = box13228_7_gram3_left := by decide +kernel

private def box13228_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_7_gram3_run0 0 0 3 4 (59431431203416) true).map Grid.toRows)
private def box13228_7_gram3_right : Option (Grid 12) := box13228_7_gram3_rightRows.map Grid.ofRows
private theorem box13228_7_gram3_right_eq : splitChild? row13228Orientation.signs box13228_7_gram3_run0 0 0 3 4 (59431431203416) true = box13228_7_gram3_right := by decide +kernel

private def box13228_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_7_gram3_left.bind (run row13228Orientation.signs 3 0x307470434031))).map Grid.toRows)
private def box13228_7_gram4_run0 : Option (Grid 12) := box13228_7_gram4_run0Rows.map Grid.ofRows
private theorem box13228_7_gram4_run0_eq : (box13228_7_gram3_left.bind (run row13228Orientation.signs 3 0x307470434031)) = box13228_7_gram4_run0 := by decide +kernel

private theorem box13228_7_gram4_run : box13228_7_gram3_left.bind (run row13228Orientation.signs 3 0x307470434031) = box13228_7_gram4_run0 :=
  box13228_7_gram4_run0_eq

def box13228_7_gram4 : Tree 12 := .close 3 0x307470434031
private theorem box13228_7_gram4_checked : box13228_7_gram4.checkToFrom row13228Orientation.signs (fun _ => false) box13228_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box13228_7_gram4_run (by decide +kernel)

private def box13228_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_7_gram3_right.bind (run row13228Orientation.signs 7 0x1083817380738743814370434031))).map Grid.toRows)
private def box13228_7_gram5_run0 : Option (Grid 12) := box13228_7_gram5_run0Rows.map Grid.ofRows
private theorem box13228_7_gram5_run0_eq : (box13228_7_gram3_right.bind (run row13228Orientation.signs 7 0x1083817380738743814370434031)) = box13228_7_gram5_run0 := by decide +kernel

private theorem box13228_7_gram5_run : box13228_7_gram3_right.bind (run row13228Orientation.signs 7 0x1083817380738743814370434031) = box13228_7_gram5_run0 :=
  box13228_7_gram5_run0_eq

def box13228_7_gram5 : Tree 12 := .close 7 0x1083817380738743814370434031
private theorem box13228_7_gram5_checked : box13228_7_gram5.checkToFrom row13228Orientation.signs (fun _ => false) box13228_7_gram3_right = true :=
  Tree.checkToFrom_close_eq box13228_7_gram5_run (by decide +kernel)

def box13228_7_gram3 : Tree 12 := .split 1 0x7084 3 4 (59431431203416) box13228_7_gram4 box13228_7_gram5
private theorem box13228_7_gram3_checked : box13228_7_gram3.checkToFrom row13228Orientation.signs (fun _ => false) box13228_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box13228_7_gram3_run box13228_7_gram3_left_eq box13228_7_gram3_right_eq box13228_7_gram4_checked box13228_7_gram5_checked

private theorem box13228_7_gram6_run : box13228_7_gram2_right.bind (run row13228Orientation.signs 0 0x0) = box13228_7_gram2_right :=
  run_from_zero row13228Orientation.signs 0 box13228_7_gram2_right

private def box13228_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_7_gram2_right 0 0 3 4 (59431431203416) false).map Grid.toRows)
private def box13228_7_gram6_left : Option (Grid 12) := box13228_7_gram6_leftRows.map Grid.ofRows
private theorem box13228_7_gram6_left_eq : splitChild? row13228Orientation.signs box13228_7_gram2_right 0 0 3 4 (59431431203416) false = box13228_7_gram6_left := by decide +kernel

private def box13228_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_7_gram2_right 0 0 3 4 (59431431203416) true).map Grid.toRows)
private def box13228_7_gram6_right : Option (Grid 12) := box13228_7_gram6_rightRows.map Grid.ofRows
private theorem box13228_7_gram6_right_eq : splitChild? row13228Orientation.signs box13228_7_gram2_right 0 0 3 4 (59431431203416) true = box13228_7_gram6_right := by decide +kernel

private def box13228_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_7_gram6_left.bind (run row13228Orientation.signs 5 0xa3b7b3a7a3b4b374b341))).map Grid.toRows)
private def box13228_7_gram7_run0 : Option (Grid 12) := box13228_7_gram7_run0Rows.map Grid.ofRows
private theorem box13228_7_gram7_run0_eq : (box13228_7_gram6_left.bind (run row13228Orientation.signs 5 0xa3b7b3a7a3b4b374b341)) = box13228_7_gram7_run0 := by decide +kernel

private theorem box13228_7_gram7_run : box13228_7_gram6_left.bind (run row13228Orientation.signs 5 0xa3b7b3a7a3b4b374b341) = box13228_7_gram7_run0 :=
  box13228_7_gram7_run0_eq

def box13228_7_gram7 : Tree 12 := .close 5 0xa3b7b3a7a3b4b374b341
private theorem box13228_7_gram7_checked : box13228_7_gram7.checkToFrom row13228Orientation.signs (fun _ => false) box13228_7_gram6_left = true :=
  Tree.checkToFrom_close_eq box13228_7_gram7_run (by decide +kernel)

private def box13228_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_7_gram6_right.bind (run row13228Orientation.signs 32 0xa0969084a9748074a9b360a38473a07397437043605265a19781a031403163a0613043ba63b961b960b951a850a85198a8b7a3b7b3a7a3b4a1b46394938491849084b874a874b374b1748174b074a074b87363a08470a37081708740b3407130a3b77084b074a074814380437043b341b041a04190414031))).map Grid.toRows)
private def box13228_7_gram8_run0 : Option (Grid 12) := box13228_7_gram8_run0Rows.map Grid.ofRows
private theorem box13228_7_gram8_run0_eq : (box13228_7_gram6_right.bind (run row13228Orientation.signs 32 0xa0969084a9748074a9b360a38473a07397437043605265a19781a031403163a0613043ba63b961b960b951a850a85198a8b7a3b7b3a7a3b4a1b46394938491849084b874a874b374b1748174b074a074b87363a08470a37081708740b3407130a3b77084b074a074814380437043b341b041a04190414031)) = box13228_7_gram8_run0 := by decide +kernel

private def box13228_7_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_7_gram8_run0.bind (run row13228Orientation.signs 28 0xa0969084a9748074a9b360a38473a07397437043605265a19781a031403163a0613043ba63b961b960b951a850a85198a8b7a3b7b3a7a3b4))).map Grid.toRows)
private def box13228_7_gram8_run32 : Option (Grid 12) := box13228_7_gram8_run32Rows.map Grid.ofRows
private theorem box13228_7_gram8_run32_eq : (box13228_7_gram8_run0.bind (run row13228Orientation.signs 28 0xa0969084a9748074a9b360a38473a07397437043605265a19781a031403163a0613043ba63b961b960b951a850a85198a8b7a3b7b3a7a3b4)) = box13228_7_gram8_run32 := by decide +kernel

private theorem box13228_7_gram8_run : box13228_7_gram6_right.bind (run row13228Orientation.signs 60 0xa0969084a9748074a9b360a38473a07397437043605265a19781a031403163a0613043ba63b961b960b951a850a85198a8b7a3b7b3a7a3b4a1b46394938491849084b874a874b374b1748174b074a074b87363a08470a37081708740b3407130a3b77084b074a074814380437043b341b041a04190414031) = box13228_7_gram8_run32 :=
  run_from_eq row13228Orientation.signs 32 28 0xa0969084a9748074a9b360a38473a07397437043605265a19781a031403163a0613043ba63b961b960b951a850a85198a8b7a3b7b3a7a3b4a1b46394938491849084b874a874b374b1748174b074a074b87363a08470a37081708740b3407130a3b77084b074a074814380437043b341b041a04190414031 box13228_7_gram8_run0_eq (box13228_7_gram8_run32_eq)

def box13228_7_gram8 : Tree 12 := .close 60 0xa0969084a9748074a9b360a38473a07397437043605265a19781a031403163a0613043ba63b961b960b951a850a85198a8b7a3b7b3a7a3b4a1b46394938491849084b874a874b374b1748174b074a074b87363a08470a37081708740b3407130a3b77084b074a074814380437043b341b041a04190414031
private theorem box13228_7_gram8_checked : box13228_7_gram8.checkToFrom row13228Orientation.signs (fun _ => false) box13228_7_gram6_right = true :=
  Tree.checkToFrom_close_eq box13228_7_gram8_run (by decide +kernel)

def box13228_7_gram6 : Tree 12 := .split 0 0x0 3 4 (59431431203416) box13228_7_gram7 box13228_7_gram8
private theorem box13228_7_gram6_checked : box13228_7_gram6.checkToFrom row13228Orientation.signs (fun _ => false) box13228_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box13228_7_gram6_run box13228_7_gram6_left_eq box13228_7_gram6_right_eq box13228_7_gram7_checked box13228_7_gram8_checked

def box13228_7_gram2 : Tree 12 := .split 2 0xa3b74031 4 8 (67545793703079) box13228_7_gram3 box13228_7_gram6
private theorem box13228_7_gram2_checked : box13228_7_gram2.checkToFrom row13228Orientation.signs (fun _ => false) box13228_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box13228_7_gram2_run box13228_7_gram2_left_eq box13228_7_gram2_right_eq box13228_7_gram3_checked box13228_7_gram6_checked

private def box13228_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_7_gram1_right.bind (run row13228Orientation.signs 24 0x432042a632a663949384a3748473403164b063a08740a230431042103210a0b4b043704340314310a374b04130414031))).map Grid.toRows)
private def box13228_7_gram9_run0 : Option (Grid 12) := box13228_7_gram9_run0Rows.map Grid.ofRows
private theorem box13228_7_gram9_run0_eq : (box13228_7_gram1_right.bind (run row13228Orientation.signs 24 0x432042a632a663949384a3748473403164b063a08740a230431042103210a0b4b043704340314310a374b04130414031)) = box13228_7_gram9_run0 := by decide +kernel

private theorem box13228_7_gram9_run : box13228_7_gram1_right.bind (run row13228Orientation.signs 24 0x432042a632a663949384a3748473403164b063a08740a230431042103210a0b4b043704340314310a374b04130414031) = box13228_7_gram9_run0 :=
  box13228_7_gram9_run0_eq

def box13228_7_gram9 : Tree 12 := .close 24 0x432042a632a663949384a3748473403164b063a08740a230431042103210a0b4b043704340314310a374b04130414031
private theorem box13228_7_gram9_checked : box13228_7_gram9.checkToFrom row13228Orientation.signs (fun _ => false) box13228_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box13228_7_gram9_run (by decide +kernel)

def box13228_7_gram1 : Tree 12 := .split 0 0x0 3 4 (97716260934052) box13228_7_gram2 box13228_7_gram9
private theorem box13228_7_gram1_checked : box13228_7_gram1.checkToFrom row13228Orientation.signs (fun _ => false) box13228_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box13228_7_gram1_run box13228_7_gram1_left_eq box13228_7_gram1_right_eq box13228_7_gram2_checked box13228_7_gram9_checked

private theorem box13228_7_gram10_run : box13228_7_gram0_right.bind (run row13228Orientation.signs 0 0x0) = box13228_7_gram0_right :=
  run_from_zero row13228Orientation.signs 0 box13228_7_gram0_right

private def box13228_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_7_gram0_right 0 0 3 4 (97716260934052) false).map Grid.toRows)
private def box13228_7_gram10_left : Option (Grid 12) := box13228_7_gram10_leftRows.map Grid.ofRows
private theorem box13228_7_gram10_left_eq : splitChild? row13228Orientation.signs box13228_7_gram0_right 0 0 3 4 (97716260934052) false = box13228_7_gram10_left := by decide +kernel

private def box13228_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_7_gram0_right 0 0 3 4 (97716260934052) true).map Grid.toRows)
private def box13228_7_gram10_right : Option (Grid 12) := box13228_7_gram10_rightRows.map Grid.ofRows
private theorem box13228_7_gram10_right_eq : splitChild? row13228Orientation.signs box13228_7_gram0_right 0 0 3 4 (97716260934052) true = box13228_7_gram10_right := by decide +kernel

private def box13228_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_7_gram10_left.bind (run row13228Orientation.signs 1 0xa3b7))).map Grid.toRows)
private def box13228_7_gram11_run0 : Option (Grid 12) := box13228_7_gram11_run0Rows.map Grid.ofRows
private theorem box13228_7_gram11_run0_eq : (box13228_7_gram10_left.bind (run row13228Orientation.signs 1 0xa3b7)) = box13228_7_gram11_run0 := by decide +kernel

private theorem box13228_7_gram11_run : box13228_7_gram10_left.bind (run row13228Orientation.signs 1 0xa3b7) = box13228_7_gram11_run0 :=
  box13228_7_gram11_run0_eq

private def box13228_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_7_gram11_run0 0 0 4 8 (160344178163677) false).map Grid.toRows)
private def box13228_7_gram11_left : Option (Grid 12) := box13228_7_gram11_leftRows.map Grid.ofRows
private theorem box13228_7_gram11_left_eq : splitChild? row13228Orientation.signs box13228_7_gram11_run0 0 0 4 8 (160344178163677) false = box13228_7_gram11_left := by decide +kernel

private def box13228_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_7_gram11_run0 0 0 4 8 (160344178163677) true).map Grid.toRows)
private def box13228_7_gram11_right : Option (Grid 12) := box13228_7_gram11_rightRows.map Grid.ofRows
private theorem box13228_7_gram11_right_eq : splitChild? row13228Orientation.signs box13228_7_gram11_run0 0 0 4 8 (160344178163677) true = box13228_7_gram11_right := by decide +kernel

private theorem box13228_7_gram12_run : box13228_7_gram11_left.bind (run row13228Orientation.signs 0 0x0) = box13228_7_gram11_left :=
  run_from_zero row13228Orientation.signs 0 box13228_7_gram11_left

private def box13228_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_7_gram11_left 0 0 3 4 (59431431203416) false).map Grid.toRows)
private def box13228_7_gram12_left : Option (Grid 12) := box13228_7_gram12_leftRows.map Grid.ofRows
private theorem box13228_7_gram12_left_eq : splitChild? row13228Orientation.signs box13228_7_gram11_left 0 0 3 4 (59431431203416) false = box13228_7_gram12_left := by decide +kernel

private def box13228_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_7_gram11_left 0 0 3 4 (59431431203416) true).map Grid.toRows)
private def box13228_7_gram12_right : Option (Grid 12) := box13228_7_gram12_rightRows.map Grid.ofRows
private theorem box13228_7_gram12_right_eq : splitChild? row13228Orientation.signs box13228_7_gram11_left 0 0 3 4 (59431431203416) true = box13228_7_gram12_right := by decide +kernel

private def box13228_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_7_gram12_left.bind (run row13228Orientation.signs 5 0xa3b7b3a7a3b4b374b341))).map Grid.toRows)
private def box13228_7_gram13_run0 : Option (Grid 12) := box13228_7_gram13_run0Rows.map Grid.ofRows
private theorem box13228_7_gram13_run0_eq : (box13228_7_gram12_left.bind (run row13228Orientation.signs 5 0xa3b7b3a7a3b4b374b341)) = box13228_7_gram13_run0 := by decide +kernel

private theorem box13228_7_gram13_run : box13228_7_gram12_left.bind (run row13228Orientation.signs 5 0xa3b7b3a7a3b4b374b341) = box13228_7_gram13_run0 :=
  box13228_7_gram13_run0_eq

def box13228_7_gram13 : Tree 12 := .close 5 0xa3b7b3a7a3b4b374b341
private theorem box13228_7_gram13_checked : box13228_7_gram13.checkToFrom row13228Orientation.signs (fun _ => false) box13228_7_gram12_left = true :=
  Tree.checkToFrom_close_eq box13228_7_gram13_run (by decide +kernel)

private def box13228_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_7_gram12_right.bind (run row13228Orientation.signs 12 0xa3b7b3a7a37443baa3b7a3b4b374b340b0747043b0414031))).map Grid.toRows)
private def box13228_7_gram14_run0 : Option (Grid 12) := box13228_7_gram14_run0Rows.map Grid.ofRows
private theorem box13228_7_gram14_run0_eq : (box13228_7_gram12_right.bind (run row13228Orientation.signs 12 0xa3b7b3a7a37443baa3b7a3b4b374b340b0747043b0414031)) = box13228_7_gram14_run0 := by decide +kernel

private theorem box13228_7_gram14_run : box13228_7_gram12_right.bind (run row13228Orientation.signs 12 0xa3b7b3a7a37443baa3b7a3b4b374b340b0747043b0414031) = box13228_7_gram14_run0 :=
  box13228_7_gram14_run0_eq

def box13228_7_gram14 : Tree 12 := .close 12 0xa3b7b3a7a37443baa3b7a3b4b374b340b0747043b0414031
private theorem box13228_7_gram14_checked : box13228_7_gram14.checkToFrom row13228Orientation.signs (fun _ => false) box13228_7_gram12_right = true :=
  Tree.checkToFrom_close_eq box13228_7_gram14_run (by decide +kernel)

def box13228_7_gram12 : Tree 12 := .split 0 0x0 3 4 (59431431203416) box13228_7_gram13 box13228_7_gram14
private theorem box13228_7_gram12_checked : box13228_7_gram12.checkToFrom row13228Orientation.signs (fun _ => false) box13228_7_gram11_left = true :=
  Tree.checkToFrom_split_eq box13228_7_gram12_run box13228_7_gram12_left_eq box13228_7_gram12_right_eq box13228_7_gram13_checked box13228_7_gram14_checked

private def box13228_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_7_gram11_right.bind (run row13228Orientation.signs 9 0xa85463a186b961b954984398b89491848143))).map Grid.toRows)
private def box13228_7_gram15_run0 : Option (Grid 12) := box13228_7_gram15_run0Rows.map Grid.ofRows
private theorem box13228_7_gram15_run0_eq : (box13228_7_gram11_right.bind (run row13228Orientation.signs 9 0xa85463a186b961b954984398b89491848143)) = box13228_7_gram15_run0 := by decide +kernel

private theorem box13228_7_gram15_run : box13228_7_gram11_right.bind (run row13228Orientation.signs 9 0xa85463a186b961b954984398b89491848143) = box13228_7_gram15_run0 :=
  box13228_7_gram15_run0_eq

private def box13228_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_7_gram15_run0 0 0 3 4 (62675742839997) false).map Grid.toRows)
private def box13228_7_gram15_left : Option (Grid 12) := box13228_7_gram15_leftRows.map Grid.ofRows
private theorem box13228_7_gram15_left_eq : splitChild? row13228Orientation.signs box13228_7_gram15_run0 0 0 3 4 (62675742839997) false = box13228_7_gram15_left := by decide +kernel

private def box13228_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13228Orientation.signs box13228_7_gram15_run0 0 0 3 4 (62675742839997) true).map Grid.toRows)
private def box13228_7_gram15_right : Option (Grid 12) := box13228_7_gram15_rightRows.map Grid.ofRows
private theorem box13228_7_gram15_right_eq : splitChild? row13228Orientation.signs box13228_7_gram15_run0 0 0 3 4 (62675742839997) true = box13228_7_gram15_right := by decide +kernel

private def box13228_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_7_gram15_left.bind (run row13228Orientation.signs 5 0xa3b7b3a7a3b4b374b341))).map Grid.toRows)
private def box13228_7_gram16_run0 : Option (Grid 12) := box13228_7_gram16_run0Rows.map Grid.ofRows
private theorem box13228_7_gram16_run0_eq : (box13228_7_gram15_left.bind (run row13228Orientation.signs 5 0xa3b7b3a7a3b4b374b341)) = box13228_7_gram16_run0 := by decide +kernel

private theorem box13228_7_gram16_run : box13228_7_gram15_left.bind (run row13228Orientation.signs 5 0xa3b7b3a7a3b4b374b341) = box13228_7_gram16_run0 :=
  box13228_7_gram16_run0_eq

def box13228_7_gram16 : Tree 12 := .close 5 0xa3b7b3a7a3b4b374b341
private theorem box13228_7_gram16_checked : box13228_7_gram16.checkToFrom row13228Orientation.signs (fun _ => false) box13228_7_gram15_left = true :=
  Tree.checkToFrom_close_eq box13228_7_gram16_run (by decide +kernel)

private def box13228_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_7_gram15_right.bind (run row13228Orientation.signs 26 0xa063605265a1a03163a0613063b993b863b860b861a8a3b7a3b451b4a894b374b074a0745074518381437043b341b041a0414031))).map Grid.toRows)
private def box13228_7_gram17_run0 : Option (Grid 12) := box13228_7_gram17_run0Rows.map Grid.ofRows
private theorem box13228_7_gram17_run0_eq : (box13228_7_gram15_right.bind (run row13228Orientation.signs 26 0xa063605265a1a03163a0613063b993b863b860b861a8a3b7a3b451b4a894b374b074a0745074518381437043b341b041a0414031)) = box13228_7_gram17_run0 := by decide +kernel

private theorem box13228_7_gram17_run : box13228_7_gram15_right.bind (run row13228Orientation.signs 26 0xa063605265a1a03163a0613063b993b863b860b861a8a3b7a3b451b4a894b374b074a0745074518381437043b341b041a0414031) = box13228_7_gram17_run0 :=
  box13228_7_gram17_run0_eq

def box13228_7_gram17 : Tree 12 := .close 26 0xa063605265a1a03163a0613063b993b863b860b861a8a3b7a3b451b4a894b374b074a0745074518381437043b341b041a0414031
private theorem box13228_7_gram17_checked : box13228_7_gram17.checkToFrom row13228Orientation.signs (fun _ => false) box13228_7_gram15_right = true :=
  Tree.checkToFrom_close_eq box13228_7_gram17_run (by decide +kernel)

def box13228_7_gram15 : Tree 12 := .split 9 0xa85463a186b961b954984398b89491848143 3 4 (62675742839997) box13228_7_gram16 box13228_7_gram17
private theorem box13228_7_gram15_checked : box13228_7_gram15.checkToFrom row13228Orientation.signs (fun _ => false) box13228_7_gram11_right = true :=
  Tree.checkToFrom_split_eq box13228_7_gram15_run box13228_7_gram15_left_eq box13228_7_gram15_right_eq box13228_7_gram16_checked box13228_7_gram17_checked

def box13228_7_gram11 : Tree 12 := .split 1 0xa3b7 4 8 (160344178163677) box13228_7_gram12 box13228_7_gram15
private theorem box13228_7_gram11_checked : box13228_7_gram11.checkToFrom row13228Orientation.signs (fun _ => false) box13228_7_gram10_left = true :=
  Tree.checkToFrom_split_eq box13228_7_gram11_run box13228_7_gram11_left_eq box13228_7_gram11_right_eq box13228_7_gram12_checked box13228_7_gram15_checked

private def box13228_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_7_gram10_right.bind (run row13228Orientation.signs 32 0xa062603263a032a0a23060b990b8a3b790a6a0b4b374b07480738743b04370439041403184b0b84087404310321060a7b074a0747043b341403121304310b041a04130414031))).map Grid.toRows)
private def box13228_7_gram18_run0 : Option (Grid 12) := box13228_7_gram18_run0Rows.map Grid.ofRows
private theorem box13228_7_gram18_run0_eq : (box13228_7_gram10_right.bind (run row13228Orientation.signs 32 0xa062603263a032a0a23060b990b8a3b790a6a0b4b374b07480738743b04370439041403184b0b84087404310321060a7b074a0747043b341403121304310b041a04130414031)) = box13228_7_gram18_run0 := by decide +kernel

private def box13228_7_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13228_7_gram18_run0.bind (run row13228Orientation.signs 3 0xa062603263a0))).map Grid.toRows)
private def box13228_7_gram18_run32 : Option (Grid 12) := box13228_7_gram18_run32Rows.map Grid.ofRows
private theorem box13228_7_gram18_run32_eq : (box13228_7_gram18_run0.bind (run row13228Orientation.signs 3 0xa062603263a0)) = box13228_7_gram18_run32 := by decide +kernel

private theorem box13228_7_gram18_run : box13228_7_gram10_right.bind (run row13228Orientation.signs 35 0xa062603263a032a0a23060b990b8a3b790a6a0b4b374b07480738743b04370439041403184b0b84087404310321060a7b074a0747043b341403121304310b041a04130414031) = box13228_7_gram18_run32 :=
  run_from_eq row13228Orientation.signs 32 3 0xa062603263a032a0a23060b990b8a3b790a6a0b4b374b07480738743b04370439041403184b0b84087404310321060a7b074a0747043b341403121304310b041a04130414031 box13228_7_gram18_run0_eq (box13228_7_gram18_run32_eq)

def box13228_7_gram18 : Tree 12 := .close 35 0xa062603263a032a0a23060b990b8a3b790a6a0b4b374b07480738743b04370439041403184b0b84087404310321060a7b074a0747043b341403121304310b041a04130414031
private theorem box13228_7_gram18_checked : box13228_7_gram18.checkToFrom row13228Orientation.signs (fun _ => false) box13228_7_gram10_right = true :=
  Tree.checkToFrom_close_eq box13228_7_gram18_run (by decide +kernel)

def box13228_7_gram10 : Tree 12 := .split 0 0x0 3 4 (97716260934052) box13228_7_gram11 box13228_7_gram18
private theorem box13228_7_gram10_checked : box13228_7_gram10.checkToFrom row13228Orientation.signs (fun _ => false) box13228_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box13228_7_gram10_run box13228_7_gram10_left_eq box13228_7_gram10_right_eq box13228_7_gram11_checked box13228_7_gram18_checked

def box13228_7_gram0 : Tree 12 := .split 6 0x61baa1b4b174b1a7a9b64371 4 8 (113944985933378) box13228_7_gram1 box13228_7_gram10
private theorem box13228_7_gram0_checked : box13228_7_gram0.checkToFrom row13228Orientation.signs (fun _ => false) box13228_7_start = true :=
  Tree.checkToFrom_split_eq box13228_7_gram0_run box13228_7_gram0_left_eq box13228_7_gram0_right_eq box13228_7_gram1_checked box13228_7_gram10_checked

def box13228_7 : CoherenceTree 12 := .box box13228_7_gram0

theorem box13228_7_checked : box13228_7.withAngles row13228Pattern row13228Orientation.signs row13228Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13228Pattern) (s := row13228Orientation.signs) (cuts := row13228Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box13228_7_gram0)
    box13228_7_start_eq box13228_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
