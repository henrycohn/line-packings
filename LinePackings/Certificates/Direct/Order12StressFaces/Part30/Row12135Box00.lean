module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12135Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12135Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12135 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12135_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12135Pattern row12135Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box12135_0_start : Option (Grid 12) := box12135_0_startRows.map Grid.ofRows
private theorem box12135_0_start_eq : (some (angleStart row12135Pattern row12135Cuts (203787883138514, 204157319045446))) = box12135_0_start := by decide +kernel

private def box12135_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_0_start.bind (run row12135Orientation.signs 11 0x21303210213032102130759895b8649792b5b3859174))).map Grid.toRows)
private def box12135_0_gram0_run0 : Option (Grid 12) := box12135_0_gram0_run0Rows.map Grid.ofRows
private theorem box12135_0_gram0_run0_eq : (box12135_0_start.bind (run row12135Orientation.signs 11 0x21303210213032102130759895b8649792b5b3859174)) = box12135_0_gram0_run0 := by decide +kernel

private theorem box12135_0_gram0_run : box12135_0_start.bind (run row12135Orientation.signs 11 0x21303210213032102130759895b8649792b5b3859174) = box12135_0_gram0_run0 :=
  box12135_0_gram0_run0_eq

private def box12135_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_0_gram0_run0 0 0 7 11 (115038252008471) false).map Grid.toRows)
private def box12135_0_gram0_left : Option (Grid 12) := box12135_0_gram0_leftRows.map Grid.ofRows
private theorem box12135_0_gram0_left_eq : splitChild? row12135Orientation.signs box12135_0_gram0_run0 0 0 7 11 (115038252008471) false = box12135_0_gram0_left := by decide +kernel

private def box12135_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_0_gram0_run0 0 0 7 11 (115038252008471) true).map Grid.toRows)
private def box12135_0_gram0_right : Option (Grid 12) := box12135_0_gram0_rightRows.map Grid.ofRows
private theorem box12135_0_gram0_right_eq : splitChild? row12135Orientation.signs box12135_0_gram0_run0 0 0 7 11 (115038252008471) true = box12135_0_gram0_right := by decide +kernel

private def box12135_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_0_gram0_left.bind (run row12135Orientation.signs 12 0x40314310408684a543a564ba54b9a6b754b7b4a7b49775b6))).map Grid.toRows)
private def box12135_0_gram1_run0 : Option (Grid 12) := box12135_0_gram1_run0Rows.map Grid.ofRows
private theorem box12135_0_gram1_run0_eq : (box12135_0_gram0_left.bind (run row12135Orientation.signs 12 0x40314310408684a543a564ba54b9a6b754b7b4a7b49775b6)) = box12135_0_gram1_run0 := by decide +kernel

private theorem box12135_0_gram1_run : box12135_0_gram0_left.bind (run row12135Orientation.signs 12 0x40314310408684a543a564ba54b9a6b754b7b4a7b49775b6) = box12135_0_gram1_run0 :=
  box12135_0_gram1_run0_eq

def box12135_0_gram1 : Tree 12 := .close 12 0x40314310408684a543a564ba54b9a6b754b7b4a7b49775b6
private theorem box12135_0_gram1_checked : box12135_0_gram1.checkToFrom row12135Orientation.signs (fun _ => false) box12135_0_gram0_left = true :=
  Tree.checkToFrom_close_eq box12135_0_gram1_run (by decide +kernel)

private theorem box12135_0_gram2_run : box12135_0_gram0_right.bind (run row12135Orientation.signs 0 0x0) = box12135_0_gram0_right :=
  run_from_zero row12135Orientation.signs 0 box12135_0_gram0_right

private def box12135_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_0_gram0_right 0 0 8 11 (-77604916475334) false).map Grid.toRows)
private def box12135_0_gram2_left : Option (Grid 12) := box12135_0_gram2_leftRows.map Grid.ofRows
private theorem box12135_0_gram2_left_eq : splitChild? row12135Orientation.signs box12135_0_gram0_right 0 0 8 11 (-77604916475334) false = box12135_0_gram2_left := by decide +kernel

private def box12135_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_0_gram0_right 0 0 8 11 (-77604916475334) true).map Grid.toRows)
private def box12135_0_gram2_right : Option (Grid 12) := box12135_0_gram2_rightRows.map Grid.ofRows
private theorem box12135_0_gram2_right_eq : splitChild? row12135Orientation.signs box12135_0_gram0_right 0 0 8 11 (-77604916475334) true = box12135_0_gram2_right := by decide +kernel

private def box12135_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_0_gram2_left.bind (run row12135Orientation.signs 15 0x965292712130321096b895b865b8219772b6b786b586b286b87686b582b5))).map Grid.toRows)
private def box12135_0_gram3_run0 : Option (Grid 12) := box12135_0_gram3_run0Rows.map Grid.ofRows
private theorem box12135_0_gram3_run0_eq : (box12135_0_gram2_left.bind (run row12135Orientation.signs 15 0x965292712130321096b895b865b8219772b6b786b586b286b87686b582b5)) = box12135_0_gram3_run0 := by decide +kernel

private theorem box12135_0_gram3_run : box12135_0_gram2_left.bind (run row12135Orientation.signs 15 0x965292712130321096b895b865b8219772b6b786b586b286b87686b582b5) = box12135_0_gram3_run0 :=
  box12135_0_gram3_run0_eq

def box12135_0_gram3 : Tree 12 := .close 15 0x965292712130321096b895b865b8219772b6b786b586b286b87686b582b5
private theorem box12135_0_gram3_checked : box12135_0_gram3.checkToFrom row12135Orientation.signs (fun _ => false) box12135_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box12135_0_gram3_run (by decide +kernel)

private theorem box12135_0_gram4_run : box12135_0_gram2_right.bind (run row12135Orientation.signs 0 0x0) = box12135_0_gram2_right :=
  run_from_zero row12135Orientation.signs 0 box12135_0_gram2_right

private def box12135_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_0_gram2_right 0 0 7 11 (159597785526958) false).map Grid.toRows)
private def box12135_0_gram4_left : Option (Grid 12) := box12135_0_gram4_leftRows.map Grid.ofRows
private theorem box12135_0_gram4_left_eq : splitChild? row12135Orientation.signs box12135_0_gram2_right 0 0 7 11 (159597785526958) false = box12135_0_gram4_left := by decide +kernel

private def box12135_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_0_gram2_right 0 0 7 11 (159597785526958) true).map Grid.toRows)
private def box12135_0_gram4_right : Option (Grid 12) := box12135_0_gram4_rightRows.map Grid.ofRows
private theorem box12135_0_gram4_right_eq : splitChild? row12135Orientation.signs box12135_0_gram2_right 0 0 7 11 (159597785526958) true = box12135_0_gram4_right := by decide +kernel

private theorem box12135_0_gram5_run : box12135_0_gram4_left.bind (run row12135Orientation.signs 0 0x0) = box12135_0_gram4_left :=
  run_from_zero row12135Orientation.signs 0 box12135_0_gram4_left

private def box12135_0_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_0_gram4_left 0 0 8 11 (-45607397274622) false).map Grid.toRows)
private def box12135_0_gram5_left : Option (Grid 12) := box12135_0_gram5_leftRows.map Grid.ofRows
private theorem box12135_0_gram5_left_eq : splitChild? row12135Orientation.signs box12135_0_gram4_left 0 0 8 11 (-45607397274622) false = box12135_0_gram5_left := by decide +kernel

private def box12135_0_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_0_gram4_left 0 0 8 11 (-45607397274622) true).map Grid.toRows)
private def box12135_0_gram5_right : Option (Grid 12) := box12135_0_gram5_rightRows.map Grid.ofRows
private theorem box12135_0_gram5_right_eq : splitChild? row12135Orientation.signs box12135_0_gram4_left 0 0 8 11 (-45607397274622) true = box12135_0_gram5_right := by decide +kernel

private def box12135_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_0_gram5_left.bind (run row12135Orientation.signs 14 0x3120219772b6b296928582659652927196b895b865b872b6b28682b5))).map Grid.toRows)
private def box12135_0_gram6_run0 : Option (Grid 12) := box12135_0_gram6_run0Rows.map Grid.ofRows
private theorem box12135_0_gram6_run0_eq : (box12135_0_gram5_left.bind (run row12135Orientation.signs 14 0x3120219772b6b296928582659652927196b895b865b872b6b28682b5)) = box12135_0_gram6_run0 := by decide +kernel

private theorem box12135_0_gram6_run : box12135_0_gram5_left.bind (run row12135Orientation.signs 14 0x3120219772b6b296928582659652927196b895b865b872b6b28682b5) = box12135_0_gram6_run0 :=
  box12135_0_gram6_run0_eq

def box12135_0_gram6 : Tree 12 := .close 14 0x3120219772b6b296928582659652927196b895b865b872b6b28682b5
private theorem box12135_0_gram6_checked : box12135_0_gram6.checkToFrom row12135Orientation.signs (fun _ => false) box12135_0_gram5_left = true :=
  Tree.checkToFrom_close_eq box12135_0_gram6_run (by decide +kernel)

private def box12135_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_0_gram5_right.bind (run row12135Orientation.signs 1 0x95b8))).map Grid.toRows)
private def box12135_0_gram7_run0 : Option (Grid 12) := box12135_0_gram7_run0Rows.map Grid.ofRows
private theorem box12135_0_gram7_run0_eq : (box12135_0_gram5_right.bind (run row12135Orientation.signs 1 0x95b8)) = box12135_0_gram7_run0 := by decide +kernel

private theorem box12135_0_gram7_run : box12135_0_gram5_right.bind (run row12135Orientation.signs 1 0x95b8) = box12135_0_gram7_run0 :=
  box12135_0_gram7_run0_eq

private def box12135_0_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_0_gram7_run0 0 0 7 11 (137318018767714) false).map Grid.toRows)
private def box12135_0_gram7_left : Option (Grid 12) := box12135_0_gram7_leftRows.map Grid.ofRows
private theorem box12135_0_gram7_left_eq : splitChild? row12135Orientation.signs box12135_0_gram7_run0 0 0 7 11 (137318018767714) false = box12135_0_gram7_left := by decide +kernel

private def box12135_0_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_0_gram7_run0 0 0 7 11 (137318018767714) true).map Grid.toRows)
private def box12135_0_gram7_right : Option (Grid 12) := box12135_0_gram7_rightRows.map Grid.ofRows
private theorem box12135_0_gram7_right_eq : splitChild? row12135Orientation.signs box12135_0_gram7_run0 0 0 7 11 (137318018767714) true = box12135_0_gram7_right := by decide +kernel

private def box12135_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_0_gram7_left.bind (run row12135Orientation.signs 13 0x43104387408684a5403174ba64bab4a8a8b754b7a8b675b8a6b7))).map Grid.toRows)
private def box12135_0_gram8_run0 : Option (Grid 12) := box12135_0_gram8_run0Rows.map Grid.ofRows
private theorem box12135_0_gram8_run0_eq : (box12135_0_gram7_left.bind (run row12135Orientation.signs 13 0x43104387408684a5403174ba64bab4a8a8b754b7a8b675b8a6b7)) = box12135_0_gram8_run0 := by decide +kernel

private theorem box12135_0_gram8_run : box12135_0_gram7_left.bind (run row12135Orientation.signs 13 0x43104387408684a5403174ba64bab4a8a8b754b7a8b675b8a6b7) = box12135_0_gram8_run0 :=
  box12135_0_gram8_run0_eq

def box12135_0_gram8 : Tree 12 := .close 13 0x43104387408684a5403174ba64bab4a8a8b754b7a8b675b8a6b7
private theorem box12135_0_gram8_checked : box12135_0_gram8.checkToFrom row12135Orientation.signs (fun _ => false) box12135_0_gram7_left = true :=
  Tree.checkToFrom_close_eq box12135_0_gram8_run (by decide +kernel)

private def box12135_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_0_gram7_right.bind (run row12135Orientation.signs 13 0x40314310439193854031b376439163a7917474ba64baa6b7b497))).map Grid.toRows)
private def box12135_0_gram9_run0 : Option (Grid 12) := box12135_0_gram9_run0Rows.map Grid.ofRows
private theorem box12135_0_gram9_run0_eq : (box12135_0_gram7_right.bind (run row12135Orientation.signs 13 0x40314310439193854031b376439163a7917474ba64baa6b7b497)) = box12135_0_gram9_run0 := by decide +kernel

private theorem box12135_0_gram9_run : box12135_0_gram7_right.bind (run row12135Orientation.signs 13 0x40314310439193854031b376439163a7917474ba64baa6b7b497) = box12135_0_gram9_run0 :=
  box12135_0_gram9_run0_eq

private def box12135_0_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_0_gram9_run0 0 0 8 11 (-29608637674266) false).map Grid.toRows)
private def box12135_0_gram9_left : Option (Grid 12) := box12135_0_gram9_leftRows.map Grid.ofRows
private theorem box12135_0_gram9_left_eq : splitChild? row12135Orientation.signs box12135_0_gram9_run0 0 0 8 11 (-29608637674266) false = box12135_0_gram9_left := by decide +kernel

private def box12135_0_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_0_gram9_run0 0 0 8 11 (-29608637674266) true).map Grid.toRows)
private def box12135_0_gram9_right : Option (Grid 12) := box12135_0_gram9_rightRows.map Grid.ofRows
private theorem box12135_0_gram9_right_eq : splitChild? row12135Orientation.signs box12135_0_gram9_run0 0 0 8 11 (-29608637674266) true = box12135_0_gram9_right := by decide +kernel

private def box12135_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_0_gram9_left.bind (run row12135Orientation.signs 14 0x40b88496b086b476b0766084648084b996b864876084403184604310))).map Grid.toRows)
private def box12135_0_gram10_run0 : Option (Grid 12) := box12135_0_gram10_run0Rows.map Grid.ofRows
private theorem box12135_0_gram10_run0_eq : (box12135_0_gram9_left.bind (run row12135Orientation.signs 14 0x40b88496b086b476b0766084648084b996b864876084403184604310)) = box12135_0_gram10_run0 := by decide +kernel

private theorem box12135_0_gram10_run : box12135_0_gram9_left.bind (run row12135Orientation.signs 14 0x40b88496b086b476b0766084648084b996b864876084403184604310) = box12135_0_gram10_run0 :=
  box12135_0_gram10_run0_eq

def box12135_0_gram10 : Tree 12 := .close 14 0x40b88496b086b476b0766084648084b996b864876084403184604310
private theorem box12135_0_gram10_checked : box12135_0_gram10.checkToFrom row12135Orientation.signs (fun _ => false) box12135_0_gram9_left = true :=
  Tree.checkToFrom_close_eq box12135_0_gram10_run (by decide +kernel)

private def box12135_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_0_gram9_right.bind (run row12135Orientation.signs 11 0x806440316480431084ba43bab4a8a8b7b387a8b68460))).map Grid.toRows)
private def box12135_0_gram11_run0 : Option (Grid 12) := box12135_0_gram11_run0Rows.map Grid.ofRows
private theorem box12135_0_gram11_run0_eq : (box12135_0_gram9_right.bind (run row12135Orientation.signs 11 0x806440316480431084ba43bab4a8a8b7b387a8b68460)) = box12135_0_gram11_run0 := by decide +kernel

private theorem box12135_0_gram11_run : box12135_0_gram9_right.bind (run row12135Orientation.signs 11 0x806440316480431084ba43bab4a8a8b7b387a8b68460) = box12135_0_gram11_run0 :=
  box12135_0_gram11_run0_eq

def box12135_0_gram11 : Tree 12 := .close 11 0x806440316480431084ba43bab4a8a8b7b387a8b68460
private theorem box12135_0_gram11_checked : box12135_0_gram11.checkToFrom row12135Orientation.signs (fun _ => false) box12135_0_gram9_right = true :=
  Tree.checkToFrom_close_eq box12135_0_gram11_run (by decide +kernel)

def box12135_0_gram9 : Tree 12 := .split 13 0x40314310439193854031b376439163a7917474ba64baa6b7b497 8 11 (-29608637674266) box12135_0_gram10 box12135_0_gram11
private theorem box12135_0_gram9_checked : box12135_0_gram9.checkToFrom row12135Orientation.signs (fun _ => false) box12135_0_gram7_right = true :=
  Tree.checkToFrom_split_eq box12135_0_gram9_run box12135_0_gram9_left_eq box12135_0_gram9_right_eq box12135_0_gram10_checked box12135_0_gram11_checked

def box12135_0_gram7 : Tree 12 := .split 1 0x95b8 7 11 (137318018767714) box12135_0_gram8 box12135_0_gram9
private theorem box12135_0_gram7_checked : box12135_0_gram7.checkToFrom row12135Orientation.signs (fun _ => false) box12135_0_gram5_right = true :=
  Tree.checkToFrom_split_eq box12135_0_gram7_run box12135_0_gram7_left_eq box12135_0_gram7_right_eq box12135_0_gram8_checked box12135_0_gram9_checked

def box12135_0_gram5 : Tree 12 := .split 0 0x0 8 11 (-45607397274622) box12135_0_gram6 box12135_0_gram7
private theorem box12135_0_gram5_checked : box12135_0_gram5.checkToFrom row12135Orientation.signs (fun _ => false) box12135_0_gram4_left = true :=
  Tree.checkToFrom_split_eq box12135_0_gram5_run box12135_0_gram5_left_eq box12135_0_gram5_right_eq box12135_0_gram6_checked box12135_0_gram7_checked

private def box12135_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_0_gram4_right.bind (run row12135Orientation.signs 8 0x63a7927143baa6b7b497b38772b6b276))).map Grid.toRows)
private def box12135_0_gram12_run0 : Option (Grid 12) := box12135_0_gram12_run0Rows.map Grid.ofRows
private theorem box12135_0_gram12_run0_eq : (box12135_0_gram4_right.bind (run row12135Orientation.signs 8 0x63a7927143baa6b7b497b38772b6b276)) = box12135_0_gram12_run0 := by decide +kernel

private theorem box12135_0_gram12_run : box12135_0_gram4_right.bind (run row12135Orientation.signs 8 0x63a7927143baa6b7b497b38772b6b276) = box12135_0_gram12_run0 :=
  box12135_0_gram12_run0_eq

private def box12135_0_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_0_gram12_run0 0 0 8 11 (-45607397274622) false).map Grid.toRows)
private def box12135_0_gram12_left : Option (Grid 12) := box12135_0_gram12_leftRows.map Grid.ofRows
private theorem box12135_0_gram12_left_eq : splitChild? row12135Orientation.signs box12135_0_gram12_run0 0 0 8 11 (-45607397274622) false = box12135_0_gram12_left := by decide +kernel

private def box12135_0_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_0_gram12_run0 0 0 8 11 (-45607397274622) true).map Grid.toRows)
private def box12135_0_gram12_right : Option (Grid 12) := box12135_0_gram12_rightRows.map Grid.ofRows
private theorem box12135_0_gram12_right_eq : splitChild? row12135Orientation.signs box12135_0_gram12_run0 0 0 8 11 (-45607397274622) true = box12135_0_gram12_right := by decide +kernel

private def box12135_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_0_gram12_left.bind (run row12135Orientation.signs 1 0xb087))).map Grid.toRows)
private def box12135_0_gram13_run0 : Option (Grid 12) := box12135_0_gram13_run0Rows.map Grid.ofRows
private theorem box12135_0_gram13_run0_eq : (box12135_0_gram12_left.bind (run row12135Orientation.signs 1 0xb087)) = box12135_0_gram13_run0 := by decide +kernel

private theorem box12135_0_gram13_run : box12135_0_gram12_left.bind (run row12135Orientation.signs 1 0xb087) = box12135_0_gram13_run0 :=
  box12135_0_gram13_run0_eq

def box12135_0_gram13 : Tree 12 := .close 1 0xb087
private theorem box12135_0_gram13_checked : box12135_0_gram13.checkToFrom row12135Orientation.signs (fun _ => false) box12135_0_gram12_left = true :=
  Tree.checkToFrom_close_eq box12135_0_gram13_run (by decide +kernel)

private def box12135_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_0_gram12_right.bind (run row12135Orientation.signs 7 0xa074904140314310403143104031))).map Grid.toRows)
private def box12135_0_gram14_run0 : Option (Grid 12) := box12135_0_gram14_run0Rows.map Grid.ofRows
private theorem box12135_0_gram14_run0_eq : (box12135_0_gram12_right.bind (run row12135Orientation.signs 7 0xa074904140314310403143104031)) = box12135_0_gram14_run0 := by decide +kernel

private theorem box12135_0_gram14_run : box12135_0_gram12_right.bind (run row12135Orientation.signs 7 0xa074904140314310403143104031) = box12135_0_gram14_run0 :=
  box12135_0_gram14_run0_eq

private def box12135_0_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_0_gram14_run0 0 0 7 11 (181877552286202) false).map Grid.toRows)
private def box12135_0_gram14_left : Option (Grid 12) := box12135_0_gram14_leftRows.map Grid.ofRows
private theorem box12135_0_gram14_left_eq : splitChild? row12135Orientation.signs box12135_0_gram14_run0 0 0 7 11 (181877552286202) false = box12135_0_gram14_left := by decide +kernel

private def box12135_0_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12135Orientation.signs box12135_0_gram14_run0 0 0 7 11 (181877552286202) true).map Grid.toRows)
private def box12135_0_gram14_right : Option (Grid 12) := box12135_0_gram14_rightRows.map Grid.ofRows
private theorem box12135_0_gram14_right_eq : splitChild? row12135Orientation.signs box12135_0_gram14_run0 0 0 7 11 (181877552286202) true = box12135_0_gram14_right := by decide +kernel

private def box12135_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_0_gram14_left.bind (run row12135Orientation.signs 14 0x80648453403164808640431064874031846064ba43baa6b7b387b376))).map Grid.toRows)
private def box12135_0_gram15_run0 : Option (Grid 12) := box12135_0_gram15_run0Rows.map Grid.ofRows
private theorem box12135_0_gram15_run0_eq : (box12135_0_gram14_left.bind (run row12135Orientation.signs 14 0x80648453403164808640431064874031846064ba43baa6b7b387b376)) = box12135_0_gram15_run0 := by decide +kernel

private theorem box12135_0_gram15_run : box12135_0_gram14_left.bind (run row12135Orientation.signs 14 0x80648453403164808640431064874031846064ba43baa6b7b387b376) = box12135_0_gram15_run0 :=
  box12135_0_gram15_run0_eq

def box12135_0_gram15 : Tree 12 := .close 14 0x80648453403164808640431064874031846064ba43baa6b7b387b376
private theorem box12135_0_gram15_checked : box12135_0_gram15.checkToFrom row12135Orientation.signs (fun _ => false) box12135_0_gram14_left = true :=
  Tree.checkToFrom_close_eq box12135_0_gram15_run (by decide +kernel)

private def box12135_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12135_0_gram14_right.bind (run row12135Orientation.signs 17 0xb086b08460848064b0624031648064ba43ba84b960a8a8b7a6b7b497b297b097b387))).map Grid.toRows)
private def box12135_0_gram16_run0 : Option (Grid 12) := box12135_0_gram16_run0Rows.map Grid.ofRows
private theorem box12135_0_gram16_run0_eq : (box12135_0_gram14_right.bind (run row12135Orientation.signs 17 0xb086b08460848064b0624031648064ba43ba84b960a8a8b7a6b7b497b297b097b387)) = box12135_0_gram16_run0 := by decide +kernel

private theorem box12135_0_gram16_run : box12135_0_gram14_right.bind (run row12135Orientation.signs 17 0xb086b08460848064b0624031648064ba43ba84b960a8a8b7a6b7b497b297b097b387) = box12135_0_gram16_run0 :=
  box12135_0_gram16_run0_eq

def box12135_0_gram16 : Tree 12 := .close 17 0xb086b08460848064b0624031648064ba43ba84b960a8a8b7a6b7b497b297b097b387
private theorem box12135_0_gram16_checked : box12135_0_gram16.checkToFrom row12135Orientation.signs (fun _ => false) box12135_0_gram14_right = true :=
  Tree.checkToFrom_close_eq box12135_0_gram16_run (by decide +kernel)

def box12135_0_gram14 : Tree 12 := .split 7 0xa074904140314310403143104031 7 11 (181877552286202) box12135_0_gram15 box12135_0_gram16
private theorem box12135_0_gram14_checked : box12135_0_gram14.checkToFrom row12135Orientation.signs (fun _ => false) box12135_0_gram12_right = true :=
  Tree.checkToFrom_split_eq box12135_0_gram14_run box12135_0_gram14_left_eq box12135_0_gram14_right_eq box12135_0_gram15_checked box12135_0_gram16_checked

def box12135_0_gram12 : Tree 12 := .split 8 0x63a7927143baa6b7b497b38772b6b276 8 11 (-45607397274622) box12135_0_gram13 box12135_0_gram14
private theorem box12135_0_gram12_checked : box12135_0_gram12.checkToFrom row12135Orientation.signs (fun _ => false) box12135_0_gram4_right = true :=
  Tree.checkToFrom_split_eq box12135_0_gram12_run box12135_0_gram12_left_eq box12135_0_gram12_right_eq box12135_0_gram13_checked box12135_0_gram14_checked

def box12135_0_gram4 : Tree 12 := .split 0 0x0 7 11 (159597785526958) box12135_0_gram5 box12135_0_gram12
private theorem box12135_0_gram4_checked : box12135_0_gram4.checkToFrom row12135Orientation.signs (fun _ => false) box12135_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box12135_0_gram4_run box12135_0_gram4_left_eq box12135_0_gram4_right_eq box12135_0_gram5_checked box12135_0_gram12_checked

def box12135_0_gram2 : Tree 12 := .split 0 0x0 8 11 (-77604916475334) box12135_0_gram3 box12135_0_gram4
private theorem box12135_0_gram2_checked : box12135_0_gram2.checkToFrom row12135Orientation.signs (fun _ => false) box12135_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box12135_0_gram2_run box12135_0_gram2_left_eq box12135_0_gram2_right_eq box12135_0_gram3_checked box12135_0_gram4_checked

def box12135_0_gram0 : Tree 12 := .split 11 0x21303210213032102130759895b8649792b5b3859174 7 11 (115038252008471) box12135_0_gram1 box12135_0_gram2
private theorem box12135_0_gram0_checked : box12135_0_gram0.checkToFrom row12135Orientation.signs (fun _ => false) box12135_0_start = true :=
  Tree.checkToFrom_split_eq box12135_0_gram0_run box12135_0_gram0_left_eq box12135_0_gram0_right_eq box12135_0_gram1_checked box12135_0_gram2_checked

def box12135_0 : CoherenceTree 12 := .box box12135_0_gram0

theorem box12135_0_checked : box12135_0.withAngles row12135Pattern row12135Orientation.signs row12135Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12135Pattern) (s := row12135Orientation.signs) (cuts := row12135Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box12135_0_gram0)
    box12135_0_start_eq box12135_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
