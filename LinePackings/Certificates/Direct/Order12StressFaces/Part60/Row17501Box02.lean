module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17501Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17501Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17501 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17501_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17501Pattern row17501Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box17501_2_start : Option (Grid 12) := box17501_2_startRows.map Grid.ofRows
private theorem box17501_2_start_eq : (some (angleStart row17501Pattern row17501Cuts (204526754952379, 204896190859312))) = box17501_2_start := by decide +kernel

private def box17501_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_2_start.bind (run row17501Orientation.signs 4 0x709597a542654031))).map Grid.toRows)
private def box17501_2_gram0_run0 : Option (Grid 12) := box17501_2_gram0_run0Rows.map Grid.ofRows
private theorem box17501_2_gram0_run0_eq : (box17501_2_start.bind (run row17501Orientation.signs 4 0x709597a542654031)) = box17501_2_gram0_run0 := by decide +kernel

private theorem box17501_2_gram0_run : box17501_2_start.bind (run row17501Orientation.signs 4 0x709597a542654031) = box17501_2_gram0_run0 :=
  box17501_2_gram0_run0_eq

private def box17501_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_2_gram0_run0 0 0 3 6 (-110324860391599) false).map Grid.toRows)
private def box17501_2_gram0_left : Option (Grid 12) := box17501_2_gram0_leftRows.map Grid.ofRows
private theorem box17501_2_gram0_left_eq : splitChild? row17501Orientation.signs box17501_2_gram0_run0 0 0 3 6 (-110324860391599) false = box17501_2_gram0_left := by decide +kernel

private def box17501_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_2_gram0_run0 0 0 3 6 (-110324860391599) true).map Grid.toRows)
private def box17501_2_gram0_right : Option (Grid 12) := box17501_2_gram0_rightRows.map Grid.ofRows
private theorem box17501_2_gram0_right_eq : splitChild? row17501Orientation.signs box17501_2_gram0_run0 0 0 3 6 (-110324860391599) true = box17501_2_gram0_right := by decide +kernel

private def box17501_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_2_gram0_left.bind (run row17501Orientation.signs 1 0x3260))).map Grid.toRows)
private def box17501_2_gram1_run0 : Option (Grid 12) := box17501_2_gram1_run0Rows.map Grid.ofRows
private theorem box17501_2_gram1_run0_eq : (box17501_2_gram0_left.bind (run row17501Orientation.signs 1 0x3260)) = box17501_2_gram1_run0 := by decide +kernel

private theorem box17501_2_gram1_run : box17501_2_gram0_left.bind (run row17501Orientation.signs 1 0x3260) = box17501_2_gram1_run0 :=
  box17501_2_gram1_run0_eq

private def box17501_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_2_gram1_run0 0 0 2 3 (77747045627367) false).map Grid.toRows)
private def box17501_2_gram1_left : Option (Grid 12) := box17501_2_gram1_leftRows.map Grid.ofRows
private theorem box17501_2_gram1_left_eq : splitChild? row17501Orientation.signs box17501_2_gram1_run0 0 0 2 3 (77747045627367) false = box17501_2_gram1_left := by decide +kernel

private def box17501_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_2_gram1_run0 0 0 2 3 (77747045627367) true).map Grid.toRows)
private def box17501_2_gram1_right : Option (Grid 12) := box17501_2_gram1_rightRows.map Grid.ofRows
private theorem box17501_2_gram1_right_eq : splitChild? row17501Orientation.signs box17501_2_gram1_run0 0 0 2 3 (77747045627367) true = box17501_2_gram1_right := by decide +kernel

private theorem box17501_2_gram2_run : box17501_2_gram1_left.bind (run row17501Orientation.signs 0 0x0) = box17501_2_gram1_left :=
  run_from_zero row17501Orientation.signs 0 box17501_2_gram1_left

private def box17501_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_2_gram1_left 0 0 3 6 (-157610525625456) false).map Grid.toRows)
private def box17501_2_gram2_left : Option (Grid 12) := box17501_2_gram2_leftRows.map Grid.ofRows
private theorem box17501_2_gram2_left_eq : splitChild? row17501Orientation.signs box17501_2_gram1_left 0 0 3 6 (-157610525625456) false = box17501_2_gram2_left := by decide +kernel

private def box17501_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_2_gram1_left 0 0 3 6 (-157610525625456) true).map Grid.toRows)
private def box17501_2_gram2_right : Option (Grid 12) := box17501_2_gram2_rightRows.map Grid.ofRows
private theorem box17501_2_gram2_right_eq : splitChild? row17501Orientation.signs box17501_2_gram1_left 0 0 3 6 (-157610525625456) true = box17501_2_gram2_right := by decide +kernel

private theorem box17501_2_gram3_run : box17501_2_gram2_left.bind (run row17501Orientation.signs 0 0x0) = box17501_2_gram2_left :=
  run_from_zero row17501Orientation.signs 0 box17501_2_gram2_left

private def box17501_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_2_gram2_left 0 0 2 3 (46750287775626) false).map Grid.toRows)
private def box17501_2_gram3_left : Option (Grid 12) := box17501_2_gram3_leftRows.map Grid.ofRows
private theorem box17501_2_gram3_left_eq : splitChild? row17501Orientation.signs box17501_2_gram2_left 0 0 2 3 (46750287775626) false = box17501_2_gram3_left := by decide +kernel

private def box17501_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_2_gram2_left 0 0 2 3 (46750287775626) true).map Grid.toRows)
private def box17501_2_gram3_right : Option (Grid 12) := box17501_2_gram3_rightRows.map Grid.ofRows
private theorem box17501_2_gram3_right_eq : splitChild? row17501Orientation.signs box17501_2_gram2_left 0 0 2 3 (46750287775626) true = box17501_2_gram3_right := by decide +kernel

private def box17501_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_2_gram3_left.bind (run row17501Orientation.signs 5 0x53628132b28121307320))).map Grid.toRows)
private def box17501_2_gram4_run0 : Option (Grid 12) := box17501_2_gram4_run0Rows.map Grid.ofRows
private theorem box17501_2_gram4_run0_eq : (box17501_2_gram3_left.bind (run row17501Orientation.signs 5 0x53628132b28121307320)) = box17501_2_gram4_run0 := by decide +kernel

private theorem box17501_2_gram4_run : box17501_2_gram3_left.bind (run row17501Orientation.signs 5 0x53628132b28121307320) = box17501_2_gram4_run0 :=
  box17501_2_gram4_run0_eq

private def box17501_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_2_gram4_run0 0 0 3 6 (-181253358242384) false).map Grid.toRows)
private def box17501_2_gram4_left : Option (Grid 12) := box17501_2_gram4_leftRows.map Grid.ofRows
private theorem box17501_2_gram4_left_eq : splitChild? row17501Orientation.signs box17501_2_gram4_run0 0 0 3 6 (-181253358242384) false = box17501_2_gram4_left := by decide +kernel

private def box17501_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_2_gram4_run0 0 0 3 6 (-181253358242384) true).map Grid.toRows)
private def box17501_2_gram4_right : Option (Grid 12) := box17501_2_gram4_rightRows.map Grid.ofRows
private theorem box17501_2_gram4_right_eq : splitChild? row17501Orientation.signs box17501_2_gram4_run0 0 0 3 6 (-181253358242384) true = box17501_2_gram4_right := by decide +kernel

private def box17501_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_2_gram4_left.bind (run row17501Orientation.signs 1 0x9630))).map Grid.toRows)
private def box17501_2_gram5_run0 : Option (Grid 12) := box17501_2_gram5_run0Rows.map Grid.ofRows
private theorem box17501_2_gram5_run0_eq : (box17501_2_gram4_left.bind (run row17501Orientation.signs 1 0x9630)) = box17501_2_gram5_run0 := by decide +kernel

private theorem box17501_2_gram5_run : box17501_2_gram4_left.bind (run row17501Orientation.signs 1 0x9630) = box17501_2_gram5_run0 :=
  box17501_2_gram5_run0_eq

def box17501_2_gram5 : Tree 12 := .close 1 0x9630
private theorem box17501_2_gram5_checked : box17501_2_gram5.checkToFrom row17501Orientation.signs (fun _ => false) box17501_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box17501_2_gram5_run (by decide +kernel)

private def box17501_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_2_gram4_right.bind (run row17501Orientation.signs 9 0xb287739587b2b28753868795859680939863))).map Grid.toRows)
private def box17501_2_gram6_run0 : Option (Grid 12) := box17501_2_gram6_run0Rows.map Grid.ofRows
private theorem box17501_2_gram6_run0_eq : (box17501_2_gram4_right.bind (run row17501Orientation.signs 9 0xb287739587b2b28753868795859680939863)) = box17501_2_gram6_run0 := by decide +kernel

private theorem box17501_2_gram6_run : box17501_2_gram4_right.bind (run row17501Orientation.signs 9 0xb287739587b2b28753868795859680939863) = box17501_2_gram6_run0 :=
  box17501_2_gram6_run0_eq

private def box17501_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_2_gram6_run0 0 0 2 3 (31251908849756) false).map Grid.toRows)
private def box17501_2_gram6_left : Option (Grid 12) := box17501_2_gram6_leftRows.map Grid.ofRows
private theorem box17501_2_gram6_left_eq : splitChild? row17501Orientation.signs box17501_2_gram6_run0 0 0 2 3 (31251908849756) false = box17501_2_gram6_left := by decide +kernel

private def box17501_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_2_gram6_run0 0 0 2 3 (31251908849756) true).map Grid.toRows)
private def box17501_2_gram6_right : Option (Grid 12) := box17501_2_gram6_rightRows.map Grid.ofRows
private theorem box17501_2_gram6_right_eq : splitChild? row17501Orientation.signs box17501_2_gram6_run0 0 0 2 3 (31251908849756) true = box17501_2_gram6_right := by decide +kernel

private def box17501_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_2_gram6_left.bind (run row17501Orientation.signs 9 0x32b77395b283b382b3725362b28121307320))).map Grid.toRows)
private def box17501_2_gram7_run0 : Option (Grid 12) := box17501_2_gram7_run0Rows.map Grid.ofRows
private theorem box17501_2_gram7_run0_eq : (box17501_2_gram6_left.bind (run row17501Orientation.signs 9 0x32b77395b283b382b3725362b28121307320)) = box17501_2_gram7_run0 := by decide +kernel

private theorem box17501_2_gram7_run : box17501_2_gram6_left.bind (run row17501Orientation.signs 9 0x32b77395b283b382b3725362b28121307320) = box17501_2_gram7_run0 :=
  box17501_2_gram7_run0_eq

def box17501_2_gram7 : Tree 12 := .close 9 0x32b77395b283b382b3725362b28121307320
private theorem box17501_2_gram7_checked : box17501_2_gram7.checkToFrom row17501Orientation.signs (fun _ => false) box17501_2_gram6_left = true :=
  Tree.checkToFrom_close_eq box17501_2_gram7_run (by decide +kernel)

private def box17501_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_2_gram6_right.bind (run row17501Orientation.signs 11 0xb07373b270b2b382b082b372b0728032b28182302130))).map Grid.toRows)
private def box17501_2_gram8_run0 : Option (Grid 12) := box17501_2_gram8_run0Rows.map Grid.ofRows
private theorem box17501_2_gram8_run0_eq : (box17501_2_gram6_right.bind (run row17501Orientation.signs 11 0xb07373b270b2b382b082b372b0728032b28182302130)) = box17501_2_gram8_run0 := by decide +kernel

private theorem box17501_2_gram8_run : box17501_2_gram6_right.bind (run row17501Orientation.signs 11 0xb07373b270b2b382b082b372b0728032b28182302130) = box17501_2_gram8_run0 :=
  box17501_2_gram8_run0_eq

def box17501_2_gram8 : Tree 12 := .close 11 0xb07373b270b2b382b082b372b0728032b28182302130
private theorem box17501_2_gram8_checked : box17501_2_gram8.checkToFrom row17501Orientation.signs (fun _ => false) box17501_2_gram6_right = true :=
  Tree.checkToFrom_close_eq box17501_2_gram8_run (by decide +kernel)

def box17501_2_gram6 : Tree 12 := .split 9 0xb287739587b2b28753868795859680939863 2 3 (31251908849756) box17501_2_gram7 box17501_2_gram8
private theorem box17501_2_gram6_checked : box17501_2_gram6.checkToFrom row17501Orientation.signs (fun _ => false) box17501_2_gram4_right = true :=
  Tree.checkToFrom_split_eq box17501_2_gram6_run box17501_2_gram6_left_eq box17501_2_gram6_right_eq box17501_2_gram7_checked box17501_2_gram8_checked

def box17501_2_gram4 : Tree 12 := .split 5 0x53628132b28121307320 3 6 (-181253358242384) box17501_2_gram5 box17501_2_gram6
private theorem box17501_2_gram4_checked : box17501_2_gram4.checkToFrom row17501Orientation.signs (fun _ => false) box17501_2_gram3_left = true :=
  Tree.checkToFrom_split_eq box17501_2_gram4_run box17501_2_gram4_left_eq box17501_2_gram4_right_eq box17501_2_gram5_checked box17501_2_gram6_checked

private def box17501_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_2_gram3_right.bind (run row17501Orientation.signs 1 0x6032))).map Grid.toRows)
private def box17501_2_gram9_run0 : Option (Grid 12) := box17501_2_gram9_run0Rows.map Grid.ofRows
private theorem box17501_2_gram9_run0_eq : (box17501_2_gram3_right.bind (run row17501Orientation.signs 1 0x6032)) = box17501_2_gram9_run0 := by decide +kernel

private theorem box17501_2_gram9_run : box17501_2_gram3_right.bind (run row17501Orientation.signs 1 0x6032) = box17501_2_gram9_run0 :=
  box17501_2_gram9_run0_eq

def box17501_2_gram9 : Tree 12 := .close 1 0x6032
private theorem box17501_2_gram9_checked : box17501_2_gram9.checkToFrom row17501Orientation.signs (fun _ => false) box17501_2_gram3_right = true :=
  Tree.checkToFrom_close_eq box17501_2_gram9_run (by decide +kernel)

def box17501_2_gram3 : Tree 12 := .split 0 0x0 2 3 (46750287775626) box17501_2_gram4 box17501_2_gram9
private theorem box17501_2_gram3_checked : box17501_2_gram3.checkToFrom row17501Orientation.signs (fun _ => false) box17501_2_gram2_left = true :=
  Tree.checkToFrom_split_eq box17501_2_gram3_run box17501_2_gram3_left_eq box17501_2_gram3_right_eq box17501_2_gram4_checked box17501_2_gram9_checked

private theorem box17501_2_gram10_run : box17501_2_gram2_right.bind (run row17501Orientation.signs 0 0x0) = box17501_2_gram2_right :=
  run_from_zero row17501Orientation.signs 0 box17501_2_gram2_right

private def box17501_2_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_2_gram2_right 0 0 2 3 (46750287775626) false).map Grid.toRows)
private def box17501_2_gram10_left : Option (Grid 12) := box17501_2_gram10_leftRows.map Grid.ofRows
private theorem box17501_2_gram10_left_eq : splitChild? row17501Orientation.signs box17501_2_gram2_right 0 0 2 3 (46750287775626) false = box17501_2_gram10_left := by decide +kernel

private def box17501_2_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_2_gram2_right 0 0 2 3 (46750287775626) true).map Grid.toRows)
private def box17501_2_gram10_right : Option (Grid 12) := box17501_2_gram10_rightRows.map Grid.ofRows
private theorem box17501_2_gram10_right_eq : splitChild? row17501Orientation.signs box17501_2_gram2_right 0 0 2 3 (46750287775626) true = box17501_2_gram10_right := by decide +kernel

private def box17501_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_2_gram10_left.bind (run row17501Orientation.signs 4 0xb287213073205320))).map Grid.toRows)
private def box17501_2_gram11_run0 : Option (Grid 12) := box17501_2_gram11_run0Rows.map Grid.ofRows
private theorem box17501_2_gram11_run0_eq : (box17501_2_gram10_left.bind (run row17501Orientation.signs 4 0xb287213073205320)) = box17501_2_gram11_run0 := by decide +kernel

private theorem box17501_2_gram11_run : box17501_2_gram10_left.bind (run row17501Orientation.signs 4 0xb287213073205320) = box17501_2_gram11_run0 :=
  box17501_2_gram11_run0_eq

private def box17501_2_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_2_gram11_run0 0 0 3 6 (-133967693008528) false).map Grid.toRows)
private def box17501_2_gram11_left : Option (Grid 12) := box17501_2_gram11_leftRows.map Grid.ofRows
private theorem box17501_2_gram11_left_eq : splitChild? row17501Orientation.signs box17501_2_gram11_run0 0 0 3 6 (-133967693008528) false = box17501_2_gram11_left := by decide +kernel

private def box17501_2_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_2_gram11_run0 0 0 3 6 (-133967693008528) true).map Grid.toRows)
private def box17501_2_gram11_right : Option (Grid 12) := box17501_2_gram11_rightRows.map Grid.ofRows
private theorem box17501_2_gram11_right_eq : splitChild? row17501Orientation.signs box17501_2_gram11_run0 0 0 3 6 (-133967693008528) true = box17501_2_gram11_right := by decide +kernel

private def box17501_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_2_gram11_left.bind (run row17501Orientation.signs 6 0x538673958596538698635362))).map Grid.toRows)
private def box17501_2_gram12_run0 : Option (Grid 12) := box17501_2_gram12_run0Rows.map Grid.ofRows
private theorem box17501_2_gram12_run0_eq : (box17501_2_gram11_left.bind (run row17501Orientation.signs 6 0x538673958596538698635362)) = box17501_2_gram12_run0 := by decide +kernel

private theorem box17501_2_gram12_run : box17501_2_gram11_left.bind (run row17501Orientation.signs 6 0x538673958596538698635362) = box17501_2_gram12_run0 :=
  box17501_2_gram12_run0_eq

private def box17501_2_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_2_gram12_run0 0 0 2 3 (31251908849756) false).map Grid.toRows)
private def box17501_2_gram12_left : Option (Grid 12) := box17501_2_gram12_leftRows.map Grid.ofRows
private theorem box17501_2_gram12_left_eq : splitChild? row17501Orientation.signs box17501_2_gram12_run0 0 0 2 3 (31251908849756) false = box17501_2_gram12_left := by decide +kernel

private def box17501_2_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_2_gram12_run0 0 0 2 3 (31251908849756) true).map Grid.toRows)
private def box17501_2_gram12_right : Option (Grid 12) := box17501_2_gram12_rightRows.map Grid.ofRows
private theorem box17501_2_gram12_right_eq : splitChild? row17501Orientation.signs box17501_2_gram12_run0 0 0 2 3 (31251908849756) true = box17501_2_gram12_right := by decide +kernel

private def box17501_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_2_gram12_left.bind (run row17501Orientation.signs 12 0x96839873738287b17120739587b2536281327132b2812130))).map Grid.toRows)
private def box17501_2_gram13_run0 : Option (Grid 12) := box17501_2_gram13_run0Rows.map Grid.ofRows
private theorem box17501_2_gram13_run0_eq : (box17501_2_gram12_left.bind (run row17501Orientation.signs 12 0x96839873738287b17120739587b2536281327132b2812130)) = box17501_2_gram13_run0 := by decide +kernel

private theorem box17501_2_gram13_run : box17501_2_gram12_left.bind (run row17501Orientation.signs 12 0x96839873738287b17120739587b2536281327132b2812130) = box17501_2_gram13_run0 :=
  box17501_2_gram13_run0_eq

def box17501_2_gram13 : Tree 12 := .close 12 0x96839873738287b17120739587b2536281327132b2812130
private theorem box17501_2_gram13_checked : box17501_2_gram13.checkToFrom row17501Orientation.signs (fun _ => false) box17501_2_gram12_left = true :=
  Tree.checkToFrom_close_eq box17501_2_gram13_run (by decide +kernel)

private def box17501_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_2_gram12_right.bind (run row17501Orientation.signs 19 0xb972976276b1b981b681b2818261923171206193b983928391828132713261329231b3212130))).map Grid.toRows)
private def box17501_2_gram14_run0 : Option (Grid 12) := box17501_2_gram14_run0Rows.map Grid.ofRows
private theorem box17501_2_gram14_run0_eq : (box17501_2_gram12_right.bind (run row17501Orientation.signs 19 0xb972976276b1b981b681b2818261923171206193b983928391828132713261329231b3212130)) = box17501_2_gram14_run0 := by decide +kernel

private theorem box17501_2_gram14_run : box17501_2_gram12_right.bind (run row17501Orientation.signs 19 0xb972976276b1b981b681b2818261923171206193b983928391828132713261329231b3212130) = box17501_2_gram14_run0 :=
  box17501_2_gram14_run0_eq

def box17501_2_gram14 : Tree 12 := .close 19 0xb972976276b1b981b681b2818261923171206193b983928391828132713261329231b3212130
private theorem box17501_2_gram14_checked : box17501_2_gram14.checkToFrom row17501Orientation.signs (fun _ => false) box17501_2_gram12_right = true :=
  Tree.checkToFrom_close_eq box17501_2_gram14_run (by decide +kernel)

def box17501_2_gram12 : Tree 12 := .split 6 0x538673958596538698635362 2 3 (31251908849756) box17501_2_gram13 box17501_2_gram14
private theorem box17501_2_gram12_checked : box17501_2_gram12.checkToFrom row17501Orientation.signs (fun _ => false) box17501_2_gram11_left = true :=
  Tree.checkToFrom_split_eq box17501_2_gram12_run box17501_2_gram12_left_eq box17501_2_gram12_right_eq box17501_2_gram13_checked box17501_2_gram14_checked

private def box17501_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_2_gram11_right.bind (run row17501Orientation.signs 32 0x975373b2b3827382b2812130532032b7b2a7ba95a25387b2b3827382b972b5325032b981b2819180b2878296a3957395b983928387b2b38253628132b281b28782965386926387b281328032b2818596829692839863))).map Grid.toRows)
private def box17501_2_gram15_run0 : Option (Grid 12) := box17501_2_gram15_run0Rows.map Grid.ofRows
private theorem box17501_2_gram15_run0_eq : (box17501_2_gram11_right.bind (run row17501Orientation.signs 32 0x975373b2b3827382b2812130532032b7b2a7ba95a25387b2b3827382b972b5325032b981b2819180b2878296a3957395b983928387b2b38253628132b281b28782965386926387b281328032b2818596829692839863)) = box17501_2_gram15_run0 := by decide +kernel

private def box17501_2_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_2_gram15_run0.bind (run row17501Orientation.signs 11 0x975373b2b3827382b2812130532032b7b2a7ba95a253))).map Grid.toRows)
private def box17501_2_gram15_run32 : Option (Grid 12) := box17501_2_gram15_run32Rows.map Grid.ofRows
private theorem box17501_2_gram15_run32_eq : (box17501_2_gram15_run0.bind (run row17501Orientation.signs 11 0x975373b2b3827382b2812130532032b7b2a7ba95a253)) = box17501_2_gram15_run32 := by decide +kernel

private theorem box17501_2_gram15_run : box17501_2_gram11_right.bind (run row17501Orientation.signs 43 0x975373b2b3827382b2812130532032b7b2a7ba95a25387b2b3827382b972b5325032b981b2819180b2878296a3957395b983928387b2b38253628132b281b28782965386926387b281328032b2818596829692839863) = box17501_2_gram15_run32 :=
  run_from_eq row17501Orientation.signs 32 11 0x975373b2b3827382b2812130532032b7b2a7ba95a25387b2b3827382b972b5325032b981b2819180b2878296a3957395b983928387b2b38253628132b281b28782965386926387b281328032b2818596829692839863 box17501_2_gram15_run0_eq (box17501_2_gram15_run32_eq)

def box17501_2_gram15 : Tree 12 := .close 43 0x975373b2b3827382b2812130532032b7b2a7ba95a25387b2b3827382b972b5325032b981b2819180b2878296a3957395b983928387b2b38253628132b281b28782965386926387b281328032b2818596829692839863
private theorem box17501_2_gram15_checked : box17501_2_gram15.checkToFrom row17501Orientation.signs (fun _ => false) box17501_2_gram11_right = true :=
  Tree.checkToFrom_close_eq box17501_2_gram15_run (by decide +kernel)

def box17501_2_gram11 : Tree 12 := .split 4 0xb287213073205320 3 6 (-133967693008528) box17501_2_gram12 box17501_2_gram15
private theorem box17501_2_gram11_checked : box17501_2_gram11.checkToFrom row17501Orientation.signs (fun _ => false) box17501_2_gram10_left = true :=
  Tree.checkToFrom_split_eq box17501_2_gram11_run box17501_2_gram11_left_eq box17501_2_gram11_right_eq box17501_2_gram12_checked box17501_2_gram15_checked

private def box17501_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_2_gram10_right.bind (run row17501Orientation.signs 6 0x304140212130324143212130))).map Grid.toRows)
private def box17501_2_gram16_run0 : Option (Grid 12) := box17501_2_gram16_run0Rows.map Grid.ofRows
private theorem box17501_2_gram16_run0_eq : (box17501_2_gram10_right.bind (run row17501Orientation.signs 6 0x304140212130324143212130)) = box17501_2_gram16_run0 := by decide +kernel

private theorem box17501_2_gram16_run : box17501_2_gram10_right.bind (run row17501Orientation.signs 6 0x304140212130324143212130) = box17501_2_gram16_run0 :=
  box17501_2_gram16_run0_eq

def box17501_2_gram16 : Tree 12 := .close 6 0x304140212130324143212130
private theorem box17501_2_gram16_checked : box17501_2_gram16.checkToFrom row17501Orientation.signs (fun _ => false) box17501_2_gram10_right = true :=
  Tree.checkToFrom_close_eq box17501_2_gram16_run (by decide +kernel)

def box17501_2_gram10 : Tree 12 := .split 0 0x0 2 3 (46750287775626) box17501_2_gram11 box17501_2_gram16
private theorem box17501_2_gram10_checked : box17501_2_gram10.checkToFrom row17501Orientation.signs (fun _ => false) box17501_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box17501_2_gram10_run box17501_2_gram10_left_eq box17501_2_gram10_right_eq box17501_2_gram11_checked box17501_2_gram16_checked

def box17501_2_gram2 : Tree 12 := .split 0 0x0 3 6 (-157610525625456) box17501_2_gram3 box17501_2_gram10
private theorem box17501_2_gram2_checked : box17501_2_gram2.checkToFrom row17501Orientation.signs (fun _ => false) box17501_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box17501_2_gram2_run box17501_2_gram2_left_eq box17501_2_gram2_right_eq box17501_2_gram3_checked box17501_2_gram10_checked

private def box17501_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_2_gram1_right.bind (run row17501Orientation.signs 4 0x3241432121304320))).map Grid.toRows)
private def box17501_2_gram17_run0 : Option (Grid 12) := box17501_2_gram17_run0Rows.map Grid.ofRows
private theorem box17501_2_gram17_run0_eq : (box17501_2_gram1_right.bind (run row17501Orientation.signs 4 0x3241432121304320)) = box17501_2_gram17_run0 := by decide +kernel

private theorem box17501_2_gram17_run : box17501_2_gram1_right.bind (run row17501Orientation.signs 4 0x3241432121304320) = box17501_2_gram17_run0 :=
  box17501_2_gram17_run0_eq

def box17501_2_gram17 : Tree 12 := .close 4 0x3241432121304320
private theorem box17501_2_gram17_checked : box17501_2_gram17.checkToFrom row17501Orientation.signs (fun _ => false) box17501_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box17501_2_gram17_run (by decide +kernel)

def box17501_2_gram1 : Tree 12 := .split 1 0x3260 2 3 (77747045627367) box17501_2_gram2 box17501_2_gram17
private theorem box17501_2_gram1_checked : box17501_2_gram1.checkToFrom row17501Orientation.signs (fun _ => false) box17501_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box17501_2_gram1_run box17501_2_gram1_left_eq box17501_2_gram1_right_eq box17501_2_gram2_checked box17501_2_gram17_checked

private def box17501_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_2_gram0_right.bind (run row17501Orientation.signs 4 0x5396809661839863))).map Grid.toRows)
private def box17501_2_gram18_run0 : Option (Grid 12) := box17501_2_gram18_run0Rows.map Grid.ofRows
private theorem box17501_2_gram18_run0_eq : (box17501_2_gram0_right.bind (run row17501Orientation.signs 4 0x5396809661839863)) = box17501_2_gram18_run0 := by decide +kernel

private theorem box17501_2_gram18_run : box17501_2_gram0_right.bind (run row17501Orientation.signs 4 0x5396809661839863) = box17501_2_gram18_run0 :=
  box17501_2_gram18_run0_eq

private def box17501_2_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_2_gram18_run0 0 0 2 3 (75025762744702) false).map Grid.toRows)
private def box17501_2_gram18_left : Option (Grid 12) := box17501_2_gram18_leftRows.map Grid.ofRows
private theorem box17501_2_gram18_left_eq : splitChild? row17501Orientation.signs box17501_2_gram18_run0 0 0 2 3 (75025762744702) false = box17501_2_gram18_left := by decide +kernel

private def box17501_2_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_2_gram18_run0 0 0 2 3 (75025762744702) true).map Grid.toRows)
private def box17501_2_gram18_right : Option (Grid 12) := box17501_2_gram18_rightRows.map Grid.ofRows
private theorem box17501_2_gram18_right_eq : splitChild? row17501Orientation.signs box17501_2_gram18_run0 0 0 2 3 (75025762744702) true = box17501_2_gram18_right := by decide +kernel

private def box17501_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_2_gram18_left.bind (run row17501Orientation.signs 2 0x61202130))).map Grid.toRows)
private def box17501_2_gram19_run0 : Option (Grid 12) := box17501_2_gram19_run0Rows.map Grid.ofRows
private theorem box17501_2_gram19_run0_eq : (box17501_2_gram18_left.bind (run row17501Orientation.signs 2 0x61202130)) = box17501_2_gram19_run0 := by decide +kernel

private theorem box17501_2_gram19_run : box17501_2_gram18_left.bind (run row17501Orientation.signs 2 0x61202130) = box17501_2_gram19_run0 :=
  box17501_2_gram19_run0_eq

private def box17501_2_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_2_gram19_run0 0 0 3 6 (-64636922813661) false).map Grid.toRows)
private def box17501_2_gram19_left : Option (Grid 12) := box17501_2_gram19_leftRows.map Grid.ofRows
private theorem box17501_2_gram19_left_eq : splitChild? row17501Orientation.signs box17501_2_gram19_run0 0 0 3 6 (-64636922813661) false = box17501_2_gram19_left := by decide +kernel

private def box17501_2_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_2_gram19_run0 0 0 3 6 (-64636922813661) true).map Grid.toRows)
private def box17501_2_gram19_right : Option (Grid 12) := box17501_2_gram19_rightRows.map Grid.ofRows
private theorem box17501_2_gram19_right_eq : splitChild? row17501Orientation.signs box17501_2_gram19_run0 0 0 3 6 (-64636922813661) true = box17501_2_gram19_right := by decide +kernel

private def box17501_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_2_gram19_left.bind (run row17501Orientation.signs 2 0x80969863))).map Grid.toRows)
private def box17501_2_gram20_run0 : Option (Grid 12) := box17501_2_gram20_run0Rows.map Grid.ofRows
private theorem box17501_2_gram20_run0_eq : (box17501_2_gram19_left.bind (run row17501Orientation.signs 2 0x80969863)) = box17501_2_gram20_run0 := by decide +kernel

private theorem box17501_2_gram20_run : box17501_2_gram19_left.bind (run row17501Orientation.signs 2 0x80969863) = box17501_2_gram20_run0 :=
  box17501_2_gram20_run0_eq

private def box17501_2_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_2_gram20_run0 0 0 2 3 (45389646334294) false).map Grid.toRows)
private def box17501_2_gram20_left : Option (Grid 12) := box17501_2_gram20_leftRows.map Grid.ofRows
private theorem box17501_2_gram20_left_eq : splitChild? row17501Orientation.signs box17501_2_gram20_run0 0 0 2 3 (45389646334294) false = box17501_2_gram20_left := by decide +kernel

private def box17501_2_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_2_gram20_run0 0 0 2 3 (45389646334294) true).map Grid.toRows)
private def box17501_2_gram20_right : Option (Grid 12) := box17501_2_gram20_rightRows.map Grid.ofRows
private theorem box17501_2_gram20_right_eq : splitChild? row17501Orientation.signs box17501_2_gram20_run0 0 0 2 3 (45389646334294) true = box17501_2_gram20_right := by decide +kernel

private def box17501_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_2_gram20_left.bind (run row17501Orientation.signs 21 0x803232512160613051305062618082306083806351826352853250328096908353628132803221305320))).map Grid.toRows)
private def box17501_2_gram21_run0 : Option (Grid 12) := box17501_2_gram21_run0Rows.map Grid.ofRows
private theorem box17501_2_gram21_run0_eq : (box17501_2_gram20_left.bind (run row17501Orientation.signs 21 0x803232512160613051305062618082306083806351826352853250328096908353628132803221305320)) = box17501_2_gram21_run0 := by decide +kernel

private theorem box17501_2_gram21_run : box17501_2_gram20_left.bind (run row17501Orientation.signs 21 0x803232512160613051305062618082306083806351826352853250328096908353628132803221305320) = box17501_2_gram21_run0 :=
  box17501_2_gram21_run0_eq

def box17501_2_gram21 : Tree 12 := .close 21 0x803232512160613051305062618082306083806351826352853250328096908353628132803221305320
private theorem box17501_2_gram21_checked : box17501_2_gram21.checkToFrom row17501Orientation.signs (fun _ => false) box17501_2_gram20_left = true :=
  Tree.checkToFrom_close_eq box17501_2_gram21_run (by decide +kernel)

private def box17501_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_2_gram20_right.bind (run row17501Orientation.signs 1 0x8230))).map Grid.toRows)
private def box17501_2_gram22_run0 : Option (Grid 12) := box17501_2_gram22_run0Rows.map Grid.ofRows
private theorem box17501_2_gram22_run0_eq : (box17501_2_gram20_right.bind (run row17501Orientation.signs 1 0x8230)) = box17501_2_gram22_run0 := by decide +kernel

private theorem box17501_2_gram22_run : box17501_2_gram20_right.bind (run row17501Orientation.signs 1 0x8230) = box17501_2_gram22_run0 :=
  box17501_2_gram22_run0_eq

def box17501_2_gram22 : Tree 12 := .close 1 0x8230
private theorem box17501_2_gram22_checked : box17501_2_gram22.checkToFrom row17501Orientation.signs (fun _ => false) box17501_2_gram20_right = true :=
  Tree.checkToFrom_close_eq box17501_2_gram22_run (by decide +kernel)

def box17501_2_gram20 : Tree 12 := .split 2 0x80969863 2 3 (45389646334294) box17501_2_gram21 box17501_2_gram22
private theorem box17501_2_gram20_checked : box17501_2_gram20.checkToFrom row17501Orientation.signs (fun _ => false) box17501_2_gram19_left = true :=
  Tree.checkToFrom_split_eq box17501_2_gram20_run box17501_2_gram20_left_eq box17501_2_gram20_right_eq box17501_2_gram21_checked box17501_2_gram22_checked

private def box17501_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_2_gram19_right.bind (run row17501Orientation.signs 2 0x60316130))).map Grid.toRows)
private def box17501_2_gram23_run0 : Option (Grid 12) := box17501_2_gram23_run0Rows.map Grid.ofRows
private theorem box17501_2_gram23_run0_eq : (box17501_2_gram19_right.bind (run row17501Orientation.signs 2 0x60316130)) = box17501_2_gram23_run0 := by decide +kernel

private theorem box17501_2_gram23_run : box17501_2_gram19_right.bind (run row17501Orientation.signs 2 0x60316130) = box17501_2_gram23_run0 :=
  box17501_2_gram23_run0_eq

def box17501_2_gram23 : Tree 12 := .close 2 0x60316130
private theorem box17501_2_gram23_checked : box17501_2_gram23.checkToFrom row17501Orientation.signs (fun _ => false) box17501_2_gram19_right = true :=
  Tree.checkToFrom_close_eq box17501_2_gram23_run (by decide +kernel)

def box17501_2_gram19 : Tree 12 := .split 2 0x61202130 3 6 (-64636922813661) box17501_2_gram20 box17501_2_gram23
private theorem box17501_2_gram19_checked : box17501_2_gram19.checkToFrom row17501Orientation.signs (fun _ => false) box17501_2_gram18_left = true :=
  Tree.checkToFrom_split_eq box17501_2_gram19_run box17501_2_gram19_left_eq box17501_2_gram19_right_eq box17501_2_gram20_checked box17501_2_gram23_checked

private def box17501_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_2_gram18_right.bind (run row17501Orientation.signs 1 0x8230))).map Grid.toRows)
private def box17501_2_gram24_run0 : Option (Grid 12) := box17501_2_gram24_run0Rows.map Grid.ofRows
private theorem box17501_2_gram24_run0_eq : (box17501_2_gram18_right.bind (run row17501Orientation.signs 1 0x8230)) = box17501_2_gram24_run0 := by decide +kernel

private theorem box17501_2_gram24_run : box17501_2_gram18_right.bind (run row17501Orientation.signs 1 0x8230) = box17501_2_gram24_run0 :=
  box17501_2_gram24_run0_eq

def box17501_2_gram24 : Tree 12 := .close 1 0x8230
private theorem box17501_2_gram24_checked : box17501_2_gram24.checkToFrom row17501Orientation.signs (fun _ => false) box17501_2_gram18_right = true :=
  Tree.checkToFrom_close_eq box17501_2_gram24_run (by decide +kernel)

def box17501_2_gram18 : Tree 12 := .split 4 0x5396809661839863 2 3 (75025762744702) box17501_2_gram19 box17501_2_gram24
private theorem box17501_2_gram18_checked : box17501_2_gram18.checkToFrom row17501Orientation.signs (fun _ => false) box17501_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box17501_2_gram18_run box17501_2_gram18_left_eq box17501_2_gram18_right_eq box17501_2_gram19_checked box17501_2_gram24_checked

def box17501_2_gram0 : Tree 12 := .split 4 0x709597a542654031 3 6 (-110324860391599) box17501_2_gram1 box17501_2_gram18
private theorem box17501_2_gram0_checked : box17501_2_gram0.checkToFrom row17501Orientation.signs (fun _ => false) box17501_2_start = true :=
  Tree.checkToFrom_split_eq box17501_2_gram0_run box17501_2_gram0_left_eq box17501_2_gram0_right_eq box17501_2_gram1_checked box17501_2_gram18_checked

def box17501_2 : CoherenceTree 12 := .box box17501_2_gram0

theorem box17501_2_checked : box17501_2.withAngles row17501Pattern row17501Orientation.signs row17501Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17501Pattern) (s := row17501Orientation.signs) (cuts := row17501Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box17501_2_gram0)
    box17501_2_start_eq box17501_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
