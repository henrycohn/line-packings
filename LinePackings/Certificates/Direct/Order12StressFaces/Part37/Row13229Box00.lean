module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13229Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13229Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13229 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13229_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13229Pattern row13229Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box13229_0_start : Option (Grid 12) := box13229_0_startRows.map Grid.ofRows
private theorem box13229_0_start_eq : (some (angleStart row13229Pattern row13229Cuts (203787883138514, 204157319045446))) = box13229_0_start := by decide +kernel

private def box13229_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_0_start.bind (run row13229Orientation.signs 14 0xa2962130321092a6a2962130321092a6a29661a4b694a08321303210))).map Grid.toRows)
private def box13229_0_gram0_run0 : Option (Grid 12) := box13229_0_gram0_run0Rows.map Grid.ofRows
private theorem box13229_0_gram0_run0_eq : (box13229_0_start.bind (run row13229Orientation.signs 14 0xa2962130321092a6a2962130321092a6a29661a4b694a08321303210)) = box13229_0_gram0_run0 := by decide +kernel

private theorem box13229_0_gram0_run : box13229_0_start.bind (run row13229Orientation.signs 14 0xa2962130321092a6a2962130321092a6a29661a4b694a08321303210) = box13229_0_gram0_run0 :=
  box13229_0_gram0_run0_eq

private def box13229_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_0_gram0_run0 0 0 3 10 (-108883598559678) false).map Grid.toRows)
private def box13229_0_gram0_left : Option (Grid 12) := box13229_0_gram0_leftRows.map Grid.ofRows
private theorem box13229_0_gram0_left_eq : splitChild? row13229Orientation.signs box13229_0_gram0_run0 0 0 3 10 (-108883598559678) false = box13229_0_gram0_left := by decide +kernel

private def box13229_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_0_gram0_run0 0 0 3 10 (-108883598559678) true).map Grid.toRows)
private def box13229_0_gram0_right : Option (Grid 12) := box13229_0_gram0_rightRows.map Grid.ofRows
private theorem box13229_0_gram0_right_eq : splitChild? row13229Orientation.signs box13229_0_gram0_run0 0 0 3 10 (-108883598559678) true = box13229_0_gram0_right := by decide +kernel

private def box13229_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_0_gram0_left.bind (run row13229Orientation.signs 3 0xa083ba4343a1))).map Grid.toRows)
private def box13229_0_gram1_run0 : Option (Grid 12) := box13229_0_gram1_run0Rows.map Grid.ofRows
private theorem box13229_0_gram1_run0_eq : (box13229_0_gram0_left.bind (run row13229Orientation.signs 3 0xa083ba4343a1)) = box13229_0_gram1_run0 := by decide +kernel

private theorem box13229_0_gram1_run : box13229_0_gram0_left.bind (run row13229Orientation.signs 3 0xa083ba4343a1) = box13229_0_gram1_run0 :=
  box13229_0_gram1_run0_eq

private def box13229_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_0_gram1_run0 0 0 3 4 (77580387341304) false).map Grid.toRows)
private def box13229_0_gram1_left : Option (Grid 12) := box13229_0_gram1_leftRows.map Grid.ofRows
private theorem box13229_0_gram1_left_eq : splitChild? row13229Orientation.signs box13229_0_gram1_run0 0 0 3 4 (77580387341304) false = box13229_0_gram1_left := by decide +kernel

private def box13229_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_0_gram1_run0 0 0 3 4 (77580387341304) true).map Grid.toRows)
private def box13229_0_gram1_right : Option (Grid 12) := box13229_0_gram1_rightRows.map Grid.ofRows
private theorem box13229_0_gram1_right_eq : splitChild? row13229Orientation.signs box13229_0_gram1_run0 0 0 3 4 (77580387341304) true = box13229_0_gram1_right := by decide +kernel

private def box13229_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_0_gram1_left.bind (run row13229Orientation.signs 2 0xb3a7a394))).map Grid.toRows)
private def box13229_0_gram2_run0 : Option (Grid 12) := box13229_0_gram2_run0Rows.map Grid.ofRows
private theorem box13229_0_gram2_run0_eq : (box13229_0_gram1_left.bind (run row13229Orientation.signs 2 0xb3a7a394)) = box13229_0_gram2_run0 := by decide +kernel

private theorem box13229_0_gram2_run : box13229_0_gram1_left.bind (run row13229Orientation.signs 2 0xb3a7a394) = box13229_0_gram2_run0 :=
  box13229_0_gram2_run0_eq

private def box13229_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_0_gram2_run0 0 0 3 10 (-147102096241198) false).map Grid.toRows)
private def box13229_0_gram2_left : Option (Grid 12) := box13229_0_gram2_leftRows.map Grid.ofRows
private theorem box13229_0_gram2_left_eq : splitChild? row13229Orientation.signs box13229_0_gram2_run0 0 0 3 10 (-147102096241198) false = box13229_0_gram2_left := by decide +kernel

private def box13229_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_0_gram2_run0 0 0 3 10 (-147102096241198) true).map Grid.toRows)
private def box13229_0_gram2_right : Option (Grid 12) := box13229_0_gram2_rightRows.map Grid.ofRows
private theorem box13229_0_gram2_right_eq : splitChild? row13229Orientation.signs box13229_0_gram2_run0 0 0 3 10 (-147102096241198) true = box13229_0_gram2_right := by decide +kernel

private def box13229_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_0_gram2_left.bind (run row13229Orientation.signs 6 0xb3a7ba73b3a763a4a083ba43))).map Grid.toRows)
private def box13229_0_gram3_run0 : Option (Grid 12) := box13229_0_gram3_run0Rows.map Grid.ofRows
private theorem box13229_0_gram3_run0_eq : (box13229_0_gram2_left.bind (run row13229Orientation.signs 6 0xb3a7ba73b3a763a4a083ba43)) = box13229_0_gram3_run0 := by decide +kernel

private theorem box13229_0_gram3_run : box13229_0_gram2_left.bind (run row13229Orientation.signs 6 0xb3a7ba73b3a763a4a083ba43) = box13229_0_gram3_run0 :=
  box13229_0_gram3_run0_eq

private def box13229_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_0_gram3_run0 0 0 3 4 (45595132707607) false).map Grid.toRows)
private def box13229_0_gram3_left : Option (Grid 12) := box13229_0_gram3_leftRows.map Grid.ofRows
private theorem box13229_0_gram3_left_eq : splitChild? row13229Orientation.signs box13229_0_gram3_run0 0 0 3 4 (45595132707607) false = box13229_0_gram3_left := by decide +kernel

private def box13229_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_0_gram3_run0 0 0 3 4 (45595132707607) true).map Grid.toRows)
private def box13229_0_gram3_right : Option (Grid 12) := box13229_0_gram3_rightRows.map Grid.ofRows
private theorem box13229_0_gram3_right_eq : splitChild? row13229Orientation.signs box13229_0_gram3_run0 0 0 3 4 (45595132707607) true = box13229_0_gram3_right := by decide +kernel

private def box13229_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_0_gram3_left.bind (run row13229Orientation.signs 15 0xa23032b992a6a29692b3b9433260b3a76043a03193a463a4a39463944031))).map Grid.toRows)
private def box13229_0_gram4_run0 : Option (Grid 12) := box13229_0_gram4_run0Rows.map Grid.ofRows
private theorem box13229_0_gram4_run0_eq : (box13229_0_gram3_left.bind (run row13229Orientation.signs 15 0xa23032b992a6a29692b3b9433260b3a76043a03193a463a4a39463944031)) = box13229_0_gram4_run0 := by decide +kernel

private theorem box13229_0_gram4_run : box13229_0_gram3_left.bind (run row13229Orientation.signs 15 0xa23032b992a6a29692b3b9433260b3a76043a03193a463a4a39463944031) = box13229_0_gram4_run0 :=
  box13229_0_gram4_run0_eq

def box13229_0_gram4 : Tree 12 := .close 15 0xa23032b992a6a29692b3b9433260b3a76043a03193a463a4a39463944031
private theorem box13229_0_gram4_checked : box13229_0_gram4.checkToFrom row13229Orientation.signs (fun _ => false) box13229_0_gram3_left = true :=
  Tree.checkToFrom_close_eq box13229_0_gram4_run (by decide +kernel)

private def box13229_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_0_gram3_right.bind (run row13229Orientation.signs 8 0x4086869486b3b8a384a3ba43b6434031))).map Grid.toRows)
private def box13229_0_gram5_run0 : Option (Grid 12) := box13229_0_gram5_run0Rows.map Grid.ofRows
private theorem box13229_0_gram5_run0_eq : (box13229_0_gram3_right.bind (run row13229Orientation.signs 8 0x4086869486b3b8a384a3ba43b6434031)) = box13229_0_gram5_run0 := by decide +kernel

private theorem box13229_0_gram5_run : box13229_0_gram3_right.bind (run row13229Orientation.signs 8 0x4086869486b3b8a384a3ba43b6434031) = box13229_0_gram5_run0 :=
  box13229_0_gram5_run0_eq

def box13229_0_gram5 : Tree 12 := .close 8 0x4086869486b3b8a384a3ba43b6434031
private theorem box13229_0_gram5_checked : box13229_0_gram5.checkToFrom row13229Orientation.signs (fun _ => false) box13229_0_gram3_right = true :=
  Tree.checkToFrom_close_eq box13229_0_gram5_run (by decide +kernel)

def box13229_0_gram3 : Tree 12 := .split 6 0xb3a7ba73b3a763a4a083ba43 3 4 (45595132707607) box13229_0_gram4 box13229_0_gram5
private theorem box13229_0_gram3_checked : box13229_0_gram3.checkToFrom row13229Orientation.signs (fun _ => false) box13229_0_gram2_left = true :=
  Tree.checkToFrom_split_eq box13229_0_gram3_run box13229_0_gram3_left_eq box13229_0_gram3_right_eq box13229_0_gram4_checked box13229_0_gram5_checked

private def box13229_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_0_gram2_right.bind (run row13229Orientation.signs 2 0xb07370a3))).map Grid.toRows)
private def box13229_0_gram6_run0 : Option (Grid 12) := box13229_0_gram6_run0Rows.map Grid.ofRows
private theorem box13229_0_gram6_run0_eq : (box13229_0_gram2_right.bind (run row13229Orientation.signs 2 0xb07370a3)) = box13229_0_gram6_run0 := by decide +kernel

private theorem box13229_0_gram6_run : box13229_0_gram2_right.bind (run row13229Orientation.signs 2 0xb07370a3) = box13229_0_gram6_run0 :=
  box13229_0_gram6_run0_eq

private def box13229_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_0_gram6_run0 0 0 3 4 (45595132707607) false).map Grid.toRows)
private def box13229_0_gram6_left : Option (Grid 12) := box13229_0_gram6_leftRows.map Grid.ofRows
private theorem box13229_0_gram6_left_eq : splitChild? row13229Orientation.signs box13229_0_gram6_run0 0 0 3 4 (45595132707607) false = box13229_0_gram6_left := by decide +kernel

private def box13229_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_0_gram6_run0 0 0 3 4 (45595132707607) true).map Grid.toRows)
private def box13229_0_gram6_right : Option (Grid 12) := box13229_0_gram6_rightRows.map Grid.ofRows
private theorem box13229_0_gram6_right_eq : splitChild? row13229Orientation.signs box13229_0_gram6_run0 0 0 3 4 (45595132707607) true = box13229_0_gram6_right := by decide +kernel

private def box13229_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_0_gram6_left.bind (run row13229Orientation.signs 2 0x63944031))).map Grid.toRows)
private def box13229_0_gram7_run0 : Option (Grid 12) := box13229_0_gram7_run0Rows.map Grid.ofRows
private theorem box13229_0_gram7_run0_eq : (box13229_0_gram6_left.bind (run row13229Orientation.signs 2 0x63944031)) = box13229_0_gram7_run0 := by decide +kernel

private theorem box13229_0_gram7_run : box13229_0_gram6_left.bind (run row13229Orientation.signs 2 0x63944031) = box13229_0_gram7_run0 :=
  box13229_0_gram7_run0_eq

private def box13229_0_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_0_gram7_run0 0 0 3 10 (-127992847400438) false).map Grid.toRows)
private def box13229_0_gram7_left : Option (Grid 12) := box13229_0_gram7_leftRows.map Grid.ofRows
private theorem box13229_0_gram7_left_eq : splitChild? row13229Orientation.signs box13229_0_gram7_run0 0 0 3 10 (-127992847400438) false = box13229_0_gram7_left := by decide +kernel

private def box13229_0_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_0_gram7_run0 0 0 3 10 (-127992847400438) true).map Grid.toRows)
private def box13229_0_gram7_right : Option (Grid 12) := box13229_0_gram7_rightRows.map Grid.ofRows
private theorem box13229_0_gram7_right_eq : splitChild? row13229Orientation.signs box13229_0_gram7_run0 0 0 3 10 (-127992847400438) true = box13229_0_gram7_right := by decide +kernel

private def box13229_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_0_gram7_left.bind (run row13229Orientation.signs 3 0xb3a763a4ba43))).map Grid.toRows)
private def box13229_0_gram8_run0 : Option (Grid 12) := box13229_0_gram8_run0Rows.map Grid.ofRows
private theorem box13229_0_gram8_run0_eq : (box13229_0_gram7_left.bind (run row13229Orientation.signs 3 0xb3a763a4ba43)) = box13229_0_gram8_run0 := by decide +kernel

private theorem box13229_0_gram8_run : box13229_0_gram7_left.bind (run row13229Orientation.signs 3 0xb3a763a4ba43) = box13229_0_gram8_run0 :=
  box13229_0_gram8_run0_eq

private def box13229_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_0_gram8_run0 0 0 3 4 (29602505390758) false).map Grid.toRows)
private def box13229_0_gram8_left : Option (Grid 12) := box13229_0_gram8_leftRows.map Grid.ofRows
private theorem box13229_0_gram8_left_eq : splitChild? row13229Orientation.signs box13229_0_gram8_run0 0 0 3 4 (29602505390758) false = box13229_0_gram8_left := by decide +kernel

private def box13229_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_0_gram8_run0 0 0 3 4 (29602505390758) true).map Grid.toRows)
private def box13229_0_gram8_right : Option (Grid 12) := box13229_0_gram8_rightRows.map Grid.ofRows
private theorem box13229_0_gram8_right_eq : splitChild? row13229Orientation.signs box13229_0_gram8_run0 0 0 3 4 (29602505390758) true = box13229_0_gram8_right := by decide +kernel

private def box13229_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_0_gram8_left.bind (run row13229Orientation.signs 12 0x206442b3b2634263b643604332606340421063a460434031))).map Grid.toRows)
private def box13229_0_gram9_run0 : Option (Grid 12) := box13229_0_gram9_run0Rows.map Grid.ofRows
private theorem box13229_0_gram9_run0_eq : (box13229_0_gram8_left.bind (run row13229Orientation.signs 12 0x206442b3b2634263b643604332606340421063a460434031)) = box13229_0_gram9_run0 := by decide +kernel

private theorem box13229_0_gram9_run : box13229_0_gram8_left.bind (run row13229Orientation.signs 12 0x206442b3b2634263b643604332606340421063a460434031) = box13229_0_gram9_run0 :=
  box13229_0_gram9_run0_eq

def box13229_0_gram9 : Tree 12 := .close 12 0x206442b3b2634263b643604332606340421063a460434031
private theorem box13229_0_gram9_checked : box13229_0_gram9.checkToFrom row13229Orientation.signs (fun _ => false) box13229_0_gram8_left = true :=
  Tree.checkToFrom_close_eq box13229_0_gram9_run (by decide +kernel)

private def box13229_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_0_gram8_right.bind (run row13229Orientation.signs 3 0x643060434031))).map Grid.toRows)
private def box13229_0_gram10_run0 : Option (Grid 12) := box13229_0_gram10_run0Rows.map Grid.ofRows
private theorem box13229_0_gram10_run0_eq : (box13229_0_gram8_right.bind (run row13229Orientation.signs 3 0x643060434031)) = box13229_0_gram10_run0 := by decide +kernel

private theorem box13229_0_gram10_run : box13229_0_gram8_right.bind (run row13229Orientation.signs 3 0x643060434031) = box13229_0_gram10_run0 :=
  box13229_0_gram10_run0_eq

def box13229_0_gram10 : Tree 12 := .close 3 0x643060434031
private theorem box13229_0_gram10_checked : box13229_0_gram10.checkToFrom row13229Orientation.signs (fun _ => false) box13229_0_gram8_right = true :=
  Tree.checkToFrom_close_eq box13229_0_gram10_run (by decide +kernel)

def box13229_0_gram8 : Tree 12 := .split 3 0xb3a763a4ba43 3 4 (29602505390758) box13229_0_gram9 box13229_0_gram10
private theorem box13229_0_gram8_checked : box13229_0_gram8.checkToFrom row13229Orientation.signs (fun _ => false) box13229_0_gram7_left = true :=
  Tree.checkToFrom_split_eq box13229_0_gram8_run box13229_0_gram8_left_eq box13229_0_gram8_right_eq box13229_0_gram9_checked box13229_0_gram10_checked

private def box13229_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_0_gram7_right.bind (run row13229Orientation.signs 2 0x604363a4))).map Grid.toRows)
private def box13229_0_gram11_run0 : Option (Grid 12) := box13229_0_gram11_run0Rows.map Grid.ofRows
private theorem box13229_0_gram11_run0_eq : (box13229_0_gram7_right.bind (run row13229Orientation.signs 2 0x604363a4)) = box13229_0_gram11_run0 := by decide +kernel

private theorem box13229_0_gram11_run : box13229_0_gram7_right.bind (run row13229Orientation.signs 2 0x604363a4) = box13229_0_gram11_run0 :=
  box13229_0_gram11_run0_eq

private def box13229_0_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_0_gram11_run0 0 0 3 4 (29602505390758) false).map Grid.toRows)
private def box13229_0_gram11_left : Option (Grid 12) := box13229_0_gram11_leftRows.map Grid.ofRows
private theorem box13229_0_gram11_left_eq : splitChild? row13229Orientation.signs box13229_0_gram11_run0 0 0 3 4 (29602505390758) false = box13229_0_gram11_left := by decide +kernel

private def box13229_0_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_0_gram11_run0 0 0 3 4 (29602505390758) true).map Grid.toRows)
private def box13229_0_gram11_right : Option (Grid 12) := box13229_0_gram11_rightRows.map Grid.ofRows
private theorem box13229_0_gram11_right_eq : splitChild? row13229Orientation.signs box13229_0_gram11_run0 0 0 3 4 (29602505390758) true = box13229_0_gram11_right := by decide +kernel

private def box13229_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_0_gram11_left.bind (run row13229Orientation.signs 21 0x312032b421b44263b2433240b3a7b1a44263ba433260b3a742a6b2a3a263ba436043326063a460434031))).map Grid.toRows)
private def box13229_0_gram12_run0 : Option (Grid 12) := box13229_0_gram12_run0Rows.map Grid.ofRows
private theorem box13229_0_gram12_run0_eq : (box13229_0_gram11_left.bind (run row13229Orientation.signs 21 0x312032b421b44263b2433240b3a7b1a44263ba433260b3a742a6b2a3a263ba436043326063a460434031)) = box13229_0_gram12_run0 := by decide +kernel

private theorem box13229_0_gram12_run : box13229_0_gram11_left.bind (run row13229Orientation.signs 21 0x312032b421b44263b2433240b3a7b1a44263ba433260b3a742a6b2a3a263ba436043326063a460434031) = box13229_0_gram12_run0 :=
  box13229_0_gram12_run0_eq

def box13229_0_gram12 : Tree 12 := .close 21 0x312032b421b44263b2433240b3a7b1a44263ba433260b3a742a6b2a3a263ba436043326063a460434031
private theorem box13229_0_gram12_checked : box13229_0_gram12.checkToFrom row13229Orientation.signs (fun _ => false) box13229_0_gram11_left = true :=
  Tree.checkToFrom_close_eq box13229_0_gram12_run (by decide +kernel)

private def box13229_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_0_gram11_right.bind (run row13229Orientation.signs 5 0x64306320604340316340))).map Grid.toRows)
private def box13229_0_gram13_run0 : Option (Grid 12) := box13229_0_gram13_run0Rows.map Grid.ofRows
private theorem box13229_0_gram13_run0_eq : (box13229_0_gram11_right.bind (run row13229Orientation.signs 5 0x64306320604340316340)) = box13229_0_gram13_run0 := by decide +kernel

private theorem box13229_0_gram13_run : box13229_0_gram11_right.bind (run row13229Orientation.signs 5 0x64306320604340316340) = box13229_0_gram13_run0 :=
  box13229_0_gram13_run0_eq

def box13229_0_gram13 : Tree 12 := .close 5 0x64306320604340316340
private theorem box13229_0_gram13_checked : box13229_0_gram13.checkToFrom row13229Orientation.signs (fun _ => false) box13229_0_gram11_right = true :=
  Tree.checkToFrom_close_eq box13229_0_gram13_run (by decide +kernel)

def box13229_0_gram11 : Tree 12 := .split 2 0x604363a4 3 4 (29602505390758) box13229_0_gram12 box13229_0_gram13
private theorem box13229_0_gram11_checked : box13229_0_gram11.checkToFrom row13229Orientation.signs (fun _ => false) box13229_0_gram7_right = true :=
  Tree.checkToFrom_split_eq box13229_0_gram11_run box13229_0_gram11_left_eq box13229_0_gram11_right_eq box13229_0_gram12_checked box13229_0_gram13_checked

def box13229_0_gram7 : Tree 12 := .split 2 0x63944031 3 10 (-127992847400438) box13229_0_gram8 box13229_0_gram11
private theorem box13229_0_gram7_checked : box13229_0_gram7.checkToFrom row13229Orientation.signs (fun _ => false) box13229_0_gram6_left = true :=
  Tree.checkToFrom_split_eq box13229_0_gram7_run box13229_0_gram7_left_eq box13229_0_gram7_right_eq box13229_0_gram8_checked box13229_0_gram11_checked

private def box13229_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_0_gram6_right.bind (run row13229Orientation.signs 12 0x6043634060b460a3b643b0436340b3a763a46394ba434031))).map Grid.toRows)
private def box13229_0_gram14_run0 : Option (Grid 12) := box13229_0_gram14_run0Rows.map Grid.ofRows
private theorem box13229_0_gram14_run0_eq : (box13229_0_gram6_right.bind (run row13229Orientation.signs 12 0x6043634060b460a3b643b0436340b3a763a46394ba434031)) = box13229_0_gram14_run0 := by decide +kernel

private theorem box13229_0_gram14_run : box13229_0_gram6_right.bind (run row13229Orientation.signs 12 0x6043634060b460a3b643b0436340b3a763a46394ba434031) = box13229_0_gram14_run0 :=
  box13229_0_gram14_run0_eq

def box13229_0_gram14 : Tree 12 := .close 12 0x6043634060b460a3b643b0436340b3a763a46394ba434031
private theorem box13229_0_gram14_checked : box13229_0_gram14.checkToFrom row13229Orientation.signs (fun _ => false) box13229_0_gram6_right = true :=
  Tree.checkToFrom_close_eq box13229_0_gram14_run (by decide +kernel)

def box13229_0_gram6 : Tree 12 := .split 2 0xb07370a3 3 4 (45595132707607) box13229_0_gram7 box13229_0_gram14
private theorem box13229_0_gram6_checked : box13229_0_gram6.checkToFrom row13229Orientation.signs (fun _ => false) box13229_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box13229_0_gram6_run box13229_0_gram6_left_eq box13229_0_gram6_right_eq box13229_0_gram7_checked box13229_0_gram14_checked

def box13229_0_gram2 : Tree 12 := .split 2 0xb3a7a394 3 10 (-147102096241198) box13229_0_gram3 box13229_0_gram6
private theorem box13229_0_gram2_checked : box13229_0_gram2.checkToFrom row13229Orientation.signs (fun _ => false) box13229_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box13229_0_gram2_run box13229_0_gram2_left_eq box13229_0_gram2_right_eq box13229_0_gram3_checked box13229_0_gram6_checked

private def box13229_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_0_gram1_right.bind (run row13229Orientation.signs 24 0x409890a680a6a086a0b460b48694b06486b3b843b043b041403186404310b3a7b1a7b6a463a4a394608484a3ba434031))).map Grid.toRows)
private def box13229_0_gram15_run0 : Option (Grid 12) := box13229_0_gram15_run0Rows.map Grid.ofRows
private theorem box13229_0_gram15_run0_eq : (box13229_0_gram1_right.bind (run row13229Orientation.signs 24 0x409890a680a6a086a0b460b48694b06486b3b843b043b041403186404310b3a7b1a7b6a463a4a394608484a3ba434031)) = box13229_0_gram15_run0 := by decide +kernel

private theorem box13229_0_gram15_run : box13229_0_gram1_right.bind (run row13229Orientation.signs 24 0x409890a680a6a086a0b460b48694b06486b3b843b043b041403186404310b3a7b1a7b6a463a4a394608484a3ba434031) = box13229_0_gram15_run0 :=
  box13229_0_gram15_run0_eq

def box13229_0_gram15 : Tree 12 := .close 24 0x409890a680a6a086a0b460b48694b06486b3b843b043b041403186404310b3a7b1a7b6a463a4a394608484a3ba434031
private theorem box13229_0_gram15_checked : box13229_0_gram15.checkToFrom row13229Orientation.signs (fun _ => false) box13229_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box13229_0_gram15_run (by decide +kernel)

def box13229_0_gram1 : Tree 12 := .split 3 0xa083ba4343a1 3 4 (77580387341304) box13229_0_gram2 box13229_0_gram15
private theorem box13229_0_gram1_checked : box13229_0_gram1.checkToFrom row13229Orientation.signs (fun _ => false) box13229_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box13229_0_gram1_run box13229_0_gram1_left_eq box13229_0_gram1_right_eq box13229_0_gram2_checked box13229_0_gram15_checked

private theorem box13229_0_gram16_run : box13229_0_gram0_right.bind (run row13229Orientation.signs 0 0x0) = box13229_0_gram0_right :=
  run_from_zero row13229Orientation.signs 0 box13229_0_gram0_right

private def box13229_0_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_0_gram0_right 0 0 3 4 (104655974848984) false).map Grid.toRows)
private def box13229_0_gram16_left : Option (Grid 12) := box13229_0_gram16_leftRows.map Grid.ofRows
private theorem box13229_0_gram16_left_eq : splitChild? row13229Orientation.signs box13229_0_gram0_right 0 0 3 4 (104655974848984) false = box13229_0_gram16_left := by decide +kernel

private def box13229_0_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_0_gram0_right 0 0 3 4 (104655974848984) true).map Grid.toRows)
private def box13229_0_gram16_right : Option (Grid 12) := box13229_0_gram16_rightRows.map Grid.ofRows
private theorem box13229_0_gram16_right_eq : splitChild? row13229Orientation.signs box13229_0_gram0_right 0 0 3 4 (104655974848984) true = box13229_0_gram16_right := by decide +kernel

private def box13229_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_0_gram16_left.bind (run row13229Orientation.signs 1 0x4031))).map Grid.toRows)
private def box13229_0_gram17_run0 : Option (Grid 12) := box13229_0_gram17_run0Rows.map Grid.ofRows
private theorem box13229_0_gram17_run0_eq : (box13229_0_gram16_left.bind (run row13229Orientation.signs 1 0x4031)) = box13229_0_gram17_run0 := by decide +kernel

private theorem box13229_0_gram17_run : box13229_0_gram16_left.bind (run row13229Orientation.signs 1 0x4031) = box13229_0_gram17_run0 :=
  box13229_0_gram17_run0_eq

private def box13229_0_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_0_gram17_run0 0 0 3 10 (-61246738316794) false).map Grid.toRows)
private def box13229_0_gram17_left : Option (Grid 12) := box13229_0_gram17_leftRows.map Grid.ofRows
private theorem box13229_0_gram17_left_eq : splitChild? row13229Orientation.signs box13229_0_gram17_run0 0 0 3 10 (-61246738316794) false = box13229_0_gram17_left := by decide +kernel

private def box13229_0_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_0_gram17_run0 0 0 3 10 (-61246738316794) true).map Grid.toRows)
private def box13229_0_gram17_right : Option (Grid 12) := box13229_0_gram17_rightRows.map Grid.ofRows
private theorem box13229_0_gram17_right_eq : splitChild? row13229Orientation.signs box13229_0_gram17_run0 0 0 3 10 (-61246738316794) true = box13229_0_gram17_right := by decide +kernel

private def box13229_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_0_gram17_left.bind (run row13229Orientation.signs 1 0xa083))).map Grid.toRows)
private def box13229_0_gram18_run0 : Option (Grid 12) := box13229_0_gram18_run0Rows.map Grid.ofRows
private theorem box13229_0_gram18_run0_eq : (box13229_0_gram17_left.bind (run row13229Orientation.signs 1 0xa083)) = box13229_0_gram18_run0 := by decide +kernel

private theorem box13229_0_gram18_run : box13229_0_gram17_left.bind (run row13229Orientation.signs 1 0xa083) = box13229_0_gram18_run0 :=
  box13229_0_gram18_run0_eq

private def box13229_0_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_0_gram18_run0 0 0 3 4 (59132926461447) false).map Grid.toRows)
private def box13229_0_gram18_left : Option (Grid 12) := box13229_0_gram18_leftRows.map Grid.ofRows
private theorem box13229_0_gram18_left_eq : splitChild? row13229Orientation.signs box13229_0_gram18_run0 0 0 3 4 (59132926461447) false = box13229_0_gram18_left := by decide +kernel

private def box13229_0_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_0_gram18_run0 0 0 3 4 (59132926461447) true).map Grid.toRows)
private def box13229_0_gram18_right : Option (Grid 12) := box13229_0_gram18_rightRows.map Grid.ofRows
private theorem box13229_0_gram18_right_eq : splitChild? row13229Orientation.signs box13229_0_gram18_run0 0 0 3 4 (59132926461447) true = box13229_0_gram18_right := by decide +kernel

private def box13229_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_0_gram18_left.bind (run row13229Orientation.signs 2 0x639493a4))).map Grid.toRows)
private def box13229_0_gram19_run0 : Option (Grid 12) := box13229_0_gram19_run0Rows.map Grid.ofRows
private theorem box13229_0_gram19_run0_eq : (box13229_0_gram18_left.bind (run row13229Orientation.signs 2 0x639493a4)) = box13229_0_gram19_run0 := by decide +kernel

private theorem box13229_0_gram19_run : box13229_0_gram18_left.bind (run row13229Orientation.signs 2 0x639493a4) = box13229_0_gram19_run0 :=
  box13229_0_gram19_run0_eq

private def box13229_0_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_0_gram19_run0 0 0 3 10 (-85065168438236) false).map Grid.toRows)
private def box13229_0_gram19_left : Option (Grid 12) := box13229_0_gram19_leftRows.map Grid.ofRows
private theorem box13229_0_gram19_left_eq : splitChild? row13229Orientation.signs box13229_0_gram19_run0 0 0 3 10 (-85065168438236) false = box13229_0_gram19_left := by decide +kernel

private def box13229_0_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_0_gram19_run0 0 0 3 10 (-85065168438236) true).map Grid.toRows)
private def box13229_0_gram19_right : Option (Grid 12) := box13229_0_gram19_rightRows.map Grid.ofRows
private theorem box13229_0_gram19_right_eq : splitChild? row13229Orientation.signs box13229_0_gram19_run0 0 0 3 10 (-85065168438236) true = box13229_0_gram19_right := by decide +kernel

private def box13229_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_0_gram19_left.bind (run row13229Orientation.signs 9 0x92a6a29692a6a296429692a6a230a031a083))).map Grid.toRows)
private def box13229_0_gram20_run0 : Option (Grid 12) := box13229_0_gram20_run0Rows.map Grid.ofRows
private theorem box13229_0_gram20_run0_eq : (box13229_0_gram19_left.bind (run row13229Orientation.signs 9 0x92a6a29692a6a296429692a6a230a031a083)) = box13229_0_gram20_run0 := by decide +kernel

private theorem box13229_0_gram20_run : box13229_0_gram19_left.bind (run row13229Orientation.signs 9 0x92a6a29692a6a296429692a6a230a031a083) = box13229_0_gram20_run0 :=
  box13229_0_gram20_run0_eq

private def box13229_0_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_0_gram20_run0 0 0 3 4 (36371402267678) false).map Grid.toRows)
private def box13229_0_gram20_left : Option (Grid 12) := box13229_0_gram20_leftRows.map Grid.ofRows
private theorem box13229_0_gram20_left_eq : splitChild? row13229Orientation.signs box13229_0_gram20_run0 0 0 3 4 (36371402267678) false = box13229_0_gram20_left := by decide +kernel

private def box13229_0_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_0_gram20_run0 0 0 3 4 (36371402267678) true).map Grid.toRows)
private def box13229_0_gram20_right : Option (Grid 12) := box13229_0_gram20_rightRows.map Grid.ofRows
private theorem box13229_0_gram20_right_eq : splitChild? row13229Orientation.signs box13229_0_gram20_run0 0 0 3 4 (36371402267678) true = box13229_0_gram20_right := by decide +kernel

private def box13229_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_0_gram20_left.bind (run row13229Orientation.signs 21 0xa162a132a261a231213061203210216332a1a26121306120321021a360436032324042a9a29663a44031))).map Grid.toRows)
private def box13229_0_gram21_run0 : Option (Grid 12) := box13229_0_gram21_run0Rows.map Grid.ofRows
private theorem box13229_0_gram21_run0_eq : (box13229_0_gram20_left.bind (run row13229Orientation.signs 21 0xa162a132a261a231213061203210216332a1a26121306120321021a360436032324042a9a29663a44031)) = box13229_0_gram21_run0 := by decide +kernel

private theorem box13229_0_gram21_run : box13229_0_gram20_left.bind (run row13229Orientation.signs 21 0xa162a132a261a231213061203210216332a1a26121306120321021a360436032324042a9a29663a44031) = box13229_0_gram21_run0 :=
  box13229_0_gram21_run0_eq

def box13229_0_gram21 : Tree 12 := .close 21 0xa162a132a261a231213061203210216332a1a26121306120321021a360436032324042a9a29663a44031
private theorem box13229_0_gram21_checked : box13229_0_gram21.checkToFrom row13229Orientation.signs (fun _ => false) box13229_0_gram20_left = true :=
  Tree.checkToFrom_close_eq box13229_0_gram21_run (by decide +kernel)

private def box13229_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_0_gram20_right.bind (run row13229Orientation.signs 9 0x64324231634032402140421042a963a44031))).map Grid.toRows)
private def box13229_0_gram22_run0 : Option (Grid 12) := box13229_0_gram22_run0Rows.map Grid.ofRows
private theorem box13229_0_gram22_run0_eq : (box13229_0_gram20_right.bind (run row13229Orientation.signs 9 0x64324231634032402140421042a963a44031)) = box13229_0_gram22_run0 := by decide +kernel

private theorem box13229_0_gram22_run : box13229_0_gram20_right.bind (run row13229Orientation.signs 9 0x64324231634032402140421042a963a44031) = box13229_0_gram22_run0 :=
  box13229_0_gram22_run0_eq

def box13229_0_gram22 : Tree 12 := .close 9 0x64324231634032402140421042a963a44031
private theorem box13229_0_gram22_checked : box13229_0_gram22.checkToFrom row13229Orientation.signs (fun _ => false) box13229_0_gram20_right = true :=
  Tree.checkToFrom_close_eq box13229_0_gram22_run (by decide +kernel)

def box13229_0_gram20 : Tree 12 := .split 9 0x92a6a29692a6a296429692a6a230a031a083 3 4 (36371402267678) box13229_0_gram21 box13229_0_gram22
private theorem box13229_0_gram20_checked : box13229_0_gram20.checkToFrom row13229Orientation.signs (fun _ => false) box13229_0_gram19_left = true :=
  Tree.checkToFrom_split_eq box13229_0_gram20_run box13229_0_gram20_left_eq box13229_0_gram20_right_eq box13229_0_gram21_checked box13229_0_gram22_checked

private def box13229_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_0_gram19_right.bind (run row13229Orientation.signs 17 0xa162613232a1a26121306120321021a3604360324081843132a0a23063a481a3a031))).map Grid.toRows)
private def box13229_0_gram23_run0 : Option (Grid 12) := box13229_0_gram23_run0Rows.map Grid.ofRows
private theorem box13229_0_gram23_run0_eq : (box13229_0_gram19_right.bind (run row13229Orientation.signs 17 0xa162613232a1a26121306120321021a3604360324081843132a0a23063a481a3a031)) = box13229_0_gram23_run0 := by decide +kernel

private theorem box13229_0_gram23_run : box13229_0_gram19_right.bind (run row13229Orientation.signs 17 0xa162613232a1a26121306120321021a3604360324081843132a0a23063a481a3a031) = box13229_0_gram23_run0 :=
  box13229_0_gram23_run0_eq

def box13229_0_gram23 : Tree 12 := .close 17 0xa162613232a1a26121306120321021a3604360324081843132a0a23063a481a3a031
private theorem box13229_0_gram23_checked : box13229_0_gram23.checkToFrom row13229Orientation.signs (fun _ => false) box13229_0_gram19_right = true :=
  Tree.checkToFrom_close_eq box13229_0_gram23_run (by decide +kernel)

def box13229_0_gram19 : Tree 12 := .split 2 0x639493a4 3 10 (-85065168438236) box13229_0_gram20 box13229_0_gram23
private theorem box13229_0_gram19_checked : box13229_0_gram19.checkToFrom row13229Orientation.signs (fun _ => false) box13229_0_gram18_left = true :=
  Tree.checkToFrom_split_eq box13229_0_gram19_run box13229_0_gram19_left_eq box13229_0_gram19_right_eq box13229_0_gram20_checked box13229_0_gram23_checked

private def box13229_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_0_gram18_right.bind (run row13229Orientation.signs 2 0xa0414031))).map Grid.toRows)
private def box13229_0_gram24_run0 : Option (Grid 12) := box13229_0_gram24_run0Rows.map Grid.ofRows
private theorem box13229_0_gram24_run0_eq : (box13229_0_gram18_right.bind (run row13229Orientation.signs 2 0xa0414031)) = box13229_0_gram24_run0 := by decide +kernel

private theorem box13229_0_gram24_run : box13229_0_gram18_right.bind (run row13229Orientation.signs 2 0xa0414031) = box13229_0_gram24_run0 :=
  box13229_0_gram24_run0_eq

private def box13229_0_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_0_gram24_run0 0 0 3 10 (-85065168438236) false).map Grid.toRows)
private def box13229_0_gram24_left : Option (Grid 12) := box13229_0_gram24_leftRows.map Grid.ofRows
private theorem box13229_0_gram24_left_eq : splitChild? row13229Orientation.signs box13229_0_gram24_run0 0 0 3 10 (-85065168438236) false = box13229_0_gram24_left := by decide +kernel

private def box13229_0_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_0_gram24_run0 0 0 3 10 (-85065168438236) true).map Grid.toRows)
private def box13229_0_gram24_right : Option (Grid 12) := box13229_0_gram24_rightRows.map Grid.ofRows
private theorem box13229_0_gram24_right_eq : splitChild? row13229Orientation.signs box13229_0_gram24_run0 0 0 3 10 (-85065168438236) true = box13229_0_gram24_right := by decide +kernel

private def box13229_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_0_gram24_left.bind (run row13229Orientation.signs 7 0x432042a9a296429692a6a230a031))).map Grid.toRows)
private def box13229_0_gram25_run0 : Option (Grid 12) := box13229_0_gram25_run0Rows.map Grid.ofRows
private theorem box13229_0_gram25_run0_eq : (box13229_0_gram24_left.bind (run row13229Orientation.signs 7 0x432042a9a296429692a6a230a031)) = box13229_0_gram25_run0 := by decide +kernel

private theorem box13229_0_gram25_run : box13229_0_gram24_left.bind (run row13229Orientation.signs 7 0x432042a9a296429692a6a230a031) = box13229_0_gram25_run0 :=
  box13229_0_gram25_run0_eq

def box13229_0_gram25 : Tree 12 := .close 7 0x432042a9a296429692a6a230a031
private theorem box13229_0_gram25_checked : box13229_0_gram25.checkToFrom row13229Orientation.signs (fun _ => false) box13229_0_gram24_left = true :=
  Tree.checkToFrom_close_eq box13229_0_gram25_run (by decide +kernel)

private def box13229_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_0_gram24_right.bind (run row13229Orientation.signs 7 0x312032a663a421a363a0a230a031))).map Grid.toRows)
private def box13229_0_gram26_run0 : Option (Grid 12) := box13229_0_gram26_run0Rows.map Grid.ofRows
private theorem box13229_0_gram26_run0_eq : (box13229_0_gram24_right.bind (run row13229Orientation.signs 7 0x312032a663a421a363a0a230a031)) = box13229_0_gram26_run0 := by decide +kernel

private theorem box13229_0_gram26_run : box13229_0_gram24_right.bind (run row13229Orientation.signs 7 0x312032a663a421a363a0a230a031) = box13229_0_gram26_run0 :=
  box13229_0_gram26_run0_eq

def box13229_0_gram26 : Tree 12 := .close 7 0x312032a663a421a363a0a230a031
private theorem box13229_0_gram26_checked : box13229_0_gram26.checkToFrom row13229Orientation.signs (fun _ => false) box13229_0_gram24_right = true :=
  Tree.checkToFrom_close_eq box13229_0_gram26_run (by decide +kernel)

def box13229_0_gram24 : Tree 12 := .split 2 0xa0414031 3 10 (-85065168438236) box13229_0_gram25 box13229_0_gram26
private theorem box13229_0_gram24_checked : box13229_0_gram24.checkToFrom row13229Orientation.signs (fun _ => false) box13229_0_gram18_right = true :=
  Tree.checkToFrom_split_eq box13229_0_gram24_run box13229_0_gram24_left_eq box13229_0_gram24_right_eq box13229_0_gram25_checked box13229_0_gram26_checked

def box13229_0_gram18 : Tree 12 := .split 1 0xa083 3 4 (59132926461447) box13229_0_gram19 box13229_0_gram24
private theorem box13229_0_gram18_checked : box13229_0_gram18.checkToFrom row13229Orientation.signs (fun _ => false) box13229_0_gram17_left = true :=
  Tree.checkToFrom_split_eq box13229_0_gram18_run box13229_0_gram18_left_eq box13229_0_gram18_right_eq box13229_0_gram19_checked box13229_0_gram24_checked

private def box13229_0_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_0_gram17_right.bind (run row13229Orientation.signs 12 0xa261a231213061203210608421a3a230a0814081843181a3))).map Grid.toRows)
private def box13229_0_gram27_run0 : Option (Grid 12) := box13229_0_gram27_run0Rows.map Grid.ofRows
private theorem box13229_0_gram27_run0_eq : (box13229_0_gram17_right.bind (run row13229Orientation.signs 12 0xa261a231213061203210608421a3a230a0814081843181a3)) = box13229_0_gram27_run0 := by decide +kernel

private theorem box13229_0_gram27_run : box13229_0_gram17_right.bind (run row13229Orientation.signs 12 0xa261a231213061203210608421a3a230a0814081843181a3) = box13229_0_gram27_run0 :=
  box13229_0_gram27_run0_eq

def box13229_0_gram27 : Tree 12 := .close 12 0xa261a231213061203210608421a3a230a0814081843181a3
private theorem box13229_0_gram27_checked : box13229_0_gram27.checkToFrom row13229Orientation.signs (fun _ => false) box13229_0_gram17_right = true :=
  Tree.checkToFrom_close_eq box13229_0_gram27_run (by decide +kernel)

def box13229_0_gram17 : Tree 12 := .split 1 0x4031 3 10 (-61246738316794) box13229_0_gram18 box13229_0_gram27
private theorem box13229_0_gram17_checked : box13229_0_gram17.checkToFrom row13229Orientation.signs (fun _ => false) box13229_0_gram16_left = true :=
  Tree.checkToFrom_split_eq box13229_0_gram17_run box13229_0_gram17_left_eq box13229_0_gram17_right_eq box13229_0_gram18_checked box13229_0_gram27_checked

private def box13229_0_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_0_gram16_right.bind (run row13229Orientation.signs 1 0x3041))).map Grid.toRows)
private def box13229_0_gram28_run0 : Option (Grid 12) := box13229_0_gram28_run0Rows.map Grid.ofRows
private theorem box13229_0_gram28_run0_eq : (box13229_0_gram16_right.bind (run row13229Orientation.signs 1 0x3041)) = box13229_0_gram28_run0 := by decide +kernel

private theorem box13229_0_gram28_run : box13229_0_gram16_right.bind (run row13229Orientation.signs 1 0x3041) = box13229_0_gram28_run0 :=
  box13229_0_gram28_run0_eq

def box13229_0_gram28 : Tree 12 := .close 1 0x3041
private theorem box13229_0_gram28_checked : box13229_0_gram28.checkToFrom row13229Orientation.signs (fun _ => false) box13229_0_gram16_right = true :=
  Tree.checkToFrom_close_eq box13229_0_gram28_run (by decide +kernel)

def box13229_0_gram16 : Tree 12 := .split 0 0x0 3 4 (104655974848984) box13229_0_gram17 box13229_0_gram28
private theorem box13229_0_gram16_checked : box13229_0_gram16.checkToFrom row13229Orientation.signs (fun _ => false) box13229_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box13229_0_gram16_run box13229_0_gram16_left_eq box13229_0_gram16_right_eq box13229_0_gram17_checked box13229_0_gram28_checked

def box13229_0_gram0 : Tree 12 := .split 14 0xa2962130321092a6a2962130321092a6a29661a4b694a08321303210 3 10 (-108883598559678) box13229_0_gram1 box13229_0_gram16
private theorem box13229_0_gram0_checked : box13229_0_gram0.checkToFrom row13229Orientation.signs (fun _ => false) box13229_0_start = true :=
  Tree.checkToFrom_split_eq box13229_0_gram0_run box13229_0_gram0_left_eq box13229_0_gram0_right_eq box13229_0_gram1_checked box13229_0_gram16_checked

def box13229_0 : CoherenceTree 12 := .box box13229_0_gram0

theorem box13229_0_checked : box13229_0.withAngles row13229Pattern row13229Orientation.signs row13229Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13229Pattern) (s := row13229Orientation.signs) (cuts := row13229Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box13229_0_gram0)
    box13229_0_start_eq box13229_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
