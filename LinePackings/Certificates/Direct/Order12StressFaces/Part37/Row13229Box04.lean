module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13229Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13229Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13229 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13229_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13229Pattern row13229Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box13229_4_start : Option (Grid 12) := box13229_4_startRows.map Grid.ofRows
private theorem box13229_4_start_eq : (some (angleStart row13229Pattern row13229Cuts (205265626766245, 205635062673177))) = box13229_4_start := by decide +kernel

private def box13229_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_4_start.bind (run row13229Orientation.signs 10 0xa29692a6a29632102130321061a4b694a0832130))).map Grid.toRows)
private def box13229_4_gram0_run0 : Option (Grid 12) := box13229_4_gram0_run0Rows.map Grid.ofRows
private theorem box13229_4_gram0_run0_eq : (box13229_4_start.bind (run row13229Orientation.signs 10 0xa29692a6a29632102130321061a4b694a0832130)) = box13229_4_gram0_run0 := by decide +kernel

private theorem box13229_4_gram0_run : box13229_4_start.bind (run row13229Orientation.signs 10 0xa29692a6a29632102130321061a4b694a0832130) = box13229_4_gram0_run0 :=
  box13229_4_gram0_run0_eq

private def box13229_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_4_gram0_run0 0 0 3 10 (-111770001300544) false).map Grid.toRows)
private def box13229_4_gram0_left : Option (Grid 12) := box13229_4_gram0_leftRows.map Grid.ofRows
private theorem box13229_4_gram0_left_eq : splitChild? row13229Orientation.signs box13229_4_gram0_run0 0 0 3 10 (-111770001300544) false = box13229_4_gram0_left := by decide +kernel

private def box13229_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_4_gram0_run0 0 0 3 10 (-111770001300544) true).map Grid.toRows)
private def box13229_4_gram0_right : Option (Grid 12) := box13229_4_gram0_rightRows.map Grid.ofRows
private theorem box13229_4_gram0_right_eq : splitChild? row13229Orientation.signs box13229_4_gram0_run0 0 0 3 10 (-111770001300544) true = box13229_4_gram0_right := by decide +kernel

private def box13229_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_4_gram0_left.bind (run row13229Orientation.signs 3 0xa073ba4343a1))).map Grid.toRows)
private def box13229_4_gram1_run0 : Option (Grid 12) := box13229_4_gram1_run0Rows.map Grid.ofRows
private theorem box13229_4_gram1_run0_eq : (box13229_4_gram0_left.bind (run row13229Orientation.signs 3 0xa073ba4343a1)) = box13229_4_gram1_run0 := by decide +kernel

private theorem box13229_4_gram1_run : box13229_4_gram0_left.bind (run row13229Orientation.signs 3 0xa073ba4343a1) = box13229_4_gram1_run0 :=
  box13229_4_gram1_run0_eq

private def box13229_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_4_gram1_run0 0 0 3 4 (77887043195766) false).map Grid.toRows)
private def box13229_4_gram1_left : Option (Grid 12) := box13229_4_gram1_leftRows.map Grid.ofRows
private theorem box13229_4_gram1_left_eq : splitChild? row13229Orientation.signs box13229_4_gram1_run0 0 0 3 4 (77887043195766) false = box13229_4_gram1_left := by decide +kernel

private def box13229_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_4_gram1_run0 0 0 3 4 (77887043195766) true).map Grid.toRows)
private def box13229_4_gram1_right : Option (Grid 12) := box13229_4_gram1_rightRows.map Grid.ofRows
private theorem box13229_4_gram1_right_eq : splitChild? row13229Orientation.signs box13229_4_gram1_run0 0 0 3 4 (77887043195766) true = box13229_4_gram1_right := by decide +kernel

private def box13229_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_4_gram1_left.bind (run row13229Orientation.signs 2 0xb3a7a394))).map Grid.toRows)
private def box13229_4_gram2_run0 : Option (Grid 12) := box13229_4_gram2_run0Rows.map Grid.ofRows
private theorem box13229_4_gram2_run0_eq : (box13229_4_gram1_left.bind (run row13229Orientation.signs 2 0xb3a7a394)) = box13229_4_gram2_run0 := by decide +kernel

private theorem box13229_4_gram2_run : box13229_4_gram1_left.bind (run row13229Orientation.signs 2 0xb3a7a394) = box13229_4_gram2_run0 :=
  box13229_4_gram2_run0_eq

private def box13229_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_4_gram2_run0 0 0 3 10 (-145348873043154) false).map Grid.toRows)
private def box13229_4_gram2_left : Option (Grid 12) := box13229_4_gram2_leftRows.map Grid.ofRows
private theorem box13229_4_gram2_left_eq : splitChild? row13229Orientation.signs box13229_4_gram2_run0 0 0 3 10 (-145348873043154) false = box13229_4_gram2_left := by decide +kernel

private def box13229_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_4_gram2_run0 0 0 3 10 (-145348873043154) true).map Grid.toRows)
private def box13229_4_gram2_right : Option (Grid 12) := box13229_4_gram2_rightRows.map Grid.ofRows
private theorem box13229_4_gram2_right_eq : splitChild? row13229Orientation.signs box13229_4_gram2_run0 0 0 3 10 (-145348873043154) true = box13229_4_gram2_right := by decide +kernel

private def box13229_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_4_gram2_left.bind (run row13229Orientation.signs 11 0x63b9b9a4b6a4ba73b3a760a3ba73b3a763a4a083ba43))).map Grid.toRows)
private def box13229_4_gram3_run0 : Option (Grid 12) := box13229_4_gram3_run0Rows.map Grid.ofRows
private theorem box13229_4_gram3_run0_eq : (box13229_4_gram2_left.bind (run row13229Orientation.signs 11 0x63b9b9a4b6a4ba73b3a760a3ba73b3a763a4a083ba43)) = box13229_4_gram3_run0 := by decide +kernel

private theorem box13229_4_gram3_run : box13229_4_gram2_left.bind (run row13229Orientation.signs 11 0x63b9b9a4b6a4ba73b3a760a3ba73b3a763a4a083ba43) = box13229_4_gram3_run0 :=
  box13229_4_gram3_run0_eq

private def box13229_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_4_gram3_run0 0 0 3 4 (47895991561838) false).map Grid.toRows)
private def box13229_4_gram3_left : Option (Grid 12) := box13229_4_gram3_leftRows.map Grid.ofRows
private theorem box13229_4_gram3_left_eq : splitChild? row13229Orientation.signs box13229_4_gram3_run0 0 0 3 4 (47895991561838) false = box13229_4_gram3_left := by decide +kernel

private def box13229_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_4_gram3_run0 0 0 3 4 (47895991561838) true).map Grid.toRows)
private def box13229_4_gram3_right : Option (Grid 12) := box13229_4_gram3_rightRows.map Grid.ofRows
private theorem box13229_4_gram3_right_eq : splitChild? row13229Orientation.signs box13229_4_gram3_run0 0 0 3 4 (47895991561838) true = box13229_4_gram3_right := by decide +kernel

private def box13229_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_4_gram3_left.bind (run row13229Orientation.signs 29 0x432032b942a9b3a792a6a2964296ba6492b3b6433290326092a690a6a29692b3b94390436043a0313260b3a790a693a463a4a394639460434031))).map Grid.toRows)
private def box13229_4_gram4_run0 : Option (Grid 12) := box13229_4_gram4_run0Rows.map Grid.ofRows
private theorem box13229_4_gram4_run0_eq : (box13229_4_gram3_left.bind (run row13229Orientation.signs 29 0x432032b942a9b3a792a6a2964296ba6492b3b6433290326092a690a6a29692b3b94390436043a0313260b3a790a693a463a4a394639460434031)) = box13229_4_gram4_run0 := by decide +kernel

private theorem box13229_4_gram4_run : box13229_4_gram3_left.bind (run row13229Orientation.signs 29 0x432032b942a9b3a792a6a2964296ba6492b3b6433290326092a690a6a29692b3b94390436043a0313260b3a790a693a463a4a394639460434031) = box13229_4_gram4_run0 :=
  box13229_4_gram4_run0_eq

def box13229_4_gram4 : Tree 12 := .close 29 0x432032b942a9b3a792a6a2964296ba6492b3b6433290326092a690a6a29692b3b94390436043a0313260b3a790a693a463a4a394639460434031
private theorem box13229_4_gram4_checked : box13229_4_gram4.checkToFrom row13229Orientation.signs (fun _ => false) box13229_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box13229_4_gram4_run (by decide +kernel)

private def box13229_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_4_gram3_right.bind (run row13229Orientation.signs 1 0x94a3))).map Grid.toRows)
private def box13229_4_gram5_run0 : Option (Grid 12) := box13229_4_gram5_run0Rows.map Grid.ofRows
private theorem box13229_4_gram5_run0_eq : (box13229_4_gram3_right.bind (run row13229Orientation.signs 1 0x94a3)) = box13229_4_gram5_run0 := by decide +kernel

private theorem box13229_4_gram5_run : box13229_4_gram3_right.bind (run row13229Orientation.signs 1 0x94a3) = box13229_4_gram5_run0 :=
  box13229_4_gram5_run0_eq

def box13229_4_gram5 : Tree 12 := .close 1 0x94a3
private theorem box13229_4_gram5_checked : box13229_4_gram5.checkToFrom row13229Orientation.signs (fun _ => false) box13229_4_gram3_right = true :=
  Tree.checkToFrom_close_eq box13229_4_gram5_run (by decide +kernel)

def box13229_4_gram3 : Tree 12 := .split 11 0x63b9b9a4b6a4ba73b3a760a3ba73b3a763a4a083ba43 3 4 (47895991561838) box13229_4_gram4 box13229_4_gram5
private theorem box13229_4_gram3_checked : box13229_4_gram3.checkToFrom row13229Orientation.signs (fun _ => false) box13229_4_gram2_left = true :=
  Tree.checkToFrom_split_eq box13229_4_gram3_run box13229_4_gram3_left_eq box13229_4_gram3_right_eq box13229_4_gram4_checked box13229_4_gram5_checked

private def box13229_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_4_gram2_right.bind (run row13229Orientation.signs 2 0xb07370a3))).map Grid.toRows)
private def box13229_4_gram6_run0 : Option (Grid 12) := box13229_4_gram6_run0Rows.map Grid.ofRows
private theorem box13229_4_gram6_run0_eq : (box13229_4_gram2_right.bind (run row13229Orientation.signs 2 0xb07370a3)) = box13229_4_gram6_run0 := by decide +kernel

private theorem box13229_4_gram6_run : box13229_4_gram2_right.bind (run row13229Orientation.signs 2 0xb07370a3) = box13229_4_gram6_run0 :=
  box13229_4_gram6_run0_eq

private def box13229_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_4_gram6_run0 0 0 3 4 (47895991561838) false).map Grid.toRows)
private def box13229_4_gram6_left : Option (Grid 12) := box13229_4_gram6_leftRows.map Grid.ofRows
private theorem box13229_4_gram6_left_eq : splitChild? row13229Orientation.signs box13229_4_gram6_run0 0 0 3 4 (47895991561838) false = box13229_4_gram6_left := by decide +kernel

private def box13229_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_4_gram6_run0 0 0 3 4 (47895991561838) true).map Grid.toRows)
private def box13229_4_gram6_right : Option (Grid 12) := box13229_4_gram6_rightRows.map Grid.ofRows
private theorem box13229_4_gram6_right_eq : splitChild? row13229Orientation.signs box13229_4_gram6_run0 0 0 3 4 (47895991561838) true = box13229_4_gram6_right := by decide +kernel

private def box13229_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_4_gram6_left.bind (run row13229Orientation.signs 1 0x6394))).map Grid.toRows)
private def box13229_4_gram7_run0 : Option (Grid 12) := box13229_4_gram7_run0Rows.map Grid.ofRows
private theorem box13229_4_gram7_run0_eq : (box13229_4_gram6_left.bind (run row13229Orientation.signs 1 0x6394)) = box13229_4_gram7_run0 := by decide +kernel

private theorem box13229_4_gram7_run : box13229_4_gram6_left.bind (run row13229Orientation.signs 1 0x6394) = box13229_4_gram7_run0 :=
  box13229_4_gram7_run0_eq

private def box13229_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_4_gram7_run0 0 0 3 10 (-128559437171849) false).map Grid.toRows)
private def box13229_4_gram7_left : Option (Grid 12) := box13229_4_gram7_leftRows.map Grid.ofRows
private theorem box13229_4_gram7_left_eq : splitChild? row13229Orientation.signs box13229_4_gram7_run0 0 0 3 10 (-128559437171849) false = box13229_4_gram7_left := by decide +kernel

private def box13229_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_4_gram7_run0 0 0 3 10 (-128559437171849) true).map Grid.toRows)
private def box13229_4_gram7_right : Option (Grid 12) := box13229_4_gram7_rightRows.map Grid.ofRows
private theorem box13229_4_gram7_right_eq : splitChild? row13229Orientation.signs box13229_4_gram7_run0 0 0 3 10 (-128559437171849) true = box13229_4_gram7_right := by decide +kernel

private def box13229_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_4_gram7_left.bind (run row13229Orientation.signs 3 0xb3a763a4ba43))).map Grid.toRows)
private def box13229_4_gram8_run0 : Option (Grid 12) := box13229_4_gram8_run0Rows.map Grid.ofRows
private theorem box13229_4_gram8_run0_eq : (box13229_4_gram7_left.bind (run row13229Orientation.signs 3 0xb3a763a4ba43)) = box13229_4_gram8_run0 := by decide +kernel

private theorem box13229_4_gram8_run : box13229_4_gram7_left.bind (run row13229Orientation.signs 3 0xb3a763a4ba43) = box13229_4_gram8_run0 :=
  box13229_4_gram8_run0_eq

private def box13229_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_4_gram8_run0 0 0 3 4 (32900465744874) false).map Grid.toRows)
private def box13229_4_gram8_left : Option (Grid 12) := box13229_4_gram8_leftRows.map Grid.ofRows
private theorem box13229_4_gram8_left_eq : splitChild? row13229Orientation.signs box13229_4_gram8_run0 0 0 3 4 (32900465744874) false = box13229_4_gram8_left := by decide +kernel

private def box13229_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_4_gram8_run0 0 0 3 4 (32900465744874) true).map Grid.toRows)
private def box13229_4_gram8_right : Option (Grid 12) := box13229_4_gram8_rightRows.map Grid.ofRows
private theorem box13229_4_gram8_right_eq : splitChild? row13229Orientation.signs box13229_4_gram8_run0 0 0 3 4 (32900465744874) true = box13229_4_gram8_right := by decide +kernel

private def box13229_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_4_gram8_left.bind (run row13229Orientation.signs 12 0x312032b421b4b2634263b643326063404210b14360434031))).map Grid.toRows)
private def box13229_4_gram9_run0 : Option (Grid 12) := box13229_4_gram9_run0Rows.map Grid.ofRows
private theorem box13229_4_gram9_run0_eq : (box13229_4_gram8_left.bind (run row13229Orientation.signs 12 0x312032b421b4b2634263b643326063404210b14360434031)) = box13229_4_gram9_run0 := by decide +kernel

private theorem box13229_4_gram9_run : box13229_4_gram8_left.bind (run row13229Orientation.signs 12 0x312032b421b4b2634263b643326063404210b14360434031) = box13229_4_gram9_run0 :=
  box13229_4_gram9_run0_eq

def box13229_4_gram9 : Tree 12 := .close 12 0x312032b421b4b2634263b643326063404210b14360434031
private theorem box13229_4_gram9_checked : box13229_4_gram9.checkToFrom row13229Orientation.signs (fun _ => false) box13229_4_gram8_left = true :=
  Tree.checkToFrom_close_eq box13229_4_gram9_run (by decide +kernel)

private def box13229_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_4_gram8_right.bind (run row13229Orientation.signs 3 0x643060434031))).map Grid.toRows)
private def box13229_4_gram10_run0 : Option (Grid 12) := box13229_4_gram10_run0Rows.map Grid.ofRows
private theorem box13229_4_gram10_run0_eq : (box13229_4_gram8_right.bind (run row13229Orientation.signs 3 0x643060434031)) = box13229_4_gram10_run0 := by decide +kernel

private theorem box13229_4_gram10_run : box13229_4_gram8_right.bind (run row13229Orientation.signs 3 0x643060434031) = box13229_4_gram10_run0 :=
  box13229_4_gram10_run0_eq

def box13229_4_gram10 : Tree 12 := .close 3 0x643060434031
private theorem box13229_4_gram10_checked : box13229_4_gram10.checkToFrom row13229Orientation.signs (fun _ => false) box13229_4_gram8_right = true :=
  Tree.checkToFrom_close_eq box13229_4_gram10_run (by decide +kernel)

def box13229_4_gram8 : Tree 12 := .split 3 0xb3a763a4ba43 3 4 (32900465744874) box13229_4_gram9 box13229_4_gram10
private theorem box13229_4_gram8_checked : box13229_4_gram8.checkToFrom row13229Orientation.signs (fun _ => false) box13229_4_gram7_left = true :=
  Tree.checkToFrom_split_eq box13229_4_gram8_run box13229_4_gram8_left_eq box13229_4_gram8_right_eq box13229_4_gram9_checked box13229_4_gram10_checked

private def box13229_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_4_gram7_right.bind (run row13229Orientation.signs 1 0x63a4))).map Grid.toRows)
private def box13229_4_gram11_run0 : Option (Grid 12) := box13229_4_gram11_run0Rows.map Grid.ofRows
private theorem box13229_4_gram11_run0_eq : (box13229_4_gram7_right.bind (run row13229Orientation.signs 1 0x63a4)) = box13229_4_gram11_run0 := by decide +kernel

private theorem box13229_4_gram11_run : box13229_4_gram7_right.bind (run row13229Orientation.signs 1 0x63a4) = box13229_4_gram11_run0 :=
  box13229_4_gram11_run0_eq

private def box13229_4_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_4_gram11_run0 0 0 3 4 (32900465744874) false).map Grid.toRows)
private def box13229_4_gram11_left : Option (Grid 12) := box13229_4_gram11_leftRows.map Grid.ofRows
private theorem box13229_4_gram11_left_eq : splitChild? row13229Orientation.signs box13229_4_gram11_run0 0 0 3 4 (32900465744874) false = box13229_4_gram11_left := by decide +kernel

private def box13229_4_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_4_gram11_run0 0 0 3 4 (32900465744874) true).map Grid.toRows)
private def box13229_4_gram11_right : Option (Grid 12) := box13229_4_gram11_rightRows.map Grid.ofRows
private theorem box13229_4_gram11_right_eq : splitChild? row13229Orientation.signs box13229_4_gram11_run0 0 0 3 4 (32900465744874) true = box13229_4_gram11_right := by decide +kernel

private def box13229_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_4_gram11_left.bind (run row13229Orientation.signs 17 0x432032b44263b2433240b3a7b2634263ba43b64332604210b3a763a4ba4360434031))).map Grid.toRows)
private def box13229_4_gram12_run0 : Option (Grid 12) := box13229_4_gram12_run0Rows.map Grid.ofRows
private theorem box13229_4_gram12_run0_eq : (box13229_4_gram11_left.bind (run row13229Orientation.signs 17 0x432032b44263b2433240b3a7b2634263ba43b64332604210b3a763a4ba4360434031)) = box13229_4_gram12_run0 := by decide +kernel

private theorem box13229_4_gram12_run : box13229_4_gram11_left.bind (run row13229Orientation.signs 17 0x432032b44263b2433240b3a7b2634263ba43b64332604210b3a763a4ba4360434031) = box13229_4_gram12_run0 :=
  box13229_4_gram12_run0_eq

def box13229_4_gram12 : Tree 12 := .close 17 0x432032b44263b2433240b3a7b2634263ba43b64332604210b3a763a4ba4360434031
private theorem box13229_4_gram12_checked : box13229_4_gram12.checkToFrom row13229Orientation.signs (fun _ => false) box13229_4_gram11_left = true :=
  Tree.checkToFrom_close_eq box13229_4_gram12_run (by decide +kernel)

private def box13229_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_4_gram11_right.bind (run row13229Orientation.signs 4 0x643063a460434031))).map Grid.toRows)
private def box13229_4_gram13_run0 : Option (Grid 12) := box13229_4_gram13_run0Rows.map Grid.ofRows
private theorem box13229_4_gram13_run0_eq : (box13229_4_gram11_right.bind (run row13229Orientation.signs 4 0x643063a460434031)) = box13229_4_gram13_run0 := by decide +kernel

private theorem box13229_4_gram13_run : box13229_4_gram11_right.bind (run row13229Orientation.signs 4 0x643063a460434031) = box13229_4_gram13_run0 :=
  box13229_4_gram13_run0_eq

def box13229_4_gram13 : Tree 12 := .close 4 0x643063a460434031
private theorem box13229_4_gram13_checked : box13229_4_gram13.checkToFrom row13229Orientation.signs (fun _ => false) box13229_4_gram11_right = true :=
  Tree.checkToFrom_close_eq box13229_4_gram13_run (by decide +kernel)

def box13229_4_gram11 : Tree 12 := .split 1 0x63a4 3 4 (32900465744874) box13229_4_gram12 box13229_4_gram13
private theorem box13229_4_gram11_checked : box13229_4_gram11.checkToFrom row13229Orientation.signs (fun _ => false) box13229_4_gram7_right = true :=
  Tree.checkToFrom_split_eq box13229_4_gram11_run box13229_4_gram11_left_eq box13229_4_gram11_right_eq box13229_4_gram12_checked box13229_4_gram13_checked

def box13229_4_gram7 : Tree 12 := .split 1 0x6394 3 10 (-128559437171849) box13229_4_gram8 box13229_4_gram11
private theorem box13229_4_gram7_checked : box13229_4_gram7.checkToFrom row13229Orientation.signs (fun _ => false) box13229_4_gram6_left = true :=
  Tree.checkToFrom_split_eq box13229_4_gram7_run box13229_4_gram7_left_eq box13229_4_gram7_right_eq box13229_4_gram8_checked box13229_4_gram11_checked

private def box13229_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_4_gram6_right.bind (run row13229Orientation.signs 13 0x6043634060b46083b04386406340b3a7b6a463a46394ba434031))).map Grid.toRows)
private def box13229_4_gram14_run0 : Option (Grid 12) := box13229_4_gram14_run0Rows.map Grid.ofRows
private theorem box13229_4_gram14_run0_eq : (box13229_4_gram6_right.bind (run row13229Orientation.signs 13 0x6043634060b46083b04386406340b3a7b6a463a46394ba434031)) = box13229_4_gram14_run0 := by decide +kernel

private theorem box13229_4_gram14_run : box13229_4_gram6_right.bind (run row13229Orientation.signs 13 0x6043634060b46083b04386406340b3a7b6a463a46394ba434031) = box13229_4_gram14_run0 :=
  box13229_4_gram14_run0_eq

def box13229_4_gram14 : Tree 12 := .close 13 0x6043634060b46083b04386406340b3a7b6a463a46394ba434031
private theorem box13229_4_gram14_checked : box13229_4_gram14.checkToFrom row13229Orientation.signs (fun _ => false) box13229_4_gram6_right = true :=
  Tree.checkToFrom_close_eq box13229_4_gram14_run (by decide +kernel)

def box13229_4_gram6 : Tree 12 := .split 2 0xb07370a3 3 4 (47895991561838) box13229_4_gram7 box13229_4_gram14
private theorem box13229_4_gram6_checked : box13229_4_gram6.checkToFrom row13229Orientation.signs (fun _ => false) box13229_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box13229_4_gram6_run box13229_4_gram6_left_eq box13229_4_gram6_right_eq box13229_4_gram7_checked box13229_4_gram14_checked

def box13229_4_gram2 : Tree 12 := .split 2 0xb3a7a394 3 10 (-145348873043154) box13229_4_gram3 box13229_4_gram6
private theorem box13229_4_gram2_checked : box13229_4_gram2.checkToFrom row13229Orientation.signs (fun _ => false) box13229_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box13229_4_gram2_run box13229_4_gram2_left_eq box13229_4_gram2_right_eq box13229_4_gram3_checked box13229_4_gram6_checked

private def box13229_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_4_gram1_right.bind (run row13229Orientation.signs 17 0x408660b48694b064b043b041403186404310b3a7b1a7b6a486a4a36484a3ba434031))).map Grid.toRows)
private def box13229_4_gram15_run0 : Option (Grid 12) := box13229_4_gram15_run0Rows.map Grid.ofRows
private theorem box13229_4_gram15_run0_eq : (box13229_4_gram1_right.bind (run row13229Orientation.signs 17 0x408660b48694b064b043b041403186404310b3a7b1a7b6a486a4a36484a3ba434031)) = box13229_4_gram15_run0 := by decide +kernel

private theorem box13229_4_gram15_run : box13229_4_gram1_right.bind (run row13229Orientation.signs 17 0x408660b48694b064b043b041403186404310b3a7b1a7b6a486a4a36484a3ba434031) = box13229_4_gram15_run0 :=
  box13229_4_gram15_run0_eq

def box13229_4_gram15 : Tree 12 := .close 17 0x408660b48694b064b043b041403186404310b3a7b1a7b6a486a4a36484a3ba434031
private theorem box13229_4_gram15_checked : box13229_4_gram15.checkToFrom row13229Orientation.signs (fun _ => false) box13229_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box13229_4_gram15_run (by decide +kernel)

def box13229_4_gram1 : Tree 12 := .split 3 0xa073ba4343a1 3 4 (77887043195766) box13229_4_gram2 box13229_4_gram15
private theorem box13229_4_gram1_checked : box13229_4_gram1.checkToFrom row13229Orientation.signs (fun _ => false) box13229_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box13229_4_gram1_run box13229_4_gram1_left_eq box13229_4_gram1_right_eq box13229_4_gram2_checked box13229_4_gram15_checked

private theorem box13229_4_gram16_run : box13229_4_gram0_right.bind (run row13229Orientation.signs 0 0x0) = box13229_4_gram0_right :=
  run_from_zero row13229Orientation.signs 0 box13229_4_gram0_right

private def box13229_4_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_4_gram0_right 0 0 3 4 (105433331904254) false).map Grid.toRows)
private def box13229_4_gram16_left : Option (Grid 12) := box13229_4_gram16_leftRows.map Grid.ofRows
private theorem box13229_4_gram16_left_eq : splitChild? row13229Orientation.signs box13229_4_gram0_right 0 0 3 4 (105433331904254) false = box13229_4_gram16_left := by decide +kernel

private def box13229_4_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_4_gram0_right 0 0 3 4 (105433331904254) true).map Grid.toRows)
private def box13229_4_gram16_right : Option (Grid 12) := box13229_4_gram16_rightRows.map Grid.ofRows
private theorem box13229_4_gram16_right_eq : splitChild? row13229Orientation.signs box13229_4_gram0_right 0 0 3 4 (105433331904254) true = box13229_4_gram16_right := by decide +kernel

private theorem box13229_4_gram17_run : box13229_4_gram16_left.bind (run row13229Orientation.signs 0 0x0) = box13229_4_gram16_left :=
  run_from_zero row13229Orientation.signs 0 box13229_4_gram16_left

private def box13229_4_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_4_gram16_left 0 0 3 10 (-64837470614227) false).map Grid.toRows)
private def box13229_4_gram17_left : Option (Grid 12) := box13229_4_gram17_leftRows.map Grid.ofRows
private theorem box13229_4_gram17_left_eq : splitChild? row13229Orientation.signs box13229_4_gram16_left 0 0 3 10 (-64837470614227) false = box13229_4_gram17_left := by decide +kernel

private def box13229_4_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_4_gram16_left 0 0 3 10 (-64837470614227) true).map Grid.toRows)
private def box13229_4_gram17_right : Option (Grid 12) := box13229_4_gram17_rightRows.map Grid.ofRows
private theorem box13229_4_gram17_right_eq : splitChild? row13229Orientation.signs box13229_4_gram16_left 0 0 3 10 (-64837470614227) true = box13229_4_gram17_right := by decide +kernel

private def box13229_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_4_gram17_left.bind (run row13229Orientation.signs 1 0xa083))).map Grid.toRows)
private def box13229_4_gram18_run0 : Option (Grid 12) := box13229_4_gram18_run0Rows.map Grid.ofRows
private theorem box13229_4_gram18_run0_eq : (box13229_4_gram17_left.bind (run row13229Orientation.signs 1 0xa083)) = box13229_4_gram18_run0 := by decide +kernel

private theorem box13229_4_gram18_run : box13229_4_gram17_left.bind (run row13229Orientation.signs 1 0xa083) = box13229_4_gram18_run0 :=
  box13229_4_gram18_run0_eq

private def box13229_4_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_4_gram18_run0 0 0 3 4 (61669135916082) false).map Grid.toRows)
private def box13229_4_gram18_left : Option (Grid 12) := box13229_4_gram18_leftRows.map Grid.ofRows
private theorem box13229_4_gram18_left_eq : splitChild? row13229Orientation.signs box13229_4_gram18_run0 0 0 3 4 (61669135916082) false = box13229_4_gram18_left := by decide +kernel

private def box13229_4_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_4_gram18_run0 0 0 3 4 (61669135916082) true).map Grid.toRows)
private def box13229_4_gram18_right : Option (Grid 12) := box13229_4_gram18_rightRows.map Grid.ofRows
private theorem box13229_4_gram18_right_eq : splitChild? row13229Orientation.signs box13229_4_gram18_run0 0 0 3 4 (61669135916082) true = box13229_4_gram18_right := by decide +kernel

private def box13229_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_4_gram18_left.bind (run row13229Orientation.signs 2 0x63944031))).map Grid.toRows)
private def box13229_4_gram19_run0 : Option (Grid 12) := box13229_4_gram19_run0Rows.map Grid.ofRows
private theorem box13229_4_gram19_run0_eq : (box13229_4_gram18_left.bind (run row13229Orientation.signs 2 0x63944031)) = box13229_4_gram19_run0 := by decide +kernel

private theorem box13229_4_gram19_run : box13229_4_gram18_left.bind (run row13229Orientation.signs 2 0x63944031) = box13229_4_gram19_run0 :=
  box13229_4_gram19_run0_eq

private def box13229_4_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_4_gram19_run0 0 0 3 10 (-88303735957386) false).map Grid.toRows)
private def box13229_4_gram19_left : Option (Grid 12) := box13229_4_gram19_leftRows.map Grid.ofRows
private theorem box13229_4_gram19_left_eq : splitChild? row13229Orientation.signs box13229_4_gram19_run0 0 0 3 10 (-88303735957386) false = box13229_4_gram19_left := by decide +kernel

private def box13229_4_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_4_gram19_run0 0 0 3 10 (-88303735957386) true).map Grid.toRows)
private def box13229_4_gram19_right : Option (Grid 12) := box13229_4_gram19_rightRows.map Grid.ofRows
private theorem box13229_4_gram19_right_eq : splitChild? row13229Orientation.signs box13229_4_gram19_run0 0 0 3 10 (-88303735957386) true = box13229_4_gram19_right := by decide +kernel

private def box13229_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_4_gram19_left.bind (run row13229Orientation.signs 2 0x63a4a083))).map Grid.toRows)
private def box13229_4_gram20_run0 : Option (Grid 12) := box13229_4_gram20_run0Rows.map Grid.ofRows
private theorem box13229_4_gram20_run0_eq : (box13229_4_gram19_left.bind (run row13229Orientation.signs 2 0x63a4a083)) = box13229_4_gram20_run0 := by decide +kernel

private theorem box13229_4_gram20_run : box13229_4_gram19_left.bind (run row13229Orientation.signs 2 0x63a4a083) = box13229_4_gram20_run0 :=
  box13229_4_gram20_run0_eq

private def box13229_4_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_4_gram20_run0 0 0 3 4 (39787037921996) false).map Grid.toRows)
private def box13229_4_gram20_left : Option (Grid 12) := box13229_4_gram20_leftRows.map Grid.ofRows
private theorem box13229_4_gram20_left_eq : splitChild? row13229Orientation.signs box13229_4_gram20_run0 0 0 3 4 (39787037921996) false = box13229_4_gram20_left := by decide +kernel

private def box13229_4_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_4_gram20_run0 0 0 3 4 (39787037921996) true).map Grid.toRows)
private def box13229_4_gram20_right : Option (Grid 12) := box13229_4_gram20_rightRows.map Grid.ofRows
private theorem box13229_4_gram20_right_eq : splitChild? row13229Orientation.signs box13229_4_gram20_run0 0 0 3 4 (39787037921996) true = box13229_4_gram20_right := by decide +kernel

private def box13229_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_4_gram20_left.bind (run row13229Orientation.signs 4 0x84a3849393a44031))).map Grid.toRows)
private def box13229_4_gram21_run0 : Option (Grid 12) := box13229_4_gram21_run0Rows.map Grid.ofRows
private theorem box13229_4_gram21_run0_eq : (box13229_4_gram20_left.bind (run row13229Orientation.signs 4 0x84a3849393a44031)) = box13229_4_gram21_run0 := by decide +kernel

private theorem box13229_4_gram21_run : box13229_4_gram20_left.bind (run row13229Orientation.signs 4 0x84a3849393a44031) = box13229_4_gram21_run0 :=
  box13229_4_gram21_run0_eq

private def box13229_4_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_4_gram21_run0 0 0 3 10 (-100036868628965) false).map Grid.toRows)
private def box13229_4_gram21_left : Option (Grid 12) := box13229_4_gram21_leftRows.map Grid.ofRows
private theorem box13229_4_gram21_left_eq : splitChild? row13229Orientation.signs box13229_4_gram21_run0 0 0 3 10 (-100036868628965) false = box13229_4_gram21_left := by decide +kernel

private def box13229_4_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_4_gram21_run0 0 0 3 10 (-100036868628965) true).map Grid.toRows)
private def box13229_4_gram21_right : Option (Grid 12) := box13229_4_gram21_rightRows.map Grid.ofRows
private theorem box13229_4_gram21_right_eq : splitChild? row13229Orientation.signs box13229_4_gram21_run0 0 0 3 10 (-100036868628965) true = box13229_4_gram21_right := by decide +kernel

private def box13229_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_4_gram21_left.bind (run row13229Orientation.signs 32 0xb285b8a4ba64b263b63282a1a2616321213061203210b3a72163ba43b643b2436032213061203210b3a721a3b263a2634263ba4360323240b3a74263ba43b6432130b3a742a6a263ba43604332a0b3a763a4ba43a043a031))).map Grid.toRows)
private def box13229_4_gram22_run0 : Option (Grid 12) := box13229_4_gram22_run0Rows.map Grid.ofRows
private theorem box13229_4_gram22_run0_eq : (box13229_4_gram21_left.bind (run row13229Orientation.signs 32 0xb285b8a4ba64b263b63282a1a2616321213061203210b3a72163ba43b643b2436032213061203210b3a721a3b263a2634263ba4360323240b3a74263ba43b6432130b3a742a6a263ba43604332a0b3a763a4ba43a043a031)) = box13229_4_gram22_run0 := by decide +kernel

private def box13229_4_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_4_gram22_run0.bind (run row13229Orientation.signs 12 0xb285b8a4ba64b263b63282a1a2616321213061203210b3a7))).map Grid.toRows)
private def box13229_4_gram22_run32 : Option (Grid 12) := box13229_4_gram22_run32Rows.map Grid.ofRows
private theorem box13229_4_gram22_run32_eq : (box13229_4_gram22_run0.bind (run row13229Orientation.signs 12 0xb285b8a4ba64b263b63282a1a2616321213061203210b3a7)) = box13229_4_gram22_run32 := by decide +kernel

private theorem box13229_4_gram22_run : box13229_4_gram21_left.bind (run row13229Orientation.signs 44 0xb285b8a4ba64b263b63282a1a2616321213061203210b3a72163ba43b643b2436032213061203210b3a721a3b263a2634263ba4360323240b3a74263ba43b6432130b3a742a6a263ba43604332a0b3a763a4ba43a043a031) = box13229_4_gram22_run32 :=
  run_from_eq row13229Orientation.signs 32 12 0xb285b8a4ba64b263b63282a1a2616321213061203210b3a72163ba43b643b2436032213061203210b3a721a3b263a2634263ba4360323240b3a74263ba43b6432130b3a742a6a263ba43604332a0b3a763a4ba43a043a031 box13229_4_gram22_run0_eq (box13229_4_gram22_run32_eq)

def box13229_4_gram22 : Tree 12 := .close 44 0xb285b8a4ba64b263b63282a1a2616321213061203210b3a72163ba43b643b2436032213061203210b3a721a3b263a2634263ba4360323240b3a74263ba43b6432130b3a742a6a263ba43604332a0b3a763a4ba43a043a031
private theorem box13229_4_gram22_checked : box13229_4_gram22.checkToFrom row13229Orientation.signs (fun _ => false) box13229_4_gram21_left = true :=
  Tree.checkToFrom_close_eq box13229_4_gram22_run (by decide +kernel)

private def box13229_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_4_gram21_right.bind (run row13229Orientation.signs 20 0xa261a23121306120321021a6a164613221306120321021a3a2636043603232a0a23063a4a043a031))).map Grid.toRows)
private def box13229_4_gram23_run0 : Option (Grid 12) := box13229_4_gram23_run0Rows.map Grid.ofRows
private theorem box13229_4_gram23_run0_eq : (box13229_4_gram21_right.bind (run row13229Orientation.signs 20 0xa261a23121306120321021a6a164613221306120321021a3a2636043603232a0a23063a4a043a031)) = box13229_4_gram23_run0 := by decide +kernel

private theorem box13229_4_gram23_run : box13229_4_gram21_right.bind (run row13229Orientation.signs 20 0xa261a23121306120321021a6a164613221306120321021a3a2636043603232a0a23063a4a043a031) = box13229_4_gram23_run0 :=
  box13229_4_gram23_run0_eq

def box13229_4_gram23 : Tree 12 := .close 20 0xa261a23121306120321021a6a164613221306120321021a3a2636043603232a0a23063a4a043a031
private theorem box13229_4_gram23_checked : box13229_4_gram23.checkToFrom row13229Orientation.signs (fun _ => false) box13229_4_gram21_right = true :=
  Tree.checkToFrom_close_eq box13229_4_gram23_run (by decide +kernel)

def box13229_4_gram21 : Tree 12 := .split 4 0x84a3849393a44031 3 10 (-100036868628965) box13229_4_gram22 box13229_4_gram23
private theorem box13229_4_gram21_checked : box13229_4_gram21.checkToFrom row13229Orientation.signs (fun _ => false) box13229_4_gram20_left = true :=
  Tree.checkToFrom_split_eq box13229_4_gram21_run box13229_4_gram21_left_eq box13229_4_gram21_right_eq box13229_4_gram22_checked box13229_4_gram23_checked

private def box13229_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_4_gram20_right.bind (run row13229Orientation.signs 6 0x40636032634063a460434031))).map Grid.toRows)
private def box13229_4_gram24_run0 : Option (Grid 12) := box13229_4_gram24_run0Rows.map Grid.ofRows
private theorem box13229_4_gram24_run0_eq : (box13229_4_gram20_right.bind (run row13229Orientation.signs 6 0x40636032634063a460434031)) = box13229_4_gram24_run0 := by decide +kernel

private theorem box13229_4_gram24_run : box13229_4_gram20_right.bind (run row13229Orientation.signs 6 0x40636032634063a460434031) = box13229_4_gram24_run0 :=
  box13229_4_gram24_run0_eq

def box13229_4_gram24 : Tree 12 := .close 6 0x40636032634063a460434031
private theorem box13229_4_gram24_checked : box13229_4_gram24.checkToFrom row13229Orientation.signs (fun _ => false) box13229_4_gram20_right = true :=
  Tree.checkToFrom_close_eq box13229_4_gram24_run (by decide +kernel)

def box13229_4_gram20 : Tree 12 := .split 2 0x63a4a083 3 4 (39787037921996) box13229_4_gram21 box13229_4_gram24
private theorem box13229_4_gram20_checked : box13229_4_gram20.checkToFrom row13229Orientation.signs (fun _ => false) box13229_4_gram19_left = true :=
  Tree.checkToFrom_split_eq box13229_4_gram20_run box13229_4_gram20_left_eq box13229_4_gram20_right_eq box13229_4_gram21_checked box13229_4_gram24_checked

private def box13229_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_4_gram19_right.bind (run row13229Orientation.signs 22 0xa261a23121306120321021a621a3213061203210a29621a360322130321092a621a3604332a0a23063a4a031))).map Grid.toRows)
private def box13229_4_gram25_run0 : Option (Grid 12) := box13229_4_gram25_run0Rows.map Grid.ofRows
private theorem box13229_4_gram25_run0_eq : (box13229_4_gram19_right.bind (run row13229Orientation.signs 22 0xa261a23121306120321021a621a3213061203210a29621a360322130321092a621a3604332a0a23063a4a031)) = box13229_4_gram25_run0 := by decide +kernel

private theorem box13229_4_gram25_run : box13229_4_gram19_right.bind (run row13229Orientation.signs 22 0xa261a23121306120321021a621a3213061203210a29621a360322130321092a621a3604332a0a23063a4a031) = box13229_4_gram25_run0 :=
  box13229_4_gram25_run0_eq

def box13229_4_gram25 : Tree 12 := .close 22 0xa261a23121306120321021a621a3213061203210a29621a360322130321092a621a3604332a0a23063a4a031
private theorem box13229_4_gram25_checked : box13229_4_gram25.checkToFrom row13229Orientation.signs (fun _ => false) box13229_4_gram19_right = true :=
  Tree.checkToFrom_close_eq box13229_4_gram25_run (by decide +kernel)

def box13229_4_gram19 : Tree 12 := .split 2 0x63944031 3 10 (-88303735957386) box13229_4_gram20 box13229_4_gram25
private theorem box13229_4_gram19_checked : box13229_4_gram19.checkToFrom row13229Orientation.signs (fun _ => false) box13229_4_gram18_left = true :=
  Tree.checkToFrom_split_eq box13229_4_gram19_run box13229_4_gram19_left_eq box13229_4_gram19_right_eq box13229_4_gram20_checked box13229_4_gram25_checked

private def box13229_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_4_gram18_right.bind (run row13229Orientation.signs 2 0xa0414031))).map Grid.toRows)
private def box13229_4_gram26_run0 : Option (Grid 12) := box13229_4_gram26_run0Rows.map Grid.ofRows
private theorem box13229_4_gram26_run0_eq : (box13229_4_gram18_right.bind (run row13229Orientation.signs 2 0xa0414031)) = box13229_4_gram26_run0 := by decide +kernel

private theorem box13229_4_gram26_run : box13229_4_gram18_right.bind (run row13229Orientation.signs 2 0xa0414031) = box13229_4_gram26_run0 :=
  box13229_4_gram26_run0_eq

private def box13229_4_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_4_gram26_run0 0 0 3 10 (-88303735957386) false).map Grid.toRows)
private def box13229_4_gram26_left : Option (Grid 12) := box13229_4_gram26_leftRows.map Grid.ofRows
private theorem box13229_4_gram26_left_eq : splitChild? row13229Orientation.signs box13229_4_gram26_run0 0 0 3 10 (-88303735957386) false = box13229_4_gram26_left := by decide +kernel

private def box13229_4_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_4_gram26_run0 0 0 3 10 (-88303735957386) true).map Grid.toRows)
private def box13229_4_gram26_right : Option (Grid 12) := box13229_4_gram26_rightRows.map Grid.ofRows
private theorem box13229_4_gram26_right_eq : splitChild? row13229Orientation.signs box13229_4_gram26_run0 0 0 3 10 (-88303735957386) true = box13229_4_gram26_right := by decide +kernel

private def box13229_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_4_gram26_left.bind (run row13229Orientation.signs 6 0x60a363b9b3a763a4ba43a031))).map Grid.toRows)
private def box13229_4_gram27_run0 : Option (Grid 12) := box13229_4_gram27_run0Rows.map Grid.ofRows
private theorem box13229_4_gram27_run0_eq : (box13229_4_gram26_left.bind (run row13229Orientation.signs 6 0x60a363b9b3a763a4ba43a031)) = box13229_4_gram27_run0 := by decide +kernel

private theorem box13229_4_gram27_run : box13229_4_gram26_left.bind (run row13229Orientation.signs 6 0x60a363b9b3a763a4ba43a031) = box13229_4_gram27_run0 :=
  box13229_4_gram27_run0_eq

private def box13229_4_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_4_gram27_run0 0 0 3 4 (83551233910168) false).map Grid.toRows)
private def box13229_4_gram27_left : Option (Grid 12) := box13229_4_gram27_leftRows.map Grid.ofRows
private theorem box13229_4_gram27_left_eq : splitChild? row13229Orientation.signs box13229_4_gram27_run0 0 0 3 4 (83551233910168) false = box13229_4_gram27_left := by decide +kernel

private def box13229_4_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_4_gram27_run0 0 0 3 4 (83551233910168) true).map Grid.toRows)
private def box13229_4_gram27_right : Option (Grid 12) := box13229_4_gram27_rightRows.map Grid.ofRows
private theorem box13229_4_gram27_right_eq : splitChild? row13229Orientation.signs box13229_4_gram27_run0 0 0 3 4 (83551233910168) true = box13229_4_gram27_right := by decide +kernel

private def box13229_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_4_gram27_left.bind (run row13229Orientation.signs 5 0x634063a4639460434031))).map Grid.toRows)
private def box13229_4_gram28_run0 : Option (Grid 12) := box13229_4_gram28_run0Rows.map Grid.ofRows
private theorem box13229_4_gram28_run0_eq : (box13229_4_gram27_left.bind (run row13229Orientation.signs 5 0x634063a4639460434031)) = box13229_4_gram28_run0 := by decide +kernel

private theorem box13229_4_gram28_run : box13229_4_gram27_left.bind (run row13229Orientation.signs 5 0x634063a4639460434031) = box13229_4_gram28_run0 :=
  box13229_4_gram28_run0_eq

def box13229_4_gram28 : Tree 12 := .close 5 0x634063a4639460434031
private theorem box13229_4_gram28_checked : box13229_4_gram28.checkToFrom row13229Orientation.signs (fun _ => false) box13229_4_gram27_left = true :=
  Tree.checkToFrom_close_eq box13229_4_gram28_run (by decide +kernel)

private def box13229_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_4_gram27_right.bind (run row13229Orientation.signs 8 0xa0646083a0638640634063a484a34031))).map Grid.toRows)
private def box13229_4_gram29_run0 : Option (Grid 12) := box13229_4_gram29_run0Rows.map Grid.ofRows
private theorem box13229_4_gram29_run0_eq : (box13229_4_gram27_right.bind (run row13229Orientation.signs 8 0xa0646083a0638640634063a484a34031)) = box13229_4_gram29_run0 := by decide +kernel

private theorem box13229_4_gram29_run : box13229_4_gram27_right.bind (run row13229Orientation.signs 8 0xa0646083a0638640634063a484a34031) = box13229_4_gram29_run0 :=
  box13229_4_gram29_run0_eq

def box13229_4_gram29 : Tree 12 := .close 8 0xa0646083a0638640634063a484a34031
private theorem box13229_4_gram29_checked : box13229_4_gram29.checkToFrom row13229Orientation.signs (fun _ => false) box13229_4_gram27_right = true :=
  Tree.checkToFrom_close_eq box13229_4_gram29_run (by decide +kernel)

def box13229_4_gram27 : Tree 12 := .split 6 0x60a363b9b3a763a4ba43a031 3 4 (83551233910168) box13229_4_gram28 box13229_4_gram29
private theorem box13229_4_gram27_checked : box13229_4_gram27.checkToFrom row13229Orientation.signs (fun _ => false) box13229_4_gram26_left = true :=
  Tree.checkToFrom_split_eq box13229_4_gram27_run box13229_4_gram27_left_eq box13229_4_gram27_right_eq box13229_4_gram28_checked box13229_4_gram29_checked

private def box13229_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_4_gram26_right.bind (run row13229Orientation.signs 6 0x432042a9429692a6a230a031))).map Grid.toRows)
private def box13229_4_gram30_run0 : Option (Grid 12) := box13229_4_gram30_run0Rows.map Grid.ofRows
private theorem box13229_4_gram30_run0_eq : (box13229_4_gram26_right.bind (run row13229Orientation.signs 6 0x432042a9429692a6a230a031)) = box13229_4_gram30_run0 := by decide +kernel

private theorem box13229_4_gram30_run : box13229_4_gram26_right.bind (run row13229Orientation.signs 6 0x432042a9429692a6a230a031) = box13229_4_gram30_run0 :=
  box13229_4_gram30_run0_eq

def box13229_4_gram30 : Tree 12 := .close 6 0x432042a9429692a6a230a031
private theorem box13229_4_gram30_checked : box13229_4_gram30.checkToFrom row13229Orientation.signs (fun _ => false) box13229_4_gram26_right = true :=
  Tree.checkToFrom_close_eq box13229_4_gram30_run (by decide +kernel)

def box13229_4_gram26 : Tree 12 := .split 2 0xa0414031 3 10 (-88303735957386) box13229_4_gram27 box13229_4_gram30
private theorem box13229_4_gram26_checked : box13229_4_gram26.checkToFrom row13229Orientation.signs (fun _ => false) box13229_4_gram18_right = true :=
  Tree.checkToFrom_split_eq box13229_4_gram26_run box13229_4_gram26_left_eq box13229_4_gram26_right_eq box13229_4_gram27_checked box13229_4_gram30_checked

def box13229_4_gram18 : Tree 12 := .split 1 0xa083 3 4 (61669135916082) box13229_4_gram19 box13229_4_gram26
private theorem box13229_4_gram18_checked : box13229_4_gram18.checkToFrom row13229Orientation.signs (fun _ => false) box13229_4_gram17_left = true :=
  Tree.checkToFrom_split_eq box13229_4_gram18_run box13229_4_gram18_left_eq box13229_4_gram18_right_eq box13229_4_gram19_checked box13229_4_gram26_checked

private def box13229_4_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_4_gram17_right.bind (run row13229Orientation.signs 12 0xa82182a992a6a296a2312130321092a621a3a230a08181a3))).map Grid.toRows)
private def box13229_4_gram31_run0 : Option (Grid 12) := box13229_4_gram31_run0Rows.map Grid.ofRows
private theorem box13229_4_gram31_run0_eq : (box13229_4_gram17_right.bind (run row13229Orientation.signs 12 0xa82182a992a6a296a2312130321092a621a3a230a08181a3)) = box13229_4_gram31_run0 := by decide +kernel

private theorem box13229_4_gram31_run : box13229_4_gram17_right.bind (run row13229Orientation.signs 12 0xa82182a992a6a296a2312130321092a621a3a230a08181a3) = box13229_4_gram31_run0 :=
  box13229_4_gram31_run0_eq

def box13229_4_gram31 : Tree 12 := .close 12 0xa82182a992a6a296a2312130321092a621a3a230a08181a3
private theorem box13229_4_gram31_checked : box13229_4_gram31.checkToFrom row13229Orientation.signs (fun _ => false) box13229_4_gram17_right = true :=
  Tree.checkToFrom_close_eq box13229_4_gram31_run (by decide +kernel)

def box13229_4_gram17 : Tree 12 := .split 0 0x0 3 10 (-64837470614227) box13229_4_gram18 box13229_4_gram31
private theorem box13229_4_gram17_checked : box13229_4_gram17.checkToFrom row13229Orientation.signs (fun _ => false) box13229_4_gram16_left = true :=
  Tree.checkToFrom_split_eq box13229_4_gram17_run box13229_4_gram17_left_eq box13229_4_gram17_right_eq box13229_4_gram18_checked box13229_4_gram31_checked

private def box13229_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_4_gram16_right.bind (run row13229Orientation.signs 1 0x3041))).map Grid.toRows)
private def box13229_4_gram32_run0 : Option (Grid 12) := box13229_4_gram32_run0Rows.map Grid.ofRows
private theorem box13229_4_gram32_run0_eq : (box13229_4_gram16_right.bind (run row13229Orientation.signs 1 0x3041)) = box13229_4_gram32_run0 := by decide +kernel

private theorem box13229_4_gram32_run : box13229_4_gram16_right.bind (run row13229Orientation.signs 1 0x3041) = box13229_4_gram32_run0 :=
  box13229_4_gram32_run0_eq

def box13229_4_gram32 : Tree 12 := .close 1 0x3041
private theorem box13229_4_gram32_checked : box13229_4_gram32.checkToFrom row13229Orientation.signs (fun _ => false) box13229_4_gram16_right = true :=
  Tree.checkToFrom_close_eq box13229_4_gram32_run (by decide +kernel)

def box13229_4_gram16 : Tree 12 := .split 0 0x0 3 4 (105433331904254) box13229_4_gram17 box13229_4_gram32
private theorem box13229_4_gram16_checked : box13229_4_gram16.checkToFrom row13229Orientation.signs (fun _ => false) box13229_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box13229_4_gram16_run box13229_4_gram16_left_eq box13229_4_gram16_right_eq box13229_4_gram17_checked box13229_4_gram32_checked

def box13229_4_gram0 : Tree 12 := .split 10 0xa29692a6a29632102130321061a4b694a0832130 3 10 (-111770001300544) box13229_4_gram1 box13229_4_gram16
private theorem box13229_4_gram0_checked : box13229_4_gram0.checkToFrom row13229Orientation.signs (fun _ => false) box13229_4_start = true :=
  Tree.checkToFrom_split_eq box13229_4_gram0_run box13229_4_gram0_left_eq box13229_4_gram0_right_eq box13229_4_gram1_checked box13229_4_gram16_checked

def box13229_4 : CoherenceTree 12 := .box box13229_4_gram0

theorem box13229_4_checked : box13229_4.withAngles row13229Pattern row13229Orientation.signs row13229Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13229Pattern) (s := row13229Orientation.signs) (cuts := row13229Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box13229_4_gram0)
    box13229_4_start_eq box13229_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
