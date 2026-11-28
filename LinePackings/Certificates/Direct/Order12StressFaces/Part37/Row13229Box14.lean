module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13229Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13229Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13229 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13229_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13229Pattern row13229Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box13229_14_start : Option (Grid 12) := box13229_14_startRows.map Grid.ofRows
private theorem box13229_14_start_eq : (some (angleStart row13229Pattern row13229Cuts (208959985835573, 209329421742506))) = box13229_14_start := by decide +kernel

private def box13229_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_14_start.bind (run row13229Orientation.signs 12 0xa29642962130321092a6a29692a6a29661a4b694a0832130))).map Grid.toRows)
private def box13229_14_gram0_run0 : Option (Grid 12) := box13229_14_gram0_run0Rows.map Grid.ofRows
private theorem box13229_14_gram0_run0_eq : (box13229_14_start.bind (run row13229Orientation.signs 12 0xa29642962130321092a6a29692a6a29661a4b694a0832130)) = box13229_14_gram0_run0 := by decide +kernel

private theorem box13229_14_gram0_run : box13229_14_start.bind (run row13229Orientation.signs 12 0xa29642962130321092a6a29692a6a29661a4b694a0832130) = box13229_14_gram0_run0 :=
  box13229_14_gram0_run0_eq

private def box13229_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_14_gram0_run0 0 0 3 10 (-112611713634906) false).map Grid.toRows)
private def box13229_14_gram0_left : Option (Grid 12) := box13229_14_gram0_leftRows.map Grid.ofRows
private theorem box13229_14_gram0_left_eq : splitChild? row13229Orientation.signs box13229_14_gram0_run0 0 0 3 10 (-112611713634906) false = box13229_14_gram0_left := by decide +kernel

private def box13229_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_14_gram0_run0 0 0 3 10 (-112611713634906) true).map Grid.toRows)
private def box13229_14_gram0_right : Option (Grid 12) := box13229_14_gram0_rightRows.map Grid.ofRows
private theorem box13229_14_gram0_right_eq : splitChild? row13229Orientation.signs box13229_14_gram0_run0 0 0 3 10 (-112611713634906) true = box13229_14_gram0_right := by decide +kernel

private def box13229_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_14_gram0_left.bind (run row13229Orientation.signs 5 0xb3a7a394a083ba4343a1))).map Grid.toRows)
private def box13229_14_gram1_run0 : Option (Grid 12) := box13229_14_gram1_run0Rows.map Grid.ofRows
private theorem box13229_14_gram1_run0_eq : (box13229_14_gram0_left.bind (run row13229Orientation.signs 5 0xb3a7a394a083ba4343a1)) = box13229_14_gram1_run0 := by decide +kernel

private theorem box13229_14_gram1_run : box13229_14_gram0_left.bind (run row13229Orientation.signs 5 0xb3a7a394a083ba4343a1) = box13229_14_gram1_run0 :=
  box13229_14_gram1_run0_eq

private def box13229_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_14_gram1_run0 0 0 3 4 (81186014484492) false).map Grid.toRows)
private def box13229_14_gram1_left : Option (Grid 12) := box13229_14_gram1_leftRows.map Grid.ofRows
private theorem box13229_14_gram1_left_eq : splitChild? row13229Orientation.signs box13229_14_gram1_run0 0 0 3 4 (81186014484492) false = box13229_14_gram1_left := by decide +kernel

private def box13229_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_14_gram1_run0 0 0 3 4 (81186014484492) true).map Grid.toRows)
private def box13229_14_gram1_right : Option (Grid 12) := box13229_14_gram1_rightRows.map Grid.ofRows
private theorem box13229_14_gram1_right_eq : splitChild? row13229Orientation.signs box13229_14_gram1_run0 0 0 3 4 (81186014484492) true = box13229_14_gram1_right := by decide +kernel

private theorem box13229_14_gram2_run : box13229_14_gram1_left.bind (run row13229Orientation.signs 0 0x0) = box13229_14_gram1_left :=
  run_from_zero row13229Orientation.signs 0 box13229_14_gram1_left

private def box13229_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_14_gram1_left 0 0 3 4 (54982188371601) false).map Grid.toRows)
private def box13229_14_gram2_left : Option (Grid 12) := box13229_14_gram2_leftRows.map Grid.ofRows
private theorem box13229_14_gram2_left_eq : splitChild? row13229Orientation.signs box13229_14_gram1_left 0 0 3 4 (54982188371601) false = box13229_14_gram2_left := by decide +kernel

private def box13229_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_14_gram1_left 0 0 3 4 (54982188371601) true).map Grid.toRows)
private def box13229_14_gram2_right : Option (Grid 12) := box13229_14_gram2_rightRows.map Grid.ofRows
private theorem box13229_14_gram2_right_eq : splitChild? row13229Orientation.signs box13229_14_gram1_left 0 0 3 4 (54982188371601) true = box13229_14_gram2_right := by decide +kernel

private def box13229_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_14_gram2_left.bind (run row13229Orientation.signs 3 0x63a4a3946394))).map Grid.toRows)
private def box13229_14_gram3_run0 : Option (Grid 12) := box13229_14_gram3_run0Rows.map Grid.ofRows
private theorem box13229_14_gram3_run0_eq : (box13229_14_gram2_left.bind (run row13229Orientation.signs 3 0x63a4a3946394)) = box13229_14_gram3_run0 := by decide +kernel

private theorem box13229_14_gram3_run : box13229_14_gram2_left.bind (run row13229Orientation.signs 3 0x63a4a3946394) = box13229_14_gram3_run0 :=
  box13229_14_gram3_run0_eq

private def box13229_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_14_gram3_run0 0 0 3 10 (-133652704457811) false).map Grid.toRows)
private def box13229_14_gram3_left : Option (Grid 12) := box13229_14_gram3_leftRows.map Grid.ofRows
private theorem box13229_14_gram3_left_eq : splitChild? row13229Orientation.signs box13229_14_gram3_run0 0 0 3 10 (-133652704457811) false = box13229_14_gram3_left := by decide +kernel

private def box13229_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_14_gram3_run0 0 0 3 10 (-133652704457811) true).map Grid.toRows)
private def box13229_14_gram3_right : Option (Grid 12) := box13229_14_gram3_rightRows.map Grid.ofRows
private theorem box13229_14_gram3_right_eq : splitChild? row13229Orientation.signs box13229_14_gram3_run0 0 0 3 10 (-133652704457811) true = box13229_14_gram3_right := by decide +kernel

private def box13229_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_14_gram3_left.bind (run row13229Orientation.signs 32 0x32a0a286824332a090a6a286a8b360a382434263a03132a086b9b3a742b58694a1948493ba73b263b943b64386439143b3a793a463a484a391a3a083ba43a031))).map Grid.toRows)
private def box13229_14_gram4_run0 : Option (Grid 12) := box13229_14_gram4_run0Rows.map Grid.ofRows
private theorem box13229_14_gram4_run0_eq : (box13229_14_gram3_left.bind (run row13229Orientation.signs 32 0x32a0a286824332a090a6a286a8b360a382434263a03132a086b9b3a742b58694a1948493ba73b263b943b64386439143b3a793a463a484a391a3a083ba43a031)) = box13229_14_gram4_run0 := by decide +kernel

private theorem box13229_14_gram4_run : box13229_14_gram3_left.bind (run row13229Orientation.signs 32 0x32a0a286824332a090a6a286a8b360a382434263a03132a086b9b3a742b58694a1948493ba73b263b943b64386439143b3a793a463a484a391a3a083ba43a031) = box13229_14_gram4_run0 :=
  box13229_14_gram4_run0_eq

private def box13229_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_14_gram4_run0 0 0 3 4 (41880275315155) false).map Grid.toRows)
private def box13229_14_gram4_left : Option (Grid 12) := box13229_14_gram4_leftRows.map Grid.ofRows
private theorem box13229_14_gram4_left_eq : splitChild? row13229Orientation.signs box13229_14_gram4_run0 0 0 3 4 (41880275315155) false = box13229_14_gram4_left := by decide +kernel

private def box13229_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_14_gram4_run0 0 0 3 4 (41880275315155) true).map Grid.toRows)
private def box13229_14_gram4_right : Option (Grid 12) := box13229_14_gram4_rightRows.map Grid.ofRows
private theorem box13229_14_gram4_right_eq : splitChild? row13229Orientation.signs box13229_14_gram4_run0 0 0 3 4 (41880275315155) true = box13229_14_gram4_right := by decide +kernel

private def box13229_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_14_gram4_left.bind (run row13229Orientation.signs 27 0x92a6a296926492b342b3324092a6a29692b342b3b2934263b9436340324042a992a6a28693a463a4869484b392b34263b94382434031))).map Grid.toRows)
private def box13229_14_gram5_run0 : Option (Grid 12) := box13229_14_gram5_run0Rows.map Grid.ofRows
private theorem box13229_14_gram5_run0_eq : (box13229_14_gram4_left.bind (run row13229Orientation.signs 27 0x92a6a296926492b342b3324092a6a29692b342b3b2934263b9436340324042a992a6a28693a463a4869484b392b34263b94382434031)) = box13229_14_gram5_run0 := by decide +kernel

private theorem box13229_14_gram5_run : box13229_14_gram4_left.bind (run row13229Orientation.signs 27 0x92a6a296926492b342b3324092a6a29692b342b3b2934263b9436340324042a992a6a28693a463a4869484b392b34263b94382434031) = box13229_14_gram5_run0 :=
  box13229_14_gram5_run0_eq

def box13229_14_gram5 : Tree 12 := .close 27 0x92a6a296926492b342b3324092a6a29692b342b3b2934263b9436340324042a992a6a28693a463a4869484b392b34263b94382434031
private theorem box13229_14_gram5_checked : box13229_14_gram5.checkToFrom row13229Orientation.signs (fun _ => false) box13229_14_gram4_left = true :=
  Tree.checkToFrom_close_eq box13229_14_gram5_run (by decide +kernel)

private def box13229_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_14_gram4_right.bind (run row13229Orientation.signs 7 0xa096a086869484a3904360434031))).map Grid.toRows)
private def box13229_14_gram6_run0 : Option (Grid 12) := box13229_14_gram6_run0Rows.map Grid.ofRows
private theorem box13229_14_gram6_run0_eq : (box13229_14_gram4_right.bind (run row13229Orientation.signs 7 0xa096a086869484a3904360434031)) = box13229_14_gram6_run0 := by decide +kernel

private theorem box13229_14_gram6_run : box13229_14_gram4_right.bind (run row13229Orientation.signs 7 0xa096a086869484a3904360434031) = box13229_14_gram6_run0 :=
  box13229_14_gram6_run0_eq

def box13229_14_gram6 : Tree 12 := .close 7 0xa096a086869484a3904360434031
private theorem box13229_14_gram6_checked : box13229_14_gram6.checkToFrom row13229Orientation.signs (fun _ => false) box13229_14_gram4_right = true :=
  Tree.checkToFrom_close_eq box13229_14_gram6_run (by decide +kernel)

def box13229_14_gram4 : Tree 12 := .split 32 0x32a0a286824332a090a6a286a8b360a382434263a03132a086b9b3a742b58694a1948493ba73b263b943b64386439143b3a793a463a484a391a3a083ba43a031 3 4 (41880275315155) box13229_14_gram5 box13229_14_gram6
private theorem box13229_14_gram4_checked : box13229_14_gram4.checkToFrom row13229Orientation.signs (fun _ => false) box13229_14_gram3_left = true :=
  Tree.checkToFrom_split_eq box13229_14_gram4_run box13229_14_gram4_left_eq box13229_14_gram4_right_eq box13229_14_gram5_checked box13229_14_gram6_checked

private theorem box13229_14_gram7_run : box13229_14_gram3_right.bind (run row13229Orientation.signs 0 0x0) = box13229_14_gram3_right :=
  run_from_zero row13229Orientation.signs 0 box13229_14_gram3_right

private def box13229_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_14_gram3_right 0 0 3 4 (41880275315155) false).map Grid.toRows)
private def box13229_14_gram7_left : Option (Grid 12) := box13229_14_gram7_leftRows.map Grid.ofRows
private theorem box13229_14_gram7_left_eq : splitChild? row13229Orientation.signs box13229_14_gram3_right 0 0 3 4 (41880275315155) false = box13229_14_gram7_left := by decide +kernel

private def box13229_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_14_gram3_right 0 0 3 4 (41880275315155) true).map Grid.toRows)
private def box13229_14_gram7_right : Option (Grid 12) := box13229_14_gram7_rightRows.map Grid.ofRows
private theorem box13229_14_gram7_right_eq : splitChild? row13229Orientation.signs box13229_14_gram3_right 0 0 3 4 (41880275315155) true = box13229_14_gram7_right := by decide +kernel

private def box13229_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_14_gram7_left.bind (run row13229Orientation.signs 14 0x213032404263324042633240426342b5b263b64332a063a4a0434031))).map Grid.toRows)
private def box13229_14_gram8_run0 : Option (Grid 12) := box13229_14_gram8_run0Rows.map Grid.ofRows
private theorem box13229_14_gram8_run0_eq : (box13229_14_gram7_left.bind (run row13229Orientation.signs 14 0x213032404263324042633240426342b5b263b64332a063a4a0434031)) = box13229_14_gram8_run0 := by decide +kernel

private theorem box13229_14_gram8_run : box13229_14_gram7_left.bind (run row13229Orientation.signs 14 0x213032404263324042633240426342b5b263b64332a063a4a0434031) = box13229_14_gram8_run0 :=
  box13229_14_gram8_run0_eq

private def box13229_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_14_gram8_run0 0 0 3 10 (-123132209046359) false).map Grid.toRows)
private def box13229_14_gram8_left : Option (Grid 12) := box13229_14_gram8_leftRows.map Grid.ofRows
private theorem box13229_14_gram8_left_eq : splitChild? row13229Orientation.signs box13229_14_gram8_run0 0 0 3 10 (-123132209046359) false = box13229_14_gram8_left := by decide +kernel

private def box13229_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_14_gram8_run0 0 0 3 10 (-123132209046359) true).map Grid.toRows)
private def box13229_14_gram8_right : Option (Grid 12) := box13229_14_gram8_rightRows.map Grid.ofRows
private theorem box13229_14_gram8_right_eq : splitChild? row13229Orientation.signs box13229_14_gram8_run0 0 0 3 10 (-123132209046359) true = box13229_14_gram8_right := by decide +kernel

private def box13229_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_14_gram8_left.bind (run row13229Orientation.signs 22 0x206442b36042b3a7ba64326442b3b6323240b3a7ba6442b36043b6323240b3a763a442a3ba43b24332404210))).map Grid.toRows)
private def box13229_14_gram9_run0 : Option (Grid 12) := box13229_14_gram9_run0Rows.map Grid.ofRows
private theorem box13229_14_gram9_run0_eq : (box13229_14_gram8_left.bind (run row13229Orientation.signs 22 0x206442b36042b3a7ba64326442b3b6323240b3a7ba6442b36043b6323240b3a763a442a3ba43b24332404210)) = box13229_14_gram9_run0 := by decide +kernel

private theorem box13229_14_gram9_run : box13229_14_gram8_left.bind (run row13229Orientation.signs 22 0x206442b36042b3a7ba64326442b3b6323240b3a7ba6442b36043b6323240b3a763a442a3ba43b24332404210) = box13229_14_gram9_run0 :=
  box13229_14_gram9_run0_eq

def box13229_14_gram9 : Tree 12 := .close 22 0x206442b36042b3a7ba64326442b3b6323240b3a7ba6442b36043b6323240b3a763a442a3ba43b24332404210
private theorem box13229_14_gram9_checked : box13229_14_gram9.checkToFrom row13229Orientation.signs (fun _ => false) box13229_14_gram8_left = true :=
  Tree.checkToFrom_close_eq box13229_14_gram9_run (by decide +kernel)

private def box13229_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_14_gram8_right.bind (run row13229Orientation.signs 20 0x32b4326442b33240b3a7ba6442b34263b6323240b3a742b3b2634263ba4332404210b3a763a4ba43))).map Grid.toRows)
private def box13229_14_gram10_run0 : Option (Grid 12) := box13229_14_gram10_run0Rows.map Grid.ofRows
private theorem box13229_14_gram10_run0_eq : (box13229_14_gram8_right.bind (run row13229Orientation.signs 20 0x32b4326442b33240b3a7ba6442b34263b6323240b3a742b3b2634263ba4332404210b3a763a4ba43)) = box13229_14_gram10_run0 := by decide +kernel

private theorem box13229_14_gram10_run : box13229_14_gram8_right.bind (run row13229Orientation.signs 20 0x32b4326442b33240b3a7ba6442b34263b6323240b3a742b3b2634263ba4332404210b3a763a4ba43) = box13229_14_gram10_run0 :=
  box13229_14_gram10_run0_eq

def box13229_14_gram10 : Tree 12 := .close 20 0x32b4326442b33240b3a7ba6442b34263b6323240b3a742b3b2634263ba4332404210b3a763a4ba43
private theorem box13229_14_gram10_checked : box13229_14_gram10.checkToFrom row13229Orientation.signs (fun _ => false) box13229_14_gram8_right = true :=
  Tree.checkToFrom_close_eq box13229_14_gram10_run (by decide +kernel)

def box13229_14_gram8 : Tree 12 := .split 14 0x213032404263324042633240426342b5b263b64332a063a4a0434031 3 10 (-123132209046359) box13229_14_gram9 box13229_14_gram10
private theorem box13229_14_gram8_checked : box13229_14_gram8.checkToFrom row13229Orientation.signs (fun _ => false) box13229_14_gram7_left = true :=
  Tree.checkToFrom_split_eq box13229_14_gram8_run box13229_14_gram8_left_eq box13229_14_gram8_right_eq box13229_14_gram9_checked box13229_14_gram10_checked

private def box13229_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_14_gram7_right.bind (run row13229Orientation.signs 7 0x604360323260634063a460434031))).map Grid.toRows)
private def box13229_14_gram11_run0 : Option (Grid 12) := box13229_14_gram11_run0Rows.map Grid.ofRows
private theorem box13229_14_gram11_run0_eq : (box13229_14_gram7_right.bind (run row13229Orientation.signs 7 0x604360323260634063a460434031)) = box13229_14_gram11_run0 := by decide +kernel

private theorem box13229_14_gram11_run : box13229_14_gram7_right.bind (run row13229Orientation.signs 7 0x604360323260634063a460434031) = box13229_14_gram11_run0 :=
  box13229_14_gram11_run0_eq

def box13229_14_gram11 : Tree 12 := .close 7 0x604360323260634063a460434031
private theorem box13229_14_gram11_checked : box13229_14_gram11.checkToFrom row13229Orientation.signs (fun _ => false) box13229_14_gram7_right = true :=
  Tree.checkToFrom_close_eq box13229_14_gram11_run (by decide +kernel)

def box13229_14_gram7 : Tree 12 := .split 0 0x0 3 4 (41880275315155) box13229_14_gram8 box13229_14_gram11
private theorem box13229_14_gram7_checked : box13229_14_gram7.checkToFrom row13229Orientation.signs (fun _ => false) box13229_14_gram3_right = true :=
  Tree.checkToFrom_split_eq box13229_14_gram7_run box13229_14_gram7_left_eq box13229_14_gram7_right_eq box13229_14_gram8_checked box13229_14_gram11_checked

def box13229_14_gram3 : Tree 12 := .split 3 0x63a4a3946394 3 10 (-133652704457811) box13229_14_gram4 box13229_14_gram7
private theorem box13229_14_gram3_checked : box13229_14_gram3.checkToFrom row13229Orientation.signs (fun _ => false) box13229_14_gram2_left = true :=
  Tree.checkToFrom_split_eq box13229_14_gram3_run box13229_14_gram3_left_eq box13229_14_gram3_right_eq box13229_14_gram4_checked box13229_14_gram7_checked

private def box13229_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_14_gram2_right.bind (run row13229Orientation.signs 5 0x6430604363a463944031))).map Grid.toRows)
private def box13229_14_gram12_run0 : Option (Grid 12) := box13229_14_gram12_run0Rows.map Grid.ofRows
private theorem box13229_14_gram12_run0_eq : (box13229_14_gram2_right.bind (run row13229Orientation.signs 5 0x6430604363a463944031)) = box13229_14_gram12_run0 := by decide +kernel

private theorem box13229_14_gram12_run : box13229_14_gram2_right.bind (run row13229Orientation.signs 5 0x6430604363a463944031) = box13229_14_gram12_run0 :=
  box13229_14_gram12_run0_eq

def box13229_14_gram12 : Tree 12 := .close 5 0x6430604363a463944031
private theorem box13229_14_gram12_checked : box13229_14_gram12.checkToFrom row13229Orientation.signs (fun _ => false) box13229_14_gram2_right = true :=
  Tree.checkToFrom_close_eq box13229_14_gram12_run (by decide +kernel)

def box13229_14_gram2 : Tree 12 := .split 0 0x0 3 4 (54982188371601) box13229_14_gram3 box13229_14_gram12
private theorem box13229_14_gram2_checked : box13229_14_gram2.checkToFrom row13229Orientation.signs (fun _ => false) box13229_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box13229_14_gram2_run box13229_14_gram2_left_eq box13229_14_gram2_right_eq box13229_14_gram3_checked box13229_14_gram12_checked

private def box13229_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_14_gram1_right.bind (run row13229Orientation.signs 17 0x40636043403163b943a960b893a6b085b9a4b6a486a463a4b89484a3ba43b0434031))).map Grid.toRows)
private def box13229_14_gram13_run0 : Option (Grid 12) := box13229_14_gram13_run0Rows.map Grid.ofRows
private theorem box13229_14_gram13_run0_eq : (box13229_14_gram1_right.bind (run row13229Orientation.signs 17 0x40636043403163b943a960b893a6b085b9a4b6a486a463a4b89484a3ba43b0434031)) = box13229_14_gram13_run0 := by decide +kernel

private theorem box13229_14_gram13_run : box13229_14_gram1_right.bind (run row13229Orientation.signs 17 0x40636043403163b943a960b893a6b085b9a4b6a486a463a4b89484a3ba43b0434031) = box13229_14_gram13_run0 :=
  box13229_14_gram13_run0_eq

def box13229_14_gram13 : Tree 12 := .close 17 0x40636043403163b943a960b893a6b085b9a4b6a486a463a4b89484a3ba43b0434031
private theorem box13229_14_gram13_checked : box13229_14_gram13.checkToFrom row13229Orientation.signs (fun _ => false) box13229_14_gram1_right = true :=
  Tree.checkToFrom_close_eq box13229_14_gram13_run (by decide +kernel)

def box13229_14_gram1 : Tree 12 := .split 5 0xb3a7a394a083ba4343a1 3 4 (81186014484492) box13229_14_gram2 box13229_14_gram13
private theorem box13229_14_gram1_checked : box13229_14_gram1.checkToFrom row13229Orientation.signs (fun _ => false) box13229_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box13229_14_gram1_run box13229_14_gram1_left_eq box13229_14_gram1_right_eq box13229_14_gram2_checked box13229_14_gram13_checked

private theorem box13229_14_gram14_run : box13229_14_gram0_right.bind (run row13229Orientation.signs 0 0x0) = box13229_14_gram0_right :=
  run_from_zero row13229Orientation.signs 0 box13229_14_gram0_right

private def box13229_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_14_gram0_right 0 0 3 4 (107029183785389) false).map Grid.toRows)
private def box13229_14_gram14_left : Option (Grid 12) := box13229_14_gram14_leftRows.map Grid.ofRows
private theorem box13229_14_gram14_left_eq : splitChild? row13229Orientation.signs box13229_14_gram0_right 0 0 3 4 (107029183785389) false = box13229_14_gram14_left := by decide +kernel

private def box13229_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_14_gram0_right 0 0 3 4 (107029183785389) true).map Grid.toRows)
private def box13229_14_gram14_right : Option (Grid 12) := box13229_14_gram14_rightRows.map Grid.ofRows
private theorem box13229_14_gram14_right_eq : splitChild? row13229Orientation.signs box13229_14_gram0_right 0 0 3 4 (107029183785389) true = box13229_14_gram14_right := by decide +kernel

private def box13229_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_14_gram14_left.bind (run row13229Orientation.signs 1 0x4031))).map Grid.toRows)
private def box13229_14_gram15_run0 : Option (Grid 12) := box13229_14_gram15_run0Rows.map Grid.ofRows
private theorem box13229_14_gram15_run0_eq : (box13229_14_gram14_left.bind (run row13229Orientation.signs 1 0x4031)) = box13229_14_gram15_run0 := by decide +kernel

private theorem box13229_14_gram15_run : box13229_14_gram14_left.bind (run row13229Orientation.signs 1 0x4031) = box13229_14_gram15_run0 :=
  box13229_14_gram15_run0_eq

private def box13229_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_14_gram15_run0 0 0 3 10 (-70695037946808) false).map Grid.toRows)
private def box13229_14_gram15_left : Option (Grid 12) := box13229_14_gram15_leftRows.map Grid.ofRows
private theorem box13229_14_gram15_left_eq : splitChild? row13229Orientation.signs box13229_14_gram15_run0 0 0 3 10 (-70695037946808) false = box13229_14_gram15_left := by decide +kernel

private def box13229_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_14_gram15_run0 0 0 3 10 (-70695037946808) true).map Grid.toRows)
private def box13229_14_gram15_right : Option (Grid 12) := box13229_14_gram15_rightRows.map Grid.ofRows
private theorem box13229_14_gram15_right_eq : splitChild? row13229Orientation.signs box13229_14_gram15_run0 0 0 3 10 (-70695037946808) true = box13229_14_gram15_right := by decide +kernel

private def box13229_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_14_gram15_left.bind (run row13229Orientation.signs 1 0xa083))).map Grid.toRows)
private def box13229_14_gram16_run0 : Option (Grid 12) := box13229_14_gram16_run0Rows.map Grid.ofRows
private theorem box13229_14_gram16_run0_eq : (box13229_14_gram15_left.bind (run row13229Orientation.signs 1 0xa083)) = box13229_14_gram16_run0 := by decide +kernel

private theorem box13229_14_gram16_run : box13229_14_gram15_left.bind (run row13229Orientation.signs 1 0xa083) = box13229_14_gram16_run0 :=
  box13229_14_gram16_run0_eq

private def box13229_14_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_14_gram16_run0 0 0 3 4 (67903773022049) false).map Grid.toRows)
private def box13229_14_gram16_left : Option (Grid 12) := box13229_14_gram16_leftRows.map Grid.ofRows
private theorem box13229_14_gram16_left_eq : splitChild? row13229Orientation.signs box13229_14_gram16_run0 0 0 3 4 (67903773022049) false = box13229_14_gram16_left := by decide +kernel

private def box13229_14_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_14_gram16_run0 0 0 3 4 (67903773022049) true).map Grid.toRows)
private def box13229_14_gram16_right : Option (Grid 12) := box13229_14_gram16_rightRows.map Grid.ofRows
private theorem box13229_14_gram16_right_eq : splitChild? row13229Orientation.signs box13229_14_gram16_run0 0 0 3 4 (67903773022049) true = box13229_14_gram16_right := by decide +kernel

private def box13229_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_14_gram16_left.bind (run row13229Orientation.signs 1 0x6394))).map Grid.toRows)
private def box13229_14_gram17_run0 : Option (Grid 12) := box13229_14_gram17_run0Rows.map Grid.ofRows
private theorem box13229_14_gram17_run0_eq : (box13229_14_gram16_left.bind (run row13229Orientation.signs 1 0x6394)) = box13229_14_gram17_run0 := by decide +kernel

private theorem box13229_14_gram17_run : box13229_14_gram16_left.bind (run row13229Orientation.signs 1 0x6394) = box13229_14_gram17_run0 :=
  box13229_14_gram17_run0_eq

private def box13229_14_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_14_gram17_run0 0 0 3 10 (-91653375790857) false).map Grid.toRows)
private def box13229_14_gram17_left : Option (Grid 12) := box13229_14_gram17_leftRows.map Grid.ofRows
private theorem box13229_14_gram17_left_eq : splitChild? row13229Orientation.signs box13229_14_gram17_run0 0 0 3 10 (-91653375790857) false = box13229_14_gram17_left := by decide +kernel

private def box13229_14_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_14_gram17_run0 0 0 3 10 (-91653375790857) true).map Grid.toRows)
private def box13229_14_gram17_right : Option (Grid 12) := box13229_14_gram17_rightRows.map Grid.ofRows
private theorem box13229_14_gram17_right_eq : splitChild? row13229Orientation.signs box13229_14_gram17_run0 0 0 3 10 (-91653375790857) true = box13229_14_gram17_right := by decide +kernel

private def box13229_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_14_gram17_left.bind (run row13229Orientation.signs 3 0xa03163a4a083))).map Grid.toRows)
private def box13229_14_gram18_run0 : Option (Grid 12) := box13229_14_gram18_run0Rows.map Grid.ofRows
private theorem box13229_14_gram18_run0_eq : (box13229_14_gram17_left.bind (run row13229Orientation.signs 3 0xa03163a4a083)) = box13229_14_gram18_run0 := by decide +kernel

private theorem box13229_14_gram18_run : box13229_14_gram17_left.bind (run row13229Orientation.signs 3 0xa03163a4a083) = box13229_14_gram18_run0 :=
  box13229_14_gram18_run0_eq

private def box13229_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_14_gram18_run0 0 0 3 4 (48341067640379) false).map Grid.toRows)
private def box13229_14_gram18_left : Option (Grid 12) := box13229_14_gram18_leftRows.map Grid.ofRows
private theorem box13229_14_gram18_left_eq : splitChild? row13229Orientation.signs box13229_14_gram18_run0 0 0 3 4 (48341067640379) false = box13229_14_gram18_left := by decide +kernel

private def box13229_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_14_gram18_run0 0 0 3 4 (48341067640379) true).map Grid.toRows)
private def box13229_14_gram18_right : Option (Grid 12) := box13229_14_gram18_rightRows.map Grid.ofRows
private theorem box13229_14_gram18_right_eq : splitChild? row13229Orientation.signs box13229_14_gram18_run0 0 0 3 4 (48341067640379) true = box13229_14_gram18_right := by decide +kernel

private def box13229_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_14_gram18_left.bind (run row13229Orientation.signs 5 0x746376a3421063a44031))).map Grid.toRows)
private def box13229_14_gram19_run0 : Option (Grid 12) := box13229_14_gram19_run0Rows.map Grid.ofRows
private theorem box13229_14_gram19_run0_eq : (box13229_14_gram18_left.bind (run row13229Orientation.signs 5 0x746376a3421063a44031)) = box13229_14_gram19_run0 := by decide +kernel

private theorem box13229_14_gram19_run : box13229_14_gram18_left.bind (run row13229Orientation.signs 5 0x746376a3421063a44031) = box13229_14_gram19_run0 :=
  box13229_14_gram19_run0_eq

private def box13229_14_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_14_gram19_run0 0 0 3 10 (-102132544712882) false).map Grid.toRows)
private def box13229_14_gram19_left : Option (Grid 12) := box13229_14_gram19_leftRows.map Grid.ofRows
private theorem box13229_14_gram19_left_eq : splitChild? row13229Orientation.signs box13229_14_gram19_run0 0 0 3 10 (-102132544712882) false = box13229_14_gram19_left := by decide +kernel

private def box13229_14_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_14_gram19_run0 0 0 3 10 (-102132544712882) true).map Grid.toRows)
private def box13229_14_gram19_right : Option (Grid 12) := box13229_14_gram19_rightRows.map Grid.ofRows
private theorem box13229_14_gram19_right_eq : splitChild? row13229Orientation.signs box13229_14_gram19_run0 0 0 3 10 (-102132544712882) true = box13229_14_gram19_right := by decide +kernel

private def box13229_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_14_gram19_left.bind (run row13229Orientation.signs 12 0x324042633240426342b5b263b64332a0b3a763a4ba43a043))).map Grid.toRows)
private def box13229_14_gram20_run0 : Option (Grid 12) := box13229_14_gram20_run0Rows.map Grid.ofRows
private theorem box13229_14_gram20_run0_eq : (box13229_14_gram19_left.bind (run row13229Orientation.signs 12 0x324042633240426342b5b263b64332a0b3a763a4ba43a043)) = box13229_14_gram20_run0 := by decide +kernel

private theorem box13229_14_gram20_run : box13229_14_gram19_left.bind (run row13229Orientation.signs 12 0x324042633240426342b5b263b64332a0b3a763a4ba43a043) = box13229_14_gram20_run0 :=
  box13229_14_gram20_run0_eq

private def box13229_14_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_14_gram20_run0 0 0 3 4 (38559714949544) false).map Grid.toRows)
private def box13229_14_gram20_left : Option (Grid 12) := box13229_14_gram20_leftRows.map Grid.ofRows
private theorem box13229_14_gram20_left_eq : splitChild? row13229Orientation.signs box13229_14_gram20_run0 0 0 3 4 (38559714949544) false = box13229_14_gram20_left := by decide +kernel

private def box13229_14_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_14_gram20_run0 0 0 3 4 (38559714949544) true).map Grid.toRows)
private def box13229_14_gram20_right : Option (Grid 12) := box13229_14_gram20_rightRows.map Grid.ofRows
private theorem box13229_14_gram20_right_eq : splitChild? row13229Orientation.signs box13229_14_gram20_run0 0 0 3 4 (38559714949544) true = box13229_14_gram20_right := by decide +kernel

private def box13229_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_14_gram20_left.bind (run row13229Orientation.signs 18 0x326442b33210b3a7ba64b632324021402130b3a7ba644263b632324063a44263b2434031))).map Grid.toRows)
private def box13229_14_gram21_run0 : Option (Grid 12) := box13229_14_gram21_run0Rows.map Grid.ofRows
private theorem box13229_14_gram21_run0_eq : (box13229_14_gram20_left.bind (run row13229Orientation.signs 18 0x326442b33210b3a7ba64b632324021402130b3a7ba644263b632324063a44263b2434031)) = box13229_14_gram21_run0 := by decide +kernel

private theorem box13229_14_gram21_run : box13229_14_gram20_left.bind (run row13229Orientation.signs 18 0x326442b33210b3a7ba64b632324021402130b3a7ba644263b632324063a44263b2434031) = box13229_14_gram21_run0 :=
  box13229_14_gram21_run0_eq

def box13229_14_gram21 : Tree 12 := .close 18 0x326442b33210b3a7ba64b632324021402130b3a7ba644263b632324063a44263b2434031
private theorem box13229_14_gram21_checked : box13229_14_gram21.checkToFrom row13229Orientation.signs (fun _ => false) box13229_14_gram20_left = true :=
  Tree.checkToFrom_close_eq box13229_14_gram21_run (by decide +kernel)

private def box13229_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_14_gram20_right.bind (run row13229Orientation.signs 4 0x4320324140312130))).map Grid.toRows)
private def box13229_14_gram22_run0 : Option (Grid 12) := box13229_14_gram22_run0Rows.map Grid.ofRows
private theorem box13229_14_gram22_run0_eq : (box13229_14_gram20_right.bind (run row13229Orientation.signs 4 0x4320324140312130)) = box13229_14_gram22_run0 := by decide +kernel

private theorem box13229_14_gram22_run : box13229_14_gram20_right.bind (run row13229Orientation.signs 4 0x4320324140312130) = box13229_14_gram22_run0 :=
  box13229_14_gram22_run0_eq

def box13229_14_gram22 : Tree 12 := .close 4 0x4320324140312130
private theorem box13229_14_gram22_checked : box13229_14_gram22.checkToFrom row13229Orientation.signs (fun _ => false) box13229_14_gram20_right = true :=
  Tree.checkToFrom_close_eq box13229_14_gram22_run (by decide +kernel)

def box13229_14_gram20 : Tree 12 := .split 12 0x324042633240426342b5b263b64332a0b3a763a4ba43a043 3 4 (38559714949544) box13229_14_gram21 box13229_14_gram22
private theorem box13229_14_gram20_checked : box13229_14_gram20.checkToFrom row13229Orientation.signs (fun _ => false) box13229_14_gram19_left = true :=
  Tree.checkToFrom_split_eq box13229_14_gram20_run box13229_14_gram20_left_eq box13229_14_gram20_right_eq box13229_14_gram21_checked box13229_14_gram22_checked

private def box13229_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_14_gram19_right.bind (run row13229Orientation.signs 32 0x21a3a26342632130321021a3a2632130321021a3a2632130321021a3a2632130321021a3a2632130321021a3a263213032102163213032102163213032102130321021633240214021304263614332a063a4a043a031))).map Grid.toRows)
private def box13229_14_gram23_run0 : Option (Grid 12) := box13229_14_gram23_run0Rows.map Grid.ofRows
private theorem box13229_14_gram23_run0_eq : (box13229_14_gram19_right.bind (run row13229Orientation.signs 32 0x21a3a26342632130321021a3a2632130321021a3a2632130321021a3a2632130321021a3a2632130321021a3a263213032102163213032102163213032102130321021633240214021304263614332a063a4a043a031)) = box13229_14_gram23_run0 := by decide +kernel

private def box13229_14_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_14_gram23_run0.bind (run row13229Orientation.signs 11 0x21a3a26342632130321021a3a2632130321021a3a263))).map Grid.toRows)
private def box13229_14_gram23_run32 : Option (Grid 12) := box13229_14_gram23_run32Rows.map Grid.ofRows
private theorem box13229_14_gram23_run32_eq : (box13229_14_gram23_run0.bind (run row13229Orientation.signs 11 0x21a3a26342632130321021a3a2632130321021a3a263)) = box13229_14_gram23_run32 := by decide +kernel

private theorem box13229_14_gram23_run : box13229_14_gram19_right.bind (run row13229Orientation.signs 43 0x21a3a26342632130321021a3a2632130321021a3a2632130321021a3a2632130321021a3a2632130321021a3a263213032102163213032102163213032102130321021633240214021304263614332a063a4a043a031) = box13229_14_gram23_run32 :=
  run_from_eq row13229Orientation.signs 32 11 0x21a3a26342632130321021a3a2632130321021a3a2632130321021a3a2632130321021a3a2632130321021a3a263213032102163213032102163213032102130321021633240214021304263614332a063a4a043a031 box13229_14_gram23_run0_eq (box13229_14_gram23_run32_eq)

private def box13229_14_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_14_gram23_run32 0 0 3 4 (38559714949544) false).map Grid.toRows)
private def box13229_14_gram23_left : Option (Grid 12) := box13229_14_gram23_leftRows.map Grid.ofRows
private theorem box13229_14_gram23_left_eq : splitChild? row13229Orientation.signs box13229_14_gram23_run32 0 0 3 4 (38559714949544) false = box13229_14_gram23_left := by decide +kernel

private def box13229_14_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_14_gram23_run32 0 0 3 4 (38559714949544) true).map Grid.toRows)
private def box13229_14_gram23_right : Option (Grid 12) := box13229_14_gram23_rightRows.map Grid.ofRows
private theorem box13229_14_gram23_right_eq : splitChild? row13229Orientation.signs box13229_14_gram23_run32 0 0 3 4 (38559714949544) true = box13229_14_gram23_right := by decide +kernel

private def box13229_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_14_gram23_left.bind (run row13229Orientation.signs 20 0xb285b8a4ba64b2438243b6323210b3a7849342632163ba43b643b243b3a793a463a4ba7474a3ba43))).map Grid.toRows)
private def box13229_14_gram24_run0 : Option (Grid 12) := box13229_14_gram24_run0Rows.map Grid.ofRows
private theorem box13229_14_gram24_run0_eq : (box13229_14_gram23_left.bind (run row13229Orientation.signs 20 0xb285b8a4ba64b2438243b6323210b3a7849342632163ba43b643b243b3a793a463a4ba7474a3ba43)) = box13229_14_gram24_run0 := by decide +kernel

private theorem box13229_14_gram24_run : box13229_14_gram23_left.bind (run row13229Orientation.signs 20 0xb285b8a4ba64b2438243b6323210b3a7849342632163ba43b643b243b3a793a463a4ba7474a3ba43) = box13229_14_gram24_run0 :=
  box13229_14_gram24_run0_eq

def box13229_14_gram24 : Tree 12 := .close 20 0xb285b8a4ba64b2438243b6323210b3a7849342632163ba43b643b243b3a793a463a4ba7474a3ba43
private theorem box13229_14_gram24_checked : box13229_14_gram24.checkToFrom row13229Orientation.signs (fun _ => false) box13229_14_gram23_left = true :=
  Tree.checkToFrom_close_eq box13229_14_gram24_run (by decide +kernel)

private def box13229_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_14_gram23_right.bind (run row13229Orientation.signs 3 0x324121303210))).map Grid.toRows)
private def box13229_14_gram25_run0 : Option (Grid 12) := box13229_14_gram25_run0Rows.map Grid.ofRows
private theorem box13229_14_gram25_run0_eq : (box13229_14_gram23_right.bind (run row13229Orientation.signs 3 0x324121303210)) = box13229_14_gram25_run0 := by decide +kernel

private theorem box13229_14_gram25_run : box13229_14_gram23_right.bind (run row13229Orientation.signs 3 0x324121303210) = box13229_14_gram25_run0 :=
  box13229_14_gram25_run0_eq

def box13229_14_gram25 : Tree 12 := .close 3 0x324121303210
private theorem box13229_14_gram25_checked : box13229_14_gram25.checkToFrom row13229Orientation.signs (fun _ => false) box13229_14_gram23_right = true :=
  Tree.checkToFrom_close_eq box13229_14_gram25_run (by decide +kernel)

def box13229_14_gram23 : Tree 12 := .split 43 0x21a3a26342632130321021a3a2632130321021a3a2632130321021a3a2632130321021a3a2632130321021a3a263213032102163213032102163213032102130321021633240214021304263614332a063a4a043a031 3 4 (38559714949544) box13229_14_gram24 box13229_14_gram25
private theorem box13229_14_gram23_checked : box13229_14_gram23.checkToFrom row13229Orientation.signs (fun _ => false) box13229_14_gram19_right = true :=
  Tree.checkToFrom_split_eq box13229_14_gram23_run box13229_14_gram23_left_eq box13229_14_gram23_right_eq box13229_14_gram24_checked box13229_14_gram25_checked

def box13229_14_gram19 : Tree 12 := .split 5 0x746376a3421063a44031 3 10 (-102132544712882) box13229_14_gram20 box13229_14_gram23
private theorem box13229_14_gram19_checked : box13229_14_gram19.checkToFrom row13229Orientation.signs (fun _ => false) box13229_14_gram18_left = true :=
  Tree.checkToFrom_split_eq box13229_14_gram19_run box13229_14_gram19_left_eq box13229_14_gram19_right_eq box13229_14_gram20_checked box13229_14_gram23_checked

private def box13229_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_14_gram18_right.bind (run row13229Orientation.signs 9 0x4320426332a06340a23063a4a04360434031))).map Grid.toRows)
private def box13229_14_gram26_run0 : Option (Grid 12) := box13229_14_gram26_run0Rows.map Grid.ofRows
private theorem box13229_14_gram26_run0_eq : (box13229_14_gram18_right.bind (run row13229Orientation.signs 9 0x4320426332a06340a23063a4a04360434031)) = box13229_14_gram26_run0 := by decide +kernel

private theorem box13229_14_gram26_run : box13229_14_gram18_right.bind (run row13229Orientation.signs 9 0x4320426332a06340a23063a4a04360434031) = box13229_14_gram26_run0 :=
  box13229_14_gram26_run0_eq

def box13229_14_gram26 : Tree 12 := .close 9 0x4320426332a06340a23063a4a04360434031
private theorem box13229_14_gram26_checked : box13229_14_gram26.checkToFrom row13229Orientation.signs (fun _ => false) box13229_14_gram18_right = true :=
  Tree.checkToFrom_close_eq box13229_14_gram26_run (by decide +kernel)

def box13229_14_gram18 : Tree 12 := .split 3 0xa03163a4a083 3 4 (48341067640379) box13229_14_gram19 box13229_14_gram26
private theorem box13229_14_gram18_checked : box13229_14_gram18.checkToFrom row13229Orientation.signs (fun _ => false) box13229_14_gram17_left = true :=
  Tree.checkToFrom_split_eq box13229_14_gram18_run box13229_14_gram18_left_eq box13229_14_gram18_right_eq box13229_14_gram19_checked box13229_14_gram26_checked

private def box13229_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_14_gram17_right.bind (run row13229Orientation.signs 2 0x93a4a031))).map Grid.toRows)
private def box13229_14_gram27_run0 : Option (Grid 12) := box13229_14_gram27_run0Rows.map Grid.ofRows
private theorem box13229_14_gram27_run0_eq : (box13229_14_gram17_right.bind (run row13229Orientation.signs 2 0x93a4a031)) = box13229_14_gram27_run0 := by decide +kernel

private theorem box13229_14_gram27_run : box13229_14_gram17_right.bind (run row13229Orientation.signs 2 0x93a4a031) = box13229_14_gram27_run0 :=
  box13229_14_gram27_run0_eq

private def box13229_14_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_14_gram27_run0 0 0 3 4 (48341067640379) false).map Grid.toRows)
private def box13229_14_gram27_left : Option (Grid 12) := box13229_14_gram27_leftRows.map Grid.ofRows
private theorem box13229_14_gram27_left_eq : splitChild? row13229Orientation.signs box13229_14_gram27_run0 0 0 3 4 (48341067640379) false = box13229_14_gram27_left := by decide +kernel

private def box13229_14_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_14_gram27_run0 0 0 3 4 (48341067640379) true).map Grid.toRows)
private def box13229_14_gram27_right : Option (Grid 12) := box13229_14_gram27_rightRows.map Grid.ofRows
private theorem box13229_14_gram27_right_eq : splitChild? row13229Orientation.signs box13229_14_gram27_run0 0 0 3 4 (48341067640379) true = box13229_14_gram27_right := by decide +kernel

private def box13229_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_14_gram27_left.bind (run row13229Orientation.signs 15 0x76a474a37463a0312130a194916476a3614332a063a461949143a0434031))).map Grid.toRows)
private def box13229_14_gram28_run0 : Option (Grid 12) := box13229_14_gram28_run0Rows.map Grid.ofRows
private theorem box13229_14_gram28_run0_eq : (box13229_14_gram27_left.bind (run row13229Orientation.signs 15 0x76a474a37463a0312130a194916476a3614332a063a461949143a0434031)) = box13229_14_gram28_run0 := by decide +kernel

private theorem box13229_14_gram28_run : box13229_14_gram27_left.bind (run row13229Orientation.signs 15 0x76a474a37463a0312130a194916476a3614332a063a461949143a0434031) = box13229_14_gram28_run0 :=
  box13229_14_gram28_run0_eq

private def box13229_14_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_14_gram28_run0 0 0 3 10 (-81174206868833) false).map Grid.toRows)
private def box13229_14_gram28_left : Option (Grid 12) := box13229_14_gram28_leftRows.map Grid.ofRows
private theorem box13229_14_gram28_left_eq : splitChild? row13229Orientation.signs box13229_14_gram28_run0 0 0 3 10 (-81174206868833) false = box13229_14_gram28_left := by decide +kernel

private def box13229_14_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_14_gram28_run0 0 0 3 10 (-81174206868833) true).map Grid.toRows)
private def box13229_14_gram28_right : Option (Grid 12) := box13229_14_gram28_rightRows.map Grid.ofRows
private theorem box13229_14_gram28_right_eq : splitChild? row13229Orientation.signs box13229_14_gram28_run0 0 0 3 10 (-81174206868833) true = box13229_14_gram28_right := by decide +kernel

private def box13229_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_14_gram28_left.bind (run row13229Orientation.signs 32 0x42b7b28572b4b8a474a372a384937463a2634263ba4393a263a2b34276a14361a261a231923182316321213061203210b29792a6a1949364916472a381a321a3a26342637163604361326032a231632121303210a194916421a3a26361326321a2302130612032102163a031324021303210a194916421a3a2637263426361436043603232a0a230213097a476a493a463a474a3a043a03132a0))).map Grid.toRows)
private def box13229_14_gram29_run0 : Option (Grid 12) := box13229_14_gram29_run0Rows.map Grid.ofRows
private theorem box13229_14_gram29_run0_eq : (box13229_14_gram28_left.bind (run row13229Orientation.signs 32 0x42b7b28572b4b8a474a372a384937463a2634263ba4393a263a2b34276a14361a261a231923182316321213061203210b29792a6a1949364916472a381a321a3a26342637163604361326032a231632121303210a194916421a3a26361326321a2302130612032102163a031324021303210a194916421a3a2637263426361436043603232a0a230213097a476a493a463a474a3a043a03132a0)) = box13229_14_gram29_run0 := by decide +kernel

private def box13229_14_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_14_gram29_run0.bind (run row13229Orientation.signs 32 0x42b7b28572b4b8a474a372a384937463a2634263ba4393a263a2b34276a14361a261a231923182316321213061203210b29792a6a1949364916472a381a321a3a26342637163604361326032a231632121303210a194916421a3))).map Grid.toRows)
private def box13229_14_gram29_run32 : Option (Grid 12) := box13229_14_gram29_run32Rows.map Grid.ofRows
private theorem box13229_14_gram29_run32_eq : (box13229_14_gram29_run0.bind (run row13229Orientation.signs 32 0x42b7b28572b4b8a474a372a384937463a2634263ba4393a263a2b34276a14361a261a231923182316321213061203210b29792a6a1949364916472a381a321a3a26342637163604361326032a231632121303210a194916421a3)) = box13229_14_gram29_run32 := by decide +kernel

private def box13229_14_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_14_gram29_run32.bind (run row13229Orientation.signs 13 0x42b7b28572b4b8a474a372a384937463a2634263ba4393a263a2))).map Grid.toRows)
private def box13229_14_gram29_run64 : Option (Grid 12) := box13229_14_gram29_run64Rows.map Grid.ofRows
private theorem box13229_14_gram29_run64_eq : (box13229_14_gram29_run32.bind (run row13229Orientation.signs 13 0x42b7b28572b4b8a474a372a384937463a2634263ba4393a263a2)) = box13229_14_gram29_run64 := by decide +kernel

private theorem box13229_14_gram29_run : box13229_14_gram28_left.bind (run row13229Orientation.signs 77 0x42b7b28572b4b8a474a372a384937463a2634263ba4393a263a2b34276a14361a261a231923182316321213061203210b29792a6a1949364916472a381a321a3a26342637163604361326032a231632121303210a194916421a3a26361326321a2302130612032102163a031324021303210a194916421a3a2637263426361436043603232a0a230213097a476a493a463a474a3a043a03132a0) = box13229_14_gram29_run64 :=
  run_from_eq row13229Orientation.signs 32 45 0x42b7b28572b4b8a474a372a384937463a2634263ba4393a263a2b34276a14361a261a231923182316321213061203210b29792a6a1949364916472a381a321a3a26342637163604361326032a231632121303210a194916421a3a26361326321a2302130612032102163a031324021303210a194916421a3a2637263426361436043603232a0a230213097a476a493a463a474a3a043a03132a0 box13229_14_gram29_run0_eq (run_from_eq row13229Orientation.signs 32 13 0x42b7b28572b4b8a474a372a384937463a2634263ba4393a263a2b34276a14361a261a231923182316321213061203210b29792a6a1949364916472a381a321a3a26342637163604361326032a231632121303210a194916421a3 box13229_14_gram29_run32_eq (box13229_14_gram29_run64_eq))

def box13229_14_gram29 : Tree 12 := .close 77 0x42b7b28572b4b8a474a372a384937463a2634263ba4393a263a2b34276a14361a261a231923182316321213061203210b29792a6a1949364916472a381a321a3a26342637163604361326032a231632121303210a194916421a3a26361326321a2302130612032102163a031324021303210a194916421a3a2637263426361436043603232a0a230213097a476a493a463a474a3a043a03132a0
private theorem box13229_14_gram29_checked : box13229_14_gram29.checkToFrom row13229Orientation.signs (fun _ => false) box13229_14_gram28_left = true :=
  Tree.checkToFrom_close_eq box13229_14_gram29_run (by decide +kernel)

private def box13229_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_14_gram28_right.bind (run row13229Orientation.signs 32 0xa23121303120321021a3a2633261632121306120321021a3a2636043603232a0a23021303210a296927697a476a463a474a372a321a3a2637263a043a03132a0a230))).map Grid.toRows)
private def box13229_14_gram30_run0 : Option (Grid 12) := box13229_14_gram30_run0Rows.map Grid.ofRows
private theorem box13229_14_gram30_run0_eq : (box13229_14_gram28_right.bind (run row13229Orientation.signs 32 0xa23121303120321021a3a2633261632121306120321021a3a2636043603232a0a23021303210a296927697a476a463a474a372a321a3a2637263a043a03132a0a230)) = box13229_14_gram30_run0 := by decide +kernel

private def box13229_14_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_14_gram30_run0.bind (run row13229Orientation.signs 1 0xa231))).map Grid.toRows)
private def box13229_14_gram30_run32 : Option (Grid 12) := box13229_14_gram30_run32Rows.map Grid.ofRows
private theorem box13229_14_gram30_run32_eq : (box13229_14_gram30_run0.bind (run row13229Orientation.signs 1 0xa231)) = box13229_14_gram30_run32 := by decide +kernel

private theorem box13229_14_gram30_run : box13229_14_gram28_right.bind (run row13229Orientation.signs 33 0xa23121303120321021a3a2633261632121306120321021a3a2636043603232a0a23021303210a296927697a476a463a474a372a321a3a2637263a043a03132a0a230) = box13229_14_gram30_run32 :=
  run_from_eq row13229Orientation.signs 32 1 0xa23121303120321021a3a2633261632121306120321021a3a2636043603232a0a23021303210a296927697a476a463a474a372a321a3a2637263a043a03132a0a230 box13229_14_gram30_run0_eq (box13229_14_gram30_run32_eq)

def box13229_14_gram30 : Tree 12 := .close 33 0xa23121303120321021a3a2633261632121306120321021a3a2636043603232a0a23021303210a296927697a476a463a474a372a321a3a2637263a043a03132a0a230
private theorem box13229_14_gram30_checked : box13229_14_gram30.checkToFrom row13229Orientation.signs (fun _ => false) box13229_14_gram28_right = true :=
  Tree.checkToFrom_close_eq box13229_14_gram30_run (by decide +kernel)

def box13229_14_gram28 : Tree 12 := .split 15 0x76a474a37463a0312130a194916476a3614332a063a461949143a0434031 3 10 (-81174206868833) box13229_14_gram29 box13229_14_gram30
private theorem box13229_14_gram28_checked : box13229_14_gram28.checkToFrom row13229Orientation.signs (fun _ => false) box13229_14_gram27_left = true :=
  Tree.checkToFrom_split_eq box13229_14_gram28_run box13229_14_gram28_left_eq box13229_14_gram28_right_eq box13229_14_gram29_checked box13229_14_gram30_checked

private def box13229_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_14_gram27_right.bind (run row13229Orientation.signs 10 0x432042a992a632a6a26332a0a23063a4a0434031))).map Grid.toRows)
private def box13229_14_gram31_run0 : Option (Grid 12) := box13229_14_gram31_run0Rows.map Grid.ofRows
private theorem box13229_14_gram31_run0_eq : (box13229_14_gram27_right.bind (run row13229Orientation.signs 10 0x432042a992a632a6a26332a0a23063a4a0434031)) = box13229_14_gram31_run0 := by decide +kernel

private theorem box13229_14_gram31_run : box13229_14_gram27_right.bind (run row13229Orientation.signs 10 0x432042a992a632a6a26332a0a23063a4a0434031) = box13229_14_gram31_run0 :=
  box13229_14_gram31_run0_eq

def box13229_14_gram31 : Tree 12 := .close 10 0x432042a992a632a6a26332a0a23063a4a0434031
private theorem box13229_14_gram31_checked : box13229_14_gram31.checkToFrom row13229Orientation.signs (fun _ => false) box13229_14_gram27_right = true :=
  Tree.checkToFrom_close_eq box13229_14_gram31_run (by decide +kernel)

def box13229_14_gram27 : Tree 12 := .split 2 0x93a4a031 3 4 (48341067640379) box13229_14_gram28 box13229_14_gram31
private theorem box13229_14_gram27_checked : box13229_14_gram27.checkToFrom row13229Orientation.signs (fun _ => false) box13229_14_gram17_right = true :=
  Tree.checkToFrom_split_eq box13229_14_gram27_run box13229_14_gram27_left_eq box13229_14_gram27_right_eq box13229_14_gram28_checked box13229_14_gram31_checked

def box13229_14_gram17 : Tree 12 := .split 1 0x6394 3 10 (-91653375790857) box13229_14_gram18 box13229_14_gram27
private theorem box13229_14_gram17_checked : box13229_14_gram17.checkToFrom row13229Orientation.signs (fun _ => false) box13229_14_gram16_left = true :=
  Tree.checkToFrom_split_eq box13229_14_gram17_run box13229_14_gram17_left_eq box13229_14_gram17_right_eq box13229_14_gram18_checked box13229_14_gram27_checked

private def box13229_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_14_gram16_right.bind (run row13229Orientation.signs 5 0x63b9b3a763a4ba434031))).map Grid.toRows)
private def box13229_14_gram32_run0 : Option (Grid 12) := box13229_14_gram32_run0Rows.map Grid.ofRows
private theorem box13229_14_gram32_run0_eq : (box13229_14_gram16_right.bind (run row13229Orientation.signs 5 0x63b9b3a763a4ba434031)) = box13229_14_gram32_run0 := by decide +kernel

private theorem box13229_14_gram32_run : box13229_14_gram16_right.bind (run row13229Orientation.signs 5 0x63b9b3a763a4ba434031) = box13229_14_gram32_run0 :=
  box13229_14_gram32_run0_eq

private def box13229_14_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_14_gram32_run0 0 0 3 10 (-91653375790857) false).map Grid.toRows)
private def box13229_14_gram32_left : Option (Grid 12) := box13229_14_gram32_leftRows.map Grid.ofRows
private theorem box13229_14_gram32_left_eq : splitChild? row13229Orientation.signs box13229_14_gram32_run0 0 0 3 10 (-91653375790857) false = box13229_14_gram32_left := by decide +kernel

private def box13229_14_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_14_gram32_run0 0 0 3 10 (-91653375790857) true).map Grid.toRows)
private def box13229_14_gram32_right : Option (Grid 12) := box13229_14_gram32_rightRows.map Grid.ofRows
private theorem box13229_14_gram32_right_eq : splitChild? row13229Orientation.signs box13229_14_gram32_run0 0 0 3 10 (-91653375790857) true = box13229_14_gram32_right := by decide +kernel

private def box13229_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_14_gram32_left.bind (run row13229Orientation.signs 12 0x60a3a0b49041b0739143b043b3a793a463a470a3ba43a031))).map Grid.toRows)
private def box13229_14_gram33_run0 : Option (Grid 12) := box13229_14_gram33_run0Rows.map Grid.ofRows
private theorem box13229_14_gram33_run0_eq : (box13229_14_gram32_left.bind (run row13229Orientation.signs 12 0x60a3a0b49041b0739143b043b3a793a463a470a3ba43a031)) = box13229_14_gram33_run0 := by decide +kernel

private theorem box13229_14_gram33_run : box13229_14_gram32_left.bind (run row13229Orientation.signs 12 0x60a3a0b49041b0739143b043b3a793a463a470a3ba43a031) = box13229_14_gram33_run0 :=
  box13229_14_gram33_run0_eq

private def box13229_14_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_14_gram33_run0 0 0 3 4 (87466478403719) false).map Grid.toRows)
private def box13229_14_gram33_left : Option (Grid 12) := box13229_14_gram33_leftRows.map Grid.ofRows
private theorem box13229_14_gram33_left_eq : splitChild? row13229Orientation.signs box13229_14_gram33_run0 0 0 3 4 (87466478403719) false = box13229_14_gram33_left := by decide +kernel

private def box13229_14_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_14_gram33_run0 0 0 3 4 (87466478403719) true).map Grid.toRows)
private def box13229_14_gram33_right : Option (Grid 12) := box13229_14_gram33_rightRows.map Grid.ofRows
private theorem box13229_14_gram33_right_eq : splitChild? row13229Orientation.signs box13229_14_gram33_run0 0 0 3 4 (87466478403719) true = box13229_14_gram33_right := by decide +kernel

private def box13229_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_14_gram33_left.bind (run row13229Orientation.signs 4 0x6340639460434031))).map Grid.toRows)
private def box13229_14_gram34_run0 : Option (Grid 12) := box13229_14_gram34_run0Rows.map Grid.ofRows
private theorem box13229_14_gram34_run0_eq : (box13229_14_gram33_left.bind (run row13229Orientation.signs 4 0x6340639460434031)) = box13229_14_gram34_run0 := by decide +kernel

private theorem box13229_14_gram34_run : box13229_14_gram33_left.bind (run row13229Orientation.signs 4 0x6340639460434031) = box13229_14_gram34_run0 :=
  box13229_14_gram34_run0_eq

def box13229_14_gram34 : Tree 12 := .close 4 0x6340639460434031
private theorem box13229_14_gram34_checked : box13229_14_gram34.checkToFrom row13229Orientation.signs (fun _ => false) box13229_14_gram33_left = true :=
  Tree.checkToFrom_close_eq box13229_14_gram34_run (by decide +kernel)

private def box13229_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_14_gram33_right.bind (run row13229Orientation.signs 16 0xb63063b960b9b3a7b09790b660b4b9a4b6a463a4b064ba43b643b04390434031))).map Grid.toRows)
private def box13229_14_gram35_run0 : Option (Grid 12) := box13229_14_gram35_run0Rows.map Grid.ofRows
private theorem box13229_14_gram35_run0_eq : (box13229_14_gram33_right.bind (run row13229Orientation.signs 16 0xb63063b960b9b3a7b09790b660b4b9a4b6a463a4b064ba43b643b04390434031)) = box13229_14_gram35_run0 := by decide +kernel

private theorem box13229_14_gram35_run : box13229_14_gram33_right.bind (run row13229Orientation.signs 16 0xb63063b960b9b3a7b09790b660b4b9a4b6a463a4b064ba43b643b04390434031) = box13229_14_gram35_run0 :=
  box13229_14_gram35_run0_eq

def box13229_14_gram35 : Tree 12 := .close 16 0xb63063b960b9b3a7b09790b660b4b9a4b6a463a4b064ba43b643b04390434031
private theorem box13229_14_gram35_checked : box13229_14_gram35.checkToFrom row13229Orientation.signs (fun _ => false) box13229_14_gram33_right = true :=
  Tree.checkToFrom_close_eq box13229_14_gram35_run (by decide +kernel)

def box13229_14_gram33 : Tree 12 := .split 12 0x60a3a0b49041b0739143b043b3a793a463a470a3ba43a031 3 4 (87466478403719) box13229_14_gram34 box13229_14_gram35
private theorem box13229_14_gram33_checked : box13229_14_gram33.checkToFrom row13229Orientation.signs (fun _ => false) box13229_14_gram32_left = true :=
  Tree.checkToFrom_split_eq box13229_14_gram33_run box13229_14_gram33_left_eq box13229_14_gram33_right_eq box13229_14_gram34_checked box13229_14_gram35_checked

private def box13229_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_14_gram32_right.bind (run row13229Orientation.signs 3 0x32a060a3a031))).map Grid.toRows)
private def box13229_14_gram36_run0 : Option (Grid 12) := box13229_14_gram36_run0Rows.map Grid.ofRows
private theorem box13229_14_gram36_run0_eq : (box13229_14_gram32_right.bind (run row13229Orientation.signs 3 0x32a060a3a031)) = box13229_14_gram36_run0 := by decide +kernel

private theorem box13229_14_gram36_run : box13229_14_gram32_right.bind (run row13229Orientation.signs 3 0x32a060a3a031) = box13229_14_gram36_run0 :=
  box13229_14_gram36_run0_eq

private def box13229_14_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_14_gram36_run0 0 0 3 4 (87466478403719) false).map Grid.toRows)
private def box13229_14_gram36_left : Option (Grid 12) := box13229_14_gram36_leftRows.map Grid.ofRows
private theorem box13229_14_gram36_left_eq : splitChild? row13229Orientation.signs box13229_14_gram36_run0 0 0 3 4 (87466478403719) false = box13229_14_gram36_left := by decide +kernel

private def box13229_14_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_14_gram36_run0 0 0 3 4 (87466478403719) true).map Grid.toRows)
private def box13229_14_gram36_right : Option (Grid 12) := box13229_14_gram36_rightRows.map Grid.ofRows
private theorem box13229_14_gram36_right_eq : splitChild? row13229Orientation.signs box13229_14_gram36_run0 0 0 3 4 (87466478403719) true = box13229_14_gram36_right := by decide +kernel

private def box13229_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_14_gram36_left.bind (run row13229Orientation.signs 5 0x40636032634063a44031))).map Grid.toRows)
private def box13229_14_gram37_run0 : Option (Grid 12) := box13229_14_gram37_run0Rows.map Grid.ofRows
private theorem box13229_14_gram37_run0_eq : (box13229_14_gram36_left.bind (run row13229Orientation.signs 5 0x40636032634063a44031)) = box13229_14_gram37_run0 := by decide +kernel

private theorem box13229_14_gram37_run : box13229_14_gram36_left.bind (run row13229Orientation.signs 5 0x40636032634063a44031) = box13229_14_gram37_run0 :=
  box13229_14_gram37_run0_eq

def box13229_14_gram37 : Tree 12 := .close 5 0x40636032634063a44031
private theorem box13229_14_gram37_checked : box13229_14_gram37.checkToFrom row13229Orientation.signs (fun _ => false) box13229_14_gram36_left = true :=
  Tree.checkToFrom_close_eq box13229_14_gram37_run (by decide +kernel)

private def box13229_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_14_gram36_right.bind (run row13229Orientation.signs 23 0x32a6326442b3b263423163a03240a2304210a0646043213042b360a332404210b3a7b6a463a4639442b3ba434031))).map Grid.toRows)
private def box13229_14_gram38_run0 : Option (Grid 12) := box13229_14_gram38_run0Rows.map Grid.ofRows
private theorem box13229_14_gram38_run0_eq : (box13229_14_gram36_right.bind (run row13229Orientation.signs 23 0x32a6326442b3b263423163a03240a2304210a0646043213042b360a332404210b3a7b6a463a4639442b3ba434031)) = box13229_14_gram38_run0 := by decide +kernel

private theorem box13229_14_gram38_run : box13229_14_gram36_right.bind (run row13229Orientation.signs 23 0x32a6326442b3b263423163a03240a2304210a0646043213042b360a332404210b3a7b6a463a4639442b3ba434031) = box13229_14_gram38_run0 :=
  box13229_14_gram38_run0_eq

def box13229_14_gram38 : Tree 12 := .close 23 0x32a6326442b3b263423163a03240a2304210a0646043213042b360a332404210b3a7b6a463a4639442b3ba434031
private theorem box13229_14_gram38_checked : box13229_14_gram38.checkToFrom row13229Orientation.signs (fun _ => false) box13229_14_gram36_right = true :=
  Tree.checkToFrom_close_eq box13229_14_gram38_run (by decide +kernel)

def box13229_14_gram36 : Tree 12 := .split 3 0x32a060a3a031 3 4 (87466478403719) box13229_14_gram37 box13229_14_gram38
private theorem box13229_14_gram36_checked : box13229_14_gram36.checkToFrom row13229Orientation.signs (fun _ => false) box13229_14_gram32_right = true :=
  Tree.checkToFrom_split_eq box13229_14_gram36_run box13229_14_gram36_left_eq box13229_14_gram36_right_eq box13229_14_gram37_checked box13229_14_gram38_checked

def box13229_14_gram32 : Tree 12 := .split 5 0x63b9b3a763a4ba434031 3 10 (-91653375790857) box13229_14_gram33 box13229_14_gram36
private theorem box13229_14_gram32_checked : box13229_14_gram32.checkToFrom row13229Orientation.signs (fun _ => false) box13229_14_gram16_right = true :=
  Tree.checkToFrom_split_eq box13229_14_gram32_run box13229_14_gram32_left_eq box13229_14_gram32_right_eq box13229_14_gram33_checked box13229_14_gram36_checked

def box13229_14_gram16 : Tree 12 := .split 1 0xa083 3 4 (67903773022049) box13229_14_gram17 box13229_14_gram32
private theorem box13229_14_gram16_checked : box13229_14_gram16.checkToFrom row13229Orientation.signs (fun _ => false) box13229_14_gram15_left = true :=
  Tree.checkToFrom_split_eq box13229_14_gram16_run box13229_14_gram16_left_eq box13229_14_gram16_right_eq box13229_14_gram17_checked box13229_14_gram32_checked

private def box13229_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_14_gram15_right.bind (run row13229Orientation.signs 32 0x21a661a26192917272a1a23172312130321092a6a29672a321a3a132a2312130321092a6a29621a3a2312130321092a6a29621a3324042a992a6a296429692a6a230a031a08181a3))).map Grid.toRows)
private def box13229_14_gram39_run0 : Option (Grid 12) := box13229_14_gram39_run0Rows.map Grid.ofRows
private theorem box13229_14_gram39_run0_eq : (box13229_14_gram15_right.bind (run row13229Orientation.signs 32 0x21a661a26192917272a1a23172312130321092a6a29672a321a3a132a2312130321092a6a29621a3a2312130321092a6a29621a3324042a992a6a296429692a6a230a031a08181a3)) = box13229_14_gram39_run0 := by decide +kernel

private def box13229_14_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_14_gram39_run0.bind (run row13229Orientation.signs 4 0x21a661a261929172))).map Grid.toRows)
private def box13229_14_gram39_run32 : Option (Grid 12) := box13229_14_gram39_run32Rows.map Grid.ofRows
private theorem box13229_14_gram39_run32_eq : (box13229_14_gram39_run0.bind (run row13229Orientation.signs 4 0x21a661a261929172)) = box13229_14_gram39_run32 := by decide +kernel

private theorem box13229_14_gram39_run : box13229_14_gram15_right.bind (run row13229Orientation.signs 36 0x21a661a26192917272a1a23172312130321092a6a29672a321a3a132a2312130321092a6a29621a3a2312130321092a6a29621a3324042a992a6a296429692a6a230a031a08181a3) = box13229_14_gram39_run32 :=
  run_from_eq row13229Orientation.signs 32 4 0x21a661a26192917272a1a23172312130321092a6a29672a321a3a132a2312130321092a6a29621a3a2312130321092a6a29621a3324042a992a6a296429692a6a230a031a08181a3 box13229_14_gram39_run0_eq (box13229_14_gram39_run32_eq)

def box13229_14_gram39 : Tree 12 := .close 36 0x21a661a26192917272a1a23172312130321092a6a29672a321a3a132a2312130321092a6a29621a3a2312130321092a6a29621a3324042a992a6a296429692a6a230a031a08181a3
private theorem box13229_14_gram39_checked : box13229_14_gram39.checkToFrom row13229Orientation.signs (fun _ => false) box13229_14_gram15_right = true :=
  Tree.checkToFrom_close_eq box13229_14_gram39_run (by decide +kernel)

def box13229_14_gram15 : Tree 12 := .split 1 0x4031 3 10 (-70695037946808) box13229_14_gram16 box13229_14_gram39
private theorem box13229_14_gram15_checked : box13229_14_gram15.checkToFrom row13229Orientation.signs (fun _ => false) box13229_14_gram14_left = true :=
  Tree.checkToFrom_split_eq box13229_14_gram15_run box13229_14_gram15_left_eq box13229_14_gram15_right_eq box13229_14_gram16_checked box13229_14_gram39_checked

private def box13229_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_14_gram14_right.bind (run row13229Orientation.signs 1 0x3041))).map Grid.toRows)
private def box13229_14_gram40_run0 : Option (Grid 12) := box13229_14_gram40_run0Rows.map Grid.ofRows
private theorem box13229_14_gram40_run0_eq : (box13229_14_gram14_right.bind (run row13229Orientation.signs 1 0x3041)) = box13229_14_gram40_run0 := by decide +kernel

private theorem box13229_14_gram40_run : box13229_14_gram14_right.bind (run row13229Orientation.signs 1 0x3041) = box13229_14_gram40_run0 :=
  box13229_14_gram40_run0_eq

def box13229_14_gram40 : Tree 12 := .close 1 0x3041
private theorem box13229_14_gram40_checked : box13229_14_gram40.checkToFrom row13229Orientation.signs (fun _ => false) box13229_14_gram14_right = true :=
  Tree.checkToFrom_close_eq box13229_14_gram40_run (by decide +kernel)

def box13229_14_gram14 : Tree 12 := .split 0 0x0 3 4 (107029183785389) box13229_14_gram15 box13229_14_gram40
private theorem box13229_14_gram14_checked : box13229_14_gram14.checkToFrom row13229Orientation.signs (fun _ => false) box13229_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box13229_14_gram14_run box13229_14_gram14_left_eq box13229_14_gram14_right_eq box13229_14_gram15_checked box13229_14_gram40_checked

def box13229_14_gram0 : Tree 12 := .split 12 0xa29642962130321092a6a29692a6a29661a4b694a0832130 3 10 (-112611713634906) box13229_14_gram1 box13229_14_gram14
private theorem box13229_14_gram0_checked : box13229_14_gram0.checkToFrom row13229Orientation.signs (fun _ => false) box13229_14_start = true :=
  Tree.checkToFrom_split_eq box13229_14_gram0_run box13229_14_gram0_left_eq box13229_14_gram0_right_eq box13229_14_gram1_checked box13229_14_gram14_checked

def box13229_14 : CoherenceTree 12 := .box box13229_14_gram0

theorem box13229_14_checked : box13229_14.withAngles row13229Pattern row13229Orientation.signs row13229Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13229Pattern) (s := row13229Orientation.signs) (cuts := row13229Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box13229_14_gram0)
    box13229_14_start_eq box13229_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
