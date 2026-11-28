module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13229Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13229Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13229 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13229_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13229Pattern row13229Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box13229_13_start : Option (Grid 12) := box13229_13_startRows.map Grid.ofRows
private theorem box13229_13_start_eq : (some (angleStart row13229Pattern row13229Cuts (208590549928640, 208959985835573))) = box13229_13_start := by decide +kernel

private def box13229_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_13_start.bind (run row13229Orientation.signs 10 0x429692a6a296321092a6a29661a4b694a0832130))).map Grid.toRows)
private def box13229_13_gram0_run0 : Option (Grid 12) := box13229_13_gram0_run0Rows.map Grid.ofRows
private theorem box13229_13_gram0_run0_eq : (box13229_13_start.bind (run row13229Orientation.signs 10 0x429692a6a296321092a6a29661a4b694a0832130)) = box13229_13_gram0_run0 := by decide +kernel

private theorem box13229_13_gram0_run : box13229_13_start.bind (run row13229Orientation.signs 10 0x429692a6a296321092a6a29661a4b694a0832130) = box13229_13_gram0_run0 :=
  box13229_13_gram0_run0_eq

private def box13229_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_13_gram0_run0 0 0 3 10 (-113013778577616) false).map Grid.toRows)
private def box13229_13_gram0_left : Option (Grid 12) := box13229_13_gram0_leftRows.map Grid.ofRows
private theorem box13229_13_gram0_left_eq : splitChild? row13229Orientation.signs box13229_13_gram0_run0 0 0 3 10 (-113013778577616) false = box13229_13_gram0_left := by decide +kernel

private def box13229_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_13_gram0_run0 0 0 3 10 (-113013778577616) true).map Grid.toRows)
private def box13229_13_gram0_right : Option (Grid 12) := box13229_13_gram0_rightRows.map Grid.ofRows
private theorem box13229_13_gram0_right_eq : splitChild? row13229Orientation.signs box13229_13_gram0_run0 0 0 3 10 (-113013778577616) true = box13229_13_gram0_right := by decide +kernel

private def box13229_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_13_gram0_left.bind (run row13229Orientation.signs 6 0x63b9b3a7a394a083ba4343a1))).map Grid.toRows)
private def box13229_13_gram1_run0 : Option (Grid 12) := box13229_13_gram1_run0Rows.map Grid.ofRows
private theorem box13229_13_gram1_run0_eq : (box13229_13_gram0_left.bind (run row13229Orientation.signs 6 0x63b9b3a7a394a083ba4343a1)) = box13229_13_gram1_run0 := by decide +kernel

private theorem box13229_13_gram1_run : box13229_13_gram0_left.bind (run row13229Orientation.signs 6 0x63b9b3a7a394a083ba4343a1) = box13229_13_gram1_run0 :=
  box13229_13_gram1_run0_eq

private def box13229_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_13_gram1_run0 0 0 3 4 (80647373537482) false).map Grid.toRows)
private def box13229_13_gram1_left : Option (Grid 12) := box13229_13_gram1_leftRows.map Grid.ofRows
private theorem box13229_13_gram1_left_eq : splitChild? row13229Orientation.signs box13229_13_gram1_run0 0 0 3 4 (80647373537482) false = box13229_13_gram1_left := by decide +kernel

private def box13229_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_13_gram1_run0 0 0 3 4 (80647373537482) true).map Grid.toRows)
private def box13229_13_gram1_right : Option (Grid 12) := box13229_13_gram1_rightRows.map Grid.ofRows
private theorem box13229_13_gram1_right_eq : splitChild? row13229Orientation.signs box13229_13_gram1_run0 0 0 3 4 (80647373537482) true = box13229_13_gram1_right := by decide +kernel

private theorem box13229_13_gram2_run : box13229_13_gram1_left.bind (run row13229Orientation.signs 0 0x0) = box13229_13_gram1_left :=
  run_from_zero row13229Orientation.signs 0 box13229_13_gram1_left

private def box13229_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_13_gram1_left 0 0 3 4 (54164832819905) false).map Grid.toRows)
private def box13229_13_gram2_left : Option (Grid 12) := box13229_13_gram2_leftRows.map Grid.ofRows
private theorem box13229_13_gram2_left_eq : splitChild? row13229Orientation.signs box13229_13_gram1_left 0 0 3 4 (54164832819905) false = box13229_13_gram2_left := by decide +kernel

private def box13229_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_13_gram1_left 0 0 3 4 (54164832819905) true).map Grid.toRows)
private def box13229_13_gram2_right : Option (Grid 12) := box13229_13_gram2_rightRows.map Grid.ofRows
private theorem box13229_13_gram2_right_eq : splitChild? row13229Orientation.signs box13229_13_gram1_left 0 0 3 4 (54164832819905) true = box13229_13_gram2_right := by decide +kernel

private def box13229_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_13_gram2_left.bind (run row13229Orientation.signs 3 0x63a4a3946394))).map Grid.toRows)
private def box13229_13_gram3_run0 : Option (Grid 12) := box13229_13_gram3_run0Rows.map Grid.ofRows
private theorem box13229_13_gram3_run0_eq : (box13229_13_gram2_left.bind (run row13229Orientation.signs 3 0x63a4a3946394)) = box13229_13_gram3_run0 := by decide +kernel

private theorem box13229_13_gram3_run : box13229_13_gram2_left.bind (run row13229Orientation.signs 3 0x63a4a3946394) = box13229_13_gram3_run0 :=
  box13229_13_gram3_run0_eq

private def box13229_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_13_gram3_run0 0 0 3 10 (-134600136674984) false).map Grid.toRows)
private def box13229_13_gram3_left : Option (Grid 12) := box13229_13_gram3_leftRows.map Grid.ofRows
private theorem box13229_13_gram3_left_eq : splitChild? row13229Orientation.signs box13229_13_gram3_run0 0 0 3 10 (-134600136674984) false = box13229_13_gram3_left := by decide +kernel

private def box13229_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_13_gram3_run0 0 0 3 10 (-134600136674984) true).map Grid.toRows)
private def box13229_13_gram3_right : Option (Grid 12) := box13229_13_gram3_rightRows.map Grid.ofRows
private theorem box13229_13_gram3_right_eq : splitChild? row13229Orientation.signs box13229_13_gram3_run0 0 0 3 10 (-134600136674984) true = box13229_13_gram3_right := by decide +kernel

private def box13229_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_13_gram3_left.bind (run row13229Orientation.signs 31 0x32a092a6a286824332a0a286824386b98694a8b384b34263b943b643a03132a0b3a742b5a194ba73b263b6439143b3a793a463a484a391a3a083ba43a031))).map Grid.toRows)
private def box13229_13_gram4_run0 : Option (Grid 12) := box13229_13_gram4_run0Rows.map Grid.ofRows
private theorem box13229_13_gram4_run0_eq : (box13229_13_gram3_left.bind (run row13229Orientation.signs 31 0x32a092a6a286824332a0a286824386b98694a8b384b34263b943b643a03132a0b3a742b5a194ba73b263b6439143b3a793a463a484a391a3a083ba43a031)) = box13229_13_gram4_run0 := by decide +kernel

private theorem box13229_13_gram4_run : box13229_13_gram3_left.bind (run row13229Orientation.signs 31 0x32a092a6a286824332a0a286824386b98694a8b384b34263b943b643a03132a0b3a742b5a194ba73b263b6439143b3a793a463a484a391a3a083ba43a031) = box13229_13_gram4_run0 :=
  box13229_13_gram4_run0_eq

private def box13229_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_13_gram4_run0 0 0 3 4 (40923562461116) false).map Grid.toRows)
private def box13229_13_gram4_left : Option (Grid 12) := box13229_13_gram4_leftRows.map Grid.ofRows
private theorem box13229_13_gram4_left_eq : splitChild? row13229Orientation.signs box13229_13_gram4_run0 0 0 3 4 (40923562461116) false = box13229_13_gram4_left := by decide +kernel

private def box13229_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_13_gram4_run0 0 0 3 4 (40923562461116) true).map Grid.toRows)
private def box13229_13_gram4_right : Option (Grid 12) := box13229_13_gram4_rightRows.map Grid.ofRows
private theorem box13229_13_gram4_right_eq : splitChild? row13229Orientation.signs box13229_13_gram4_run0 0 0 3 4 (40923562461116) true = box13229_13_gram4_right := by decide +kernel

private def box13229_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_13_gram4_left.bind (run row13229Orientation.signs 26 0xba64ba73b362b632324042b3b2634263b643b6326340324042a992a6a28663a48694a39484b392b3b2934263b943824360434031))).map Grid.toRows)
private def box13229_13_gram5_run0 : Option (Grid 12) := box13229_13_gram5_run0Rows.map Grid.ofRows
private theorem box13229_13_gram5_run0_eq : (box13229_13_gram4_left.bind (run row13229Orientation.signs 26 0xba64ba73b362b632324042b3b2634263b643b6326340324042a992a6a28663a48694a39484b392b3b2934263b943824360434031)) = box13229_13_gram5_run0 := by decide +kernel

private theorem box13229_13_gram5_run : box13229_13_gram4_left.bind (run row13229Orientation.signs 26 0xba64ba73b362b632324042b3b2634263b643b6326340324042a992a6a28663a48694a39484b392b3b2934263b943824360434031) = box13229_13_gram5_run0 :=
  box13229_13_gram5_run0_eq

def box13229_13_gram5 : Tree 12 := .close 26 0xba64ba73b362b632324042b3b2634263b643b6326340324042a992a6a28663a48694a39484b392b3b2934263b943824360434031
private theorem box13229_13_gram5_checked : box13229_13_gram5.checkToFrom row13229Orientation.signs (fun _ => false) box13229_13_gram4_left = true :=
  Tree.checkToFrom_close_eq box13229_13_gram5_run (by decide +kernel)

private def box13229_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_13_gram4_right.bind (run row13229Orientation.signs 6 0xa0868694a06484a360434031))).map Grid.toRows)
private def box13229_13_gram6_run0 : Option (Grid 12) := box13229_13_gram6_run0Rows.map Grid.ofRows
private theorem box13229_13_gram6_run0_eq : (box13229_13_gram4_right.bind (run row13229Orientation.signs 6 0xa0868694a06484a360434031)) = box13229_13_gram6_run0 := by decide +kernel

private theorem box13229_13_gram6_run : box13229_13_gram4_right.bind (run row13229Orientation.signs 6 0xa0868694a06484a360434031) = box13229_13_gram6_run0 :=
  box13229_13_gram6_run0_eq

def box13229_13_gram6 : Tree 12 := .close 6 0xa0868694a06484a360434031
private theorem box13229_13_gram6_checked : box13229_13_gram6.checkToFrom row13229Orientation.signs (fun _ => false) box13229_13_gram4_right = true :=
  Tree.checkToFrom_close_eq box13229_13_gram6_run (by decide +kernel)

def box13229_13_gram4 : Tree 12 := .split 31 0x32a092a6a286824332a0a286824386b98694a8b384b34263b943b643a03132a0b3a742b5a194ba73b263b6439143b3a793a463a484a391a3a083ba43a031 3 4 (40923562461116) box13229_13_gram5 box13229_13_gram6
private theorem box13229_13_gram4_checked : box13229_13_gram4.checkToFrom row13229Orientation.signs (fun _ => false) box13229_13_gram3_left = true :=
  Tree.checkToFrom_split_eq box13229_13_gram4_run box13229_13_gram4_left_eq box13229_13_gram4_right_eq box13229_13_gram5_checked box13229_13_gram6_checked

private theorem box13229_13_gram7_run : box13229_13_gram3_right.bind (run row13229Orientation.signs 0 0x0) = box13229_13_gram3_right :=
  run_from_zero row13229Orientation.signs 0 box13229_13_gram3_right

private def box13229_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_13_gram3_right 0 0 3 4 (40923562461116) false).map Grid.toRows)
private def box13229_13_gram7_left : Option (Grid 12) := box13229_13_gram7_leftRows.map Grid.ofRows
private theorem box13229_13_gram7_left_eq : splitChild? row13229Orientation.signs box13229_13_gram3_right 0 0 3 4 (40923562461116) false = box13229_13_gram7_left := by decide +kernel

private def box13229_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_13_gram3_right 0 0 3 4 (40923562461116) true).map Grid.toRows)
private def box13229_13_gram7_right : Option (Grid 12) := box13229_13_gram7_rightRows.map Grid.ofRows
private theorem box13229_13_gram7_right_eq : splitChild? row13229Orientation.signs box13229_13_gram3_right 0 0 3 4 (40923562461116) true = box13229_13_gram7_right := by decide +kernel

private def box13229_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_13_gram7_left.bind (run row13229Orientation.signs 16 0x32404210213032404263324042633240426342b5b263b64332a063a4a0434031))).map Grid.toRows)
private def box13229_13_gram8_run0 : Option (Grid 12) := box13229_13_gram8_run0Rows.map Grid.ofRows
private theorem box13229_13_gram8_run0_eq : (box13229_13_gram7_left.bind (run row13229Orientation.signs 16 0x32404210213032404263324042633240426342b5b263b64332a063a4a0434031)) = box13229_13_gram8_run0 := by decide +kernel

private theorem box13229_13_gram8_run : box13229_13_gram7_left.bind (run row13229Orientation.signs 16 0x32404210213032404263324042633240426342b5b263b64332a063a4a0434031) = box13229_13_gram8_run0 :=
  box13229_13_gram8_run0_eq

private def box13229_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_13_gram8_run0 0 0 3 10 (-123806957626300) false).map Grid.toRows)
private def box13229_13_gram8_left : Option (Grid 12) := box13229_13_gram8_leftRows.map Grid.ofRows
private theorem box13229_13_gram8_left_eq : splitChild? row13229Orientation.signs box13229_13_gram8_run0 0 0 3 10 (-123806957626300) false = box13229_13_gram8_left := by decide +kernel

private def box13229_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_13_gram8_run0 0 0 3 10 (-123806957626300) true).map Grid.toRows)
private def box13229_13_gram8_right : Option (Grid 12) := box13229_13_gram8_rightRows.map Grid.ofRows
private theorem box13229_13_gram8_right_eq : splitChild? row13229Orientation.signs box13229_13_gram8_run0 0 0 3 10 (-123806957626300) true = box13229_13_gram8_right := by decide +kernel

private def box13229_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_13_gram8_left.bind (run row13229Orientation.signs 27 0x92b692a6a296b9a4b6a4ba64b264926442b3ba43b6439243b6323240b3a7ba6442b34263b63232404210b3a793a463a4ba43b2432130))).map Grid.toRows)
private def box13229_13_gram9_run0 : Option (Grid 12) := box13229_13_gram9_run0Rows.map Grid.ofRows
private theorem box13229_13_gram9_run0_eq : (box13229_13_gram8_left.bind (run row13229Orientation.signs 27 0x92b692a6a296b9a4b6a4ba64b264926442b3ba43b6439243b6323240b3a7ba6442b34263b63232404210b3a793a463a4ba43b2432130)) = box13229_13_gram9_run0 := by decide +kernel

private theorem box13229_13_gram9_run : box13229_13_gram8_left.bind (run row13229Orientation.signs 27 0x92b692a6a296b9a4b6a4ba64b264926442b3ba43b6439243b6323240b3a7ba6442b34263b63232404210b3a793a463a4ba43b2432130) = box13229_13_gram9_run0 :=
  box13229_13_gram9_run0_eq

def box13229_13_gram9 : Tree 12 := .close 27 0x92b692a6a296b9a4b6a4ba64b264926442b3ba43b6439243b6323240b3a7ba6442b34263b63232404210b3a793a463a4ba43b2432130
private theorem box13229_13_gram9_checked : box13229_13_gram9.checkToFrom row13229Orientation.signs (fun _ => false) box13229_13_gram8_left = true :=
  Tree.checkToFrom_close_eq box13229_13_gram9_run (by decide +kernel)

private def box13229_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_13_gram8_right.bind (run row13229Orientation.signs 25 0x206442b340b3b043b062b0426042b3a7ba6442b3b643b243b6323240b3a7ba6442b342636043b6323240421063a4b2432130))).map Grid.toRows)
private def box13229_13_gram10_run0 : Option (Grid 12) := box13229_13_gram10_run0Rows.map Grid.ofRows
private theorem box13229_13_gram10_run0_eq : (box13229_13_gram8_right.bind (run row13229Orientation.signs 25 0x206442b340b3b043b062b0426042b3a7ba6442b3b643b243b6323240b3a7ba6442b342636043b6323240421063a4b2432130)) = box13229_13_gram10_run0 := by decide +kernel

private theorem box13229_13_gram10_run : box13229_13_gram8_right.bind (run row13229Orientation.signs 25 0x206442b340b3b043b062b0426042b3a7ba6442b3b643b243b6323240b3a7ba6442b342636043b6323240421063a4b2432130) = box13229_13_gram10_run0 :=
  box13229_13_gram10_run0_eq

def box13229_13_gram10 : Tree 12 := .close 25 0x206442b340b3b043b062b0426042b3a7ba6442b3b643b243b6323240b3a7ba6442b342636043b6323240421063a4b2432130
private theorem box13229_13_gram10_checked : box13229_13_gram10.checkToFrom row13229Orientation.signs (fun _ => false) box13229_13_gram8_right = true :=
  Tree.checkToFrom_close_eq box13229_13_gram10_run (by decide +kernel)

def box13229_13_gram8 : Tree 12 := .split 16 0x32404210213032404263324042633240426342b5b263b64332a063a4a0434031 3 10 (-123806957626300) box13229_13_gram9 box13229_13_gram10
private theorem box13229_13_gram8_checked : box13229_13_gram8.checkToFrom row13229Orientation.signs (fun _ => false) box13229_13_gram7_left = true :=
  Tree.checkToFrom_split_eq box13229_13_gram8_run box13229_13_gram8_left_eq box13229_13_gram8_right_eq box13229_13_gram9_checked box13229_13_gram10_checked

private def box13229_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_13_gram7_right.bind (run row13229Orientation.signs 6 0x60436032634063a460434031))).map Grid.toRows)
private def box13229_13_gram11_run0 : Option (Grid 12) := box13229_13_gram11_run0Rows.map Grid.ofRows
private theorem box13229_13_gram11_run0_eq : (box13229_13_gram7_right.bind (run row13229Orientation.signs 6 0x60436032634063a460434031)) = box13229_13_gram11_run0 := by decide +kernel

private theorem box13229_13_gram11_run : box13229_13_gram7_right.bind (run row13229Orientation.signs 6 0x60436032634063a460434031) = box13229_13_gram11_run0 :=
  box13229_13_gram11_run0_eq

def box13229_13_gram11 : Tree 12 := .close 6 0x60436032634063a460434031
private theorem box13229_13_gram11_checked : box13229_13_gram11.checkToFrom row13229Orientation.signs (fun _ => false) box13229_13_gram7_right = true :=
  Tree.checkToFrom_close_eq box13229_13_gram11_run (by decide +kernel)

def box13229_13_gram7 : Tree 12 := .split 0 0x0 3 4 (40923562461116) box13229_13_gram8 box13229_13_gram11
private theorem box13229_13_gram7_checked : box13229_13_gram7.checkToFrom row13229Orientation.signs (fun _ => false) box13229_13_gram3_right = true :=
  Tree.checkToFrom_split_eq box13229_13_gram7_run box13229_13_gram7_left_eq box13229_13_gram7_right_eq box13229_13_gram8_checked box13229_13_gram11_checked

def box13229_13_gram3 : Tree 12 := .split 3 0x63a4a3946394 3 10 (-134600136674984) box13229_13_gram4 box13229_13_gram7
private theorem box13229_13_gram3_checked : box13229_13_gram3.checkToFrom row13229Orientation.signs (fun _ => false) box13229_13_gram2_left = true :=
  Tree.checkToFrom_split_eq box13229_13_gram3_run box13229_13_gram3_left_eq box13229_13_gram3_right_eq box13229_13_gram4_checked box13229_13_gram7_checked

private def box13229_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_13_gram2_right.bind (run row13229Orientation.signs 5 0x6430604363a463944031))).map Grid.toRows)
private def box13229_13_gram12_run0 : Option (Grid 12) := box13229_13_gram12_run0Rows.map Grid.ofRows
private theorem box13229_13_gram12_run0_eq : (box13229_13_gram2_right.bind (run row13229Orientation.signs 5 0x6430604363a463944031)) = box13229_13_gram12_run0 := by decide +kernel

private theorem box13229_13_gram12_run : box13229_13_gram2_right.bind (run row13229Orientation.signs 5 0x6430604363a463944031) = box13229_13_gram12_run0 :=
  box13229_13_gram12_run0_eq

def box13229_13_gram12 : Tree 12 := .close 5 0x6430604363a463944031
private theorem box13229_13_gram12_checked : box13229_13_gram12.checkToFrom row13229Orientation.signs (fun _ => false) box13229_13_gram2_right = true :=
  Tree.checkToFrom_close_eq box13229_13_gram12_run (by decide +kernel)

def box13229_13_gram2 : Tree 12 := .split 0 0x0 3 4 (54164832819905) box13229_13_gram3 box13229_13_gram12
private theorem box13229_13_gram2_checked : box13229_13_gram2.checkToFrom row13229Orientation.signs (fun _ => false) box13229_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box13229_13_gram2_run box13229_13_gram2_left_eq box13229_13_gram2_right_eq box13229_13_gram3_checked box13229_13_gram12_checked

private def box13229_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_13_gram1_right.bind (run row13229Orientation.signs 17 0x40636043403163b943a960b893a6b085b9a4b6a486a463a4b89484a3ba43b0434031))).map Grid.toRows)
private def box13229_13_gram13_run0 : Option (Grid 12) := box13229_13_gram13_run0Rows.map Grid.ofRows
private theorem box13229_13_gram13_run0_eq : (box13229_13_gram1_right.bind (run row13229Orientation.signs 17 0x40636043403163b943a960b893a6b085b9a4b6a486a463a4b89484a3ba43b0434031)) = box13229_13_gram13_run0 := by decide +kernel

private theorem box13229_13_gram13_run : box13229_13_gram1_right.bind (run row13229Orientation.signs 17 0x40636043403163b943a960b893a6b085b9a4b6a486a463a4b89484a3ba43b0434031) = box13229_13_gram13_run0 :=
  box13229_13_gram13_run0_eq

def box13229_13_gram13 : Tree 12 := .close 17 0x40636043403163b943a960b893a6b085b9a4b6a486a463a4b89484a3ba43b0434031
private theorem box13229_13_gram13_checked : box13229_13_gram13.checkToFrom row13229Orientation.signs (fun _ => false) box13229_13_gram1_right = true :=
  Tree.checkToFrom_close_eq box13229_13_gram13_run (by decide +kernel)

def box13229_13_gram1 : Tree 12 := .split 6 0x63b9b3a7a394a083ba4343a1 3 4 (80647373537482) box13229_13_gram2 box13229_13_gram13
private theorem box13229_13_gram1_checked : box13229_13_gram1.checkToFrom row13229Orientation.signs (fun _ => false) box13229_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box13229_13_gram1_run box13229_13_gram1_left_eq box13229_13_gram1_right_eq box13229_13_gram2_checked box13229_13_gram13_checked

private theorem box13229_13_gram14_run : box13229_13_gram0_right.bind (run row13229Orientation.signs 0 0x0) = box13229_13_gram0_right :=
  run_from_zero row13229Orientation.signs 0 box13229_13_gram0_right

private def box13229_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_13_gram0_right 0 0 3 4 (106894709063143) false).map Grid.toRows)
private def box13229_13_gram14_left : Option (Grid 12) := box13229_13_gram14_leftRows.map Grid.ofRows
private theorem box13229_13_gram14_left_eq : splitChild? row13229Orientation.signs box13229_13_gram0_right 0 0 3 4 (106894709063143) false = box13229_13_gram14_left := by decide +kernel

private def box13229_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_13_gram0_right 0 0 3 4 (106894709063143) true).map Grid.toRows)
private def box13229_13_gram14_right : Option (Grid 12) := box13229_13_gram14_rightRows.map Grid.ofRows
private theorem box13229_13_gram14_right_eq : splitChild? row13229Orientation.signs box13229_13_gram0_right 0 0 3 4 (106894709063143) true = box13229_13_gram14_right := by decide +kernel

private def box13229_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_13_gram14_left.bind (run row13229Orientation.signs 1 0x4031))).map Grid.toRows)
private def box13229_13_gram15_run0 : Option (Grid 12) := box13229_13_gram15_run0Rows.map Grid.ofRows
private theorem box13229_13_gram15_run0_eq : (box13229_13_gram14_left.bind (run row13229Orientation.signs 1 0x4031)) = box13229_13_gram15_run0 := by decide +kernel

private theorem box13229_13_gram15_run : box13229_13_gram14_left.bind (run row13229Orientation.signs 1 0x4031) = box13229_13_gram15_run0 :=
  box13229_13_gram15_run0_eq

private def box13229_13_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_13_gram15_run0 0 0 3 10 (-70348035339972) false).map Grid.toRows)
private def box13229_13_gram15_left : Option (Grid 12) := box13229_13_gram15_leftRows.map Grid.ofRows
private theorem box13229_13_gram15_left_eq : splitChild? row13229Orientation.signs box13229_13_gram15_run0 0 0 3 10 (-70348035339972) false = box13229_13_gram15_left := by decide +kernel

private def box13229_13_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_13_gram15_run0 0 0 3 10 (-70348035339972) true).map Grid.toRows)
private def box13229_13_gram15_right : Option (Grid 12) := box13229_13_gram15_rightRows.map Grid.ofRows
private theorem box13229_13_gram15_right_eq : splitChild? row13229Orientation.signs box13229_13_gram15_run0 0 0 3 10 (-70348035339972) true = box13229_13_gram15_right := by decide +kernel

private def box13229_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_13_gram15_left.bind (run row13229Orientation.signs 1 0xa083))).map Grid.toRows)
private def box13229_13_gram16_run0 : Option (Grid 12) := box13229_13_gram16_run0Rows.map Grid.ofRows
private theorem box13229_13_gram16_run0_eq : (box13229_13_gram15_left.bind (run row13229Orientation.signs 1 0xa083)) = box13229_13_gram16_run0 := by decide +kernel

private theorem box13229_13_gram16_run : box13229_13_gram15_left.bind (run row13229Orientation.signs 1 0xa083) = box13229_13_gram16_run0 :=
  box13229_13_gram16_run0_eq

private def box13229_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_13_gram16_run0 0 0 3 4 (67288500582735) false).map Grid.toRows)
private def box13229_13_gram16_left : Option (Grid 12) := box13229_13_gram16_leftRows.map Grid.ofRows
private theorem box13229_13_gram16_left_eq : splitChild? row13229Orientation.signs box13229_13_gram16_run0 0 0 3 4 (67288500582735) false = box13229_13_gram16_left := by decide +kernel

private def box13229_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_13_gram16_run0 0 0 3 4 (67288500582735) true).map Grid.toRows)
private def box13229_13_gram16_right : Option (Grid 12) := box13229_13_gram16_rightRows.map Grid.ofRows
private theorem box13229_13_gram16_right_eq : splitChild? row13229Orientation.signs box13229_13_gram16_run0 0 0 3 4 (67288500582735) true = box13229_13_gram16_right := by decide +kernel

private def box13229_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_13_gram16_left.bind (run row13229Orientation.signs 1 0x6394))).map Grid.toRows)
private def box13229_13_gram17_run0 : Option (Grid 12) := box13229_13_gram17_run0Rows.map Grid.ofRows
private theorem box13229_13_gram17_run0_eq : (box13229_13_gram16_left.bind (run row13229Orientation.signs 1 0x6394)) = box13229_13_gram17_run0 := by decide +kernel

private theorem box13229_13_gram17_run : box13229_13_gram16_left.bind (run row13229Orientation.signs 1 0x6394) = box13229_13_gram17_run0 :=
  box13229_13_gram17_run0_eq

private def box13229_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_13_gram17_run0 0 0 3 10 (-91680906958794) false).map Grid.toRows)
private def box13229_13_gram17_left : Option (Grid 12) := box13229_13_gram17_leftRows.map Grid.ofRows
private theorem box13229_13_gram17_left_eq : splitChild? row13229Orientation.signs box13229_13_gram17_run0 0 0 3 10 (-91680906958794) false = box13229_13_gram17_left := by decide +kernel

private def box13229_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_13_gram17_run0 0 0 3 10 (-91680906958794) true).map Grid.toRows)
private def box13229_13_gram17_right : Option (Grid 12) := box13229_13_gram17_rightRows.map Grid.ofRows
private theorem box13229_13_gram17_right_eq : splitChild? row13229Orientation.signs box13229_13_gram17_run0 0 0 3 10 (-91680906958794) true = box13229_13_gram17_right := by decide +kernel

private def box13229_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_13_gram17_left.bind (run row13229Orientation.signs 3 0xa03163a4a083))).map Grid.toRows)
private def box13229_13_gram18_run0 : Option (Grid 12) := box13229_13_gram18_run0Rows.map Grid.ofRows
private theorem box13229_13_gram18_run0_eq : (box13229_13_gram17_left.bind (run row13229Orientation.signs 3 0xa03163a4a083)) = box13229_13_gram18_run0 := by decide +kernel

private theorem box13229_13_gram18_run : box13229_13_gram17_left.bind (run row13229Orientation.signs 3 0xa03163a4a083) = box13229_13_gram18_run0 :=
  box13229_13_gram18_run0_eq

private def box13229_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_13_gram18_run0 0 0 3 4 (47485396342531) false).map Grid.toRows)
private def box13229_13_gram18_left : Option (Grid 12) := box13229_13_gram18_leftRows.map Grid.ofRows
private theorem box13229_13_gram18_left_eq : splitChild? row13229Orientation.signs box13229_13_gram18_run0 0 0 3 4 (47485396342531) false = box13229_13_gram18_left := by decide +kernel

private def box13229_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_13_gram18_run0 0 0 3 4 (47485396342531) true).map Grid.toRows)
private def box13229_13_gram18_right : Option (Grid 12) := box13229_13_gram18_rightRows.map Grid.ofRows
private theorem box13229_13_gram18_right_eq : splitChild? row13229Orientation.signs box13229_13_gram18_run0 0 0 3 4 (47485396342531) true = box13229_13_gram18_right := by decide +kernel

private def box13229_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_13_gram18_left.bind (run row13229Orientation.signs 2 0x42104031))).map Grid.toRows)
private def box13229_13_gram19_run0 : Option (Grid 12) := box13229_13_gram19_run0Rows.map Grid.ofRows
private theorem box13229_13_gram19_run0_eq : (box13229_13_gram18_left.bind (run row13229Orientation.signs 2 0x42104031)) = box13229_13_gram19_run0 := by decide +kernel

private theorem box13229_13_gram19_run : box13229_13_gram18_left.bind (run row13229Orientation.signs 2 0x42104031) = box13229_13_gram19_run0 :=
  box13229_13_gram19_run0_eq

private def box13229_13_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_13_gram19_run0 0 0 3 10 (-102347342768205) false).map Grid.toRows)
private def box13229_13_gram19_left : Option (Grid 12) := box13229_13_gram19_leftRows.map Grid.ofRows
private theorem box13229_13_gram19_left_eq : splitChild? row13229Orientation.signs box13229_13_gram19_run0 0 0 3 10 (-102347342768205) false = box13229_13_gram19_left := by decide +kernel

private def box13229_13_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_13_gram19_run0 0 0 3 10 (-102347342768205) true).map Grid.toRows)
private def box13229_13_gram19_right : Option (Grid 12) := box13229_13_gram19_rightRows.map Grid.ofRows
private theorem box13229_13_gram19_right_eq : splitChild? row13229Orientation.signs box13229_13_gram19_run0 0 0 3 10 (-102347342768205) true = box13229_13_gram19_right := by decide +kernel

private def box13229_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_13_gram19_left.bind (run row13229Orientation.signs 32 0x214021303210b3a742632140213032104263ba43214021303210b3a742632140213032104263ba43214021303210b3a74263ba43214021303210b3a742632140213032104263ba43324021402130b3a7426332404263ba4342b5b263b64332a0b3a763a4ba43a043))).map Grid.toRows)
private def box13229_13_gram20_run0 : Option (Grid 12) := box13229_13_gram20_run0Rows.map Grid.ofRows
private theorem box13229_13_gram20_run0_eq : (box13229_13_gram19_left.bind (run row13229Orientation.signs 32 0x214021303210b3a742632140213032104263ba43214021303210b3a742632140213032104263ba43214021303210b3a74263ba43214021303210b3a742632140213032104263ba43324021402130b3a7426332404263ba4342b5b263b64332a0b3a763a4ba43a043)) = box13229_13_gram20_run0 := by decide +kernel

private def box13229_13_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_13_gram20_run0.bind (run row13229Orientation.signs 20 0x214021303210b3a742632140213032104263ba43214021303210b3a742632140213032104263ba43))).map Grid.toRows)
private def box13229_13_gram20_run32 : Option (Grid 12) := box13229_13_gram20_run32Rows.map Grid.ofRows
private theorem box13229_13_gram20_run32_eq : (box13229_13_gram20_run0.bind (run row13229Orientation.signs 20 0x214021303210b3a742632140213032104263ba43214021303210b3a742632140213032104263ba43)) = box13229_13_gram20_run32 := by decide +kernel

private theorem box13229_13_gram20_run : box13229_13_gram19_left.bind (run row13229Orientation.signs 52 0x214021303210b3a742632140213032104263ba43214021303210b3a742632140213032104263ba43214021303210b3a74263ba43214021303210b3a742632140213032104263ba43324021402130b3a7426332404263ba4342b5b263b64332a0b3a763a4ba43a043) = box13229_13_gram20_run32 :=
  run_from_eq row13229Orientation.signs 32 20 0x214021303210b3a742632140213032104263ba43214021303210b3a742632140213032104263ba43214021303210b3a74263ba43214021303210b3a742632140213032104263ba43324021402130b3a7426332404263ba4342b5b263b64332a0b3a763a4ba43a043 box13229_13_gram20_run0_eq (box13229_13_gram20_run32_eq)

private def box13229_13_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_13_gram20_run32 0 0 3 4 (37583844222429) false).map Grid.toRows)
private def box13229_13_gram20_left : Option (Grid 12) := box13229_13_gram20_leftRows.map Grid.ofRows
private theorem box13229_13_gram20_left_eq : splitChild? row13229Orientation.signs box13229_13_gram20_run32 0 0 3 4 (37583844222429) false = box13229_13_gram20_left := by decide +kernel

private def box13229_13_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_13_gram20_run32 0 0 3 4 (37583844222429) true).map Grid.toRows)
private def box13229_13_gram20_right : Option (Grid 12) := box13229_13_gram20_rightRows.map Grid.ofRows
private theorem box13229_13_gram20_right_eq : splitChild? row13229Orientation.signs box13229_13_gram20_run32 0 0 3 4 (37583844222429) true = box13229_13_gram20_right := by decide +kernel

private def box13229_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_13_gram20_left.bind (run row13229Orientation.signs 31 0x32b9b3a792b6b285b9a4b8a4ba64326442b34263ba43b643b24392438243b6323240b3a7ba6484934263b6323240b3a793a463a44263ba43b24340313210))).map Grid.toRows)
private def box13229_13_gram21_run0 : Option (Grid 12) := box13229_13_gram21_run0Rows.map Grid.ofRows
private theorem box13229_13_gram21_run0_eq : (box13229_13_gram20_left.bind (run row13229Orientation.signs 31 0x32b9b3a792b6b285b9a4b8a4ba64326442b34263ba43b643b24392438243b6323240b3a7ba6484934263b6323240b3a793a463a44263ba43b24340313210)) = box13229_13_gram21_run0 := by decide +kernel

private theorem box13229_13_gram21_run : box13229_13_gram20_left.bind (run row13229Orientation.signs 31 0x32b9b3a792b6b285b9a4b8a4ba64326442b34263ba43b643b24392438243b6323240b3a7ba6484934263b6323240b3a793a463a44263ba43b24340313210) = box13229_13_gram21_run0 :=
  box13229_13_gram21_run0_eq

def box13229_13_gram21 : Tree 12 := .close 31 0x32b9b3a792b6b285b9a4b8a4ba64326442b34263ba43b643b24392438243b6323240b3a7ba6484934263b6323240b3a793a463a44263ba43b24340313210
private theorem box13229_13_gram21_checked : box13229_13_gram21.checkToFrom row13229Orientation.signs (fun _ => false) box13229_13_gram20_left = true :=
  Tree.checkToFrom_close_eq box13229_13_gram21_run (by decide +kernel)

private def box13229_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_13_gram20_right.bind (run row13229Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box13229_13_gram22_run0 : Option (Grid 12) := box13229_13_gram22_run0Rows.map Grid.ofRows
private theorem box13229_13_gram22_run0_eq : (box13229_13_gram20_right.bind (run row13229Orientation.signs 2 0x43204031)) = box13229_13_gram22_run0 := by decide +kernel

private theorem box13229_13_gram22_run : box13229_13_gram20_right.bind (run row13229Orientation.signs 2 0x43204031) = box13229_13_gram22_run0 :=
  box13229_13_gram22_run0_eq

def box13229_13_gram22 : Tree 12 := .close 2 0x43204031
private theorem box13229_13_gram22_checked : box13229_13_gram22.checkToFrom row13229Orientation.signs (fun _ => false) box13229_13_gram20_right = true :=
  Tree.checkToFrom_close_eq box13229_13_gram22_run (by decide +kernel)

def box13229_13_gram20 : Tree 12 := .split 52 0x214021303210b3a742632140213032104263ba43214021303210b3a742632140213032104263ba43214021303210b3a74263ba43214021303210b3a742632140213032104263ba43324021402130b3a7426332404263ba4342b5b263b64332a0b3a763a4ba43a043 3 4 (37583844222429) box13229_13_gram21 box13229_13_gram22
private theorem box13229_13_gram20_checked : box13229_13_gram20.checkToFrom row13229Orientation.signs (fun _ => false) box13229_13_gram19_left = true :=
  Tree.checkToFrom_split_eq box13229_13_gram20_run box13229_13_gram20_left_eq box13229_13_gram20_right_eq box13229_13_gram21_checked box13229_13_gram22_checked

private def box13229_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_13_gram19_right.bind (run row13229Orientation.signs 32 0x21a3a263426321303210b3a721a3a263ba4321303210b3a721a3a263ba4321303210b3a721a3a263ba432130321021a3a263321021a3a26321303210b3a721a3a263213032102163ba4321303210b3a72163ba433240214021304263614332a063a4a043a031))).map Grid.toRows)
private def box13229_13_gram23_run0 : Option (Grid 12) := box13229_13_gram23_run0Rows.map Grid.ofRows
private theorem box13229_13_gram23_run0_eq : (box13229_13_gram19_right.bind (run row13229Orientation.signs 32 0x21a3a263426321303210b3a721a3a263ba4321303210b3a721a3a263ba4321303210b3a721a3a263ba432130321021a3a263321021a3a26321303210b3a721a3a263213032102163ba4321303210b3a72163ba433240214021304263614332a063a4a043a031)) = box13229_13_gram23_run0 := by decide +kernel

private def box13229_13_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_13_gram23_run0.bind (run row13229Orientation.signs 19 0x21a3a263426321303210b3a721a3a263ba4321303210b3a721a3a263ba4321303210b3a721a3))).map Grid.toRows)
private def box13229_13_gram23_run32 : Option (Grid 12) := box13229_13_gram23_run32Rows.map Grid.ofRows
private theorem box13229_13_gram23_run32_eq : (box13229_13_gram23_run0.bind (run row13229Orientation.signs 19 0x21a3a263426321303210b3a721a3a263ba4321303210b3a721a3a263ba4321303210b3a721a3)) = box13229_13_gram23_run32 := by decide +kernel

private theorem box13229_13_gram23_run : box13229_13_gram19_right.bind (run row13229Orientation.signs 51 0x21a3a263426321303210b3a721a3a263ba4321303210b3a721a3a263ba4321303210b3a721a3a263ba432130321021a3a263321021a3a26321303210b3a721a3a263213032102163ba4321303210b3a72163ba433240214021304263614332a063a4a043a031) = box13229_13_gram23_run32 :=
  run_from_eq row13229Orientation.signs 32 19 0x21a3a263426321303210b3a721a3a263ba4321303210b3a721a3a263ba4321303210b3a721a3a263ba432130321021a3a263321021a3a26321303210b3a721a3a263213032102163ba4321303210b3a72163ba433240214021304263614332a063a4a043a031 box13229_13_gram23_run0_eq (box13229_13_gram23_run32_eq)

private def box13229_13_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_13_gram23_run32 0 0 3 4 (37583844222429) false).map Grid.toRows)
private def box13229_13_gram23_left : Option (Grid 12) := box13229_13_gram23_leftRows.map Grid.ofRows
private theorem box13229_13_gram23_left_eq : splitChild? row13229Orientation.signs box13229_13_gram23_run32 0 0 3 4 (37583844222429) false = box13229_13_gram23_left := by decide +kernel

private def box13229_13_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_13_gram23_run32 0 0 3 4 (37583844222429) true).map Grid.toRows)
private def box13229_13_gram23_right : Option (Grid 12) := box13229_13_gram23_rightRows.map Grid.ofRows
private theorem box13229_13_gram23_right_eq : splitChild? row13229Orientation.signs box13229_13_gram23_run32 0 0 3 4 (37583844222429) true = box13229_13_gram23_right := by decide +kernel

private def box13229_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_13_gram23_left.bind (run row13229Orientation.signs 29 0x3210329882b5b285b8a4ba6484932163b6439243b852b632823121402130321093a463a421a3a2634263b643b243824381434031402121303210))).map Grid.toRows)
private def box13229_13_gram24_run0 : Option (Grid 12) := box13229_13_gram24_run0Rows.map Grid.ofRows
private theorem box13229_13_gram24_run0_eq : (box13229_13_gram23_left.bind (run row13229Orientation.signs 29 0x3210329882b5b285b8a4ba6484932163b6439243b852b632823121402130321093a463a421a3a2634263b643b243824381434031402121303210)) = box13229_13_gram24_run0 := by decide +kernel

private theorem box13229_13_gram24_run : box13229_13_gram23_left.bind (run row13229Orientation.signs 29 0x3210329882b5b285b8a4ba6484932163b6439243b852b632823121402130321093a463a421a3a2634263b643b243824381434031402121303210) = box13229_13_gram24_run0 :=
  box13229_13_gram24_run0_eq

def box13229_13_gram24 : Tree 12 := .close 29 0x3210329882b5b285b8a4ba6484932163b6439243b852b632823121402130321093a463a421a3a2634263b643b243824381434031402121303210
private theorem box13229_13_gram24_checked : box13229_13_gram24.checkToFrom row13229Orientation.signs (fun _ => false) box13229_13_gram23_left = true :=
  Tree.checkToFrom_close_eq box13229_13_gram24_run (by decide +kernel)

private def box13229_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_13_gram23_right.bind (run row13229Orientation.signs 2 0x20414031))).map Grid.toRows)
private def box13229_13_gram25_run0 : Option (Grid 12) := box13229_13_gram25_run0Rows.map Grid.ofRows
private theorem box13229_13_gram25_run0_eq : (box13229_13_gram23_right.bind (run row13229Orientation.signs 2 0x20414031)) = box13229_13_gram25_run0 := by decide +kernel

private theorem box13229_13_gram25_run : box13229_13_gram23_right.bind (run row13229Orientation.signs 2 0x20414031) = box13229_13_gram25_run0 :=
  box13229_13_gram25_run0_eq

def box13229_13_gram25 : Tree 12 := .close 2 0x20414031
private theorem box13229_13_gram25_checked : box13229_13_gram25.checkToFrom row13229Orientation.signs (fun _ => false) box13229_13_gram23_right = true :=
  Tree.checkToFrom_close_eq box13229_13_gram25_run (by decide +kernel)

def box13229_13_gram23 : Tree 12 := .split 51 0x21a3a263426321303210b3a721a3a263ba4321303210b3a721a3a263ba4321303210b3a721a3a263ba432130321021a3a263321021a3a26321303210b3a721a3a263213032102163ba4321303210b3a72163ba433240214021304263614332a063a4a043a031 3 4 (37583844222429) box13229_13_gram24 box13229_13_gram25
private theorem box13229_13_gram23_checked : box13229_13_gram23.checkToFrom row13229Orientation.signs (fun _ => false) box13229_13_gram19_right = true :=
  Tree.checkToFrom_split_eq box13229_13_gram23_run box13229_13_gram23_left_eq box13229_13_gram23_right_eq box13229_13_gram24_checked box13229_13_gram25_checked

def box13229_13_gram19 : Tree 12 := .split 2 0x42104031 3 10 (-102347342768205) box13229_13_gram20 box13229_13_gram23
private theorem box13229_13_gram19_checked : box13229_13_gram19.checkToFrom row13229Orientation.signs (fun _ => false) box13229_13_gram18_left = true :=
  Tree.checkToFrom_split_eq box13229_13_gram19_run box13229_13_gram19_left_eq box13229_13_gram19_right_eq box13229_13_gram20_checked box13229_13_gram23_checked

private def box13229_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_13_gram18_right.bind (run row13229Orientation.signs 9 0x4320426332a06340a23063a4a04360434031))).map Grid.toRows)
private def box13229_13_gram26_run0 : Option (Grid 12) := box13229_13_gram26_run0Rows.map Grid.ofRows
private theorem box13229_13_gram26_run0_eq : (box13229_13_gram18_right.bind (run row13229Orientation.signs 9 0x4320426332a06340a23063a4a04360434031)) = box13229_13_gram26_run0 := by decide +kernel

private theorem box13229_13_gram26_run : box13229_13_gram18_right.bind (run row13229Orientation.signs 9 0x4320426332a06340a23063a4a04360434031) = box13229_13_gram26_run0 :=
  box13229_13_gram26_run0_eq

def box13229_13_gram26 : Tree 12 := .close 9 0x4320426332a06340a23063a4a04360434031
private theorem box13229_13_gram26_checked : box13229_13_gram26.checkToFrom row13229Orientation.signs (fun _ => false) box13229_13_gram18_right = true :=
  Tree.checkToFrom_close_eq box13229_13_gram26_run (by decide +kernel)

def box13229_13_gram18 : Tree 12 := .split 3 0xa03163a4a083 3 4 (47485396342531) box13229_13_gram19 box13229_13_gram26
private theorem box13229_13_gram18_checked : box13229_13_gram18.checkToFrom row13229Orientation.signs (fun _ => false) box13229_13_gram17_left = true :=
  Tree.checkToFrom_split_eq box13229_13_gram18_run box13229_13_gram18_left_eq box13229_13_gram18_right_eq box13229_13_gram19_checked box13229_13_gram26_checked

private def box13229_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_13_gram17_right.bind (run row13229Orientation.signs 2 0x93a4a031))).map Grid.toRows)
private def box13229_13_gram27_run0 : Option (Grid 12) := box13229_13_gram27_run0Rows.map Grid.ofRows
private theorem box13229_13_gram27_run0_eq : (box13229_13_gram17_right.bind (run row13229Orientation.signs 2 0x93a4a031)) = box13229_13_gram27_run0 := by decide +kernel

private theorem box13229_13_gram27_run : box13229_13_gram17_right.bind (run row13229Orientation.signs 2 0x93a4a031) = box13229_13_gram27_run0 :=
  box13229_13_gram27_run0_eq

private def box13229_13_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_13_gram27_run0 0 0 3 4 (47485396342531) false).map Grid.toRows)
private def box13229_13_gram27_left : Option (Grid 12) := box13229_13_gram27_leftRows.map Grid.ofRows
private theorem box13229_13_gram27_left_eq : splitChild? row13229Orientation.signs box13229_13_gram27_run0 0 0 3 4 (47485396342531) false = box13229_13_gram27_left := by decide +kernel

private def box13229_13_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_13_gram27_run0 0 0 3 4 (47485396342531) true).map Grid.toRows)
private def box13229_13_gram27_right : Option (Grid 12) := box13229_13_gram27_rightRows.map Grid.ofRows
private theorem box13229_13_gram27_right_eq : splitChild? row13229Orientation.signs box13229_13_gram27_run0 0 0 3 4 (47485396342531) true = box13229_13_gram27_right := by decide +kernel

private def box13229_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_13_gram27_left.bind (run row13229Orientation.signs 13 0x21307463a031a194916476a3614332a063a461949143a0434031))).map Grid.toRows)
private def box13229_13_gram28_run0 : Option (Grid 12) := box13229_13_gram28_run0Rows.map Grid.ofRows
private theorem box13229_13_gram28_run0_eq : (box13229_13_gram27_left.bind (run row13229Orientation.signs 13 0x21307463a031a194916476a3614332a063a461949143a0434031)) = box13229_13_gram28_run0 := by decide +kernel

private theorem box13229_13_gram28_run : box13229_13_gram27_left.bind (run row13229Orientation.signs 13 0x21307463a031a194916476a3614332a063a461949143a0434031) = box13229_13_gram28_run0 :=
  box13229_13_gram28_run0_eq

private def box13229_13_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_13_gram28_run0 0 0 3 10 (-81014471149383) false).map Grid.toRows)
private def box13229_13_gram28_left : Option (Grid 12) := box13229_13_gram28_leftRows.map Grid.ofRows
private theorem box13229_13_gram28_left_eq : splitChild? row13229Orientation.signs box13229_13_gram28_run0 0 0 3 10 (-81014471149383) false = box13229_13_gram28_left := by decide +kernel

private def box13229_13_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_13_gram28_run0 0 0 3 10 (-81014471149383) true).map Grid.toRows)
private def box13229_13_gram28_right : Option (Grid 12) := box13229_13_gram28_rightRows.map Grid.ofRows
private theorem box13229_13_gram28_right_eq : splitChild? row13229Orientation.signs box13229_13_gram28_run0 0 0 3 10 (-81014471149383) true = box13229_13_gram28_right := by decide +kernel

private def box13229_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_13_gram28_left.bind (run row13229Orientation.signs 26 0x312032a621a3a263a23163212130321021a3a26363212130321021632130321021a3a263614332a0a230213063a4a043a03132a0))).map Grid.toRows)
private def box13229_13_gram29_run0 : Option (Grid 12) := box13229_13_gram29_run0Rows.map Grid.ofRows
private theorem box13229_13_gram29_run0_eq : (box13229_13_gram28_left.bind (run row13229Orientation.signs 26 0x312032a621a3a263a23163212130321021a3a26363212130321021632130321021a3a263614332a0a230213063a4a043a03132a0)) = box13229_13_gram29_run0 := by decide +kernel

private theorem box13229_13_gram29_run : box13229_13_gram28_left.bind (run row13229Orientation.signs 26 0x312032a621a3a263a23163212130321021a3a26363212130321021632130321021a3a263614332a0a230213063a4a043a03132a0) = box13229_13_gram29_run0 :=
  box13229_13_gram29_run0_eq

def box13229_13_gram29 : Tree 12 := .close 26 0x312032a621a3a263a23163212130321021a3a26363212130321021632130321021a3a263614332a0a230213063a4a043a03132a0
private theorem box13229_13_gram29_checked : box13229_13_gram29.checkToFrom row13229Orientation.signs (fun _ => false) box13229_13_gram28_left = true :=
  Tree.checkToFrom_close_eq box13229_13_gram29_run (by decide +kernel)

private def box13229_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_13_gram28_right.bind (run row13229Orientation.signs 32 0x21a3a263a16261323261a231632121306120321021a6a1949164a26361436043603232a0a23021303210a296927676a463a474a372a321a3a2637263a043a03132a0a230))).map Grid.toRows)
private def box13229_13_gram30_run0 : Option (Grid 12) := box13229_13_gram30_run0Rows.map Grid.ofRows
private theorem box13229_13_gram30_run0_eq : (box13229_13_gram28_right.bind (run row13229Orientation.signs 32 0x21a3a263a16261323261a231632121306120321021a6a1949164a26361436043603232a0a23021303210a296927676a463a474a372a321a3a2637263a043a03132a0a230)) = box13229_13_gram30_run0 := by decide +kernel

private def box13229_13_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_13_gram30_run0.bind (run row13229Orientation.signs 2 0x21a3a263))).map Grid.toRows)
private def box13229_13_gram30_run32 : Option (Grid 12) := box13229_13_gram30_run32Rows.map Grid.ofRows
private theorem box13229_13_gram30_run32_eq : (box13229_13_gram30_run0.bind (run row13229Orientation.signs 2 0x21a3a263)) = box13229_13_gram30_run32 := by decide +kernel

private theorem box13229_13_gram30_run : box13229_13_gram28_right.bind (run row13229Orientation.signs 34 0x21a3a263a16261323261a231632121306120321021a6a1949164a26361436043603232a0a23021303210a296927676a463a474a372a321a3a2637263a043a03132a0a230) = box13229_13_gram30_run32 :=
  run_from_eq row13229Orientation.signs 32 2 0x21a3a263a16261323261a231632121306120321021a6a1949164a26361436043603232a0a23021303210a296927676a463a474a372a321a3a2637263a043a03132a0a230 box13229_13_gram30_run0_eq (box13229_13_gram30_run32_eq)

def box13229_13_gram30 : Tree 12 := .close 34 0x21a3a263a16261323261a231632121306120321021a6a1949164a26361436043603232a0a23021303210a296927676a463a474a372a321a3a2637263a043a03132a0a230
private theorem box13229_13_gram30_checked : box13229_13_gram30.checkToFrom row13229Orientation.signs (fun _ => false) box13229_13_gram28_right = true :=
  Tree.checkToFrom_close_eq box13229_13_gram30_run (by decide +kernel)

def box13229_13_gram28 : Tree 12 := .split 13 0x21307463a031a194916476a3614332a063a461949143a0434031 3 10 (-81014471149383) box13229_13_gram29 box13229_13_gram30
private theorem box13229_13_gram28_checked : box13229_13_gram28.checkToFrom row13229Orientation.signs (fun _ => false) box13229_13_gram27_left = true :=
  Tree.checkToFrom_split_eq box13229_13_gram28_run box13229_13_gram28_left_eq box13229_13_gram28_right_eq box13229_13_gram29_checked box13229_13_gram30_checked

private def box13229_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_13_gram27_right.bind (run row13229Orientation.signs 10 0x432042a992a632a6a26332a0a23063a4a0434031))).map Grid.toRows)
private def box13229_13_gram31_run0 : Option (Grid 12) := box13229_13_gram31_run0Rows.map Grid.ofRows
private theorem box13229_13_gram31_run0_eq : (box13229_13_gram27_right.bind (run row13229Orientation.signs 10 0x432042a992a632a6a26332a0a23063a4a0434031)) = box13229_13_gram31_run0 := by decide +kernel

private theorem box13229_13_gram31_run : box13229_13_gram27_right.bind (run row13229Orientation.signs 10 0x432042a992a632a6a26332a0a23063a4a0434031) = box13229_13_gram31_run0 :=
  box13229_13_gram31_run0_eq

def box13229_13_gram31 : Tree 12 := .close 10 0x432042a992a632a6a26332a0a23063a4a0434031
private theorem box13229_13_gram31_checked : box13229_13_gram31.checkToFrom row13229Orientation.signs (fun _ => false) box13229_13_gram27_right = true :=
  Tree.checkToFrom_close_eq box13229_13_gram31_run (by decide +kernel)

def box13229_13_gram27 : Tree 12 := .split 2 0x93a4a031 3 4 (47485396342531) box13229_13_gram28 box13229_13_gram31
private theorem box13229_13_gram27_checked : box13229_13_gram27.checkToFrom row13229Orientation.signs (fun _ => false) box13229_13_gram17_right = true :=
  Tree.checkToFrom_split_eq box13229_13_gram27_run box13229_13_gram27_left_eq box13229_13_gram27_right_eq box13229_13_gram28_checked box13229_13_gram31_checked

def box13229_13_gram17 : Tree 12 := .split 1 0x6394 3 10 (-91680906958794) box13229_13_gram18 box13229_13_gram27
private theorem box13229_13_gram17_checked : box13229_13_gram17.checkToFrom row13229Orientation.signs (fun _ => false) box13229_13_gram16_left = true :=
  Tree.checkToFrom_split_eq box13229_13_gram17_run box13229_13_gram17_left_eq box13229_13_gram17_right_eq box13229_13_gram18_checked box13229_13_gram27_checked

private def box13229_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_13_gram16_right.bind (run row13229Orientation.signs 3 0x63a463944031))).map Grid.toRows)
private def box13229_13_gram32_run0 : Option (Grid 12) := box13229_13_gram32_run0Rows.map Grid.ofRows
private theorem box13229_13_gram32_run0_eq : (box13229_13_gram16_right.bind (run row13229Orientation.signs 3 0x63a463944031)) = box13229_13_gram32_run0 := by decide +kernel

private theorem box13229_13_gram32_run : box13229_13_gram16_right.bind (run row13229Orientation.signs 3 0x63a463944031) = box13229_13_gram32_run0 :=
  box13229_13_gram32_run0_eq

private def box13229_13_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_13_gram32_run0 0 0 3 10 (-91680906958794) false).map Grid.toRows)
private def box13229_13_gram32_left : Option (Grid 12) := box13229_13_gram32_leftRows.map Grid.ofRows
private theorem box13229_13_gram32_left_eq : splitChild? row13229Orientation.signs box13229_13_gram32_run0 0 0 3 10 (-91680906958794) false = box13229_13_gram32_left := by decide +kernel

private def box13229_13_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_13_gram32_run0 0 0 3 10 (-91680906958794) true).map Grid.toRows)
private def box13229_13_gram32_right : Option (Grid 12) := box13229_13_gram32_rightRows.map Grid.ofRows
private theorem box13229_13_gram32_right_eq : splitChild? row13229Orientation.signs box13229_13_gram32_run0 0 0 3 10 (-91680906958794) true = box13229_13_gram32_right := by decide +kernel

private def box13229_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_13_gram32_left.bind (run row13229Orientation.signs 13 0x60a3a0b49041b0739143b04363b9b3a793a463a470a3ba43a031))).map Grid.toRows)
private def box13229_13_gram33_run0 : Option (Grid 12) := box13229_13_gram33_run0Rows.map Grid.ofRows
private theorem box13229_13_gram33_run0_eq : (box13229_13_gram32_left.bind (run row13229Orientation.signs 13 0x60a3a0b49041b0739143b04363b9b3a793a463a470a3ba43a031)) = box13229_13_gram33_run0 := by decide +kernel

private theorem box13229_13_gram33_run : box13229_13_gram32_left.bind (run row13229Orientation.signs 13 0x60a3a0b49041b0739143b04363b9b3a793a463a470a3ba43a031) = box13229_13_gram33_run0 :=
  box13229_13_gram33_run0_eq

private def box13229_13_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_13_gram33_run0 0 0 3 4 (87091604822939) false).map Grid.toRows)
private def box13229_13_gram33_left : Option (Grid 12) := box13229_13_gram33_leftRows.map Grid.ofRows
private theorem box13229_13_gram33_left_eq : splitChild? row13229Orientation.signs box13229_13_gram33_run0 0 0 3 4 (87091604822939) false = box13229_13_gram33_left := by decide +kernel

private def box13229_13_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_13_gram33_run0 0 0 3 4 (87091604822939) true).map Grid.toRows)
private def box13229_13_gram33_right : Option (Grid 12) := box13229_13_gram33_rightRows.map Grid.ofRows
private theorem box13229_13_gram33_right_eq : splitChild? row13229Orientation.signs box13229_13_gram33_run0 0 0 3 4 (87091604822939) true = box13229_13_gram33_right := by decide +kernel

private def box13229_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_13_gram33_left.bind (run row13229Orientation.signs 4 0x6340639460434031))).map Grid.toRows)
private def box13229_13_gram34_run0 : Option (Grid 12) := box13229_13_gram34_run0Rows.map Grid.ofRows
private theorem box13229_13_gram34_run0_eq : (box13229_13_gram33_left.bind (run row13229Orientation.signs 4 0x6340639460434031)) = box13229_13_gram34_run0 := by decide +kernel

private theorem box13229_13_gram34_run : box13229_13_gram33_left.bind (run row13229Orientation.signs 4 0x6340639460434031) = box13229_13_gram34_run0 :=
  box13229_13_gram34_run0_eq

def box13229_13_gram34 : Tree 12 := .close 4 0x6340639460434031
private theorem box13229_13_gram34_checked : box13229_13_gram34.checkToFrom row13229Orientation.signs (fun _ => false) box13229_13_gram33_left = true :=
  Tree.checkToFrom_close_eq box13229_13_gram34_run (by decide +kernel)

private def box13229_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_13_gram33_right.bind (run row13229Orientation.signs 16 0xb640b63063b960b9b3a7b09790b660b4b6a463a4b064ba43b643b04390434031))).map Grid.toRows)
private def box13229_13_gram35_run0 : Option (Grid 12) := box13229_13_gram35_run0Rows.map Grid.ofRows
private theorem box13229_13_gram35_run0_eq : (box13229_13_gram33_right.bind (run row13229Orientation.signs 16 0xb640b63063b960b9b3a7b09790b660b4b6a463a4b064ba43b643b04390434031)) = box13229_13_gram35_run0 := by decide +kernel

private theorem box13229_13_gram35_run : box13229_13_gram33_right.bind (run row13229Orientation.signs 16 0xb640b63063b960b9b3a7b09790b660b4b6a463a4b064ba43b643b04390434031) = box13229_13_gram35_run0 :=
  box13229_13_gram35_run0_eq

def box13229_13_gram35 : Tree 12 := .close 16 0xb640b63063b960b9b3a7b09790b660b4b6a463a4b064ba43b643b04390434031
private theorem box13229_13_gram35_checked : box13229_13_gram35.checkToFrom row13229Orientation.signs (fun _ => false) box13229_13_gram33_right = true :=
  Tree.checkToFrom_close_eq box13229_13_gram35_run (by decide +kernel)

def box13229_13_gram33 : Tree 12 := .split 13 0x60a3a0b49041b0739143b04363b9b3a793a463a470a3ba43a031 3 4 (87091604822939) box13229_13_gram34 box13229_13_gram35
private theorem box13229_13_gram33_checked : box13229_13_gram33.checkToFrom row13229Orientation.signs (fun _ => false) box13229_13_gram32_left = true :=
  Tree.checkToFrom_split_eq box13229_13_gram33_run box13229_13_gram33_left_eq box13229_13_gram33_right_eq box13229_13_gram34_checked box13229_13_gram35_checked

private def box13229_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_13_gram32_right.bind (run row13229Orientation.signs 2 0x60a3a031))).map Grid.toRows)
private def box13229_13_gram36_run0 : Option (Grid 12) := box13229_13_gram36_run0Rows.map Grid.ofRows
private theorem box13229_13_gram36_run0_eq : (box13229_13_gram32_right.bind (run row13229Orientation.signs 2 0x60a3a031)) = box13229_13_gram36_run0 := by decide +kernel

private theorem box13229_13_gram36_run : box13229_13_gram32_right.bind (run row13229Orientation.signs 2 0x60a3a031) = box13229_13_gram36_run0 :=
  box13229_13_gram36_run0_eq

private def box13229_13_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_13_gram36_run0 0 0 3 4 (87091604822939) false).map Grid.toRows)
private def box13229_13_gram36_left : Option (Grid 12) := box13229_13_gram36_leftRows.map Grid.ofRows
private theorem box13229_13_gram36_left_eq : splitChild? row13229Orientation.signs box13229_13_gram36_run0 0 0 3 4 (87091604822939) false = box13229_13_gram36_left := by decide +kernel

private def box13229_13_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_13_gram36_run0 0 0 3 4 (87091604822939) true).map Grid.toRows)
private def box13229_13_gram36_right : Option (Grid 12) := box13229_13_gram36_rightRows.map Grid.ofRows
private theorem box13229_13_gram36_right_eq : splitChild? row13229Orientation.signs box13229_13_gram36_run0 0 0 3 4 (87091604822939) true = box13229_13_gram36_right := by decide +kernel

private def box13229_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_13_gram36_left.bind (run row13229Orientation.signs 5 0x40636032634063a44031))).map Grid.toRows)
private def box13229_13_gram37_run0 : Option (Grid 12) := box13229_13_gram37_run0Rows.map Grid.ofRows
private theorem box13229_13_gram37_run0_eq : (box13229_13_gram36_left.bind (run row13229Orientation.signs 5 0x40636032634063a44031)) = box13229_13_gram37_run0 := by decide +kernel

private theorem box13229_13_gram37_run : box13229_13_gram36_left.bind (run row13229Orientation.signs 5 0x40636032634063a44031) = box13229_13_gram37_run0 :=
  box13229_13_gram37_run0_eq

def box13229_13_gram37 : Tree 12 := .close 5 0x40636032634063a44031
private theorem box13229_13_gram37_checked : box13229_13_gram37.checkToFrom row13229Orientation.signs (fun _ => false) box13229_13_gram36_left = true :=
  Tree.checkToFrom_close_eq box13229_13_gram37_run (by decide +kernel)

private def box13229_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_13_gram36_right.bind (run row13229Orientation.signs 20 0x3210219792a672a632a676a363a072a0a2302130a06470a36043a06460a3914393a463a463944031))).map Grid.toRows)
private def box13229_13_gram38_run0 : Option (Grid 12) := box13229_13_gram38_run0Rows.map Grid.ofRows
private theorem box13229_13_gram38_run0_eq : (box13229_13_gram36_right.bind (run row13229Orientation.signs 20 0x3210219792a672a632a676a363a072a0a2302130a06470a36043a06460a3914393a463a463944031)) = box13229_13_gram38_run0 := by decide +kernel

private theorem box13229_13_gram38_run : box13229_13_gram36_right.bind (run row13229Orientation.signs 20 0x3210219792a672a632a676a363a072a0a2302130a06470a36043a06460a3914393a463a463944031) = box13229_13_gram38_run0 :=
  box13229_13_gram38_run0_eq

def box13229_13_gram38 : Tree 12 := .close 20 0x3210219792a672a632a676a363a072a0a2302130a06470a36043a06460a3914393a463a463944031
private theorem box13229_13_gram38_checked : box13229_13_gram38.checkToFrom row13229Orientation.signs (fun _ => false) box13229_13_gram36_right = true :=
  Tree.checkToFrom_close_eq box13229_13_gram38_run (by decide +kernel)

def box13229_13_gram36 : Tree 12 := .split 2 0x60a3a031 3 4 (87091604822939) box13229_13_gram37 box13229_13_gram38
private theorem box13229_13_gram36_checked : box13229_13_gram36.checkToFrom row13229Orientation.signs (fun _ => false) box13229_13_gram32_right = true :=
  Tree.checkToFrom_split_eq box13229_13_gram36_run box13229_13_gram36_left_eq box13229_13_gram36_right_eq box13229_13_gram37_checked box13229_13_gram38_checked

def box13229_13_gram32 : Tree 12 := .split 3 0x63a463944031 3 10 (-91680906958794) box13229_13_gram33 box13229_13_gram36
private theorem box13229_13_gram32_checked : box13229_13_gram32.checkToFrom row13229Orientation.signs (fun _ => false) box13229_13_gram16_right = true :=
  Tree.checkToFrom_split_eq box13229_13_gram32_run box13229_13_gram32_left_eq box13229_13_gram32_right_eq box13229_13_gram33_checked box13229_13_gram36_checked

def box13229_13_gram16 : Tree 12 := .split 1 0xa083 3 4 (67288500582735) box13229_13_gram17 box13229_13_gram32
private theorem box13229_13_gram16_checked : box13229_13_gram16.checkToFrom row13229Orientation.signs (fun _ => false) box13229_13_gram15_left = true :=
  Tree.checkToFrom_split_eq box13229_13_gram16_run box13229_13_gram16_left_eq box13229_13_gram16_right_eq box13229_13_gram17_checked box13229_13_gram32_checked

private def box13229_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_13_gram15_right.bind (run row13229Orientation.signs 25 0x312021a661a4619491a2a132a2312130321021a332a121303210a29621a3324042a992a6a296429692a6a230a031a08181a3))).map Grid.toRows)
private def box13229_13_gram39_run0 : Option (Grid 12) := box13229_13_gram39_run0Rows.map Grid.ofRows
private theorem box13229_13_gram39_run0_eq : (box13229_13_gram15_right.bind (run row13229Orientation.signs 25 0x312021a661a4619491a2a132a2312130321021a332a121303210a29621a3324042a992a6a296429692a6a230a031a08181a3)) = box13229_13_gram39_run0 := by decide +kernel

private theorem box13229_13_gram39_run : box13229_13_gram15_right.bind (run row13229Orientation.signs 25 0x312021a661a4619491a2a132a2312130321021a332a121303210a29621a3324042a992a6a296429692a6a230a031a08181a3) = box13229_13_gram39_run0 :=
  box13229_13_gram39_run0_eq

def box13229_13_gram39 : Tree 12 := .close 25 0x312021a661a4619491a2a132a2312130321021a332a121303210a29621a3324042a992a6a296429692a6a230a031a08181a3
private theorem box13229_13_gram39_checked : box13229_13_gram39.checkToFrom row13229Orientation.signs (fun _ => false) box13229_13_gram15_right = true :=
  Tree.checkToFrom_close_eq box13229_13_gram39_run (by decide +kernel)

def box13229_13_gram15 : Tree 12 := .split 1 0x4031 3 10 (-70348035339972) box13229_13_gram16 box13229_13_gram39
private theorem box13229_13_gram15_checked : box13229_13_gram15.checkToFrom row13229Orientation.signs (fun _ => false) box13229_13_gram14_left = true :=
  Tree.checkToFrom_split_eq box13229_13_gram15_run box13229_13_gram15_left_eq box13229_13_gram15_right_eq box13229_13_gram16_checked box13229_13_gram39_checked

private def box13229_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_13_gram14_right.bind (run row13229Orientation.signs 1 0x3041))).map Grid.toRows)
private def box13229_13_gram40_run0 : Option (Grid 12) := box13229_13_gram40_run0Rows.map Grid.ofRows
private theorem box13229_13_gram40_run0_eq : (box13229_13_gram14_right.bind (run row13229Orientation.signs 1 0x3041)) = box13229_13_gram40_run0 := by decide +kernel

private theorem box13229_13_gram40_run : box13229_13_gram14_right.bind (run row13229Orientation.signs 1 0x3041) = box13229_13_gram40_run0 :=
  box13229_13_gram40_run0_eq

def box13229_13_gram40 : Tree 12 := .close 1 0x3041
private theorem box13229_13_gram40_checked : box13229_13_gram40.checkToFrom row13229Orientation.signs (fun _ => false) box13229_13_gram14_right = true :=
  Tree.checkToFrom_close_eq box13229_13_gram40_run (by decide +kernel)

def box13229_13_gram14 : Tree 12 := .split 0 0x0 3 4 (106894709063143) box13229_13_gram15 box13229_13_gram40
private theorem box13229_13_gram14_checked : box13229_13_gram14.checkToFrom row13229Orientation.signs (fun _ => false) box13229_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box13229_13_gram14_run box13229_13_gram14_left_eq box13229_13_gram14_right_eq box13229_13_gram15_checked box13229_13_gram40_checked

def box13229_13_gram0 : Tree 12 := .split 10 0x429692a6a296321092a6a29661a4b694a0832130 3 10 (-113013778577616) box13229_13_gram1 box13229_13_gram14
private theorem box13229_13_gram0_checked : box13229_13_gram0.checkToFrom row13229Orientation.signs (fun _ => false) box13229_13_start = true :=
  Tree.checkToFrom_split_eq box13229_13_gram0_run box13229_13_gram0_left_eq box13229_13_gram0_right_eq box13229_13_gram1_checked box13229_13_gram14_checked

def box13229_13 : CoherenceTree 12 := .box box13229_13_gram0

theorem box13229_13_checked : box13229_13.withAngles row13229Pattern row13229Orientation.signs row13229Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13229Pattern) (s := row13229Orientation.signs) (cuts := row13229Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box13229_13_gram0)
    box13229_13_start_eq box13229_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
