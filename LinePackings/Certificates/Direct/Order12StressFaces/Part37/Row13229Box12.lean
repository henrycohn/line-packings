module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13229Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13229Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13229 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13229_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13229Pattern row13229Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box13229_12_start : Option (Grid 12) := box13229_12_startRows.map Grid.ofRows
private theorem box13229_12_start_eq : (some (angleStart row13229Pattern row13229Cuts (208221114021707, 208590549928640))) = box13229_12_start := by decide +kernel

private def box13229_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_12_start.bind (run row13229Orientation.signs 12 0x42a6a2962130321042a992a6a296213092a661a4b694a083))).map Grid.toRows)
private def box13229_12_gram0_run0 : Option (Grid 12) := box13229_12_gram0_run0Rows.map Grid.ofRows
private theorem box13229_12_gram0_run0_eq : (box13229_12_start.bind (run row13229Orientation.signs 12 0x42a6a2962130321042a992a6a296213092a661a4b694a083)) = box13229_12_gram0_run0 := by decide +kernel

private theorem box13229_12_gram0_run : box13229_12_start.bind (run row13229Orientation.signs 12 0x42a6a2962130321042a992a6a296213092a661a4b694a083) = box13229_12_gram0_run0 :=
  box13229_12_gram0_run0_eq

private def box13229_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_12_gram0_run0 0 0 3 10 (-113409012149655) false).map Grid.toRows)
private def box13229_12_gram0_left : Option (Grid 12) := box13229_12_gram0_leftRows.map Grid.ofRows
private theorem box13229_12_gram0_left_eq : splitChild? row13229Orientation.signs box13229_12_gram0_run0 0 0 3 10 (-113409012149655) false = box13229_12_gram0_left := by decide +kernel

private def box13229_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_12_gram0_run0 0 0 3 10 (-113409012149655) true).map Grid.toRows)
private def box13229_12_gram0_right : Option (Grid 12) := box13229_12_gram0_rightRows.map Grid.ofRows
private theorem box13229_12_gram0_right_eq : splitChild? row13229Orientation.signs box13229_12_gram0_run0 0 0 3 10 (-113409012149655) true = box13229_12_gram0_right := by decide +kernel

private def box13229_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_12_gram0_left.bind (run row13229Orientation.signs 5 0xb3a7a394a083ba4343a1))).map Grid.toRows)
private def box13229_12_gram1_run0 : Option (Grid 12) := box13229_12_gram1_run0Rows.map Grid.ofRows
private theorem box13229_12_gram1_run0_eq : (box13229_12_gram0_left.bind (run row13229Orientation.signs 5 0xb3a7a394a083ba4343a1)) = box13229_12_gram1_run0 := by decide +kernel

private theorem box13229_12_gram1_run : box13229_12_gram0_left.bind (run row13229Orientation.signs 5 0xb3a7a394a083ba4343a1) = box13229_12_gram1_run0 :=
  box13229_12_gram1_run0_eq

private def box13229_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_12_gram1_run0 0 0 3 4 (80108993346129) false).map Grid.toRows)
private def box13229_12_gram1_left : Option (Grid 12) := box13229_12_gram1_leftRows.map Grid.ofRows
private theorem box13229_12_gram1_left_eq : splitChild? row13229Orientation.signs box13229_12_gram1_run0 0 0 3 4 (80108993346129) false = box13229_12_gram1_left := by decide +kernel

private def box13229_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_12_gram1_run0 0 0 3 4 (80108993346129) true).map Grid.toRows)
private def box13229_12_gram1_right : Option (Grid 12) := box13229_12_gram1_rightRows.map Grid.ofRows
private theorem box13229_12_gram1_right_eq : splitChild? row13229Orientation.signs box13229_12_gram1_run0 0 0 3 4 (80108993346129) true = box13229_12_gram1_right := by decide +kernel

private theorem box13229_12_gram2_run : box13229_12_gram1_left.bind (run row13229Orientation.signs 0 0x0) = box13229_12_gram1_left :=
  run_from_zero row13229Orientation.signs 0 box13229_12_gram1_left

private def box13229_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_12_gram1_left 0 0 3 4 (53348577415293) false).map Grid.toRows)
private def box13229_12_gram2_left : Option (Grid 12) := box13229_12_gram2_leftRows.map Grid.ofRows
private theorem box13229_12_gram2_left_eq : splitChild? row13229Orientation.signs box13229_12_gram1_left 0 0 3 4 (53348577415293) false = box13229_12_gram2_left := by decide +kernel

private def box13229_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_12_gram1_left 0 0 3 4 (53348577415293) true).map Grid.toRows)
private def box13229_12_gram2_right : Option (Grid 12) := box13229_12_gram2_rightRows.map Grid.ofRows
private theorem box13229_12_gram2_right_eq : splitChild? row13229Orientation.signs box13229_12_gram1_left 0 0 3 4 (53348577415293) true = box13229_12_gram2_right := by decide +kernel

private def box13229_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_12_gram2_left.bind (run row13229Orientation.signs 4 0x63a4a39463944031))).map Grid.toRows)
private def box13229_12_gram3_run0 : Option (Grid 12) := box13229_12_gram3_run0Rows.map Grid.ofRows
private theorem box13229_12_gram3_run0_eq : (box13229_12_gram2_left.bind (run row13229Orientation.signs 4 0x63a4a39463944031)) = box13229_12_gram3_run0 := by decide +kernel

private theorem box13229_12_gram3_run : box13229_12_gram2_left.bind (run row13229Orientation.signs 4 0x63a4a39463944031) = box13229_12_gram3_run0 :=
  box13229_12_gram3_run0_eq

private def box13229_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_12_gram3_run0 0 0 3 10 (-135540179104668) false).map Grid.toRows)
private def box13229_12_gram3_left : Option (Grid 12) := box13229_12_gram3_leftRows.map Grid.ofRows
private theorem box13229_12_gram3_left_eq : splitChild? row13229Orientation.signs box13229_12_gram3_run0 0 0 3 10 (-135540179104668) false = box13229_12_gram3_left := by decide +kernel

private def box13229_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_12_gram3_run0 0 0 3 10 (-135540179104668) true).map Grid.toRows)
private def box13229_12_gram3_right : Option (Grid 12) := box13229_12_gram3_rightRows.map Grid.ofRows
private theorem box13229_12_gram3_right_eq : splitChild? row13229Orientation.signs box13229_12_gram3_run0 0 0 3 10 (-135540179104668) true = box13229_12_gram3_right := by decide +kernel

private def box13229_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_12_gram3_left.bind (run row13229Orientation.signs 30 0x32a092a6a286824332a0a03186b98694a1949164a8b384b34263b943b6436130b3a742b5ba73b263b64391436043b3a793a463a484a391a3a083ba43))).map Grid.toRows)
private def box13229_12_gram4_run0 : Option (Grid 12) := box13229_12_gram4_run0Rows.map Grid.ofRows
private theorem box13229_12_gram4_run0_eq : (box13229_12_gram3_left.bind (run row13229Orientation.signs 30 0x32a092a6a286824332a0a03186b98694a1949164a8b384b34263b943b6436130b3a742b5ba73b263b64391436043b3a793a463a484a391a3a083ba43)) = box13229_12_gram4_run0 := by decide +kernel

private theorem box13229_12_gram4_run : box13229_12_gram3_left.bind (run row13229Orientation.signs 30 0x32a092a6a286824332a0a03186b98694a1949164a8b384b34263b943b6436130b3a742b5ba73b263b64391436043b3a793a463a484a391a3a083ba43) = box13229_12_gram4_run0 :=
  box13229_12_gram4_run0_eq

private def box13229_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_12_gram4_run0 0 0 3 4 (39968369449875) false).map Grid.toRows)
private def box13229_12_gram4_left : Option (Grid 12) := box13229_12_gram4_leftRows.map Grid.ofRows
private theorem box13229_12_gram4_left_eq : splitChild? row13229Orientation.signs box13229_12_gram4_run0 0 0 3 4 (39968369449875) false = box13229_12_gram4_left := by decide +kernel

private def box13229_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_12_gram4_run0 0 0 3 4 (39968369449875) true).map Grid.toRows)
private def box13229_12_gram4_right : Option (Grid 12) := box13229_12_gram4_rightRows.map Grid.ofRows
private theorem box13229_12_gram4_right_eq : splitChild? row13229Orientation.signs box13229_12_gram4_run0 0 0 3 4 (39968369449875) true = box13229_12_gram4_right := by decide +kernel

private def box13229_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_12_gram4_left.bind (run row13229Orientation.signs 21 0x432032b992a6a296926492b342b3b2634263b9436340324042a992a6a29693a463a492b34263b9434031))).map Grid.toRows)
private def box13229_12_gram5_run0 : Option (Grid 12) := box13229_12_gram5_run0Rows.map Grid.ofRows
private theorem box13229_12_gram5_run0_eq : (box13229_12_gram4_left.bind (run row13229Orientation.signs 21 0x432032b992a6a296926492b342b3b2634263b9436340324042a992a6a29693a463a492b34263b9434031)) = box13229_12_gram5_run0 := by decide +kernel

private theorem box13229_12_gram5_run : box13229_12_gram4_left.bind (run row13229Orientation.signs 21 0x432032b992a6a296926492b342b3b2634263b9436340324042a992a6a29693a463a492b34263b9434031) = box13229_12_gram5_run0 :=
  box13229_12_gram5_run0_eq

def box13229_12_gram5 : Tree 12 := .close 21 0x432032b992a6a296926492b342b3b2634263b9436340324042a992a6a29693a463a492b34263b9434031
private theorem box13229_12_gram5_checked : box13229_12_gram5.checkToFrom row13229Orientation.signs (fun _ => false) box13229_12_gram4_left = true :=
  Tree.checkToFrom_close_eq box13229_12_gram5_run (by decide +kernel)

private def box13229_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_12_gram4_right.bind (run row13229Orientation.signs 6 0xa0868694a06484a360434031))).map Grid.toRows)
private def box13229_12_gram6_run0 : Option (Grid 12) := box13229_12_gram6_run0Rows.map Grid.ofRows
private theorem box13229_12_gram6_run0_eq : (box13229_12_gram4_right.bind (run row13229Orientation.signs 6 0xa0868694a06484a360434031)) = box13229_12_gram6_run0 := by decide +kernel

private theorem box13229_12_gram6_run : box13229_12_gram4_right.bind (run row13229Orientation.signs 6 0xa0868694a06484a360434031) = box13229_12_gram6_run0 :=
  box13229_12_gram6_run0_eq

def box13229_12_gram6 : Tree 12 := .close 6 0xa0868694a06484a360434031
private theorem box13229_12_gram6_checked : box13229_12_gram6.checkToFrom row13229Orientation.signs (fun _ => false) box13229_12_gram4_right = true :=
  Tree.checkToFrom_close_eq box13229_12_gram6_run (by decide +kernel)

def box13229_12_gram4 : Tree 12 := .split 30 0x32a092a6a286824332a0a03186b98694a1949164a8b384b34263b943b6436130b3a742b5ba73b263b64391436043b3a793a463a484a391a3a083ba43 3 4 (39968369449875) box13229_12_gram5 box13229_12_gram6
private theorem box13229_12_gram4_checked : box13229_12_gram4.checkToFrom row13229Orientation.signs (fun _ => false) box13229_12_gram3_left = true :=
  Tree.checkToFrom_split_eq box13229_12_gram4_run box13229_12_gram4_left_eq box13229_12_gram4_right_eq box13229_12_gram5_checked box13229_12_gram6_checked

private theorem box13229_12_gram7_run : box13229_12_gram3_right.bind (run row13229Orientation.signs 0 0x0) = box13229_12_gram3_right :=
  run_from_zero row13229Orientation.signs 0 box13229_12_gram3_right

private def box13229_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_12_gram3_right 0 0 3 4 (39968369449875) false).map Grid.toRows)
private def box13229_12_gram7_left : Option (Grid 12) := box13229_12_gram7_leftRows.map Grid.ofRows
private theorem box13229_12_gram7_left_eq : splitChild? row13229Orientation.signs box13229_12_gram3_right 0 0 3 4 (39968369449875) false = box13229_12_gram7_left := by decide +kernel

private def box13229_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_12_gram3_right 0 0 3 4 (39968369449875) true).map Grid.toRows)
private def box13229_12_gram7_right : Option (Grid 12) := box13229_12_gram7_rightRows.map Grid.ofRows
private theorem box13229_12_gram7_right_eq : splitChild? row13229Orientation.signs box13229_12_gram3_right 0 0 3 4 (39968369449875) true = box13229_12_gram7_right := by decide +kernel

private def box13229_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_12_gram7_left.bind (run row13229Orientation.signs 29 0x42b3b243324042102130324042102130324042102130426332404210426332402130426332404263326042b5b263b643604332a063a4a0434031))).map Grid.toRows)
private def box13229_12_gram8_run0 : Option (Grid 12) := box13229_12_gram8_run0Rows.map Grid.ofRows
private theorem box13229_12_gram8_run0_eq : (box13229_12_gram7_left.bind (run row13229Orientation.signs 29 0x42b3b243324042102130324042102130324042102130426332404210426332402130426332404263326042b5b263b643604332a063a4a0434031)) = box13229_12_gram8_run0 := by decide +kernel

private theorem box13229_12_gram8_run : box13229_12_gram7_left.bind (run row13229Orientation.signs 29 0x42b3b243324042102130324042102130324042102130426332404210426332402130426332404263326042b5b263b643604332a063a4a0434031) = box13229_12_gram8_run0 :=
  box13229_12_gram8_run0_eq

private def box13229_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_12_gram8_run0 0 0 3 10 (-124474595627162) false).map Grid.toRows)
private def box13229_12_gram8_left : Option (Grid 12) := box13229_12_gram8_leftRows.map Grid.ofRows
private theorem box13229_12_gram8_left_eq : splitChild? row13229Orientation.signs box13229_12_gram8_run0 0 0 3 10 (-124474595627162) false = box13229_12_gram8_left := by decide +kernel

private def box13229_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_12_gram8_run0 0 0 3 10 (-124474595627162) true).map Grid.toRows)
private def box13229_12_gram8_right : Option (Grid 12) := box13229_12_gram8_rightRows.map Grid.ofRows
private theorem box13229_12_gram8_right_eq : splitChild? row13229Orientation.signs box13229_12_gram8_run0 0 0 3 10 (-124474595627162) true = box13229_12_gram8_right := by decide +kernel

private def box13229_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_12_gram8_left.bind (run row13229Orientation.signs 17 0x32a663b4a2b4ba64b264326442b34263ba43b6323240b3a763a4ba6442b3b6323240))).map Grid.toRows)
private def box13229_12_gram9_run0 : Option (Grid 12) := box13229_12_gram9_run0Rows.map Grid.ofRows
private theorem box13229_12_gram9_run0_eq : (box13229_12_gram8_left.bind (run row13229Orientation.signs 17 0x32a663b4a2b4ba64b264326442b34263ba43b6323240b3a763a4ba6442b3b6323240)) = box13229_12_gram9_run0 := by decide +kernel

private theorem box13229_12_gram9_run : box13229_12_gram8_left.bind (run row13229Orientation.signs 17 0x32a663b4a2b4ba64b264326442b34263ba43b6323240b3a763a4ba6442b3b6323240) = box13229_12_gram9_run0 :=
  box13229_12_gram9_run0_eq

def box13229_12_gram9 : Tree 12 := .close 17 0x32a663b4a2b4ba64b264326442b34263ba43b6323240b3a763a4ba6442b3b6323240
private theorem box13229_12_gram9_checked : box13229_12_gram9.checkToFrom row13229Orientation.signs (fun _ => false) box13229_12_gram8_left = true :=
  Tree.checkToFrom_close_eq box13229_12_gram9_run (by decide +kernel)

private def box13229_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_12_gram8_right.bind (run row13229Orientation.signs 7 0x326442b3b3a763a4ba64b6323240))).map Grid.toRows)
private def box13229_12_gram10_run0 : Option (Grid 12) := box13229_12_gram10_run0Rows.map Grid.ofRows
private theorem box13229_12_gram10_run0_eq : (box13229_12_gram8_right.bind (run row13229Orientation.signs 7 0x326442b3b3a763a4ba64b6323240)) = box13229_12_gram10_run0 := by decide +kernel

private theorem box13229_12_gram10_run : box13229_12_gram8_right.bind (run row13229Orientation.signs 7 0x326442b3b3a763a4ba64b6323240) = box13229_12_gram10_run0 :=
  box13229_12_gram10_run0_eq

def box13229_12_gram10 : Tree 12 := .close 7 0x326442b3b3a763a4ba64b6323240
private theorem box13229_12_gram10_checked : box13229_12_gram10.checkToFrom row13229Orientation.signs (fun _ => false) box13229_12_gram8_right = true :=
  Tree.checkToFrom_close_eq box13229_12_gram10_run (by decide +kernel)

def box13229_12_gram8 : Tree 12 := .split 29 0x42b3b243324042102130324042102130324042102130426332404210426332402130426332404263326042b5b263b643604332a063a4a0434031 3 10 (-124474595627162) box13229_12_gram9 box13229_12_gram10
private theorem box13229_12_gram8_checked : box13229_12_gram8.checkToFrom row13229Orientation.signs (fun _ => false) box13229_12_gram7_left = true :=
  Tree.checkToFrom_split_eq box13229_12_gram8_run box13229_12_gram8_left_eq box13229_12_gram8_right_eq box13229_12_gram9_checked box13229_12_gram10_checked

private def box13229_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_12_gram7_right.bind (run row13229Orientation.signs 4 0x436063a460434031))).map Grid.toRows)
private def box13229_12_gram11_run0 : Option (Grid 12) := box13229_12_gram11_run0Rows.map Grid.ofRows
private theorem box13229_12_gram11_run0_eq : (box13229_12_gram7_right.bind (run row13229Orientation.signs 4 0x436063a460434031)) = box13229_12_gram11_run0 := by decide +kernel

private theorem box13229_12_gram11_run : box13229_12_gram7_right.bind (run row13229Orientation.signs 4 0x436063a460434031) = box13229_12_gram11_run0 :=
  box13229_12_gram11_run0_eq

def box13229_12_gram11 : Tree 12 := .close 4 0x436063a460434031
private theorem box13229_12_gram11_checked : box13229_12_gram11.checkToFrom row13229Orientation.signs (fun _ => false) box13229_12_gram7_right = true :=
  Tree.checkToFrom_close_eq box13229_12_gram11_run (by decide +kernel)

def box13229_12_gram7 : Tree 12 := .split 0 0x0 3 4 (39968369449875) box13229_12_gram8 box13229_12_gram11
private theorem box13229_12_gram7_checked : box13229_12_gram7.checkToFrom row13229Orientation.signs (fun _ => false) box13229_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box13229_12_gram7_run box13229_12_gram7_left_eq box13229_12_gram7_right_eq box13229_12_gram8_checked box13229_12_gram11_checked

def box13229_12_gram3 : Tree 12 := .split 4 0x63a4a39463944031 3 10 (-135540179104668) box13229_12_gram4 box13229_12_gram7
private theorem box13229_12_gram3_checked : box13229_12_gram3.checkToFrom row13229Orientation.signs (fun _ => false) box13229_12_gram2_left = true :=
  Tree.checkToFrom_split_eq box13229_12_gram3_run box13229_12_gram3_left_eq box13229_12_gram3_right_eq box13229_12_gram4_checked box13229_12_gram7_checked

private def box13229_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_12_gram2_right.bind (run row13229Orientation.signs 5 0x6430604363a463944031))).map Grid.toRows)
private def box13229_12_gram12_run0 : Option (Grid 12) := box13229_12_gram12_run0Rows.map Grid.ofRows
private theorem box13229_12_gram12_run0_eq : (box13229_12_gram2_right.bind (run row13229Orientation.signs 5 0x6430604363a463944031)) = box13229_12_gram12_run0 := by decide +kernel

private theorem box13229_12_gram12_run : box13229_12_gram2_right.bind (run row13229Orientation.signs 5 0x6430604363a463944031) = box13229_12_gram12_run0 :=
  box13229_12_gram12_run0_eq

def box13229_12_gram12 : Tree 12 := .close 5 0x6430604363a463944031
private theorem box13229_12_gram12_checked : box13229_12_gram12.checkToFrom row13229Orientation.signs (fun _ => false) box13229_12_gram2_right = true :=
  Tree.checkToFrom_close_eq box13229_12_gram12_run (by decide +kernel)

def box13229_12_gram2 : Tree 12 := .split 0 0x0 3 4 (53348577415293) box13229_12_gram3 box13229_12_gram12
private theorem box13229_12_gram2_checked : box13229_12_gram2.checkToFrom row13229Orientation.signs (fun _ => false) box13229_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box13229_12_gram2_run box13229_12_gram2_left_eq box13229_12_gram2_right_eq box13229_12_gram3_checked box13229_12_gram12_checked

private def box13229_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_12_gram1_right.bind (run row13229Orientation.signs 6 0x8063864084b963a484a34031))).map Grid.toRows)
private def box13229_12_gram13_run0 : Option (Grid 12) := box13229_12_gram13_run0Rows.map Grid.ofRows
private theorem box13229_12_gram13_run0_eq : (box13229_12_gram1_right.bind (run row13229Orientation.signs 6 0x8063864084b963a484a34031)) = box13229_12_gram13_run0 := by decide +kernel

private theorem box13229_12_gram13_run : box13229_12_gram1_right.bind (run row13229Orientation.signs 6 0x8063864084b963a484a34031) = box13229_12_gram13_run0 :=
  box13229_12_gram13_run0_eq

def box13229_12_gram13 : Tree 12 := .close 6 0x8063864084b963a484a34031
private theorem box13229_12_gram13_checked : box13229_12_gram13.checkToFrom row13229Orientation.signs (fun _ => false) box13229_12_gram1_right = true :=
  Tree.checkToFrom_close_eq box13229_12_gram13_run (by decide +kernel)

def box13229_12_gram1 : Tree 12 := .split 5 0xb3a7a394a083ba4343a1 3 4 (80108993346129) box13229_12_gram2 box13229_12_gram13
private theorem box13229_12_gram1_checked : box13229_12_gram1.checkToFrom row13229Orientation.signs (fun _ => false) box13229_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box13229_12_gram1_run box13229_12_gram1_left_eq box13229_12_gram1_right_eq box13229_12_gram2_checked box13229_12_gram13_checked

private theorem box13229_12_gram14_run : box13229_12_gram0_right.bind (run row13229Orientation.signs 0 0x0) = box13229_12_gram0_right :=
  run_from_zero row13229Orientation.signs 0 box13229_12_gram0_right

private def box13229_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_12_gram0_right 0 0 3 4 (106754226827830) false).map Grid.toRows)
private def box13229_12_gram14_left : Option (Grid 12) := box13229_12_gram14_leftRows.map Grid.ofRows
private theorem box13229_12_gram14_left_eq : splitChild? row13229Orientation.signs box13229_12_gram0_right 0 0 3 4 (106754226827830) false = box13229_12_gram14_left := by decide +kernel

private def box13229_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_12_gram0_right 0 0 3 4 (106754226827830) true).map Grid.toRows)
private def box13229_12_gram14_right : Option (Grid 12) := box13229_12_gram14_rightRows.map Grid.ofRows
private theorem box13229_12_gram14_right_eq : splitChild? row13229Orientation.signs box13229_12_gram0_right 0 0 3 4 (106754226827830) true = box13229_12_gram14_right := by decide +kernel

private def box13229_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_12_gram14_left.bind (run row13229Orientation.signs 1 0x4031))).map Grid.toRows)
private def box13229_12_gram15_run0 : Option (Grid 12) := box13229_12_gram15_run0Rows.map Grid.ofRows
private theorem box13229_12_gram15_run0_eq : (box13229_12_gram14_left.bind (run row13229Orientation.signs 1 0x4031)) = box13229_12_gram15_run0 := by decide +kernel

private theorem box13229_12_gram15_run : box13229_12_gram14_left.bind (run row13229Orientation.signs 1 0x4031) = box13229_12_gram15_run0 :=
  box13229_12_gram15_run0_eq

private def box13229_12_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_12_gram15_run0 0 0 3 10 (-69998586817057) false).map Grid.toRows)
private def box13229_12_gram15_left : Option (Grid 12) := box13229_12_gram15_leftRows.map Grid.ofRows
private theorem box13229_12_gram15_left_eq : splitChild? row13229Orientation.signs box13229_12_gram15_run0 0 0 3 10 (-69998586817057) false = box13229_12_gram15_left := by decide +kernel

private def box13229_12_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_12_gram15_run0 0 0 3 10 (-69998586817057) true).map Grid.toRows)
private def box13229_12_gram15_right : Option (Grid 12) := box13229_12_gram15_rightRows.map Grid.ofRows
private theorem box13229_12_gram15_right_eq : splitChild? row13229Orientation.signs box13229_12_gram15_run0 0 0 3 10 (-69998586817057) true = box13229_12_gram15_right := by decide +kernel

private def box13229_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_12_gram15_left.bind (run row13229Orientation.signs 1 0xa083))).map Grid.toRows)
private def box13229_12_gram16_run0 : Option (Grid 12) := box13229_12_gram16_run0Rows.map Grid.ofRows
private theorem box13229_12_gram16_run0_eq : (box13229_12_gram15_left.bind (run row13229Orientation.signs 1 0xa083)) = box13229_12_gram16_run0 := by decide +kernel

private theorem box13229_12_gram16_run : box13229_12_gram15_left.bind (run row13229Orientation.signs 1 0xa083) = box13229_12_gram16_run0 :=
  box13229_12_gram16_run0_eq

private def box13229_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_12_gram16_run0 0 0 3 4 (66671194156144) false).map Grid.toRows)
private def box13229_12_gram16_left : Option (Grid 12) := box13229_12_gram16_leftRows.map Grid.ofRows
private theorem box13229_12_gram16_left_eq : splitChild? row13229Orientation.signs box13229_12_gram16_run0 0 0 3 4 (66671194156144) false = box13229_12_gram16_left := by decide +kernel

private def box13229_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_12_gram16_run0 0 0 3 4 (66671194156144) true).map Grid.toRows)
private def box13229_12_gram16_right : Option (Grid 12) := box13229_12_gram16_rightRows.map Grid.ofRows
private theorem box13229_12_gram16_right_eq : splitChild? row13229Orientation.signs box13229_12_gram16_run0 0 0 3 4 (66671194156144) true = box13229_12_gram16_right := by decide +kernel

private def box13229_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_12_gram16_left.bind (run row13229Orientation.signs 1 0x6394))).map Grid.toRows)
private def box13229_12_gram17_run0 : Option (Grid 12) := box13229_12_gram17_run0Rows.map Grid.ofRows
private theorem box13229_12_gram17_run0_eq : (box13229_12_gram16_left.bind (run row13229Orientation.signs 1 0x6394)) = box13229_12_gram17_run0 := by decide +kernel

private theorem box13229_12_gram17_run : box13229_12_gram16_left.bind (run row13229Orientation.signs 1 0x6394) = box13229_12_gram17_run0 :=
  box13229_12_gram17_run0_eq

private def box13229_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_12_gram17_run0 0 0 3 10 (-91703799483356) false).map Grid.toRows)
private def box13229_12_gram17_left : Option (Grid 12) := box13229_12_gram17_leftRows.map Grid.ofRows
private theorem box13229_12_gram17_left_eq : splitChild? row13229Orientation.signs box13229_12_gram17_run0 0 0 3 10 (-91703799483356) false = box13229_12_gram17_left := by decide +kernel

private def box13229_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_12_gram17_run0 0 0 3 10 (-91703799483356) true).map Grid.toRows)
private def box13229_12_gram17_right : Option (Grid 12) := box13229_12_gram17_rightRows.map Grid.ofRows
private theorem box13229_12_gram17_right_eq : splitChild? row13229Orientation.signs box13229_12_gram17_run0 0 0 3 10 (-91703799483356) true = box13229_12_gram17_right := by decide +kernel

private def box13229_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_12_gram17_left.bind (run row13229Orientation.signs 3 0xa03163a4a083))).map Grid.toRows)
private def box13229_12_gram18_run0 : Option (Grid 12) := box13229_12_gram18_run0Rows.map Grid.ofRows
private theorem box13229_12_gram18_run0_eq : (box13229_12_gram17_left.bind (run row13229Orientation.signs 3 0xa03163a4a083)) = box13229_12_gram18_run0 := by decide +kernel

private theorem box13229_12_gram18_run : box13229_12_gram17_left.bind (run row13229Orientation.signs 3 0xa03163a4a083) = box13229_12_gram18_run0 :=
  box13229_12_gram18_run0_eq

private def box13229_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_12_gram18_run0 0 0 3 4 (46629677820301) false).map Grid.toRows)
private def box13229_12_gram18_left : Option (Grid 12) := box13229_12_gram18_leftRows.map Grid.ofRows
private theorem box13229_12_gram18_left_eq : splitChild? row13229Orientation.signs box13229_12_gram18_run0 0 0 3 4 (46629677820301) false = box13229_12_gram18_left := by decide +kernel

private def box13229_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_12_gram18_run0 0 0 3 4 (46629677820301) true).map Grid.toRows)
private def box13229_12_gram18_right : Option (Grid 12) := box13229_12_gram18_rightRows.map Grid.ofRows
private theorem box13229_12_gram18_right_eq : splitChild? row13229Orientation.signs box13229_12_gram18_run0 0 0 3 4 (46629677820301) true = box13229_12_gram18_right := by decide +kernel

private def box13229_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_12_gram18_left.bind (run row13229Orientation.signs 6 0x6194914393a463a4a0434031))).map Grid.toRows)
private def box13229_12_gram19_run0 : Option (Grid 12) := box13229_12_gram19_run0Rows.map Grid.ofRows
private theorem box13229_12_gram19_run0_eq : (box13229_12_gram18_left.bind (run row13229Orientation.signs 6 0x6194914393a463a4a0434031)) = box13229_12_gram19_run0 := by decide +kernel

private theorem box13229_12_gram19_run : box13229_12_gram18_left.bind (run row13229Orientation.signs 6 0x6194914393a463a4a0434031) = box13229_12_gram19_run0 :=
  box13229_12_gram19_run0_eq

private def box13229_12_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_12_gram19_run0 0 0 3 10 (-102556405816506) false).map Grid.toRows)
private def box13229_12_gram19_left : Option (Grid 12) := box13229_12_gram19_leftRows.map Grid.ofRows
private theorem box13229_12_gram19_left_eq : splitChild? row13229Orientation.signs box13229_12_gram19_run0 0 0 3 10 (-102556405816506) false = box13229_12_gram19_left := by decide +kernel

private def box13229_12_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_12_gram19_run0 0 0 3 10 (-102556405816506) true).map Grid.toRows)
private def box13229_12_gram19_right : Option (Grid 12) := box13229_12_gram19_rightRows.map Grid.ofRows
private theorem box13229_12_gram19_right_eq : splitChild? row13229Orientation.signs box13229_12_gram19_run0 0 0 3 10 (-102556405816506) true = box13229_12_gram19_right := by decide +kernel

private def box13229_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_12_gram19_left.bind (run row13229Orientation.signs 32 0xb3a7ba64b632214021303210b3a7ba644263b632214021303210b3a7426321303210ba43b243214021303210b3a74263ba43b643214021303210b3a74263ba43214021303210b3a74263ba43214021303210b3a74263ba43324021402130b3a74263ba433240b3a74263ba4332a0b3a742b5b263a263ba43b64332a0b3a763a4ba43a043))).map Grid.toRows)
private def box13229_12_gram20_run0 : Option (Grid 12) := box13229_12_gram20_run0Rows.map Grid.ofRows
private theorem box13229_12_gram20_run0_eq : (box13229_12_gram19_left.bind (run row13229Orientation.signs 32 0xb3a7ba64b632214021303210b3a7ba644263b632214021303210b3a7426321303210ba43b243214021303210b3a74263ba43b643214021303210b3a74263ba43214021303210b3a74263ba43214021303210b3a74263ba43324021402130b3a74263ba433240b3a74263ba4332a0b3a742b5b263a263ba43b64332a0b3a763a4ba43a043)) = box13229_12_gram20_run0 := by decide +kernel

private def box13229_12_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_12_gram20_run0.bind (run row13229Orientation.signs 32 0xb3a7ba64b632214021303210b3a7ba644263b632214021303210b3a7426321303210ba43b243214021303210b3a74263ba43b643214021303210b3a74263ba4321402130))).map Grid.toRows)
private def box13229_12_gram20_run32 : Option (Grid 12) := box13229_12_gram20_run32Rows.map Grid.ofRows
private theorem box13229_12_gram20_run32_eq : (box13229_12_gram20_run0.bind (run row13229Orientation.signs 32 0xb3a7ba64b632214021303210b3a7ba644263b632214021303210b3a7426321303210ba43b243214021303210b3a74263ba43b643214021303210b3a74263ba4321402130)) = box13229_12_gram20_run32 := by decide +kernel

private def box13229_12_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_12_gram20_run32.bind (run row13229Orientation.signs 2 0xb3a7ba64))).map Grid.toRows)
private def box13229_12_gram20_run64 : Option (Grid 12) := box13229_12_gram20_run64Rows.map Grid.ofRows
private theorem box13229_12_gram20_run64_eq : (box13229_12_gram20_run32.bind (run row13229Orientation.signs 2 0xb3a7ba64)) = box13229_12_gram20_run64 := by decide +kernel

private theorem box13229_12_gram20_run : box13229_12_gram19_left.bind (run row13229Orientation.signs 66 0xb3a7ba64b632214021303210b3a7ba644263b632214021303210b3a7426321303210ba43b243214021303210b3a74263ba43b643214021303210b3a74263ba43214021303210b3a74263ba43214021303210b3a74263ba43324021402130b3a74263ba433240b3a74263ba4332a0b3a742b5b263a263ba43b64332a0b3a763a4ba43a043) = box13229_12_gram20_run64 :=
  run_from_eq row13229Orientation.signs 32 34 0xb3a7ba64b632214021303210b3a7ba644263b632214021303210b3a7426321303210ba43b243214021303210b3a74263ba43b643214021303210b3a74263ba43214021303210b3a74263ba43214021303210b3a74263ba43324021402130b3a74263ba433240b3a74263ba4332a0b3a742b5b263a263ba43b64332a0b3a763a4ba43a043 box13229_12_gram20_run0_eq (run_from_eq row13229Orientation.signs 32 2 0xb3a7ba64b632214021303210b3a7ba644263b632214021303210b3a7426321303210ba43b243214021303210b3a74263ba43b643214021303210b3a74263ba4321402130 box13229_12_gram20_run32_eq (box13229_12_gram20_run64_eq))

private def box13229_12_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_12_gram20_run64 0 0 3 4 (36608919652379) false).map Grid.toRows)
private def box13229_12_gram20_left : Option (Grid 12) := box13229_12_gram20_leftRows.map Grid.ofRows
private theorem box13229_12_gram20_left_eq : splitChild? row13229Orientation.signs box13229_12_gram20_run64 0 0 3 4 (36608919652379) false = box13229_12_gram20_left := by decide +kernel

private def box13229_12_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_12_gram20_run64 0 0 3 4 (36608919652379) true).map Grid.toRows)
private def box13229_12_gram20_right : Option (Grid 12) := box13229_12_gram20_rightRows.map Grid.ofRows
private theorem box13229_12_gram20_right_eq : splitChild? row13229Orientation.signs box13229_12_gram20_run64 0 0 3 4 (36608919652379) true = box13229_12_gram20_right := by decide +kernel

private def box13229_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_12_gram20_left.bind (run row13229Orientation.signs 11 0x326442b33240b3a763a4ba6442b34263b63240313210))).map Grid.toRows)
private def box13229_12_gram21_run0 : Option (Grid 12) := box13229_12_gram21_run0Rows.map Grid.ofRows
private theorem box13229_12_gram21_run0_eq : (box13229_12_gram20_left.bind (run row13229Orientation.signs 11 0x326442b33240b3a763a4ba6442b34263b63240313210)) = box13229_12_gram21_run0 := by decide +kernel

private theorem box13229_12_gram21_run : box13229_12_gram20_left.bind (run row13229Orientation.signs 11 0x326442b33240b3a763a4ba6442b34263b63240313210) = box13229_12_gram21_run0 :=
  box13229_12_gram21_run0_eq

def box13229_12_gram21 : Tree 12 := .close 11 0x326442b33240b3a763a4ba6442b34263b63240313210
private theorem box13229_12_gram21_checked : box13229_12_gram21.checkToFrom row13229Orientation.signs (fun _ => false) box13229_12_gram20_left = true :=
  Tree.checkToFrom_close_eq box13229_12_gram21_run (by decide +kernel)

private def box13229_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_12_gram20_right.bind (run row13229Orientation.signs 6 0x206442b36043603232414031))).map Grid.toRows)
private def box13229_12_gram22_run0 : Option (Grid 12) := box13229_12_gram22_run0Rows.map Grid.ofRows
private theorem box13229_12_gram22_run0_eq : (box13229_12_gram20_right.bind (run row13229Orientation.signs 6 0x206442b36043603232414031)) = box13229_12_gram22_run0 := by decide +kernel

private theorem box13229_12_gram22_run : box13229_12_gram20_right.bind (run row13229Orientation.signs 6 0x206442b36043603232414031) = box13229_12_gram22_run0 :=
  box13229_12_gram22_run0_eq

def box13229_12_gram22 : Tree 12 := .close 6 0x206442b36043603232414031
private theorem box13229_12_gram22_checked : box13229_12_gram22.checkToFrom row13229Orientation.signs (fun _ => false) box13229_12_gram20_right = true :=
  Tree.checkToFrom_close_eq box13229_12_gram22_run (by decide +kernel)

def box13229_12_gram20 : Tree 12 := .split 66 0xb3a7ba64b632214021303210b3a7ba644263b632214021303210b3a7426321303210ba43b243214021303210b3a74263ba43b643214021303210b3a74263ba43214021303210b3a74263ba43214021303210b3a74263ba43324021402130b3a74263ba433240b3a74263ba4332a0b3a742b5b263a263ba43b64332a0b3a763a4ba43a043 3 4 (36608919652379) box13229_12_gram21 box13229_12_gram22
private theorem box13229_12_gram20_checked : box13229_12_gram20.checkToFrom row13229Orientation.signs (fun _ => false) box13229_12_gram19_left = true :=
  Tree.checkToFrom_split_eq box13229_12_gram20_run box13229_12_gram20_left_eq box13229_12_gram20_right_eq box13229_12_gram21_checked box13229_12_gram22_checked

private def box13229_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_12_gram19_right.bind (run row13229Orientation.signs 32 0x40b5b095b9a4ba649064ba435062b042b632657190416321402195b054b075909580213054203210b3a7b097b285906471a321a370a35183a2634263ba435062b34253425142b0426132603276a1657190418231a0316321402154b0b890759095802130542032105398a1949164906421a35183a2634263b243604353425142b04250426132603276a190416321402195b054b02130542032105398b09771a321a370a3a2634263b042504261329041a0316321402195b0213054203210b097a1949164906481a321a370a39583a26342635342b0425042613260329041a0316321402154b021303210b097a194916421a370a3a2634263b643b243b042504261329041a0316321402121303210b3a7a194916421a3a2634263ba43b243613221303210b3a721a3a2634263213032102163ba4321303210b3a72163ba4332402140213042636143604332a093a463a4a263a043a03132a0))).map Grid.toRows)
private def box13229_12_gram23_run0 : Option (Grid 12) := box13229_12_gram23_run0Rows.map Grid.ofRows
private theorem box13229_12_gram23_run0_eq : (box13229_12_gram19_right.bind (run row13229Orientation.signs 32 0x40b5b095b9a4ba649064ba435062b042b632657190416321402195b054b075909580213054203210b3a7b097b285906471a321a370a35183a2634263ba435062b34253425142b0426132603276a1657190418231a0316321402154b0b890759095802130542032105398a1949164906421a35183a2634263b243604353425142b04250426132603276a190416321402195b054b02130542032105398b09771a321a370a3a2634263b042504261329041a0316321402195b0213054203210b097a1949164906481a321a370a39583a26342635342b0425042613260329041a0316321402154b021303210b097a194916421a370a3a2634263b643b243b042504261329041a0316321402121303210b3a7a194916421a3a2634263ba43b243613221303210b3a721a3a2634263213032102163ba4321303210b3a72163ba4332402140213042636143604332a093a463a4a263a043a03132a0)) = box13229_12_gram23_run0 := by decide +kernel

private def box13229_12_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_12_gram23_run0.bind (run row13229Orientation.signs 32 0x40b5b095b9a4ba649064ba435062b042b632657190416321402195b054b075909580213054203210b3a7b097b285906471a321a370a35183a2634263ba435062b34253425142b0426132603276a1657190418231a0316321402154b0b890759095802130542032105398a1949164906421a35183a2634263b243604353425142b04250426132603276a190416321402195b054b02130542032105398b09771a321a370a3a2634263b042504261329041a0316321402195b0213054203210b097a1949164906481a321a370a39583a26342635342b0425042613260329041a0316321402154b021303210b097a194916421a370a3a2634263b643b243b042504261329041a0316321402121303210b3a7a194916421a3a263))).map Grid.toRows)
private def box13229_12_gram23_run32 : Option (Grid 12) := box13229_12_gram23_run32Rows.map Grid.ofRows
private theorem box13229_12_gram23_run32_eq : (box13229_12_gram23_run0.bind (run row13229Orientation.signs 32 0x40b5b095b9a4ba649064ba435062b042b632657190416321402195b054b075909580213054203210b3a7b097b285906471a321a370a35183a2634263ba435062b34253425142b0426132603276a1657190418231a0316321402154b0b890759095802130542032105398a1949164906421a35183a2634263b243604353425142b04250426132603276a190416321402195b054b02130542032105398b09771a321a370a3a2634263b042504261329041a0316321402195b0213054203210b097a1949164906481a321a370a39583a26342635342b0425042613260329041a0316321402154b021303210b097a194916421a370a3a2634263b643b243b042504261329041a0316321402121303210b3a7a194916421a3a263)) = box13229_12_gram23_run32 := by decide +kernel

private def box13229_12_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_12_gram23_run32.bind (run row13229Orientation.signs 32 0x40b5b095b9a4ba649064ba435062b042b632657190416321402195b054b075909580213054203210b3a7b097b285906471a321a370a35183a2634263ba435062b34253425142b0426132603276a1657190418231a0316321402154b0b890759095802130542032105398a1949164906421a35183a2634263b243604353425142b04250426132603276a190416321402195b054b02130542032105398b09771a321a370a3a2634263b042504261329041a0316321402195b0213054203210b097a1949164906481a321a370a39583a26342635342b0425042))).map Grid.toRows)
private def box13229_12_gram23_run64 : Option (Grid 12) := box13229_12_gram23_run64Rows.map Grid.ofRows
private theorem box13229_12_gram23_run64_eq : (box13229_12_gram23_run32.bind (run row13229Orientation.signs 32 0x40b5b095b9a4ba649064ba435062b042b632657190416321402195b054b075909580213054203210b3a7b097b285906471a321a370a35183a2634263ba435062b34253425142b0426132603276a1657190418231a0316321402154b0b890759095802130542032105398a1949164906421a35183a2634263b243604353425142b04250426132603276a190416321402195b054b02130542032105398b09771a321a370a3a2634263b042504261329041a0316321402195b0213054203210b097a1949164906481a321a370a39583a26342635342b0425042)) = box13229_12_gram23_run64 := by decide +kernel

private def box13229_12_gram23_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_12_gram23_run64.bind (run row13229Orientation.signs 32 0x40b5b095b9a4ba649064ba435062b042b632657190416321402195b054b075909580213054203210b3a7b097b285906471a321a370a35183a2634263ba435062b34253425142b0426132603276a1657190418231a0316321402154b0b890759095802130542032105398a1949164906421a35183a2634263b243604353425142b04250426132603276a190416321402195b054b021305420))).map Grid.toRows)
private def box13229_12_gram23_run96 : Option (Grid 12) := box13229_12_gram23_run96Rows.map Grid.ofRows
private theorem box13229_12_gram23_run96_eq : (box13229_12_gram23_run64.bind (run row13229Orientation.signs 32 0x40b5b095b9a4ba649064ba435062b042b632657190416321402195b054b075909580213054203210b3a7b097b285906471a321a370a35183a2634263ba435062b34253425142b0426132603276a1657190418231a0316321402154b0b890759095802130542032105398a1949164906421a35183a2634263b243604353425142b04250426132603276a190416321402195b054b021305420)) = box13229_12_gram23_run96 := by decide +kernel

private def box13229_12_gram23_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_12_gram23_run96.bind (run row13229Orientation.signs 32 0x40b5b095b9a4ba649064ba435062b042b632657190416321402195b054b075909580213054203210b3a7b097b285906471a321a370a35183a2634263ba435062b34253425142b0426132603276a1657190418231a0316321))).map Grid.toRows)
private def box13229_12_gram23_run128 : Option (Grid 12) := box13229_12_gram23_run128Rows.map Grid.ofRows
private theorem box13229_12_gram23_run128_eq : (box13229_12_gram23_run96.bind (run row13229Orientation.signs 32 0x40b5b095b9a4ba649064ba435062b042b632657190416321402195b054b075909580213054203210b3a7b097b285906471a321a370a35183a2634263ba435062b34253425142b0426132603276a1657190418231a0316321)) = box13229_12_gram23_run128 := by decide +kernel

private def box13229_12_gram23_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_12_gram23_run128.bind (run row13229Orientation.signs 12 0x40b5b095b9a4ba649064ba435062b042b632657190416321))).map Grid.toRows)
private def box13229_12_gram23_run160 : Option (Grid 12) := box13229_12_gram23_run160Rows.map Grid.ofRows
private theorem box13229_12_gram23_run160_eq : (box13229_12_gram23_run128.bind (run row13229Orientation.signs 12 0x40b5b095b9a4ba649064ba435062b042b632657190416321)) = box13229_12_gram23_run160 := by decide +kernel

private theorem box13229_12_gram23_run : box13229_12_gram19_right.bind (run row13229Orientation.signs 172 0x40b5b095b9a4ba649064ba435062b042b632657190416321402195b054b075909580213054203210b3a7b097b285906471a321a370a35183a2634263ba435062b34253425142b0426132603276a1657190418231a0316321402154b0b890759095802130542032105398a1949164906421a35183a2634263b243604353425142b04250426132603276a190416321402195b054b02130542032105398b09771a321a370a3a2634263b042504261329041a0316321402195b0213054203210b097a1949164906481a321a370a39583a26342635342b0425042613260329041a0316321402154b021303210b097a194916421a370a3a2634263b643b243b042504261329041a0316321402121303210b3a7a194916421a3a2634263ba43b243613221303210b3a721a3a2634263213032102163ba4321303210b3a72163ba4332402140213042636143604332a093a463a4a263a043a03132a0) = box13229_12_gram23_run160 :=
  run_from_eq row13229Orientation.signs 32 140 0x40b5b095b9a4ba649064ba435062b042b632657190416321402195b054b075909580213054203210b3a7b097b285906471a321a370a35183a2634263ba435062b34253425142b0426132603276a1657190418231a0316321402154b0b890759095802130542032105398a1949164906421a35183a2634263b243604353425142b04250426132603276a190416321402195b054b02130542032105398b09771a321a370a3a2634263b042504261329041a0316321402195b0213054203210b097a1949164906481a321a370a39583a26342635342b0425042613260329041a0316321402154b021303210b097a194916421a370a3a2634263b643b243b042504261329041a0316321402121303210b3a7a194916421a3a2634263ba43b243613221303210b3a721a3a2634263213032102163ba4321303210b3a72163ba4332402140213042636143604332a093a463a4a263a043a03132a0 box13229_12_gram23_run0_eq (run_from_eq row13229Orientation.signs 32 108 0x40b5b095b9a4ba649064ba435062b042b632657190416321402195b054b075909580213054203210b3a7b097b285906471a321a370a35183a2634263ba435062b34253425142b0426132603276a1657190418231a0316321402154b0b890759095802130542032105398a1949164906421a35183a2634263b243604353425142b04250426132603276a190416321402195b054b02130542032105398b09771a321a370a3a2634263b042504261329041a0316321402195b0213054203210b097a1949164906481a321a370a39583a26342635342b0425042613260329041a0316321402154b021303210b097a194916421a370a3a2634263b643b243b042504261329041a0316321402121303210b3a7a194916421a3a263 box13229_12_gram23_run32_eq (run_from_eq row13229Orientation.signs 32 76 0x40b5b095b9a4ba649064ba435062b042b632657190416321402195b054b075909580213054203210b3a7b097b285906471a321a370a35183a2634263ba435062b34253425142b0426132603276a1657190418231a0316321402154b0b890759095802130542032105398a1949164906421a35183a2634263b243604353425142b04250426132603276a190416321402195b054b02130542032105398b09771a321a370a3a2634263b042504261329041a0316321402195b0213054203210b097a1949164906481a321a370a39583a26342635342b0425042 box13229_12_gram23_run64_eq (run_from_eq row13229Orientation.signs 32 44 0x40b5b095b9a4ba649064ba435062b042b632657190416321402195b054b075909580213054203210b3a7b097b285906471a321a370a35183a2634263ba435062b34253425142b0426132603276a1657190418231a0316321402154b0b890759095802130542032105398a1949164906421a35183a2634263b243604353425142b04250426132603276a190416321402195b054b021305420 box13229_12_gram23_run96_eq (run_from_eq row13229Orientation.signs 32 12 0x40b5b095b9a4ba649064ba435062b042b632657190416321402195b054b075909580213054203210b3a7b097b285906471a321a370a35183a2634263ba435062b34253425142b0426132603276a1657190418231a0316321 box13229_12_gram23_run128_eq (box13229_12_gram23_run160_eq)))))

def box13229_12_gram23 : Tree 12 := .close 172 0x40b5b095b9a4ba649064ba435062b042b632657190416321402195b054b075909580213054203210b3a7b097b285906471a321a370a35183a2634263ba435062b34253425142b0426132603276a1657190418231a0316321402154b0b890759095802130542032105398a1949164906421a35183a2634263b243604353425142b04250426132603276a190416321402195b054b02130542032105398b09771a321a370a3a2634263b042504261329041a0316321402195b0213054203210b097a1949164906481a321a370a39583a26342635342b0425042613260329041a0316321402154b021303210b097a194916421a370a3a2634263b643b243b042504261329041a0316321402121303210b3a7a194916421a3a2634263ba43b243613221303210b3a721a3a2634263213032102163ba4321303210b3a72163ba4332402140213042636143604332a093a463a4a263a043a03132a0
private theorem box13229_12_gram23_checked : box13229_12_gram23.checkToFrom row13229Orientation.signs (fun _ => false) box13229_12_gram19_right = true :=
  Tree.checkToFrom_close_eq box13229_12_gram23_run (by decide +kernel)

def box13229_12_gram19 : Tree 12 := .split 6 0x6194914393a463a4a0434031 3 10 (-102556405816506) box13229_12_gram20 box13229_12_gram23
private theorem box13229_12_gram19_checked : box13229_12_gram19.checkToFrom row13229Orientation.signs (fun _ => false) box13229_12_gram18_left = true :=
  Tree.checkToFrom_split_eq box13229_12_gram19_run box13229_12_gram19_left_eq box13229_12_gram19_right_eq box13229_12_gram20_checked box13229_12_gram23_checked

private def box13229_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_12_gram18_right.bind (run row13229Orientation.signs 9 0x4320426332a06340a23063a4a04360434031))).map Grid.toRows)
private def box13229_12_gram24_run0 : Option (Grid 12) := box13229_12_gram24_run0Rows.map Grid.ofRows
private theorem box13229_12_gram24_run0_eq : (box13229_12_gram18_right.bind (run row13229Orientation.signs 9 0x4320426332a06340a23063a4a04360434031)) = box13229_12_gram24_run0 := by decide +kernel

private theorem box13229_12_gram24_run : box13229_12_gram18_right.bind (run row13229Orientation.signs 9 0x4320426332a06340a23063a4a04360434031) = box13229_12_gram24_run0 :=
  box13229_12_gram24_run0_eq

def box13229_12_gram24 : Tree 12 := .close 9 0x4320426332a06340a23063a4a04360434031
private theorem box13229_12_gram24_checked : box13229_12_gram24.checkToFrom row13229Orientation.signs (fun _ => false) box13229_12_gram18_right = true :=
  Tree.checkToFrom_close_eq box13229_12_gram24_run (by decide +kernel)

def box13229_12_gram18 : Tree 12 := .split 3 0xa03163a4a083 3 4 (46629677820301) box13229_12_gram19 box13229_12_gram24
private theorem box13229_12_gram18_checked : box13229_12_gram18.checkToFrom row13229Orientation.signs (fun _ => false) box13229_12_gram17_left = true :=
  Tree.checkToFrom_split_eq box13229_12_gram18_run box13229_12_gram18_left_eq box13229_12_gram18_right_eq box13229_12_gram19_checked box13229_12_gram24_checked

private def box13229_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_12_gram17_right.bind (run row13229Orientation.signs 2 0x93a4a031))).map Grid.toRows)
private def box13229_12_gram25_run0 : Option (Grid 12) := box13229_12_gram25_run0Rows.map Grid.ofRows
private theorem box13229_12_gram25_run0_eq : (box13229_12_gram17_right.bind (run row13229Orientation.signs 2 0x93a4a031)) = box13229_12_gram25_run0 := by decide +kernel

private theorem box13229_12_gram25_run : box13229_12_gram17_right.bind (run row13229Orientation.signs 2 0x93a4a031) = box13229_12_gram25_run0 :=
  box13229_12_gram25_run0_eq

private def box13229_12_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_12_gram25_run0 0 0 3 4 (46629677820301) false).map Grid.toRows)
private def box13229_12_gram25_left : Option (Grid 12) := box13229_12_gram25_leftRows.map Grid.ofRows
private theorem box13229_12_gram25_left_eq : splitChild? row13229Orientation.signs box13229_12_gram25_run0 0 0 3 4 (46629677820301) false = box13229_12_gram25_left := by decide +kernel

private def box13229_12_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_12_gram25_run0 0 0 3 4 (46629677820301) true).map Grid.toRows)
private def box13229_12_gram25_right : Option (Grid 12) := box13229_12_gram25_rightRows.map Grid.ofRows
private theorem box13229_12_gram25_right_eq : splitChild? row13229Orientation.signs box13229_12_gram25_run0 0 0 3 4 (46629677820301) true = box13229_12_gram25_right := by decide +kernel

private def box13229_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_12_gram25_left.bind (run row13229Orientation.signs 17 0xa29692a6a296429692a6a2307463a031a194916476a3614363a461949143a0434031))).map Grid.toRows)
private def box13229_12_gram26_run0 : Option (Grid 12) := box13229_12_gram26_run0Rows.map Grid.ofRows
private theorem box13229_12_gram26_run0_eq : (box13229_12_gram25_left.bind (run row13229Orientation.signs 17 0xa29692a6a296429692a6a2307463a031a194916476a3614363a461949143a0434031)) = box13229_12_gram26_run0 := by decide +kernel

private theorem box13229_12_gram26_run : box13229_12_gram25_left.bind (run row13229Orientation.signs 17 0xa29692a6a296429692a6a2307463a031a194916476a3614363a461949143a0434031) = box13229_12_gram26_run0 :=
  box13229_12_gram26_run0_eq

private def box13229_12_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_12_gram26_run0 0 0 3 10 (-80851193150207) false).map Grid.toRows)
private def box13229_12_gram26_left : Option (Grid 12) := box13229_12_gram26_leftRows.map Grid.ofRows
private theorem box13229_12_gram26_left_eq : splitChild? row13229Orientation.signs box13229_12_gram26_run0 0 0 3 10 (-80851193150207) false = box13229_12_gram26_left := by decide +kernel

private def box13229_12_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_12_gram26_run0 0 0 3 10 (-80851193150207) true).map Grid.toRows)
private def box13229_12_gram26_right : Option (Grid 12) := box13229_12_gram26_rightRows.map Grid.ofRows
private theorem box13229_12_gram26_right_eq : splitChild? row13229Orientation.signs box13229_12_gram26_run0 0 0 3 10 (-80851193150207) true = box13229_12_gram26_right := by decide +kernel

private def box13229_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_12_gram26_left.bind (run row13229Orientation.signs 32 0xa261a231213061203210a194916421a3a26361326031632121306120321021a3a263326121306120321021a3a263604360323240a230213063a44263a03132a0))).map Grid.toRows)
private def box13229_12_gram27_run0 : Option (Grid 12) := box13229_12_gram27_run0Rows.map Grid.ofRows
private theorem box13229_12_gram27_run0_eq : (box13229_12_gram26_left.bind (run row13229Orientation.signs 32 0xa261a231213061203210a194916421a3a26361326031632121306120321021a3a263326121306120321021a3a263604360323240a230213063a44263a03132a0)) = box13229_12_gram27_run0 := by decide +kernel

private theorem box13229_12_gram27_run : box13229_12_gram26_left.bind (run row13229Orientation.signs 32 0xa261a231213061203210a194916421a3a26361326031632121306120321021a3a263326121306120321021a3a263604360323240a230213063a44263a03132a0) = box13229_12_gram27_run0 :=
  box13229_12_gram27_run0_eq

def box13229_12_gram27 : Tree 12 := .close 32 0xa261a231213061203210a194916421a3a26361326031632121306120321021a3a263326121306120321021a3a263604360323240a230213063a44263a03132a0
private theorem box13229_12_gram27_checked : box13229_12_gram27.checkToFrom row13229Orientation.signs (fun _ => false) box13229_12_gram26_left = true :=
  Tree.checkToFrom_close_eq box13229_12_gram27_run (by decide +kernel)

private def box13229_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_12_gram26_right.bind (run row13229Orientation.signs 32 0xa632a2613261a231632121306120321021a660436172603272a1a26172a0a230723021303210a296927676a463a474a372a371a321a370a37263a043a03132a0a230))).map Grid.toRows)
private def box13229_12_gram28_run0 : Option (Grid 12) := box13229_12_gram28_run0Rows.map Grid.ofRows
private theorem box13229_12_gram28_run0_eq : (box13229_12_gram26_right.bind (run row13229Orientation.signs 32 0xa632a2613261a231632121306120321021a660436172603272a1a26172a0a230723021303210a296927676a463a474a372a371a321a370a37263a043a03132a0a230)) = box13229_12_gram28_run0 := by decide +kernel

private def box13229_12_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_12_gram28_run0.bind (run row13229Orientation.signs 1 0xa632))).map Grid.toRows)
private def box13229_12_gram28_run32 : Option (Grid 12) := box13229_12_gram28_run32Rows.map Grid.ofRows
private theorem box13229_12_gram28_run32_eq : (box13229_12_gram28_run0.bind (run row13229Orientation.signs 1 0xa632)) = box13229_12_gram28_run32 := by decide +kernel

private theorem box13229_12_gram28_run : box13229_12_gram26_right.bind (run row13229Orientation.signs 33 0xa632a2613261a231632121306120321021a660436172603272a1a26172a0a230723021303210a296927676a463a474a372a371a321a370a37263a043a03132a0a230) = box13229_12_gram28_run32 :=
  run_from_eq row13229Orientation.signs 32 1 0xa632a2613261a231632121306120321021a660436172603272a1a26172a0a230723021303210a296927676a463a474a372a371a321a370a37263a043a03132a0a230 box13229_12_gram28_run0_eq (box13229_12_gram28_run32_eq)

def box13229_12_gram28 : Tree 12 := .close 33 0xa632a2613261a231632121306120321021a660436172603272a1a26172a0a230723021303210a296927676a463a474a372a371a321a370a37263a043a03132a0a230
private theorem box13229_12_gram28_checked : box13229_12_gram28.checkToFrom row13229Orientation.signs (fun _ => false) box13229_12_gram26_right = true :=
  Tree.checkToFrom_close_eq box13229_12_gram28_run (by decide +kernel)

def box13229_12_gram26 : Tree 12 := .split 17 0xa29692a6a296429692a6a2307463a031a194916476a3614363a461949143a0434031 3 10 (-80851193150207) box13229_12_gram27 box13229_12_gram28
private theorem box13229_12_gram26_checked : box13229_12_gram26.checkToFrom row13229Orientation.signs (fun _ => false) box13229_12_gram25_left = true :=
  Tree.checkToFrom_split_eq box13229_12_gram26_run box13229_12_gram26_left_eq box13229_12_gram26_right_eq box13229_12_gram27_checked box13229_12_gram28_checked

private def box13229_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_12_gram25_right.bind (run row13229Orientation.signs 10 0x432042a992a6a26332a06340a23063a4a0434031))).map Grid.toRows)
private def box13229_12_gram29_run0 : Option (Grid 12) := box13229_12_gram29_run0Rows.map Grid.ofRows
private theorem box13229_12_gram29_run0_eq : (box13229_12_gram25_right.bind (run row13229Orientation.signs 10 0x432042a992a6a26332a06340a23063a4a0434031)) = box13229_12_gram29_run0 := by decide +kernel

private theorem box13229_12_gram29_run : box13229_12_gram25_right.bind (run row13229Orientation.signs 10 0x432042a992a6a26332a06340a23063a4a0434031) = box13229_12_gram29_run0 :=
  box13229_12_gram29_run0_eq

def box13229_12_gram29 : Tree 12 := .close 10 0x432042a992a6a26332a06340a23063a4a0434031
private theorem box13229_12_gram29_checked : box13229_12_gram29.checkToFrom row13229Orientation.signs (fun _ => false) box13229_12_gram25_right = true :=
  Tree.checkToFrom_close_eq box13229_12_gram29_run (by decide +kernel)

def box13229_12_gram25 : Tree 12 := .split 2 0x93a4a031 3 4 (46629677820301) box13229_12_gram26 box13229_12_gram29
private theorem box13229_12_gram25_checked : box13229_12_gram25.checkToFrom row13229Orientation.signs (fun _ => false) box13229_12_gram17_right = true :=
  Tree.checkToFrom_split_eq box13229_12_gram25_run box13229_12_gram25_left_eq box13229_12_gram25_right_eq box13229_12_gram26_checked box13229_12_gram29_checked

def box13229_12_gram17 : Tree 12 := .split 1 0x6394 3 10 (-91703799483356) box13229_12_gram18 box13229_12_gram25
private theorem box13229_12_gram17_checked : box13229_12_gram17.checkToFrom row13229Orientation.signs (fun _ => false) box13229_12_gram16_left = true :=
  Tree.checkToFrom_split_eq box13229_12_gram17_run box13229_12_gram17_left_eq box13229_12_gram17_right_eq box13229_12_gram18_checked box13229_12_gram25_checked

private def box13229_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_12_gram16_right.bind (run row13229Orientation.signs 3 0x63a4a0414031))).map Grid.toRows)
private def box13229_12_gram30_run0 : Option (Grid 12) := box13229_12_gram30_run0Rows.map Grid.ofRows
private theorem box13229_12_gram30_run0_eq : (box13229_12_gram16_right.bind (run row13229Orientation.signs 3 0x63a4a0414031)) = box13229_12_gram30_run0 := by decide +kernel

private theorem box13229_12_gram30_run : box13229_12_gram16_right.bind (run row13229Orientation.signs 3 0x63a4a0414031) = box13229_12_gram30_run0 :=
  box13229_12_gram30_run0_eq

private def box13229_12_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_12_gram30_run0 0 0 3 10 (-91703799483356) false).map Grid.toRows)
private def box13229_12_gram30_left : Option (Grid 12) := box13229_12_gram30_leftRows.map Grid.ofRows
private theorem box13229_12_gram30_left_eq : splitChild? row13229Orientation.signs box13229_12_gram30_run0 0 0 3 10 (-91703799483356) false = box13229_12_gram30_left := by decide +kernel

private def box13229_12_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_12_gram30_run0 0 0 3 10 (-91703799483356) true).map Grid.toRows)
private def box13229_12_gram30_right : Option (Grid 12) := box13229_12_gram30_rightRows.map Grid.ofRows
private theorem box13229_12_gram30_right_eq : splitChild? row13229Orientation.signs box13229_12_gram30_run0 0 0 3 10 (-91703799483356) true = box13229_12_gram30_right := by decide +kernel

private def box13229_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_12_gram30_left.bind (run row13229Orientation.signs 11 0x904160a3b073914363b9b3a793a463a470a3ba43a031))).map Grid.toRows)
private def box13229_12_gram31_run0 : Option (Grid 12) := box13229_12_gram31_run0Rows.map Grid.ofRows
private theorem box13229_12_gram31_run0_eq : (box13229_12_gram30_left.bind (run row13229Orientation.signs 11 0x904160a3b073914363b9b3a793a463a470a3ba43a031)) = box13229_12_gram31_run0 := by decide +kernel

private theorem box13229_12_gram31_run : box13229_12_gram30_left.bind (run row13229Orientation.signs 11 0x904160a3b073914363b9b3a793a463a470a3ba43a031) = box13229_12_gram31_run0 :=
  box13229_12_gram31_run0_eq

private def box13229_12_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_12_gram31_run0 0 0 3 4 (86712710491987) false).map Grid.toRows)
private def box13229_12_gram31_left : Option (Grid 12) := box13229_12_gram31_leftRows.map Grid.ofRows
private theorem box13229_12_gram31_left_eq : splitChild? row13229Orientation.signs box13229_12_gram31_run0 0 0 3 4 (86712710491987) false = box13229_12_gram31_left := by decide +kernel

private def box13229_12_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_12_gram31_run0 0 0 3 4 (86712710491987) true).map Grid.toRows)
private def box13229_12_gram31_right : Option (Grid 12) := box13229_12_gram31_rightRows.map Grid.ofRows
private theorem box13229_12_gram31_right_eq : splitChild? row13229Orientation.signs box13229_12_gram31_run0 0 0 3 4 (86712710491987) true = box13229_12_gram31_right := by decide +kernel

private def box13229_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_12_gram31_left.bind (run row13229Orientation.signs 4 0x6340639460434031))).map Grid.toRows)
private def box13229_12_gram32_run0 : Option (Grid 12) := box13229_12_gram32_run0Rows.map Grid.ofRows
private theorem box13229_12_gram32_run0_eq : (box13229_12_gram31_left.bind (run row13229Orientation.signs 4 0x6340639460434031)) = box13229_12_gram32_run0 := by decide +kernel

private theorem box13229_12_gram32_run : box13229_12_gram31_left.bind (run row13229Orientation.signs 4 0x6340639460434031) = box13229_12_gram32_run0 :=
  box13229_12_gram32_run0_eq

def box13229_12_gram32 : Tree 12 := .close 4 0x6340639460434031
private theorem box13229_12_gram32_checked : box13229_12_gram32.checkToFrom row13229Orientation.signs (fun _ => false) box13229_12_gram31_left = true :=
  Tree.checkToFrom_close_eq box13229_12_gram32_run (by decide +kernel)

private def box13229_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_12_gram31_right.bind (run row13229Orientation.signs 19 0xb640b63063b960b9b3a7b09790b660b4b9a4b6a493a463a4b064ba43b643b043904370434031))).map Grid.toRows)
private def box13229_12_gram33_run0 : Option (Grid 12) := box13229_12_gram33_run0Rows.map Grid.ofRows
private theorem box13229_12_gram33_run0_eq : (box13229_12_gram31_right.bind (run row13229Orientation.signs 19 0xb640b63063b960b9b3a7b09790b660b4b9a4b6a493a463a4b064ba43b643b043904370434031)) = box13229_12_gram33_run0 := by decide +kernel

private theorem box13229_12_gram33_run : box13229_12_gram31_right.bind (run row13229Orientation.signs 19 0xb640b63063b960b9b3a7b09790b660b4b9a4b6a493a463a4b064ba43b643b043904370434031) = box13229_12_gram33_run0 :=
  box13229_12_gram33_run0_eq

def box13229_12_gram33 : Tree 12 := .close 19 0xb640b63063b960b9b3a7b09790b660b4b9a4b6a493a463a4b064ba43b643b043904370434031
private theorem box13229_12_gram33_checked : box13229_12_gram33.checkToFrom row13229Orientation.signs (fun _ => false) box13229_12_gram31_right = true :=
  Tree.checkToFrom_close_eq box13229_12_gram33_run (by decide +kernel)

def box13229_12_gram31 : Tree 12 := .split 11 0x904160a3b073914363b9b3a793a463a470a3ba43a031 3 4 (86712710491987) box13229_12_gram32 box13229_12_gram33
private theorem box13229_12_gram31_checked : box13229_12_gram31.checkToFrom row13229Orientation.signs (fun _ => false) box13229_12_gram30_left = true :=
  Tree.checkToFrom_split_eq box13229_12_gram31_run box13229_12_gram31_left_eq box13229_12_gram31_right_eq box13229_12_gram32_checked box13229_12_gram33_checked

private def box13229_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_12_gram30_right.bind (run row13229Orientation.signs 2 0x60a3a031))).map Grid.toRows)
private def box13229_12_gram34_run0 : Option (Grid 12) := box13229_12_gram34_run0Rows.map Grid.ofRows
private theorem box13229_12_gram34_run0_eq : (box13229_12_gram30_right.bind (run row13229Orientation.signs 2 0x60a3a031)) = box13229_12_gram34_run0 := by decide +kernel

private theorem box13229_12_gram34_run : box13229_12_gram30_right.bind (run row13229Orientation.signs 2 0x60a3a031) = box13229_12_gram34_run0 :=
  box13229_12_gram34_run0_eq

private def box13229_12_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_12_gram34_run0 0 0 3 4 (86712710491987) false).map Grid.toRows)
private def box13229_12_gram34_left : Option (Grid 12) := box13229_12_gram34_leftRows.map Grid.ofRows
private theorem box13229_12_gram34_left_eq : splitChild? row13229Orientation.signs box13229_12_gram34_run0 0 0 3 4 (86712710491987) false = box13229_12_gram34_left := by decide +kernel

private def box13229_12_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13229Orientation.signs box13229_12_gram34_run0 0 0 3 4 (86712710491987) true).map Grid.toRows)
private def box13229_12_gram34_right : Option (Grid 12) := box13229_12_gram34_rightRows.map Grid.ofRows
private theorem box13229_12_gram34_right_eq : splitChild? row13229Orientation.signs box13229_12_gram34_run0 0 0 3 4 (86712710491987) true = box13229_12_gram34_right := by decide +kernel

private def box13229_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_12_gram34_left.bind (run row13229Orientation.signs 6 0x40636032634063a463944031))).map Grid.toRows)
private def box13229_12_gram35_run0 : Option (Grid 12) := box13229_12_gram35_run0Rows.map Grid.ofRows
private theorem box13229_12_gram35_run0_eq : (box13229_12_gram34_left.bind (run row13229Orientation.signs 6 0x40636032634063a463944031)) = box13229_12_gram35_run0 := by decide +kernel

private theorem box13229_12_gram35_run : box13229_12_gram34_left.bind (run row13229Orientation.signs 6 0x40636032634063a463944031) = box13229_12_gram35_run0 :=
  box13229_12_gram35_run0_eq

def box13229_12_gram35 : Tree 12 := .close 6 0x40636032634063a463944031
private theorem box13229_12_gram35_checked : box13229_12_gram35.checkToFrom row13229Orientation.signs (fun _ => false) box13229_12_gram34_left = true :=
  Tree.checkToFrom_close_eq box13229_12_gram35_run (by decide +kernel)

private def box13229_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_12_gram34_right.bind (run row13229Orientation.signs 16 0x3210219792a672a632a676a363a0a230a064604360a3914393a463a463944031))).map Grid.toRows)
private def box13229_12_gram36_run0 : Option (Grid 12) := box13229_12_gram36_run0Rows.map Grid.ofRows
private theorem box13229_12_gram36_run0_eq : (box13229_12_gram34_right.bind (run row13229Orientation.signs 16 0x3210219792a672a632a676a363a0a230a064604360a3914393a463a463944031)) = box13229_12_gram36_run0 := by decide +kernel

private theorem box13229_12_gram36_run : box13229_12_gram34_right.bind (run row13229Orientation.signs 16 0x3210219792a672a632a676a363a0a230a064604360a3914393a463a463944031) = box13229_12_gram36_run0 :=
  box13229_12_gram36_run0_eq

def box13229_12_gram36 : Tree 12 := .close 16 0x3210219792a672a632a676a363a0a230a064604360a3914393a463a463944031
private theorem box13229_12_gram36_checked : box13229_12_gram36.checkToFrom row13229Orientation.signs (fun _ => false) box13229_12_gram34_right = true :=
  Tree.checkToFrom_close_eq box13229_12_gram36_run (by decide +kernel)

def box13229_12_gram34 : Tree 12 := .split 2 0x60a3a031 3 4 (86712710491987) box13229_12_gram35 box13229_12_gram36
private theorem box13229_12_gram34_checked : box13229_12_gram34.checkToFrom row13229Orientation.signs (fun _ => false) box13229_12_gram30_right = true :=
  Tree.checkToFrom_split_eq box13229_12_gram34_run box13229_12_gram34_left_eq box13229_12_gram34_right_eq box13229_12_gram35_checked box13229_12_gram36_checked

def box13229_12_gram30 : Tree 12 := .split 3 0x63a4a0414031 3 10 (-91703799483356) box13229_12_gram31 box13229_12_gram34
private theorem box13229_12_gram30_checked : box13229_12_gram30.checkToFrom row13229Orientation.signs (fun _ => false) box13229_12_gram16_right = true :=
  Tree.checkToFrom_split_eq box13229_12_gram30_run box13229_12_gram30_left_eq box13229_12_gram30_right_eq box13229_12_gram31_checked box13229_12_gram34_checked

def box13229_12_gram16 : Tree 12 := .split 1 0xa083 3 4 (66671194156144) box13229_12_gram17 box13229_12_gram30
private theorem box13229_12_gram16_checked : box13229_12_gram16.checkToFrom row13229Orientation.signs (fun _ => false) box13229_12_gram15_left = true :=
  Tree.checkToFrom_split_eq box13229_12_gram16_run box13229_12_gram16_left_eq box13229_12_gram16_right_eq box13229_12_gram17_checked box13229_12_gram30_checked

private def box13229_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_12_gram15_right.bind (run row13229Orientation.signs 28 0x21a661a26192917272a1a23172312130321092a621a3a23121303210a29621a3324042a992a6a296429692a6a230723070a3a031a08181a3))).map Grid.toRows)
private def box13229_12_gram37_run0 : Option (Grid 12) := box13229_12_gram37_run0Rows.map Grid.ofRows
private theorem box13229_12_gram37_run0_eq : (box13229_12_gram15_right.bind (run row13229Orientation.signs 28 0x21a661a26192917272a1a23172312130321092a621a3a23121303210a29621a3324042a992a6a296429692a6a230723070a3a031a08181a3)) = box13229_12_gram37_run0 := by decide +kernel

private theorem box13229_12_gram37_run : box13229_12_gram15_right.bind (run row13229Orientation.signs 28 0x21a661a26192917272a1a23172312130321092a621a3a23121303210a29621a3324042a992a6a296429692a6a230723070a3a031a08181a3) = box13229_12_gram37_run0 :=
  box13229_12_gram37_run0_eq

def box13229_12_gram37 : Tree 12 := .close 28 0x21a661a26192917272a1a23172312130321092a621a3a23121303210a29621a3324042a992a6a296429692a6a230723070a3a031a08181a3
private theorem box13229_12_gram37_checked : box13229_12_gram37.checkToFrom row13229Orientation.signs (fun _ => false) box13229_12_gram15_right = true :=
  Tree.checkToFrom_close_eq box13229_12_gram37_run (by decide +kernel)

def box13229_12_gram15 : Tree 12 := .split 1 0x4031 3 10 (-69998586817057) box13229_12_gram16 box13229_12_gram37
private theorem box13229_12_gram15_checked : box13229_12_gram15.checkToFrom row13229Orientation.signs (fun _ => false) box13229_12_gram14_left = true :=
  Tree.checkToFrom_split_eq box13229_12_gram15_run box13229_12_gram15_left_eq box13229_12_gram15_right_eq box13229_12_gram16_checked box13229_12_gram37_checked

private def box13229_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13229_12_gram14_right.bind (run row13229Orientation.signs 1 0x3041))).map Grid.toRows)
private def box13229_12_gram38_run0 : Option (Grid 12) := box13229_12_gram38_run0Rows.map Grid.ofRows
private theorem box13229_12_gram38_run0_eq : (box13229_12_gram14_right.bind (run row13229Orientation.signs 1 0x3041)) = box13229_12_gram38_run0 := by decide +kernel

private theorem box13229_12_gram38_run : box13229_12_gram14_right.bind (run row13229Orientation.signs 1 0x3041) = box13229_12_gram38_run0 :=
  box13229_12_gram38_run0_eq

def box13229_12_gram38 : Tree 12 := .close 1 0x3041
private theorem box13229_12_gram38_checked : box13229_12_gram38.checkToFrom row13229Orientation.signs (fun _ => false) box13229_12_gram14_right = true :=
  Tree.checkToFrom_close_eq box13229_12_gram38_run (by decide +kernel)

def box13229_12_gram14 : Tree 12 := .split 0 0x0 3 4 (106754226827830) box13229_12_gram15 box13229_12_gram38
private theorem box13229_12_gram14_checked : box13229_12_gram14.checkToFrom row13229Orientation.signs (fun _ => false) box13229_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box13229_12_gram14_run box13229_12_gram14_left_eq box13229_12_gram14_right_eq box13229_12_gram15_checked box13229_12_gram38_checked

def box13229_12_gram0 : Tree 12 := .split 12 0x42a6a2962130321042a992a6a296213092a661a4b694a083 3 10 (-113409012149655) box13229_12_gram1 box13229_12_gram14
private theorem box13229_12_gram0_checked : box13229_12_gram0.checkToFrom row13229Orientation.signs (fun _ => false) box13229_12_start = true :=
  Tree.checkToFrom_split_eq box13229_12_gram0_run box13229_12_gram0_left_eq box13229_12_gram0_right_eq box13229_12_gram1_checked box13229_12_gram14_checked

def box13229_12 : CoherenceTree 12 := .box box13229_12_gram0

theorem box13229_12_checked : box13229_12.withAngles row13229Pattern row13229Orientation.signs row13229Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13229Pattern) (s := row13229Orientation.signs) (cuts := row13229Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box13229_12_gram0)
    box13229_12_start_eq box13229_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
