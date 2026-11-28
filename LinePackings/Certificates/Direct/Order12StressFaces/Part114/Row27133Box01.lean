module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27133Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27133Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27133 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27133_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27133Pattern row27133Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box27133_1_start : Option (Grid 12) := box27133_1_startRows.map Grid.ofRows
private theorem box27133_1_start_eq : (some (angleStart row27133Pattern row27133Cuts (204157319045446, 204526754952379))) = box27133_1_start := by decide +kernel

private def box27133_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_1_start.bind (run row27133Orientation.signs 16 0x92819031423021303210938484932130321070a221303210a053a04390412130))).map Grid.toRows)
private def box27133_1_gram0_run0 : Option (Grid 12) := box27133_1_gram0_run0Rows.map Grid.ofRows
private theorem box27133_1_gram0_run0_eq : (box27133_1_start.bind (run row27133Orientation.signs 16 0x92819031423021303210938484932130321070a221303210a053a04390412130)) = box27133_1_gram0_run0 := by decide +kernel

private theorem box27133_1_gram0_run : box27133_1_start.bind (run row27133Orientation.signs 16 0x92819031423021303210938484932130321070a221303210a053a04390412130) = box27133_1_gram0_run0 :=
  box27133_1_gram0_run0_eq

private def box27133_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_1_gram0_run0 0 0 4 7 (-109603744591010) false).map Grid.toRows)
private def box27133_1_gram0_left : Option (Grid 12) := box27133_1_gram0_leftRows.map Grid.ofRows
private theorem box27133_1_gram0_left_eq : splitChild? row27133Orientation.signs box27133_1_gram0_run0 0 0 4 7 (-109603744591010) false = box27133_1_gram0_left := by decide +kernel

private def box27133_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_1_gram0_run0 0 0 4 7 (-109603744591010) true).map Grid.toRows)
private def box27133_1_gram0_right : Option (Grid 12) := box27133_1_gram0_rightRows.map Grid.ofRows
private theorem box27133_1_gram0_right_eq : splitChild? row27133Orientation.signs box27133_1_gram0_run0 0 0 4 7 (-109603744591010) true = box27133_1_gram0_right := by decide +kernel

private theorem box27133_1_gram1_run : box27133_1_gram0_left.bind (run row27133Orientation.signs 0 0x0) = box27133_1_gram0_left :=
  run_from_zero row27133Orientation.signs 0 box27133_1_gram0_left

private def box27133_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_1_gram0_left 0 0 0 7 (111192209133547) false).map Grid.toRows)
private def box27133_1_gram1_left : Option (Grid 12) := box27133_1_gram1_leftRows.map Grid.ofRows
private theorem box27133_1_gram1_left_eq : splitChild? row27133Orientation.signs box27133_1_gram0_left 0 0 0 7 (111192209133547) false = box27133_1_gram1_left := by decide +kernel

private def box27133_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_1_gram0_left 0 0 0 7 (111192209133547) true).map Grid.toRows)
private def box27133_1_gram1_right : Option (Grid 12) := box27133_1_gram1_rightRows.map Grid.ofRows
private theorem box27133_1_gram1_right_eq : splitChild? row27133Orientation.signs box27133_1_gram0_left 0 0 0 7 (111192209133547) true = box27133_1_gram1_right := by decide +kernel

private def box27133_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_1_gram1_left.bind (run row27133Orientation.signs 4 0x7094907270a4a072))).map Grid.toRows)
private def box27133_1_gram2_run0 : Option (Grid 12) := box27133_1_gram2_run0Rows.map Grid.ofRows
private theorem box27133_1_gram2_run0_eq : (box27133_1_gram1_left.bind (run row27133Orientation.signs 4 0x7094907270a4a072)) = box27133_1_gram2_run0 := by decide +kernel

private theorem box27133_1_gram2_run : box27133_1_gram1_left.bind (run row27133Orientation.signs 4 0x7094907270a4a072) = box27133_1_gram2_run0 :=
  box27133_1_gram2_run0_eq

def box27133_1_gram2 : Tree 12 := .close 4 0x7094907270a4a072
private theorem box27133_1_gram2_checked : box27133_1_gram2.checkToFrom row27133Orientation.signs (fun _ => false) box27133_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box27133_1_gram2_run (by decide +kernel)

private def box27133_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_1_gram1_right.bind (run row27133Orientation.signs 3 0x843080919072))).map Grid.toRows)
private def box27133_1_gram3_run0 : Option (Grid 12) := box27133_1_gram3_run0Rows.map Grid.ofRows
private theorem box27133_1_gram3_run0_eq : (box27133_1_gram1_right.bind (run row27133Orientation.signs 3 0x843080919072)) = box27133_1_gram3_run0 := by decide +kernel

private theorem box27133_1_gram3_run : box27133_1_gram1_right.bind (run row27133Orientation.signs 3 0x843080919072) = box27133_1_gram3_run0 :=
  box27133_1_gram3_run0_eq

private def box27133_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_1_gram3_run0 0 0 4 7 (-157065249771695) false).map Grid.toRows)
private def box27133_1_gram3_left : Option (Grid 12) := box27133_1_gram3_leftRows.map Grid.ofRows
private theorem box27133_1_gram3_left_eq : splitChild? row27133Orientation.signs box27133_1_gram3_run0 0 0 4 7 (-157065249771695) false = box27133_1_gram3_left := by decide +kernel

private def box27133_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_1_gram3_run0 0 0 4 7 (-157065249771695) true).map Grid.toRows)
private def box27133_1_gram3_right : Option (Grid 12) := box27133_1_gram3_rightRows.map Grid.ofRows
private theorem box27133_1_gram3_right_eq : splitChild? row27133Orientation.signs box27133_1_gram3_run0 0 0 4 7 (-157065249771695) true = box27133_1_gram3_right := by decide +kernel

private def box27133_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_1_gram3_left.bind (run row27133Orientation.signs 14 0x432121404230213032104297219771a492a0a198a894a0947184a974))).map Grid.toRows)
private def box27133_1_gram4_run0 : Option (Grid 12) := box27133_1_gram4_run0Rows.map Grid.ofRows
private theorem box27133_1_gram4_run0_eq : (box27133_1_gram3_left.bind (run row27133Orientation.signs 14 0x432121404230213032104297219771a492a0a198a894a0947184a974)) = box27133_1_gram4_run0 := by decide +kernel

private theorem box27133_1_gram4_run : box27133_1_gram3_left.bind (run row27133Orientation.signs 14 0x432121404230213032104297219771a492a0a198a894a0947184a974) = box27133_1_gram4_run0 :=
  box27133_1_gram4_run0_eq

def box27133_1_gram4 : Tree 12 := .close 14 0x432121404230213032104297219771a492a0a198a894a0947184a974
private theorem box27133_1_gram4_checked : box27133_1_gram4.checkToFrom row27133Orientation.signs (fun _ => false) box27133_1_gram3_left = true :=
  Tree.checkToFrom_close_eq box27133_1_gram4_run (by decide +kernel)

private theorem box27133_1_gram5_run : box27133_1_gram3_right.bind (run row27133Orientation.signs 0 0x0) = box27133_1_gram3_right :=
  run_from_zero row27133Orientation.signs 0 box27133_1_gram3_right

private def box27133_1_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_1_gram3_right 0 0 0 7 (157859482042963) false).map Grid.toRows)
private def box27133_1_gram5_left : Option (Grid 12) := box27133_1_gram5_leftRows.map Grid.ofRows
private theorem box27133_1_gram5_left_eq : splitChild? row27133Orientation.signs box27133_1_gram3_right 0 0 0 7 (157859482042963) false = box27133_1_gram5_left := by decide +kernel

private def box27133_1_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_1_gram3_right 0 0 0 7 (157859482042963) true).map Grid.toRows)
private def box27133_1_gram5_right : Option (Grid 12) := box27133_1_gram5_rightRows.map Grid.ofRows
private theorem box27133_1_gram5_right_eq : splitChild? row27133Orientation.signs box27133_1_gram3_right 0 0 0 7 (157859482042963) true = box27133_1_gram5_right := by decide +kernel

private def box27133_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_1_gram5_left.bind (run row27133Orientation.signs 4 0x9074907292818270))).map Grid.toRows)
private def box27133_1_gram6_run0 : Option (Grid 12) := box27133_1_gram6_run0Rows.map Grid.ofRows
private theorem box27133_1_gram6_run0_eq : (box27133_1_gram5_left.bind (run row27133Orientation.signs 4 0x9074907292818270)) = box27133_1_gram6_run0 := by decide +kernel

private theorem box27133_1_gram6_run : box27133_1_gram5_left.bind (run row27133Orientation.signs 4 0x9074907292818270) = box27133_1_gram6_run0 :=
  box27133_1_gram6_run0_eq

def box27133_1_gram6 : Tree 12 := .close 4 0x9074907292818270
private theorem box27133_1_gram6_checked : box27133_1_gram6.checkToFrom row27133Orientation.signs (fun _ => false) box27133_1_gram5_left = true :=
  Tree.checkToFrom_close_eq box27133_1_gram6_run (by decide +kernel)

private def box27133_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_1_gram5_right.bind (run row27133Orientation.signs 16 0x8042829192818041423184908270984032402140843042978094907292818270))).map Grid.toRows)
private def box27133_1_gram7_run0 : Option (Grid 12) := box27133_1_gram7_run0Rows.map Grid.ofRows
private theorem box27133_1_gram7_run0_eq : (box27133_1_gram5_right.bind (run row27133Orientation.signs 16 0x8042829192818041423184908270984032402140843042978094907292818270)) = box27133_1_gram7_run0 := by decide +kernel

private theorem box27133_1_gram7_run : box27133_1_gram5_right.bind (run row27133Orientation.signs 16 0x8042829192818041423184908270984032402140843042978094907292818270) = box27133_1_gram7_run0 :=
  box27133_1_gram7_run0_eq

def box27133_1_gram7 : Tree 12 := .close 16 0x8042829192818041423184908270984032402140843042978094907292818270
private theorem box27133_1_gram7_checked : box27133_1_gram7.checkToFrom row27133Orientation.signs (fun _ => false) box27133_1_gram5_right = true :=
  Tree.checkToFrom_close_eq box27133_1_gram7_run (by decide +kernel)

def box27133_1_gram5 : Tree 12 := .split 0 0x0 0 7 (157859482042963) box27133_1_gram6 box27133_1_gram7
private theorem box27133_1_gram5_checked : box27133_1_gram5.checkToFrom row27133Orientation.signs (fun _ => false) box27133_1_gram3_right = true :=
  Tree.checkToFrom_split_eq box27133_1_gram5_run box27133_1_gram5_left_eq box27133_1_gram5_right_eq box27133_1_gram6_checked box27133_1_gram7_checked

def box27133_1_gram3 : Tree 12 := .split 3 0x843080919072 4 7 (-157065249771695) box27133_1_gram4 box27133_1_gram5
private theorem box27133_1_gram3_checked : box27133_1_gram3.checkToFrom row27133Orientation.signs (fun _ => false) box27133_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box27133_1_gram3_run box27133_1_gram3_left_eq box27133_1_gram3_right_eq box27133_1_gram4_checked box27133_1_gram5_checked

def box27133_1_gram1 : Tree 12 := .split 0 0x0 0 7 (111192209133547) box27133_1_gram2 box27133_1_gram3
private theorem box27133_1_gram1_checked : box27133_1_gram1.checkToFrom row27133Orientation.signs (fun _ => false) box27133_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box27133_1_gram1_run box27133_1_gram1_left_eq box27133_1_gram1_right_eq box27133_1_gram2_checked box27133_1_gram3_checked

private def box27133_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_1_gram0_right.bind (run row27133Orientation.signs 1 0xa974))).map Grid.toRows)
private def box27133_1_gram8_run0 : Option (Grid 12) := box27133_1_gram8_run0Rows.map Grid.ofRows
private theorem box27133_1_gram8_run0_eq : (box27133_1_gram0_right.bind (run row27133Orientation.signs 1 0xa974)) = box27133_1_gram8_run0 := by decide +kernel

private theorem box27133_1_gram8_run : box27133_1_gram0_right.bind (run row27133Orientation.signs 1 0xa974) = box27133_1_gram8_run0 :=
  box27133_1_gram8_run0_eq

private def box27133_1_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_1_gram8_run0 0 0 0 7 (111192209133547) false).map Grid.toRows)
private def box27133_1_gram8_left : Option (Grid 12) := box27133_1_gram8_leftRows.map Grid.ofRows
private theorem box27133_1_gram8_left_eq : splitChild? row27133Orientation.signs box27133_1_gram8_run0 0 0 0 7 (111192209133547) false = box27133_1_gram8_left := by decide +kernel

private def box27133_1_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_1_gram8_run0 0 0 0 7 (111192209133547) true).map Grid.toRows)
private def box27133_1_gram8_right : Option (Grid 12) := box27133_1_gram8_rightRows.map Grid.ofRows
private theorem box27133_1_gram8_right_eq : splitChild? row27133Orientation.signs box27133_1_gram8_run0 0 0 0 7 (111192209133547) true = box27133_1_gram8_right := by decide +kernel

private def box27133_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_1_gram8_left.bind (run row27133Orientation.signs 4 0xa097a094a0729072))).map Grid.toRows)
private def box27133_1_gram9_run0 : Option (Grid 12) := box27133_1_gram9_run0Rows.map Grid.ofRows
private theorem box27133_1_gram9_run0_eq : (box27133_1_gram8_left.bind (run row27133Orientation.signs 4 0xa097a094a0729072)) = box27133_1_gram9_run0 := by decide +kernel

private theorem box27133_1_gram9_run : box27133_1_gram8_left.bind (run row27133Orientation.signs 4 0xa097a094a0729072) = box27133_1_gram9_run0 :=
  box27133_1_gram9_run0_eq

def box27133_1_gram9 : Tree 12 := .close 4 0xa097a094a0729072
private theorem box27133_1_gram9_checked : box27133_1_gram9.checkToFrom row27133Orientation.signs (fun _ => false) box27133_1_gram8_left = true :=
  Tree.checkToFrom_close_eq box27133_1_gram9_run (by decide +kernel)

private def box27133_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_1_gram8_right.bind (run row27133Orientation.signs 5 0x90319384843080919072))).map Grid.toRows)
private def box27133_1_gram10_run0 : Option (Grid 12) := box27133_1_gram10_run0Rows.map Grid.ofRows
private theorem box27133_1_gram10_run0_eq : (box27133_1_gram8_right.bind (run row27133Orientation.signs 5 0x90319384843080919072)) = box27133_1_gram10_run0 := by decide +kernel

private theorem box27133_1_gram10_run : box27133_1_gram8_right.bind (run row27133Orientation.signs 5 0x90319384843080919072) = box27133_1_gram10_run0 :=
  box27133_1_gram10_run0_eq

private def box27133_1_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_1_gram10_run0 0 0 4 7 (-62142239410325) false).map Grid.toRows)
private def box27133_1_gram10_left : Option (Grid 12) := box27133_1_gram10_leftRows.map Grid.ofRows
private theorem box27133_1_gram10_left_eq : splitChild? row27133Orientation.signs box27133_1_gram10_run0 0 0 4 7 (-62142239410325) false = box27133_1_gram10_left := by decide +kernel

private def box27133_1_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_1_gram10_run0 0 0 4 7 (-62142239410325) true).map Grid.toRows)
private def box27133_1_gram10_right : Option (Grid 12) := box27133_1_gram10_rightRows.map Grid.ofRows
private theorem box27133_1_gram10_right_eq : splitChild? row27133Orientation.signs box27133_1_gram10_run0 0 0 4 7 (-62142239410325) true = box27133_1_gram10_right := by decide +kernel

private def box27133_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_1_gram10_left.bind (run row27133Orientation.signs 1 0x7094))).map Grid.toRows)
private def box27133_1_gram11_run0 : Option (Grid 12) := box27133_1_gram11_run0Rows.map Grid.ofRows
private theorem box27133_1_gram11_run0_eq : (box27133_1_gram10_left.bind (run row27133Orientation.signs 1 0x7094)) = box27133_1_gram11_run0 := by decide +kernel

private theorem box27133_1_gram11_run : box27133_1_gram10_left.bind (run row27133Orientation.signs 1 0x7094) = box27133_1_gram11_run0 :=
  box27133_1_gram11_run0_eq

private def box27133_1_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_1_gram11_run0 0 0 0 7 (162326069375309) false).map Grid.toRows)
private def box27133_1_gram11_left : Option (Grid 12) := box27133_1_gram11_leftRows.map Grid.ofRows
private theorem box27133_1_gram11_left_eq : splitChild? row27133Orientation.signs box27133_1_gram11_run0 0 0 0 7 (162326069375309) false = box27133_1_gram11_left := by decide +kernel

private def box27133_1_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_1_gram11_run0 0 0 0 7 (162326069375309) true).map Grid.toRows)
private def box27133_1_gram11_right : Option (Grid 12) := box27133_1_gram11_rightRows.map Grid.ofRows
private theorem box27133_1_gram11_right_eq : splitChild? row27133Orientation.signs box27133_1_gram11_run0 0 0 0 7 (162326069375309) true = box27133_1_gram11_right := by decide +kernel

private def box27133_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_1_gram11_left.bind (run row27133Orientation.signs 2 0x90749072))).map Grid.toRows)
private def box27133_1_gram12_run0 : Option (Grid 12) := box27133_1_gram12_run0Rows.map Grid.ofRows
private theorem box27133_1_gram12_run0_eq : (box27133_1_gram11_left.bind (run row27133Orientation.signs 2 0x90749072)) = box27133_1_gram12_run0 := by decide +kernel

private theorem box27133_1_gram12_run : box27133_1_gram11_left.bind (run row27133Orientation.signs 2 0x90749072) = box27133_1_gram12_run0 :=
  box27133_1_gram12_run0_eq

def box27133_1_gram12 : Tree 12 := .close 2 0x90749072
private theorem box27133_1_gram12_checked : box27133_1_gram12.checkToFrom row27133Orientation.signs (fun _ => false) box27133_1_gram11_left = true :=
  Tree.checkToFrom_close_eq box27133_1_gram12_run (by decide +kernel)

private def box27133_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_1_gram11_right.bind (run row27133Orientation.signs 11 0x40323241423121404230213032102198429792818270))).map Grid.toRows)
private def box27133_1_gram13_run0 : Option (Grid 12) := box27133_1_gram13_run0Rows.map Grid.ofRows
private theorem box27133_1_gram13_run0_eq : (box27133_1_gram11_right.bind (run row27133Orientation.signs 11 0x40323241423121404230213032102198429792818270)) = box27133_1_gram13_run0 := by decide +kernel

private theorem box27133_1_gram13_run : box27133_1_gram11_right.bind (run row27133Orientation.signs 11 0x40323241423121404230213032102198429792818270) = box27133_1_gram13_run0 :=
  box27133_1_gram13_run0_eq

def box27133_1_gram13 : Tree 12 := .close 11 0x40323241423121404230213032102198429792818270
private theorem box27133_1_gram13_checked : box27133_1_gram13.checkToFrom row27133Orientation.signs (fun _ => false) box27133_1_gram11_right = true :=
  Tree.checkToFrom_close_eq box27133_1_gram13_run (by decide +kernel)

def box27133_1_gram11 : Tree 12 := .split 1 0x7094 0 7 (162326069375309) box27133_1_gram12 box27133_1_gram13
private theorem box27133_1_gram11_checked : box27133_1_gram11.checkToFrom row27133Orientation.signs (fun _ => false) box27133_1_gram10_left = true :=
  Tree.checkToFrom_split_eq box27133_1_gram11_run box27133_1_gram11_left_eq box27133_1_gram11_right_eq box27133_1_gram12_checked box27133_1_gram13_checked

private def box27133_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_1_gram10_right.bind (run row27133Orientation.signs 10 0x8072824180418490427070a942a790a7a094a974))).map Grid.toRows)
private def box27133_1_gram14_run0 : Option (Grid 12) := box27133_1_gram14_run0Rows.map Grid.ofRows
private theorem box27133_1_gram14_run0_eq : (box27133_1_gram10_right.bind (run row27133Orientation.signs 10 0x8072824180418490427070a942a790a7a094a974)) = box27133_1_gram14_run0 := by decide +kernel

private theorem box27133_1_gram14_run : box27133_1_gram10_right.bind (run row27133Orientation.signs 10 0x8072824180418490427070a942a790a7a094a974) = box27133_1_gram14_run0 :=
  box27133_1_gram14_run0_eq

def box27133_1_gram14 : Tree 12 := .close 10 0x8072824180418490427070a942a790a7a094a974
private theorem box27133_1_gram14_checked : box27133_1_gram14.checkToFrom row27133Orientation.signs (fun _ => false) box27133_1_gram10_right = true :=
  Tree.checkToFrom_close_eq box27133_1_gram14_run (by decide +kernel)

def box27133_1_gram10 : Tree 12 := .split 5 0x90319384843080919072 4 7 (-62142239410325) box27133_1_gram11 box27133_1_gram14
private theorem box27133_1_gram10_checked : box27133_1_gram10.checkToFrom row27133Orientation.signs (fun _ => false) box27133_1_gram8_right = true :=
  Tree.checkToFrom_split_eq box27133_1_gram10_run box27133_1_gram10_left_eq box27133_1_gram10_right_eq box27133_1_gram11_checked box27133_1_gram14_checked

def box27133_1_gram8 : Tree 12 := .split 1 0xa974 0 7 (111192209133547) box27133_1_gram9 box27133_1_gram10
private theorem box27133_1_gram8_checked : box27133_1_gram8.checkToFrom row27133Orientation.signs (fun _ => false) box27133_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box27133_1_gram8_run box27133_1_gram8_left_eq box27133_1_gram8_right_eq box27133_1_gram9_checked box27133_1_gram10_checked

def box27133_1_gram0 : Tree 12 := .split 16 0x92819031423021303210938484932130321070a221303210a053a04390412130 4 7 (-109603744591010) box27133_1_gram1 box27133_1_gram8
private theorem box27133_1_gram0_checked : box27133_1_gram0.checkToFrom row27133Orientation.signs (fun _ => false) box27133_1_start = true :=
  Tree.checkToFrom_split_eq box27133_1_gram0_run box27133_1_gram0_left_eq box27133_1_gram0_right_eq box27133_1_gram1_checked box27133_1_gram8_checked

def box27133_1 : CoherenceTree 12 := .box box27133_1_gram0

theorem box27133_1_checked : box27133_1.withAngles row27133Pattern row27133Orientation.signs row27133Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27133Pattern) (s := row27133Orientation.signs) (cuts := row27133Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box27133_1_gram0)
    box27133_1_start_eq box27133_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
