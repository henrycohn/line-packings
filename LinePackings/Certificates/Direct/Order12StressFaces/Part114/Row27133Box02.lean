module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27133Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27133Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27133 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27133_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27133Pattern row27133Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box27133_2_start : Option (Grid 12) := box27133_2_startRows.map Grid.ofRows
private theorem box27133_2_start_eq : (some (angleStart row27133Pattern row27133Cuts (204526754952379, 204896190859312))) = box27133_2_start := by decide +kernel

private def box27133_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_2_start.bind (run row27133Orientation.signs 15 0x849392819031423021303210938470a221303210a053a043904121303210))).map Grid.toRows)
private def box27133_2_gram0_run0 : Option (Grid 12) := box27133_2_gram0_run0Rows.map Grid.ofRows
private theorem box27133_2_gram0_run0_eq : (box27133_2_start.bind (run row27133Orientation.signs 15 0x849392819031423021303210938470a221303210a053a043904121303210)) = box27133_2_gram0_run0 := by decide +kernel

private theorem box27133_2_gram0_run : box27133_2_start.bind (run row27133Orientation.signs 15 0x849392819031423021303210938470a221303210a053a043904121303210) = box27133_2_gram0_run0 :=
  box27133_2_gram0_run0_eq

private def box27133_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_2_gram0_run0 0 0 4 7 (-110324860391599) false).map Grid.toRows)
private def box27133_2_gram0_left : Option (Grid 12) := box27133_2_gram0_leftRows.map Grid.ofRows
private theorem box27133_2_gram0_left_eq : splitChild? row27133Orientation.signs box27133_2_gram0_run0 0 0 4 7 (-110324860391599) false = box27133_2_gram0_left := by decide +kernel

private def box27133_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_2_gram0_run0 0 0 4 7 (-110324860391599) true).map Grid.toRows)
private def box27133_2_gram0_right : Option (Grid 12) := box27133_2_gram0_rightRows.map Grid.ofRows
private theorem box27133_2_gram0_right_eq : splitChild? row27133Orientation.signs box27133_2_gram0_run0 0 0 4 7 (-110324860391599) true = box27133_2_gram0_right := by decide +kernel

private theorem box27133_2_gram1_run : box27133_2_gram0_left.bind (run row27133Orientation.signs 0 0x0) = box27133_2_gram0_left :=
  run_from_zero row27133Orientation.signs 0 box27133_2_gram0_left

private def box27133_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_2_gram0_left 0 0 0 7 (111077265083803) false).map Grid.toRows)
private def box27133_2_gram1_left : Option (Grid 12) := box27133_2_gram1_leftRows.map Grid.ofRows
private theorem box27133_2_gram1_left_eq : splitChild? row27133Orientation.signs box27133_2_gram0_left 0 0 0 7 (111077265083803) false = box27133_2_gram1_left := by decide +kernel

private def box27133_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_2_gram0_left 0 0 0 7 (111077265083803) true).map Grid.toRows)
private def box27133_2_gram1_right : Option (Grid 12) := box27133_2_gram1_rightRows.map Grid.ofRows
private theorem box27133_2_gram1_right_eq : splitChild? row27133Orientation.signs box27133_2_gram0_left 0 0 0 7 (111077265083803) true = box27133_2_gram1_right := by decide +kernel

private def box27133_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_2_gram1_left.bind (run row27133Orientation.signs 4 0x7094907270a4a072))).map Grid.toRows)
private def box27133_2_gram2_run0 : Option (Grid 12) := box27133_2_gram2_run0Rows.map Grid.ofRows
private theorem box27133_2_gram2_run0_eq : (box27133_2_gram1_left.bind (run row27133Orientation.signs 4 0x7094907270a4a072)) = box27133_2_gram2_run0 := by decide +kernel

private theorem box27133_2_gram2_run : box27133_2_gram1_left.bind (run row27133Orientation.signs 4 0x7094907270a4a072) = box27133_2_gram2_run0 :=
  box27133_2_gram2_run0_eq

def box27133_2_gram2 : Tree 12 := .close 4 0x7094907270a4a072
private theorem box27133_2_gram2_checked : box27133_2_gram2.checkToFrom row27133Orientation.signs (fun _ => false) box27133_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box27133_2_gram2_run (by decide +kernel)

private def box27133_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_2_gram1_right.bind (run row27133Orientation.signs 4 0x8091903193849072))).map Grid.toRows)
private def box27133_2_gram3_run0 : Option (Grid 12) := box27133_2_gram3_run0Rows.map Grid.ofRows
private theorem box27133_2_gram3_run0_eq : (box27133_2_gram1_right.bind (run row27133Orientation.signs 4 0x8091903193849072)) = box27133_2_gram3_run0 := by decide +kernel

private theorem box27133_2_gram3_run : box27133_2_gram1_right.bind (run row27133Orientation.signs 4 0x8091903193849072) = box27133_2_gram3_run0 :=
  box27133_2_gram3_run0_eq

private def box27133_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_2_gram3_run0 0 0 4 7 (-157610525625456) false).map Grid.toRows)
private def box27133_2_gram3_left : Option (Grid 12) := box27133_2_gram3_leftRows.map Grid.ofRows
private theorem box27133_2_gram3_left_eq : splitChild? row27133Orientation.signs box27133_2_gram3_run0 0 0 4 7 (-157610525625456) false = box27133_2_gram3_left := by decide +kernel

private def box27133_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_2_gram3_run0 0 0 4 7 (-157610525625456) true).map Grid.toRows)
private def box27133_2_gram3_right : Option (Grid 12) := box27133_2_gram3_rightRows.map Grid.ofRows
private theorem box27133_2_gram3_right_eq : splitChild? row27133Orientation.signs box27133_2_gram3_run0 0 0 4 7 (-157610525625456) true = box27133_2_gram3_right := by decide +kernel

private def box27133_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_2_gram3_left.bind (run row27133Orientation.signs 15 0x432121404230213032104297219771a4718492a0a1988497a894a094a974))).map Grid.toRows)
private def box27133_2_gram4_run0 : Option (Grid 12) := box27133_2_gram4_run0Rows.map Grid.ofRows
private theorem box27133_2_gram4_run0_eq : (box27133_2_gram3_left.bind (run row27133Orientation.signs 15 0x432121404230213032104297219771a4718492a0a1988497a894a094a974)) = box27133_2_gram4_run0 := by decide +kernel

private theorem box27133_2_gram4_run : box27133_2_gram3_left.bind (run row27133Orientation.signs 15 0x432121404230213032104297219771a4718492a0a1988497a894a094a974) = box27133_2_gram4_run0 :=
  box27133_2_gram4_run0_eq

def box27133_2_gram4 : Tree 12 := .close 15 0x432121404230213032104297219771a4718492a0a1988497a894a094a974
private theorem box27133_2_gram4_checked : box27133_2_gram4.checkToFrom row27133Orientation.signs (fun _ => false) box27133_2_gram3_left = true :=
  Tree.checkToFrom_close_eq box27133_2_gram4_run (by decide +kernel)

private theorem box27133_2_gram5_run : box27133_2_gram3_right.bind (run row27133Orientation.signs 0 0x0) = box27133_2_gram3_right :=
  run_from_zero row27133Orientation.signs 0 box27133_2_gram3_right

private def box27133_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_2_gram3_right 0 0 0 7 (157986727971557) false).map Grid.toRows)
private def box27133_2_gram5_left : Option (Grid 12) := box27133_2_gram5_leftRows.map Grid.ofRows
private theorem box27133_2_gram5_left_eq : splitChild? row27133Orientation.signs box27133_2_gram3_right 0 0 0 7 (157986727971557) false = box27133_2_gram5_left := by decide +kernel

private def box27133_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_2_gram3_right 0 0 0 7 (157986727971557) true).map Grid.toRows)
private def box27133_2_gram5_right : Option (Grid 12) := box27133_2_gram5_rightRows.map Grid.ofRows
private theorem box27133_2_gram5_right_eq : splitChild? row27133Orientation.signs box27133_2_gram3_right 0 0 0 7 (157986727971557) true = box27133_2_gram5_right := by decide +kernel

private def box27133_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_2_gram5_left.bind (run row27133Orientation.signs 2 0x70949072))).map Grid.toRows)
private def box27133_2_gram6_run0 : Option (Grid 12) := box27133_2_gram6_run0Rows.map Grid.ofRows
private theorem box27133_2_gram6_run0_eq : (box27133_2_gram5_left.bind (run row27133Orientation.signs 2 0x70949072)) = box27133_2_gram6_run0 := by decide +kernel

private theorem box27133_2_gram6_run : box27133_2_gram5_left.bind (run row27133Orientation.signs 2 0x70949072) = box27133_2_gram6_run0 :=
  box27133_2_gram6_run0_eq

def box27133_2_gram6 : Tree 12 := .close 2 0x70949072
private theorem box27133_2_gram6_checked : box27133_2_gram6.checkToFrom row27133Orientation.signs (fun _ => false) box27133_2_gram5_left = true :=
  Tree.checkToFrom_close_eq box27133_2_gram6_run (by decide +kernel)

private def box27133_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_2_gram5_right.bind (run row27133Orientation.signs 9 0x809484939843804384909310907292818270))).map Grid.toRows)
private def box27133_2_gram7_run0 : Option (Grid 12) := box27133_2_gram7_run0Rows.map Grid.ofRows
private theorem box27133_2_gram7_run0_eq : (box27133_2_gram5_right.bind (run row27133Orientation.signs 9 0x809484939843804384909310907292818270)) = box27133_2_gram7_run0 := by decide +kernel

private theorem box27133_2_gram7_run : box27133_2_gram5_right.bind (run row27133Orientation.signs 9 0x809484939843804384909310907292818270) = box27133_2_gram7_run0 :=
  box27133_2_gram7_run0_eq

def box27133_2_gram7 : Tree 12 := .close 9 0x809484939843804384909310907292818270
private theorem box27133_2_gram7_checked : box27133_2_gram7.checkToFrom row27133Orientation.signs (fun _ => false) box27133_2_gram5_right = true :=
  Tree.checkToFrom_close_eq box27133_2_gram7_run (by decide +kernel)

def box27133_2_gram5 : Tree 12 := .split 0 0x0 0 7 (157986727971557) box27133_2_gram6 box27133_2_gram7
private theorem box27133_2_gram5_checked : box27133_2_gram5.checkToFrom row27133Orientation.signs (fun _ => false) box27133_2_gram3_right = true :=
  Tree.checkToFrom_split_eq box27133_2_gram5_run box27133_2_gram5_left_eq box27133_2_gram5_right_eq box27133_2_gram6_checked box27133_2_gram7_checked

def box27133_2_gram3 : Tree 12 := .split 4 0x8091903193849072 4 7 (-157610525625456) box27133_2_gram4 box27133_2_gram5
private theorem box27133_2_gram3_checked : box27133_2_gram3.checkToFrom row27133Orientation.signs (fun _ => false) box27133_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box27133_2_gram3_run box27133_2_gram3_left_eq box27133_2_gram3_right_eq box27133_2_gram4_checked box27133_2_gram5_checked

def box27133_2_gram1 : Tree 12 := .split 0 0x0 0 7 (111077265083803) box27133_2_gram2 box27133_2_gram3
private theorem box27133_2_gram1_checked : box27133_2_gram1.checkToFrom row27133Orientation.signs (fun _ => false) box27133_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box27133_2_gram1_run box27133_2_gram1_left_eq box27133_2_gram1_right_eq box27133_2_gram2_checked box27133_2_gram3_checked

private def box27133_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_2_gram0_right.bind (run row27133Orientation.signs 1 0xa974))).map Grid.toRows)
private def box27133_2_gram8_run0 : Option (Grid 12) := box27133_2_gram8_run0Rows.map Grid.ofRows
private theorem box27133_2_gram8_run0_eq : (box27133_2_gram0_right.bind (run row27133Orientation.signs 1 0xa974)) = box27133_2_gram8_run0 := by decide +kernel

private theorem box27133_2_gram8_run : box27133_2_gram0_right.bind (run row27133Orientation.signs 1 0xa974) = box27133_2_gram8_run0 :=
  box27133_2_gram8_run0_eq

private def box27133_2_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_2_gram8_run0 0 0 0 7 (111077265083803) false).map Grid.toRows)
private def box27133_2_gram8_left : Option (Grid 12) := box27133_2_gram8_leftRows.map Grid.ofRows
private theorem box27133_2_gram8_left_eq : splitChild? row27133Orientation.signs box27133_2_gram8_run0 0 0 0 7 (111077265083803) false = box27133_2_gram8_left := by decide +kernel

private def box27133_2_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_2_gram8_run0 0 0 0 7 (111077265083803) true).map Grid.toRows)
private def box27133_2_gram8_right : Option (Grid 12) := box27133_2_gram8_rightRows.map Grid.ofRows
private theorem box27133_2_gram8_right_eq : splitChild? row27133Orientation.signs box27133_2_gram8_run0 0 0 0 7 (111077265083803) true = box27133_2_gram8_right := by decide +kernel

private def box27133_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_2_gram8_left.bind (run row27133Orientation.signs 7 0xa940a92090a7a097a094a0729072))).map Grid.toRows)
private def box27133_2_gram9_run0 : Option (Grid 12) := box27133_2_gram9_run0Rows.map Grid.ofRows
private theorem box27133_2_gram9_run0_eq : (box27133_2_gram8_left.bind (run row27133Orientation.signs 7 0xa940a92090a7a097a094a0729072)) = box27133_2_gram9_run0 := by decide +kernel

private theorem box27133_2_gram9_run : box27133_2_gram8_left.bind (run row27133Orientation.signs 7 0xa940a92090a7a097a094a0729072) = box27133_2_gram9_run0 :=
  box27133_2_gram9_run0_eq

def box27133_2_gram9 : Tree 12 := .close 7 0xa940a92090a7a097a094a0729072
private theorem box27133_2_gram9_checked : box27133_2_gram9.checkToFrom row27133Orientation.signs (fun _ => false) box27133_2_gram8_left = true :=
  Tree.checkToFrom_close_eq box27133_2_gram9_run (by decide +kernel)

private def box27133_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_2_gram8_right.bind (run row27133Orientation.signs 5 0x90319384843080919072))).map Grid.toRows)
private def box27133_2_gram10_run0 : Option (Grid 12) := box27133_2_gram10_run0Rows.map Grid.ofRows
private theorem box27133_2_gram10_run0_eq : (box27133_2_gram8_right.bind (run row27133Orientation.signs 5 0x90319384843080919072)) = box27133_2_gram10_run0 := by decide +kernel

private theorem box27133_2_gram10_run : box27133_2_gram8_right.bind (run row27133Orientation.signs 5 0x90319384843080919072) = box27133_2_gram10_run0 :=
  box27133_2_gram10_run0_eq

private def box27133_2_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_2_gram10_run0 0 0 4 7 (-63039195157743) false).map Grid.toRows)
private def box27133_2_gram10_left : Option (Grid 12) := box27133_2_gram10_leftRows.map Grid.ofRows
private theorem box27133_2_gram10_left_eq : splitChild? row27133Orientation.signs box27133_2_gram10_run0 0 0 4 7 (-63039195157743) false = box27133_2_gram10_left := by decide +kernel

private def box27133_2_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_2_gram10_run0 0 0 4 7 (-63039195157743) true).map Grid.toRows)
private def box27133_2_gram10_right : Option (Grid 12) := box27133_2_gram10_rightRows.map Grid.ofRows
private theorem box27133_2_gram10_right_eq : splitChild? row27133Orientation.signs box27133_2_gram10_run0 0 0 4 7 (-63039195157743) true = box27133_2_gram10_right := by decide +kernel

private theorem box27133_2_gram11_run : box27133_2_gram10_left.bind (run row27133Orientation.signs 0 0x0) = box27133_2_gram10_left :=
  run_from_zero row27133Orientation.signs 0 box27133_2_gram10_left

private def box27133_2_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_2_gram10_left 0 0 0 7 (157986727971557) false).map Grid.toRows)
private def box27133_2_gram11_left : Option (Grid 12) := box27133_2_gram11_leftRows.map Grid.ofRows
private theorem box27133_2_gram11_left_eq : splitChild? row27133Orientation.signs box27133_2_gram10_left 0 0 0 7 (157986727971557) false = box27133_2_gram11_left := by decide +kernel

private def box27133_2_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_2_gram10_left 0 0 0 7 (157986727971557) true).map Grid.toRows)
private def box27133_2_gram11_right : Option (Grid 12) := box27133_2_gram11_rightRows.map Grid.ofRows
private theorem box27133_2_gram11_right_eq : splitChild? row27133Orientation.signs box27133_2_gram10_left 0 0 0 7 (157986727971557) true = box27133_2_gram11_right := by decide +kernel

private def box27133_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_2_gram11_left.bind (run row27133Orientation.signs 2 0x90749072))).map Grid.toRows)
private def box27133_2_gram12_run0 : Option (Grid 12) := box27133_2_gram12_run0Rows.map Grid.ofRows
private theorem box27133_2_gram12_run0_eq : (box27133_2_gram11_left.bind (run row27133Orientation.signs 2 0x90749072)) = box27133_2_gram12_run0 := by decide +kernel

private theorem box27133_2_gram12_run : box27133_2_gram11_left.bind (run row27133Orientation.signs 2 0x90749072) = box27133_2_gram12_run0 :=
  box27133_2_gram12_run0_eq

def box27133_2_gram12 : Tree 12 := .close 2 0x90749072
private theorem box27133_2_gram12_checked : box27133_2_gram12.checkToFrom row27133Orientation.signs (fun _ => false) box27133_2_gram11_left = true :=
  Tree.checkToFrom_close_eq box27133_2_gram12_run (by decide +kernel)

private def box27133_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_2_gram11_right.bind (run row27133Orientation.signs 8 0x80949843804384909310907292818270))).map Grid.toRows)
private def box27133_2_gram13_run0 : Option (Grid 12) := box27133_2_gram13_run0Rows.map Grid.ofRows
private theorem box27133_2_gram13_run0_eq : (box27133_2_gram11_right.bind (run row27133Orientation.signs 8 0x80949843804384909310907292818270)) = box27133_2_gram13_run0 := by decide +kernel

private theorem box27133_2_gram13_run : box27133_2_gram11_right.bind (run row27133Orientation.signs 8 0x80949843804384909310907292818270) = box27133_2_gram13_run0 :=
  box27133_2_gram13_run0_eq

def box27133_2_gram13 : Tree 12 := .close 8 0x80949843804384909310907292818270
private theorem box27133_2_gram13_checked : box27133_2_gram13.checkToFrom row27133Orientation.signs (fun _ => false) box27133_2_gram11_right = true :=
  Tree.checkToFrom_close_eq box27133_2_gram13_run (by decide +kernel)

def box27133_2_gram11 : Tree 12 := .split 0 0x0 0 7 (157986727971557) box27133_2_gram12 box27133_2_gram13
private theorem box27133_2_gram11_checked : box27133_2_gram11.checkToFrom row27133Orientation.signs (fun _ => false) box27133_2_gram10_left = true :=
  Tree.checkToFrom_split_eq box27133_2_gram11_run box27133_2_gram11_left_eq box27133_2_gram11_right_eq box27133_2_gram12_checked box27133_2_gram13_checked

private def box27133_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_2_gram10_right.bind (run row27133Orientation.signs 11 0x8043807282418490427074a970a942a790a7a094a974))).map Grid.toRows)
private def box27133_2_gram14_run0 : Option (Grid 12) := box27133_2_gram14_run0Rows.map Grid.ofRows
private theorem box27133_2_gram14_run0_eq : (box27133_2_gram10_right.bind (run row27133Orientation.signs 11 0x8043807282418490427074a970a942a790a7a094a974)) = box27133_2_gram14_run0 := by decide +kernel

private theorem box27133_2_gram14_run : box27133_2_gram10_right.bind (run row27133Orientation.signs 11 0x8043807282418490427074a970a942a790a7a094a974) = box27133_2_gram14_run0 :=
  box27133_2_gram14_run0_eq

def box27133_2_gram14 : Tree 12 := .close 11 0x8043807282418490427074a970a942a790a7a094a974
private theorem box27133_2_gram14_checked : box27133_2_gram14.checkToFrom row27133Orientation.signs (fun _ => false) box27133_2_gram10_right = true :=
  Tree.checkToFrom_close_eq box27133_2_gram14_run (by decide +kernel)

def box27133_2_gram10 : Tree 12 := .split 5 0x90319384843080919072 4 7 (-63039195157743) box27133_2_gram11 box27133_2_gram14
private theorem box27133_2_gram10_checked : box27133_2_gram10.checkToFrom row27133Orientation.signs (fun _ => false) box27133_2_gram8_right = true :=
  Tree.checkToFrom_split_eq box27133_2_gram10_run box27133_2_gram10_left_eq box27133_2_gram10_right_eq box27133_2_gram11_checked box27133_2_gram14_checked

def box27133_2_gram8 : Tree 12 := .split 1 0xa974 0 7 (111077265083803) box27133_2_gram9 box27133_2_gram10
private theorem box27133_2_gram8_checked : box27133_2_gram8.checkToFrom row27133Orientation.signs (fun _ => false) box27133_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box27133_2_gram8_run box27133_2_gram8_left_eq box27133_2_gram8_right_eq box27133_2_gram9_checked box27133_2_gram10_checked

def box27133_2_gram0 : Tree 12 := .split 15 0x849392819031423021303210938470a221303210a053a043904121303210 4 7 (-110324860391599) box27133_2_gram1 box27133_2_gram8
private theorem box27133_2_gram0_checked : box27133_2_gram0.checkToFrom row27133Orientation.signs (fun _ => false) box27133_2_start = true :=
  Tree.checkToFrom_split_eq box27133_2_gram0_run box27133_2_gram0_left_eq box27133_2_gram0_right_eq box27133_2_gram1_checked box27133_2_gram8_checked

def box27133_2 : CoherenceTree 12 := .box box27133_2_gram0

theorem box27133_2_checked : box27133_2.withAngles row27133Pattern row27133Orientation.signs row27133Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27133Pattern) (s := row27133Orientation.signs) (cuts := row27133Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box27133_2_gram0)
    box27133_2_start_eq box27133_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
