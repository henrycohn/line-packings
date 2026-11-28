module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part48.Row14882Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part48.Row14882Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 14882 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box14882_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row14882Pattern row14882Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box14882_13_start : Option (Grid 12) := box14882_13_startRows.map Grid.ofRows
private theorem box14882_13_start_eq : (some (angleStart row14882Pattern row14882Cuts (208590549928640, 208959985835573))) = box14882_13_start := by decide +kernel

private def box14882_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_13_start.bind (run row14882Orientation.signs 3 0x92865183b973))).map Grid.toRows)
private def box14882_13_gram0_run0 : Option (Grid 12) := box14882_13_gram0_run0Rows.map Grid.ofRows
private theorem box14882_13_gram0_run0_eq : (box14882_13_start.bind (run row14882Orientation.signs 3 0x92865183b973)) = box14882_13_gram0_run0 := by decide +kernel

private theorem box14882_13_gram0_run : box14882_13_start.bind (run row14882Orientation.signs 3 0x92865183b973) = box14882_13_gram0_run0 :=
  box14882_13_gram0_run0_eq

private def box14882_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_13_gram0_run0 0 0 2 7 (115210183657349) false).map Grid.toRows)
private def box14882_13_gram0_left : Option (Grid 12) := box14882_13_gram0_leftRows.map Grid.ofRows
private theorem box14882_13_gram0_left_eq : splitChild? row14882Orientation.signs box14882_13_gram0_run0 0 0 2 7 (115210183657349) false = box14882_13_gram0_left := by decide +kernel

private def box14882_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_13_gram0_run0 0 0 2 7 (115210183657349) true).map Grid.toRows)
private def box14882_13_gram0_right : Option (Grid 12) := box14882_13_gram0_rightRows.map Grid.ofRows
private theorem box14882_13_gram0_right_eq : splitChild? row14882Orientation.signs box14882_13_gram0_run0 0 0 2 7 (115210183657349) true = box14882_13_gram0_right := by decide +kernel

private theorem box14882_13_gram1_run : box14882_13_gram0_left.bind (run row14882Orientation.signs 0 0x0) = box14882_13_gram0_left :=
  run_from_zero row14882Orientation.signs 0 box14882_13_gram0_left

private def box14882_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_13_gram0_left 0 0 2 3 (91611540871397) false).map Grid.toRows)
private def box14882_13_gram1_left : Option (Grid 12) := box14882_13_gram1_leftRows.map Grid.ofRows
private theorem box14882_13_gram1_left_eq : splitChild? row14882Orientation.signs box14882_13_gram0_left 0 0 2 3 (91611540871397) false = box14882_13_gram1_left := by decide +kernel

private def box14882_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_13_gram0_left 0 0 2 3 (91611540871397) true).map Grid.toRows)
private def box14882_13_gram1_right : Option (Grid 12) := box14882_13_gram1_rightRows.map Grid.ofRows
private theorem box14882_13_gram1_right_eq : splitChild? row14882Orientation.signs box14882_13_gram0_left 0 0 2 3 (91611540871397) true = box14882_13_gram1_right := by decide +kernel

private def box14882_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_13_gram1_left.bind (run row14882Orientation.signs 2 0x61202130))).map Grid.toRows)
private def box14882_13_gram2_run0 : Option (Grid 12) := box14882_13_gram2_run0Rows.map Grid.ofRows
private theorem box14882_13_gram2_run0_eq : (box14882_13_gram1_left.bind (run row14882Orientation.signs 2 0x61202130)) = box14882_13_gram2_run0 := by decide +kernel

private theorem box14882_13_gram2_run : box14882_13_gram1_left.bind (run row14882Orientation.signs 2 0x61202130) = box14882_13_gram2_run0 :=
  box14882_13_gram2_run0_eq

private def box14882_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_13_gram2_run0 0 0 2 7 (71446237879838) false).map Grid.toRows)
private def box14882_13_gram2_left : Option (Grid 12) := box14882_13_gram2_leftRows.map Grid.ofRows
private theorem box14882_13_gram2_left_eq : splitChild? row14882Orientation.signs box14882_13_gram2_run0 0 0 2 7 (71446237879838) false = box14882_13_gram2_left := by decide +kernel

private def box14882_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_13_gram2_run0 0 0 2 7 (71446237879838) true).map Grid.toRows)
private def box14882_13_gram2_right : Option (Grid 12) := box14882_13_gram2_rightRows.map Grid.ofRows
private theorem box14882_13_gram2_right_eq : splitChild? row14882Orientation.signs box14882_13_gram2_run0 0 0 2 7 (71446237879838) true = box14882_13_gram2_right := by decide +kernel

private def box14882_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_13_gram2_left.bind (run row14882Orientation.signs 1 0x6582))).map Grid.toRows)
private def box14882_13_gram3_run0 : Option (Grid 12) := box14882_13_gram3_run0Rows.map Grid.ofRows
private theorem box14882_13_gram3_run0_eq : (box14882_13_gram2_left.bind (run row14882Orientation.signs 1 0x6582)) = box14882_13_gram3_run0 := by decide +kernel

private theorem box14882_13_gram3_run : box14882_13_gram2_left.bind (run row14882Orientation.signs 1 0x6582) = box14882_13_gram3_run0 :=
  box14882_13_gram3_run0_eq

private def box14882_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_13_gram3_run0 0 0 2 3 (59646916486862) false).map Grid.toRows)
private def box14882_13_gram3_left : Option (Grid 12) := box14882_13_gram3_leftRows.map Grid.ofRows
private theorem box14882_13_gram3_left_eq : splitChild? row14882Orientation.signs box14882_13_gram3_run0 0 0 2 3 (59646916486862) false = box14882_13_gram3_left := by decide +kernel

private def box14882_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_13_gram3_run0 0 0 2 3 (59646916486862) true).map Grid.toRows)
private def box14882_13_gram3_right : Option (Grid 12) := box14882_13_gram3_rightRows.map Grid.ofRows
private theorem box14882_13_gram3_right_eq : splitChild? row14882Orientation.signs box14882_13_gram3_run0 0 0 2 3 (59646916486862) true = box14882_13_gram3_right := by decide +kernel

private theorem box14882_13_gram4_run : box14882_13_gram3_left.bind (run row14882Orientation.signs 0 0x0) = box14882_13_gram3_left :=
  run_from_zero row14882Orientation.signs 0 box14882_13_gram3_left

private def box14882_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_13_gram3_left 0 0 2 7 (49564264991083) false).map Grid.toRows)
private def box14882_13_gram4_left : Option (Grid 12) := box14882_13_gram4_leftRows.map Grid.ofRows
private theorem box14882_13_gram4_left_eq : splitChild? row14882Orientation.signs box14882_13_gram3_left 0 0 2 7 (49564264991083) false = box14882_13_gram4_left := by decide +kernel

private def box14882_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_13_gram3_left 0 0 2 7 (49564264991083) true).map Grid.toRows)
private def box14882_13_gram4_right : Option (Grid 12) := box14882_13_gram4_rightRows.map Grid.ofRows
private theorem box14882_13_gram4_right_eq : splitChild? row14882Orientation.signs box14882_13_gram3_left 0 0 2 7 (49564264991083) true = box14882_13_gram4_right := by decide +kernel

private def box14882_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_13_gram4_left.bind (run row14882Orientation.signs 8 0x21878265658282656582865282658273))).map Grid.toRows)
private def box14882_13_gram5_run0 : Option (Grid 12) := box14882_13_gram5_run0Rows.map Grid.ofRows
private theorem box14882_13_gram5_run0_eq : (box14882_13_gram4_left.bind (run row14882Orientation.signs 8 0x21878265658282656582865282658273)) = box14882_13_gram5_run0 := by decide +kernel

private theorem box14882_13_gram5_run : box14882_13_gram4_left.bind (run row14882Orientation.signs 8 0x21878265658282656582865282658273) = box14882_13_gram5_run0 :=
  box14882_13_gram5_run0_eq

private def box14882_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_13_gram5_run0 0 0 2 3 (44555773275806) false).map Grid.toRows)
private def box14882_13_gram5_left : Option (Grid 12) := box14882_13_gram5_leftRows.map Grid.ofRows
private theorem box14882_13_gram5_left_eq : splitChild? row14882Orientation.signs box14882_13_gram5_run0 0 0 2 3 (44555773275806) false = box14882_13_gram5_left := by decide +kernel

private def box14882_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_13_gram5_run0 0 0 2 3 (44555773275806) true).map Grid.toRows)
private def box14882_13_gram5_right : Option (Grid 12) := box14882_13_gram5_rightRows.map Grid.ofRows
private theorem box14882_13_gram5_right_eq : splitChild? row14882Orientation.signs box14882_13_gram5_run0 0 0 2 3 (44555773275806) true = box14882_13_gram5_right := by decide +kernel

private def box14882_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_13_gram5_left.bind (run row14882Orientation.signs 22 0xb1a4ba92b972b172a1626152713251322130729832989287a28682659283728392738273b253658253826172))).map Grid.toRows)
private def box14882_13_gram6_run0 : Option (Grid 12) := box14882_13_gram6_run0Rows.map Grid.ofRows
private theorem box14882_13_gram6_run0_eq : (box14882_13_gram5_left.bind (run row14882Orientation.signs 22 0xb1a4ba92b972b172a1626152713251322130729832989287a28682659283728392738273b253658253826172)) = box14882_13_gram6_run0 := by decide +kernel

private theorem box14882_13_gram6_run : box14882_13_gram5_left.bind (run row14882Orientation.signs 22 0xb1a4ba92b972b172a1626152713251322130729832989287a28682659283728392738273b253658253826172) = box14882_13_gram6_run0 :=
  box14882_13_gram6_run0_eq

def box14882_13_gram6 : Tree 12 := .close 22 0xb1a4ba92b972b172a1626152713251322130729832989287a28682659283728392738273b253658253826172
private theorem box14882_13_gram6_checked : box14882_13_gram6.checkToFrom row14882Orientation.signs (fun _ => false) box14882_13_gram5_left = true :=
  Tree.checkToFrom_close_eq box14882_13_gram6_run (by decide +kernel)

private def box14882_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_13_gram5_right.bind (run row14882Orientation.signs 1 0x3120))).map Grid.toRows)
private def box14882_13_gram7_run0 : Option (Grid 12) := box14882_13_gram7_run0Rows.map Grid.ofRows
private theorem box14882_13_gram7_run0_eq : (box14882_13_gram5_right.bind (run row14882Orientation.signs 1 0x3120)) = box14882_13_gram7_run0 := by decide +kernel

private theorem box14882_13_gram7_run : box14882_13_gram5_right.bind (run row14882Orientation.signs 1 0x3120) = box14882_13_gram7_run0 :=
  box14882_13_gram7_run0_eq

def box14882_13_gram7 : Tree 12 := .close 1 0x3120
private theorem box14882_13_gram7_checked : box14882_13_gram7.checkToFrom row14882Orientation.signs (fun _ => false) box14882_13_gram5_right = true :=
  Tree.checkToFrom_close_eq box14882_13_gram7_run (by decide +kernel)

def box14882_13_gram5 : Tree 12 := .split 8 0x21878265658282656582865282658273 2 3 (44555773275806) box14882_13_gram6 box14882_13_gram7
private theorem box14882_13_gram5_checked : box14882_13_gram5.checkToFrom row14882Orientation.signs (fun _ => false) box14882_13_gram4_left = true :=
  Tree.checkToFrom_split_eq box14882_13_gram5_run box14882_13_gram5_left_eq box14882_13_gram5_right_eq box14882_13_gram6_checked box14882_13_gram7_checked

private def box14882_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_13_gram4_right.bind (run row14882Orientation.signs 8 0x6180b897b972b8729273827360727032))).map Grid.toRows)
private def box14882_13_gram8_run0 : Option (Grid 12) := box14882_13_gram8_run0Rows.map Grid.ofRows
private theorem box14882_13_gram8_run0_eq : (box14882_13_gram4_right.bind (run row14882Orientation.signs 8 0x6180b897b972b8729273827360727032)) = box14882_13_gram8_run0 := by decide +kernel

private theorem box14882_13_gram8_run : box14882_13_gram4_right.bind (run row14882Orientation.signs 8 0x6180b897b972b8729273827360727032) = box14882_13_gram8_run0 :=
  box14882_13_gram8_run0_eq

private def box14882_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_13_gram8_run0 0 0 2 3 (43664604294595) false).map Grid.toRows)
private def box14882_13_gram8_left : Option (Grid 12) := box14882_13_gram8_leftRows.map Grid.ofRows
private theorem box14882_13_gram8_left_eq : splitChild? row14882Orientation.signs box14882_13_gram8_run0 0 0 2 3 (43664604294595) false = box14882_13_gram8_left := by decide +kernel

private def box14882_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_13_gram8_run0 0 0 2 3 (43664604294595) true).map Grid.toRows)
private def box14882_13_gram8_right : Option (Grid 12) := box14882_13_gram8_rightRows.map Grid.ofRows
private theorem box14882_13_gram8_right_eq : splitChild? row14882Orientation.signs box14882_13_gram8_run0 0 0 2 3 (43664604294595) true = box14882_13_gram8_right := by decide +kernel

private def box14882_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_13_gram8_left.bind (run row14882Orientation.signs 20 0xb8975382b972b28582656532b897b972b285b897b972b285b897b9728652a2869273827363722130))).map Grid.toRows)
private def box14882_13_gram9_run0 : Option (Grid 12) := box14882_13_gram9_run0Rows.map Grid.ofRows
private theorem box14882_13_gram9_run0_eq : (box14882_13_gram8_left.bind (run row14882Orientation.signs 20 0xb8975382b972b28582656532b897b972b285b897b972b285b897b9728652a2869273827363722130)) = box14882_13_gram9_run0 := by decide +kernel

private theorem box14882_13_gram9_run : box14882_13_gram8_left.bind (run row14882Orientation.signs 20 0xb8975382b972b28582656532b897b972b285b897b972b285b897b9728652a2869273827363722130) = box14882_13_gram9_run0 :=
  box14882_13_gram9_run0_eq

private def box14882_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_13_gram9_run0 0 0 2 7 (60505251435460) false).map Grid.toRows)
private def box14882_13_gram9_left : Option (Grid 12) := box14882_13_gram9_leftRows.map Grid.ofRows
private theorem box14882_13_gram9_left_eq : splitChild? row14882Orientation.signs box14882_13_gram9_run0 0 0 2 7 (60505251435460) false = box14882_13_gram9_left := by decide +kernel

private def box14882_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_13_gram9_run0 0 0 2 7 (60505251435460) true).map Grid.toRows)
private def box14882_13_gram9_right : Option (Grid 12) := box14882_13_gram9_rightRows.map Grid.ofRows
private theorem box14882_13_gram9_right_eq : splitChild? row14882Orientation.signs box14882_13_gram9_run0 0 0 2 7 (60505251435460) true = box14882_13_gram9_right := by decide +kernel

private def box14882_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_13_gram9_left.bind (run row14882Orientation.signs 15 0x81a6a896a1b4ba92b97296728652b1326180b3879287b28592738273b872))).map Grid.toRows)
private def box14882_13_gram10_run0 : Option (Grid 12) := box14882_13_gram10_run0Rows.map Grid.ofRows
private theorem box14882_13_gram10_run0_eq : (box14882_13_gram9_left.bind (run row14882Orientation.signs 15 0x81a6a896a1b4ba92b97296728652b1326180b3879287b28592738273b872)) = box14882_13_gram10_run0 := by decide +kernel

private theorem box14882_13_gram10_run : box14882_13_gram9_left.bind (run row14882Orientation.signs 15 0x81a6a896a1b4ba92b97296728652b1326180b3879287b28592738273b872) = box14882_13_gram10_run0 :=
  box14882_13_gram10_run0_eq

def box14882_13_gram10 : Tree 12 := .close 15 0x81a6a896a1b4ba92b97296728652b1326180b3879287b28592738273b872
private theorem box14882_13_gram10_checked : box14882_13_gram10.checkToFrom row14882Orientation.signs (fun _ => false) box14882_13_gram9_left = true :=
  Tree.checkToFrom_close_eq box14882_13_gram10_run (by decide +kernel)

private def box14882_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_13_gram9_right.bind (run row14882Orientation.signs 32 0x21b771a621a6a27661a5b285a1b4b1a4ba92a792a5929582b972a172a762a5626532b132a281a861a180b897a896a296958653865186a086b2858265a1b4ba92b9729672b372a0626532b1326132b897a896a2965386b2859683967392738073b972b37263726172653271327032))).map Grid.toRows)
private def box14882_13_gram11_run0 : Option (Grid 12) := box14882_13_gram11_run0Rows.map Grid.ofRows
private theorem box14882_13_gram11_run0_eq : (box14882_13_gram9_right.bind (run row14882Orientation.signs 32 0x21b771a621a6a27661a5b285a1b4b1a4ba92a792a5929582b972a172a762a5626532b132a281a861a180b897a896a296958653865186a086b2858265a1b4ba92b9729672b372a0626532b1326132b897a896a2965386b2859683967392738073b972b37263726172653271327032)) = box14882_13_gram11_run0 := by decide +kernel

private def box14882_13_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_13_gram11_run0.bind (run row14882Orientation.signs 23 0x21b771a621a6a27661a5b285a1b4b1a4ba92a792a5929582b972a172a762a5626532b132a281a861a180b897a896))).map Grid.toRows)
private def box14882_13_gram11_run32 : Option (Grid 12) := box14882_13_gram11_run32Rows.map Grid.ofRows
private theorem box14882_13_gram11_run32_eq : (box14882_13_gram11_run0.bind (run row14882Orientation.signs 23 0x21b771a621a6a27661a5b285a1b4b1a4ba92a792a5929582b972a172a762a5626532b132a281a861a180b897a896)) = box14882_13_gram11_run32 := by decide +kernel

private theorem box14882_13_gram11_run : box14882_13_gram9_right.bind (run row14882Orientation.signs 55 0x21b771a621a6a27661a5b285a1b4b1a4ba92a792a5929582b972a172a762a5626532b132a281a861a180b897a896a296958653865186a086b2858265a1b4ba92b9729672b372a0626532b1326132b897a896a2965386b2859683967392738073b972b37263726172653271327032) = box14882_13_gram11_run32 :=
  run_from_eq row14882Orientation.signs 32 23 0x21b771a621a6a27661a5b285a1b4b1a4ba92a792a5929582b972a172a762a5626532b132a281a861a180b897a896a296958653865186a086b2858265a1b4ba92b9729672b372a0626532b1326132b897a896a2965386b2859683967392738073b972b37263726172653271327032 box14882_13_gram11_run0_eq (box14882_13_gram11_run32_eq)

def box14882_13_gram11 : Tree 12 := .close 55 0x21b771a621a6a27661a5b285a1b4b1a4ba92a792a5929582b972a172a762a5626532b132a281a861a180b897a896a296958653865186a086b2858265a1b4ba92b9729672b372a0626532b1326132b897a896a2965386b2859683967392738073b972b37263726172653271327032
private theorem box14882_13_gram11_checked : box14882_13_gram11.checkToFrom row14882Orientation.signs (fun _ => false) box14882_13_gram9_right = true :=
  Tree.checkToFrom_close_eq box14882_13_gram11_run (by decide +kernel)

def box14882_13_gram9 : Tree 12 := .split 20 0xb8975382b972b28582656532b897b972b285b897b972b285b897b9728652a2869273827363722130 2 7 (60505251435460) box14882_13_gram10 box14882_13_gram11
private theorem box14882_13_gram9_checked : box14882_13_gram9.checkToFrom row14882Orientation.signs (fun _ => false) box14882_13_gram8_left = true :=
  Tree.checkToFrom_split_eq box14882_13_gram9_run box14882_13_gram9_left_eq box14882_13_gram9_right_eq box14882_13_gram10_checked box14882_13_gram11_checked

private def box14882_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_13_gram8_right.bind (run row14882Orientation.signs 32 0x71a2a792a762a261a23161a9a296a1b49273ba92b97296726172a362a1629271618072309130b187a286b28592738273217390738073637261727132703272302130))).map Grid.toRows)
private def box14882_13_gram12_run0 : Option (Grid 12) := box14882_13_gram12_run0Rows.map Grid.ofRows
private theorem box14882_13_gram12_run0_eq : (box14882_13_gram8_right.bind (run row14882Orientation.signs 32 0x71a2a792a762a261a23161a9a296a1b49273ba92b97296726172a362a1629271618072309130b187a286b28592738273217390738073637261727132703272302130)) = box14882_13_gram12_run0 := by decide +kernel

private def box14882_13_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_13_gram12_run0.bind (run row14882Orientation.signs 1 0x71a2))).map Grid.toRows)
private def box14882_13_gram12_run32 : Option (Grid 12) := box14882_13_gram12_run32Rows.map Grid.ofRows
private theorem box14882_13_gram12_run32_eq : (box14882_13_gram12_run0.bind (run row14882Orientation.signs 1 0x71a2)) = box14882_13_gram12_run32 := by decide +kernel

private theorem box14882_13_gram12_run : box14882_13_gram8_right.bind (run row14882Orientation.signs 33 0x71a2a792a762a261a23161a9a296a1b49273ba92b97296726172a362a1629271618072309130b187a286b28592738273217390738073637261727132703272302130) = box14882_13_gram12_run32 :=
  run_from_eq row14882Orientation.signs 32 1 0x71a2a792a762a261a23161a9a296a1b49273ba92b97296726172a362a1629271618072309130b187a286b28592738273217390738073637261727132703272302130 box14882_13_gram12_run0_eq (box14882_13_gram12_run32_eq)

def box14882_13_gram12 : Tree 12 := .close 33 0x71a2a792a762a261a23161a9a296a1b49273ba92b97296726172a362a1629271618072309130b187a286b28592738273217390738073637261727132703272302130
private theorem box14882_13_gram12_checked : box14882_13_gram12.checkToFrom row14882Orientation.signs (fun _ => false) box14882_13_gram8_right = true :=
  Tree.checkToFrom_close_eq box14882_13_gram12_run (by decide +kernel)

def box14882_13_gram8 : Tree 12 := .split 8 0x6180b897b972b8729273827360727032 2 3 (43664604294595) box14882_13_gram9 box14882_13_gram12
private theorem box14882_13_gram8_checked : box14882_13_gram8.checkToFrom row14882Orientation.signs (fun _ => false) box14882_13_gram4_right = true :=
  Tree.checkToFrom_split_eq box14882_13_gram8_run box14882_13_gram8_left_eq box14882_13_gram8_right_eq box14882_13_gram9_checked box14882_13_gram12_checked

def box14882_13_gram4 : Tree 12 := .split 0 0x0 2 7 (49564264991083) box14882_13_gram5 box14882_13_gram8
private theorem box14882_13_gram4_checked : box14882_13_gram4.checkToFrom row14882Orientation.signs (fun _ => false) box14882_13_gram3_left = true :=
  Tree.checkToFrom_split_eq box14882_13_gram4_run box14882_13_gram4_left_eq box14882_13_gram4_right_eq box14882_13_gram5_checked box14882_13_gram8_checked

private def box14882_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_13_gram3_right.bind (run row14882Orientation.signs 1 0x7230))).map Grid.toRows)
private def box14882_13_gram13_run0 : Option (Grid 12) := box14882_13_gram13_run0Rows.map Grid.ofRows
private theorem box14882_13_gram13_run0_eq : (box14882_13_gram3_right.bind (run row14882Orientation.signs 1 0x7230)) = box14882_13_gram13_run0 := by decide +kernel

private theorem box14882_13_gram13_run : box14882_13_gram3_right.bind (run row14882Orientation.signs 1 0x7230) = box14882_13_gram13_run0 :=
  box14882_13_gram13_run0_eq

def box14882_13_gram13 : Tree 12 := .close 1 0x7230
private theorem box14882_13_gram13_checked : box14882_13_gram13.checkToFrom row14882Orientation.signs (fun _ => false) box14882_13_gram3_right = true :=
  Tree.checkToFrom_close_eq box14882_13_gram13_run (by decide +kernel)

def box14882_13_gram3 : Tree 12 := .split 1 0x6582 2 3 (59646916486862) box14882_13_gram4 box14882_13_gram13
private theorem box14882_13_gram3_checked : box14882_13_gram3.checkToFrom row14882Orientation.signs (fun _ => false) box14882_13_gram2_left = true :=
  Tree.checkToFrom_split_eq box14882_13_gram3_run box14882_13_gram3_left_eq box14882_13_gram3_right_eq box14882_13_gram4_checked box14882_13_gram13_checked

private theorem box14882_13_gram14_run : box14882_13_gram2_right.bind (run row14882Orientation.signs 0 0x0) = box14882_13_gram2_right :=
  run_from_zero row14882Orientation.signs 0 box14882_13_gram2_right

private def box14882_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_13_gram2_right 0 0 2 3 (59646916486862) false).map Grid.toRows)
private def box14882_13_gram14_left : Option (Grid 12) := box14882_13_gram14_leftRows.map Grid.ofRows
private theorem box14882_13_gram14_left_eq : splitChild? row14882Orientation.signs box14882_13_gram2_right 0 0 2 3 (59646916486862) false = box14882_13_gram14_left := by decide +kernel

private def box14882_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_13_gram2_right 0 0 2 3 (59646916486862) true).map Grid.toRows)
private def box14882_13_gram14_right : Option (Grid 12) := box14882_13_gram14_rightRows.map Grid.ofRows
private theorem box14882_13_gram14_right_eq : splitChild? row14882Orientation.signs box14882_13_gram2_right 0 0 2 3 (59646916486862) true = box14882_13_gram14_right := by decide +kernel

private def box14882_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_13_gram14_left.bind (run row14882Orientation.signs 4 0xb872618082736032))).map Grid.toRows)
private def box14882_13_gram15_run0 : Option (Grid 12) := box14882_13_gram15_run0Rows.map Grid.ofRows
private theorem box14882_13_gram15_run0_eq : (box14882_13_gram14_left.bind (run row14882Orientation.signs 4 0xb872618082736032)) = box14882_13_gram15_run0 := by decide +kernel

private theorem box14882_13_gram15_run : box14882_13_gram14_left.bind (run row14882Orientation.signs 4 0xb872618082736032) = box14882_13_gram15_run0 :=
  box14882_13_gram15_run0_eq

private def box14882_13_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_13_gram15_run0 0 0 2 7 (93328210768593) false).map Grid.toRows)
private def box14882_13_gram15_left : Option (Grid 12) := box14882_13_gram15_leftRows.map Grid.ofRows
private theorem box14882_13_gram15_left_eq : splitChild? row14882Orientation.signs box14882_13_gram15_run0 0 0 2 7 (93328210768593) false = box14882_13_gram15_left := by decide +kernel

private def box14882_13_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_13_gram15_run0 0 0 2 7 (93328210768593) true).map Grid.toRows)
private def box14882_13_gram15_right : Option (Grid 12) := box14882_13_gram15_rightRows.map Grid.ofRows
private theorem box14882_13_gram15_right_eq : splitChild? row14882Orientation.signs box14882_13_gram15_run0 0 0 2 7 (93328210768593) true = box14882_13_gram15_right := by decide +kernel

private def box14882_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_13_gram15_left.bind (run row14882Orientation.signs 7 0xb285b897b9729273827363726072))).map Grid.toRows)
private def box14882_13_gram16_run0 : Option (Grid 12) := box14882_13_gram16_run0Rows.map Grid.ofRows
private theorem box14882_13_gram16_run0_eq : (box14882_13_gram15_left.bind (run row14882Orientation.signs 7 0xb285b897b9729273827363726072)) = box14882_13_gram16_run0 := by decide +kernel

private theorem box14882_13_gram16_run : box14882_13_gram15_left.bind (run row14882Orientation.signs 7 0xb285b897b9729273827363726072) = box14882_13_gram16_run0 :=
  box14882_13_gram16_run0_eq

private def box14882_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_13_gram16_run0 0 0 2 3 (43664604294595) false).map Grid.toRows)
private def box14882_13_gram16_left : Option (Grid 12) := box14882_13_gram16_leftRows.map Grid.ofRows
private theorem box14882_13_gram16_left_eq : splitChild? row14882Orientation.signs box14882_13_gram16_run0 0 0 2 3 (43664604294595) false = box14882_13_gram16_left := by decide +kernel

private def box14882_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_13_gram16_run0 0 0 2 3 (43664604294595) true).map Grid.toRows)
private def box14882_13_gram16_right : Option (Grid 12) := box14882_13_gram16_rightRows.map Grid.ofRows
private theorem box14882_13_gram16_right_eq : splitChild? row14882Orientation.signs box14882_13_gram16_run0 0 0 2 3 (43664604294595) true = box14882_13_gram16_right := by decide +kernel

private def box14882_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_13_gram16_left.bind (run row14882Orientation.signs 11 0x86b7b632b132a286b285b897b9729273827363722130))).map Grid.toRows)
private def box14882_13_gram17_run0 : Option (Grid 12) := box14882_13_gram17_run0Rows.map Grid.ofRows
private theorem box14882_13_gram17_run0_eq : (box14882_13_gram16_left.bind (run row14882Orientation.signs 11 0x86b7b632b132a286b285b897b9729273827363722130)) = box14882_13_gram17_run0 := by decide +kernel

private theorem box14882_13_gram17_run : box14882_13_gram16_left.bind (run row14882Orientation.signs 11 0x86b7b632b132a286b285b897b9729273827363722130) = box14882_13_gram17_run0 :=
  box14882_13_gram17_run0_eq

private def box14882_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_13_gram17_run0 0 0 2 7 (82387224324215) false).map Grid.toRows)
private def box14882_13_gram17_left : Option (Grid 12) := box14882_13_gram17_leftRows.map Grid.ofRows
private theorem box14882_13_gram17_left_eq : splitChild? row14882Orientation.signs box14882_13_gram17_run0 0 0 2 7 (82387224324215) false = box14882_13_gram17_left := by decide +kernel

private def box14882_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_13_gram17_run0 0 0 2 7 (82387224324215) true).map Grid.toRows)
private def box14882_13_gram17_right : Option (Grid 12) := box14882_13_gram17_rightRows.map Grid.ofRows
private theorem box14882_13_gram17_right_eq : splitChild? row14882Orientation.signs box14882_13_gram17_run0 0 0 2 7 (82387224324215) true = box14882_13_gram17_right := by decide +kernel

private def box14882_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_13_gram17_left.bind (run row14882Orientation.signs 32 0x21b721a7a297a276a1b4b1a4a193ba92a792a762a362a281a861a890a18086b78265a1b4ba92a892a0626532b132a281a081a031a2965386b285a3658265a1b4ba92a892a5929582b972b67296726532b1326132603286b7b897a296a286b285968392738273b972b67296726372))).map Grid.toRows)
private def box14882_13_gram18_run0 : Option (Grid 12) := box14882_13_gram18_run0Rows.map Grid.ofRows
private theorem box14882_13_gram18_run0_eq : (box14882_13_gram17_left.bind (run row14882Orientation.signs 32 0x21b721a7a297a276a1b4b1a4a193ba92a792a762a362a281a861a890a18086b78265a1b4ba92a892a0626532b132a281a081a031a2965386b285a3658265a1b4ba92a892a5929582b972b67296726532b1326132603286b7b897a296a286b285968392738273b972b67296726372)) = box14882_13_gram18_run0 := by decide +kernel

private def box14882_13_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_13_gram18_run0.bind (run row14882Orientation.signs 23 0x21b721a7a297a276a1b4b1a4a193ba92a792a762a362a281a861a890a18086b78265a1b4ba92a892a0626532b132))).map Grid.toRows)
private def box14882_13_gram18_run32 : Option (Grid 12) := box14882_13_gram18_run32Rows.map Grid.ofRows
private theorem box14882_13_gram18_run32_eq : (box14882_13_gram18_run0.bind (run row14882Orientation.signs 23 0x21b721a7a297a276a1b4b1a4a193ba92a792a762a362a281a861a890a18086b78265a1b4ba92a892a0626532b132)) = box14882_13_gram18_run32 := by decide +kernel

private theorem box14882_13_gram18_run : box14882_13_gram17_left.bind (run row14882Orientation.signs 55 0x21b721a7a297a276a1b4b1a4a193ba92a792a762a362a281a861a890a18086b78265a1b4ba92a892a0626532b132a281a081a031a2965386b285a3658265a1b4ba92a892a5929582b972b67296726532b1326132603286b7b897a296a286b285968392738273b972b67296726372) = box14882_13_gram18_run32 :=
  run_from_eq row14882Orientation.signs 32 23 0x21b721a7a297a276a1b4b1a4a193ba92a792a762a362a281a861a890a18086b78265a1b4ba92a892a0626532b132a281a081a031a2965386b285a3658265a1b4ba92a892a5929582b972b67296726532b1326132603286b7b897a296a286b285968392738273b972b67296726372 box14882_13_gram18_run0_eq (box14882_13_gram18_run32_eq)

def box14882_13_gram18 : Tree 12 := .close 55 0x21b721a7a297a276a1b4b1a4a193ba92a792a762a362a281a861a890a18086b78265a1b4ba92a892a0626532b132a281a081a031a2965386b285a3658265a1b4ba92a892a5929582b972b67296726532b1326132603286b7b897a296a286b285968392738273b972b67296726372
private theorem box14882_13_gram18_checked : box14882_13_gram18.checkToFrom row14882Orientation.signs (fun _ => false) box14882_13_gram17_left = true :=
  Tree.checkToFrom_close_eq box14882_13_gram18_run (by decide +kernel)

private def box14882_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_13_gram17_right.bind (run row14882Orientation.signs 29 0xa193a362a271a76161a996b7a1b4a193ba92a762a362b132a281a296b285a1b4ba92a892b97296726132b897a296968392738273b972b6726372))).map Grid.toRows)
private def box14882_13_gram19_run0 : Option (Grid 12) := box14882_13_gram19_run0Rows.map Grid.ofRows
private theorem box14882_13_gram19_run0_eq : (box14882_13_gram17_right.bind (run row14882Orientation.signs 29 0xa193a362a271a76161a996b7a1b4a193ba92a762a362b132a281a296b285a1b4ba92a892b97296726132b897a296968392738273b972b6726372)) = box14882_13_gram19_run0 := by decide +kernel

private theorem box14882_13_gram19_run : box14882_13_gram17_right.bind (run row14882Orientation.signs 29 0xa193a362a271a76161a996b7a1b4a193ba92a762a362b132a281a296b285a1b4ba92a892b97296726132b897a296968392738273b972b6726372) = box14882_13_gram19_run0 :=
  box14882_13_gram19_run0_eq

def box14882_13_gram19 : Tree 12 := .close 29 0xa193a362a271a76161a996b7a1b4a193ba92a762a362b132a281a296b285a1b4ba92a892b97296726132b897a296968392738273b972b6726372
private theorem box14882_13_gram19_checked : box14882_13_gram19.checkToFrom row14882Orientation.signs (fun _ => false) box14882_13_gram17_right = true :=
  Tree.checkToFrom_close_eq box14882_13_gram19_run (by decide +kernel)

def box14882_13_gram17 : Tree 12 := .split 11 0x86b7b632b132a286b285b897b9729273827363722130 2 7 (82387224324215) box14882_13_gram18 box14882_13_gram19
private theorem box14882_13_gram17_checked : box14882_13_gram17.checkToFrom row14882Orientation.signs (fun _ => false) box14882_13_gram16_left = true :=
  Tree.checkToFrom_split_eq box14882_13_gram17_run box14882_13_gram17_left_eq box14882_13_gram17_right_eq box14882_13_gram18_checked box14882_13_gram19_checked

private def box14882_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_13_gram16_right.bind (run row14882Orientation.signs 32 0xb1a4ba90a180a086a1b4ba90a890a086a081a890a180a081a18086b7a086a1b4a062b632b132a890a286a086b285a892a06286b7b097a2868193b632b0326032913086b792738273907380736372b63270322130))).map Grid.toRows)
private def box14882_13_gram20_run0 : Option (Grid 12) := box14882_13_gram20_run0Rows.map Grid.ofRows
private theorem box14882_13_gram20_run0_eq : (box14882_13_gram16_right.bind (run row14882Orientation.signs 32 0xb1a4ba90a180a086a1b4ba90a890a086a081a890a180a081a18086b7a086a1b4a062b632b132a890a286a086b285a892a06286b7b097a2868193b632b0326032913086b792738273907380736372b63270322130)) = box14882_13_gram20_run0 := by decide +kernel

private def box14882_13_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_13_gram20_run0.bind (run row14882Orientation.signs 10 0xb1a4ba90a180a086a1b4ba90a890a086a081a890))).map Grid.toRows)
private def box14882_13_gram20_run32 : Option (Grid 12) := box14882_13_gram20_run32Rows.map Grid.ofRows
private theorem box14882_13_gram20_run32_eq : (box14882_13_gram20_run0.bind (run row14882Orientation.signs 10 0xb1a4ba90a180a086a1b4ba90a890a086a081a890)) = box14882_13_gram20_run32 := by decide +kernel

private theorem box14882_13_gram20_run : box14882_13_gram16_right.bind (run row14882Orientation.signs 42 0xb1a4ba90a180a086a1b4ba90a890a086a081a890a180a081a18086b7a086a1b4a062b632b132a890a286a086b285a892a06286b7b097a2868193b632b0326032913086b792738273907380736372b63270322130) = box14882_13_gram20_run32 :=
  run_from_eq row14882Orientation.signs 32 10 0xb1a4ba90a180a086a1b4ba90a890a086a081a890a180a081a18086b7a086a1b4a062b632b132a890a286a086b285a892a06286b7b097a2868193b632b0326032913086b792738273907380736372b63270322130 box14882_13_gram20_run0_eq (box14882_13_gram20_run32_eq)

def box14882_13_gram20 : Tree 12 := .close 42 0xb1a4ba90a180a086a1b4ba90a890a086a081a890a180a081a18086b7a086a1b4a062b632b132a890a286a086b285a892a06286b7b097a2868193b632b0326032913086b792738273907380736372b63270322130
private theorem box14882_13_gram20_checked : box14882_13_gram20.checkToFrom row14882Orientation.signs (fun _ => false) box14882_13_gram16_right = true :=
  Tree.checkToFrom_close_eq box14882_13_gram20_run (by decide +kernel)

def box14882_13_gram16 : Tree 12 := .split 7 0xb285b897b9729273827363726072 2 3 (43664604294595) box14882_13_gram17 box14882_13_gram20
private theorem box14882_13_gram16_checked : box14882_13_gram16.checkToFrom row14882Orientation.signs (fun _ => false) box14882_13_gram15_left = true :=
  Tree.checkToFrom_split_eq box14882_13_gram16_run box14882_13_gram16_left_eq box14882_13_gram16_right_eq box14882_13_gram17_checked box14882_13_gram20_checked

private def box14882_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_13_gram15_right.bind (run row14882Orientation.signs 5 0xb897b972b27392736072))).map Grid.toRows)
private def box14882_13_gram21_run0 : Option (Grid 12) := box14882_13_gram21_run0Rows.map Grid.ofRows
private theorem box14882_13_gram21_run0_eq : (box14882_13_gram15_right.bind (run row14882Orientation.signs 5 0xb897b972b27392736072)) = box14882_13_gram21_run0 := by decide +kernel

private theorem box14882_13_gram21_run : box14882_13_gram15_right.bind (run row14882Orientation.signs 5 0xb897b972b27392736072) = box14882_13_gram21_run0 :=
  box14882_13_gram21_run0_eq

private def box14882_13_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_13_gram21_run0 0 0 2 3 (43664604294595) false).map Grid.toRows)
private def box14882_13_gram21_left : Option (Grid 12) := box14882_13_gram21_leftRows.map Grid.ofRows
private theorem box14882_13_gram21_left_eq : splitChild? row14882Orientation.signs box14882_13_gram21_run0 0 0 2 3 (43664604294595) false = box14882_13_gram21_left := by decide +kernel

private def box14882_13_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_13_gram21_run0 0 0 2 3 (43664604294595) true).map Grid.toRows)
private def box14882_13_gram21_right : Option (Grid 12) := box14882_13_gram21_rightRows.map Grid.ofRows
private theorem box14882_13_gram21_right_eq : splitChild? row14882Orientation.signs box14882_13_gram21_run0 0 0 2 3 (43664604294595) true = box14882_13_gram21_right := by decide +kernel

private def box14882_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_13_gram21_left.bind (run row14882Orientation.signs 32 0xb1a4ba93a193a362a281a861a89061a9a1b4a193ba92a362a062a281a081a031a896a1b4b273ba9286b7a296a28692b396b7b972b372a362b632b1326132b273927382739073b3726372703260322130))).map Grid.toRows)
private def box14882_13_gram22_run0 : Option (Grid 12) := box14882_13_gram22_run0Rows.map Grid.ofRows
private theorem box14882_13_gram22_run0_eq : (box14882_13_gram21_left.bind (run row14882Orientation.signs 32 0xb1a4ba93a193a362a281a861a89061a9a1b4a193ba92a362a062a281a081a031a896a1b4b273ba9286b7a296a28692b396b7b972b372a362b632b1326132b273927382739073b3726372703260322130)) = box14882_13_gram22_run0 := by decide +kernel

private def box14882_13_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_13_gram22_run0.bind (run row14882Orientation.signs 8 0xb1a4ba93a193a362a281a861a89061a9))).map Grid.toRows)
private def box14882_13_gram22_run32 : Option (Grid 12) := box14882_13_gram22_run32Rows.map Grid.ofRows
private theorem box14882_13_gram22_run32_eq : (box14882_13_gram22_run0.bind (run row14882Orientation.signs 8 0xb1a4ba93a193a362a281a861a89061a9)) = box14882_13_gram22_run32 := by decide +kernel

private theorem box14882_13_gram22_run : box14882_13_gram21_left.bind (run row14882Orientation.signs 40 0xb1a4ba93a193a362a281a861a89061a9a1b4a193ba92a362a062a281a081a031a896a1b4b273ba9286b7a296a28692b396b7b972b372a362b632b1326132b273927382739073b3726372703260322130) = box14882_13_gram22_run32 :=
  run_from_eq row14882Orientation.signs 32 8 0xb1a4ba93a193a362a281a861a89061a9a1b4a193ba92a362a062a281a081a031a896a1b4b273ba9286b7a296a28692b396b7b972b372a362b632b1326132b273927382739073b3726372703260322130 box14882_13_gram22_run0_eq (box14882_13_gram22_run32_eq)

def box14882_13_gram22 : Tree 12 := .close 40 0xb1a4ba93a193a362a281a861a89061a9a1b4a193ba92a362a062a281a081a031a896a1b4b273ba9286b7a296a28692b396b7b972b372a362b632b1326132b273927382739073b3726372703260322130
private theorem box14882_13_gram22_checked : box14882_13_gram22.checkToFrom row14882Orientation.signs (fun _ => false) box14882_13_gram21_left = true :=
  Tree.checkToFrom_close_eq box14882_13_gram22_run (by decide +kernel)

private def box14882_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_13_gram21_right.bind (run row14882Orientation.signs 32 0xb16464b34361b6414321648064a994a642a661b4408194b084b08490648064a994a6408194b084b06480a286968343b2408184b096b786b7b6328432b03242b140b1b387b187b28542b0b897b097b972b1326132b032603240b1b097b187b285819392738273917380736372b132713270322130))).map Grid.toRows)
private def box14882_13_gram23_run0 : Option (Grid 12) := box14882_13_gram23_run0Rows.map Grid.ofRows
private theorem box14882_13_gram23_run0_eq : (box14882_13_gram21_right.bind (run row14882Orientation.signs 32 0xb16464b34361b6414321648064a994a642a661b4408194b084b08490648064a994a6408194b084b06480a286968343b2408184b096b786b7b6328432b03242b140b1b387b187b28542b0b897b097b972b1326132b032603240b1b097b187b285819392738273917380736372b132713270322130)) = box14882_13_gram23_run0 := by decide +kernel

private def box14882_13_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_13_gram23_run0.bind (run row14882Orientation.signs 26 0xb16464b34361b6414321648064a994a642a661b4408194b084b08490648064a994a6408194b084b06480a286968343b2408184b0))).map Grid.toRows)
private def box14882_13_gram23_run32 : Option (Grid 12) := box14882_13_gram23_run32Rows.map Grid.ofRows
private theorem box14882_13_gram23_run32_eq : (box14882_13_gram23_run0.bind (run row14882Orientation.signs 26 0xb16464b34361b6414321648064a994a642a661b4408194b084b08490648064a994a6408194b084b06480a286968343b2408184b0)) = box14882_13_gram23_run32 := by decide +kernel

private theorem box14882_13_gram23_run : box14882_13_gram21_right.bind (run row14882Orientation.signs 58 0xb16464b34361b6414321648064a994a642a661b4408194b084b08490648064a994a6408194b084b06480a286968343b2408184b096b786b7b6328432b03242b140b1b387b187b28542b0b897b097b972b1326132b032603240b1b097b187b285819392738273917380736372b132713270322130) = box14882_13_gram23_run32 :=
  run_from_eq row14882Orientation.signs 32 26 0xb16464b34361b6414321648064a994a642a661b4408194b084b08490648064a994a6408194b084b06480a286968343b2408184b096b786b7b6328432b03242b140b1b387b187b28542b0b897b097b972b1326132b032603240b1b097b187b285819392738273917380736372b132713270322130 box14882_13_gram23_run0_eq (box14882_13_gram23_run32_eq)

def box14882_13_gram23 : Tree 12 := .close 58 0xb16464b34361b6414321648064a994a642a661b4408194b084b08490648064a994a6408194b084b06480a286968343b2408184b096b786b7b6328432b03242b140b1b387b187b28542b0b897b097b972b1326132b032603240b1b097b187b285819392738273917380736372b132713270322130
private theorem box14882_13_gram23_checked : box14882_13_gram23.checkToFrom row14882Orientation.signs (fun _ => false) box14882_13_gram21_right = true :=
  Tree.checkToFrom_close_eq box14882_13_gram23_run (by decide +kernel)

def box14882_13_gram21 : Tree 12 := .split 5 0xb897b972b27392736072 2 3 (43664604294595) box14882_13_gram22 box14882_13_gram23
private theorem box14882_13_gram21_checked : box14882_13_gram21.checkToFrom row14882Orientation.signs (fun _ => false) box14882_13_gram15_right = true :=
  Tree.checkToFrom_split_eq box14882_13_gram21_run box14882_13_gram21_left_eq box14882_13_gram21_right_eq box14882_13_gram22_checked box14882_13_gram23_checked

def box14882_13_gram15 : Tree 12 := .split 4 0xb872618082736032 2 7 (93328210768593) box14882_13_gram16 box14882_13_gram21
private theorem box14882_13_gram15_checked : box14882_13_gram15.checkToFrom row14882Orientation.signs (fun _ => false) box14882_13_gram14_left = true :=
  Tree.checkToFrom_split_eq box14882_13_gram15_run box14882_13_gram15_left_eq box14882_13_gram15_right_eq box14882_13_gram16_checked box14882_13_gram21_checked

private def box14882_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_13_gram14_right.bind (run row14882Orientation.signs 21 0x94b040b1b032b387b187b285b897b0978193b9729271827191307130907370327230b872703272302130))).map Grid.toRows)
private def box14882_13_gram24_run0 : Option (Grid 12) := box14882_13_gram24_run0Rows.map Grid.ofRows
private theorem box14882_13_gram24_run0_eq : (box14882_13_gram14_right.bind (run row14882Orientation.signs 21 0x94b040b1b032b387b187b285b897b0978193b9729271827191307130907370327230b872703272302130)) = box14882_13_gram24_run0 := by decide +kernel

private theorem box14882_13_gram24_run : box14882_13_gram14_right.bind (run row14882Orientation.signs 21 0x94b040b1b032b387b187b285b897b0978193b9729271827191307130907370327230b872703272302130) = box14882_13_gram24_run0 :=
  box14882_13_gram24_run0_eq

private def box14882_13_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_13_gram24_run0 0 0 2 3 (75629228679129) false).map Grid.toRows)
private def box14882_13_gram24_left : Option (Grid 12) := box14882_13_gram24_leftRows.map Grid.ofRows
private theorem box14882_13_gram24_left_eq : splitChild? row14882Orientation.signs box14882_13_gram24_run0 0 0 2 3 (75629228679129) false = box14882_13_gram24_left := by decide +kernel

private def box14882_13_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_13_gram24_run0 0 0 2 3 (75629228679129) true).map Grid.toRows)
private def box14882_13_gram24_right : Option (Grid 12) := box14882_13_gram24_rightRows.map Grid.ofRows
private theorem box14882_13_gram24_right_eq : splitChild? row14882Orientation.signs box14882_13_gram24_run0 0 0 2 3 (75629228679129) true = box14882_13_gram24_right := by decide +kernel

private def box14882_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_13_gram24_left.bind (run row14882Orientation.signs 32 0x64a994a696a494b06480967064a996b786b7b097b972b632b03260324081927194b084b084909670b897b097b285827390738073b972637260727132b032703292712130))).map Grid.toRows)
private def box14882_13_gram25_run0 : Option (Grid 12) := box14882_13_gram25_run0Rows.map Grid.ofRows
private theorem box14882_13_gram25_run0_eq : (box14882_13_gram24_left.bind (run row14882Orientation.signs 32 0x64a994a696a494b06480967064a996b786b7b097b972b632b03260324081927194b084b084909670b897b097b285827390738073b972637260727132b032703292712130)) = box14882_13_gram25_run0 := by decide +kernel

private def box14882_13_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_13_gram25_run0.bind (run row14882Orientation.signs 2 0x64a994a6))).map Grid.toRows)
private def box14882_13_gram25_run32 : Option (Grid 12) := box14882_13_gram25_run32Rows.map Grid.ofRows
private theorem box14882_13_gram25_run32_eq : (box14882_13_gram25_run0.bind (run row14882Orientation.signs 2 0x64a994a6)) = box14882_13_gram25_run32 := by decide +kernel

private theorem box14882_13_gram25_run : box14882_13_gram24_left.bind (run row14882Orientation.signs 34 0x64a994a696a494b06480967064a996b786b7b097b972b632b03260324081927194b084b084909670b897b097b285827390738073b972637260727132b032703292712130) = box14882_13_gram25_run32 :=
  run_from_eq row14882Orientation.signs 32 2 0x64a994a696a494b06480967064a996b786b7b097b972b632b03260324081927194b084b084909670b897b097b285827390738073b972637260727132b032703292712130 box14882_13_gram25_run0_eq (box14882_13_gram25_run32_eq)

def box14882_13_gram25 : Tree 12 := .close 34 0x64a994a696a494b06480967064a996b786b7b097b972b632b03260324081927194b084b084909670b897b097b285827390738073b972637260727132b032703292712130
private theorem box14882_13_gram25_checked : box14882_13_gram25.checkToFrom row14882Orientation.signs (fun _ => false) box14882_13_gram24_left = true :=
  Tree.checkToFrom_close_eq box14882_13_gram25_run (by decide +kernel)

private def box14882_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_13_gram24_right.bind (run row14882Orientation.signs 1 0x7230))).map Grid.toRows)
private def box14882_13_gram26_run0 : Option (Grid 12) := box14882_13_gram26_run0Rows.map Grid.ofRows
private theorem box14882_13_gram26_run0_eq : (box14882_13_gram24_right.bind (run row14882Orientation.signs 1 0x7230)) = box14882_13_gram26_run0 := by decide +kernel

private theorem box14882_13_gram26_run : box14882_13_gram24_right.bind (run row14882Orientation.signs 1 0x7230) = box14882_13_gram26_run0 :=
  box14882_13_gram26_run0_eq

def box14882_13_gram26 : Tree 12 := .close 1 0x7230
private theorem box14882_13_gram26_checked : box14882_13_gram26.checkToFrom row14882Orientation.signs (fun _ => false) box14882_13_gram24_right = true :=
  Tree.checkToFrom_close_eq box14882_13_gram26_run (by decide +kernel)

def box14882_13_gram24 : Tree 12 := .split 21 0x94b040b1b032b387b187b285b897b0978193b9729271827191307130907370327230b872703272302130 2 3 (75629228679129) box14882_13_gram25 box14882_13_gram26
private theorem box14882_13_gram24_checked : box14882_13_gram24.checkToFrom row14882Orientation.signs (fun _ => false) box14882_13_gram14_right = true :=
  Tree.checkToFrom_split_eq box14882_13_gram24_run box14882_13_gram24_left_eq box14882_13_gram24_right_eq box14882_13_gram25_checked box14882_13_gram26_checked

def box14882_13_gram14 : Tree 12 := .split 0 0x0 2 3 (59646916486862) box14882_13_gram15 box14882_13_gram24
private theorem box14882_13_gram14_checked : box14882_13_gram14.checkToFrom row14882Orientation.signs (fun _ => false) box14882_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box14882_13_gram14_run box14882_13_gram14_left_eq box14882_13_gram14_right_eq box14882_13_gram15_checked box14882_13_gram24_checked

def box14882_13_gram2 : Tree 12 := .split 2 0x61202130 2 7 (71446237879838) box14882_13_gram3 box14882_13_gram14
private theorem box14882_13_gram2_checked : box14882_13_gram2.checkToFrom row14882Orientation.signs (fun _ => false) box14882_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box14882_13_gram2_run box14882_13_gram2_left_eq box14882_13_gram2_right_eq box14882_13_gram3_checked box14882_13_gram14_checked

private def box14882_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_13_gram1_right.bind (run row14882Orientation.signs 1 0x7230))).map Grid.toRows)
private def box14882_13_gram27_run0 : Option (Grid 12) := box14882_13_gram27_run0Rows.map Grid.ofRows
private theorem box14882_13_gram27_run0_eq : (box14882_13_gram1_right.bind (run row14882Orientation.signs 1 0x7230)) = box14882_13_gram27_run0 := by decide +kernel

private theorem box14882_13_gram27_run : box14882_13_gram1_right.bind (run row14882Orientation.signs 1 0x7230) = box14882_13_gram27_run0 :=
  box14882_13_gram27_run0_eq

def box14882_13_gram27 : Tree 12 := .close 1 0x7230
private theorem box14882_13_gram27_checked : box14882_13_gram27.checkToFrom row14882Orientation.signs (fun _ => false) box14882_13_gram1_right = true :=
  Tree.checkToFrom_close_eq box14882_13_gram27_run (by decide +kernel)

def box14882_13_gram1 : Tree 12 := .split 0 0x0 2 3 (91611540871397) box14882_13_gram2 box14882_13_gram27
private theorem box14882_13_gram1_checked : box14882_13_gram1.checkToFrom row14882Orientation.signs (fun _ => false) box14882_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box14882_13_gram1_run box14882_13_gram1_left_eq box14882_13_gram1_right_eq box14882_13_gram2_checked box14882_13_gram27_checked

private def box14882_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_13_gram0_right.bind (run row14882Orientation.signs 32 0x72b992712130321072b9b297b97292712130321072b9b297b97292712130321072b9b29792712130321072b99271213032102130729892b732b7b987a276b872))).map Grid.toRows)
private def box14882_13_gram28_run0 : Option (Grid 12) := box14882_13_gram28_run0Rows.map Grid.ofRows
private theorem box14882_13_gram28_run0_eq : (box14882_13_gram0_right.bind (run row14882Orientation.signs 32 0x72b992712130321072b9b297b97292712130321072b9b297b97292712130321072b9b29792712130321072b99271213032102130729892b732b7b987a276b872)) = box14882_13_gram28_run0 := by decide +kernel

private theorem box14882_13_gram28_run : box14882_13_gram0_right.bind (run row14882Orientation.signs 32 0x72b992712130321072b9b297b97292712130321072b9b297b97292712130321072b9b29792712130321072b99271213032102130729892b732b7b987a276b872) = box14882_13_gram28_run0 :=
  box14882_13_gram28_run0_eq

private def box14882_13_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_13_gram28_run0 0 0 2 3 (87591624416257) false).map Grid.toRows)
private def box14882_13_gram28_left : Option (Grid 12) := box14882_13_gram28_leftRows.map Grid.ofRows
private theorem box14882_13_gram28_left_eq : splitChild? row14882Orientation.signs box14882_13_gram28_run0 0 0 2 3 (87591624416257) false = box14882_13_gram28_left := by decide +kernel

private def box14882_13_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_13_gram28_run0 0 0 2 3 (87591624416257) true).map Grid.toRows)
private def box14882_13_gram28_right : Option (Grid 12) := box14882_13_gram28_rightRows.map Grid.ofRows
private theorem box14882_13_gram28_right_eq : splitChild? row14882Orientation.signs box14882_13_gram28_run0 0 0 2 3 (87591624416257) true = box14882_13_gram28_right := by decide +kernel

private def box14882_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_13_gram28_left.bind (run row14882Orientation.signs 32 0xa197a172a762a281a890913072b9a1b4a0b4807390b2ba92a892b972a062b132b032603240b1a28192b072b970b9b297b097a1b490b2ba92a892b9726372b132b03292b072b9b297b097b3879273b972b03272b9b897b297b3879273b082b972b02172b9b897b27392738273b972b13292312130))).map Grid.toRows)
private def box14882_13_gram29_run0 : Option (Grid 12) := box14882_13_gram29_run0Rows.map Grid.ofRows
private theorem box14882_13_gram29_run0_eq : (box14882_13_gram28_left.bind (run row14882Orientation.signs 32 0xa197a172a762a281a890913072b9a1b4a0b4807390b2ba92a892b972a062b132b032603240b1a28192b072b970b9b297b097a1b490b2ba92a892b9726372b132b03292b072b9b297b097b3879273b972b03272b9b897b297b3879273b082b972b02172b9b897b27392738273b972b13292312130)) = box14882_13_gram29_run0 := by decide +kernel

private def box14882_13_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_13_gram29_run0.bind (run row14882Orientation.signs 26 0xa197a172a762a281a890913072b9a1b4a0b4807390b2ba92a892b972a062b132b032603240b1a28192b072b970b9b297b097a1b4))).map Grid.toRows)
private def box14882_13_gram29_run32 : Option (Grid 12) := box14882_13_gram29_run32Rows.map Grid.ofRows
private theorem box14882_13_gram29_run32_eq : (box14882_13_gram29_run0.bind (run row14882Orientation.signs 26 0xa197a172a762a281a890913072b9a1b4a0b4807390b2ba92a892b972a062b132b032603240b1a28192b072b970b9b297b097a1b4)) = box14882_13_gram29_run32 := by decide +kernel

private theorem box14882_13_gram29_run : box14882_13_gram28_left.bind (run row14882Orientation.signs 58 0xa197a172a762a281a890913072b9a1b4a0b4807390b2ba92a892b972a062b132b032603240b1a28192b072b970b9b297b097a1b490b2ba92a892b9726372b132b03292b072b9b297b097b3879273b972b03272b9b897b297b3879273b082b972b02172b9b897b27392738273b972b13292312130) = box14882_13_gram29_run32 :=
  run_from_eq row14882Orientation.signs 32 26 0xa197a172a762a281a890913072b9a1b4a0b4807390b2ba92a892b972a062b132b032603240b1a28192b072b970b9b297b097a1b490b2ba92a892b9726372b132b03292b072b9b297b097b3879273b972b03272b9b897b297b3879273b082b972b02172b9b897b27392738273b972b13292312130 box14882_13_gram29_run0_eq (box14882_13_gram29_run32_eq)

def box14882_13_gram29 : Tree 12 := .close 58 0xa197a172a762a281a890913072b9a1b4a0b4807390b2ba92a892b972a062b132b032603240b1a28192b072b970b9b297b097a1b490b2ba92a892b9726372b132b03292b072b9b297b097b3879273b972b03272b9b897b297b3879273b082b972b02172b9b897b27392738273b972b13292312130
private theorem box14882_13_gram29_checked : box14882_13_gram29.checkToFrom row14882Orientation.signs (fun _ => false) box14882_13_gram28_left = true :=
  Tree.checkToFrom_close_eq box14882_13_gram29_run (by decide +kernel)

private def box14882_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_13_gram28_right.bind (run row14882Orientation.signs 8 0xb320b297b097b9727032927172302130))).map Grid.toRows)
private def box14882_13_gram30_run0 : Option (Grid 12) := box14882_13_gram30_run0Rows.map Grid.ofRows
private theorem box14882_13_gram30_run0_eq : (box14882_13_gram28_right.bind (run row14882Orientation.signs 8 0xb320b297b097b9727032927172302130)) = box14882_13_gram30_run0 := by decide +kernel

private theorem box14882_13_gram30_run : box14882_13_gram28_right.bind (run row14882Orientation.signs 8 0xb320b297b097b9727032927172302130) = box14882_13_gram30_run0 :=
  box14882_13_gram30_run0_eq

def box14882_13_gram30 : Tree 12 := .close 8 0xb320b297b097b9727032927172302130
private theorem box14882_13_gram30_checked : box14882_13_gram30.checkToFrom row14882Orientation.signs (fun _ => false) box14882_13_gram28_right = true :=
  Tree.checkToFrom_close_eq box14882_13_gram30_run (by decide +kernel)

def box14882_13_gram28 : Tree 12 := .split 32 0x72b992712130321072b9b297b97292712130321072b9b297b97292712130321072b9b29792712130321072b99271213032102130729892b732b7b987a276b872 2 3 (87591624416257) box14882_13_gram29 box14882_13_gram30
private theorem box14882_13_gram28_checked : box14882_13_gram28.checkToFrom row14882Orientation.signs (fun _ => false) box14882_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box14882_13_gram28_run box14882_13_gram28_left_eq box14882_13_gram28_right_eq box14882_13_gram29_checked box14882_13_gram30_checked

def box14882_13_gram0 : Tree 12 := .split 3 0x92865183b973 2 7 (115210183657349) box14882_13_gram1 box14882_13_gram28
private theorem box14882_13_gram0_checked : box14882_13_gram0.checkToFrom row14882Orientation.signs (fun _ => false) box14882_13_start = true :=
  Tree.checkToFrom_split_eq box14882_13_gram0_run box14882_13_gram0_left_eq box14882_13_gram0_right_eq box14882_13_gram1_checked box14882_13_gram28_checked

def box14882_13 : CoherenceTree 12 := .box box14882_13_gram0

theorem box14882_13_checked : box14882_13.withAngles row14882Pattern row14882Orientation.signs row14882Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14882Pattern) (s := row14882Orientation.signs) (cuts := row14882Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box14882_13_gram0)
    box14882_13_start_eq box14882_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
