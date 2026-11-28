module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part48.Row14882Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part48.Row14882Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 14882 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box14882_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row14882Pattern row14882Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box14882_14_start : Option (Grid 12) := box14882_14_startRows.map Grid.ofRows
private theorem box14882_14_start_eq : (some (angleStart row14882Pattern row14882Cuts (208959985835573, 209329421742506))) = box14882_14_start := by decide +kernel

private def box14882_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_14_start.bind (run row14882Orientation.signs 5 0xa28692865183b9733210))).map Grid.toRows)
private def box14882_14_gram0_run0 : Option (Grid 12) := box14882_14_gram0_run0Rows.map Grid.ofRows
private theorem box14882_14_gram0_run0_eq : (box14882_14_start.bind (run row14882Orientation.signs 5 0xa28692865183b9733210)) = box14882_14_gram0_run0 := by decide +kernel

private theorem box14882_14_gram0_run : box14882_14_start.bind (run row14882Orientation.signs 5 0xa28692865183b9733210) = box14882_14_gram0_run0 :=
  box14882_14_gram0_run0_eq

private def box14882_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_14_gram0_run0 0 0 2 7 (115280204358797) false).map Grid.toRows)
private def box14882_14_gram0_left : Option (Grid 12) := box14882_14_gram0_leftRows.map Grid.ofRows
private theorem box14882_14_gram0_left_eq : splitChild? row14882Orientation.signs box14882_14_gram0_run0 0 0 2 7 (115280204358797) false = box14882_14_gram0_left := by decide +kernel

private def box14882_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_14_gram0_run0 0 0 2 7 (115280204358797) true).map Grid.toRows)
private def box14882_14_gram0_right : Option (Grid 12) := box14882_14_gram0_rightRows.map Grid.ofRows
private theorem box14882_14_gram0_right_eq : splitChild? row14882Orientation.signs box14882_14_gram0_run0 0 0 2 7 (115280204358797) true = box14882_14_gram0_right := by decide +kernel

private theorem box14882_14_gram1_run : box14882_14_gram0_left.bind (run row14882Orientation.signs 0 0x0) = box14882_14_gram0_left :=
  run_from_zero row14882Orientation.signs 0 box14882_14_gram0_left

private def box14882_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_14_gram0_left 0 0 2 3 (92434833152021) false).map Grid.toRows)
private def box14882_14_gram1_left : Option (Grid 12) := box14882_14_gram1_leftRows.map Grid.ofRows
private theorem box14882_14_gram1_left_eq : splitChild? row14882Orientation.signs box14882_14_gram0_left 0 0 2 3 (92434833152021) false = box14882_14_gram1_left := by decide +kernel

private def box14882_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_14_gram0_left 0 0 2 3 (92434833152021) true).map Grid.toRows)
private def box14882_14_gram1_right : Option (Grid 12) := box14882_14_gram1_rightRows.map Grid.ofRows
private theorem box14882_14_gram1_right_eq : splitChild? row14882Orientation.signs box14882_14_gram0_left 0 0 2 3 (92434833152021) true = box14882_14_gram1_right := by decide +kernel

private def box14882_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_14_gram1_left.bind (run row14882Orientation.signs 2 0x61202130))).map Grid.toRows)
private def box14882_14_gram2_run0 : Option (Grid 12) := box14882_14_gram2_run0Rows.map Grid.ofRows
private theorem box14882_14_gram2_run0_eq : (box14882_14_gram1_left.bind (run row14882Orientation.signs 2 0x61202130)) = box14882_14_gram2_run0 := by decide +kernel

private theorem box14882_14_gram2_run : box14882_14_gram1_left.bind (run row14882Orientation.signs 2 0x61202130) = box14882_14_gram2_run0 :=
  box14882_14_gram2_run0_eq

private def box14882_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_14_gram2_run0 0 0 2 7 (72029283308753) false).map Grid.toRows)
private def box14882_14_gram2_left : Option (Grid 12) := box14882_14_gram2_leftRows.map Grid.ofRows
private theorem box14882_14_gram2_left_eq : splitChild? row14882Orientation.signs box14882_14_gram2_run0 0 0 2 7 (72029283308753) false = box14882_14_gram2_left := by decide +kernel

private def box14882_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_14_gram2_run0 0 0 2 7 (72029283308753) true).map Grid.toRows)
private def box14882_14_gram2_right : Option (Grid 12) := box14882_14_gram2_rightRows.map Grid.ofRows
private theorem box14882_14_gram2_right_eq : splitChild? row14882Orientation.signs box14882_14_gram2_run0 0 0 2 7 (72029283308753) true = box14882_14_gram2_right := by decide +kernel

private def box14882_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_14_gram2_left.bind (run row14882Orientation.signs 1 0x6582))).map Grid.toRows)
private def box14882_14_gram3_run0 : Option (Grid 12) := box14882_14_gram3_run0Rows.map Grid.ofRows
private theorem box14882_14_gram3_run0_eq : (box14882_14_gram2_left.bind (run row14882Orientation.signs 1 0x6582)) = box14882_14_gram3_run0 := by decide +kernel

private theorem box14882_14_gram3_run : box14882_14_gram2_left.bind (run row14882Orientation.signs 1 0x6582) = box14882_14_gram3_run0 :=
  box14882_14_gram3_run0_eq

private def box14882_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_14_gram3_run0 0 0 2 3 (60606597705365) false).map Grid.toRows)
private def box14882_14_gram3_left : Option (Grid 12) := box14882_14_gram3_leftRows.map Grid.ofRows
private theorem box14882_14_gram3_left_eq : splitChild? row14882Orientation.signs box14882_14_gram3_run0 0 0 2 3 (60606597705365) false = box14882_14_gram3_left := by decide +kernel

private def box14882_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_14_gram3_run0 0 0 2 3 (60606597705365) true).map Grid.toRows)
private def box14882_14_gram3_right : Option (Grid 12) := box14882_14_gram3_rightRows.map Grid.ofRows
private theorem box14882_14_gram3_right_eq : splitChild? row14882Orientation.signs box14882_14_gram3_run0 0 0 2 3 (60606597705365) true = box14882_14_gram3_right := by decide +kernel

private def box14882_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_14_gram3_left.bind (run row14882Orientation.signs 1 0x8273))).map Grid.toRows)
private def box14882_14_gram4_run0 : Option (Grid 12) := box14882_14_gram4_run0Rows.map Grid.ofRows
private theorem box14882_14_gram4_run0_eq : (box14882_14_gram3_left.bind (run row14882Orientation.signs 1 0x8273)) = box14882_14_gram4_run0 := by decide +kernel

private theorem box14882_14_gram4_run : box14882_14_gram3_left.bind (run row14882Orientation.signs 1 0x8273) = box14882_14_gram4_run0 :=
  box14882_14_gram4_run0_eq

private def box14882_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_14_gram4_run0 0 0 2 7 (50403822783731) false).map Grid.toRows)
private def box14882_14_gram4_left : Option (Grid 12) := box14882_14_gram4_leftRows.map Grid.ofRows
private theorem box14882_14_gram4_left_eq : splitChild? row14882Orientation.signs box14882_14_gram4_run0 0 0 2 7 (50403822783731) false = box14882_14_gram4_left := by decide +kernel

private def box14882_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_14_gram4_run0 0 0 2 7 (50403822783731) true).map Grid.toRows)
private def box14882_14_gram4_right : Option (Grid 12) := box14882_14_gram4_rightRows.map Grid.ofRows
private theorem box14882_14_gram4_right_eq : splitChild? row14882Orientation.signs box14882_14_gram4_run0 0 0 2 7 (50403822783731) true = box14882_14_gram4_right := by decide +kernel

private def box14882_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_14_gram4_left.bind (run row14882Orientation.signs 13 0x21878265658282656582b8728265b25365828265865282736072))).map Grid.toRows)
private def box14882_14_gram5_run0 : Option (Grid 12) := box14882_14_gram5_run0Rows.map Grid.ofRows
private theorem box14882_14_gram5_run0_eq : (box14882_14_gram4_left.bind (run row14882Orientation.signs 13 0x21878265658282656582b8728265b25365828265865282736072)) = box14882_14_gram5_run0 := by decide +kernel

private theorem box14882_14_gram5_run : box14882_14_gram4_left.bind (run row14882Orientation.signs 13 0x21878265658282656582b8728265b25365828265865282736072) = box14882_14_gram5_run0 :=
  box14882_14_gram5_run0_eq

private def box14882_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_14_gram5_run0 0 0 2 3 (44692479982037) false).map Grid.toRows)
private def box14882_14_gram5_left : Option (Grid 12) := box14882_14_gram5_leftRows.map Grid.ofRows
private theorem box14882_14_gram5_left_eq : splitChild? row14882Orientation.signs box14882_14_gram5_run0 0 0 2 3 (44692479982037) false = box14882_14_gram5_left := by decide +kernel

private def box14882_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_14_gram5_run0 0 0 2 3 (44692479982037) true).map Grid.toRows)
private def box14882_14_gram5_right : Option (Grid 12) := box14882_14_gram5_rightRows.map Grid.ofRows
private theorem box14882_14_gram5_right_eq : splitChild? row14882Orientation.signs box14882_14_gram5_run0 0 0 2 3 (44692479982037) true = box14882_14_gram5_right := by decide +kernel

private def box14882_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_14_gram5_left.bind (run row14882Orientation.signs 24 0xb1a4ba92b972b172a1627132618021307298329892872187a286b285928372839273827380736172b832713270322130))).map Grid.toRows)
private def box14882_14_gram6_run0 : Option (Grid 12) := box14882_14_gram6_run0Rows.map Grid.ofRows
private theorem box14882_14_gram6_run0_eq : (box14882_14_gram5_left.bind (run row14882Orientation.signs 24 0xb1a4ba92b972b172a1627132618021307298329892872187a286b285928372839273827380736172b832713270322130)) = box14882_14_gram6_run0 := by decide +kernel

private theorem box14882_14_gram6_run : box14882_14_gram5_left.bind (run row14882Orientation.signs 24 0xb1a4ba92b972b172a1627132618021307298329892872187a286b285928372839273827380736172b832713270322130) = box14882_14_gram6_run0 :=
  box14882_14_gram6_run0_eq

def box14882_14_gram6 : Tree 12 := .close 24 0xb1a4ba92b972b172a1627132618021307298329892872187a286b285928372839273827380736172b832713270322130
private theorem box14882_14_gram6_checked : box14882_14_gram6.checkToFrom row14882Orientation.signs (fun _ => false) box14882_14_gram5_left = true :=
  Tree.checkToFrom_close_eq box14882_14_gram6_run (by decide +kernel)

private def box14882_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_14_gram5_right.bind (run row14882Orientation.signs 1 0x7230))).map Grid.toRows)
private def box14882_14_gram7_run0 : Option (Grid 12) := box14882_14_gram7_run0Rows.map Grid.ofRows
private theorem box14882_14_gram7_run0_eq : (box14882_14_gram5_right.bind (run row14882Orientation.signs 1 0x7230)) = box14882_14_gram7_run0 := by decide +kernel

private theorem box14882_14_gram7_run : box14882_14_gram5_right.bind (run row14882Orientation.signs 1 0x7230) = box14882_14_gram7_run0 :=
  box14882_14_gram7_run0_eq

def box14882_14_gram7 : Tree 12 := .close 1 0x7230
private theorem box14882_14_gram7_checked : box14882_14_gram7.checkToFrom row14882Orientation.signs (fun _ => false) box14882_14_gram5_right = true :=
  Tree.checkToFrom_close_eq box14882_14_gram7_run (by decide +kernel)

def box14882_14_gram5 : Tree 12 := .split 13 0x21878265658282656582b8728265b25365828265865282736072 2 3 (44692479982037) box14882_14_gram6 box14882_14_gram7
private theorem box14882_14_gram5_checked : box14882_14_gram5.checkToFrom row14882Orientation.signs (fun _ => false) box14882_14_gram4_left = true :=
  Tree.checkToFrom_split_eq box14882_14_gram5_run box14882_14_gram5_left_eq box14882_14_gram5_right_eq box14882_14_gram6_checked box14882_14_gram7_checked

private def box14882_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_14_gram4_right.bind (run row14882Orientation.signs 5 0xb897b9729273b8727032))).map Grid.toRows)
private def box14882_14_gram8_run0 : Option (Grid 12) := box14882_14_gram8_run0Rows.map Grid.ofRows
private theorem box14882_14_gram8_run0_eq : (box14882_14_gram4_right.bind (run row14882Orientation.signs 5 0xb897b9729273b8727032)) = box14882_14_gram8_run0 := by decide +kernel

private theorem box14882_14_gram8_run : box14882_14_gram4_right.bind (run row14882Orientation.signs 5 0xb897b9729273b8727032) = box14882_14_gram8_run0 :=
  box14882_14_gram8_run0_eq

private def box14882_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_14_gram8_run0 0 0 2 3 (44692479982037) false).map Grid.toRows)
private def box14882_14_gram8_left : Option (Grid 12) := box14882_14_gram8_leftRows.map Grid.ofRows
private theorem box14882_14_gram8_left_eq : splitChild? row14882Orientation.signs box14882_14_gram8_run0 0 0 2 3 (44692479982037) false = box14882_14_gram8_left := by decide +kernel

private def box14882_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_14_gram8_run0 0 0 2 3 (44692479982037) true).map Grid.toRows)
private def box14882_14_gram8_right : Option (Grid 12) := box14882_14_gram8_rightRows.map Grid.ofRows
private theorem box14882_14_gram8_right_eq : splitChild? row14882Orientation.signs box14882_14_gram8_run0 0 0 2 3 (44692479982037) true = box14882_14_gram8_right := by decide +kernel

private def box14882_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_14_gram8_left.bind (run row14882Orientation.signs 18 0xb28582656532b8975382b972b2858265b897b9728652b632653292738273b25363722130))).map Grid.toRows)
private def box14882_14_gram9_run0 : Option (Grid 12) := box14882_14_gram9_run0Rows.map Grid.ofRows
private theorem box14882_14_gram9_run0_eq : (box14882_14_gram8_left.bind (run row14882Orientation.signs 18 0xb28582656532b8975382b972b2858265b897b9728652b632653292738273b25363722130)) = box14882_14_gram9_run0 := by decide +kernel

private theorem box14882_14_gram9_run : box14882_14_gram8_left.bind (run row14882Orientation.signs 18 0xb28582656532b8975382b972b2858265b897b9728652b632653292738273b25363722130) = box14882_14_gram9_run0 :=
  box14882_14_gram9_run0_eq

private def box14882_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_14_gram9_run0 0 0 2 7 (61216553046242) false).map Grid.toRows)
private def box14882_14_gram9_left : Option (Grid 12) := box14882_14_gram9_leftRows.map Grid.ofRows
private theorem box14882_14_gram9_left_eq : splitChild? row14882Orientation.signs box14882_14_gram9_run0 0 0 2 7 (61216553046242) false = box14882_14_gram9_left := by decide +kernel

private def box14882_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_14_gram9_run0 0 0 2 7 (61216553046242) true).map Grid.toRows)
private def box14882_14_gram9_right : Option (Grid 12) := box14882_14_gram9_rightRows.map Grid.ofRows
private theorem box14882_14_gram9_right_eq : splitChild? row14882Orientation.signs box14882_14_gram9_run0 0 0 2 7 (61216553046242) true = box14882_14_gram9_right := by decide +kernel

private def box14882_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_14_gram9_left.bind (run row14882Orientation.signs 32 0x72a1a761a180618061a886b781a6a896a296a186a086a1b4ba92b972b872b6729672a0628652b132618086b7b3879287a896a296a286b2859683927382738073b872b67296726372607271327032))).map Grid.toRows)
private def box14882_14_gram10_run0 : Option (Grid 12) := box14882_14_gram10_run0Rows.map Grid.ofRows
private theorem box14882_14_gram10_run0_eq : (box14882_14_gram9_left.bind (run row14882Orientation.signs 32 0x72a1a761a180618061a886b781a6a896a296a186a086a1b4ba92b972b872b6729672a0628652b132618086b7b3879287a896a296a286b2859683927382738073b872b67296726372607271327032)) = box14882_14_gram10_run0 := by decide +kernel

private def box14882_14_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_14_gram10_run0.bind (run row14882Orientation.signs 7 0x72a1a761a180618061a886b781a6))).map Grid.toRows)
private def box14882_14_gram10_run32 : Option (Grid 12) := box14882_14_gram10_run32Rows.map Grid.ofRows
private theorem box14882_14_gram10_run32_eq : (box14882_14_gram10_run0.bind (run row14882Orientation.signs 7 0x72a1a761a180618061a886b781a6)) = box14882_14_gram10_run32 := by decide +kernel

private theorem box14882_14_gram10_run : box14882_14_gram9_left.bind (run row14882Orientation.signs 39 0x72a1a761a180618061a886b781a6a896a296a186a086a1b4ba92b972b872b6729672a0628652b132618086b7b3879287a896a296a286b2859683927382738073b872b67296726372607271327032) = box14882_14_gram10_run32 :=
  run_from_eq row14882Orientation.signs 32 7 0x72a1a761a180618061a886b781a6a896a296a186a086a1b4ba92b972b872b6729672a0628652b132618086b7b3879287a896a296a286b2859683927382738073b872b67296726372607271327032 box14882_14_gram10_run0_eq (box14882_14_gram10_run32_eq)

def box14882_14_gram10 : Tree 12 := .close 39 0x72a1a761a180618061a886b781a6a896a296a186a086a1b4ba92b972b872b6729672a0628652b132618086b7b3879287a896a296a286b2859683927382738073b872b67296726372607271327032
private theorem box14882_14_gram10_checked : box14882_14_gram10.checkToFrom row14882Orientation.signs (fun _ => false) box14882_14_gram9_left = true :=
  Tree.checkToFrom_close_eq box14882_14_gram10_run (by decide +kernel)

private def box14882_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_14_gram9_right.bind (run row14882Orientation.signs 20 0x83a9a362a281a861a1b4ba92b972b132a896a296b28596726132b89796839273b972b37263726172))).map Grid.toRows)
private def box14882_14_gram11_run0 : Option (Grid 12) := box14882_14_gram11_run0Rows.map Grid.ofRows
private theorem box14882_14_gram11_run0_eq : (box14882_14_gram9_right.bind (run row14882Orientation.signs 20 0x83a9a362a281a861a1b4ba92b972b132a896a296b28596726132b89796839273b972b37263726172)) = box14882_14_gram11_run0 := by decide +kernel

private theorem box14882_14_gram11_run : box14882_14_gram9_right.bind (run row14882Orientation.signs 20 0x83a9a362a281a861a1b4ba92b972b132a896a296b28596726132b89796839273b972b37263726172) = box14882_14_gram11_run0 :=
  box14882_14_gram11_run0_eq

def box14882_14_gram11 : Tree 12 := .close 20 0x83a9a362a281a861a1b4ba92b972b132a896a296b28596726132b89796839273b972b37263726172
private theorem box14882_14_gram11_checked : box14882_14_gram11.checkToFrom row14882Orientation.signs (fun _ => false) box14882_14_gram9_right = true :=
  Tree.checkToFrom_close_eq box14882_14_gram11_run (by decide +kernel)

def box14882_14_gram9 : Tree 12 := .split 18 0xb28582656532b8975382b972b2858265b897b9728652b632653292738273b25363722130 2 7 (61216553046242) box14882_14_gram10 box14882_14_gram11
private theorem box14882_14_gram9_checked : box14882_14_gram9.checkToFrom row14882Orientation.signs (fun _ => false) box14882_14_gram8_left = true :=
  Tree.checkToFrom_split_eq box14882_14_gram9_run box14882_14_gram9_left_eq box14882_14_gram9_right_eq box14882_14_gram10_checked box14882_14_gram11_checked

private def box14882_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_14_gram8_right.bind (run row14882Orientation.signs 32 0x21a6a29661a5a1b4ba92a59295825182b97296726172a1626532a28192718271a8906180a296a586a086b2858265a1b4819392738073ba92a892b972967263726072a06286526532713260329271827172309130b897b187a286b28592738273817321739073b9726372713251327032927172302130))).map Grid.toRows)
private def box14882_14_gram12_run0 : Option (Grid 12) := box14882_14_gram12_run0Rows.map Grid.ofRows
private theorem box14882_14_gram12_run0_eq : (box14882_14_gram8_right.bind (run row14882Orientation.signs 32 0x21a6a29661a5a1b4ba92a59295825182b97296726172a1626532a28192718271a8906180a296a586a086b2858265a1b4819392738073ba92a892b972967263726072a06286526532713260329271827172309130b897b187a286b28592738273817321739073b9726372713251327032927172302130)) = box14882_14_gram12_run0 := by decide +kernel

private def box14882_14_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_14_gram12_run0.bind (run row14882Orientation.signs 27 0x21a6a29661a5a1b4ba92a59295825182b97296726172a1626532a28192718271a8906180a296a586a086b2858265a1b4819392738073))).map Grid.toRows)
private def box14882_14_gram12_run32 : Option (Grid 12) := box14882_14_gram12_run32Rows.map Grid.ofRows
private theorem box14882_14_gram12_run32_eq : (box14882_14_gram12_run0.bind (run row14882Orientation.signs 27 0x21a6a29661a5a1b4ba92a59295825182b97296726172a1626532a28192718271a8906180a296a586a086b2858265a1b4819392738073)) = box14882_14_gram12_run32 := by decide +kernel

private theorem box14882_14_gram12_run : box14882_14_gram8_right.bind (run row14882Orientation.signs 59 0x21a6a29661a5a1b4ba92a59295825182b97296726172a1626532a28192718271a8906180a296a586a086b2858265a1b4819392738073ba92a892b972967263726072a06286526532713260329271827172309130b897b187a286b28592738273817321739073b9726372713251327032927172302130) = box14882_14_gram12_run32 :=
  run_from_eq row14882Orientation.signs 32 27 0x21a6a29661a5a1b4ba92a59295825182b97296726172a1626532a28192718271a8906180a296a586a086b2858265a1b4819392738073ba92a892b972967263726072a06286526532713260329271827172309130b897b187a286b28592738273817321739073b9726372713251327032927172302130 box14882_14_gram12_run0_eq (box14882_14_gram12_run32_eq)

def box14882_14_gram12 : Tree 12 := .close 59 0x21a6a29661a5a1b4ba92a59295825182b97296726172a1626532a28192718271a8906180a296a586a086b2858265a1b4819392738073ba92a892b972967263726072a06286526532713260329271827172309130b897b187a286b28592738273817321739073b9726372713251327032927172302130
private theorem box14882_14_gram12_checked : box14882_14_gram12.checkToFrom row14882Orientation.signs (fun _ => false) box14882_14_gram8_right = true :=
  Tree.checkToFrom_close_eq box14882_14_gram12_run (by decide +kernel)

def box14882_14_gram8 : Tree 12 := .split 5 0xb897b9729273b8727032 2 3 (44692479982037) box14882_14_gram9 box14882_14_gram12
private theorem box14882_14_gram8_checked : box14882_14_gram8.checkToFrom row14882Orientation.signs (fun _ => false) box14882_14_gram4_right = true :=
  Tree.checkToFrom_split_eq box14882_14_gram8_run box14882_14_gram8_left_eq box14882_14_gram8_right_eq box14882_14_gram9_checked box14882_14_gram12_checked

def box14882_14_gram4 : Tree 12 := .split 1 0x8273 2 7 (50403822783731) box14882_14_gram5 box14882_14_gram8
private theorem box14882_14_gram4_checked : box14882_14_gram4.checkToFrom row14882Orientation.signs (fun _ => false) box14882_14_gram3_left = true :=
  Tree.checkToFrom_split_eq box14882_14_gram4_run box14882_14_gram4_left_eq box14882_14_gram4_right_eq box14882_14_gram5_checked box14882_14_gram8_checked

private def box14882_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_14_gram3_right.bind (run row14882Orientation.signs 1 0x7230))).map Grid.toRows)
private def box14882_14_gram13_run0 : Option (Grid 12) := box14882_14_gram13_run0Rows.map Grid.ofRows
private theorem box14882_14_gram13_run0_eq : (box14882_14_gram3_right.bind (run row14882Orientation.signs 1 0x7230)) = box14882_14_gram13_run0 := by decide +kernel

private theorem box14882_14_gram13_run : box14882_14_gram3_right.bind (run row14882Orientation.signs 1 0x7230) = box14882_14_gram13_run0 :=
  box14882_14_gram13_run0_eq

def box14882_14_gram13 : Tree 12 := .close 1 0x7230
private theorem box14882_14_gram13_checked : box14882_14_gram13.checkToFrom row14882Orientation.signs (fun _ => false) box14882_14_gram3_right = true :=
  Tree.checkToFrom_close_eq box14882_14_gram13_run (by decide +kernel)

def box14882_14_gram3 : Tree 12 := .split 1 0x6582 2 3 (60606597705365) box14882_14_gram4 box14882_14_gram13
private theorem box14882_14_gram3_checked : box14882_14_gram3.checkToFrom row14882Orientation.signs (fun _ => false) box14882_14_gram2_left = true :=
  Tree.checkToFrom_split_eq box14882_14_gram3_run box14882_14_gram3_left_eq box14882_14_gram3_right_eq box14882_14_gram4_checked box14882_14_gram13_checked

private theorem box14882_14_gram14_run : box14882_14_gram2_right.bind (run row14882Orientation.signs 0 0x0) = box14882_14_gram2_right :=
  run_from_zero row14882Orientation.signs 0 box14882_14_gram2_right

private def box14882_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_14_gram2_right 0 0 2 3 (60606597705365) false).map Grid.toRows)
private def box14882_14_gram14_left : Option (Grid 12) := box14882_14_gram14_leftRows.map Grid.ofRows
private theorem box14882_14_gram14_left_eq : splitChild? row14882Orientation.signs box14882_14_gram2_right 0 0 2 3 (60606597705365) false = box14882_14_gram14_left := by decide +kernel

private def box14882_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_14_gram2_right 0 0 2 3 (60606597705365) true).map Grid.toRows)
private def box14882_14_gram14_right : Option (Grid 12) := box14882_14_gram14_rightRows.map Grid.ofRows
private theorem box14882_14_gram14_right_eq : splitChild? row14882Orientation.signs box14882_14_gram2_right 0 0 2 3 (60606597705365) true = box14882_14_gram14_right := by decide +kernel

private def box14882_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_14_gram14_left.bind (run row14882Orientation.signs 5 0xb987b872618082736032))).map Grid.toRows)
private def box14882_14_gram15_run0 : Option (Grid 12) := box14882_14_gram15_run0Rows.map Grid.ofRows
private theorem box14882_14_gram15_run0_eq : (box14882_14_gram14_left.bind (run row14882Orientation.signs 5 0xb987b872618082736032)) = box14882_14_gram15_run0 := by decide +kernel

private theorem box14882_14_gram15_run : box14882_14_gram14_left.bind (run row14882Orientation.signs 5 0xb987b872618082736032) = box14882_14_gram15_run0 :=
  box14882_14_gram15_run0_eq

private def box14882_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_14_gram15_run0 0 0 2 7 (93654743833775) false).map Grid.toRows)
private def box14882_14_gram15_left : Option (Grid 12) := box14882_14_gram15_leftRows.map Grid.ofRows
private theorem box14882_14_gram15_left_eq : splitChild? row14882Orientation.signs box14882_14_gram15_run0 0 0 2 7 (93654743833775) false = box14882_14_gram15_left := by decide +kernel

private def box14882_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_14_gram15_run0 0 0 2 7 (93654743833775) true).map Grid.toRows)
private def box14882_14_gram15_right : Option (Grid 12) := box14882_14_gram15_rightRows.map Grid.ofRows
private theorem box14882_14_gram15_right_eq : splitChild? row14882Orientation.signs box14882_14_gram15_run0 0 0 2 7 (93654743833775) true = box14882_14_gram15_right := by decide +kernel

private theorem box14882_14_gram16_run : box14882_14_gram15_left.bind (run row14882Orientation.signs 0 0x0) = box14882_14_gram15_left :=
  run_from_zero row14882Orientation.signs 0 box14882_14_gram15_left

private def box14882_14_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_14_gram15_left 0 0 2 3 (44692479982037) false).map Grid.toRows)
private def box14882_14_gram16_left : Option (Grid 12) := box14882_14_gram16_leftRows.map Grid.ofRows
private theorem box14882_14_gram16_left_eq : splitChild? row14882Orientation.signs box14882_14_gram15_left 0 0 2 3 (44692479982037) false = box14882_14_gram16_left := by decide +kernel

private def box14882_14_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_14_gram15_left 0 0 2 3 (44692479982037) true).map Grid.toRows)
private def box14882_14_gram16_right : Option (Grid 12) := box14882_14_gram16_rightRows.map Grid.ofRows
private theorem box14882_14_gram16_right_eq : splitChild? row14882Orientation.signs box14882_14_gram15_left 0 0 2 3 (44692479982037) true = box14882_14_gram16_right := by decide +kernel

private def box14882_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_14_gram16_left.bind (run row14882Orientation.signs 10 0x86b7b632b132b285b897b9729273827363722130))).map Grid.toRows)
private def box14882_14_gram17_run0 : Option (Grid 12) := box14882_14_gram17_run0Rows.map Grid.ofRows
private theorem box14882_14_gram17_run0_eq : (box14882_14_gram16_left.bind (run row14882Orientation.signs 10 0x86b7b632b132b285b897b9729273827363722130)) = box14882_14_gram17_run0 := by decide +kernel

private theorem box14882_14_gram17_run : box14882_14_gram16_left.bind (run row14882Orientation.signs 10 0x86b7b632b132b285b897b9729273827363722130) = box14882_14_gram17_run0 :=
  box14882_14_gram17_run0_eq

private def box14882_14_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_14_gram17_run0 0 0 2 7 (82842013571264) false).map Grid.toRows)
private def box14882_14_gram17_left : Option (Grid 12) := box14882_14_gram17_leftRows.map Grid.ofRows
private theorem box14882_14_gram17_left_eq : splitChild? row14882Orientation.signs box14882_14_gram17_run0 0 0 2 7 (82842013571264) false = box14882_14_gram17_left := by decide +kernel

private def box14882_14_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_14_gram17_run0 0 0 2 7 (82842013571264) true).map Grid.toRows)
private def box14882_14_gram17_right : Option (Grid 12) := box14882_14_gram17_rightRows.map Grid.ofRows
private theorem box14882_14_gram17_right_eq : splitChild? row14882Orientation.signs box14882_14_gram17_run0 0 0 2 7 (82842013571264) true = box14882_14_gram17_right := by decide +kernel

private def box14882_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_14_gram17_left.bind (run row14882Orientation.signs 32 0x81a6a1b4a893ba92a362a23186a9a398a1b4a193ba92a892a362a281a861a18086b7b285a1b4ba92a892b672a062b132b897a296a286b2858265b972967265326132603286b7b897968392738273b972b6726372))).map Grid.toRows)
private def box14882_14_gram18_run0 : Option (Grid 12) := box14882_14_gram18_run0Rows.map Grid.ofRows
private theorem box14882_14_gram18_run0_eq : (box14882_14_gram17_left.bind (run row14882Orientation.signs 32 0x81a6a1b4a893ba92a362a23186a9a398a1b4a193ba92a892a362a281a861a18086b7b285a1b4ba92a892b672a062b132b897a296a286b2858265b972967265326132603286b7b897968392738273b972b6726372)) = box14882_14_gram18_run0 := by decide +kernel

private def box14882_14_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_14_gram18_run0.bind (run row14882Orientation.signs 10 0x81a6a1b4a893ba92a362a23186a9a398a1b4a193))).map Grid.toRows)
private def box14882_14_gram18_run32 : Option (Grid 12) := box14882_14_gram18_run32Rows.map Grid.ofRows
private theorem box14882_14_gram18_run32_eq : (box14882_14_gram18_run0.bind (run row14882Orientation.signs 10 0x81a6a1b4a893ba92a362a23186a9a398a1b4a193)) = box14882_14_gram18_run32 := by decide +kernel

private theorem box14882_14_gram18_run : box14882_14_gram17_left.bind (run row14882Orientation.signs 42 0x81a6a1b4a893ba92a362a23186a9a398a1b4a193ba92a892a362a281a861a18086b7b285a1b4ba92a892b672a062b132b897a296a286b2858265b972967265326132603286b7b897968392738273b972b6726372) = box14882_14_gram18_run32 :=
  run_from_eq row14882Orientation.signs 32 10 0x81a6a1b4a893ba92a362a23186a9a398a1b4a193ba92a892a362a281a861a18086b7b285a1b4ba92a892b672a062b132b897a296a286b2858265b972967265326132603286b7b897968392738273b972b6726372 box14882_14_gram18_run0_eq (box14882_14_gram18_run32_eq)

def box14882_14_gram18 : Tree 12 := .close 42 0x81a6a1b4a893ba92a362a23186a9a398a1b4a193ba92a892a362a281a861a18086b7b285a1b4ba92a892b672a062b132b897a296a286b2858265b972967265326132603286b7b897968392738273b972b6726372
private theorem box14882_14_gram18_checked : box14882_14_gram18.checkToFrom row14882Orientation.signs (fun _ => false) box14882_14_gram17_left = true :=
  Tree.checkToFrom_close_eq box14882_14_gram18_run (by decide +kernel)

private def box14882_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_14_gram17_right.bind (run row14882Orientation.signs 32 0xa861a89086a961a886b7a1b4a893a193ba92a362a062b632b132a281a081a861a890a18086b7b387a296b285a1b4ba92a892b672a062b132a081a03196b7b897a896a296a286b285a1b4ba92b9729672a3626132603296b786b7b897a296968392738273b972b6726372))).map Grid.toRows)
private def box14882_14_gram19_run0 : Option (Grid 12) := box14882_14_gram19_run0Rows.map Grid.ofRows
private theorem box14882_14_gram19_run0_eq : (box14882_14_gram17_right.bind (run row14882Orientation.signs 32 0xa861a89086a961a886b7a1b4a893a193ba92a362a062b632b132a281a081a861a890a18086b7b387a296b285a1b4ba92a892b672a062b132a081a03196b7b897a896a296a286b285a1b4ba92b9729672a3626132603296b786b7b897a296968392738273b972b6726372)) = box14882_14_gram19_run0 := by decide +kernel

private def box14882_14_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_14_gram19_run0.bind (run row14882Orientation.signs 21 0xa861a89086a961a886b7a1b4a893a193ba92a362a062b632b132a281a081a861a890a18086b7b387a296))).map Grid.toRows)
private def box14882_14_gram19_run32 : Option (Grid 12) := box14882_14_gram19_run32Rows.map Grid.ofRows
private theorem box14882_14_gram19_run32_eq : (box14882_14_gram19_run0.bind (run row14882Orientation.signs 21 0xa861a89086a961a886b7a1b4a893a193ba92a362a062b632b132a281a081a861a890a18086b7b387a296)) = box14882_14_gram19_run32 := by decide +kernel

private theorem box14882_14_gram19_run : box14882_14_gram17_right.bind (run row14882Orientation.signs 53 0xa861a89086a961a886b7a1b4a893a193ba92a362a062b632b132a281a081a861a890a18086b7b387a296b285a1b4ba92a892b672a062b132a081a03196b7b897a896a296a286b285a1b4ba92b9729672a3626132603296b786b7b897a296968392738273b972b6726372) = box14882_14_gram19_run32 :=
  run_from_eq row14882Orientation.signs 32 21 0xa861a89086a961a886b7a1b4a893a193ba92a362a062b632b132a281a081a861a890a18086b7b387a296b285a1b4ba92a892b672a062b132a081a03196b7b897a896a296a286b285a1b4ba92b9729672a3626132603296b786b7b897a296968392738273b972b6726372 box14882_14_gram19_run0_eq (box14882_14_gram19_run32_eq)

def box14882_14_gram19 : Tree 12 := .close 53 0xa861a89086a961a886b7a1b4a893a193ba92a362a062b632b132a281a081a861a890a18086b7b387a296b285a1b4ba92a892b672a062b132a081a03196b7b897a896a296a286b285a1b4ba92b9729672a3626132603296b786b7b897a296968392738273b972b6726372
private theorem box14882_14_gram19_checked : box14882_14_gram19.checkToFrom row14882Orientation.signs (fun _ => false) box14882_14_gram17_right = true :=
  Tree.checkToFrom_close_eq box14882_14_gram19_run (by decide +kernel)

def box14882_14_gram17 : Tree 12 := .split 10 0x86b7b632b132b285b897b9729273827363722130 2 7 (82842013571264) box14882_14_gram18 box14882_14_gram19
private theorem box14882_14_gram17_checked : box14882_14_gram17.checkToFrom row14882Orientation.signs (fun _ => false) box14882_14_gram16_left = true :=
  Tree.checkToFrom_split_eq box14882_14_gram17_run box14882_14_gram17_left_eq box14882_14_gram17_right_eq box14882_14_gram18_checked box14882_14_gram19_checked

private def box14882_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_14_gram16_right.bind (run row14882Orientation.signs 16 0xb132b03240b1b187a286b285b897b097b97292738273713251327032b0212130))).map Grid.toRows)
private def box14882_14_gram20_run0 : Option (Grid 12) := box14882_14_gram20_run0Rows.map Grid.ofRows
private theorem box14882_14_gram20_run0_eq : (box14882_14_gram16_right.bind (run row14882Orientation.signs 16 0xb132b03240b1b187a286b285b897b097b97292738273713251327032b0212130)) = box14882_14_gram20_run0 := by decide +kernel

private theorem box14882_14_gram20_run : box14882_14_gram16_right.bind (run row14882Orientation.signs 16 0xb132b03240b1b187a286b285b897b097b97292738273713251327032b0212130) = box14882_14_gram20_run0 :=
  box14882_14_gram20_run0_eq

private def box14882_14_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_14_gram20_run0 0 0 2 7 (82842013571264) false).map Grid.toRows)
private def box14882_14_gram20_left : Option (Grid 12) := box14882_14_gram20_leftRows.map Grid.ofRows
private theorem box14882_14_gram20_left_eq : splitChild? row14882Orientation.signs box14882_14_gram20_run0 0 0 2 7 (82842013571264) false = box14882_14_gram20_left := by decide +kernel

private def box14882_14_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_14_gram20_run0 0 0 2 7 (82842013571264) true).map Grid.toRows)
private def box14882_14_gram20_right : Option (Grid 12) := box14882_14_gram20_rightRows.map Grid.ofRows
private theorem box14882_14_gram20_right_eq : splitChild? row14882Orientation.signs box14882_14_gram20_run0 0 0 2 7 (82842013571264) true = box14882_14_gram20_right := by decide +kernel

private def box14882_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_14_gram20_left.bind (run row14882Orientation.signs 23 0x21a6a29661a5a1b4ba92a5929582a182b97296726532a896a296a586a286b2859683967386739273827363726172))).map Grid.toRows)
private def box14882_14_gram21_run0 : Option (Grid 12) := box14882_14_gram21_run0Rows.map Grid.ofRows
private theorem box14882_14_gram21_run0_eq : (box14882_14_gram20_left.bind (run row14882Orientation.signs 23 0x21a6a29661a5a1b4ba92a5929582a182b97296726532a896a296a586a286b2859683967386739273827363726172)) = box14882_14_gram21_run0 := by decide +kernel

private theorem box14882_14_gram21_run : box14882_14_gram20_left.bind (run row14882Orientation.signs 23 0x21a6a29661a5a1b4ba92a5929582a182b97296726532a896a296a586a286b2859683967386739273827363726172) = box14882_14_gram21_run0 :=
  box14882_14_gram21_run0_eq

def box14882_14_gram21 : Tree 12 := .close 23 0x21a6a29661a5a1b4ba92a5929582a182b97296726532a896a296a586a286b2859683967386739273827363726172
private theorem box14882_14_gram21_checked : box14882_14_gram21.checkToFrom row14882Orientation.signs (fun _ => false) box14882_14_gram20_left = true :=
  Tree.checkToFrom_close_eq box14882_14_gram21_run (by decide +kernel)

private def box14882_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_14_gram20_right.bind (run row14882Orientation.signs 20 0xa890a810a1b4a0b48193ba92b972a172a762a0629130a29696839273907380739672637260727032))).map Grid.toRows)
private def box14882_14_gram22_run0 : Option (Grid 12) := box14882_14_gram22_run0Rows.map Grid.ofRows
private theorem box14882_14_gram22_run0_eq : (box14882_14_gram20_right.bind (run row14882Orientation.signs 20 0xa890a810a1b4a0b48193ba92b972a172a762a0629130a29696839273907380739672637260727032)) = box14882_14_gram22_run0 := by decide +kernel

private theorem box14882_14_gram22_run : box14882_14_gram20_right.bind (run row14882Orientation.signs 20 0xa890a810a1b4a0b48193ba92b972a172a762a0629130a29696839273907380739672637260727032) = box14882_14_gram22_run0 :=
  box14882_14_gram22_run0_eq

def box14882_14_gram22 : Tree 12 := .close 20 0xa890a810a1b4a0b48193ba92b972a172a762a0629130a29696839273907380739672637260727032
private theorem box14882_14_gram22_checked : box14882_14_gram22.checkToFrom row14882Orientation.signs (fun _ => false) box14882_14_gram20_right = true :=
  Tree.checkToFrom_close_eq box14882_14_gram22_run (by decide +kernel)

def box14882_14_gram20 : Tree 12 := .split 16 0xb132b03240b1b187a286b285b897b097b97292738273713251327032b0212130 2 7 (82842013571264) box14882_14_gram21 box14882_14_gram22
private theorem box14882_14_gram20_checked : box14882_14_gram20.checkToFrom row14882Orientation.signs (fun _ => false) box14882_14_gram16_right = true :=
  Tree.checkToFrom_split_eq box14882_14_gram20_run box14882_14_gram20_left_eq box14882_14_gram20_right_eq box14882_14_gram21_checked box14882_14_gram22_checked

def box14882_14_gram16 : Tree 12 := .split 0 0x0 2 3 (44692479982037) box14882_14_gram17 box14882_14_gram20
private theorem box14882_14_gram16_checked : box14882_14_gram16.checkToFrom row14882Orientation.signs (fun _ => false) box14882_14_gram15_left = true :=
  Tree.checkToFrom_split_eq box14882_14_gram16_run box14882_14_gram16_left_eq box14882_14_gram16_right_eq box14882_14_gram17_checked box14882_14_gram20_checked

private def box14882_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_14_gram15_right.bind (run row14882Orientation.signs 2 0xb2736072))).map Grid.toRows)
private def box14882_14_gram23_run0 : Option (Grid 12) := box14882_14_gram23_run0Rows.map Grid.ofRows
private theorem box14882_14_gram23_run0_eq : (box14882_14_gram15_right.bind (run row14882Orientation.signs 2 0xb2736072)) = box14882_14_gram23_run0 := by decide +kernel

private theorem box14882_14_gram23_run : box14882_14_gram15_right.bind (run row14882Orientation.signs 2 0xb2736072) = box14882_14_gram23_run0 :=
  box14882_14_gram23_run0_eq

private def box14882_14_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_14_gram23_run0 0 0 2 3 (44692479982037) false).map Grid.toRows)
private def box14882_14_gram23_left : Option (Grid 12) := box14882_14_gram23_leftRows.map Grid.ofRows
private theorem box14882_14_gram23_left_eq : splitChild? row14882Orientation.signs box14882_14_gram23_run0 0 0 2 3 (44692479982037) false = box14882_14_gram23_left := by decide +kernel

private def box14882_14_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_14_gram23_run0 0 0 2 3 (44692479982037) true).map Grid.toRows)
private def box14882_14_gram23_right : Option (Grid 12) := box14882_14_gram23_rightRows.map Grid.ofRows
private theorem box14882_14_gram23_right_eq : splitChild? row14882Orientation.signs box14882_14_gram23_run0 0 0 2 3 (44692479982037) true = box14882_14_gram23_right := by decide +kernel

private def box14882_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_14_gram23_left.bind (run row14882Orientation.signs 32 0xb1a4ba93a193a362a281a861a89061a9a398a1b4ba93a193a362a062a281a081a890a180a1b4ba92a062a281a081a031a896a296a1b492b3b273ba92b372a362b13296b786b7a296a286b63296b786b7b89792b3b273b972b372b632b2739273827390738073b37263726172703260322130))).map Grid.toRows)
private def box14882_14_gram24_run0 : Option (Grid 12) := box14882_14_gram24_run0Rows.map Grid.ofRows
private theorem box14882_14_gram24_run0_eq : (box14882_14_gram23_left.bind (run row14882Orientation.signs 32 0xb1a4ba93a193a362a281a861a89061a9a398a1b4ba93a193a362a062a281a081a890a180a1b4ba92a062a281a081a031a896a296a1b492b3b273ba92b372a362b13296b786b7a296a286b63296b786b7b89792b3b273b972b372b632b2739273827390738073b37263726172703260322130)) = box14882_14_gram24_run0 := by decide +kernel

private def box14882_14_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_14_gram24_run0.bind (run row14882Orientation.signs 25 0xb1a4ba93a193a362a281a861a89061a9a398a1b4ba93a193a362a062a281a081a890a180a1b4ba92a062a281a081a031a896))).map Grid.toRows)
private def box14882_14_gram24_run32 : Option (Grid 12) := box14882_14_gram24_run32Rows.map Grid.ofRows
private theorem box14882_14_gram24_run32_eq : (box14882_14_gram24_run0.bind (run row14882Orientation.signs 25 0xb1a4ba93a193a362a281a861a89061a9a398a1b4ba93a193a362a062a281a081a890a180a1b4ba92a062a281a081a031a896)) = box14882_14_gram24_run32 := by decide +kernel

private theorem box14882_14_gram24_run : box14882_14_gram23_left.bind (run row14882Orientation.signs 57 0xb1a4ba93a193a362a281a861a89061a9a398a1b4ba93a193a362a062a281a081a890a180a1b4ba92a062a281a081a031a896a296a1b492b3b273ba92b372a362b13296b786b7a296a286b63296b786b7b89792b3b273b972b372b632b2739273827390738073b37263726172703260322130) = box14882_14_gram24_run32 :=
  run_from_eq row14882Orientation.signs 32 25 0xb1a4ba93a193a362a281a861a89061a9a398a1b4ba93a193a362a062a281a081a890a180a1b4ba92a062a281a081a031a896a296a1b492b3b273ba92b372a362b13296b786b7a296a286b63296b786b7b89792b3b273b972b372b632b2739273827390738073b37263726172703260322130 box14882_14_gram24_run0_eq (box14882_14_gram24_run32_eq)

def box14882_14_gram24 : Tree 12 := .close 57 0xb1a4ba93a193a362a281a861a89061a9a398a1b4ba93a193a362a062a281a081a890a180a1b4ba92a062a281a081a031a896a296a1b492b3b273ba92b372a362b13296b786b7a296a286b63296b786b7b89792b3b273b972b372b632b2739273827390738073b37263726172703260322130
private theorem box14882_14_gram24_checked : box14882_14_gram24.checkToFrom row14882Orientation.signs (fun _ => false) box14882_14_gram23_left = true :=
  Tree.checkToFrom_close_eq box14882_14_gram24_run (by decide +kernel)

private def box14882_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_14_gram23_right.bind (run row14882Orientation.signs 32 0x3120217661b4b6326321648064a994a661b464814081846194b084b0849064a994a661b4408194b084b0648064a994a6408194b084b06480408184b0408184b09683843242b140b142b096b786b7b632b132b03240b1b387b187b285b897b097b972b132613260328193927382739173907380736372713270322130))).map Grid.toRows)
private def box14882_14_gram25_run0 : Option (Grid 12) := box14882_14_gram25_run0Rows.map Grid.ofRows
private theorem box14882_14_gram25_run0_eq : (box14882_14_gram23_right.bind (run row14882Orientation.signs 32 0x3120217661b4b6326321648064a994a661b464814081846194b084b0849064a994a661b4408194b084b0648064a994a6408194b084b06480408184b0408184b09683843242b140b142b096b786b7b632b132b03240b1b387b187b285b897b097b972b132613260328193927382739173907380736372713270322130)) = box14882_14_gram25_run0 := by decide +kernel

private def box14882_14_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_14_gram25_run0.bind (run row14882Orientation.signs 30 0x3120217661b4b6326321648064a994a661b464814081846194b084b0849064a994a661b4408194b084b0648064a994a6408194b084b06480408184b0))).map Grid.toRows)
private def box14882_14_gram25_run32 : Option (Grid 12) := box14882_14_gram25_run32Rows.map Grid.ofRows
private theorem box14882_14_gram25_run32_eq : (box14882_14_gram25_run0.bind (run row14882Orientation.signs 30 0x3120217661b4b6326321648064a994a661b464814081846194b084b0849064a994a661b4408194b084b0648064a994a6408194b084b06480408184b0)) = box14882_14_gram25_run32 := by decide +kernel

private theorem box14882_14_gram25_run : box14882_14_gram23_right.bind (run row14882Orientation.signs 62 0x3120217661b4b6326321648064a994a661b464814081846194b084b0849064a994a661b4408194b084b0648064a994a6408194b084b06480408184b0408184b09683843242b140b142b096b786b7b632b132b03240b1b387b187b285b897b097b972b132613260328193927382739173907380736372713270322130) = box14882_14_gram25_run32 :=
  run_from_eq row14882Orientation.signs 32 30 0x3120217661b4b6326321648064a994a661b464814081846194b084b0849064a994a661b4408194b084b0648064a994a6408194b084b06480408184b0408184b09683843242b140b142b096b786b7b632b132b03240b1b387b187b285b897b097b972b132613260328193927382739173907380736372713270322130 box14882_14_gram25_run0_eq (box14882_14_gram25_run32_eq)

def box14882_14_gram25 : Tree 12 := .close 62 0x3120217661b4b6326321648064a994a661b464814081846194b084b0849064a994a661b4408194b084b0648064a994a6408194b084b06480408184b0408184b09683843242b140b142b096b786b7b632b132b03240b1b387b187b285b897b097b972b132613260328193927382739173907380736372713270322130
private theorem box14882_14_gram25_checked : box14882_14_gram25.checkToFrom row14882Orientation.signs (fun _ => false) box14882_14_gram23_right = true :=
  Tree.checkToFrom_close_eq box14882_14_gram25_run (by decide +kernel)

def box14882_14_gram23 : Tree 12 := .split 2 0xb2736072 2 3 (44692479982037) box14882_14_gram24 box14882_14_gram25
private theorem box14882_14_gram23_checked : box14882_14_gram23.checkToFrom row14882Orientation.signs (fun _ => false) box14882_14_gram15_right = true :=
  Tree.checkToFrom_split_eq box14882_14_gram23_run box14882_14_gram23_left_eq box14882_14_gram23_right_eq box14882_14_gram24_checked box14882_14_gram25_checked

def box14882_14_gram15 : Tree 12 := .split 5 0xb987b872618082736032 2 7 (93654743833775) box14882_14_gram16 box14882_14_gram23
private theorem box14882_14_gram15_checked : box14882_14_gram15.checkToFrom row14882Orientation.signs (fun _ => false) box14882_14_gram14_left = true :=
  Tree.checkToFrom_split_eq box14882_14_gram15_run box14882_14_gram15_left_eq box14882_14_gram15_right_eq box14882_14_gram16_checked box14882_14_gram23_checked

private def box14882_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_14_gram14_right.bind (run row14882Orientation.signs 20 0x94b040b1b187b032b897b297b09771308193b972703292717230913071309073b872703272302130))).map Grid.toRows)
private def box14882_14_gram26_run0 : Option (Grid 12) := box14882_14_gram26_run0Rows.map Grid.ofRows
private theorem box14882_14_gram26_run0_eq : (box14882_14_gram14_right.bind (run row14882Orientation.signs 20 0x94b040b1b187b032b897b297b09771308193b972703292717230913071309073b872703272302130)) = box14882_14_gram26_run0 := by decide +kernel

private theorem box14882_14_gram26_run : box14882_14_gram14_right.bind (run row14882Orientation.signs 20 0x94b040b1b187b032b897b297b09771308193b972703292717230913071309073b872703272302130) = box14882_14_gram26_run0 :=
  box14882_14_gram26_run0_eq

private def box14882_14_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_14_gram26_run0 0 0 2 3 (76520715428693) false).map Grid.toRows)
private def box14882_14_gram26_left : Option (Grid 12) := box14882_14_gram26_leftRows.map Grid.ofRows
private theorem box14882_14_gram26_left_eq : splitChild? row14882Orientation.signs box14882_14_gram26_run0 0 0 2 3 (76520715428693) false = box14882_14_gram26_left := by decide +kernel

private def box14882_14_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_14_gram26_run0 0 0 2 3 (76520715428693) true).map Grid.toRows)
private def box14882_14_gram26_right : Option (Grid 12) := box14882_14_gram26_rightRows.map Grid.ofRows
private theorem box14882_14_gram26_right_eq : splitChild? row14882Orientation.signs box14882_14_gram26_run0 0 0 2 3 (76520715428693) true = box14882_14_gram26_right := by decide +kernel

private def box14882_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_14_gram26_left.bind (run row14882Orientation.signs 32 0x864064a996b786b794a6b632408194b084b06480967064a996b786b7b897b097b387b972b632b03260324081927194b084b084909670b897b097b285827390738073b972637260727132b032703292712130))).map Grid.toRows)
private def box14882_14_gram27_run0 : Option (Grid 12) := box14882_14_gram27_run0Rows.map Grid.ofRows
private theorem box14882_14_gram27_run0_eq : (box14882_14_gram26_left.bind (run row14882Orientation.signs 32 0x864064a996b786b794a6b632408194b084b06480967064a996b786b7b897b097b387b972b632b03260324081927194b084b084909670b897b097b285827390738073b972637260727132b032703292712130)) = box14882_14_gram27_run0 := by decide +kernel

private def box14882_14_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_14_gram27_run0.bind (run row14882Orientation.signs 9 0x864064a996b786b794a6b632408194b084b0))).map Grid.toRows)
private def box14882_14_gram27_run32 : Option (Grid 12) := box14882_14_gram27_run32Rows.map Grid.ofRows
private theorem box14882_14_gram27_run32_eq : (box14882_14_gram27_run0.bind (run row14882Orientation.signs 9 0x864064a996b786b794a6b632408194b084b0)) = box14882_14_gram27_run32 := by decide +kernel

private theorem box14882_14_gram27_run : box14882_14_gram26_left.bind (run row14882Orientation.signs 41 0x864064a996b786b794a6b632408194b084b06480967064a996b786b7b897b097b387b972b632b03260324081927194b084b084909670b897b097b285827390738073b972637260727132b032703292712130) = box14882_14_gram27_run32 :=
  run_from_eq row14882Orientation.signs 32 9 0x864064a996b786b794a6b632408194b084b06480967064a996b786b7b897b097b387b972b632b03260324081927194b084b084909670b897b097b285827390738073b972637260727132b032703292712130 box14882_14_gram27_run0_eq (box14882_14_gram27_run32_eq)

def box14882_14_gram27 : Tree 12 := .close 41 0x864064a996b786b794a6b632408194b084b06480967064a996b786b7b897b097b387b972b632b03260324081927194b084b084909670b897b097b285827390738073b972637260727132b032703292712130
private theorem box14882_14_gram27_checked : box14882_14_gram27.checkToFrom row14882Orientation.signs (fun _ => false) box14882_14_gram26_left = true :=
  Tree.checkToFrom_close_eq box14882_14_gram27_run (by decide +kernel)

private def box14882_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_14_gram26_right.bind (run row14882Orientation.signs 1 0x7230))).map Grid.toRows)
private def box14882_14_gram28_run0 : Option (Grid 12) := box14882_14_gram28_run0Rows.map Grid.ofRows
private theorem box14882_14_gram28_run0_eq : (box14882_14_gram26_right.bind (run row14882Orientation.signs 1 0x7230)) = box14882_14_gram28_run0 := by decide +kernel

private theorem box14882_14_gram28_run : box14882_14_gram26_right.bind (run row14882Orientation.signs 1 0x7230) = box14882_14_gram28_run0 :=
  box14882_14_gram28_run0_eq

def box14882_14_gram28 : Tree 12 := .close 1 0x7230
private theorem box14882_14_gram28_checked : box14882_14_gram28.checkToFrom row14882Orientation.signs (fun _ => false) box14882_14_gram26_right = true :=
  Tree.checkToFrom_close_eq box14882_14_gram28_run (by decide +kernel)

def box14882_14_gram26 : Tree 12 := .split 20 0x94b040b1b187b032b897b297b09771308193b972703292717230913071309073b872703272302130 2 3 (76520715428693) box14882_14_gram27 box14882_14_gram28
private theorem box14882_14_gram26_checked : box14882_14_gram26.checkToFrom row14882Orientation.signs (fun _ => false) box14882_14_gram14_right = true :=
  Tree.checkToFrom_split_eq box14882_14_gram26_run box14882_14_gram26_left_eq box14882_14_gram26_right_eq box14882_14_gram27_checked box14882_14_gram28_checked

def box14882_14_gram14 : Tree 12 := .split 0 0x0 2 3 (60606597705365) box14882_14_gram15 box14882_14_gram26
private theorem box14882_14_gram14_checked : box14882_14_gram14.checkToFrom row14882Orientation.signs (fun _ => false) box14882_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box14882_14_gram14_run box14882_14_gram14_left_eq box14882_14_gram14_right_eq box14882_14_gram15_checked box14882_14_gram26_checked

def box14882_14_gram2 : Tree 12 := .split 2 0x61202130 2 7 (72029283308753) box14882_14_gram3 box14882_14_gram14
private theorem box14882_14_gram2_checked : box14882_14_gram2.checkToFrom row14882Orientation.signs (fun _ => false) box14882_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box14882_14_gram2_run box14882_14_gram2_left_eq box14882_14_gram2_right_eq box14882_14_gram3_checked box14882_14_gram14_checked

private def box14882_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_14_gram1_right.bind (run row14882Orientation.signs 1 0x7230))).map Grid.toRows)
private def box14882_14_gram29_run0 : Option (Grid 12) := box14882_14_gram29_run0Rows.map Grid.ofRows
private theorem box14882_14_gram29_run0_eq : (box14882_14_gram1_right.bind (run row14882Orientation.signs 1 0x7230)) = box14882_14_gram29_run0 := by decide +kernel

private theorem box14882_14_gram29_run : box14882_14_gram1_right.bind (run row14882Orientation.signs 1 0x7230) = box14882_14_gram29_run0 :=
  box14882_14_gram29_run0_eq

def box14882_14_gram29 : Tree 12 := .close 1 0x7230
private theorem box14882_14_gram29_checked : box14882_14_gram29.checkToFrom row14882Orientation.signs (fun _ => false) box14882_14_gram1_right = true :=
  Tree.checkToFrom_close_eq box14882_14_gram29_run (by decide +kernel)

def box14882_14_gram1 : Tree 12 := .split 0 0x0 2 3 (92434833152021) box14882_14_gram2 box14882_14_gram29
private theorem box14882_14_gram1_checked : box14882_14_gram1.checkToFrom row14882Orientation.signs (fun _ => false) box14882_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box14882_14_gram1_run box14882_14_gram1_left_eq box14882_14_gram1_right_eq box14882_14_gram2_checked box14882_14_gram29_checked

private def box14882_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_14_gram0_right.bind (run row14882Orientation.signs 32 0x72b9b9729271213072b9b972927132b0213072b9b297b097b9729271b02132b0213072b9b297b097b9729271b02132b0213072b9b297b097b9729271b02132b0213072b9b297b097b9729271b02132b0213072b9b297b097b972927132b072b9b297b097b9729271b0212130321072b9b97292712130321072b9b2976152513292712130321072b9518775b39271213072b992b732b7b987b3879287b187a276b8727562))).map Grid.toRows)
private def box14882_14_gram30_run0 : Option (Grid 12) := box14882_14_gram30_run0Rows.map Grid.ofRows
private theorem box14882_14_gram30_run0_eq : (box14882_14_gram0_right.bind (run row14882Orientation.signs 32 0x72b9b9729271213072b9b972927132b0213072b9b297b097b9729271b02132b0213072b9b297b097b9729271b02132b0213072b9b297b097b9729271b02132b0213072b9b297b097b9729271b02132b0213072b9b297b097b972927132b072b9b297b097b9729271b0212130321072b9b97292712130321072b9b2976152513292712130321072b9518775b39271213072b992b732b7b987b3879287b187a276b8727562)) = box14882_14_gram30_run0 := by decide +kernel

private def box14882_14_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_14_gram30_run0.bind (run row14882Orientation.signs 32 0x72b9b9729271213072b9b972927132b0213072b9b297b097b9729271b02132b0213072b9b297b097b9729271b02132b0213072b9b297b097b9729271b02132b0213072b9b297b097b9729271b02132b0213072b9b297b097b972927132b072b9b297b097))).map Grid.toRows)
private def box14882_14_gram30_run32 : Option (Grid 12) := box14882_14_gram30_run32Rows.map Grid.ofRows
private theorem box14882_14_gram30_run32_eq : (box14882_14_gram30_run0.bind (run row14882Orientation.signs 32 0x72b9b9729271213072b9b972927132b0213072b9b297b097b9729271b02132b0213072b9b297b097b9729271b02132b0213072b9b297b097b9729271b02132b0213072b9b297b097b9729271b02132b0213072b9b297b097b972927132b072b9b297b097)) = box14882_14_gram30_run32 := by decide +kernel

private def box14882_14_gram30_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_14_gram30_run32.bind (run row14882Orientation.signs 18 0x72b9b9729271213072b9b972927132b0213072b9b297b097b9729271b02132b0213072b9))).map Grid.toRows)
private def box14882_14_gram30_run64 : Option (Grid 12) := box14882_14_gram30_run64Rows.map Grid.ofRows
private theorem box14882_14_gram30_run64_eq : (box14882_14_gram30_run32.bind (run row14882Orientation.signs 18 0x72b9b9729271213072b9b972927132b0213072b9b297b097b9729271b02132b0213072b9)) = box14882_14_gram30_run64 := by decide +kernel

private theorem box14882_14_gram30_run : box14882_14_gram0_right.bind (run row14882Orientation.signs 82 0x72b9b9729271213072b9b972927132b0213072b9b297b097b9729271b02132b0213072b9b297b097b9729271b02132b0213072b9b297b097b9729271b02132b0213072b9b297b097b9729271b02132b0213072b9b297b097b972927132b072b9b297b097b9729271b0212130321072b9b97292712130321072b9b2976152513292712130321072b9518775b39271213072b992b732b7b987b3879287b187a276b8727562) = box14882_14_gram30_run64 :=
  run_from_eq row14882Orientation.signs 32 50 0x72b9b9729271213072b9b972927132b0213072b9b297b097b9729271b02132b0213072b9b297b097b9729271b02132b0213072b9b297b097b9729271b02132b0213072b9b297b097b9729271b02132b0213072b9b297b097b972927132b072b9b297b097b9729271b0212130321072b9b97292712130321072b9b2976152513292712130321072b9518775b39271213072b992b732b7b987b3879287b187a276b8727562 box14882_14_gram30_run0_eq (run_from_eq row14882Orientation.signs 32 18 0x72b9b9729271213072b9b972927132b0213072b9b297b097b9729271b02132b0213072b9b297b097b9729271b02132b0213072b9b297b097b9729271b02132b0213072b9b297b097b9729271b02132b0213072b9b297b097b972927132b072b9b297b097 box14882_14_gram30_run32_eq (box14882_14_gram30_run64_eq))

private def box14882_14_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_14_gram30_run64 0 0 2 3 (87230956552079) false).map Grid.toRows)
private def box14882_14_gram30_left : Option (Grid 12) := box14882_14_gram30_leftRows.map Grid.ofRows
private theorem box14882_14_gram30_left_eq : splitChild? row14882Orientation.signs box14882_14_gram30_run64 0 0 2 3 (87230956552079) false = box14882_14_gram30_left := by decide +kernel

private def box14882_14_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_14_gram30_run64 0 0 2 3 (87230956552079) true).map Grid.toRows)
private def box14882_14_gram30_right : Option (Grid 12) := box14882_14_gram30_rightRows.map Grid.ofRows
private theorem box14882_14_gram30_right_eq : splitChild? row14882Orientation.signs box14882_14_gram30_run64 0 0 2 3 (87230956552079) true = box14882_14_gram30_right := by decide +kernel

private def box14882_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_14_gram30_left.bind (run row14882Orientation.signs 32 0xb1a4ba93b1939173a3b271a2ba92a792b972a172a762a362a281a86192b0a890a1809130713072b961a996b786b7b297b097b387a1b4a0b4b19381937093807391b290b2ba92a892b9726372a1726172a762a062b632b1327132b032603240b1a28192b072b9b897b397b297b097a1b4b1938193709391b290b2ba92a892b9726372b172b132b03292b072b9b297b0979273b972b03272b9b29792738273b9729231b0212130))).map Grid.toRows)
private def box14882_14_gram31_run0 : Option (Grid 12) := box14882_14_gram31_run0Rows.map Grid.ofRows
private theorem box14882_14_gram31_run0_eq : (box14882_14_gram30_left.bind (run row14882Orientation.signs 32 0xb1a4ba93b1939173a3b271a2ba92a792b972a172a762a362a281a86192b0a890a1809130713072b961a996b786b7b297b097b387a1b4a0b4b19381937093807391b290b2ba92a892b9726372a1726172a762a062b632b1327132b032603240b1a28192b072b9b897b397b297b097a1b4b1938193709391b290b2ba92a892b9726372b172b132b03292b072b9b297b0979273b972b03272b9b29792738273b9729231b0212130)) = box14882_14_gram31_run0 := by decide +kernel

private def box14882_14_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_14_gram31_run0.bind (run row14882Orientation.signs 32 0xb1a4ba93b1939173a3b271a2ba92a792b972a172a762a362a281a86192b0a890a1809130713072b961a996b786b7b297b097b387a1b4a0b4b19381937093807391b290b2ba92a892b9726372a1726172a762a062b632b1327132b032603240b1a28192b072b9))).map Grid.toRows)
private def box14882_14_gram31_run32 : Option (Grid 12) := box14882_14_gram31_run32Rows.map Grid.ofRows
private theorem box14882_14_gram31_run32_eq : (box14882_14_gram31_run0.bind (run row14882Orientation.signs 32 0xb1a4ba93b1939173a3b271a2ba92a792b972a172a762a362a281a86192b0a890a1809130713072b961a996b786b7b297b097b387a1b4a0b4b19381937093807391b290b2ba92a892b9726372a1726172a762a062b632b1327132b032603240b1a28192b072b9)) = box14882_14_gram31_run32 := by decide +kernel

private def box14882_14_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_14_gram31_run32.bind (run row14882Orientation.signs 19 0xb1a4ba93b1939173a3b271a2ba92a792b972a172a762a362a281a86192b0a890a18091307130))).map Grid.toRows)
private def box14882_14_gram31_run64 : Option (Grid 12) := box14882_14_gram31_run64Rows.map Grid.ofRows
private theorem box14882_14_gram31_run64_eq : (box14882_14_gram31_run32.bind (run row14882Orientation.signs 19 0xb1a4ba93b1939173a3b271a2ba92a792b972a172a762a362a281a86192b0a890a18091307130)) = box14882_14_gram31_run64 := by decide +kernel

private theorem box14882_14_gram31_run : box14882_14_gram30_left.bind (run row14882Orientation.signs 83 0xb1a4ba93b1939173a3b271a2ba92a792b972a172a762a362a281a86192b0a890a1809130713072b961a996b786b7b297b097b387a1b4a0b4b19381937093807391b290b2ba92a892b9726372a1726172a762a062b632b1327132b032603240b1a28192b072b9b897b397b297b097a1b4b1938193709391b290b2ba92a892b9726372b172b132b03292b072b9b297b0979273b972b03272b9b29792738273b9729231b0212130) = box14882_14_gram31_run64 :=
  run_from_eq row14882Orientation.signs 32 51 0xb1a4ba93b1939173a3b271a2ba92a792b972a172a762a362a281a86192b0a890a1809130713072b961a996b786b7b297b097b387a1b4a0b4b19381937093807391b290b2ba92a892b9726372a1726172a762a062b632b1327132b032603240b1a28192b072b9b897b397b297b097a1b4b1938193709391b290b2ba92a892b9726372b172b132b03292b072b9b297b0979273b972b03272b9b29792738273b9729231b0212130 box14882_14_gram31_run0_eq (run_from_eq row14882Orientation.signs 32 19 0xb1a4ba93b1939173a3b271a2ba92a792b972a172a762a362a281a86192b0a890a1809130713072b961a996b786b7b297b097b387a1b4a0b4b19381937093807391b290b2ba92a892b9726372a1726172a762a062b632b1327132b032603240b1a28192b072b9 box14882_14_gram31_run32_eq (box14882_14_gram31_run64_eq))

def box14882_14_gram31 : Tree 12 := .close 83 0xb1a4ba93b1939173a3b271a2ba92a792b972a172a762a362a281a86192b0a890a1809130713072b961a996b786b7b297b097b387a1b4a0b4b19381937093807391b290b2ba92a892b9726372a1726172a762a062b632b1327132b032603240b1a28192b072b9b897b397b297b097a1b4b1938193709391b290b2ba92a892b9726372b172b132b03292b072b9b297b0979273b972b03272b9b29792738273b9729231b0212130
private theorem box14882_14_gram31_checked : box14882_14_gram31.checkToFrom row14882Orientation.signs (fun _ => false) box14882_14_gram30_left = true :=
  Tree.checkToFrom_close_eq box14882_14_gram31_run (by decide +kernel)

private def box14882_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_14_gram30_right.bind (run row14882Orientation.signs 7 0xb32032b7b297b097b97270327230))).map Grid.toRows)
private def box14882_14_gram32_run0 : Option (Grid 12) := box14882_14_gram32_run0Rows.map Grid.ofRows
private theorem box14882_14_gram32_run0_eq : (box14882_14_gram30_right.bind (run row14882Orientation.signs 7 0xb32032b7b297b097b97270327230)) = box14882_14_gram32_run0 := by decide +kernel

private theorem box14882_14_gram32_run : box14882_14_gram30_right.bind (run row14882Orientation.signs 7 0xb32032b7b297b097b97270327230) = box14882_14_gram32_run0 :=
  box14882_14_gram32_run0_eq

def box14882_14_gram32 : Tree 12 := .close 7 0xb32032b7b297b097b97270327230
private theorem box14882_14_gram32_checked : box14882_14_gram32.checkToFrom row14882Orientation.signs (fun _ => false) box14882_14_gram30_right = true :=
  Tree.checkToFrom_close_eq box14882_14_gram32_run (by decide +kernel)

def box14882_14_gram30 : Tree 12 := .split 82 0x72b9b9729271213072b9b972927132b0213072b9b297b097b9729271b02132b0213072b9b297b097b9729271b02132b0213072b9b297b097b9729271b02132b0213072b9b297b097b9729271b02132b0213072b9b297b097b972927132b072b9b297b097b9729271b0212130321072b9b97292712130321072b9b2976152513292712130321072b9518775b39271213072b992b732b7b987b3879287b187a276b8727562 2 3 (87230956552079) box14882_14_gram31 box14882_14_gram32
private theorem box14882_14_gram30_checked : box14882_14_gram30.checkToFrom row14882Orientation.signs (fun _ => false) box14882_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box14882_14_gram30_run box14882_14_gram30_left_eq box14882_14_gram30_right_eq box14882_14_gram31_checked box14882_14_gram32_checked

def box14882_14_gram0 : Tree 12 := .split 5 0xa28692865183b9733210 2 7 (115280204358797) box14882_14_gram1 box14882_14_gram30
private theorem box14882_14_gram0_checked : box14882_14_gram0.checkToFrom row14882Orientation.signs (fun _ => false) box14882_14_start = true :=
  Tree.checkToFrom_split_eq box14882_14_gram0_run box14882_14_gram0_left_eq box14882_14_gram0_right_eq box14882_14_gram1_checked box14882_14_gram30_checked

def box14882_14 : CoherenceTree 12 := .box box14882_14_gram0

theorem box14882_14_checked : box14882_14.withAngles row14882Pattern row14882Orientation.signs row14882Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14882Pattern) (s := row14882Orientation.signs) (cuts := row14882Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box14882_14_gram0)
    box14882_14_start_eq box14882_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
