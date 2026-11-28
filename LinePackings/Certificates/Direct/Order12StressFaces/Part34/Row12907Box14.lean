module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12907Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12907Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12907 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12907_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12907Pattern row12907Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box12907_14_start : Option (Grid 12) := box12907_14_startRows.map Grid.ofRows
private theorem box12907_14_start_eq : (some (angleStart row12907Pattern row12907Cuts (208959985835573, 209329421742506))) = box12907_14_start := by decide +kernel

private def box12907_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12907_14_start.bind (run row12907Orientation.signs 14 0x2130321021303210213032102130321021303210869582954295b083))).map Grid.toRows)
private def box12907_14_gram0_run0 : Option (Grid 12) := box12907_14_gram0_run0Rows.map Grid.ofRows
private theorem box12907_14_gram0_run0_eq : (box12907_14_start.bind (run row12907Orientation.signs 14 0x2130321021303210213032102130321021303210869582954295b083)) = box12907_14_gram0_run0 := by decide +kernel

private theorem box12907_14_gram0_run : box12907_14_start.bind (run row12907Orientation.signs 14 0x2130321021303210213032102130321021303210869582954295b083) = box12907_14_gram0_run0 :=
  box12907_14_gram0_run0_eq

private def box12907_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12907Orientation.signs box12907_14_gram0_run0 0 0 3 4 (113890835932555) false).map Grid.toRows)
private def box12907_14_gram0_left : Option (Grid 12) := box12907_14_gram0_leftRows.map Grid.ofRows
private theorem box12907_14_gram0_left_eq : splitChild? row12907Orientation.signs box12907_14_gram0_run0 0 0 3 4 (113890835932555) false = box12907_14_gram0_left := by decide +kernel

private def box12907_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12907Orientation.signs box12907_14_gram0_run0 0 0 3 4 (113890835932555) true).map Grid.toRows)
private def box12907_14_gram0_right : Option (Grid 12) := box12907_14_gram0_rightRows.map Grid.ofRows
private theorem box12907_14_gram0_right_eq : splitChild? row12907Orientation.signs box12907_14_gram0_run0 0 0 3 4 (113890835932555) true = box12907_14_gram0_right := by decide +kernel

private theorem box12907_14_gram1_run : box12907_14_gram0_left.bind (run row12907Orientation.signs 0 0x0) = box12907_14_gram0_left :=
  run_from_zero row12907Orientation.signs 0 box12907_14_gram0_left

private def box12907_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12907Orientation.signs box12907_14_gram0_left 0 0 3 4 (71334599095632) false).map Grid.toRows)
private def box12907_14_gram1_left : Option (Grid 12) := box12907_14_gram1_leftRows.map Grid.ofRows
private theorem box12907_14_gram1_left_eq : splitChild? row12907Orientation.signs box12907_14_gram0_left 0 0 3 4 (71334599095632) false = box12907_14_gram1_left := by decide +kernel

private def box12907_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12907Orientation.signs box12907_14_gram0_left 0 0 3 4 (71334599095632) true).map Grid.toRows)
private def box12907_14_gram1_right : Option (Grid 12) := box12907_14_gram1_rightRows.map Grid.ofRows
private theorem box12907_14_gram1_right_eq : splitChild? row12907Orientation.signs box12907_14_gram0_left 0 0 3 4 (71334599095632) true = box12907_14_gram1_right := by decide +kernel

private def box12907_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12907_14_gram1_left.bind (run row12907Orientation.signs 1 0x8143))).map Grid.toRows)
private def box12907_14_gram2_run0 : Option (Grid 12) := box12907_14_gram2_run0Rows.map Grid.ofRows
private theorem box12907_14_gram2_run0_eq : (box12907_14_gram1_left.bind (run row12907Orientation.signs 1 0x8143)) = box12907_14_gram2_run0 := by decide +kernel

private theorem box12907_14_gram2_run : box12907_14_gram1_left.bind (run row12907Orientation.signs 1 0x8143) = box12907_14_gram2_run0 :=
  box12907_14_gram2_run0_eq

private def box12907_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12907Orientation.signs box12907_14_gram2_run0 0 0 1 7 (52210837497069) false).map Grid.toRows)
private def box12907_14_gram2_left : Option (Grid 12) := box12907_14_gram2_leftRows.map Grid.ofRows
private theorem box12907_14_gram2_left_eq : splitChild? row12907Orientation.signs box12907_14_gram2_run0 0 0 1 7 (52210837497069) false = box12907_14_gram2_left := by decide +kernel

private def box12907_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12907Orientation.signs box12907_14_gram2_run0 0 0 1 7 (52210837497069) true).map Grid.toRows)
private def box12907_14_gram2_right : Option (Grid 12) := box12907_14_gram2_rightRows.map Grid.ofRows
private theorem box12907_14_gram2_right_eq : splitChild? row12907Orientation.signs box12907_14_gram2_run0 0 0 1 7 (52210837497069) true = box12907_14_gram2_right := by decide +kernel

private theorem box12907_14_gram3_run : box12907_14_gram2_left.bind (run row12907Orientation.signs 0 0x0) = box12907_14_gram2_left :=
  run_from_zero row12907Orientation.signs 0 box12907_14_gram2_left

private def box12907_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12907Orientation.signs box12907_14_gram2_left 0 0 3 4 (50056480677171) false).map Grid.toRows)
private def box12907_14_gram3_left : Option (Grid 12) := box12907_14_gram3_leftRows.map Grid.ofRows
private theorem box12907_14_gram3_left_eq : splitChild? row12907Orientation.signs box12907_14_gram2_left 0 0 3 4 (50056480677171) false = box12907_14_gram3_left := by decide +kernel

private def box12907_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12907Orientation.signs box12907_14_gram2_left 0 0 3 4 (50056480677171) true).map Grid.toRows)
private def box12907_14_gram3_right : Option (Grid 12) := box12907_14_gram3_rightRows.map Grid.ofRows
private theorem box12907_14_gram3_right_eq : splitChild? row12907Orientation.signs box12907_14_gram2_left 0 0 3 4 (50056480677171) true = box12907_14_gram3_right := by decide +kernel

private def box12907_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12907_14_gram3_left.bind (run row12907Orientation.signs 5 0x70b3b043b48381434031))).map Grid.toRows)
private def box12907_14_gram4_run0 : Option (Grid 12) := box12907_14_gram4_run0Rows.map Grid.ofRows
private theorem box12907_14_gram4_run0_eq : (box12907_14_gram3_left.bind (run row12907Orientation.signs 5 0x70b3b043b48381434031)) = box12907_14_gram4_run0 := by decide +kernel

private theorem box12907_14_gram4_run : box12907_14_gram3_left.bind (run row12907Orientation.signs 5 0x70b3b043b48381434031) = box12907_14_gram4_run0 :=
  box12907_14_gram4_run0_eq

private def box12907_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12907Orientation.signs box12907_14_gram4_run0 0 0 1 7 (40494599877889) false).map Grid.toRows)
private def box12907_14_gram4_left : Option (Grid 12) := box12907_14_gram4_leftRows.map Grid.ofRows
private theorem box12907_14_gram4_left_eq : splitChild? row12907Orientation.signs box12907_14_gram4_run0 0 0 1 7 (40494599877889) false = box12907_14_gram4_left := by decide +kernel

private def box12907_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12907Orientation.signs box12907_14_gram4_run0 0 0 1 7 (40494599877889) true).map Grid.toRows)
private def box12907_14_gram4_right : Option (Grid 12) := box12907_14_gram4_rightRows.map Grid.ofRows
private theorem box12907_14_gram4_right_eq : splitChild? row12907Orientation.signs box12907_14_gram4_run0 0 0 1 7 (40494599877889) true = box12907_14_gram4_right := by decide +kernel

private def box12907_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12907_14_gram4_left.bind (run row12907Orientation.signs 1 0xb173))).map Grid.toRows)
private def box12907_14_gram5_run0 : Option (Grid 12) := box12907_14_gram5_run0Rows.map Grid.ofRows
private theorem box12907_14_gram5_run0_eq : (box12907_14_gram4_left.bind (run row12907Orientation.signs 1 0xb173)) = box12907_14_gram5_run0 := by decide +kernel

private theorem box12907_14_gram5_run : box12907_14_gram4_left.bind (run row12907Orientation.signs 1 0xb173) = box12907_14_gram5_run0 :=
  box12907_14_gram5_run0_eq

private def box12907_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12907Orientation.signs box12907_14_gram5_run0 0 0 3 4 (39417421467940) false).map Grid.toRows)
private def box12907_14_gram5_left : Option (Grid 12) := box12907_14_gram5_leftRows.map Grid.ofRows
private theorem box12907_14_gram5_left_eq : splitChild? row12907Orientation.signs box12907_14_gram5_run0 0 0 3 4 (39417421467940) false = box12907_14_gram5_left := by decide +kernel

private def box12907_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12907Orientation.signs box12907_14_gram5_run0 0 0 3 4 (39417421467940) true).map Grid.toRows)
private def box12907_14_gram5_right : Option (Grid 12) := box12907_14_gram5_rightRows.map Grid.ofRows
private theorem box12907_14_gram5_right_eq : splitChild? row12907Orientation.signs box12907_14_gram5_run0 0 0 3 4 (39417421467940) true = box12907_14_gram5_right := by decide +kernel

private def box12907_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12907_14_gram5_left.bind (run row12907Orientation.signs 10 0x42b3324042b5b243324042b5b483b243b4314031))).map Grid.toRows)
private def box12907_14_gram6_run0 : Option (Grid 12) := box12907_14_gram6_run0Rows.map Grid.ofRows
private theorem box12907_14_gram6_run0_eq : (box12907_14_gram5_left.bind (run row12907Orientation.signs 10 0x42b3324042b5b243324042b5b483b243b4314031)) = box12907_14_gram6_run0 := by decide +kernel

private theorem box12907_14_gram6_run : box12907_14_gram5_left.bind (run row12907Orientation.signs 10 0x42b3324042b5b243324042b5b483b243b4314031) = box12907_14_gram6_run0 :=
  box12907_14_gram6_run0_eq

def box12907_14_gram6 : Tree 12 := .close 10 0x42b3324042b5b243324042b5b483b243b4314031
private theorem box12907_14_gram6_checked : box12907_14_gram6.checkToFrom row12907Orientation.signs (fun _ => false) box12907_14_gram5_left = true :=
  Tree.checkToFrom_close_eq box12907_14_gram6_run (by decide +kernel)

private def box12907_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12907_14_gram5_right.bind (run row12907Orientation.signs 9 0x312032b442b3b243b4323240214042104031))).map Grid.toRows)
private def box12907_14_gram7_run0 : Option (Grid 12) := box12907_14_gram7_run0Rows.map Grid.ofRows
private theorem box12907_14_gram7_run0_eq : (box12907_14_gram5_right.bind (run row12907Orientation.signs 9 0x312032b442b3b243b4323240214042104031)) = box12907_14_gram7_run0 := by decide +kernel

private theorem box12907_14_gram7_run : box12907_14_gram5_right.bind (run row12907Orientation.signs 9 0x312032b442b3b243b4323240214042104031) = box12907_14_gram7_run0 :=
  box12907_14_gram7_run0_eq

def box12907_14_gram7 : Tree 12 := .close 9 0x312032b442b3b243b4323240214042104031
private theorem box12907_14_gram7_checked : box12907_14_gram7.checkToFrom row12907Orientation.signs (fun _ => false) box12907_14_gram5_right = true :=
  Tree.checkToFrom_close_eq box12907_14_gram7_run (by decide +kernel)

def box12907_14_gram5 : Tree 12 := .split 1 0xb173 3 4 (39417421467940) box12907_14_gram6 box12907_14_gram7
private theorem box12907_14_gram5_checked : box12907_14_gram5.checkToFrom row12907Orientation.signs (fun _ => false) box12907_14_gram4_left = true :=
  Tree.checkToFrom_split_eq box12907_14_gram5_run box12907_14_gram5_left_eq box12907_14_gram5_right_eq box12907_14_gram6_checked box12907_14_gram7_checked

private def box12907_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12907_14_gram4_right.bind (run row12907Orientation.signs 4 0xb1738031b1838173))).map Grid.toRows)
private def box12907_14_gram8_run0 : Option (Grid 12) := box12907_14_gram8_run0Rows.map Grid.ofRows
private theorem box12907_14_gram8_run0_eq : (box12907_14_gram4_right.bind (run row12907Orientation.signs 4 0xb1738031b1838173)) = box12907_14_gram8_run0 := by decide +kernel

private theorem box12907_14_gram8_run : box12907_14_gram4_right.bind (run row12907Orientation.signs 4 0xb1738031b1838173) = box12907_14_gram8_run0 :=
  box12907_14_gram8_run0_eq

private def box12907_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12907Orientation.signs box12907_14_gram8_run0 0 0 3 4 (39417421467940) false).map Grid.toRows)
private def box12907_14_gram8_left : Option (Grid 12) := box12907_14_gram8_leftRows.map Grid.ofRows
private theorem box12907_14_gram8_left_eq : splitChild? row12907Orientation.signs box12907_14_gram8_run0 0 0 3 4 (39417421467940) false = box12907_14_gram8_left := by decide +kernel

private def box12907_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12907Orientation.signs box12907_14_gram8_run0 0 0 3 4 (39417421467940) true).map Grid.toRows)
private def box12907_14_gram8_right : Option (Grid 12) := box12907_14_gram8_rightRows.map Grid.ofRows
private theorem box12907_14_gram8_right_eq : splitChild? row12907Orientation.signs box12907_14_gram8_run0 0 0 3 4 (39417421467940) true = box12907_14_gram8_right := by decide +kernel

private def box12907_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12907_14_gram8_left.bind (run row12907Orientation.signs 28 0x42a882313240213042a882313240213042a882313240213042a88231324042a88231324042a8823121303240421084b3b483748374314031))).map Grid.toRows)
private def box12907_14_gram9_run0 : Option (Grid 12) := box12907_14_gram9_run0Rows.map Grid.ofRows
private theorem box12907_14_gram9_run0_eq : (box12907_14_gram8_left.bind (run row12907Orientation.signs 28 0x42a882313240213042a882313240213042a882313240213042a88231324042a88231324042a8823121303240421084b3b483748374314031)) = box12907_14_gram9_run0 := by decide +kernel

private theorem box12907_14_gram9_run : box12907_14_gram8_left.bind (run row12907Orientation.signs 28 0x42a882313240213042a882313240213042a882313240213042a88231324042a88231324042a8823121303240421084b3b483748374314031) = box12907_14_gram9_run0 :=
  box12907_14_gram9_run0_eq

private def box12907_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12907Orientation.signs box12907_14_gram9_run0 0 0 1 7 (46352718687479) false).map Grid.toRows)
private def box12907_14_gram9_left : Option (Grid 12) := box12907_14_gram9_leftRows.map Grid.ofRows
private theorem box12907_14_gram9_left_eq : splitChild? row12907Orientation.signs box12907_14_gram9_run0 0 0 1 7 (46352718687479) false = box12907_14_gram9_left := by decide +kernel

private def box12907_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12907Orientation.signs box12907_14_gram9_run0 0 0 1 7 (46352718687479) true).map Grid.toRows)
private def box12907_14_gram9_right : Option (Grid 12) := box12907_14_gram9_rightRows.map Grid.ofRows
private theorem box12907_14_gram9_right_eq : splitChild? row12907Orientation.signs box12907_14_gram9_run0 0 0 1 7 (46352718687479) true = box12907_14_gram9_right := by decide +kernel

private def box12907_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12907_14_gram9_left.bind (run row12907Orientation.signs 13 0xb052504242b1b421217042b572b1b431b0317230b173b2437031))).map Grid.toRows)
private def box12907_14_gram10_run0 : Option (Grid 12) := box12907_14_gram10_run0Rows.map Grid.ofRows
private theorem box12907_14_gram10_run0_eq : (box12907_14_gram9_left.bind (run row12907Orientation.signs 13 0xb052504242b1b421217042b572b1b431b0317230b173b2437031)) = box12907_14_gram10_run0 := by decide +kernel

private theorem box12907_14_gram10_run : box12907_14_gram9_left.bind (run row12907Orientation.signs 13 0xb052504242b1b421217042b572b1b431b0317230b173b2437031) = box12907_14_gram10_run0 :=
  box12907_14_gram10_run0_eq

def box12907_14_gram10 : Tree 12 := .close 13 0xb052504242b1b421217042b572b1b431b0317230b173b2437031
private theorem box12907_14_gram10_checked : box12907_14_gram10.checkToFrom row12907Orientation.signs (fun _ => false) box12907_14_gram9_left = true :=
  Tree.checkToFrom_close_eq box12907_14_gram10_run (by decide +kernel)

private def box12907_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12907_14_gram9_right.bind (run row12907Orientation.signs 22 0x97417420421021b3407272b1b23121b072403240723042a8a8b7b087b1738073b243ba718231703132402130))).map Grid.toRows)
private def box12907_14_gram11_run0 : Option (Grid 12) := box12907_14_gram11_run0Rows.map Grid.ofRows
private theorem box12907_14_gram11_run0_eq : (box12907_14_gram9_right.bind (run row12907Orientation.signs 22 0x97417420421021b3407272b1b23121b072403240723042a8a8b7b087b1738073b243ba718231703132402130)) = box12907_14_gram11_run0 := by decide +kernel

private theorem box12907_14_gram11_run : box12907_14_gram9_right.bind (run row12907Orientation.signs 22 0x97417420421021b3407272b1b23121b072403240723042a8a8b7b087b1738073b243ba718231703132402130) = box12907_14_gram11_run0 :=
  box12907_14_gram11_run0_eq

def box12907_14_gram11 : Tree 12 := .close 22 0x97417420421021b3407272b1b23121b072403240723042a8a8b7b087b1738073b243ba718231703132402130
private theorem box12907_14_gram11_checked : box12907_14_gram11.checkToFrom row12907Orientation.signs (fun _ => false) box12907_14_gram9_right = true :=
  Tree.checkToFrom_close_eq box12907_14_gram11_run (by decide +kernel)

def box12907_14_gram9 : Tree 12 := .split 28 0x42a882313240213042a882313240213042a882313240213042a88231324042a88231324042a8823121303240421084b3b483748374314031 1 7 (46352718687479) box12907_14_gram10 box12907_14_gram11
private theorem box12907_14_gram9_checked : box12907_14_gram9.checkToFrom row12907Orientation.signs (fun _ => false) box12907_14_gram8_left = true :=
  Tree.checkToFrom_split_eq box12907_14_gram9_run box12907_14_gram9_left_eq box12907_14_gram9_right_eq box12907_14_gram10_checked box12907_14_gram11_checked

private def box12907_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12907_14_gram8_right.bind (run row12907Orientation.signs 7 0xb432b24132404210b48384314031))).map Grid.toRows)
private def box12907_14_gram12_run0 : Option (Grid 12) := box12907_14_gram12_run0Rows.map Grid.ofRows
private theorem box12907_14_gram12_run0_eq : (box12907_14_gram8_right.bind (run row12907Orientation.signs 7 0xb432b24132404210b48384314031)) = box12907_14_gram12_run0 := by decide +kernel

private theorem box12907_14_gram12_run : box12907_14_gram8_right.bind (run row12907Orientation.signs 7 0xb432b24132404210b48384314031) = box12907_14_gram12_run0 :=
  box12907_14_gram12_run0_eq

def box12907_14_gram12 : Tree 12 := .close 7 0xb432b24132404210b48384314031
private theorem box12907_14_gram12_checked : box12907_14_gram12.checkToFrom row12907Orientation.signs (fun _ => false) box12907_14_gram8_right = true :=
  Tree.checkToFrom_close_eq box12907_14_gram12_run (by decide +kernel)

def box12907_14_gram8 : Tree 12 := .split 4 0xb1738031b1838173 3 4 (39417421467940) box12907_14_gram9 box12907_14_gram12
private theorem box12907_14_gram8_checked : box12907_14_gram8.checkToFrom row12907Orientation.signs (fun _ => false) box12907_14_gram4_right = true :=
  Tree.checkToFrom_split_eq box12907_14_gram8_run box12907_14_gram8_left_eq box12907_14_gram8_right_eq box12907_14_gram9_checked box12907_14_gram12_checked

def box12907_14_gram4 : Tree 12 := .split 5 0x70b3b043b48381434031 1 7 (40494599877889) box12907_14_gram5 box12907_14_gram8
private theorem box12907_14_gram4_checked : box12907_14_gram4.checkToFrom row12907Orientation.signs (fun _ => false) box12907_14_gram3_left = true :=
  Tree.checkToFrom_split_eq box12907_14_gram4_run box12907_14_gram4_left_eq box12907_14_gram4_right_eq box12907_14_gram5_checked box12907_14_gram8_checked

private def box12907_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12907_14_gram3_right.bind (run row12907Orientation.signs 10 0x432032b442b3b483b243b4323240432042104031))).map Grid.toRows)
private def box12907_14_gram13_run0 : Option (Grid 12) := box12907_14_gram13_run0Rows.map Grid.ofRows
private theorem box12907_14_gram13_run0_eq : (box12907_14_gram3_right.bind (run row12907Orientation.signs 10 0x432032b442b3b483b243b4323240432042104031)) = box12907_14_gram13_run0 := by decide +kernel

private theorem box12907_14_gram13_run : box12907_14_gram3_right.bind (run row12907Orientation.signs 10 0x432032b442b3b483b243b4323240432042104031) = box12907_14_gram13_run0 :=
  box12907_14_gram13_run0_eq

def box12907_14_gram13 : Tree 12 := .close 10 0x432032b442b3b483b243b4323240432042104031
private theorem box12907_14_gram13_checked : box12907_14_gram13.checkToFrom row12907Orientation.signs (fun _ => false) box12907_14_gram3_right = true :=
  Tree.checkToFrom_close_eq box12907_14_gram13_run (by decide +kernel)

def box12907_14_gram3 : Tree 12 := .split 0 0x0 3 4 (50056480677171) box12907_14_gram4 box12907_14_gram13
private theorem box12907_14_gram3_checked : box12907_14_gram3.checkToFrom row12907Orientation.signs (fun _ => false) box12907_14_gram2_left = true :=
  Tree.checkToFrom_split_eq box12907_14_gram3_run box12907_14_gram3_left_eq box12907_14_gram3_right_eq box12907_14_gram4_checked box12907_14_gram13_checked

private def box12907_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12907_14_gram2_right.bind (run row12907Orientation.signs 8 0xb0877083b173708184318031b1838173))).map Grid.toRows)
private def box12907_14_gram14_run0 : Option (Grid 12) := box12907_14_gram14_run0Rows.map Grid.ofRows
private theorem box12907_14_gram14_run0_eq : (box12907_14_gram2_right.bind (run row12907Orientation.signs 8 0xb0877083b173708184318031b1838173)) = box12907_14_gram14_run0 := by decide +kernel

private theorem box12907_14_gram14_run : box12907_14_gram2_right.bind (run row12907Orientation.signs 8 0xb0877083b173708184318031b1838173) = box12907_14_gram14_run0 :=
  box12907_14_gram14_run0_eq

private def box12907_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12907Orientation.signs box12907_14_gram14_run0 0 0 3 4 (50056480677171) false).map Grid.toRows)
private def box12907_14_gram14_left : Option (Grid 12) := box12907_14_gram14_leftRows.map Grid.ofRows
private theorem box12907_14_gram14_left_eq : splitChild? row12907Orientation.signs box12907_14_gram14_run0 0 0 3 4 (50056480677171) false = box12907_14_gram14_left := by decide +kernel

private def box12907_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12907Orientation.signs box12907_14_gram14_run0 0 0 3 4 (50056480677171) true).map Grid.toRows)
private def box12907_14_gram14_right : Option (Grid 12) := box12907_14_gram14_rightRows.map Grid.ofRows
private theorem box12907_14_gram14_right_eq : splitChild? row12907Orientation.signs box12907_14_gram14_run0 0 0 3 4 (50056480677171) true = box12907_14_gram14_right := by decide +kernel

private def box12907_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12907_14_gram14_left.bind (run row12907Orientation.signs 1 0x4031))).map Grid.toRows)
private def box12907_14_gram15_run0 : Option (Grid 12) := box12907_14_gram15_run0Rows.map Grid.ofRows
private theorem box12907_14_gram15_run0_eq : (box12907_14_gram14_left.bind (run row12907Orientation.signs 1 0x4031)) = box12907_14_gram15_run0 := by decide +kernel

private theorem box12907_14_gram15_run : box12907_14_gram14_left.bind (run row12907Orientation.signs 1 0x4031) = box12907_14_gram15_run0 :=
  box12907_14_gram15_run0_eq

private def box12907_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12907Orientation.signs box12907_14_gram15_run0 0 0 1 7 (63927075116249) false).map Grid.toRows)
private def box12907_14_gram15_left : Option (Grid 12) := box12907_14_gram15_leftRows.map Grid.ofRows
private theorem box12907_14_gram15_left_eq : splitChild? row12907Orientation.signs box12907_14_gram15_run0 0 0 1 7 (63927075116249) false = box12907_14_gram15_left := by decide +kernel

private def box12907_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12907Orientation.signs box12907_14_gram15_run0 0 0 1 7 (63927075116249) true).map Grid.toRows)
private def box12907_14_gram15_right : Option (Grid 12) := box12907_14_gram15_rightRows.map Grid.ofRows
private theorem box12907_14_gram15_right_eq : splitChild? row12907Orientation.signs box12907_14_gram15_run0 0 0 1 7 (63927075116249) true = box12907_14_gram15_right := by decide +kernel

private def box12907_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12907_14_gram15_left.bind (run row12907Orientation.signs 4 0x80318173b9717031))).map Grid.toRows)
private def box12907_14_gram16_run0 : Option (Grid 12) := box12907_14_gram16_run0Rows.map Grid.ofRows
private theorem box12907_14_gram16_run0_eq : (box12907_14_gram15_left.bind (run row12907Orientation.signs 4 0x80318173b9717031)) = box12907_14_gram16_run0 := by decide +kernel

private theorem box12907_14_gram16_run : box12907_14_gram15_left.bind (run row12907Orientation.signs 4 0x80318173b9717031) = box12907_14_gram16_run0 :=
  box12907_14_gram16_run0_eq

private def box12907_14_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12907Orientation.signs box12907_14_gram16_run0 0 0 3 4 (39417421467940) false).map Grid.toRows)
private def box12907_14_gram16_left : Option (Grid 12) := box12907_14_gram16_leftRows.map Grid.ofRows
private theorem box12907_14_gram16_left_eq : splitChild? row12907Orientation.signs box12907_14_gram16_run0 0 0 3 4 (39417421467940) false = box12907_14_gram16_left := by decide +kernel

private def box12907_14_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12907Orientation.signs box12907_14_gram16_run0 0 0 3 4 (39417421467940) true).map Grid.toRows)
private def box12907_14_gram16_right : Option (Grid 12) := box12907_14_gram16_rightRows.map Grid.ofRows
private theorem box12907_14_gram16_right_eq : splitChild? row12907Orientation.signs box12907_14_gram16_run0 0 0 3 4 (39417421467940) true = box12907_14_gram16_right := by decide +kernel

private def box12907_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12907_14_gram16_left.bind (run row12907Orientation.signs 24 0x721072a421a442b3b24332407230213042a882b5b243324042a882313240213042a882403240421084b3b48374834031))).map Grid.toRows)
private def box12907_14_gram17_run0 : Option (Grid 12) := box12907_14_gram17_run0Rows.map Grid.ofRows
private theorem box12907_14_gram17_run0_eq : (box12907_14_gram16_left.bind (run row12907Orientation.signs 24 0x721072a421a442b3b24332407230213042a882b5b243324042a882313240213042a882403240421084b3b48374834031)) = box12907_14_gram17_run0 := by decide +kernel

private theorem box12907_14_gram17_run : box12907_14_gram16_left.bind (run row12907Orientation.signs 24 0x721072a421a442b3b24332407230213042a882b5b243324042a882313240213042a882403240421084b3b48374834031) = box12907_14_gram17_run0 :=
  box12907_14_gram17_run0_eq

def box12907_14_gram17 : Tree 12 := .close 24 0x721072a421a442b3b24332407230213042a882b5b243324042a882313240213042a882403240421084b3b48374834031
private theorem box12907_14_gram17_checked : box12907_14_gram17.checkToFrom row12907Orientation.signs (fun _ => false) box12907_14_gram16_left = true :=
  Tree.checkToFrom_close_eq box12907_14_gram17_run (by decide +kernel)

private def box12907_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12907_14_gram16_right.bind (run row12907Orientation.signs 5 0x95b8b98484b3b4838431))).map Grid.toRows)
private def box12907_14_gram18_run0 : Option (Grid 12) := box12907_14_gram18_run0Rows.map Grid.ofRows
private theorem box12907_14_gram18_run0_eq : (box12907_14_gram16_right.bind (run row12907Orientation.signs 5 0x95b8b98484b3b4838431)) = box12907_14_gram18_run0 := by decide +kernel

private theorem box12907_14_gram18_run : box12907_14_gram16_right.bind (run row12907Orientation.signs 5 0x95b8b98484b3b4838431) = box12907_14_gram18_run0 :=
  box12907_14_gram18_run0_eq

def box12907_14_gram18 : Tree 12 := .close 5 0x95b8b98484b3b4838431
private theorem box12907_14_gram18_checked : box12907_14_gram18.checkToFrom row12907Orientation.signs (fun _ => false) box12907_14_gram16_right = true :=
  Tree.checkToFrom_close_eq box12907_14_gram18_run (by decide +kernel)

def box12907_14_gram16 : Tree 12 := .split 4 0x80318173b9717031 3 4 (39417421467940) box12907_14_gram17 box12907_14_gram18
private theorem box12907_14_gram16_checked : box12907_14_gram16.checkToFrom row12907Orientation.signs (fun _ => false) box12907_14_gram15_left = true :=
  Tree.checkToFrom_split_eq box12907_14_gram16_run box12907_14_gram16_left_eq box12907_14_gram16_right_eq box12907_14_gram17_checked box12907_14_gram18_checked

private def box12907_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12907_14_gram15_right.bind (run row12907Orientation.signs 13 0x604242b064a8b087b48340b184318031b087b295b17381737031))).map Grid.toRows)
private def box12907_14_gram19_run0 : Option (Grid 12) := box12907_14_gram19_run0Rows.map Grid.ofRows
private theorem box12907_14_gram19_run0_eq : (box12907_14_gram15_right.bind (run row12907Orientation.signs 13 0x604242b064a8b087b48340b184318031b087b295b17381737031)) = box12907_14_gram19_run0 := by decide +kernel

private theorem box12907_14_gram19_run : box12907_14_gram15_right.bind (run row12907Orientation.signs 13 0x604242b064a8b087b48340b184318031b087b295b17381737031) = box12907_14_gram19_run0 :=
  box12907_14_gram19_run0_eq

def box12907_14_gram19 : Tree 12 := .close 13 0x604242b064a8b087b48340b184318031b087b295b17381737031
private theorem box12907_14_gram19_checked : box12907_14_gram19.checkToFrom row12907Orientation.signs (fun _ => false) box12907_14_gram15_right = true :=
  Tree.checkToFrom_close_eq box12907_14_gram19_run (by decide +kernel)

def box12907_14_gram15 : Tree 12 := .split 1 0x4031 1 7 (63927075116249) box12907_14_gram16 box12907_14_gram19
private theorem box12907_14_gram15_checked : box12907_14_gram15.checkToFrom row12907Orientation.signs (fun _ => false) box12907_14_gram14_left = true :=
  Tree.checkToFrom_split_eq box12907_14_gram15_run box12907_14_gram15_left_eq box12907_14_gram15_right_eq box12907_14_gram16_checked box12907_14_gram19_checked

private def box12907_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12907_14_gram14_right.bind (run row12907Orientation.signs 3 0xb041b4314031))).map Grid.toRows)
private def box12907_14_gram20_run0 : Option (Grid 12) := box12907_14_gram20_run0Rows.map Grid.ofRows
private theorem box12907_14_gram20_run0_eq : (box12907_14_gram14_right.bind (run row12907Orientation.signs 3 0xb041b4314031)) = box12907_14_gram20_run0 := by decide +kernel

private theorem box12907_14_gram20_run : box12907_14_gram14_right.bind (run row12907Orientation.signs 3 0xb041b4314031) = box12907_14_gram20_run0 :=
  box12907_14_gram20_run0_eq

def box12907_14_gram20 : Tree 12 := .close 3 0xb041b4314031
private theorem box12907_14_gram20_checked : box12907_14_gram20.checkToFrom row12907Orientation.signs (fun _ => false) box12907_14_gram14_right = true :=
  Tree.checkToFrom_close_eq box12907_14_gram20_run (by decide +kernel)

def box12907_14_gram14 : Tree 12 := .split 8 0xb0877083b173708184318031b1838173 3 4 (50056480677171) box12907_14_gram15 box12907_14_gram20
private theorem box12907_14_gram14_checked : box12907_14_gram14.checkToFrom row12907Orientation.signs (fun _ => false) box12907_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box12907_14_gram14_run box12907_14_gram14_left_eq box12907_14_gram14_right_eq box12907_14_gram15_checked box12907_14_gram20_checked

def box12907_14_gram2 : Tree 12 := .split 1 0x8143 1 7 (52210837497069) box12907_14_gram3 box12907_14_gram14
private theorem box12907_14_gram2_checked : box12907_14_gram2.checkToFrom row12907Orientation.signs (fun _ => false) box12907_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box12907_14_gram2_run box12907_14_gram2_left_eq box12907_14_gram2_right_eq box12907_14_gram3_checked box12907_14_gram14_checked

private def box12907_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12907_14_gram1_right.bind (run row12907Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12907_14_gram21_run0 : Option (Grid 12) := box12907_14_gram21_run0Rows.map Grid.ofRows
private theorem box12907_14_gram21_run0_eq : (box12907_14_gram1_right.bind (run row12907Orientation.signs 2 0x43204031)) = box12907_14_gram21_run0 := by decide +kernel

private theorem box12907_14_gram21_run : box12907_14_gram1_right.bind (run row12907Orientation.signs 2 0x43204031) = box12907_14_gram21_run0 :=
  box12907_14_gram21_run0_eq

def box12907_14_gram21 : Tree 12 := .close 2 0x43204031
private theorem box12907_14_gram21_checked : box12907_14_gram21.checkToFrom row12907Orientation.signs (fun _ => false) box12907_14_gram1_right = true :=
  Tree.checkToFrom_close_eq box12907_14_gram21_run (by decide +kernel)

def box12907_14_gram1 : Tree 12 := .split 0 0x0 3 4 (71334599095632) box12907_14_gram2 box12907_14_gram21
private theorem box12907_14_gram1_checked : box12907_14_gram1.checkToFrom row12907Orientation.signs (fun _ => false) box12907_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box12907_14_gram1_run box12907_14_gram1_left_eq box12907_14_gram1_right_eq box12907_14_gram2_checked box12907_14_gram21_checked

private def box12907_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12907_14_gram0_right.bind (run row12907Orientation.signs 1 0x3041))).map Grid.toRows)
private def box12907_14_gram22_run0 : Option (Grid 12) := box12907_14_gram22_run0Rows.map Grid.ofRows
private theorem box12907_14_gram22_run0_eq : (box12907_14_gram0_right.bind (run row12907Orientation.signs 1 0x3041)) = box12907_14_gram22_run0 := by decide +kernel

private theorem box12907_14_gram22_run : box12907_14_gram0_right.bind (run row12907Orientation.signs 1 0x3041) = box12907_14_gram22_run0 :=
  box12907_14_gram22_run0_eq

def box12907_14_gram22 : Tree 12 := .close 1 0x3041
private theorem box12907_14_gram22_checked : box12907_14_gram22.checkToFrom row12907Orientation.signs (fun _ => false) box12907_14_gram0_right = true :=
  Tree.checkToFrom_close_eq box12907_14_gram22_run (by decide +kernel)

def box12907_14_gram0 : Tree 12 := .split 14 0x2130321021303210213032102130321021303210869582954295b083 3 4 (113890835932555) box12907_14_gram1 box12907_14_gram22
private theorem box12907_14_gram0_checked : box12907_14_gram0.checkToFrom row12907Orientation.signs (fun _ => false) box12907_14_start = true :=
  Tree.checkToFrom_split_eq box12907_14_gram0_run box12907_14_gram0_left_eq box12907_14_gram0_right_eq box12907_14_gram1_checked box12907_14_gram22_checked

def box12907_14 : CoherenceTree 12 := .box box12907_14_gram0

theorem box12907_14_checked : box12907_14.withAngles row12907Pattern row12907Orientation.signs row12907Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12907Pattern) (s := row12907Orientation.signs) (cuts := row12907Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box12907_14_gram0)
    box12907_14_start_eq box12907_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
