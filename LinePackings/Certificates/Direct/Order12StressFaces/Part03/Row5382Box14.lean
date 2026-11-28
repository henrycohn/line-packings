module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5382Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5382Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5382 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5382_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5382Pattern row5382Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box5382_14_start : Option (Grid 12) := box5382_14_startRows.map Grid.ofRows
private theorem box5382_14_start_eq : (some (angleStart row5382Pattern row5382Cuts (208959985835573, 209329421742506))) = box5382_14_start := by decide +kernel

private def box5382_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_14_start.bind (run row5382Orientation.signs 8 0x326121303210a29532612130321051636572326121305120))).map Grid.toRows)
private def box5382_14_gram0_run0 : Option (Grid 12) := box5382_14_gram0_run0Rows.map Grid.ofRows
private theorem box5382_14_gram0_run0_eq : (box5382_14_start.bind (run row5382Orientation.signs 8 0x326121303210a29532612130321051636572326121305120)) = box5382_14_gram0_run0 := by decide +kernel

private def box5382_14_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_14_gram0_run0.bind (run row5382Orientation.signs 4 0x326121303210a295))).map Grid.toRows)
private def box5382_14_gram0_run8 : Option (Grid 12) := box5382_14_gram0_run8Rows.map Grid.ofRows
private theorem box5382_14_gram0_run8_eq : (box5382_14_gram0_run0.bind (run row5382Orientation.signs 4 0x326121303210a295)) = box5382_14_gram0_run8 := by decide +kernel

private theorem box5382_14_gram0_run : box5382_14_start.bind (run row5382Orientation.signs 12 0x326121303210a29532612130321051636572326121305120) = box5382_14_gram0_run8 :=
  run_from_eq row5382Orientation.signs 8 4 0x326121303210a29532612130321051636572326121305120 box5382_14_gram0_run0_eq (box5382_14_gram0_run8_eq)

private def box5382_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_14_gram0_run8 0 0 5 6 (113467332707242) false).map Grid.toRows)
private def box5382_14_gram0_left : Option (Grid 12) := box5382_14_gram0_leftRows.map Grid.ofRows
private theorem box5382_14_gram0_left_eq : splitChild? row5382Orientation.signs box5382_14_gram0_run8 0 0 5 6 (113467332707242) false = box5382_14_gram0_left := by decide +kernel

private def box5382_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_14_gram0_run8 0 0 5 6 (113467332707242) true).map Grid.toRows)
private def box5382_14_gram0_right : Option (Grid 12) := box5382_14_gram0_rightRows.map Grid.ofRows
private theorem box5382_14_gram0_right_eq : splitChild? row5382Orientation.signs box5382_14_gram0_run8 0 0 5 6 (113467332707242) true = box5382_14_gram0_right := by decide +kernel

private def box5382_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_14_gram0_left.bind (run row5382Orientation.signs 8 0x603232102130321032612130321032612130321032612130321032612130321076b5326121303210))).map Grid.toRows)
private def box5382_14_gram1_run0 : Option (Grid 12) := box5382_14_gram1_run0Rows.map Grid.ofRows
private theorem box5382_14_gram1_run0_eq : (box5382_14_gram0_left.bind (run row5382Orientation.signs 8 0x603232102130321032612130321032612130321032612130321032612130321076b5326121303210)) = box5382_14_gram1_run0 := by decide +kernel

private def box5382_14_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_14_gram1_run0.bind (run row5382Orientation.signs 8 0x603232102130321032612130321032612130321032612130))).map Grid.toRows)
private def box5382_14_gram1_run8 : Option (Grid 12) := box5382_14_gram1_run8Rows.map Grid.ofRows
private theorem box5382_14_gram1_run8_eq : (box5382_14_gram1_run0.bind (run row5382Orientation.signs 8 0x603232102130321032612130321032612130321032612130)) = box5382_14_gram1_run8 := by decide +kernel

private def box5382_14_gram1_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_14_gram1_run8.bind (run row5382Orientation.signs 4 0x6032321021303210))).map Grid.toRows)
private def box5382_14_gram1_run16 : Option (Grid 12) := box5382_14_gram1_run16Rows.map Grid.ofRows
private theorem box5382_14_gram1_run16_eq : (box5382_14_gram1_run8.bind (run row5382Orientation.signs 4 0x6032321021303210)) = box5382_14_gram1_run16 := by decide +kernel

private theorem box5382_14_gram1_run : box5382_14_gram0_left.bind (run row5382Orientation.signs 20 0x603232102130321032612130321032612130321032612130321032612130321076b5326121303210) = box5382_14_gram1_run16 :=
  run_from_eq row5382Orientation.signs 8 12 0x603232102130321032612130321032612130321032612130321032612130321076b5326121303210 box5382_14_gram1_run0_eq (run_from_eq row5382Orientation.signs 8 4 0x603232102130321032612130321032612130321032612130 box5382_14_gram1_run8_eq (box5382_14_gram1_run16_eq))

private def box5382_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_14_gram1_run16 0 0 6 7 (103075813488271) false).map Grid.toRows)
private def box5382_14_gram1_left : Option (Grid 12) := box5382_14_gram1_leftRows.map Grid.ofRows
private theorem box5382_14_gram1_left_eq : splitChild? row5382Orientation.signs box5382_14_gram1_run16 0 0 6 7 (103075813488271) false = box5382_14_gram1_left := by decide +kernel

private def box5382_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_14_gram1_run16 0 0 6 7 (103075813488271) true).map Grid.toRows)
private def box5382_14_gram1_right : Option (Grid 12) := box5382_14_gram1_rightRows.map Grid.ofRows
private theorem box5382_14_gram1_right_eq : splitChild? row5382Orientation.signs box5382_14_gram1_run16 0 0 6 7 (103075813488271) true = box5382_14_gram1_right := by decide +kernel

private theorem box5382_14_gram2_run : box5382_14_gram1_left.bind (run row5382Orientation.signs 0 0x0) = box5382_14_gram1_left :=
  run_from_zero row5382Orientation.signs 0 box5382_14_gram1_left

private def box5382_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_14_gram1_left 0 0 5 6 (71122847482976) false).map Grid.toRows)
private def box5382_14_gram2_left : Option (Grid 12) := box5382_14_gram2_leftRows.map Grid.ofRows
private theorem box5382_14_gram2_left_eq : splitChild? row5382Orientation.signs box5382_14_gram1_left 0 0 5 6 (71122847482976) false = box5382_14_gram2_left := by decide +kernel

private def box5382_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_14_gram1_left 0 0 5 6 (71122847482976) true).map Grid.toRows)
private def box5382_14_gram2_right : Option (Grid 12) := box5382_14_gram2_rightRows.map Grid.ofRows
private theorem box5382_14_gram2_right_eq : splitChild? row5382Orientation.signs box5382_14_gram1_left 0 0 5 6 (71122847482976) true = box5382_14_gram2_right := by decide +kernel

private theorem box5382_14_gram3_run : box5382_14_gram2_left.bind (run row5382Orientation.signs 0 0x0) = box5382_14_gram2_left :=
  run_from_zero row5382Orientation.signs 0 box5382_14_gram2_left

private def box5382_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_14_gram2_left 0 0 6 7 (67896666159472) false).map Grid.toRows)
private def box5382_14_gram3_left : Option (Grid 12) := box5382_14_gram3_leftRows.map Grid.ofRows
private theorem box5382_14_gram3_left_eq : splitChild? row5382Orientation.signs box5382_14_gram2_left 0 0 6 7 (67896666159472) false = box5382_14_gram3_left := by decide +kernel

private def box5382_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_14_gram2_left 0 0 6 7 (67896666159472) true).map Grid.toRows)
private def box5382_14_gram3_right : Option (Grid 12) := box5382_14_gram3_rightRows.map Grid.ofRows
private theorem box5382_14_gram3_right_eq : splitChild? row5382Orientation.signs box5382_14_gram2_left 0 0 6 7 (67896666159472) true = box5382_14_gram3_right := by decide +kernel

private def box5382_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_14_gram3_left.bind (run row5382Orientation.signs 5 0x31203270326070636072))).map Grid.toRows)
private def box5382_14_gram4_run0 : Option (Grid 12) := box5382_14_gram4_run0Rows.map Grid.ofRows
private theorem box5382_14_gram4_run0_eq : (box5382_14_gram3_left.bind (run row5382Orientation.signs 5 0x31203270326070636072)) = box5382_14_gram4_run0 := by decide +kernel

private theorem box5382_14_gram4_run : box5382_14_gram3_left.bind (run row5382Orientation.signs 5 0x31203270326070636072) = box5382_14_gram4_run0 :=
  box5382_14_gram4_run0_eq

def box5382_14_gram4 : Tree 12 := .close 5 0x31203270326070636072
private theorem box5382_14_gram4_checked : box5382_14_gram4.checkToFrom row5382Orientation.signs (fun _ => false) box5382_14_gram3_left = true :=
  Tree.checkToFrom_close_eq box5382_14_gram4_run (by decide +kernel)

private def box5382_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_14_gram3_right.bind (run row5382Orientation.signs 1 0x6072))).map Grid.toRows)
private def box5382_14_gram5_run0 : Option (Grid 12) := box5382_14_gram5_run0Rows.map Grid.ofRows
private theorem box5382_14_gram5_run0_eq : (box5382_14_gram3_right.bind (run row5382Orientation.signs 1 0x6072)) = box5382_14_gram5_run0 := by decide +kernel

private theorem box5382_14_gram5_run : box5382_14_gram3_right.bind (run row5382Orientation.signs 1 0x6072) = box5382_14_gram5_run0 :=
  box5382_14_gram5_run0_eq

private def box5382_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_14_gram5_run0 0 0 5 6 (49950604870843) false).map Grid.toRows)
private def box5382_14_gram5_left : Option (Grid 12) := box5382_14_gram5_leftRows.map Grid.ofRows
private theorem box5382_14_gram5_left_eq : splitChild? row5382Orientation.signs box5382_14_gram5_run0 0 0 5 6 (49950604870843) false = box5382_14_gram5_left := by decide +kernel

private def box5382_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_14_gram5_run0 0 0 5 6 (49950604870843) true).map Grid.toRows)
private def box5382_14_gram5_right : Option (Grid 12) := box5382_14_gram5_rightRows.map Grid.ofRows
private theorem box5382_14_gram5_right_eq : splitChild? row5382Orientation.signs box5382_14_gram5_run0 0 0 5 6 (49950604870843) true = box5382_14_gram5_right := by decide +kernel

private def box5382_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_14_gram5_left.bind (run row5382Orientation.signs 8 0x213032102130b9a73296937697a295a2a2b5b265826597a6b675a675))).map Grid.toRows)
private def box5382_14_gram6_run0 : Option (Grid 12) := box5382_14_gram6_run0Rows.map Grid.ofRows
private theorem box5382_14_gram6_run0_eq : (box5382_14_gram5_left.bind (run row5382Orientation.signs 8 0x213032102130b9a73296937697a295a2a2b5b265826597a6b675a675)) = box5382_14_gram6_run0 := by decide +kernel

private def box5382_14_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_14_gram6_run0.bind (run row5382Orientation.signs 6 0x213032102130b9a732969376))).map Grid.toRows)
private def box5382_14_gram6_run8 : Option (Grid 12) := box5382_14_gram6_run8Rows.map Grid.ofRows
private theorem box5382_14_gram6_run8_eq : (box5382_14_gram6_run0.bind (run row5382Orientation.signs 6 0x213032102130b9a732969376)) = box5382_14_gram6_run8 := by decide +kernel

private theorem box5382_14_gram6_run : box5382_14_gram5_left.bind (run row5382Orientation.signs 14 0x213032102130b9a73296937697a295a2a2b5b265826597a6b675a675) = box5382_14_gram6_run8 :=
  run_from_eq row5382Orientation.signs 8 6 0x213032102130b9a73296937697a295a2a2b5b265826597a6b675a675 box5382_14_gram6_run0_eq (box5382_14_gram6_run8_eq)

private def box5382_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_14_gram6_run8 0 0 6 7 (85486239823871) false).map Grid.toRows)
private def box5382_14_gram6_left : Option (Grid 12) := box5382_14_gram6_leftRows.map Grid.ofRows
private theorem box5382_14_gram6_left_eq : splitChild? row5382Orientation.signs box5382_14_gram6_run8 0 0 6 7 (85486239823871) false = box5382_14_gram6_left := by decide +kernel

private def box5382_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_14_gram6_run8 0 0 6 7 (85486239823871) true).map Grid.toRows)
private def box5382_14_gram6_right : Option (Grid 12) := box5382_14_gram6_rightRows.map Grid.ofRows
private theorem box5382_14_gram6_right_eq : splitChild? row5382Orientation.signs box5382_14_gram6_run8 0 0 6 7 (85486239823871) true = box5382_14_gram6_right := by decide +kernel

private def box5382_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_14_gram6_left.bind (run row5382Orientation.signs 8 0x918491739763936281627162983297326130213093baa3b9b3a732a7b396b986a3769376a2b5b975b675a675b2758293726360729362983260323210))).map Grid.toRows)
private def box5382_14_gram7_run0 : Option (Grid 12) := box5382_14_gram7_run0Rows.map Grid.ofRows
private theorem box5382_14_gram7_run0_eq : (box5382_14_gram6_left.bind (run row5382Orientation.signs 8 0x918491739763936281627162983297326130213093baa3b9b3a732a7b396b986a3769376a2b5b975b675a675b2758293726360729362983260323210)) = box5382_14_gram7_run0 := by decide +kernel

private def box5382_14_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_14_gram7_run0.bind (run row5382Orientation.signs 8 0x918491739763936281627162983297326130213093baa3b9b3a732a7b396b986a3769376a2b5b975b675a675))).map Grid.toRows)
private def box5382_14_gram7_run8 : Option (Grid 12) := box5382_14_gram7_run8Rows.map Grid.ofRows
private theorem box5382_14_gram7_run8_eq : (box5382_14_gram7_run0.bind (run row5382Orientation.signs 8 0x918491739763936281627162983297326130213093baa3b9b3a732a7b396b986a3769376a2b5b975b675a675)) = box5382_14_gram7_run8 := by decide +kernel

private def box5382_14_gram7_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_14_gram7_run8.bind (run row5382Orientation.signs 8 0x918491739763936281627162983297326130213093baa3b9b3a732a7))).map Grid.toRows)
private def box5382_14_gram7_run16 : Option (Grid 12) := box5382_14_gram7_run16Rows.map Grid.ofRows
private theorem box5382_14_gram7_run16_eq : (box5382_14_gram7_run8.bind (run row5382Orientation.signs 8 0x918491739763936281627162983297326130213093baa3b9b3a732a7)) = box5382_14_gram7_run16 := by decide +kernel

private def box5382_14_gram7_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_14_gram7_run16.bind (run row5382Orientation.signs 6 0x918491739763936281627162))).map Grid.toRows)
private def box5382_14_gram7_run24 : Option (Grid 12) := box5382_14_gram7_run24Rows.map Grid.ofRows
private theorem box5382_14_gram7_run24_eq : (box5382_14_gram7_run16.bind (run row5382Orientation.signs 6 0x918491739763936281627162)) = box5382_14_gram7_run24 := by decide +kernel

private theorem box5382_14_gram7_run : box5382_14_gram6_left.bind (run row5382Orientation.signs 30 0x918491739763936281627162983297326130213093baa3b9b3a732a7b396b986a3769376a2b5b975b675a675b2758293726360729362983260323210) = box5382_14_gram7_run24 :=
  run_from_eq row5382Orientation.signs 8 22 0x918491739763936281627162983297326130213093baa3b9b3a732a7b396b986a3769376a2b5b975b675a675b2758293726360729362983260323210 box5382_14_gram7_run0_eq (run_from_eq row5382Orientation.signs 8 14 0x918491739763936281627162983297326130213093baa3b9b3a732a7b396b986a3769376a2b5b975b675a675 box5382_14_gram7_run8_eq (run_from_eq row5382Orientation.signs 8 6 0x918491739763936281627162983297326130213093baa3b9b3a732a7 box5382_14_gram7_run16_eq (box5382_14_gram7_run24_eq)))

def box5382_14_gram7 : Tree 12 := .close 30 0x918491739763936281627162983297326130213093baa3b9b3a732a7b396b986a3769376a2b5b975b675a675b2758293726360729362983260323210
private theorem box5382_14_gram7_checked : box5382_14_gram7.checkToFrom row5382Orientation.signs (fun _ => false) box5382_14_gram6_left = true :=
  Tree.checkToFrom_close_eq box5382_14_gram7_run (by decide +kernel)

private def box5382_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_14_gram6_right.bind (run row5382Orientation.signs 8 0xa6b8b6a8a8b78796a8758765983297ba85b7a8968796b9869376b975b675a67598323210))).map Grid.toRows)
private def box5382_14_gram8_run0 : Option (Grid 12) := box5382_14_gram8_run0Rows.map Grid.ofRows
private theorem box5382_14_gram8_run0_eq : (box5382_14_gram6_right.bind (run row5382Orientation.signs 8 0xa6b8b6a8a8b78796a8758765983297ba85b7a8968796b9869376b975b675a67598323210)) = box5382_14_gram8_run0 := by decide +kernel

private def box5382_14_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_14_gram8_run0.bind (run row5382Orientation.signs 8 0xa6b8b6a8a8b78796a8758765983297ba85b7a896))).map Grid.toRows)
private def box5382_14_gram8_run8 : Option (Grid 12) := box5382_14_gram8_run8Rows.map Grid.ofRows
private theorem box5382_14_gram8_run8_eq : (box5382_14_gram8_run0.bind (run row5382Orientation.signs 8 0xa6b8b6a8a8b78796a8758765983297ba85b7a896)) = box5382_14_gram8_run8 := by decide +kernel

private def box5382_14_gram8_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_14_gram8_run8.bind (run row5382Orientation.signs 2 0xa6b8b6a8))).map Grid.toRows)
private def box5382_14_gram8_run16 : Option (Grid 12) := box5382_14_gram8_run16Rows.map Grid.ofRows
private theorem box5382_14_gram8_run16_eq : (box5382_14_gram8_run8.bind (run row5382Orientation.signs 2 0xa6b8b6a8)) = box5382_14_gram8_run16 := by decide +kernel

private theorem box5382_14_gram8_run : box5382_14_gram6_right.bind (run row5382Orientation.signs 18 0xa6b8b6a8a8b78796a8758765983297ba85b7a8968796b9869376b975b675a67598323210) = box5382_14_gram8_run16 :=
  run_from_eq row5382Orientation.signs 8 10 0xa6b8b6a8a8b78796a8758765983297ba85b7a8968796b9869376b975b675a67598323210 box5382_14_gram8_run0_eq (run_from_eq row5382Orientation.signs 8 2 0xa6b8b6a8a8b78796a8758765983297ba85b7a896 box5382_14_gram8_run8_eq (box5382_14_gram8_run16_eq))

def box5382_14_gram8 : Tree 12 := .close 18 0xa6b8b6a8a8b78796a8758765983297ba85b7a8968796b9869376b975b675a67598323210
private theorem box5382_14_gram8_checked : box5382_14_gram8.checkToFrom row5382Orientation.signs (fun _ => false) box5382_14_gram6_right = true :=
  Tree.checkToFrom_close_eq box5382_14_gram8_run (by decide +kernel)

def box5382_14_gram6 : Tree 12 := .split 14 0x213032102130b9a73296937697a295a2a2b5b265826597a6b675a675 6 7 (85486239823871) box5382_14_gram7 box5382_14_gram8
private theorem box5382_14_gram6_checked : box5382_14_gram6.checkToFrom row5382Orientation.signs (fun _ => false) box5382_14_gram5_left = true :=
  Tree.checkToFrom_split_eq box5382_14_gram6_run box5382_14_gram6_left_eq box5382_14_gram6_right_eq box5382_14_gram7_checked box5382_14_gram8_checked

private theorem box5382_14_gram9_run : box5382_14_gram5_right.bind (run row5382Orientation.signs 0 0x0) = box5382_14_gram5_right :=
  run_from_zero row5382Orientation.signs 0 box5382_14_gram5_right

private def box5382_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_14_gram5_right 0 0 6 7 (85486239823871) false).map Grid.toRows)
private def box5382_14_gram9_left : Option (Grid 12) := box5382_14_gram9_leftRows.map Grid.ofRows
private theorem box5382_14_gram9_left_eq : splitChild? row5382Orientation.signs box5382_14_gram5_right 0 0 6 7 (85486239823871) false = box5382_14_gram9_left := by decide +kernel

private def box5382_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_14_gram5_right 0 0 6 7 (85486239823871) true).map Grid.toRows)
private def box5382_14_gram9_right : Option (Grid 12) := box5382_14_gram9_rightRows.map Grid.ofRows
private theorem box5382_14_gram9_right_eq : splitChild? row5382Orientation.signs box5382_14_gram5_right 0 0 6 7 (85486239823871) true = box5382_14_gram9_right := by decide +kernel

private def box5382_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_14_gram9_left.bind (run row5382Orientation.signs 8 0x607550626032326070636072507672656072))).map Grid.toRows)
private def box5382_14_gram10_run0 : Option (Grid 12) := box5382_14_gram10_run0Rows.map Grid.ofRows
private theorem box5382_14_gram10_run0_eq : (box5382_14_gram9_left.bind (run row5382Orientation.signs 8 0x607550626032326070636072507672656072)) = box5382_14_gram10_run0 := by decide +kernel

private def box5382_14_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_14_gram10_run0.bind (run row5382Orientation.signs 1 0x6075))).map Grid.toRows)
private def box5382_14_gram10_run8 : Option (Grid 12) := box5382_14_gram10_run8Rows.map Grid.ofRows
private theorem box5382_14_gram10_run8_eq : (box5382_14_gram10_run0.bind (run row5382Orientation.signs 1 0x6075)) = box5382_14_gram10_run8 := by decide +kernel

private theorem box5382_14_gram10_run : box5382_14_gram9_left.bind (run row5382Orientation.signs 9 0x607550626032326070636072507672656072) = box5382_14_gram10_run8 :=
  run_from_eq row5382Orientation.signs 8 1 0x607550626032326070636072507672656072 box5382_14_gram10_run0_eq (box5382_14_gram10_run8_eq)

def box5382_14_gram10 : Tree 12 := .close 9 0x607550626032326070636072507672656072
private theorem box5382_14_gram10_checked : box5382_14_gram10.checkToFrom row5382Orientation.signs (fun _ => false) box5382_14_gram9_left = true :=
  Tree.checkToFrom_close_eq box5382_14_gram10_run (by decide +kernel)

private def box5382_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_14_gram9_right.bind (run row5382Orientation.signs 8 0x3210327672b5b2a5a275b26572656573726353623260213032106072603232602130321032a77063607260322130a3b732a7b3877265706360728762a2b572b5b26570636072a3b7b387a3765376b675a67570638762))).map Grid.toRows)
private def box5382_14_gram11_run0 : Option (Grid 12) := box5382_14_gram11_run0Rows.map Grid.ofRows
private theorem box5382_14_gram11_run0_eq : (box5382_14_gram9_right.bind (run row5382Orientation.signs 8 0x3210327672b5b2a5a275b26572656573726353623260213032106072603232602130321032a77063607260322130a3b732a7b3877265706360728762a2b572b5b26570636072a3b7b387a3765376b675a67570638762)) = box5382_14_gram11_run0 := by decide +kernel

private def box5382_14_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_14_gram11_run0.bind (run row5382Orientation.signs 8 0x3210327672b5b2a5a275b26572656573726353623260213032106072603232602130321032a77063607260322130a3b732a7b3877265706360728762a2b572b5b26570636072))).map Grid.toRows)
private def box5382_14_gram11_run8 : Option (Grid 12) := box5382_14_gram11_run8Rows.map Grid.ofRows
private theorem box5382_14_gram11_run8_eq : (box5382_14_gram11_run0.bind (run row5382Orientation.signs 8 0x3210327672b5b2a5a275b26572656573726353623260213032106072603232602130321032a77063607260322130a3b732a7b3877265706360728762a2b572b5b26570636072)) = box5382_14_gram11_run8 := by decide +kernel

private def box5382_14_gram11_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_14_gram11_run8.bind (run row5382Orientation.signs 8 0x3210327672b5b2a5a275b26572656573726353623260213032106072603232602130321032a77063607260322130a3b732a7b3877265))).map Grid.toRows)
private def box5382_14_gram11_run16 : Option (Grid 12) := box5382_14_gram11_run16Rows.map Grid.ofRows
private theorem box5382_14_gram11_run16_eq : (box5382_14_gram11_run8.bind (run row5382Orientation.signs 8 0x3210327672b5b2a5a275b26572656573726353623260213032106072603232602130321032a77063607260322130a3b732a7b3877265)) = box5382_14_gram11_run16 := by decide +kernel

private def box5382_14_gram11_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_14_gram11_run16.bind (run row5382Orientation.signs 8 0x3210327672b5b2a5a275b26572656573726353623260213032106072603232602130321032a7))).map Grid.toRows)
private def box5382_14_gram11_run24 : Option (Grid 12) := box5382_14_gram11_run24Rows.map Grid.ofRows
private theorem box5382_14_gram11_run24_eq : (box5382_14_gram11_run16.bind (run row5382Orientation.signs 8 0x3210327672b5b2a5a275b26572656573726353623260213032106072603232602130321032a7)) = box5382_14_gram11_run24 := by decide +kernel

private def box5382_14_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_14_gram11_run24.bind (run row5382Orientation.signs 8 0x3210327672b5b2a5a275b26572656573726353623260))).map Grid.toRows)
private def box5382_14_gram11_run32 : Option (Grid 12) := box5382_14_gram11_run32Rows.map Grid.ofRows
private theorem box5382_14_gram11_run32_eq : (box5382_14_gram11_run24.bind (run row5382Orientation.signs 8 0x3210327672b5b2a5a275b26572656573726353623260)) = box5382_14_gram11_run32 := by decide +kernel

private def box5382_14_gram11_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_14_gram11_run32.bind (run row5382Orientation.signs 3 0x3210327672b5))).map Grid.toRows)
private def box5382_14_gram11_run40 : Option (Grid 12) := box5382_14_gram11_run40Rows.map Grid.ofRows
private theorem box5382_14_gram11_run40_eq : (box5382_14_gram11_run32.bind (run row5382Orientation.signs 3 0x3210327672b5)) = box5382_14_gram11_run40 := by decide +kernel

private theorem box5382_14_gram11_run : box5382_14_gram9_right.bind (run row5382Orientation.signs 43 0x3210327672b5b2a5a275b26572656573726353623260213032106072603232602130321032a77063607260322130a3b732a7b3877265706360728762a2b572b5b26570636072a3b7b387a3765376b675a67570638762) = box5382_14_gram11_run40 :=
  run_from_eq row5382Orientation.signs 8 35 0x3210327672b5b2a5a275b26572656573726353623260213032106072603232602130321032a77063607260322130a3b732a7b3877265706360728762a2b572b5b26570636072a3b7b387a3765376b675a67570638762 box5382_14_gram11_run0_eq (run_from_eq row5382Orientation.signs 8 27 0x3210327672b5b2a5a275b26572656573726353623260213032106072603232602130321032a77063607260322130a3b732a7b3877265706360728762a2b572b5b26570636072 box5382_14_gram11_run8_eq (run_from_eq row5382Orientation.signs 8 19 0x3210327672b5b2a5a275b26572656573726353623260213032106072603232602130321032a77063607260322130a3b732a7b3877265 box5382_14_gram11_run16_eq (run_from_eq row5382Orientation.signs 8 11 0x3210327672b5b2a5a275b26572656573726353623260213032106072603232602130321032a7 box5382_14_gram11_run24_eq (run_from_eq row5382Orientation.signs 8 3 0x3210327672b5b2a5a275b26572656573726353623260 box5382_14_gram11_run32_eq (box5382_14_gram11_run40_eq)))))

def box5382_14_gram11 : Tree 12 := .close 43 0x3210327672b5b2a5a275b26572656573726353623260213032106072603232602130321032a77063607260322130a3b732a7b3877265706360728762a2b572b5b26570636072a3b7b387a3765376b675a67570638762
private theorem box5382_14_gram11_checked : box5382_14_gram11.checkToFrom row5382Orientation.signs (fun _ => false) box5382_14_gram9_right = true :=
  Tree.checkToFrom_close_eq box5382_14_gram11_run (by decide +kernel)

def box5382_14_gram9 : Tree 12 := .split 0 0x0 6 7 (85486239823871) box5382_14_gram10 box5382_14_gram11
private theorem box5382_14_gram9_checked : box5382_14_gram9.checkToFrom row5382Orientation.signs (fun _ => false) box5382_14_gram5_right = true :=
  Tree.checkToFrom_split_eq box5382_14_gram9_run box5382_14_gram9_left_eq box5382_14_gram9_right_eq box5382_14_gram10_checked box5382_14_gram11_checked

def box5382_14_gram5 : Tree 12 := .split 1 0x6072 5 6 (49950604870843) box5382_14_gram6 box5382_14_gram9
private theorem box5382_14_gram5_checked : box5382_14_gram5.checkToFrom row5382Orientation.signs (fun _ => false) box5382_14_gram3_right = true :=
  Tree.checkToFrom_split_eq box5382_14_gram5_run box5382_14_gram5_left_eq box5382_14_gram5_right_eq box5382_14_gram6_checked box5382_14_gram9_checked

def box5382_14_gram3 : Tree 12 := .split 0 0x0 6 7 (67896666159472) box5382_14_gram4 box5382_14_gram5
private theorem box5382_14_gram3_checked : box5382_14_gram3.checkToFrom row5382Orientation.signs (fun _ => false) box5382_14_gram2_left = true :=
  Tree.checkToFrom_split_eq box5382_14_gram3_run box5382_14_gram3_left_eq box5382_14_gram3_right_eq box5382_14_gram4_checked box5382_14_gram5_checked

private def box5382_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_14_gram2_right.bind (run row5382Orientation.signs 2 0xb1525162))).map Grid.toRows)
private def box5382_14_gram12_run0 : Option (Grid 12) := box5382_14_gram12_run0Rows.map Grid.ofRows
private theorem box5382_14_gram12_run0_eq : (box5382_14_gram2_right.bind (run row5382Orientation.signs 2 0xb1525162)) = box5382_14_gram12_run0 := by decide +kernel

private theorem box5382_14_gram12_run : box5382_14_gram2_right.bind (run row5382Orientation.signs 2 0xb1525162) = box5382_14_gram12_run0 :=
  box5382_14_gram12_run0_eq

private def box5382_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_14_gram12_run0 0 0 6 7 (67896666159472) false).map Grid.toRows)
private def box5382_14_gram12_left : Option (Grid 12) := box5382_14_gram12_leftRows.map Grid.ofRows
private theorem box5382_14_gram12_left_eq : splitChild? row5382Orientation.signs box5382_14_gram12_run0 0 0 6 7 (67896666159472) false = box5382_14_gram12_left := by decide +kernel

private def box5382_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_14_gram12_run0 0 0 6 7 (67896666159472) true).map Grid.toRows)
private def box5382_14_gram12_right : Option (Grid 12) := box5382_14_gram12_rightRows.map Grid.ofRows
private theorem box5382_14_gram12_right_eq : splitChild? row5382Orientation.signs box5382_14_gram12_run0 0 0 6 7 (67896666159472) true = box5382_14_gram12_right := by decide +kernel

private def box5382_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_14_gram12_left.bind (run row5382Orientation.signs 6 0x607550627630607370636072))).map Grid.toRows)
private def box5382_14_gram13_run0 : Option (Grid 12) := box5382_14_gram13_run0Rows.map Grid.ofRows
private theorem box5382_14_gram13_run0_eq : (box5382_14_gram12_left.bind (run row5382Orientation.signs 6 0x607550627630607370636072)) = box5382_14_gram13_run0 := by decide +kernel

private theorem box5382_14_gram13_run : box5382_14_gram12_left.bind (run row5382Orientation.signs 6 0x607550627630607370636072) = box5382_14_gram13_run0 :=
  box5382_14_gram13_run0_eq

def box5382_14_gram13 : Tree 12 := .close 6 0x607550627630607370636072
private theorem box5382_14_gram13_checked : box5382_14_gram13.checkToFrom row5382Orientation.signs (fun _ => false) box5382_14_gram12_left = true :=
  Tree.checkToFrom_close_eq box5382_14_gram13_run (by decide +kernel)

private def box5382_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_14_gram12_right.bind (run row5382Orientation.signs 8 0xb062b2a5b265b0735062b387b6756072))).map Grid.toRows)
private def box5382_14_gram14_run0 : Option (Grid 12) := box5382_14_gram14_run0Rows.map Grid.ofRows
private theorem box5382_14_gram14_run0_eq : (box5382_14_gram12_right.bind (run row5382Orientation.signs 8 0xb062b2a5b265b0735062b387b6756072)) = box5382_14_gram14_run0 := by decide +kernel

private theorem box5382_14_gram14_run : box5382_14_gram12_right.bind (run row5382Orientation.signs 8 0xb062b2a5b265b0735062b387b6756072) = box5382_14_gram14_run0 :=
  box5382_14_gram14_run0_eq

private def box5382_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_14_gram14_run0 0 0 5 6 (92295090095109) false).map Grid.toRows)
private def box5382_14_gram14_left : Option (Grid 12) := box5382_14_gram14_leftRows.map Grid.ofRows
private theorem box5382_14_gram14_left_eq : splitChild? row5382Orientation.signs box5382_14_gram14_run0 0 0 5 6 (92295090095109) false = box5382_14_gram14_left := by decide +kernel

private def box5382_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_14_gram14_run0 0 0 5 6 (92295090095109) true).map Grid.toRows)
private def box5382_14_gram14_right : Option (Grid 12) := box5382_14_gram14_rightRows.map Grid.ofRows
private theorem box5382_14_gram14_right_eq : splitChild? row5382Orientation.signs box5382_14_gram14_run0 0 0 5 6 (92295090095109) true = box5382_14_gram14_right := by decide +kernel

private def box5382_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_14_gram14_left.bind (run row5382Orientation.signs 8 0x50a7a0b570b5b07550626052b031b370b130a0b750b7b38787b3b031b130b162b370a0b5b675b075b265b065))).map Grid.toRows)
private def box5382_14_gram15_run0 : Option (Grid 12) := box5382_14_gram15_run0Rows.map Grid.ofRows
private theorem box5382_14_gram15_run0_eq : (box5382_14_gram14_left.bind (run row5382Orientation.signs 8 0x50a7a0b570b5b07550626052b031b370b130a0b750b7b38787b3b031b130b162b370a0b5b675b075b265b065)) = box5382_14_gram15_run0 := by decide +kernel

private def box5382_14_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_14_gram15_run0.bind (run row5382Orientation.signs 8 0x50a7a0b570b5b07550626052b031b370b130a0b750b7b38787b3b031))).map Grid.toRows)
private def box5382_14_gram15_run8 : Option (Grid 12) := box5382_14_gram15_run8Rows.map Grid.ofRows
private theorem box5382_14_gram15_run8_eq : (box5382_14_gram15_run0.bind (run row5382Orientation.signs 8 0x50a7a0b570b5b07550626052b031b370b130a0b750b7b38787b3b031)) = box5382_14_gram15_run8 := by decide +kernel

private def box5382_14_gram15_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_14_gram15_run8.bind (run row5382Orientation.signs 6 0x50a7a0b570b5b07550626052))).map Grid.toRows)
private def box5382_14_gram15_run16 : Option (Grid 12) := box5382_14_gram15_run16Rows.map Grid.ofRows
private theorem box5382_14_gram15_run16_eq : (box5382_14_gram15_run8.bind (run row5382Orientation.signs 6 0x50a7a0b570b5b07550626052)) = box5382_14_gram15_run16 := by decide +kernel

private theorem box5382_14_gram15_run : box5382_14_gram14_left.bind (run row5382Orientation.signs 22 0x50a7a0b570b5b07550626052b031b370b130a0b750b7b38787b3b031b130b162b370a0b5b675b075b265b065) = box5382_14_gram15_run16 :=
  run_from_eq row5382Orientation.signs 8 14 0x50a7a0b570b5b07550626052b031b370b130a0b750b7b38787b3b031b130b162b370a0b5b675b075b265b065 box5382_14_gram15_run0_eq (run_from_eq row5382Orientation.signs 8 6 0x50a7a0b570b5b07550626052b031b370b130a0b750b7b38787b3b031 box5382_14_gram15_run8_eq (box5382_14_gram15_run16_eq))

def box5382_14_gram15 : Tree 12 := .close 22 0x50a7a0b570b5b07550626052b031b370b130a0b750b7b38787b3b031b130b162b370a0b5b675b075b265b065
private theorem box5382_14_gram15_checked : box5382_14_gram15.checkToFrom row5382Orientation.signs (fun _ => false) box5382_14_gram14_left = true :=
  Tree.checkToFrom_close_eq box5382_14_gram15_run (by decide +kernel)

private def box5382_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_14_gram14_right.bind (run row5382Orientation.signs 8 0xb031b370b130b075b065b1625062b652))).map Grid.toRows)
private def box5382_14_gram16_run0 : Option (Grid 12) := box5382_14_gram16_run0Rows.map Grid.ofRows
private theorem box5382_14_gram16_run0_eq : (box5382_14_gram14_right.bind (run row5382Orientation.signs 8 0xb031b370b130b075b065b1625062b652)) = box5382_14_gram16_run0 := by decide +kernel

private theorem box5382_14_gram16_run : box5382_14_gram14_right.bind (run row5382Orientation.signs 8 0xb031b370b130b075b065b1625062b652) = box5382_14_gram16_run0 :=
  box5382_14_gram16_run0_eq

def box5382_14_gram16 : Tree 12 := .close 8 0xb031b370b130b075b065b1625062b652
private theorem box5382_14_gram16_checked : box5382_14_gram16.checkToFrom row5382Orientation.signs (fun _ => false) box5382_14_gram14_right = true :=
  Tree.checkToFrom_close_eq box5382_14_gram16_run (by decide +kernel)

def box5382_14_gram14 : Tree 12 := .split 8 0xb062b2a5b265b0735062b387b6756072 5 6 (92295090095109) box5382_14_gram15 box5382_14_gram16
private theorem box5382_14_gram14_checked : box5382_14_gram14.checkToFrom row5382Orientation.signs (fun _ => false) box5382_14_gram12_right = true :=
  Tree.checkToFrom_split_eq box5382_14_gram14_run box5382_14_gram14_left_eq box5382_14_gram14_right_eq box5382_14_gram15_checked box5382_14_gram16_checked

def box5382_14_gram12 : Tree 12 := .split 2 0xb1525162 6 7 (67896666159472) box5382_14_gram13 box5382_14_gram14
private theorem box5382_14_gram12_checked : box5382_14_gram12.checkToFrom row5382Orientation.signs (fun _ => false) box5382_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box5382_14_gram12_run box5382_14_gram12_left_eq box5382_14_gram12_right_eq box5382_14_gram13_checked box5382_14_gram14_checked

def box5382_14_gram2 : Tree 12 := .split 0 0x0 5 6 (71122847482976) box5382_14_gram3 box5382_14_gram12
private theorem box5382_14_gram2_checked : box5382_14_gram2.checkToFrom row5382Orientation.signs (fun _ => false) box5382_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box5382_14_gram2_run box5382_14_gram2_left_eq box5382_14_gram2_right_eq box5382_14_gram3_checked box5382_14_gram12_checked

private def box5382_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_14_gram1_right.bind (run row5382Orientation.signs 8 0xb6a765a7b183a67385b7a3b7b387827670638762))).map Grid.toRows)
private def box5382_14_gram17_run0 : Option (Grid 12) := box5382_14_gram17_run0Rows.map Grid.ofRows
private theorem box5382_14_gram17_run0_eq : (box5382_14_gram1_right.bind (run row5382Orientation.signs 8 0xb6a765a7b183a67385b7a3b7b387827670638762)) = box5382_14_gram17_run0 := by decide +kernel

private def box5382_14_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_14_gram17_run0.bind (run row5382Orientation.signs 2 0xb6a765a7))).map Grid.toRows)
private def box5382_14_gram17_run8 : Option (Grid 12) := box5382_14_gram17_run8Rows.map Grid.ofRows
private theorem box5382_14_gram17_run8_eq : (box5382_14_gram17_run0.bind (run row5382Orientation.signs 2 0xb6a765a7)) = box5382_14_gram17_run8 := by decide +kernel

private theorem box5382_14_gram17_run : box5382_14_gram1_right.bind (run row5382Orientation.signs 10 0xb6a765a7b183a67385b7a3b7b387827670638762) = box5382_14_gram17_run8 :=
  run_from_eq row5382Orientation.signs 8 2 0xb6a765a7b183a67385b7a3b7b387827670638762 box5382_14_gram17_run0_eq (box5382_14_gram17_run8_eq)

private def box5382_14_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_14_gram17_run8 0 0 5 6 (69140183154373) false).map Grid.toRows)
private def box5382_14_gram17_left : Option (Grid 12) := box5382_14_gram17_leftRows.map Grid.ofRows
private theorem box5382_14_gram17_left_eq : splitChild? row5382Orientation.signs box5382_14_gram17_run8 0 0 5 6 (69140183154373) false = box5382_14_gram17_left := by decide +kernel

private def box5382_14_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_14_gram17_run8 0 0 5 6 (69140183154373) true).map Grid.toRows)
private def box5382_14_gram17_right : Option (Grid 12) := box5382_14_gram17_rightRows.map Grid.ofRows
private theorem box5382_14_gram17_right_eq : splitChild? row5382Orientation.signs box5382_14_gram17_run8 0 0 5 6 (69140183154373) true = box5382_14_gram17_right := by decide +kernel

private def box5382_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_14_gram17_left.bind (run row5382Orientation.signs 1 0x76b5))).map Grid.toRows)
private def box5382_14_gram18_run0 : Option (Grid 12) := box5382_14_gram18_run0Rows.map Grid.ofRows
private theorem box5382_14_gram18_run0_eq : (box5382_14_gram17_left.bind (run row5382Orientation.signs 1 0x76b5)) = box5382_14_gram18_run0 := by decide +kernel

private theorem box5382_14_gram18_run : box5382_14_gram17_left.bind (run row5382Orientation.signs 1 0x76b5) = box5382_14_gram18_run0 :=
  box5382_14_gram18_run0_eq

private def box5382_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_14_gram18_run0 0 0 6 7 (131153079705272) false).map Grid.toRows)
private def box5382_14_gram18_left : Option (Grid 12) := box5382_14_gram18_leftRows.map Grid.ofRows
private theorem box5382_14_gram18_left_eq : splitChild? row5382Orientation.signs box5382_14_gram18_run0 0 0 6 7 (131153079705272) false = box5382_14_gram18_left := by decide +kernel

private def box5382_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_14_gram18_run0 0 0 6 7 (131153079705272) true).map Grid.toRows)
private def box5382_14_gram18_right : Option (Grid 12) := box5382_14_gram18_rightRows.map Grid.ofRows
private theorem box5382_14_gram18_right_eq : splitChild? row5382Orientation.signs box5382_14_gram18_run0 0 0 6 7 (131153079705272) true = box5382_14_gram18_right := by decide +kernel

private theorem box5382_14_gram19_run : box5382_14_gram18_left.bind (run row5382Orientation.signs 0 0x0) = box5382_14_gram18_left :=
  run_from_zero row5382Orientation.signs 0 box5382_14_gram18_left

private def box5382_14_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_14_gram18_left 0 0 5 6 (48959272706541) false).map Grid.toRows)
private def box5382_14_gram19_left : Option (Grid 12) := box5382_14_gram19_leftRows.map Grid.ofRows
private theorem box5382_14_gram19_left_eq : splitChild? row5382Orientation.signs box5382_14_gram18_left 0 0 5 6 (48959272706541) false = box5382_14_gram19_left := by decide +kernel

private def box5382_14_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_14_gram18_left 0 0 5 6 (48959272706541) true).map Grid.toRows)
private def box5382_14_gram19_right : Option (Grid 12) := box5382_14_gram19_rightRows.map Grid.ofRows
private theorem box5382_14_gram19_right_eq : splitChild? row5382Orientation.signs box5382_14_gram18_left 0 0 5 6 (48959272706541) true = box5382_14_gram19_right := by decide +kernel

private def box5382_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_14_gram19_left.bind (run row5382Orientation.signs 4 0x97a595a2a2b5b265))).map Grid.toRows)
private def box5382_14_gram20_run0 : Option (Grid 12) := box5382_14_gram20_run0Rows.map Grid.ofRows
private theorem box5382_14_gram20_run0_eq : (box5382_14_gram19_left.bind (run row5382Orientation.signs 4 0x97a595a2a2b5b265)) = box5382_14_gram20_run0 := by decide +kernel

private theorem box5382_14_gram20_run : box5382_14_gram19_left.bind (run row5382Orientation.signs 4 0x97a595a2a2b5b265) = box5382_14_gram20_run0 :=
  box5382_14_gram20_run0_eq

private def box5382_14_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_14_gram20_run0 0 0 6 7 (117114446596771) false).map Grid.toRows)
private def box5382_14_gram20_left : Option (Grid 12) := box5382_14_gram20_leftRows.map Grid.ofRows
private theorem box5382_14_gram20_left_eq : splitChild? row5382Orientation.signs box5382_14_gram20_run0 0 0 6 7 (117114446596771) false = box5382_14_gram20_left := by decide +kernel

private def box5382_14_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_14_gram20_run0 0 0 6 7 (117114446596771) true).map Grid.toRows)
private def box5382_14_gram20_right : Option (Grid 12) := box5382_14_gram20_rightRows.map Grid.ofRows
private theorem box5382_14_gram20_right_eq : splitChild? row5382Orientation.signs box5382_14_gram20_run0 0 0 6 7 (117114446596771) true = box5382_14_gram20_right := by decide +kernel

private def box5382_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_14_gram20_left.bind (run row5382Orientation.signs 8 0x218681949832913221303210329693768276976397a29362213032969376a2b5b26597a297a6b675a675))).map Grid.toRows)
private def box5382_14_gram21_run0 : Option (Grid 12) := box5382_14_gram21_run0Rows.map Grid.ofRows
private theorem box5382_14_gram21_run0_eq : (box5382_14_gram20_left.bind (run row5382Orientation.signs 8 0x218681949832913221303210329693768276976397a29362213032969376a2b5b26597a297a6b675a675)) = box5382_14_gram21_run0 := by decide +kernel

private def box5382_14_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_14_gram21_run0.bind (run row5382Orientation.signs 8 0x218681949832913221303210329693768276976397a293622130))).map Grid.toRows)
private def box5382_14_gram21_run8 : Option (Grid 12) := box5382_14_gram21_run8Rows.map Grid.ofRows
private theorem box5382_14_gram21_run8_eq : (box5382_14_gram21_run0.bind (run row5382Orientation.signs 8 0x218681949832913221303210329693768276976397a293622130)) = box5382_14_gram21_run8 := by decide +kernel

private def box5382_14_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_14_gram21_run8.bind (run row5382Orientation.signs 5 0x21868194983291322130))).map Grid.toRows)
private def box5382_14_gram21_run16 : Option (Grid 12) := box5382_14_gram21_run16Rows.map Grid.ofRows
private theorem box5382_14_gram21_run16_eq : (box5382_14_gram21_run8.bind (run row5382Orientation.signs 5 0x21868194983291322130)) = box5382_14_gram21_run16 := by decide +kernel

private theorem box5382_14_gram21_run : box5382_14_gram20_left.bind (run row5382Orientation.signs 21 0x218681949832913221303210329693768276976397a29362213032969376a2b5b26597a297a6b675a675) = box5382_14_gram21_run16 :=
  run_from_eq row5382Orientation.signs 8 13 0x218681949832913221303210329693768276976397a29362213032969376a2b5b26597a297a6b675a675 box5382_14_gram21_run0_eq (run_from_eq row5382Orientation.signs 8 5 0x218681949832913221303210329693768276976397a293622130 box5382_14_gram21_run8_eq (box5382_14_gram21_run16_eq))

def box5382_14_gram21 : Tree 12 := .close 21 0x218681949832913221303210329693768276976397a29362213032969376a2b5b26597a297a6b675a675
private theorem box5382_14_gram21_checked : box5382_14_gram21.checkToFrom row5382Orientation.signs (fun _ => false) box5382_14_gram20_left = true :=
  Tree.checkToFrom_close_eq box5382_14_gram21_run (by decide +kernel)

private def box5382_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_14_gram20_right.bind (run row5382Orientation.signs 8 0x97a59763953293212130321095a753a73296937697a59184976381629832932121303210a3b795a7b38787963296937697a5918495a3976393628162983221303210a3b7b38787963296937697a595a3936298322130321032969376213097a63296a376937653768276a675))).map Grid.toRows)
private def box5382_14_gram22_run0 : Option (Grid 12) := box5382_14_gram22_run0Rows.map Grid.ofRows
private theorem box5382_14_gram22_run0_eq : (box5382_14_gram20_right.bind (run row5382Orientation.signs 8 0x97a59763953293212130321095a753a73296937697a59184976381629832932121303210a3b795a7b38787963296937697a5918495a3976393628162983221303210a3b7b38787963296937697a595a3936298322130321032969376213097a63296a376937653768276a675)) = box5382_14_gram22_run0 := by decide +kernel

private def box5382_14_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_14_gram22_run0.bind (run row5382Orientation.signs 8 0x97a59763953293212130321095a753a73296937697a59184976381629832932121303210a3b795a7b38787963296937697a5918495a3976393628162983221303210a3b7b38787963296937697a595a3936298322130321032969376))).map Grid.toRows)
private def box5382_14_gram22_run8 : Option (Grid 12) := box5382_14_gram22_run8Rows.map Grid.ofRows
private theorem box5382_14_gram22_run8_eq : (box5382_14_gram22_run0.bind (run row5382Orientation.signs 8 0x97a59763953293212130321095a753a73296937697a59184976381629832932121303210a3b795a7b38787963296937697a5918495a3976393628162983221303210a3b7b38787963296937697a595a3936298322130321032969376)) = box5382_14_gram22_run8 := by decide +kernel

private def box5382_14_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_14_gram22_run8.bind (run row5382Orientation.signs 8 0x97a59763953293212130321095a753a73296937697a59184976381629832932121303210a3b795a7b38787963296937697a5918495a3976393628162983221303210a3b7b387879632969376))).map Grid.toRows)
private def box5382_14_gram22_run16 : Option (Grid 12) := box5382_14_gram22_run16Rows.map Grid.ofRows
private theorem box5382_14_gram22_run16_eq : (box5382_14_gram22_run8.bind (run row5382Orientation.signs 8 0x97a59763953293212130321095a753a73296937697a59184976381629832932121303210a3b795a7b38787963296937697a5918495a3976393628162983221303210a3b7b387879632969376)) = box5382_14_gram22_run16 := by decide +kernel

private def box5382_14_gram22_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_14_gram22_run16.bind (run row5382Orientation.signs 8 0x97a59763953293212130321095a753a73296937697a59184976381629832932121303210a3b795a7b38787963296937697a5918495a3976393628162))).map Grid.toRows)
private def box5382_14_gram22_run24 : Option (Grid 12) := box5382_14_gram22_run24Rows.map Grid.ofRows
private theorem box5382_14_gram22_run24_eq : (box5382_14_gram22_run16.bind (run row5382Orientation.signs 8 0x97a59763953293212130321095a753a73296937697a59184976381629832932121303210a3b795a7b38787963296937697a5918495a3976393628162)) = box5382_14_gram22_run24 := by decide +kernel

private def box5382_14_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_14_gram22_run24.bind (run row5382Orientation.signs 8 0x97a59763953293212130321095a753a73296937697a59184976381629832932121303210a3b795a7b3878796))).map Grid.toRows)
private def box5382_14_gram22_run32 : Option (Grid 12) := box5382_14_gram22_run32Rows.map Grid.ofRows
private theorem box5382_14_gram22_run32_eq : (box5382_14_gram22_run24.bind (run row5382Orientation.signs 8 0x97a59763953293212130321095a753a73296937697a59184976381629832932121303210a3b795a7b3878796)) = box5382_14_gram22_run32 := by decide +kernel

private def box5382_14_gram22_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_14_gram22_run32.bind (run row5382Orientation.signs 8 0x97a59763953293212130321095a753a73296937697a5918497638162))).map Grid.toRows)
private def box5382_14_gram22_run40 : Option (Grid 12) := box5382_14_gram22_run40Rows.map Grid.ofRows
private theorem box5382_14_gram22_run40_eq : (box5382_14_gram22_run32.bind (run row5382Orientation.signs 8 0x97a59763953293212130321095a753a73296937697a5918497638162)) = box5382_14_gram22_run40 := by decide +kernel

private def box5382_14_gram22_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_14_gram22_run40.bind (run row5382Orientation.signs 6 0x97a597639532932121303210))).map Grid.toRows)
private def box5382_14_gram22_run48 : Option (Grid 12) := box5382_14_gram22_run48Rows.map Grid.ofRows
private theorem box5382_14_gram22_run48_eq : (box5382_14_gram22_run40.bind (run row5382Orientation.signs 6 0x97a597639532932121303210)) = box5382_14_gram22_run48 := by decide +kernel

private theorem box5382_14_gram22_run : box5382_14_gram20_right.bind (run row5382Orientation.signs 54 0x97a59763953293212130321095a753a73296937697a59184976381629832932121303210a3b795a7b38787963296937697a5918495a3976393628162983221303210a3b7b38787963296937697a595a3936298322130321032969376213097a63296a376937653768276a675) = box5382_14_gram22_run48 :=
  run_from_eq row5382Orientation.signs 8 46 0x97a59763953293212130321095a753a73296937697a59184976381629832932121303210a3b795a7b38787963296937697a5918495a3976393628162983221303210a3b7b38787963296937697a595a3936298322130321032969376213097a63296a376937653768276a675 box5382_14_gram22_run0_eq (run_from_eq row5382Orientation.signs 8 38 0x97a59763953293212130321095a753a73296937697a59184976381629832932121303210a3b795a7b38787963296937697a5918495a3976393628162983221303210a3b7b38787963296937697a595a3936298322130321032969376 box5382_14_gram22_run8_eq (run_from_eq row5382Orientation.signs 8 30 0x97a59763953293212130321095a753a73296937697a59184976381629832932121303210a3b795a7b38787963296937697a5918495a3976393628162983221303210a3b7b387879632969376 box5382_14_gram22_run16_eq (run_from_eq row5382Orientation.signs 8 22 0x97a59763953293212130321095a753a73296937697a59184976381629832932121303210a3b795a7b38787963296937697a5918495a3976393628162 box5382_14_gram22_run24_eq (run_from_eq row5382Orientation.signs 8 14 0x97a59763953293212130321095a753a73296937697a59184976381629832932121303210a3b795a7b3878796 box5382_14_gram22_run32_eq (run_from_eq row5382Orientation.signs 8 6 0x97a59763953293212130321095a753a73296937697a5918497638162 box5382_14_gram22_run40_eq (box5382_14_gram22_run48_eq))))))

def box5382_14_gram22 : Tree 12 := .close 54 0x97a59763953293212130321095a753a73296937697a59184976381629832932121303210a3b795a7b38787963296937697a5918495a3976393628162983221303210a3b7b38787963296937697a595a3936298322130321032969376213097a63296a376937653768276a675
private theorem box5382_14_gram22_checked : box5382_14_gram22.checkToFrom row5382Orientation.signs (fun _ => false) box5382_14_gram20_right = true :=
  Tree.checkToFrom_close_eq box5382_14_gram22_run (by decide +kernel)

def box5382_14_gram20 : Tree 12 := .split 4 0x97a595a2a2b5b265 6 7 (117114446596771) box5382_14_gram21 box5382_14_gram22
private theorem box5382_14_gram20_checked : box5382_14_gram20.checkToFrom row5382Orientation.signs (fun _ => false) box5382_14_gram19_left = true :=
  Tree.checkToFrom_split_eq box5382_14_gram20_run box5382_14_gram20_left_eq box5382_14_gram20_right_eq box5382_14_gram21_checked box5382_14_gram22_checked

private def box5382_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_14_gram19_right.bind (run row5382Orientation.signs 8 0xb075706376535362506260526032b031b3703260b130321053b750b7b0757063506260526032b031b3703260b130213050b7b0755062605260323261b031b370b130613050b7b38787b5b075b073706350626052b37085b750b787b5b075b07370635062605285b750b7b38787b5b0737063605285b750b7b38787b5b073b162b06285b7b38787b5b26585b78576b6758765))).map Grid.toRows)
private def box5382_14_gram23_run0 : Option (Grid 12) := box5382_14_gram23_run0Rows.map Grid.ofRows
private theorem box5382_14_gram23_run0_eq : (box5382_14_gram19_right.bind (run row5382Orientation.signs 8 0xb075706376535362506260526032b031b3703260b130321053b750b7b0757063506260526032b031b3703260b130213050b7b0755062605260323261b031b370b130613050b7b38787b5b075b073706350626052b37085b750b787b5b075b07370635062605285b750b7b38787b5b0737063605285b750b7b38787b5b073b162b06285b7b38787b5b26585b78576b6758765)) = box5382_14_gram23_run0 := by decide +kernel

private def box5382_14_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_14_gram23_run0.bind (run row5382Orientation.signs 8 0xb075706376535362506260526032b031b3703260b130321053b750b7b0757063506260526032b031b3703260b130213050b7b0755062605260323261b031b370b130613050b7b38787b5b075b073706350626052b37085b750b787b5b075b07370635062605285b750b7b38787b5b0737063605285b750b7b38787b5b073b162b062))).map Grid.toRows)
private def box5382_14_gram23_run8 : Option (Grid 12) := box5382_14_gram23_run8Rows.map Grid.ofRows
private theorem box5382_14_gram23_run8_eq : (box5382_14_gram23_run0.bind (run row5382Orientation.signs 8 0xb075706376535362506260526032b031b3703260b130321053b750b7b0757063506260526032b031b3703260b130213050b7b0755062605260323261b031b370b130613050b7b38787b5b075b073706350626052b37085b750b787b5b075b07370635062605285b750b7b38787b5b0737063605285b750b7b38787b5b073b162b062)) = box5382_14_gram23_run8 := by decide +kernel

private def box5382_14_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_14_gram23_run8.bind (run row5382Orientation.signs 8 0xb075706376535362506260526032b031b3703260b130321053b750b7b0757063506260526032b031b3703260b130213050b7b0755062605260323261b031b370b130613050b7b38787b5b075b073706350626052b37085b750b787b5b075b07370635062605285b750b7b38787b5b0737063))).map Grid.toRows)
private def box5382_14_gram23_run16 : Option (Grid 12) := box5382_14_gram23_run16Rows.map Grid.ofRows
private theorem box5382_14_gram23_run16_eq : (box5382_14_gram23_run8.bind (run row5382Orientation.signs 8 0xb075706376535362506260526032b031b3703260b130321053b750b7b0757063506260526032b031b3703260b130213050b7b0755062605260323261b031b370b130613050b7b38787b5b075b073706350626052b37085b750b787b5b075b07370635062605285b750b7b38787b5b0737063)) = box5382_14_gram23_run16 := by decide +kernel

private def box5382_14_gram23_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_14_gram23_run16.bind (run row5382Orientation.signs 8 0xb075706376535362506260526032b031b3703260b130321053b750b7b0757063506260526032b031b3703260b130213050b7b0755062605260323261b031b370b130613050b7b38787b5b075b073706350626052b37085b750b787b5b075b0737063))).map Grid.toRows)
private def box5382_14_gram23_run24 : Option (Grid 12) := box5382_14_gram23_run24Rows.map Grid.ofRows
private theorem box5382_14_gram23_run24_eq : (box5382_14_gram23_run16.bind (run row5382Orientation.signs 8 0xb075706376535362506260526032b031b3703260b130321053b750b7b0757063506260526032b031b3703260b130213050b7b0755062605260323261b031b370b130613050b7b38787b5b075b073706350626052b37085b750b787b5b075b0737063)) = box5382_14_gram23_run24 := by decide +kernel

private def box5382_14_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_14_gram23_run24.bind (run row5382Orientation.signs 8 0xb075706376535362506260526032b031b3703260b130321053b750b7b0757063506260526032b031b3703260b130213050b7b0755062605260323261b031b370b130613050b7b38787b5b075b07370635062))).map Grid.toRows)
private def box5382_14_gram23_run32 : Option (Grid 12) := box5382_14_gram23_run32Rows.map Grid.ofRows
private theorem box5382_14_gram23_run32_eq : (box5382_14_gram23_run24.bind (run row5382Orientation.signs 8 0xb075706376535362506260526032b031b3703260b130321053b750b7b0757063506260526032b031b3703260b130213050b7b0755062605260323261b031b370b130613050b7b38787b5b075b07370635062)) = box5382_14_gram23_run32 := by decide +kernel

private def box5382_14_gram23_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_14_gram23_run32.bind (run row5382Orientation.signs 8 0xb075706376535362506260526032b031b3703260b130321053b750b7b0757063506260526032b031b3703260b130213050b7b0755062605260323261b031b370b130))).map Grid.toRows)
private def box5382_14_gram23_run40 : Option (Grid 12) := box5382_14_gram23_run40Rows.map Grid.ofRows
private theorem box5382_14_gram23_run40_eq : (box5382_14_gram23_run32.bind (run row5382Orientation.signs 8 0xb075706376535362506260526032b031b3703260b130321053b750b7b0757063506260526032b031b3703260b130213050b7b0755062605260323261b031b370b130)) = box5382_14_gram23_run40 := by decide +kernel

private def box5382_14_gram23_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_14_gram23_run40.bind (run row5382Orientation.signs 8 0xb075706376535362506260526032b031b3703260b130321053b750b7b0757063506260526032b031b3703260b130213050b7))).map Grid.toRows)
private def box5382_14_gram23_run48 : Option (Grid 12) := box5382_14_gram23_run48Rows.map Grid.ofRows
private theorem box5382_14_gram23_run48_eq : (box5382_14_gram23_run40.bind (run row5382Orientation.signs 8 0xb075706376535362506260526032b031b3703260b130321053b750b7b0757063506260526032b031b3703260b130213050b7)) = box5382_14_gram23_run48 := by decide +kernel

private def box5382_14_gram23_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_14_gram23_run48.bind (run row5382Orientation.signs 8 0xb075706376535362506260526032b031b3703260b130321053b750b7b07570635062))).map Grid.toRows)
private def box5382_14_gram23_run56 : Option (Grid 12) := box5382_14_gram23_run56Rows.map Grid.ofRows
private theorem box5382_14_gram23_run56_eq : (box5382_14_gram23_run48.bind (run row5382Orientation.signs 8 0xb075706376535362506260526032b031b3703260b130321053b750b7b07570635062)) = box5382_14_gram23_run56 := by decide +kernel

private def box5382_14_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_14_gram23_run56.bind (run row5382Orientation.signs 8 0xb075706376535362506260526032b031b370))).map Grid.toRows)
private def box5382_14_gram23_run64 : Option (Grid 12) := box5382_14_gram23_run64Rows.map Grid.ofRows
private theorem box5382_14_gram23_run64_eq : (box5382_14_gram23_run56.bind (run row5382Orientation.signs 8 0xb075706376535362506260526032b031b370)) = box5382_14_gram23_run64 := by decide +kernel

private def box5382_14_gram23_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_14_gram23_run64.bind (run row5382Orientation.signs 1 0xb075))).map Grid.toRows)
private def box5382_14_gram23_run72 : Option (Grid 12) := box5382_14_gram23_run72Rows.map Grid.ofRows
private theorem box5382_14_gram23_run72_eq : (box5382_14_gram23_run64.bind (run row5382Orientation.signs 1 0xb075)) = box5382_14_gram23_run72 := by decide +kernel

private theorem box5382_14_gram23_run : box5382_14_gram19_right.bind (run row5382Orientation.signs 73 0xb075706376535362506260526032b031b3703260b130321053b750b7b0757063506260526032b031b3703260b130213050b7b0755062605260323261b031b370b130613050b7b38787b5b075b073706350626052b37085b750b787b5b075b07370635062605285b750b7b38787b5b0737063605285b750b7b38787b5b073b162b06285b7b38787b5b26585b78576b6758765) = box5382_14_gram23_run72 :=
  run_from_eq row5382Orientation.signs 8 65 0xb075706376535362506260526032b031b3703260b130321053b750b7b0757063506260526032b031b3703260b130213050b7b0755062605260323261b031b370b130613050b7b38787b5b075b073706350626052b37085b750b787b5b075b07370635062605285b750b7b38787b5b0737063605285b750b7b38787b5b073b162b06285b7b38787b5b26585b78576b6758765 box5382_14_gram23_run0_eq (run_from_eq row5382Orientation.signs 8 57 0xb075706376535362506260526032b031b3703260b130321053b750b7b0757063506260526032b031b3703260b130213050b7b0755062605260323261b031b370b130613050b7b38787b5b075b073706350626052b37085b750b787b5b075b07370635062605285b750b7b38787b5b0737063605285b750b7b38787b5b073b162b062 box5382_14_gram23_run8_eq (run_from_eq row5382Orientation.signs 8 49 0xb075706376535362506260526032b031b3703260b130321053b750b7b0757063506260526032b031b3703260b130213050b7b0755062605260323261b031b370b130613050b7b38787b5b075b073706350626052b37085b750b787b5b075b07370635062605285b750b7b38787b5b0737063 box5382_14_gram23_run16_eq (run_from_eq row5382Orientation.signs 8 41 0xb075706376535362506260526032b031b3703260b130321053b750b7b0757063506260526032b031b3703260b130213050b7b0755062605260323261b031b370b130613050b7b38787b5b075b073706350626052b37085b750b787b5b075b0737063 box5382_14_gram23_run24_eq (run_from_eq row5382Orientation.signs 8 33 0xb075706376535362506260526032b031b3703260b130321053b750b7b0757063506260526032b031b3703260b130213050b7b0755062605260323261b031b370b130613050b7b38787b5b075b07370635062 box5382_14_gram23_run32_eq (run_from_eq row5382Orientation.signs 8 25 0xb075706376535362506260526032b031b3703260b130321053b750b7b0757063506260526032b031b3703260b130213050b7b0755062605260323261b031b370b130 box5382_14_gram23_run40_eq (run_from_eq row5382Orientation.signs 8 17 0xb075706376535362506260526032b031b3703260b130321053b750b7b0757063506260526032b031b3703260b130213050b7 box5382_14_gram23_run48_eq (run_from_eq row5382Orientation.signs 8 9 0xb075706376535362506260526032b031b3703260b130321053b750b7b07570635062 box5382_14_gram23_run56_eq (run_from_eq row5382Orientation.signs 8 1 0xb075706376535362506260526032b031b370 box5382_14_gram23_run64_eq (box5382_14_gram23_run72_eq)))))))))

def box5382_14_gram23 : Tree 12 := .close 73 0xb075706376535362506260526032b031b3703260b130321053b750b7b0757063506260526032b031b3703260b130213050b7b0755062605260323261b031b370b130613050b7b38787b5b075b073706350626052b37085b750b787b5b075b07370635062605285b750b7b38787b5b0737063605285b750b7b38787b5b073b162b06285b7b38787b5b26585b78576b6758765
private theorem box5382_14_gram23_checked : box5382_14_gram23.checkToFrom row5382Orientation.signs (fun _ => false) box5382_14_gram19_right = true :=
  Tree.checkToFrom_close_eq box5382_14_gram23_run (by decide +kernel)

def box5382_14_gram19 : Tree 12 := .split 0 0x0 5 6 (48959272706541) box5382_14_gram20 box5382_14_gram23
private theorem box5382_14_gram19_checked : box5382_14_gram19.checkToFrom row5382Orientation.signs (fun _ => false) box5382_14_gram18_left = true :=
  Tree.checkToFrom_split_eq box5382_14_gram19_run box5382_14_gram19_left_eq box5382_14_gram19_right_eq box5382_14_gram20_checked box5382_14_gram23_checked

private def box5382_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_14_gram18_right.bind (run row5382Orientation.signs 8 0xa18771a6a896a196a8b587b581949184a6739853a15351929362816283529132213085ba85b7a3b753b795a7b3a7a8963296a3769376a8b587b5a6b576b597a5a8759184a17381629832713085b7b6a795a765a7b387a8b697a693a68576a3768276a6b5b675a673706397628762))).map Grid.toRows)
private def box5382_14_gram24_run0 : Option (Grid 12) := box5382_14_gram24_run0Rows.map Grid.ofRows
private theorem box5382_14_gram24_run0_eq : (box5382_14_gram18_right.bind (run row5382Orientation.signs 8 0xa18771a6a896a196a8b587b581949184a6739853a15351929362816283529132213085ba85b7a3b753b795a7b3a7a8963296a3769376a8b587b5a6b576b597a5a8759184a17381629832713085b7b6a795a765a7b387a8b697a693a68576a3768276a6b5b675a673706397628762)) = box5382_14_gram24_run0 := by decide +kernel

private def box5382_14_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_14_gram24_run0.bind (run row5382Orientation.signs 8 0xa18771a6a896a196a8b587b581949184a6739853a15351929362816283529132213085ba85b7a3b753b795a7b3a7a8963296a3769376a8b587b5a6b576b597a5a8759184a17381629832713085b7b6a795a765a7b387a8b697a693a68576))).map Grid.toRows)
private def box5382_14_gram24_run8 : Option (Grid 12) := box5382_14_gram24_run8Rows.map Grid.ofRows
private theorem box5382_14_gram24_run8_eq : (box5382_14_gram24_run0.bind (run row5382Orientation.signs 8 0xa18771a6a896a196a8b587b581949184a6739853a15351929362816283529132213085ba85b7a3b753b795a7b3a7a8963296a3769376a8b587b5a6b576b597a5a8759184a17381629832713085b7b6a795a765a7b387a8b697a693a68576)) = box5382_14_gram24_run8 := by decide +kernel

private def box5382_14_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_14_gram24_run8.bind (run row5382Orientation.signs 8 0xa18771a6a896a196a8b587b581949184a6739853a15351929362816283529132213085ba85b7a3b753b795a7b3a7a8963296a3769376a8b587b5a6b576b597a5a8759184a17381629832713085b7))).map Grid.toRows)
private def box5382_14_gram24_run16 : Option (Grid 12) := box5382_14_gram24_run16Rows.map Grid.ofRows
private theorem box5382_14_gram24_run16_eq : (box5382_14_gram24_run8.bind (run row5382Orientation.signs 8 0xa18771a6a896a196a8b587b581949184a6739853a15351929362816283529132213085ba85b7a3b753b795a7b3a7a8963296a3769376a8b587b5a6b576b597a5a8759184a17381629832713085b7)) = box5382_14_gram24_run16 := by decide +kernel

private def box5382_14_gram24_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_14_gram24_run16.bind (run row5382Orientation.signs 8 0xa18771a6a896a196a8b587b581949184a6739853a15351929362816283529132213085ba85b7a3b753b795a7b3a7a8963296a3769376a8b587b5a6b576b5))).map Grid.toRows)
private def box5382_14_gram24_run24 : Option (Grid 12) := box5382_14_gram24_run24Rows.map Grid.ofRows
private theorem box5382_14_gram24_run24_eq : (box5382_14_gram24_run16.bind (run row5382Orientation.signs 8 0xa18771a6a896a196a8b587b581949184a6739853a15351929362816283529132213085ba85b7a3b753b795a7b3a7a8963296a3769376a8b587b5a6b576b5)) = box5382_14_gram24_run24 := by decide +kernel

private def box5382_14_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_14_gram24_run24.bind (run row5382Orientation.signs 8 0xa18771a6a896a196a8b587b581949184a6739853a15351929362816283529132213085ba85b7a3b753b795a7b3a7))).map Grid.toRows)
private def box5382_14_gram24_run32 : Option (Grid 12) := box5382_14_gram24_run32Rows.map Grid.ofRows
private theorem box5382_14_gram24_run32_eq : (box5382_14_gram24_run24.bind (run row5382Orientation.signs 8 0xa18771a6a896a196a8b587b581949184a6739853a15351929362816283529132213085ba85b7a3b753b795a7b3a7)) = box5382_14_gram24_run32 := by decide +kernel

private def box5382_14_gram24_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_14_gram24_run32.bind (run row5382Orientation.signs 8 0xa18771a6a896a196a8b587b581949184a6739853a1535192936281628352))).map Grid.toRows)
private def box5382_14_gram24_run40 : Option (Grid 12) := box5382_14_gram24_run40Rows.map Grid.ofRows
private theorem box5382_14_gram24_run40_eq : (box5382_14_gram24_run32.bind (run row5382Orientation.signs 8 0xa18771a6a896a196a8b587b581949184a6739853a1535192936281628352)) = box5382_14_gram24_run40 := by decide +kernel

private def box5382_14_gram24_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_14_gram24_run40.bind (run row5382Orientation.signs 7 0xa18771a6a896a196a8b587b58194))).map Grid.toRows)
private def box5382_14_gram24_run48 : Option (Grid 12) := box5382_14_gram24_run48Rows.map Grid.ofRows
private theorem box5382_14_gram24_run48_eq : (box5382_14_gram24_run40.bind (run row5382Orientation.signs 7 0xa18771a6a896a196a8b587b58194)) = box5382_14_gram24_run48 := by decide +kernel

private theorem box5382_14_gram24_run : box5382_14_gram18_right.bind (run row5382Orientation.signs 55 0xa18771a6a896a196a8b587b581949184a6739853a15351929362816283529132213085ba85b7a3b753b795a7b3a7a8963296a3769376a8b587b5a6b576b597a5a8759184a17381629832713085b7b6a795a765a7b387a8b697a693a68576a3768276a6b5b675a673706397628762) = box5382_14_gram24_run48 :=
  run_from_eq row5382Orientation.signs 8 47 0xa18771a6a896a196a8b587b581949184a6739853a15351929362816283529132213085ba85b7a3b753b795a7b3a7a8963296a3769376a8b587b5a6b576b597a5a8759184a17381629832713085b7b6a795a765a7b387a8b697a693a68576a3768276a6b5b675a673706397628762 box5382_14_gram24_run0_eq (run_from_eq row5382Orientation.signs 8 39 0xa18771a6a896a196a8b587b581949184a6739853a15351929362816283529132213085ba85b7a3b753b795a7b3a7a8963296a3769376a8b587b5a6b576b597a5a8759184a17381629832713085b7b6a795a765a7b387a8b697a693a68576 box5382_14_gram24_run8_eq (run_from_eq row5382Orientation.signs 8 31 0xa18771a6a896a196a8b587b581949184a6739853a15351929362816283529132213085ba85b7a3b753b795a7b3a7a8963296a3769376a8b587b5a6b576b597a5a8759184a17381629832713085b7 box5382_14_gram24_run16_eq (run_from_eq row5382Orientation.signs 8 23 0xa18771a6a896a196a8b587b581949184a6739853a15351929362816283529132213085ba85b7a3b753b795a7b3a7a8963296a3769376a8b587b5a6b576b5 box5382_14_gram24_run24_eq (run_from_eq row5382Orientation.signs 8 15 0xa18771a6a896a196a8b587b581949184a6739853a15351929362816283529132213085ba85b7a3b753b795a7b3a7 box5382_14_gram24_run32_eq (run_from_eq row5382Orientation.signs 8 7 0xa18771a6a896a196a8b587b581949184a6739853a1535192936281628352 box5382_14_gram24_run40_eq (box5382_14_gram24_run48_eq))))))

def box5382_14_gram24 : Tree 12 := .close 55 0xa18771a6a896a196a8b587b581949184a6739853a15351929362816283529132213085ba85b7a3b753b795a7b3a7a8963296a3769376a8b587b5a6b576b597a5a8759184a17381629832713085b7b6a795a765a7b387a8b697a693a68576a3768276a6b5b675a673706397628762
private theorem box5382_14_gram24_checked : box5382_14_gram24.checkToFrom row5382Orientation.signs (fun _ => false) box5382_14_gram18_right = true :=
  Tree.checkToFrom_close_eq box5382_14_gram24_run (by decide +kernel)

def box5382_14_gram18 : Tree 12 := .split 1 0x76b5 6 7 (131153079705272) box5382_14_gram19 box5382_14_gram24
private theorem box5382_14_gram18_checked : box5382_14_gram18.checkToFrom row5382Orientation.signs (fun _ => false) box5382_14_gram17_left = true :=
  Tree.checkToFrom_split_eq box5382_14_gram18_run box5382_14_gram18_left_eq box5382_14_gram18_right_eq box5382_14_gram19_checked box5382_14_gram24_checked

private def box5382_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_14_gram17_right.bind (run row5382Orientation.signs 8 0xb310b3a7b387a37687b5a6b576b5b075b165a673b07370636053b162b0625130a3b753b7b6a765a7b3a7b3878576a37687b5a6b576b5b675b265856251625062))).map Grid.toRows)
private def box5382_14_gram25_run0 : Option (Grid 12) := box5382_14_gram25_run0Rows.map Grid.ofRows
private theorem box5382_14_gram25_run0_eq : (box5382_14_gram17_right.bind (run row5382Orientation.signs 8 0xb310b3a7b387a37687b5a6b576b5b075b165a673b07370636053b162b0625130a3b753b7b6a765a7b3a7b3878576a37687b5a6b576b5b675b265856251625062)) = box5382_14_gram25_run0 := by decide +kernel

private def box5382_14_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_14_gram25_run0.bind (run row5382Orientation.signs 8 0xb310b3a7b387a37687b5a6b576b5b075b165a673b07370636053b162b0625130a3b753b7b6a765a7b3a7b3878576a376))).map Grid.toRows)
private def box5382_14_gram25_run8 : Option (Grid 12) := box5382_14_gram25_run8Rows.map Grid.ofRows
private theorem box5382_14_gram25_run8_eq : (box5382_14_gram25_run0.bind (run row5382Orientation.signs 8 0xb310b3a7b387a37687b5a6b576b5b075b165a673b07370636053b162b0625130a3b753b7b6a765a7b3a7b3878576a376)) = box5382_14_gram25_run8 := by decide +kernel

private def box5382_14_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_14_gram25_run8.bind (run row5382Orientation.signs 8 0xb310b3a7b387a37687b5a6b576b5b075b165a673b07370636053b162b0625130))).map Grid.toRows)
private def box5382_14_gram25_run16 : Option (Grid 12) := box5382_14_gram25_run16Rows.map Grid.ofRows
private theorem box5382_14_gram25_run16_eq : (box5382_14_gram25_run8.bind (run row5382Orientation.signs 8 0xb310b3a7b387a37687b5a6b576b5b075b165a673b07370636053b162b0625130)) = box5382_14_gram25_run16 := by decide +kernel

private def box5382_14_gram25_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_14_gram25_run16.bind (run row5382Orientation.signs 8 0xb310b3a7b387a37687b5a6b576b5b075))).map Grid.toRows)
private def box5382_14_gram25_run24 : Option (Grid 12) := box5382_14_gram25_run24Rows.map Grid.ofRows
private theorem box5382_14_gram25_run24_eq : (box5382_14_gram25_run16.bind (run row5382Orientation.signs 8 0xb310b3a7b387a37687b5a6b576b5b075)) = box5382_14_gram25_run24 := by decide +kernel

private theorem box5382_14_gram25_run : box5382_14_gram17_right.bind (run row5382Orientation.signs 32 0xb310b3a7b387a37687b5a6b576b5b075b165a673b07370636053b162b0625130a3b753b7b6a765a7b3a7b3878576a37687b5a6b576b5b675b265856251625062) = box5382_14_gram25_run24 :=
  run_from_eq row5382Orientation.signs 8 24 0xb310b3a7b387a37687b5a6b576b5b075b165a673b07370636053b162b0625130a3b753b7b6a765a7b3a7b3878576a37687b5a6b576b5b675b265856251625062 box5382_14_gram25_run0_eq (run_from_eq row5382Orientation.signs 8 16 0xb310b3a7b387a37687b5a6b576b5b075b165a673b07370636053b162b0625130a3b753b7b6a765a7b3a7b3878576a376 box5382_14_gram25_run8_eq (run_from_eq row5382Orientation.signs 8 8 0xb310b3a7b387a37687b5a6b576b5b075b165a673b07370636053b162b0625130 box5382_14_gram25_run16_eq (box5382_14_gram25_run24_eq)))

def box5382_14_gram25 : Tree 12 := .close 32 0xb310b3a7b387a37687b5a6b576b5b075b165a673b07370636053b162b0625130a3b753b7b6a765a7b3a7b3878576a37687b5a6b576b5b675b265856251625062
private theorem box5382_14_gram25_checked : box5382_14_gram25.checkToFrom row5382Orientation.signs (fun _ => false) box5382_14_gram17_right = true :=
  Tree.checkToFrom_close_eq box5382_14_gram25_run (by decide +kernel)

def box5382_14_gram17 : Tree 12 := .split 10 0xb6a765a7b183a67385b7a3b7b387827670638762 5 6 (69140183154373) box5382_14_gram18 box5382_14_gram25
private theorem box5382_14_gram17_checked : box5382_14_gram17.checkToFrom row5382Orientation.signs (fun _ => false) box5382_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box5382_14_gram17_run box5382_14_gram17_left_eq box5382_14_gram17_right_eq box5382_14_gram18_checked box5382_14_gram25_checked

def box5382_14_gram1 : Tree 12 := .split 20 0x603232102130321032612130321032612130321032612130321032612130321076b5326121303210 6 7 (103075813488271) box5382_14_gram2 box5382_14_gram17
private theorem box5382_14_gram1_checked : box5382_14_gram1.checkToFrom row5382Orientation.signs (fun _ => false) box5382_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box5382_14_gram1_run box5382_14_gram1_left_eq box5382_14_gram1_right_eq box5382_14_gram2_checked box5382_14_gram17_checked

private def box5382_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_14_gram0_right.bind (run row5382Orientation.signs 8 0x315051305310519651625062605260323210))).map Grid.toRows)
private def box5382_14_gram26_run0 : Option (Grid 12) := box5382_14_gram26_run0Rows.map Grid.ofRows
private theorem box5382_14_gram26_run0_eq : (box5382_14_gram0_right.bind (run row5382Orientation.signs 8 0x315051305310519651625062605260323210)) = box5382_14_gram26_run0 := by decide +kernel

private def box5382_14_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_14_gram26_run0.bind (run row5382Orientation.signs 1 0x3150))).map Grid.toRows)
private def box5382_14_gram26_run8 : Option (Grid 12) := box5382_14_gram26_run8Rows.map Grid.ofRows
private theorem box5382_14_gram26_run8_eq : (box5382_14_gram26_run0.bind (run row5382Orientation.signs 1 0x3150)) = box5382_14_gram26_run8 := by decide +kernel

private theorem box5382_14_gram26_run : box5382_14_gram0_right.bind (run row5382Orientation.signs 9 0x315051305310519651625062605260323210) = box5382_14_gram26_run8 :=
  run_from_eq row5382Orientation.signs 8 1 0x315051305310519651625062605260323210 box5382_14_gram26_run0_eq (box5382_14_gram26_run8_eq)

def box5382_14_gram26 : Tree 12 := .close 9 0x315051305310519651625062605260323210
private theorem box5382_14_gram26_checked : box5382_14_gram26.checkToFrom row5382Orientation.signs (fun _ => false) box5382_14_gram0_right = true :=
  Tree.checkToFrom_close_eq box5382_14_gram26_run (by decide +kernel)

def box5382_14_gram0 : Tree 12 := .split 12 0x326121303210a29532612130321051636572326121305120 5 6 (113467332707242) box5382_14_gram1 box5382_14_gram26
private theorem box5382_14_gram0_checked : box5382_14_gram0.checkToFrom row5382Orientation.signs (fun _ => false) box5382_14_start = true :=
  Tree.checkToFrom_split_eq box5382_14_gram0_run box5382_14_gram0_left_eq box5382_14_gram0_right_eq box5382_14_gram1_checked box5382_14_gram26_checked

def box5382_14 : CoherenceTree 12 := .box box5382_14_gram0

theorem box5382_14_checked : box5382_14.withAngles row5382Pattern row5382Orientation.signs row5382Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5382Pattern) (s := row5382Orientation.signs) (cuts := row5382Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box5382_14_gram0)
    box5382_14_start_eq box5382_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
