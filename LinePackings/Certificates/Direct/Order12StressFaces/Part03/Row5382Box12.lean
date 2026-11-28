module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5382Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5382Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5382 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5382_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5382Pattern row5382Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box5382_12_start : Option (Grid 12) := box5382_12_startRows.map Grid.ofRows
private theorem box5382_12_start_eq : (some (angleStart row5382Pattern row5382Cuts (208221114021707, 208590549928640))) = box5382_12_start := by decide +kernel

private def box5382_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_12_start.bind (run row5382Orientation.signs 8 0x326121303210a2953261213032105163326121303210))).map Grid.toRows)
private def box5382_12_gram0_run0 : Option (Grid 12) := box5382_12_gram0_run0Rows.map Grid.ofRows
private theorem box5382_12_gram0_run0_eq : (box5382_12_start.bind (run row5382Orientation.signs 8 0x326121303210a2953261213032105163326121303210)) = box5382_12_gram0_run0 := by decide +kernel

private def box5382_12_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_12_gram0_run0.bind (run row5382Orientation.signs 3 0x326121303210))).map Grid.toRows)
private def box5382_12_gram0_run8 : Option (Grid 12) := box5382_12_gram0_run8Rows.map Grid.ofRows
private theorem box5382_12_gram0_run8_eq : (box5382_12_gram0_run0.bind (run row5382Orientation.signs 3 0x326121303210)) = box5382_12_gram0_run8 := by decide +kernel

private theorem box5382_12_gram0_run : box5382_12_start.bind (run row5382Orientation.signs 11 0x326121303210a2953261213032105163326121303210) = box5382_12_gram0_run8 :=
  run_from_eq row5382Orientation.signs 8 3 0x326121303210a2953261213032105163326121303210 box5382_12_gram0_run0_eq (box5382_12_gram0_run8_eq)

private def box5382_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_12_gram0_run8 0 0 5 6 (113718984572452) false).map Grid.toRows)
private def box5382_12_gram0_left : Option (Grid 12) := box5382_12_gram0_leftRows.map Grid.ofRows
private theorem box5382_12_gram0_left_eq : splitChild? row5382Orientation.signs box5382_12_gram0_run8 0 0 5 6 (113718984572452) false = box5382_12_gram0_left := by decide +kernel

private def box5382_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_12_gram0_run8 0 0 5 6 (113718984572452) true).map Grid.toRows)
private def box5382_12_gram0_right : Option (Grid 12) := box5382_12_gram0_rightRows.map Grid.ofRows
private theorem box5382_12_gram0_right_eq : splitChild? row5382Orientation.signs box5382_12_gram0_run8 0 0 5 6 (113718984572452) true = box5382_12_gram0_right := by decide +kernel

private def box5382_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_12_gram0_left.bind (run row5382Orientation.signs 8 0x9362603232102130321032612130321032612130321032612130321032612130321076b5326121303210))).map Grid.toRows)
private def box5382_12_gram1_run0 : Option (Grid 12) := box5382_12_gram1_run0Rows.map Grid.ofRows
private theorem box5382_12_gram1_run0_eq : (box5382_12_gram0_left.bind (run row5382Orientation.signs 8 0x9362603232102130321032612130321032612130321032612130321032612130321076b5326121303210)) = box5382_12_gram1_run0 := by decide +kernel

private def box5382_12_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_12_gram1_run0.bind (run row5382Orientation.signs 8 0x9362603232102130321032612130321032612130321032612130))).map Grid.toRows)
private def box5382_12_gram1_run8 : Option (Grid 12) := box5382_12_gram1_run8Rows.map Grid.ofRows
private theorem box5382_12_gram1_run8_eq : (box5382_12_gram1_run0.bind (run row5382Orientation.signs 8 0x9362603232102130321032612130321032612130321032612130)) = box5382_12_gram1_run8 := by decide +kernel

private def box5382_12_gram1_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_12_gram1_run8.bind (run row5382Orientation.signs 5 0x93626032321021303210))).map Grid.toRows)
private def box5382_12_gram1_run16 : Option (Grid 12) := box5382_12_gram1_run16Rows.map Grid.ofRows
private theorem box5382_12_gram1_run16_eq : (box5382_12_gram1_run8.bind (run row5382Orientation.signs 5 0x93626032321021303210)) = box5382_12_gram1_run16 := by decide +kernel

private theorem box5382_12_gram1_run : box5382_12_gram0_left.bind (run row5382Orientation.signs 21 0x9362603232102130321032612130321032612130321032612130321032612130321076b5326121303210) = box5382_12_gram1_run16 :=
  run_from_eq row5382Orientation.signs 8 13 0x9362603232102130321032612130321032612130321032612130321032612130321076b5326121303210 box5382_12_gram1_run0_eq (run_from_eq row5382Orientation.signs 8 5 0x9362603232102130321032612130321032612130321032612130 box5382_12_gram1_run8_eq (box5382_12_gram1_run16_eq))

private def box5382_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_12_gram1_run16 0 0 6 7 (103779568070396) false).map Grid.toRows)
private def box5382_12_gram1_left : Option (Grid 12) := box5382_12_gram1_leftRows.map Grid.ofRows
private theorem box5382_12_gram1_left_eq : splitChild? row5382Orientation.signs box5382_12_gram1_run16 0 0 6 7 (103779568070396) false = box5382_12_gram1_left := by decide +kernel

private def box5382_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_12_gram1_run16 0 0 6 7 (103779568070396) true).map Grid.toRows)
private def box5382_12_gram1_right : Option (Grid 12) := box5382_12_gram1_rightRows.map Grid.ofRows
private theorem box5382_12_gram1_right_eq : splitChild? row5382Orientation.signs box5382_12_gram1_run16 0 0 6 7 (103779568070396) true = box5382_12_gram1_right := by decide +kernel

private theorem box5382_12_gram2_run : box5382_12_gram1_left.bind (run row5382Orientation.signs 0 0x0) = box5382_12_gram1_left :=
  run_from_zero row5382Orientation.signs 0 box5382_12_gram1_left

private def box5382_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_12_gram1_left 0 0 5 6 (70153573028455) false).map Grid.toRows)
private def box5382_12_gram2_left : Option (Grid 12) := box5382_12_gram2_leftRows.map Grid.ofRows
private theorem box5382_12_gram2_left_eq : splitChild? row5382Orientation.signs box5382_12_gram1_left 0 0 5 6 (70153573028455) false = box5382_12_gram2_left := by decide +kernel

private def box5382_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_12_gram1_left 0 0 5 6 (70153573028455) true).map Grid.toRows)
private def box5382_12_gram2_right : Option (Grid 12) := box5382_12_gram2_rightRows.map Grid.ofRows
private theorem box5382_12_gram2_right_eq : splitChild? row5382Orientation.signs box5382_12_gram1_left 0 0 5 6 (70153573028455) true = box5382_12_gram2_right := by decide +kernel

private theorem box5382_12_gram3_run : box5382_12_gram2_left.bind (run row5382Orientation.signs 0 0x0) = box5382_12_gram2_left :=
  run_from_zero row5382Orientation.signs 0 box5382_12_gram2_left

private def box5382_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_12_gram2_left 0 0 6 7 (67216092788082) false).map Grid.toRows)
private def box5382_12_gram3_left : Option (Grid 12) := box5382_12_gram3_leftRows.map Grid.ofRows
private theorem box5382_12_gram3_left_eq : splitChild? row5382Orientation.signs box5382_12_gram2_left 0 0 6 7 (67216092788082) false = box5382_12_gram3_left := by decide +kernel

private def box5382_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_12_gram2_left 0 0 6 7 (67216092788082) true).map Grid.toRows)
private def box5382_12_gram3_right : Option (Grid 12) := box5382_12_gram3_rightRows.map Grid.ofRows
private theorem box5382_12_gram3_right_eq : splitChild? row5382Orientation.signs box5382_12_gram2_left 0 0 6 7 (67216092788082) true = box5382_12_gram3_right := by decide +kernel

private def box5382_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_12_gram3_left.bind (run row5382Orientation.signs 4 0x6320321020636072))).map Grid.toRows)
private def box5382_12_gram4_run0 : Option (Grid 12) := box5382_12_gram4_run0Rows.map Grid.ofRows
private theorem box5382_12_gram4_run0_eq : (box5382_12_gram3_left.bind (run row5382Orientation.signs 4 0x6320321020636072)) = box5382_12_gram4_run0 := by decide +kernel

private theorem box5382_12_gram4_run : box5382_12_gram3_left.bind (run row5382Orientation.signs 4 0x6320321020636072) = box5382_12_gram4_run0 :=
  box5382_12_gram4_run0_eq

def box5382_12_gram4 : Tree 12 := .close 4 0x6320321020636072
private theorem box5382_12_gram4_checked : box5382_12_gram4.checkToFrom row5382Orientation.signs (fun _ => false) box5382_12_gram3_left = true :=
  Tree.checkToFrom_close_eq box5382_12_gram4_run (by decide +kernel)

private def box5382_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_12_gram3_right.bind (run row5382Orientation.signs 1 0x6072))).map Grid.toRows)
private def box5382_12_gram5_run0 : Option (Grid 12) := box5382_12_gram5_run0Rows.map Grid.ofRows
private theorem box5382_12_gram5_run0_eq : (box5382_12_gram3_right.bind (run row5382Orientation.signs 1 0x6072)) = box5382_12_gram5_run0 := by decide +kernel

private theorem box5382_12_gram5_run : box5382_12_gram3_right.bind (run row5382Orientation.signs 1 0x6072) = box5382_12_gram5_run0 :=
  box5382_12_gram5_run0_eq

private def box5382_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_12_gram5_run0 0 0 5 6 (48370867256456) false).map Grid.toRows)
private def box5382_12_gram5_left : Option (Grid 12) := box5382_12_gram5_leftRows.map Grid.ofRows
private theorem box5382_12_gram5_left_eq : splitChild? row5382Orientation.signs box5382_12_gram5_run0 0 0 5 6 (48370867256456) false = box5382_12_gram5_left := by decide +kernel

private def box5382_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_12_gram5_run0 0 0 5 6 (48370867256456) true).map Grid.toRows)
private def box5382_12_gram5_right : Option (Grid 12) := box5382_12_gram5_rightRows.map Grid.ofRows
private theorem box5382_12_gram5_right_eq : splitChild? row5382Orientation.signs box5382_12_gram5_run0 0 0 5 6 (48370867256456) true = box5382_12_gram5_right := by decide +kernel

private def box5382_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_12_gram5_left.bind (run row5382Orientation.signs 8 0x3296937697a592a595a2a2b9b2a99586b9a285b7b975876585b78796b986958687659832321085b78796983221303296b976937697a295a2a2b5b265826597a6b675a675))).map Grid.toRows)
private def box5382_12_gram6_run0 : Option (Grid 12) := box5382_12_gram6_run0Rows.map Grid.ofRows
private theorem box5382_12_gram6_run0_eq : (box5382_12_gram5_left.bind (run row5382Orientation.signs 8 0x3296937697a592a595a2a2b9b2a99586b9a285b7b975876585b78796b986958687659832321085b78796983221303296b976937697a295a2a2b5b265826597a6b675a675)) = box5382_12_gram6_run0 := by decide +kernel

private def box5382_12_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_12_gram6_run0.bind (run row5382Orientation.signs 8 0x3296937697a592a595a2a2b9b2a99586b9a285b7b975876585b78796b986958687659832321085b78796983221303296b9769376))).map Grid.toRows)
private def box5382_12_gram6_run8 : Option (Grid 12) := box5382_12_gram6_run8Rows.map Grid.ofRows
private theorem box5382_12_gram6_run8_eq : (box5382_12_gram6_run0.bind (run row5382Orientation.signs 8 0x3296937697a592a595a2a2b9b2a99586b9a285b7b975876585b78796b986958687659832321085b78796983221303296b9769376)) = box5382_12_gram6_run8 := by decide +kernel

private def box5382_12_gram6_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_12_gram6_run8.bind (run row5382Orientation.signs 8 0x3296937697a592a595a2a2b9b2a99586b9a285b7b975876585b78796b986958687659832))).map Grid.toRows)
private def box5382_12_gram6_run16 : Option (Grid 12) := box5382_12_gram6_run16Rows.map Grid.ofRows
private theorem box5382_12_gram6_run16_eq : (box5382_12_gram6_run8.bind (run row5382Orientation.signs 8 0x3296937697a592a595a2a2b9b2a99586b9a285b7b975876585b78796b986958687659832)) = box5382_12_gram6_run16 := by decide +kernel

private def box5382_12_gram6_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_12_gram6_run16.bind (run row5382Orientation.signs 8 0x3296937697a592a595a2a2b9b2a99586b9a285b7))).map Grid.toRows)
private def box5382_12_gram6_run24 : Option (Grid 12) := box5382_12_gram6_run24Rows.map Grid.ofRows
private theorem box5382_12_gram6_run24_eq : (box5382_12_gram6_run16.bind (run row5382Orientation.signs 8 0x3296937697a592a595a2a2b9b2a99586b9a285b7)) = box5382_12_gram6_run24 := by decide +kernel

private def box5382_12_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_12_gram6_run24.bind (run row5382Orientation.signs 2 0x32969376))).map Grid.toRows)
private def box5382_12_gram6_run32 : Option (Grid 12) := box5382_12_gram6_run32Rows.map Grid.ofRows
private theorem box5382_12_gram6_run32_eq : (box5382_12_gram6_run24.bind (run row5382Orientation.signs 2 0x32969376)) = box5382_12_gram6_run32 := by decide +kernel

private theorem box5382_12_gram6_run : box5382_12_gram5_left.bind (run row5382Orientation.signs 34 0x3296937697a592a595a2a2b9b2a99586b9a285b7b975876585b78796b986958687659832321085b78796983221303296b976937697a295a2a2b5b265826597a6b675a675) = box5382_12_gram6_run32 :=
  run_from_eq row5382Orientation.signs 8 26 0x3296937697a592a595a2a2b9b2a99586b9a285b7b975876585b78796b986958687659832321085b78796983221303296b976937697a295a2a2b5b265826597a6b675a675 box5382_12_gram6_run0_eq (run_from_eq row5382Orientation.signs 8 18 0x3296937697a592a595a2a2b9b2a99586b9a285b7b975876585b78796b986958687659832321085b78796983221303296b9769376 box5382_12_gram6_run8_eq (run_from_eq row5382Orientation.signs 8 10 0x3296937697a592a595a2a2b9b2a99586b9a285b7b975876585b78796b986958687659832 box5382_12_gram6_run16_eq (run_from_eq row5382Orientation.signs 8 2 0x3296937697a592a595a2a2b9b2a99586b9a285b7 box5382_12_gram6_run24_eq (box5382_12_gram6_run32_eq))))

def box5382_12_gram6 : Tree 12 := .close 34 0x3296937697a592a595a2a2b9b2a99586b9a285b7b975876585b78796b986958687659832321085b78796983221303296b976937697a295a2a2b5b265826597a6b675a675
private theorem box5382_12_gram6_checked : box5382_12_gram6.checkToFrom row5382Orientation.signs (fun _ => false) box5382_12_gram5_left = true :=
  Tree.checkToFrom_close_eq box5382_12_gram6_run (by decide +kernel)

private theorem box5382_12_gram7_run : box5382_12_gram5_right.bind (run row5382Orientation.signs 0 0x0) = box5382_12_gram5_right :=
  run_from_zero row5382Orientation.signs 0 box5382_12_gram5_right

private def box5382_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_12_gram5_right 0 0 6 7 (85497830429239) false).map Grid.toRows)
private def box5382_12_gram7_left : Option (Grid 12) := box5382_12_gram7_leftRows.map Grid.ofRows
private theorem box5382_12_gram7_left_eq : splitChild? row5382Orientation.signs box5382_12_gram5_right 0 0 6 7 (85497830429239) false = box5382_12_gram7_left := by decide +kernel

private def box5382_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_12_gram5_right 0 0 6 7 (85497830429239) true).map Grid.toRows)
private def box5382_12_gram7_right : Option (Grid 12) := box5382_12_gram7_rightRows.map Grid.ofRows
private theorem box5382_12_gram7_right_eq : splitChild? row5382Orientation.signs box5382_12_gram5_right 0 0 6 7 (85497830429239) true = box5382_12_gram7_right := by decide +kernel

private def box5382_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_12_gram7_left.bind (run row5382Orientation.signs 6 0x326565735362326053766072))).map Grid.toRows)
private def box5382_12_gram8_run0 : Option (Grid 12) := box5382_12_gram8_run0Rows.map Grid.ofRows
private theorem box5382_12_gram8_run0_eq : (box5382_12_gram7_left.bind (run row5382Orientation.signs 6 0x326565735362326053766072)) = box5382_12_gram8_run0 := by decide +kernel

private theorem box5382_12_gram8_run : box5382_12_gram7_left.bind (run row5382Orientation.signs 6 0x326565735362326053766072) = box5382_12_gram8_run0 :=
  box5382_12_gram8_run0_eq

def box5382_12_gram8 : Tree 12 := .close 6 0x326565735362326053766072
private theorem box5382_12_gram8_checked : box5382_12_gram8.checkToFrom row5382Orientation.signs (fun _ => false) box5382_12_gram7_left = true :=
  Tree.checkToFrom_close_eq box5382_12_gram8_run (by decide +kernel)

private def box5382_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_12_gram7_right.bind (run row5382Orientation.signs 8 0x32656573536232606072537672657063))).map Grid.toRows)
private def box5382_12_gram9_run0 : Option (Grid 12) := box5382_12_gram9_run0Rows.map Grid.ofRows
private theorem box5382_12_gram9_run0_eq : (box5382_12_gram7_right.bind (run row5382Orientation.signs 8 0x32656573536232606072537672657063)) = box5382_12_gram9_run0 := by decide +kernel

private theorem box5382_12_gram9_run : box5382_12_gram7_right.bind (run row5382Orientation.signs 8 0x32656573536232606072537672657063) = box5382_12_gram9_run0 :=
  box5382_12_gram9_run0_eq

def box5382_12_gram9 : Tree 12 := .close 8 0x32656573536232606072537672657063
private theorem box5382_12_gram9_checked : box5382_12_gram9.checkToFrom row5382Orientation.signs (fun _ => false) box5382_12_gram7_right = true :=
  Tree.checkToFrom_close_eq box5382_12_gram9_run (by decide +kernel)

def box5382_12_gram7 : Tree 12 := .split 0 0x0 6 7 (85497830429239) box5382_12_gram8 box5382_12_gram9
private theorem box5382_12_gram7_checked : box5382_12_gram7.checkToFrom row5382Orientation.signs (fun _ => false) box5382_12_gram5_right = true :=
  Tree.checkToFrom_split_eq box5382_12_gram7_run box5382_12_gram7_left_eq box5382_12_gram7_right_eq box5382_12_gram8_checked box5382_12_gram9_checked

def box5382_12_gram5 : Tree 12 := .split 1 0x6072 5 6 (48370867256456) box5382_12_gram6 box5382_12_gram7
private theorem box5382_12_gram5_checked : box5382_12_gram5.checkToFrom row5382Orientation.signs (fun _ => false) box5382_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box5382_12_gram5_run box5382_12_gram5_left_eq box5382_12_gram5_right_eq box5382_12_gram6_checked box5382_12_gram7_checked

def box5382_12_gram3 : Tree 12 := .split 0 0x0 6 7 (67216092788082) box5382_12_gram4 box5382_12_gram5
private theorem box5382_12_gram3_checked : box5382_12_gram3.checkToFrom row5382Orientation.signs (fun _ => false) box5382_12_gram2_left = true :=
  Tree.checkToFrom_split_eq box5382_12_gram3_run box5382_12_gram3_left_eq box5382_12_gram3_right_eq box5382_12_gram4_checked box5382_12_gram5_checked

private def box5382_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_12_gram2_right.bind (run row5382Orientation.signs 2 0xb1525162))).map Grid.toRows)
private def box5382_12_gram10_run0 : Option (Grid 12) := box5382_12_gram10_run0Rows.map Grid.ofRows
private theorem box5382_12_gram10_run0_eq : (box5382_12_gram2_right.bind (run row5382Orientation.signs 2 0xb1525162)) = box5382_12_gram10_run0 := by decide +kernel

private theorem box5382_12_gram10_run : box5382_12_gram2_right.bind (run row5382Orientation.signs 2 0xb1525162) = box5382_12_gram10_run0 :=
  box5382_12_gram10_run0_eq

private def box5382_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_12_gram10_run0 0 0 6 7 (67216092788082) false).map Grid.toRows)
private def box5382_12_gram10_left : Option (Grid 12) := box5382_12_gram10_leftRows.map Grid.ofRows
private theorem box5382_12_gram10_left_eq : splitChild? row5382Orientation.signs box5382_12_gram10_run0 0 0 6 7 (67216092788082) false = box5382_12_gram10_left := by decide +kernel

private def box5382_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_12_gram10_run0 0 0 6 7 (67216092788082) true).map Grid.toRows)
private def box5382_12_gram10_right : Option (Grid 12) := box5382_12_gram10_rightRows.map Grid.ofRows
private theorem box5382_12_gram10_right_eq : splitChild? row5382Orientation.signs box5382_12_gram10_run0 0 0 6 7 (67216092788082) true = box5382_12_gram10_right := by decide +kernel

private def box5382_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_12_gram10_left.bind (run row5382Orientation.signs 4 0x6320321020636072))).map Grid.toRows)
private def box5382_12_gram11_run0 : Option (Grid 12) := box5382_12_gram11_run0Rows.map Grid.ofRows
private theorem box5382_12_gram11_run0_eq : (box5382_12_gram10_left.bind (run row5382Orientation.signs 4 0x6320321020636072)) = box5382_12_gram11_run0 := by decide +kernel

private theorem box5382_12_gram11_run : box5382_12_gram10_left.bind (run row5382Orientation.signs 4 0x6320321020636072) = box5382_12_gram11_run0 :=
  box5382_12_gram11_run0_eq

def box5382_12_gram11 : Tree 12 := .close 4 0x6320321020636072
private theorem box5382_12_gram11_checked : box5382_12_gram11.checkToFrom row5382Orientation.signs (fun _ => false) box5382_12_gram10_left = true :=
  Tree.checkToFrom_close_eq box5382_12_gram11_run (by decide +kernel)

private def box5382_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_12_gram10_right.bind (run row5382Orientation.signs 8 0xb062b2a5a2959561b265b0735062b387b6756072))).map Grid.toRows)
private def box5382_12_gram12_run0 : Option (Grid 12) := box5382_12_gram12_run0Rows.map Grid.ofRows
private theorem box5382_12_gram12_run0_eq : (box5382_12_gram10_right.bind (run row5382Orientation.signs 8 0xb062b2a5a2959561b265b0735062b387b6756072)) = box5382_12_gram12_run0 := by decide +kernel

private def box5382_12_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_12_gram12_run0.bind (run row5382Orientation.signs 2 0xb062b2a5))).map Grid.toRows)
private def box5382_12_gram12_run8 : Option (Grid 12) := box5382_12_gram12_run8Rows.map Grid.ofRows
private theorem box5382_12_gram12_run8_eq : (box5382_12_gram12_run0.bind (run row5382Orientation.signs 2 0xb062b2a5)) = box5382_12_gram12_run8 := by decide +kernel

private theorem box5382_12_gram12_run : box5382_12_gram10_right.bind (run row5382Orientation.signs 10 0xb062b2a5a2959561b265b0735062b387b6756072) = box5382_12_gram12_run8 :=
  run_from_eq row5382Orientation.signs 8 2 0xb062b2a5a2959561b265b0735062b387b6756072 box5382_12_gram12_run0_eq (box5382_12_gram12_run8_eq)

private def box5382_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_12_gram12_run8 0 0 5 6 (91936278800453) false).map Grid.toRows)
private def box5382_12_gram12_left : Option (Grid 12) := box5382_12_gram12_leftRows.map Grid.ofRows
private theorem box5382_12_gram12_left_eq : splitChild? row5382Orientation.signs box5382_12_gram12_run8 0 0 5 6 (91936278800453) false = box5382_12_gram12_left := by decide +kernel

private def box5382_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_12_gram12_run8 0 0 5 6 (91936278800453) true).map Grid.toRows)
private def box5382_12_gram12_right : Option (Grid 12) := box5382_12_gram12_rightRows.map Grid.ofRows
private theorem box5382_12_gram12_right_eq : splitChild? row5382Orientation.signs box5382_12_gram12_run8 0 0 5 6 (91936278800453) true = box5382_12_gram12_right := by decide +kernel

private def box5382_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_12_gram12_left.bind (run row5382Orientation.signs 8 0x50a7a0b5a075a052b031b130b38787b3b162b370a0b5b675b075b065))).map Grid.toRows)
private def box5382_12_gram13_run0 : Option (Grid 12) := box5382_12_gram13_run0Rows.map Grid.ofRows
private theorem box5382_12_gram13_run0_eq : (box5382_12_gram12_left.bind (run row5382Orientation.signs 8 0x50a7a0b5a075a052b031b130b38787b3b162b370a0b5b675b075b065)) = box5382_12_gram13_run0 := by decide +kernel

private def box5382_12_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_12_gram13_run0.bind (run row5382Orientation.signs 6 0x50a7a0b5a075a052b031b130))).map Grid.toRows)
private def box5382_12_gram13_run8 : Option (Grid 12) := box5382_12_gram13_run8Rows.map Grid.ofRows
private theorem box5382_12_gram13_run8_eq : (box5382_12_gram13_run0.bind (run row5382Orientation.signs 6 0x50a7a0b5a075a052b031b130)) = box5382_12_gram13_run8 := by decide +kernel

private theorem box5382_12_gram13_run : box5382_12_gram12_left.bind (run row5382Orientation.signs 14 0x50a7a0b5a075a052b031b130b38787b3b162b370a0b5b675b075b065) = box5382_12_gram13_run8 :=
  run_from_eq row5382Orientation.signs 8 6 0x50a7a0b5a075a052b031b130b38787b3b162b370a0b5b675b075b065 box5382_12_gram13_run0_eq (box5382_12_gram13_run8_eq)

def box5382_12_gram13 : Tree 12 := .close 14 0x50a7a0b5a075a052b031b130b38787b3b162b370a0b5b675b075b065
private theorem box5382_12_gram13_checked : box5382_12_gram13.checkToFrom row5382Orientation.signs (fun _ => false) box5382_12_gram12_left = true :=
  Tree.checkToFrom_close_eq box5382_12_gram13_run (by decide +kernel)

private def box5382_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_12_gram12_right.bind (run row5382Orientation.signs 6 0xb031b370b130b120b0755062))).map Grid.toRows)
private def box5382_12_gram14_run0 : Option (Grid 12) := box5382_12_gram14_run0Rows.map Grid.ofRows
private theorem box5382_12_gram14_run0_eq : (box5382_12_gram12_right.bind (run row5382Orientation.signs 6 0xb031b370b130b120b0755062)) = box5382_12_gram14_run0 := by decide +kernel

private theorem box5382_12_gram14_run : box5382_12_gram12_right.bind (run row5382Orientation.signs 6 0xb031b370b130b120b0755062) = box5382_12_gram14_run0 :=
  box5382_12_gram14_run0_eq

def box5382_12_gram14 : Tree 12 := .close 6 0xb031b370b130b120b0755062
private theorem box5382_12_gram14_checked : box5382_12_gram14.checkToFrom row5382Orientation.signs (fun _ => false) box5382_12_gram12_right = true :=
  Tree.checkToFrom_close_eq box5382_12_gram14_run (by decide +kernel)

def box5382_12_gram12 : Tree 12 := .split 10 0xb062b2a5a2959561b265b0735062b387b6756072 5 6 (91936278800453) box5382_12_gram13 box5382_12_gram14
private theorem box5382_12_gram12_checked : box5382_12_gram12.checkToFrom row5382Orientation.signs (fun _ => false) box5382_12_gram10_right = true :=
  Tree.checkToFrom_split_eq box5382_12_gram12_run box5382_12_gram12_left_eq box5382_12_gram12_right_eq box5382_12_gram13_checked box5382_12_gram14_checked

def box5382_12_gram10 : Tree 12 := .split 2 0xb1525162 6 7 (67216092788082) box5382_12_gram11 box5382_12_gram12
private theorem box5382_12_gram10_checked : box5382_12_gram10.checkToFrom row5382Orientation.signs (fun _ => false) box5382_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box5382_12_gram10_run box5382_12_gram10_left_eq box5382_12_gram10_right_eq box5382_12_gram11_checked box5382_12_gram12_checked

def box5382_12_gram2 : Tree 12 := .split 0 0x0 5 6 (70153573028455) box5382_12_gram3 box5382_12_gram10
private theorem box5382_12_gram2_checked : box5382_12_gram2.checkToFrom row5382Orientation.signs (fun _ => false) box5382_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box5382_12_gram2_run box5382_12_gram2_left_eq box5382_12_gram2_right_eq box5382_12_gram3_checked box5382_12_gram10_checked

private def box5382_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_12_gram1_right.bind (run row5382Orientation.signs 8 0xb6a765a7b183a67385b7a3b7b38770638762))).map Grid.toRows)
private def box5382_12_gram15_run0 : Option (Grid 12) := box5382_12_gram15_run0Rows.map Grid.ofRows
private theorem box5382_12_gram15_run0_eq : (box5382_12_gram1_right.bind (run row5382Orientation.signs 8 0xb6a765a7b183a67385b7a3b7b38770638762)) = box5382_12_gram15_run0 := by decide +kernel

private def box5382_12_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_12_gram15_run0.bind (run row5382Orientation.signs 1 0xb6a7))).map Grid.toRows)
private def box5382_12_gram15_run8 : Option (Grid 12) := box5382_12_gram15_run8Rows.map Grid.ofRows
private theorem box5382_12_gram15_run8_eq : (box5382_12_gram15_run0.bind (run row5382Orientation.signs 1 0xb6a7)) = box5382_12_gram15_run8 := by decide +kernel

private theorem box5382_12_gram15_run : box5382_12_gram1_right.bind (run row5382Orientation.signs 9 0xb6a765a7b183a67385b7a3b7b38770638762) = box5382_12_gram15_run8 :=
  run_from_eq row5382Orientation.signs 8 1 0xb6a765a7b183a67385b7a3b7b38770638762 box5382_12_gram15_run0_eq (box5382_12_gram15_run8_eq)

private def box5382_12_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_12_gram15_run8 0 0 5 6 (68631751185999) false).map Grid.toRows)
private def box5382_12_gram15_left : Option (Grid 12) := box5382_12_gram15_leftRows.map Grid.ofRows
private theorem box5382_12_gram15_left_eq : splitChild? row5382Orientation.signs box5382_12_gram15_run8 0 0 5 6 (68631751185999) false = box5382_12_gram15_left := by decide +kernel

private def box5382_12_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_12_gram15_run8 0 0 5 6 (68631751185999) true).map Grid.toRows)
private def box5382_12_gram15_right : Option (Grid 12) := box5382_12_gram15_rightRows.map Grid.ofRows
private theorem box5382_12_gram15_right_eq : splitChild? row5382Orientation.signs box5382_12_gram15_run8 0 0 5 6 (68631751185999) true = box5382_12_gram15_right := by decide +kernel

private def box5382_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_12_gram15_left.bind (run row5382Orientation.signs 2 0x76b5b675))).map Grid.toRows)
private def box5382_12_gram16_run0 : Option (Grid 12) := box5382_12_gram16_run0Rows.map Grid.ofRows
private theorem box5382_12_gram16_run0_eq : (box5382_12_gram15_left.bind (run row5382Orientation.signs 2 0x76b5b675)) = box5382_12_gram16_run0 := by decide +kernel

private theorem box5382_12_gram16_run : box5382_12_gram15_left.bind (run row5382Orientation.signs 2 0x76b5b675) = box5382_12_gram16_run0 :=
  box5382_12_gram16_run0_eq

private def box5382_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_12_gram16_run0 0 0 6 7 (133160213585838) false).map Grid.toRows)
private def box5382_12_gram16_left : Option (Grid 12) := box5382_12_gram16_leftRows.map Grid.ofRows
private theorem box5382_12_gram16_left_eq : splitChild? row5382Orientation.signs box5382_12_gram16_run0 0 0 6 7 (133160213585838) false = box5382_12_gram16_left := by decide +kernel

private def box5382_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_12_gram16_run0 0 0 6 7 (133160213585838) true).map Grid.toRows)
private def box5382_12_gram16_right : Option (Grid 12) := box5382_12_gram16_rightRows.map Grid.ofRows
private theorem box5382_12_gram16_right_eq : splitChild? row5382Orientation.signs box5382_12_gram16_run0 0 0 6 7 (133160213585838) true = box5382_12_gram16_right := by decide +kernel

private theorem box5382_12_gram17_run : box5382_12_gram16_left.bind (run row5382Orientation.signs 0 0x0) = box5382_12_gram16_left :=
  run_from_zero row5382Orientation.signs 0 box5382_12_gram16_left

private def box5382_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_12_gram16_left 0 0 5 6 (47609956335228) false).map Grid.toRows)
private def box5382_12_gram17_left : Option (Grid 12) := box5382_12_gram17_leftRows.map Grid.ofRows
private theorem box5382_12_gram17_left_eq : splitChild? row5382Orientation.signs box5382_12_gram16_left 0 0 5 6 (47609956335228) false = box5382_12_gram17_left := by decide +kernel

private def box5382_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_12_gram16_left 0 0 5 6 (47609956335228) true).map Grid.toRows)
private def box5382_12_gram17_right : Option (Grid 12) := box5382_12_gram17_rightRows.map Grid.ofRows
private theorem box5382_12_gram17_right_eq : splitChild? row5382Orientation.signs box5382_12_gram16_left 0 0 5 6 (47609956335228) true = box5382_12_gram17_right := by decide +kernel

private def box5382_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_12_gram17_left.bind (run row5382Orientation.signs 4 0x97a595a2a2b5b265))).map Grid.toRows)
private def box5382_12_gram18_run0 : Option (Grid 12) := box5382_12_gram18_run0Rows.map Grid.ofRows
private theorem box5382_12_gram18_run0_eq : (box5382_12_gram17_left.bind (run row5382Orientation.signs 4 0x97a595a2a2b5b265)) = box5382_12_gram18_run0 := by decide +kernel

private theorem box5382_12_gram18_run : box5382_12_gram17_left.bind (run row5382Orientation.signs 4 0x97a595a2a2b5b265) = box5382_12_gram18_run0 :=
  box5382_12_gram18_run0_eq

private def box5382_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_12_gram18_run0 0 0 6 7 (118469890828117) false).map Grid.toRows)
private def box5382_12_gram18_left : Option (Grid 12) := box5382_12_gram18_leftRows.map Grid.ofRows
private theorem box5382_12_gram18_left_eq : splitChild? row5382Orientation.signs box5382_12_gram18_run0 0 0 6 7 (118469890828117) false = box5382_12_gram18_left := by decide +kernel

private def box5382_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_12_gram18_run0 0 0 6 7 (118469890828117) true).map Grid.toRows)
private def box5382_12_gram18_right : Option (Grid 12) := box5382_12_gram18_rightRows.map Grid.ofRows
private theorem box5382_12_gram18_right_eq : splitChild? row5382Orientation.signs box5382_12_gram18_run0 0 0 6 7 (118469890828117) true = box5382_12_gram18_right := by decide +kernel

private def box5382_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_12_gram18_left.bind (run row5382Orientation.signs 8 0x9231321092bab9869376a2b5b2759184b9a3b9739763726397a281629832213032969376a2b5b26597a2b3a797a6a3768276b675a675))).map Grid.toRows)
private def box5382_12_gram19_run0 : Option (Grid 12) := box5382_12_gram19_run0Rows.map Grid.ofRows
private theorem box5382_12_gram19_run0_eq : (box5382_12_gram18_left.bind (run row5382Orientation.signs 8 0x9231321092bab9869376a2b5b2759184b9a3b9739763726397a281629832213032969376a2b5b26597a2b3a797a6a3768276b675a675)) = box5382_12_gram19_run0 := by decide +kernel

private def box5382_12_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_12_gram19_run0.bind (run row5382Orientation.signs 8 0x9231321092bab9869376a2b5b2759184b9a3b9739763726397a281629832213032969376a2b5))).map Grid.toRows)
private def box5382_12_gram19_run8 : Option (Grid 12) := box5382_12_gram19_run8Rows.map Grid.ofRows
private theorem box5382_12_gram19_run8_eq : (box5382_12_gram19_run0.bind (run row5382Orientation.signs 8 0x9231321092bab9869376a2b5b2759184b9a3b9739763726397a281629832213032969376a2b5)) = box5382_12_gram19_run8 := by decide +kernel

private def box5382_12_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_12_gram19_run8.bind (run row5382Orientation.signs 8 0x9231321092bab9869376a2b5b2759184b9a3b9739763))).map Grid.toRows)
private def box5382_12_gram19_run16 : Option (Grid 12) := box5382_12_gram19_run16Rows.map Grid.ofRows
private theorem box5382_12_gram19_run16_eq : (box5382_12_gram19_run8.bind (run row5382Orientation.signs 8 0x9231321092bab9869376a2b5b2759184b9a3b9739763)) = box5382_12_gram19_run16 := by decide +kernel

private def box5382_12_gram19_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_12_gram19_run16.bind (run row5382Orientation.signs 3 0x9231321092ba))).map Grid.toRows)
private def box5382_12_gram19_run24 : Option (Grid 12) := box5382_12_gram19_run24Rows.map Grid.ofRows
private theorem box5382_12_gram19_run24_eq : (box5382_12_gram19_run16.bind (run row5382Orientation.signs 3 0x9231321092ba)) = box5382_12_gram19_run24 := by decide +kernel

private theorem box5382_12_gram19_run : box5382_12_gram18_left.bind (run row5382Orientation.signs 27 0x9231321092bab9869376a2b5b2759184b9a3b9739763726397a281629832213032969376a2b5b26597a2b3a797a6a3768276b675a675) = box5382_12_gram19_run24 :=
  run_from_eq row5382Orientation.signs 8 19 0x9231321092bab9869376a2b5b2759184b9a3b9739763726397a281629832213032969376a2b5b26597a2b3a797a6a3768276b675a675 box5382_12_gram19_run0_eq (run_from_eq row5382Orientation.signs 8 11 0x9231321092bab9869376a2b5b2759184b9a3b9739763726397a281629832213032969376a2b5 box5382_12_gram19_run8_eq (run_from_eq row5382Orientation.signs 8 3 0x9231321092bab9869376a2b5b2759184b9a3b9739763 box5382_12_gram19_run16_eq (box5382_12_gram19_run24_eq)))

def box5382_12_gram19 : Tree 12 := .close 27 0x9231321092bab9869376a2b5b2759184b9a3b9739763726397a281629832213032969376a2b5b26597a2b3a797a6a3768276b675a675
private theorem box5382_12_gram19_checked : box5382_12_gram19.checkToFrom row5382Orientation.signs (fun _ => false) box5382_12_gram18_left = true :=
  Tree.checkToFrom_close_eq box5382_12_gram19_run (by decide +kernel)

private def box5382_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_12_gram18_right.bind (run row5382Orientation.signs 8 0x75a995a797a59763953293212130321095a73296937697a5918497639362816298322130321095a73296937697a5213095a797a63296937653768276a6759763))).map Grid.toRows)
private def box5382_12_gram20_run0 : Option (Grid 12) := box5382_12_gram20_run0Rows.map Grid.ofRows
private theorem box5382_12_gram20_run0_eq : (box5382_12_gram18_right.bind (run row5382Orientation.signs 8 0x75a995a797a59763953293212130321095a73296937697a5918497639362816298322130321095a73296937697a5213095a797a63296937653768276a6759763)) = box5382_12_gram20_run0 := by decide +kernel

private def box5382_12_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_12_gram20_run0.bind (run row5382Orientation.signs 8 0x75a995a797a59763953293212130321095a73296937697a5918497639362816298322130321095a73296937697a52130))).map Grid.toRows)
private def box5382_12_gram20_run8 : Option (Grid 12) := box5382_12_gram20_run8Rows.map Grid.ofRows
private theorem box5382_12_gram20_run8_eq : (box5382_12_gram20_run0.bind (run row5382Orientation.signs 8 0x75a995a797a59763953293212130321095a73296937697a5918497639362816298322130321095a73296937697a52130)) = box5382_12_gram20_run8 := by decide +kernel

private def box5382_12_gram20_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_12_gram20_run8.bind (run row5382Orientation.signs 8 0x75a995a797a59763953293212130321095a73296937697a59184976393628162))).map Grid.toRows)
private def box5382_12_gram20_run16 : Option (Grid 12) := box5382_12_gram20_run16Rows.map Grid.ofRows
private theorem box5382_12_gram20_run16_eq : (box5382_12_gram20_run8.bind (run row5382Orientation.signs 8 0x75a995a797a59763953293212130321095a73296937697a59184976393628162)) = box5382_12_gram20_run16 := by decide +kernel

private def box5382_12_gram20_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_12_gram20_run16.bind (run row5382Orientation.signs 8 0x75a995a797a597639532932121303210))).map Grid.toRows)
private def box5382_12_gram20_run24 : Option (Grid 12) := box5382_12_gram20_run24Rows.map Grid.ofRows
private theorem box5382_12_gram20_run24_eq : (box5382_12_gram20_run16.bind (run row5382Orientation.signs 8 0x75a995a797a597639532932121303210)) = box5382_12_gram20_run24 := by decide +kernel

private theorem box5382_12_gram20_run : box5382_12_gram18_right.bind (run row5382Orientation.signs 32 0x75a995a797a59763953293212130321095a73296937697a5918497639362816298322130321095a73296937697a5213095a797a63296937653768276a6759763) = box5382_12_gram20_run24 :=
  run_from_eq row5382Orientation.signs 8 24 0x75a995a797a59763953293212130321095a73296937697a5918497639362816298322130321095a73296937697a5213095a797a63296937653768276a6759763 box5382_12_gram20_run0_eq (run_from_eq row5382Orientation.signs 8 16 0x75a995a797a59763953293212130321095a73296937697a5918497639362816298322130321095a73296937697a52130 box5382_12_gram20_run8_eq (run_from_eq row5382Orientation.signs 8 8 0x75a995a797a59763953293212130321095a73296937697a59184976393628162 box5382_12_gram20_run16_eq (box5382_12_gram20_run24_eq)))

def box5382_12_gram20 : Tree 12 := .close 32 0x75a995a797a59763953293212130321095a73296937697a5918497639362816298322130321095a73296937697a5213095a797a63296937653768276a6759763
private theorem box5382_12_gram20_checked : box5382_12_gram20.checkToFrom row5382Orientation.signs (fun _ => false) box5382_12_gram18_right = true :=
  Tree.checkToFrom_close_eq box5382_12_gram20_run (by decide +kernel)

def box5382_12_gram18 : Tree 12 := .split 4 0x97a595a2a2b5b265 6 7 (118469890828117) box5382_12_gram19 box5382_12_gram20
private theorem box5382_12_gram18_checked : box5382_12_gram18.checkToFrom row5382Orientation.signs (fun _ => false) box5382_12_gram17_left = true :=
  Tree.checkToFrom_split_eq box5382_12_gram18_run box5382_12_gram18_left_eq box5382_12_gram18_right_eq box5382_12_gram19_checked box5382_12_gram20_checked

private def box5382_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_12_gram17_right.bind (run row5382Orientation.signs 8 0x50a7a0b570b5b075a075a063706350626032b031b3703260b13050b7b38787b5b075706350626052b031b370b13085b750b787b5b075b07370635062605285b750b7b3a7b38787b5b065b073b162b062b3878576a376b675a6758765b2655062))).map Grid.toRows)
private def box5382_12_gram21_run0 : Option (Grid 12) := box5382_12_gram21_run0Rows.map Grid.ofRows
private theorem box5382_12_gram21_run0_eq : (box5382_12_gram17_right.bind (run row5382Orientation.signs 8 0x50a7a0b570b5b075a075a063706350626032b031b3703260b13050b7b38787b5b075706350626052b031b370b13085b750b787b5b075b07370635062605285b750b7b3a7b38787b5b065b073b162b062b3878576a376b675a6758765b2655062)) = box5382_12_gram21_run0 := by decide +kernel

private def box5382_12_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_12_gram21_run0.bind (run row5382Orientation.signs 8 0x50a7a0b570b5b075a075a063706350626032b031b3703260b13050b7b38787b5b075706350626052b031b370b13085b750b787b5b075b07370635062605285b750b7b3a7b38787b5b065b073b162b062))).map Grid.toRows)
private def box5382_12_gram21_run8 : Option (Grid 12) := box5382_12_gram21_run8Rows.map Grid.ofRows
private theorem box5382_12_gram21_run8_eq : (box5382_12_gram21_run0.bind (run row5382Orientation.signs 8 0x50a7a0b570b5b075a075a063706350626032b031b3703260b13050b7b38787b5b075706350626052b031b370b13085b750b787b5b075b07370635062605285b750b7b3a7b38787b5b065b073b162b062)) = box5382_12_gram21_run8 := by decide +kernel

private def box5382_12_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_12_gram21_run8.bind (run row5382Orientation.signs 8 0x50a7a0b570b5b075a075a063706350626032b031b3703260b13050b7b38787b5b075706350626052b031b370b13085b750b787b5b075b07370635062605285b7))).map Grid.toRows)
private def box5382_12_gram21_run16 : Option (Grid 12) := box5382_12_gram21_run16Rows.map Grid.ofRows
private theorem box5382_12_gram21_run16_eq : (box5382_12_gram21_run8.bind (run row5382Orientation.signs 8 0x50a7a0b570b5b075a075a063706350626032b031b3703260b13050b7b38787b5b075706350626052b031b370b13085b750b787b5b075b07370635062605285b7)) = box5382_12_gram21_run16 := by decide +kernel

private def box5382_12_gram21_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_12_gram21_run16.bind (run row5382Orientation.signs 8 0x50a7a0b570b5b075a075a063706350626032b031b3703260b13050b7b38787b5b075706350626052b031b370b13085b7))).map Grid.toRows)
private def box5382_12_gram21_run24 : Option (Grid 12) := box5382_12_gram21_run24Rows.map Grid.ofRows
private theorem box5382_12_gram21_run24_eq : (box5382_12_gram21_run16.bind (run row5382Orientation.signs 8 0x50a7a0b570b5b075a075a063706350626032b031b3703260b13050b7b38787b5b075706350626052b031b370b13085b7)) = box5382_12_gram21_run24 := by decide +kernel

private def box5382_12_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_12_gram21_run24.bind (run row5382Orientation.signs 8 0x50a7a0b570b5b075a075a063706350626032b031b3703260b13050b7b38787b5))).map Grid.toRows)
private def box5382_12_gram21_run32 : Option (Grid 12) := box5382_12_gram21_run32Rows.map Grid.ofRows
private theorem box5382_12_gram21_run32_eq : (box5382_12_gram21_run24.bind (run row5382Orientation.signs 8 0x50a7a0b570b5b075a075a063706350626032b031b3703260b13050b7b38787b5)) = box5382_12_gram21_run32 := by decide +kernel

private def box5382_12_gram21_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_12_gram21_run32.bind (run row5382Orientation.signs 8 0x50a7a0b570b5b075a075a06370635062))).map Grid.toRows)
private def box5382_12_gram21_run40 : Option (Grid 12) := box5382_12_gram21_run40Rows.map Grid.ofRows
private theorem box5382_12_gram21_run40_eq : (box5382_12_gram21_run32.bind (run row5382Orientation.signs 8 0x50a7a0b570b5b075a075a06370635062)) = box5382_12_gram21_run40 := by decide +kernel

private theorem box5382_12_gram21_run : box5382_12_gram17_right.bind (run row5382Orientation.signs 48 0x50a7a0b570b5b075a075a063706350626032b031b3703260b13050b7b38787b5b075706350626052b031b370b13085b750b787b5b075b07370635062605285b750b7b3a7b38787b5b065b073b162b062b3878576a376b675a6758765b2655062) = box5382_12_gram21_run40 :=
  run_from_eq row5382Orientation.signs 8 40 0x50a7a0b570b5b075a075a063706350626032b031b3703260b13050b7b38787b5b075706350626052b031b370b13085b750b787b5b075b07370635062605285b750b7b3a7b38787b5b065b073b162b062b3878576a376b675a6758765b2655062 box5382_12_gram21_run0_eq (run_from_eq row5382Orientation.signs 8 32 0x50a7a0b570b5b075a075a063706350626032b031b3703260b13050b7b38787b5b075706350626052b031b370b13085b750b787b5b075b07370635062605285b750b7b3a7b38787b5b065b073b162b062 box5382_12_gram21_run8_eq (run_from_eq row5382Orientation.signs 8 24 0x50a7a0b570b5b075a075a063706350626032b031b3703260b13050b7b38787b5b075706350626052b031b370b13085b750b787b5b075b07370635062605285b7 box5382_12_gram21_run16_eq (run_from_eq row5382Orientation.signs 8 16 0x50a7a0b570b5b075a075a063706350626032b031b3703260b13050b7b38787b5b075706350626052b031b370b13085b7 box5382_12_gram21_run24_eq (run_from_eq row5382Orientation.signs 8 8 0x50a7a0b570b5b075a075a063706350626032b031b3703260b13050b7b38787b5 box5382_12_gram21_run32_eq (box5382_12_gram21_run40_eq)))))

def box5382_12_gram21 : Tree 12 := .close 48 0x50a7a0b570b5b075a075a063706350626032b031b3703260b13050b7b38787b5b075706350626052b031b370b13085b750b787b5b075b07370635062605285b750b7b3a7b38787b5b065b073b162b062b3878576a376b675a6758765b2655062
private theorem box5382_12_gram21_checked : box5382_12_gram21.checkToFrom row5382Orientation.signs (fun _ => false) box5382_12_gram17_right = true :=
  Tree.checkToFrom_close_eq box5382_12_gram21_run (by decide +kernel)

def box5382_12_gram17 : Tree 12 := .split 0 0x0 5 6 (47609956335228) box5382_12_gram18 box5382_12_gram21
private theorem box5382_12_gram17_checked : box5382_12_gram17.checkToFrom row5382Orientation.signs (fun _ => false) box5382_12_gram16_left = true :=
  Tree.checkToFrom_split_eq box5382_12_gram17_run box5382_12_gram17_left_eq box5382_12_gram17_right_eq box5382_12_gram18_checked box5382_12_gram21_checked

private def box5382_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_12_gram16_right.bind (run row5382Orientation.signs 8 0x8194918498538162835291322130321085ba85b753b795a7b3a7a8963296a3769376a8b587b5a6b576b597a5a87598322130a8b785b7b6a795a765a797a63296857693768276a6b5b675a67397628762))).map Grid.toRows)
private def box5382_12_gram22_run0 : Option (Grid 12) := box5382_12_gram22_run0Rows.map Grid.ofRows
private theorem box5382_12_gram22_run0_eq : (box5382_12_gram16_right.bind (run row5382Orientation.signs 8 0x8194918498538162835291322130321085ba85b753b795a7b3a7a8963296a3769376a8b587b5a6b576b597a5a87598322130a8b785b7b6a795a765a797a63296857693768276a6b5b675a67397628762)) = box5382_12_gram22_run0 := by decide +kernel

private def box5382_12_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_12_gram22_run0.bind (run row5382Orientation.signs 8 0x8194918498538162835291322130321085ba85b753b795a7b3a7a8963296a3769376a8b587b5a6b576b597a5a87598322130a8b785b7b6a795a765a797a63296))).map Grid.toRows)
private def box5382_12_gram22_run8 : Option (Grid 12) := box5382_12_gram22_run8Rows.map Grid.ofRows
private theorem box5382_12_gram22_run8_eq : (box5382_12_gram22_run0.bind (run row5382Orientation.signs 8 0x8194918498538162835291322130321085ba85b753b795a7b3a7a8963296a3769376a8b587b5a6b576b597a5a87598322130a8b785b7b6a795a765a797a63296)) = box5382_12_gram22_run8 := by decide +kernel

private def box5382_12_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_12_gram22_run8.bind (run row5382Orientation.signs 8 0x8194918498538162835291322130321085ba85b753b795a7b3a7a8963296a3769376a8b587b5a6b576b597a5a8759832))).map Grid.toRows)
private def box5382_12_gram22_run16 : Option (Grid 12) := box5382_12_gram22_run16Rows.map Grid.ofRows
private theorem box5382_12_gram22_run16_eq : (box5382_12_gram22_run8.bind (run row5382Orientation.signs 8 0x8194918498538162835291322130321085ba85b753b795a7b3a7a8963296a3769376a8b587b5a6b576b597a5a8759832)) = box5382_12_gram22_run16 := by decide +kernel

private def box5382_12_gram22_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_12_gram22_run16.bind (run row5382Orientation.signs 8 0x8194918498538162835291322130321085ba85b753b795a7b3a7a8963296a376))).map Grid.toRows)
private def box5382_12_gram22_run24 : Option (Grid 12) := box5382_12_gram22_run24Rows.map Grid.ofRows
private theorem box5382_12_gram22_run24_eq : (box5382_12_gram22_run16.bind (run row5382Orientation.signs 8 0x8194918498538162835291322130321085ba85b753b795a7b3a7a8963296a376)) = box5382_12_gram22_run24 := by decide +kernel

private def box5382_12_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_12_gram22_run24.bind (run row5382Orientation.signs 8 0x81949184985381628352913221303210))).map Grid.toRows)
private def box5382_12_gram22_run32 : Option (Grid 12) := box5382_12_gram22_run32Rows.map Grid.ofRows
private theorem box5382_12_gram22_run32_eq : (box5382_12_gram22_run24.bind (run row5382Orientation.signs 8 0x81949184985381628352913221303210)) = box5382_12_gram22_run32 := by decide +kernel

private theorem box5382_12_gram22_run : box5382_12_gram16_right.bind (run row5382Orientation.signs 40 0x8194918498538162835291322130321085ba85b753b795a7b3a7a8963296a3769376a8b587b5a6b576b597a5a87598322130a8b785b7b6a795a765a797a63296857693768276a6b5b675a67397628762) = box5382_12_gram22_run32 :=
  run_from_eq row5382Orientation.signs 8 32 0x8194918498538162835291322130321085ba85b753b795a7b3a7a8963296a3769376a8b587b5a6b576b597a5a87598322130a8b785b7b6a795a765a797a63296857693768276a6b5b675a67397628762 box5382_12_gram22_run0_eq (run_from_eq row5382Orientation.signs 8 24 0x8194918498538162835291322130321085ba85b753b795a7b3a7a8963296a3769376a8b587b5a6b576b597a5a87598322130a8b785b7b6a795a765a797a63296 box5382_12_gram22_run8_eq (run_from_eq row5382Orientation.signs 8 16 0x8194918498538162835291322130321085ba85b753b795a7b3a7a8963296a3769376a8b587b5a6b576b597a5a8759832 box5382_12_gram22_run16_eq (run_from_eq row5382Orientation.signs 8 8 0x8194918498538162835291322130321085ba85b753b795a7b3a7a8963296a376 box5382_12_gram22_run24_eq (box5382_12_gram22_run32_eq))))

def box5382_12_gram22 : Tree 12 := .close 40 0x8194918498538162835291322130321085ba85b753b795a7b3a7a8963296a3769376a8b587b5a6b576b597a5a87598322130a8b785b7b6a795a765a797a63296857693768276a6b5b675a67397628762
private theorem box5382_12_gram22_checked : box5382_12_gram22.checkToFrom row5382Orientation.signs (fun _ => false) box5382_12_gram16_right = true :=
  Tree.checkToFrom_close_eq box5382_12_gram22_run (by decide +kernel)

def box5382_12_gram16 : Tree 12 := .split 2 0x76b5b675 6 7 (133160213585838) box5382_12_gram17 box5382_12_gram22
private theorem box5382_12_gram16_checked : box5382_12_gram16.checkToFrom row5382Orientation.signs (fun _ => false) box5382_12_gram15_left = true :=
  Tree.checkToFrom_split_eq box5382_12_gram16_run box5382_12_gram16_left_eq box5382_12_gram16_right_eq box5382_12_gram17_checked box5382_12_gram22_checked

private def box5382_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_12_gram15_right.bind (run row5382Orientation.signs 8 0xb310b3a7b38787b5b075b07370636053b162b06265a753a7b3878576a376a6b576b5b2a5b6758765b2655062))).map Grid.toRows)
private def box5382_12_gram23_run0 : Option (Grid 12) := box5382_12_gram23_run0Rows.map Grid.ofRows
private theorem box5382_12_gram23_run0_eq : (box5382_12_gram15_right.bind (run row5382Orientation.signs 8 0xb310b3a7b38787b5b075b07370636053b162b06265a753a7b3878576a376a6b576b5b2a5b6758765b2655062)) = box5382_12_gram23_run0 := by decide +kernel

private def box5382_12_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_12_gram23_run0.bind (run row5382Orientation.signs 8 0xb310b3a7b38787b5b075b07370636053b162b06265a753a7b3878576))).map Grid.toRows)
private def box5382_12_gram23_run8 : Option (Grid 12) := box5382_12_gram23_run8Rows.map Grid.ofRows
private theorem box5382_12_gram23_run8_eq : (box5382_12_gram23_run0.bind (run row5382Orientation.signs 8 0xb310b3a7b38787b5b075b07370636053b162b06265a753a7b3878576)) = box5382_12_gram23_run8 := by decide +kernel

private def box5382_12_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_12_gram23_run8.bind (run row5382Orientation.signs 6 0xb310b3a7b38787b5b075b073))).map Grid.toRows)
private def box5382_12_gram23_run16 : Option (Grid 12) := box5382_12_gram23_run16Rows.map Grid.ofRows
private theorem box5382_12_gram23_run16_eq : (box5382_12_gram23_run8.bind (run row5382Orientation.signs 6 0xb310b3a7b38787b5b075b073)) = box5382_12_gram23_run16 := by decide +kernel

private theorem box5382_12_gram23_run : box5382_12_gram15_right.bind (run row5382Orientation.signs 22 0xb310b3a7b38787b5b075b07370636053b162b06265a753a7b3878576a376a6b576b5b2a5b6758765b2655062) = box5382_12_gram23_run16 :=
  run_from_eq row5382Orientation.signs 8 14 0xb310b3a7b38787b5b075b07370636053b162b06265a753a7b3878576a376a6b576b5b2a5b6758765b2655062 box5382_12_gram23_run0_eq (run_from_eq row5382Orientation.signs 8 6 0xb310b3a7b38787b5b075b07370636053b162b06265a753a7b3878576 box5382_12_gram23_run8_eq (box5382_12_gram23_run16_eq))

def box5382_12_gram23 : Tree 12 := .close 22 0xb310b3a7b38787b5b075b07370636053b162b06265a753a7b3878576a376a6b576b5b2a5b6758765b2655062
private theorem box5382_12_gram23_checked : box5382_12_gram23.checkToFrom row5382Orientation.signs (fun _ => false) box5382_12_gram15_right = true :=
  Tree.checkToFrom_close_eq box5382_12_gram23_run (by decide +kernel)

def box5382_12_gram15 : Tree 12 := .split 9 0xb6a765a7b183a67385b7a3b7b38770638762 5 6 (68631751185999) box5382_12_gram16 box5382_12_gram23
private theorem box5382_12_gram15_checked : box5382_12_gram15.checkToFrom row5382Orientation.signs (fun _ => false) box5382_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box5382_12_gram15_run box5382_12_gram15_left_eq box5382_12_gram15_right_eq box5382_12_gram16_checked box5382_12_gram23_checked

def box5382_12_gram1 : Tree 12 := .split 21 0x9362603232102130321032612130321032612130321032612130321032612130321076b5326121303210 6 7 (103779568070396) box5382_12_gram2 box5382_12_gram15
private theorem box5382_12_gram1_checked : box5382_12_gram1.checkToFrom row5382Orientation.signs (fun _ => false) box5382_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box5382_12_gram1_run box5382_12_gram1_left_eq box5382_12_gram1_right_eq box5382_12_gram2_checked box5382_12_gram15_checked

private def box5382_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_12_gram0_right.bind (run row5382Orientation.signs 8 0x509797a590635062603295615130321065a776b597659365516250626052603221303210))).map Grid.toRows)
private def box5382_12_gram24_run0 : Option (Grid 12) := box5382_12_gram24_run0Rows.map Grid.ofRows
private theorem box5382_12_gram24_run0_eq : (box5382_12_gram0_right.bind (run row5382Orientation.signs 8 0x509797a590635062603295615130321065a776b597659365516250626052603221303210)) = box5382_12_gram24_run0 := by decide +kernel

private def box5382_12_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_12_gram24_run0.bind (run row5382Orientation.signs 8 0x509797a590635062603295615130321065a776b5))).map Grid.toRows)
private def box5382_12_gram24_run8 : Option (Grid 12) := box5382_12_gram24_run8Rows.map Grid.ofRows
private theorem box5382_12_gram24_run8_eq : (box5382_12_gram24_run0.bind (run row5382Orientation.signs 8 0x509797a590635062603295615130321065a776b5)) = box5382_12_gram24_run8 := by decide +kernel

private def box5382_12_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_12_gram24_run8.bind (run row5382Orientation.signs 2 0x509797a5))).map Grid.toRows)
private def box5382_12_gram24_run16 : Option (Grid 12) := box5382_12_gram24_run16Rows.map Grid.ofRows
private theorem box5382_12_gram24_run16_eq : (box5382_12_gram24_run8.bind (run row5382Orientation.signs 2 0x509797a5)) = box5382_12_gram24_run16 := by decide +kernel

private theorem box5382_12_gram24_run : box5382_12_gram0_right.bind (run row5382Orientation.signs 18 0x509797a590635062603295615130321065a776b597659365516250626052603221303210) = box5382_12_gram24_run16 :=
  run_from_eq row5382Orientation.signs 8 10 0x509797a590635062603295615130321065a776b597659365516250626052603221303210 box5382_12_gram24_run0_eq (run_from_eq row5382Orientation.signs 8 2 0x509797a590635062603295615130321065a776b5 box5382_12_gram24_run8_eq (box5382_12_gram24_run16_eq))

def box5382_12_gram24 : Tree 12 := .close 18 0x509797a590635062603295615130321065a776b597659365516250626052603221303210
private theorem box5382_12_gram24_checked : box5382_12_gram24.checkToFrom row5382Orientation.signs (fun _ => false) box5382_12_gram0_right = true :=
  Tree.checkToFrom_close_eq box5382_12_gram24_run (by decide +kernel)

def box5382_12_gram0 : Tree 12 := .split 11 0x326121303210a2953261213032105163326121303210 5 6 (113718984572452) box5382_12_gram1 box5382_12_gram24
private theorem box5382_12_gram0_checked : box5382_12_gram0.checkToFrom row5382Orientation.signs (fun _ => false) box5382_12_start = true :=
  Tree.checkToFrom_split_eq box5382_12_gram0_run box5382_12_gram0_left_eq box5382_12_gram0_right_eq box5382_12_gram1_checked box5382_12_gram24_checked

def box5382_12 : CoherenceTree 12 := .box box5382_12_gram0

theorem box5382_12_checked : box5382_12.withAngles row5382Pattern row5382Orientation.signs row5382Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5382Pattern) (s := row5382Orientation.signs) (cuts := row5382Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box5382_12_gram0)
    box5382_12_start_eq box5382_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
