module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27087Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27087Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27087 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27087_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27087Pattern row27087Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box27087_13_start : Option (Grid 12) := box27087_13_startRows.map Grid.ofRows
private theorem box27087_13_start_eq : (some (angleStart row27087Pattern row27087Cuts (208590549928640, 208959985835573))) = box27087_13_start := by decide +kernel

private def box27087_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_13_start.bind (run row27087Orientation.signs 7 0xa2533210a0436152827190412150))).map Grid.toRows)
private def box27087_13_gram0_run0 : Option (Grid 12) := box27087_13_gram0_run0Rows.map Grid.ofRows
private theorem box27087_13_gram0_run0_eq : (box27087_13_start.bind (run row27087Orientation.signs 7 0xa2533210a0436152827190412150)) = box27087_13_gram0_run0 := by decide +kernel

private theorem box27087_13_gram0_run : box27087_13_start.bind (run row27087Orientation.signs 7 0xa2533210a0436152827190412150) = box27087_13_gram0_run0 :=
  box27087_13_gram0_run0_eq

private def box27087_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_13_gram0_run0 0 0 3 7 (115210183657349) false).map Grid.toRows)
private def box27087_13_gram0_left : Option (Grid 12) := box27087_13_gram0_leftRows.map Grid.ofRows
private theorem box27087_13_gram0_left_eq : splitChild? row27087Orientation.signs box27087_13_gram0_run0 0 0 3 7 (115210183657349) false = box27087_13_gram0_left := by decide +kernel

private def box27087_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_13_gram0_run0 0 0 3 7 (115210183657349) true).map Grid.toRows)
private def box27087_13_gram0_right : Option (Grid 12) := box27087_13_gram0_rightRows.map Grid.ofRows
private theorem box27087_13_gram0_right_eq : splitChild? row27087Orientation.signs box27087_13_gram0_run0 0 0 3 7 (115210183657349) true = box27087_13_gram0_right := by decide +kernel

private theorem box27087_13_gram1_run : box27087_13_gram0_left.bind (run row27087Orientation.signs 0 0x0) = box27087_13_gram0_left :=
  run_from_zero row27087Orientation.signs 0 box27087_13_gram0_left

private def box27087_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_13_gram0_left 0 0 0 7 (109935545039753) false).map Grid.toRows)
private def box27087_13_gram1_left : Option (Grid 12) := box27087_13_gram1_leftRows.map Grid.ofRows
private theorem box27087_13_gram1_left_eq : splitChild? row27087Orientation.signs box27087_13_gram0_left 0 0 0 7 (109935545039753) false = box27087_13_gram1_left := by decide +kernel

private def box27087_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_13_gram0_left 0 0 0 7 (109935545039753) true).map Grid.toRows)
private def box27087_13_gram1_right : Option (Grid 12) := box27087_13_gram1_rightRows.map Grid.ofRows
private theorem box27087_13_gram1_right_eq : splitChild? row27087Orientation.signs box27087_13_gram0_left 0 0 0 7 (109935545039753) true = box27087_13_gram1_right := by decide +kernel

private theorem box27087_13_gram2_run : box27087_13_gram1_left.bind (run row27087Orientation.signs 0 0x0) = box27087_13_gram1_left :=
  run_from_zero row27087Orientation.signs 0 box27087_13_gram1_left

private def box27087_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_13_gram1_left 0 0 3 7 (71446237879838) false).map Grid.toRows)
private def box27087_13_gram2_left : Option (Grid 12) := box27087_13_gram2_leftRows.map Grid.ofRows
private theorem box27087_13_gram2_left_eq : splitChild? row27087Orientation.signs box27087_13_gram1_left 0 0 3 7 (71446237879838) false = box27087_13_gram2_left := by decide +kernel

private def box27087_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_13_gram1_left 0 0 3 7 (71446237879838) true).map Grid.toRows)
private def box27087_13_gram2_right : Option (Grid 12) := box27087_13_gram2_rightRows.map Grid.ofRows
private theorem box27087_13_gram2_right_eq : splitChild? row27087Orientation.signs box27087_13_gram1_left 0 0 3 7 (71446237879838) true = box27087_13_gram2_right := by decide +kernel

private def box27087_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_13_gram2_left.bind (run row27087Orientation.signs 18 0x10a3a143a043a372a152a53253213210a2732130321032a7a253a0535021213032a7a573))).map Grid.toRows)
private def box27087_13_gram3_run0 : Option (Grid 12) := box27087_13_gram3_run0Rows.map Grid.ofRows
private theorem box27087_13_gram3_run0_eq : (box27087_13_gram2_left.bind (run row27087Orientation.signs 18 0x10a3a143a043a372a152a53253213210a2732130321032a7a253a0535021213032a7a573)) = box27087_13_gram3_run0 := by decide +kernel

private theorem box27087_13_gram3_run : box27087_13_gram2_left.bind (run row27087Orientation.signs 18 0x10a3a143a043a372a152a53253213210a2732130321032a7a253a0535021213032a7a573) = box27087_13_gram3_run0 :=
  box27087_13_gram3_run0_eq

def box27087_13_gram3 : Tree 12 := .close 18 0x10a3a143a043a372a152a53253213210a2732130321032a7a253a0535021213032a7a573
private theorem box27087_13_gram3_checked : box27087_13_gram3.checkToFrom row27087Orientation.signs (fun _ => false) box27087_13_gram2_left = true :=
  Tree.checkToFrom_close_eq box27087_13_gram3_run (by decide +kernel)

private def box27087_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_13_gram2_right.bind (run row27087Orientation.signs 6 0x924142314210321021303270))).map Grid.toRows)
private def box27087_13_gram4_run0 : Option (Grid 12) := box27087_13_gram4_run0Rows.map Grid.ofRows
private theorem box27087_13_gram4_run0_eq : (box27087_13_gram2_right.bind (run row27087Orientation.signs 6 0x924142314210321021303270)) = box27087_13_gram4_run0 := by decide +kernel

private theorem box27087_13_gram4_run : box27087_13_gram2_right.bind (run row27087Orientation.signs 6 0x924142314210321021303270) = box27087_13_gram4_run0 :=
  box27087_13_gram4_run0_eq

private def box27087_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_13_gram4_run0 0 0 0 7 (68808918571040) false).map Grid.toRows)
private def box27087_13_gram4_left : Option (Grid 12) := box27087_13_gram4_leftRows.map Grid.ofRows
private theorem box27087_13_gram4_left_eq : splitChild? row27087Orientation.signs box27087_13_gram4_run0 0 0 0 7 (68808918571040) false = box27087_13_gram4_left := by decide +kernel

private def box27087_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_13_gram4_run0 0 0 0 7 (68808918571040) true).map Grid.toRows)
private def box27087_13_gram4_right : Option (Grid 12) := box27087_13_gram4_rightRows.map Grid.ofRows
private theorem box27087_13_gram4_right_eq : splitChild? row27087Orientation.signs box27087_13_gram4_run0 0 0 0 7 (68808918571040) true = box27087_13_gram4_right := by decide +kernel

private def box27087_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_13_gram4_left.bind (run row27087Orientation.signs 11 0xa073a043a372a072703273203210a253532121303270))).map Grid.toRows)
private def box27087_13_gram5_run0 : Option (Grid 12) := box27087_13_gram5_run0Rows.map Grid.ofRows
private theorem box27087_13_gram5_run0_eq : (box27087_13_gram4_left.bind (run row27087Orientation.signs 11 0xa073a043a372a072703273203210a253532121303270)) = box27087_13_gram5_run0 := by decide +kernel

private theorem box27087_13_gram5_run : box27087_13_gram4_left.bind (run row27087Orientation.signs 11 0xa073a043a372a072703273203210a253532121303270) = box27087_13_gram5_run0 :=
  box27087_13_gram5_run0_eq

def box27087_13_gram5 : Tree 12 := .close 11 0xa073a043a372a072703273203210a253532121303270
private theorem box27087_13_gram5_checked : box27087_13_gram5.checkToFrom row27087Orientation.signs (fun _ => false) box27087_13_gram4_left = true :=
  Tree.checkToFrom_close_eq box27087_13_gram5_run (by decide +kernel)

private def box27087_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_13_gram4_right.bind (run row27087Orientation.signs 10 0x74a0a072a253a5303210a0725021213032707430))).map Grid.toRows)
private def box27087_13_gram6_run0 : Option (Grid 12) := box27087_13_gram6_run0Rows.map Grid.ofRows
private theorem box27087_13_gram6_run0_eq : (box27087_13_gram4_right.bind (run row27087Orientation.signs 10 0x74a0a072a253a5303210a0725021213032707430)) = box27087_13_gram6_run0 := by decide +kernel

private theorem box27087_13_gram6_run : box27087_13_gram4_right.bind (run row27087Orientation.signs 10 0x74a0a072a253a5303210a0725021213032707430) = box27087_13_gram6_run0 :=
  box27087_13_gram6_run0_eq

private def box27087_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_13_gram6_run0 0 0 3 7 (93328210768593) false).map Grid.toRows)
private def box27087_13_gram6_left : Option (Grid 12) := box27087_13_gram6_leftRows.map Grid.ofRows
private theorem box27087_13_gram6_left_eq : splitChild? row27087Orientation.signs box27087_13_gram6_run0 0 0 3 7 (93328210768593) false = box27087_13_gram6_left := by decide +kernel

private def box27087_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_13_gram6_run0 0 0 3 7 (93328210768593) true).map Grid.toRows)
private def box27087_13_gram6_right : Option (Grid 12) := box27087_13_gram6_rightRows.map Grid.ofRows
private theorem box27087_13_gram6_right_eq : splitChild? row27087Orientation.signs box27087_13_gram6_run0 0 0 3 7 (93328210768593) true = box27087_13_gram6_right := by decide +kernel

private def box27087_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_13_gram6_left.bind (run row27087Orientation.signs 3 0x70a4a0737430))).map Grid.toRows)
private def box27087_13_gram7_run0 : Option (Grid 12) := box27087_13_gram7_run0Rows.map Grid.ofRows
private theorem box27087_13_gram7_run0_eq : (box27087_13_gram6_left.bind (run row27087Orientation.signs 3 0x70a4a0737430)) = box27087_13_gram7_run0 := by decide +kernel

private theorem box27087_13_gram7_run : box27087_13_gram6_left.bind (run row27087Orientation.signs 3 0x70a4a0737430) = box27087_13_gram7_run0 :=
  box27087_13_gram7_run0_eq

def box27087_13_gram7 : Tree 12 := .close 3 0x70a4a0737430
private theorem box27087_13_gram7_checked : box27087_13_gram7.checkToFrom row27087Orientation.signs (fun _ => false) box27087_13_gram6_left = true :=
  Tree.checkToFrom_close_eq box27087_13_gram7_run (by decide +kernel)

private def box27087_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_13_gram6_right.bind (run row27087Orientation.signs 3 0x321021303270))).map Grid.toRows)
private def box27087_13_gram8_run0 : Option (Grid 12) := box27087_13_gram8_run0Rows.map Grid.ofRows
private theorem box27087_13_gram8_run0_eq : (box27087_13_gram6_right.bind (run row27087Orientation.signs 3 0x321021303270)) = box27087_13_gram8_run0 := by decide +kernel

private theorem box27087_13_gram8_run : box27087_13_gram6_right.bind (run row27087Orientation.signs 3 0x321021303270) = box27087_13_gram8_run0 :=
  box27087_13_gram8_run0_eq

private def box27087_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_13_gram8_run0 0 0 0 7 (89372231805396) false).map Grid.toRows)
private def box27087_13_gram8_left : Option (Grid 12) := box27087_13_gram8_leftRows.map Grid.ofRows
private theorem box27087_13_gram8_left_eq : splitChild? row27087Orientation.signs box27087_13_gram8_run0 0 0 0 7 (89372231805396) false = box27087_13_gram8_left := by decide +kernel

private def box27087_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_13_gram8_run0 0 0 0 7 (89372231805396) true).map Grid.toRows)
private def box27087_13_gram8_right : Option (Grid 12) := box27087_13_gram8_rightRows.map Grid.ofRows
private theorem box27087_13_gram8_right_eq : splitChild? row27087Orientation.signs box27087_13_gram8_run0 0 0 0 7 (89372231805396) true = box27087_13_gram8_right := by decide +kernel

private def box27087_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_13_gram8_left.bind (run row27087Orientation.signs 32 0x9281926182612130321061a8619882739162813286918291928192619621862121307320321061a8827381329281862121308620321061a460528132a140a13021308273a0738073a072827132707130))).map Grid.toRows)
private def box27087_13_gram9_run0 : Option (Grid 12) := box27087_13_gram9_run0Rows.map Grid.ofRows
private theorem box27087_13_gram9_run0_eq : (box27087_13_gram8_left.bind (run row27087Orientation.signs 32 0x9281926182612130321061a8619882739162813286918291928192619621862121307320321061a8827381329281862121308620321061a460528132a140a13021308273a0738073a072827132707130)) = box27087_13_gram9_run0 := by decide +kernel

private def box27087_13_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_13_gram9_run0.bind (run row27087Orientation.signs 8 0x9281926182612130321061a861988273))).map Grid.toRows)
private def box27087_13_gram9_run32 : Option (Grid 12) := box27087_13_gram9_run32Rows.map Grid.ofRows
private theorem box27087_13_gram9_run32_eq : (box27087_13_gram9_run0.bind (run row27087Orientation.signs 8 0x9281926182612130321061a861988273)) = box27087_13_gram9_run32 := by decide +kernel

private theorem box27087_13_gram9_run : box27087_13_gram8_left.bind (run row27087Orientation.signs 40 0x9281926182612130321061a8619882739162813286918291928192619621862121307320321061a8827381329281862121308620321061a460528132a140a13021308273a0738073a072827132707130) = box27087_13_gram9_run32 :=
  run_from_eq row27087Orientation.signs 32 8 0x9281926182612130321061a8619882739162813286918291928192619621862121307320321061a8827381329281862121308620321061a460528132a140a13021308273a0738073a072827132707130 box27087_13_gram9_run0_eq (box27087_13_gram9_run32_eq)

def box27087_13_gram9 : Tree 12 := .close 40 0x9281926182612130321061a8619882739162813286918291928192619621862121307320321061a8827381329281862121308620321061a460528132a140a13021308273a0738073a072827132707130
private theorem box27087_13_gram9_checked : box27087_13_gram9.checkToFrom row27087Orientation.signs (fun _ => false) box27087_13_gram8_left = true :=
  Tree.checkToFrom_close_eq box27087_13_gram9_run (by decide +kernel)

private def box27087_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_13_gram8_right.bind (run row27087Orientation.signs 14 0x7043742042a770a4a073a041a130742042a7a174a07274a074307130))).map Grid.toRows)
private def box27087_13_gram10_run0 : Option (Grid 12) := box27087_13_gram10_run0Rows.map Grid.ofRows
private theorem box27087_13_gram10_run0_eq : (box27087_13_gram8_right.bind (run row27087Orientation.signs 14 0x7043742042a770a4a073a041a130742042a7a174a07274a074307130)) = box27087_13_gram10_run0 := by decide +kernel

private theorem box27087_13_gram10_run : box27087_13_gram8_right.bind (run row27087Orientation.signs 14 0x7043742042a770a4a073a041a130742042a7a174a07274a074307130) = box27087_13_gram10_run0 :=
  box27087_13_gram10_run0_eq

def box27087_13_gram10 : Tree 12 := .close 14 0x7043742042a770a4a073a041a130742042a7a174a07274a074307130
private theorem box27087_13_gram10_checked : box27087_13_gram10.checkToFrom row27087Orientation.signs (fun _ => false) box27087_13_gram8_right = true :=
  Tree.checkToFrom_close_eq box27087_13_gram10_run (by decide +kernel)

def box27087_13_gram8 : Tree 12 := .split 3 0x321021303270 0 7 (89372231805396) box27087_13_gram9 box27087_13_gram10
private theorem box27087_13_gram8_checked : box27087_13_gram8.checkToFrom row27087Orientation.signs (fun _ => false) box27087_13_gram6_right = true :=
  Tree.checkToFrom_split_eq box27087_13_gram8_run box27087_13_gram8_left_eq box27087_13_gram8_right_eq box27087_13_gram9_checked box27087_13_gram10_checked

def box27087_13_gram6 : Tree 12 := .split 10 0x74a0a072a253a5303210a0725021213032707430 3 7 (93328210768593) box27087_13_gram7 box27087_13_gram8
private theorem box27087_13_gram6_checked : box27087_13_gram6.checkToFrom row27087Orientation.signs (fun _ => false) box27087_13_gram4_right = true :=
  Tree.checkToFrom_split_eq box27087_13_gram6_run box27087_13_gram6_left_eq box27087_13_gram6_right_eq box27087_13_gram7_checked box27087_13_gram8_checked

def box27087_13_gram4 : Tree 12 := .split 6 0x924142314210321021303270 0 7 (68808918571040) box27087_13_gram5 box27087_13_gram6
private theorem box27087_13_gram4_checked : box27087_13_gram4.checkToFrom row27087Orientation.signs (fun _ => false) box27087_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box27087_13_gram4_run box27087_13_gram4_left_eq box27087_13_gram4_right_eq box27087_13_gram5_checked box27087_13_gram6_checked

def box27087_13_gram2 : Tree 12 := .split 0 0x0 3 7 (71446237879838) box27087_13_gram3 box27087_13_gram4
private theorem box27087_13_gram2_checked : box27087_13_gram2.checkToFrom row27087Orientation.signs (fun _ => false) box27087_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box27087_13_gram2_run box27087_13_gram2_left_eq box27087_13_gram2_right_eq box27087_13_gram3_checked box27087_13_gram4_checked

private theorem box27087_13_gram11_run : box27087_13_gram1_right.bind (run row27087Orientation.signs 0 0x0) = box27087_13_gram1_right :=
  run_from_zero row27087Orientation.signs 0 box27087_13_gram1_right

private def box27087_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_13_gram1_right 0 0 3 7 (71446237879838) false).map Grid.toRows)
private def box27087_13_gram11_left : Option (Grid 12) := box27087_13_gram11_leftRows.map Grid.ofRows
private theorem box27087_13_gram11_left_eq : splitChild? row27087Orientation.signs box27087_13_gram1_right 0 0 3 7 (71446237879838) false = box27087_13_gram11_left := by decide +kernel

private def box27087_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_13_gram1_right 0 0 3 7 (71446237879838) true).map Grid.toRows)
private def box27087_13_gram11_right : Option (Grid 12) := box27087_13_gram11_rightRows.map Grid.ofRows
private theorem box27087_13_gram11_right_eq : splitChild? row27087Orientation.signs box27087_13_gram1_right 0 0 3 7 (71446237879838) true = box27087_13_gram11_right := by decide +kernel

private def box27087_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_13_gram11_left.bind (run row27087Orientation.signs 2 0x732032a7))).map Grid.toRows)
private def box27087_13_gram12_run0 : Option (Grid 12) := box27087_13_gram12_run0Rows.map Grid.ofRows
private theorem box27087_13_gram12_run0_eq : (box27087_13_gram11_left.bind (run row27087Orientation.signs 2 0x732032a7)) = box27087_13_gram12_run0 := by decide +kernel

private theorem box27087_13_gram12_run : box27087_13_gram11_left.bind (run row27087Orientation.signs 2 0x732032a7) = box27087_13_gram12_run0 :=
  box27087_13_gram12_run0_eq

def box27087_13_gram12 : Tree 12 := .close 2 0x732032a7
private theorem box27087_13_gram12_checked : box27087_13_gram12.checkToFrom row27087Orientation.signs (fun _ => false) box27087_13_gram11_left = true :=
  Tree.checkToFrom_close_eq box27087_13_gram12_run (by decide +kernel)

private def box27087_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_13_gram11_right.bind (run row27087Orientation.signs 5 0xa2533270a57370917130))).map Grid.toRows)
private def box27087_13_gram13_run0 : Option (Grid 12) := box27087_13_gram13_run0Rows.map Grid.ofRows
private theorem box27087_13_gram13_run0_eq : (box27087_13_gram11_right.bind (run row27087Orientation.signs 5 0xa2533270a57370917130)) = box27087_13_gram13_run0 := by decide +kernel

private theorem box27087_13_gram13_run : box27087_13_gram11_right.bind (run row27087Orientation.signs 5 0xa2533270a57370917130) = box27087_13_gram13_run0 :=
  box27087_13_gram13_run0_eq

private def box27087_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_13_gram13_run0 0 0 0 7 (148784743645885) false).map Grid.toRows)
private def box27087_13_gram13_left : Option (Grid 12) := box27087_13_gram13_leftRows.map Grid.ofRows
private theorem box27087_13_gram13_left_eq : splitChild? row27087Orientation.signs box27087_13_gram13_run0 0 0 0 7 (148784743645885) false = box27087_13_gram13_left := by decide +kernel

private def box27087_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_13_gram13_run0 0 0 0 7 (148784743645885) true).map Grid.toRows)
private def box27087_13_gram13_right : Option (Grid 12) := box27087_13_gram13_rightRows.map Grid.ofRows
private theorem box27087_13_gram13_right_eq : splitChild? row27087Orientation.signs box27087_13_gram13_run0 0 0 0 7 (148784743645885) true = box27087_13_gram13_right := by decide +kernel

private def box27087_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_13_gram13_left.bind (run row27087Orientation.signs 7 0xa140a041a130a072a25332707130))).map Grid.toRows)
private def box27087_13_gram14_run0 : Option (Grid 12) := box27087_13_gram14_run0Rows.map Grid.ofRows
private theorem box27087_13_gram14_run0_eq : (box27087_13_gram13_left.bind (run row27087Orientation.signs 7 0xa140a041a130a072a25332707130)) = box27087_13_gram14_run0 := by decide +kernel

private theorem box27087_13_gram14_run : box27087_13_gram13_left.bind (run row27087Orientation.signs 7 0xa140a041a130a072a25332707130) = box27087_13_gram14_run0 :=
  box27087_13_gram14_run0_eq

private def box27087_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_13_gram14_run0 0 0 3 7 (93328210768593) false).map Grid.toRows)
private def box27087_13_gram14_left : Option (Grid 12) := box27087_13_gram14_leftRows.map Grid.ofRows
private theorem box27087_13_gram14_left_eq : splitChild? row27087Orientation.signs box27087_13_gram14_run0 0 0 3 7 (93328210768593) false = box27087_13_gram14_left := by decide +kernel

private def box27087_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_13_gram14_run0 0 0 3 7 (93328210768593) true).map Grid.toRows)
private def box27087_13_gram14_right : Option (Grid 12) := box27087_13_gram14_rightRows.map Grid.ofRows
private theorem box27087_13_gram14_right_eq : splitChild? row27087Orientation.signs box27087_13_gram14_run0 0 0 3 7 (93328210768593) true = box27087_13_gram14_right := by decide +kernel

private def box27087_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_13_gram14_left.bind (run row27087Orientation.signs 2 0x71a47430))).map Grid.toRows)
private def box27087_13_gram15_run0 : Option (Grid 12) := box27087_13_gram15_run0Rows.map Grid.ofRows
private theorem box27087_13_gram15_run0_eq : (box27087_13_gram14_left.bind (run row27087Orientation.signs 2 0x71a47430)) = box27087_13_gram15_run0 := by decide +kernel

private theorem box27087_13_gram15_run : box27087_13_gram14_left.bind (run row27087Orientation.signs 2 0x71a47430) = box27087_13_gram15_run0 :=
  box27087_13_gram15_run0_eq

def box27087_13_gram15 : Tree 12 := .close 2 0x71a47430
private theorem box27087_13_gram15_checked : box27087_13_gram15.checkToFrom row27087Orientation.signs (fun _ => false) box27087_13_gram14_left = true :=
  Tree.checkToFrom_close_eq box27087_13_gram15_run (by decide +kernel)

private def box27087_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_13_gram14_right.bind (run row27087Orientation.signs 23 0xa074a0737043a072a0417041742042a7a174423174a03271a041218042a771a4a17482738073a253a57174307130))).map Grid.toRows)
private def box27087_13_gram16_run0 : Option (Grid 12) := box27087_13_gram16_run0Rows.map Grid.ofRows
private theorem box27087_13_gram16_run0_eq : (box27087_13_gram14_right.bind (run row27087Orientation.signs 23 0xa074a0737043a072a0417041742042a7a174423174a03271a041218042a771a4a17482738073a253a57174307130)) = box27087_13_gram16_run0 := by decide +kernel

private theorem box27087_13_gram16_run : box27087_13_gram14_right.bind (run row27087Orientation.signs 23 0xa074a0737043a072a0417041742042a7a174423174a03271a041218042a771a4a17482738073a253a57174307130) = box27087_13_gram16_run0 :=
  box27087_13_gram16_run0_eq

def box27087_13_gram16 : Tree 12 := .close 23 0xa074a0737043a072a0417041742042a7a174423174a03271a041218042a771a4a17482738073a253a57174307130
private theorem box27087_13_gram16_checked : box27087_13_gram16.checkToFrom row27087Orientation.signs (fun _ => false) box27087_13_gram14_right = true :=
  Tree.checkToFrom_close_eq box27087_13_gram16_run (by decide +kernel)

def box27087_13_gram14 : Tree 12 := .split 7 0xa140a041a130a072a25332707130 3 7 (93328210768593) box27087_13_gram15 box27087_13_gram16
private theorem box27087_13_gram14_checked : box27087_13_gram14.checkToFrom row27087Orientation.signs (fun _ => false) box27087_13_gram13_left = true :=
  Tree.checkToFrom_split_eq box27087_13_gram14_run box27087_13_gram14_left_eq box27087_13_gram14_right_eq box27087_13_gram15_checked box27087_13_gram16_checked

private def box27087_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_13_gram13_right.bind (run row27087Orientation.signs 32 0x5042504142315490218082708240324084305420541042a721a7a17480a3a07270919071507174907190428082708430741080a342838273a253a053a0727091978190718071507132707130))).map Grid.toRows)
private def box27087_13_gram17_run0 : Option (Grid 12) := box27087_13_gram17_run0Rows.map Grid.ofRows
private theorem box27087_13_gram17_run0_eq : (box27087_13_gram13_right.bind (run row27087Orientation.signs 32 0x5042504142315490218082708240324084305420541042a721a7a17480a3a07270919071507174907190428082708430741080a342838273a253a053a0727091978190718071507132707130)) = box27087_13_gram17_run0 := by decide +kernel

private def box27087_13_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_13_gram17_run0.bind (run row27087Orientation.signs 6 0x504250414231549021808270))).map Grid.toRows)
private def box27087_13_gram17_run32 : Option (Grid 12) := box27087_13_gram17_run32Rows.map Grid.ofRows
private theorem box27087_13_gram17_run32_eq : (box27087_13_gram17_run0.bind (run row27087Orientation.signs 6 0x504250414231549021808270)) = box27087_13_gram17_run32 := by decide +kernel

private theorem box27087_13_gram17_run : box27087_13_gram13_right.bind (run row27087Orientation.signs 38 0x5042504142315490218082708240324084305420541042a721a7a17480a3a07270919071507174907190428082708430741080a342838273a253a053a0727091978190718071507132707130) = box27087_13_gram17_run32 :=
  run_from_eq row27087Orientation.signs 32 6 0x5042504142315490218082708240324084305420541042a721a7a17480a3a07270919071507174907190428082708430741080a342838273a253a053a0727091978190718071507132707130 box27087_13_gram17_run0_eq (box27087_13_gram17_run32_eq)

def box27087_13_gram17 : Tree 12 := .close 38 0x5042504142315490218082708240324084305420541042a721a7a17480a3a07270919071507174907190428082708430741080a342838273a253a053a0727091978190718071507132707130
private theorem box27087_13_gram17_checked : box27087_13_gram17.checkToFrom row27087Orientation.signs (fun _ => false) box27087_13_gram13_right = true :=
  Tree.checkToFrom_close_eq box27087_13_gram17_run (by decide +kernel)

def box27087_13_gram13 : Tree 12 := .split 5 0xa2533270a57370917130 0 7 (148784743645885) box27087_13_gram14 box27087_13_gram17
private theorem box27087_13_gram13_checked : box27087_13_gram13.checkToFrom row27087Orientation.signs (fun _ => false) box27087_13_gram11_right = true :=
  Tree.checkToFrom_split_eq box27087_13_gram13_run box27087_13_gram13_left_eq box27087_13_gram13_right_eq box27087_13_gram14_checked box27087_13_gram17_checked

def box27087_13_gram11 : Tree 12 := .split 0 0x0 3 7 (71446237879838) box27087_13_gram12 box27087_13_gram13
private theorem box27087_13_gram11_checked : box27087_13_gram11.checkToFrom row27087Orientation.signs (fun _ => false) box27087_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box27087_13_gram11_run box27087_13_gram11_left_eq box27087_13_gram11_right_eq box27087_13_gram12_checked box27087_13_gram13_checked

def box27087_13_gram1 : Tree 12 := .split 0 0x0 0 7 (109935545039753) box27087_13_gram2 box27087_13_gram11
private theorem box27087_13_gram1_checked : box27087_13_gram1.checkToFrom row27087Orientation.signs (fun _ => false) box27087_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box27087_13_gram1_run box27087_13_gram1_left_eq box27087_13_gram1_right_eq box27087_13_gram2_checked box27087_13_gram11_checked

private def box27087_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_13_gram0_right.bind (run row27087Orientation.signs 4 0x6375a265a5737043))).map Grid.toRows)
private def box27087_13_gram18_run0 : Option (Grid 12) := box27087_13_gram18_run0Rows.map Grid.ofRows
private theorem box27087_13_gram18_run0_eq : (box27087_13_gram0_right.bind (run row27087Orientation.signs 4 0x6375a265a5737043)) = box27087_13_gram18_run0 := by decide +kernel

private theorem box27087_13_gram18_run : box27087_13_gram0_right.bind (run row27087Orientation.signs 4 0x6375a265a5737043) = box27087_13_gram18_run0 :=
  box27087_13_gram18_run0_eq

private def box27087_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_13_gram18_run0 0 0 0 7 (122892641994501) false).map Grid.toRows)
private def box27087_13_gram18_left : Option (Grid 12) := box27087_13_gram18_leftRows.map Grid.ofRows
private theorem box27087_13_gram18_left_eq : splitChild? row27087Orientation.signs box27087_13_gram18_run0 0 0 0 7 (122892641994501) false = box27087_13_gram18_left := by decide +kernel

private def box27087_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_13_gram18_run0 0 0 0 7 (122892641994501) true).map Grid.toRows)
private def box27087_13_gram18_right : Option (Grid 12) := box27087_13_gram18_rightRows.map Grid.ofRows
private theorem box27087_13_gram18_right_eq : splitChild? row27087Orientation.signs box27087_13_gram18_run0 0 0 0 7 (122892641994501) true = box27087_13_gram18_right := by decide +kernel

private def box27087_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_13_gram18_left.bind (run row27087Orientation.signs 4 0x3210213032709740))).map Grid.toRows)
private def box27087_13_gram19_run0 : Option (Grid 12) := box27087_13_gram19_run0Rows.map Grid.ofRows
private theorem box27087_13_gram19_run0_eq : (box27087_13_gram18_left.bind (run row27087Orientation.signs 4 0x3210213032709740)) = box27087_13_gram19_run0 := by decide +kernel

private theorem box27087_13_gram19_run : box27087_13_gram18_left.bind (run row27087Orientation.signs 4 0x3210213032709740) = box27087_13_gram19_run0 :=
  box27087_13_gram19_run0_eq

private def box27087_13_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_13_gram19_run0 0 0 0 7 (89113273408372) false).map Grid.toRows)
private def box27087_13_gram19_left : Option (Grid 12) := box27087_13_gram19_leftRows.map Grid.ofRows
private theorem box27087_13_gram19_left_eq : splitChild? row27087Orientation.signs box27087_13_gram19_run0 0 0 0 7 (89113273408372) false = box27087_13_gram19_left := by decide +kernel

private def box27087_13_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_13_gram19_run0 0 0 0 7 (89113273408372) true).map Grid.toRows)
private def box27087_13_gram19_right : Option (Grid 12) := box27087_13_gram19_rightRows.map Grid.ofRows
private theorem box27087_13_gram19_right_eq : splitChild? row27087Orientation.signs box27087_13_gram19_run0 0 0 0 7 (89113273408372) true = box27087_13_gram19_right := by decide +kernel

private def box27087_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_13_gram19_left.bind (run row27087Orientation.signs 4 0x7320321021303270))).map Grid.toRows)
private def box27087_13_gram20_run0 : Option (Grid 12) := box27087_13_gram20_run0Rows.map Grid.ofRows
private theorem box27087_13_gram20_run0_eq : (box27087_13_gram19_left.bind (run row27087Orientation.signs 4 0x7320321021303270)) = box27087_13_gram20_run0 := by decide +kernel

private theorem box27087_13_gram20_run : box27087_13_gram19_left.bind (run row27087Orientation.signs 4 0x7320321021303270) = box27087_13_gram20_run0 :=
  box27087_13_gram20_run0_eq

def box27087_13_gram20 : Tree 12 := .close 4 0x7320321021303270
private theorem box27087_13_gram20_checked : box27087_13_gram20.checkToFrom row27087Orientation.signs (fun _ => false) box27087_13_gram19_left = true :=
  Tree.checkToFrom_close_eq box27087_13_gram20_run (by decide +kernel)

private def box27087_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_13_gram19_right.bind (run row27087Orientation.signs 19 0x6320321021303210a140213032106052a041a140a1302130a17450a3a0729781327074307130))).map Grid.toRows)
private def box27087_13_gram21_run0 : Option (Grid 12) := box27087_13_gram21_run0Rows.map Grid.ofRows
private theorem box27087_13_gram21_run0_eq : (box27087_13_gram19_right.bind (run row27087Orientation.signs 19 0x6320321021303210a140213032106052a041a140a1302130a17450a3a0729781327074307130)) = box27087_13_gram21_run0 := by decide +kernel

private theorem box27087_13_gram21_run : box27087_13_gram19_right.bind (run row27087Orientation.signs 19 0x6320321021303210a140213032106052a041a140a1302130a17450a3a0729781327074307130) = box27087_13_gram21_run0 :=
  box27087_13_gram21_run0_eq

private def box27087_13_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_13_gram21_run0 0 0 3 7 (136099611551626) false).map Grid.toRows)
private def box27087_13_gram21_left : Option (Grid 12) := box27087_13_gram21_leftRows.map Grid.ofRows
private theorem box27087_13_gram21_left_eq : splitChild? row27087Orientation.signs box27087_13_gram21_run0 0 0 3 7 (136099611551626) false = box27087_13_gram21_left := by decide +kernel

private def box27087_13_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_13_gram21_run0 0 0 3 7 (136099611551626) true).map Grid.toRows)
private def box27087_13_gram21_right : Option (Grid 12) := box27087_13_gram21_rightRows.map Grid.ofRows
private theorem box27087_13_gram21_right_eq : splitChild? row27087Orientation.signs box27087_13_gram21_run0 0 0 3 7 (136099611551626) true = box27087_13_gram21_right := by decide +kernel

private def box27087_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_13_gram21_left.bind (run row27087Orientation.signs 17 0x61a892a6862161a896718621762161a8814386218430862061a78473827380737653))).map Grid.toRows)
private def box27087_13_gram22_run0 : Option (Grid 12) := box27087_13_gram22_run0Rows.map Grid.ofRows
private theorem box27087_13_gram22_run0_eq : (box27087_13_gram21_left.bind (run row27087Orientation.signs 17 0x61a892a6862161a896718621762161a8814386218430862061a78473827380737653)) = box27087_13_gram22_run0 := by decide +kernel

private theorem box27087_13_gram22_run : box27087_13_gram21_left.bind (run row27087Orientation.signs 17 0x61a892a6862161a896718621762161a8814386218430862061a78473827380737653) = box27087_13_gram22_run0 :=
  box27087_13_gram22_run0_eq

private def box27087_13_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_13_gram22_run0 0 0 0 7 (106002957701436) false).map Grid.toRows)
private def box27087_13_gram22_left : Option (Grid 12) := box27087_13_gram22_leftRows.map Grid.ofRows
private theorem box27087_13_gram22_left_eq : splitChild? row27087Orientation.signs box27087_13_gram22_run0 0 0 0 7 (106002957701436) false = box27087_13_gram22_left := by decide +kernel

private def box27087_13_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_13_gram22_run0 0 0 0 7 (106002957701436) true).map Grid.toRows)
private def box27087_13_gram22_right : Option (Grid 12) := box27087_13_gram22_rightRows.map Grid.ofRows
private theorem box27087_13_gram22_right_eq : splitChild? row27087Orientation.signs box27087_13_gram22_run0 0 0 0 7 (106002957701436) true = box27087_13_gram22_right := by decide +kernel

private def box27087_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_13_gram22_left.bind (run row27087Orientation.signs 21 0x2196617571949162978192819261962176a0213060a482738143a0729281647192718470327074307130))).map Grid.toRows)
private def box27087_13_gram23_run0 : Option (Grid 12) := box27087_13_gram23_run0Rows.map Grid.ofRows
private theorem box27087_13_gram23_run0_eq : (box27087_13_gram22_left.bind (run row27087Orientation.signs 21 0x2196617571949162978192819261962176a0213060a482738143a0729281647192718470327074307130)) = box27087_13_gram23_run0 := by decide +kernel

private theorem box27087_13_gram23_run : box27087_13_gram22_left.bind (run row27087Orientation.signs 21 0x2196617571949162978192819261962176a0213060a482738143a0729281647192718470327074307130) = box27087_13_gram23_run0 :=
  box27087_13_gram23_run0_eq

def box27087_13_gram23 : Tree 12 := .close 21 0x2196617571949162978192819261962176a0213060a482738143a0729281647192718470327074307130
private theorem box27087_13_gram23_checked : box27087_13_gram23.checkToFrom row27087Orientation.signs (fun _ => false) box27087_13_gram22_left = true :=
  Tree.checkToFrom_close_eq box27087_13_gram23_run (by decide +kernel)

private def box27087_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_13_gram22_right.bind (run row27087Orientation.signs 32 0x8610619861977653814363726072869196218621532186a076a084a082702130612061a860a480738143a072607276919781928164718621762184708270327074307130))).map Grid.toRows)
private def box27087_13_gram24_run0 : Option (Grid 12) := box27087_13_gram24_run0Rows.map Grid.ofRows
private theorem box27087_13_gram24_run0_eq : (box27087_13_gram22_right.bind (run row27087Orientation.signs 32 0x8610619861977653814363726072869196218621532186a076a084a082702130612061a860a480738143a072607276919781928164718621762184708270327074307130)) = box27087_13_gram24_run0 := by decide +kernel

private def box27087_13_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_13_gram24_run0.bind (run row27087Orientation.signs 2 0x86106198))).map Grid.toRows)
private def box27087_13_gram24_run32 : Option (Grid 12) := box27087_13_gram24_run32Rows.map Grid.ofRows
private theorem box27087_13_gram24_run32_eq : (box27087_13_gram24_run0.bind (run row27087Orientation.signs 2 0x86106198)) = box27087_13_gram24_run32 := by decide +kernel

private theorem box27087_13_gram24_run : box27087_13_gram22_right.bind (run row27087Orientation.signs 34 0x8610619861977653814363726072869196218621532186a076a084a082702130612061a860a480738143a072607276919781928164718621762184708270327074307130) = box27087_13_gram24_run32 :=
  run_from_eq row27087Orientation.signs 32 2 0x8610619861977653814363726072869196218621532186a076a084a082702130612061a860a480738143a072607276919781928164718621762184708270327074307130 box27087_13_gram24_run0_eq (box27087_13_gram24_run32_eq)

def box27087_13_gram24 : Tree 12 := .close 34 0x8610619861977653814363726072869196218621532186a076a084a082702130612061a860a480738143a072607276919781928164718621762184708270327074307130
private theorem box27087_13_gram24_checked : box27087_13_gram24.checkToFrom row27087Orientation.signs (fun _ => false) box27087_13_gram22_right = true :=
  Tree.checkToFrom_close_eq box27087_13_gram24_run (by decide +kernel)

def box27087_13_gram22 : Tree 12 := .split 17 0x61a892a6862161a896718621762161a8814386218430862061a78473827380737653 0 7 (106002957701436) box27087_13_gram23 box27087_13_gram24
private theorem box27087_13_gram22_checked : box27087_13_gram22.checkToFrom row27087Orientation.signs (fun _ => false) box27087_13_gram21_left = true :=
  Tree.checkToFrom_split_eq box27087_13_gram22_run box27087_13_gram22_left_eq box27087_13_gram22_right_eq box27087_13_gram23_checked box27087_13_gram24_checked

private def box27087_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_13_gram21_right.bind (run row27087Orientation.signs 2 0xa065a573))).map Grid.toRows)
private def box27087_13_gram25_run0 : Option (Grid 12) := box27087_13_gram25_run0Rows.map Grid.ofRows
private theorem box27087_13_gram25_run0_eq : (box27087_13_gram21_right.bind (run row27087Orientation.signs 2 0xa065a573)) = box27087_13_gram25_run0 := by decide +kernel

private theorem box27087_13_gram25_run : box27087_13_gram21_right.bind (run row27087Orientation.signs 2 0xa065a573) = box27087_13_gram25_run0 :=
  box27087_13_gram25_run0_eq

def box27087_13_gram25 : Tree 12 := .close 2 0xa065a573
private theorem box27087_13_gram25_checked : box27087_13_gram25.checkToFrom row27087Orientation.signs (fun _ => false) box27087_13_gram21_right = true :=
  Tree.checkToFrom_close_eq box27087_13_gram25_run (by decide +kernel)

def box27087_13_gram21 : Tree 12 := .split 19 0x6320321021303210a140213032106052a041a140a1302130a17450a3a0729781327074307130 3 7 (136099611551626) box27087_13_gram22 box27087_13_gram25
private theorem box27087_13_gram21_checked : box27087_13_gram21.checkToFrom row27087Orientation.signs (fun _ => false) box27087_13_gram19_right = true :=
  Tree.checkToFrom_split_eq box27087_13_gram21_run box27087_13_gram21_left_eq box27087_13_gram21_right_eq box27087_13_gram22_checked box27087_13_gram25_checked

def box27087_13_gram19 : Tree 12 := .split 4 0x3210213032709740 0 7 (89113273408372) box27087_13_gram20 box27087_13_gram21
private theorem box27087_13_gram19_checked : box27087_13_gram19.checkToFrom row27087Orientation.signs (fun _ => false) box27087_13_gram18_left = true :=
  Tree.checkToFrom_split_eq box27087_13_gram19_run box27087_13_gram19_left_eq box27087_13_gram19_right_eq box27087_13_gram20_checked box27087_13_gram21_checked

private def box27087_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_13_gram18_right.bind (run row27087Orientation.signs 3 0x607270918071))).map Grid.toRows)
private def box27087_13_gram26_run0 : Option (Grid 12) := box27087_13_gram26_run0Rows.map Grid.ofRows
private theorem box27087_13_gram26_run0_eq : (box27087_13_gram18_right.bind (run row27087Orientation.signs 3 0x607270918071)) = box27087_13_gram26_run0 := by decide +kernel

private theorem box27087_13_gram26_run : box27087_13_gram18_right.bind (run row27087Orientation.signs 3 0x607270918071) = box27087_13_gram26_run0 :=
  box27087_13_gram26_run0_eq

private def box27087_13_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_13_gram26_run0 0 0 0 7 (153960679711340) false).map Grid.toRows)
private def box27087_13_gram26_left : Option (Grid 12) := box27087_13_gram26_leftRows.map Grid.ofRows
private theorem box27087_13_gram26_left_eq : splitChild? row27087Orientation.signs box27087_13_gram26_run0 0 0 0 7 (153960679711340) false = box27087_13_gram26_left := by decide +kernel

private def box27087_13_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_13_gram26_run0 0 0 0 7 (153960679711340) true).map Grid.toRows)
private def box27087_13_gram26_right : Option (Grid 12) := box27087_13_gram26_rightRows.map Grid.ofRows
private theorem box27087_13_gram26_right_eq : splitChild? row27087Orientation.signs box27087_13_gram26_run0 0 0 0 7 (153960679711340) true = box27087_13_gram26_right := by decide +kernel

private def box27087_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_13_gram26_left.bind (run row27087Orientation.signs 32 0x742042a6a276765364a06450635060a465a360726471a3415341a041504176a06350a540541061a760a4a1747653647174a054a0635061a7508785a365a376538043a3415341a041504184a054a0635054105087a17485a365a380436052a571a3415341504184a074a054a0a1406320605254a1a571a0413270a140a130a17480a350a3a072857154715071734174307130))).map Grid.toRows)
private def box27087_13_gram27_run0 : Option (Grid 12) := box27087_13_gram27_run0Rows.map Grid.ofRows
private theorem box27087_13_gram27_run0_eq : (box27087_13_gram26_left.bind (run row27087Orientation.signs 32 0x742042a6a276765364a06450635060a465a360726471a3415341a041504176a06350a540541061a760a4a1747653647174a054a0635061a7508785a365a376538043a3415341a041504184a054a0635054105087a17485a365a380436052a571a3415341504184a074a054a0a1406320605254a1a571a0413270a140a130a17480a350a3a072857154715071734174307130)) = box27087_13_gram27_run0 := by decide +kernel

private def box27087_13_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_13_gram27_run0.bind (run row27087Orientation.signs 32 0x742042a6a276765364a06450635060a465a360726471a3415341a041504176a06350a540541061a760a4a1747653647174a054a0635061a7508785a365a376538043a3415341a041504184a054a063505410))).map Grid.toRows)
private def box27087_13_gram27_run32 : Option (Grid 12) := box27087_13_gram27_run32Rows.map Grid.ofRows
private theorem box27087_13_gram27_run32_eq : (box27087_13_gram27_run0.bind (run row27087Orientation.signs 32 0x742042a6a276765364a06450635060a465a360726471a3415341a041504176a06350a540541061a760a4a1747653647174a054a0635061a7508785a365a376538043a3415341a041504184a054a063505410)) = box27087_13_gram27_run32 := by decide +kernel

private def box27087_13_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_13_gram27_run32.bind (run row27087Orientation.signs 9 0x742042a6a276765364a06450635060a465a3))).map Grid.toRows)
private def box27087_13_gram27_run64 : Option (Grid 12) := box27087_13_gram27_run64Rows.map Grid.ofRows
private theorem box27087_13_gram27_run64_eq : (box27087_13_gram27_run32.bind (run row27087Orientation.signs 9 0x742042a6a276765364a06450635060a465a3)) = box27087_13_gram27_run64 := by decide +kernel

private theorem box27087_13_gram27_run : box27087_13_gram26_left.bind (run row27087Orientation.signs 73 0x742042a6a276765364a06450635060a465a360726471a3415341a041504176a06350a540541061a760a4a1747653647174a054a0635061a7508785a365a376538043a3415341a041504184a054a0635054105087a17485a365a380436052a571a3415341504184a074a054a0a1406320605254a1a571a0413270a140a130a17480a350a3a072857154715071734174307130) = box27087_13_gram27_run64 :=
  run_from_eq row27087Orientation.signs 32 41 0x742042a6a276765364a06450635060a465a360726471a3415341a041504176a06350a540541061a760a4a1747653647174a054a0635061a7508785a365a376538043a3415341a041504184a054a0635054105087a17485a365a380436052a571a3415341504184a074a054a0a1406320605254a1a571a0413270a140a130a17480a350a3a072857154715071734174307130 box27087_13_gram27_run0_eq (run_from_eq row27087Orientation.signs 32 9 0x742042a6a276765364a06450635060a465a360726471a3415341a041504176a06350a540541061a760a4a1747653647174a054a0635061a7508785a365a376538043a3415341a041504184a054a063505410 box27087_13_gram27_run32_eq (box27087_13_gram27_run64_eq))

def box27087_13_gram27 : Tree 12 := .close 73 0x742042a6a276765364a06450635060a465a360726471a3415341a041504176a06350a540541061a760a4a1747653647174a054a0635061a7508785a365a376538043a3415341a041504184a054a0635054105087a17485a365a380436052a571a3415341504184a074a054a0a1406320605254a1a571a0413270a140a130a17480a350a3a072857154715071734174307130
private theorem box27087_13_gram27_checked : box27087_13_gram27.checkToFrom row27087Orientation.signs (fun _ => false) box27087_13_gram26_left = true :=
  Tree.checkToFrom_close_eq box27087_13_gram27_run (by decide +kernel)

private def box27087_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_13_gram26_right.bind (run row27087Orientation.signs 8 0xa074a053a07250717041743171307410))).map Grid.toRows)
private def box27087_13_gram28_run0 : Option (Grid 12) := box27087_13_gram28_run0Rows.map Grid.ofRows
private theorem box27087_13_gram28_run0_eq : (box27087_13_gram26_right.bind (run row27087Orientation.signs 8 0xa074a053a07250717041743171307410)) = box27087_13_gram28_run0 := by decide +kernel

private theorem box27087_13_gram28_run : box27087_13_gram26_right.bind (run row27087Orientation.signs 8 0xa074a053a07250717041743171307410) = box27087_13_gram28_run0 :=
  box27087_13_gram28_run0_eq

def box27087_13_gram28 : Tree 12 := .close 8 0xa074a053a07250717041743171307410
private theorem box27087_13_gram28_checked : box27087_13_gram28.checkToFrom row27087Orientation.signs (fun _ => false) box27087_13_gram26_right = true :=
  Tree.checkToFrom_close_eq box27087_13_gram28_run (by decide +kernel)

def box27087_13_gram26 : Tree 12 := .split 3 0x607270918071 0 7 (153960679711340) box27087_13_gram27 box27087_13_gram28
private theorem box27087_13_gram26_checked : box27087_13_gram26.checkToFrom row27087Orientation.signs (fun _ => false) box27087_13_gram18_right = true :=
  Tree.checkToFrom_split_eq box27087_13_gram26_run box27087_13_gram26_left_eq box27087_13_gram26_right_eq box27087_13_gram27_checked box27087_13_gram28_checked

def box27087_13_gram18 : Tree 12 := .split 4 0x6375a265a5737043 0 7 (122892641994501) box27087_13_gram19 box27087_13_gram26
private theorem box27087_13_gram18_checked : box27087_13_gram18.checkToFrom row27087Orientation.signs (fun _ => false) box27087_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box27087_13_gram18_run box27087_13_gram18_left_eq box27087_13_gram18_right_eq box27087_13_gram19_checked box27087_13_gram26_checked

def box27087_13_gram0 : Tree 12 := .split 7 0xa2533210a0436152827190412150 3 7 (115210183657349) box27087_13_gram1 box27087_13_gram18
private theorem box27087_13_gram0_checked : box27087_13_gram0.checkToFrom row27087Orientation.signs (fun _ => false) box27087_13_start = true :=
  Tree.checkToFrom_split_eq box27087_13_gram0_run box27087_13_gram0_left_eq box27087_13_gram0_right_eq box27087_13_gram1_checked box27087_13_gram18_checked

def box27087_13 : CoherenceTree 12 := .box box27087_13_gram0

theorem box27087_13_checked : box27087_13.withAngles row27087Pattern row27087Orientation.signs row27087Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27087Pattern) (s := row27087Orientation.signs) (cuts := row27087Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box27087_13_gram0)
    box27087_13_start_eq box27087_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
