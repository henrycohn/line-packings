module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part27.Row35120Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part27.Row35120Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 35120 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box35120_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row35120Pattern row35120Cuts (194647598996347, 195077464062342)))).map Grid.toRows)
private def box35120_1_start : Option (Grid 11) := box35120_1_startRows.map Grid.ofRows
private theorem box35120_1_start_eq : (some (angleStart row35120Pattern row35120Cuts (194647598996347, 195077464062342))) = box35120_1_start := by decide +kernel

private def box35120_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_start.bind (run row35120Orientation.signs 8 0x32106385618595839183803121303210))).map Grid.toRows)
private def box35120_1_gram0_run0 : Option (Grid 11) := box35120_1_gram0_run0Rows.map Grid.ofRows
private theorem box35120_1_gram0_run0_eq : (box35120_1_start.bind (run row35120Orientation.signs 8 0x32106385618595839183803121303210)) = box35120_1_gram0_run0 := by decide +kernel

private theorem box35120_1_gram0_run : box35120_1_start.bind (run row35120Orientation.signs 8 0x32106385618595839183803121303210) = box35120_1_gram0_run0 :=
  box35120_1_gram0_run0_eq

private def box35120_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_1_gram0_run0 0 0 0 7 (91405350363414) false).map Grid.toRows)
private def box35120_1_gram0_left : Option (Grid 11) := box35120_1_gram0_leftRows.map Grid.ofRows
private theorem box35120_1_gram0_left_eq : splitChild? row35120Orientation.signs box35120_1_gram0_run0 0 0 0 7 (91405350363414) false = box35120_1_gram0_left := by decide +kernel

private def box35120_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_1_gram0_run0 0 0 0 7 (91405350363414) true).map Grid.toRows)
private def box35120_1_gram0_right : Option (Grid 11) := box35120_1_gram0_rightRows.map Grid.ofRows
private theorem box35120_1_gram0_right_eq : splitChild? row35120Orientation.signs box35120_1_gram0_run0 0 0 0 7 (91405350363414) true = box35120_1_gram0_right := by decide +kernel

private def box35120_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram0_left.bind (run row35120Orientation.signs 1 0x7184))).map Grid.toRows)
private def box35120_1_gram1_run0 : Option (Grid 11) := box35120_1_gram1_run0Rows.map Grid.ofRows
private theorem box35120_1_gram1_run0_eq : (box35120_1_gram0_left.bind (run row35120Orientation.signs 1 0x7184)) = box35120_1_gram1_run0 := by decide +kernel

private theorem box35120_1_gram1_run : box35120_1_gram0_left.bind (run row35120Orientation.signs 1 0x7184) = box35120_1_gram1_run0 :=
  box35120_1_gram1_run0_eq

private def box35120_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_1_gram1_run0 0 0 3 7 (94845968407414) false).map Grid.toRows)
private def box35120_1_gram1_left : Option (Grid 11) := box35120_1_gram1_leftRows.map Grid.ofRows
private theorem box35120_1_gram1_left_eq : splitChild? row35120Orientation.signs box35120_1_gram1_run0 0 0 3 7 (94845968407414) false = box35120_1_gram1_left := by decide +kernel

private def box35120_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_1_gram1_run0 0 0 3 7 (94845968407414) true).map Grid.toRows)
private def box35120_1_gram1_right : Option (Grid 11) := box35120_1_gram1_rightRows.map Grid.ofRows
private theorem box35120_1_gram1_right_eq : splitChild? row35120Orientation.signs box35120_1_gram1_run0 0 0 3 7 (94845968407414) true = box35120_1_gram1_right := by decide +kernel

private theorem box35120_1_gram2_run : box35120_1_gram1_left.bind (run row35120Orientation.signs 0 0x0) = box35120_1_gram1_left :=
  run_from_zero row35120Orientation.signs 0 box35120_1_gram1_left

private def box35120_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_1_gram1_left 0 0 0 7 (39569293513950) false).map Grid.toRows)
private def box35120_1_gram2_left : Option (Grid 11) := box35120_1_gram2_leftRows.map Grid.ofRows
private theorem box35120_1_gram2_left_eq : splitChild? row35120Orientation.signs box35120_1_gram1_left 0 0 0 7 (39569293513950) false = box35120_1_gram2_left := by decide +kernel

private def box35120_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_1_gram1_left 0 0 0 7 (39569293513950) true).map Grid.toRows)
private def box35120_1_gram2_right : Option (Grid 11) := box35120_1_gram2_rightRows.map Grid.ofRows
private theorem box35120_1_gram2_right_eq : splitChild? row35120Orientation.signs box35120_1_gram1_left 0 0 0 7 (39569293513950) true = box35120_1_gram2_right := by decide +kernel

private def box35120_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram2_left.bind (run row35120Orientation.signs 8 0x90a4a062a28182718251213032106097a194a8937653a031327091702130632073106097a394a19471847653758184719470437032707130))).map Grid.toRows)
private def box35120_1_gram3_run0 : Option (Grid 11) := box35120_1_gram3_run0Rows.map Grid.ofRows
private theorem box35120_1_gram3_run0_eq : (box35120_1_gram2_left.bind (run row35120Orientation.signs 8 0x90a4a062a28182718251213032106097a194a8937653a031327091702130632073106097a394a19471847653758184719470437032707130)) = box35120_1_gram3_run0 := by decide +kernel

private def box35120_1_gram3_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram3_run0.bind (run row35120Orientation.signs 8 0x90a4a062a28182718251213032106097a194a8937653a031327091702130632073106097a394a194))).map Grid.toRows)
private def box35120_1_gram3_run8 : Option (Grid 11) := box35120_1_gram3_run8Rows.map Grid.ofRows
private theorem box35120_1_gram3_run8_eq : (box35120_1_gram3_run0.bind (run row35120Orientation.signs 8 0x90a4a062a28182718251213032106097a194a8937653a031327091702130632073106097a394a194)) = box35120_1_gram3_run8 := by decide +kernel

private def box35120_1_gram3_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram3_run8.bind (run row35120Orientation.signs 8 0x90a4a062a28182718251213032106097a194a8937653a031))).map Grid.toRows)
private def box35120_1_gram3_run16 : Option (Grid 11) := box35120_1_gram3_run16Rows.map Grid.ofRows
private theorem box35120_1_gram3_run16_eq : (box35120_1_gram3_run8.bind (run row35120Orientation.signs 8 0x90a4a062a28182718251213032106097a194a8937653a031)) = box35120_1_gram3_run16 := by decide +kernel

private def box35120_1_gram3_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram3_run16.bind (run row35120Orientation.signs 4 0x90a4a062a2818271))).map Grid.toRows)
private def box35120_1_gram3_run24 : Option (Grid 11) := box35120_1_gram3_run24Rows.map Grid.ofRows
private theorem box35120_1_gram3_run24_eq : (box35120_1_gram3_run16.bind (run row35120Orientation.signs 4 0x90a4a062a2818271)) = box35120_1_gram3_run24 := by decide +kernel

private theorem box35120_1_gram3_run : box35120_1_gram2_left.bind (run row35120Orientation.signs 28 0x90a4a062a28182718251213032106097a194a8937653a031327091702130632073106097a394a19471847653758184719470437032707130) = box35120_1_gram3_run24 :=
  run_from_eq row35120Orientation.signs 8 20 0x90a4a062a28182718251213032106097a194a8937653a031327091702130632073106097a394a19471847653758184719470437032707130 box35120_1_gram3_run0_eq (run_from_eq row35120Orientation.signs 8 12 0x90a4a062a28182718251213032106097a194a8937653a031327091702130632073106097a394a194 box35120_1_gram3_run8_eq (run_from_eq row35120Orientation.signs 8 4 0x90a4a062a28182718251213032106097a194a8937653a031 box35120_1_gram3_run16_eq (box35120_1_gram3_run24_eq)))

def box35120_1_gram3 : Tree 11 := .close 28 0x90a4a062a28182718251213032106097a194a8937653a031327091702130632073106097a394a19471847653758184719470437032707130
private theorem box35120_1_gram3_checked : box35120_1_gram3.checkToFrom row35120Orientation.signs (fun _ => false) box35120_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box35120_1_gram3_run (by decide +kernel)

private def box35120_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram2_right.bind (run row35120Orientation.signs 8 0x64a996706097765375816320947032707130))).map Grid.toRows)
private def box35120_1_gram4_run0 : Option (Grid 11) := box35120_1_gram4_run0Rows.map Grid.ofRows
private theorem box35120_1_gram4_run0_eq : (box35120_1_gram2_right.bind (run row35120Orientation.signs 8 0x64a996706097765375816320947032707130)) = box35120_1_gram4_run0 := by decide +kernel

private def box35120_1_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram4_run0.bind (run row35120Orientation.signs 1 0x64a9))).map Grid.toRows)
private def box35120_1_gram4_run8 : Option (Grid 11) := box35120_1_gram4_run8Rows.map Grid.ofRows
private theorem box35120_1_gram4_run8_eq : (box35120_1_gram4_run0.bind (run row35120Orientation.signs 1 0x64a9)) = box35120_1_gram4_run8 := by decide +kernel

private theorem box35120_1_gram4_run : box35120_1_gram2_right.bind (run row35120Orientation.signs 9 0x64a996706097765375816320947032707130) = box35120_1_gram4_run8 :=
  run_from_eq row35120Orientation.signs 8 1 0x64a996706097765375816320947032707130 box35120_1_gram4_run0_eq (box35120_1_gram4_run8_eq)

private def box35120_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_1_gram4_run8 0 0 3 7 (44730220579950) false).map Grid.toRows)
private def box35120_1_gram4_left : Option (Grid 11) := box35120_1_gram4_leftRows.map Grid.ofRows
private theorem box35120_1_gram4_left_eq : splitChild? row35120Orientation.signs box35120_1_gram4_run8 0 0 3 7 (44730220579950) false = box35120_1_gram4_left := by decide +kernel

private def box35120_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_1_gram4_run8 0 0 3 7 (44730220579950) true).map Grid.toRows)
private def box35120_1_gram4_right : Option (Grid 11) := box35120_1_gram4_rightRows.map Grid.ofRows
private theorem box35120_1_gram4_right_eq : splitChild? row35120Orientation.signs box35120_1_gram4_run8 0 0 3 7 (44730220579950) true = box35120_1_gram4_right := by decide +kernel

private def box35120_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram4_left.bind (run row35120Orientation.signs 8 0x709696a4765396709470647063707620609775839073765375817130))).map Grid.toRows)
private def box35120_1_gram5_run0 : Option (Grid 11) := box35120_1_gram5_run0Rows.map Grid.ofRows
private theorem box35120_1_gram5_run0_eq : (box35120_1_gram4_left.bind (run row35120Orientation.signs 8 0x709696a4765396709470647063707620609775839073765375817130)) = box35120_1_gram5_run0 := by decide +kernel

private def box35120_1_gram5_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram5_run0.bind (run row35120Orientation.signs 6 0x709696a47653967094706470))).map Grid.toRows)
private def box35120_1_gram5_run8 : Option (Grid 11) := box35120_1_gram5_run8Rows.map Grid.ofRows
private theorem box35120_1_gram5_run8_eq : (box35120_1_gram5_run0.bind (run row35120Orientation.signs 6 0x709696a47653967094706470)) = box35120_1_gram5_run8 := by decide +kernel

private theorem box35120_1_gram5_run : box35120_1_gram4_left.bind (run row35120Orientation.signs 14 0x709696a4765396709470647063707620609775839073765375817130) = box35120_1_gram5_run8 :=
  run_from_eq row35120Orientation.signs 8 6 0x709696a4765396709470647063707620609775839073765375817130 box35120_1_gram5_run0_eq (box35120_1_gram5_run8_eq)

def box35120_1_gram5 : Tree 11 := .close 14 0x709696a4765396709470647063707620609775839073765375817130
private theorem box35120_1_gram5_checked : box35120_1_gram5.checkToFrom row35120Orientation.signs (fun _ => false) box35120_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box35120_1_gram5_run (by decide +kernel)

private def box35120_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram4_right.bind (run row35120Orientation.signs 8 0x96a496706470762064a9609740819670847076206097978390738073))).map Grid.toRows)
private def box35120_1_gram6_run0 : Option (Grid 11) := box35120_1_gram6_run0Rows.map Grid.ofRows
private theorem box35120_1_gram6_run0_eq : (box35120_1_gram4_right.bind (run row35120Orientation.signs 8 0x96a496706470762064a9609740819670847076206097978390738073)) = box35120_1_gram6_run0 := by decide +kernel

private def box35120_1_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram6_run0.bind (run row35120Orientation.signs 6 0x96a496706470762064a96097))).map Grid.toRows)
private def box35120_1_gram6_run8 : Option (Grid 11) := box35120_1_gram6_run8Rows.map Grid.ofRows
private theorem box35120_1_gram6_run8_eq : (box35120_1_gram6_run0.bind (run row35120Orientation.signs 6 0x96a496706470762064a96097)) = box35120_1_gram6_run8 := by decide +kernel

private theorem box35120_1_gram6_run : box35120_1_gram4_right.bind (run row35120Orientation.signs 14 0x96a496706470762064a9609740819670847076206097978390738073) = box35120_1_gram6_run8 :=
  run_from_eq row35120Orientation.signs 8 6 0x96a496706470762064a9609740819670847076206097978390738073 box35120_1_gram6_run0_eq (box35120_1_gram6_run8_eq)

def box35120_1_gram6 : Tree 11 := .close 14 0x96a496706470762064a9609740819670847076206097978390738073
private theorem box35120_1_gram6_checked : box35120_1_gram6.checkToFrom row35120Orientation.signs (fun _ => false) box35120_1_gram4_right = true :=
  Tree.checkToFrom_close_eq box35120_1_gram6_run (by decide +kernel)

def box35120_1_gram4 : Tree 11 := .split 9 0x64a996706097765375816320947032707130 3 7 (44730220579950) box35120_1_gram5 box35120_1_gram6
private theorem box35120_1_gram4_checked : box35120_1_gram4.checkToFrom row35120Orientation.signs (fun _ => false) box35120_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box35120_1_gram4_run box35120_1_gram4_left_eq box35120_1_gram4_right_eq box35120_1_gram5_checked box35120_1_gram6_checked

def box35120_1_gram2 : Tree 11 := .split 0 0x0 0 7 (39569293513950) box35120_1_gram3 box35120_1_gram4
private theorem box35120_1_gram2_checked : box35120_1_gram2.checkToFrom row35120Orientation.signs (fun _ => false) box35120_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box35120_1_gram2_run box35120_1_gram2_left_eq box35120_1_gram2_right_eq box35120_1_gram3_checked box35120_1_gram4_checked

private def box35120_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram1_right.bind (run row35120Orientation.signs 8 0x431040a990a4a0624381a2814081a041602194808470437021303210a194827380737032408191809470847032702130732032108073703221307320321021303270))).map Grid.toRows)
private def box35120_1_gram7_run0 : Option (Grid 11) := box35120_1_gram7_run0Rows.map Grid.ofRows
private theorem box35120_1_gram7_run0_eq : (box35120_1_gram1_right.bind (run row35120Orientation.signs 8 0x431040a990a4a0624381a2814081a041602194808470437021303210a194827380737032408191809470847032702130732032108073703221307320321021303270)) = box35120_1_gram7_run0 := by decide +kernel

private def box35120_1_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram7_run0.bind (run row35120Orientation.signs 8 0x431040a990a4a0624381a2814081a041602194808470437021303210a1948273807370324081918094708470327021307320))).map Grid.toRows)
private def box35120_1_gram7_run8 : Option (Grid 11) := box35120_1_gram7_run8Rows.map Grid.ofRows
private theorem box35120_1_gram7_run8_eq : (box35120_1_gram7_run0.bind (run row35120Orientation.signs 8 0x431040a990a4a0624381a2814081a041602194808470437021303210a1948273807370324081918094708470327021307320)) = box35120_1_gram7_run8 := by decide +kernel

private def box35120_1_gram7_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram7_run8.bind (run row35120Orientation.signs 8 0x431040a990a4a0624381a2814081a041602194808470437021303210a19482738073))).map Grid.toRows)
private def box35120_1_gram7_run16 : Option (Grid 11) := box35120_1_gram7_run16Rows.map Grid.ofRows
private theorem box35120_1_gram7_run16_eq : (box35120_1_gram7_run8.bind (run row35120Orientation.signs 8 0x431040a990a4a0624381a2814081a041602194808470437021303210a19482738073)) = box35120_1_gram7_run16 := by decide +kernel

private def box35120_1_gram7_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram7_run16.bind (run row35120Orientation.signs 8 0x431040a990a4a0624381a2814081a0416021))).map Grid.toRows)
private def box35120_1_gram7_run24 : Option (Grid 11) := box35120_1_gram7_run24Rows.map Grid.ofRows
private theorem box35120_1_gram7_run24_eq : (box35120_1_gram7_run16.bind (run row35120Orientation.signs 8 0x431040a990a4a0624381a2814081a0416021)) = box35120_1_gram7_run24 := by decide +kernel

private def box35120_1_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram7_run24.bind (run row35120Orientation.signs 1 0x4310))).map Grid.toRows)
private def box35120_1_gram7_run32 : Option (Grid 11) := box35120_1_gram7_run32Rows.map Grid.ofRows
private theorem box35120_1_gram7_run32_eq : (box35120_1_gram7_run24.bind (run row35120Orientation.signs 1 0x4310)) = box35120_1_gram7_run32 := by decide +kernel

private theorem box35120_1_gram7_run : box35120_1_gram1_right.bind (run row35120Orientation.signs 33 0x431040a990a4a0624381a2814081a041602194808470437021303210a194827380737032408191809470847032702130732032108073703221307320321021303270) = box35120_1_gram7_run32 :=
  run_from_eq row35120Orientation.signs 8 25 0x431040a990a4a0624381a2814081a041602194808470437021303210a194827380737032408191809470847032702130732032108073703221307320321021303270 box35120_1_gram7_run0_eq (run_from_eq row35120Orientation.signs 8 17 0x431040a990a4a0624381a2814081a041602194808470437021303210a1948273807370324081918094708470327021307320 box35120_1_gram7_run8_eq (run_from_eq row35120Orientation.signs 8 9 0x431040a990a4a0624381a2814081a041602194808470437021303210a19482738073 box35120_1_gram7_run16_eq (run_from_eq row35120Orientation.signs 8 1 0x431040a990a4a0624381a2814081a0416021 box35120_1_gram7_run24_eq (box35120_1_gram7_run32_eq))))

def box35120_1_gram7 : Tree 11 := .close 33 0x431040a990a4a0624381a2814081a041602194808470437021303210a194827380737032408191809470847032702130732032108073703221307320321021303270
private theorem box35120_1_gram7_checked : box35120_1_gram7.checkToFrom row35120Orientation.signs (fun _ => false) box35120_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box35120_1_gram7_run (by decide +kernel)

def box35120_1_gram1 : Tree 11 := .split 1 0x7184 3 7 (94845968407414) box35120_1_gram2 box35120_1_gram7
private theorem box35120_1_gram1_checked : box35120_1_gram1.checkToFrom row35120Orientation.signs (fun _ => false) box35120_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box35120_1_gram1_run box35120_1_gram1_left_eq box35120_1_gram1_right_eq box35120_1_gram2_checked box35120_1_gram7_checked

private def box35120_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram0_right.bind (run row35120Orientation.signs 1 0x6072))).map Grid.toRows)
private def box35120_1_gram8_run0 : Option (Grid 11) := box35120_1_gram8_run0Rows.map Grid.ofRows
private theorem box35120_1_gram8_run0_eq : (box35120_1_gram0_right.bind (run row35120Orientation.signs 1 0x6072)) = box35120_1_gram8_run0 := by decide +kernel

private theorem box35120_1_gram8_run : box35120_1_gram0_right.bind (run row35120Orientation.signs 1 0x6072) = box35120_1_gram8_run0 :=
  box35120_1_gram8_run0_eq

private def box35120_1_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_1_gram8_run0 0 0 3 7 (94845968407414) false).map Grid.toRows)
private def box35120_1_gram8_left : Option (Grid 11) := box35120_1_gram8_leftRows.map Grid.ofRows
private theorem box35120_1_gram8_left_eq : splitChild? row35120Orientation.signs box35120_1_gram8_run0 0 0 3 7 (94845968407414) false = box35120_1_gram8_left := by decide +kernel

private def box35120_1_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_1_gram8_run0 0 0 3 7 (94845968407414) true).map Grid.toRows)
private def box35120_1_gram8_right : Option (Grid 11) := box35120_1_gram8_rightRows.map Grid.ofRows
private theorem box35120_1_gram8_right_eq : splitChild? row35120Orientation.signs box35120_1_gram8_run0 0 0 3 7 (94845968407414) true = box35120_1_gram8_right := by decide +kernel

private def box35120_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram8_left.bind (run row35120Orientation.signs 1 0x7583))).map Grid.toRows)
private def box35120_1_gram9_run0 : Option (Grid 11) := box35120_1_gram9_run0Rows.map Grid.ofRows
private theorem box35120_1_gram9_run0_eq : (box35120_1_gram8_left.bind (run row35120Orientation.signs 1 0x7583)) = box35120_1_gram9_run0 := by decide +kernel

private theorem box35120_1_gram9_run : box35120_1_gram8_left.bind (run row35120Orientation.signs 1 0x7583) = box35120_1_gram9_run0 :=
  box35120_1_gram9_run0_eq

private def box35120_1_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_1_gram9_run0 0 0 0 7 (143241407212878) false).map Grid.toRows)
private def box35120_1_gram9_left : Option (Grid 11) := box35120_1_gram9_leftRows.map Grid.ofRows
private theorem box35120_1_gram9_left_eq : splitChild? row35120Orientation.signs box35120_1_gram9_run0 0 0 0 7 (143241407212878) false = box35120_1_gram9_left := by decide +kernel

private def box35120_1_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_1_gram9_run0 0 0 0 7 (143241407212878) true).map Grid.toRows)
private def box35120_1_gram9_right : Option (Grid 11) := box35120_1_gram9_rightRows.map Grid.ofRows
private theorem box35120_1_gram9_right_eq : splitChild? row35120Orientation.signs box35120_1_gram9_run0 0 0 0 7 (143241407212878) true = box35120_1_gram9_right := by decide +kernel

private def box35120_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram9_left.bind (run row35120Orientation.signs 3 0x928382533270))).map Grid.toRows)
private def box35120_1_gram10_run0 : Option (Grid 11) := box35120_1_gram10_run0Rows.map Grid.ofRows
private theorem box35120_1_gram10_run0_eq : (box35120_1_gram9_left.bind (run row35120Orientation.signs 3 0x928382533270)) = box35120_1_gram10_run0 := by decide +kernel

private theorem box35120_1_gram10_run : box35120_1_gram9_left.bind (run row35120Orientation.signs 3 0x928382533270) = box35120_1_gram10_run0 :=
  box35120_1_gram10_run0_eq

private def box35120_1_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_1_gram10_run0 0 0 3 7 (44730220579950) false).map Grid.toRows)
private def box35120_1_gram10_left : Option (Grid 11) := box35120_1_gram10_leftRows.map Grid.ofRows
private theorem box35120_1_gram10_left_eq : splitChild? row35120Orientation.signs box35120_1_gram10_run0 0 0 3 7 (44730220579950) false = box35120_1_gram10_left := by decide +kernel

private def box35120_1_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_1_gram10_run0 0 0 3 7 (44730220579950) true).map Grid.toRows)
private def box35120_1_gram10_right : Option (Grid 11) := box35120_1_gram10_rightRows.map Grid.ofRows
private theorem box35120_1_gram10_right_eq : splitChild? row35120Orientation.signs box35120_1_gram10_run0 0 0 3 7 (44730220579950) true = box35120_1_gram10_right := by decide +kernel

private def box35120_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram10_left.bind (run row35120Orientation.signs 8 0x92a6a253a596967060975273765392707583908395738073))).map Grid.toRows)
private def box35120_1_gram11_run0 : Option (Grid 11) := box35120_1_gram11_run0Rows.map Grid.ofRows
private theorem box35120_1_gram11_run0_eq : (box35120_1_gram10_left.bind (run row35120Orientation.signs 8 0x92a6a253a596967060975273765392707583908395738073)) = box35120_1_gram11_run0 := by decide +kernel

private def box35120_1_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram11_run0.bind (run row35120Orientation.signs 4 0x92a6a253a5969670))).map Grid.toRows)
private def box35120_1_gram11_run8 : Option (Grid 11) := box35120_1_gram11_run8Rows.map Grid.ofRows
private theorem box35120_1_gram11_run8_eq : (box35120_1_gram11_run0.bind (run row35120Orientation.signs 4 0x92a6a253a5969670)) = box35120_1_gram11_run8 := by decide +kernel

private theorem box35120_1_gram11_run : box35120_1_gram10_left.bind (run row35120Orientation.signs 12 0x92a6a253a596967060975273765392707583908395738073) = box35120_1_gram11_run8 :=
  run_from_eq row35120Orientation.signs 8 4 0x92a6a253a596967060975273765392707583908395738073 box35120_1_gram11_run0_eq (box35120_1_gram11_run8_eq)

def box35120_1_gram11 : Tree 11 := .close 12 0x92a6a253a596967060975273765392707583908395738073
private theorem box35120_1_gram11_checked : box35120_1_gram11.checkToFrom row35120Orientation.signs (fun _ => false) box35120_1_gram10_left = true :=
  Tree.checkToFrom_close_eq box35120_1_gram11_run (by decide +kernel)

private def box35120_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram10_right.bind (run row35120Orientation.signs 8 0x765363727653637276536372907376532130978382736372758132707130))).map Grid.toRows)
private def box35120_1_gram12_run0 : Option (Grid 11) := box35120_1_gram12_run0Rows.map Grid.ofRows
private theorem box35120_1_gram12_run0_eq : (box35120_1_gram10_right.bind (run row35120Orientation.signs 8 0x765363727653637276536372907376532130978382736372758132707130)) = box35120_1_gram12_run0 := by decide +kernel

private def box35120_1_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram12_run0.bind (run row35120Orientation.signs 7 0x7653637276536372765363729073))).map Grid.toRows)
private def box35120_1_gram12_run8 : Option (Grid 11) := box35120_1_gram12_run8Rows.map Grid.ofRows
private theorem box35120_1_gram12_run8_eq : (box35120_1_gram12_run0.bind (run row35120Orientation.signs 7 0x7653637276536372765363729073)) = box35120_1_gram12_run8 := by decide +kernel

private theorem box35120_1_gram12_run : box35120_1_gram10_right.bind (run row35120Orientation.signs 15 0x765363727653637276536372907376532130978382736372758132707130) = box35120_1_gram12_run8 :=
  run_from_eq row35120Orientation.signs 8 7 0x765363727653637276536372907376532130978382736372758132707130 box35120_1_gram12_run0_eq (box35120_1_gram12_run8_eq)

private def box35120_1_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_1_gram12_run8 0 0 0 7 (117323378788146) false).map Grid.toRows)
private def box35120_1_gram12_left : Option (Grid 11) := box35120_1_gram12_leftRows.map Grid.ofRows
private theorem box35120_1_gram12_left_eq : splitChild? row35120Orientation.signs box35120_1_gram12_run8 0 0 0 7 (117323378788146) false = box35120_1_gram12_left := by decide +kernel

private def box35120_1_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_1_gram12_run8 0 0 0 7 (117323378788146) true).map Grid.toRows)
private def box35120_1_gram12_right : Option (Grid 11) := box35120_1_gram12_rightRows.map Grid.ofRows
private theorem box35120_1_gram12_right_eq : splitChild? row35120Orientation.signs box35120_1_gram12_run8 0 0 0 7 (117323378788146) true = box35120_1_gram12_right := by decide +kernel

private def box35120_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram12_left.bind (run row35120Orientation.signs 8 0x8093907390628041849084709270974094a692a6a2764072967064704270762064a9609790738073765363727581428184719670947032707130))).map Grid.toRows)
private def box35120_1_gram13_run0 : Option (Grid 11) := box35120_1_gram13_run0Rows.map Grid.ofRows
private theorem box35120_1_gram13_run0_eq : (box35120_1_gram12_left.bind (run row35120Orientation.signs 8 0x8093907390628041849084709270974094a692a6a2764072967064704270762064a9609790738073765363727581428184719670947032707130)) = box35120_1_gram13_run0 := by decide +kernel

private def box35120_1_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram13_run0.bind (run row35120Orientation.signs 8 0x8093907390628041849084709270974094a692a6a2764072967064704270762064a96097907380737653))).map Grid.toRows)
private def box35120_1_gram13_run8 : Option (Grid 11) := box35120_1_gram13_run8Rows.map Grid.ofRows
private theorem box35120_1_gram13_run8_eq : (box35120_1_gram13_run0.bind (run row35120Orientation.signs 8 0x8093907390628041849084709270974094a692a6a2764072967064704270762064a96097907380737653)) = box35120_1_gram13_run8 := by decide +kernel

private def box35120_1_gram13_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram13_run8.bind (run row35120Orientation.signs 8 0x8093907390628041849084709270974094a692a6a27640729670))).map Grid.toRows)
private def box35120_1_gram13_run16 : Option (Grid 11) := box35120_1_gram13_run16Rows.map Grid.ofRows
private theorem box35120_1_gram13_run16_eq : (box35120_1_gram13_run8.bind (run row35120Orientation.signs 8 0x8093907390628041849084709270974094a692a6a27640729670)) = box35120_1_gram13_run16 := by decide +kernel

private def box35120_1_gram13_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram13_run16.bind (run row35120Orientation.signs 5 0x80939073906280418490))).map Grid.toRows)
private def box35120_1_gram13_run24 : Option (Grid 11) := box35120_1_gram13_run24Rows.map Grid.ofRows
private theorem box35120_1_gram13_run24_eq : (box35120_1_gram13_run16.bind (run row35120Orientation.signs 5 0x80939073906280418490)) = box35120_1_gram13_run24 := by decide +kernel

private theorem box35120_1_gram13_run : box35120_1_gram12_left.bind (run row35120Orientation.signs 29 0x8093907390628041849084709270974094a692a6a2764072967064704270762064a9609790738073765363727581428184719670947032707130) = box35120_1_gram13_run24 :=
  run_from_eq row35120Orientation.signs 8 21 0x8093907390628041849084709270974094a692a6a2764072967064704270762064a9609790738073765363727581428184719670947032707130 box35120_1_gram13_run0_eq (run_from_eq row35120Orientation.signs 8 13 0x8093907390628041849084709270974094a692a6a2764072967064704270762064a96097907380737653 box35120_1_gram13_run8_eq (run_from_eq row35120Orientation.signs 8 5 0x8093907390628041849084709270974094a692a6a27640729670 box35120_1_gram13_run16_eq (box35120_1_gram13_run24_eq)))

def box35120_1_gram13 : Tree 11 := .close 29 0x8093907390628041849084709270974094a692a6a2764072967064704270762064a9609790738073765363727581428184719670947032707130
private theorem box35120_1_gram13_checked : box35120_1_gram13.checkToFrom row35120Orientation.signs (fun _ => false) box35120_1_gram12_left = true :=
  Tree.checkToFrom_close_eq box35120_1_gram13_run (by decide +kernel)

private def box35120_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram12_right.bind (run row35120Orientation.signs 8 0x92a6a2767690967076206097765363707653637260727581927032707130))).map Grid.toRows)
private def box35120_1_gram14_run0 : Option (Grid 11) := box35120_1_gram14_run0Rows.map Grid.ofRows
private theorem box35120_1_gram14_run0_eq : (box35120_1_gram12_right.bind (run row35120Orientation.signs 8 0x92a6a2767690967076206097765363707653637260727581927032707130)) = box35120_1_gram14_run0 := by decide +kernel

private def box35120_1_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram14_run0.bind (run row35120Orientation.signs 7 0x92a6a27676909670762060977653))).map Grid.toRows)
private def box35120_1_gram14_run8 : Option (Grid 11) := box35120_1_gram14_run8Rows.map Grid.ofRows
private theorem box35120_1_gram14_run8_eq : (box35120_1_gram14_run0.bind (run row35120Orientation.signs 7 0x92a6a27676909670762060977653)) = box35120_1_gram14_run8 := by decide +kernel

private theorem box35120_1_gram14_run : box35120_1_gram12_right.bind (run row35120Orientation.signs 15 0x92a6a2767690967076206097765363707653637260727581927032707130) = box35120_1_gram14_run8 :=
  run_from_eq row35120Orientation.signs 8 7 0x92a6a2767690967076206097765363707653637260727581927032707130 box35120_1_gram14_run0_eq (box35120_1_gram14_run8_eq)

def box35120_1_gram14 : Tree 11 := .close 15 0x92a6a2767690967076206097765363707653637260727581927032707130
private theorem box35120_1_gram14_checked : box35120_1_gram14.checkToFrom row35120Orientation.signs (fun _ => false) box35120_1_gram12_right = true :=
  Tree.checkToFrom_close_eq box35120_1_gram14_run (by decide +kernel)

def box35120_1_gram12 : Tree 11 := .split 15 0x765363727653637276536372907376532130978382736372758132707130 0 7 (117323378788146) box35120_1_gram13 box35120_1_gram14
private theorem box35120_1_gram12_checked : box35120_1_gram12.checkToFrom row35120Orientation.signs (fun _ => false) box35120_1_gram10_right = true :=
  Tree.checkToFrom_split_eq box35120_1_gram12_run box35120_1_gram12_left_eq box35120_1_gram12_right_eq box35120_1_gram13_checked box35120_1_gram14_checked

def box35120_1_gram10 : Tree 11 := .split 3 0x928382533270 3 7 (44730220579950) box35120_1_gram11 box35120_1_gram12
private theorem box35120_1_gram10_checked : box35120_1_gram10.checkToFrom row35120Orientation.signs (fun _ => false) box35120_1_gram9_left = true :=
  Tree.checkToFrom_split_eq box35120_1_gram10_run box35120_1_gram10_left_eq box35120_1_gram10_right_eq box35120_1_gram11_checked box35120_1_gram12_checked

private def box35120_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram9_right.bind (run row35120Orientation.signs 8 0x8653632060727653719063209173607271909173765371906320607276536320607232707320))).map Grid.toRows)
private def box35120_1_gram15_run0 : Option (Grid 11) := box35120_1_gram15_run0Rows.map Grid.ofRows
private theorem box35120_1_gram15_run0_eq : (box35120_1_gram9_right.bind (run row35120Orientation.signs 8 0x8653632060727653719063209173607271909173765371906320607276536320607232707320)) = box35120_1_gram15_run0 := by decide +kernel

private def box35120_1_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram15_run0.bind (run row35120Orientation.signs 8 0x86536320607276537190632091736072719091737653))).map Grid.toRows)
private def box35120_1_gram15_run8 : Option (Grid 11) := box35120_1_gram15_run8Rows.map Grid.ofRows
private theorem box35120_1_gram15_run8_eq : (box35120_1_gram15_run0.bind (run row35120Orientation.signs 8 0x86536320607276537190632091736072719091737653)) = box35120_1_gram15_run8 := by decide +kernel

private def box35120_1_gram15_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram15_run8.bind (run row35120Orientation.signs 3 0x865363206072))).map Grid.toRows)
private def box35120_1_gram15_run16 : Option (Grid 11) := box35120_1_gram15_run16Rows.map Grid.ofRows
private theorem box35120_1_gram15_run16_eq : (box35120_1_gram15_run8.bind (run row35120Orientation.signs 3 0x865363206072)) = box35120_1_gram15_run16 := by decide +kernel

private theorem box35120_1_gram15_run : box35120_1_gram9_right.bind (run row35120Orientation.signs 19 0x8653632060727653719063209173607271909173765371906320607276536320607232707320) = box35120_1_gram15_run16 :=
  run_from_eq row35120Orientation.signs 8 11 0x8653632060727653719063209173607271909173765371906320607276536320607232707320 box35120_1_gram15_run0_eq (run_from_eq row35120Orientation.signs 8 3 0x86536320607276537190632091736072719091737653 box35120_1_gram15_run8_eq (box35120_1_gram15_run16_eq))

private def box35120_1_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_1_gram15_run16 0 0 3 7 (48548873784010) false).map Grid.toRows)
private def box35120_1_gram15_left : Option (Grid 11) := box35120_1_gram15_leftRows.map Grid.ofRows
private theorem box35120_1_gram15_left_eq : splitChild? row35120Orientation.signs box35120_1_gram15_run16 0 0 3 7 (48548873784010) false = box35120_1_gram15_left := by decide +kernel

private def box35120_1_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_1_gram15_run16 0 0 3 7 (48548873784010) true).map Grid.toRows)
private def box35120_1_gram15_right : Option (Grid 11) := box35120_1_gram15_rightRows.map Grid.ofRows
private theorem box35120_1_gram15_right_eq : splitChild? row35120Orientation.signs box35120_1_gram15_run16 0 0 3 7 (48548873784010) true = box35120_1_gram15_right := by decide +kernel

private def box35120_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram15_left.bind (run row35120Orientation.signs 8 0xa764a793a372a762a7917381a281647182717690719061909760213060976185a194908391738073765360727032978194817381847171903270632086957685758371839083957391738073607270323270))).map Grid.toRows)
private def box35120_1_gram16_run0 : Option (Grid 11) := box35120_1_gram16_run0Rows.map Grid.ofRows
private theorem box35120_1_gram16_run0_eq : (box35120_1_gram15_left.bind (run row35120Orientation.signs 8 0xa764a793a372a762a7917381a281647182717690719061909760213060976185a194908391738073765360727032978194817381847171903270632086957685758371839083957391738073607270323270)) = box35120_1_gram16_run0 := by decide +kernel

private def box35120_1_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram16_run0.bind (run row35120Orientation.signs 8 0xa764a793a372a762a7917381a281647182717690719061909760213060976185a1949083917380737653607270329781948173818471719032706320869576857583))).map Grid.toRows)
private def box35120_1_gram16_run8 : Option (Grid 11) := box35120_1_gram16_run8Rows.map Grid.ofRows
private theorem box35120_1_gram16_run8_eq : (box35120_1_gram16_run0.bind (run row35120Orientation.signs 8 0xa764a793a372a762a7917381a281647182717690719061909760213060976185a1949083917380737653607270329781948173818471719032706320869576857583)) = box35120_1_gram16_run8 := by decide +kernel

private def box35120_1_gram16_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram16_run8.bind (run row35120Orientation.signs 8 0xa764a793a372a762a7917381a281647182717690719061909760213060976185a19490839173807376536072703297819481))).map Grid.toRows)
private def box35120_1_gram16_run16 : Option (Grid 11) := box35120_1_gram16_run16Rows.map Grid.ofRows
private theorem box35120_1_gram16_run16_eq : (box35120_1_gram16_run8.bind (run row35120Orientation.signs 8 0xa764a793a372a762a7917381a281647182717690719061909760213060976185a19490839173807376536072703297819481)) = box35120_1_gram16_run16 := by decide +kernel

private def box35120_1_gram16_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram16_run16.bind (run row35120Orientation.signs 8 0xa764a793a372a762a7917381a281647182717690719061909760213060976185a194))).map Grid.toRows)
private def box35120_1_gram16_run24 : Option (Grid 11) := box35120_1_gram16_run24Rows.map Grid.ofRows
private theorem box35120_1_gram16_run24_eq : (box35120_1_gram16_run16.bind (run row35120Orientation.signs 8 0xa764a793a372a762a7917381a281647182717690719061909760213060976185a194)) = box35120_1_gram16_run24 := by decide +kernel

private def box35120_1_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram16_run24.bind (run row35120Orientation.signs 8 0xa764a793a372a762a7917381a28164718271))).map Grid.toRows)
private def box35120_1_gram16_run32 : Option (Grid 11) := box35120_1_gram16_run32Rows.map Grid.ofRows
private theorem box35120_1_gram16_run32_eq : (box35120_1_gram16_run24.bind (run row35120Orientation.signs 8 0xa764a793a372a762a7917381a28164718271)) = box35120_1_gram16_run32 := by decide +kernel

private def box35120_1_gram16_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram16_run32.bind (run row35120Orientation.signs 1 0xa764))).map Grid.toRows)
private def box35120_1_gram16_run40 : Option (Grid 11) := box35120_1_gram16_run40Rows.map Grid.ofRows
private theorem box35120_1_gram16_run40_eq : (box35120_1_gram16_run32.bind (run row35120Orientation.signs 1 0xa764)) = box35120_1_gram16_run40 := by decide +kernel

private theorem box35120_1_gram16_run : box35120_1_gram15_left.bind (run row35120Orientation.signs 41 0xa764a793a372a762a7917381a281647182717690719061909760213060976185a194908391738073765360727032978194817381847171903270632086957685758371839083957391738073607270323270) = box35120_1_gram16_run40 :=
  run_from_eq row35120Orientation.signs 8 33 0xa764a793a372a762a7917381a281647182717690719061909760213060976185a194908391738073765360727032978194817381847171903270632086957685758371839083957391738073607270323270 box35120_1_gram16_run0_eq (run_from_eq row35120Orientation.signs 8 25 0xa764a793a372a762a7917381a281647182717690719061909760213060976185a1949083917380737653607270329781948173818471719032706320869576857583 box35120_1_gram16_run8_eq (run_from_eq row35120Orientation.signs 8 17 0xa764a793a372a762a7917381a281647182717690719061909760213060976185a19490839173807376536072703297819481 box35120_1_gram16_run16_eq (run_from_eq row35120Orientation.signs 8 9 0xa764a793a372a762a7917381a281647182717690719061909760213060976185a194 box35120_1_gram16_run24_eq (run_from_eq row35120Orientation.signs 8 1 0xa764a793a372a762a7917381a28164718271 box35120_1_gram16_run32_eq (box35120_1_gram16_run40_eq)))))

def box35120_1_gram16 : Tree 11 := .close 41 0xa764a793a372a762a7917381a281647182717690719061909760213060976185a194908391738073765360727032978194817381847171903270632086957685758371839083957391738073607270323270
private theorem box35120_1_gram16_checked : box35120_1_gram16.checkToFrom row35120Orientation.signs (fun _ => false) box35120_1_gram15_left = true :=
  Tree.checkToFrom_close_eq box35120_1_gram16_run (by decide +kernel)

private def box35120_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram15_right.bind (run row35120Orientation.signs 1 0x9783))).map Grid.toRows)
private def box35120_1_gram17_run0 : Option (Grid 11) := box35120_1_gram17_run0Rows.map Grid.ofRows
private theorem box35120_1_gram17_run0_eq : (box35120_1_gram15_right.bind (run row35120Orientation.signs 1 0x9783)) = box35120_1_gram17_run0 := by decide +kernel

private theorem box35120_1_gram17_run : box35120_1_gram15_right.bind (run row35120Orientation.signs 1 0x9783) = box35120_1_gram17_run0 :=
  box35120_1_gram17_run0_eq

private def box35120_1_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_1_gram17_run0 0 0 0 7 (169159435637610) false).map Grid.toRows)
private def box35120_1_gram17_left : Option (Grid 11) := box35120_1_gram17_leftRows.map Grid.ofRows
private theorem box35120_1_gram17_left_eq : splitChild? row35120Orientation.signs box35120_1_gram17_run0 0 0 0 7 (169159435637610) false = box35120_1_gram17_left := by decide +kernel

private def box35120_1_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_1_gram17_run0 0 0 0 7 (169159435637610) true).map Grid.toRows)
private def box35120_1_gram17_right : Option (Grid 11) := box35120_1_gram17_rightRows.map Grid.ofRows
private theorem box35120_1_gram17_right_eq : splitChild? row35120Orientation.signs box35120_1_gram17_run0 0 0 0 7 (169159435637610) true = box35120_1_gram17_right := by decide +kernel

private def box35120_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram17_left.bind (run row35120Orientation.signs 8 0x765360726320639876536072967063206398865376536072967063207653607263207653607263207653637260723270))).map Grid.toRows)
private def box35120_1_gram18_run0 : Option (Grid 11) := box35120_1_gram18_run0Rows.map Grid.ofRows
private theorem box35120_1_gram18_run0_eq : (box35120_1_gram17_left.bind (run row35120Orientation.signs 8 0x765360726320639876536072967063206398865376536072967063207653607263207653607263207653637260723270)) = box35120_1_gram18_run0 := by decide +kernel

private def box35120_1_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram18_run0.bind (run row35120Orientation.signs 8 0x7653607263206398765360729670632063988653765360729670632076536072))).map Grid.toRows)
private def box35120_1_gram18_run8 : Option (Grid 11) := box35120_1_gram18_run8Rows.map Grid.ofRows
private theorem box35120_1_gram18_run8_eq : (box35120_1_gram18_run0.bind (run row35120Orientation.signs 8 0x7653607263206398765360729670632063988653765360729670632076536072)) = box35120_1_gram18_run8 := by decide +kernel

private def box35120_1_gram18_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram18_run8.bind (run row35120Orientation.signs 8 0x76536072632063987653607296706320))).map Grid.toRows)
private def box35120_1_gram18_run16 : Option (Grid 11) := box35120_1_gram18_run16Rows.map Grid.ofRows
private theorem box35120_1_gram18_run16_eq : (box35120_1_gram18_run8.bind (run row35120Orientation.signs 8 0x76536072632063987653607296706320)) = box35120_1_gram18_run16 := by decide +kernel

private theorem box35120_1_gram18_run : box35120_1_gram17_left.bind (run row35120Orientation.signs 24 0x765360726320639876536072967063206398865376536072967063207653607263207653607263207653637260723270) = box35120_1_gram18_run16 :=
  run_from_eq row35120Orientation.signs 8 16 0x765360726320639876536072967063206398865376536072967063207653607263207653607263207653637260723270 box35120_1_gram18_run0_eq (run_from_eq row35120Orientation.signs 8 8 0x7653607263206398765360729670632063988653765360729670632076536072 box35120_1_gram18_run8_eq (box35120_1_gram18_run16_eq))

private def box35120_1_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_1_gram18_run16 0 0 3 7 (71697421095712) false).map Grid.toRows)
private def box35120_1_gram18_left : Option (Grid 11) := box35120_1_gram18_leftRows.map Grid.ofRows
private theorem box35120_1_gram18_left_eq : splitChild? row35120Orientation.signs box35120_1_gram18_run16 0 0 3 7 (71697421095712) false = box35120_1_gram18_left := by decide +kernel

private def box35120_1_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_1_gram18_run16 0 0 3 7 (71697421095712) true).map Grid.toRows)
private def box35120_1_gram18_right : Option (Grid 11) := box35120_1_gram18_rightRows.map Grid.ofRows
private theorem box35120_1_gram18_right_eq : splitChild? row35120Orientation.signs box35120_1_gram18_run16 0 0 3 7 (71697421095712) true = box35120_1_gram18_right := by decide +kernel

private def box35120_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram18_left.bind (run row35120Orientation.signs 8 0xa793a762a352769097606097a59652737653607296709783758390839573807376533270))).map Grid.toRows)
private def box35120_1_gram19_run0 : Option (Grid 11) := box35120_1_gram19_run0Rows.map Grid.ofRows
private theorem box35120_1_gram19_run0_eq : (box35120_1_gram18_left.bind (run row35120Orientation.signs 8 0xa793a762a352769097606097a59652737653607296709783758390839573807376533270)) = box35120_1_gram19_run0 := by decide +kernel

private def box35120_1_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram19_run0.bind (run row35120Orientation.signs 8 0xa793a762a352769097606097a596527376536072))).map Grid.toRows)
private def box35120_1_gram19_run8 : Option (Grid 11) := box35120_1_gram19_run8Rows.map Grid.ofRows
private theorem box35120_1_gram19_run8_eq : (box35120_1_gram19_run0.bind (run row35120Orientation.signs 8 0xa793a762a352769097606097a596527376536072)) = box35120_1_gram19_run8 := by decide +kernel

private def box35120_1_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram19_run8.bind (run row35120Orientation.signs 2 0xa793a762))).map Grid.toRows)
private def box35120_1_gram19_run16 : Option (Grid 11) := box35120_1_gram19_run16Rows.map Grid.ofRows
private theorem box35120_1_gram19_run16_eq : (box35120_1_gram19_run8.bind (run row35120Orientation.signs 2 0xa793a762)) = box35120_1_gram19_run16 := by decide +kernel

private theorem box35120_1_gram19_run : box35120_1_gram18_left.bind (run row35120Orientation.signs 18 0xa793a762a352769097606097a59652737653607296709783758390839573807376533270) = box35120_1_gram19_run16 :=
  run_from_eq row35120Orientation.signs 8 10 0xa793a762a352769097606097a59652737653607296709783758390839573807376533270 box35120_1_gram19_run0_eq (run_from_eq row35120Orientation.signs 8 2 0xa793a762a352769097606097a596527376536072 box35120_1_gram19_run8_eq (box35120_1_gram19_run16_eq))

def box35120_1_gram19 : Tree 11 := .close 18 0xa793a762a352769097606097a59652737653607296709783758390839573807376533270
private theorem box35120_1_gram19_checked : box35120_1_gram19.checkToFrom row35120Orientation.signs (fun _ => false) box35120_1_gram18_left = true :=
  Tree.checkToFrom_close_eq box35120_1_gram19_run (by decide +kernel)

private def box35120_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram18_right.bind (run row35120Orientation.signs 8 0x7693637276907620609797839083807376537581637032707130))).map Grid.toRows)
private def box35120_1_gram20_run0 : Option (Grid 11) := box35120_1_gram20_run0Rows.map Grid.ofRows
private theorem box35120_1_gram20_run0_eq : (box35120_1_gram18_right.bind (run row35120Orientation.signs 8 0x7693637276907620609797839083807376537581637032707130)) = box35120_1_gram20_run0 := by decide +kernel

private def box35120_1_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram20_run0.bind (run row35120Orientation.signs 5 0x76936372769076206097))).map Grid.toRows)
private def box35120_1_gram20_run8 : Option (Grid 11) := box35120_1_gram20_run8Rows.map Grid.ofRows
private theorem box35120_1_gram20_run8_eq : (box35120_1_gram20_run0.bind (run row35120Orientation.signs 5 0x76936372769076206097)) = box35120_1_gram20_run8 := by decide +kernel

private theorem box35120_1_gram20_run : box35120_1_gram18_right.bind (run row35120Orientation.signs 13 0x7693637276907620609797839083807376537581637032707130) = box35120_1_gram20_run8 :=
  run_from_eq row35120Orientation.signs 8 5 0x7693637276907620609797839083807376537581637032707130 box35120_1_gram20_run0_eq (box35120_1_gram20_run8_eq)

def box35120_1_gram20 : Tree 11 := .close 13 0x7693637276907620609797839083807376537581637032707130
private theorem box35120_1_gram20_checked : box35120_1_gram20.checkToFrom row35120Orientation.signs (fun _ => false) box35120_1_gram18_right = true :=
  Tree.checkToFrom_close_eq box35120_1_gram20_run (by decide +kernel)

def box35120_1_gram18 : Tree 11 := .split 24 0x765360726320639876536072967063206398865376536072967063207653607263207653607263207653637260723270 3 7 (71697421095712) box35120_1_gram19 box35120_1_gram20
private theorem box35120_1_gram18_checked : box35120_1_gram18.checkToFrom row35120Orientation.signs (fun _ => false) box35120_1_gram17_left = true :=
  Tree.checkToFrom_split_eq box35120_1_gram18_run box35120_1_gram18_left_eq box35120_1_gram18_right_eq box35120_1_gram19_checked box35120_1_gram20_checked

private def box35120_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram17_right.bind (run row35120Orientation.signs 8 0x71907653213090839173807332707130))).map Grid.toRows)
private def box35120_1_gram21_run0 : Option (Grid 11) := box35120_1_gram21_run0Rows.map Grid.ofRows
private theorem box35120_1_gram21_run0_eq : (box35120_1_gram17_right.bind (run row35120Orientation.signs 8 0x71907653213090839173807332707130)) = box35120_1_gram21_run0 := by decide +kernel

private theorem box35120_1_gram21_run : box35120_1_gram17_right.bind (run row35120Orientation.signs 8 0x71907653213090839173807332707130) = box35120_1_gram21_run0 :=
  box35120_1_gram21_run0_eq

private def box35120_1_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_1_gram21_run0 0 0 3 7 (71697421095712) false).map Grid.toRows)
private def box35120_1_gram21_left : Option (Grid 11) := box35120_1_gram21_leftRows.map Grid.ofRows
private theorem box35120_1_gram21_left_eq : splitChild? row35120Orientation.signs box35120_1_gram21_run0 0 0 3 7 (71697421095712) false = box35120_1_gram21_left := by decide +kernel

private def box35120_1_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_1_gram21_run0 0 0 3 7 (71697421095712) true).map Grid.toRows)
private def box35120_1_gram21_right : Option (Grid 11) := box35120_1_gram21_rightRows.map Grid.ofRows
private theorem box35120_1_gram21_right_eq : splitChild? row35120Orientation.signs box35120_1_gram21_run0 0 0 3 7 (71697421095712) true = box35120_1_gram21_right := by decide +kernel

private def box35120_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram21_left.bind (run row35120Orientation.signs 8 0x7693637276909610321060972173765360727032978171902130321075839083917321738073765363723270))).map Grid.toRows)
private def box35120_1_gram22_run0 : Option (Grid 11) := box35120_1_gram22_run0Rows.map Grid.ofRows
private theorem box35120_1_gram22_run0_eq : (box35120_1_gram21_left.bind (run row35120Orientation.signs 8 0x7693637276909610321060972173765360727032978171902130321075839083917321738073765363723270)) = box35120_1_gram22_run0 := by decide +kernel

private def box35120_1_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram22_run0.bind (run row35120Orientation.signs 8 0x76936372769096103210609721737653607270329781719021303210))).map Grid.toRows)
private def box35120_1_gram22_run8 : Option (Grid 11) := box35120_1_gram22_run8Rows.map Grid.ofRows
private theorem box35120_1_gram22_run8_eq : (box35120_1_gram22_run0.bind (run row35120Orientation.signs 8 0x76936372769096103210609721737653607270329781719021303210)) = box35120_1_gram22_run8 := by decide +kernel

private def box35120_1_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram22_run8.bind (run row35120Orientation.signs 6 0x769363727690961032106097))).map Grid.toRows)
private def box35120_1_gram22_run16 : Option (Grid 11) := box35120_1_gram22_run16Rows.map Grid.ofRows
private theorem box35120_1_gram22_run16_eq : (box35120_1_gram22_run8.bind (run row35120Orientation.signs 6 0x769363727690961032106097)) = box35120_1_gram22_run16 := by decide +kernel

private theorem box35120_1_gram22_run : box35120_1_gram21_left.bind (run row35120Orientation.signs 22 0x7693637276909610321060972173765360727032978171902130321075839083917321738073765363723270) = box35120_1_gram22_run16 :=
  run_from_eq row35120Orientation.signs 8 14 0x7693637276909610321060972173765360727032978171902130321075839083917321738073765363723270 box35120_1_gram22_run0_eq (run_from_eq row35120Orientation.signs 8 6 0x76936372769096103210609721737653607270329781719021303210 box35120_1_gram22_run8_eq (box35120_1_gram22_run16_eq))

def box35120_1_gram22 : Tree 11 := .close 22 0x7693637276909610321060972173765360727032978171902130321075839083917321738073765363723270
private theorem box35120_1_gram22_checked : box35120_1_gram22.checkToFrom row35120Orientation.signs (fun _ => false) box35120_1_gram21_left = true :=
  Tree.checkToFrom_close_eq box35120_1_gram22_run (by decide +kernel)

private def box35120_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram21_right.bind (run row35120Orientation.signs 8 0x76536072967063209783908391738073765332706320))).map Grid.toRows)
private def box35120_1_gram23_run0 : Option (Grid 11) := box35120_1_gram23_run0Rows.map Grid.ofRows
private theorem box35120_1_gram23_run0_eq : (box35120_1_gram21_right.bind (run row35120Orientation.signs 8 0x76536072967063209783908391738073765332706320)) = box35120_1_gram23_run0 := by decide +kernel

private def box35120_1_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram23_run0.bind (run row35120Orientation.signs 3 0x765360729670))).map Grid.toRows)
private def box35120_1_gram23_run8 : Option (Grid 11) := box35120_1_gram23_run8Rows.map Grid.ofRows
private theorem box35120_1_gram23_run8_eq : (box35120_1_gram23_run0.bind (run row35120Orientation.signs 3 0x765360729670)) = box35120_1_gram23_run8 := by decide +kernel

private theorem box35120_1_gram23_run : box35120_1_gram21_right.bind (run row35120Orientation.signs 11 0x76536072967063209783908391738073765332706320) = box35120_1_gram23_run8 :=
  run_from_eq row35120Orientation.signs 8 3 0x76536072967063209783908391738073765332706320 box35120_1_gram23_run0_eq (box35120_1_gram23_run8_eq)

private def box35120_1_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_1_gram23_run8 0 0 0 7 (182118449849976) false).map Grid.toRows)
private def box35120_1_gram23_left : Option (Grid 11) := box35120_1_gram23_leftRows.map Grid.ofRows
private theorem box35120_1_gram23_left_eq : splitChild? row35120Orientation.signs box35120_1_gram23_run8 0 0 0 7 (182118449849976) false = box35120_1_gram23_left := by decide +kernel

private def box35120_1_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_1_gram23_run8 0 0 0 7 (182118449849976) true).map Grid.toRows)
private def box35120_1_gram23_right : Option (Grid 11) := box35120_1_gram23_rightRows.map Grid.ofRows
private theorem box35120_1_gram23_right_eq : splitChild? row35120Orientation.signs box35120_1_gram23_run8 0 0 0 7 (182118449849976) true = box35120_1_gram23_right := by decide +kernel

private def box35120_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram23_left.bind (run row35120Orientation.signs 8 0x907660727632632063989083807386536372607296703270))).map Grid.toRows)
private def box35120_1_gram24_run0 : Option (Grid 11) := box35120_1_gram24_run0Rows.map Grid.ofRows
private theorem box35120_1_gram24_run0_eq : (box35120_1_gram23_left.bind (run row35120Orientation.signs 8 0x907660727632632063989083807386536372607296703270)) = box35120_1_gram24_run0 := by decide +kernel

private def box35120_1_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram24_run0.bind (run row35120Orientation.signs 4 0x9076607276326320))).map Grid.toRows)
private def box35120_1_gram24_run8 : Option (Grid 11) := box35120_1_gram24_run8Rows.map Grid.ofRows
private theorem box35120_1_gram24_run8_eq : (box35120_1_gram24_run0.bind (run row35120Orientation.signs 4 0x9076607276326320)) = box35120_1_gram24_run8 := by decide +kernel

private theorem box35120_1_gram24_run : box35120_1_gram23_left.bind (run row35120Orientation.signs 12 0x907660727632632063989083807386536372607296703270) = box35120_1_gram24_run8 :=
  run_from_eq row35120Orientation.signs 8 4 0x907660727632632063989083807386536372607296703270 box35120_1_gram24_run0_eq (box35120_1_gram24_run8_eq)

def box35120_1_gram24 : Tree 11 := .close 12 0x907660727632632063989083807386536372607296703270
private theorem box35120_1_gram24_checked : box35120_1_gram24.checkToFrom row35120Orientation.signs (fun _ => false) box35120_1_gram23_left = true :=
  Tree.checkToFrom_close_eq box35120_1_gram24_run (by decide +kernel)

private def box35120_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram23_right.bind (run row35120Orientation.signs 8 0x92a6a2749283a7917190a19491739481428194718471827171907130))).map Grid.toRows)
private def box35120_1_gram25_run0 : Option (Grid 11) := box35120_1_gram25_run0Rows.map Grid.ofRows
private theorem box35120_1_gram25_run0_eq : (box35120_1_gram23_right.bind (run row35120Orientation.signs 8 0x92a6a2749283a7917190a19491739481428194718471827171907130)) = box35120_1_gram25_run0 := by decide +kernel

private def box35120_1_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram25_run0.bind (run row35120Orientation.signs 6 0x92a6a2749283a7917190a194))).map Grid.toRows)
private def box35120_1_gram25_run8 : Option (Grid 11) := box35120_1_gram25_run8Rows.map Grid.ofRows
private theorem box35120_1_gram25_run8_eq : (box35120_1_gram25_run0.bind (run row35120Orientation.signs 6 0x92a6a2749283a7917190a194)) = box35120_1_gram25_run8 := by decide +kernel

private theorem box35120_1_gram25_run : box35120_1_gram23_right.bind (run row35120Orientation.signs 14 0x92a6a2749283a7917190a19491739481428194718471827171907130) = box35120_1_gram25_run8 :=
  run_from_eq row35120Orientation.signs 8 6 0x92a6a2749283a7917190a19491739481428194718471827171907130 box35120_1_gram25_run0_eq (box35120_1_gram25_run8_eq)

def box35120_1_gram25 : Tree 11 := .close 14 0x92a6a2749283a7917190a19491739481428194718471827171907130
private theorem box35120_1_gram25_checked : box35120_1_gram25.checkToFrom row35120Orientation.signs (fun _ => false) box35120_1_gram23_right = true :=
  Tree.checkToFrom_close_eq box35120_1_gram25_run (by decide +kernel)

def box35120_1_gram23 : Tree 11 := .split 11 0x76536072967063209783908391738073765332706320 0 7 (182118449849976) box35120_1_gram24 box35120_1_gram25
private theorem box35120_1_gram23_checked : box35120_1_gram23.checkToFrom row35120Orientation.signs (fun _ => false) box35120_1_gram21_right = true :=
  Tree.checkToFrom_split_eq box35120_1_gram23_run box35120_1_gram23_left_eq box35120_1_gram23_right_eq box35120_1_gram24_checked box35120_1_gram25_checked

def box35120_1_gram21 : Tree 11 := .split 8 0x71907653213090839173807332707130 3 7 (71697421095712) box35120_1_gram22 box35120_1_gram23
private theorem box35120_1_gram21_checked : box35120_1_gram21.checkToFrom row35120Orientation.signs (fun _ => false) box35120_1_gram17_right = true :=
  Tree.checkToFrom_split_eq box35120_1_gram21_run box35120_1_gram21_left_eq box35120_1_gram21_right_eq box35120_1_gram22_checked box35120_1_gram23_checked

def box35120_1_gram17 : Tree 11 := .split 1 0x9783 0 7 (169159435637610) box35120_1_gram18 box35120_1_gram21
private theorem box35120_1_gram17_checked : box35120_1_gram17.checkToFrom row35120Orientation.signs (fun _ => false) box35120_1_gram15_right = true :=
  Tree.checkToFrom_split_eq box35120_1_gram17_run box35120_1_gram17_left_eq box35120_1_gram17_right_eq box35120_1_gram18_checked box35120_1_gram21_checked

def box35120_1_gram15 : Tree 11 := .split 19 0x8653632060727653719063209173607271909173765371906320607276536320607232707320 3 7 (48548873784010) box35120_1_gram16 box35120_1_gram17
private theorem box35120_1_gram15_checked : box35120_1_gram15.checkToFrom row35120Orientation.signs (fun _ => false) box35120_1_gram9_right = true :=
  Tree.checkToFrom_split_eq box35120_1_gram15_run box35120_1_gram15_left_eq box35120_1_gram15_right_eq box35120_1_gram16_checked box35120_1_gram17_checked

def box35120_1_gram9 : Tree 11 := .split 1 0x7583 0 7 (143241407212878) box35120_1_gram10 box35120_1_gram15
private theorem box35120_1_gram9_checked : box35120_1_gram9.checkToFrom row35120Orientation.signs (fun _ => false) box35120_1_gram8_left = true :=
  Tree.checkToFrom_split_eq box35120_1_gram9_run box35120_1_gram9_left_eq box35120_1_gram9_right_eq box35120_1_gram10_checked box35120_1_gram15_checked

private theorem box35120_1_gram26_run : box35120_1_gram8_right.bind (run row35120Orientation.signs 0 0x0) = box35120_1_gram8_right :=
  run_from_zero row35120Orientation.signs 0 box35120_1_gram8_right

private def box35120_1_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_1_gram8_right 0 0 0 7 (143241407212878) false).map Grid.toRows)
private def box35120_1_gram26_left : Option (Grid 11) := box35120_1_gram26_leftRows.map Grid.ofRows
private theorem box35120_1_gram26_left_eq : splitChild? row35120Orientation.signs box35120_1_gram8_right 0 0 0 7 (143241407212878) false = box35120_1_gram26_left := by decide +kernel

private def box35120_1_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_1_gram8_right 0 0 0 7 (143241407212878) true).map Grid.toRows)
private def box35120_1_gram26_right : Option (Grid 11) := box35120_1_gram26_rightRows.map Grid.ofRows
private theorem box35120_1_gram26_right_eq : splitChild? row35120Orientation.signs box35120_1_gram8_right 0 0 0 7 (143241407212878) true = box35120_1_gram26_right := by decide +kernel

private def box35120_1_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram26_left.bind (run row35120Orientation.signs 2 0x92838270))).map Grid.toRows)
private def box35120_1_gram27_run0 : Option (Grid 11) := box35120_1_gram27_run0Rows.map Grid.ofRows
private theorem box35120_1_gram27_run0_eq : (box35120_1_gram26_left.bind (run row35120Orientation.signs 2 0x92838270)) = box35120_1_gram27_run0 := by decide +kernel

private theorem box35120_1_gram27_run : box35120_1_gram26_left.bind (run row35120Orientation.signs 2 0x92838270) = box35120_1_gram27_run0 :=
  box35120_1_gram27_run0_eq

private def box35120_1_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_1_gram27_run0 0 0 3 7 (144961716234878) false).map Grid.toRows)
private def box35120_1_gram27_left : Option (Grid 11) := box35120_1_gram27_leftRows.map Grid.ofRows
private theorem box35120_1_gram27_left_eq : splitChild? row35120Orientation.signs box35120_1_gram27_run0 0 0 3 7 (144961716234878) false = box35120_1_gram27_left := by decide +kernel

private def box35120_1_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_1_gram27_run0 0 0 3 7 (144961716234878) true).map Grid.toRows)
private def box35120_1_gram27_right : Option (Grid 11) := box35120_1_gram27_rightRows.map Grid.ofRows
private theorem box35120_1_gram27_right_eq : splitChild? row35120Orientation.signs box35120_1_gram27_run0 0 0 3 7 (144961716234878) true = box35120_1_gram27_right := by decide +kernel

private def box35120_1_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram27_left.bind (run row35120Orientation.signs 5 0x84909180947097838073))).map Grid.toRows)
private def box35120_1_gram28_run0 : Option (Grid 11) := box35120_1_gram28_run0Rows.map Grid.ofRows
private theorem box35120_1_gram28_run0_eq : (box35120_1_gram27_left.bind (run row35120Orientation.signs 5 0x84909180947097838073)) = box35120_1_gram28_run0 := by decide +kernel

private theorem box35120_1_gram28_run : box35120_1_gram27_left.bind (run row35120Orientation.signs 5 0x84909180947097838073) = box35120_1_gram28_run0 :=
  box35120_1_gram28_run0_eq

private def box35120_1_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_1_gram28_run0 0 0 0 7 (117323378788146) false).map Grid.toRows)
private def box35120_1_gram28_left : Option (Grid 11) := box35120_1_gram28_leftRows.map Grid.ofRows
private theorem box35120_1_gram28_left_eq : splitChild? row35120Orientation.signs box35120_1_gram28_run0 0 0 0 7 (117323378788146) false = box35120_1_gram28_left := by decide +kernel

private def box35120_1_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_1_gram28_run0 0 0 0 7 (117323378788146) true).map Grid.toRows)
private def box35120_1_gram28_right : Option (Grid 11) := box35120_1_gram28_rightRows.map Grid.ofRows
private theorem box35120_1_gram28_right_eq : splitChild? row35120Orientation.signs box35120_1_gram28_run0 0 0 0 7 (117323378788146) true = box35120_1_gram28_right := by decide +kernel

private def box35120_1_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram28_left.bind (run row35120Orientation.signs 8 0x209792a490a4a072a742a791a281428140818271a04191802180947084708270a194807340724081428094708470927082707130))).map Grid.toRows)
private def box35120_1_gram29_run0 : Option (Grid 11) := box35120_1_gram29_run0Rows.map Grid.ofRows
private theorem box35120_1_gram29_run0_eq : (box35120_1_gram28_left.bind (run row35120Orientation.signs 8 0x209792a490a4a072a742a791a281428140818271a04191802180947084708270a194807340724081428094708470927082707130)) = box35120_1_gram29_run0 := by decide +kernel

private def box35120_1_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram29_run0.bind (run row35120Orientation.signs 8 0x209792a490a4a072a742a791a281428140818271a04191802180947084708270a1948073))).map Grid.toRows)
private def box35120_1_gram29_run8 : Option (Grid 11) := box35120_1_gram29_run8Rows.map Grid.ofRows
private theorem box35120_1_gram29_run8_eq : (box35120_1_gram29_run0.bind (run row35120Orientation.signs 8 0x209792a490a4a072a742a791a281428140818271a04191802180947084708270a1948073)) = box35120_1_gram29_run8 := by decide +kernel

private def box35120_1_gram29_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram29_run8.bind (run row35120Orientation.signs 8 0x209792a490a4a072a742a791a281428140818271))).map Grid.toRows)
private def box35120_1_gram29_run16 : Option (Grid 11) := box35120_1_gram29_run16Rows.map Grid.ofRows
private theorem box35120_1_gram29_run16_eq : (box35120_1_gram29_run8.bind (run row35120Orientation.signs 8 0x209792a490a4a072a742a791a281428140818271)) = box35120_1_gram29_run16 := by decide +kernel

private def box35120_1_gram29_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram29_run16.bind (run row35120Orientation.signs 2 0x209792a4))).map Grid.toRows)
private def box35120_1_gram29_run24 : Option (Grid 11) := box35120_1_gram29_run24Rows.map Grid.ofRows
private theorem box35120_1_gram29_run24_eq : (box35120_1_gram29_run16.bind (run row35120Orientation.signs 2 0x209792a4)) = box35120_1_gram29_run24 := by decide +kernel

private theorem box35120_1_gram29_run : box35120_1_gram28_left.bind (run row35120Orientation.signs 26 0x209792a490a4a072a742a791a281428140818271a04191802180947084708270a194807340724081428094708470927082707130) = box35120_1_gram29_run24 :=
  run_from_eq row35120Orientation.signs 8 18 0x209792a490a4a072a742a791a281428140818271a04191802180947084708270a194807340724081428094708470927082707130 box35120_1_gram29_run0_eq (run_from_eq row35120Orientation.signs 8 10 0x209792a490a4a072a742a791a281428140818271a04191802180947084708270a1948073 box35120_1_gram29_run8_eq (run_from_eq row35120Orientation.signs 8 2 0x209792a490a4a072a742a791a281428140818271 box35120_1_gram29_run16_eq (box35120_1_gram29_run24_eq)))

def box35120_1_gram29 : Tree 11 := .close 26 0x209792a490a4a072a742a791a281428140818271a04191802180947084708270a194807340724081428094708470927082707130
private theorem box35120_1_gram29_checked : box35120_1_gram29.checkToFrom row35120Orientation.signs (fun _ => false) box35120_1_gram28_left = true :=
  Tree.checkToFrom_close_eq box35120_1_gram29_run (by decide +kernel)

private def box35120_1_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram28_right.bind (run row35120Orientation.signs 5 0x21806320607282703270))).map Grid.toRows)
private def box35120_1_gram30_run0 : Option (Grid 11) := box35120_1_gram30_run0Rows.map Grid.ofRows
private theorem box35120_1_gram30_run0_eq : (box35120_1_gram28_right.bind (run row35120Orientation.signs 5 0x21806320607282703270)) = box35120_1_gram30_run0 := by decide +kernel

private theorem box35120_1_gram30_run : box35120_1_gram28_right.bind (run row35120Orientation.signs 5 0x21806320607282703270) = box35120_1_gram30_run0 :=
  box35120_1_gram30_run0_eq

private def box35120_1_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_1_gram30_run0 0 0 3 7 (119903842321146) false).map Grid.toRows)
private def box35120_1_gram30_left : Option (Grid 11) := box35120_1_gram30_leftRows.map Grid.ofRows
private theorem box35120_1_gram30_left_eq : splitChild? row35120Orientation.signs box35120_1_gram30_run0 0 0 3 7 (119903842321146) false = box35120_1_gram30_left := by decide +kernel

private def box35120_1_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_1_gram30_run0 0 0 3 7 (119903842321146) true).map Grid.toRows)
private def box35120_1_gram30_right : Option (Grid 11) := box35120_1_gram30_rightRows.map Grid.ofRows
private theorem box35120_1_gram30_right_eq : splitChild? row35120Orientation.signs box35120_1_gram30_run0 0 0 3 7 (119903842321146) true = box35120_1_gram30_right := by decide +kernel

private def box35120_1_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram30_left.bind (run row35120Orientation.signs 8 0xa976a7646472769096707620609797839073765375817130))).map Grid.toRows)
private def box35120_1_gram31_run0 : Option (Grid 11) := box35120_1_gram31_run0Rows.map Grid.ofRows
private theorem box35120_1_gram31_run0_eq : (box35120_1_gram30_left.bind (run row35120Orientation.signs 8 0xa976a7646472769096707620609797839073765375817130)) = box35120_1_gram31_run0 := by decide +kernel

private def box35120_1_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram31_run0.bind (run row35120Orientation.signs 4 0xa976a76464727690))).map Grid.toRows)
private def box35120_1_gram31_run8 : Option (Grid 11) := box35120_1_gram31_run8Rows.map Grid.ofRows
private theorem box35120_1_gram31_run8_eq : (box35120_1_gram31_run0.bind (run row35120Orientation.signs 4 0xa976a76464727690)) = box35120_1_gram31_run8 := by decide +kernel

private theorem box35120_1_gram31_run : box35120_1_gram30_left.bind (run row35120Orientation.signs 12 0xa976a7646472769096707620609797839073765375817130) = box35120_1_gram31_run8 :=
  run_from_eq row35120Orientation.signs 8 4 0xa976a7646472769096707620609797839073765375817130 box35120_1_gram31_run0_eq (box35120_1_gram31_run8_eq)

def box35120_1_gram31 : Tree 11 := .close 12 0xa976a7646472769096707620609797839073765375817130
private theorem box35120_1_gram31_checked : box35120_1_gram31.checkToFrom row35120Orientation.signs (fun _ => false) box35120_1_gram30_left = true :=
  Tree.checkToFrom_close_eq box35120_1_gram31_run (by decide +kernel)

private def box35120_1_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram30_right.bind (run row35120Orientation.signs 8 0x209792a6a274428182712180967097839073807376537581847182717130))).map Grid.toRows)
private def box35120_1_gram32_run0 : Option (Grid 11) := box35120_1_gram32_run0Rows.map Grid.ofRows
private theorem box35120_1_gram32_run0_eq : (box35120_1_gram30_right.bind (run row35120Orientation.signs 8 0x209792a6a274428182712180967097839073807376537581847182717130)) = box35120_1_gram32_run0 := by decide +kernel

private def box35120_1_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram32_run0.bind (run row35120Orientation.signs 7 0x209792a6a2744281827121809670))).map Grid.toRows)
private def box35120_1_gram32_run8 : Option (Grid 11) := box35120_1_gram32_run8Rows.map Grid.ofRows
private theorem box35120_1_gram32_run8_eq : (box35120_1_gram32_run0.bind (run row35120Orientation.signs 7 0x209792a6a2744281827121809670)) = box35120_1_gram32_run8 := by decide +kernel

private theorem box35120_1_gram32_run : box35120_1_gram30_right.bind (run row35120Orientation.signs 15 0x209792a6a274428182712180967097839073807376537581847182717130) = box35120_1_gram32_run8 :=
  run_from_eq row35120Orientation.signs 8 7 0x209792a6a274428182712180967097839073807376537581847182717130 box35120_1_gram32_run0_eq (box35120_1_gram32_run8_eq)

def box35120_1_gram32 : Tree 11 := .close 15 0x209792a6a274428182712180967097839073807376537581847182717130
private theorem box35120_1_gram32_checked : box35120_1_gram32.checkToFrom row35120Orientation.signs (fun _ => false) box35120_1_gram30_right = true :=
  Tree.checkToFrom_close_eq box35120_1_gram32_run (by decide +kernel)

def box35120_1_gram30 : Tree 11 := .split 5 0x21806320607282703270 3 7 (119903842321146) box35120_1_gram31 box35120_1_gram32
private theorem box35120_1_gram30_checked : box35120_1_gram30.checkToFrom row35120Orientation.signs (fun _ => false) box35120_1_gram28_right = true :=
  Tree.checkToFrom_split_eq box35120_1_gram30_run box35120_1_gram30_left_eq box35120_1_gram30_right_eq box35120_1_gram31_checked box35120_1_gram32_checked

def box35120_1_gram28 : Tree 11 := .split 5 0x84909180947097838073 0 7 (117323378788146) box35120_1_gram29 box35120_1_gram30
private theorem box35120_1_gram28_checked : box35120_1_gram28.checkToFrom row35120Orientation.signs (fun _ => false) box35120_1_gram27_left = true :=
  Tree.checkToFrom_split_eq box35120_1_gram28_run box35120_1_gram28_left_eq box35120_1_gram28_right_eq box35120_1_gram29_checked box35120_1_gram30_checked

private def box35120_1_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram27_right.bind (run row35120Orientation.signs 8 0x60212180321082712180827071838073))).map Grid.toRows)
private def box35120_1_gram33_run0 : Option (Grid 11) := box35120_1_gram33_run0Rows.map Grid.ofRows
private theorem box35120_1_gram33_run0_eq : (box35120_1_gram27_right.bind (run row35120Orientation.signs 8 0x60212180321082712180827071838073)) = box35120_1_gram33_run0 := by decide +kernel

private theorem box35120_1_gram33_run : box35120_1_gram27_right.bind (run row35120Orientation.signs 8 0x60212180321082712180827071838073) = box35120_1_gram33_run0 :=
  box35120_1_gram33_run0_eq

private def box35120_1_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_1_gram33_run0 0 0 0 7 (117323378788146) false).map Grid.toRows)
private def box35120_1_gram33_left : Option (Grid 11) := box35120_1_gram33_leftRows.map Grid.ofRows
private theorem box35120_1_gram33_left_eq : splitChild? row35120Orientation.signs box35120_1_gram33_run0 0 0 0 7 (117323378788146) false = box35120_1_gram33_left := by decide +kernel

private def box35120_1_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_1_gram33_run0 0 0 0 7 (117323378788146) true).map Grid.toRows)
private def box35120_1_gram33_right : Option (Grid 11) := box35120_1_gram33_rightRows.map Grid.ofRows
private theorem box35120_1_gram33_right_eq : splitChild? row35120Orientation.signs box35120_1_gram33_run0 0 0 0 7 (117323378788146) true = box35120_1_gram33_right := by decide +kernel

private def box35120_1_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram33_left.bind (run row35120Orientation.signs 8 0x983232819271827171402130329892a6a274407242814081827180719670847071307620))).map Grid.toRows)
private def box35120_1_gram34_run0 : Option (Grid 11) := box35120_1_gram34_run0Rows.map Grid.ofRows
private theorem box35120_1_gram34_run0_eq : (box35120_1_gram33_left.bind (run row35120Orientation.signs 8 0x983232819271827171402130329892a6a274407242814081827180719670847071307620)) = box35120_1_gram34_run0 := by decide +kernel

private def box35120_1_gram34_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram34_run0.bind (run row35120Orientation.signs 8 0x983232819271827171402130329892a6a2744072))).map Grid.toRows)
private def box35120_1_gram34_run8 : Option (Grid 11) := box35120_1_gram34_run8Rows.map Grid.ofRows
private theorem box35120_1_gram34_run8_eq : (box35120_1_gram34_run0.bind (run row35120Orientation.signs 8 0x983232819271827171402130329892a6a2744072)) = box35120_1_gram34_run8 := by decide +kernel

private def box35120_1_gram34_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram34_run8.bind (run row35120Orientation.signs 2 0x98323281))).map Grid.toRows)
private def box35120_1_gram34_run16 : Option (Grid 11) := box35120_1_gram34_run16Rows.map Grid.ofRows
private theorem box35120_1_gram34_run16_eq : (box35120_1_gram34_run8.bind (run row35120Orientation.signs 2 0x98323281)) = box35120_1_gram34_run16 := by decide +kernel

private theorem box35120_1_gram34_run : box35120_1_gram33_left.bind (run row35120Orientation.signs 18 0x983232819271827171402130329892a6a274407242814081827180719670847071307620) = box35120_1_gram34_run16 :=
  run_from_eq row35120Orientation.signs 8 10 0x983232819271827171402130329892a6a274407242814081827180719670847071307620 box35120_1_gram34_run0_eq (run_from_eq row35120Orientation.signs 8 2 0x983232819271827171402130329892a6a2744072 box35120_1_gram34_run8_eq (box35120_1_gram34_run16_eq))

def box35120_1_gram34 : Tree 11 := .close 18 0x983232819271827171402130329892a6a274407242814081827180719670847071307620
private theorem box35120_1_gram34_checked : box35120_1_gram34.checkToFrom row35120Orientation.signs (fun _ => false) box35120_1_gram33_left = true :=
  Tree.checkToFrom_close_eq box35120_1_gram34_run (by decide +kernel)

private def box35120_1_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram33_right.bind (run row35120Orientation.signs 8 0x90a4a0629062a281967094709760609792a6a89690768621762196707620612060976072927071307620))).map Grid.toRows)
private def box35120_1_gram35_run0 : Option (Grid 11) := box35120_1_gram35_run0Rows.map Grid.ofRows
private theorem box35120_1_gram35_run0_eq : (box35120_1_gram33_right.bind (run row35120Orientation.signs 8 0x90a4a0629062a281967094709760609792a6a89690768621762196707620612060976072927071307620)) = box35120_1_gram35_run0 := by decide +kernel

private def box35120_1_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram35_run0.bind (run row35120Orientation.signs 8 0x90a4a0629062a281967094709760609792a6a896907686217621))).map Grid.toRows)
private def box35120_1_gram35_run8 : Option (Grid 11) := box35120_1_gram35_run8Rows.map Grid.ofRows
private theorem box35120_1_gram35_run8_eq : (box35120_1_gram35_run0.bind (run row35120Orientation.signs 8 0x90a4a0629062a281967094709760609792a6a896907686217621)) = box35120_1_gram35_run8 := by decide +kernel

private def box35120_1_gram35_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram35_run8.bind (run row35120Orientation.signs 5 0x90a4a0629062a2819670))).map Grid.toRows)
private def box35120_1_gram35_run16 : Option (Grid 11) := box35120_1_gram35_run16Rows.map Grid.ofRows
private theorem box35120_1_gram35_run16_eq : (box35120_1_gram35_run8.bind (run row35120Orientation.signs 5 0x90a4a0629062a2819670)) = box35120_1_gram35_run16 := by decide +kernel

private theorem box35120_1_gram35_run : box35120_1_gram33_right.bind (run row35120Orientation.signs 21 0x90a4a0629062a281967094709760609792a6a89690768621762196707620612060976072927071307620) = box35120_1_gram35_run16 :=
  run_from_eq row35120Orientation.signs 8 13 0x90a4a0629062a281967094709760609792a6a89690768621762196707620612060976072927071307620 box35120_1_gram35_run0_eq (run_from_eq row35120Orientation.signs 8 5 0x90a4a0629062a281967094709760609792a6a896907686217621 box35120_1_gram35_run8_eq (box35120_1_gram35_run16_eq))

def box35120_1_gram35 : Tree 11 := .close 21 0x90a4a0629062a281967094709760609792a6a89690768621762196707620612060976072927071307620
private theorem box35120_1_gram35_checked : box35120_1_gram35.checkToFrom row35120Orientation.signs (fun _ => false) box35120_1_gram33_right = true :=
  Tree.checkToFrom_close_eq box35120_1_gram35_run (by decide +kernel)

def box35120_1_gram33 : Tree 11 := .split 8 0x60212180321082712180827071838073 0 7 (117323378788146) box35120_1_gram34 box35120_1_gram35
private theorem box35120_1_gram33_checked : box35120_1_gram33.checkToFrom row35120Orientation.signs (fun _ => false) box35120_1_gram27_right = true :=
  Tree.checkToFrom_split_eq box35120_1_gram33_run box35120_1_gram33_left_eq box35120_1_gram33_right_eq box35120_1_gram34_checked box35120_1_gram35_checked

def box35120_1_gram27 : Tree 11 := .split 2 0x92838270 3 7 (144961716234878) box35120_1_gram28 box35120_1_gram33
private theorem box35120_1_gram27_checked : box35120_1_gram27.checkToFrom row35120Orientation.signs (fun _ => false) box35120_1_gram26_left = true :=
  Tree.checkToFrom_split_eq box35120_1_gram27_run box35120_1_gram27_left_eq box35120_1_gram27_right_eq box35120_1_gram28_checked box35120_1_gram33_checked

private theorem box35120_1_gram36_run : box35120_1_gram26_right.bind (run row35120Orientation.signs 0 0x0) = box35120_1_gram26_right :=
  run_from_zero row35120Orientation.signs 0 box35120_1_gram26_right

private def box35120_1_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_1_gram26_right 0 0 3 7 (144961716234878) false).map Grid.toRows)
private def box35120_1_gram36_left : Option (Grid 11) := box35120_1_gram36_leftRows.map Grid.ofRows
private theorem box35120_1_gram36_left_eq : splitChild? row35120Orientation.signs box35120_1_gram26_right 0 0 3 7 (144961716234878) false = box35120_1_gram36_left := by decide +kernel

private def box35120_1_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_1_gram26_right 0 0 3 7 (144961716234878) true).map Grid.toRows)
private def box35120_1_gram36_right : Option (Grid 11) := box35120_1_gram36_rightRows.map Grid.ofRows
private theorem box35120_1_gram36_right_eq : splitChild? row35120Orientation.signs box35120_1_gram26_right 0 0 3 7 (144961716234878) true = box35120_1_gram36_right := by decide +kernel

private theorem box35120_1_gram37_run : box35120_1_gram36_left.bind (run row35120Orientation.signs 0 0x0) = box35120_1_gram36_left :=
  run_from_zero row35120Orientation.signs 0 box35120_1_gram36_left

private def box35120_1_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_1_gram36_left 0 0 0 7 (169159435637610) false).map Grid.toRows)
private def box35120_1_gram37_left : Option (Grid 11) := box35120_1_gram37_leftRows.map Grid.ofRows
private theorem box35120_1_gram37_left_eq : splitChild? row35120Orientation.signs box35120_1_gram36_left 0 0 0 7 (169159435637610) false = box35120_1_gram37_left := by decide +kernel

private def box35120_1_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_1_gram36_left 0 0 0 7 (169159435637610) true).map Grid.toRows)
private def box35120_1_gram37_right : Option (Grid 11) := box35120_1_gram37_rightRows.map Grid.ofRows
private theorem box35120_1_gram37_right_eq : splitChild? row35120Orientation.signs box35120_1_gram36_left 0 0 0 7 (169159435637610) true = box35120_1_gram37_right := by decide +kernel

private def box35120_1_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram37_left.bind (run row35120Orientation.signs 7 0x7653607221306320758132707130))).map Grid.toRows)
private def box35120_1_gram38_run0 : Option (Grid 11) := box35120_1_gram38_run0Rows.map Grid.ofRows
private theorem box35120_1_gram38_run0_eq : (box35120_1_gram37_left.bind (run row35120Orientation.signs 7 0x7653607221306320758132707130)) = box35120_1_gram38_run0 := by decide +kernel

private theorem box35120_1_gram38_run : box35120_1_gram37_left.bind (run row35120Orientation.signs 7 0x7653607221306320758132707130) = box35120_1_gram38_run0 :=
  box35120_1_gram38_run0_eq

private def box35120_1_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_1_gram38_run0 0 0 3 7 (119903842321146) false).map Grid.toRows)
private def box35120_1_gram38_left : Option (Grid 11) := box35120_1_gram38_leftRows.map Grid.ofRows
private theorem box35120_1_gram38_left_eq : splitChild? row35120Orientation.signs box35120_1_gram38_run0 0 0 3 7 (119903842321146) false = box35120_1_gram38_left := by decide +kernel

private def box35120_1_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_1_gram38_run0 0 0 3 7 (119903842321146) true).map Grid.toRows)
private def box35120_1_gram38_right : Option (Grid 11) := box35120_1_gram38_rightRows.map Grid.ofRows
private theorem box35120_1_gram38_right_eq : splitChild? row35120Orientation.signs box35120_1_gram38_run0 0 0 3 7 (119903842321146) true = box35120_1_gram38_right := by decide +kernel

private def box35120_1_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram38_left.bind (run row35120Orientation.signs 8 0x90766072769076206097765363706398865376536072967063706320978390838073765360727581327071306320))).map Grid.toRows)
private def box35120_1_gram39_run0 : Option (Grid 11) := box35120_1_gram39_run0Rows.map Grid.ofRows
private theorem box35120_1_gram39_run0_eq : (box35120_1_gram38_left.bind (run row35120Orientation.signs 8 0x90766072769076206097765363706398865376536072967063706320978390838073765360727581327071306320)) = box35120_1_gram39_run0 := by decide +kernel

private def box35120_1_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram39_run0.bind (run row35120Orientation.signs 8 0x907660727690762060977653637063988653765360729670637063209783))).map Grid.toRows)
private def box35120_1_gram39_run8 : Option (Grid 11) := box35120_1_gram39_run8Rows.map Grid.ofRows
private theorem box35120_1_gram39_run8_eq : (box35120_1_gram39_run0.bind (run row35120Orientation.signs 8 0x907660727690762060977653637063988653765360729670637063209783)) = box35120_1_gram39_run8 := by decide +kernel

private def box35120_1_gram39_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram39_run8.bind (run row35120Orientation.signs 7 0x9076607276907620609776536370))).map Grid.toRows)
private def box35120_1_gram39_run16 : Option (Grid 11) := box35120_1_gram39_run16Rows.map Grid.ofRows
private theorem box35120_1_gram39_run16_eq : (box35120_1_gram39_run8.bind (run row35120Orientation.signs 7 0x9076607276907620609776536370)) = box35120_1_gram39_run16 := by decide +kernel

private theorem box35120_1_gram39_run : box35120_1_gram38_left.bind (run row35120Orientation.signs 23 0x90766072769076206097765363706398865376536072967063706320978390838073765360727581327071306320) = box35120_1_gram39_run16 :=
  run_from_eq row35120Orientation.signs 8 15 0x90766072769076206097765363706398865376536072967063706320978390838073765360727581327071306320 box35120_1_gram39_run0_eq (run_from_eq row35120Orientation.signs 8 7 0x907660727690762060977653637063988653765360729670637063209783 box35120_1_gram39_run8_eq (box35120_1_gram39_run16_eq))

def box35120_1_gram39 : Tree 11 := .close 23 0x90766072769076206097765363706398865376536072967063706320978390838073765360727581327071306320
private theorem box35120_1_gram39_checked : box35120_1_gram39.checkToFrom row35120Orientation.signs (fun _ => false) box35120_1_gram38_left = true :=
  Tree.checkToFrom_close_eq box35120_1_gram39_run (by decide +kernel)

private def box35120_1_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram38_right.bind (run row35120Orientation.signs 8 0x709390766072762176206120607260212180978380737653827171306320))).map Grid.toRows)
private def box35120_1_gram40_run0 : Option (Grid 11) := box35120_1_gram40_run0Rows.map Grid.ofRows
private theorem box35120_1_gram40_run0_eq : (box35120_1_gram38_right.bind (run row35120Orientation.signs 8 0x709390766072762176206120607260212180978380737653827171306320)) = box35120_1_gram40_run0 := by decide +kernel

private def box35120_1_gram40_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram40_run0.bind (run row35120Orientation.signs 7 0x7093907660727621762061206072))).map Grid.toRows)
private def box35120_1_gram40_run8 : Option (Grid 11) := box35120_1_gram40_run8Rows.map Grid.ofRows
private theorem box35120_1_gram40_run8_eq : (box35120_1_gram40_run0.bind (run row35120Orientation.signs 7 0x7093907660727621762061206072)) = box35120_1_gram40_run8 := by decide +kernel

private theorem box35120_1_gram40_run : box35120_1_gram38_right.bind (run row35120Orientation.signs 15 0x709390766072762176206120607260212180978380737653827171306320) = box35120_1_gram40_run8 :=
  run_from_eq row35120Orientation.signs 8 7 0x709390766072762176206120607260212180978380737653827171306320 box35120_1_gram40_run0_eq (box35120_1_gram40_run8_eq)

def box35120_1_gram40 : Tree 11 := .close 15 0x709390766072762176206120607260212180978380737653827171306320
private theorem box35120_1_gram40_checked : box35120_1_gram40.checkToFrom row35120Orientation.signs (fun _ => false) box35120_1_gram38_right = true :=
  Tree.checkToFrom_close_eq box35120_1_gram40_run (by decide +kernel)

def box35120_1_gram38 : Tree 11 := .split 7 0x7653607221306320758132707130 3 7 (119903842321146) box35120_1_gram39 box35120_1_gram40
private theorem box35120_1_gram38_checked : box35120_1_gram38.checkToFrom row35120Orientation.signs (fun _ => false) box35120_1_gram37_left = true :=
  Tree.checkToFrom_split_eq box35120_1_gram38_run box35120_1_gram38_left_eq box35120_1_gram38_right_eq box35120_1_gram39_checked box35120_1_gram40_checked

private theorem box35120_1_gram41_run : box35120_1_gram37_right.bind (run row35120Orientation.signs 0 0x0) = box35120_1_gram37_right :=
  run_from_zero row35120Orientation.signs 0 box35120_1_gram37_right

private def box35120_1_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_1_gram37_right 0 0 3 7 (119903842321146) false).map Grid.toRows)
private def box35120_1_gram41_left : Option (Grid 11) := box35120_1_gram41_leftRows.map Grid.ofRows
private theorem box35120_1_gram41_left_eq : splitChild? row35120Orientation.signs box35120_1_gram37_right 0 0 3 7 (119903842321146) false = box35120_1_gram41_left := by decide +kernel

private def box35120_1_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_1_gram37_right 0 0 3 7 (119903842321146) true).map Grid.toRows)
private def box35120_1_gram41_right : Option (Grid 11) := box35120_1_gram41_rightRows.map Grid.ofRows
private theorem box35120_1_gram41_right_eq : splitChild? row35120Orientation.signs box35120_1_gram37_right 0 0 3 7 (119903842321146) true = box35120_1_gram41_right := by decide +kernel

private def box35120_1_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram41_left.bind (run row35120Orientation.signs 8 0x60727653632097836072758132707130))).map Grid.toRows)
private def box35120_1_gram42_run0 : Option (Grid 11) := box35120_1_gram42_run0Rows.map Grid.ofRows
private theorem box35120_1_gram42_run0_eq : (box35120_1_gram41_left.bind (run row35120Orientation.signs 8 0x60727653632097836072758132707130)) = box35120_1_gram42_run0 := by decide +kernel

private theorem box35120_1_gram42_run : box35120_1_gram41_left.bind (run row35120Orientation.signs 8 0x60727653632097836072758132707130) = box35120_1_gram42_run0 :=
  box35120_1_gram42_run0_eq

private def box35120_1_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_1_gram42_run0 0 0 0 7 (182118449849976) false).map Grid.toRows)
private def box35120_1_gram42_left : Option (Grid 11) := box35120_1_gram42_leftRows.map Grid.ofRows
private theorem box35120_1_gram42_left_eq : splitChild? row35120Orientation.signs box35120_1_gram42_run0 0 0 0 7 (182118449849976) false = box35120_1_gram42_left := by decide +kernel

private def box35120_1_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_1_gram42_run0 0 0 0 7 (182118449849976) true).map Grid.toRows)
private def box35120_1_gram42_right : Option (Grid 11) := box35120_1_gram42_rightRows.map Grid.ofRows
private theorem box35120_1_gram42_right_eq : splitChild? row35120Orientation.signs box35120_1_gram42_run0 0 0 0 7 (182118449849976) true = box35120_1_gram42_right := by decide +kernel

private def box35120_1_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram42_left.bind (run row35120Orientation.signs 8 0x92a6a253a596526396706398865376536072967063207653607252812130632092839083957382738073765360727581327071306320))).map Grid.toRows)
private def box35120_1_gram43_run0 : Option (Grid 11) := box35120_1_gram43_run0Rows.map Grid.ofRows
private theorem box35120_1_gram43_run0_eq : (box35120_1_gram42_left.bind (run row35120Orientation.signs 8 0x92a6a253a596526396706398865376536072967063207653607252812130632092839083957382738073765360727581327071306320)) = box35120_1_gram43_run0 := by decide +kernel

private def box35120_1_gram43_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram43_run0.bind (run row35120Orientation.signs 8 0x92a6a253a5965263967063988653765360729670632076536072528121306320928390839573))).map Grid.toRows)
private def box35120_1_gram43_run8 : Option (Grid 11) := box35120_1_gram43_run8Rows.map Grid.ofRows
private theorem box35120_1_gram43_run8_eq : (box35120_1_gram43_run0.bind (run row35120Orientation.signs 8 0x92a6a253a5965263967063988653765360729670632076536072528121306320928390839573)) = box35120_1_gram43_run8 := by decide +kernel

private def box35120_1_gram43_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram43_run8.bind (run row35120Orientation.signs 8 0x92a6a253a59652639670639886537653607296706320))).map Grid.toRows)
private def box35120_1_gram43_run16 : Option (Grid 11) := box35120_1_gram43_run16Rows.map Grid.ofRows
private theorem box35120_1_gram43_run16_eq : (box35120_1_gram43_run8.bind (run row35120Orientation.signs 8 0x92a6a253a59652639670639886537653607296706320)) = box35120_1_gram43_run16 := by decide +kernel

private def box35120_1_gram43_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram43_run16.bind (run row35120Orientation.signs 3 0x92a6a253a596))).map Grid.toRows)
private def box35120_1_gram43_run24 : Option (Grid 11) := box35120_1_gram43_run24Rows.map Grid.ofRows
private theorem box35120_1_gram43_run24_eq : (box35120_1_gram43_run16.bind (run row35120Orientation.signs 3 0x92a6a253a596)) = box35120_1_gram43_run24 := by decide +kernel

private theorem box35120_1_gram43_run : box35120_1_gram42_left.bind (run row35120Orientation.signs 27 0x92a6a253a596526396706398865376536072967063207653607252812130632092839083957382738073765360727581327071306320) = box35120_1_gram43_run24 :=
  run_from_eq row35120Orientation.signs 8 19 0x92a6a253a596526396706398865376536072967063207653607252812130632092839083957382738073765360727581327071306320 box35120_1_gram43_run0_eq (run_from_eq row35120Orientation.signs 8 11 0x92a6a253a5965263967063988653765360729670632076536072528121306320928390839573 box35120_1_gram43_run8_eq (run_from_eq row35120Orientation.signs 8 3 0x92a6a253a59652639670639886537653607296706320 box35120_1_gram43_run16_eq (box35120_1_gram43_run24_eq)))

def box35120_1_gram43 : Tree 11 := .close 27 0x92a6a253a596526396706398865376536072967063207653607252812130632092839083957382738073765360727581327071306320
private theorem box35120_1_gram43_checked : box35120_1_gram43.checkToFrom row35120Orientation.signs (fun _ => false) box35120_1_gram42_left = true :=
  Tree.checkToFrom_close_eq box35120_1_gram43_run (by decide +kernel)

private def box35120_1_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram42_right.bind (run row35120Orientation.signs 6 0x967076536320908380733270))).map Grid.toRows)
private def box35120_1_gram44_run0 : Option (Grid 11) := box35120_1_gram44_run0Rows.map Grid.ofRows
private theorem box35120_1_gram44_run0_eq : (box35120_1_gram42_right.bind (run row35120Orientation.signs 6 0x967076536320908380733270)) = box35120_1_gram44_run0 := by decide +kernel

private theorem box35120_1_gram44_run : box35120_1_gram42_right.bind (run row35120Orientation.signs 6 0x967076536320908380733270) = box35120_1_gram44_run0 :=
  box35120_1_gram44_run0_eq

private def box35120_1_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_1_gram44_run0 0 0 3 7 (107374905364280) false).map Grid.toRows)
private def box35120_1_gram44_left : Option (Grid 11) := box35120_1_gram44_leftRows.map Grid.ofRows
private theorem box35120_1_gram44_left_eq : splitChild? row35120Orientation.signs box35120_1_gram44_run0 0 0 3 7 (107374905364280) false = box35120_1_gram44_left := by decide +kernel

private def box35120_1_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_1_gram44_run0 0 0 3 7 (107374905364280) true).map Grid.toRows)
private def box35120_1_gram44_right : Option (Grid 11) := box35120_1_gram44_rightRows.map Grid.ofRows
private theorem box35120_1_gram44_right_eq : splitChild? row35120Orientation.signs box35120_1_gram44_run0 0 0 3 7 (107374905364280) true = box35120_1_gram44_right := by decide +kernel

private def box35120_1_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram44_left.bind (run row35120Orientation.signs 8 0x92a6a274a7914281218092838273917384717130))).map Grid.toRows)
private def box35120_1_gram45_run0 : Option (Grid 11) := box35120_1_gram45_run0Rows.map Grid.ofRows
private theorem box35120_1_gram45_run0_eq : (box35120_1_gram44_left.bind (run row35120Orientation.signs 8 0x92a6a274a7914281218092838273917384717130)) = box35120_1_gram45_run0 := by decide +kernel

private def box35120_1_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram45_run0.bind (run row35120Orientation.signs 2 0x92a6a274))).map Grid.toRows)
private def box35120_1_gram45_run8 : Option (Grid 11) := box35120_1_gram45_run8Rows.map Grid.ofRows
private theorem box35120_1_gram45_run8_eq : (box35120_1_gram45_run0.bind (run row35120Orientation.signs 2 0x92a6a274)) = box35120_1_gram45_run8 := by decide +kernel

private theorem box35120_1_gram45_run : box35120_1_gram44_left.bind (run row35120Orientation.signs 10 0x92a6a274a7914281218092838273917384717130) = box35120_1_gram45_run8 :=
  run_from_eq row35120Orientation.signs 8 2 0x92a6a274a7914281218092838273917384717130 box35120_1_gram45_run0_eq (box35120_1_gram45_run8_eq)

def box35120_1_gram45 : Tree 11 := .close 10 0x92a6a274a7914281218092838273917384717130
private theorem box35120_1_gram45_checked : box35120_1_gram45.checkToFrom row35120Orientation.signs (fun _ => false) box35120_1_gram44_left = true :=
  Tree.checkToFrom_close_eq box35120_1_gram45_run (by decide +kernel)

private def box35120_1_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram44_right.bind (run row35120Orientation.signs 8 0x92a6a2749283a791428182739173217384717130))).map Grid.toRows)
private def box35120_1_gram46_run0 : Option (Grid 11) := box35120_1_gram46_run0Rows.map Grid.ofRows
private theorem box35120_1_gram46_run0_eq : (box35120_1_gram44_right.bind (run row35120Orientation.signs 8 0x92a6a2749283a791428182739173217384717130)) = box35120_1_gram46_run0 := by decide +kernel

private def box35120_1_gram46_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram46_run0.bind (run row35120Orientation.signs 2 0x92a6a274))).map Grid.toRows)
private def box35120_1_gram46_run8 : Option (Grid 11) := box35120_1_gram46_run8Rows.map Grid.ofRows
private theorem box35120_1_gram46_run8_eq : (box35120_1_gram46_run0.bind (run row35120Orientation.signs 2 0x92a6a274)) = box35120_1_gram46_run8 := by decide +kernel

private theorem box35120_1_gram46_run : box35120_1_gram44_right.bind (run row35120Orientation.signs 10 0x92a6a2749283a791428182739173217384717130) = box35120_1_gram46_run8 :=
  run_from_eq row35120Orientation.signs 8 2 0x92a6a2749283a791428182739173217384717130 box35120_1_gram46_run0_eq (box35120_1_gram46_run8_eq)

def box35120_1_gram46 : Tree 11 := .close 10 0x92a6a2749283a791428182739173217384717130
private theorem box35120_1_gram46_checked : box35120_1_gram46.checkToFrom row35120Orientation.signs (fun _ => false) box35120_1_gram44_right = true :=
  Tree.checkToFrom_close_eq box35120_1_gram46_run (by decide +kernel)

def box35120_1_gram44 : Tree 11 := .split 6 0x967076536320908380733270 3 7 (107374905364280) box35120_1_gram45 box35120_1_gram46
private theorem box35120_1_gram44_checked : box35120_1_gram44.checkToFrom row35120Orientation.signs (fun _ => false) box35120_1_gram42_right = true :=
  Tree.checkToFrom_split_eq box35120_1_gram44_run box35120_1_gram44_left_eq box35120_1_gram44_right_eq box35120_1_gram45_checked box35120_1_gram46_checked

def box35120_1_gram42 : Tree 11 := .split 8 0x60727653632097836072758132707130 0 7 (182118449849976) box35120_1_gram43 box35120_1_gram44
private theorem box35120_1_gram42_checked : box35120_1_gram42.checkToFrom row35120Orientation.signs (fun _ => false) box35120_1_gram41_left = true :=
  Tree.checkToFrom_split_eq box35120_1_gram42_run box35120_1_gram42_left_eq box35120_1_gram42_right_eq box35120_1_gram43_checked box35120_1_gram44_checked

private def box35120_1_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram41_right.bind (run row35120Orientation.signs 7 0x6072765363209783607275813270))).map Grid.toRows)
private def box35120_1_gram47_run0 : Option (Grid 11) := box35120_1_gram47_run0Rows.map Grid.ofRows
private theorem box35120_1_gram47_run0_eq : (box35120_1_gram41_right.bind (run row35120Orientation.signs 7 0x6072765363209783607275813270)) = box35120_1_gram47_run0 := by decide +kernel

private theorem box35120_1_gram47_run : box35120_1_gram41_right.bind (run row35120Orientation.signs 7 0x6072765363209783607275813270) = box35120_1_gram47_run0 :=
  box35120_1_gram47_run0_eq

private def box35120_1_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_1_gram47_run0 0 0 0 7 (182118449849976) false).map Grid.toRows)
private def box35120_1_gram47_left : Option (Grid 11) := box35120_1_gram47_leftRows.map Grid.ofRows
private theorem box35120_1_gram47_left_eq : splitChild? row35120Orientation.signs box35120_1_gram47_run0 0 0 0 7 (182118449849976) false = box35120_1_gram47_left := by decide +kernel

private def box35120_1_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_1_gram47_run0 0 0 0 7 (182118449849976) true).map Grid.toRows)
private def box35120_1_gram47_right : Option (Grid 11) := box35120_1_gram47_rightRows.map Grid.ofRows
private theorem box35120_1_gram47_right_eq : splitChild? row35120Orientation.signs box35120_1_gram47_run0 0 0 0 7 (182118449849976) true = box35120_1_gram47_right := by decide +kernel

private def box35120_1_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram47_left.bind (run row35120Orientation.signs 8 0x706260977621618576828132827186216120607281328271218090838073765375818271327071306320))).map Grid.toRows)
private def box35120_1_gram48_run0 : Option (Grid 11) := box35120_1_gram48_run0Rows.map Grid.ofRows
private theorem box35120_1_gram48_run0_eq : (box35120_1_gram47_left.bind (run row35120Orientation.signs 8 0x706260977621618576828132827186216120607281328271218090838073765375818271327071306320)) = box35120_1_gram48_run0 := by decide +kernel

private def box35120_1_gram48_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram48_run0.bind (run row35120Orientation.signs 8 0x7062609776216185768281328271862161206072813282712180))).map Grid.toRows)
private def box35120_1_gram48_run8 : Option (Grid 11) := box35120_1_gram48_run8Rows.map Grid.ofRows
private theorem box35120_1_gram48_run8_eq : (box35120_1_gram48_run0.bind (run row35120Orientation.signs 8 0x7062609776216185768281328271862161206072813282712180)) = box35120_1_gram48_run8 := by decide +kernel

private def box35120_1_gram48_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram48_run8.bind (run row35120Orientation.signs 5 0x70626097762161857682))).map Grid.toRows)
private def box35120_1_gram48_run16 : Option (Grid 11) := box35120_1_gram48_run16Rows.map Grid.ofRows
private theorem box35120_1_gram48_run16_eq : (box35120_1_gram48_run8.bind (run row35120Orientation.signs 5 0x70626097762161857682)) = box35120_1_gram48_run16 := by decide +kernel

private theorem box35120_1_gram48_run : box35120_1_gram47_left.bind (run row35120Orientation.signs 21 0x706260977621618576828132827186216120607281328271218090838073765375818271327071306320) = box35120_1_gram48_run16 :=
  run_from_eq row35120Orientation.signs 8 13 0x706260977621618576828132827186216120607281328271218090838073765375818271327071306320 box35120_1_gram48_run0_eq (run_from_eq row35120Orientation.signs 8 5 0x7062609776216185768281328271862161206072813282712180 box35120_1_gram48_run8_eq (box35120_1_gram48_run16_eq))

def box35120_1_gram48 : Tree 11 := .close 21 0x706260977621618576828132827186216120607281328271218090838073765375818271327071306320
private theorem box35120_1_gram48_checked : box35120_1_gram48.checkToFrom row35120Orientation.signs (fun _ => false) box35120_1_gram47_left = true :=
  Tree.checkToFrom_close_eq box35120_1_gram48_run (by decide +kernel)

private def box35120_1_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram47_right.bind (run row35120Orientation.signs 8 0x967076536072632076536072758163207653327071306320))).map Grid.toRows)
private def box35120_1_gram49_run0 : Option (Grid 11) := box35120_1_gram49_run0Rows.map Grid.ofRows
private theorem box35120_1_gram49_run0_eq : (box35120_1_gram47_right.bind (run row35120Orientation.signs 8 0x967076536072632076536072758163207653327071306320)) = box35120_1_gram49_run0 := by decide +kernel

private def box35120_1_gram49_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram49_run0.bind (run row35120Orientation.signs 4 0x9670765360726320))).map Grid.toRows)
private def box35120_1_gram49_run8 : Option (Grid 11) := box35120_1_gram49_run8Rows.map Grid.ofRows
private theorem box35120_1_gram49_run8_eq : (box35120_1_gram49_run0.bind (run row35120Orientation.signs 4 0x9670765360726320)) = box35120_1_gram49_run8 := by decide +kernel

private theorem box35120_1_gram49_run : box35120_1_gram47_right.bind (run row35120Orientation.signs 12 0x967076536072632076536072758163207653327071306320) = box35120_1_gram49_run8 :=
  run_from_eq row35120Orientation.signs 8 4 0x967076536072632076536072758163207653327071306320 box35120_1_gram49_run0_eq (box35120_1_gram49_run8_eq)

private def box35120_1_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_1_gram49_run8 0 0 3 7 (132432779278012) false).map Grid.toRows)
private def box35120_1_gram49_left : Option (Grid 11) := box35120_1_gram49_leftRows.map Grid.ofRows
private theorem box35120_1_gram49_left_eq : splitChild? row35120Orientation.signs box35120_1_gram49_run8 0 0 3 7 (132432779278012) false = box35120_1_gram49_left := by decide +kernel

private def box35120_1_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_1_gram49_run8 0 0 3 7 (132432779278012) true).map Grid.toRows)
private def box35120_1_gram49_right : Option (Grid 11) := box35120_1_gram49_rightRows.map Grid.ofRows
private theorem box35120_1_gram49_right_eq : splitChild? row35120Orientation.signs box35120_1_gram49_run8 0 0 3 7 (132432779278012) true = box35120_1_gram49_right := by decide +kernel

private def box35120_1_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram49_left.bind (run row35120Orientation.signs 8 0x92a6a2749283a791428184718271918021809783917380733270))).map Grid.toRows)
private def box35120_1_gram50_run0 : Option (Grid 11) := box35120_1_gram50_run0Rows.map Grid.ofRows
private theorem box35120_1_gram50_run0_eq : (box35120_1_gram49_left.bind (run row35120Orientation.signs 8 0x92a6a2749283a791428184718271918021809783917380733270)) = box35120_1_gram50_run0 := by decide +kernel

private def box35120_1_gram50_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram50_run0.bind (run row35120Orientation.signs 5 0x92a6a2749283a7914281))).map Grid.toRows)
private def box35120_1_gram50_run8 : Option (Grid 11) := box35120_1_gram50_run8Rows.map Grid.ofRows
private theorem box35120_1_gram50_run8_eq : (box35120_1_gram50_run0.bind (run row35120Orientation.signs 5 0x92a6a2749283a7914281)) = box35120_1_gram50_run8 := by decide +kernel

private theorem box35120_1_gram50_run : box35120_1_gram49_left.bind (run row35120Orientation.signs 13 0x92a6a2749283a791428184718271918021809783917380733270) = box35120_1_gram50_run8 :=
  run_from_eq row35120Orientation.signs 8 5 0x92a6a2749283a791428184718271918021809783917380733270 box35120_1_gram50_run0_eq (box35120_1_gram50_run8_eq)

def box35120_1_gram50 : Tree 11 := .close 13 0x92a6a2749283a791428184718271918021809783917380733270
private theorem box35120_1_gram50_checked : box35120_1_gram50.checkToFrom row35120Orientation.signs (fun _ => false) box35120_1_gram49_left = true :=
  Tree.checkToFrom_close_eq box35120_1_gram50_run (by decide +kernel)

private def box35120_1_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram49_right.bind (run row35120Orientation.signs 8 0x92a6a2749283a79142818471827191802180908380738271))).map Grid.toRows)
private def box35120_1_gram51_run0 : Option (Grid 11) := box35120_1_gram51_run0Rows.map Grid.ofRows
private theorem box35120_1_gram51_run0_eq : (box35120_1_gram49_right.bind (run row35120Orientation.signs 8 0x92a6a2749283a79142818471827191802180908380738271)) = box35120_1_gram51_run0 := by decide +kernel

private def box35120_1_gram51_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram51_run0.bind (run row35120Orientation.signs 4 0x92a6a2749283a791))).map Grid.toRows)
private def box35120_1_gram51_run8 : Option (Grid 11) := box35120_1_gram51_run8Rows.map Grid.ofRows
private theorem box35120_1_gram51_run8_eq : (box35120_1_gram51_run0.bind (run row35120Orientation.signs 4 0x92a6a2749283a791)) = box35120_1_gram51_run8 := by decide +kernel

private theorem box35120_1_gram51_run : box35120_1_gram49_right.bind (run row35120Orientation.signs 12 0x92a6a2749283a79142818471827191802180908380738271) = box35120_1_gram51_run8 :=
  run_from_eq row35120Orientation.signs 8 4 0x92a6a2749283a79142818471827191802180908380738271 box35120_1_gram51_run0_eq (box35120_1_gram51_run8_eq)

def box35120_1_gram51 : Tree 11 := .close 12 0x92a6a2749283a79142818471827191802180908380738271
private theorem box35120_1_gram51_checked : box35120_1_gram51.checkToFrom row35120Orientation.signs (fun _ => false) box35120_1_gram49_right = true :=
  Tree.checkToFrom_close_eq box35120_1_gram51_run (by decide +kernel)

def box35120_1_gram49 : Tree 11 := .split 12 0x967076536072632076536072758163207653327071306320 3 7 (132432779278012) box35120_1_gram50 box35120_1_gram51
private theorem box35120_1_gram49_checked : box35120_1_gram49.checkToFrom row35120Orientation.signs (fun _ => false) box35120_1_gram47_right = true :=
  Tree.checkToFrom_split_eq box35120_1_gram49_run box35120_1_gram49_left_eq box35120_1_gram49_right_eq box35120_1_gram50_checked box35120_1_gram51_checked

def box35120_1_gram47 : Tree 11 := .split 7 0x6072765363209783607275813270 0 7 (182118449849976) box35120_1_gram48 box35120_1_gram49
private theorem box35120_1_gram47_checked : box35120_1_gram47.checkToFrom row35120Orientation.signs (fun _ => false) box35120_1_gram41_right = true :=
  Tree.checkToFrom_split_eq box35120_1_gram47_run box35120_1_gram47_left_eq box35120_1_gram47_right_eq box35120_1_gram48_checked box35120_1_gram49_checked

def box35120_1_gram41 : Tree 11 := .split 0 0x0 3 7 (119903842321146) box35120_1_gram42 box35120_1_gram47
private theorem box35120_1_gram41_checked : box35120_1_gram41.checkToFrom row35120Orientation.signs (fun _ => false) box35120_1_gram37_right = true :=
  Tree.checkToFrom_split_eq box35120_1_gram41_run box35120_1_gram41_left_eq box35120_1_gram41_right_eq box35120_1_gram42_checked box35120_1_gram47_checked

def box35120_1_gram37 : Tree 11 := .split 0 0x0 0 7 (169159435637610) box35120_1_gram38 box35120_1_gram41
private theorem box35120_1_gram37_checked : box35120_1_gram37.checkToFrom row35120Orientation.signs (fun _ => false) box35120_1_gram36_left = true :=
  Tree.checkToFrom_split_eq box35120_1_gram37_run box35120_1_gram37_left_eq box35120_1_gram37_right_eq box35120_1_gram38_checked box35120_1_gram41_checked

private def box35120_1_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram36_right.bind (run row35120Orientation.signs 1 0x3287))).map Grid.toRows)
private def box35120_1_gram52_run0 : Option (Grid 11) := box35120_1_gram52_run0Rows.map Grid.ofRows
private theorem box35120_1_gram52_run0_eq : (box35120_1_gram36_right.bind (run row35120Orientation.signs 1 0x3287)) = box35120_1_gram52_run0 := by decide +kernel

private theorem box35120_1_gram52_run : box35120_1_gram36_right.bind (run row35120Orientation.signs 1 0x3287) = box35120_1_gram52_run0 :=
  box35120_1_gram52_run0_eq

private def box35120_1_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_1_gram52_run0 0 0 0 7 (169159435637610) false).map Grid.toRows)
private def box35120_1_gram52_left : Option (Grid 11) := box35120_1_gram52_leftRows.map Grid.ofRows
private theorem box35120_1_gram52_left_eq : splitChild? row35120Orientation.signs box35120_1_gram52_run0 0 0 0 7 (169159435637610) false = box35120_1_gram52_left := by decide +kernel

private def box35120_1_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_1_gram52_run0 0 0 0 7 (169159435637610) true).map Grid.toRows)
private def box35120_1_gram52_right : Option (Grid 11) := box35120_1_gram52_rightRows.map Grid.ofRows
private theorem box35120_1_gram52_right_eq : splitChild? row35120Orientation.signs box35120_1_gram52_run0 0 0 0 7 (169159435637610) true = box35120_1_gram52_right := by decide +kernel

private def box35120_1_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram52_left.bind (run row35120Orientation.signs 8 0x607276828621612060727682862161208271218082712130807360727130))).map Grid.toRows)
private def box35120_1_gram53_run0 : Option (Grid 11) := box35120_1_gram53_run0Rows.map Grid.ofRows
private theorem box35120_1_gram53_run0_eq : (box35120_1_gram52_left.bind (run row35120Orientation.signs 8 0x607276828621612060727682862161208271218082712130807360727130)) = box35120_1_gram53_run0 := by decide +kernel

private def box35120_1_gram53_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram53_run0.bind (run row35120Orientation.signs 7 0x6072768286216120607276828621))).map Grid.toRows)
private def box35120_1_gram53_run8 : Option (Grid 11) := box35120_1_gram53_run8Rows.map Grid.ofRows
private theorem box35120_1_gram53_run8_eq : (box35120_1_gram53_run0.bind (run row35120Orientation.signs 7 0x6072768286216120607276828621)) = box35120_1_gram53_run8 := by decide +kernel

private theorem box35120_1_gram53_run : box35120_1_gram52_left.bind (run row35120Orientation.signs 15 0x607276828621612060727682862161208271218082712130807360727130) = box35120_1_gram53_run8 :=
  run_from_eq row35120Orientation.signs 8 7 0x607276828621612060727682862161208271218082712130807360727130 box35120_1_gram53_run0_eq (box35120_1_gram53_run8_eq)

private def box35120_1_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_1_gram53_run8 0 0 3 7 (170019590148610) false).map Grid.toRows)
private def box35120_1_gram53_left : Option (Grid 11) := box35120_1_gram53_leftRows.map Grid.ofRows
private theorem box35120_1_gram53_left_eq : splitChild? row35120Orientation.signs box35120_1_gram53_run8 0 0 3 7 (170019590148610) false = box35120_1_gram53_left := by decide +kernel

private def box35120_1_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_1_gram53_run8 0 0 3 7 (170019590148610) true).map Grid.toRows)
private def box35120_1_gram53_right : Option (Grid 11) := box35120_1_gram53_rightRows.map Grid.ofRows
private theorem box35120_1_gram53_right_eq : splitChild? row35120Orientation.signs box35120_1_gram53_run8 0 0 3 7 (170019590148610) true = box35120_1_gram53_right := by decide +kernel

private def box35120_1_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram53_left.bind (run row35120Orientation.signs 8 0x92a6a2749283a791428182719180218096709783807384713270))).map Grid.toRows)
private def box35120_1_gram54_run0 : Option (Grid 11) := box35120_1_gram54_run0Rows.map Grid.ofRows
private theorem box35120_1_gram54_run0_eq : (box35120_1_gram53_left.bind (run row35120Orientation.signs 8 0x92a6a2749283a791428182719180218096709783807384713270)) = box35120_1_gram54_run0 := by decide +kernel

private def box35120_1_gram54_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram54_run0.bind (run row35120Orientation.signs 5 0x92a6a2749283a7914281))).map Grid.toRows)
private def box35120_1_gram54_run8 : Option (Grid 11) := box35120_1_gram54_run8Rows.map Grid.ofRows
private theorem box35120_1_gram54_run8_eq : (box35120_1_gram54_run0.bind (run row35120Orientation.signs 5 0x92a6a2749283a7914281)) = box35120_1_gram54_run8 := by decide +kernel

private theorem box35120_1_gram54_run : box35120_1_gram53_left.bind (run row35120Orientation.signs 13 0x92a6a2749283a791428182719180218096709783807384713270) = box35120_1_gram54_run8 :=
  run_from_eq row35120Orientation.signs 8 5 0x92a6a2749283a791428182719180218096709783807384713270 box35120_1_gram54_run0_eq (box35120_1_gram54_run8_eq)

def box35120_1_gram54 : Tree 11 := .close 13 0x92a6a2749283a791428182719180218096709783807384713270
private theorem box35120_1_gram54_checked : box35120_1_gram54.checkToFrom row35120Orientation.signs (fun _ => false) box35120_1_gram53_left = true :=
  Tree.checkToFrom_close_eq box35120_1_gram54_run (by decide +kernel)

private def box35120_1_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram53_right.bind (run row35120Orientation.signs 8 0x7083806282712180609797838073762171306120))).map Grid.toRows)
private def box35120_1_gram55_run0 : Option (Grid 11) := box35120_1_gram55_run0Rows.map Grid.ofRows
private theorem box35120_1_gram55_run0_eq : (box35120_1_gram53_right.bind (run row35120Orientation.signs 8 0x7083806282712180609797838073762171306120)) = box35120_1_gram55_run0 := by decide +kernel

private def box35120_1_gram55_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram55_run0.bind (run row35120Orientation.signs 2 0x70838062))).map Grid.toRows)
private def box35120_1_gram55_run8 : Option (Grid 11) := box35120_1_gram55_run8Rows.map Grid.ofRows
private theorem box35120_1_gram55_run8_eq : (box35120_1_gram55_run0.bind (run row35120Orientation.signs 2 0x70838062)) = box35120_1_gram55_run8 := by decide +kernel

private theorem box35120_1_gram55_run : box35120_1_gram53_right.bind (run row35120Orientation.signs 10 0x7083806282712180609797838073762171306120) = box35120_1_gram55_run8 :=
  run_from_eq row35120Orientation.signs 8 2 0x7083806282712180609797838073762171306120 box35120_1_gram55_run0_eq (box35120_1_gram55_run8_eq)

def box35120_1_gram55 : Tree 11 := .close 10 0x7083806282712180609797838073762171306120
private theorem box35120_1_gram55_checked : box35120_1_gram55.checkToFrom row35120Orientation.signs (fun _ => false) box35120_1_gram53_right = true :=
  Tree.checkToFrom_close_eq box35120_1_gram55_run (by decide +kernel)

def box35120_1_gram53 : Tree 11 := .split 15 0x607276828621612060727682862161208271218082712130807360727130 3 7 (170019590148610) box35120_1_gram54 box35120_1_gram55
private theorem box35120_1_gram53_checked : box35120_1_gram53.checkToFrom row35120Orientation.signs (fun _ => false) box35120_1_gram52_left = true :=
  Tree.checkToFrom_split_eq box35120_1_gram53_run box35120_1_gram53_left_eq box35120_1_gram53_right_eq box35120_1_gram54_checked box35120_1_gram55_checked

private def box35120_1_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram52_right.bind (run row35120Orientation.signs 8 0x7682607286216120768260728621612076826072862161207682607286216120768260728621612076826072862161207682607286216120768260728621612076826072862161207682607276518621612060725281827176512130758132707130))).map Grid.toRows)
private def box35120_1_gram56_run0 : Option (Grid 11) := box35120_1_gram56_run0Rows.map Grid.ofRows
private theorem box35120_1_gram56_run0_eq : (box35120_1_gram52_right.bind (run row35120Orientation.signs 8 0x7682607286216120768260728621612076826072862161207682607286216120768260728621612076826072862161207682607286216120768260728621612076826072862161207682607276518621612060725281827176512130758132707130)) = box35120_1_gram56_run0 := by decide +kernel

private def box35120_1_gram56_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram56_run0.bind (run row35120Orientation.signs 8 0x76826072862161207682607286216120768260728621612076826072862161207682607286216120768260728621612076826072862161207682607286216120768260728621612076826072765186216120))).map Grid.toRows)
private def box35120_1_gram56_run8 : Option (Grid 11) := box35120_1_gram56_run8Rows.map Grid.ofRows
private theorem box35120_1_gram56_run8_eq : (box35120_1_gram56_run0.bind (run row35120Orientation.signs 8 0x76826072862161207682607286216120768260728621612076826072862161207682607286216120768260728621612076826072862161207682607286216120768260728621612076826072765186216120)) = box35120_1_gram56_run8 := by decide +kernel

private def box35120_1_gram56_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram56_run8.bind (run row35120Orientation.signs 8 0x768260728621612076826072862161207682607286216120768260728621612076826072862161207682607286216120768260728621612076826072862161207682))).map Grid.toRows)
private def box35120_1_gram56_run16 : Option (Grid 11) := box35120_1_gram56_run16Rows.map Grid.ofRows
private theorem box35120_1_gram56_run16_eq : (box35120_1_gram56_run8.bind (run row35120Orientation.signs 8 0x768260728621612076826072862161207682607286216120768260728621612076826072862161207682607286216120768260728621612076826072862161207682)) = box35120_1_gram56_run16 := by decide +kernel

private def box35120_1_gram56_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram56_run16.bind (run row35120Orientation.signs 8 0x7682607286216120768260728621612076826072862161207682607286216120768260728621612076826072862161207682))).map Grid.toRows)
private def box35120_1_gram56_run24 : Option (Grid 11) := box35120_1_gram56_run24Rows.map Grid.ofRows
private theorem box35120_1_gram56_run24_eq : (box35120_1_gram56_run16.bind (run row35120Orientation.signs 8 0x7682607286216120768260728621612076826072862161207682607286216120768260728621612076826072862161207682)) = box35120_1_gram56_run24 := by decide +kernel

private def box35120_1_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram56_run24.bind (run row35120Orientation.signs 8 0x76826072862161207682607286216120768260728621612076826072862161207682))).map Grid.toRows)
private def box35120_1_gram56_run32 : Option (Grid 11) := box35120_1_gram56_run32Rows.map Grid.ofRows
private theorem box35120_1_gram56_run32_eq : (box35120_1_gram56_run24.bind (run row35120Orientation.signs 8 0x76826072862161207682607286216120768260728621612076826072862161207682)) = box35120_1_gram56_run32 := by decide +kernel

private def box35120_1_gram56_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram56_run32.bind (run row35120Orientation.signs 8 0x768260728621612076826072862161207682))).map Grid.toRows)
private def box35120_1_gram56_run40 : Option (Grid 11) := box35120_1_gram56_run40Rows.map Grid.ofRows
private theorem box35120_1_gram56_run40_eq : (box35120_1_gram56_run32.bind (run row35120Orientation.signs 8 0x768260728621612076826072862161207682)) = box35120_1_gram56_run40 := by decide +kernel

private def box35120_1_gram56_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram56_run40.bind (run row35120Orientation.signs 1 0x7682))).map Grid.toRows)
private def box35120_1_gram56_run48 : Option (Grid 11) := box35120_1_gram56_run48Rows.map Grid.ofRows
private theorem box35120_1_gram56_run48_eq : (box35120_1_gram56_run40.bind (run row35120Orientation.signs 1 0x7682)) = box35120_1_gram56_run48 := by decide +kernel

private theorem box35120_1_gram56_run : box35120_1_gram52_right.bind (run row35120Orientation.signs 49 0x7682607286216120768260728621612076826072862161207682607286216120768260728621612076826072862161207682607286216120768260728621612076826072862161207682607276518621612060725281827176512130758132707130) = box35120_1_gram56_run48 :=
  run_from_eq row35120Orientation.signs 8 41 0x7682607286216120768260728621612076826072862161207682607286216120768260728621612076826072862161207682607286216120768260728621612076826072862161207682607276518621612060725281827176512130758132707130 box35120_1_gram56_run0_eq (run_from_eq row35120Orientation.signs 8 33 0x76826072862161207682607286216120768260728621612076826072862161207682607286216120768260728621612076826072862161207682607286216120768260728621612076826072765186216120 box35120_1_gram56_run8_eq (run_from_eq row35120Orientation.signs 8 25 0x768260728621612076826072862161207682607286216120768260728621612076826072862161207682607286216120768260728621612076826072862161207682 box35120_1_gram56_run16_eq (run_from_eq row35120Orientation.signs 8 17 0x7682607286216120768260728621612076826072862161207682607286216120768260728621612076826072862161207682 box35120_1_gram56_run24_eq (run_from_eq row35120Orientation.signs 8 9 0x76826072862161207682607286216120768260728621612076826072862161207682 box35120_1_gram56_run32_eq (run_from_eq row35120Orientation.signs 8 1 0x768260728621612076826072862161207682 box35120_1_gram56_run40_eq (box35120_1_gram56_run48_eq))))))

private def box35120_1_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_1_gram56_run48 0 0 3 7 (170019590148610) false).map Grid.toRows)
private def box35120_1_gram56_left : Option (Grid 11) := box35120_1_gram56_leftRows.map Grid.ofRows
private theorem box35120_1_gram56_left_eq : splitChild? row35120Orientation.signs box35120_1_gram56_run48 0 0 3 7 (170019590148610) false = box35120_1_gram56_left := by decide +kernel

private def box35120_1_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_1_gram56_run48 0 0 3 7 (170019590148610) true).map Grid.toRows)
private def box35120_1_gram56_right : Option (Grid 11) := box35120_1_gram56_rightRows.map Grid.ofRows
private theorem box35120_1_gram56_right_eq : splitChild? row35120Orientation.signs box35120_1_gram56_run48 0 0 3 7 (170019590148610) true = box35120_1_gram56_right := by decide +kernel

private def box35120_1_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram56_left.bind (run row35120Orientation.signs 8 0x907690838073807260727062769076206097978376216120))).map Grid.toRows)
private def box35120_1_gram57_run0 : Option (Grid 11) := box35120_1_gram57_run0Rows.map Grid.ofRows
private theorem box35120_1_gram57_run0_eq : (box35120_1_gram56_left.bind (run row35120Orientation.signs 8 0x907690838073807260727062769076206097978376216120)) = box35120_1_gram57_run0 := by decide +kernel

private def box35120_1_gram57_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram57_run0.bind (run row35120Orientation.signs 4 0x9076908380738072))).map Grid.toRows)
private def box35120_1_gram57_run8 : Option (Grid 11) := box35120_1_gram57_run8Rows.map Grid.ofRows
private theorem box35120_1_gram57_run8_eq : (box35120_1_gram57_run0.bind (run row35120Orientation.signs 4 0x9076908380738072)) = box35120_1_gram57_run8 := by decide +kernel

private theorem box35120_1_gram57_run : box35120_1_gram56_left.bind (run row35120Orientation.signs 12 0x907690838073807260727062769076206097978376216120) = box35120_1_gram57_run8 :=
  run_from_eq row35120Orientation.signs 8 4 0x907690838073807260727062769076206097978376216120 box35120_1_gram57_run0_eq (box35120_1_gram57_run8_eq)

def box35120_1_gram57 : Tree 11 := .close 12 0x907690838073807260727062769076206097978376216120
private theorem box35120_1_gram57_checked : box35120_1_gram57.checkToFrom row35120Orientation.signs (fun _ => false) box35120_1_gram56_left = true :=
  Tree.checkToFrom_close_eq box35120_1_gram57_run (by decide +kernel)

private def box35120_1_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram56_right.bind (run row35120Orientation.signs 8 0x209792a69783928390838073a253a54380725471437196707130))).map Grid.toRows)
private def box35120_1_gram58_run0 : Option (Grid 11) := box35120_1_gram58_run0Rows.map Grid.ofRows
private theorem box35120_1_gram58_run0_eq : (box35120_1_gram56_right.bind (run row35120Orientation.signs 8 0x209792a69783928390838073a253a54380725471437196707130)) = box35120_1_gram58_run0 := by decide +kernel

private def box35120_1_gram58_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_1_gram58_run0.bind (run row35120Orientation.signs 5 0x209792a6978392839083))).map Grid.toRows)
private def box35120_1_gram58_run8 : Option (Grid 11) := box35120_1_gram58_run8Rows.map Grid.ofRows
private theorem box35120_1_gram58_run8_eq : (box35120_1_gram58_run0.bind (run row35120Orientation.signs 5 0x209792a6978392839083)) = box35120_1_gram58_run8 := by decide +kernel

private theorem box35120_1_gram58_run : box35120_1_gram56_right.bind (run row35120Orientation.signs 13 0x209792a69783928390838073a253a54380725471437196707130) = box35120_1_gram58_run8 :=
  run_from_eq row35120Orientation.signs 8 5 0x209792a69783928390838073a253a54380725471437196707130 box35120_1_gram58_run0_eq (box35120_1_gram58_run8_eq)

def box35120_1_gram58 : Tree 11 := .close 13 0x209792a69783928390838073a253a54380725471437196707130
private theorem box35120_1_gram58_checked : box35120_1_gram58.checkToFrom row35120Orientation.signs (fun _ => false) box35120_1_gram56_right = true :=
  Tree.checkToFrom_close_eq box35120_1_gram58_run (by decide +kernel)

def box35120_1_gram56 : Tree 11 := .split 49 0x7682607286216120768260728621612076826072862161207682607286216120768260728621612076826072862161207682607286216120768260728621612076826072862161207682607276518621612060725281827176512130758132707130 3 7 (170019590148610) box35120_1_gram57 box35120_1_gram58
private theorem box35120_1_gram56_checked : box35120_1_gram56.checkToFrom row35120Orientation.signs (fun _ => false) box35120_1_gram52_right = true :=
  Tree.checkToFrom_split_eq box35120_1_gram56_run box35120_1_gram56_left_eq box35120_1_gram56_right_eq box35120_1_gram57_checked box35120_1_gram58_checked

def box35120_1_gram52 : Tree 11 := .split 1 0x3287 0 7 (169159435637610) box35120_1_gram53 box35120_1_gram56
private theorem box35120_1_gram52_checked : box35120_1_gram52.checkToFrom row35120Orientation.signs (fun _ => false) box35120_1_gram36_right = true :=
  Tree.checkToFrom_split_eq box35120_1_gram52_run box35120_1_gram52_left_eq box35120_1_gram52_right_eq box35120_1_gram53_checked box35120_1_gram56_checked

def box35120_1_gram36 : Tree 11 := .split 0 0x0 3 7 (144961716234878) box35120_1_gram37 box35120_1_gram52
private theorem box35120_1_gram36_checked : box35120_1_gram36.checkToFrom row35120Orientation.signs (fun _ => false) box35120_1_gram26_right = true :=
  Tree.checkToFrom_split_eq box35120_1_gram36_run box35120_1_gram36_left_eq box35120_1_gram36_right_eq box35120_1_gram37_checked box35120_1_gram52_checked

def box35120_1_gram26 : Tree 11 := .split 0 0x0 0 7 (143241407212878) box35120_1_gram27 box35120_1_gram36
private theorem box35120_1_gram26_checked : box35120_1_gram26.checkToFrom row35120Orientation.signs (fun _ => false) box35120_1_gram8_right = true :=
  Tree.checkToFrom_split_eq box35120_1_gram26_run box35120_1_gram26_left_eq box35120_1_gram26_right_eq box35120_1_gram27_checked box35120_1_gram36_checked

def box35120_1_gram8 : Tree 11 := .split 1 0x6072 3 7 (94845968407414) box35120_1_gram9 box35120_1_gram26
private theorem box35120_1_gram8_checked : box35120_1_gram8.checkToFrom row35120Orientation.signs (fun _ => false) box35120_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box35120_1_gram8_run box35120_1_gram8_left_eq box35120_1_gram8_right_eq box35120_1_gram9_checked box35120_1_gram26_checked

def box35120_1_gram0 : Tree 11 := .split 8 0x32106385618595839183803121303210 0 7 (91405350363414) box35120_1_gram1 box35120_1_gram8
private theorem box35120_1_gram0_checked : box35120_1_gram0.checkToFrom row35120Orientation.signs (fun _ => false) box35120_1_start = true :=
  Tree.checkToFrom_split_eq box35120_1_gram0_run box35120_1_gram0_left_eq box35120_1_gram0_right_eq box35120_1_gram1_checked box35120_1_gram8_checked

def box35120_1 : CoherenceTree 11 := .box box35120_1_gram0

theorem box35120_1_checked : box35120_1.withAngles row35120Pattern row35120Orientation.signs row35120Cuts
    (fun _ _ => false) (194647598996347, 195077464062342) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row35120Pattern) (s := row35120Orientation.signs) (cuts := row35120Cuts)
    (finish := (fun _ _ => false)) (b := (194647598996347, 195077464062342)) (t := box35120_1_gram0)
    box35120_1_start_eq box35120_1_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
