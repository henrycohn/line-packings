module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12442Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12442Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12442 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12442_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12442Pattern row12442Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box12442_13_start : Option (Grid 12) := box12442_13_startRows.map Grid.ofRows
private theorem box12442_13_start_eq : (some (angleStart row12442Pattern row12442Cuts (208590549928640, 208959985835573))) = box12442_13_start := by decide +kernel

private def box12442_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_13_start.bind (run row12442Orientation.signs 10 0x213032707032327070323270b1a442536572a372))).map Grid.toRows)
private def box12442_13_gram0_run0 : Option (Grid 12) := box12442_13_gram0_run0Rows.map Grid.ofRows
private theorem box12442_13_gram0_run0_eq : (box12442_13_start.bind (run row12442Orientation.signs 10 0x213032707032327070323270b1a442536572a372)) = box12442_13_gram0_run0 := by decide +kernel

private theorem box12442_13_gram0_run : box12442_13_start.bind (run row12442Orientation.signs 10 0x213032707032327070323270b1a442536572a372) = box12442_13_gram0_run0 :=
  box12442_13_gram0_run0_eq

private def box12442_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_13_gram0_run0 0 0 4 6 (-115210183657350) false).map Grid.toRows)
private def box12442_13_gram0_left : Option (Grid 12) := box12442_13_gram0_leftRows.map Grid.ofRows
private theorem box12442_13_gram0_left_eq : splitChild? row12442Orientation.signs box12442_13_gram0_run0 0 0 4 6 (-115210183657350) false = box12442_13_gram0_left := by decide +kernel

private def box12442_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_13_gram0_run0 0 0 4 6 (-115210183657350) true).map Grid.toRows)
private def box12442_13_gram0_right : Option (Grid 12) := box12442_13_gram0_rightRows.map Grid.ofRows
private theorem box12442_13_gram0_right_eq : splitChild? row12442Orientation.signs box12442_13_gram0_run0 0 0 4 6 (-115210183657350) true = box12442_13_gram0_right := by decide +kernel

private def box12442_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_13_gram0_left.bind (run row12442Orientation.signs 1 0x86b4))).map Grid.toRows)
private def box12442_13_gram1_run0 : Option (Grid 12) := box12442_13_gram1_run0Rows.map Grid.ofRows
private theorem box12442_13_gram1_run0_eq : (box12442_13_gram0_left.bind (run row12442Orientation.signs 1 0x86b4)) = box12442_13_gram1_run0 := by decide +kernel

private theorem box12442_13_gram1_run : box12442_13_gram0_left.bind (run row12442Orientation.signs 1 0x86b4) = box12442_13_gram1_run0 :=
  box12442_13_gram1_run0_eq

private def box12442_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_13_gram1_run0 0 0 5 6 (82973834839626) false).map Grid.toRows)
private def box12442_13_gram1_left : Option (Grid 12) := box12442_13_gram1_leftRows.map Grid.ofRows
private theorem box12442_13_gram1_left_eq : splitChild? row12442Orientation.signs box12442_13_gram1_run0 0 0 5 6 (82973834839626) false = box12442_13_gram1_left := by decide +kernel

private def box12442_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_13_gram1_run0 0 0 5 6 (82973834839626) true).map Grid.toRows)
private def box12442_13_gram1_right : Option (Grid 12) := box12442_13_gram1_rightRows.map Grid.ofRows
private theorem box12442_13_gram1_right_eq : splitChild? row12442Orientation.signs box12442_13_gram1_run0 0 0 5 6 (82973834839626) true = box12442_13_gram1_right := by decide +kernel

private def box12442_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_13_gram1_left.bind (run row12442Orientation.signs 8 0x403182b6746565b2437197657465b265))).map Grid.toRows)
private def box12442_13_gram2_run0 : Option (Grid 12) := box12442_13_gram2_run0Rows.map Grid.ofRows
private theorem box12442_13_gram2_run0_eq : (box12442_13_gram1_left.bind (run row12442Orientation.signs 8 0x403182b6746565b2437197657465b265)) = box12442_13_gram2_run0 := by decide +kernel

private theorem box12442_13_gram2_run : box12442_13_gram1_left.bind (run row12442Orientation.signs 8 0x403182b6746565b2437197657465b265) = box12442_13_gram2_run0 :=
  box12442_13_gram2_run0_eq

private def box12442_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_13_gram2_run0 0 0 4 6 (-158974129434861) false).map Grid.toRows)
private def box12442_13_gram2_left : Option (Grid 12) := box12442_13_gram2_leftRows.map Grid.ofRows
private theorem box12442_13_gram2_left_eq : splitChild? row12442Orientation.signs box12442_13_gram2_run0 0 0 4 6 (-158974129434861) false = box12442_13_gram2_left := by decide +kernel

private def box12442_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_13_gram2_run0 0 0 4 6 (-158974129434861) true).map Grid.toRows)
private def box12442_13_gram2_right : Option (Grid 12) := box12442_13_gram2_rightRows.map Grid.ofRows
private theorem box12442_13_gram2_right_eq : splitChild? row12442Orientation.signs box12442_13_gram2_run0 0 0 4 6 (-158974129434861) true = box12442_13_gram2_right := by decide +kernel

private def box12442_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_13_gram2_left.bind (run row12442Orientation.signs 1 0x6042))).map Grid.toRows)
private def box12442_13_gram3_run0 : Option (Grid 12) := box12442_13_gram3_run0Rows.map Grid.ofRows
private theorem box12442_13_gram3_run0_eq : (box12442_13_gram2_left.bind (run row12442Orientation.signs 1 0x6042)) = box12442_13_gram3_run0 := by decide +kernel

private theorem box12442_13_gram3_run : box12442_13_gram2_left.bind (run row12442Orientation.signs 1 0x6042) = box12442_13_gram3_run0 :=
  box12442_13_gram3_run0_eq

def box12442_13_gram3 : Tree 12 := .close 1 0x6042
private theorem box12442_13_gram3_checked : box12442_13_gram3.checkToFrom row12442Orientation.signs (fun _ => false) box12442_13_gram2_left = true :=
  Tree.checkToFrom_close_eq box12442_13_gram3_run (by decide +kernel)

private def box12442_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_13_gram2_right.bind (run row12442Orientation.signs 6 0xb16461949172849697a4a964))).map Grid.toRows)
private def box12442_13_gram4_run0 : Option (Grid 12) := box12442_13_gram4_run0Rows.map Grid.ofRows
private theorem box12442_13_gram4_run0_eq : (box12442_13_gram2_right.bind (run row12442Orientation.signs 6 0xb16461949172849697a4a964)) = box12442_13_gram4_run0 := by decide +kernel

private theorem box12442_13_gram4_run : box12442_13_gram2_right.bind (run row12442Orientation.signs 6 0xb16461949172849697a4a964) = box12442_13_gram4_run0 :=
  box12442_13_gram4_run0_eq

private def box12442_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_13_gram4_run0 0 0 5 6 (60492097844439) false).map Grid.toRows)
private def box12442_13_gram4_left : Option (Grid 12) := box12442_13_gram4_leftRows.map Grid.ofRows
private theorem box12442_13_gram4_left_eq : splitChild? row12442Orientation.signs box12442_13_gram4_run0 0 0 5 6 (60492097844439) false = box12442_13_gram4_left := by decide +kernel

private def box12442_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_13_gram4_run0 0 0 5 6 (60492097844439) true).map Grid.toRows)
private def box12442_13_gram4_right : Option (Grid 12) := box12442_13_gram4_rightRows.map Grid.ofRows
private theorem box12442_13_gram4_right_eq : splitChild? row12442Orientation.signs box12442_13_gram4_run0 0 0 5 6 (60492097844439) true = box12442_13_gram4_right := by decide +kernel

private def box12442_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_13_gram4_left.bind (run row12442Orientation.signs 1 0xb652))).map Grid.toRows)
private def box12442_13_gram5_run0 : Option (Grid 12) := box12442_13_gram5_run0Rows.map Grid.ofRows
private theorem box12442_13_gram5_run0_eq : (box12442_13_gram4_left.bind (run row12442Orientation.signs 1 0xb652)) = box12442_13_gram5_run0 := by decide +kernel

private theorem box12442_13_gram5_run : box12442_13_gram4_left.bind (run row12442Orientation.signs 1 0xb652) = box12442_13_gram5_run0 :=
  box12442_13_gram5_run0_eq

def box12442_13_gram5 : Tree 12 := .close 1 0xb652
private theorem box12442_13_gram5_checked : box12442_13_gram5.checkToFrom row12442Orientation.signs (fun _ => false) box12442_13_gram4_left = true :=
  Tree.checkToFrom_close_eq box12442_13_gram5_run (by decide +kernel)

private def box12442_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_13_gram4_right.bind (run row12442Orientation.signs 32 0x3210329892b682b621b686b461b48694b9839243b9a29382b1626152b34293428432a2b1a261823143212130321093b8b39821b6a194b16491645164b1a281726152b342934243212130321021b66194b1645164b1a28792917282402130321021b697a46194b9a2b1a29172b1522130a276a96597a476a46154a571324043a751a77465b2654265a5645164))).map Grid.toRows)
private def box12442_13_gram6_run0 : Option (Grid 12) := box12442_13_gram6_run0Rows.map Grid.ofRows
private theorem box12442_13_gram6_run0_eq : (box12442_13_gram4_right.bind (run row12442Orientation.signs 32 0x3210329892b682b621b686b461b48694b9839243b9a29382b1626152b34293428432a2b1a261823143212130321093b8b39821b6a194b16491645164b1a281726152b342934243212130321021b66194b1645164b1a28792917282402130321021b697a46194b9a2b1a29172b1522130a276a96597a476a46154a571324043a751a77465b2654265a5645164)) = box12442_13_gram6_run0 := by decide +kernel

private def box12442_13_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_13_gram6_run0.bind (run row12442Orientation.signs 32 0x3210329892b682b621b686b461b48694b9839243b9a29382b1626152b34293428432a2b1a261823143212130321093b8b39821b6a194b16491645164b1a281726152b3429342432121303210))).map Grid.toRows)
private def box12442_13_gram6_run32 : Option (Grid 12) := box12442_13_gram6_run32Rows.map Grid.ofRows
private theorem box12442_13_gram6_run32_eq : (box12442_13_gram6_run0.bind (run row12442Orientation.signs 32 0x3210329892b682b621b686b461b48694b9839243b9a29382b1626152b34293428432a2b1a261823143212130321093b8b39821b6a194b16491645164b1a281726152b3429342432121303210)) = box12442_13_gram6_run32 := by decide +kernel

private def box12442_13_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_13_gram6_run32.bind (run row12442Orientation.signs 6 0x3210329892b682b621b686b4))).map Grid.toRows)
private def box12442_13_gram6_run64 : Option (Grid 12) := box12442_13_gram6_run64Rows.map Grid.ofRows
private theorem box12442_13_gram6_run64_eq : (box12442_13_gram6_run32.bind (run row12442Orientation.signs 6 0x3210329892b682b621b686b4)) = box12442_13_gram6_run64 := by decide +kernel

private theorem box12442_13_gram6_run : box12442_13_gram4_right.bind (run row12442Orientation.signs 70 0x3210329892b682b621b686b461b48694b9839243b9a29382b1626152b34293428432a2b1a261823143212130321093b8b39821b6a194b16491645164b1a281726152b342934243212130321021b66194b1645164b1a28792917282402130321021b697a46194b9a2b1a29172b1522130a276a96597a476a46154a571324043a751a77465b2654265a5645164) = box12442_13_gram6_run64 :=
  run_from_eq row12442Orientation.signs 32 38 0x3210329892b682b621b686b461b48694b9839243b9a29382b1626152b34293428432a2b1a261823143212130321093b8b39821b6a194b16491645164b1a281726152b342934243212130321021b66194b1645164b1a28792917282402130321021b697a46194b9a2b1a29172b1522130a276a96597a476a46154a571324043a751a77465b2654265a5645164 box12442_13_gram6_run0_eq (run_from_eq row12442Orientation.signs 32 6 0x3210329892b682b621b686b461b48694b9839243b9a29382b1626152b34293428432a2b1a261823143212130321093b8b39821b6a194b16491645164b1a281726152b3429342432121303210 box12442_13_gram6_run32_eq (box12442_13_gram6_run64_eq))

def box12442_13_gram6 : Tree 12 := .close 70 0x3210329892b682b621b686b461b48694b9839243b9a29382b1626152b34293428432a2b1a261823143212130321093b8b39821b6a194b16491645164b1a281726152b342934243212130321021b66194b1645164b1a28792917282402130321021b697a46194b9a2b1a29172b1522130a276a96597a476a46154a571324043a751a77465b2654265a5645164
private theorem box12442_13_gram6_checked : box12442_13_gram6.checkToFrom row12442Orientation.signs (fun _ => false) box12442_13_gram4_right = true :=
  Tree.checkToFrom_close_eq box12442_13_gram6_run (by decide +kernel)

def box12442_13_gram4 : Tree 12 := .split 6 0xb16461949172849697a4a964 5 6 (60492097844439) box12442_13_gram5 box12442_13_gram6
private theorem box12442_13_gram4_checked : box12442_13_gram4.checkToFrom row12442Orientation.signs (fun _ => false) box12442_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box12442_13_gram4_run box12442_13_gram4_left_eq box12442_13_gram4_right_eq box12442_13_gram5_checked box12442_13_gram6_checked

def box12442_13_gram2 : Tree 12 := .split 8 0x403182b6746565b2437197657465b265 4 6 (-158974129434861) box12442_13_gram3 box12442_13_gram4
private theorem box12442_13_gram2_checked : box12442_13_gram2.checkToFrom row12442Orientation.signs (fun _ => false) box12442_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box12442_13_gram2_run box12442_13_gram2_left_eq box12442_13_gram2_right_eq box12442_13_gram3_checked box12442_13_gram4_checked

private def box12442_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_13_gram1_right.bind (run row12442Orientation.signs 2 0x70417465))).map Grid.toRows)
private def box12442_13_gram7_run0 : Option (Grid 12) := box12442_13_gram7_run0Rows.map Grid.ofRows
private theorem box12442_13_gram7_run0_eq : (box12442_13_gram1_right.bind (run row12442Orientation.signs 2 0x70417465)) = box12442_13_gram7_run0 := by decide +kernel

private theorem box12442_13_gram7_run : box12442_13_gram1_right.bind (run row12442Orientation.signs 2 0x70417465) = box12442_13_gram7_run0 :=
  box12442_13_gram7_run0_eq

def box12442_13_gram7 : Tree 12 := .close 2 0x70417465
private theorem box12442_13_gram7_checked : box12442_13_gram7.checkToFrom row12442Orientation.signs (fun _ => false) box12442_13_gram1_right = true :=
  Tree.checkToFrom_close_eq box12442_13_gram7_run (by decide +kernel)

def box12442_13_gram1 : Tree 12 := .split 1 0x86b4 5 6 (82973834839626) box12442_13_gram2 box12442_13_gram7
private theorem box12442_13_gram1_checked : box12442_13_gram1.checkToFrom row12442Orientation.signs (fun _ => false) box12442_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box12442_13_gram1_run box12442_13_gram1_left_eq box12442_13_gram1_right_eq box12442_13_gram2_checked box12442_13_gram7_checked

private theorem box12442_13_gram8_run : box12442_13_gram0_right.bind (run row12442Orientation.signs 0 0x0) = box12442_13_gram0_right :=
  run_from_zero row12442Orientation.signs 0 box12442_13_gram0_right

private def box12442_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_13_gram0_right 0 0 5 6 (115210183657349) false).map Grid.toRows)
private def box12442_13_gram8_left : Option (Grid 12) := box12442_13_gram8_leftRows.map Grid.ofRows
private theorem box12442_13_gram8_left_eq : splitChild? row12442Orientation.signs box12442_13_gram0_right 0 0 5 6 (115210183657349) false = box12442_13_gram8_left := by decide +kernel

private def box12442_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_13_gram0_right 0 0 5 6 (115210183657349) true).map Grid.toRows)
private def box12442_13_gram8_right : Option (Grid 12) := box12442_13_gram8_rightRows.map Grid.ofRows
private theorem box12442_13_gram8_right_eq : splitChild? row12442Orientation.signs box12442_13_gram0_right 0 0 5 6 (115210183657349) true = box12442_13_gram8_right := by decide +kernel

private theorem box12442_13_gram9_run : box12442_13_gram8_left.bind (run row12442Orientation.signs 0 0x0) = box12442_13_gram8_left :=
  run_from_zero row12442Orientation.signs 0 box12442_13_gram8_left

private def box12442_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_13_gram8_left 0 0 4 6 (-71446237879839) false).map Grid.toRows)
private def box12442_13_gram9_left : Option (Grid 12) := box12442_13_gram9_leftRows.map Grid.ofRows
private theorem box12442_13_gram9_left_eq : splitChild? row12442Orientation.signs box12442_13_gram8_left 0 0 4 6 (-71446237879839) false = box12442_13_gram9_left := by decide +kernel

private def box12442_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_13_gram8_left 0 0 4 6 (-71446237879839) true).map Grid.toRows)
private def box12442_13_gram9_right : Option (Grid 12) := box12442_13_gram9_rightRows.map Grid.ofRows
private theorem box12442_13_gram9_right_eq : splitChild? row12442Orientation.signs box12442_13_gram8_left 0 0 4 6 (-71446237879839) true = box12442_13_gram9_right := by decide +kernel

private def box12442_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_13_gram9_left.bind (run row12442Orientation.signs 2 0x86b4a964))).map Grid.toRows)
private def box12442_13_gram10_run0 : Option (Grid 12) := box12442_13_gram10_run0Rows.map Grid.ofRows
private theorem box12442_13_gram10_run0_eq : (box12442_13_gram9_left.bind (run row12442Orientation.signs 2 0x86b4a964)) = box12442_13_gram10_run0 := by decide +kernel

private theorem box12442_13_gram10_run : box12442_13_gram9_left.bind (run row12442Orientation.signs 2 0x86b4a964) = box12442_13_gram10_run0 :=
  box12442_13_gram10_run0_eq

private def box12442_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_13_gram10_run0 0 0 5 6 (71446237879838) false).map Grid.toRows)
private def box12442_13_gram10_left : Option (Grid 12) := box12442_13_gram10_leftRows.map Grid.ofRows
private theorem box12442_13_gram10_left_eq : splitChild? row12442Orientation.signs box12442_13_gram10_run0 0 0 5 6 (71446237879838) false = box12442_13_gram10_left := by decide +kernel

private def box12442_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_13_gram10_run0 0 0 5 6 (71446237879838) true).map Grid.toRows)
private def box12442_13_gram10_right : Option (Grid 12) := box12442_13_gram10_rightRows.map Grid.ofRows
private theorem box12442_13_gram10_right_eq : splitChild? row12442Orientation.signs box12442_13_gram10_run0 0 0 5 6 (71446237879838) true = box12442_13_gram10_right := by decide +kernel

private def box12442_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_13_gram10_left.bind (run row12442Orientation.signs 4 0xb652b26565b2b265))).map Grid.toRows)
private def box12442_13_gram11_run0 : Option (Grid 12) := box12442_13_gram11_run0Rows.map Grid.ofRows
private theorem box12442_13_gram11_run0_eq : (box12442_13_gram10_left.bind (run row12442Orientation.signs 4 0xb652b26565b2b265)) = box12442_13_gram11_run0 := by decide +kernel

private theorem box12442_13_gram11_run : box12442_13_gram10_left.bind (run row12442Orientation.signs 4 0xb652b26565b2b265) = box12442_13_gram11_run0 :=
  box12442_13_gram11_run0_eq

def box12442_13_gram11 : Tree 12 := .close 4 0xb652b26565b2b265
private theorem box12442_13_gram11_checked : box12442_13_gram11.checkToFrom row12442Orientation.signs (fun _ => false) box12442_13_gram10_left = true :=
  Tree.checkToFrom_close_eq box12442_13_gram11_run (by decide +kernel)

private def box12442_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_13_gram10_right.bind (run row12442Orientation.signs 4 0x917297a47465b265))).map Grid.toRows)
private def box12442_13_gram12_run0 : Option (Grid 12) := box12442_13_gram12_run0Rows.map Grid.ofRows
private theorem box12442_13_gram12_run0_eq : (box12442_13_gram10_right.bind (run row12442Orientation.signs 4 0x917297a47465b265)) = box12442_13_gram12_run0 := by decide +kernel

private theorem box12442_13_gram12_run : box12442_13_gram10_right.bind (run row12442Orientation.signs 4 0x917297a47465b265) = box12442_13_gram12_run0 :=
  box12442_13_gram12_run0_eq

private def box12442_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_13_gram12_run0 0 0 4 6 (-93328210768595) false).map Grid.toRows)
private def box12442_13_gram12_left : Option (Grid 12) := box12442_13_gram12_leftRows.map Grid.ofRows
private theorem box12442_13_gram12_left_eq : splitChild? row12442Orientation.signs box12442_13_gram12_run0 0 0 4 6 (-93328210768595) false = box12442_13_gram12_left := by decide +kernel

private def box12442_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_13_gram12_run0 0 0 4 6 (-93328210768595) true).map Grid.toRows)
private def box12442_13_gram12_right : Option (Grid 12) := box12442_13_gram12_rightRows.map Grid.ofRows
private theorem box12442_13_gram12_right_eq : splitChild? row12442Orientation.signs box12442_13_gram12_run0 0 0 4 6 (-93328210768595) true = box12442_13_gram12_right := by decide +kernel

private def box12442_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_13_gram12_left.bind (run row12442Orientation.signs 30 0x51622130321021b6b1a2b15261522130321021b6b15261522130321021baa27676a4b1645164b152a1946194516491a6615451a774656194a964a564))).map Grid.toRows)
private def box12442_13_gram13_run0 : Option (Grid 12) := box12442_13_gram13_run0Rows.map Grid.ofRows
private theorem box12442_13_gram13_run0_eq : (box12442_13_gram12_left.bind (run row12442Orientation.signs 30 0x51622130321021b6b1a2b15261522130321021b6b15261522130321021baa27676a4b1645164b152a1946194516491a6615451a774656194a964a564)) = box12442_13_gram13_run0 := by decide +kernel

private theorem box12442_13_gram13_run : box12442_13_gram12_left.bind (run row12442Orientation.signs 30 0x51622130321021b6b1a2b15261522130321021b6b15261522130321021baa27676a4b1645164b152a1946194516491a6615451a774656194a964a564) = box12442_13_gram13_run0 :=
  box12442_13_gram13_run0_eq

def box12442_13_gram13 : Tree 12 := .close 30 0x51622130321021b6b1a2b15261522130321021b6b15261522130321021baa27676a4b1645164b152a1946194516491a6615451a774656194a964a564
private theorem box12442_13_gram13_checked : box12442_13_gram13.checkToFrom row12442Orientation.signs (fun _ => false) box12442_13_gram12_left = true :=
  Tree.checkToFrom_close_eq box12442_13_gram13_run (by decide +kernel)

private def box12442_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_13_gram12_right.bind (run row12442Orientation.signs 5 0x51a751a46194a964a564))).map Grid.toRows)
private def box12442_13_gram14_run0 : Option (Grid 12) := box12442_13_gram14_run0Rows.map Grid.ofRows
private theorem box12442_13_gram14_run0_eq : (box12442_13_gram12_right.bind (run row12442Orientation.signs 5 0x51a751a46194a964a564)) = box12442_13_gram14_run0 := by decide +kernel

private theorem box12442_13_gram14_run : box12442_13_gram12_right.bind (run row12442Orientation.signs 5 0x51a751a46194a964a564) = box12442_13_gram14_run0 :=
  box12442_13_gram14_run0_eq

private def box12442_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_13_gram14_run0 0 0 5 6 (93328210768593) false).map Grid.toRows)
private def box12442_13_gram14_left : Option (Grid 12) := box12442_13_gram14_leftRows.map Grid.ofRows
private theorem box12442_13_gram14_left_eq : splitChild? row12442Orientation.signs box12442_13_gram14_run0 0 0 5 6 (93328210768593) false = box12442_13_gram14_left := by decide +kernel

private def box12442_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_13_gram14_run0 0 0 5 6 (93328210768593) true).map Grid.toRows)
private def box12442_13_gram14_right : Option (Grid 12) := box12442_13_gram14_rightRows.map Grid.ofRows
private theorem box12442_13_gram14_right_eq : splitChild? row12442Orientation.signs box12442_13_gram14_run0 0 0 5 6 (93328210768593) true = box12442_13_gram14_right := by decide +kernel

private def box12442_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_13_gram14_left.bind (run row12442Orientation.signs 3 0xb9a4b465b265))).map Grid.toRows)
private def box12442_13_gram15_run0 : Option (Grid 12) := box12442_13_gram15_run0Rows.map Grid.ofRows
private theorem box12442_13_gram15_run0_eq : (box12442_13_gram14_left.bind (run row12442Orientation.signs 3 0xb9a4b465b265)) = box12442_13_gram15_run0 := by decide +kernel

private theorem box12442_13_gram15_run : box12442_13_gram14_left.bind (run row12442Orientation.signs 3 0xb9a4b465b265) = box12442_13_gram15_run0 :=
  box12442_13_gram15_run0_eq

private def box12442_13_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_13_gram15_run0 0 0 4 6 (-82387224324217) false).map Grid.toRows)
private def box12442_13_gram15_left : Option (Grid 12) := box12442_13_gram15_leftRows.map Grid.ofRows
private theorem box12442_13_gram15_left_eq : splitChild? row12442Orientation.signs box12442_13_gram15_run0 0 0 4 6 (-82387224324217) false = box12442_13_gram15_left := by decide +kernel

private def box12442_13_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_13_gram15_run0 0 0 4 6 (-82387224324217) true).map Grid.toRows)
private def box12442_13_gram15_right : Option (Grid 12) := box12442_13_gram15_rightRows.map Grid.ofRows
private theorem box12442_13_gram15_right_eq : splitChild? row12442Orientation.signs box12442_13_gram15_run0 0 0 4 6 (-82387224324217) true = box12442_13_gram15_right := by decide +kernel

private def box12442_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_13_gram15_left.bind (run row12442Orientation.signs 31 0x51622130321021b6b16461522130321021b66194b1645164b15261522130321021b691a66194b1649172b152615251a792b697a451a46194b964a964a564))).map Grid.toRows)
private def box12442_13_gram16_run0 : Option (Grid 12) := box12442_13_gram16_run0Rows.map Grid.ofRows
private theorem box12442_13_gram16_run0_eq : (box12442_13_gram15_left.bind (run row12442Orientation.signs 31 0x51622130321021b6b16461522130321021b66194b1645164b15261522130321021b691a66194b1649172b152615251a792b697a451a46194b964a964a564)) = box12442_13_gram16_run0 := by decide +kernel

private theorem box12442_13_gram16_run : box12442_13_gram15_left.bind (run row12442Orientation.signs 31 0x51622130321021b6b16461522130321021b66194b1645164b15261522130321021b691a66194b1649172b152615251a792b697a451a46194b964a964a564) = box12442_13_gram16_run0 :=
  box12442_13_gram16_run0_eq

def box12442_13_gram16 : Tree 12 := .close 31 0x51622130321021b6b16461522130321021b66194b1645164b15261522130321021b691a66194b1649172b152615251a792b697a451a46194b964a964a564
private theorem box12442_13_gram16_checked : box12442_13_gram16.checkToFrom row12442Orientation.signs (fun _ => false) box12442_13_gram15_left = true :=
  Tree.checkToFrom_close_eq box12442_13_gram16_run (by decide +kernel)

private def box12442_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_13_gram15_right.bind (run row12442Orientation.signs 32 0x869484a38493a8b286b28692a392b261a2619341823143212130321082ba81ba93b821b6b1649164a8926152b342a261a2418231432182302130321081ba21b6a1946194b16491645164b152915261522130321082b6a896215486b992b64265b96451a742b6ba96b46551a4b964a964a5649564))).map Grid.toRows)
private def box12442_13_gram17_run0 : Option (Grid 12) := box12442_13_gram17_run0Rows.map Grid.ofRows
private theorem box12442_13_gram17_run0_eq : (box12442_13_gram15_right.bind (run row12442Orientation.signs 32 0x869484a38493a8b286b28692a392b261a2619341823143212130321082ba81ba93b821b6b1649164a8926152b342a261a2418231432182302130321081ba21b6a1946194b16491645164b152915261522130321082b6a896215486b992b64265b96451a742b6ba96b46551a4b964a964a5649564)) = box12442_13_gram17_run0 := by decide +kernel

private def box12442_13_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_13_gram17_run0.bind (run row12442Orientation.signs 26 0x869484a38493a8b286b28692a392b261a2619341823143212130321082ba81ba93b821b6b1649164a8926152b342a261a2418231))).map Grid.toRows)
private def box12442_13_gram17_run32 : Option (Grid 12) := box12442_13_gram17_run32Rows.map Grid.ofRows
private theorem box12442_13_gram17_run32_eq : (box12442_13_gram17_run0.bind (run row12442Orientation.signs 26 0x869484a38493a8b286b28692a392b261a2619341823143212130321082ba81ba93b821b6b1649164a8926152b342a261a2418231)) = box12442_13_gram17_run32 := by decide +kernel

private theorem box12442_13_gram17_run : box12442_13_gram15_right.bind (run row12442Orientation.signs 58 0x869484a38493a8b286b28692a392b261a2619341823143212130321082ba81ba93b821b6b1649164a8926152b342a261a2418231432182302130321081ba21b6a1946194b16491645164b152915261522130321082b6a896215486b992b64265b96451a742b6ba96b46551a4b964a964a5649564) = box12442_13_gram17_run32 :=
  run_from_eq row12442Orientation.signs 32 26 0x869484a38493a8b286b28692a392b261a2619341823143212130321082ba81ba93b821b6b1649164a8926152b342a261a2418231432182302130321081ba21b6a1946194b16491645164b152915261522130321082b6a896215486b992b64265b96451a742b6ba96b46551a4b964a964a5649564 box12442_13_gram17_run0_eq (box12442_13_gram17_run32_eq)

def box12442_13_gram17 : Tree 12 := .close 58 0x869484a38493a8b286b28692a392b261a2619341823143212130321082ba81ba93b821b6b1649164a8926152b342a261a2418231432182302130321081ba21b6a1946194b16491645164b152915261522130321082b6a896215486b992b64265b96451a742b6ba96b46551a4b964a964a5649564
private theorem box12442_13_gram17_checked : box12442_13_gram17.checkToFrom row12442Orientation.signs (fun _ => false) box12442_13_gram15_right = true :=
  Tree.checkToFrom_close_eq box12442_13_gram17_run (by decide +kernel)

def box12442_13_gram15 : Tree 12 := .split 3 0xb9a4b465b265 4 6 (-82387224324217) box12442_13_gram16 box12442_13_gram17
private theorem box12442_13_gram15_checked : box12442_13_gram15.checkToFrom row12442Orientation.signs (fun _ => false) box12442_13_gram14_left = true :=
  Tree.checkToFrom_split_eq box12442_13_gram15_run box12442_13_gram15_left_eq box12442_13_gram15_right_eq box12442_13_gram16_checked box12442_13_gram17_checked

private def box12442_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_13_gram14_right.bind (run row12442Orientation.signs 17 0x419691646154516261522130321021b66194b152615251a791a6b26551a4a5646152))).map Grid.toRows)
private def box12442_13_gram18_run0 : Option (Grid 12) := box12442_13_gram18_run0Rows.map Grid.ofRows
private theorem box12442_13_gram18_run0_eq : (box12442_13_gram14_right.bind (run row12442Orientation.signs 17 0x419691646154516261522130321021b66194b152615251a791a6b26551a4a5646152)) = box12442_13_gram18_run0 := by decide +kernel

private theorem box12442_13_gram18_run : box12442_13_gram14_right.bind (run row12442Orientation.signs 17 0x419691646154516261522130321021b66194b152615251a791a6b26551a4a5646152) = box12442_13_gram18_run0 :=
  box12442_13_gram18_run0_eq

def box12442_13_gram18 : Tree 12 := .close 17 0x419691646154516261522130321021b66194b152615251a791a6b26551a4a5646152
private theorem box12442_13_gram18_checked : box12442_13_gram18.checkToFrom row12442Orientation.signs (fun _ => false) box12442_13_gram14_right = true :=
  Tree.checkToFrom_close_eq box12442_13_gram18_run (by decide +kernel)

def box12442_13_gram14 : Tree 12 := .split 5 0x51a751a46194a964a564 5 6 (93328210768593) box12442_13_gram15 box12442_13_gram18
private theorem box12442_13_gram14_checked : box12442_13_gram14.checkToFrom row12442Orientation.signs (fun _ => false) box12442_13_gram12_right = true :=
  Tree.checkToFrom_split_eq box12442_13_gram14_run box12442_13_gram14_left_eq box12442_13_gram14_right_eq box12442_13_gram15_checked box12442_13_gram18_checked

def box12442_13_gram12 : Tree 12 := .split 4 0x917297a47465b265 4 6 (-93328210768595) box12442_13_gram13 box12442_13_gram14
private theorem box12442_13_gram12_checked : box12442_13_gram12.checkToFrom row12442Orientation.signs (fun _ => false) box12442_13_gram10_right = true :=
  Tree.checkToFrom_split_eq box12442_13_gram12_run box12442_13_gram12_left_eq box12442_13_gram12_right_eq box12442_13_gram13_checked box12442_13_gram14_checked

def box12442_13_gram10 : Tree 12 := .split 2 0x86b4a964 5 6 (71446237879838) box12442_13_gram11 box12442_13_gram12
private theorem box12442_13_gram10_checked : box12442_13_gram10.checkToFrom row12442Orientation.signs (fun _ => false) box12442_13_gram9_left = true :=
  Tree.checkToFrom_split_eq box12442_13_gram10_run box12442_13_gram10_left_eq box12442_13_gram10_right_eq box12442_13_gram11_checked box12442_13_gram12_checked

private def box12442_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_13_gram9_right.bind (run row12442Orientation.signs 4 0x64a9a96464a9a964))).map Grid.toRows)
private def box12442_13_gram19_run0 : Option (Grid 12) := box12442_13_gram19_run0Rows.map Grid.ofRows
private theorem box12442_13_gram19_run0_eq : (box12442_13_gram9_right.bind (run row12442Orientation.signs 4 0x64a9a96464a9a964)) = box12442_13_gram19_run0 := by decide +kernel

private theorem box12442_13_gram19_run : box12442_13_gram9_right.bind (run row12442Orientation.signs 4 0x64a9a96464a9a964) = box12442_13_gram19_run0 :=
  box12442_13_gram19_run0_eq

def box12442_13_gram19 : Tree 12 := .close 4 0x64a9a96464a9a964
private theorem box12442_13_gram19_checked : box12442_13_gram19.checkToFrom row12442Orientation.signs (fun _ => false) box12442_13_gram9_right = true :=
  Tree.checkToFrom_close_eq box12442_13_gram19_run (by decide +kernel)

def box12442_13_gram9 : Tree 12 := .split 0 0x0 4 6 (-71446237879839) box12442_13_gram10 box12442_13_gram19
private theorem box12442_13_gram9_checked : box12442_13_gram9.checkToFrom row12442Orientation.signs (fun _ => false) box12442_13_gram8_left = true :=
  Tree.checkToFrom_split_eq box12442_13_gram9_run box12442_13_gram9_left_eq box12442_13_gram9_right_eq box12442_13_gram10_checked box12442_13_gram19_checked

private def box12442_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_13_gram8_right.bind (run row12442Orientation.signs 32 0x65212130321051766175216551a461526571a56176512130321021baa2765176617551a4b154a15461527651a59651767695a965b2656152a571659797a451a4a15451a7a5b6a96597657465))).map Grid.toRows)
private def box12442_13_gram20_run0 : Option (Grid 12) := box12442_13_gram20_run0Rows.map Grid.ofRows
private theorem box12442_13_gram20_run0_eq : (box12442_13_gram8_right.bind (run row12442Orientation.signs 32 0x65212130321051766175216551a461526571a56176512130321021baa2765176617551a4b154a15461527651a59651767695a965b2656152a571659797a451a4a15451a7a5b6a96597657465)) = box12442_13_gram20_run0 := by decide +kernel

private def box12442_13_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_13_gram20_run0.bind (run row12442Orientation.signs 6 0x652121303210517661752165))).map Grid.toRows)
private def box12442_13_gram20_run32 : Option (Grid 12) := box12442_13_gram20_run32Rows.map Grid.ofRows
private theorem box12442_13_gram20_run32_eq : (box12442_13_gram20_run0.bind (run row12442Orientation.signs 6 0x652121303210517661752165)) = box12442_13_gram20_run32 := by decide +kernel

private theorem box12442_13_gram20_run : box12442_13_gram8_right.bind (run row12442Orientation.signs 38 0x65212130321051766175216551a461526571a56176512130321021baa2765176617551a4b154a15461527651a59651767695a965b2656152a571659797a451a4a15451a7a5b6a96597657465) = box12442_13_gram20_run32 :=
  run_from_eq row12442Orientation.signs 32 6 0x65212130321051766175216551a461526571a56176512130321021baa2765176617551a4b154a15461527651a59651767695a965b2656152a571659797a451a4a15451a7a5b6a96597657465 box12442_13_gram20_run0_eq (box12442_13_gram20_run32_eq)

def box12442_13_gram20 : Tree 12 := .close 38 0x65212130321051766175216551a461526571a56176512130321021baa2765176617551a4b154a15461527651a59651767695a965b2656152a571659797a451a4a15451a7a5b6a96597657465
private theorem box12442_13_gram20_checked : box12442_13_gram20.checkToFrom row12442Orientation.signs (fun _ => false) box12442_13_gram8_right = true :=
  Tree.checkToFrom_close_eq box12442_13_gram20_run (by decide +kernel)

def box12442_13_gram8 : Tree 12 := .split 0 0x0 5 6 (115210183657349) box12442_13_gram9 box12442_13_gram20
private theorem box12442_13_gram8_checked : box12442_13_gram8.checkToFrom row12442Orientation.signs (fun _ => false) box12442_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box12442_13_gram8_run box12442_13_gram8_left_eq box12442_13_gram8_right_eq box12442_13_gram9_checked box12442_13_gram20_checked

def box12442_13_gram0 : Tree 12 := .split 10 0x213032707032327070323270b1a442536572a372 4 6 (-115210183657350) box12442_13_gram1 box12442_13_gram8
private theorem box12442_13_gram0_checked : box12442_13_gram0.checkToFrom row12442Orientation.signs (fun _ => false) box12442_13_start = true :=
  Tree.checkToFrom_split_eq box12442_13_gram0_run box12442_13_gram0_left_eq box12442_13_gram0_right_eq box12442_13_gram1_checked box12442_13_gram8_checked

def box12442_13 : CoherenceTree 12 := .box box12442_13_gram0

theorem box12442_13_checked : box12442_13.withAngles row12442Pattern row12442Orientation.signs row12442Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12442Pattern) (s := row12442Orientation.signs) (cuts := row12442Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box12442_13_gram0)
    box12442_13_start_eq box12442_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
