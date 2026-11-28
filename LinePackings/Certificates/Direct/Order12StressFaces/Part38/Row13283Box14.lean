module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part38.Row13283Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part38.Row13283Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13283 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13283_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13283Pattern row13283Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box13283_14_start : Option (Grid 12) := box13283_14_startRows.map Grid.ofRows
private theorem box13283_14_start_eq : (some (angleStart row13283Pattern row13283Cuts (208959985835573, 209329421742506))) = box13283_14_start := by decide +kernel

private def box13283_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_14_start.bind (run row13283Orientation.signs 9 0x213032102130321021303210213064b94285))).map Grid.toRows)
private def box13283_14_gram0_run0 : Option (Grid 12) := box13283_14_gram0_run0Rows.map Grid.ofRows
private theorem box13283_14_gram0_run0_eq : (box13283_14_start.bind (run row13283Orientation.signs 9 0x213032102130321021303210213064b94285)) = box13283_14_gram0_run0 := by decide +kernel

private theorem box13283_14_gram0_run : box13283_14_start.bind (run row13283Orientation.signs 9 0x213032102130321021303210213064b94285) = box13283_14_gram0_run0 :=
  box13283_14_gram0_run0_eq

private def box13283_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_14_gram0_run0 0 0 4 5 (119053892000608) false).map Grid.toRows)
private def box13283_14_gram0_left : Option (Grid 12) := box13283_14_gram0_leftRows.map Grid.ofRows
private theorem box13283_14_gram0_left_eq : splitChild? row13283Orientation.signs box13283_14_gram0_run0 0 0 4 5 (119053892000608) false = box13283_14_gram0_left := by decide +kernel

private def box13283_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_14_gram0_run0 0 0 4 5 (119053892000608) true).map Grid.toRows)
private def box13283_14_gram0_right : Option (Grid 12) := box13283_14_gram0_rightRows.map Grid.ofRows
private theorem box13283_14_gram0_right_eq : splitChild? row13283Orientation.signs box13283_14_gram0_run0 0 0 4 5 (119053892000608) true = box13283_14_gram0_right := by decide +kernel

private theorem box13283_14_gram1_run : box13283_14_gram0_left.bind (run row13283Orientation.signs 0 0x0) = box13283_14_gram0_left :=
  run_from_zero row13283Orientation.signs 0 box13283_14_gram0_left

private def box13283_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_14_gram0_left 0 0 4 6 (-115280204358798) false).map Grid.toRows)
private def box13283_14_gram1_left : Option (Grid 12) := box13283_14_gram1_leftRows.map Grid.ofRows
private theorem box13283_14_gram1_left_eq : splitChild? row13283Orientation.signs box13283_14_gram0_left 0 0 4 6 (-115280204358798) false = box13283_14_gram1_left := by decide +kernel

private def box13283_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_14_gram0_left 0 0 4 6 (-115280204358798) true).map Grid.toRows)
private def box13283_14_gram1_right : Option (Grid 12) := box13283_14_gram1_rightRows.map Grid.ofRows
private theorem box13283_14_gram1_right_eq : splitChild? row13283Orientation.signs box13283_14_gram0_left 0 0 4 6 (-115280204358798) true = box13283_14_gram1_right := by decide +kernel

private def box13283_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_14_gram1_left.bind (run row13283Orientation.signs 4 0x4031437174b68654))).map Grid.toRows)
private def box13283_14_gram2_run0 : Option (Grid 12) := box13283_14_gram2_run0Rows.map Grid.ofRows
private theorem box13283_14_gram2_run0_eq : (box13283_14_gram1_left.bind (run row13283Orientation.signs 4 0x4031437174b68654)) = box13283_14_gram2_run0 := by decide +kernel

private theorem box13283_14_gram2_run : box13283_14_gram1_left.bind (run row13283Orientation.signs 4 0x4031437174b68654) = box13283_14_gram2_run0 :=
  box13283_14_gram2_run0_eq

private def box13283_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_14_gram2_run0 0 0 4 5 (73916127129659) false).map Grid.toRows)
private def box13283_14_gram2_left : Option (Grid 12) := box13283_14_gram2_leftRows.map Grid.ofRows
private theorem box13283_14_gram2_left_eq : splitChild? row13283Orientation.signs box13283_14_gram2_run0 0 0 4 5 (73916127129659) false = box13283_14_gram2_left := by decide +kernel

private def box13283_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_14_gram2_run0 0 0 4 5 (73916127129659) true).map Grid.toRows)
private def box13283_14_gram2_right : Option (Grid 12) := box13283_14_gram2_rightRows.map Grid.ofRows
private theorem box13283_14_gram2_right_eq : splitChild? row13283Orientation.signs box13283_14_gram2_run0 0 0 4 5 (73916127129659) true = box13283_14_gram2_right := by decide +kernel

private theorem box13283_14_gram3_run : box13283_14_gram2_left.bind (run row13283Orientation.signs 0 0x0) = box13283_14_gram2_left :=
  run_from_zero row13283Orientation.signs 0 box13283_14_gram2_left

private def box13283_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_14_gram2_left 0 0 4 6 (-158531125408842) false).map Grid.toRows)
private def box13283_14_gram3_left : Option (Grid 12) := box13283_14_gram3_leftRows.map Grid.ofRows
private theorem box13283_14_gram3_left_eq : splitChild? row13283Orientation.signs box13283_14_gram2_left 0 0 4 6 (-158531125408842) false = box13283_14_gram3_left := by decide +kernel

private def box13283_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_14_gram2_left 0 0 4 6 (-158531125408842) true).map Grid.toRows)
private def box13283_14_gram3_right : Option (Grid 12) := box13283_14_gram3_rightRows.map Grid.ofRows
private theorem box13283_14_gram3_right_eq : splitChild? row13283Orientation.signs box13283_14_gram2_left 0 0 4 6 (-158531125408842) true = box13283_14_gram3_right := by decide +kernel

private def box13283_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_14_gram3_left.bind (run row13283Orientation.signs 24 0xa1525142a26142802130321061b461942194328484924371403191ba43b7b1a774b682654265b1a4ba94ba64a9648654))).map Grid.toRows)
private def box13283_14_gram4_run0 : Option (Grid 12) := box13283_14_gram4_run0Rows.map Grid.ofRows
private theorem box13283_14_gram4_run0_eq : (box13283_14_gram3_left.bind (run row13283Orientation.signs 24 0xa1525142a26142802130321061b461942194328484924371403191ba43b7b1a774b682654265b1a4ba94ba64a9648654)) = box13283_14_gram4_run0 := by decide +kernel

private theorem box13283_14_gram4_run : box13283_14_gram3_left.bind (run row13283Orientation.signs 24 0xa1525142a26142802130321061b461942194328484924371403191ba43b7b1a774b682654265b1a4ba94ba64a9648654) = box13283_14_gram4_run0 :=
  box13283_14_gram4_run0_eq

def box13283_14_gram4 : Tree 12 := .close 24 0xa1525142a26142802130321061b461942194328484924371403191ba43b7b1a774b682654265b1a4ba94ba64a9648654
private theorem box13283_14_gram4_checked : box13283_14_gram4.checkToFrom row13283Orientation.signs (fun _ => false) box13283_14_gram3_left = true :=
  Tree.checkToFrom_close_eq box13283_14_gram4_run (by decide +kernel)

private theorem box13283_14_gram5_run : box13283_14_gram3_right.bind (run row13283Orientation.signs 0 0x0) = box13283_14_gram3_right :=
  run_from_zero row13283Orientation.signs 0 box13283_14_gram3_right

private def box13283_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_14_gram3_right 0 0 4 5 (51347244694184) false).map Grid.toRows)
private def box13283_14_gram5_left : Option (Grid 12) := box13283_14_gram5_leftRows.map Grid.ofRows
private theorem box13283_14_gram5_left_eq : splitChild? row13283Orientation.signs box13283_14_gram3_right 0 0 4 5 (51347244694184) false = box13283_14_gram5_left := by decide +kernel

private def box13283_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_14_gram3_right 0 0 4 5 (51347244694184) true).map Grid.toRows)
private def box13283_14_gram5_right : Option (Grid 12) := box13283_14_gram5_rightRows.map Grid.ofRows
private theorem box13283_14_gram5_right_eq : splitChild? row13283Orientation.signs box13283_14_gram3_right 0 0 4 5 (51347244694184) true = box13283_14_gram5_right := by decide +kernel

private theorem box13283_14_gram6_run : box13283_14_gram5_left.bind (run row13283Orientation.signs 0 0x0) = box13283_14_gram5_left :=
  run_from_zero row13283Orientation.signs 0 box13283_14_gram5_left

private def box13283_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_14_gram5_left 0 0 4 6 (-136905664883820) false).map Grid.toRows)
private def box13283_14_gram6_left : Option (Grid 12) := box13283_14_gram6_leftRows.map Grid.ofRows
private theorem box13283_14_gram6_left_eq : splitChild? row13283Orientation.signs box13283_14_gram5_left 0 0 4 6 (-136905664883820) false = box13283_14_gram6_left := by decide +kernel

private def box13283_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_14_gram5_left 0 0 4 6 (-136905664883820) true).map Grid.toRows)
private def box13283_14_gram6_right : Option (Grid 12) := box13283_14_gram6_rightRows.map Grid.ofRows
private theorem box13283_14_gram6_right_eq : splitChild? row13283Orientation.signs box13283_14_gram5_left 0 0 4 6 (-136905664883820) true = box13283_14_gram6_right := by decide +kernel

private def box13283_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_14_gram6_left.bind (run row13283Orientation.signs 25 0x3120329821a6a29493424280321042a621a6a29561b461944082437191bab1a774b695a6ba968496426595a4ba94a9648654))).map Grid.toRows)
private def box13283_14_gram7_run0 : Option (Grid 12) := box13283_14_gram7_run0Rows.map Grid.ofRows
private theorem box13283_14_gram7_run0_eq : (box13283_14_gram6_left.bind (run row13283Orientation.signs 25 0x3120329821a6a29493424280321042a621a6a29561b461944082437191bab1a774b695a6ba968496426595a4ba94a9648654)) = box13283_14_gram7_run0 := by decide +kernel

private theorem box13283_14_gram7_run : box13283_14_gram6_left.bind (run row13283Orientation.signs 25 0x3120329821a6a29493424280321042a621a6a29561b461944082437191bab1a774b695a6ba968496426595a4ba94a9648654) = box13283_14_gram7_run0 :=
  box13283_14_gram7_run0_eq

def box13283_14_gram7 : Tree 12 := .close 25 0x3120329821a6a29493424280321042a621a6a29561b461944082437191bab1a774b695a6ba968496426595a4ba94a9648654
private theorem box13283_14_gram7_checked : box13283_14_gram7.checkToFrom row13283Orientation.signs (fun _ => false) box13283_14_gram6_left = true :=
  Tree.checkToFrom_close_eq box13283_14_gram7_run (by decide +kernel)

private def box13283_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_14_gram6_right.bind (run row13283Orientation.signs 2 0x8496a964))).map Grid.toRows)
private def box13283_14_gram8_run0 : Option (Grid 12) := box13283_14_gram8_run0Rows.map Grid.ofRows
private theorem box13283_14_gram8_run0_eq : (box13283_14_gram6_right.bind (run row13283Orientation.signs 2 0x8496a964)) = box13283_14_gram8_run0 := by decide +kernel

private theorem box13283_14_gram8_run : box13283_14_gram6_right.bind (run row13283Orientation.signs 2 0x8496a964) = box13283_14_gram8_run0 :=
  box13283_14_gram8_run0_eq

private def box13283_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_14_gram8_run0 0 0 4 5 (40062803476447) false).map Grid.toRows)
private def box13283_14_gram8_left : Option (Grid 12) := box13283_14_gram8_leftRows.map Grid.ofRows
private theorem box13283_14_gram8_left_eq : splitChild? row13283Orientation.signs box13283_14_gram8_run0 0 0 4 5 (40062803476447) false = box13283_14_gram8_left := by decide +kernel

private def box13283_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_14_gram8_run0 0 0 4 5 (40062803476447) true).map Grid.toRows)
private def box13283_14_gram8_right : Option (Grid 12) := box13283_14_gram8_rightRows.map Grid.ofRows
private theorem box13283_14_gram8_right_eq : splitChild? row13283Orientation.signs box13283_14_gram8_run0 0 0 4 5 (40062803476447) true = box13283_14_gram8_right := by decide +kernel

private def box13283_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_14_gram8_left.bind (run row13283Orientation.signs 7 0x4085846586948492504284204265))).map Grid.toRows)
private def box13283_14_gram9_run0 : Option (Grid 12) := box13283_14_gram9_run0Rows.map Grid.ofRows
private theorem box13283_14_gram9_run0_eq : (box13283_14_gram8_left.bind (run row13283Orientation.signs 7 0x4085846586948492504284204265)) = box13283_14_gram9_run0 := by decide +kernel

private theorem box13283_14_gram9_run : box13283_14_gram8_left.bind (run row13283Orientation.signs 7 0x4085846586948492504284204265) = box13283_14_gram9_run0 :=
  box13283_14_gram9_run0_eq

def box13283_14_gram9 : Tree 12 := .close 7 0x4085846586948492504284204265
private theorem box13283_14_gram9_checked : box13283_14_gram9.checkToFrom row13283Orientation.signs (fun _ => false) box13283_14_gram8_left = true :=
  Tree.checkToFrom_close_eq box13283_14_gram9_run (by decide +kernel)

private def box13283_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_14_gram8_right.bind (run row13283Orientation.signs 14 0x84204210215440825164849251424265619491bab1a74285ba54ba71))).map Grid.toRows)
private def box13283_14_gram10_run0 : Option (Grid 12) := box13283_14_gram10_run0Rows.map Grid.ofRows
private theorem box13283_14_gram10_run0_eq : (box13283_14_gram8_right.bind (run row13283Orientation.signs 14 0x84204210215440825164849251424265619491bab1a74285ba54ba71)) = box13283_14_gram10_run0 := by decide +kernel

private theorem box13283_14_gram10_run : box13283_14_gram8_right.bind (run row13283Orientation.signs 14 0x84204210215440825164849251424265619491bab1a74285ba54ba71) = box13283_14_gram10_run0 :=
  box13283_14_gram10_run0_eq

def box13283_14_gram10 : Tree 12 := .close 14 0x84204210215440825164849251424265619491bab1a74285ba54ba71
private theorem box13283_14_gram10_checked : box13283_14_gram10.checkToFrom row13283Orientation.signs (fun _ => false) box13283_14_gram8_right = true :=
  Tree.checkToFrom_close_eq box13283_14_gram10_run (by decide +kernel)

def box13283_14_gram8 : Tree 12 := .split 2 0x8496a964 4 5 (40062803476447) box13283_14_gram9 box13283_14_gram10
private theorem box13283_14_gram8_checked : box13283_14_gram8.checkToFrom row13283Orientation.signs (fun _ => false) box13283_14_gram6_right = true :=
  Tree.checkToFrom_split_eq box13283_14_gram8_run box13283_14_gram8_left_eq box13283_14_gram8_right_eq box13283_14_gram9_checked box13283_14_gram10_checked

def box13283_14_gram6 : Tree 12 := .split 0 0x0 4 6 (-136905664883820) box13283_14_gram7 box13283_14_gram8
private theorem box13283_14_gram6_checked : box13283_14_gram6.checkToFrom row13283Orientation.signs (fun _ => false) box13283_14_gram5_left = true :=
  Tree.checkToFrom_split_eq box13283_14_gram6_run box13283_14_gram6_left_eq box13283_14_gram6_right_eq box13283_14_gram7_checked box13283_14_gram8_checked

private def box13283_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_14_gram5_right.bind (run row13283Orientation.signs 3 0x428542658654))).map Grid.toRows)
private def box13283_14_gram11_run0 : Option (Grid 12) := box13283_14_gram11_run0Rows.map Grid.ofRows
private theorem box13283_14_gram11_run0_eq : (box13283_14_gram5_right.bind (run row13283Orientation.signs 3 0x428542658654)) = box13283_14_gram11_run0 := by decide +kernel

private theorem box13283_14_gram11_run : box13283_14_gram5_right.bind (run row13283Orientation.signs 3 0x428542658654) = box13283_14_gram11_run0 :=
  box13283_14_gram11_run0_eq

private def box13283_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_14_gram11_run0 0 0 4 6 (-136905664883820) false).map Grid.toRows)
private def box13283_14_gram11_left : Option (Grid 12) := box13283_14_gram11_leftRows.map Grid.ofRows
private theorem box13283_14_gram11_left_eq : splitChild? row13283Orientation.signs box13283_14_gram11_run0 0 0 4 6 (-136905664883820) false = box13283_14_gram11_left := by decide +kernel

private def box13283_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_14_gram11_run0 0 0 4 6 (-136905664883820) true).map Grid.toRows)
private def box13283_14_gram11_right : Option (Grid 12) := box13283_14_gram11_rightRows.map Grid.ofRows
private theorem box13283_14_gram11_right_eq : splitChild? row13283Orientation.signs box13283_14_gram11_run0 0 0 4 6 (-136905664883820) true = box13283_14_gram11_right := by decide +kernel

private def box13283_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_14_gram11_left.bind (run row13283Orientation.signs 17 0x421021a661b46194a2544082428091bab1a7ba96a5968496a295426595a4a9648654))).map Grid.toRows)
private def box13283_14_gram12_run0 : Option (Grid 12) := box13283_14_gram12_run0Rows.map Grid.ofRows
private theorem box13283_14_gram12_run0_eq : (box13283_14_gram11_left.bind (run row13283Orientation.signs 17 0x421021a661b46194a2544082428091bab1a7ba96a5968496a295426595a4a9648654)) = box13283_14_gram12_run0 := by decide +kernel

private theorem box13283_14_gram12_run : box13283_14_gram11_left.bind (run row13283Orientation.signs 17 0x421021a661b46194a2544082428091bab1a7ba96a5968496a295426595a4a9648654) = box13283_14_gram12_run0 :=
  box13283_14_gram12_run0_eq

def box13283_14_gram12 : Tree 12 := .close 17 0x421021a661b46194a2544082428091bab1a7ba96a5968496a295426595a4a9648654
private theorem box13283_14_gram12_checked : box13283_14_gram12.checkToFrom row13283Orientation.signs (fun _ => false) box13283_14_gram11_left = true :=
  Tree.checkToFrom_close_eq box13283_14_gram12_run (by decide +kernel)

private def box13283_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_14_gram11_right.bind (run row13283Orientation.signs 17 0x91529542914251424280213092a642a6a2943284849240314280431040828496a964))).map Grid.toRows)
private def box13283_14_gram13_run0 : Option (Grid 12) := box13283_14_gram13_run0Rows.map Grid.ofRows
private theorem box13283_14_gram13_run0_eq : (box13283_14_gram11_right.bind (run row13283Orientation.signs 17 0x91529542914251424280213092a642a6a2943284849240314280431040828496a964)) = box13283_14_gram13_run0 := by decide +kernel

private theorem box13283_14_gram13_run : box13283_14_gram11_right.bind (run row13283Orientation.signs 17 0x91529542914251424280213092a642a6a2943284849240314280431040828496a964) = box13283_14_gram13_run0 :=
  box13283_14_gram13_run0_eq

def box13283_14_gram13 : Tree 12 := .close 17 0x91529542914251424280213092a642a6a2943284849240314280431040828496a964
private theorem box13283_14_gram13_checked : box13283_14_gram13.checkToFrom row13283Orientation.signs (fun _ => false) box13283_14_gram11_right = true :=
  Tree.checkToFrom_close_eq box13283_14_gram13_run (by decide +kernel)

def box13283_14_gram11 : Tree 12 := .split 3 0x428542658654 4 6 (-136905664883820) box13283_14_gram12 box13283_14_gram13
private theorem box13283_14_gram11_checked : box13283_14_gram11.checkToFrom row13283Orientation.signs (fun _ => false) box13283_14_gram5_right = true :=
  Tree.checkToFrom_split_eq box13283_14_gram11_run box13283_14_gram11_left_eq box13283_14_gram11_right_eq box13283_14_gram12_checked box13283_14_gram13_checked

def box13283_14_gram5 : Tree 12 := .split 0 0x0 4 5 (51347244694184) box13283_14_gram6 box13283_14_gram11
private theorem box13283_14_gram5_checked : box13283_14_gram5.checkToFrom row13283Orientation.signs (fun _ => false) box13283_14_gram3_right = true :=
  Tree.checkToFrom_split_eq box13283_14_gram5_run box13283_14_gram5_left_eq box13283_14_gram5_right_eq box13283_14_gram6_checked box13283_14_gram11_checked

def box13283_14_gram3 : Tree 12 := .split 0 0x0 4 6 (-158531125408842) box13283_14_gram4 box13283_14_gram5
private theorem box13283_14_gram3_checked : box13283_14_gram3.checkToFrom row13283Orientation.signs (fun _ => false) box13283_14_gram2_left = true :=
  Tree.checkToFrom_split_eq box13283_14_gram3_run box13283_14_gram3_left_eq box13283_14_gram3_right_eq box13283_14_gram4_checked box13283_14_gram5_checked

private def box13283_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_14_gram2_right.bind (run row13283Orientation.signs 18 0x32102194328491848142428021404310849240824031849664a543a54285826542658654))).map Grid.toRows)
private def box13283_14_gram14_run0 : Option (Grid 12) := box13283_14_gram14_run0Rows.map Grid.ofRows
private theorem box13283_14_gram14_run0_eq : (box13283_14_gram2_right.bind (run row13283Orientation.signs 18 0x32102194328491848142428021404310849240824031849664a543a54285826542658654)) = box13283_14_gram14_run0 := by decide +kernel

private theorem box13283_14_gram14_run : box13283_14_gram2_right.bind (run row13283Orientation.signs 18 0x32102194328491848142428021404310849240824031849664a543a54285826542658654) = box13283_14_gram14_run0 :=
  box13283_14_gram14_run0_eq

def box13283_14_gram14 : Tree 12 := .close 18 0x32102194328491848142428021404310849240824031849664a543a54285826542658654
private theorem box13283_14_gram14_checked : box13283_14_gram14.checkToFrom row13283Orientation.signs (fun _ => false) box13283_14_gram2_right = true :=
  Tree.checkToFrom_close_eq box13283_14_gram14_run (by decide +kernel)

def box13283_14_gram2 : Tree 12 := .split 4 0x4031437174b68654 4 5 (73916127129659) box13283_14_gram3 box13283_14_gram14
private theorem box13283_14_gram2_checked : box13283_14_gram2.checkToFrom row13283Orientation.signs (fun _ => false) box13283_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box13283_14_gram2_run box13283_14_gram2_left_eq box13283_14_gram2_right_eq box13283_14_gram3_checked box13283_14_gram14_checked

private theorem box13283_14_gram15_run : box13283_14_gram1_right.bind (run row13283Orientation.signs 0 0x0) = box13283_14_gram1_right :=
  run_from_zero row13283Orientation.signs 0 box13283_14_gram1_right

private def box13283_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_14_gram1_right 0 0 4 5 (73916127129659) false).map Grid.toRows)
private def box13283_14_gram15_left : Option (Grid 12) := box13283_14_gram15_leftRows.map Grid.ofRows
private theorem box13283_14_gram15_left_eq : splitChild? row13283Orientation.signs box13283_14_gram1_right 0 0 4 5 (73916127129659) false = box13283_14_gram15_left := by decide +kernel

private def box13283_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_14_gram1_right 0 0 4 5 (73916127129659) true).map Grid.toRows)
private def box13283_14_gram15_right : Option (Grid 12) := box13283_14_gram15_rightRows.map Grid.ofRows
private theorem box13283_14_gram15_right_eq : splitChild? row13283Orientation.signs box13283_14_gram1_right 0 0 4 5 (73916127129659) true = box13283_14_gram15_right := by decide +kernel

private theorem box13283_14_gram16_run : box13283_14_gram15_left.bind (run row13283Orientation.signs 0 0x0) = box13283_14_gram15_left :=
  run_from_zero row13283Orientation.signs 0 box13283_14_gram15_left

private def box13283_14_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_14_gram15_left 0 0 4 6 (-72029283308754) false).map Grid.toRows)
private def box13283_14_gram16_left : Option (Grid 12) := box13283_14_gram16_leftRows.map Grid.ofRows
private theorem box13283_14_gram16_left_eq : splitChild? row13283Orientation.signs box13283_14_gram15_left 0 0 4 6 (-72029283308754) false = box13283_14_gram16_left := by decide +kernel

private def box13283_14_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_14_gram15_left 0 0 4 6 (-72029283308754) true).map Grid.toRows)
private def box13283_14_gram16_right : Option (Grid 12) := box13283_14_gram16_rightRows.map Grid.ofRows
private theorem box13283_14_gram16_right_eq : splitChild? row13283Orientation.signs box13283_14_gram15_left 0 0 4 6 (-72029283308754) true = box13283_14_gram16_right := by decide +kernel

private def box13283_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_14_gram16_left.bind (run row13283Orientation.signs 1 0xa964))).map Grid.toRows)
private def box13283_14_gram17_run0 : Option (Grid 12) := box13283_14_gram17_run0Rows.map Grid.ofRows
private theorem box13283_14_gram17_run0_eq : (box13283_14_gram16_left.bind (run row13283Orientation.signs 1 0xa964)) = box13283_14_gram17_run0 := by decide +kernel

private theorem box13283_14_gram17_run : box13283_14_gram16_left.bind (run row13283Orientation.signs 1 0xa964) = box13283_14_gram17_run0 :=
  box13283_14_gram17_run0_eq

private def box13283_14_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_14_gram17_run0 0 0 4 5 (51347244694184) false).map Grid.toRows)
private def box13283_14_gram17_left : Option (Grid 12) := box13283_14_gram17_leftRows.map Grid.ofRows
private theorem box13283_14_gram17_left_eq : splitChild? row13283Orientation.signs box13283_14_gram17_run0 0 0 4 5 (51347244694184) false = box13283_14_gram17_left := by decide +kernel

private def box13283_14_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_14_gram17_run0 0 0 4 5 (51347244694184) true).map Grid.toRows)
private def box13283_14_gram17_right : Option (Grid 12) := box13283_14_gram17_rightRows.map Grid.ofRows
private theorem box13283_14_gram17_right_eq : splitChild? row13283Orientation.signs box13283_14_gram17_run0 0 0 4 5 (51347244694184) true = box13283_14_gram17_right := by decide +kernel

private def box13283_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_14_gram17_left.bind (run row13283Orientation.signs 1 0x95a4))).map Grid.toRows)
private def box13283_14_gram18_run0 : Option (Grid 12) := box13283_14_gram18_run0Rows.map Grid.ofRows
private theorem box13283_14_gram18_run0_eq : (box13283_14_gram17_left.bind (run row13283Orientation.signs 1 0x95a4)) = box13283_14_gram18_run0 := by decide +kernel

private theorem box13283_14_gram18_run : box13283_14_gram17_left.bind (run row13283Orientation.signs 1 0x95a4) = box13283_14_gram18_run0 :=
  box13283_14_gram18_run0_eq

private def box13283_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_14_gram18_run0 0 0 4 6 (-93654743833776) false).map Grid.toRows)
private def box13283_14_gram18_left : Option (Grid 12) := box13283_14_gram18_leftRows.map Grid.ofRows
private theorem box13283_14_gram18_left_eq : splitChild? row13283Orientation.signs box13283_14_gram18_run0 0 0 4 6 (-93654743833776) false = box13283_14_gram18_left := by decide +kernel

private def box13283_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_14_gram18_run0 0 0 4 6 (-93654743833776) true).map Grid.toRows)
private def box13283_14_gram18_right : Option (Grid 12) := box13283_14_gram18_rightRows.map Grid.ofRows
private theorem box13283_14_gram18_right_eq : splitChild? row13283Orientation.signs box13283_14_gram18_run0 0 0 4 6 (-93654743833776) true = box13283_14_gram18_right := by decide +kernel

private def box13283_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_14_gram18_left.bind (run row13283Orientation.signs 22 0x619491a6619491a6619491a66194403191a6a59643a595a461946154514250424031a596426595a4a964a564))).map Grid.toRows)
private def box13283_14_gram19_run0 : Option (Grid 12) := box13283_14_gram19_run0Rows.map Grid.ofRows
private theorem box13283_14_gram19_run0_eq : (box13283_14_gram18_left.bind (run row13283Orientation.signs 22 0x619491a6619491a6619491a66194403191a6a59643a595a461946154514250424031a596426595a4a964a564)) = box13283_14_gram19_run0 := by decide +kernel

private theorem box13283_14_gram19_run : box13283_14_gram18_left.bind (run row13283Orientation.signs 22 0x619491a6619491a6619491a66194403191a6a59643a595a461946154514250424031a596426595a4a964a564) = box13283_14_gram19_run0 :=
  box13283_14_gram19_run0_eq

private def box13283_14_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_14_gram19_run0 0 0 4 5 (40062803476447) false).map Grid.toRows)
private def box13283_14_gram19_left : Option (Grid 12) := box13283_14_gram19_leftRows.map Grid.ofRows
private theorem box13283_14_gram19_left_eq : splitChild? row13283Orientation.signs box13283_14_gram19_run0 0 0 4 5 (40062803476447) false = box13283_14_gram19_left := by decide +kernel

private def box13283_14_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_14_gram19_run0 0 0 4 5 (40062803476447) true).map Grid.toRows)
private def box13283_14_gram19_right : Option (Grid 12) := box13283_14_gram19_rightRows.map Grid.ofRows
private theorem box13283_14_gram19_right_eq : splitChild? row13283Orientation.signs box13283_14_gram19_run0 0 0 4 5 (40062803476447) true = box13283_14_gram19_right := by decide +kernel

private def box13283_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_14_gram19_left.bind (run row13283Orientation.signs 19 0x405240314321213032105098906595a421549062605250429041a596426595a4956451644052))).map Grid.toRows)
private def box13283_14_gram20_run0 : Option (Grid 12) := box13283_14_gram20_run0Rows.map Grid.ofRows
private theorem box13283_14_gram20_run0_eq : (box13283_14_gram19_left.bind (run row13283Orientation.signs 19 0x405240314321213032105098906595a421549062605250429041a596426595a4956451644052)) = box13283_14_gram20_run0 := by decide +kernel

private theorem box13283_14_gram20_run : box13283_14_gram19_left.bind (run row13283Orientation.signs 19 0x405240314321213032105098906595a421549062605250429041a596426595a4956451644052) = box13283_14_gram20_run0 :=
  box13283_14_gram20_run0_eq

def box13283_14_gram20 : Tree 12 := .close 19 0x405240314321213032105098906595a421549062605250429041a596426595a4956451644052
private theorem box13283_14_gram20_checked : box13283_14_gram20.checkToFrom row13283Orientation.signs (fun _ => false) box13283_14_gram19_left = true :=
  Tree.checkToFrom_close_eq box13283_14_gram20_run (by decide +kernel)

private def box13283_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_14_gram19_right.bind (run row13283Orientation.signs 32 0x504242514051213051203210509821659065806595a451a4a1946194865461549062605240525142504290414031432184502130321091a6a5964265216595a451a49564615451425042))).map Grid.toRows)
private def box13283_14_gram21_run0 : Option (Grid 12) := box13283_14_gram21_run0Rows.map Grid.ofRows
private theorem box13283_14_gram21_run0_eq : (box13283_14_gram19_right.bind (run row13283Orientation.signs 32 0x504242514051213051203210509821659065806595a451a4a1946194865461549062605240525142504290414031432184502130321091a6a5964265216595a451a49564615451425042)) = box13283_14_gram21_run0 := by decide +kernel

private def box13283_14_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_14_gram21_run0.bind (run row13283Orientation.signs 5 0x50424251405121305120))).map Grid.toRows)
private def box13283_14_gram21_run32 : Option (Grid 12) := box13283_14_gram21_run32Rows.map Grid.ofRows
private theorem box13283_14_gram21_run32_eq : (box13283_14_gram21_run0.bind (run row13283Orientation.signs 5 0x50424251405121305120)) = box13283_14_gram21_run32 := by decide +kernel

private theorem box13283_14_gram21_run : box13283_14_gram19_right.bind (run row13283Orientation.signs 37 0x504242514051213051203210509821659065806595a451a4a1946194865461549062605240525142504290414031432184502130321091a6a5964265216595a451a49564615451425042) = box13283_14_gram21_run32 :=
  run_from_eq row13283Orientation.signs 32 5 0x504242514051213051203210509821659065806595a451a4a1946194865461549062605240525142504290414031432184502130321091a6a5964265216595a451a49564615451425042 box13283_14_gram21_run0_eq (box13283_14_gram21_run32_eq)

def box13283_14_gram21 : Tree 12 := .close 37 0x504242514051213051203210509821659065806595a451a4a1946194865461549062605240525142504290414031432184502130321091a6a5964265216595a451a49564615451425042
private theorem box13283_14_gram21_checked : box13283_14_gram21.checkToFrom row13283Orientation.signs (fun _ => false) box13283_14_gram19_right = true :=
  Tree.checkToFrom_close_eq box13283_14_gram21_run (by decide +kernel)

def box13283_14_gram19 : Tree 12 := .split 22 0x619491a6619491a6619491a66194403191a6a59643a595a461946154514250424031a596426595a4a964a564 4 5 (40062803476447) box13283_14_gram20 box13283_14_gram21
private theorem box13283_14_gram19_checked : box13283_14_gram19.checkToFrom row13283Orientation.signs (fun _ => false) box13283_14_gram18_left = true :=
  Tree.checkToFrom_split_eq box13283_14_gram19_run box13283_14_gram19_left_eq box13283_14_gram19_right_eq box13283_14_gram20_checked box13283_14_gram21_checked

private def box13283_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_14_gram18_right.bind (run row13283Orientation.signs 19 0x542050989065605490625062904140314310915460546052405251425042403143a542659564))).map Grid.toRows)
private def box13283_14_gram22_run0 : Option (Grid 12) := box13283_14_gram22_run0Rows.map Grid.ofRows
private theorem box13283_14_gram22_run0_eq : (box13283_14_gram18_right.bind (run row13283Orientation.signs 19 0x542050989065605490625062904140314310915460546052405251425042403143a542659564)) = box13283_14_gram22_run0 := by decide +kernel

private theorem box13283_14_gram22_run : box13283_14_gram18_right.bind (run row13283Orientation.signs 19 0x542050989065605490625062904140314310915460546052405251425042403143a542659564) = box13283_14_gram22_run0 :=
  box13283_14_gram22_run0_eq

def box13283_14_gram22 : Tree 12 := .close 19 0x542050989065605490625062904140314310915460546052405251425042403143a542659564
private theorem box13283_14_gram22_checked : box13283_14_gram22.checkToFrom row13283Orientation.signs (fun _ => false) box13283_14_gram18_right = true :=
  Tree.checkToFrom_close_eq box13283_14_gram22_run (by decide +kernel)

def box13283_14_gram18 : Tree 12 := .split 1 0x95a4 4 6 (-93654743833776) box13283_14_gram19 box13283_14_gram22
private theorem box13283_14_gram18_checked : box13283_14_gram18.checkToFrom row13283Orientation.signs (fun _ => false) box13283_14_gram17_left = true :=
  Tree.checkToFrom_split_eq box13283_14_gram18_run box13283_14_gram18_left_eq box13283_14_gram18_right_eq box13283_14_gram19_checked box13283_14_gram22_checked

private def box13283_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_14_gram17_right.bind (run row13283Orientation.signs 7 0x4031a89643a5428551a4a8548654))).map Grid.toRows)
private def box13283_14_gram23_run0 : Option (Grid 12) := box13283_14_gram23_run0Rows.map Grid.ofRows
private theorem box13283_14_gram23_run0_eq : (box13283_14_gram17_right.bind (run row13283Orientation.signs 7 0x4031a89643a5428551a4a8548654)) = box13283_14_gram23_run0 := by decide +kernel

private theorem box13283_14_gram23_run : box13283_14_gram17_right.bind (run row13283Orientation.signs 7 0x4031a89643a5428551a4a8548654) = box13283_14_gram23_run0 :=
  box13283_14_gram23_run0_eq

private def box13283_14_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_14_gram23_run0 0 0 4 6 (-93654743833776) false).map Grid.toRows)
private def box13283_14_gram23_left : Option (Grid 12) := box13283_14_gram23_leftRows.map Grid.ofRows
private theorem box13283_14_gram23_left_eq : splitChild? row13283Orientation.signs box13283_14_gram23_run0 0 0 4 6 (-93654743833776) false = box13283_14_gram23_left := by decide +kernel

private def box13283_14_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_14_gram23_run0 0 0 4 6 (-93654743833776) true).map Grid.toRows)
private def box13283_14_gram23_right : Option (Grid 12) := box13283_14_gram23_rightRows.map Grid.ofRows
private theorem box13283_14_gram23_right_eq : splitChild? row13283Orientation.signs box13283_14_gram23_run0 0 0 4 6 (-93654743833776) true = box13283_14_gram23_right := by decide +kernel

private theorem box13283_14_gram24_run : box13283_14_gram23_left.bind (run row13283Orientation.signs 0 0x0) = box13283_14_gram23_left :=
  run_from_zero row13283Orientation.signs 0 box13283_14_gram23_left

private def box13283_14_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_14_gram23_left 0 0 4 5 (62631685911921) false).map Grid.toRows)
private def box13283_14_gram24_left : Option (Grid 12) := box13283_14_gram24_leftRows.map Grid.ofRows
private theorem box13283_14_gram24_left_eq : splitChild? row13283Orientation.signs box13283_14_gram23_left 0 0 4 5 (62631685911921) false = box13283_14_gram24_left := by decide +kernel

private def box13283_14_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_14_gram23_left 0 0 4 5 (62631685911921) true).map Grid.toRows)
private def box13283_14_gram24_right : Option (Grid 12) := box13283_14_gram24_rightRows.map Grid.ofRows
private theorem box13283_14_gram24_right_eq : splitChild? row13283Orientation.signs box13283_14_gram23_left 0 0 4 5 (62631685911921) true = box13283_14_gram24_right := by decide +kernel

private def box13283_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_14_gram24_left.bind (run row13283Orientation.signs 14 0x80658694605250428432403143212130321084968654215451424265))).map Grid.toRows)
private def box13283_14_gram25_run0 : Option (Grid 12) := box13283_14_gram25_run0Rows.map Grid.ofRows
private theorem box13283_14_gram25_run0_eq : (box13283_14_gram24_left.bind (run row13283Orientation.signs 14 0x80658694605250428432403143212130321084968654215451424265)) = box13283_14_gram25_run0 := by decide +kernel

private theorem box13283_14_gram25_run : box13283_14_gram24_left.bind (run row13283Orientation.signs 14 0x80658694605250428432403143212130321084968654215451424265) = box13283_14_gram25_run0 :=
  box13283_14_gram25_run0_eq

def box13283_14_gram25 : Tree 12 := .close 14 0x80658694605250428432403143212130321084968654215451424265
private theorem box13283_14_gram25_checked : box13283_14_gram25.checkToFrom row13283Orientation.signs (fun _ => false) box13283_14_gram24_left = true :=
  Tree.checkToFrom_close_eq box13283_14_gram25_run (by decide +kernel)

private def box13283_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_14_gram24_right.bind (run row13283Orientation.signs 26 0x832121808260865081302130321081a5608582658065869486542154605251425042403142808420849643a5426551a4a5648654))).map Grid.toRows)
private def box13283_14_gram26_run0 : Option (Grid 12) := box13283_14_gram26_run0Rows.map Grid.ofRows
private theorem box13283_14_gram26_run0_eq : (box13283_14_gram24_right.bind (run row13283Orientation.signs 26 0x832121808260865081302130321081a5608582658065869486542154605251425042403142808420849643a5426551a4a5648654)) = box13283_14_gram26_run0 := by decide +kernel

private theorem box13283_14_gram26_run : box13283_14_gram24_right.bind (run row13283Orientation.signs 26 0x832121808260865081302130321081a5608582658065869486542154605251425042403142808420849643a5426551a4a5648654) = box13283_14_gram26_run0 :=
  box13283_14_gram26_run0_eq

def box13283_14_gram26 : Tree 12 := .close 26 0x832121808260865081302130321081a5608582658065869486542154605251425042403142808420849643a5426551a4a5648654
private theorem box13283_14_gram26_checked : box13283_14_gram26.checkToFrom row13283Orientation.signs (fun _ => false) box13283_14_gram24_right = true :=
  Tree.checkToFrom_close_eq box13283_14_gram26_run (by decide +kernel)

def box13283_14_gram24 : Tree 12 := .split 0 0x0 4 5 (62631685911921) box13283_14_gram25 box13283_14_gram26
private theorem box13283_14_gram24_checked : box13283_14_gram24.checkToFrom row13283Orientation.signs (fun _ => false) box13283_14_gram23_left = true :=
  Tree.checkToFrom_split_eq box13283_14_gram24_run box13283_14_gram24_left_eq box13283_14_gram24_right_eq box13283_14_gram25_checked box13283_14_gram26_checked

private def box13283_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_14_gram23_right.bind (run row13283Orientation.signs 30 0x631060858694639461948654635493826052534250428432425182314031432121308120321091a681a52165615251422130321021545142426561a4))).map Grid.toRows)
private def box13283_14_gram27_run0 : Option (Grid 12) := box13283_14_gram27_run0Rows.map Grid.ofRows
private theorem box13283_14_gram27_run0_eq : (box13283_14_gram23_right.bind (run row13283Orientation.signs 30 0x631060858694639461948654635493826052534250428432425182314031432121308120321091a681a52165615251422130321021545142426561a4)) = box13283_14_gram27_run0 := by decide +kernel

private theorem box13283_14_gram27_run : box13283_14_gram23_right.bind (run row13283Orientation.signs 30 0x631060858694639461948654635493826052534250428432425182314031432121308120321091a681a52165615251422130321021545142426561a4) = box13283_14_gram27_run0 :=
  box13283_14_gram27_run0_eq

def box13283_14_gram27 : Tree 12 := .close 30 0x631060858694639461948654635493826052534250428432425182314031432121308120321091a681a52165615251422130321021545142426561a4
private theorem box13283_14_gram27_checked : box13283_14_gram27.checkToFrom row13283Orientation.signs (fun _ => false) box13283_14_gram23_right = true :=
  Tree.checkToFrom_close_eq box13283_14_gram27_run (by decide +kernel)

def box13283_14_gram23 : Tree 12 := .split 7 0x4031a89643a5428551a4a8548654 4 6 (-93654743833776) box13283_14_gram24 box13283_14_gram27
private theorem box13283_14_gram23_checked : box13283_14_gram23.checkToFrom row13283Orientation.signs (fun _ => false) box13283_14_gram17_right = true :=
  Tree.checkToFrom_split_eq box13283_14_gram23_run box13283_14_gram23_left_eq box13283_14_gram23_right_eq box13283_14_gram24_checked box13283_14_gram27_checked

def box13283_14_gram17 : Tree 12 := .split 1 0xa964 4 5 (51347244694184) box13283_14_gram18 box13283_14_gram23
private theorem box13283_14_gram17_checked : box13283_14_gram17.checkToFrom row13283Orientation.signs (fun _ => false) box13283_14_gram16_left = true :=
  Tree.checkToFrom_split_eq box13283_14_gram17_run box13283_14_gram17_left_eq box13283_14_gram17_right_eq box13283_14_gram18_checked box13283_14_gram23_checked

private def box13283_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_14_gram16_right.bind (run row13283Orientation.signs 3 0xa96464a9a964))).map Grid.toRows)
private def box13283_14_gram28_run0 : Option (Grid 12) := box13283_14_gram28_run0Rows.map Grid.ofRows
private theorem box13283_14_gram28_run0_eq : (box13283_14_gram16_right.bind (run row13283Orientation.signs 3 0xa96464a9a964)) = box13283_14_gram28_run0 := by decide +kernel

private theorem box13283_14_gram28_run : box13283_14_gram16_right.bind (run row13283Orientation.signs 3 0xa96464a9a964) = box13283_14_gram28_run0 :=
  box13283_14_gram28_run0_eq

def box13283_14_gram28 : Tree 12 := .close 3 0xa96464a9a964
private theorem box13283_14_gram28_checked : box13283_14_gram28.checkToFrom row13283Orientation.signs (fun _ => false) box13283_14_gram16_right = true :=
  Tree.checkToFrom_close_eq box13283_14_gram28_run (by decide +kernel)

def box13283_14_gram16 : Tree 12 := .split 0 0x0 4 6 (-72029283308754) box13283_14_gram17 box13283_14_gram28
private theorem box13283_14_gram16_checked : box13283_14_gram16.checkToFrom row13283Orientation.signs (fun _ => false) box13283_14_gram15_left = true :=
  Tree.checkToFrom_split_eq box13283_14_gram16_run box13283_14_gram16_left_eq box13283_14_gram16_right_eq box13283_14_gram17_checked box13283_14_gram28_checked

private def box13283_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_14_gram15_right.bind (run row13283Orientation.signs 4 0x403143a5428551a4))).map Grid.toRows)
private def box13283_14_gram29_run0 : Option (Grid 12) := box13283_14_gram29_run0Rows.map Grid.ofRows
private theorem box13283_14_gram29_run0_eq : (box13283_14_gram15_right.bind (run row13283Orientation.signs 4 0x403143a5428551a4)) = box13283_14_gram29_run0 := by decide +kernel

private theorem box13283_14_gram29_run : box13283_14_gram15_right.bind (run row13283Orientation.signs 4 0x403143a5428551a4) = box13283_14_gram29_run0 :=
  box13283_14_gram29_run0_eq

private def box13283_14_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_14_gram29_run0 0 0 4 6 (-72029283308754) false).map Grid.toRows)
private def box13283_14_gram29_left : Option (Grid 12) := box13283_14_gram29_leftRows.map Grid.ofRows
private theorem box13283_14_gram29_left_eq : splitChild? row13283Orientation.signs box13283_14_gram29_run0 0 0 4 6 (-72029283308754) false = box13283_14_gram29_left := by decide +kernel

private def box13283_14_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_14_gram29_run0 0 0 4 6 (-72029283308754) true).map Grid.toRows)
private def box13283_14_gram29_right : Option (Grid 12) := box13283_14_gram29_rightRows.map Grid.ofRows
private theorem box13283_14_gram29_right_eq : splitChild? row13283Orientation.signs box13283_14_gram29_run0 0 0 4 6 (-72029283308754) true = box13283_14_gram29_right := by decide +kernel

private def box13283_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_14_gram29_left.bind (run row13283Orientation.signs 3 0xa896a9648654))).map Grid.toRows)
private def box13283_14_gram30_run0 : Option (Grid 12) := box13283_14_gram30_run0Rows.map Grid.ofRows
private theorem box13283_14_gram30_run0_eq : (box13283_14_gram29_left.bind (run row13283Orientation.signs 3 0xa896a9648654)) = box13283_14_gram30_run0 := by decide +kernel

private theorem box13283_14_gram30_run : box13283_14_gram29_left.bind (run row13283Orientation.signs 3 0xa896a9648654) = box13283_14_gram30_run0 :=
  box13283_14_gram30_run0_eq

private def box13283_14_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_14_gram30_run0 0 0 4 5 (96485009565133) false).map Grid.toRows)
private def box13283_14_gram30_left : Option (Grid 12) := box13283_14_gram30_leftRows.map Grid.ofRows
private theorem box13283_14_gram30_left_eq : splitChild? row13283Orientation.signs box13283_14_gram30_run0 0 0 4 5 (96485009565133) false = box13283_14_gram30_left := by decide +kernel

private def box13283_14_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_14_gram30_run0 0 0 4 5 (96485009565133) true).map Grid.toRows)
private def box13283_14_gram30_right : Option (Grid 12) := box13283_14_gram30_rightRows.map Grid.ofRows
private theorem box13283_14_gram30_right_eq : splitChild? row13283Orientation.signs box13283_14_gram30_run0 0 0 4 5 (96485009565133) true = box13283_14_gram30_right := by decide +kernel

private def box13283_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_14_gram30_left.bind (run row13283Orientation.signs 1 0x84a5))).map Grid.toRows)
private def box13283_14_gram31_run0 : Option (Grid 12) := box13283_14_gram31_run0Rows.map Grid.ofRows
private theorem box13283_14_gram31_run0_eq : (box13283_14_gram30_left.bind (run row13283Orientation.signs 1 0x84a5)) = box13283_14_gram31_run0 := by decide +kernel

private theorem box13283_14_gram31_run : box13283_14_gram30_left.bind (run row13283Orientation.signs 1 0x84a5) = box13283_14_gram31_run0 :=
  box13283_14_gram31_run0_eq

private def box13283_14_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_14_gram31_run0 0 0 4 6 (-93654743833776) false).map Grid.toRows)
private def box13283_14_gram31_left : Option (Grid 12) := box13283_14_gram31_leftRows.map Grid.ofRows
private theorem box13283_14_gram31_left_eq : splitChild? row13283Orientation.signs box13283_14_gram31_run0 0 0 4 6 (-93654743833776) false = box13283_14_gram31_left := by decide +kernel

private def box13283_14_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_14_gram31_run0 0 0 4 6 (-93654743833776) true).map Grid.toRows)
private def box13283_14_gram31_right : Option (Grid 12) := box13283_14_gram31_rightRows.map Grid.ofRows
private theorem box13283_14_gram31_right_eq : splitChild? row13283Orientation.signs box13283_14_gram31_run0 0 0 4 6 (-93654743833776) true = box13283_14_gram31_right := by decide +kernel

private def box13283_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_14_gram31_left.bind (run row13283Orientation.signs 1 0x8654))).map Grid.toRows)
private def box13283_14_gram32_run0 : Option (Grid 12) := box13283_14_gram32_run0Rows.map Grid.ofRows
private theorem box13283_14_gram32_run0_eq : (box13283_14_gram31_left.bind (run row13283Orientation.signs 1 0x8654)) = box13283_14_gram32_run0 := by decide +kernel

private theorem box13283_14_gram32_run : box13283_14_gram31_left.bind (run row13283Orientation.signs 1 0x8654) = box13283_14_gram32_run0 :=
  box13283_14_gram32_run0_eq

private def box13283_14_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_14_gram32_run0 0 0 4 5 (85200568347396) false).map Grid.toRows)
private def box13283_14_gram32_left : Option (Grid 12) := box13283_14_gram32_leftRows.map Grid.ofRows
private theorem box13283_14_gram32_left_eq : splitChild? row13283Orientation.signs box13283_14_gram32_run0 0 0 4 5 (85200568347396) false = box13283_14_gram32_left := by decide +kernel

private def box13283_14_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_14_gram32_run0 0 0 4 5 (85200568347396) true).map Grid.toRows)
private def box13283_14_gram32_right : Option (Grid 12) := box13283_14_gram32_rightRows.map Grid.ofRows
private theorem box13283_14_gram32_right_eq : splitChild? row13283Orientation.signs box13283_14_gram32_run0 0 0 4 5 (85200568347396) true = box13283_14_gram32_right := by decide +kernel

private theorem box13283_14_gram33_run : box13283_14_gram32_left.bind (run row13283Orientation.signs 0 0x0) = box13283_14_gram32_left :=
  run_from_zero row13283Orientation.signs 0 box13283_14_gram32_left

private def box13283_14_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_14_gram32_left 0 0 4 6 (-104467474096287) false).map Grid.toRows)
private def box13283_14_gram33_left : Option (Grid 12) := box13283_14_gram33_leftRows.map Grid.ofRows
private theorem box13283_14_gram33_left_eq : splitChild? row13283Orientation.signs box13283_14_gram32_left 0 0 4 6 (-104467474096287) false = box13283_14_gram33_left := by decide +kernel

private def box13283_14_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_14_gram32_left 0 0 4 6 (-104467474096287) true).map Grid.toRows)
private def box13283_14_gram33_right : Option (Grid 12) := box13283_14_gram33_rightRows.map Grid.ofRows
private theorem box13283_14_gram33_right_eq : splitChild? row13283Orientation.signs box13283_14_gram32_left 0 0 4 6 (-104467474096287) true = box13283_14_gram33_right := by decide +kernel

private def box13283_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_14_gram33_left.bind (run row13283Orientation.signs 10 0x3210219432849184849281424280849642658654))).map Grid.toRows)
private def box13283_14_gram34_run0 : Option (Grid 12) := box13283_14_gram34_run0Rows.map Grid.ofRows
private theorem box13283_14_gram34_run0_eq : (box13283_14_gram33_left.bind (run row13283Orientation.signs 10 0x3210219432849184849281424280849642658654)) = box13283_14_gram34_run0 := by decide +kernel

private theorem box13283_14_gram34_run : box13283_14_gram33_left.bind (run row13283Orientation.signs 10 0x3210219432849184849281424280849642658654) = box13283_14_gram34_run0 :=
  box13283_14_gram34_run0_eq

def box13283_14_gram34 : Tree 12 := .close 10 0x3210219432849184849281424280849642658654
private theorem box13283_14_gram34_checked : box13283_14_gram34.checkToFrom row13283Orientation.signs (fun _ => false) box13283_14_gram33_left = true :=
  Tree.checkToFrom_close_eq box13283_14_gram34_run (by decide +kernel)

private def box13283_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_14_gram33_right.bind (run row13283Orientation.signs 12 0x908490648064605440829062605250424280842084964265))).map Grid.toRows)
private def box13283_14_gram35_run0 : Option (Grid 12) := box13283_14_gram35_run0Rows.map Grid.ofRows
private theorem box13283_14_gram35_run0_eq : (box13283_14_gram33_right.bind (run row13283Orientation.signs 12 0x908490648064605440829062605250424280842084964265)) = box13283_14_gram35_run0 := by decide +kernel

private theorem box13283_14_gram35_run : box13283_14_gram33_right.bind (run row13283Orientation.signs 12 0x908490648064605440829062605250424280842084964265) = box13283_14_gram35_run0 :=
  box13283_14_gram35_run0_eq

def box13283_14_gram35 : Tree 12 := .close 12 0x908490648064605440829062605250424280842084964265
private theorem box13283_14_gram35_checked : box13283_14_gram35.checkToFrom row13283Orientation.signs (fun _ => false) box13283_14_gram33_right = true :=
  Tree.checkToFrom_close_eq box13283_14_gram35_run (by decide +kernel)

def box13283_14_gram33 : Tree 12 := .split 0 0x0 4 6 (-104467474096287) box13283_14_gram34 box13283_14_gram35
private theorem box13283_14_gram33_checked : box13283_14_gram33.checkToFrom row13283Orientation.signs (fun _ => false) box13283_14_gram32_left = true :=
  Tree.checkToFrom_split_eq box13283_14_gram33_run box13283_14_gram33_left_eq box13283_14_gram33_right_eq box13283_14_gram34_checked box13283_14_gram35_checked

private def box13283_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_14_gram32_right.bind (run row13283Orientation.signs 9 0x8420421021544082514242858465426551a4))).map Grid.toRows)
private def box13283_14_gram36_run0 : Option (Grid 12) := box13283_14_gram36_run0Rows.map Grid.ofRows
private theorem box13283_14_gram36_run0_eq : (box13283_14_gram32_right.bind (run row13283Orientation.signs 9 0x8420421021544082514242858465426551a4)) = box13283_14_gram36_run0 := by decide +kernel

private theorem box13283_14_gram36_run : box13283_14_gram32_right.bind (run row13283Orientation.signs 9 0x8420421021544082514242858465426551a4) = box13283_14_gram36_run0 :=
  box13283_14_gram36_run0_eq

def box13283_14_gram36 : Tree 12 := .close 9 0x8420421021544082514242858465426551a4
private theorem box13283_14_gram36_checked : box13283_14_gram36.checkToFrom row13283Orientation.signs (fun _ => false) box13283_14_gram32_right = true :=
  Tree.checkToFrom_close_eq box13283_14_gram36_run (by decide +kernel)

def box13283_14_gram32 : Tree 12 := .split 1 0x8654 4 5 (85200568347396) box13283_14_gram33 box13283_14_gram36
private theorem box13283_14_gram32_checked : box13283_14_gram32.checkToFrom row13283Orientation.signs (fun _ => false) box13283_14_gram31_left = true :=
  Tree.checkToFrom_split_eq box13283_14_gram32_run box13283_14_gram32_left_eq box13283_14_gram32_right_eq box13283_14_gram33_checked box13283_14_gram36_checked

private def box13283_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_14_gram31_right.bind (run row13283Orientation.signs 27 0x4086608584658694865440826052504284324251403143214280213032102165514240314321213032102154615251424280426561a4))).map Grid.toRows)
private def box13283_14_gram37_run0 : Option (Grid 12) := box13283_14_gram37_run0Rows.map Grid.ofRows
private theorem box13283_14_gram37_run0_eq : (box13283_14_gram31_right.bind (run row13283Orientation.signs 27 0x4086608584658694865440826052504284324251403143214280213032102165514240314321213032102154615251424280426561a4)) = box13283_14_gram37_run0 := by decide +kernel

private theorem box13283_14_gram37_run : box13283_14_gram31_right.bind (run row13283Orientation.signs 27 0x4086608584658694865440826052504284324251403143214280213032102165514240314321213032102154615251424280426561a4) = box13283_14_gram37_run0 :=
  box13283_14_gram37_run0_eq

def box13283_14_gram37 : Tree 12 := .close 27 0x4086608584658694865440826052504284324251403143214280213032102165514240314321213032102154615251424280426561a4
private theorem box13283_14_gram37_checked : box13283_14_gram37.checkToFrom row13283Orientation.signs (fun _ => false) box13283_14_gram31_right = true :=
  Tree.checkToFrom_close_eq box13283_14_gram37_run (by decide +kernel)

def box13283_14_gram31 : Tree 12 := .split 1 0x84a5 4 6 (-93654743833776) box13283_14_gram32 box13283_14_gram37
private theorem box13283_14_gram31_checked : box13283_14_gram31.checkToFrom row13283Orientation.signs (fun _ => false) box13283_14_gram30_left = true :=
  Tree.checkToFrom_split_eq box13283_14_gram31_run box13283_14_gram31_left_eq box13283_14_gram31_right_eq box13283_14_gram32_checked box13283_14_gram37_checked

private def box13283_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_14_gram30_right.bind (run row13283Orientation.signs 18 0x3210328421548432432142802130321084a5215451424031a89643a54285426551a48654))).map Grid.toRows)
private def box13283_14_gram38_run0 : Option (Grid 12) := box13283_14_gram38_run0Rows.map Grid.ofRows
private theorem box13283_14_gram38_run0_eq : (box13283_14_gram30_right.bind (run row13283Orientation.signs 18 0x3210328421548432432142802130321084a5215451424031a89643a54285426551a48654)) = box13283_14_gram38_run0 := by decide +kernel

private theorem box13283_14_gram38_run : box13283_14_gram30_right.bind (run row13283Orientation.signs 18 0x3210328421548432432142802130321084a5215451424031a89643a54285426551a48654) = box13283_14_gram38_run0 :=
  box13283_14_gram38_run0_eq

def box13283_14_gram38 : Tree 12 := .close 18 0x3210328421548432432142802130321084a5215451424031a89643a54285426551a48654
private theorem box13283_14_gram38_checked : box13283_14_gram38.checkToFrom row13283Orientation.signs (fun _ => false) box13283_14_gram30_right = true :=
  Tree.checkToFrom_close_eq box13283_14_gram38_run (by decide +kernel)

def box13283_14_gram30 : Tree 12 := .split 3 0xa896a9648654 4 5 (96485009565133) box13283_14_gram31 box13283_14_gram38
private theorem box13283_14_gram30_checked : box13283_14_gram30.checkToFrom row13283Orientation.signs (fun _ => false) box13283_14_gram29_left = true :=
  Tree.checkToFrom_split_eq box13283_14_gram30_run box13283_14_gram30_left_eq box13283_14_gram30_right_eq box13283_14_gram31_checked box13283_14_gram38_checked

private def box13283_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_14_gram29_right.bind (run row13283Orientation.signs 3 0xa96464a9a964))).map Grid.toRows)
private def box13283_14_gram39_run0 : Option (Grid 12) := box13283_14_gram39_run0Rows.map Grid.ofRows
private theorem box13283_14_gram39_run0_eq : (box13283_14_gram29_right.bind (run row13283Orientation.signs 3 0xa96464a9a964)) = box13283_14_gram39_run0 := by decide +kernel

private theorem box13283_14_gram39_run : box13283_14_gram29_right.bind (run row13283Orientation.signs 3 0xa96464a9a964) = box13283_14_gram39_run0 :=
  box13283_14_gram39_run0_eq

def box13283_14_gram39 : Tree 12 := .close 3 0xa96464a9a964
private theorem box13283_14_gram39_checked : box13283_14_gram39.checkToFrom row13283Orientation.signs (fun _ => false) box13283_14_gram29_right = true :=
  Tree.checkToFrom_close_eq box13283_14_gram39_run (by decide +kernel)

def box13283_14_gram29 : Tree 12 := .split 4 0x403143a5428551a4 4 6 (-72029283308754) box13283_14_gram30 box13283_14_gram39
private theorem box13283_14_gram29_checked : box13283_14_gram29.checkToFrom row13283Orientation.signs (fun _ => false) box13283_14_gram15_right = true :=
  Tree.checkToFrom_split_eq box13283_14_gram29_run box13283_14_gram29_left_eq box13283_14_gram29_right_eq box13283_14_gram30_checked box13283_14_gram39_checked

def box13283_14_gram15 : Tree 12 := .split 0 0x0 4 5 (73916127129659) box13283_14_gram16 box13283_14_gram29
private theorem box13283_14_gram15_checked : box13283_14_gram15.checkToFrom row13283Orientation.signs (fun _ => false) box13283_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box13283_14_gram15_run box13283_14_gram15_left_eq box13283_14_gram15_right_eq box13283_14_gram16_checked box13283_14_gram29_checked

def box13283_14_gram1 : Tree 12 := .split 0 0x0 4 6 (-115280204358798) box13283_14_gram2 box13283_14_gram15
private theorem box13283_14_gram1_checked : box13283_14_gram1.checkToFrom row13283Orientation.signs (fun _ => false) box13283_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box13283_14_gram1_run box13283_14_gram1_left_eq box13283_14_gram1_right_eq box13283_14_gram2_checked box13283_14_gram15_checked

private def box13283_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_14_gram0_right.bind (run row13283Orientation.signs 12 0x31202154514254a842a8a298a896428551a4a954a8548654))).map Grid.toRows)
private def box13283_14_gram40_run0 : Option (Grid 12) := box13283_14_gram40_run0Rows.map Grid.ofRows
private theorem box13283_14_gram40_run0_eq : (box13283_14_gram0_right.bind (run row13283Orientation.signs 12 0x31202154514254a842a8a298a896428551a4a954a8548654)) = box13283_14_gram40_run0 := by decide +kernel

private theorem box13283_14_gram40_run : box13283_14_gram0_right.bind (run row13283Orientation.signs 12 0x31202154514254a842a8a298a896428551a4a954a8548654) = box13283_14_gram40_run0 :=
  box13283_14_gram40_run0_eq

def box13283_14_gram40 : Tree 12 := .close 12 0x31202154514254a842a8a298a896428551a4a954a8548654
private theorem box13283_14_gram40_checked : box13283_14_gram40.checkToFrom row13283Orientation.signs (fun _ => false) box13283_14_gram0_right = true :=
  Tree.checkToFrom_close_eq box13283_14_gram40_run (by decide +kernel)

def box13283_14_gram0 : Tree 12 := .split 9 0x213032102130321021303210213064b94285 4 5 (119053892000608) box13283_14_gram1 box13283_14_gram40
private theorem box13283_14_gram0_checked : box13283_14_gram0.checkToFrom row13283Orientation.signs (fun _ => false) box13283_14_start = true :=
  Tree.checkToFrom_split_eq box13283_14_gram0_run box13283_14_gram0_left_eq box13283_14_gram0_right_eq box13283_14_gram1_checked box13283_14_gram40_checked

def box13283_14 : CoherenceTree 12 := .box box13283_14_gram0

theorem box13283_14_checked : box13283_14.withAngles row13283Pattern row13283Orientation.signs row13283Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13283Pattern) (s := row13283Orientation.signs) (cuts := row13283Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box13283_14_gram0)
    box13283_14_start_eq box13283_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
