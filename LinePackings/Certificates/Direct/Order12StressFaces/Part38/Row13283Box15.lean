module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part38.Row13283Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part38.Row13283Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13283 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13283_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13283Pattern row13283Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box13283_15_start : Option (Grid 12) := box13283_15_startRows.map Grid.ofRows
private theorem box13283_15_start_eq : (some (angleStart row13283Pattern row13283Cuts (209329421742506, 209698857649439))) = box13283_15_start := by decide +kernel

private def box13283_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_15_start.bind (run row13283Orientation.signs 10 0x2130321021303210213032102130321042859582))).map Grid.toRows)
private def box13283_15_gram0_run0 : Option (Grid 12) := box13283_15_gram0_run0Rows.map Grid.ofRows
private theorem box13283_15_gram0_run0_eq : (box13283_15_start.bind (run row13283Orientation.signs 10 0x2130321021303210213032102130321042859582)) = box13283_15_gram0_run0 := by decide +kernel

private theorem box13283_15_gram0_run : box13283_15_start.bind (run row13283Orientation.signs 10 0x2130321021303210213032102130321042859582) = box13283_15_gram0_run0 :=
  box13283_15_gram0_run0_eq

private def box13283_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_15_gram0_run0 0 0 4 5 (119787614801520) false).map Grid.toRows)
private def box13283_15_gram0_left : Option (Grid 12) := box13283_15_gram0_leftRows.map Grid.ofRows
private theorem box13283_15_gram0_left_eq : splitChild? row13283Orientation.signs box13283_15_gram0_run0 0 0 4 5 (119787614801520) false = box13283_15_gram0_left := by decide +kernel

private def box13283_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_15_gram0_run0 0 0 4 5 (119787614801520) true).map Grid.toRows)
private def box13283_15_gram0_right : Option (Grid 12) := box13283_15_gram0_rightRows.map Grid.ofRows
private theorem box13283_15_gram0_right_eq : splitChild? row13283Orientation.signs box13283_15_gram0_run0 0 0 4 5 (119787614801520) true = box13283_15_gram0_right := by decide +kernel

private theorem box13283_15_gram1_run : box13283_15_gram0_left.bind (run row13283Orientation.signs 0 0x0) = box13283_15_gram0_left :=
  run_from_zero row13283Orientation.signs 0 box13283_15_gram0_left

private def box13283_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_15_gram0_left 0 0 4 6 (-115344141586572) false).map Grid.toRows)
private def box13283_15_gram1_left : Option (Grid 12) := box13283_15_gram1_leftRows.map Grid.ofRows
private theorem box13283_15_gram1_left_eq : splitChild? row13283Orientation.signs box13283_15_gram0_left 0 0 4 6 (-115344141586572) false = box13283_15_gram1_left := by decide +kernel

private def box13283_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_15_gram0_left 0 0 4 6 (-115344141586572) true).map Grid.toRows)
private def box13283_15_gram1_right : Option (Grid 12) := box13283_15_gram1_rightRows.map Grid.ofRows
private theorem box13283_15_gram1_right_eq : splitChild? row13283Orientation.signs box13283_15_gram0_left 0 0 4 6 (-115344141586572) true = box13283_15_gram1_right := by decide +kernel

private def box13283_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_15_gram1_left.bind (run row13283Orientation.signs 4 0x4031437174b68654))).map Grid.toRows)
private def box13283_15_gram2_run0 : Option (Grid 12) := box13283_15_gram2_run0Rows.map Grid.ofRows
private theorem box13283_15_gram2_run0_eq : (box13283_15_gram1_left.bind (run row13283Orientation.signs 4 0x4031437174b68654)) = box13283_15_gram2_run0 := by decide +kernel

private theorem box13283_15_gram2_run : box13283_15_gram1_left.bind (run row13283Orientation.signs 4 0x4031437174b68654) = box13283_15_gram2_run0 :=
  box13283_15_gram2_run0_eq

private def box13283_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_15_gram2_run0 0 0 4 5 (74831993377561) false).map Grid.toRows)
private def box13283_15_gram2_left : Option (Grid 12) := box13283_15_gram2_leftRows.map Grid.ofRows
private theorem box13283_15_gram2_left_eq : splitChild? row13283Orientation.signs box13283_15_gram2_run0 0 0 4 5 (74831993377561) false = box13283_15_gram2_left := by decide +kernel

private def box13283_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_15_gram2_run0 0 0 4 5 (74831993377561) true).map Grid.toRows)
private def box13283_15_gram2_right : Option (Grid 12) := box13283_15_gram2_rightRows.map Grid.ofRows
private theorem box13283_15_gram2_right_eq : splitChild? row13283Orientation.signs box13283_15_gram2_run0 0 0 4 5 (74831993377561) true = box13283_15_gram2_right := by decide +kernel

private def box13283_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_15_gram2_left.bind (run row13283Orientation.signs 1 0xa954))).map Grid.toRows)
private def box13283_15_gram3_run0 : Option (Grid 12) := box13283_15_gram3_run0Rows.map Grid.ofRows
private theorem box13283_15_gram3_run0_eq : (box13283_15_gram2_left.bind (run row13283Orientation.signs 1 0xa954)) = box13283_15_gram3_run0 := by decide +kernel

private theorem box13283_15_gram3_run : box13283_15_gram2_left.bind (run row13283Orientation.signs 1 0xa954) = box13283_15_gram3_run0 :=
  box13283_15_gram3_run0_eq

private def box13283_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_15_gram3_run0 0 0 4 6 (-158078026403057) false).map Grid.toRows)
private def box13283_15_gram3_left : Option (Grid 12) := box13283_15_gram3_leftRows.map Grid.ofRows
private theorem box13283_15_gram3_left_eq : splitChild? row13283Orientation.signs box13283_15_gram3_run0 0 0 4 6 (-158078026403057) false = box13283_15_gram3_left := by decide +kernel

private def box13283_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_15_gram3_run0 0 0 4 6 (-158078026403057) true).map Grid.toRows)
private def box13283_15_gram3_right : Option (Grid 12) := box13283_15_gram3_rightRows.map Grid.ofRows
private theorem box13283_15_gram3_right_eq : splitChild? row13283Orientation.signs box13283_15_gram3_run0 0 0 4 6 (-158078026403057) true = box13283_15_gram3_right := by decide +kernel

private def box13283_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_15_gram3_left.bind (run row13283Orientation.signs 19 0x924142802130321042858265869421943284917484924371403143b774b6426597a4a9648654))).map Grid.toRows)
private def box13283_15_gram4_run0 : Option (Grid 12) := box13283_15_gram4_run0Rows.map Grid.ofRows
private theorem box13283_15_gram4_run0_eq : (box13283_15_gram3_left.bind (run row13283Orientation.signs 19 0x924142802130321042858265869421943284917484924371403143b774b6426597a4a9648654)) = box13283_15_gram4_run0 := by decide +kernel

private theorem box13283_15_gram4_run : box13283_15_gram3_left.bind (run row13283Orientation.signs 19 0x924142802130321042858265869421943284917484924371403143b774b6426597a4a9648654) = box13283_15_gram4_run0 :=
  box13283_15_gram4_run0_eq

def box13283_15_gram4 : Tree 12 := .close 19 0x924142802130321042858265869421943284917484924371403143b774b6426597a4a9648654
private theorem box13283_15_gram4_checked : box13283_15_gram4.checkToFrom row13283Orientation.signs (fun _ => false) box13283_15_gram3_left = true :=
  Tree.checkToFrom_close_eq box13283_15_gram4_run (by decide +kernel)

private theorem box13283_15_gram5_run : box13283_15_gram3_right.bind (run row13283Orientation.signs 0 0x0) = box13283_15_gram3_right :=
  run_from_zero row13283Orientation.signs 0 box13283_15_gram3_right

private def box13283_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_15_gram3_right 0 0 4 5 (52354182665581) false).map Grid.toRows)
private def box13283_15_gram5_left : Option (Grid 12) := box13283_15_gram5_leftRows.map Grid.ofRows
private theorem box13283_15_gram5_left_eq : splitChild? row13283Orientation.signs box13283_15_gram3_right 0 0 4 5 (52354182665581) false = box13283_15_gram5_left := by decide +kernel

private def box13283_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_15_gram3_right 0 0 4 5 (52354182665581) true).map Grid.toRows)
private def box13283_15_gram5_right : Option (Grid 12) := box13283_15_gram5_rightRows.map Grid.ofRows
private theorem box13283_15_gram5_right_eq : splitChild? row13283Orientation.signs box13283_15_gram3_right 0 0 4 5 (52354182665581) true = box13283_15_gram5_right := by decide +kernel

private theorem box13283_15_gram6_run : box13283_15_gram5_left.bind (run row13283Orientation.signs 0 0x0) = box13283_15_gram5_left :=
  run_from_zero row13283Orientation.signs 0 box13283_15_gram5_left

private def box13283_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_15_gram5_left 0 0 4 6 (-136711083994815) false).map Grid.toRows)
private def box13283_15_gram6_left : Option (Grid 12) := box13283_15_gram6_leftRows.map Grid.ofRows
private theorem box13283_15_gram6_left_eq : splitChild? row13283Orientation.signs box13283_15_gram5_left 0 0 4 6 (-136711083994815) false = box13283_15_gram6_left := by decide +kernel

private def box13283_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_15_gram5_left 0 0 4 6 (-136711083994815) true).map Grid.toRows)
private def box13283_15_gram6_right : Option (Grid 12) := box13283_15_gram6_rightRows.map Grid.ofRows
private theorem box13283_15_gram6_right_eq : splitChild? row13283Orientation.signs box13283_15_gram5_left 0 0 4 6 (-136711083994815) true = box13283_15_gram6_right := by decide +kernel

private def box13283_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_15_gram6_left.bind (run row13283Orientation.signs 22 0x3120329821a6a29493424280321021a6a29561b461944082437191bab1a774b6ba968496426595a4a9648654))).map Grid.toRows)
private def box13283_15_gram7_run0 : Option (Grid 12) := box13283_15_gram7_run0Rows.map Grid.ofRows
private theorem box13283_15_gram7_run0_eq : (box13283_15_gram6_left.bind (run row13283Orientation.signs 22 0x3120329821a6a29493424280321021a6a29561b461944082437191bab1a774b6ba968496426595a4a9648654)) = box13283_15_gram7_run0 := by decide +kernel

private theorem box13283_15_gram7_run : box13283_15_gram6_left.bind (run row13283Orientation.signs 22 0x3120329821a6a29493424280321021a6a29561b461944082437191bab1a774b6ba968496426595a4a9648654) = box13283_15_gram7_run0 :=
  box13283_15_gram7_run0_eq

def box13283_15_gram7 : Tree 12 := .close 22 0x3120329821a6a29493424280321021a6a29561b461944082437191bab1a774b6ba968496426595a4a9648654
private theorem box13283_15_gram7_checked : box13283_15_gram7.checkToFrom row13283Orientation.signs (fun _ => false) box13283_15_gram6_left = true :=
  Tree.checkToFrom_close_eq box13283_15_gram7_run (by decide +kernel)

private def box13283_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_15_gram6_right.bind (run row13283Orientation.signs 2 0x8496a964))).map Grid.toRows)
private def box13283_15_gram8_run0 : Option (Grid 12) := box13283_15_gram8_run0Rows.map Grid.ofRows
private theorem box13283_15_gram8_run0_eq : (box13283_15_gram6_right.bind (run row13283Orientation.signs 2 0x8496a964)) = box13283_15_gram8_run0 := by decide +kernel

private theorem box13283_15_gram8_run : box13283_15_gram6_right.bind (run row13283Orientation.signs 2 0x8496a964) = box13283_15_gram8_run0 :=
  box13283_15_gram8_run0_eq

private def box13283_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_15_gram8_run0 0 0 4 5 (41115277309591) false).map Grid.toRows)
private def box13283_15_gram8_left : Option (Grid 12) := box13283_15_gram8_leftRows.map Grid.ofRows
private theorem box13283_15_gram8_left_eq : splitChild? row13283Orientation.signs box13283_15_gram8_run0 0 0 4 5 (41115277309591) false = box13283_15_gram8_left := by decide +kernel

private def box13283_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_15_gram8_run0 0 0 4 5 (41115277309591) true).map Grid.toRows)
private def box13283_15_gram8_right : Option (Grid 12) := box13283_15_gram8_rightRows.map Grid.ofRows
private theorem box13283_15_gram8_right_eq : splitChild? row13283Orientation.signs box13283_15_gram8_run0 0 0 4 5 (41115277309591) true = box13283_15_gram8_right := by decide +kernel

private def box13283_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_15_gram8_left.bind (run row13283Orientation.signs 13 0x6085806586945084865484926052504240314321324084204265))).map Grid.toRows)
private def box13283_15_gram9_run0 : Option (Grid 12) := box13283_15_gram9_run0Rows.map Grid.ofRows
private theorem box13283_15_gram9_run0_eq : (box13283_15_gram8_left.bind (run row13283Orientation.signs 13 0x6085806586945084865484926052504240314321324084204265)) = box13283_15_gram9_run0 := by decide +kernel

private theorem box13283_15_gram9_run : box13283_15_gram8_left.bind (run row13283Orientation.signs 13 0x6085806586945084865484926052504240314321324084204265) = box13283_15_gram9_run0 :=
  box13283_15_gram9_run0_eq

def box13283_15_gram9 : Tree 12 := .close 13 0x6085806586945084865484926052504240314321324084204265
private theorem box13283_15_gram9_checked : box13283_15_gram9.checkToFrom row13283Orientation.signs (fun _ => false) box13283_15_gram8_left = true :=
  Tree.checkToFrom_close_eq box13283_15_gram9_run (by decide +kernel)

private def box13283_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_15_gram8_right.bind (run row13283Orientation.signs 14 0x84204210215440825164849251424265619491bab1a74285ba54ba71))).map Grid.toRows)
private def box13283_15_gram10_run0 : Option (Grid 12) := box13283_15_gram10_run0Rows.map Grid.ofRows
private theorem box13283_15_gram10_run0_eq : (box13283_15_gram8_right.bind (run row13283Orientation.signs 14 0x84204210215440825164849251424265619491bab1a74285ba54ba71)) = box13283_15_gram10_run0 := by decide +kernel

private theorem box13283_15_gram10_run : box13283_15_gram8_right.bind (run row13283Orientation.signs 14 0x84204210215440825164849251424265619491bab1a74285ba54ba71) = box13283_15_gram10_run0 :=
  box13283_15_gram10_run0_eq

def box13283_15_gram10 : Tree 12 := .close 14 0x84204210215440825164849251424265619491bab1a74285ba54ba71
private theorem box13283_15_gram10_checked : box13283_15_gram10.checkToFrom row13283Orientation.signs (fun _ => false) box13283_15_gram8_right = true :=
  Tree.checkToFrom_close_eq box13283_15_gram10_run (by decide +kernel)

def box13283_15_gram8 : Tree 12 := .split 2 0x8496a964 4 5 (41115277309591) box13283_15_gram9 box13283_15_gram10
private theorem box13283_15_gram8_checked : box13283_15_gram8.checkToFrom row13283Orientation.signs (fun _ => false) box13283_15_gram6_right = true :=
  Tree.checkToFrom_split_eq box13283_15_gram8_run box13283_15_gram8_left_eq box13283_15_gram8_right_eq box13283_15_gram9_checked box13283_15_gram10_checked

def box13283_15_gram6 : Tree 12 := .split 0 0x0 4 6 (-136711083994815) box13283_15_gram7 box13283_15_gram8
private theorem box13283_15_gram6_checked : box13283_15_gram6.checkToFrom row13283Orientation.signs (fun _ => false) box13283_15_gram5_left = true :=
  Tree.checkToFrom_split_eq box13283_15_gram6_run box13283_15_gram6_left_eq box13283_15_gram6_right_eq box13283_15_gram7_checked box13283_15_gram8_checked

private def box13283_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_15_gram5_right.bind (run row13283Orientation.signs 4 0x4285426551a48654))).map Grid.toRows)
private def box13283_15_gram11_run0 : Option (Grid 12) := box13283_15_gram11_run0Rows.map Grid.ofRows
private theorem box13283_15_gram11_run0_eq : (box13283_15_gram5_right.bind (run row13283Orientation.signs 4 0x4285426551a48654)) = box13283_15_gram11_run0 := by decide +kernel

private theorem box13283_15_gram11_run : box13283_15_gram5_right.bind (run row13283Orientation.signs 4 0x4285426551a48654) = box13283_15_gram11_run0 :=
  box13283_15_gram11_run0_eq

private def box13283_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_15_gram11_run0 0 0 4 6 (-136711083994815) false).map Grid.toRows)
private def box13283_15_gram11_left : Option (Grid 12) := box13283_15_gram11_leftRows.map Grid.ofRows
private theorem box13283_15_gram11_left_eq : splitChild? row13283Orientation.signs box13283_15_gram11_run0 0 0 4 6 (-136711083994815) false = box13283_15_gram11_left := by decide +kernel

private def box13283_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_15_gram11_run0 0 0 4 6 (-136711083994815) true).map Grid.toRows)
private def box13283_15_gram11_right : Option (Grid 12) := box13283_15_gram11_rightRows.map Grid.ofRows
private theorem box13283_15_gram11_right_eq : splitChild? row13283Orientation.signs box13283_15_gram11_run0 0 0 4 6 (-136711083994815) true = box13283_15_gram11_right := by decide +kernel

private def box13283_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_15_gram11_left.bind (run row13283Orientation.signs 15 0x421021a6a29561b495a461944082428091bab1a7ba9684964265a9648654))).map Grid.toRows)
private def box13283_15_gram12_run0 : Option (Grid 12) := box13283_15_gram12_run0Rows.map Grid.ofRows
private theorem box13283_15_gram12_run0_eq : (box13283_15_gram11_left.bind (run row13283Orientation.signs 15 0x421021a6a29561b495a461944082428091bab1a7ba9684964265a9648654)) = box13283_15_gram12_run0 := by decide +kernel

private theorem box13283_15_gram12_run : box13283_15_gram11_left.bind (run row13283Orientation.signs 15 0x421021a6a29561b495a461944082428091bab1a7ba9684964265a9648654) = box13283_15_gram12_run0 :=
  box13283_15_gram12_run0_eq

def box13283_15_gram12 : Tree 12 := .close 15 0x421021a6a29561b495a461944082428091bab1a7ba9684964265a9648654
private theorem box13283_15_gram12_checked : box13283_15_gram12.checkToFrom row13283Orientation.signs (fun _ => false) box13283_15_gram11_left = true :=
  Tree.checkToFrom_close_eq box13283_15_gram12_run (by decide +kernel)

private def box13283_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_15_gram11_right.bind (run row13283Orientation.signs 16 0x91529542914251424280213092a6a2943284849240314280431040828496a964))).map Grid.toRows)
private def box13283_15_gram13_run0 : Option (Grid 12) := box13283_15_gram13_run0Rows.map Grid.ofRows
private theorem box13283_15_gram13_run0_eq : (box13283_15_gram11_right.bind (run row13283Orientation.signs 16 0x91529542914251424280213092a6a2943284849240314280431040828496a964)) = box13283_15_gram13_run0 := by decide +kernel

private theorem box13283_15_gram13_run : box13283_15_gram11_right.bind (run row13283Orientation.signs 16 0x91529542914251424280213092a6a2943284849240314280431040828496a964) = box13283_15_gram13_run0 :=
  box13283_15_gram13_run0_eq

def box13283_15_gram13 : Tree 12 := .close 16 0x91529542914251424280213092a6a2943284849240314280431040828496a964
private theorem box13283_15_gram13_checked : box13283_15_gram13.checkToFrom row13283Orientation.signs (fun _ => false) box13283_15_gram11_right = true :=
  Tree.checkToFrom_close_eq box13283_15_gram13_run (by decide +kernel)

def box13283_15_gram11 : Tree 12 := .split 4 0x4285426551a48654 4 6 (-136711083994815) box13283_15_gram12 box13283_15_gram13
private theorem box13283_15_gram11_checked : box13283_15_gram11.checkToFrom row13283Orientation.signs (fun _ => false) box13283_15_gram5_right = true :=
  Tree.checkToFrom_split_eq box13283_15_gram11_run box13283_15_gram11_left_eq box13283_15_gram11_right_eq box13283_15_gram12_checked box13283_15_gram13_checked

def box13283_15_gram5 : Tree 12 := .split 0 0x0 4 5 (52354182665581) box13283_15_gram6 box13283_15_gram11
private theorem box13283_15_gram5_checked : box13283_15_gram5.checkToFrom row13283Orientation.signs (fun _ => false) box13283_15_gram3_right = true :=
  Tree.checkToFrom_split_eq box13283_15_gram5_run box13283_15_gram5_left_eq box13283_15_gram5_right_eq box13283_15_gram6_checked box13283_15_gram11_checked

def box13283_15_gram3 : Tree 12 := .split 1 0xa954 4 6 (-158078026403057) box13283_15_gram4 box13283_15_gram5
private theorem box13283_15_gram3_checked : box13283_15_gram3.checkToFrom row13283Orientation.signs (fun _ => false) box13283_15_gram2_left = true :=
  Tree.checkToFrom_split_eq box13283_15_gram3_run box13283_15_gram3_left_eq box13283_15_gram3_right_eq box13283_15_gram4_checked box13283_15_gram5_checked

private def box13283_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_15_gram2_right.bind (run row13283Orientation.signs 19 0x108381438492804240314280814084204310849240824031849664a543a54285826542658654))).map Grid.toRows)
private def box13283_15_gram14_run0 : Option (Grid 12) := box13283_15_gram14_run0Rows.map Grid.ofRows
private theorem box13283_15_gram14_run0_eq : (box13283_15_gram2_right.bind (run row13283Orientation.signs 19 0x108381438492804240314280814084204310849240824031849664a543a54285826542658654)) = box13283_15_gram14_run0 := by decide +kernel

private theorem box13283_15_gram14_run : box13283_15_gram2_right.bind (run row13283Orientation.signs 19 0x108381438492804240314280814084204310849240824031849664a543a54285826542658654) = box13283_15_gram14_run0 :=
  box13283_15_gram14_run0_eq

def box13283_15_gram14 : Tree 12 := .close 19 0x108381438492804240314280814084204310849240824031849664a543a54285826542658654
private theorem box13283_15_gram14_checked : box13283_15_gram14.checkToFrom row13283Orientation.signs (fun _ => false) box13283_15_gram2_right = true :=
  Tree.checkToFrom_close_eq box13283_15_gram14_run (by decide +kernel)

def box13283_15_gram2 : Tree 12 := .split 4 0x4031437174b68654 4 5 (74831993377561) box13283_15_gram3 box13283_15_gram14
private theorem box13283_15_gram2_checked : box13283_15_gram2.checkToFrom row13283Orientation.signs (fun _ => false) box13283_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box13283_15_gram2_run box13283_15_gram2_left_eq box13283_15_gram2_right_eq box13283_15_gram3_checked box13283_15_gram14_checked

private theorem box13283_15_gram15_run : box13283_15_gram1_right.bind (run row13283Orientation.signs 0 0x0) = box13283_15_gram1_right :=
  run_from_zero row13283Orientation.signs 0 box13283_15_gram1_right

private def box13283_15_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_15_gram1_right 0 0 4 5 (74831993377561) false).map Grid.toRows)
private def box13283_15_gram15_left : Option (Grid 12) := box13283_15_gram15_leftRows.map Grid.ofRows
private theorem box13283_15_gram15_left_eq : splitChild? row13283Orientation.signs box13283_15_gram1_right 0 0 4 5 (74831993377561) false = box13283_15_gram15_left := by decide +kernel

private def box13283_15_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_15_gram1_right 0 0 4 5 (74831993377561) true).map Grid.toRows)
private def box13283_15_gram15_right : Option (Grid 12) := box13283_15_gram15_rightRows.map Grid.ofRows
private theorem box13283_15_gram15_right_eq : splitChild? row13283Orientation.signs box13283_15_gram1_right 0 0 4 5 (74831993377561) true = box13283_15_gram15_right := by decide +kernel

private theorem box13283_15_gram16_run : box13283_15_gram15_left.bind (run row13283Orientation.signs 0 0x0) = box13283_15_gram15_left :=
  run_from_zero row13283Orientation.signs 0 box13283_15_gram15_left

private def box13283_15_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_15_gram15_left 0 0 4 6 (-72610256770087) false).map Grid.toRows)
private def box13283_15_gram16_left : Option (Grid 12) := box13283_15_gram16_leftRows.map Grid.ofRows
private theorem box13283_15_gram16_left_eq : splitChild? row13283Orientation.signs box13283_15_gram15_left 0 0 4 6 (-72610256770087) false = box13283_15_gram16_left := by decide +kernel

private def box13283_15_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_15_gram15_left 0 0 4 6 (-72610256770087) true).map Grid.toRows)
private def box13283_15_gram16_right : Option (Grid 12) := box13283_15_gram16_rightRows.map Grid.ofRows
private theorem box13283_15_gram16_right_eq : splitChild? row13283Orientation.signs box13283_15_gram15_left 0 0 4 6 (-72610256770087) true = box13283_15_gram16_right := by decide +kernel

private def box13283_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_15_gram16_left.bind (run row13283Orientation.signs 1 0xa964))).map Grid.toRows)
private def box13283_15_gram17_run0 : Option (Grid 12) := box13283_15_gram17_run0Rows.map Grid.ofRows
private theorem box13283_15_gram17_run0_eq : (box13283_15_gram16_left.bind (run row13283Orientation.signs 1 0xa964)) = box13283_15_gram17_run0 := by decide +kernel

private theorem box13283_15_gram17_run : box13283_15_gram16_left.bind (run row13283Orientation.signs 1 0xa964) = box13283_15_gram17_run0 :=
  box13283_15_gram17_run0_eq

private def box13283_15_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_15_gram17_run0 0 0 4 5 (52354182665581) false).map Grid.toRows)
private def box13283_15_gram17_left : Option (Grid 12) := box13283_15_gram17_leftRows.map Grid.ofRows
private theorem box13283_15_gram17_left_eq : splitChild? row13283Orientation.signs box13283_15_gram17_run0 0 0 4 5 (52354182665581) false = box13283_15_gram17_left := by decide +kernel

private def box13283_15_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_15_gram17_run0 0 0 4 5 (52354182665581) true).map Grid.toRows)
private def box13283_15_gram17_right : Option (Grid 12) := box13283_15_gram17_rightRows.map Grid.ofRows
private theorem box13283_15_gram17_right_eq : splitChild? row13283Orientation.signs box13283_15_gram17_run0 0 0 4 5 (52354182665581) true = box13283_15_gram17_right := by decide +kernel

private def box13283_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_15_gram17_left.bind (run row13283Orientation.signs 1 0x95a4))).map Grid.toRows)
private def box13283_15_gram18_run0 : Option (Grid 12) := box13283_15_gram18_run0Rows.map Grid.ofRows
private theorem box13283_15_gram18_run0_eq : (box13283_15_gram17_left.bind (run row13283Orientation.signs 1 0x95a4)) = box13283_15_gram18_run0 := by decide +kernel

private theorem box13283_15_gram18_run : box13283_15_gram17_left.bind (run row13283Orientation.signs 1 0x95a4) = box13283_15_gram18_run0 :=
  box13283_15_gram18_run0_eq

private def box13283_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_15_gram18_run0 0 0 4 6 (-93977199178330) false).map Grid.toRows)
private def box13283_15_gram18_left : Option (Grid 12) := box13283_15_gram18_leftRows.map Grid.ofRows
private theorem box13283_15_gram18_left_eq : splitChild? row13283Orientation.signs box13283_15_gram18_run0 0 0 4 6 (-93977199178330) false = box13283_15_gram18_left := by decide +kernel

private def box13283_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_15_gram18_run0 0 0 4 6 (-93977199178330) true).map Grid.toRows)
private def box13283_15_gram18_right : Option (Grid 12) := box13283_15_gram18_rightRows.map Grid.ofRows
private theorem box13283_15_gram18_right_eq : splitChild? row13283Orientation.signs box13283_15_gram18_run0 0 0 4 6 (-93977199178330) true = box13283_15_gram18_right := by decide +kernel

private def box13283_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_15_gram18_left.bind (run row13283Orientation.signs 8 0x4031a59643a595a4a5964265a9649564))).map Grid.toRows)
private def box13283_15_gram19_run0 : Option (Grid 12) := box13283_15_gram19_run0Rows.map Grid.ofRows
private theorem box13283_15_gram19_run0_eq : (box13283_15_gram18_left.bind (run row13283Orientation.signs 8 0x4031a59643a595a4a5964265a9649564)) = box13283_15_gram19_run0 := by decide +kernel

private theorem box13283_15_gram19_run : box13283_15_gram18_left.bind (run row13283Orientation.signs 8 0x4031a59643a595a4a5964265a9649564) = box13283_15_gram19_run0 :=
  box13283_15_gram19_run0_eq

private def box13283_15_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_15_gram19_run0 0 0 4 5 (41115277309591) false).map Grid.toRows)
private def box13283_15_gram19_left : Option (Grid 12) := box13283_15_gram19_leftRows.map Grid.ofRows
private theorem box13283_15_gram19_left_eq : splitChild? row13283Orientation.signs box13283_15_gram19_run0 0 0 4 5 (41115277309591) false = box13283_15_gram19_left := by decide +kernel

private def box13283_15_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_15_gram19_run0 0 0 4 5 (41115277309591) true).map Grid.toRows)
private def box13283_15_gram19_right : Option (Grid 12) := box13283_15_gram19_rightRows.map Grid.ofRows
private theorem box13283_15_gram19_right_eq : splitChild? row13283Orientation.signs box13283_15_gram19_run0 0 0 4 5 (41115277309591) true = box13283_15_gram19_right := by decide +kernel

private def box13283_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_15_gram19_left.bind (run row13283Orientation.signs 23 0x8065869486546054605250424031845043105098906595a490626052405250429041a5968496426595a495648654))).map Grid.toRows)
private def box13283_15_gram20_run0 : Option (Grid 12) := box13283_15_gram20_run0Rows.map Grid.ofRows
private theorem box13283_15_gram20_run0_eq : (box13283_15_gram19_left.bind (run row13283Orientation.signs 23 0x8065869486546054605250424031845043105098906595a490626052405250429041a5968496426595a495648654)) = box13283_15_gram20_run0 := by decide +kernel

private theorem box13283_15_gram20_run : box13283_15_gram19_left.bind (run row13283Orientation.signs 23 0x8065869486546054605250424031845043105098906595a490626052405250429041a5968496426595a495648654) = box13283_15_gram20_run0 :=
  box13283_15_gram20_run0_eq

def box13283_15_gram20 : Tree 12 := .close 23 0x8065869486546054605250424031845043105098906595a490626052405250429041a5968496426595a495648654
private theorem box13283_15_gram20_checked : box13283_15_gram20.checkToFrom row13283Orientation.signs (fun _ => false) box13283_15_gram19_left = true :=
  Tree.checkToFrom_close_eq box13283_15_gram20_run (by decide +kernel)

private def box13283_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_15_gram19_right.bind (run row13283Orientation.signs 32 0x106551a4a194619450646154408260525142504284324031432121303210509891a6906595a4619461542154849290626052514250429041403191a6a596849643a5426595a451a461949564865461545142))).map Grid.toRows)
private def box13283_15_gram21_run0 : Option (Grid 12) := box13283_15_gram21_run0Rows.map Grid.ofRows
private theorem box13283_15_gram21_run0_eq : (box13283_15_gram19_right.bind (run row13283Orientation.signs 32 0x106551a4a194619450646154408260525142504284324031432121303210509891a6906595a4619461542154849290626052514250429041403191a6a596849643a5426595a451a461949564865461545142)) = box13283_15_gram21_run0 := by decide +kernel

private def box13283_15_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_15_gram21_run0.bind (run row13283Orientation.signs 9 0x106551a4a194619450646154408260525142))).map Grid.toRows)
private def box13283_15_gram21_run32 : Option (Grid 12) := box13283_15_gram21_run32Rows.map Grid.ofRows
private theorem box13283_15_gram21_run32_eq : (box13283_15_gram21_run0.bind (run row13283Orientation.signs 9 0x106551a4a194619450646154408260525142)) = box13283_15_gram21_run32 := by decide +kernel

private theorem box13283_15_gram21_run : box13283_15_gram19_right.bind (run row13283Orientation.signs 41 0x106551a4a194619450646154408260525142504284324031432121303210509891a6906595a4619461542154849290626052514250429041403191a6a596849643a5426595a451a461949564865461545142) = box13283_15_gram21_run32 :=
  run_from_eq row13283Orientation.signs 32 9 0x106551a4a194619450646154408260525142504284324031432121303210509891a6906595a4619461542154849290626052514250429041403191a6a596849643a5426595a451a461949564865461545142 box13283_15_gram21_run0_eq (box13283_15_gram21_run32_eq)

def box13283_15_gram21 : Tree 12 := .close 41 0x106551a4a194619450646154408260525142504284324031432121303210509891a6906595a4619461542154849290626052514250429041403191a6a596849643a5426595a451a461949564865461545142
private theorem box13283_15_gram21_checked : box13283_15_gram21.checkToFrom row13283Orientation.signs (fun _ => false) box13283_15_gram19_right = true :=
  Tree.checkToFrom_close_eq box13283_15_gram21_run (by decide +kernel)

def box13283_15_gram19 : Tree 12 := .split 8 0x4031a59643a595a4a5964265a9649564 4 5 (41115277309591) box13283_15_gram20 box13283_15_gram21
private theorem box13283_15_gram19_checked : box13283_15_gram19.checkToFrom row13283Orientation.signs (fun _ => false) box13283_15_gram18_left = true :=
  Tree.checkToFrom_split_eq box13283_15_gram19_run box13283_15_gram19_left_eq box13283_15_gram19_right_eq box13283_15_gram20_checked box13283_15_gram21_checked

private def box13283_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_15_gram18_right.bind (run row13283Orientation.signs 17 0x54205098906560549062605250429041403143109154405251425042403142659564))).map Grid.toRows)
private def box13283_15_gram22_run0 : Option (Grid 12) := box13283_15_gram22_run0Rows.map Grid.ofRows
private theorem box13283_15_gram22_run0_eq : (box13283_15_gram18_right.bind (run row13283Orientation.signs 17 0x54205098906560549062605250429041403143109154405251425042403142659564)) = box13283_15_gram22_run0 := by decide +kernel

private theorem box13283_15_gram22_run : box13283_15_gram18_right.bind (run row13283Orientation.signs 17 0x54205098906560549062605250429041403143109154405251425042403142659564) = box13283_15_gram22_run0 :=
  box13283_15_gram22_run0_eq

def box13283_15_gram22 : Tree 12 := .close 17 0x54205098906560549062605250429041403143109154405251425042403142659564
private theorem box13283_15_gram22_checked : box13283_15_gram22.checkToFrom row13283Orientation.signs (fun _ => false) box13283_15_gram18_right = true :=
  Tree.checkToFrom_close_eq box13283_15_gram22_run (by decide +kernel)

def box13283_15_gram18 : Tree 12 := .split 1 0x95a4 4 6 (-93977199178330) box13283_15_gram19 box13283_15_gram22
private theorem box13283_15_gram18_checked : box13283_15_gram18.checkToFrom row13283Orientation.signs (fun _ => false) box13283_15_gram17_left = true :=
  Tree.checkToFrom_split_eq box13283_15_gram18_run box13283_15_gram18_left_eq box13283_15_gram18_right_eq box13283_15_gram19_checked box13283_15_gram22_checked

private def box13283_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_15_gram17_right.bind (run row13283Orientation.signs 5 0x403143a5428551a48654))).map Grid.toRows)
private def box13283_15_gram23_run0 : Option (Grid 12) := box13283_15_gram23_run0Rows.map Grid.ofRows
private theorem box13283_15_gram23_run0_eq : (box13283_15_gram17_right.bind (run row13283Orientation.signs 5 0x403143a5428551a48654)) = box13283_15_gram23_run0 := by decide +kernel

private theorem box13283_15_gram23_run : box13283_15_gram17_right.bind (run row13283Orientation.signs 5 0x403143a5428551a48654) = box13283_15_gram23_run0 :=
  box13283_15_gram23_run0_eq

private def box13283_15_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_15_gram23_run0 0 0 4 6 (-93977199178330) false).map Grid.toRows)
private def box13283_15_gram23_left : Option (Grid 12) := box13283_15_gram23_leftRows.map Grid.ofRows
private theorem box13283_15_gram23_left_eq : splitChild? row13283Orientation.signs box13283_15_gram23_run0 0 0 4 6 (-93977199178330) false = box13283_15_gram23_left := by decide +kernel

private def box13283_15_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_15_gram23_run0 0 0 4 6 (-93977199178330) true).map Grid.toRows)
private def box13283_15_gram23_right : Option (Grid 12) := box13283_15_gram23_rightRows.map Grid.ofRows
private theorem box13283_15_gram23_right_eq : splitChild? row13283Orientation.signs box13283_15_gram23_run0 0 0 4 6 (-93977199178330) true = box13283_15_gram23_right := by decide +kernel

private theorem box13283_15_gram24_run : box13283_15_gram23_left.bind (run row13283Orientation.signs 0 0x0) = box13283_15_gram23_left :=
  run_from_zero row13283Orientation.signs 0 box13283_15_gram23_left

private def box13283_15_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_15_gram23_left 0 0 4 5 (63593088021571) false).map Grid.toRows)
private def box13283_15_gram24_left : Option (Grid 12) := box13283_15_gram24_leftRows.map Grid.ofRows
private theorem box13283_15_gram24_left_eq : splitChild? row13283Orientation.signs box13283_15_gram23_left 0 0 4 5 (63593088021571) false = box13283_15_gram24_left := by decide +kernel

private def box13283_15_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_15_gram23_left 0 0 4 5 (63593088021571) true).map Grid.toRows)
private def box13283_15_gram24_right : Option (Grid 12) := box13283_15_gram24_rightRows.map Grid.ofRows
private theorem box13283_15_gram24_right_eq : splitChild? row13283Orientation.signs box13283_15_gram23_left 0 0 4 5 (63593088021571) true = box13283_15_gram24_right := by decide +kernel

private def box13283_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_15_gram24_left.bind (run row13283Orientation.signs 15 0x806586948654605250428432403143212130321084968654215451424265))).map Grid.toRows)
private def box13283_15_gram25_run0 : Option (Grid 12) := box13283_15_gram25_run0Rows.map Grid.ofRows
private theorem box13283_15_gram25_run0_eq : (box13283_15_gram24_left.bind (run row13283Orientation.signs 15 0x806586948654605250428432403143212130321084968654215451424265)) = box13283_15_gram25_run0 := by decide +kernel

private theorem box13283_15_gram25_run : box13283_15_gram24_left.bind (run row13283Orientation.signs 15 0x806586948654605250428432403143212130321084968654215451424265) = box13283_15_gram25_run0 :=
  box13283_15_gram25_run0_eq

def box13283_15_gram25 : Tree 12 := .close 15 0x806586948654605250428432403143212130321084968654215451424265
private theorem box13283_15_gram25_checked : box13283_15_gram25.checkToFrom row13283Orientation.signs (fun _ => false) box13283_15_gram24_left = true :=
  Tree.checkToFrom_close_eq box13283_15_gram25_run (by decide +kernel)

private def box13283_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_15_gram24_right.bind (run row13283Orientation.signs 10 0x4082428084968265869486548420849642658654))).map Grid.toRows)
private def box13283_15_gram26_run0 : Option (Grid 12) := box13283_15_gram26_run0Rows.map Grid.ofRows
private theorem box13283_15_gram26_run0_eq : (box13283_15_gram24_right.bind (run row13283Orientation.signs 10 0x4082428084968265869486548420849642658654)) = box13283_15_gram26_run0 := by decide +kernel

private theorem box13283_15_gram26_run : box13283_15_gram24_right.bind (run row13283Orientation.signs 10 0x4082428084968265869486548420849642658654) = box13283_15_gram26_run0 :=
  box13283_15_gram26_run0_eq

def box13283_15_gram26 : Tree 12 := .close 10 0x4082428084968265869486548420849642658654
private theorem box13283_15_gram26_checked : box13283_15_gram26.checkToFrom row13283Orientation.signs (fun _ => false) box13283_15_gram24_right = true :=
  Tree.checkToFrom_close_eq box13283_15_gram26_run (by decide +kernel)

def box13283_15_gram24 : Tree 12 := .split 0 0x0 4 5 (63593088021571) box13283_15_gram25 box13283_15_gram26
private theorem box13283_15_gram24_checked : box13283_15_gram24.checkToFrom row13283Orientation.signs (fun _ => false) box13283_15_gram23_left = true :=
  Tree.checkToFrom_split_eq box13283_15_gram24_run box13283_15_gram24_left_eq box13283_15_gram24_right_eq box13283_15_gram25_checked box13283_15_gram26_checked

private def box13283_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_15_gram23_right.bind (run row13283Orientation.signs 32 0x218021602130812061203210608582652165806586946194865460525142504284324251403143212130321091a621656152514221303210215451428496426561a4))).map Grid.toRows)
private def box13283_15_gram27_run0 : Option (Grid 12) := box13283_15_gram27_run0Rows.map Grid.ofRows
private theorem box13283_15_gram27_run0_eq : (box13283_15_gram23_right.bind (run row13283Orientation.signs 32 0x218021602130812061203210608582652165806586946194865460525142504284324251403143212130321091a621656152514221303210215451428496426561a4)) = box13283_15_gram27_run0 := by decide +kernel

private def box13283_15_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_15_gram27_run0.bind (run row13283Orientation.signs 1 0x2180))).map Grid.toRows)
private def box13283_15_gram27_run32 : Option (Grid 12) := box13283_15_gram27_run32Rows.map Grid.ofRows
private theorem box13283_15_gram27_run32_eq : (box13283_15_gram27_run0.bind (run row13283Orientation.signs 1 0x2180)) = box13283_15_gram27_run32 := by decide +kernel

private theorem box13283_15_gram27_run : box13283_15_gram23_right.bind (run row13283Orientation.signs 33 0x218021602130812061203210608582652165806586946194865460525142504284324251403143212130321091a621656152514221303210215451428496426561a4) = box13283_15_gram27_run32 :=
  run_from_eq row13283Orientation.signs 32 1 0x218021602130812061203210608582652165806586946194865460525142504284324251403143212130321091a621656152514221303210215451428496426561a4 box13283_15_gram27_run0_eq (box13283_15_gram27_run32_eq)

def box13283_15_gram27 : Tree 12 := .close 33 0x218021602130812061203210608582652165806586946194865460525142504284324251403143212130321091a621656152514221303210215451428496426561a4
private theorem box13283_15_gram27_checked : box13283_15_gram27.checkToFrom row13283Orientation.signs (fun _ => false) box13283_15_gram23_right = true :=
  Tree.checkToFrom_close_eq box13283_15_gram27_run (by decide +kernel)

def box13283_15_gram23 : Tree 12 := .split 5 0x403143a5428551a48654 4 6 (-93977199178330) box13283_15_gram24 box13283_15_gram27
private theorem box13283_15_gram23_checked : box13283_15_gram23.checkToFrom row13283Orientation.signs (fun _ => false) box13283_15_gram17_right = true :=
  Tree.checkToFrom_split_eq box13283_15_gram23_run box13283_15_gram23_left_eq box13283_15_gram23_right_eq box13283_15_gram24_checked box13283_15_gram27_checked

def box13283_15_gram17 : Tree 12 := .split 1 0xa964 4 5 (52354182665581) box13283_15_gram18 box13283_15_gram23
private theorem box13283_15_gram17_checked : box13283_15_gram17.checkToFrom row13283Orientation.signs (fun _ => false) box13283_15_gram16_left = true :=
  Tree.checkToFrom_split_eq box13283_15_gram17_run box13283_15_gram17_left_eq box13283_15_gram17_right_eq box13283_15_gram18_checked box13283_15_gram23_checked

private def box13283_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_15_gram16_right.bind (run row13283Orientation.signs 3 0xa96464a9a964))).map Grid.toRows)
private def box13283_15_gram28_run0 : Option (Grid 12) := box13283_15_gram28_run0Rows.map Grid.ofRows
private theorem box13283_15_gram28_run0_eq : (box13283_15_gram16_right.bind (run row13283Orientation.signs 3 0xa96464a9a964)) = box13283_15_gram28_run0 := by decide +kernel

private theorem box13283_15_gram28_run : box13283_15_gram16_right.bind (run row13283Orientation.signs 3 0xa96464a9a964) = box13283_15_gram28_run0 :=
  box13283_15_gram28_run0_eq

def box13283_15_gram28 : Tree 12 := .close 3 0xa96464a9a964
private theorem box13283_15_gram28_checked : box13283_15_gram28.checkToFrom row13283Orientation.signs (fun _ => false) box13283_15_gram16_right = true :=
  Tree.checkToFrom_close_eq box13283_15_gram28_run (by decide +kernel)

def box13283_15_gram16 : Tree 12 := .split 0 0x0 4 6 (-72610256770087) box13283_15_gram17 box13283_15_gram28
private theorem box13283_15_gram16_checked : box13283_15_gram16.checkToFrom row13283Orientation.signs (fun _ => false) box13283_15_gram15_left = true :=
  Tree.checkToFrom_split_eq box13283_15_gram16_run box13283_15_gram16_left_eq box13283_15_gram16_right_eq box13283_15_gram17_checked box13283_15_gram28_checked

private def box13283_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_15_gram15_right.bind (run row13283Orientation.signs 4 0x403143a5428551a4))).map Grid.toRows)
private def box13283_15_gram29_run0 : Option (Grid 12) := box13283_15_gram29_run0Rows.map Grid.ofRows
private theorem box13283_15_gram29_run0_eq : (box13283_15_gram15_right.bind (run row13283Orientation.signs 4 0x403143a5428551a4)) = box13283_15_gram29_run0 := by decide +kernel

private theorem box13283_15_gram29_run : box13283_15_gram15_right.bind (run row13283Orientation.signs 4 0x403143a5428551a4) = box13283_15_gram29_run0 :=
  box13283_15_gram29_run0_eq

private def box13283_15_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_15_gram29_run0 0 0 4 6 (-72610256770087) false).map Grid.toRows)
private def box13283_15_gram29_left : Option (Grid 12) := box13283_15_gram29_leftRows.map Grid.ofRows
private theorem box13283_15_gram29_left_eq : splitChild? row13283Orientation.signs box13283_15_gram29_run0 0 0 4 6 (-72610256770087) false = box13283_15_gram29_left := by decide +kernel

private def box13283_15_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_15_gram29_run0 0 0 4 6 (-72610256770087) true).map Grid.toRows)
private def box13283_15_gram29_right : Option (Grid 12) := box13283_15_gram29_rightRows.map Grid.ofRows
private theorem box13283_15_gram29_right_eq : splitChild? row13283Orientation.signs box13283_15_gram29_run0 0 0 4 6 (-72610256770087) true = box13283_15_gram29_right := by decide +kernel

private def box13283_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_15_gram29_left.bind (run row13283Orientation.signs 3 0xa896a9648654))).map Grid.toRows)
private def box13283_15_gram30_run0 : Option (Grid 12) := box13283_15_gram30_run0Rows.map Grid.ofRows
private theorem box13283_15_gram30_run0_eq : (box13283_15_gram29_left.bind (run row13283Orientation.signs 3 0xa896a9648654)) = box13283_15_gram30_run0 := by decide +kernel

private theorem box13283_15_gram30_run : box13283_15_gram29_left.bind (run row13283Orientation.signs 3 0xa896a9648654) = box13283_15_gram30_run0 :=
  box13283_15_gram30_run0_eq

private def box13283_15_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_15_gram30_run0 0 0 4 5 (97309804089540) false).map Grid.toRows)
private def box13283_15_gram30_left : Option (Grid 12) := box13283_15_gram30_leftRows.map Grid.ofRows
private theorem box13283_15_gram30_left_eq : splitChild? row13283Orientation.signs box13283_15_gram30_run0 0 0 4 5 (97309804089540) false = box13283_15_gram30_left := by decide +kernel

private def box13283_15_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_15_gram30_run0 0 0 4 5 (97309804089540) true).map Grid.toRows)
private def box13283_15_gram30_right : Option (Grid 12) := box13283_15_gram30_rightRows.map Grid.ofRows
private theorem box13283_15_gram30_right_eq : splitChild? row13283Orientation.signs box13283_15_gram30_run0 0 0 4 5 (97309804089540) true = box13283_15_gram30_right := by decide +kernel

private def box13283_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_15_gram30_left.bind (run row13283Orientation.signs 1 0x84a5))).map Grid.toRows)
private def box13283_15_gram31_run0 : Option (Grid 12) := box13283_15_gram31_run0Rows.map Grid.ofRows
private theorem box13283_15_gram31_run0_eq : (box13283_15_gram30_left.bind (run row13283Orientation.signs 1 0x84a5)) = box13283_15_gram31_run0 := by decide +kernel

private theorem box13283_15_gram31_run : box13283_15_gram30_left.bind (run row13283Orientation.signs 1 0x84a5) = box13283_15_gram31_run0 :=
  box13283_15_gram31_run0_eq

private def box13283_15_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_15_gram31_run0 0 0 4 6 (-93977199178330) false).map Grid.toRows)
private def box13283_15_gram31_left : Option (Grid 12) := box13283_15_gram31_leftRows.map Grid.ofRows
private theorem box13283_15_gram31_left_eq : splitChild? row13283Orientation.signs box13283_15_gram31_run0 0 0 4 6 (-93977199178330) false = box13283_15_gram31_left := by decide +kernel

private def box13283_15_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_15_gram31_run0 0 0 4 6 (-93977199178330) true).map Grid.toRows)
private def box13283_15_gram31_right : Option (Grid 12) := box13283_15_gram31_rightRows.map Grid.ofRows
private theorem box13283_15_gram31_right_eq : splitChild? row13283Orientation.signs box13283_15_gram31_run0 0 0 4 6 (-93977199178330) true = box13283_15_gram31_right := by decide +kernel

private def box13283_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_15_gram31_left.bind (run row13283Orientation.signs 1 0x8654))).map Grid.toRows)
private def box13283_15_gram32_run0 : Option (Grid 12) := box13283_15_gram32_run0Rows.map Grid.ofRows
private theorem box13283_15_gram32_run0_eq : (box13283_15_gram31_left.bind (run row13283Orientation.signs 1 0x8654)) = box13283_15_gram32_run0 := by decide +kernel

private theorem box13283_15_gram32_run : box13283_15_gram31_left.bind (run row13283Orientation.signs 1 0x8654) = box13283_15_gram32_run0 :=
  box13283_15_gram32_run0_eq

private def box13283_15_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_15_gram32_run0 0 0 4 5 (86070898733550) false).map Grid.toRows)
private def box13283_15_gram32_left : Option (Grid 12) := box13283_15_gram32_leftRows.map Grid.ofRows
private theorem box13283_15_gram32_left_eq : splitChild? row13283Orientation.signs box13283_15_gram32_run0 0 0 4 5 (86070898733550) false = box13283_15_gram32_left := by decide +kernel

private def box13283_15_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_15_gram32_run0 0 0 4 5 (86070898733550) true).map Grid.toRows)
private def box13283_15_gram32_right : Option (Grid 12) := box13283_15_gram32_rightRows.map Grid.ofRows
private theorem box13283_15_gram32_right_eq : splitChild? row13283Orientation.signs box13283_15_gram32_run0 0 0 4 5 (86070898733550) true = box13283_15_gram32_right := by decide +kernel

private theorem box13283_15_gram33_run : box13283_15_gram32_left.bind (run row13283Orientation.signs 0 0x0) = box13283_15_gram32_left :=
  run_from_zero row13283Orientation.signs 0 box13283_15_gram32_left

private def box13283_15_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_15_gram32_left 0 0 4 6 (-104660670382451) false).map Grid.toRows)
private def box13283_15_gram33_left : Option (Grid 12) := box13283_15_gram33_leftRows.map Grid.ofRows
private theorem box13283_15_gram33_left_eq : splitChild? row13283Orientation.signs box13283_15_gram32_left 0 0 4 6 (-104660670382451) false = box13283_15_gram33_left := by decide +kernel

private def box13283_15_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13283Orientation.signs box13283_15_gram32_left 0 0 4 6 (-104660670382451) true).map Grid.toRows)
private def box13283_15_gram33_right : Option (Grid 12) := box13283_15_gram33_rightRows.map Grid.ofRows
private theorem box13283_15_gram33_right_eq : splitChild? row13283Orientation.signs box13283_15_gram32_left 0 0 4 6 (-104660670382451) true = box13283_15_gram33_right := by decide +kernel

private def box13283_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_15_gram33_left.bind (run row13283Orientation.signs 10 0x3210219432849184849281424280849642658654))).map Grid.toRows)
private def box13283_15_gram34_run0 : Option (Grid 12) := box13283_15_gram34_run0Rows.map Grid.ofRows
private theorem box13283_15_gram34_run0_eq : (box13283_15_gram33_left.bind (run row13283Orientation.signs 10 0x3210219432849184849281424280849642658654)) = box13283_15_gram34_run0 := by decide +kernel

private theorem box13283_15_gram34_run : box13283_15_gram33_left.bind (run row13283Orientation.signs 10 0x3210219432849184849281424280849642658654) = box13283_15_gram34_run0 :=
  box13283_15_gram34_run0_eq

def box13283_15_gram34 : Tree 12 := .close 10 0x3210219432849184849281424280849642658654
private theorem box13283_15_gram34_checked : box13283_15_gram34.checkToFrom row13283Orientation.signs (fun _ => false) box13283_15_gram33_left = true :=
  Tree.checkToFrom_close_eq box13283_15_gram34_run (by decide +kernel)

private def box13283_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_15_gram33_right.bind (run row13283Orientation.signs 10 0x4083408280424031432142803240842084964265))).map Grid.toRows)
private def box13283_15_gram35_run0 : Option (Grid 12) := box13283_15_gram35_run0Rows.map Grid.ofRows
private theorem box13283_15_gram35_run0_eq : (box13283_15_gram33_right.bind (run row13283Orientation.signs 10 0x4083408280424031432142803240842084964265)) = box13283_15_gram35_run0 := by decide +kernel

private theorem box13283_15_gram35_run : box13283_15_gram33_right.bind (run row13283Orientation.signs 10 0x4083408280424031432142803240842084964265) = box13283_15_gram35_run0 :=
  box13283_15_gram35_run0_eq

def box13283_15_gram35 : Tree 12 := .close 10 0x4083408280424031432142803240842084964265
private theorem box13283_15_gram35_checked : box13283_15_gram35.checkToFrom row13283Orientation.signs (fun _ => false) box13283_15_gram33_right = true :=
  Tree.checkToFrom_close_eq box13283_15_gram35_run (by decide +kernel)

def box13283_15_gram33 : Tree 12 := .split 0 0x0 4 6 (-104660670382451) box13283_15_gram34 box13283_15_gram35
private theorem box13283_15_gram33_checked : box13283_15_gram33.checkToFrom row13283Orientation.signs (fun _ => false) box13283_15_gram32_left = true :=
  Tree.checkToFrom_split_eq box13283_15_gram33_run box13283_15_gram33_left_eq box13283_15_gram33_right_eq box13283_15_gram34_checked box13283_15_gram35_checked

private def box13283_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_15_gram32_right.bind (run row13283Orientation.signs 7 0x842040824031849643a542854265))).map Grid.toRows)
private def box13283_15_gram36_run0 : Option (Grid 12) := box13283_15_gram36_run0Rows.map Grid.ofRows
private theorem box13283_15_gram36_run0_eq : (box13283_15_gram32_right.bind (run row13283Orientation.signs 7 0x842040824031849643a542854265)) = box13283_15_gram36_run0 := by decide +kernel

private theorem box13283_15_gram36_run : box13283_15_gram32_right.bind (run row13283Orientation.signs 7 0x842040824031849643a542854265) = box13283_15_gram36_run0 :=
  box13283_15_gram36_run0_eq

def box13283_15_gram36 : Tree 12 := .close 7 0x842040824031849643a542854265
private theorem box13283_15_gram36_checked : box13283_15_gram36.checkToFrom row13283Orientation.signs (fun _ => false) box13283_15_gram32_right = true :=
  Tree.checkToFrom_close_eq box13283_15_gram36_run (by decide +kernel)

def box13283_15_gram32 : Tree 12 := .split 1 0x8654 4 5 (86070898733550) box13283_15_gram33 box13283_15_gram36
private theorem box13283_15_gram32_checked : box13283_15_gram32.checkToFrom row13283Orientation.signs (fun _ => false) box13283_15_gram31_left = true :=
  Tree.checkToFrom_split_eq box13283_15_gram32_run box13283_15_gram32_left_eq box13283_15_gram32_right_eq box13283_15_gram33_checked box13283_15_gram36_checked

private def box13283_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_15_gram31_right.bind (run row13283Orientation.signs 31 0x20866085826580658694608486546052504284324251403143214280213032108496216586546152514284324031432121303210215451424280426561a4))).map Grid.toRows)
private def box13283_15_gram37_run0 : Option (Grid 12) := box13283_15_gram37_run0Rows.map Grid.ofRows
private theorem box13283_15_gram37_run0_eq : (box13283_15_gram31_right.bind (run row13283Orientation.signs 31 0x20866085826580658694608486546052504284324251403143214280213032108496216586546152514284324031432121303210215451424280426561a4)) = box13283_15_gram37_run0 := by decide +kernel

private theorem box13283_15_gram37_run : box13283_15_gram31_right.bind (run row13283Orientation.signs 31 0x20866085826580658694608486546052504284324251403143214280213032108496216586546152514284324031432121303210215451424280426561a4) = box13283_15_gram37_run0 :=
  box13283_15_gram37_run0_eq

def box13283_15_gram37 : Tree 12 := .close 31 0x20866085826580658694608486546052504284324251403143214280213032108496216586546152514284324031432121303210215451424280426561a4
private theorem box13283_15_gram37_checked : box13283_15_gram37.checkToFrom row13283Orientation.signs (fun _ => false) box13283_15_gram31_right = true :=
  Tree.checkToFrom_close_eq box13283_15_gram37_run (by decide +kernel)

def box13283_15_gram31 : Tree 12 := .split 1 0x84a5 4 6 (-93977199178330) box13283_15_gram32 box13283_15_gram37
private theorem box13283_15_gram31_checked : box13283_15_gram31.checkToFrom row13283Orientation.signs (fun _ => false) box13283_15_gram30_left = true :=
  Tree.checkToFrom_split_eq box13283_15_gram31_run box13283_15_gram31_left_eq box13283_15_gram31_right_eq box13283_15_gram32_checked box13283_15_gram37_checked

private def box13283_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_15_gram30_right.bind (run row13283Orientation.signs 22 0x8065869480434382408264526052504284324031432142802130321084a521545142a8964285426551a48654))).map Grid.toRows)
private def box13283_15_gram38_run0 : Option (Grid 12) := box13283_15_gram38_run0Rows.map Grid.ofRows
private theorem box13283_15_gram38_run0_eq : (box13283_15_gram30_right.bind (run row13283Orientation.signs 22 0x8065869480434382408264526052504284324031432142802130321084a521545142a8964285426551a48654)) = box13283_15_gram38_run0 := by decide +kernel

private theorem box13283_15_gram38_run : box13283_15_gram30_right.bind (run row13283Orientation.signs 22 0x8065869480434382408264526052504284324031432142802130321084a521545142a8964285426551a48654) = box13283_15_gram38_run0 :=
  box13283_15_gram38_run0_eq

def box13283_15_gram38 : Tree 12 := .close 22 0x8065869480434382408264526052504284324031432142802130321084a521545142a8964285426551a48654
private theorem box13283_15_gram38_checked : box13283_15_gram38.checkToFrom row13283Orientation.signs (fun _ => false) box13283_15_gram30_right = true :=
  Tree.checkToFrom_close_eq box13283_15_gram38_run (by decide +kernel)

def box13283_15_gram30 : Tree 12 := .split 3 0xa896a9648654 4 5 (97309804089540) box13283_15_gram31 box13283_15_gram38
private theorem box13283_15_gram30_checked : box13283_15_gram30.checkToFrom row13283Orientation.signs (fun _ => false) box13283_15_gram29_left = true :=
  Tree.checkToFrom_split_eq box13283_15_gram30_run box13283_15_gram30_left_eq box13283_15_gram30_right_eq box13283_15_gram31_checked box13283_15_gram38_checked

private def box13283_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_15_gram29_right.bind (run row13283Orientation.signs 3 0xa96464a9a964))).map Grid.toRows)
private def box13283_15_gram39_run0 : Option (Grid 12) := box13283_15_gram39_run0Rows.map Grid.ofRows
private theorem box13283_15_gram39_run0_eq : (box13283_15_gram29_right.bind (run row13283Orientation.signs 3 0xa96464a9a964)) = box13283_15_gram39_run0 := by decide +kernel

private theorem box13283_15_gram39_run : box13283_15_gram29_right.bind (run row13283Orientation.signs 3 0xa96464a9a964) = box13283_15_gram39_run0 :=
  box13283_15_gram39_run0_eq

def box13283_15_gram39 : Tree 12 := .close 3 0xa96464a9a964
private theorem box13283_15_gram39_checked : box13283_15_gram39.checkToFrom row13283Orientation.signs (fun _ => false) box13283_15_gram29_right = true :=
  Tree.checkToFrom_close_eq box13283_15_gram39_run (by decide +kernel)

def box13283_15_gram29 : Tree 12 := .split 4 0x403143a5428551a4 4 6 (-72610256770087) box13283_15_gram30 box13283_15_gram39
private theorem box13283_15_gram29_checked : box13283_15_gram29.checkToFrom row13283Orientation.signs (fun _ => false) box13283_15_gram15_right = true :=
  Tree.checkToFrom_split_eq box13283_15_gram29_run box13283_15_gram29_left_eq box13283_15_gram29_right_eq box13283_15_gram30_checked box13283_15_gram39_checked

def box13283_15_gram15 : Tree 12 := .split 0 0x0 4 5 (74831993377561) box13283_15_gram16 box13283_15_gram29
private theorem box13283_15_gram15_checked : box13283_15_gram15.checkToFrom row13283Orientation.signs (fun _ => false) box13283_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box13283_15_gram15_run box13283_15_gram15_left_eq box13283_15_gram15_right_eq box13283_15_gram16_checked box13283_15_gram29_checked

def box13283_15_gram1 : Tree 12 := .split 0 0x0 4 6 (-115344141586572) box13283_15_gram2 box13283_15_gram15
private theorem box13283_15_gram1_checked : box13283_15_gram1.checkToFrom row13283Orientation.signs (fun _ => false) box13283_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box13283_15_gram1_run box13283_15_gram1_left_eq box13283_15_gram1_right_eq box13283_15_gram2_checked box13283_15_gram15_checked

private def box13283_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13283_15_gram0_right.bind (run row13283Orientation.signs 12 0x31202154514254a842a8a298a896428551a4a954a8548654))).map Grid.toRows)
private def box13283_15_gram40_run0 : Option (Grid 12) := box13283_15_gram40_run0Rows.map Grid.ofRows
private theorem box13283_15_gram40_run0_eq : (box13283_15_gram0_right.bind (run row13283Orientation.signs 12 0x31202154514254a842a8a298a896428551a4a954a8548654)) = box13283_15_gram40_run0 := by decide +kernel

private theorem box13283_15_gram40_run : box13283_15_gram0_right.bind (run row13283Orientation.signs 12 0x31202154514254a842a8a298a896428551a4a954a8548654) = box13283_15_gram40_run0 :=
  box13283_15_gram40_run0_eq

def box13283_15_gram40 : Tree 12 := .close 12 0x31202154514254a842a8a298a896428551a4a954a8548654
private theorem box13283_15_gram40_checked : box13283_15_gram40.checkToFrom row13283Orientation.signs (fun _ => false) box13283_15_gram0_right = true :=
  Tree.checkToFrom_close_eq box13283_15_gram40_run (by decide +kernel)

def box13283_15_gram0 : Tree 12 := .split 10 0x2130321021303210213032102130321042859582 4 5 (119787614801520) box13283_15_gram1 box13283_15_gram40
private theorem box13283_15_gram0_checked : box13283_15_gram0.checkToFrom row13283Orientation.signs (fun _ => false) box13283_15_start = true :=
  Tree.checkToFrom_split_eq box13283_15_gram0_run box13283_15_gram0_left_eq box13283_15_gram0_right_eq box13283_15_gram1_checked box13283_15_gram40_checked

def box13283_15 : CoherenceTree 12 := .box box13283_15_gram0

theorem box13283_15_checked : box13283_15.withAngles row13283Pattern row13283Orientation.signs row13283Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13283Pattern) (s := row13283Orientation.signs) (cuts := row13283Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box13283_15_gram0)
    box13283_15_start_eq box13283_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
