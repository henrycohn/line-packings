module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11132Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11132Box12.Bounds

/-! # Gram checks for row 11132 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11132_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_12_gram0_left.bind (run row11132Orientation.signs 1 0x4371))).map Grid.toRows)
private def box11132_12_gram1_run0 : Option (Grid 12) := box11132_12_gram1_run0Rows.map Grid.ofRows
private theorem box11132_12_gram1_run0_eq : (box11132_12_gram0_left.bind (run row11132Orientation.signs 1 0x4371)) = box11132_12_gram1_run0 := by decide +kernel

private theorem box11132_12_gram1_run : box11132_12_gram0_left.bind (run row11132Orientation.signs 1 0x4371) = box11132_12_gram1_run0 :=
  box11132_12_gram1_run0_eq

private def box11132_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_12_gram1_run0 0 0 3 4 (72252993845331) false).map Grid.toRows)
private def box11132_12_gram1_left : Option (Grid 12) := box11132_12_gram1_leftRows.map Grid.ofRows
private theorem box11132_12_gram1_left_eq : splitChild? row11132Orientation.signs box11132_12_gram1_run0 0 0 3 4 (72252993845331) false = box11132_12_gram1_left := by decide +kernel

private def box11132_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_12_gram1_run0 0 0 3 4 (72252993845331) true).map Grid.toRows)
private def box11132_12_gram1_right : Option (Grid 12) := box11132_12_gram1_rightRows.map Grid.ofRows
private theorem box11132_12_gram1_right_eq : splitChild? row11132Orientation.signs box11132_12_gram1_run0 0 0 3 4 (72252993845331) true = box11132_12_gram1_right := by decide +kernel

private theorem box11132_12_gram2_run : box11132_12_gram1_left.bind (run row11132Orientation.signs 0 0x0) = box11132_12_gram1_left :=
  run_from_zero row11132Orientation.signs 0 box11132_12_gram1_left

private def box11132_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_12_gram1_left 0 0 4 7 (-168903466976277) false).map Grid.toRows)
private def box11132_12_gram2_left : Option (Grid 12) := box11132_12_gram2_leftRows.map Grid.ofRows
private theorem box11132_12_gram2_left_eq : splitChild? row11132Orientation.signs box11132_12_gram1_left 0 0 4 7 (-168903466976277) false = box11132_12_gram2_left := by decide +kernel

private def box11132_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_12_gram1_left 0 0 4 7 (-168903466976277) true).map Grid.toRows)
private def box11132_12_gram2_right : Option (Grid 12) := box11132_12_gram2_rightRows.map Grid.ofRows
private theorem box11132_12_gram2_right_eq : splitChild? row11132Orientation.signs box11132_12_gram1_left 0 0 4 7 (-168903466976277) true = box11132_12_gram2_right := by decide +kernel

private def box11132_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_12_gram2_left.bind (run row11132Orientation.signs 1 0x7041))).map Grid.toRows)
private def box11132_12_gram3_run0 : Option (Grid 12) := box11132_12_gram3_run0Rows.map Grid.ofRows
private theorem box11132_12_gram3_run0_eq : (box11132_12_gram2_left.bind (run row11132Orientation.signs 1 0x7041)) = box11132_12_gram3_run0 := by decide +kernel

private theorem box11132_12_gram3_run : box11132_12_gram2_left.bind (run row11132Orientation.signs 1 0x7041) = box11132_12_gram3_run0 :=
  box11132_12_gram3_run0_eq

def box11132_12_gram3 : Tree 12 := .close 1 0x7041
private theorem box11132_12_gram3_checked : box11132_12_gram3.checkToFrom row11132Orientation.signs (fun _ => false) box11132_12_gram2_left = true :=
  Tree.checkToFrom_close_eq box11132_12_gram3_run (by decide +kernel)

private theorem box11132_12_gram4_run : box11132_12_gram2_right.bind (run row11132Orientation.signs 0 0x0) = box11132_12_gram2_right :=
  run_from_zero row11132Orientation.signs 0 box11132_12_gram2_right

private def box11132_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_12_gram2_right 0 0 3 4 (49420577664894) false).map Grid.toRows)
private def box11132_12_gram4_left : Option (Grid 12) := box11132_12_gram4_leftRows.map Grid.ofRows
private theorem box11132_12_gram4_left_eq : splitChild? row11132Orientation.signs box11132_12_gram2_right 0 0 3 4 (49420577664894) false = box11132_12_gram4_left := by decide +kernel

private def box11132_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_12_gram2_right 0 0 3 4 (49420577664894) true).map Grid.toRows)
private def box11132_12_gram4_right : Option (Grid 12) := box11132_12_gram4_rightRows.map Grid.ofRows
private theorem box11132_12_gram4_right_eq : splitChild? row11132Orientation.signs box11132_12_gram2_right 0 0 3 4 (49420577664894) true = box11132_12_gram4_right := by decide +kernel

private def box11132_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_12_gram4_left.bind (run row11132Orientation.signs 1 0x8743))).map Grid.toRows)
private def box11132_12_gram5_run0 : Option (Grid 12) := box11132_12_gram5_run0Rows.map Grid.ofRows
private theorem box11132_12_gram5_run0_eq : (box11132_12_gram4_left.bind (run row11132Orientation.signs 1 0x8743)) = box11132_12_gram5_run0 := by decide +kernel

private theorem box11132_12_gram5_run : box11132_12_gram4_left.bind (run row11132Orientation.signs 1 0x8743) = box11132_12_gram5_run0 :=
  box11132_12_gram5_run0_eq

private def box11132_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_12_gram5_run0 0 0 4 7 (-149059925500096) false).map Grid.toRows)
private def box11132_12_gram5_left : Option (Grid 12) := box11132_12_gram5_leftRows.map Grid.ofRows
private theorem box11132_12_gram5_left_eq : splitChild? row11132Orientation.signs box11132_12_gram5_run0 0 0 4 7 (-149059925500096) false = box11132_12_gram5_left := by decide +kernel

private def box11132_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_12_gram5_run0 0 0 4 7 (-149059925500096) true).map Grid.toRows)
private def box11132_12_gram5_right : Option (Grid 12) := box11132_12_gram5_rightRows.map Grid.ofRows
private theorem box11132_12_gram5_right_eq : splitChild? row11132Orientation.signs box11132_12_gram5_run0 0 0 4 7 (-149059925500096) true = box11132_12_gram5_right := by decide +kernel

private def box11132_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_12_gram5_left.bind (run row11132Orientation.signs 3 0xa964a6749764))).map Grid.toRows)
private def box11132_12_gram6_run0 : Option (Grid 12) := box11132_12_gram6_run0Rows.map Grid.ofRows
private theorem box11132_12_gram6_run0_eq : (box11132_12_gram5_left.bind (run row11132Orientation.signs 3 0xa964a6749764)) = box11132_12_gram6_run0 := by decide +kernel

private theorem box11132_12_gram6_run : box11132_12_gram5_left.bind (run row11132Orientation.signs 3 0xa964a6749764) = box11132_12_gram6_run0 :=
  box11132_12_gram6_run0_eq

private def box11132_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_12_gram6_run0 0 0 3 4 (38004369574676) false).map Grid.toRows)
private def box11132_12_gram6_left : Option (Grid 12) := box11132_12_gram6_leftRows.map Grid.ofRows
private theorem box11132_12_gram6_left_eq : splitChild? row11132Orientation.signs box11132_12_gram6_run0 0 0 3 4 (38004369574676) false = box11132_12_gram6_left := by decide +kernel

private def box11132_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_12_gram6_run0 0 0 3 4 (38004369574676) true).map Grid.toRows)
private def box11132_12_gram6_right : Option (Grid 12) := box11132_12_gram6_rightRows.map Grid.ofRows
private theorem box11132_12_gram6_right_eq : splitChild? row11132Orientation.signs box11132_12_gram6_run0 0 0 3 4 (38004369574676) true = box11132_12_gram6_right := by decide +kernel

private def box11132_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_12_gram6_left.bind (run row11132Orientation.signs 2 0x87439341))).map Grid.toRows)
private def box11132_12_gram7_run0 : Option (Grid 12) := box11132_12_gram7_run0Rows.map Grid.ofRows
private theorem box11132_12_gram7_run0_eq : (box11132_12_gram6_left.bind (run row11132Orientation.signs 2 0x87439341)) = box11132_12_gram7_run0 := by decide +kernel

private theorem box11132_12_gram7_run : box11132_12_gram6_left.bind (run row11132Orientation.signs 2 0x87439341) = box11132_12_gram7_run0 :=
  box11132_12_gram7_run0_eq

private def box11132_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_12_gram7_run0 0 0 4 7 (-158981696238187) false).map Grid.toRows)
private def box11132_12_gram7_left : Option (Grid 12) := box11132_12_gram7_leftRows.map Grid.ofRows
private theorem box11132_12_gram7_left_eq : splitChild? row11132Orientation.signs box11132_12_gram7_run0 0 0 4 7 (-158981696238187) false = box11132_12_gram7_left := by decide +kernel

private def box11132_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_12_gram7_run0 0 0 4 7 (-158981696238187) true).map Grid.toRows)
private def box11132_12_gram7_right : Option (Grid 12) := box11132_12_gram7_rightRows.map Grid.ofRows
private theorem box11132_12_gram7_right_eq : splitChild? row11132Orientation.signs box11132_12_gram7_run0 0 0 4 7 (-158981696238187) true = box11132_12_gram7_right := by decide +kernel

private def box11132_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_12_gram7_left.bind (run row11132Orientation.signs 9 0x84b998a787a484b998a7a964a67497648743))).map Grid.toRows)
private def box11132_12_gram8_run0 : Option (Grid 12) := box11132_12_gram8_run0Rows.map Grid.ofRows
private theorem box11132_12_gram8_run0_eq : (box11132_12_gram7_left.bind (run row11132Orientation.signs 9 0x84b998a787a484b998a7a964a67497648743)) = box11132_12_gram8_run0 := by decide +kernel

private theorem box11132_12_gram8_run : box11132_12_gram7_left.bind (run row11132Orientation.signs 9 0x84b998a787a484b998a7a964a67497648743) = box11132_12_gram8_run0 :=
  box11132_12_gram8_run0_eq

def box11132_12_gram8 : Tree 12 := .close 9 0x84b998a787a484b998a7a964a67497648743
private theorem box11132_12_gram8_checked : box11132_12_gram8.checkToFrom row11132Orientation.signs (fun _ => false) box11132_12_gram7_left = true :=
  Tree.checkToFrom_close_eq box11132_12_gram8_run (by decide +kernel)

private def box11132_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_12_gram7_right.bind (run row11132Orientation.signs 14 0x43b9b384b49393a7b384a38484b9b49898a7a96484b998a7a6749764))).map Grid.toRows)
private def box11132_12_gram9_run0 : Option (Grid 12) := box11132_12_gram9_run0Rows.map Grid.ofRows
private theorem box11132_12_gram9_run0_eq : (box11132_12_gram7_right.bind (run row11132Orientation.signs 14 0x43b9b384b49393a7b384a38484b9b49898a7a96484b998a7a6749764)) = box11132_12_gram9_run0 := by decide +kernel

private theorem box11132_12_gram9_run : box11132_12_gram7_right.bind (run row11132Orientation.signs 14 0x43b9b384b49393a7b384a38484b9b49898a7a96484b998a7a6749764) = box11132_12_gram9_run0 :=
  box11132_12_gram9_run0_eq

def box11132_12_gram9 : Tree 12 := .close 14 0x43b9b384b49393a7b384a38484b9b49898a7a96484b998a7a6749764
private theorem box11132_12_gram9_checked : box11132_12_gram9.checkToFrom row11132Orientation.signs (fun _ => false) box11132_12_gram7_right = true :=
  Tree.checkToFrom_close_eq box11132_12_gram9_run (by decide +kernel)

def box11132_12_gram7 : Tree 12 := .split 2 0x87439341 4 7 (-158981696238187) box11132_12_gram8 box11132_12_gram9
private theorem box11132_12_gram7_checked : box11132_12_gram7.checkToFrom row11132Orientation.signs (fun _ => false) box11132_12_gram6_left = true :=
  Tree.checkToFrom_split_eq box11132_12_gram7_run box11132_12_gram7_left_eq box11132_12_gram7_right_eq box11132_12_gram8_checked box11132_12_gram9_checked

private def box11132_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_12_gram6_right.bind (run row11132Orientation.signs 6 0x324084b998a7936487434031))).map Grid.toRows)
private def box11132_12_gram10_run0 : Option (Grid 12) := box11132_12_gram10_run0Rows.map Grid.ofRows
private theorem box11132_12_gram10_run0_eq : (box11132_12_gram6_right.bind (run row11132Orientation.signs 6 0x324084b998a7936487434031)) = box11132_12_gram10_run0 := by decide +kernel

private theorem box11132_12_gram10_run : box11132_12_gram6_right.bind (run row11132Orientation.signs 6 0x324084b998a7936487434031) = box11132_12_gram10_run0 :=
  box11132_12_gram10_run0_eq

private def box11132_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_12_gram10_run0 0 0 4 7 (-158981696238187) false).map Grid.toRows)
private def box11132_12_gram10_left : Option (Grid 12) := box11132_12_gram10_leftRows.map Grid.ofRows
private theorem box11132_12_gram10_left_eq : splitChild? row11132Orientation.signs box11132_12_gram10_run0 0 0 4 7 (-158981696238187) false = box11132_12_gram10_left := by decide +kernel

private def box11132_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_12_gram10_run0 0 0 4 7 (-158981696238187) true).map Grid.toRows)
private def box11132_12_gram10_right : Option (Grid 12) := box11132_12_gram10_rightRows.map Grid.ofRows
private theorem box11132_12_gram10_right_eq : splitChild? row11132Orientation.signs box11132_12_gram10_run0 0 0 4 7 (-158981696238187) true = box11132_12_gram10_right := by decide +kernel

private def box11132_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_12_gram10_left.bind (run row11132Orientation.signs 9 0x84b9986484b998a786a7a974a67497648743))).map Grid.toRows)
private def box11132_12_gram11_run0 : Option (Grid 12) := box11132_12_gram11_run0Rows.map Grid.ofRows
private theorem box11132_12_gram11_run0_eq : (box11132_12_gram10_left.bind (run row11132Orientation.signs 9 0x84b9986484b998a786a7a974a67497648743)) = box11132_12_gram11_run0 := by decide +kernel

private theorem box11132_12_gram11_run : box11132_12_gram10_left.bind (run row11132Orientation.signs 9 0x84b9986484b998a786a7a974a67497648743) = box11132_12_gram11_run0 :=
  box11132_12_gram11_run0_eq

def box11132_12_gram11 : Tree 12 := .close 9 0x84b9986484b998a786a7a974a67497648743
private theorem box11132_12_gram11_checked : box11132_12_gram11.checkToFrom row11132Orientation.signs (fun _ => false) box11132_12_gram10_left = true :=
  Tree.checkToFrom_close_eq box11132_12_gram11_run (by decide +kernel)

private def box11132_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_12_gram10_right.bind (run row11132Orientation.signs 32 0xb18686b586a4b694b1848143b48265324280824084b985a953a8b49898a763a782b5a384a964b2438043536284b985a9b498b39898a765a7a974a674a37493749764))).map Grid.toRows)
private def box11132_12_gram12_run0 : Option (Grid 12) := box11132_12_gram12_run0Rows.map Grid.ofRows
private theorem box11132_12_gram12_run0_eq : (box11132_12_gram10_right.bind (run row11132Orientation.signs 32 0xb18686b586a4b694b1848143b48265324280824084b985a953a8b49898a763a782b5a384a964b2438043536284b985a9b498b39898a765a7a974a674a37493749764)) = box11132_12_gram12_run0 := by decide +kernel

private def box11132_12_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_12_gram12_run0.bind (run row11132Orientation.signs 1 0xb186))).map Grid.toRows)
private def box11132_12_gram12_run32 : Option (Grid 12) := box11132_12_gram12_run32Rows.map Grid.ofRows
private theorem box11132_12_gram12_run32_eq : (box11132_12_gram12_run0.bind (run row11132Orientation.signs 1 0xb186)) = box11132_12_gram12_run32 := by decide +kernel

private theorem box11132_12_gram12_run : box11132_12_gram10_right.bind (run row11132Orientation.signs 33 0xb18686b586a4b694b1848143b48265324280824084b985a953a8b49898a763a782b5a384a964b2438043536284b985a9b498b39898a765a7a974a674a37493749764) = box11132_12_gram12_run32 :=
  run_from_eq row11132Orientation.signs 32 1 0xb18686b586a4b694b1848143b48265324280824084b985a953a8b49898a763a782b5a384a964b2438043536284b985a9b498b39898a765a7a974a674a37493749764 box11132_12_gram12_run0_eq (box11132_12_gram12_run32_eq)

def box11132_12_gram12 : Tree 12 := .close 33 0xb18686b586a4b694b1848143b48265324280824084b985a953a8b49898a763a782b5a384a964b2438043536284b985a9b498b39898a765a7a974a674a37493749764
private theorem box11132_12_gram12_checked : box11132_12_gram12.checkToFrom row11132Orientation.signs (fun _ => false) box11132_12_gram10_right = true :=
  Tree.checkToFrom_close_eq box11132_12_gram12_run (by decide +kernel)

def box11132_12_gram10 : Tree 12 := .split 6 0x324084b998a7936487434031 4 7 (-158981696238187) box11132_12_gram11 box11132_12_gram12
private theorem box11132_12_gram10_checked : box11132_12_gram10.checkToFrom row11132Orientation.signs (fun _ => false) box11132_12_gram6_right = true :=
  Tree.checkToFrom_split_eq box11132_12_gram10_run box11132_12_gram10_left_eq box11132_12_gram10_right_eq box11132_12_gram11_checked box11132_12_gram12_checked

def box11132_12_gram6 : Tree 12 := .split 3 0xa964a6749764 3 4 (38004369574676) box11132_12_gram7 box11132_12_gram10
private theorem box11132_12_gram6_checked : box11132_12_gram6.checkToFrom row11132Orientation.signs (fun _ => false) box11132_12_gram5_left = true :=
  Tree.checkToFrom_split_eq box11132_12_gram6_run box11132_12_gram6_left_eq box11132_12_gram6_right_eq box11132_12_gram7_checked box11132_12_gram10_checked

private def box11132_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_12_gram5_right.bind (run row11132Orientation.signs 7 0x84b993b898a7a96486a7a6749764))).map Grid.toRows)
private def box11132_12_gram13_run0 : Option (Grid 12) := box11132_12_gram13_run0Rows.map Grid.ofRows
private theorem box11132_12_gram13_run0_eq : (box11132_12_gram5_right.bind (run row11132Orientation.signs 7 0x84b993b898a7a96486a7a6749764)) = box11132_12_gram13_run0 := by decide +kernel

private theorem box11132_12_gram13_run : box11132_12_gram5_right.bind (run row11132Orientation.signs 7 0x84b993b898a7a96486a7a6749764) = box11132_12_gram13_run0 :=
  box11132_12_gram13_run0_eq

private def box11132_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_12_gram13_run0 0 0 3 4 (38004369574676) false).map Grid.toRows)
private def box11132_12_gram13_left : Option (Grid 12) := box11132_12_gram13_leftRows.map Grid.ofRows
private theorem box11132_12_gram13_left_eq : splitChild? row11132Orientation.signs box11132_12_gram13_run0 0 0 3 4 (38004369574676) false = box11132_12_gram13_left := by decide +kernel

private def box11132_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_12_gram13_run0 0 0 3 4 (38004369574676) true).map Grid.toRows)
private def box11132_12_gram13_right : Option (Grid 12) := box11132_12_gram13_rightRows.map Grid.ofRows
private theorem box11132_12_gram13_right_eq : splitChild? row11132Orientation.signs box11132_12_gram13_run0 0 0 3 4 (38004369574676) true = box11132_12_gram13_right := by decide +kernel

private def box11132_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_12_gram13_left.bind (run row11132Orientation.signs 28 0xb386b694b394b38463848674b493b483874384b9b39493749864b49384b9b39886a793a7a3879864874384b998a786a78743864393416341))).map Grid.toRows)
private def box11132_12_gram14_run0 : Option (Grid 12) := box11132_12_gram14_run0Rows.map Grid.ofRows
private theorem box11132_12_gram14_run0_eq : (box11132_12_gram13_left.bind (run row11132Orientation.signs 28 0xb386b694b394b38463848674b493b483874384b9b39493749864b49384b9b39886a793a7a3879864874384b998a786a78743864393416341)) = box11132_12_gram14_run0 := by decide +kernel

private theorem box11132_12_gram14_run : box11132_12_gram13_left.bind (run row11132Orientation.signs 28 0xb386b694b394b38463848674b493b483874384b9b39493749864b49384b9b39886a793a7a3879864874384b998a786a78743864393416341) = box11132_12_gram14_run0 :=
  box11132_12_gram14_run0_eq

def box11132_12_gram14 : Tree 12 := .close 28 0xb386b694b394b38463848674b493b483874384b9b39493749864b49384b9b39886a793a7a3879864874384b998a786a78743864393416341
private theorem box11132_12_gram14_checked : box11132_12_gram14.checkToFrom row11132Orientation.signs (fun _ => false) box11132_12_gram13_left = true :=
  Tree.checkToFrom_close_eq box11132_12_gram14_run (by decide +kernel)

private def box11132_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_12_gram13_right.bind (run row11132Orientation.signs 5 0x93643240b38463844031))).map Grid.toRows)
private def box11132_12_gram15_run0 : Option (Grid 12) := box11132_12_gram15_run0Rows.map Grid.ofRows
private theorem box11132_12_gram15_run0_eq : (box11132_12_gram13_right.bind (run row11132Orientation.signs 5 0x93643240b38463844031)) = box11132_12_gram15_run0 := by decide +kernel

private theorem box11132_12_gram15_run : box11132_12_gram13_right.bind (run row11132Orientation.signs 5 0x93643240b38463844031) = box11132_12_gram15_run0 :=
  box11132_12_gram15_run0_eq

private def box11132_12_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_12_gram15_run0 0 0 4 7 (-139138154762005) false).map Grid.toRows)
private def box11132_12_gram15_left : Option (Grid 12) := box11132_12_gram15_leftRows.map Grid.ofRows
private theorem box11132_12_gram15_left_eq : splitChild? row11132Orientation.signs box11132_12_gram15_run0 0 0 4 7 (-139138154762005) false = box11132_12_gram15_left := by decide +kernel

private def box11132_12_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_12_gram15_run0 0 0 4 7 (-139138154762005) true).map Grid.toRows)
private def box11132_12_gram15_right : Option (Grid 12) := box11132_12_gram15_rightRows.map Grid.ofRows
private theorem box11132_12_gram15_right_eq : splitChild? row11132Orientation.signs box11132_12_gram15_run0 0 0 4 7 (-139138154762005) true = box11132_12_gram15_right := by decide +kernel

private def box11132_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_12_gram15_left.bind (run row11132Orientation.signs 17 0x84b9b482824084b998a782b5a964b243804384b985a9b498b39898a7a67497648743))).map Grid.toRows)
private def box11132_12_gram16_run0 : Option (Grid 12) := box11132_12_gram16_run0Rows.map Grid.ofRows
private theorem box11132_12_gram16_run0_eq : (box11132_12_gram15_left.bind (run row11132Orientation.signs 17 0x84b9b482824084b998a782b5a964b243804384b985a9b498b39898a7a67497648743)) = box11132_12_gram16_run0 := by decide +kernel

private theorem box11132_12_gram16_run : box11132_12_gram15_left.bind (run row11132Orientation.signs 17 0x84b9b482824084b998a782b5a964b243804384b985a9b498b39898a7a67497648743) = box11132_12_gram16_run0 :=
  box11132_12_gram16_run0_eq

def box11132_12_gram16 : Tree 12 := .close 17 0x84b9b482824084b998a782b5a964b243804384b985a9b498b39898a7a67497648743
private theorem box11132_12_gram16_checked : box11132_12_gram16.checkToFrom row11132Orientation.signs (fun _ => false) box11132_12_gram15_left = true :=
  Tree.checkToFrom_close_eq box11132_12_gram16_run (by decide +kernel)

private def box11132_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_12_gram15_right.bind (run row11132Orientation.signs 4 0x84b998a797648743))).map Grid.toRows)
private def box11132_12_gram17_run0 : Option (Grid 12) := box11132_12_gram17_run0Rows.map Grid.ofRows
private theorem box11132_12_gram17_run0_eq : (box11132_12_gram15_right.bind (run row11132Orientation.signs 4 0x84b998a797648743)) = box11132_12_gram17_run0 := by decide +kernel

private theorem box11132_12_gram17_run : box11132_12_gram15_right.bind (run row11132Orientation.signs 4 0x84b998a797648743) = box11132_12_gram17_run0 :=
  box11132_12_gram17_run0_eq

def box11132_12_gram17 : Tree 12 := .close 4 0x84b998a797648743
private theorem box11132_12_gram17_checked : box11132_12_gram17.checkToFrom row11132Orientation.signs (fun _ => false) box11132_12_gram15_right = true :=
  Tree.checkToFrom_close_eq box11132_12_gram17_run (by decide +kernel)

def box11132_12_gram15 : Tree 12 := .split 5 0x93643240b38463844031 4 7 (-139138154762005) box11132_12_gram16 box11132_12_gram17
private theorem box11132_12_gram15_checked : box11132_12_gram15.checkToFrom row11132Orientation.signs (fun _ => false) box11132_12_gram13_right = true :=
  Tree.checkToFrom_split_eq box11132_12_gram15_run box11132_12_gram15_left_eq box11132_12_gram15_right_eq box11132_12_gram16_checked box11132_12_gram17_checked

def box11132_12_gram13 : Tree 12 := .split 7 0x84b993b898a7a96486a7a6749764 3 4 (38004369574676) box11132_12_gram14 box11132_12_gram15
private theorem box11132_12_gram13_checked : box11132_12_gram13.checkToFrom row11132Orientation.signs (fun _ => false) box11132_12_gram5_right = true :=
  Tree.checkToFrom_split_eq box11132_12_gram13_run box11132_12_gram13_left_eq box11132_12_gram13_right_eq box11132_12_gram14_checked box11132_12_gram15_checked

def box11132_12_gram5 : Tree 12 := .split 1 0x8743 4 7 (-149059925500096) box11132_12_gram6 box11132_12_gram13
private theorem box11132_12_gram5_checked : box11132_12_gram5.checkToFrom row11132Orientation.signs (fun _ => false) box11132_12_gram4_left = true :=
  Tree.checkToFrom_split_eq box11132_12_gram5_run box11132_12_gram5_left_eq box11132_12_gram5_right_eq box11132_12_gram6_checked box11132_12_gram13_checked

private def box11132_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_12_gram4_right.bind (run row11132Orientation.signs 3 0x324087434031))).map Grid.toRows)
private def box11132_12_gram18_run0 : Option (Grid 12) := box11132_12_gram18_run0Rows.map Grid.ofRows
private theorem box11132_12_gram18_run0_eq : (box11132_12_gram4_right.bind (run row11132Orientation.signs 3 0x324087434031)) = box11132_12_gram18_run0 := by decide +kernel

private theorem box11132_12_gram18_run : box11132_12_gram4_right.bind (run row11132Orientation.signs 3 0x324087434031) = box11132_12_gram18_run0 :=
  box11132_12_gram18_run0_eq

private def box11132_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_12_gram18_run0 0 0 4 7 (-149059925500096) false).map Grid.toRows)
private def box11132_12_gram18_left : Option (Grid 12) := box11132_12_gram18_leftRows.map Grid.ofRows
private theorem box11132_12_gram18_left_eq : splitChild? row11132Orientation.signs box11132_12_gram18_run0 0 0 4 7 (-149059925500096) false = box11132_12_gram18_left := by decide +kernel

private def box11132_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_12_gram18_run0 0 0 4 7 (-149059925500096) true).map Grid.toRows)
private def box11132_12_gram18_right : Option (Grid 12) := box11132_12_gram18_rightRows.map Grid.ofRows
private theorem box11132_12_gram18_right_eq : splitChild? row11132Orientation.signs box11132_12_gram18_run0 0 0 4 7 (-149059925500096) true = box11132_12_gram18_right := by decide +kernel

private def box11132_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_12_gram18_left.bind (run row11132Orientation.signs 32 0x84b9b482824084b982b59864b24384b985a9b498b398986484b9986484b9986484b9986484b9986484b9986484b9986484b9986484b998a7a964936486a7a67493749764807387437043))).map Grid.toRows)
private def box11132_12_gram19_run0 : Option (Grid 12) := box11132_12_gram19_run0Rows.map Grid.ofRows
private theorem box11132_12_gram19_run0_eq : (box11132_12_gram18_left.bind (run row11132Orientation.signs 32 0x84b9b482824084b982b59864b24384b985a9b498b398986484b9986484b9986484b9986484b9986484b9986484b9986484b9986484b998a7a964936486a7a67493749764807387437043)) = box11132_12_gram19_run0 := by decide +kernel

private def box11132_12_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_12_gram19_run0.bind (run row11132Orientation.signs 5 0x84b9b482824084b982b5))).map Grid.toRows)
private def box11132_12_gram19_run32 : Option (Grid 12) := box11132_12_gram19_run32Rows.map Grid.ofRows
private theorem box11132_12_gram19_run32_eq : (box11132_12_gram19_run0.bind (run row11132Orientation.signs 5 0x84b9b482824084b982b5)) = box11132_12_gram19_run32 := by decide +kernel

private theorem box11132_12_gram19_run : box11132_12_gram18_left.bind (run row11132Orientation.signs 37 0x84b9b482824084b982b59864b24384b985a9b498b398986484b9986484b9986484b9986484b9986484b9986484b9986484b9986484b998a7a964936486a7a67493749764807387437043) = box11132_12_gram19_run32 :=
  run_from_eq row11132Orientation.signs 32 5 0x84b9b482824084b982b59864b24384b985a9b498b398986484b9986484b9986484b9986484b9986484b9986484b9986484b9986484b998a7a964936486a7a67493749764807387437043 box11132_12_gram19_run0_eq (box11132_12_gram19_run32_eq)

def box11132_12_gram19 : Tree 12 := .close 37 0x84b9b482824084b982b59864b24384b985a9b498b398986484b9986484b9986484b9986484b9986484b9986484b9986484b9986484b998a7a964936486a7a67493749764807387437043
private theorem box11132_12_gram19_checked : box11132_12_gram19.checkToFrom row11132Orientation.signs (fun _ => false) box11132_12_gram18_left = true :=
  Tree.checkToFrom_close_eq box11132_12_gram19_run (by decide +kernel)

private def box11132_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_12_gram18_right.bind (run row11132Orientation.signs 10 0x84b993b898a763a7a964a36486a765a7a6749764))).map Grid.toRows)
private def box11132_12_gram20_run0 : Option (Grid 12) := box11132_12_gram20_run0Rows.map Grid.ofRows
private theorem box11132_12_gram20_run0_eq : (box11132_12_gram18_right.bind (run row11132Orientation.signs 10 0x84b993b898a763a7a964a36486a765a7a6749764)) = box11132_12_gram20_run0 := by decide +kernel

private theorem box11132_12_gram20_run : box11132_12_gram18_right.bind (run row11132Orientation.signs 10 0x84b993b898a763a7a964a36486a765a7a6749764) = box11132_12_gram20_run0 :=
  box11132_12_gram20_run0_eq

private def box11132_12_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_12_gram20_run0 0 0 3 4 (60836785755112) false).map Grid.toRows)
private def box11132_12_gram20_left : Option (Grid 12) := box11132_12_gram20_leftRows.map Grid.ofRows
private theorem box11132_12_gram20_left_eq : splitChild? row11132Orientation.signs box11132_12_gram20_run0 0 0 3 4 (60836785755112) false = box11132_12_gram20_left := by decide +kernel

private def box11132_12_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_12_gram20_run0 0 0 3 4 (60836785755112) true).map Grid.toRows)
private def box11132_12_gram20_right : Option (Grid 12) := box11132_12_gram20_rightRows.map Grid.ofRows
private theorem box11132_12_gram20_right_eq : splitChild? row11132Orientation.signs box11132_12_gram20_run0 0 0 3 4 (60836785755112) true = box11132_12_gram20_right := by decide +kernel

private def box11132_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_12_gram20_left.bind (run row11132Orientation.signs 4 0x9364324063844031))).map Grid.toRows)
private def box11132_12_gram21_run0 : Option (Grid 12) := box11132_12_gram21_run0Rows.map Grid.ofRows
private theorem box11132_12_gram21_run0_eq : (box11132_12_gram20_left.bind (run row11132Orientation.signs 4 0x9364324063844031)) = box11132_12_gram21_run0 := by decide +kernel

private theorem box11132_12_gram21_run : box11132_12_gram20_left.bind (run row11132Orientation.signs 4 0x9364324063844031) = box11132_12_gram21_run0 :=
  box11132_12_gram21_run0_eq

private def box11132_12_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_12_gram21_run0 0 0 4 7 (-139138154762005) false).map Grid.toRows)
private def box11132_12_gram21_left : Option (Grid 12) := box11132_12_gram21_leftRows.map Grid.ofRows
private theorem box11132_12_gram21_left_eq : splitChild? row11132Orientation.signs box11132_12_gram21_run0 0 0 4 7 (-139138154762005) false = box11132_12_gram21_left := by decide +kernel

private def box11132_12_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11132Orientation.signs box11132_12_gram21_run0 0 0 4 7 (-139138154762005) true).map Grid.toRows)
private def box11132_12_gram21_right : Option (Grid 12) := box11132_12_gram21_rightRows.map Grid.ofRows
private theorem box11132_12_gram21_right_eq : splitChild? row11132Orientation.signs box11132_12_gram21_run0 0 0 4 7 (-139138154762005) true = box11132_12_gram21_right := by decide +kernel

private def box11132_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_12_gram21_left.bind (run row11132Orientation.signs 32 0x86b586b486a485a4b694b643b482b342653254324280824084b953a8b498b39898a782b5a3846384a964b2438043536284b985a9b498b39898a786a7a674a37497648743))).map Grid.toRows)
private def box11132_12_gram22_run0 : Option (Grid 12) := box11132_12_gram22_run0Rows.map Grid.ofRows
private theorem box11132_12_gram22_run0_eq : (box11132_12_gram21_left.bind (run row11132Orientation.signs 32 0x86b586b486a485a4b694b643b482b342653254324280824084b953a8b498b39898a782b5a3846384a964b2438043536284b985a9b498b39898a786a7a674a37497648743)) = box11132_12_gram22_run0 := by decide +kernel

private def box11132_12_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_12_gram22_run0.bind (run row11132Orientation.signs 2 0x86b586b4))).map Grid.toRows)
private def box11132_12_gram22_run32 : Option (Grid 12) := box11132_12_gram22_run32Rows.map Grid.ofRows
private theorem box11132_12_gram22_run32_eq : (box11132_12_gram22_run0.bind (run row11132Orientation.signs 2 0x86b586b4)) = box11132_12_gram22_run32 := by decide +kernel

private theorem box11132_12_gram22_run : box11132_12_gram21_left.bind (run row11132Orientation.signs 34 0x86b586b486a485a4b694b643b482b342653254324280824084b953a8b498b39898a782b5a3846384a964b2438043536284b985a9b498b39898a786a7a674a37497648743) = box11132_12_gram22_run32 :=
  run_from_eq row11132Orientation.signs 32 2 0x86b586b486a485a4b694b643b482b342653254324280824084b953a8b498b39898a782b5a3846384a964b2438043536284b985a9b498b39898a786a7a674a37497648743 box11132_12_gram22_run0_eq (box11132_12_gram22_run32_eq)

def box11132_12_gram22 : Tree 12 := .close 34 0x86b586b486a485a4b694b643b482b342653254324280824084b953a8b498b39898a782b5a3846384a964b2438043536284b985a9b498b39898a786a7a674a37497648743
private theorem box11132_12_gram22_checked : box11132_12_gram22.checkToFrom row11132Orientation.signs (fun _ => false) box11132_12_gram21_left = true :=
  Tree.checkToFrom_close_eq box11132_12_gram22_run (by decide +kernel)

private def box11132_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_12_gram21_right.bind (run row11132Orientation.signs 29 0xb38686b5b694b394b48265324280824084b953a8b498b39898a793a782b5a3846384a964b2438043536284b985a9b498b39898a786a7a6749764))).map Grid.toRows)
private def box11132_12_gram23_run0 : Option (Grid 12) := box11132_12_gram23_run0Rows.map Grid.ofRows
private theorem box11132_12_gram23_run0_eq : (box11132_12_gram21_right.bind (run row11132Orientation.signs 29 0xb38686b5b694b394b48265324280824084b953a8b498b39898a793a782b5a3846384a964b2438043536284b985a9b498b39898a786a7a6749764)) = box11132_12_gram23_run0 := by decide +kernel

private theorem box11132_12_gram23_run : box11132_12_gram21_right.bind (run row11132Orientation.signs 29 0xb38686b5b694b394b48265324280824084b953a8b498b39898a793a782b5a3846384a964b2438043536284b985a9b498b39898a786a7a6749764) = box11132_12_gram23_run0 :=
  box11132_12_gram23_run0_eq

def box11132_12_gram23 : Tree 12 := .close 29 0xb38686b5b694b394b48265324280824084b953a8b498b39898a793a782b5a3846384a964b2438043536284b985a9b498b39898a786a7a6749764
private theorem box11132_12_gram23_checked : box11132_12_gram23.checkToFrom row11132Orientation.signs (fun _ => false) box11132_12_gram21_right = true :=
  Tree.checkToFrom_close_eq box11132_12_gram23_run (by decide +kernel)

def box11132_12_gram21 : Tree 12 := .split 4 0x9364324063844031 4 7 (-139138154762005) box11132_12_gram22 box11132_12_gram23
private theorem box11132_12_gram21_checked : box11132_12_gram21.checkToFrom row11132Orientation.signs (fun _ => false) box11132_12_gram20_left = true :=
  Tree.checkToFrom_split_eq box11132_12_gram21_run box11132_12_gram21_left_eq box11132_12_gram21_right_eq box11132_12_gram22_checked box11132_12_gram23_checked

private def box11132_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_12_gram20_right.bind (run row11132Orientation.signs 32 0xb18686a461a4b694b184a18461848143b482824084b9b49898648643b2438043b482824084b9b498b39863a782b59864a36493648643b2438043324084b985a9b498b39898a763a7b3849384a364936487434031))).map Grid.toRows)
private def box11132_12_gram24_run0 : Option (Grid 12) := box11132_12_gram24_run0Rows.map Grid.ofRows
private theorem box11132_12_gram24_run0_eq : (box11132_12_gram20_right.bind (run row11132Orientation.signs 32 0xb18686a461a4b694b184a18461848143b482824084b9b49898648643b2438043b482824084b9b498b39863a782b59864a36493648643b2438043324084b985a9b498b39898a763a7b3849384a364936487434031)) = box11132_12_gram24_run0 := by decide +kernel

private def box11132_12_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_12_gram24_run0.bind (run row11132Orientation.signs 10 0xb18686a461a4b694b184a18461848143b4828240))).map Grid.toRows)
private def box11132_12_gram24_run32 : Option (Grid 12) := box11132_12_gram24_run32Rows.map Grid.ofRows
private theorem box11132_12_gram24_run32_eq : (box11132_12_gram24_run0.bind (run row11132Orientation.signs 10 0xb18686a461a4b694b184a18461848143b4828240)) = box11132_12_gram24_run32 := by decide +kernel

private theorem box11132_12_gram24_run : box11132_12_gram20_right.bind (run row11132Orientation.signs 42 0xb18686a461a4b694b184a18461848143b482824084b9b49898648643b2438043b482824084b9b498b39863a782b59864a36493648643b2438043324084b985a9b498b39898a763a7b3849384a364936487434031) = box11132_12_gram24_run32 :=
  run_from_eq row11132Orientation.signs 32 10 0xb18686a461a4b694b184a18461848143b482824084b9b49898648643b2438043b482824084b9b498b39863a782b59864a36493648643b2438043324084b985a9b498b39898a763a7b3849384a364936487434031 box11132_12_gram24_run0_eq (box11132_12_gram24_run32_eq)

def box11132_12_gram24 : Tree 12 := .close 42 0xb18686a461a4b694b184a18461848143b482824084b9b49898648643b2438043b482824084b9b498b39863a782b59864a36493648643b2438043324084b985a9b498b39898a763a7b3849384a364936487434031
private theorem box11132_12_gram24_checked : box11132_12_gram24.checkToFrom row11132Orientation.signs (fun _ => false) box11132_12_gram20_right = true :=
  Tree.checkToFrom_close_eq box11132_12_gram24_run (by decide +kernel)

def box11132_12_gram20 : Tree 12 := .split 10 0x84b993b898a763a7a964a36486a765a7a6749764 3 4 (60836785755112) box11132_12_gram21 box11132_12_gram24
private theorem box11132_12_gram20_checked : box11132_12_gram20.checkToFrom row11132Orientation.signs (fun _ => false) box11132_12_gram18_right = true :=
  Tree.checkToFrom_split_eq box11132_12_gram20_run box11132_12_gram20_left_eq box11132_12_gram20_right_eq box11132_12_gram21_checked box11132_12_gram24_checked

def box11132_12_gram18 : Tree 12 := .split 3 0x324087434031 4 7 (-149059925500096) box11132_12_gram19 box11132_12_gram20
private theorem box11132_12_gram18_checked : box11132_12_gram18.checkToFrom row11132Orientation.signs (fun _ => false) box11132_12_gram4_right = true :=
  Tree.checkToFrom_split_eq box11132_12_gram18_run box11132_12_gram18_left_eq box11132_12_gram18_right_eq box11132_12_gram19_checked box11132_12_gram20_checked

def box11132_12_gram4 : Tree 12 := .split 0 0x0 3 4 (49420577664894) box11132_12_gram5 box11132_12_gram18
private theorem box11132_12_gram4_checked : box11132_12_gram4.checkToFrom row11132Orientation.signs (fun _ => false) box11132_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box11132_12_gram4_run box11132_12_gram4_left_eq box11132_12_gram4_right_eq box11132_12_gram5_checked box11132_12_gram18_checked

def box11132_12_gram2 : Tree 12 := .split 0 0x0 4 7 (-168903466976277) box11132_12_gram3 box11132_12_gram4
private theorem box11132_12_gram2_checked : box11132_12_gram2.checkToFrom row11132Orientation.signs (fun _ => false) box11132_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box11132_12_gram2_run box11132_12_gram2_left_eq box11132_12_gram2_right_eq box11132_12_gram3_checked box11132_12_gram4_checked

private def box11132_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_12_gram1_right.bind (run row11132Orientation.signs 32 0xb694b684b493b482b352824084b953a8b39886a793a782b5a6749374a96498649764748380738563a643b243704353626532324084b9b498b39898a786a793a763a763a4a674a964976474838473a6434031743053a963a753a743a7a387b384a67493747483874370434031))).map Grid.toRows)
private def box11132_12_gram25_run0 : Option (Grid 12) := box11132_12_gram25_run0Rows.map Grid.ofRows
private theorem box11132_12_gram25_run0_eq : (box11132_12_gram1_right.bind (run row11132Orientation.signs 32 0xb694b684b493b482b352824084b953a8b39886a793a782b5a6749374a96498649764748380738563a643b243704353626532324084b9b498b39898a786a793a763a763a4a674a964976474838473a6434031743053a963a753a743a7a387b384a67493747483874370434031)) = box11132_12_gram25_run0 := by decide +kernel

private def box11132_12_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11132_12_gram25_run0.bind (run row11132Orientation.signs 22 0xb694b684b493b482b352824084b953a8b39886a793a782b5a6749374a96498649764748380738563a643b243))).map Grid.toRows)
private def box11132_12_gram25_run32 : Option (Grid 12) := box11132_12_gram25_run32Rows.map Grid.ofRows
private theorem box11132_12_gram25_run32_eq : (box11132_12_gram25_run0.bind (run row11132Orientation.signs 22 0xb694b684b493b482b352824084b953a8b39886a793a782b5a6749374a96498649764748380738563a643b243)) = box11132_12_gram25_run32 := by decide +kernel

private theorem box11132_12_gram25_run : box11132_12_gram1_right.bind (run row11132Orientation.signs 54 0xb694b684b493b482b352824084b953a8b39886a793a782b5a6749374a96498649764748380738563a643b243704353626532324084b9b498b39898a786a793a763a763a4a674a964976474838473a6434031743053a963a753a743a7a387b384a67493747483874370434031) = box11132_12_gram25_run32 :=
  run_from_eq row11132Orientation.signs 32 22 0xb694b684b493b482b352824084b953a8b39886a793a782b5a6749374a96498649764748380738563a643b243704353626532324084b9b498b39898a786a793a763a763a4a674a964976474838473a6434031743053a963a753a743a7a387b384a67493747483874370434031 box11132_12_gram25_run0_eq (box11132_12_gram25_run32_eq)

def box11132_12_gram25 : Tree 12 := .close 54 0xb694b684b493b482b352824084b953a8b39886a793a782b5a6749374a96498649764748380738563a643b243704353626532324084b9b498b39898a786a793a763a763a4a674a964976474838473a6434031743053a963a753a743a7a387b384a67493747483874370434031
private theorem box11132_12_gram25_checked : box11132_12_gram25.checkToFrom row11132Orientation.signs (fun _ => false) box11132_12_gram1_right = true :=
  Tree.checkToFrom_close_eq box11132_12_gram25_run (by decide +kernel)

def box11132_12_gram1 : Tree 12 := .split 1 0x4371 3 4 (72252993845331) box11132_12_gram2 box11132_12_gram25
theorem box11132_12_gram1_checked : box11132_12_gram1.checkToFrom row11132Orientation.signs (fun _ => false) box11132_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box11132_12_gram1_run box11132_12_gram1_left_eq box11132_12_gram1_right_eq box11132_12_gram2_checked box11132_12_gram25_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
