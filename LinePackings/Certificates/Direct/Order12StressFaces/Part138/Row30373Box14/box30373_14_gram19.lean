module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Box14.Bounds

/-! # Gram checks for row 30373 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30373_14_gram19_run : box30373_14_gram18_left.bind (run row30373Orientation.signs 0 0x0) = box30373_14_gram18_left :=
  run_from_zero row30373Orientation.signs 0 box30373_14_gram18_left

private def box30373_14_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_14_gram18_left 0 0 0 9 (169399099038906) false).map Grid.toRows)
private def box30373_14_gram19_left : Option (Grid 12) := box30373_14_gram19_leftRows.map Grid.ofRows
private theorem box30373_14_gram19_left_eq : splitChild? row30373Orientation.signs box30373_14_gram18_left 0 0 0 9 (169399099038906) false = box30373_14_gram19_left := by decide +kernel

private def box30373_14_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_14_gram18_left 0 0 0 9 (169399099038906) true).map Grid.toRows)
private def box30373_14_gram19_right : Option (Grid 12) := box30373_14_gram19_rightRows.map Grid.ofRows
private theorem box30373_14_gram19_right_eq : splitChild? row30373Orientation.signs box30373_14_gram18_left 0 0 0 9 (169399099038906) true = box30373_14_gram19_right := by decide +kernel

private theorem box30373_14_gram20_run : box30373_14_gram19_left.bind (run row30373Orientation.signs 0 0x0) = box30373_14_gram19_left :=
  run_from_zero row30373Orientation.signs 0 box30373_14_gram19_left

private def box30373_14_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_14_gram19_left 0 0 0 5 (65712092896637) false).map Grid.toRows)
private def box30373_14_gram20_left : Option (Grid 12) := box30373_14_gram20_leftRows.map Grid.ofRows
private theorem box30373_14_gram20_left_eq : splitChild? row30373Orientation.signs box30373_14_gram19_left 0 0 0 5 (65712092896637) false = box30373_14_gram20_left := by decide +kernel

private def box30373_14_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_14_gram19_left 0 0 0 5 (65712092896637) true).map Grid.toRows)
private def box30373_14_gram20_right : Option (Grid 12) := box30373_14_gram20_rightRows.map Grid.ofRows
private theorem box30373_14_gram20_right_eq : splitChild? row30373Orientation.signs box30373_14_gram19_left 0 0 0 5 (65712092896637) true = box30373_14_gram20_right := by decide +kernel

private def box30373_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram20_left.bind (run row30373Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30373_14_gram21_run0 : Option (Grid 12) := box30373_14_gram21_run0Rows.map Grid.ofRows
private theorem box30373_14_gram21_run0_eq : (box30373_14_gram20_left.bind (run row30373Orientation.signs 1 0x2150)) = box30373_14_gram21_run0 := by decide +kernel

private theorem box30373_14_gram21_run : box30373_14_gram20_left.bind (run row30373Orientation.signs 1 0x2150) = box30373_14_gram21_run0 :=
  box30373_14_gram21_run0_eq

def box30373_14_gram21 : Tree 12 := .close 1 0x2150
private theorem box30373_14_gram21_checked : box30373_14_gram21.checkToFrom row30373Orientation.signs (fun _ => false) box30373_14_gram20_left = true :=
  Tree.checkToFrom_close_eq box30373_14_gram21_run (by decide +kernel)

private def box30373_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram20_right.bind (run row30373Orientation.signs 8 0x71808210705370859853805321509530))).map Grid.toRows)
private def box30373_14_gram22_run0 : Option (Grid 12) := box30373_14_gram22_run0Rows.map Grid.ofRows
private theorem box30373_14_gram22_run0_eq : (box30373_14_gram20_right.bind (run row30373Orientation.signs 8 0x71808210705370859853805321509530)) = box30373_14_gram22_run0 := by decide +kernel

private theorem box30373_14_gram22_run : box30373_14_gram20_right.bind (run row30373Orientation.signs 8 0x71808210705370859853805321509530) = box30373_14_gram22_run0 :=
  box30373_14_gram22_run0_eq

private def box30373_14_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_14_gram22_run0 0 0 0 9 (149433937687106) false).map Grid.toRows)
private def box30373_14_gram22_left : Option (Grid 12) := box30373_14_gram22_leftRows.map Grid.ofRows
private theorem box30373_14_gram22_left_eq : splitChild? row30373Orientation.signs box30373_14_gram22_run0 0 0 0 9 (149433937687106) false = box30373_14_gram22_left := by decide +kernel

private def box30373_14_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_14_gram22_run0 0 0 0 9 (149433937687106) true).map Grid.toRows)
private def box30373_14_gram22_right : Option (Grid 12) := box30373_14_gram22_rightRows.map Grid.ofRows
private theorem box30373_14_gram22_right_eq : splitChild? row30373Orientation.signs box30373_14_gram22_run0 0 0 0 9 (149433937687106) true = box30373_14_gram22_right := by decide +kernel

private def box30373_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram22_left.bind (run row30373Orientation.signs 2 0x91809870))).map Grid.toRows)
private def box30373_14_gram23_run0 : Option (Grid 12) := box30373_14_gram23_run0Rows.map Grid.ofRows
private theorem box30373_14_gram23_run0_eq : (box30373_14_gram22_left.bind (run row30373Orientation.signs 2 0x91809870)) = box30373_14_gram23_run0 := by decide +kernel

private theorem box30373_14_gram23_run : box30373_14_gram22_left.bind (run row30373Orientation.signs 2 0x91809870) = box30373_14_gram23_run0 :=
  box30373_14_gram23_run0_eq

private def box30373_14_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_14_gram23_run0 0 0 0 5 (84178958215600) false).map Grid.toRows)
private def box30373_14_gram23_left : Option (Grid 12) := box30373_14_gram23_leftRows.map Grid.ofRows
private theorem box30373_14_gram23_left_eq : splitChild? row30373Orientation.signs box30373_14_gram23_run0 0 0 0 5 (84178958215600) false = box30373_14_gram23_left := by decide +kernel

private def box30373_14_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_14_gram23_run0 0 0 0 5 (84178958215600) true).map Grid.toRows)
private def box30373_14_gram23_right : Option (Grid 12) := box30373_14_gram23_rightRows.map Grid.ofRows
private theorem box30373_14_gram23_right_eq : splitChild? row30373Orientation.signs box30373_14_gram23_run0 0 0 0 5 (84178958215600) true = box30373_14_gram23_right := by decide +kernel

private def box30373_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram23_left.bind (run row30373Orientation.signs 10 0x3120321032753150723070533190915021509530))).map Grid.toRows)
private def box30373_14_gram24_run0 : Option (Grid 12) := box30373_14_gram24_run0Rows.map Grid.ofRows
private theorem box30373_14_gram24_run0_eq : (box30373_14_gram23_left.bind (run row30373Orientation.signs 10 0x3120321032753150723070533190915021509530)) = box30373_14_gram24_run0 := by decide +kernel

private theorem box30373_14_gram24_run : box30373_14_gram23_left.bind (run row30373Orientation.signs 10 0x3120321032753150723070533190915021509530) = box30373_14_gram24_run0 :=
  box30373_14_gram24_run0_eq

def box30373_14_gram24 : Tree 12 := .close 10 0x3120321032753150723070533190915021509530
private theorem box30373_14_gram24_checked : box30373_14_gram24.checkToFrom row30373Orientation.signs (fun _ => false) box30373_14_gram23_left = true :=
  Tree.checkToFrom_close_eq box30373_14_gram24_run (by decide +kernel)

private def box30373_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram23_right.bind (run row30373Orientation.signs 16 0x95329230728582533250315084103210b1978053705340515490319091509530))).map Grid.toRows)
private def box30373_14_gram25_run0 : Option (Grid 12) := box30373_14_gram25_run0Rows.map Grid.ofRows
private theorem box30373_14_gram25_run0_eq : (box30373_14_gram23_right.bind (run row30373Orientation.signs 16 0x95329230728582533250315084103210b1978053705340515490319091509530)) = box30373_14_gram25_run0 := by decide +kernel

private theorem box30373_14_gram25_run : box30373_14_gram23_right.bind (run row30373Orientation.signs 16 0x95329230728582533250315084103210b1978053705340515490319091509530) = box30373_14_gram25_run0 :=
  box30373_14_gram25_run0_eq

private def box30373_14_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_14_gram25_run0 0 0 0 9 (139451357011206) false).map Grid.toRows)
private def box30373_14_gram25_left : Option (Grid 12) := box30373_14_gram25_leftRows.map Grid.ofRows
private theorem box30373_14_gram25_left_eq : splitChild? row30373Orientation.signs box30373_14_gram25_run0 0 0 0 9 (139451357011206) false = box30373_14_gram25_left := by decide +kernel

private def box30373_14_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_14_gram25_run0 0 0 0 9 (139451357011206) true).map Grid.toRows)
private def box30373_14_gram25_right : Option (Grid 12) := box30373_14_gram25_rightRows.map Grid.ofRows
private theorem box30373_14_gram25_right_eq : splitChild? row30373Orientation.signs box30373_14_gram25_run0 0 0 0 9 (139451357011206) true = box30373_14_gram25_right := by decide +kernel

private def box30373_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram25_left.bind (run row30373Orientation.signs 7 0xa983a37284904390985340515490))).map Grid.toRows)
private def box30373_14_gram26_run0 : Option (Grid 12) := box30373_14_gram26_run0Rows.map Grid.ofRows
private theorem box30373_14_gram26_run0_eq : (box30373_14_gram25_left.bind (run row30373Orientation.signs 7 0xa983a37284904390985340515490)) = box30373_14_gram26_run0 := by decide +kernel

private theorem box30373_14_gram26_run : box30373_14_gram25_left.bind (run row30373Orientation.signs 7 0xa983a37284904390985340515490) = box30373_14_gram26_run0 :=
  box30373_14_gram26_run0_eq

private def box30373_14_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_14_gram26_run0 0 0 0 5 (93412390875082) false).map Grid.toRows)
private def box30373_14_gram26_left : Option (Grid 12) := box30373_14_gram26_leftRows.map Grid.ofRows
private theorem box30373_14_gram26_left_eq : splitChild? row30373Orientation.signs box30373_14_gram26_run0 0 0 0 5 (93412390875082) false = box30373_14_gram26_left := by decide +kernel

private def box30373_14_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_14_gram26_run0 0 0 0 5 (93412390875082) true).map Grid.toRows)
private def box30373_14_gram26_right : Option (Grid 12) := box30373_14_gram26_rightRows.map Grid.ofRows
private theorem box30373_14_gram26_right_eq : splitChild? row30373Orientation.signs box30373_14_gram26_run0 0 0 0 5 (93412390875082) true = box30373_14_gram26_right := by decide +kernel

private def box30373_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram26_left.bind (run row30373Orientation.signs 32 0x21a7a2b6b2a6a194a972ba62a942ba71a271b780b180b297b097a2b6a194a972a942ba71b780b180b097a2b6a17474929732ba80b780718081509230913071302130b297b0977285a084978398539253825380537053a081425140514231549032508150315021509530))).map Grid.toRows)
private def box30373_14_gram27_run0 : Option (Grid 12) := box30373_14_gram27_run0Rows.map Grid.ofRows
private theorem box30373_14_gram27_run0_eq : (box30373_14_gram26_left.bind (run row30373Orientation.signs 32 0x21a7a2b6b2a6a194a972ba62a942ba71a271b780b180b297b097a2b6a194a972a942ba71b780b180b097a2b6a17474929732ba80b780718081509230913071302130b297b0977285a084978398539253825380537053a081425140514231549032508150315021509530)) = box30373_14_gram27_run0 := by decide +kernel

private def box30373_14_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram27_run0.bind (run row30373Orientation.signs 21 0x21a7a2b6b2a6a194a972ba62a942ba71a271b780b180b297b097a2b6a194a972a942ba71b780b180b097))).map Grid.toRows)
private def box30373_14_gram27_run32 : Option (Grid 12) := box30373_14_gram27_run32Rows.map Grid.ofRows
private theorem box30373_14_gram27_run32_eq : (box30373_14_gram27_run0.bind (run row30373Orientation.signs 21 0x21a7a2b6b2a6a194a972ba62a942ba71a271b780b180b297b097a2b6a194a972a942ba71b780b180b097)) = box30373_14_gram27_run32 := by decide +kernel

private theorem box30373_14_gram27_run : box30373_14_gram26_left.bind (run row30373Orientation.signs 53 0x21a7a2b6b2a6a194a972ba62a942ba71a271b780b180b297b097a2b6a194a972a942ba71b780b180b097a2b6a17474929732ba80b780718081509230913071302130b297b0977285a084978398539253825380537053a081425140514231549032508150315021509530) = box30373_14_gram27_run32 :=
  run_from_eq row30373Orientation.signs 32 21 0x21a7a2b6b2a6a194a972ba62a942ba71a271b780b180b297b097a2b6a194a972a942ba71b780b180b097a2b6a17474929732ba80b780718081509230913071302130b297b0977285a084978398539253825380537053a081425140514231549032508150315021509530 box30373_14_gram27_run0_eq (box30373_14_gram27_run32_eq)

def box30373_14_gram27 : Tree 12 := .close 53 0x21a7a2b6b2a6a194a972ba62a942ba71a271b780b180b297b097a2b6a194a972a942ba71b780b180b097a2b6a17474929732ba80b780718081509230913071302130b297b0977285a084978398539253825380537053a081425140514231549032508150315021509530
private theorem box30373_14_gram27_checked : box30373_14_gram27.checkToFrom row30373Orientation.signs (fun _ => false) box30373_14_gram26_left = true :=
  Tree.checkToFrom_close_eq box30373_14_gram27_run (by decide +kernel)

private def box30373_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram26_right.bind (run row30373Orientation.signs 32 0x21a7a2b6b2a6a194a972a172ba62a942ba71a271b180a2b6a194a972b172a942ba71b780b297b097a2b67285a1848490ba80b780b180718081509130b297b097a0849783985392538253715380537053a081405142315490925032508150315021509530))).map Grid.toRows)
private def box30373_14_gram28_run0 : Option (Grid 12) := box30373_14_gram28_run0Rows.map Grid.ofRows
private theorem box30373_14_gram28_run0_eq : (box30373_14_gram26_right.bind (run row30373Orientation.signs 32 0x21a7a2b6b2a6a194a972a172ba62a942ba71a271b180a2b6a194a972b172a942ba71b780b297b097a2b67285a1848490ba80b780b180718081509130b297b097a0849783985392538253715380537053a081405142315490925032508150315021509530)) = box30373_14_gram28_run0 := by decide +kernel

private def box30373_14_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram28_run0.bind (run row30373Orientation.signs 18 0x21a7a2b6b2a6a194a972a172ba62a942ba71a271b180a2b6a194a972b172a942ba71b780))).map Grid.toRows)
private def box30373_14_gram28_run32 : Option (Grid 12) := box30373_14_gram28_run32Rows.map Grid.ofRows
private theorem box30373_14_gram28_run32_eq : (box30373_14_gram28_run0.bind (run row30373Orientation.signs 18 0x21a7a2b6b2a6a194a972a172ba62a942ba71a271b180a2b6a194a972b172a942ba71b780)) = box30373_14_gram28_run32 := by decide +kernel

private theorem box30373_14_gram28_run : box30373_14_gram26_right.bind (run row30373Orientation.signs 50 0x21a7a2b6b2a6a194a972a172ba62a942ba71a271b180a2b6a194a972b172a942ba71b780b297b097a2b67285a1848490ba80b780b180718081509130b297b097a0849783985392538253715380537053a081405142315490925032508150315021509530) = box30373_14_gram28_run32 :=
  run_from_eq row30373Orientation.signs 32 18 0x21a7a2b6b2a6a194a972a172ba62a942ba71a271b180a2b6a194a972b172a942ba71b780b297b097a2b67285a1848490ba80b780b180718081509130b297b097a0849783985392538253715380537053a081405142315490925032508150315021509530 box30373_14_gram28_run0_eq (box30373_14_gram28_run32_eq)

def box30373_14_gram28 : Tree 12 := .close 50 0x21a7a2b6b2a6a194a972a172ba62a942ba71a271b180a2b6a194a972b172a942ba71b780b297b097a2b67285a1848490ba80b780b180718081509130b297b097a0849783985392538253715380537053a081405142315490925032508150315021509530
private theorem box30373_14_gram28_checked : box30373_14_gram28.checkToFrom row30373Orientation.signs (fun _ => false) box30373_14_gram26_right = true :=
  Tree.checkToFrom_close_eq box30373_14_gram28_run (by decide +kernel)

def box30373_14_gram26 : Tree 12 := .split 7 0xa983a37284904390985340515490 0 5 (93412390875082) box30373_14_gram27 box30373_14_gram28
private theorem box30373_14_gram26_checked : box30373_14_gram26.checkToFrom row30373Orientation.signs (fun _ => false) box30373_14_gram25_left = true :=
  Tree.checkToFrom_split_eq box30373_14_gram26_run box30373_14_gram26_left_eq box30373_14_gram26_right_eq box30373_14_gram27_checked box30373_14_gram28_checked

private def box30373_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram25_right.bind (run row30373Orientation.signs 32 0xb097a2b6a372a072a081ba80b780a2b6a194a972a072a081ba80a2b6a194a983a972a372a072a081ba80a2b6a194a983a972a372a072a081ba80a2b6a194a983a972a372a072ba80b297b097a2b6a081ba80b780a194a983a972a372a072b097a2b6ba80b780a072b097a2b6ba80b780b297b097a084a08184904390b7808150b09780939783985340515490925095309130))).map Grid.toRows)
private def box30373_14_gram29_run0 : Option (Grid 12) := box30373_14_gram29_run0Rows.map Grid.ofRows
private theorem box30373_14_gram29_run0_eq : (box30373_14_gram25_right.bind (run row30373Orientation.signs 32 0xb097a2b6a372a072a081ba80b780a2b6a194a972a072a081ba80a2b6a194a983a972a372a072a081ba80a2b6a194a983a972a372a072a081ba80a2b6a194a983a972a372a072ba80b297b097a2b6a081ba80b780a194a983a972a372a072b097a2b6ba80b780a072b097a2b6ba80b780b297b097a084a08184904390b7808150b09780939783985340515490925095309130)) = box30373_14_gram29_run0 := by decide +kernel

private def box30373_14_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram29_run0.bind (run row30373Orientation.signs 32 0xb097a2b6a372a072a081ba80b780a2b6a194a972a072a081ba80a2b6a194a983a972a372a072a081ba80a2b6a194a983a972a372a072a081ba80a2b6a194a983a972a372a072ba80b297b097a2b6a081ba80))).map Grid.toRows)
private def box30373_14_gram29_run32 : Option (Grid 12) := box30373_14_gram29_run32Rows.map Grid.ofRows
private theorem box30373_14_gram29_run32_eq : (box30373_14_gram29_run0.bind (run row30373Orientation.signs 32 0xb097a2b6a372a072a081ba80b780a2b6a194a972a072a081ba80a2b6a194a983a972a372a072a081ba80a2b6a194a983a972a372a072a081ba80a2b6a194a983a972a372a072ba80b297b097a2b6a081ba80)) = box30373_14_gram29_run32 := by decide +kernel

private def box30373_14_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram29_run32.bind (run row30373Orientation.signs 9 0xb097a2b6a372a072a081ba80b780a2b6a194))).map Grid.toRows)
private def box30373_14_gram29_run64 : Option (Grid 12) := box30373_14_gram29_run64Rows.map Grid.ofRows
private theorem box30373_14_gram29_run64_eq : (box30373_14_gram29_run32.bind (run row30373Orientation.signs 9 0xb097a2b6a372a072a081ba80b780a2b6a194)) = box30373_14_gram29_run64 := by decide +kernel

private theorem box30373_14_gram29_run : box30373_14_gram25_right.bind (run row30373Orientation.signs 73 0xb097a2b6a372a072a081ba80b780a2b6a194a972a072a081ba80a2b6a194a983a972a372a072a081ba80a2b6a194a983a972a372a072a081ba80a2b6a194a983a972a372a072ba80b297b097a2b6a081ba80b780a194a983a972a372a072b097a2b6ba80b780a072b097a2b6ba80b780b297b097a084a08184904390b7808150b09780939783985340515490925095309130) = box30373_14_gram29_run64 :=
  run_from_eq row30373Orientation.signs 32 41 0xb097a2b6a372a072a081ba80b780a2b6a194a972a072a081ba80a2b6a194a983a972a372a072a081ba80a2b6a194a983a972a372a072a081ba80a2b6a194a983a972a372a072ba80b297b097a2b6a081ba80b780a194a983a972a372a072b097a2b6ba80b780a072b097a2b6ba80b780b297b097a084a08184904390b7808150b09780939783985340515490925095309130 box30373_14_gram29_run0_eq (run_from_eq row30373Orientation.signs 32 9 0xb097a2b6a372a072a081ba80b780a2b6a194a972a072a081ba80a2b6a194a983a972a372a072a081ba80a2b6a194a983a972a372a072a081ba80a2b6a194a983a972a372a072ba80b297b097a2b6a081ba80 box30373_14_gram29_run32_eq (box30373_14_gram29_run64_eq))

private def box30373_14_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_14_gram29_run64 0 0 0 5 (93412390875082) false).map Grid.toRows)
private def box30373_14_gram29_left : Option (Grid 12) := box30373_14_gram29_leftRows.map Grid.ofRows
private theorem box30373_14_gram29_left_eq : splitChild? row30373Orientation.signs box30373_14_gram29_run64 0 0 0 5 (93412390875082) false = box30373_14_gram29_left := by decide +kernel

private def box30373_14_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_14_gram29_run64 0 0 0 5 (93412390875082) true).map Grid.toRows)
private def box30373_14_gram29_right : Option (Grid 12) := box30373_14_gram29_rightRows.map Grid.ofRows
private theorem box30373_14_gram29_right_eq : splitChild? row30373Orientation.signs box30373_14_gram29_run64 0 0 0 5 (93412390875082) true = box30373_14_gram29_right := by decide +kernel

private def box30373_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram29_left.bind (run row30373Orientation.signs 28 0xb2a6a271ba807180a8702130b297b0977285a1948093a9839783985382537053a372a072a942a08142519250325091508150315021509530))).map Grid.toRows)
private def box30373_14_gram30_run0 : Option (Grid 12) := box30373_14_gram30_run0Rows.map Grid.ofRows
private theorem box30373_14_gram30_run0_eq : (box30373_14_gram29_left.bind (run row30373Orientation.signs 28 0xb2a6a271ba807180a8702130b297b0977285a1948093a9839783985382537053a372a072a942a08142519250325091508150315021509530)) = box30373_14_gram30_run0 := by decide +kernel

private theorem box30373_14_gram30_run : box30373_14_gram29_left.bind (run row30373Orientation.signs 28 0xb2a6a271ba807180a8702130b297b0977285a1948093a9839783985382537053a372a072a942a08142519250325091508150315021509530) = box30373_14_gram30_run0 :=
  box30373_14_gram30_run0_eq

def box30373_14_gram30 : Tree 12 := .close 28 0xb2a6a271ba807180a8702130b297b0977285a1948093a9839783985382537053a372a072a942a08142519250325091508150315021509530
private theorem box30373_14_gram30_checked : box30373_14_gram30.checkToFrom row30373Orientation.signs (fun _ => false) box30373_14_gram29_left = true :=
  Tree.checkToFrom_close_eq box30373_14_gram30_run (by decide +kernel)

private def box30373_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram29_right.bind (run row30373Orientation.signs 32 0x432142a721a7a2b6b2a67285a19482537153a2437492a3924392a972a372ba62a942a132a271425142315490ba807180a8709250325091508150315021509530))).map Grid.toRows)
private def box30373_14_gram31_run0 : Option (Grid 12) := box30373_14_gram31_run0Rows.map Grid.ofRows
private theorem box30373_14_gram31_run0_eq : (box30373_14_gram29_right.bind (run row30373Orientation.signs 32 0x432142a721a7a2b6b2a67285a19482537153a2437492a3924392a972a372ba62a942a132a271425142315490ba807180a8709250325091508150315021509530)) = box30373_14_gram31_run0 := by decide +kernel

private theorem box30373_14_gram31_run : box30373_14_gram29_right.bind (run row30373Orientation.signs 32 0x432142a721a7a2b6b2a67285a19482537153a2437492a3924392a972a372ba62a942a132a271425142315490ba807180a8709250325091508150315021509530) = box30373_14_gram31_run0 :=
  box30373_14_gram31_run0_eq

def box30373_14_gram31 : Tree 12 := .close 32 0x432142a721a7a2b6b2a67285a19482537153a2437492a3924392a972a372ba62a942a132a271425142315490ba807180a8709250325091508150315021509530
private theorem box30373_14_gram31_checked : box30373_14_gram31.checkToFrom row30373Orientation.signs (fun _ => false) box30373_14_gram29_right = true :=
  Tree.checkToFrom_close_eq box30373_14_gram31_run (by decide +kernel)

def box30373_14_gram29 : Tree 12 := .split 73 0xb097a2b6a372a072a081ba80b780a2b6a194a972a072a081ba80a2b6a194a983a972a372a072a081ba80a2b6a194a983a972a372a072a081ba80a2b6a194a983a972a372a072ba80b297b097a2b6a081ba80b780a194a983a972a372a072b097a2b6ba80b780a072b097a2b6ba80b780b297b097a084a08184904390b7808150b09780939783985340515490925095309130 0 5 (93412390875082) box30373_14_gram30 box30373_14_gram31
private theorem box30373_14_gram29_checked : box30373_14_gram29.checkToFrom row30373Orientation.signs (fun _ => false) box30373_14_gram25_right = true :=
  Tree.checkToFrom_split_eq box30373_14_gram29_run box30373_14_gram29_left_eq box30373_14_gram29_right_eq box30373_14_gram30_checked box30373_14_gram31_checked

def box30373_14_gram25 : Tree 12 := .split 16 0x95329230728582533250315084103210b1978053705340515490319091509530 0 9 (139451357011206) box30373_14_gram26 box30373_14_gram29
private theorem box30373_14_gram25_checked : box30373_14_gram25.checkToFrom row30373Orientation.signs (fun _ => false) box30373_14_gram23_right = true :=
  Tree.checkToFrom_split_eq box30373_14_gram25_run box30373_14_gram25_left_eq box30373_14_gram25_right_eq box30373_14_gram26_checked box30373_14_gram29_checked

def box30373_14_gram23 : Tree 12 := .split 2 0x91809870 0 5 (84178958215600) box30373_14_gram24 box30373_14_gram25
private theorem box30373_14_gram23_checked : box30373_14_gram23.checkToFrom row30373Orientation.signs (fun _ => false) box30373_14_gram22_left = true :=
  Tree.checkToFrom_split_eq box30373_14_gram23_run box30373_14_gram23_left_eq box30373_14_gram23_right_eq box30373_14_gram24_checked box30373_14_gram25_checked

private def box30373_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram22_right.bind (run row30373Orientation.signs 7 0x9180985391729870925095309210))).map Grid.toRows)
private def box30373_14_gram32_run0 : Option (Grid 12) := box30373_14_gram32_run0Rows.map Grid.ofRows
private theorem box30373_14_gram32_run0_eq : (box30373_14_gram22_right.bind (run row30373Orientation.signs 7 0x9180985391729870925095309210)) = box30373_14_gram32_run0 := by decide +kernel

private theorem box30373_14_gram32_run : box30373_14_gram22_right.bind (run row30373Orientation.signs 7 0x9180985391729870925095309210) = box30373_14_gram32_run0 :=
  box30373_14_gram32_run0_eq

private def box30373_14_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_14_gram32_run0 0 0 0 5 (84178958215600) false).map Grid.toRows)
private def box30373_14_gram32_left : Option (Grid 12) := box30373_14_gram32_leftRows.map Grid.ofRows
private theorem box30373_14_gram32_left_eq : splitChild? row30373Orientation.signs box30373_14_gram32_run0 0 0 0 5 (84178958215600) false = box30373_14_gram32_left := by decide +kernel

private def box30373_14_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_14_gram32_run0 0 0 0 5 (84178958215600) true).map Grid.toRows)
private def box30373_14_gram32_right : Option (Grid 12) := box30373_14_gram32_rightRows.map Grid.ofRows
private theorem box30373_14_gram32_right_eq : splitChild? row30373Orientation.signs box30373_14_gram32_run0 0 0 0 5 (84178958215600) true = box30373_14_gram32_right := by decide +kernel

private def box30373_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram32_left.bind (run row30373Orientation.signs 10 0x3120321032753150723070533190915021509530))).map Grid.toRows)
private def box30373_14_gram33_run0 : Option (Grid 12) := box30373_14_gram33_run0Rows.map Grid.ofRows
private theorem box30373_14_gram33_run0_eq : (box30373_14_gram32_left.bind (run row30373Orientation.signs 10 0x3120321032753150723070533190915021509530)) = box30373_14_gram33_run0 := by decide +kernel

private theorem box30373_14_gram33_run : box30373_14_gram32_left.bind (run row30373Orientation.signs 10 0x3120321032753150723070533190915021509530) = box30373_14_gram33_run0 :=
  box30373_14_gram33_run0_eq

def box30373_14_gram33 : Tree 12 := .close 10 0x3120321032753150723070533190915021509530
private theorem box30373_14_gram33_checked : box30373_14_gram33.checkToFrom row30373Orientation.signs (fun _ => false) box30373_14_gram32_left = true :=
  Tree.checkToFrom_close_eq box30373_14_gram33_run (by decide +kernel)

private def box30373_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram32_right.bind (run row30373Orientation.signs 24 0xb097b780b097a081b7808150b097809397839853951040919130a0723150728582533152325032857053825021509530))).map Grid.toRows)
private def box30373_14_gram34_run0 : Option (Grid 12) := box30373_14_gram34_run0Rows.map Grid.ofRows
private theorem box30373_14_gram34_run0_eq : (box30373_14_gram32_right.bind (run row30373Orientation.signs 24 0xb097b780b097a081b7808150b097809397839853951040919130a0723150728582533152325032857053825021509530)) = box30373_14_gram34_run0 := by decide +kernel

private theorem box30373_14_gram34_run : box30373_14_gram32_right.bind (run row30373Orientation.signs 24 0xb097b780b097a081b7808150b097809397839853951040919130a0723150728582533152325032857053825021509530) = box30373_14_gram34_run0 :=
  box30373_14_gram34_run0_eq

private def box30373_14_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_14_gram34_run0 0 0 0 9 (159416518363006) false).map Grid.toRows)
private def box30373_14_gram34_left : Option (Grid 12) := box30373_14_gram34_leftRows.map Grid.ofRows
private theorem box30373_14_gram34_left_eq : splitChild? row30373Orientation.signs box30373_14_gram34_run0 0 0 0 9 (159416518363006) false = box30373_14_gram34_left := by decide +kernel

private def box30373_14_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_14_gram34_run0 0 0 0 9 (159416518363006) true).map Grid.toRows)
private def box30373_14_gram34_right : Option (Grid 12) := box30373_14_gram34_rightRows.map Grid.ofRows
private theorem box30373_14_gram34_right_eq : splitChild? row30373Orientation.signs box30373_14_gram34_run0 0 0 0 9 (159416518363006) true = box30373_14_gram34_right := by decide +kernel

private def box30373_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram34_left.bind (run row30373Orientation.signs 32 0xa072a042703272a132a1a271405142315421a1203120321042a721a7a2b6b2a6a19471a27492a972a372a072ba62a942a081a271ba80a180a87042a7b297a2b6a19471a27492a972a072a942a081ba80a87042a7a2b6a1947492a972a072a942a081ba80a87042a7b097a2b6a1947492a972a072a942a081ba80a2b6a194a972a072a942a081ba80b780b097a2b6a194a972a072a942a081ba80b780b097a2b6a194a983a972a372a072a081ba80b780b097a2b6a194a983a972a372a072ba80b780b097a2b6a084a0728490ba80b7807180b097a2b6a084809397839853a0818490ba80b780845081509510b297b0978093978398539253409142514231549043903190b7809530923091309510))).map Grid.toRows)
private def box30373_14_gram35_run0 : Option (Grid 12) := box30373_14_gram35_run0Rows.map Grid.ofRows
private theorem box30373_14_gram35_run0_eq : (box30373_14_gram34_left.bind (run row30373Orientation.signs 32 0xa072a042703272a132a1a271405142315421a1203120321042a721a7a2b6b2a6a19471a27492a972a372a072ba62a942a081a271ba80a180a87042a7b297a2b6a19471a27492a972a072a942a081ba80a87042a7a2b6a1947492a972a072a942a081ba80a87042a7b097a2b6a1947492a972a072a942a081ba80a2b6a194a972a072a942a081ba80b780b097a2b6a194a972a072a942a081ba80b780b097a2b6a194a983a972a372a072a081ba80b780b097a2b6a194a983a972a372a072ba80b780b097a2b6a084a0728490ba80b7807180b097a2b6a084809397839853a0818490ba80b780845081509510b297b0978093978398539253409142514231549043903190b7809530923091309510)) = box30373_14_gram35_run0 := by decide +kernel

private def box30373_14_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram35_run0.bind (run row30373Orientation.signs 32 0xa072a042703272a132a1a271405142315421a1203120321042a721a7a2b6b2a6a19471a27492a972a372a072ba62a942a081a271ba80a180a87042a7b297a2b6a19471a27492a972a072a942a081ba80a87042a7a2b6a1947492a972a072a942a081ba80a87042a7b097a2b6a1947492a972a072a942a081ba80a2b6a194a972a072a942a081ba80b780b097a2b6a194a972a072a942a081ba80b780b097a2b6a194a983a972a372a072a081ba80b780b097a2b6a194a983a972a372a072ba80b780b097a2b6a084a0728490ba80))).map Grid.toRows)
private def box30373_14_gram35_run32 : Option (Grid 12) := box30373_14_gram35_run32Rows.map Grid.ofRows
private theorem box30373_14_gram35_run32_eq : (box30373_14_gram35_run0.bind (run row30373Orientation.signs 32 0xa072a042703272a132a1a271405142315421a1203120321042a721a7a2b6b2a6a19471a27492a972a372a072ba62a942a081a271ba80a180a87042a7b297a2b6a19471a27492a972a072a942a081ba80a87042a7a2b6a1947492a972a072a942a081ba80a87042a7b097a2b6a1947492a972a072a942a081ba80a2b6a194a972a072a942a081ba80b780b097a2b6a194a972a072a942a081ba80b780b097a2b6a194a983a972a372a072a081ba80b780b097a2b6a194a983a972a372a072ba80b780b097a2b6a084a0728490ba80)) = box30373_14_gram35_run32 := by decide +kernel

private def box30373_14_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram35_run32.bind (run row30373Orientation.signs 32 0xa072a042703272a132a1a271405142315421a1203120321042a721a7a2b6b2a6a19471a27492a972a372a072ba62a942a081a271ba80a180a87042a7b297a2b6a19471a27492a972a072a942a081ba80a87042a7a2b6a1947492a972a072a942a081ba80a87042a7b097a2b6a1947492a972a072a942a081ba80a2b6a194a972a072a942a081ba80b780b097a2b6))).map Grid.toRows)
private def box30373_14_gram35_run64 : Option (Grid 12) := box30373_14_gram35_run64Rows.map Grid.ofRows
private theorem box30373_14_gram35_run64_eq : (box30373_14_gram35_run32.bind (run row30373Orientation.signs 32 0xa072a042703272a132a1a271405142315421a1203120321042a721a7a2b6b2a6a19471a27492a972a372a072ba62a942a081a271ba80a180a87042a7b297a2b6a19471a27492a972a072a942a081ba80a87042a7a2b6a1947492a972a072a942a081ba80a87042a7b097a2b6a1947492a972a072a942a081ba80a2b6a194a972a072a942a081ba80b780b097a2b6)) = box30373_14_gram35_run64 := by decide +kernel

private def box30373_14_gram35_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram35_run64.bind (run row30373Orientation.signs 32 0xa072a042703272a132a1a271405142315421a1203120321042a721a7a2b6b2a6a19471a27492a972a372a072ba62a942a081a271ba80a180a87042a7b297a2b6a19471a27492a972a072a942a081))).map Grid.toRows)
private def box30373_14_gram35_run96 : Option (Grid 12) := box30373_14_gram35_run96Rows.map Grid.ofRows
private theorem box30373_14_gram35_run96_eq : (box30373_14_gram35_run64.bind (run row30373Orientation.signs 32 0xa072a042703272a132a1a271405142315421a1203120321042a721a7a2b6b2a6a19471a27492a972a372a072ba62a942a081a271ba80a180a87042a7b297a2b6a19471a27492a972a072a942a081)) = box30373_14_gram35_run96 := by decide +kernel

private def box30373_14_gram35_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram35_run96.bind (run row30373Orientation.signs 7 0xa072a042703272a132a1a2714051))).map Grid.toRows)
private def box30373_14_gram35_run128 : Option (Grid 12) := box30373_14_gram35_run128Rows.map Grid.ofRows
private theorem box30373_14_gram35_run128_eq : (box30373_14_gram35_run96.bind (run row30373Orientation.signs 7 0xa072a042703272a132a1a2714051)) = box30373_14_gram35_run128 := by decide +kernel

private theorem box30373_14_gram35_run : box30373_14_gram34_left.bind (run row30373Orientation.signs 135 0xa072a042703272a132a1a271405142315421a1203120321042a721a7a2b6b2a6a19471a27492a972a372a072ba62a942a081a271ba80a180a87042a7b297a2b6a19471a27492a972a072a942a081ba80a87042a7a2b6a1947492a972a072a942a081ba80a87042a7b097a2b6a1947492a972a072a942a081ba80a2b6a194a972a072a942a081ba80b780b097a2b6a194a972a072a942a081ba80b780b097a2b6a194a983a972a372a072a081ba80b780b097a2b6a194a983a972a372a072ba80b780b097a2b6a084a0728490ba80b7807180b097a2b6a084809397839853a0818490ba80b780845081509510b297b0978093978398539253409142514231549043903190b7809530923091309510) = box30373_14_gram35_run128 :=
  run_from_eq row30373Orientation.signs 32 103 0xa072a042703272a132a1a271405142315421a1203120321042a721a7a2b6b2a6a19471a27492a972a372a072ba62a942a081a271ba80a180a87042a7b297a2b6a19471a27492a972a072a942a081ba80a87042a7a2b6a1947492a972a072a942a081ba80a87042a7b097a2b6a1947492a972a072a942a081ba80a2b6a194a972a072a942a081ba80b780b097a2b6a194a972a072a942a081ba80b780b097a2b6a194a983a972a372a072a081ba80b780b097a2b6a194a983a972a372a072ba80b780b097a2b6a084a0728490ba80b7807180b097a2b6a084809397839853a0818490ba80b780845081509510b297b0978093978398539253409142514231549043903190b7809530923091309510 box30373_14_gram35_run0_eq (run_from_eq row30373Orientation.signs 32 71 0xa072a042703272a132a1a271405142315421a1203120321042a721a7a2b6b2a6a19471a27492a972a372a072ba62a942a081a271ba80a180a87042a7b297a2b6a19471a27492a972a072a942a081ba80a87042a7a2b6a1947492a972a072a942a081ba80a87042a7b097a2b6a1947492a972a072a942a081ba80a2b6a194a972a072a942a081ba80b780b097a2b6a194a972a072a942a081ba80b780b097a2b6a194a983a972a372a072a081ba80b780b097a2b6a194a983a972a372a072ba80b780b097a2b6a084a0728490ba80 box30373_14_gram35_run32_eq (run_from_eq row30373Orientation.signs 32 39 0xa072a042703272a132a1a271405142315421a1203120321042a721a7a2b6b2a6a19471a27492a972a372a072ba62a942a081a271ba80a180a87042a7b297a2b6a19471a27492a972a072a942a081ba80a87042a7a2b6a1947492a972a072a942a081ba80a87042a7b097a2b6a1947492a972a072a942a081ba80a2b6a194a972a072a942a081ba80b780b097a2b6 box30373_14_gram35_run64_eq (run_from_eq row30373Orientation.signs 32 7 0xa072a042703272a132a1a271405142315421a1203120321042a721a7a2b6b2a6a19471a27492a972a372a072ba62a942a081a271ba80a180a87042a7b297a2b6a19471a27492a972a072a942a081 box30373_14_gram35_run96_eq (box30373_14_gram35_run128_eq))))

def box30373_14_gram35 : Tree 12 := .close 135 0xa072a042703272a132a1a271405142315421a1203120321042a721a7a2b6b2a6a19471a27492a972a372a072ba62a942a081a271ba80a180a87042a7b297a2b6a19471a27492a972a072a942a081ba80a87042a7a2b6a1947492a972a072a942a081ba80a87042a7b097a2b6a1947492a972a072a942a081ba80a2b6a194a972a072a942a081ba80b780b097a2b6a194a972a072a942a081ba80b780b097a2b6a194a983a972a372a072a081ba80b780b097a2b6a194a983a972a372a072ba80b780b097a2b6a084a0728490ba80b7807180b097a2b6a084809397839853a0818490ba80b780845081509510b297b0978093978398539253409142514231549043903190b7809530923091309510
private theorem box30373_14_gram35_checked : box30373_14_gram35.checkToFrom row30373Orientation.signs (fun _ => false) box30373_14_gram34_left = true :=
  Tree.checkToFrom_close_eq box30373_14_gram35_run (by decide +kernel)

private def box30373_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram34_right.bind (run row30373Orientation.signs 32 0x43213120321042a721a7a2b6b2a6a19471a27492a972a942a231ba80a180a87042a7b297a2b6a1947492a972a372a072a942a081ba80b780a870a2b6a194a972a072a942a081ba8042a7b097a2b6a1947492a972a072a942a081ba80b780a2b6a194a972a072a942a081ba8042a7b097a2b6a1947492a972a072a9424231ba80b780b097a2b6a9834392a372a0724231ba80b780b097a2b6ba80b780b297b097a084809397839853a0818490b780718084508150951092103210b0978093978398539253439140913190953091309510))).map Grid.toRows)
private def box30373_14_gram36_run0 : Option (Grid 12) := box30373_14_gram36_run0Rows.map Grid.ofRows
private theorem box30373_14_gram36_run0_eq : (box30373_14_gram34_right.bind (run row30373Orientation.signs 32 0x43213120321042a721a7a2b6b2a6a19471a27492a972a942a231ba80a180a87042a7b297a2b6a1947492a972a372a072a942a081ba80b780a870a2b6a194a972a072a942a081ba8042a7b097a2b6a1947492a972a072a942a081ba80b780a2b6a194a972a072a942a081ba8042a7b097a2b6a1947492a972a072a9424231ba80b780b097a2b6a9834392a372a0724231ba80b780b097a2b6ba80b780b297b097a084809397839853a0818490b780718084508150951092103210b0978093978398539253439140913190953091309510)) = box30373_14_gram36_run0 := by decide +kernel

private def box30373_14_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram36_run0.bind (run row30373Orientation.signs 32 0x43213120321042a721a7a2b6b2a6a19471a27492a972a942a231ba80a180a87042a7b297a2b6a1947492a972a372a072a942a081ba80b780a870a2b6a194a972a072a942a081ba8042a7b097a2b6a1947492a972a072a942a081ba80b780a2b6a194a972a072a942a081ba8042a7b097a2b6a1947492a972a072a9424231ba80b780b097a2b6a9834392a372a0724231))).map Grid.toRows)
private def box30373_14_gram36_run32 : Option (Grid 12) := box30373_14_gram36_run32Rows.map Grid.ofRows
private theorem box30373_14_gram36_run32_eq : (box30373_14_gram36_run0.bind (run row30373Orientation.signs 32 0x43213120321042a721a7a2b6b2a6a19471a27492a972a942a231ba80a180a87042a7b297a2b6a1947492a972a372a072a942a081ba80b780a870a2b6a194a972a072a942a081ba8042a7b097a2b6a1947492a972a072a942a081ba80b780a2b6a194a972a072a942a081ba8042a7b097a2b6a1947492a972a072a9424231ba80b780b097a2b6a9834392a372a0724231)) = box30373_14_gram36_run32 := by decide +kernel

private def box30373_14_gram36_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram36_run32.bind (run row30373Orientation.signs 32 0x43213120321042a721a7a2b6b2a6a19471a27492a972a942a231ba80a180a87042a7b297a2b6a1947492a972a372a072a942a081ba80b780a870a2b6a194a972a072a942a081ba8042a7b097a2b6a194))).map Grid.toRows)
private def box30373_14_gram36_run64 : Option (Grid 12) := box30373_14_gram36_run64Rows.map Grid.ofRows
private theorem box30373_14_gram36_run64_eq : (box30373_14_gram36_run32.bind (run row30373Orientation.signs 32 0x43213120321042a721a7a2b6b2a6a19471a27492a972a942a231ba80a180a87042a7b297a2b6a1947492a972a372a072a942a081ba80b780a870a2b6a194a972a072a942a081ba8042a7b097a2b6a194)) = box30373_14_gram36_run64 := by decide +kernel

private def box30373_14_gram36_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram36_run64.bind (run row30373Orientation.signs 8 0x43213120321042a721a7a2b6b2a6a194))).map Grid.toRows)
private def box30373_14_gram36_run96 : Option (Grid 12) := box30373_14_gram36_run96Rows.map Grid.ofRows
private theorem box30373_14_gram36_run96_eq : (box30373_14_gram36_run64.bind (run row30373Orientation.signs 8 0x43213120321042a721a7a2b6b2a6a194)) = box30373_14_gram36_run96 := by decide +kernel

private theorem box30373_14_gram36_run : box30373_14_gram34_right.bind (run row30373Orientation.signs 104 0x43213120321042a721a7a2b6b2a6a19471a27492a972a942a231ba80a180a87042a7b297a2b6a1947492a972a372a072a942a081ba80b780a870a2b6a194a972a072a942a081ba8042a7b097a2b6a1947492a972a072a942a081ba80b780a2b6a194a972a072a942a081ba8042a7b097a2b6a1947492a972a072a9424231ba80b780b097a2b6a9834392a372a0724231ba80b780b097a2b6ba80b780b297b097a084809397839853a0818490b780718084508150951092103210b0978093978398539253439140913190953091309510) = box30373_14_gram36_run96 :=
  run_from_eq row30373Orientation.signs 32 72 0x43213120321042a721a7a2b6b2a6a19471a27492a972a942a231ba80a180a87042a7b297a2b6a1947492a972a372a072a942a081ba80b780a870a2b6a194a972a072a942a081ba8042a7b097a2b6a1947492a972a072a942a081ba80b780a2b6a194a972a072a942a081ba8042a7b097a2b6a1947492a972a072a9424231ba80b780b097a2b6a9834392a372a0724231ba80b780b097a2b6ba80b780b297b097a084809397839853a0818490b780718084508150951092103210b0978093978398539253439140913190953091309510 box30373_14_gram36_run0_eq (run_from_eq row30373Orientation.signs 32 40 0x43213120321042a721a7a2b6b2a6a19471a27492a972a942a231ba80a180a87042a7b297a2b6a1947492a972a372a072a942a081ba80b780a870a2b6a194a972a072a942a081ba8042a7b097a2b6a1947492a972a072a942a081ba80b780a2b6a194a972a072a942a081ba8042a7b097a2b6a1947492a972a072a9424231ba80b780b097a2b6a9834392a372a0724231 box30373_14_gram36_run32_eq (run_from_eq row30373Orientation.signs 32 8 0x43213120321042a721a7a2b6b2a6a19471a27492a972a942a231ba80a180a87042a7b297a2b6a1947492a972a372a072a942a081ba80b780a870a2b6a194a972a072a942a081ba8042a7b097a2b6a194 box30373_14_gram36_run64_eq (box30373_14_gram36_run96_eq)))

def box30373_14_gram36 : Tree 12 := .close 104 0x43213120321042a721a7a2b6b2a6a19471a27492a972a942a231ba80a180a87042a7b297a2b6a1947492a972a372a072a942a081ba80b780a870a2b6a194a972a072a942a081ba8042a7b097a2b6a1947492a972a072a942a081ba80b780a2b6a194a972a072a942a081ba8042a7b097a2b6a1947492a972a072a9424231ba80b780b097a2b6a9834392a372a0724231ba80b780b097a2b6ba80b780b297b097a084809397839853a0818490b780718084508150951092103210b0978093978398539253439140913190953091309510
private theorem box30373_14_gram36_checked : box30373_14_gram36.checkToFrom row30373Orientation.signs (fun _ => false) box30373_14_gram34_right = true :=
  Tree.checkToFrom_close_eq box30373_14_gram36_run (by decide +kernel)

def box30373_14_gram34 : Tree 12 := .split 24 0xb097b780b097a081b7808150b097809397839853951040919130a0723150728582533152325032857053825021509530 0 9 (159416518363006) box30373_14_gram35 box30373_14_gram36
private theorem box30373_14_gram34_checked : box30373_14_gram34.checkToFrom row30373Orientation.signs (fun _ => false) box30373_14_gram32_right = true :=
  Tree.checkToFrom_split_eq box30373_14_gram34_run box30373_14_gram34_left_eq box30373_14_gram34_right_eq box30373_14_gram35_checked box30373_14_gram36_checked

def box30373_14_gram32 : Tree 12 := .split 7 0x9180985391729870925095309210 0 5 (84178958215600) box30373_14_gram33 box30373_14_gram34
private theorem box30373_14_gram32_checked : box30373_14_gram32.checkToFrom row30373Orientation.signs (fun _ => false) box30373_14_gram22_right = true :=
  Tree.checkToFrom_split_eq box30373_14_gram32_run box30373_14_gram32_left_eq box30373_14_gram32_right_eq box30373_14_gram33_checked box30373_14_gram34_checked

def box30373_14_gram22 : Tree 12 := .split 8 0x71808210705370859853805321509530 0 9 (149433937687106) box30373_14_gram23 box30373_14_gram32
private theorem box30373_14_gram22_checked : box30373_14_gram22.checkToFrom row30373Orientation.signs (fun _ => false) box30373_14_gram20_right = true :=
  Tree.checkToFrom_split_eq box30373_14_gram22_run box30373_14_gram22_left_eq box30373_14_gram22_right_eq box30373_14_gram23_checked box30373_14_gram32_checked

def box30373_14_gram20 : Tree 12 := .split 0 0x0 0 5 (65712092896637) box30373_14_gram21 box30373_14_gram22
private theorem box30373_14_gram20_checked : box30373_14_gram20.checkToFrom row30373Orientation.signs (fun _ => false) box30373_14_gram19_left = true :=
  Tree.checkToFrom_split_eq box30373_14_gram20_run box30373_14_gram20_left_eq box30373_14_gram20_right_eq box30373_14_gram21_checked box30373_14_gram22_checked

private theorem box30373_14_gram37_run : box30373_14_gram19_right.bind (run row30373Orientation.signs 0 0x0) = box30373_14_gram19_right :=
  run_from_zero row30373Orientation.signs 0 box30373_14_gram19_right

private def box30373_14_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_14_gram19_right 0 0 0 5 (65712092896637) false).map Grid.toRows)
private def box30373_14_gram37_left : Option (Grid 12) := box30373_14_gram37_leftRows.map Grid.ofRows
private theorem box30373_14_gram37_left_eq : splitChild? row30373Orientation.signs box30373_14_gram19_right 0 0 0 5 (65712092896637) false = box30373_14_gram37_left := by decide +kernel

private def box30373_14_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_14_gram19_right 0 0 0 5 (65712092896637) true).map Grid.toRows)
private def box30373_14_gram37_right : Option (Grid 12) := box30373_14_gram37_rightRows.map Grid.ofRows
private theorem box30373_14_gram37_right_eq : splitChild? row30373Orientation.signs box30373_14_gram19_right 0 0 0 5 (65712092896637) true = box30373_14_gram37_right := by decide +kernel

private def box30373_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram37_left.bind (run row30373Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30373_14_gram38_run0 : Option (Grid 12) := box30373_14_gram38_run0Rows.map Grid.ofRows
private theorem box30373_14_gram38_run0_eq : (box30373_14_gram37_left.bind (run row30373Orientation.signs 1 0x2150)) = box30373_14_gram38_run0 := by decide +kernel

private theorem box30373_14_gram38_run : box30373_14_gram37_left.bind (run row30373Orientation.signs 1 0x2150) = box30373_14_gram38_run0 :=
  box30373_14_gram38_run0_eq

def box30373_14_gram38 : Tree 12 := .close 1 0x2150
private theorem box30373_14_gram38_checked : box30373_14_gram38.checkToFrom row30373Orientation.signs (fun _ => false) box30373_14_gram37_left = true :=
  Tree.checkToFrom_close_eq box30373_14_gram38_run (by decide +kernel)

private def box30373_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram37_right.bind (run row30373Orientation.signs 15 0x917271809230728532858073825370533270821070859253805321509530))).map Grid.toRows)
private def box30373_14_gram39_run0 : Option (Grid 12) := box30373_14_gram39_run0Rows.map Grid.ofRows
private theorem box30373_14_gram39_run0_eq : (box30373_14_gram37_right.bind (run row30373Orientation.signs 15 0x917271809230728532858073825370533270821070859253805321509530)) = box30373_14_gram39_run0 := by decide +kernel

private theorem box30373_14_gram39_run : box30373_14_gram37_right.bind (run row30373Orientation.signs 15 0x917271809230728532858073825370533270821070859253805321509530) = box30373_14_gram39_run0 :=
  box30373_14_gram39_run0_eq

private def box30373_14_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_14_gram39_run0 0 0 0 9 (189364260390706) false).map Grid.toRows)
private def box30373_14_gram39_left : Option (Grid 12) := box30373_14_gram39_leftRows.map Grid.ofRows
private theorem box30373_14_gram39_left_eq : splitChild? row30373Orientation.signs box30373_14_gram39_run0 0 0 0 9 (189364260390706) false = box30373_14_gram39_left := by decide +kernel

private def box30373_14_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_14_gram39_run0 0 0 0 9 (189364260390706) true).map Grid.toRows)
private def box30373_14_gram39_right : Option (Grid 12) := box30373_14_gram39_rightRows.map Grid.ofRows
private theorem box30373_14_gram39_right_eq : splitChild? row30373Orientation.signs box30373_14_gram39_run0 0 0 0 9 (189364260390706) true = box30373_14_gram39_right := by decide +kernel

private def box30373_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram39_left.bind (run row30373Orientation.signs 5 0x91809853915295109210))).map Grid.toRows)
private def box30373_14_gram40_run0 : Option (Grid 12) := box30373_14_gram40_run0Rows.map Grid.ofRows
private theorem box30373_14_gram40_run0_eq : (box30373_14_gram39_left.bind (run row30373Orientation.signs 5 0x91809853915295109210)) = box30373_14_gram40_run0 := by decide +kernel

private theorem box30373_14_gram40_run : box30373_14_gram39_left.bind (run row30373Orientation.signs 5 0x91809853915295109210) = box30373_14_gram40_run0 :=
  box30373_14_gram40_run0_eq

private def box30373_14_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_14_gram40_run0 0 0 0 5 (84178958215600) false).map Grid.toRows)
private def box30373_14_gram40_left : Option (Grid 12) := box30373_14_gram40_leftRows.map Grid.ofRows
private theorem box30373_14_gram40_left_eq : splitChild? row30373Orientation.signs box30373_14_gram40_run0 0 0 0 5 (84178958215600) false = box30373_14_gram40_left := by decide +kernel

private def box30373_14_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_14_gram40_run0 0 0 0 5 (84178958215600) true).map Grid.toRows)
private def box30373_14_gram40_right : Option (Grid 12) := box30373_14_gram40_rightRows.map Grid.ofRows
private theorem box30373_14_gram40_right_eq : splitChild? row30373Orientation.signs box30373_14_gram40_run0 0 0 0 5 (84178958215600) true = box30373_14_gram40_right := by decide +kernel

private def box30373_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram40_left.bind (run row30373Orientation.signs 5 0x50313190905191509530))).map Grid.toRows)
private def box30373_14_gram41_run0 : Option (Grid 12) := box30373_14_gram41_run0Rows.map Grid.ofRows
private theorem box30373_14_gram41_run0_eq : (box30373_14_gram40_left.bind (run row30373Orientation.signs 5 0x50313190905191509530)) = box30373_14_gram41_run0 := by decide +kernel

private theorem box30373_14_gram41_run : box30373_14_gram40_left.bind (run row30373Orientation.signs 5 0x50313190905191509530) = box30373_14_gram41_run0 :=
  box30373_14_gram41_run0_eq

def box30373_14_gram41 : Tree 12 := .close 5 0x50313190905191509530
private theorem box30373_14_gram41_checked : box30373_14_gram41.checkToFrom row30373Orientation.signs (fun _ => false) box30373_14_gram40_left = true :=
  Tree.checkToFrom_close_eq box30373_14_gram41_run (by decide +kernel)

private def box30373_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram40_right.bind (run row30373Orientation.signs 8 0x40934391315031523250328582509150))).map Grid.toRows)
private def box30373_14_gram42_run0 : Option (Grid 12) := box30373_14_gram42_run0Rows.map Grid.ofRows
private theorem box30373_14_gram42_run0_eq : (box30373_14_gram40_right.bind (run row30373Orientation.signs 8 0x40934391315031523250328582509150)) = box30373_14_gram42_run0 := by decide +kernel

private theorem box30373_14_gram42_run : box30373_14_gram40_right.bind (run row30373Orientation.signs 8 0x40934391315031523250328582509150) = box30373_14_gram42_run0 :=
  box30373_14_gram42_run0_eq

private def box30373_14_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_14_gram42_run0 0 0 0 9 (178861427049851) false).map Grid.toRows)
private def box30373_14_gram42_left : Option (Grid 12) := box30373_14_gram42_leftRows.map Grid.ofRows
private theorem box30373_14_gram42_left_eq : splitChild? row30373Orientation.signs box30373_14_gram42_run0 0 0 0 9 (178861427049851) false = box30373_14_gram42_left := by decide +kernel

private def box30373_14_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_14_gram42_run0 0 0 0 9 (178861427049851) true).map Grid.toRows)
private def box30373_14_gram42_right : Option (Grid 12) := box30373_14_gram42_rightRows.map Grid.ofRows
private theorem box30373_14_gram42_right_eq : splitChild? row30373Orientation.signs box30373_14_gram42_run0 0 0 0 9 (178861427049851) true = box30373_14_gram42_right := by decide +kernel

private def box30373_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram42_left.bind (run row30373Orientation.signs 15 0x905395415431541050934093549143914091953154903190953091309510))).map Grid.toRows)
private def box30373_14_gram43_run0 : Option (Grid 12) := box30373_14_gram43_run0Rows.map Grid.ofRows
private theorem box30373_14_gram43_run0_eq : (box30373_14_gram42_left.bind (run row30373Orientation.signs 15 0x905395415431541050934093549143914091953154903190953091309510)) = box30373_14_gram43_run0 := by decide +kernel

private theorem box30373_14_gram43_run : box30373_14_gram42_left.bind (run row30373Orientation.signs 15 0x905395415431541050934093549143914091953154903190953091309510) = box30373_14_gram43_run0 :=
  box30373_14_gram43_run0_eq

def box30373_14_gram43 : Tree 12 := .close 15 0x905395415431541050934093549143914091953154903190953091309510
private theorem box30373_14_gram43_checked : box30373_14_gram43.checkToFrom row30373Orientation.signs (fun _ => false) box30373_14_gram42_left = true :=
  Tree.checkToFrom_close_eq box30373_14_gram43_run (by decide +kernel)

private def box30373_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram42_right.bind (run row30373Orientation.signs 3 0x905195309130))).map Grid.toRows)
private def box30373_14_gram44_run0 : Option (Grid 12) := box30373_14_gram44_run0Rows.map Grid.ofRows
private theorem box30373_14_gram44_run0_eq : (box30373_14_gram42_right.bind (run row30373Orientation.signs 3 0x905195309130)) = box30373_14_gram44_run0 := by decide +kernel

private theorem box30373_14_gram44_run : box30373_14_gram42_right.bind (run row30373Orientation.signs 3 0x905195309130) = box30373_14_gram44_run0 :=
  box30373_14_gram44_run0_eq

def box30373_14_gram44 : Tree 12 := .close 3 0x905195309130
private theorem box30373_14_gram44_checked : box30373_14_gram44.checkToFrom row30373Orientation.signs (fun _ => false) box30373_14_gram42_right = true :=
  Tree.checkToFrom_close_eq box30373_14_gram44_run (by decide +kernel)

def box30373_14_gram42 : Tree 12 := .split 8 0x40934391315031523250328582509150 0 9 (178861427049851) box30373_14_gram43 box30373_14_gram44
private theorem box30373_14_gram42_checked : box30373_14_gram42.checkToFrom row30373Orientation.signs (fun _ => false) box30373_14_gram40_right = true :=
  Tree.checkToFrom_split_eq box30373_14_gram42_run box30373_14_gram42_left_eq box30373_14_gram42_right_eq box30373_14_gram43_checked box30373_14_gram44_checked

def box30373_14_gram40 : Tree 12 := .split 5 0x91809853915295109210 0 5 (84178958215600) box30373_14_gram41 box30373_14_gram42
private theorem box30373_14_gram40_checked : box30373_14_gram40.checkToFrom row30373Orientation.signs (fun _ => false) box30373_14_gram39_left = true :=
  Tree.checkToFrom_split_eq box30373_14_gram40_run box30373_14_gram40_left_eq box30373_14_gram40_right_eq box30373_14_gram41_checked box30373_14_gram42_checked

private def box30373_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram39_right.bind (run row30373Orientation.signs 9 0x918098109853915292509530913095109210))).map Grid.toRows)
private def box30373_14_gram45_run0 : Option (Grid 12) := box30373_14_gram45_run0Rows.map Grid.ofRows
private theorem box30373_14_gram45_run0_eq : (box30373_14_gram39_right.bind (run row30373Orientation.signs 9 0x918098109853915292509530913095109210)) = box30373_14_gram45_run0 := by decide +kernel

private theorem box30373_14_gram45_run : box30373_14_gram39_right.bind (run row30373Orientation.signs 9 0x918098109853915292509530913095109210) = box30373_14_gram45_run0 :=
  box30373_14_gram45_run0_eq

private def box30373_14_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_14_gram45_run0 0 0 0 5 (84178958215600) false).map Grid.toRows)
private def box30373_14_gram45_left : Option (Grid 12) := box30373_14_gram45_leftRows.map Grid.ofRows
private theorem box30373_14_gram45_left_eq : splitChild? row30373Orientation.signs box30373_14_gram45_run0 0 0 0 5 (84178958215600) false = box30373_14_gram45_left := by decide +kernel

private def box30373_14_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_14_gram45_run0 0 0 0 5 (84178958215600) true).map Grid.toRows)
private def box30373_14_gram45_right : Option (Grid 12) := box30373_14_gram45_rightRows.map Grid.ofRows
private theorem box30373_14_gram45_right_eq : splitChild? row30373Orientation.signs box30373_14_gram45_run0 0 0 0 5 (84178958215600) true = box30373_14_gram45_right := by decide +kernel

private def box30373_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram45_left.bind (run row30373Orientation.signs 4 0x9051915095309510))).map Grid.toRows)
private def box30373_14_gram46_run0 : Option (Grid 12) := box30373_14_gram46_run0Rows.map Grid.ofRows
private theorem box30373_14_gram46_run0_eq : (box30373_14_gram45_left.bind (run row30373Orientation.signs 4 0x9051915095309510)) = box30373_14_gram46_run0 := by decide +kernel

private theorem box30373_14_gram46_run : box30373_14_gram45_left.bind (run row30373Orientation.signs 4 0x9051915095309510) = box30373_14_gram46_run0 :=
  box30373_14_gram46_run0_eq

def box30373_14_gram46 : Tree 12 := .close 4 0x9051915095309510
private theorem box30373_14_gram46_checked : box30373_14_gram46.checkToFrom row30373Orientation.signs (fun _ => false) box30373_14_gram45_left = true :=
  Tree.checkToFrom_close_eq box30373_14_gram46_run (by decide +kernel)

private def box30373_14_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_14_gram45_right.bind (run row30373Orientation.signs 4 0x9051915095309510))).map Grid.toRows)
private def box30373_14_gram47_run0 : Option (Grid 12) := box30373_14_gram47_run0Rows.map Grid.ofRows
private theorem box30373_14_gram47_run0_eq : (box30373_14_gram45_right.bind (run row30373Orientation.signs 4 0x9051915095309510)) = box30373_14_gram47_run0 := by decide +kernel

private theorem box30373_14_gram47_run : box30373_14_gram45_right.bind (run row30373Orientation.signs 4 0x9051915095309510) = box30373_14_gram47_run0 :=
  box30373_14_gram47_run0_eq

def box30373_14_gram47 : Tree 12 := .close 4 0x9051915095309510
private theorem box30373_14_gram47_checked : box30373_14_gram47.checkToFrom row30373Orientation.signs (fun _ => false) box30373_14_gram45_right = true :=
  Tree.checkToFrom_close_eq box30373_14_gram47_run (by decide +kernel)

def box30373_14_gram45 : Tree 12 := .split 9 0x918098109853915292509530913095109210 0 5 (84178958215600) box30373_14_gram46 box30373_14_gram47
private theorem box30373_14_gram45_checked : box30373_14_gram45.checkToFrom row30373Orientation.signs (fun _ => false) box30373_14_gram39_right = true :=
  Tree.checkToFrom_split_eq box30373_14_gram45_run box30373_14_gram45_left_eq box30373_14_gram45_right_eq box30373_14_gram46_checked box30373_14_gram47_checked

def box30373_14_gram39 : Tree 12 := .split 15 0x917271809230728532858073825370533270821070859253805321509530 0 9 (189364260390706) box30373_14_gram40 box30373_14_gram45
private theorem box30373_14_gram39_checked : box30373_14_gram39.checkToFrom row30373Orientation.signs (fun _ => false) box30373_14_gram37_right = true :=
  Tree.checkToFrom_split_eq box30373_14_gram39_run box30373_14_gram39_left_eq box30373_14_gram39_right_eq box30373_14_gram40_checked box30373_14_gram45_checked

def box30373_14_gram37 : Tree 12 := .split 0 0x0 0 5 (65712092896637) box30373_14_gram38 box30373_14_gram39
private theorem box30373_14_gram37_checked : box30373_14_gram37.checkToFrom row30373Orientation.signs (fun _ => false) box30373_14_gram19_right = true :=
  Tree.checkToFrom_split_eq box30373_14_gram37_run box30373_14_gram37_left_eq box30373_14_gram37_right_eq box30373_14_gram38_checked box30373_14_gram39_checked

def box30373_14_gram19 : Tree 12 := .split 0 0x0 0 9 (169399099038906) box30373_14_gram20 box30373_14_gram37
theorem box30373_14_gram19_checked : box30373_14_gram19.checkToFrom row30373Orientation.signs (fun _ => false) box30373_14_gram18_left = true :=
  Tree.checkToFrom_split_eq box30373_14_gram19_run box30373_14_gram19_left_eq box30373_14_gram19_right_eq box30373_14_gram20_checked box30373_14_gram37_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
