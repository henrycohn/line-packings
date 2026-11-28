module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

/-! # Gram checks for row 17503 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_10_gram1083_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1063_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_10_gram1083_run0 : Option (Grid 11) := box17503_10_gram1083_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1083_run0_eq : (box17503_10_gram1063_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_10_gram1083_run0 := by decide +kernel

private theorem box17503_10_gram1083_run : box17503_10_gram1063_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_10_gram1083_run0 :=
  box17503_10_gram1083_run0_eq

private def box17503_10_gram1083_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1083_run0 0 0 8 10 (-48642364048421) false).map Grid.toRows)
private def box17503_10_gram1083_left : Option (Grid 11) := box17503_10_gram1083_leftRows.map Grid.ofRows
private theorem box17503_10_gram1083_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1083_run0 0 0 8 10 (-48642364048421) false = box17503_10_gram1083_left := by decide +kernel

private def box17503_10_gram1083_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1083_run0 0 0 8 10 (-48642364048421) true).map Grid.toRows)
private def box17503_10_gram1083_right : Option (Grid 11) := box17503_10_gram1083_rightRows.map Grid.ofRows
private theorem box17503_10_gram1083_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1083_run0 0 0 8 10 (-48642364048421) true = box17503_10_gram1083_right := by decide +kernel

private theorem box17503_10_gram1084_run : box17503_10_gram1083_left.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram1083_left :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram1083_left

private def box17503_10_gram1084_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1083_left 0 0 1 8 (53122524400617) false).map Grid.toRows)
private def box17503_10_gram1084_left : Option (Grid 11) := box17503_10_gram1084_leftRows.map Grid.ofRows
private theorem box17503_10_gram1084_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1083_left 0 0 1 8 (53122524400617) false = box17503_10_gram1084_left := by decide +kernel

private def box17503_10_gram1084_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1083_left 0 0 1 8 (53122524400617) true).map Grid.toRows)
private def box17503_10_gram1084_right : Option (Grid 11) := box17503_10_gram1084_rightRows.map Grid.ofRows
private theorem box17503_10_gram1084_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1083_left 0 0 1 8 (53122524400617) true = box17503_10_gram1084_right := by decide +kernel

private def box17503_10_gram1085_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1084_left.bind (run row17503Orientation.signs 2 0x40314381))).map Grid.toRows)
private def box17503_10_gram1085_run0 : Option (Grid 11) := box17503_10_gram1085_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1085_run0_eq : (box17503_10_gram1084_left.bind (run row17503Orientation.signs 2 0x40314381)) = box17503_10_gram1085_run0 := by decide +kernel

private theorem box17503_10_gram1085_run : box17503_10_gram1084_left.bind (run row17503Orientation.signs 2 0x40314381) = box17503_10_gram1085_run0 :=
  box17503_10_gram1085_run0_eq

private def box17503_10_gram1085_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1085_run0 0 0 1 10 (173895602054986) false).map Grid.toRows)
private def box17503_10_gram1085_left : Option (Grid 11) := box17503_10_gram1085_leftRows.map Grid.ofRows
private theorem box17503_10_gram1085_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1085_run0 0 0 1 10 (173895602054986) false = box17503_10_gram1085_left := by decide +kernel

private def box17503_10_gram1085_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1085_run0 0 0 1 10 (173895602054986) true).map Grid.toRows)
private def box17503_10_gram1085_right : Option (Grid 11) := box17503_10_gram1085_rightRows.map Grid.ofRows
private theorem box17503_10_gram1085_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1085_run0 0 0 1 10 (173895602054986) true = box17503_10_gram1085_right := by decide +kernel

private def box17503_10_gram1086_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1085_left.bind (run row17503Orientation.signs 5 0xa180a14080a140a1a081))).map Grid.toRows)
private def box17503_10_gram1086_run0 : Option (Grid 11) := box17503_10_gram1086_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1086_run0_eq : (box17503_10_gram1085_left.bind (run row17503Orientation.signs 5 0xa180a14080a140a1a081)) = box17503_10_gram1086_run0 := by decide +kernel

private theorem box17503_10_gram1086_run : box17503_10_gram1085_left.bind (run row17503Orientation.signs 5 0xa180a14080a140a1a081) = box17503_10_gram1086_run0 :=
  box17503_10_gram1086_run0_eq

def box17503_10_gram1086 : Tree 11 := .close 5 0xa180a14080a140a1a081
private theorem box17503_10_gram1086_checked : box17503_10_gram1086.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1085_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1086_run (by decide +kernel)

private def box17503_10_gram1087_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1085_right.bind (run row17503Orientation.signs 8 0x8041403184a043a0a310431080a1a081a041a03140314310))).map Grid.toRows)
private def box17503_10_gram1087_run0 : Option (Grid 11) := box17503_10_gram1087_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1087_run0_eq : (box17503_10_gram1085_right.bind (run row17503Orientation.signs 8 0x8041403184a043a0a310431080a1a081a041a03140314310)) = box17503_10_gram1087_run0 := by decide +kernel

private def box17503_10_gram1087_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1087_run0.bind (run row17503Orientation.signs 4 0x8041403184a043a0))).map Grid.toRows)
private def box17503_10_gram1087_run8 : Option (Grid 11) := box17503_10_gram1087_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1087_run8_eq : (box17503_10_gram1087_run0.bind (run row17503Orientation.signs 4 0x8041403184a043a0)) = box17503_10_gram1087_run8 := by decide +kernel

private theorem box17503_10_gram1087_run : box17503_10_gram1085_right.bind (run row17503Orientation.signs 12 0x8041403184a043a0a310431080a1a081a041a03140314310) = box17503_10_gram1087_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x8041403184a043a0a310431080a1a081a041a03140314310 box17503_10_gram1087_run0_eq (box17503_10_gram1087_run8_eq)

def box17503_10_gram1087 : Tree 11 := .close 12 0x8041403184a043a0a310431080a1a081a041a03140314310
private theorem box17503_10_gram1087_checked : box17503_10_gram1087.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1085_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1087_run (by decide +kernel)

def box17503_10_gram1085 : Tree 11 := .split 2 0x40314381 1 10 (173895602054986) box17503_10_gram1086 box17503_10_gram1087
private theorem box17503_10_gram1085_checked : box17503_10_gram1085.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1084_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1085_run box17503_10_gram1085_left_eq box17503_10_gram1085_right_eq box17503_10_gram1086_checked box17503_10_gram1087_checked

private def box17503_10_gram1088_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1084_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_10_gram1088_run0 : Option (Grid 11) := box17503_10_gram1088_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1088_run0_eq : (box17503_10_gram1084_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_10_gram1088_run0 := by decide +kernel

private theorem box17503_10_gram1088_run : box17503_10_gram1084_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_10_gram1088_run0 :=
  box17503_10_gram1088_run0_eq

private def box17503_10_gram1088_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1088_run0 0 0 1 10 (173895602054986) false).map Grid.toRows)
private def box17503_10_gram1088_left : Option (Grid 11) := box17503_10_gram1088_leftRows.map Grid.ofRows
private theorem box17503_10_gram1088_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1088_run0 0 0 1 10 (173895602054986) false = box17503_10_gram1088_left := by decide +kernel

private def box17503_10_gram1088_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1088_run0 0 0 1 10 (173895602054986) true).map Grid.toRows)
private def box17503_10_gram1088_right : Option (Grid 11) := box17503_10_gram1088_rightRows.map Grid.ofRows
private theorem box17503_10_gram1088_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1088_run0 0 0 1 10 (173895602054986) true = box17503_10_gram1088_right := by decide +kernel

private theorem box17503_10_gram1089_run : box17503_10_gram1088_left.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram1088_left :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram1088_left

private def box17503_10_gram1089_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1088_left 0 0 8 10 (-73693011649734) false).map Grid.toRows)
private def box17503_10_gram1089_left : Option (Grid 11) := box17503_10_gram1089_leftRows.map Grid.ofRows
private theorem box17503_10_gram1089_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1088_left 0 0 8 10 (-73693011649734) false = box17503_10_gram1089_left := by decide +kernel

private def box17503_10_gram1089_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1088_left 0 0 8 10 (-73693011649734) true).map Grid.toRows)
private def box17503_10_gram1089_right : Option (Grid 11) := box17503_10_gram1089_rightRows.map Grid.ofRows
private theorem box17503_10_gram1089_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1088_left 0 0 8 10 (-73693011649734) true = box17503_10_gram1089_right := by decide +kernel

private theorem box17503_10_gram1090_run : box17503_10_gram1089_left.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram1089_left :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram1089_left

private def box17503_10_gram1090_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1089_left 0 0 1 8 (77426478609897) false).map Grid.toRows)
private def box17503_10_gram1090_left : Option (Grid 11) := box17503_10_gram1090_leftRows.map Grid.ofRows
private theorem box17503_10_gram1090_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1089_left 0 0 1 8 (77426478609897) false = box17503_10_gram1090_left := by decide +kernel

private def box17503_10_gram1090_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1089_left 0 0 1 8 (77426478609897) true).map Grid.toRows)
private def box17503_10_gram1090_right : Option (Grid 11) := box17503_10_gram1090_rightRows.map Grid.ofRows
private theorem box17503_10_gram1090_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1089_left 0 0 1 8 (77426478609897) true = box17503_10_gram1090_right := by decide +kernel

private def box17503_10_gram1091_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1090_left.bind (run row17503Orientation.signs 8 0x50a25092958290529281908180419231403182a032a021a09580a340a28593849184908443814081904184a082a0a250431050a840a1a0818031))).map Grid.toRows)
private def box17503_10_gram1091_run0 : Option (Grid 11) := box17503_10_gram1091_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1091_run0_eq : (box17503_10_gram1090_left.bind (run row17503Orientation.signs 8 0x50a25092958290529281908180419231403182a032a021a09580a340a28593849184908443814081904184a082a0a250431050a840a1a0818031)) = box17503_10_gram1091_run0 := by decide +kernel

private def box17503_10_gram1091_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1091_run0.bind (run row17503Orientation.signs 8 0x50a25092958290529281908180419231403182a032a021a09580a340a285938491849084438140819041))).map Grid.toRows)
private def box17503_10_gram1091_run8 : Option (Grid 11) := box17503_10_gram1091_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1091_run8_eq : (box17503_10_gram1091_run0.bind (run row17503Orientation.signs 8 0x50a25092958290529281908180419231403182a032a021a09580a340a285938491849084438140819041)) = box17503_10_gram1091_run8 := by decide +kernel

private def box17503_10_gram1091_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1091_run8.bind (run row17503Orientation.signs 8 0x50a25092958290529281908180419231403182a032a021a09580))).map Grid.toRows)
private def box17503_10_gram1091_run16 : Option (Grid 11) := box17503_10_gram1091_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1091_run16_eq : (box17503_10_gram1091_run8.bind (run row17503Orientation.signs 8 0x50a25092958290529281908180419231403182a032a021a09580)) = box17503_10_gram1091_run16 := by decide +kernel

private def box17503_10_gram1091_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1091_run16.bind (run row17503Orientation.signs 5 0x50a25092958290529281))).map Grid.toRows)
private def box17503_10_gram1091_run24 : Option (Grid 11) := box17503_10_gram1091_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1091_run24_eq : (box17503_10_gram1091_run16.bind (run row17503Orientation.signs 5 0x50a25092958290529281)) = box17503_10_gram1091_run24 := by decide +kernel

private theorem box17503_10_gram1091_run : box17503_10_gram1090_left.bind (run row17503Orientation.signs 29 0x50a25092958290529281908180419231403182a032a021a09580a340a28593849184908443814081904184a082a0a250431050a840a1a0818031) = box17503_10_gram1091_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x50a25092958290529281908180419231403182a032a021a09580a340a28593849184908443814081904184a082a0a250431050a840a1a0818031 box17503_10_gram1091_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x50a25092958290529281908180419231403182a032a021a09580a340a285938491849084438140819041 box17503_10_gram1091_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x50a25092958290529281908180419231403182a032a021a09580 box17503_10_gram1091_run16_eq (box17503_10_gram1091_run24_eq)))

def box17503_10_gram1091 : Tree 11 := .close 29 0x50a25092958290529281908180419231403182a032a021a09580a340a28593849184908443814081904184a082a0a250431050a840a1a0818031
private theorem box17503_10_gram1091_checked : box17503_10_gram1091.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1090_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1091_run (by decide +kernel)

private def box17503_10_gram1092_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1090_right.bind (run row17503Orientation.signs 8 0x51a4908140819041918484a040a1a0818031))).map Grid.toRows)
private def box17503_10_gram1092_run0 : Option (Grid 11) := box17503_10_gram1092_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1092_run0_eq : (box17503_10_gram1090_right.bind (run row17503Orientation.signs 8 0x51a4908140819041918484a040a1a0818031)) = box17503_10_gram1092_run0 := by decide +kernel

private def box17503_10_gram1092_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1092_run0.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box17503_10_gram1092_run8 : Option (Grid 11) := box17503_10_gram1092_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1092_run8_eq : (box17503_10_gram1092_run0.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_10_gram1092_run8 := by decide +kernel

private theorem box17503_10_gram1092_run : box17503_10_gram1090_right.bind (run row17503Orientation.signs 9 0x51a4908140819041918484a040a1a0818031) = box17503_10_gram1092_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x51a4908140819041918484a040a1a0818031 box17503_10_gram1092_run0_eq (box17503_10_gram1092_run8_eq)

private def box17503_10_gram1092_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1092_run8 0 0 1 10 (161370278254329) false).map Grid.toRows)
private def box17503_10_gram1092_left : Option (Grid 11) := box17503_10_gram1092_leftRows.map Grid.ofRows
private theorem box17503_10_gram1092_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1092_run8 0 0 1 10 (161370278254329) false = box17503_10_gram1092_left := by decide +kernel

private def box17503_10_gram1092_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1092_run8 0 0 1 10 (161370278254329) true).map Grid.toRows)
private def box17503_10_gram1092_right : Option (Grid 11) := box17503_10_gram1092_rightRows.map Grid.ofRows
private theorem box17503_10_gram1092_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1092_run8 0 0 1 10 (161370278254329) true = box17503_10_gram1092_right := by decide +kernel

private def box17503_10_gram1093_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1092_left.bind (run row17503Orientation.signs 8 0xa25143105198918484a0958051a850a8a081))).map Grid.toRows)
private def box17503_10_gram1093_run0 : Option (Grid 11) := box17503_10_gram1093_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1093_run0_eq : (box17503_10_gram1092_left.bind (run row17503Orientation.signs 8 0xa25143105198918484a0958051a850a8a081)) = box17503_10_gram1093_run0 := by decide +kernel

private def box17503_10_gram1093_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1093_run0.bind (run row17503Orientation.signs 1 0xa251))).map Grid.toRows)
private def box17503_10_gram1093_run8 : Option (Grid 11) := box17503_10_gram1093_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1093_run8_eq : (box17503_10_gram1093_run0.bind (run row17503Orientation.signs 1 0xa251)) = box17503_10_gram1093_run8 := by decide +kernel

private theorem box17503_10_gram1093_run : box17503_10_gram1092_left.bind (run row17503Orientation.signs 9 0xa25143105198918484a0958051a850a8a081) = box17503_10_gram1093_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa25143105198918484a0958051a850a8a081 box17503_10_gram1093_run0_eq (box17503_10_gram1093_run8_eq)

private def box17503_10_gram1093_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1093_run8 0 0 8 10 (-86218335450391) false).map Grid.toRows)
private def box17503_10_gram1093_left : Option (Grid 11) := box17503_10_gram1093_leftRows.map Grid.ofRows
private theorem box17503_10_gram1093_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1093_run8 0 0 8 10 (-86218335450391) false = box17503_10_gram1093_left := by decide +kernel

private def box17503_10_gram1093_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1093_run8 0 0 8 10 (-86218335450391) true).map Grid.toRows)
private def box17503_10_gram1093_right : Option (Grid 11) := box17503_10_gram1093_rightRows.map Grid.ofRows
private theorem box17503_10_gram1093_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1093_run8 0 0 8 10 (-86218335450391) true = box17503_10_gram1093_right := by decide +kernel

private def box17503_10_gram1094_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1093_left.bind (run row17503Orientation.signs 8 0x905292a1a981a92121a0a2859184908484a082a09580a25050a8))).map Grid.toRows)
private def box17503_10_gram1094_run0 : Option (Grid 11) := box17503_10_gram1094_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1094_run0_eq : (box17503_10_gram1093_left.bind (run row17503Orientation.signs 8 0x905292a1a981a92121a0a2859184908484a082a09580a25050a8)) = box17503_10_gram1094_run0 := by decide +kernel

private def box17503_10_gram1094_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1094_run0.bind (run row17503Orientation.signs 5 0x905292a1a981a92121a0))).map Grid.toRows)
private def box17503_10_gram1094_run8 : Option (Grid 11) := box17503_10_gram1094_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1094_run8_eq : (box17503_10_gram1094_run0.bind (run row17503Orientation.signs 5 0x905292a1a981a92121a0)) = box17503_10_gram1094_run8 := by decide +kernel

private theorem box17503_10_gram1094_run : box17503_10_gram1093_left.bind (run row17503Orientation.signs 13 0x905292a1a981a92121a0a2859184908484a082a09580a25050a8) = box17503_10_gram1094_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x905292a1a981a92121a0a2859184908484a082a09580a25050a8 box17503_10_gram1094_run0_eq (box17503_10_gram1094_run8_eq)

def box17503_10_gram1094 : Tree 11 := .close 13 0x905292a1a981a92121a0a2859184908484a082a09580a25050a8
private theorem box17503_10_gram1094_checked : box17503_10_gram1094.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1093_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1094_run (by decide +kernel)

private def box17503_10_gram1095_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1093_right.bind (run row17503Orientation.signs 8 0x809490524081923184a032a021a050a8a28593849184a3814381a081408184a082a0))).map Grid.toRows)
private def box17503_10_gram1095_run0 : Option (Grid 11) := box17503_10_gram1095_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1095_run0_eq : (box17503_10_gram1093_right.bind (run row17503Orientation.signs 8 0x809490524081923184a032a021a050a8a28593849184a3814381a081408184a082a0)) = box17503_10_gram1095_run0 := by decide +kernel

private def box17503_10_gram1095_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1095_run0.bind (run row17503Orientation.signs 8 0x809490524081923184a032a021a050a8a285))).map Grid.toRows)
private def box17503_10_gram1095_run8 : Option (Grid 11) := box17503_10_gram1095_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1095_run8_eq : (box17503_10_gram1095_run0.bind (run row17503Orientation.signs 8 0x809490524081923184a032a021a050a8a285)) = box17503_10_gram1095_run8 := by decide +kernel

private def box17503_10_gram1095_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1095_run8.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_10_gram1095_run16 : Option (Grid 11) := box17503_10_gram1095_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1095_run16_eq : (box17503_10_gram1095_run8.bind (run row17503Orientation.signs 1 0x8094)) = box17503_10_gram1095_run16 := by decide +kernel

private theorem box17503_10_gram1095_run : box17503_10_gram1093_right.bind (run row17503Orientation.signs 17 0x809490524081923184a032a021a050a8a28593849184a3814381a081408184a082a0) = box17503_10_gram1095_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x809490524081923184a032a021a050a8a28593849184a3814381a081408184a082a0 box17503_10_gram1095_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x809490524081923184a032a021a050a8a285 box17503_10_gram1095_run8_eq (box17503_10_gram1095_run16_eq))

def box17503_10_gram1095 : Tree 11 := .close 17 0x809490524081923184a032a021a050a8a28593849184a3814381a081408184a082a0
private theorem box17503_10_gram1095_checked : box17503_10_gram1095.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1093_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1095_run (by decide +kernel)

def box17503_10_gram1093 : Tree 11 := .split 9 0xa25143105198918484a0958051a850a8a081 8 10 (-86218335450391) box17503_10_gram1094 box17503_10_gram1095
private theorem box17503_10_gram1093_checked : box17503_10_gram1093.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1092_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1093_run box17503_10_gram1093_left_eq box17503_10_gram1093_right_eq box17503_10_gram1094_checked box17503_10_gram1095_checked

private def box17503_10_gram1096_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1092_right.bind (run row17503Orientation.signs 8 0x90a2a092905292a121a0a980a920a2859285906292a1908182a021a0a9809580a2859184605284a082a0a25050a8a041))).map Grid.toRows)
private def box17503_10_gram1096_run0 : Option (Grid 11) := box17503_10_gram1096_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1096_run0_eq : (box17503_10_gram1092_right.bind (run row17503Orientation.signs 8 0x90a2a092905292a121a0a980a920a2859285906292a1908182a021a0a9809580a2859184605284a082a0a25050a8a041)) = box17503_10_gram1096_run0 := by decide +kernel

private def box17503_10_gram1096_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1096_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a121a0a980a920a2859285906292a1908182a021a0a9809580))).map Grid.toRows)
private def box17503_10_gram1096_run8 : Option (Grid 11) := box17503_10_gram1096_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1096_run8_eq : (box17503_10_gram1096_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a121a0a980a920a2859285906292a1908182a021a0a9809580)) = box17503_10_gram1096_run8 := by decide +kernel

private def box17503_10_gram1096_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1096_run8.bind (run row17503Orientation.signs 8 0x90a2a092905292a121a0a980a920a285))).map Grid.toRows)
private def box17503_10_gram1096_run16 : Option (Grid 11) := box17503_10_gram1096_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1096_run16_eq : (box17503_10_gram1096_run8.bind (run row17503Orientation.signs 8 0x90a2a092905292a121a0a980a920a285)) = box17503_10_gram1096_run16 := by decide +kernel

private theorem box17503_10_gram1096_run : box17503_10_gram1092_right.bind (run row17503Orientation.signs 24 0x90a2a092905292a121a0a980a920a2859285906292a1908182a021a0a9809580a2859184605284a082a0a25050a8a041) = box17503_10_gram1096_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x90a2a092905292a121a0a980a920a2859285906292a1908182a021a0a9809580a2859184605284a082a0a25050a8a041 box17503_10_gram1096_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x90a2a092905292a121a0a980a920a2859285906292a1908182a021a0a9809580 box17503_10_gram1096_run8_eq (box17503_10_gram1096_run16_eq))

def box17503_10_gram1096 : Tree 11 := .close 24 0x90a2a092905292a121a0a980a920a2859285906292a1908182a021a0a9809580a2859184605284a082a0a25050a8a041
private theorem box17503_10_gram1096_checked : box17503_10_gram1096.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1092_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1096_run (by decide +kernel)

def box17503_10_gram1092 : Tree 11 := .split 9 0x51a4908140819041918484a040a1a0818031 1 10 (161370278254329) box17503_10_gram1093 box17503_10_gram1096
private theorem box17503_10_gram1092_checked : box17503_10_gram1092.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1090_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1092_run box17503_10_gram1092_left_eq box17503_10_gram1092_right_eq box17503_10_gram1093_checked box17503_10_gram1096_checked

def box17503_10_gram1090 : Tree 11 := .split 0 0x0 1 8 (77426478609897) box17503_10_gram1091 box17503_10_gram1092
private theorem box17503_10_gram1090_checked : box17503_10_gram1090.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1089_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1090_run box17503_10_gram1090_left_eq box17503_10_gram1090_right_eq box17503_10_gram1091_checked box17503_10_gram1092_checked

private def box17503_10_gram1097_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1089_right.bind (run row17503Orientation.signs 5 0x4381904184a040a1a081))).map Grid.toRows)
private def box17503_10_gram1097_run0 : Option (Grid 11) := box17503_10_gram1097_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1097_run0_eq : (box17503_10_gram1089_right.bind (run row17503Orientation.signs 5 0x4381904184a040a1a081)) = box17503_10_gram1097_run0 := by decide +kernel

private theorem box17503_10_gram1097_run : box17503_10_gram1089_right.bind (run row17503Orientation.signs 5 0x4381904184a040a1a081) = box17503_10_gram1097_run0 :=
  box17503_10_gram1097_run0_eq

private def box17503_10_gram1097_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1097_run0 0 0 1 8 (77426478609897) false).map Grid.toRows)
private def box17503_10_gram1097_left : Option (Grid 11) := box17503_10_gram1097_leftRows.map Grid.ofRows
private theorem box17503_10_gram1097_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1097_run0 0 0 1 8 (77426478609897) false = box17503_10_gram1097_left := by decide +kernel

private def box17503_10_gram1097_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1097_run0 0 0 1 8 (77426478609897) true).map Grid.toRows)
private def box17503_10_gram1097_right : Option (Grid 11) := box17503_10_gram1097_rightRows.map Grid.ofRows
private theorem box17503_10_gram1097_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1097_run0 0 0 1 8 (77426478609897) true = box17503_10_gram1097_right := by decide +kernel

private def box17503_10_gram1098_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1097_left.bind (run row17503Orientation.signs 6 0x8041403184a043104381a081))).map Grid.toRows)
private def box17503_10_gram1098_run0 : Option (Grid 11) := box17503_10_gram1098_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1098_run0_eq : (box17503_10_gram1097_left.bind (run row17503Orientation.signs 6 0x8041403184a043104381a081)) = box17503_10_gram1098_run0 := by decide +kernel

private theorem box17503_10_gram1098_run : box17503_10_gram1097_left.bind (run row17503Orientation.signs 6 0x8041403184a043104381a081) = box17503_10_gram1098_run0 :=
  box17503_10_gram1098_run0_eq

def box17503_10_gram1098 : Tree 11 := .close 6 0x8041403184a043104381a081
private theorem box17503_10_gram1098_checked : box17503_10_gram1098.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1097_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1098_run (by decide +kernel)

private def box17503_10_gram1099_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1097_right.bind (run row17503Orientation.signs 8 0x809490529231403132a021a095804310a285918490849381a341403184a082a0a250431050a891844381a081803140314310))).map Grid.toRows)
private def box17503_10_gram1099_run0 : Option (Grid 11) := box17503_10_gram1099_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1099_run0_eq : (box17503_10_gram1097_right.bind (run row17503Orientation.signs 8 0x809490529231403132a021a095804310a285918490849381a341403184a082a0a250431050a891844381a081803140314310)) = box17503_10_gram1099_run0 := by decide +kernel

private def box17503_10_gram1099_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1099_run0.bind (run row17503Orientation.signs 8 0x809490529231403132a021a095804310a285918490849381a341403184a082a0a250))).map Grid.toRows)
private def box17503_10_gram1099_run8 : Option (Grid 11) := box17503_10_gram1099_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1099_run8_eq : (box17503_10_gram1099_run0.bind (run row17503Orientation.signs 8 0x809490529231403132a021a095804310a285918490849381a341403184a082a0a250)) = box17503_10_gram1099_run8 := by decide +kernel

private def box17503_10_gram1099_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1099_run8.bind (run row17503Orientation.signs 8 0x809490529231403132a021a095804310a285))).map Grid.toRows)
private def box17503_10_gram1099_run16 : Option (Grid 11) := box17503_10_gram1099_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1099_run16_eq : (box17503_10_gram1099_run8.bind (run row17503Orientation.signs 8 0x809490529231403132a021a095804310a285)) = box17503_10_gram1099_run16 := by decide +kernel

private def box17503_10_gram1099_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1099_run16.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_10_gram1099_run24 : Option (Grid 11) := box17503_10_gram1099_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1099_run24_eq : (box17503_10_gram1099_run16.bind (run row17503Orientation.signs 1 0x8094)) = box17503_10_gram1099_run24 := by decide +kernel

private theorem box17503_10_gram1099_run : box17503_10_gram1097_right.bind (run row17503Orientation.signs 25 0x809490529231403132a021a095804310a285918490849381a341403184a082a0a250431050a891844381a081803140314310) = box17503_10_gram1099_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x809490529231403132a021a095804310a285918490849381a341403184a082a0a250431050a891844381a081803140314310 box17503_10_gram1099_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x809490529231403132a021a095804310a285918490849381a341403184a082a0a250 box17503_10_gram1099_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x809490529231403132a021a095804310a285 box17503_10_gram1099_run16_eq (box17503_10_gram1099_run24_eq)))

def box17503_10_gram1099 : Tree 11 := .close 25 0x809490529231403132a021a095804310a285918490849381a341403184a082a0a250431050a891844381a081803140314310
private theorem box17503_10_gram1099_checked : box17503_10_gram1099.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1097_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1099_run (by decide +kernel)

def box17503_10_gram1097 : Tree 11 := .split 5 0x4381904184a040a1a081 1 8 (77426478609897) box17503_10_gram1098 box17503_10_gram1099
private theorem box17503_10_gram1097_checked : box17503_10_gram1097.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1089_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1097_run box17503_10_gram1097_left_eq box17503_10_gram1097_right_eq box17503_10_gram1098_checked box17503_10_gram1099_checked

def box17503_10_gram1089 : Tree 11 := .split 0 0x0 8 10 (-73693011649734) box17503_10_gram1090 box17503_10_gram1097
private theorem box17503_10_gram1089_checked : box17503_10_gram1089.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1088_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1089_run box17503_10_gram1089_left_eq box17503_10_gram1089_right_eq box17503_10_gram1090_checked box17503_10_gram1097_checked

private def box17503_10_gram1100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1088_right.bind (run row17503Orientation.signs 2 0xa041a031))).map Grid.toRows)
private def box17503_10_gram1100_run0 : Option (Grid 11) := box17503_10_gram1100_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1100_run0_eq : (box17503_10_gram1088_right.bind (run row17503Orientation.signs 2 0xa041a031)) = box17503_10_gram1100_run0 := by decide +kernel

private theorem box17503_10_gram1100_run : box17503_10_gram1088_right.bind (run row17503Orientation.signs 2 0xa041a031) = box17503_10_gram1100_run0 :=
  box17503_10_gram1100_run0_eq

private def box17503_10_gram1100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1100_run0 0 0 8 10 (-73693011649734) false).map Grid.toRows)
private def box17503_10_gram1100_left : Option (Grid 11) := box17503_10_gram1100_leftRows.map Grid.ofRows
private theorem box17503_10_gram1100_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1100_run0 0 0 8 10 (-73693011649734) false = box17503_10_gram1100_left := by decide +kernel

private def box17503_10_gram1100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1100_run0 0 0 8 10 (-73693011649734) true).map Grid.toRows)
private def box17503_10_gram1100_right : Option (Grid 11) := box17503_10_gram1100_rightRows.map Grid.ofRows
private theorem box17503_10_gram1100_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1100_run0 0 0 8 10 (-73693011649734) true = box17503_10_gram1100_right := by decide +kernel

private theorem box17503_10_gram1101_run : box17503_10_gram1100_left.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram1100_left :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram1100_left

private def box17503_10_gram1101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1100_left 0 0 1 8 (77426478609897) false).map Grid.toRows)
private def box17503_10_gram1101_left : Option (Grid 11) := box17503_10_gram1101_leftRows.map Grid.ofRows
private theorem box17503_10_gram1101_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1100_left 0 0 1 8 (77426478609897) false = box17503_10_gram1101_left := by decide +kernel

private def box17503_10_gram1101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1100_left 0 0 1 8 (77426478609897) true).map Grid.toRows)
private def box17503_10_gram1101_right : Option (Grid 11) := box17503_10_gram1101_rightRows.map Grid.ofRows
private theorem box17503_10_gram1101_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1100_left 0 0 1 8 (77426478609897) true = box17503_10_gram1101_right := by decide +kernel

private def box17503_10_gram1102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1101_left.bind (run row17503Orientation.signs 8 0x90a29052908192a0a940a920918495a392a3a94393819081a3418431403132a0a980431053a89076a28570a4918490819041403184a060524381408184a082a0a250431050a891a4a98340a19781a381a081708187318031))).map Grid.toRows)
private def box17503_10_gram1102_run0 : Option (Grid 11) := box17503_10_gram1102_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1102_run0_eq : (box17503_10_gram1101_left.bind (run row17503Orientation.signs 8 0x90a29052908192a0a940a920918495a392a3a94393819081a3418431403132a0a980431053a89076a28570a4918490819041403184a060524381408184a082a0a250431050a891a4a98340a19781a381a081708187318031)) = box17503_10_gram1102_run0 := by decide +kernel

private def box17503_10_gram1102_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1102_run0.bind (run row17503Orientation.signs 8 0x90a29052908192a0a940a920918495a392a3a94393819081a3418431403132a0a980431053a89076a28570a4918490819041403184a060524381408184a082a0a250431050a891a4))).map Grid.toRows)
private def box17503_10_gram1102_run8 : Option (Grid 11) := box17503_10_gram1102_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1102_run8_eq : (box17503_10_gram1102_run0.bind (run row17503Orientation.signs 8 0x90a29052908192a0a940a920918495a392a3a94393819081a3418431403132a0a980431053a89076a28570a4918490819041403184a060524381408184a082a0a250431050a891a4)) = box17503_10_gram1102_run8 := by decide +kernel

private def box17503_10_gram1102_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1102_run8.bind (run row17503Orientation.signs 8 0x90a29052908192a0a940a920918495a392a3a94393819081a3418431403132a0a980431053a89076a28570a4918490819041403184a06052))).map Grid.toRows)
private def box17503_10_gram1102_run16 : Option (Grid 11) := box17503_10_gram1102_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1102_run16_eq : (box17503_10_gram1102_run8.bind (run row17503Orientation.signs 8 0x90a29052908192a0a940a920918495a392a3a94393819081a3418431403132a0a980431053a89076a28570a4918490819041403184a06052)) = box17503_10_gram1102_run16 := by decide +kernel

private def box17503_10_gram1102_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1102_run16.bind (run row17503Orientation.signs 8 0x90a29052908192a0a940a920918495a392a3a94393819081a3418431403132a0a980431053a89076))).map Grid.toRows)
private def box17503_10_gram1102_run24 : Option (Grid 11) := box17503_10_gram1102_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1102_run24_eq : (box17503_10_gram1102_run16.bind (run row17503Orientation.signs 8 0x90a29052908192a0a940a920918495a392a3a94393819081a3418431403132a0a980431053a89076)) = box17503_10_gram1102_run24 := by decide +kernel

private def box17503_10_gram1102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1102_run24.bind (run row17503Orientation.signs 8 0x90a29052908192a0a940a920918495a392a3a94393819081))).map Grid.toRows)
private def box17503_10_gram1102_run32 : Option (Grid 11) := box17503_10_gram1102_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1102_run32_eq : (box17503_10_gram1102_run24.bind (run row17503Orientation.signs 8 0x90a29052908192a0a940a920918495a392a3a94393819081)) = box17503_10_gram1102_run32 := by decide +kernel

private def box17503_10_gram1102_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1102_run32.bind (run row17503Orientation.signs 4 0x90a29052908192a0))).map Grid.toRows)
private def box17503_10_gram1102_run40 : Option (Grid 11) := box17503_10_gram1102_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1102_run40_eq : (box17503_10_gram1102_run32.bind (run row17503Orientation.signs 4 0x90a29052908192a0)) = box17503_10_gram1102_run40 := by decide +kernel

private theorem box17503_10_gram1102_run : box17503_10_gram1101_left.bind (run row17503Orientation.signs 44 0x90a29052908192a0a940a920918495a392a3a94393819081a3418431403132a0a980431053a89076a28570a4918490819041403184a060524381408184a082a0a250431050a891a4a98340a19781a381a081708187318031) = box17503_10_gram1102_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x90a29052908192a0a940a920918495a392a3a94393819081a3418431403132a0a980431053a89076a28570a4918490819041403184a060524381408184a082a0a250431050a891a4a98340a19781a381a081708187318031 box17503_10_gram1102_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x90a29052908192a0a940a920918495a392a3a94393819081a3418431403132a0a980431053a89076a28570a4918490819041403184a060524381408184a082a0a250431050a891a4 box17503_10_gram1102_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x90a29052908192a0a940a920918495a392a3a94393819081a3418431403132a0a980431053a89076a28570a4918490819041403184a06052 box17503_10_gram1102_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x90a29052908192a0a940a920918495a392a3a94393819081a3418431403132a0a980431053a89076 box17503_10_gram1102_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x90a29052908192a0a940a920918495a392a3a94393819081 box17503_10_gram1102_run32_eq (box17503_10_gram1102_run40_eq)))))

def box17503_10_gram1102 : Tree 11 := .close 44 0x90a29052908192a0a940a920918495a392a3a94393819081a3418431403132a0a980431053a89076a28570a4918490819041403184a060524381408184a082a0a250431050a891a4a98340a19781a381a081708187318031
private theorem box17503_10_gram1102_checked : box17503_10_gram1102.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1101_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1102_run (by decide +kernel)

private def box17503_10_gram1103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1101_right.bind (run row17503Orientation.signs 3 0x91a4a0818031))).map Grid.toRows)
private def box17503_10_gram1103_run0 : Option (Grid 11) := box17503_10_gram1103_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1103_run0_eq : (box17503_10_gram1101_right.bind (run row17503Orientation.signs 3 0x91a4a0818031)) = box17503_10_gram1103_run0 := by decide +kernel

private theorem box17503_10_gram1103_run : box17503_10_gram1101_right.bind (run row17503Orientation.signs 3 0x91a4a0818031) = box17503_10_gram1103_run0 :=
  box17503_10_gram1103_run0_eq

private def box17503_10_gram1103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1103_run0 0 0 1 10 (186420925855643) false).map Grid.toRows)
private def box17503_10_gram1103_left : Option (Grid 11) := box17503_10_gram1103_leftRows.map Grid.ofRows
private theorem box17503_10_gram1103_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1103_run0 0 0 1 10 (186420925855643) false = box17503_10_gram1103_left := by decide +kernel

private def box17503_10_gram1103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1103_run0 0 0 1 10 (186420925855643) true).map Grid.toRows)
private def box17503_10_gram1103_right : Option (Grid 11) := box17503_10_gram1103_rightRows.map Grid.ofRows
private theorem box17503_10_gram1103_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1103_run0 0 0 1 10 (186420925855643) true = box17503_10_gram1103_right := by decide +kernel

private def box17503_10_gram1104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1103_left.bind (run row17503Orientation.signs 8 0x91a4a980908191a4a980908191a482a0a980a2856052904182a0a25050a891a440a1a981a081))).map Grid.toRows)
private def box17503_10_gram1104_run0 : Option (Grid 11) := box17503_10_gram1104_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1104_run0_eq : (box17503_10_gram1103_left.bind (run row17503Orientation.signs 8 0x91a4a980908191a4a980908191a482a0a980a2856052904182a0a25050a891a440a1a981a081)) = box17503_10_gram1104_run0 := by decide +kernel

private def box17503_10_gram1104_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1104_run0.bind (run row17503Orientation.signs 8 0x91a4a980908191a4a980908191a482a0a980a2856052))).map Grid.toRows)
private def box17503_10_gram1104_run8 : Option (Grid 11) := box17503_10_gram1104_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1104_run8_eq : (box17503_10_gram1104_run0.bind (run row17503Orientation.signs 8 0x91a4a980908191a4a980908191a482a0a980a2856052)) = box17503_10_gram1104_run8 := by decide +kernel

private def box17503_10_gram1104_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1104_run8.bind (run row17503Orientation.signs 3 0x91a4a9809081))).map Grid.toRows)
private def box17503_10_gram1104_run16 : Option (Grid 11) := box17503_10_gram1104_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1104_run16_eq : (box17503_10_gram1104_run8.bind (run row17503Orientation.signs 3 0x91a4a9809081)) = box17503_10_gram1104_run16 := by decide +kernel

private theorem box17503_10_gram1104_run : box17503_10_gram1103_left.bind (run row17503Orientation.signs 19 0x91a4a980908191a4a980908191a482a0a980a2856052904182a0a25050a891a440a1a981a081) = box17503_10_gram1104_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x91a4a980908191a4a980908191a482a0a980a2856052904182a0a25050a891a440a1a981a081 box17503_10_gram1104_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x91a4a980908191a4a980908191a482a0a980a2856052 box17503_10_gram1104_run8_eq (box17503_10_gram1104_run16_eq))

private def box17503_10_gram1104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1104_run16 0 0 8 10 (-86218335450391) false).map Grid.toRows)
private def box17503_10_gram1104_left : Option (Grid 11) := box17503_10_gram1104_leftRows.map Grid.ofRows
private theorem box17503_10_gram1104_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1104_run16 0 0 8 10 (-86218335450391) false = box17503_10_gram1104_left := by decide +kernel

private def box17503_10_gram1104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1104_run16 0 0 8 10 (-86218335450391) true).map Grid.toRows)
private def box17503_10_gram1104_right : Option (Grid 11) := box17503_10_gram1104_rightRows.map Grid.ofRows
private theorem box17503_10_gram1104_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1104_run16 0 0 8 10 (-86218335450391) true = box17503_10_gram1104_right := by decide +kernel

private def box17503_10_gram1105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1104_left.bind (run row17503Orientation.signs 8 0xa940a920a21021a991a891a490a4905292a121a0a9809580a920a28591849062605292a19081408184a021a0a98050a882a5a285918490629081408184a0))).map Grid.toRows)
private def box17503_10_gram1105_run0 : Option (Grid 11) := box17503_10_gram1105_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1105_run0_eq : (box17503_10_gram1104_left.bind (run row17503Orientation.signs 8 0xa940a920a21021a991a891a490a4905292a121a0a9809580a920a28591849062605292a19081408184a021a0a98050a882a5a285918490629081408184a0)) = box17503_10_gram1105_run0 := by decide +kernel

private def box17503_10_gram1105_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1105_run0.bind (run row17503Orientation.signs 8 0xa940a920a21021a991a891a490a4905292a121a0a9809580a920a28591849062605292a19081408184a021a0a980))).map Grid.toRows)
private def box17503_10_gram1105_run8 : Option (Grid 11) := box17503_10_gram1105_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1105_run8_eq : (box17503_10_gram1105_run0.bind (run row17503Orientation.signs 8 0xa940a920a21021a991a891a490a4905292a121a0a9809580a920a28591849062605292a19081408184a021a0a980)) = box17503_10_gram1105_run8 := by decide +kernel

private def box17503_10_gram1105_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1105_run8.bind (run row17503Orientation.signs 8 0xa940a920a21021a991a891a490a4905292a121a0a9809580a920a2859184))).map Grid.toRows)
private def box17503_10_gram1105_run16 : Option (Grid 11) := box17503_10_gram1105_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1105_run16_eq : (box17503_10_gram1105_run8.bind (run row17503Orientation.signs 8 0xa940a920a21021a991a891a490a4905292a121a0a9809580a920a2859184)) = box17503_10_gram1105_run16 := by decide +kernel

private def box17503_10_gram1105_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1105_run16.bind (run row17503Orientation.signs 7 0xa940a920a21021a991a891a490a4))).map Grid.toRows)
private def box17503_10_gram1105_run24 : Option (Grid 11) := box17503_10_gram1105_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1105_run24_eq : (box17503_10_gram1105_run16.bind (run row17503Orientation.signs 7 0xa940a920a21021a991a891a490a4)) = box17503_10_gram1105_run24 := by decide +kernel

private theorem box17503_10_gram1105_run : box17503_10_gram1104_left.bind (run row17503Orientation.signs 31 0xa940a920a21021a991a891a490a4905292a121a0a9809580a920a28591849062605292a19081408184a021a0a98050a882a5a285918490629081408184a0) = box17503_10_gram1105_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0xa940a920a21021a991a891a490a4905292a121a0a9809580a920a28591849062605292a19081408184a021a0a98050a882a5a285918490629081408184a0 box17503_10_gram1105_run0_eq (run_from_eq row17503Orientation.signs 8 15 0xa940a920a21021a991a891a490a4905292a121a0a9809580a920a28591849062605292a19081408184a021a0a980 box17503_10_gram1105_run8_eq (run_from_eq row17503Orientation.signs 8 7 0xa940a920a21021a991a891a490a4905292a121a0a9809580a920a2859184 box17503_10_gram1105_run16_eq (box17503_10_gram1105_run24_eq)))

def box17503_10_gram1105 : Tree 11 := .close 31 0xa940a920a21021a991a891a490a4905292a121a0a9809580a920a28591849062605292a19081408184a021a0a98050a882a5a285918490629081408184a0
private theorem box17503_10_gram1105_checked : box17503_10_gram1105.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1104_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1105_run (by decide +kernel)

private def box17503_10_gram1106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1104_right.bind (run row17503Orientation.signs 8 0x90a2905292a1908121a0a2859184a9439381438184a082a09580a3104310918484a140a1a081))).map Grid.toRows)
private def box17503_10_gram1106_run0 : Option (Grid 11) := box17503_10_gram1106_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1106_run0_eq : (box17503_10_gram1104_right.bind (run row17503Orientation.signs 8 0x90a2905292a1908121a0a2859184a9439381438184a082a09580a3104310918484a140a1a081)) = box17503_10_gram1106_run0 := by decide +kernel

private def box17503_10_gram1106_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1106_run0.bind (run row17503Orientation.signs 8 0x90a2905292a1908121a0a2859184a9439381438184a0))).map Grid.toRows)
private def box17503_10_gram1106_run8 : Option (Grid 11) := box17503_10_gram1106_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1106_run8_eq : (box17503_10_gram1106_run0.bind (run row17503Orientation.signs 8 0x90a2905292a1908121a0a2859184a9439381438184a0)) = box17503_10_gram1106_run8 := by decide +kernel

private def box17503_10_gram1106_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1106_run8.bind (run row17503Orientation.signs 3 0x90a2905292a1))).map Grid.toRows)
private def box17503_10_gram1106_run16 : Option (Grid 11) := box17503_10_gram1106_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1106_run16_eq : (box17503_10_gram1106_run8.bind (run row17503Orientation.signs 3 0x90a2905292a1)) = box17503_10_gram1106_run16 := by decide +kernel

private theorem box17503_10_gram1106_run : box17503_10_gram1104_right.bind (run row17503Orientation.signs 19 0x90a2905292a1908121a0a2859184a9439381438184a082a09580a3104310918484a140a1a081) = box17503_10_gram1106_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x90a2905292a1908121a0a2859184a9439381438184a082a09580a3104310918484a140a1a081 box17503_10_gram1106_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x90a2905292a1908121a0a2859184a9439381438184a0 box17503_10_gram1106_run8_eq (box17503_10_gram1106_run16_eq))

def box17503_10_gram1106 : Tree 11 := .close 19 0x90a2905292a1908121a0a2859184a9439381438184a082a09580a3104310918484a140a1a081
private theorem box17503_10_gram1106_checked : box17503_10_gram1106.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1104_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1106_run (by decide +kernel)

def box17503_10_gram1104 : Tree 11 := .split 19 0x91a4a980908191a4a980908191a482a0a980a2856052904182a0a25050a891a440a1a981a081 8 10 (-86218335450391) box17503_10_gram1105 box17503_10_gram1106
private theorem box17503_10_gram1104_checked : box17503_10_gram1104.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1103_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1104_run box17503_10_gram1104_left_eq box17503_10_gram1104_right_eq box17503_10_gram1105_checked box17503_10_gram1106_checked

private def box17503_10_gram1107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1103_right.bind (run row17503Orientation.signs 8 0x91a4a9803210908121a0a28591a4a981904182a0a28591a46052a98182a0a250a31050a891a487a140a1a981a041))).map Grid.toRows)
private def box17503_10_gram1107_run0 : Option (Grid 11) := box17503_10_gram1107_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1107_run0_eq : (box17503_10_gram1103_right.bind (run row17503Orientation.signs 8 0x91a4a9803210908121a0a28591a4a981904182a0a28591a46052a98182a0a250a31050a891a487a140a1a981a041)) = box17503_10_gram1107_run0 := by decide +kernel

private def box17503_10_gram1107_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1107_run0.bind (run row17503Orientation.signs 8 0x91a4a9803210908121a0a28591a4a981904182a0a28591a46052a98182a0))).map Grid.toRows)
private def box17503_10_gram1107_run8 : Option (Grid 11) := box17503_10_gram1107_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1107_run8_eq : (box17503_10_gram1107_run0.bind (run row17503Orientation.signs 8 0x91a4a9803210908121a0a28591a4a981904182a0a28591a46052a98182a0)) = box17503_10_gram1107_run8 := by decide +kernel

private def box17503_10_gram1107_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1107_run8.bind (run row17503Orientation.signs 7 0x91a4a9803210908121a0a28591a4))).map Grid.toRows)
private def box17503_10_gram1107_run16 : Option (Grid 11) := box17503_10_gram1107_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1107_run16_eq : (box17503_10_gram1107_run8.bind (run row17503Orientation.signs 7 0x91a4a9803210908121a0a28591a4)) = box17503_10_gram1107_run16 := by decide +kernel

private theorem box17503_10_gram1107_run : box17503_10_gram1103_right.bind (run row17503Orientation.signs 23 0x91a4a9803210908121a0a28591a4a981904182a0a28591a46052a98182a0a250a31050a891a487a140a1a981a041) = box17503_10_gram1107_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x91a4a9803210908121a0a28591a4a981904182a0a28591a46052a98182a0a250a31050a891a487a140a1a981a041 box17503_10_gram1107_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x91a4a9803210908121a0a28591a4a981904182a0a28591a46052a98182a0 box17503_10_gram1107_run8_eq (box17503_10_gram1107_run16_eq))

private def box17503_10_gram1107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1107_run16 0 0 8 10 (-86218335450391) false).map Grid.toRows)
private def box17503_10_gram1107_left : Option (Grid 11) := box17503_10_gram1107_leftRows.map Grid.ofRows
private theorem box17503_10_gram1107_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1107_run16 0 0 8 10 (-86218335450391) false = box17503_10_gram1107_left := by decide +kernel

private def box17503_10_gram1107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1107_run16 0 0 8 10 (-86218335450391) true).map Grid.toRows)
private def box17503_10_gram1107_right : Option (Grid 11) := box17503_10_gram1107_rightRows.map Grid.ofRows
private theorem box17503_10_gram1107_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1107_run16 0 0 8 10 (-86218335450391) true = box17503_10_gram1107_right := by decide +kernel

private def box17503_10_gram1108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1107_left.bind (run row17503Orientation.signs 8 0x10a440a2a042429692a39381408142a0a980648086a7a28591a487a184a19081a980))).map Grid.toRows)
private def box17503_10_gram1108_run0 : Option (Grid 11) := box17503_10_gram1108_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1108_run0_eq : (box17503_10_gram1107_left.bind (run row17503Orientation.signs 8 0x10a440a2a042429692a39381408142a0a980648086a7a28591a487a184a19081a980)) = box17503_10_gram1108_run0 := by decide +kernel

private def box17503_10_gram1108_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1108_run0.bind (run row17503Orientation.signs 8 0x10a440a2a042429692a39381408142a0a980))).map Grid.toRows)
private def box17503_10_gram1108_run8 : Option (Grid 11) := box17503_10_gram1108_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1108_run8_eq : (box17503_10_gram1108_run0.bind (run row17503Orientation.signs 8 0x10a440a2a042429692a39381408142a0a980)) = box17503_10_gram1108_run8 := by decide +kernel

private def box17503_10_gram1108_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1108_run8.bind (run row17503Orientation.signs 1 0x10a4))).map Grid.toRows)
private def box17503_10_gram1108_run16 : Option (Grid 11) := box17503_10_gram1108_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1108_run16_eq : (box17503_10_gram1108_run8.bind (run row17503Orientation.signs 1 0x10a4)) = box17503_10_gram1108_run16 := by decide +kernel

private theorem box17503_10_gram1108_run : box17503_10_gram1107_left.bind (run row17503Orientation.signs 17 0x10a440a2a042429692a39381408142a0a980648086a7a28591a487a184a19081a980) = box17503_10_gram1108_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x10a440a2a042429692a39381408142a0a980648086a7a28591a487a184a19081a980 box17503_10_gram1108_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x10a440a2a042429692a39381408142a0a980 box17503_10_gram1108_run8_eq (box17503_10_gram1108_run16_eq))

def box17503_10_gram1108 : Tree 11 := .close 17 0x10a440a2a042429692a39381408142a0a980648086a7a28591a487a184a19081a980
private theorem box17503_10_gram1108_checked : box17503_10_gram1108.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1107_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1108_run (by decide +kernel)

private def box17503_10_gram1109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1107_right.bind (run row17503Orientation.signs 8 0xa240429692a3a943938142a0648093a8a2856052438184a082a032a0a310431050a886a740a1a081))).map Grid.toRows)
private def box17503_10_gram1109_run0 : Option (Grid 11) := box17503_10_gram1109_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1109_run0_eq : (box17503_10_gram1107_right.bind (run row17503Orientation.signs 8 0xa240429692a3a943938142a0648093a8a2856052438184a082a032a0a310431050a886a740a1a081)) = box17503_10_gram1109_run0 := by decide +kernel

private def box17503_10_gram1109_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1109_run0.bind (run row17503Orientation.signs 8 0xa240429692a3a943938142a0648093a8a2856052438184a0))).map Grid.toRows)
private def box17503_10_gram1109_run8 : Option (Grid 11) := box17503_10_gram1109_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1109_run8_eq : (box17503_10_gram1109_run0.bind (run row17503Orientation.signs 8 0xa240429692a3a943938142a0648093a8a2856052438184a0)) = box17503_10_gram1109_run8 := by decide +kernel

private def box17503_10_gram1109_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1109_run8.bind (run row17503Orientation.signs 4 0xa240429692a3a943))).map Grid.toRows)
private def box17503_10_gram1109_run16 : Option (Grid 11) := box17503_10_gram1109_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1109_run16_eq : (box17503_10_gram1109_run8.bind (run row17503Orientation.signs 4 0xa240429692a3a943)) = box17503_10_gram1109_run16 := by decide +kernel

private theorem box17503_10_gram1109_run : box17503_10_gram1107_right.bind (run row17503Orientation.signs 20 0xa240429692a3a943938142a0648093a8a2856052438184a082a032a0a310431050a886a740a1a081) = box17503_10_gram1109_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa240429692a3a943938142a0648093a8a2856052438184a082a032a0a310431050a886a740a1a081 box17503_10_gram1109_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa240429692a3a943938142a0648093a8a2856052438184a0 box17503_10_gram1109_run8_eq (box17503_10_gram1109_run16_eq))

def box17503_10_gram1109 : Tree 11 := .close 20 0xa240429692a3a943938142a0648093a8a2856052438184a082a032a0a310431050a886a740a1a081
private theorem box17503_10_gram1109_checked : box17503_10_gram1109.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1107_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1109_run (by decide +kernel)

def box17503_10_gram1107 : Tree 11 := .split 23 0x91a4a9803210908121a0a28591a4a981904182a0a28591a46052a98182a0a250a31050a891a487a140a1a981a041 8 10 (-86218335450391) box17503_10_gram1108 box17503_10_gram1109
private theorem box17503_10_gram1107_checked : box17503_10_gram1107.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1103_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1107_run box17503_10_gram1107_left_eq box17503_10_gram1107_right_eq box17503_10_gram1108_checked box17503_10_gram1109_checked

def box17503_10_gram1103 : Tree 11 := .split 3 0x91a4a0818031 1 10 (186420925855643) box17503_10_gram1104 box17503_10_gram1107
private theorem box17503_10_gram1103_checked : box17503_10_gram1103.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1101_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1103_run box17503_10_gram1103_left_eq box17503_10_gram1103_right_eq box17503_10_gram1104_checked box17503_10_gram1107_checked

def box17503_10_gram1101 : Tree 11 := .split 0 0x0 1 8 (77426478609897) box17503_10_gram1102 box17503_10_gram1103
private theorem box17503_10_gram1101_checked : box17503_10_gram1101.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1100_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1101_run box17503_10_gram1101_left_eq box17503_10_gram1101_right_eq box17503_10_gram1102_checked box17503_10_gram1103_checked

private def box17503_10_gram1110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1100_right.bind (run row17503Orientation.signs 8 0xa28584a082a0a28582a0a28582a040a1a081))).map Grid.toRows)
private def box17503_10_gram1110_run0 : Option (Grid 11) := box17503_10_gram1110_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1110_run0_eq : (box17503_10_gram1100_right.bind (run row17503Orientation.signs 8 0xa28584a082a0a28582a0a28582a040a1a081)) = box17503_10_gram1110_run0 := by decide +kernel

private def box17503_10_gram1110_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1110_run0.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_10_gram1110_run8 : Option (Grid 11) := box17503_10_gram1110_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1110_run8_eq : (box17503_10_gram1110_run0.bind (run row17503Orientation.signs 1 0xa285)) = box17503_10_gram1110_run8 := by decide +kernel

private theorem box17503_10_gram1110_run : box17503_10_gram1100_right.bind (run row17503Orientation.signs 9 0xa28584a082a0a28582a0a28582a040a1a081) = box17503_10_gram1110_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa28584a082a0a28582a0a28582a040a1a081 box17503_10_gram1110_run0_eq (box17503_10_gram1110_run8_eq)

private def box17503_10_gram1110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1110_run8 0 0 1 8 (77426478609897) false).map Grid.toRows)
private def box17503_10_gram1110_left : Option (Grid 11) := box17503_10_gram1110_leftRows.map Grid.ofRows
private theorem box17503_10_gram1110_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1110_run8 0 0 1 8 (77426478609897) false = box17503_10_gram1110_left := by decide +kernel

private def box17503_10_gram1110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1110_run8 0 0 1 8 (77426478609897) true).map Grid.toRows)
private def box17503_10_gram1110_right : Option (Grid 11) := box17503_10_gram1110_rightRows.map Grid.ofRows
private theorem box17503_10_gram1110_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1110_run8 0 0 1 8 (77426478609897) true = box17503_10_gram1110_right := by decide +kernel

private def box17503_10_gram1111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1110_left.bind (run row17503Orientation.signs 8 0xa2102198a28592859184954393814381a041843184a054a082a0a180a140431053a850a89184a381a0814081843180314310))).map Grid.toRows)
private def box17503_10_gram1111_run0 : Option (Grid 11) := box17503_10_gram1111_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1111_run0_eq : (box17503_10_gram1110_left.bind (run row17503Orientation.signs 8 0xa2102198a28592859184954393814381a041843184a054a082a0a180a140431053a850a89184a381a0814081843180314310)) = box17503_10_gram1111_run0 := by decide +kernel

private def box17503_10_gram1111_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1111_run0.bind (run row17503Orientation.signs 8 0xa2102198a28592859184954393814381a041843184a054a082a0a180a140431053a8))).map Grid.toRows)
private def box17503_10_gram1111_run8 : Option (Grid 11) := box17503_10_gram1111_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1111_run8_eq : (box17503_10_gram1111_run0.bind (run row17503Orientation.signs 8 0xa2102198a28592859184954393814381a041843184a054a082a0a180a140431053a8)) = box17503_10_gram1111_run8 := by decide +kernel

private def box17503_10_gram1111_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1111_run8.bind (run row17503Orientation.signs 8 0xa2102198a28592859184954393814381a041))).map Grid.toRows)
private def box17503_10_gram1111_run16 : Option (Grid 11) := box17503_10_gram1111_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1111_run16_eq : (box17503_10_gram1111_run8.bind (run row17503Orientation.signs 8 0xa2102198a28592859184954393814381a041)) = box17503_10_gram1111_run16 := by decide +kernel

private def box17503_10_gram1111_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1111_run16.bind (run row17503Orientation.signs 1 0xa210))).map Grid.toRows)
private def box17503_10_gram1111_run24 : Option (Grid 11) := box17503_10_gram1111_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1111_run24_eq : (box17503_10_gram1111_run16.bind (run row17503Orientation.signs 1 0xa210)) = box17503_10_gram1111_run24 := by decide +kernel

private theorem box17503_10_gram1111_run : box17503_10_gram1110_left.bind (run row17503Orientation.signs 25 0xa2102198a28592859184954393814381a041843184a054a082a0a180a140431053a850a89184a381a0814081843180314310) = box17503_10_gram1111_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa2102198a28592859184954393814381a041843184a054a082a0a180a140431053a850a89184a381a0814081843180314310 box17503_10_gram1111_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa2102198a28592859184954393814381a041843184a054a082a0a180a140431053a8 box17503_10_gram1111_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa2102198a28592859184954393814381a041 box17503_10_gram1111_run16_eq (box17503_10_gram1111_run24_eq)))

def box17503_10_gram1111 : Tree 11 := .close 25 0xa2102198a28592859184954393814381a041843184a054a082a0a180a140431053a850a89184a381a0814081843180314310
private theorem box17503_10_gram1111_checked : box17503_10_gram1111.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1110_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1111_run (by decide +kernel)

private def box17503_10_gram1112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1110_right.bind (run row17503Orientation.signs 8 0x928590814031958043109184438190818431403184a043109184843140314310904140314310a285918460524381403184a082a0431050a84381a0818031))).map Grid.toRows)
private def box17503_10_gram1112_run0 : Option (Grid 11) := box17503_10_gram1112_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1112_run0_eq : (box17503_10_gram1110_right.bind (run row17503Orientation.signs 8 0x928590814031958043109184438190818431403184a043109184843140314310904140314310a285918460524381403184a082a0431050a84381a0818031)) = box17503_10_gram1112_run0 := by decide +kernel

private def box17503_10_gram1112_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1112_run0.bind (run row17503Orientation.signs 8 0x928590814031958043109184438190818431403184a043109184843140314310904140314310a285918460524381))).map Grid.toRows)
private def box17503_10_gram1112_run8 : Option (Grid 11) := box17503_10_gram1112_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1112_run8_eq : (box17503_10_gram1112_run0.bind (run row17503Orientation.signs 8 0x928590814031958043109184438190818431403184a043109184843140314310904140314310a285918460524381)) = box17503_10_gram1112_run8 := by decide +kernel

private def box17503_10_gram1112_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1112_run8.bind (run row17503Orientation.signs 8 0x928590814031958043109184438190818431403184a04310918484314031))).map Grid.toRows)
private def box17503_10_gram1112_run16 : Option (Grid 11) := box17503_10_gram1112_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1112_run16_eq : (box17503_10_gram1112_run8.bind (run row17503Orientation.signs 8 0x928590814031958043109184438190818431403184a04310918484314031)) = box17503_10_gram1112_run16 := by decide +kernel

private def box17503_10_gram1112_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1112_run16.bind (run row17503Orientation.signs 7 0x9285908140319580431091844381))).map Grid.toRows)
private def box17503_10_gram1112_run24 : Option (Grid 11) := box17503_10_gram1112_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1112_run24_eq : (box17503_10_gram1112_run16.bind (run row17503Orientation.signs 7 0x9285908140319580431091844381)) = box17503_10_gram1112_run24 := by decide +kernel

private theorem box17503_10_gram1112_run : box17503_10_gram1110_right.bind (run row17503Orientation.signs 31 0x928590814031958043109184438190818431403184a043109184843140314310904140314310a285918460524381403184a082a0431050a84381a0818031) = box17503_10_gram1112_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x928590814031958043109184438190818431403184a043109184843140314310904140314310a285918460524381403184a082a0431050a84381a0818031 box17503_10_gram1112_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x928590814031958043109184438190818431403184a043109184843140314310904140314310a285918460524381 box17503_10_gram1112_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x928590814031958043109184438190818431403184a04310918484314031 box17503_10_gram1112_run16_eq (box17503_10_gram1112_run24_eq)))

private def box17503_10_gram1112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1112_run24 0 0 1 10 (186420925855643) false).map Grid.toRows)
private def box17503_10_gram1112_left : Option (Grid 11) := box17503_10_gram1112_leftRows.map Grid.ofRows
private theorem box17503_10_gram1112_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1112_run24 0 0 1 10 (186420925855643) false = box17503_10_gram1112_left := by decide +kernel

private def box17503_10_gram1112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1112_run24 0 0 1 10 (186420925855643) true).map Grid.toRows)
private def box17503_10_gram1112_right : Option (Grid 11) := box17503_10_gram1112_rightRows.map Grid.ofRows
private theorem box17503_10_gram1112_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1112_run24 0 0 1 10 (186420925855643) true = box17503_10_gram1112_right := by decide +kernel

private def box17503_10_gram1113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1112_left.bind (run row17503Orientation.signs 8 0x82a992a8a298a285829492a3a9439381438184a042a032a0a980a920a3104310429892859184906284a140a1a081843195804310))).map Grid.toRows)
private def box17503_10_gram1113_run0 : Option (Grid 11) := box17503_10_gram1113_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1113_run0_eq : (box17503_10_gram1112_left.bind (run row17503Orientation.signs 8 0x82a992a8a298a285829492a3a9439381438184a042a032a0a980a920a3104310429892859184906284a140a1a081843195804310)) = box17503_10_gram1113_run0 := by decide +kernel

private def box17503_10_gram1113_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1113_run0.bind (run row17503Orientation.signs 8 0x82a992a8a298a285829492a3a9439381438184a042a032a0a980a920a310431042989285))).map Grid.toRows)
private def box17503_10_gram1113_run8 : Option (Grid 11) := box17503_10_gram1113_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1113_run8_eq : (box17503_10_gram1113_run0.bind (run row17503Orientation.signs 8 0x82a992a8a298a285829492a3a9439381438184a042a032a0a980a920a310431042989285)) = box17503_10_gram1113_run8 := by decide +kernel

private def box17503_10_gram1113_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1113_run8.bind (run row17503Orientation.signs 8 0x82a992a8a298a285829492a3a9439381438184a0))).map Grid.toRows)
private def box17503_10_gram1113_run16 : Option (Grid 11) := box17503_10_gram1113_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1113_run16_eq : (box17503_10_gram1113_run8.bind (run row17503Orientation.signs 8 0x82a992a8a298a285829492a3a9439381438184a0)) = box17503_10_gram1113_run16 := by decide +kernel

private def box17503_10_gram1113_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1113_run16.bind (run row17503Orientation.signs 2 0x82a992a8))).map Grid.toRows)
private def box17503_10_gram1113_run24 : Option (Grid 11) := box17503_10_gram1113_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1113_run24_eq : (box17503_10_gram1113_run16.bind (run row17503Orientation.signs 2 0x82a992a8)) = box17503_10_gram1113_run24 := by decide +kernel

private theorem box17503_10_gram1113_run : box17503_10_gram1112_left.bind (run row17503Orientation.signs 26 0x82a992a8a298a285829492a3a9439381438184a042a032a0a980a920a3104310429892859184906284a140a1a081843195804310) = box17503_10_gram1113_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x82a992a8a298a285829492a3a9439381438184a042a032a0a980a920a3104310429892859184906284a140a1a081843195804310 box17503_10_gram1113_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x82a992a8a298a285829492a3a9439381438184a042a032a0a980a920a310431042989285 box17503_10_gram1113_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x82a992a8a298a285829492a3a9439381438184a0 box17503_10_gram1113_run16_eq (box17503_10_gram1113_run24_eq)))

def box17503_10_gram1113 : Tree 11 := .close 26 0x82a992a8a298a285829492a3a9439381438184a042a032a0a980a920a3104310429892859184906284a140a1a081843195804310
private theorem box17503_10_gram1113_checked : box17503_10_gram1113.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1112_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1113_run (by decide +kernel)

private def box17503_10_gram1114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1112_right.bind (run row17503Orientation.signs 8 0x8094905292a892a3a9439381a34132a0a980a310))).map Grid.toRows)
private def box17503_10_gram1114_run0 : Option (Grid 11) := box17503_10_gram1114_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1114_run0_eq : (box17503_10_gram1112_right.bind (run row17503Orientation.signs 8 0x8094905292a892a3a9439381a34132a0a980a310)) = box17503_10_gram1114_run0 := by decide +kernel

private def box17503_10_gram1114_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1114_run0.bind (run row17503Orientation.signs 2 0x80949052))).map Grid.toRows)
private def box17503_10_gram1114_run8 : Option (Grid 11) := box17503_10_gram1114_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1114_run8_eq : (box17503_10_gram1114_run0.bind (run row17503Orientation.signs 2 0x80949052)) = box17503_10_gram1114_run8 := by decide +kernel

private theorem box17503_10_gram1114_run : box17503_10_gram1112_right.bind (run row17503Orientation.signs 10 0x8094905292a892a3a9439381a34132a0a980a310) = box17503_10_gram1114_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x8094905292a892a3a9439381a34132a0a980a310 box17503_10_gram1114_run0_eq (box17503_10_gram1114_run8_eq)

def box17503_10_gram1114 : Tree 11 := .close 10 0x8094905292a892a3a9439381a34132a0a980a310
private theorem box17503_10_gram1114_checked : box17503_10_gram1114.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1112_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1114_run (by decide +kernel)

def box17503_10_gram1112 : Tree 11 := .split 31 0x928590814031958043109184438190818431403184a043109184843140314310904140314310a285918460524381403184a082a0431050a84381a0818031 1 10 (186420925855643) box17503_10_gram1113 box17503_10_gram1114
private theorem box17503_10_gram1112_checked : box17503_10_gram1112.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1110_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1112_run box17503_10_gram1112_left_eq box17503_10_gram1112_right_eq box17503_10_gram1113_checked box17503_10_gram1114_checked

def box17503_10_gram1110 : Tree 11 := .split 9 0xa28584a082a0a28582a0a28582a040a1a081 1 8 (77426478609897) box17503_10_gram1111 box17503_10_gram1112
private theorem box17503_10_gram1110_checked : box17503_10_gram1110.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1100_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1110_run box17503_10_gram1110_left_eq box17503_10_gram1110_right_eq box17503_10_gram1111_checked box17503_10_gram1112_checked

def box17503_10_gram1100 : Tree 11 := .split 2 0xa041a031 8 10 (-73693011649734) box17503_10_gram1101 box17503_10_gram1110
private theorem box17503_10_gram1100_checked : box17503_10_gram1100.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1088_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1100_run box17503_10_gram1100_left_eq box17503_10_gram1100_right_eq box17503_10_gram1101_checked box17503_10_gram1110_checked

def box17503_10_gram1088 : Tree 11 := .split 1 0x8031 1 10 (173895602054986) box17503_10_gram1089 box17503_10_gram1100
private theorem box17503_10_gram1088_checked : box17503_10_gram1088.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1084_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1088_run box17503_10_gram1088_left_eq box17503_10_gram1088_right_eq box17503_10_gram1089_checked box17503_10_gram1100_checked

def box17503_10_gram1084 : Tree 11 := .split 0 0x0 1 8 (53122524400617) box17503_10_gram1085 box17503_10_gram1088
private theorem box17503_10_gram1084_checked : box17503_10_gram1084.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1083_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1084_run box17503_10_gram1084_left_eq box17503_10_gram1084_right_eq box17503_10_gram1085_checked box17503_10_gram1088_checked

private theorem box17503_10_gram1115_run : box17503_10_gram1083_right.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram1083_right :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram1083_right

private def box17503_10_gram1115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1083_right 0 0 1 8 (53122524400617) false).map Grid.toRows)
private def box17503_10_gram1115_left : Option (Grid 11) := box17503_10_gram1115_leftRows.map Grid.ofRows
private theorem box17503_10_gram1115_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1083_right 0 0 1 8 (53122524400617) false = box17503_10_gram1115_left := by decide +kernel

private def box17503_10_gram1115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1083_right 0 0 1 8 (53122524400617) true).map Grid.toRows)
private def box17503_10_gram1115_right : Option (Grid 11) := box17503_10_gram1115_rightRows.map Grid.ofRows
private theorem box17503_10_gram1115_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1083_right 0 0 1 8 (53122524400617) true = box17503_10_gram1115_right := by decide +kernel

private def box17503_10_gram1116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1115_left.bind (run row17503Orientation.signs 6 0x81a0a14080a340a1a381a081))).map Grid.toRows)
private def box17503_10_gram1116_run0 : Option (Grid 11) := box17503_10_gram1116_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1116_run0_eq : (box17503_10_gram1115_left.bind (run row17503Orientation.signs 6 0x81a0a14080a340a1a381a081)) = box17503_10_gram1116_run0 := by decide +kernel

private theorem box17503_10_gram1116_run : box17503_10_gram1115_left.bind (run row17503Orientation.signs 6 0x81a0a14080a340a1a381a081) = box17503_10_gram1116_run0 :=
  box17503_10_gram1116_run0_eq

def box17503_10_gram1116 : Tree 11 := .close 6 0x81a0a14080a340a1a381a081
private theorem box17503_10_gram1116_checked : box17503_10_gram1116.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1115_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1116_run (by decide +kernel)

private def box17503_10_gram1117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1115_right.bind (run row17503Orientation.signs 8 0x938491848143438180418431403184a0431043818041403184a0431043818041403184a0431043818041403184a0431043818041403184a0431043818041403184a043108041403184a043104381403184a043104381408184a040a1a081a0838031))).map Grid.toRows)
private def box17503_10_gram1117_run0 : Option (Grid 11) := box17503_10_gram1117_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1117_run0_eq : (box17503_10_gram1115_right.bind (run row17503Orientation.signs 8 0x938491848143438180418431403184a0431043818041403184a0431043818041403184a0431043818041403184a0431043818041403184a0431043818041403184a043108041403184a043104381403184a043104381408184a040a1a081a0838031)) = box17503_10_gram1117_run0 := by decide +kernel

private def box17503_10_gram1117_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1117_run0.bind (run row17503Orientation.signs 8 0x938491848143438180418431403184a0431043818041403184a0431043818041403184a0431043818041403184a0431043818041403184a0431043818041403184a043108041403184a043104381403184a0))).map Grid.toRows)
private def box17503_10_gram1117_run8 : Option (Grid 11) := box17503_10_gram1117_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1117_run8_eq : (box17503_10_gram1117_run0.bind (run row17503Orientation.signs 8 0x938491848143438180418431403184a0431043818041403184a0431043818041403184a0431043818041403184a0431043818041403184a0431043818041403184a043108041403184a043104381403184a0)) = box17503_10_gram1117_run8 := by decide +kernel

private def box17503_10_gram1117_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1117_run8.bind (run row17503Orientation.signs 8 0x938491848143438180418431403184a0431043818041403184a0431043818041403184a0431043818041403184a0431043818041403184a0431043818041403184a0))).map Grid.toRows)
private def box17503_10_gram1117_run16 : Option (Grid 11) := box17503_10_gram1117_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1117_run16_eq : (box17503_10_gram1117_run8.bind (run row17503Orientation.signs 8 0x938491848143438180418431403184a0431043818041403184a0431043818041403184a0431043818041403184a0431043818041403184a0431043818041403184a0)) = box17503_10_gram1117_run16 := by decide +kernel

private def box17503_10_gram1117_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1117_run16.bind (run row17503Orientation.signs 8 0x938491848143438180418431403184a0431043818041403184a0431043818041403184a0431043818041403184a043104381))).map Grid.toRows)
private def box17503_10_gram1117_run24 : Option (Grid 11) := box17503_10_gram1117_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1117_run24_eq : (box17503_10_gram1117_run16.bind (run row17503Orientation.signs 8 0x938491848143438180418431403184a0431043818041403184a0431043818041403184a0431043818041403184a043104381)) = box17503_10_gram1117_run24 := by decide +kernel

private def box17503_10_gram1117_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1117_run24.bind (run row17503Orientation.signs 8 0x938491848143438180418431403184a0431043818041403184a04310438180414031))).map Grid.toRows)
private def box17503_10_gram1117_run32 : Option (Grid 11) := box17503_10_gram1117_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1117_run32_eq : (box17503_10_gram1117_run24.bind (run row17503Orientation.signs 8 0x938491848143438180418431403184a0431043818041403184a04310438180414031)) = box17503_10_gram1117_run32 := by decide +kernel

private def box17503_10_gram1117_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1117_run32.bind (run row17503Orientation.signs 8 0x938491848143438180418431403184a04310))).map Grid.toRows)
private def box17503_10_gram1117_run40 : Option (Grid 11) := box17503_10_gram1117_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1117_run40_eq : (box17503_10_gram1117_run32.bind (run row17503Orientation.signs 8 0x938491848143438180418431403184a04310)) = box17503_10_gram1117_run40 := by decide +kernel

private def box17503_10_gram1117_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1117_run40.bind (run row17503Orientation.signs 1 0x9384))).map Grid.toRows)
private def box17503_10_gram1117_run48 : Option (Grid 11) := box17503_10_gram1117_run48Rows.map Grid.ofRows
private theorem box17503_10_gram1117_run48_eq : (box17503_10_gram1117_run40.bind (run row17503Orientation.signs 1 0x9384)) = box17503_10_gram1117_run48 := by decide +kernel

private theorem box17503_10_gram1117_run : box17503_10_gram1115_right.bind (run row17503Orientation.signs 49 0x938491848143438180418431403184a0431043818041403184a0431043818041403184a0431043818041403184a0431043818041403184a0431043818041403184a043108041403184a043104381403184a043104381408184a040a1a081a0838031) = box17503_10_gram1117_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0x938491848143438180418431403184a0431043818041403184a0431043818041403184a0431043818041403184a0431043818041403184a0431043818041403184a043108041403184a043104381403184a043104381408184a040a1a081a0838031 box17503_10_gram1117_run0_eq (run_from_eq row17503Orientation.signs 8 33 0x938491848143438180418431403184a0431043818041403184a0431043818041403184a0431043818041403184a0431043818041403184a0431043818041403184a043108041403184a043104381403184a0 box17503_10_gram1117_run8_eq (run_from_eq row17503Orientation.signs 8 25 0x938491848143438180418431403184a0431043818041403184a0431043818041403184a0431043818041403184a0431043818041403184a0431043818041403184a0 box17503_10_gram1117_run16_eq (run_from_eq row17503Orientation.signs 8 17 0x938491848143438180418431403184a0431043818041403184a0431043818041403184a0431043818041403184a043104381 box17503_10_gram1117_run24_eq (run_from_eq row17503Orientation.signs 8 9 0x938491848143438180418431403184a0431043818041403184a04310438180414031 box17503_10_gram1117_run32_eq (run_from_eq row17503Orientation.signs 8 1 0x938491848143438180418431403184a04310 box17503_10_gram1117_run40_eq (box17503_10_gram1117_run48_eq))))))

private def box17503_10_gram1117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1117_run48 0 0 1 10 (173895602054986) false).map Grid.toRows)
private def box17503_10_gram1117_left : Option (Grid 11) := box17503_10_gram1117_leftRows.map Grid.ofRows
private theorem box17503_10_gram1117_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1117_run48 0 0 1 10 (173895602054986) false = box17503_10_gram1117_left := by decide +kernel

private def box17503_10_gram1117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1117_run48 0 0 1 10 (173895602054986) true).map Grid.toRows)
private def box17503_10_gram1117_right : Option (Grid 11) := box17503_10_gram1117_rightRows.map Grid.ofRows
private theorem box17503_10_gram1117_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1117_run48 0 0 1 10 (173895602054986) true = box17503_10_gram1117_right := by decide +kernel

private def box17503_10_gram1118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1117_left.bind (run row17503Orientation.signs 8 0x8041403184a04381a081804184a081a0a081))).map Grid.toRows)
private def box17503_10_gram1118_run0 : Option (Grid 11) := box17503_10_gram1118_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1118_run0_eq : (box17503_10_gram1117_left.bind (run row17503Orientation.signs 8 0x8041403184a04381a081804184a081a0a081)) = box17503_10_gram1118_run0 := by decide +kernel

private def box17503_10_gram1118_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1118_run0.bind (run row17503Orientation.signs 1 0x8041))).map Grid.toRows)
private def box17503_10_gram1118_run8 : Option (Grid 11) := box17503_10_gram1118_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1118_run8_eq : (box17503_10_gram1118_run0.bind (run row17503Orientation.signs 1 0x8041)) = box17503_10_gram1118_run8 := by decide +kernel

private theorem box17503_10_gram1118_run : box17503_10_gram1117_left.bind (run row17503Orientation.signs 9 0x8041403184a04381a081804184a081a0a081) = box17503_10_gram1118_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x8041403184a04381a081804184a081a0a081 box17503_10_gram1118_run0_eq (box17503_10_gram1118_run8_eq)

def box17503_10_gram1118 : Tree 11 := .close 9 0x8041403184a04381a081804184a081a0a081
private theorem box17503_10_gram1118_checked : box17503_10_gram1118.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1117_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1118_run (by decide +kernel)

private def box17503_10_gram1119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1117_right.bind (run row17503Orientation.signs 8 0x409880949052804192319031403184a032a0431093a850a8a285918495a3a94381434381a081a3418041403184a082a0a840431093a853a850a4a94381434381a081a941a341a04180418431403184a05480a8404310))).map Grid.toRows)
private def box17503_10_gram1119_run0 : Option (Grid 11) := box17503_10_gram1119_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1119_run0_eq : (box17503_10_gram1117_right.bind (run row17503Orientation.signs 8 0x409880949052804192319031403184a032a0431093a850a8a285918495a3a94381434381a081a3418041403184a082a0a840431093a853a850a4a94381434381a081a941a341a04180418431403184a05480a8404310)) = box17503_10_gram1119_run0 := by decide +kernel

private def box17503_10_gram1119_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1119_run0.bind (run row17503Orientation.signs 8 0x409880949052804192319031403184a032a0431093a850a8a285918495a3a94381434381a081a3418041403184a082a0a840431093a853a850a4a94381434381a081a941a341))).map Grid.toRows)
private def box17503_10_gram1119_run8 : Option (Grid 11) := box17503_10_gram1119_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1119_run8_eq : (box17503_10_gram1119_run0.bind (run row17503Orientation.signs 8 0x409880949052804192319031403184a032a0431093a850a8a285918495a3a94381434381a081a3418041403184a082a0a840431093a853a850a4a94381434381a081a941a341)) = box17503_10_gram1119_run8 := by decide +kernel

private def box17503_10_gram1119_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1119_run8.bind (run row17503Orientation.signs 8 0x409880949052804192319031403184a032a0431093a850a8a285918495a3a94381434381a081a3418041403184a082a0a840431093a8))).map Grid.toRows)
private def box17503_10_gram1119_run16 : Option (Grid 11) := box17503_10_gram1119_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1119_run16_eq : (box17503_10_gram1119_run8.bind (run row17503Orientation.signs 8 0x409880949052804192319031403184a032a0431093a850a8a285918495a3a94381434381a081a3418041403184a082a0a840431093a8)) = box17503_10_gram1119_run16 := by decide +kernel

private def box17503_10_gram1119_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1119_run16.bind (run row17503Orientation.signs 8 0x409880949052804192319031403184a032a0431093a850a8a285918495a3a94381434381a081))).map Grid.toRows)
private def box17503_10_gram1119_run24 : Option (Grid 11) := box17503_10_gram1119_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1119_run24_eq : (box17503_10_gram1119_run16.bind (run row17503Orientation.signs 8 0x409880949052804192319031403184a032a0431093a850a8a285918495a3a94381434381a081)) = box17503_10_gram1119_run24 := by decide +kernel

private def box17503_10_gram1119_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1119_run24.bind (run row17503Orientation.signs 8 0x409880949052804192319031403184a032a0431093a8))).map Grid.toRows)
private def box17503_10_gram1119_run32 : Option (Grid 11) := box17503_10_gram1119_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1119_run32_eq : (box17503_10_gram1119_run24.bind (run row17503Orientation.signs 8 0x409880949052804192319031403184a032a0431093a8)) = box17503_10_gram1119_run32 := by decide +kernel

private def box17503_10_gram1119_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1119_run32.bind (run row17503Orientation.signs 3 0x409880949052))).map Grid.toRows)
private def box17503_10_gram1119_run40 : Option (Grid 11) := box17503_10_gram1119_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1119_run40_eq : (box17503_10_gram1119_run32.bind (run row17503Orientation.signs 3 0x409880949052)) = box17503_10_gram1119_run40 := by decide +kernel

private theorem box17503_10_gram1119_run : box17503_10_gram1117_right.bind (run row17503Orientation.signs 43 0x409880949052804192319031403184a032a0431093a850a8a285918495a3a94381434381a081a3418041403184a082a0a840431093a853a850a4a94381434381a081a941a341a04180418431403184a05480a8404310) = box17503_10_gram1119_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x409880949052804192319031403184a032a0431093a850a8a285918495a3a94381434381a081a3418041403184a082a0a840431093a853a850a4a94381434381a081a941a341a04180418431403184a05480a8404310 box17503_10_gram1119_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x409880949052804192319031403184a032a0431093a850a8a285918495a3a94381434381a081a3418041403184a082a0a840431093a853a850a4a94381434381a081a941a341 box17503_10_gram1119_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x409880949052804192319031403184a032a0431093a850a8a285918495a3a94381434381a081a3418041403184a082a0a840431093a8 box17503_10_gram1119_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x409880949052804192319031403184a032a0431093a850a8a285918495a3a94381434381a081 box17503_10_gram1119_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x409880949052804192319031403184a032a0431093a8 box17503_10_gram1119_run32_eq (box17503_10_gram1119_run40_eq)))))

def box17503_10_gram1119 : Tree 11 := .close 43 0x409880949052804192319031403184a032a0431093a850a8a285918495a3a94381434381a081a3418041403184a082a0a840431093a853a850a4a94381434381a081a941a341a04180418431403184a05480a8404310
private theorem box17503_10_gram1119_checked : box17503_10_gram1119.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1117_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1119_run (by decide +kernel)

def box17503_10_gram1117 : Tree 11 := .split 49 0x938491848143438180418431403184a0431043818041403184a0431043818041403184a0431043818041403184a0431043818041403184a0431043818041403184a043108041403184a043104381403184a043104381408184a040a1a081a0838031 1 10 (173895602054986) box17503_10_gram1118 box17503_10_gram1119
private theorem box17503_10_gram1117_checked : box17503_10_gram1117.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1115_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1117_run box17503_10_gram1117_left_eq box17503_10_gram1117_right_eq box17503_10_gram1118_checked box17503_10_gram1119_checked

def box17503_10_gram1115 : Tree 11 := .split 0 0x0 1 8 (53122524400617) box17503_10_gram1116 box17503_10_gram1117
private theorem box17503_10_gram1115_checked : box17503_10_gram1115.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1083_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1115_run box17503_10_gram1115_left_eq box17503_10_gram1115_right_eq box17503_10_gram1116_checked box17503_10_gram1117_checked

def box17503_10_gram1083 : Tree 11 := .split 1 0xa041 8 10 (-48642364048421) box17503_10_gram1084 box17503_10_gram1115
theorem box17503_10_gram1083_checked : box17503_10_gram1083.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1063_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1083_run box17503_10_gram1083_left_eq box17503_10_gram1083_right_eq box17503_10_gram1084_checked box17503_10_gram1115_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
