module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box01.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box01.Bounds

/-! # Gram checks for row 36647 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_1_gram336_run : box36647_1_gram228_right.bind (run row36647Orientation.signs 0 0x0) = box36647_1_gram228_right :=
  run_from_zero row36647Orientation.signs 0 box36647_1_gram228_right

private def box36647_1_gram336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram228_right 0 0 5 6 (91405350363414) false).map Grid.toRows)
private def box36647_1_gram336_left : Option (Grid 11) := box36647_1_gram336_leftRows.map Grid.ofRows
private theorem box36647_1_gram336_left_eq : splitChild? row36647Orientation.signs box36647_1_gram228_right 0 0 5 6 (91405350363414) false = box36647_1_gram336_left := by decide +kernel

private def box36647_1_gram336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram228_right 0 0 5 6 (91405350363414) true).map Grid.toRows)
private def box36647_1_gram336_right : Option (Grid 11) := box36647_1_gram336_rightRows.map Grid.ofRows
private theorem box36647_1_gram336_right_eq : splitChild? row36647Orientation.signs box36647_1_gram228_right 0 0 5 6 (91405350363414) true = box36647_1_gram336_right := by decide +kernel

private def box36647_1_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram336_left.bind (run row36647Orientation.signs 2 0x61a5a265))).map Grid.toRows)
private def box36647_1_gram337_run0 : Option (Grid 11) := box36647_1_gram337_run0Rows.map Grid.ofRows
private theorem box36647_1_gram337_run0_eq : (box36647_1_gram336_left.bind (run row36647Orientation.signs 2 0x61a5a265)) = box36647_1_gram337_run0 := by decide +kernel

private theorem box36647_1_gram337_run : box36647_1_gram336_left.bind (run row36647Orientation.signs 2 0x61a5a265) = box36647_1_gram337_run0 :=
  box36647_1_gram337_run0_eq

private def box36647_1_gram337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram337_run0 0 0 4 5 (143241407212878) false).map Grid.toRows)
private def box36647_1_gram337_left : Option (Grid 11) := box36647_1_gram337_leftRows.map Grid.ofRows
private theorem box36647_1_gram337_left_eq : splitChild? row36647Orientation.signs box36647_1_gram337_run0 0 0 4 5 (143241407212878) false = box36647_1_gram337_left := by decide +kernel

private def box36647_1_gram337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram337_run0 0 0 4 5 (143241407212878) true).map Grid.toRows)
private def box36647_1_gram337_right : Option (Grid 11) := box36647_1_gram337_rightRows.map Grid.ofRows
private theorem box36647_1_gram337_right_eq : splitChild? row36647Orientation.signs box36647_1_gram337_run0 0 0 4 5 (143241407212878) true = box36647_1_gram337_right := by decide +kernel

private def box36647_1_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram337_left.bind (run row36647Orientation.signs 8 0x6542546142a6a2656154425165416152654121a661949154))).map Grid.toRows)
private def box36647_1_gram338_run0 : Option (Grid 11) := box36647_1_gram338_run0Rows.map Grid.ofRows
private theorem box36647_1_gram338_run0_eq : (box36647_1_gram337_left.bind (run row36647Orientation.signs 8 0x6542546142a6a2656154425165416152654121a661949154)) = box36647_1_gram338_run0 := by decide +kernel

private def box36647_1_gram338_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram338_run0.bind (run row36647Orientation.signs 4 0x6542546142a6a265))).map Grid.toRows)
private def box36647_1_gram338_run8 : Option (Grid 11) := box36647_1_gram338_run8Rows.map Grid.ofRows
private theorem box36647_1_gram338_run8_eq : (box36647_1_gram338_run0.bind (run row36647Orientation.signs 4 0x6542546142a6a265)) = box36647_1_gram338_run8 := by decide +kernel

private theorem box36647_1_gram338_run : box36647_1_gram337_left.bind (run row36647Orientation.signs 12 0x6542546142a6a2656154425165416152654121a661949154) = box36647_1_gram338_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x6542546142a6a2656154425165416152654121a661949154 box36647_1_gram338_run0_eq (box36647_1_gram338_run8_eq)

def box36647_1_gram338 : Tree 11 := .close 12 0x6542546142a6a2656154425165416152654121a661949154
private theorem box36647_1_gram338_checked : box36647_1_gram338.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram337_left = true :=
  Tree.checkToFrom_close_eq box36647_1_gram338_run (by decide +kernel)

private def box36647_1_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram337_right.bind (run row36647Orientation.signs 8 0x42512150504140515041405150416194915440519541504142a69154a451405195415041))).map Grid.toRows)
private def box36647_1_gram339_run0 : Option (Grid 11) := box36647_1_gram339_run0Rows.map Grid.ofRows
private theorem box36647_1_gram339_run0_eq : (box36647_1_gram337_right.bind (run row36647Orientation.signs 8 0x42512150504140515041405150416194915440519541504142a69154a451405195415041)) = box36647_1_gram339_run0 := by decide +kernel

private def box36647_1_gram339_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram339_run0.bind (run row36647Orientation.signs 8 0x4251215050414051504140515041619491544051))).map Grid.toRows)
private def box36647_1_gram339_run8 : Option (Grid 11) := box36647_1_gram339_run8Rows.map Grid.ofRows
private theorem box36647_1_gram339_run8_eq : (box36647_1_gram339_run0.bind (run row36647Orientation.signs 8 0x4251215050414051504140515041619491544051)) = box36647_1_gram339_run8 := by decide +kernel

private def box36647_1_gram339_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram339_run8.bind (run row36647Orientation.signs 2 0x42512150))).map Grid.toRows)
private def box36647_1_gram339_run16 : Option (Grid 11) := box36647_1_gram339_run16Rows.map Grid.ofRows
private theorem box36647_1_gram339_run16_eq : (box36647_1_gram339_run8.bind (run row36647Orientation.signs 2 0x42512150)) = box36647_1_gram339_run16 := by decide +kernel

private theorem box36647_1_gram339_run : box36647_1_gram337_right.bind (run row36647Orientation.signs 18 0x42512150504140515041405150416194915440519541504142a69154a451405195415041) = box36647_1_gram339_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x42512150504140515041405150416194915440519541504142a69154a451405195415041 box36647_1_gram339_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x4251215050414051504140515041619491544051 box36647_1_gram339_run8_eq (box36647_1_gram339_run16_eq))

private def box36647_1_gram339_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram339_run16 0 0 4 6 (-39569293513950) false).map Grid.toRows)
private def box36647_1_gram339_left : Option (Grid 11) := box36647_1_gram339_leftRows.map Grid.ofRows
private theorem box36647_1_gram339_left_eq : splitChild? row36647Orientation.signs box36647_1_gram339_run16 0 0 4 6 (-39569293513950) false = box36647_1_gram339_left := by decide +kernel

private def box36647_1_gram339_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram339_run16 0 0 4 6 (-39569293513950) true).map Grid.toRows)
private def box36647_1_gram339_right : Option (Grid 11) := box36647_1_gram339_rightRows.map Grid.ofRows
private theorem box36647_1_gram339_right_eq : splitChild? row36647Orientation.signs box36647_1_gram339_run16 0 0 4 6 (-39569293513950) true = box36647_1_gram339_right := by decide +kernel

private def box36647_1_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram339_left.bind (run row36647Orientation.signs 8 0xa054a462425121505042425142a621a66194))).map Grid.toRows)
private def box36647_1_gram340_run0 : Option (Grid 11) := box36647_1_gram340_run0Rows.map Grid.ofRows
private theorem box36647_1_gram340_run0_eq : (box36647_1_gram339_left.bind (run row36647Orientation.signs 8 0xa054a462425121505042425142a621a66194)) = box36647_1_gram340_run0 := by decide +kernel

private def box36647_1_gram340_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram340_run0.bind (run row36647Orientation.signs 1 0xa054))).map Grid.toRows)
private def box36647_1_gram340_run8 : Option (Grid 11) := box36647_1_gram340_run8Rows.map Grid.ofRows
private theorem box36647_1_gram340_run8_eq : (box36647_1_gram340_run0.bind (run row36647Orientation.signs 1 0xa054)) = box36647_1_gram340_run8 := by decide +kernel

private theorem box36647_1_gram340_run : box36647_1_gram339_left.bind (run row36647Orientation.signs 9 0xa054a462425121505042425142a621a66194) = box36647_1_gram340_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0xa054a462425121505042425142a621a66194 box36647_1_gram340_run0_eq (box36647_1_gram340_run8_eq)

def box36647_1_gram340 : Tree 11 := .close 9 0xa054a462425121505042425142a621a66194
private theorem box36647_1_gram340_checked : box36647_1_gram340.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram339_left = true :=
  Tree.checkToFrom_close_eq box36647_1_gram340_run (by decide +kernel)

private def box36647_1_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram339_right.bind (run row36647Orientation.signs 7 0x416565a461946154a46261526541))).map Grid.toRows)
private def box36647_1_gram341_run0 : Option (Grid 11) := box36647_1_gram341_run0Rows.map Grid.ofRows
private theorem box36647_1_gram341_run0_eq : (box36647_1_gram339_right.bind (run row36647Orientation.signs 7 0x416565a461946154a46261526541)) = box36647_1_gram341_run0 := by decide +kernel

private theorem box36647_1_gram341_run : box36647_1_gram339_right.bind (run row36647Orientation.signs 7 0x416565a461946154a46261526541) = box36647_1_gram341_run0 :=
  box36647_1_gram341_run0_eq

def box36647_1_gram341 : Tree 11 := .close 7 0x416565a461946154a46261526541
private theorem box36647_1_gram341_checked : box36647_1_gram341.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram339_right = true :=
  Tree.checkToFrom_close_eq box36647_1_gram341_run (by decide +kernel)

def box36647_1_gram339 : Tree 11 := .split 18 0x42512150504140515041405150416194915440519541504142a69154a451405195415041 4 6 (-39569293513950) box36647_1_gram340 box36647_1_gram341
private theorem box36647_1_gram339_checked : box36647_1_gram339.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram337_right = true :=
  Tree.checkToFrom_split_eq box36647_1_gram339_run box36647_1_gram339_left_eq box36647_1_gram339_right_eq box36647_1_gram340_checked box36647_1_gram341_checked

def box36647_1_gram337 : Tree 11 := .split 2 0x61a5a265 4 5 (143241407212878) box36647_1_gram338 box36647_1_gram339
private theorem box36647_1_gram337_checked : box36647_1_gram337.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram336_left = true :=
  Tree.checkToFrom_split_eq box36647_1_gram337_run box36647_1_gram337_left_eq box36647_1_gram337_right_eq box36647_1_gram338_checked box36647_1_gram339_checked

private theorem box36647_1_gram342_run : box36647_1_gram336_right.bind (run row36647Orientation.signs 0 0x0) = box36647_1_gram336_right :=
  run_from_zero row36647Orientation.signs 0 box36647_1_gram336_right

private def box36647_1_gram342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram336_right 0 0 4 5 (143241407212878) false).map Grid.toRows)
private def box36647_1_gram342_left : Option (Grid 11) := box36647_1_gram342_leftRows.map Grid.ofRows
private theorem box36647_1_gram342_left_eq : splitChild? row36647Orientation.signs box36647_1_gram336_right 0 0 4 5 (143241407212878) false = box36647_1_gram342_left := by decide +kernel

private def box36647_1_gram342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram336_right 0 0 4 5 (143241407212878) true).map Grid.toRows)
private def box36647_1_gram342_right : Option (Grid 11) := box36647_1_gram342_rightRows.map Grid.ofRows
private theorem box36647_1_gram342_right_eq : splitChild? row36647Orientation.signs box36647_1_gram336_right 0 0 4 5 (143241407212878) true = box36647_1_gram342_right := by decide +kernel

private theorem box36647_1_gram343_run : box36647_1_gram342_left.bind (run row36647Orientation.signs 0 0x0) = box36647_1_gram342_left :=
  run_from_zero row36647Orientation.signs 0 box36647_1_gram342_left

private def box36647_1_gram343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram342_left 0 0 4 6 (-39569293513950) false).map Grid.toRows)
private def box36647_1_gram343_left : Option (Grid 11) := box36647_1_gram343_leftRows.map Grid.ofRows
private theorem box36647_1_gram343_left_eq : splitChild? row36647Orientation.signs box36647_1_gram342_left 0 0 4 6 (-39569293513950) false = box36647_1_gram343_left := by decide +kernel

private def box36647_1_gram343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram342_left 0 0 4 6 (-39569293513950) true).map Grid.toRows)
private def box36647_1_gram343_right : Option (Grid 11) := box36647_1_gram343_rightRows.map Grid.ofRows
private theorem box36647_1_gram343_right_eq : splitChild? row36647Orientation.signs box36647_1_gram342_left 0 0 4 6 (-39569293513950) true = box36647_1_gram343_right := by decide +kernel

private def box36647_1_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram343_left.bind (run row36647Orientation.signs 3 0x619491549564))).map Grid.toRows)
private def box36647_1_gram344_run0 : Option (Grid 11) := box36647_1_gram344_run0Rows.map Grid.ofRows
private theorem box36647_1_gram344_run0_eq : (box36647_1_gram343_left.bind (run row36647Orientation.signs 3 0x619491549564)) = box36647_1_gram344_run0 := by decide +kernel

private theorem box36647_1_gram344_run : box36647_1_gram343_left.bind (run row36647Orientation.signs 3 0x619491549564) = box36647_1_gram344_run0 :=
  box36647_1_gram344_run0_eq

private def box36647_1_gram344_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram344_run0 0 0 5 6 (143241407212878) false).map Grid.toRows)
private def box36647_1_gram344_left : Option (Grid 11) := box36647_1_gram344_leftRows.map Grid.ofRows
private theorem box36647_1_gram344_left_eq : splitChild? row36647Orientation.signs box36647_1_gram344_run0 0 0 5 6 (143241407212878) false = box36647_1_gram344_left := by decide +kernel

private def box36647_1_gram344_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram344_run0 0 0 5 6 (143241407212878) true).map Grid.toRows)
private def box36647_1_gram344_right : Option (Grid 11) := box36647_1_gram344_rightRows.map Grid.ofRows
private theorem box36647_1_gram344_right_eq : splitChild? row36647Orientation.signs box36647_1_gram344_run0 0 0 5 6 (143241407212878) true = box36647_1_gram344_right := by decide +kernel

private def box36647_1_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram344_left.bind (run row36647Orientation.signs 8 0x542121a6a26542656194916491545462645261526542425142a621a621a5a2656152))).map Grid.toRows)
private def box36647_1_gram345_run0 : Option (Grid 11) := box36647_1_gram345_run0Rows.map Grid.ofRows
private theorem box36647_1_gram345_run0_eq : (box36647_1_gram344_left.bind (run row36647Orientation.signs 8 0x542121a6a26542656194916491545462645261526542425142a621a621a5a2656152)) = box36647_1_gram345_run0 := by decide +kernel

private def box36647_1_gram345_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram345_run0.bind (run row36647Orientation.signs 8 0x542121a6a265426561949164915454626452))).map Grid.toRows)
private def box36647_1_gram345_run8 : Option (Grid 11) := box36647_1_gram345_run8Rows.map Grid.ofRows
private theorem box36647_1_gram345_run8_eq : (box36647_1_gram345_run0.bind (run row36647Orientation.signs 8 0x542121a6a265426561949164915454626452)) = box36647_1_gram345_run8 := by decide +kernel

private def box36647_1_gram345_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram345_run8.bind (run row36647Orientation.signs 1 0x5421))).map Grid.toRows)
private def box36647_1_gram345_run16 : Option (Grid 11) := box36647_1_gram345_run16Rows.map Grid.ofRows
private theorem box36647_1_gram345_run16_eq : (box36647_1_gram345_run8.bind (run row36647Orientation.signs 1 0x5421)) = box36647_1_gram345_run16 := by decide +kernel

private theorem box36647_1_gram345_run : box36647_1_gram344_left.bind (run row36647Orientation.signs 17 0x542121a6a26542656194916491545462645261526542425142a621a621a5a2656152) = box36647_1_gram345_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x542121a6a26542656194916491545462645261526542425142a621a621a5a2656152 box36647_1_gram345_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x542121a6a265426561949164915454626452 box36647_1_gram345_run8_eq (box36647_1_gram345_run16_eq))

def box36647_1_gram345 : Tree 11 := .close 17 0x542121a6a26542656194916491545462645261526542425142a621a621a5a2656152
private theorem box36647_1_gram345_checked : box36647_1_gram345.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram344_left = true :=
  Tree.checkToFrom_close_eq box36647_1_gram345_run (by decide +kernel)

private def box36647_1_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram344_right.bind (run row36647Orientation.signs 8 0x427676947264647274627694746242514296927621a5a2657652))).map Grid.toRows)
private def box36647_1_gram346_run0 : Option (Grid 11) := box36647_1_gram346_run0Rows.map Grid.ofRows
private theorem box36647_1_gram346_run0_eq : (box36647_1_gram344_right.bind (run row36647Orientation.signs 8 0x427676947264647274627694746242514296927621a5a2657652)) = box36647_1_gram346_run0 := by decide +kernel

private def box36647_1_gram346_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram346_run0.bind (run row36647Orientation.signs 5 0x42767694726464727462))).map Grid.toRows)
private def box36647_1_gram346_run8 : Option (Grid 11) := box36647_1_gram346_run8Rows.map Grid.ofRows
private theorem box36647_1_gram346_run8_eq : (box36647_1_gram346_run0.bind (run row36647Orientation.signs 5 0x42767694726464727462)) = box36647_1_gram346_run8 := by decide +kernel

private theorem box36647_1_gram346_run : box36647_1_gram344_right.bind (run row36647Orientation.signs 13 0x427676947264647274627694746242514296927621a5a2657652) = box36647_1_gram346_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x427676947264647274627694746242514296927621a5a2657652 box36647_1_gram346_run0_eq (box36647_1_gram346_run8_eq)

def box36647_1_gram346 : Tree 11 := .close 13 0x427676947264647274627694746242514296927621a5a2657652
private theorem box36647_1_gram346_checked : box36647_1_gram346.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram344_right = true :=
  Tree.checkToFrom_close_eq box36647_1_gram346_run (by decide +kernel)

def box36647_1_gram344 : Tree 11 := .split 3 0x619491549564 5 6 (143241407212878) box36647_1_gram345 box36647_1_gram346
private theorem box36647_1_gram344_checked : box36647_1_gram344.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram343_left = true :=
  Tree.checkToFrom_split_eq box36647_1_gram344_run box36647_1_gram344_left_eq box36647_1_gram344_right_eq box36647_1_gram345_checked box36647_1_gram346_checked

private def box36647_1_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram343_right.bind (run row36647Orientation.signs 3 0x619491549564))).map Grid.toRows)
private def box36647_1_gram347_run0 : Option (Grid 11) := box36647_1_gram347_run0Rows.map Grid.ofRows
private theorem box36647_1_gram347_run0_eq : (box36647_1_gram343_right.bind (run row36647Orientation.signs 3 0x619491549564)) = box36647_1_gram347_run0 := by decide +kernel

private theorem box36647_1_gram347_run : box36647_1_gram343_right.bind (run row36647Orientation.signs 3 0x619491549564) = box36647_1_gram347_run0 :=
  box36647_1_gram347_run0_eq

private def box36647_1_gram347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram347_run0 0 0 5 6 (143241407212878) false).map Grid.toRows)
private def box36647_1_gram347_left : Option (Grid 11) := box36647_1_gram347_leftRows.map Grid.ofRows
private theorem box36647_1_gram347_left_eq : splitChild? row36647Orientation.signs box36647_1_gram347_run0 0 0 5 6 (143241407212878) false = box36647_1_gram347_left := by decide +kernel

private def box36647_1_gram347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram347_run0 0 0 5 6 (143241407212878) true).map Grid.toRows)
private def box36647_1_gram347_right : Option (Grid 11) := box36647_1_gram347_rightRows.map Grid.ofRows
private theorem box36647_1_gram347_right_eq : splitChild? row36647Orientation.signs box36647_1_gram347_run0 0 0 5 6 (143241407212878) true = box36647_1_gram347_right := by decide +kernel

private def box36647_1_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram347_left.bind (run row36647Orientation.signs 2 0x64516152))).map Grid.toRows)
private def box36647_1_gram348_run0 : Option (Grid 11) := box36647_1_gram348_run0Rows.map Grid.ofRows
private theorem box36647_1_gram348_run0_eq : (box36647_1_gram347_left.bind (run row36647Orientation.signs 2 0x64516152)) = box36647_1_gram348_run0 := by decide +kernel

private theorem box36647_1_gram348_run : box36647_1_gram347_left.bind (run row36647Orientation.signs 2 0x64516152) = box36647_1_gram348_run0 :=
  box36647_1_gram348_run0_eq

def box36647_1_gram348 : Tree 11 := .close 2 0x64516152
private theorem box36647_1_gram348_checked : box36647_1_gram348.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram347_left = true :=
  Tree.checkToFrom_close_eq box36647_1_gram348_run (by decide +kernel)

private def box36647_1_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram347_right.bind (run row36647Orientation.signs 8 0x7164615471a265726472a76274627652615276426542425142a621a5a265))).map Grid.toRows)
private def box36647_1_gram349_run0 : Option (Grid 11) := box36647_1_gram349_run0Rows.map Grid.ofRows
private theorem box36647_1_gram349_run0_eq : (box36647_1_gram347_right.bind (run row36647Orientation.signs 8 0x7164615471a265726472a76274627652615276426542425142a621a5a265)) = box36647_1_gram349_run0 := by decide +kernel

private def box36647_1_gram349_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram349_run0.bind (run row36647Orientation.signs 7 0x7164615471a265726472a7627462))).map Grid.toRows)
private def box36647_1_gram349_run8 : Option (Grid 11) := box36647_1_gram349_run8Rows.map Grid.ofRows
private theorem box36647_1_gram349_run8_eq : (box36647_1_gram349_run0.bind (run row36647Orientation.signs 7 0x7164615471a265726472a7627462)) = box36647_1_gram349_run8 := by decide +kernel

private theorem box36647_1_gram349_run : box36647_1_gram347_right.bind (run row36647Orientation.signs 15 0x7164615471a265726472a76274627652615276426542425142a621a5a265) = box36647_1_gram349_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x7164615471a265726472a76274627652615276426542425142a621a5a265 box36647_1_gram349_run0_eq (box36647_1_gram349_run8_eq)

def box36647_1_gram349 : Tree 11 := .close 15 0x7164615471a265726472a76274627652615276426542425142a621a5a265
private theorem box36647_1_gram349_checked : box36647_1_gram349.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram347_right = true :=
  Tree.checkToFrom_close_eq box36647_1_gram349_run (by decide +kernel)

def box36647_1_gram347 : Tree 11 := .split 3 0x619491549564 5 6 (143241407212878) box36647_1_gram348 box36647_1_gram349
private theorem box36647_1_gram347_checked : box36647_1_gram347.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram343_right = true :=
  Tree.checkToFrom_split_eq box36647_1_gram347_run box36647_1_gram347_left_eq box36647_1_gram347_right_eq box36647_1_gram348_checked box36647_1_gram349_checked

def box36647_1_gram343 : Tree 11 := .split 0 0x0 4 6 (-39569293513950) box36647_1_gram344 box36647_1_gram347
private theorem box36647_1_gram343_checked : box36647_1_gram343.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram342_left = true :=
  Tree.checkToFrom_split_eq box36647_1_gram343_run box36647_1_gram343_left_eq box36647_1_gram343_right_eq box36647_1_gram344_checked box36647_1_gram347_checked

private def box36647_1_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram342_right.bind (run row36647Orientation.signs 8 0x91546152425121509541504140515041a45140515041))).map Grid.toRows)
private def box36647_1_gram350_run0 : Option (Grid 11) := box36647_1_gram350_run0Rows.map Grid.ofRows
private theorem box36647_1_gram350_run0_eq : (box36647_1_gram342_right.bind (run row36647Orientation.signs 8 0x91546152425121509541504140515041a45140515041)) = box36647_1_gram350_run0 := by decide +kernel

private def box36647_1_gram350_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram350_run0.bind (run row36647Orientation.signs 3 0x915461524251))).map Grid.toRows)
private def box36647_1_gram350_run8 : Option (Grid 11) := box36647_1_gram350_run8Rows.map Grid.ofRows
private theorem box36647_1_gram350_run8_eq : (box36647_1_gram350_run0.bind (run row36647Orientation.signs 3 0x915461524251)) = box36647_1_gram350_run8 := by decide +kernel

private theorem box36647_1_gram350_run : box36647_1_gram342_right.bind (run row36647Orientation.signs 11 0x91546152425121509541504140515041a45140515041) = box36647_1_gram350_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x91546152425121509541504140515041a45140515041 box36647_1_gram350_run0_eq (box36647_1_gram350_run8_eq)

private def box36647_1_gram350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram350_run8 0 0 4 6 (-39569293513950) false).map Grid.toRows)
private def box36647_1_gram350_left : Option (Grid 11) := box36647_1_gram350_leftRows.map Grid.ofRows
private theorem box36647_1_gram350_left_eq : splitChild? row36647Orientation.signs box36647_1_gram350_run8 0 0 4 6 (-39569293513950) false = box36647_1_gram350_left := by decide +kernel

private def box36647_1_gram350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram350_run8 0 0 4 6 (-39569293513950) true).map Grid.toRows)
private def box36647_1_gram350_right : Option (Grid 11) := box36647_1_gram350_rightRows.map Grid.ofRows
private theorem box36647_1_gram350_right_eq : splitChild? row36647Orientation.signs box36647_1_gram350_run8 0 0 4 6 (-39569293513950) true = box36647_1_gram350_right := by decide +kernel

private def box36647_1_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram350_left.bind (run row36647Orientation.signs 1 0x6194))).map Grid.toRows)
private def box36647_1_gram351_run0 : Option (Grid 11) := box36647_1_gram351_run0Rows.map Grid.ofRows
private theorem box36647_1_gram351_run0_eq : (box36647_1_gram350_left.bind (run row36647Orientation.signs 1 0x6194)) = box36647_1_gram351_run0 := by decide +kernel

private theorem box36647_1_gram351_run : box36647_1_gram350_left.bind (run row36647Orientation.signs 1 0x6194) = box36647_1_gram351_run0 :=
  box36647_1_gram351_run0_eq

private def box36647_1_gram351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram351_run0 0 0 5 6 (143241407212878) false).map Grid.toRows)
private def box36647_1_gram351_left : Option (Grid 11) := box36647_1_gram351_leftRows.map Grid.ofRows
private theorem box36647_1_gram351_left_eq : splitChild? row36647Orientation.signs box36647_1_gram351_run0 0 0 5 6 (143241407212878) false = box36647_1_gram351_left := by decide +kernel

private def box36647_1_gram351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram351_run0 0 0 5 6 (143241407212878) true).map Grid.toRows)
private def box36647_1_gram351_right : Option (Grid 11) := box36647_1_gram351_rightRows.map Grid.ofRows
private theorem box36647_1_gram351_right_eq : splitChild? row36647Orientation.signs box36647_1_gram351_run0 0 0 5 6 (143241407212878) true = box36647_1_gram351_right := by decide +kernel

private def box36647_1_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram351_left.bind (run row36647Orientation.signs 3 0x42a6a2656152))).map Grid.toRows)
private def box36647_1_gram352_run0 : Option (Grid 11) := box36647_1_gram352_run0Rows.map Grid.ofRows
private theorem box36647_1_gram352_run0_eq : (box36647_1_gram351_left.bind (run row36647Orientation.signs 3 0x42a6a2656152)) = box36647_1_gram352_run0 := by decide +kernel

private theorem box36647_1_gram352_run : box36647_1_gram351_left.bind (run row36647Orientation.signs 3 0x42a6a2656152) = box36647_1_gram352_run0 :=
  box36647_1_gram352_run0_eq

private def box36647_1_gram352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram352_run0 0 0 4 5 (169159435637610) false).map Grid.toRows)
private def box36647_1_gram352_left : Option (Grid 11) := box36647_1_gram352_leftRows.map Grid.ofRows
private theorem box36647_1_gram352_left_eq : splitChild? row36647Orientation.signs box36647_1_gram352_run0 0 0 4 5 (169159435637610) false = box36647_1_gram352_left := by decide +kernel

private def box36647_1_gram352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram352_run0 0 0 4 5 (169159435637610) true).map Grid.toRows)
private def box36647_1_gram352_right : Option (Grid 11) := box36647_1_gram352_rightRows.map Grid.ofRows
private theorem box36647_1_gram352_right_eq : splitChild? row36647Orientation.signs box36647_1_gram352_run0 0 0 4 5 (169159435637610) true = box36647_1_gram352_right := by decide +kernel

private def box36647_1_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram352_left.bind (run row36647Orientation.signs 7 0xa1646154a4625462645265424251))).map Grid.toRows)
private def box36647_1_gram353_run0 : Option (Grid 11) := box36647_1_gram353_run0Rows.map Grid.ofRows
private theorem box36647_1_gram353_run0_eq : (box36647_1_gram352_left.bind (run row36647Orientation.signs 7 0xa1646154a4625462645265424251)) = box36647_1_gram353_run0 := by decide +kernel

private theorem box36647_1_gram353_run : box36647_1_gram352_left.bind (run row36647Orientation.signs 7 0xa1646154a4625462645265424251) = box36647_1_gram353_run0 :=
  box36647_1_gram353_run0_eq

def box36647_1_gram353 : Tree 11 := .close 7 0xa1646154a4625462645265424251
private theorem box36647_1_gram353_checked : box36647_1_gram353.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram352_left = true :=
  Tree.checkToFrom_close_eq box36647_1_gram353_run (by decide +kernel)

private def box36647_1_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram352_right.bind (run row36647Orientation.signs 6 0x41a661a461949154a4519541))).map Grid.toRows)
private def box36647_1_gram354_run0 : Option (Grid 11) := box36647_1_gram354_run0Rows.map Grid.ofRows
private theorem box36647_1_gram354_run0_eq : (box36647_1_gram352_right.bind (run row36647Orientation.signs 6 0x41a661a461949154a4519541)) = box36647_1_gram354_run0 := by decide +kernel

private theorem box36647_1_gram354_run : box36647_1_gram352_right.bind (run row36647Orientation.signs 6 0x41a661a461949154a4519541) = box36647_1_gram354_run0 :=
  box36647_1_gram354_run0_eq

def box36647_1_gram354 : Tree 11 := .close 6 0x41a661a461949154a4519541
private theorem box36647_1_gram354_checked : box36647_1_gram354.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram352_right = true :=
  Tree.checkToFrom_close_eq box36647_1_gram354_run (by decide +kernel)

def box36647_1_gram352 : Tree 11 := .split 3 0x42a6a2656152 4 5 (169159435637610) box36647_1_gram353 box36647_1_gram354
private theorem box36647_1_gram352_checked : box36647_1_gram352.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram351_left = true :=
  Tree.checkToFrom_split_eq box36647_1_gram352_run box36647_1_gram352_left_eq box36647_1_gram352_right_eq box36647_1_gram353_checked box36647_1_gram354_checked

private def box36647_1_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram351_right.bind (run row36647Orientation.signs 4 0x71a242a5a2657652))).map Grid.toRows)
private def box36647_1_gram355_run0 : Option (Grid 11) := box36647_1_gram355_run0Rows.map Grid.ofRows
private theorem box36647_1_gram355_run0_eq : (box36647_1_gram351_right.bind (run row36647Orientation.signs 4 0x71a242a5a2657652)) = box36647_1_gram355_run0 := by decide +kernel

private theorem box36647_1_gram355_run : box36647_1_gram351_right.bind (run row36647Orientation.signs 4 0x71a242a5a2657652) = box36647_1_gram355_run0 :=
  box36647_1_gram355_run0_eq

private def box36647_1_gram355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram355_run0 0 0 4 5 (169159435637610) false).map Grid.toRows)
private def box36647_1_gram355_left : Option (Grid 11) := box36647_1_gram355_leftRows.map Grid.ofRows
private theorem box36647_1_gram355_left_eq : splitChild? row36647Orientation.signs box36647_1_gram355_run0 0 0 4 5 (169159435637610) false = box36647_1_gram355_left := by decide +kernel

private def box36647_1_gram355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram355_run0 0 0 4 5 (169159435637610) true).map Grid.toRows)
private def box36647_1_gram355_right : Option (Grid 11) := box36647_1_gram355_rightRows.map Grid.ofRows
private theorem box36647_1_gram355_right_eq : splitChild? row36647Orientation.signs box36647_1_gram355_run0 0 0 4 5 (169159435637610) true = box36647_1_gram355_right := by decide +kernel

private def box36647_1_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram355_left.bind (run row36647Orientation.signs 8 0x76424251427642a521a47694a264746274514251))).map Grid.toRows)
private def box36647_1_gram356_run0 : Option (Grid 11) := box36647_1_gram356_run0Rows.map Grid.ofRows
private theorem box36647_1_gram356_run0_eq : (box36647_1_gram355_left.bind (run row36647Orientation.signs 8 0x76424251427642a521a47694a264746274514251)) = box36647_1_gram356_run0 := by decide +kernel

private def box36647_1_gram356_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram356_run0.bind (run row36647Orientation.signs 2 0x76424251))).map Grid.toRows)
private def box36647_1_gram356_run8 : Option (Grid 11) := box36647_1_gram356_run8Rows.map Grid.ofRows
private theorem box36647_1_gram356_run8_eq : (box36647_1_gram356_run0.bind (run row36647Orientation.signs 2 0x76424251)) = box36647_1_gram356_run8 := by decide +kernel

private theorem box36647_1_gram356_run : box36647_1_gram355_left.bind (run row36647Orientation.signs 10 0x76424251427642a521a47694a264746274514251) = box36647_1_gram356_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x76424251427642a521a47694a264746274514251 box36647_1_gram356_run0_eq (box36647_1_gram356_run8_eq)

def box36647_1_gram356 : Tree 11 := .close 10 0x76424251427642a521a47694a264746274514251
private theorem box36647_1_gram356_checked : box36647_1_gram356.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram355_left = true :=
  Tree.checkToFrom_close_eq box36647_1_gram356_run (by decide +kernel)

private def box36647_1_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram355_right.bind (run row36647Orientation.signs 8 0x715474627162764242a17691a2717451425142a591a461a421a46194a96491547154a45174519541))).map Grid.toRows)
private def box36647_1_gram357_run0 : Option (Grid 11) := box36647_1_gram357_run0Rows.map Grid.ofRows
private theorem box36647_1_gram357_run0_eq : (box36647_1_gram355_right.bind (run row36647Orientation.signs 8 0x715474627162764242a17691a2717451425142a591a461a421a46194a96491547154a45174519541)) = box36647_1_gram357_run0 := by decide +kernel

private def box36647_1_gram357_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram357_run0.bind (run row36647Orientation.signs 8 0x715474627162764242a17691a2717451425142a591a461a4))).map Grid.toRows)
private def box36647_1_gram357_run8 : Option (Grid 11) := box36647_1_gram357_run8Rows.map Grid.ofRows
private theorem box36647_1_gram357_run8_eq : (box36647_1_gram357_run0.bind (run row36647Orientation.signs 8 0x715474627162764242a17691a2717451425142a591a461a4)) = box36647_1_gram357_run8 := by decide +kernel

private def box36647_1_gram357_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram357_run8.bind (run row36647Orientation.signs 4 0x7154746271627642))).map Grid.toRows)
private def box36647_1_gram357_run16 : Option (Grid 11) := box36647_1_gram357_run16Rows.map Grid.ofRows
private theorem box36647_1_gram357_run16_eq : (box36647_1_gram357_run8.bind (run row36647Orientation.signs 4 0x7154746271627642)) = box36647_1_gram357_run16 := by decide +kernel

private theorem box36647_1_gram357_run : box36647_1_gram355_right.bind (run row36647Orientation.signs 20 0x715474627162764242a17691a2717451425142a591a461a421a46194a96491547154a45174519541) = box36647_1_gram357_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x715474627162764242a17691a2717451425142a591a461a421a46194a96491547154a45174519541 box36647_1_gram357_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x715474627162764242a17691a2717451425142a591a461a4 box36647_1_gram357_run8_eq (box36647_1_gram357_run16_eq))

def box36647_1_gram357 : Tree 11 := .close 20 0x715474627162764242a17691a2717451425142a591a461a421a46194a96491547154a45174519541
private theorem box36647_1_gram357_checked : box36647_1_gram357.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram355_right = true :=
  Tree.checkToFrom_close_eq box36647_1_gram357_run (by decide +kernel)

def box36647_1_gram355 : Tree 11 := .split 4 0x71a242a5a2657652 4 5 (169159435637610) box36647_1_gram356 box36647_1_gram357
private theorem box36647_1_gram355_checked : box36647_1_gram355.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram351_right = true :=
  Tree.checkToFrom_split_eq box36647_1_gram355_run box36647_1_gram355_left_eq box36647_1_gram355_right_eq box36647_1_gram356_checked box36647_1_gram357_checked

def box36647_1_gram351 : Tree 11 := .split 1 0x6194 5 6 (143241407212878) box36647_1_gram352 box36647_1_gram355
private theorem box36647_1_gram351_checked : box36647_1_gram351.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram350_left = true :=
  Tree.checkToFrom_split_eq box36647_1_gram351_run box36647_1_gram351_left_eq box36647_1_gram351_right_eq box36647_1_gram352_checked box36647_1_gram355_checked

private def box36647_1_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram350_right.bind (run row36647Orientation.signs 5 0x619491549541a9649564))).map Grid.toRows)
private def box36647_1_gram358_run0 : Option (Grid 11) := box36647_1_gram358_run0Rows.map Grid.ofRows
private theorem box36647_1_gram358_run0_eq : (box36647_1_gram350_right.bind (run row36647Orientation.signs 5 0x619491549541a9649564)) = box36647_1_gram358_run0 := by decide +kernel

private theorem box36647_1_gram358_run : box36647_1_gram350_right.bind (run row36647Orientation.signs 5 0x619491549541a9649564) = box36647_1_gram358_run0 :=
  box36647_1_gram358_run0_eq

private def box36647_1_gram358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram358_run0 0 0 5 6 (143241407212878) false).map Grid.toRows)
private def box36647_1_gram358_left : Option (Grid 11) := box36647_1_gram358_leftRows.map Grid.ofRows
private theorem box36647_1_gram358_left_eq : splitChild? row36647Orientation.signs box36647_1_gram358_run0 0 0 5 6 (143241407212878) false = box36647_1_gram358_left := by decide +kernel

private def box36647_1_gram358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram358_run0 0 0 5 6 (143241407212878) true).map Grid.toRows)
private def box36647_1_gram358_right : Option (Grid 11) := box36647_1_gram358_rightRows.map Grid.ofRows
private theorem box36647_1_gram358_right_eq : splitChild? row36647Orientation.signs box36647_1_gram358_run0 0 0 5 6 (143241407212878) true = box36647_1_gram358_right := by decide +kernel

private def box36647_1_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram358_left.bind (run row36647Orientation.signs 7 0x9651954191a661a4916461546152))).map Grid.toRows)
private def box36647_1_gram359_run0 : Option (Grid 11) := box36647_1_gram359_run0Rows.map Grid.ofRows
private theorem box36647_1_gram359_run0_eq : (box36647_1_gram358_left.bind (run row36647Orientation.signs 7 0x9651954191a661a4916461546152)) = box36647_1_gram359_run0 := by decide +kernel

private theorem box36647_1_gram359_run : box36647_1_gram358_left.bind (run row36647Orientation.signs 7 0x9651954191a661a4916461546152) = box36647_1_gram359_run0 :=
  box36647_1_gram359_run0_eq

def box36647_1_gram359 : Tree 11 := .close 7 0x9651954191a661a4916461546152
private theorem box36647_1_gram359_checked : box36647_1_gram359.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram358_left = true :=
  Tree.checkToFrom_close_eq box36647_1_gram359_run (by decide +kernel)

private def box36647_1_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram358_right.bind (run row36647Orientation.signs 8 0xa172a762764242a142a521a4a2647154746242a6a2657652))).map Grid.toRows)
private def box36647_1_gram360_run0 : Option (Grid 11) := box36647_1_gram360_run0Rows.map Grid.ofRows
private theorem box36647_1_gram360_run0_eq : (box36647_1_gram358_right.bind (run row36647Orientation.signs 8 0xa172a762764242a142a521a4a2647154746242a6a2657652)) = box36647_1_gram360_run0 := by decide +kernel

private def box36647_1_gram360_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram360_run0.bind (run row36647Orientation.signs 4 0xa172a762764242a1))).map Grid.toRows)
private def box36647_1_gram360_run8 : Option (Grid 11) := box36647_1_gram360_run8Rows.map Grid.ofRows
private theorem box36647_1_gram360_run8_eq : (box36647_1_gram360_run0.bind (run row36647Orientation.signs 4 0xa172a762764242a1)) = box36647_1_gram360_run8 := by decide +kernel

private theorem box36647_1_gram360_run : box36647_1_gram358_right.bind (run row36647Orientation.signs 12 0xa172a762764242a142a521a4a2647154746242a6a2657652) = box36647_1_gram360_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0xa172a762764242a142a521a4a2647154746242a6a2657652 box36647_1_gram360_run0_eq (box36647_1_gram360_run8_eq)

def box36647_1_gram360 : Tree 11 := .close 12 0xa172a762764242a142a521a4a2647154746242a6a2657652
private theorem box36647_1_gram360_checked : box36647_1_gram360.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram358_right = true :=
  Tree.checkToFrom_close_eq box36647_1_gram360_run (by decide +kernel)

def box36647_1_gram358 : Tree 11 := .split 5 0x619491549541a9649564 5 6 (143241407212878) box36647_1_gram359 box36647_1_gram360
private theorem box36647_1_gram358_checked : box36647_1_gram358.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram350_right = true :=
  Tree.checkToFrom_split_eq box36647_1_gram358_run box36647_1_gram358_left_eq box36647_1_gram358_right_eq box36647_1_gram359_checked box36647_1_gram360_checked

def box36647_1_gram350 : Tree 11 := .split 11 0x91546152425121509541504140515041a45140515041 4 6 (-39569293513950) box36647_1_gram351 box36647_1_gram358
private theorem box36647_1_gram350_checked : box36647_1_gram350.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram342_right = true :=
  Tree.checkToFrom_split_eq box36647_1_gram350_run box36647_1_gram350_left_eq box36647_1_gram350_right_eq box36647_1_gram351_checked box36647_1_gram358_checked

def box36647_1_gram342 : Tree 11 := .split 0 0x0 4 5 (143241407212878) box36647_1_gram343 box36647_1_gram350
private theorem box36647_1_gram342_checked : box36647_1_gram342.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram336_right = true :=
  Tree.checkToFrom_split_eq box36647_1_gram342_run box36647_1_gram342_left_eq box36647_1_gram342_right_eq box36647_1_gram343_checked box36647_1_gram350_checked

def box36647_1_gram336 : Tree 11 := .split 0 0x0 5 6 (91405350363414) box36647_1_gram337 box36647_1_gram342
theorem box36647_1_gram336_checked : box36647_1_gram336.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram228_right = true :=
  Tree.checkToFrom_split_eq box36647_1_gram336_run box36647_1_gram336_left_eq box36647_1_gram336_right_eq box36647_1_gram337_checked box36647_1_gram342_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
