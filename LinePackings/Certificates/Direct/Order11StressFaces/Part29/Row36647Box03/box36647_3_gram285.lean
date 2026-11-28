module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box03.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box03.Bounds

/-! # Gram checks for row 36647 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_3_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram284_left.bind (run row36647Orientation.signs 1 0x9154))).map Grid.toRows)
private def box36647_3_gram285_run0 : Option (Grid 11) := box36647_3_gram285_run0Rows.map Grid.ofRows
private theorem box36647_3_gram285_run0_eq : (box36647_3_gram284_left.bind (run row36647Orientation.signs 1 0x9154)) = box36647_3_gram285_run0 := by decide +kernel

private theorem box36647_3_gram285_run : box36647_3_gram284_left.bind (run row36647Orientation.signs 1 0x9154) = box36647_3_gram285_run0 :=
  box36647_3_gram285_run0_eq

private def box36647_3_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram285_run0 0 0 4 6 (-144482044541166) false).map Grid.toRows)
private def box36647_3_gram285_left : Option (Grid 11) := box36647_3_gram285_leftRows.map Grid.ofRows
private theorem box36647_3_gram285_left_eq : splitChild? row36647Orientation.signs box36647_3_gram285_run0 0 0 4 6 (-144482044541166) false = box36647_3_gram285_left := by decide +kernel

private def box36647_3_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram285_run0 0 0 4 6 (-144482044541166) true).map Grid.toRows)
private def box36647_3_gram285_right : Option (Grid 11) := box36647_3_gram285_rightRows.map Grid.ofRows
private theorem box36647_3_gram285_right_eq : splitChild? row36647Orientation.signs box36647_3_gram285_run0 0 0 4 6 (-144482044541166) true = box36647_3_gram285_right := by decide +kernel

private def box36647_3_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram285_left.bind (run row36647Orientation.signs 1 0xa496))).map Grid.toRows)
private def box36647_3_gram286_run0 : Option (Grid 11) := box36647_3_gram286_run0Rows.map Grid.ofRows
private theorem box36647_3_gram286_run0_eq : (box36647_3_gram285_left.bind (run row36647Orientation.signs 1 0xa496)) = box36647_3_gram286_run0 := by decide +kernel

private theorem box36647_3_gram286_run : box36647_3_gram285_left.bind (run row36647Orientation.signs 1 0xa496) = box36647_3_gram286_run0 :=
  box36647_3_gram286_run0_eq

private def box36647_3_gram286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram286_run0 0 0 5 6 (41571745234831) false).map Grid.toRows)
private def box36647_3_gram286_left : Option (Grid 11) := box36647_3_gram286_leftRows.map Grid.ofRows
private theorem box36647_3_gram286_left_eq : splitChild? row36647Orientation.signs box36647_3_gram286_run0 0 0 5 6 (41571745234831) false = box36647_3_gram286_left := by decide +kernel

private def box36647_3_gram286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram286_run0 0 0 5 6 (41571745234831) true).map Grid.toRows)
private def box36647_3_gram286_right : Option (Grid 11) := box36647_3_gram286_rightRows.map Grid.ofRows
private theorem box36647_3_gram286_right_eq : splitChild? row36647Orientation.signs box36647_3_gram286_run0 0 0 5 6 (41571745234831) true = box36647_3_gram286_right := by decide +kernel

private def box36647_3_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram286_left.bind (run row36647Orientation.signs 8 0x65a2a26565a2a26565a2a26565a2a26565a261a5a2657652))).map Grid.toRows)
private def box36647_3_gram287_run0 : Option (Grid 11) := box36647_3_gram287_run0Rows.map Grid.ofRows
private theorem box36647_3_gram287_run0_eq : (box36647_3_gram286_left.bind (run row36647Orientation.signs 8 0x65a2a26565a2a26565a2a26565a2a26565a261a5a2657652)) = box36647_3_gram287_run0 := by decide +kernel

private def box36647_3_gram287_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram287_run0.bind (run row36647Orientation.signs 4 0x65a2a26565a2a265))).map Grid.toRows)
private def box36647_3_gram287_run8 : Option (Grid 11) := box36647_3_gram287_run8Rows.map Grid.ofRows
private theorem box36647_3_gram287_run8_eq : (box36647_3_gram287_run0.bind (run row36647Orientation.signs 4 0x65a2a26565a2a265)) = box36647_3_gram287_run8 := by decide +kernel

private theorem box36647_3_gram287_run : box36647_3_gram286_left.bind (run row36647Orientation.signs 12 0x65a2a26565a2a26565a2a26565a2a26565a261a5a2657652) = box36647_3_gram287_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x65a2a26565a2a26565a2a26565a2a26565a261a5a2657652 box36647_3_gram287_run0_eq (box36647_3_gram287_run8_eq)

private def box36647_3_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram287_run8 0 0 4 5 (118754469714581) false).map Grid.toRows)
private def box36647_3_gram287_left : Option (Grid 11) := box36647_3_gram287_leftRows.map Grid.ofRows
private theorem box36647_3_gram287_left_eq : splitChild? row36647Orientation.signs box36647_3_gram287_run8 0 0 4 5 (118754469714581) false = box36647_3_gram287_left := by decide +kernel

private def box36647_3_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram287_run8 0 0 4 5 (118754469714581) true).map Grid.toRows)
private def box36647_3_gram287_right : Option (Grid 11) := box36647_3_gram287_rightRows.map Grid.ofRows
private theorem box36647_3_gram287_right_eq : splitChild? row36647Orientation.signs box36647_3_gram287_run8 0 0 4 5 (118754469714581) true = box36647_3_gram287_right := by decide +kernel

private def box36647_3_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram287_left.bind (run row36647Orientation.signs 8 0x54625461645165414265615464514251654142a6a496a4656154645121a6619491549564))).map Grid.toRows)
private def box36647_3_gram288_run0 : Option (Grid 11) := box36647_3_gram288_run0Rows.map Grid.ofRows
private theorem box36647_3_gram288_run0_eq : (box36647_3_gram287_left.bind (run row36647Orientation.signs 8 0x54625461645165414265615464514251654142a6a496a4656154645121a6619491549564)) = box36647_3_gram288_run0 := by decide +kernel

private def box36647_3_gram288_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram288_run0.bind (run row36647Orientation.signs 8 0x54625461645165414265615464514251654142a6))).map Grid.toRows)
private def box36647_3_gram288_run8 : Option (Grid 11) := box36647_3_gram288_run8Rows.map Grid.ofRows
private theorem box36647_3_gram288_run8_eq : (box36647_3_gram288_run0.bind (run row36647Orientation.signs 8 0x54625461645165414265615464514251654142a6)) = box36647_3_gram288_run8 := by decide +kernel

private def box36647_3_gram288_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram288_run8.bind (run row36647Orientation.signs 2 0x54625461))).map Grid.toRows)
private def box36647_3_gram288_run16 : Option (Grid 11) := box36647_3_gram288_run16Rows.map Grid.ofRows
private theorem box36647_3_gram288_run16_eq : (box36647_3_gram288_run8.bind (run row36647Orientation.signs 2 0x54625461)) = box36647_3_gram288_run16 := by decide +kernel

private theorem box36647_3_gram288_run : box36647_3_gram287_left.bind (run row36647Orientation.signs 18 0x54625461645165414265615464514251654142a6a496a4656154645121a6619491549564) = box36647_3_gram288_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x54625461645165414265615464514251654142a6a496a4656154645121a6619491549564 box36647_3_gram288_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x54625461645165414265615464514251654142a6 box36647_3_gram288_run8_eq (box36647_3_gram288_run16_eq))

def box36647_3_gram288 : Tree 11 := .close 18 0x54625461645165414265615464514251654142a6a496a4656154645121a6619491549564
private theorem box36647_3_gram288_checked : box36647_3_gram288.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram287_left = true :=
  Tree.checkToFrom_close_eq box36647_3_gram288_run (by decide +kernel)

private def box36647_3_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram287_right.bind (run row36647Orientation.signs 7 0x61949154a0626052745140515041))).map Grid.toRows)
private def box36647_3_gram289_run0 : Option (Grid 11) := box36647_3_gram289_run0Rows.map Grid.ofRows
private theorem box36647_3_gram289_run0_eq : (box36647_3_gram287_right.bind (run row36647Orientation.signs 7 0x61949154a0626052745140515041)) = box36647_3_gram289_run0 := by decide +kernel

private theorem box36647_3_gram289_run : box36647_3_gram287_right.bind (run row36647Orientation.signs 7 0x61949154a0626052745140515041) = box36647_3_gram289_run0 :=
  box36647_3_gram289_run0_eq

private def box36647_3_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram289_run0 0 0 4 6 (-170209619367750) false).map Grid.toRows)
private def box36647_3_gram289_left : Option (Grid 11) := box36647_3_gram289_leftRows.map Grid.ofRows
private theorem box36647_3_gram289_left_eq : splitChild? row36647Orientation.signs box36647_3_gram289_run0 0 0 4 6 (-170209619367750) false = box36647_3_gram289_left := by decide +kernel

private def box36647_3_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram289_run0 0 0 4 6 (-170209619367750) true).map Grid.toRows)
private def box36647_3_gram289_right : Option (Grid 11) := box36647_3_gram289_rightRows.map Grid.ofRows
private theorem box36647_3_gram289_right_eq : splitChild? row36647Orientation.signs box36647_3_gram289_run0 0 0 4 6 (-170209619367750) true = box36647_3_gram289_right := by decide +kernel

private def box36647_3_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram289_left.bind (run row36647Orientation.signs 8 0x40a8a08480738742a042704240a14251405182a992a6a96421547492a0425042425121a992a67496a465426591a47694a964986482a642a6a496a4658694))).map Grid.toRows)
private def box36647_3_gram290_run0 : Option (Grid 11) := box36647_3_gram290_run0Rows.map Grid.ofRows
private theorem box36647_3_gram290_run0_eq : (box36647_3_gram289_left.bind (run row36647Orientation.signs 8 0x40a8a08480738742a042704240a14251405182a992a6a96421547492a0425042425121a992a67496a465426591a47694a964986482a642a6a496a4658694)) = box36647_3_gram290_run0 := by decide +kernel

private def box36647_3_gram290_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram290_run0.bind (run row36647Orientation.signs 8 0x40a8a08480738742a042704240a14251405182a992a6a96421547492a0425042425121a992a67496a465426591a4))).map Grid.toRows)
private def box36647_3_gram290_run8 : Option (Grid 11) := box36647_3_gram290_run8Rows.map Grid.ofRows
private theorem box36647_3_gram290_run8_eq : (box36647_3_gram290_run0.bind (run row36647Orientation.signs 8 0x40a8a08480738742a042704240a14251405182a992a6a96421547492a0425042425121a992a67496a465426591a4)) = box36647_3_gram290_run8 := by decide +kernel

private def box36647_3_gram290_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram290_run8.bind (run row36647Orientation.signs 8 0x40a8a08480738742a042704240a14251405182a992a6a96421547492a042))).map Grid.toRows)
private def box36647_3_gram290_run16 : Option (Grid 11) := box36647_3_gram290_run16Rows.map Grid.ofRows
private theorem box36647_3_gram290_run16_eq : (box36647_3_gram290_run8.bind (run row36647Orientation.signs 8 0x40a8a08480738742a042704240a14251405182a992a6a96421547492a042)) = box36647_3_gram290_run16 := by decide +kernel

private def box36647_3_gram290_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram290_run16.bind (run row36647Orientation.signs 7 0x40a8a08480738742a042704240a1))).map Grid.toRows)
private def box36647_3_gram290_run24 : Option (Grid 11) := box36647_3_gram290_run24Rows.map Grid.ofRows
private theorem box36647_3_gram290_run24_eq : (box36647_3_gram290_run16.bind (run row36647Orientation.signs 7 0x40a8a08480738742a042704240a1)) = box36647_3_gram290_run24 := by decide +kernel

private theorem box36647_3_gram290_run : box36647_3_gram289_left.bind (run row36647Orientation.signs 31 0x40a8a08480738742a042704240a14251405182a992a6a96421547492a0425042425121a992a67496a465426591a47694a964986482a642a6a496a4658694) = box36647_3_gram290_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0x40a8a08480738742a042704240a14251405182a992a6a96421547492a0425042425121a992a67496a465426591a47694a964986482a642a6a496a4658694 box36647_3_gram290_run0_eq (run_from_eq row36647Orientation.signs 8 15 0x40a8a08480738742a042704240a14251405182a992a6a96421547492a0425042425121a992a67496a465426591a4 box36647_3_gram290_run8_eq (run_from_eq row36647Orientation.signs 8 7 0x40a8a08480738742a042704240a14251405182a992a6a96421547492a042 box36647_3_gram290_run16_eq (box36647_3_gram290_run24_eq)))

def box36647_3_gram290 : Tree 11 := .close 31 0x40a8a08480738742a042704240a14251405182a992a6a96421547492a0425042425121a992a67496a465426591a47694a964986482a642a6a496a4658694
private theorem box36647_3_gram290_checked : box36647_3_gram290.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram289_left = true :=
  Tree.checkToFrom_close_eq box36647_3_gram290_run (by decide +kernel)

private def box36647_3_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram289_right.bind (run row36647Orientation.signs 7 0xa642425142a621a6a46561949164))).map Grid.toRows)
private def box36647_3_gram291_run0 : Option (Grid 11) := box36647_3_gram291_run0Rows.map Grid.ofRows
private theorem box36647_3_gram291_run0_eq : (box36647_3_gram289_right.bind (run row36647Orientation.signs 7 0xa642425142a621a6a46561949164)) = box36647_3_gram291_run0 := by decide +kernel

private theorem box36647_3_gram291_run : box36647_3_gram289_right.bind (run row36647Orientation.signs 7 0xa642425142a621a6a46561949164) = box36647_3_gram291_run0 :=
  box36647_3_gram291_run0_eq

def box36647_3_gram291 : Tree 11 := .close 7 0xa642425142a621a6a46561949164
private theorem box36647_3_gram291_checked : box36647_3_gram291.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram289_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram291_run (by decide +kernel)

def box36647_3_gram289 : Tree 11 := .split 7 0x61949154a0626052745140515041 4 6 (-170209619367750) box36647_3_gram290 box36647_3_gram291
private theorem box36647_3_gram289_checked : box36647_3_gram289.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram287_right = true :=
  Tree.checkToFrom_split_eq box36647_3_gram289_run box36647_3_gram289_left_eq box36647_3_gram289_right_eq box36647_3_gram290_checked box36647_3_gram291_checked

def box36647_3_gram287 : Tree 11 := .split 12 0x65a2a26565a2a26565a2a26565a2a26565a261a5a2657652 4 5 (118754469714581) box36647_3_gram288 box36647_3_gram289
private theorem box36647_3_gram287_checked : box36647_3_gram287.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram286_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram287_run box36647_3_gram287_left_eq box36647_3_gram287_right_eq box36647_3_gram288_checked box36647_3_gram289_checked

private def box36647_3_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram286_right.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36647_3_gram292_run0 : Option (Grid 11) := box36647_3_gram292_run0Rows.map Grid.ofRows
private theorem box36647_3_gram292_run0_eq : (box36647_3_gram286_right.bind (run row36647Orientation.signs 1 0xa265)) = box36647_3_gram292_run0 := by decide +kernel

private theorem box36647_3_gram292_run : box36647_3_gram286_right.bind (run row36647Orientation.signs 1 0xa265) = box36647_3_gram292_run0 :=
  box36647_3_gram292_run0_eq

private def box36647_3_gram292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram292_run0 0 0 4 5 (118754469714581) false).map Grid.toRows)
private def box36647_3_gram292_left : Option (Grid 11) := box36647_3_gram292_leftRows.map Grid.ofRows
private theorem box36647_3_gram292_left_eq : splitChild? row36647Orientation.signs box36647_3_gram292_run0 0 0 4 5 (118754469714581) false = box36647_3_gram292_left := by decide +kernel

private def box36647_3_gram292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram292_run0 0 0 4 5 (118754469714581) true).map Grid.toRows)
private def box36647_3_gram292_right : Option (Grid 11) := box36647_3_gram292_rightRows.map Grid.ofRows
private theorem box36647_3_gram292_right_eq : splitChild? row36647Orientation.signs box36647_3_gram292_run0 0 0 4 5 (118754469714581) true = box36647_3_gram292_right := by decide +kernel

private def box36647_3_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram292_left.bind (run row36647Orientation.signs 1 0x9154))).map Grid.toRows)
private def box36647_3_gram293_run0 : Option (Grid 11) := box36647_3_gram293_run0Rows.map Grid.ofRows
private theorem box36647_3_gram293_run0_eq : (box36647_3_gram292_left.bind (run row36647Orientation.signs 1 0x9154)) = box36647_3_gram293_run0 := by decide +kernel

private theorem box36647_3_gram293_run : box36647_3_gram292_left.bind (run row36647Orientation.signs 1 0x9154) = box36647_3_gram293_run0 :=
  box36647_3_gram293_run0_eq

private def box36647_3_gram293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram293_run0 0 0 4 6 (-170209619367750) false).map Grid.toRows)
private def box36647_3_gram293_left : Option (Grid 11) := box36647_3_gram293_leftRows.map Grid.ofRows
private theorem box36647_3_gram293_left_eq : splitChild? row36647Orientation.signs box36647_3_gram293_run0 0 0 4 6 (-170209619367750) false = box36647_3_gram293_left := by decide +kernel

private def box36647_3_gram293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram293_run0 0 0 4 6 (-170209619367750) true).map Grid.toRows)
private def box36647_3_gram293_right : Option (Grid 11) := box36647_3_gram293_rightRows.map Grid.ofRows
private theorem box36647_3_gram293_right_eq : splitChild? row36647Orientation.signs box36647_3_gram293_run0 0 0 4 6 (-170209619367750) true = box36647_3_gram293_right := by decide +kernel

private def box36647_3_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram293_left.bind (run row36647Orientation.signs 3 0x9864a4968694))).map Grid.toRows)
private def box36647_3_gram294_run0 : Option (Grid 11) := box36647_3_gram294_run0Rows.map Grid.ofRows
private theorem box36647_3_gram294_run0_eq : (box36647_3_gram293_left.bind (run row36647Orientation.signs 3 0x9864a4968694)) = box36647_3_gram294_run0 := by decide +kernel

private theorem box36647_3_gram294_run : box36647_3_gram293_left.bind (run row36647Orientation.signs 3 0x9864a4968694) = box36647_3_gram294_run0 :=
  box36647_3_gram294_run0_eq

private def box36647_3_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram294_run0 0 0 5 6 (67299320061414) false).map Grid.toRows)
private def box36647_3_gram294_left : Option (Grid 11) := box36647_3_gram294_leftRows.map Grid.ofRows
private theorem box36647_3_gram294_left_eq : splitChild? row36647Orientation.signs box36647_3_gram294_run0 0 0 5 6 (67299320061414) false = box36647_3_gram294_left := by decide +kernel

private def box36647_3_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram294_run0 0 0 5 6 (67299320061414) true).map Grid.toRows)
private def box36647_3_gram294_right : Option (Grid 11) := box36647_3_gram294_rightRows.map Grid.ofRows
private theorem box36647_3_gram294_right_eq : splitChild? row36647Orientation.signs box36647_3_gram294_run0 0 0 5 6 (67299320061414) true = box36647_3_gram294_right := by decide +kernel

private def box36647_3_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram294_left.bind (run row36647Orientation.signs 8 0x2154425121a642656194915442a661a5a4659564))).map Grid.toRows)
private def box36647_3_gram295_run0 : Option (Grid 11) := box36647_3_gram295_run0Rows.map Grid.ofRows
private theorem box36647_3_gram295_run0_eq : (box36647_3_gram294_left.bind (run row36647Orientation.signs 8 0x2154425121a642656194915442a661a5a4659564)) = box36647_3_gram295_run0 := by decide +kernel

private def box36647_3_gram295_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram295_run0.bind (run row36647Orientation.signs 2 0x21544251))).map Grid.toRows)
private def box36647_3_gram295_run8 : Option (Grid 11) := box36647_3_gram295_run8Rows.map Grid.ofRows
private theorem box36647_3_gram295_run8_eq : (box36647_3_gram295_run0.bind (run row36647Orientation.signs 2 0x21544251)) = box36647_3_gram295_run8 := by decide +kernel

private theorem box36647_3_gram295_run : box36647_3_gram294_left.bind (run row36647Orientation.signs 10 0x2154425121a642656194915442a661a5a4659564) = box36647_3_gram295_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x2154425121a642656194915442a661a5a4659564 box36647_3_gram295_run0_eq (box36647_3_gram295_run8_eq)

private def box36647_3_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram295_run8 0 0 4 5 (105890682301289) false).map Grid.toRows)
private def box36647_3_gram295_left : Option (Grid 11) := box36647_3_gram295_leftRows.map Grid.ofRows
private theorem box36647_3_gram295_left_eq : splitChild? row36647Orientation.signs box36647_3_gram295_run8 0 0 4 5 (105890682301289) false = box36647_3_gram295_left := by decide +kernel

private def box36647_3_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram295_run8 0 0 4 5 (105890682301289) true).map Grid.toRows)
private def box36647_3_gram295_right : Option (Grid 11) := box36647_3_gram295_rightRows.map Grid.ofRows
private theorem box36647_3_gram295_right_eq : splitChild? row36647Orientation.signs box36647_3_gram295_run8 0 0 4 5 (105890682301289) true = box36647_3_gram295_right := by decide +kernel

private def box36647_3_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram295_left.bind (run row36647Orientation.signs 5 0x54626542426565424251))).map Grid.toRows)
private def box36647_3_gram296_run0 : Option (Grid 11) := box36647_3_gram296_run0Rows.map Grid.ofRows
private theorem box36647_3_gram296_run0_eq : (box36647_3_gram295_left.bind (run row36647Orientation.signs 5 0x54626542426565424251)) = box36647_3_gram296_run0 := by decide +kernel

private theorem box36647_3_gram296_run : box36647_3_gram295_left.bind (run row36647Orientation.signs 5 0x54626542426565424251) = box36647_3_gram296_run0 :=
  box36647_3_gram296_run0_eq

def box36647_3_gram296 : Tree 11 := .close 5 0x54626542426565424251
private theorem box36647_3_gram296_checked : box36647_3_gram296.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram295_left = true :=
  Tree.checkToFrom_close_eq box36647_3_gram296_run (by decide +kernel)

private def box36647_3_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram295_right.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_3_gram297_run0 : Option (Grid 11) := box36647_3_gram297_run0Rows.map Grid.ofRows
private theorem box36647_3_gram297_run0_eq : (box36647_3_gram295_right.bind (run row36647Orientation.signs 1 0x4251)) = box36647_3_gram297_run0 := by decide +kernel

private theorem box36647_3_gram297_run : box36647_3_gram295_right.bind (run row36647Orientation.signs 1 0x4251) = box36647_3_gram297_run0 :=
  box36647_3_gram297_run0_eq

private def box36647_3_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram297_run0 0 0 5 6 (54435532648122) false).map Grid.toRows)
private def box36647_3_gram297_left : Option (Grid 11) := box36647_3_gram297_leftRows.map Grid.ofRows
private theorem box36647_3_gram297_left_eq : splitChild? row36647Orientation.signs box36647_3_gram297_run0 0 0 5 6 (54435532648122) false = box36647_3_gram297_left := by decide +kernel

private def box36647_3_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram297_run0 0 0 5 6 (54435532648122) true).map Grid.toRows)
private def box36647_3_gram297_right : Option (Grid 11) := box36647_3_gram297_rightRows.map Grid.ofRows
private theorem box36647_3_gram297_right_eq : splitChild? row36647Orientation.signs box36647_3_gram297_run0 0 0 5 6 (54435532648122) true = box36647_3_gram297_right := by decide +kernel

private def box36647_3_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram297_left.bind (run row36647Orientation.signs 6 0x654254616451426561546152))).map Grid.toRows)
private def box36647_3_gram298_run0 : Option (Grid 11) := box36647_3_gram298_run0Rows.map Grid.ofRows
private theorem box36647_3_gram298_run0_eq : (box36647_3_gram297_left.bind (run row36647Orientation.signs 6 0x654254616451426561546152)) = box36647_3_gram298_run0 := by decide +kernel

private theorem box36647_3_gram298_run : box36647_3_gram297_left.bind (run row36647Orientation.signs 6 0x654254616451426561546152) = box36647_3_gram298_run0 :=
  box36647_3_gram298_run0_eq

def box36647_3_gram298 : Tree 11 := .close 6 0x654254616451426561546152
private theorem box36647_3_gram298_checked : box36647_3_gram298.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram297_left = true :=
  Tree.checkToFrom_close_eq box36647_3_gram298_run (by decide +kernel)

private def box36647_3_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram297_right.bind (run row36647Orientation.signs 2 0x65424265))).map Grid.toRows)
private def box36647_3_gram299_run0 : Option (Grid 11) := box36647_3_gram299_run0Rows.map Grid.ofRows
private theorem box36647_3_gram299_run0_eq : (box36647_3_gram297_right.bind (run row36647Orientation.signs 2 0x65424265)) = box36647_3_gram299_run0 := by decide +kernel

private theorem box36647_3_gram299_run : box36647_3_gram297_right.bind (run row36647Orientation.signs 2 0x65424265) = box36647_3_gram299_run0 :=
  box36647_3_gram299_run0_eq

def box36647_3_gram299 : Tree 11 := .close 2 0x65424265
private theorem box36647_3_gram299_checked : box36647_3_gram299.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram297_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram299_run (by decide +kernel)

def box36647_3_gram297 : Tree 11 := .split 1 0x4251 5 6 (54435532648122) box36647_3_gram298 box36647_3_gram299
private theorem box36647_3_gram297_checked : box36647_3_gram297.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram295_right = true :=
  Tree.checkToFrom_split_eq box36647_3_gram297_run box36647_3_gram297_left_eq box36647_3_gram297_right_eq box36647_3_gram298_checked box36647_3_gram299_checked

def box36647_3_gram295 : Tree 11 := .split 10 0x2154425121a642656194915442a661a5a4659564 4 5 (105890682301289) box36647_3_gram296 box36647_3_gram297
private theorem box36647_3_gram295_checked : box36647_3_gram295.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram294_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram295_run box36647_3_gram295_left_eq box36647_3_gram295_right_eq box36647_3_gram296_checked box36647_3_gram297_checked

private theorem box36647_3_gram300_run : box36647_3_gram294_right.bind (run row36647Orientation.signs 0 0x0) = box36647_3_gram294_right :=
  run_from_zero row36647Orientation.signs 0 box36647_3_gram294_right

private def box36647_3_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram294_right 0 0 5 6 (80163107474706) false).map Grid.toRows)
private def box36647_3_gram300_left : Option (Grid 11) := box36647_3_gram300_leftRows.map Grid.ofRows
private theorem box36647_3_gram300_left_eq : splitChild? row36647Orientation.signs box36647_3_gram294_right 0 0 5 6 (80163107474706) false = box36647_3_gram300_left := by decide +kernel

private def box36647_3_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram294_right 0 0 5 6 (80163107474706) true).map Grid.toRows)
private def box36647_3_gram300_right : Option (Grid 11) := box36647_3_gram300_rightRows.map Grid.ofRows
private theorem box36647_3_gram300_right_eq : splitChild? row36647Orientation.signs box36647_3_gram294_right 0 0 5 6 (80163107474706) true = box36647_3_gram300_right := by decide +kernel

private def box36647_3_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram300_left.bind (run row36647Orientation.signs 8 0x42a6a4526152425142a62154a452425142a621a6618481a9a964a465a265))).map Grid.toRows)
private def box36647_3_gram301_run0 : Option (Grid 11) := box36647_3_gram301_run0Rows.map Grid.ofRows
private theorem box36647_3_gram301_run0_eq : (box36647_3_gram300_left.bind (run row36647Orientation.signs 8 0x42a6a4526152425142a62154a452425142a621a6618481a9a964a465a265)) = box36647_3_gram301_run0 := by decide +kernel

private def box36647_3_gram301_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram301_run0.bind (run row36647Orientation.signs 7 0x42a6a4526152425142a62154a452))).map Grid.toRows)
private def box36647_3_gram301_run8 : Option (Grid 11) := box36647_3_gram301_run8Rows.map Grid.ofRows
private theorem box36647_3_gram301_run8_eq : (box36647_3_gram301_run0.bind (run row36647Orientation.signs 7 0x42a6a4526152425142a62154a452)) = box36647_3_gram301_run8 := by decide +kernel

private theorem box36647_3_gram301_run : box36647_3_gram300_left.bind (run row36647Orientation.signs 15 0x42a6a4526152425142a62154a452425142a621a6618481a9a964a465a265) = box36647_3_gram301_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x42a6a4526152425142a62154a452425142a621a6618481a9a964a465a265 box36647_3_gram301_run0_eq (box36647_3_gram301_run8_eq)

private def box36647_3_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram301_run8 0 0 4 5 (105890682301289) false).map Grid.toRows)
private def box36647_3_gram301_left : Option (Grid 11) := box36647_3_gram301_leftRows.map Grid.ofRows
private theorem box36647_3_gram301_left_eq : splitChild? row36647Orientation.signs box36647_3_gram301_run8 0 0 4 5 (105890682301289) false = box36647_3_gram301_left := by decide +kernel

private def box36647_3_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram301_run8 0 0 4 5 (105890682301289) true).map Grid.toRows)
private def box36647_3_gram301_right : Option (Grid 11) := box36647_3_gram301_rightRows.map Grid.ofRows
private theorem box36647_3_gram301_right_eq : splitChild? row36647Orientation.signs box36647_3_gram301_run8 0 0 4 5 (105890682301289) true = box36647_3_gram301_right := by decide +kernel

private def box36647_3_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram301_left.bind (run row36647Orientation.signs 6 0x615454626452615265424251))).map Grid.toRows)
private def box36647_3_gram302_run0 : Option (Grid 11) := box36647_3_gram302_run0Rows.map Grid.ofRows
private theorem box36647_3_gram302_run0_eq : (box36647_3_gram301_left.bind (run row36647Orientation.signs 6 0x615454626452615265424251)) = box36647_3_gram302_run0 := by decide +kernel

private theorem box36647_3_gram302_run : box36647_3_gram301_left.bind (run row36647Orientation.signs 6 0x615454626452615265424251) = box36647_3_gram302_run0 :=
  box36647_3_gram302_run0_eq

def box36647_3_gram302 : Tree 11 := .close 6 0x615454626452615265424251
private theorem box36647_3_gram302_checked : box36647_3_gram302.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram301_left = true :=
  Tree.checkToFrom_close_eq box36647_3_gram302_run (by decide +kernel)

private def box36647_3_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram301_right.bind (run row36647Orientation.signs 8 0x32103297319792a6729676a5a2659264916491547154a7927492654293a1a791a9619561645192a642a6a465a16592a491a471546154a462a452645242513120))).map Grid.toRows)
private def box36647_3_gram303_run0 : Option (Grid 11) := box36647_3_gram303_run0Rows.map Grid.ofRows
private theorem box36647_3_gram303_run0_eq : (box36647_3_gram301_right.bind (run row36647Orientation.signs 8 0x32103297319792a6729676a5a2659264916491547154a7927492654293a1a791a9619561645192a642a6a465a16592a491a471546154a462a452645242513120)) = box36647_3_gram303_run0 := by decide +kernel

private def box36647_3_gram303_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram303_run0.bind (run row36647Orientation.signs 8 0x32103297319792a6729676a5a2659264916491547154a7927492654293a1a791a9619561645192a642a6a465a16592a4))).map Grid.toRows)
private def box36647_3_gram303_run8 : Option (Grid 11) := box36647_3_gram303_run8Rows.map Grid.ofRows
private theorem box36647_3_gram303_run8_eq : (box36647_3_gram303_run0.bind (run row36647Orientation.signs 8 0x32103297319792a6729676a5a2659264916491547154a7927492654293a1a791a9619561645192a642a6a465a16592a4)) = box36647_3_gram303_run8 := by decide +kernel

private def box36647_3_gram303_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram303_run8.bind (run row36647Orientation.signs 8 0x32103297319792a6729676a5a2659264916491547154a7927492654293a1a791))).map Grid.toRows)
private def box36647_3_gram303_run16 : Option (Grid 11) := box36647_3_gram303_run16Rows.map Grid.ofRows
private theorem box36647_3_gram303_run16_eq : (box36647_3_gram303_run8.bind (run row36647Orientation.signs 8 0x32103297319792a6729676a5a2659264916491547154a7927492654293a1a791)) = box36647_3_gram303_run16 := by decide +kernel

private def box36647_3_gram303_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram303_run16.bind (run row36647Orientation.signs 8 0x32103297319792a6729676a5a2659264))).map Grid.toRows)
private def box36647_3_gram303_run24 : Option (Grid 11) := box36647_3_gram303_run24Rows.map Grid.ofRows
private theorem box36647_3_gram303_run24_eq : (box36647_3_gram303_run16.bind (run row36647Orientation.signs 8 0x32103297319792a6729676a5a2659264)) = box36647_3_gram303_run24 := by decide +kernel

private theorem box36647_3_gram303_run : box36647_3_gram301_right.bind (run row36647Orientation.signs 32 0x32103297319792a6729676a5a2659264916491547154a7927492654293a1a791a9619561645192a642a6a465a16592a491a471546154a462a452645242513120) = box36647_3_gram303_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0x32103297319792a6729676a5a2659264916491547154a7927492654293a1a791a9619561645192a642a6a465a16592a491a471546154a462a452645242513120 box36647_3_gram303_run0_eq (run_from_eq row36647Orientation.signs 8 16 0x32103297319792a6729676a5a2659264916491547154a7927492654293a1a791a9619561645192a642a6a465a16592a4 box36647_3_gram303_run8_eq (run_from_eq row36647Orientation.signs 8 8 0x32103297319792a6729676a5a2659264916491547154a7927492654293a1a791 box36647_3_gram303_run16_eq (box36647_3_gram303_run24_eq)))

def box36647_3_gram303 : Tree 11 := .close 32 0x32103297319792a6729676a5a2659264916491547154a7927492654293a1a791a9619561645192a642a6a465a16592a491a471546154a462a452645242513120
private theorem box36647_3_gram303_checked : box36647_3_gram303.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram301_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram303_run (by decide +kernel)

def box36647_3_gram301 : Tree 11 := .split 15 0x42a6a4526152425142a62154a452425142a621a6618481a9a964a465a265 4 5 (105890682301289) box36647_3_gram302 box36647_3_gram303
private theorem box36647_3_gram301_checked : box36647_3_gram301.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram300_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram301_run box36647_3_gram301_left_eq box36647_3_gram301_right_eq box36647_3_gram302_checked box36647_3_gram303_checked

private def box36647_3_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram300_right.bind (run row36647Orientation.signs 8 0x21a6618481a9a964915492a642a6a465a2659564))).map Grid.toRows)
private def box36647_3_gram304_run0 : Option (Grid 11) := box36647_3_gram304_run0Rows.map Grid.ofRows
private theorem box36647_3_gram304_run0_eq : (box36647_3_gram300_right.bind (run row36647Orientation.signs 8 0x21a6618481a9a964915492a642a6a465a2659564)) = box36647_3_gram304_run0 := by decide +kernel

private def box36647_3_gram304_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram304_run0.bind (run row36647Orientation.signs 2 0x21a66184))).map Grid.toRows)
private def box36647_3_gram304_run8 : Option (Grid 11) := box36647_3_gram304_run8Rows.map Grid.ofRows
private theorem box36647_3_gram304_run8_eq : (box36647_3_gram304_run0.bind (run row36647Orientation.signs 2 0x21a66184)) = box36647_3_gram304_run8 := by decide +kernel

private theorem box36647_3_gram304_run : box36647_3_gram300_right.bind (run row36647Orientation.signs 10 0x21a6618481a9a964915492a642a6a465a2659564) = box36647_3_gram304_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x21a6618481a9a964915492a642a6a465a2659564 box36647_3_gram304_run0_eq (box36647_3_gram304_run8_eq)

private def box36647_3_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram304_run8 0 0 4 5 (105890682301289) false).map Grid.toRows)
private def box36647_3_gram304_left : Option (Grid 11) := box36647_3_gram304_leftRows.map Grid.ofRows
private theorem box36647_3_gram304_left_eq : splitChild? row36647Orientation.signs box36647_3_gram304_run8 0 0 4 5 (105890682301289) false = box36647_3_gram304_left := by decide +kernel

private def box36647_3_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram304_run8 0 0 4 5 (105890682301289) true).map Grid.toRows)
private def box36647_3_gram304_right : Option (Grid 11) := box36647_3_gram304_rightRows.map Grid.ofRows
private theorem box36647_3_gram304_right_eq : splitChild? row36647Orientation.signs box36647_3_gram304_run8 0 0 4 5 (105890682301289) true = box36647_3_gram304_right := by decide +kernel

private def box36647_3_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram304_left.bind (run row36647Orientation.signs 8 0x80738742804270424051502182a642a621a672a57495a465a265a165806586a4a794a96495648254615474a2a462a452645261526052654242518541502181a9a96491542154a45242a6a4654251))).map Grid.toRows)
private def box36647_3_gram305_run0 : Option (Grid 11) := box36647_3_gram305_run0Rows.map Grid.ofRows
private theorem box36647_3_gram305_run0_eq : (box36647_3_gram304_left.bind (run row36647Orientation.signs 8 0x80738742804270424051502182a642a621a672a57495a465a265a165806586a4a794a96495648254615474a2a462a452645261526052654242518541502181a9a96491542154a45242a6a4654251)) = box36647_3_gram305_run0 := by decide +kernel

private def box36647_3_gram305_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram305_run0.bind (run row36647Orientation.signs 8 0x80738742804270424051502182a642a621a672a57495a465a265a165806586a4a794a96495648254615474a2a462a4526452615260526542425185415021))).map Grid.toRows)
private def box36647_3_gram305_run8 : Option (Grid 11) := box36647_3_gram305_run8Rows.map Grid.ofRows
private theorem box36647_3_gram305_run8_eq : (box36647_3_gram305_run0.bind (run row36647Orientation.signs 8 0x80738742804270424051502182a642a621a672a57495a465a265a165806586a4a794a96495648254615474a2a462a4526452615260526542425185415021)) = box36647_3_gram305_run8 := by decide +kernel

private def box36647_3_gram305_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram305_run8.bind (run row36647Orientation.signs 8 0x80738742804270424051502182a642a621a672a57495a465a265a165806586a4a794a96495648254615474a2a462))).map Grid.toRows)
private def box36647_3_gram305_run16 : Option (Grid 11) := box36647_3_gram305_run16Rows.map Grid.ofRows
private theorem box36647_3_gram305_run16_eq : (box36647_3_gram305_run8.bind (run row36647Orientation.signs 8 0x80738742804270424051502182a642a621a672a57495a465a265a165806586a4a794a96495648254615474a2a462)) = box36647_3_gram305_run16 := by decide +kernel

private def box36647_3_gram305_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram305_run16.bind (run row36647Orientation.signs 8 0x80738742804270424051502182a642a621a672a57495a465a265a1658065))).map Grid.toRows)
private def box36647_3_gram305_run24 : Option (Grid 11) := box36647_3_gram305_run24Rows.map Grid.ofRows
private theorem box36647_3_gram305_run24_eq : (box36647_3_gram305_run16.bind (run row36647Orientation.signs 8 0x80738742804270424051502182a642a621a672a57495a465a265a1658065)) = box36647_3_gram305_run24 := by decide +kernel

private def box36647_3_gram305_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram305_run24.bind (run row36647Orientation.signs 7 0x80738742804270424051502182a6))).map Grid.toRows)
private def box36647_3_gram305_run32 : Option (Grid 11) := box36647_3_gram305_run32Rows.map Grid.ofRows
private theorem box36647_3_gram305_run32_eq : (box36647_3_gram305_run24.bind (run row36647Orientation.signs 7 0x80738742804270424051502182a6)) = box36647_3_gram305_run32 := by decide +kernel

private theorem box36647_3_gram305_run : box36647_3_gram304_left.bind (run row36647Orientation.signs 39 0x80738742804270424051502182a642a621a672a57495a465a265a165806586a4a794a96495648254615474a2a462a452645261526052654242518541502181a9a96491542154a45242a6a4654251) = box36647_3_gram305_run32 :=
  run_from_eq row36647Orientation.signs 8 31 0x80738742804270424051502182a642a621a672a57495a465a265a165806586a4a794a96495648254615474a2a462a452645261526052654242518541502181a9a96491542154a45242a6a4654251 box36647_3_gram305_run0_eq (run_from_eq row36647Orientation.signs 8 23 0x80738742804270424051502182a642a621a672a57495a465a265a165806586a4a794a96495648254615474a2a462a4526452615260526542425185415021 box36647_3_gram305_run8_eq (run_from_eq row36647Orientation.signs 8 15 0x80738742804270424051502182a642a621a672a57495a465a265a165806586a4a794a96495648254615474a2a462 box36647_3_gram305_run16_eq (run_from_eq row36647Orientation.signs 8 7 0x80738742804270424051502182a642a621a672a57495a465a265a1658065 box36647_3_gram305_run24_eq (box36647_3_gram305_run32_eq))))

def box36647_3_gram305 : Tree 11 := .close 39 0x80738742804270424051502182a642a621a672a57495a465a265a165806586a4a794a96495648254615474a2a462a452645261526052654242518541502181a9a96491542154a45242a6a4654251
private theorem box36647_3_gram305_checked : box36647_3_gram305.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram304_left = true :=
  Tree.checkToFrom_close_eq box36647_3_gram305_run (by decide +kernel)

private def box36647_3_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram304_right.bind (run row36647Orientation.signs 8 0x54313120321043a853973297927676a572a5a765216561843184a34293a1a79186917691a391a9613120321081a97195a16561849154769243729562a46298428691a961956174513120321081a982a6429686a5a165716592a46184916486548254a4626152984242518541312081a982a6a964825491542154a452425121a6a46542656184986495648654))).map Grid.toRows)
private def box36647_3_gram306_run0 : Option (Grid 11) := box36647_3_gram306_run0Rows.map Grid.ofRows
private theorem box36647_3_gram306_run0_eq : (box36647_3_gram304_right.bind (run row36647Orientation.signs 8 0x54313120321043a853973297927676a572a5a765216561843184a34293a1a79186917691a391a9613120321081a97195a16561849154769243729562a46298428691a961956174513120321081a982a6429686a5a165716592a46184916486548254a4626152984242518541312081a982a6a964825491542154a452425121a6a46542656184986495648654)) = box36647_3_gram306_run0 := by decide +kernel

private def box36647_3_gram306_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram306_run0.bind (run row36647Orientation.signs 8 0x54313120321043a853973297927676a572a5a765216561843184a34293a1a79186917691a391a9613120321081a97195a16561849154769243729562a46298428691a961956174513120321081a982a6429686a5a165716592a46184916486548254a4626152984242518541312081a982a6a964825491542154a452))).map Grid.toRows)
private def box36647_3_gram306_run8 : Option (Grid 11) := box36647_3_gram306_run8Rows.map Grid.ofRows
private theorem box36647_3_gram306_run8_eq : (box36647_3_gram306_run0.bind (run row36647Orientation.signs 8 0x54313120321043a853973297927676a572a5a765216561843184a34293a1a79186917691a391a9613120321081a97195a16561849154769243729562a46298428691a961956174513120321081a982a6429686a5a165716592a46184916486548254a4626152984242518541312081a982a6a964825491542154a452)) = box36647_3_gram306_run8 := by decide +kernel

private def box36647_3_gram306_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram306_run8.bind (run row36647Orientation.signs 8 0x54313120321043a853973297927676a572a5a765216561843184a34293a1a79186917691a391a9613120321081a97195a16561849154769243729562a46298428691a961956174513120321081a982a6429686a5a165716592a46184916486548254a4626152984242518541))).map Grid.toRows)
private def box36647_3_gram306_run16 : Option (Grid 11) := box36647_3_gram306_run16Rows.map Grid.ofRows
private theorem box36647_3_gram306_run16_eq : (box36647_3_gram306_run8.bind (run row36647Orientation.signs 8 0x54313120321043a853973297927676a572a5a765216561843184a34293a1a79186917691a391a9613120321081a97195a16561849154769243729562a46298428691a961956174513120321081a982a6429686a5a165716592a46184916486548254a4626152984242518541)) = box36647_3_gram306_run16 := by decide +kernel

private def box36647_3_gram306_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram306_run16.bind (run row36647Orientation.signs 8 0x54313120321043a853973297927676a572a5a765216561843184a34293a1a79186917691a391a9613120321081a97195a16561849154769243729562a46298428691a961956174513120321081a982a6429686a5a165716592a46184))).map Grid.toRows)
private def box36647_3_gram306_run24 : Option (Grid 11) := box36647_3_gram306_run24Rows.map Grid.ofRows
private theorem box36647_3_gram306_run24_eq : (box36647_3_gram306_run16.bind (run row36647Orientation.signs 8 0x54313120321043a853973297927676a572a5a765216561843184a34293a1a79186917691a391a9613120321081a97195a16561849154769243729562a46298428691a961956174513120321081a982a6429686a5a165716592a46184)) = box36647_3_gram306_run24 := by decide +kernel

private def box36647_3_gram306_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram306_run24.bind (run row36647Orientation.signs 8 0x54313120321043a853973297927676a572a5a765216561843184a34293a1a79186917691a391a9613120321081a97195a16561849154769243729562a46298428691a9619561745131203210))).map Grid.toRows)
private def box36647_3_gram306_run32 : Option (Grid 11) := box36647_3_gram306_run32Rows.map Grid.ofRows
private theorem box36647_3_gram306_run32_eq : (box36647_3_gram306_run24.bind (run row36647Orientation.signs 8 0x54313120321043a853973297927676a572a5a765216561843184a34293a1a79186917691a391a9613120321081a97195a16561849154769243729562a46298428691a9619561745131203210)) = box36647_3_gram306_run32 := by decide +kernel

private def box36647_3_gram306_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram306_run32.bind (run row36647Orientation.signs 8 0x54313120321043a853973297927676a572a5a765216561843184a34293a1a79186917691a391a9613120321081a97195a16561849154769243729562))).map Grid.toRows)
private def box36647_3_gram306_run40 : Option (Grid 11) := box36647_3_gram306_run40Rows.map Grid.ofRows
private theorem box36647_3_gram306_run40_eq : (box36647_3_gram306_run32.bind (run row36647Orientation.signs 8 0x54313120321043a853973297927676a572a5a765216561843184a34293a1a79186917691a391a9613120321081a97195a16561849154769243729562)) = box36647_3_gram306_run40 := by decide +kernel

private def box36647_3_gram306_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram306_run40.bind (run row36647Orientation.signs 8 0x54313120321043a853973297927676a572a5a765216561843184a34293a1a79186917691a391a96131203210))).map Grid.toRows)
private def box36647_3_gram306_run48 : Option (Grid 11) := box36647_3_gram306_run48Rows.map Grid.ofRows
private theorem box36647_3_gram306_run48_eq : (box36647_3_gram306_run40.bind (run row36647Orientation.signs 8 0x54313120321043a853973297927676a572a5a765216561843184a34293a1a79186917691a391a96131203210)) = box36647_3_gram306_run48 := by decide +kernel

private def box36647_3_gram306_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram306_run48.bind (run row36647Orientation.signs 8 0x54313120321043a853973297927676a572a5a765216561843184a342))).map Grid.toRows)
private def box36647_3_gram306_run56 : Option (Grid 11) := box36647_3_gram306_run56Rows.map Grid.ofRows
private theorem box36647_3_gram306_run56_eq : (box36647_3_gram306_run48.bind (run row36647Orientation.signs 8 0x54313120321043a853973297927676a572a5a765216561843184a342)) = box36647_3_gram306_run56 := by decide +kernel

private def box36647_3_gram306_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram306_run56.bind (run row36647Orientation.signs 6 0x54313120321043a853973297))).map Grid.toRows)
private def box36647_3_gram306_run64 : Option (Grid 11) := box36647_3_gram306_run64Rows.map Grid.ofRows
private theorem box36647_3_gram306_run64_eq : (box36647_3_gram306_run56.bind (run row36647Orientation.signs 6 0x54313120321043a853973297)) = box36647_3_gram306_run64 := by decide +kernel

private theorem box36647_3_gram306_run : box36647_3_gram304_right.bind (run row36647Orientation.signs 70 0x54313120321043a853973297927676a572a5a765216561843184a34293a1a79186917691a391a9613120321081a97195a16561849154769243729562a46298428691a961956174513120321081a982a6429686a5a165716592a46184916486548254a4626152984242518541312081a982a6a964825491542154a452425121a6a46542656184986495648654) = box36647_3_gram306_run64 :=
  run_from_eq row36647Orientation.signs 8 62 0x54313120321043a853973297927676a572a5a765216561843184a34293a1a79186917691a391a9613120321081a97195a16561849154769243729562a46298428691a961956174513120321081a982a6429686a5a165716592a46184916486548254a4626152984242518541312081a982a6a964825491542154a452425121a6a46542656184986495648654 box36647_3_gram306_run0_eq (run_from_eq row36647Orientation.signs 8 54 0x54313120321043a853973297927676a572a5a765216561843184a34293a1a79186917691a391a9613120321081a97195a16561849154769243729562a46298428691a961956174513120321081a982a6429686a5a165716592a46184916486548254a4626152984242518541312081a982a6a964825491542154a452 box36647_3_gram306_run8_eq (run_from_eq row36647Orientation.signs 8 46 0x54313120321043a853973297927676a572a5a765216561843184a34293a1a79186917691a391a9613120321081a97195a16561849154769243729562a46298428691a961956174513120321081a982a6429686a5a165716592a46184916486548254a4626152984242518541 box36647_3_gram306_run16_eq (run_from_eq row36647Orientation.signs 8 38 0x54313120321043a853973297927676a572a5a765216561843184a34293a1a79186917691a391a9613120321081a97195a16561849154769243729562a46298428691a961956174513120321081a982a6429686a5a165716592a46184 box36647_3_gram306_run24_eq (run_from_eq row36647Orientation.signs 8 30 0x54313120321043a853973297927676a572a5a765216561843184a34293a1a79186917691a391a9613120321081a97195a16561849154769243729562a46298428691a9619561745131203210 box36647_3_gram306_run32_eq (run_from_eq row36647Orientation.signs 8 22 0x54313120321043a853973297927676a572a5a765216561843184a34293a1a79186917691a391a9613120321081a97195a16561849154769243729562 box36647_3_gram306_run40_eq (run_from_eq row36647Orientation.signs 8 14 0x54313120321043a853973297927676a572a5a765216561843184a34293a1a79186917691a391a96131203210 box36647_3_gram306_run48_eq (run_from_eq row36647Orientation.signs 8 6 0x54313120321043a853973297927676a572a5a765216561843184a342 box36647_3_gram306_run56_eq (box36647_3_gram306_run64_eq))))))))

def box36647_3_gram306 : Tree 11 := .close 70 0x54313120321043a853973297927676a572a5a765216561843184a34293a1a79186917691a391a9613120321081a97195a16561849154769243729562a46298428691a961956174513120321081a982a6429686a5a165716592a46184916486548254a4626152984242518541312081a982a6a964825491542154a452425121a6a46542656184986495648654
private theorem box36647_3_gram306_checked : box36647_3_gram306.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram304_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram306_run (by decide +kernel)

def box36647_3_gram304 : Tree 11 := .split 10 0x21a6618481a9a964915492a642a6a465a2659564 4 5 (105890682301289) box36647_3_gram305 box36647_3_gram306
private theorem box36647_3_gram304_checked : box36647_3_gram304.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram300_right = true :=
  Tree.checkToFrom_split_eq box36647_3_gram304_run box36647_3_gram304_left_eq box36647_3_gram304_right_eq box36647_3_gram305_checked box36647_3_gram306_checked

def box36647_3_gram300 : Tree 11 := .split 0 0x0 5 6 (80163107474706) box36647_3_gram301 box36647_3_gram304
private theorem box36647_3_gram300_checked : box36647_3_gram300.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram294_right = true :=
  Tree.checkToFrom_split_eq box36647_3_gram300_run box36647_3_gram300_left_eq box36647_3_gram300_right_eq box36647_3_gram301_checked box36647_3_gram304_checked

def box36647_3_gram294 : Tree 11 := .split 3 0x9864a4968694 5 6 (67299320061414) box36647_3_gram295 box36647_3_gram300
private theorem box36647_3_gram294_checked : box36647_3_gram294.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram293_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram294_run box36647_3_gram294_left_eq box36647_3_gram294_right_eq box36647_3_gram295_checked box36647_3_gram300_checked

private def box36647_3_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram293_right.bind (run row36647Orientation.signs 8 0x42512154425121a661949154615242a69564))).map Grid.toRows)
private def box36647_3_gram307_run0 : Option (Grid 11) := box36647_3_gram307_run0Rows.map Grid.ofRows
private theorem box36647_3_gram307_run0_eq : (box36647_3_gram293_right.bind (run row36647Orientation.signs 8 0x42512154425121a661949154615242a69564)) = box36647_3_gram307_run0 := by decide +kernel

private def box36647_3_gram307_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram307_run0.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_3_gram307_run8 : Option (Grid 11) := box36647_3_gram307_run8Rows.map Grid.ofRows
private theorem box36647_3_gram307_run8_eq : (box36647_3_gram307_run0.bind (run row36647Orientation.signs 1 0x4251)) = box36647_3_gram307_run8 := by decide +kernel

private theorem box36647_3_gram307_run : box36647_3_gram293_right.bind (run row36647Orientation.signs 9 0x42512154425121a661949154615242a69564) = box36647_3_gram307_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x42512154425121a661949154615242a69564 box36647_3_gram307_run0_eq (box36647_3_gram307_run8_eq)

private def box36647_3_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram307_run8 0 0 5 6 (67299320061414) false).map Grid.toRows)
private def box36647_3_gram307_left : Option (Grid 11) := box36647_3_gram307_leftRows.map Grid.ofRows
private theorem box36647_3_gram307_left_eq : splitChild? row36647Orientation.signs box36647_3_gram307_run8 0 0 5 6 (67299320061414) false = box36647_3_gram307_left := by decide +kernel

private def box36647_3_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram307_run8 0 0 5 6 (67299320061414) true).map Grid.toRows)
private def box36647_3_gram307_right : Option (Grid 11) := box36647_3_gram307_rightRows.map Grid.ofRows
private theorem box36647_3_gram307_right_eq : splitChild? row36647Orientation.signs box36647_3_gram307_run8 0 0 5 6 (67299320061414) true = box36647_3_gram307_right := by decide +kernel

private def box36647_3_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram307_left.bind (run row36647Orientation.signs 4 0x6154546261526542))).map Grid.toRows)
private def box36647_3_gram308_run0 : Option (Grid 11) := box36647_3_gram308_run0Rows.map Grid.ofRows
private theorem box36647_3_gram308_run0_eq : (box36647_3_gram307_left.bind (run row36647Orientation.signs 4 0x6154546261526542)) = box36647_3_gram308_run0 := by decide +kernel

private theorem box36647_3_gram308_run : box36647_3_gram307_left.bind (run row36647Orientation.signs 4 0x6154546261526542) = box36647_3_gram308_run0 :=
  box36647_3_gram308_run0_eq

def box36647_3_gram308 : Tree 11 := .close 4 0x6154546261526542
private theorem box36647_3_gram308_checked : box36647_3_gram308.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram307_left = true :=
  Tree.checkToFrom_close_eq box36647_3_gram308_run (by decide +kernel)

private def box36647_3_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram307_right.bind (run row36647Orientation.signs 5 0x61949164615461526542))).map Grid.toRows)
private def box36647_3_gram309_run0 : Option (Grid 11) := box36647_3_gram309_run0Rows.map Grid.ofRows
private theorem box36647_3_gram309_run0_eq : (box36647_3_gram307_right.bind (run row36647Orientation.signs 5 0x61949164615461526542)) = box36647_3_gram309_run0 := by decide +kernel

private theorem box36647_3_gram309_run : box36647_3_gram307_right.bind (run row36647Orientation.signs 5 0x61949164615461526542) = box36647_3_gram309_run0 :=
  box36647_3_gram309_run0_eq

def box36647_3_gram309 : Tree 11 := .close 5 0x61949164615461526542
private theorem box36647_3_gram309_checked : box36647_3_gram309.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram307_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram309_run (by decide +kernel)

def box36647_3_gram307 : Tree 11 := .split 9 0x42512154425121a661949154615242a69564 5 6 (67299320061414) box36647_3_gram308 box36647_3_gram309
private theorem box36647_3_gram307_checked : box36647_3_gram307.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram293_right = true :=
  Tree.checkToFrom_split_eq box36647_3_gram307_run box36647_3_gram307_left_eq box36647_3_gram307_right_eq box36647_3_gram308_checked box36647_3_gram309_checked

def box36647_3_gram293 : Tree 11 := .split 1 0x9154 4 6 (-170209619367750) box36647_3_gram294 box36647_3_gram307
private theorem box36647_3_gram293_checked : box36647_3_gram293.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram292_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram293_run box36647_3_gram293_left_eq box36647_3_gram293_right_eq box36647_3_gram294_checked box36647_3_gram307_checked

private def box36647_3_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram292_right.bind (run row36647Orientation.signs 3 0x9154a4517451))).map Grid.toRows)
private def box36647_3_gram310_run0 : Option (Grid 11) := box36647_3_gram310_run0Rows.map Grid.ofRows
private theorem box36647_3_gram310_run0_eq : (box36647_3_gram292_right.bind (run row36647Orientation.signs 3 0x9154a4517451)) = box36647_3_gram310_run0 := by decide +kernel

private theorem box36647_3_gram310_run : box36647_3_gram292_right.bind (run row36647Orientation.signs 3 0x9154a4517451) = box36647_3_gram310_run0 :=
  box36647_3_gram310_run0_eq

private def box36647_3_gram310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram310_run0 0 0 4 6 (-170209619367750) false).map Grid.toRows)
private def box36647_3_gram310_left : Option (Grid 11) := box36647_3_gram310_leftRows.map Grid.ofRows
private theorem box36647_3_gram310_left_eq : splitChild? row36647Orientation.signs box36647_3_gram310_run0 0 0 4 6 (-170209619367750) false = box36647_3_gram310_left := by decide +kernel

private def box36647_3_gram310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram310_run0 0 0 4 6 (-170209619367750) true).map Grid.toRows)
private def box36647_3_gram310_right : Option (Grid 11) := box36647_3_gram310_rightRows.map Grid.ofRows
private theorem box36647_3_gram310_right_eq : splitChild? row36647Orientation.signs box36647_3_gram310_run0 0 0 4 6 (-170209619367750) true = box36647_3_gram310_right := by decide +kernel

private def box36647_3_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram310_left.bind (run row36647Orientation.signs 8 0x81a9a9616184615281a921a66184a96181a96152a96121a6615221a6618481a9a9649864a49686947694))).map Grid.toRows)
private def box36647_3_gram311_run0 : Option (Grid 11) := box36647_3_gram311_run0Rows.map Grid.ofRows
private theorem box36647_3_gram311_run0_eq : (box36647_3_gram310_left.bind (run row36647Orientation.signs 8 0x81a9a9616184615281a921a66184a96181a96152a96121a6615221a6618481a9a9649864a49686947694)) = box36647_3_gram311_run0 := by decide +kernel

private def box36647_3_gram311_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram311_run0.bind (run row36647Orientation.signs 8 0x81a9a9616184615281a921a66184a96181a96152a96121a66152))).map Grid.toRows)
private def box36647_3_gram311_run8 : Option (Grid 11) := box36647_3_gram311_run8Rows.map Grid.ofRows
private theorem box36647_3_gram311_run8_eq : (box36647_3_gram311_run0.bind (run row36647Orientation.signs 8 0x81a9a9616184615281a921a66184a96181a96152a96121a66152)) = box36647_3_gram311_run8 := by decide +kernel

private def box36647_3_gram311_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram311_run8.bind (run row36647Orientation.signs 5 0x81a9a9616184615281a9))).map Grid.toRows)
private def box36647_3_gram311_run16 : Option (Grid 11) := box36647_3_gram311_run16Rows.map Grid.ofRows
private theorem box36647_3_gram311_run16_eq : (box36647_3_gram311_run8.bind (run row36647Orientation.signs 5 0x81a9a9616184615281a9)) = box36647_3_gram311_run16 := by decide +kernel

private theorem box36647_3_gram311_run : box36647_3_gram310_left.bind (run row36647Orientation.signs 21 0x81a9a9616184615281a921a66184a96181a96152a96121a6615221a6618481a9a9649864a49686947694) = box36647_3_gram311_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x81a9a9616184615281a921a66184a96181a96152a96121a6615221a6618481a9a9649864a49686947694 box36647_3_gram311_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x81a9a9616184615281a921a66184a96181a96152a96121a66152 box36647_3_gram311_run8_eq (box36647_3_gram311_run16_eq))

private def box36647_3_gram311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram311_run16 0 0 5 6 (67299320061414) false).map Grid.toRows)
private def box36647_3_gram311_left : Option (Grid 11) := box36647_3_gram311_leftRows.map Grid.ofRows
private theorem box36647_3_gram311_left_eq : splitChild? row36647Orientation.signs box36647_3_gram311_run16 0 0 5 6 (67299320061414) false = box36647_3_gram311_left := by decide +kernel

private def box36647_3_gram311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram311_run16 0 0 5 6 (67299320061414) true).map Grid.toRows)
private def box36647_3_gram311_right : Option (Grid 11) := box36647_3_gram311_rightRows.map Grid.ofRows
private theorem box36647_3_gram311_right_eq : splitChild? row36647Orientation.signs box36647_3_gram311_run16 0 0 5 6 (67299320061414) true = box36647_3_gram311_right := by decide +kernel

private def box36647_3_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram311_left.bind (run row36647Orientation.signs 3 0x95a6a2656152))).map Grid.toRows)
private def box36647_3_gram312_run0 : Option (Grid 11) := box36647_3_gram312_run0Rows.map Grid.ofRows
private theorem box36647_3_gram312_run0_eq : (box36647_3_gram311_left.bind (run row36647Orientation.signs 3 0x95a6a2656152)) = box36647_3_gram312_run0 := by decide +kernel

private theorem box36647_3_gram312_run : box36647_3_gram311_left.bind (run row36647Orientation.signs 3 0x95a6a2656152) = box36647_3_gram312_run0 :=
  box36647_3_gram312_run0_eq

private def box36647_3_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram312_run0 0 0 4 5 (131618257127873) false).map Grid.toRows)
private def box36647_3_gram312_left : Option (Grid 11) := box36647_3_gram312_leftRows.map Grid.ofRows
private theorem box36647_3_gram312_left_eq : splitChild? row36647Orientation.signs box36647_3_gram312_run0 0 0 4 5 (131618257127873) false = box36647_3_gram312_left := by decide +kernel

private def box36647_3_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram312_run0 0 0 4 5 (131618257127873) true).map Grid.toRows)
private def box36647_3_gram312_right : Option (Grid 11) := box36647_3_gram312_rightRows.map Grid.ofRows
private theorem box36647_3_gram312_right_eq : splitChild? row36647Orientation.signs box36647_3_gram312_run0 0 0 4 5 (131618257127873) true = box36647_3_gram312_right := by decide +kernel

private def box36647_3_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram312_left.bind (run row36647Orientation.signs 5 0x82547154615442518541))).map Grid.toRows)
private def box36647_3_gram313_run0 : Option (Grid 11) := box36647_3_gram313_run0Rows.map Grid.ofRows
private theorem box36647_3_gram313_run0_eq : (box36647_3_gram312_left.bind (run row36647Orientation.signs 5 0x82547154615442518541)) = box36647_3_gram313_run0 := by decide +kernel

private theorem box36647_3_gram313_run : box36647_3_gram312_left.bind (run row36647Orientation.signs 5 0x82547154615442518541) = box36647_3_gram313_run0 :=
  box36647_3_gram313_run0_eq

private def box36647_3_gram313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram313_run0 0 0 4 6 (-183073406781042) false).map Grid.toRows)
private def box36647_3_gram313_left : Option (Grid 11) := box36647_3_gram313_leftRows.map Grid.ofRows
private theorem box36647_3_gram313_left_eq : splitChild? row36647Orientation.signs box36647_3_gram313_run0 0 0 4 6 (-183073406781042) false = box36647_3_gram313_left := by decide +kernel

private def box36647_3_gram313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram313_run0 0 0 4 6 (-183073406781042) true).map Grid.toRows)
private def box36647_3_gram313_right : Option (Grid 11) := box36647_3_gram313_rightRows.map Grid.ofRows
private theorem box36647_3_gram313_right_eq : splitChild? row36647Orientation.signs box36647_3_gram313_run0 0 0 4 6 (-183073406781042) true = box36647_3_gram313_right := by decide +kernel

private def box36647_3_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram313_left.bind (run row36647Orientation.signs 8 0x86a9a791a9619864915442a6869495646154))).map Grid.toRows)
private def box36647_3_gram314_run0 : Option (Grid 11) := box36647_3_gram314_run0Rows.map Grid.ofRows
private theorem box36647_3_gram314_run0_eq : (box36647_3_gram313_left.bind (run row36647Orientation.signs 8 0x86a9a791a9619864915442a6869495646154)) = box36647_3_gram314_run0 := by decide +kernel

private def box36647_3_gram314_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram314_run0.bind (run row36647Orientation.signs 1 0x86a9))).map Grid.toRows)
private def box36647_3_gram314_run8 : Option (Grid 11) := box36647_3_gram314_run8Rows.map Grid.ofRows
private theorem box36647_3_gram314_run8_eq : (box36647_3_gram314_run0.bind (run row36647Orientation.signs 1 0x86a9)) = box36647_3_gram314_run8 := by decide +kernel

private theorem box36647_3_gram314_run : box36647_3_gram313_left.bind (run row36647Orientation.signs 9 0x86a9a791a9619864915442a6869495646154) = box36647_3_gram314_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x86a9a791a9619864915442a6869495646154 box36647_3_gram314_run0_eq (box36647_3_gram314_run8_eq)

private def box36647_3_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram314_run8 0 0 5 6 (54435532648122) false).map Grid.toRows)
private def box36647_3_gram314_left : Option (Grid 11) := box36647_3_gram314_leftRows.map Grid.ofRows
private theorem box36647_3_gram314_left_eq : splitChild? row36647Orientation.signs box36647_3_gram314_run8 0 0 5 6 (54435532648122) false = box36647_3_gram314_left := by decide +kernel

private def box36647_3_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram314_run8 0 0 5 6 (54435532648122) true).map Grid.toRows)
private def box36647_3_gram314_right : Option (Grid 11) := box36647_3_gram314_rightRows.map Grid.ofRows
private theorem box36647_3_gram314_right_eq : splitChild? row36647Orientation.signs box36647_3_gram314_run8 0 0 5 6 (54435532648122) true = box36647_3_gram314_right := by decide +kernel

private def box36647_3_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram314_left.bind (run row36647Orientation.signs 8 0x807387929842804270424051502182a992a67495a2654265216595646154))).map Grid.toRows)
private def box36647_3_gram315_run0 : Option (Grid 11) := box36647_3_gram315_run0Rows.map Grid.ofRows
private theorem box36647_3_gram315_run0_eq : (box36647_3_gram314_left.bind (run row36647Orientation.signs 8 0x807387929842804270424051502182a992a67495a2654265216595646154)) = box36647_3_gram315_run0 := by decide +kernel

private def box36647_3_gram315_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram315_run0.bind (run row36647Orientation.signs 7 0x8073879298428042704240515021))).map Grid.toRows)
private def box36647_3_gram315_run8 : Option (Grid 11) := box36647_3_gram315_run8Rows.map Grid.ofRows
private theorem box36647_3_gram315_run8_eq : (box36647_3_gram315_run0.bind (run row36647Orientation.signs 7 0x8073879298428042704240515021)) = box36647_3_gram315_run8 := by decide +kernel

private theorem box36647_3_gram315_run : box36647_3_gram314_left.bind (run row36647Orientation.signs 15 0x807387929842804270424051502182a992a67495a2654265216595646154) = box36647_3_gram315_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x807387929842804270424051502182a992a67495a2654265216595646154 box36647_3_gram315_run0_eq (box36647_3_gram315_run8_eq)

def box36647_3_gram315 : Tree 11 := .close 15 0x807387929842804270424051502182a992a67495a2654265216595646154
private theorem box36647_3_gram315_checked : box36647_3_gram315.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram314_left = true :=
  Tree.checkToFrom_close_eq box36647_3_gram315_run (by decide +kernel)

private def box36647_3_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram314_right.bind (run row36647Orientation.signs 8 0x8073879270626052984280427691927140518041502182a981a992a672a57195a2654265a1652165986495649164865461546152))).map Grid.toRows)
private def box36647_3_gram316_run0 : Option (Grid 11) := box36647_3_gram316_run0Rows.map Grid.ofRows
private theorem box36647_3_gram316_run0_eq : (box36647_3_gram314_right.bind (run row36647Orientation.signs 8 0x8073879270626052984280427691927140518041502182a981a992a672a57195a2654265a1652165986495649164865461546152)) = box36647_3_gram316_run0 := by decide +kernel

private def box36647_3_gram316_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram316_run0.bind (run row36647Orientation.signs 8 0x8073879270626052984280427691927140518041502182a981a992a672a57195a2654265))).map Grid.toRows)
private def box36647_3_gram316_run8 : Option (Grid 11) := box36647_3_gram316_run8Rows.map Grid.ofRows
private theorem box36647_3_gram316_run8_eq : (box36647_3_gram316_run0.bind (run row36647Orientation.signs 8 0x8073879270626052984280427691927140518041502182a981a992a672a57195a2654265)) = box36647_3_gram316_run8 := by decide +kernel

private def box36647_3_gram316_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram316_run8.bind (run row36647Orientation.signs 8 0x8073879270626052984280427691927140518041))).map Grid.toRows)
private def box36647_3_gram316_run16 : Option (Grid 11) := box36647_3_gram316_run16Rows.map Grid.ofRows
private theorem box36647_3_gram316_run16_eq : (box36647_3_gram316_run8.bind (run row36647Orientation.signs 8 0x8073879270626052984280427691927140518041)) = box36647_3_gram316_run16 := by decide +kernel

private def box36647_3_gram316_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram316_run16.bind (run row36647Orientation.signs 2 0x80738792))).map Grid.toRows)
private def box36647_3_gram316_run24 : Option (Grid 11) := box36647_3_gram316_run24Rows.map Grid.ofRows
private theorem box36647_3_gram316_run24_eq : (box36647_3_gram316_run16.bind (run row36647Orientation.signs 2 0x80738792)) = box36647_3_gram316_run24 := by decide +kernel

private theorem box36647_3_gram316_run : box36647_3_gram314_right.bind (run row36647Orientation.signs 26 0x8073879270626052984280427691927140518041502182a981a992a672a57195a2654265a1652165986495649164865461546152) = box36647_3_gram316_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x8073879270626052984280427691927140518041502182a981a992a672a57195a2654265a1652165986495649164865461546152 box36647_3_gram316_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x8073879270626052984280427691927140518041502182a981a992a672a57195a2654265 box36647_3_gram316_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x8073879270626052984280427691927140518041 box36647_3_gram316_run16_eq (box36647_3_gram316_run24_eq)))

def box36647_3_gram316 : Tree 11 := .close 26 0x8073879270626052984280427691927140518041502182a981a992a672a57195a2654265a1652165986495649164865461546152
private theorem box36647_3_gram316_checked : box36647_3_gram316.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram314_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram316_run (by decide +kernel)

def box36647_3_gram314 : Tree 11 := .split 9 0x86a9a791a9619864915442a6869495646154 5 6 (54435532648122) box36647_3_gram315 box36647_3_gram316
private theorem box36647_3_gram314_checked : box36647_3_gram314.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram313_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram314_run box36647_3_gram314_left_eq box36647_3_gram314_right_eq box36647_3_gram315_checked box36647_3_gram316_checked

private def box36647_3_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram313_right.bind (run row36647Orientation.signs 3 0x516461546541))).map Grid.toRows)
private def box36647_3_gram317_run0 : Option (Grid 11) := box36647_3_gram317_run0Rows.map Grid.ofRows
private theorem box36647_3_gram317_run0_eq : (box36647_3_gram313_right.bind (run row36647Orientation.signs 3 0x516461546541)) = box36647_3_gram317_run0 := by decide +kernel

private theorem box36647_3_gram317_run : box36647_3_gram313_right.bind (run row36647Orientation.signs 3 0x516461546541) = box36647_3_gram317_run0 :=
  box36647_3_gram317_run0_eq

def box36647_3_gram317 : Tree 11 := .close 3 0x516461546541
private theorem box36647_3_gram317_checked : box36647_3_gram317.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram313_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram317_run (by decide +kernel)

def box36647_3_gram313 : Tree 11 := .split 5 0x82547154615442518541 4 6 (-183073406781042) box36647_3_gram314 box36647_3_gram317
private theorem box36647_3_gram313_checked : box36647_3_gram313.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram312_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram313_run box36647_3_gram313_left_eq box36647_3_gram313_right_eq box36647_3_gram314_checked box36647_3_gram317_checked

private def box36647_3_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram312_right.bind (run row36647Orientation.signs 8 0x40a8a08480738742a0427042749292a674967691a961405171655042769182a642a6769461848654825491547154a052a451745142515041))).map Grid.toRows)
private def box36647_3_gram318_run0 : Option (Grid 11) := box36647_3_gram318_run0Rows.map Grid.ofRows
private theorem box36647_3_gram318_run0_eq : (box36647_3_gram312_right.bind (run row36647Orientation.signs 8 0x40a8a08480738742a0427042749292a674967691a961405171655042769182a642a6769461848654825491547154a052a451745142515041)) = box36647_3_gram318_run0 := by decide +kernel

private def box36647_3_gram318_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram318_run0.bind (run row36647Orientation.signs 8 0x40a8a08480738742a0427042749292a674967691a961405171655042769182a642a6769461848654))).map Grid.toRows)
private def box36647_3_gram318_run8 : Option (Grid 11) := box36647_3_gram318_run8Rows.map Grid.ofRows
private theorem box36647_3_gram318_run8_eq : (box36647_3_gram318_run0.bind (run row36647Orientation.signs 8 0x40a8a08480738742a0427042749292a674967691a961405171655042769182a642a6769461848654)) = box36647_3_gram318_run8 := by decide +kernel

private def box36647_3_gram318_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram318_run8.bind (run row36647Orientation.signs 8 0x40a8a08480738742a0427042749292a674967691a9614051))).map Grid.toRows)
private def box36647_3_gram318_run16 : Option (Grid 11) := box36647_3_gram318_run16Rows.map Grid.ofRows
private theorem box36647_3_gram318_run16_eq : (box36647_3_gram318_run8.bind (run row36647Orientation.signs 8 0x40a8a08480738742a0427042749292a674967691a9614051)) = box36647_3_gram318_run16 := by decide +kernel

private def box36647_3_gram318_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram318_run16.bind (run row36647Orientation.signs 4 0x40a8a08480738742))).map Grid.toRows)
private def box36647_3_gram318_run24 : Option (Grid 11) := box36647_3_gram318_run24Rows.map Grid.ofRows
private theorem box36647_3_gram318_run24_eq : (box36647_3_gram318_run16.bind (run row36647Orientation.signs 4 0x40a8a08480738742)) = box36647_3_gram318_run24 := by decide +kernel

private theorem box36647_3_gram318_run : box36647_3_gram312_right.bind (run row36647Orientation.signs 28 0x40a8a08480738742a0427042749292a674967691a961405171655042769182a642a6769461848654825491547154a052a451745142515041) = box36647_3_gram318_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0x40a8a08480738742a0427042749292a674967691a961405171655042769182a642a6769461848654825491547154a052a451745142515041 box36647_3_gram318_run0_eq (run_from_eq row36647Orientation.signs 8 12 0x40a8a08480738742a0427042749292a674967691a961405171655042769182a642a6769461848654 box36647_3_gram318_run8_eq (run_from_eq row36647Orientation.signs 8 4 0x40a8a08480738742a0427042749292a674967691a9614051 box36647_3_gram318_run16_eq (box36647_3_gram318_run24_eq)))

def box36647_3_gram318 : Tree 11 := .close 28 0x40a8a08480738742a0427042749292a674967691a961405171655042769182a642a6769461848654825491547154a052a451745142515041
private theorem box36647_3_gram318_checked : box36647_3_gram318.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram312_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram318_run (by decide +kernel)

def box36647_3_gram312 : Tree 11 := .split 3 0x95a6a2656152 4 5 (131618257127873) box36647_3_gram313 box36647_3_gram318
private theorem box36647_3_gram312_checked : box36647_3_gram312.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram311_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram312_run box36647_3_gram312_left_eq box36647_3_gram312_right_eq box36647_3_gram313_checked box36647_3_gram318_checked

private def box36647_3_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram311_right.bind (run row36647Orientation.signs 8 0x95a62165618491648691a9616184986491648691618498648691618498649164915486919561915495619154956195a6915495619154a961956195a6915495619154a961956195a69154a961956142a6a2656184986486546152))).map Grid.toRows)
private def box36647_3_gram319_run0 : Option (Grid 11) := box36647_3_gram319_run0Rows.map Grid.ofRows
private theorem box36647_3_gram319_run0_eq : (box36647_3_gram311_right.bind (run row36647Orientation.signs 8 0x95a62165618491648691a9616184986491648691618498648691618498649164915486919561915495619154956195a6915495619154a961956195a6915495619154a961956195a69154a961956142a6a2656184986486546152)) = box36647_3_gram319_run0 := by decide +kernel

private def box36647_3_gram319_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram319_run0.bind (run row36647Orientation.signs 8 0x95a62165618491648691a9616184986491648691618498648691618498649164915486919561915495619154956195a6915495619154a961956195a6915495619154a961956195a69154))).map Grid.toRows)
private def box36647_3_gram319_run8 : Option (Grid 11) := box36647_3_gram319_run8Rows.map Grid.ofRows
private theorem box36647_3_gram319_run8_eq : (box36647_3_gram319_run0.bind (run row36647Orientation.signs 8 0x95a62165618491648691a9616184986491648691618498648691618498649164915486919561915495619154956195a6915495619154a961956195a6915495619154a961956195a69154)) = box36647_3_gram319_run8 := by decide +kernel

private def box36647_3_gram319_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram319_run8.bind (run row36647Orientation.signs 8 0x95a62165618491648691a9616184986491648691618498648691618498649164915486919561915495619154956195a6915495619154a9619561))).map Grid.toRows)
private def box36647_3_gram319_run16 : Option (Grid 11) := box36647_3_gram319_run16Rows.map Grid.ofRows
private theorem box36647_3_gram319_run16_eq : (box36647_3_gram319_run8.bind (run row36647Orientation.signs 8 0x95a62165618491648691a9616184986491648691618498648691618498649164915486919561915495619154956195a6915495619154a9619561)) = box36647_3_gram319_run16 := by decide +kernel

private def box36647_3_gram319_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram319_run16.bind (run row36647Orientation.signs 8 0x95a62165618491648691a961618498649164869161849864869161849864916491548691956191549561))).map Grid.toRows)
private def box36647_3_gram319_run24 : Option (Grid 11) := box36647_3_gram319_run24Rows.map Grid.ofRows
private theorem box36647_3_gram319_run24_eq : (box36647_3_gram319_run16.bind (run row36647Orientation.signs 8 0x95a62165618491648691a961618498649164869161849864869161849864916491548691956191549561)) = box36647_3_gram319_run24 := by decide +kernel

private def box36647_3_gram319_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram319_run24.bind (run row36647Orientation.signs 8 0x95a62165618491648691a9616184986491648691618498648691))).map Grid.toRows)
private def box36647_3_gram319_run32 : Option (Grid 11) := box36647_3_gram319_run32Rows.map Grid.ofRows
private theorem box36647_3_gram319_run32_eq : (box36647_3_gram319_run24.bind (run row36647Orientation.signs 8 0x95a62165618491648691a9616184986491648691618498648691)) = box36647_3_gram319_run32 := by decide +kernel

private def box36647_3_gram319_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram319_run32.bind (run row36647Orientation.signs 5 0x95a62165618491648691))).map Grid.toRows)
private def box36647_3_gram319_run40 : Option (Grid 11) := box36647_3_gram319_run40Rows.map Grid.ofRows
private theorem box36647_3_gram319_run40_eq : (box36647_3_gram319_run32.bind (run row36647Orientation.signs 5 0x95a62165618491648691)) = box36647_3_gram319_run40 := by decide +kernel

private theorem box36647_3_gram319_run : box36647_3_gram311_right.bind (run row36647Orientation.signs 45 0x95a62165618491648691a9616184986491648691618498648691618498649164915486919561915495619154956195a6915495619154a961956195a6915495619154a961956195a69154a961956142a6a2656184986486546152) = box36647_3_gram319_run40 :=
  run_from_eq row36647Orientation.signs 8 37 0x95a62165618491648691a9616184986491648691618498648691618498649164915486919561915495619154956195a6915495619154a961956195a6915495619154a961956195a69154a961956142a6a2656184986486546152 box36647_3_gram319_run0_eq (run_from_eq row36647Orientation.signs 8 29 0x95a62165618491648691a9616184986491648691618498648691618498649164915486919561915495619154956195a6915495619154a961956195a6915495619154a961956195a69154 box36647_3_gram319_run8_eq (run_from_eq row36647Orientation.signs 8 21 0x95a62165618491648691a9616184986491648691618498648691618498649164915486919561915495619154956195a6915495619154a9619561 box36647_3_gram319_run16_eq (run_from_eq row36647Orientation.signs 8 13 0x95a62165618491648691a961618498649164869161849864869161849864916491548691956191549561 box36647_3_gram319_run24_eq (run_from_eq row36647Orientation.signs 8 5 0x95a62165618491648691a9616184986491648691618498648691 box36647_3_gram319_run32_eq (box36647_3_gram319_run40_eq)))))

private def box36647_3_gram319_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram319_run40 0 0 4 5 (131618257127873) false).map Grid.toRows)
private def box36647_3_gram319_left : Option (Grid 11) := box36647_3_gram319_leftRows.map Grid.ofRows
private theorem box36647_3_gram319_left_eq : splitChild? row36647Orientation.signs box36647_3_gram319_run40 0 0 4 5 (131618257127873) false = box36647_3_gram319_left := by decide +kernel

private def box36647_3_gram319_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram319_run40 0 0 4 5 (131618257127873) true).map Grid.toRows)
private def box36647_3_gram319_right : Option (Grid 11) := box36647_3_gram319_rightRows.map Grid.ofRows
private theorem box36647_3_gram319_right_eq : splitChild? row36647Orientation.signs box36647_3_gram319_run40 0 0 4 5 (131618257127873) true = box36647_3_gram319_right := by decide +kernel

private def box36647_3_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram319_left.bind (run row36647Orientation.signs 8 0xa785a7657694857487547492748287328541324081a943a882a67496927686a572a5a765915486917691a391a9619561854181a9986491547154937274528691a9619561312032107496927672a5216561849154a79186917691a9619561405161849864865482549154715450429561425185413120))).map Grid.toRows)
private def box36647_3_gram320_run0 : Option (Grid 11) := box36647_3_gram320_run0Rows.map Grid.ofRows
private theorem box36647_3_gram320_run0_eq : (box36647_3_gram319_left.bind (run row36647Orientation.signs 8 0xa785a7657694857487547492748287328541324081a943a882a67496927686a572a5a765915486917691a391a9619561854181a9986491547154937274528691a9619561312032107496927672a5216561849154a79186917691a9619561405161849864865482549154715450429561425185413120)) = box36647_3_gram320_run0 := by decide +kernel

private def box36647_3_gram320_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram320_run0.bind (run row36647Orientation.signs 8 0xa785a7657694857487547492748287328541324081a943a882a67496927686a572a5a765915486917691a391a9619561854181a9986491547154937274528691a9619561312032107496927672a5216561849154a79186917691a96195614051618498648654))).map Grid.toRows)
private def box36647_3_gram320_run8 : Option (Grid 11) := box36647_3_gram320_run8Rows.map Grid.ofRows
private theorem box36647_3_gram320_run8_eq : (box36647_3_gram320_run0.bind (run row36647Orientation.signs 8 0xa785a7657694857487547492748287328541324081a943a882a67496927686a572a5a765915486917691a391a9619561854181a9986491547154937274528691a9619561312032107496927672a5216561849154a79186917691a96195614051618498648654)) = box36647_3_gram320_run8 := by decide +kernel

private def box36647_3_gram320_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram320_run8.bind (run row36647Orientation.signs 8 0xa785a7657694857487547492748287328541324081a943a882a67496927686a572a5a765915486917691a391a9619561854181a9986491547154937274528691a9619561312032107496927672a5216561849154a791))).map Grid.toRows)
private def box36647_3_gram320_run16 : Option (Grid 11) := box36647_3_gram320_run16Rows.map Grid.ofRows
private theorem box36647_3_gram320_run16_eq : (box36647_3_gram320_run8.bind (run row36647Orientation.signs 8 0xa785a7657694857487547492748287328541324081a943a882a67496927686a572a5a765915486917691a391a9619561854181a9986491547154937274528691a9619561312032107496927672a5216561849154a791)) = box36647_3_gram320_run16 := by decide +kernel

private def box36647_3_gram320_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram320_run16.bind (run row36647Orientation.signs 8 0xa785a7657694857487547492748287328541324081a943a882a67496927686a572a5a765915486917691a391a9619561854181a9986491547154937274528691a96195613120))).map Grid.toRows)
private def box36647_3_gram320_run24 : Option (Grid 11) := box36647_3_gram320_run24Rows.map Grid.ofRows
private theorem box36647_3_gram320_run24_eq : (box36647_3_gram320_run16.bind (run row36647Orientation.signs 8 0xa785a7657694857487547492748287328541324081a943a882a67496927686a572a5a765915486917691a391a9619561854181a9986491547154937274528691a96195613120)) = box36647_3_gram320_run24 := by decide +kernel

private def box36647_3_gram320_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram320_run24.bind (run row36647Orientation.signs 8 0xa785a7657694857487547492748287328541324081a943a882a67496927686a572a5a765915486917691a391a9619561854181a99864))).map Grid.toRows)
private def box36647_3_gram320_run32 : Option (Grid 11) := box36647_3_gram320_run32Rows.map Grid.ofRows
private theorem box36647_3_gram320_run32_eq : (box36647_3_gram320_run24.bind (run row36647Orientation.signs 8 0xa785a7657694857487547492748287328541324081a943a882a67496927686a572a5a765915486917691a391a9619561854181a99864)) = box36647_3_gram320_run32 := by decide +kernel

private def box36647_3_gram320_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram320_run32.bind (run row36647Orientation.signs 8 0xa785a7657694857487547492748287328541324081a943a882a67496927686a572a5a7659154))).map Grid.toRows)
private def box36647_3_gram320_run40 : Option (Grid 11) := box36647_3_gram320_run40Rows.map Grid.ofRows
private theorem box36647_3_gram320_run40_eq : (box36647_3_gram320_run32.bind (run row36647Orientation.signs 8 0xa785a7657694857487547492748287328541324081a943a882a67496927686a572a5a7659154)) = box36647_3_gram320_run40 := by decide +kernel

private def box36647_3_gram320_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram320_run40.bind (run row36647Orientation.signs 8 0xa785a7657694857487547492748287328541324081a9))).map Grid.toRows)
private def box36647_3_gram320_run48 : Option (Grid 11) := box36647_3_gram320_run48Rows.map Grid.ofRows
private theorem box36647_3_gram320_run48_eq : (box36647_3_gram320_run40.bind (run row36647Orientation.signs 8 0xa785a7657694857487547492748287328541324081a9)) = box36647_3_gram320_run48 := by decide +kernel

private def box36647_3_gram320_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram320_run48.bind (run row36647Orientation.signs 3 0xa785a7657694))).map Grid.toRows)
private def box36647_3_gram320_run56 : Option (Grid 11) := box36647_3_gram320_run56Rows.map Grid.ofRows
private theorem box36647_3_gram320_run56_eq : (box36647_3_gram320_run48.bind (run row36647Orientation.signs 3 0xa785a7657694)) = box36647_3_gram320_run56 := by decide +kernel

private theorem box36647_3_gram320_run : box36647_3_gram319_left.bind (run row36647Orientation.signs 59 0xa785a7657694857487547492748287328541324081a943a882a67496927686a572a5a765915486917691a391a9619561854181a9986491547154937274528691a9619561312032107496927672a5216561849154a79186917691a9619561405161849864865482549154715450429561425185413120) = box36647_3_gram320_run56 :=
  run_from_eq row36647Orientation.signs 8 51 0xa785a7657694857487547492748287328541324081a943a882a67496927686a572a5a765915486917691a391a9619561854181a9986491547154937274528691a9619561312032107496927672a5216561849154a79186917691a9619561405161849864865482549154715450429561425185413120 box36647_3_gram320_run0_eq (run_from_eq row36647Orientation.signs 8 43 0xa785a7657694857487547492748287328541324081a943a882a67496927686a572a5a765915486917691a391a9619561854181a9986491547154937274528691a9619561312032107496927672a5216561849154a79186917691a96195614051618498648654 box36647_3_gram320_run8_eq (run_from_eq row36647Orientation.signs 8 35 0xa785a7657694857487547492748287328541324081a943a882a67496927686a572a5a765915486917691a391a9619561854181a9986491547154937274528691a9619561312032107496927672a5216561849154a791 box36647_3_gram320_run16_eq (run_from_eq row36647Orientation.signs 8 27 0xa785a7657694857487547492748287328541324081a943a882a67496927686a572a5a765915486917691a391a9619561854181a9986491547154937274528691a96195613120 box36647_3_gram320_run24_eq (run_from_eq row36647Orientation.signs 8 19 0xa785a7657694857487547492748287328541324081a943a882a67496927686a572a5a765915486917691a391a9619561854181a99864 box36647_3_gram320_run32_eq (run_from_eq row36647Orientation.signs 8 11 0xa785a7657694857487547492748287328541324081a943a882a67496927686a572a5a7659154 box36647_3_gram320_run40_eq (run_from_eq row36647Orientation.signs 8 3 0xa785a7657694857487547492748287328541324081a9 box36647_3_gram320_run48_eq (box36647_3_gram320_run56_eq)))))))

def box36647_3_gram320 : Tree 11 := .close 59 0xa785a7657694857487547492748287328541324081a943a882a67496927686a572a5a765915486917691a391a9619561854181a9986491547154937274528691a9619561312032107496927672a5216561849154a79186917691a9619561405161849864865482549154715450429561425185413120
private theorem box36647_3_gram320_checked : box36647_3_gram320.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram319_left = true :=
  Tree.checkToFrom_close_eq box36647_3_gram320_run (by decide +kernel)

private def box36647_3_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram319_right.bind (run row36647Orientation.signs 8 0x927676a572a5a78576948594928498749574857482748273749274829872874287323210319774964296927692a47154745293a17691a961749672a5a475a76582549154a7917691956142513120321095a682a6216561849864865491547154a961956174513120))).map Grid.toRows)
private def box36647_3_gram321_run0 : Option (Grid 11) := box36647_3_gram321_run0Rows.map Grid.ofRows
private theorem box36647_3_gram321_run0_eq : (box36647_3_gram319_right.bind (run row36647Orientation.signs 8 0x927676a572a5a78576948594928498749574857482748273749274829872874287323210319774964296927692a47154745293a17691a961749672a5a475a76582549154a7917691956142513120321095a682a6216561849864865491547154a961956174513120)) = box36647_3_gram321_run0 := by decide +kernel

private def box36647_3_gram321_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram321_run0.bind (run row36647Orientation.signs 8 0x927676a572a5a78576948594928498749574857482748273749274829872874287323210319774964296927692a47154745293a17691a961749672a5a475a76582549154a7917691956142513120321095a682a621656184))).map Grid.toRows)
private def box36647_3_gram321_run8 : Option (Grid 11) := box36647_3_gram321_run8Rows.map Grid.ofRows
private theorem box36647_3_gram321_run8_eq : (box36647_3_gram321_run0.bind (run row36647Orientation.signs 8 0x927676a572a5a78576948594928498749574857482748273749274829872874287323210319774964296927692a47154745293a17691a961749672a5a475a76582549154a7917691956142513120321095a682a621656184)) = box36647_3_gram321_run8 := by decide +kernel

private def box36647_3_gram321_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram321_run8.bind (run row36647Orientation.signs 8 0x927676a572a5a78576948594928498749574857482748273749274829872874287323210319774964296927692a47154745293a17691a961749672a5a475a76582549154a7917691))).map Grid.toRows)
private def box36647_3_gram321_run16 : Option (Grid 11) := box36647_3_gram321_run16Rows.map Grid.ofRows
private theorem box36647_3_gram321_run16_eq : (box36647_3_gram321_run8.bind (run row36647Orientation.signs 8 0x927676a572a5a78576948594928498749574857482748273749274829872874287323210319774964296927692a47154745293a17691a961749672a5a475a76582549154a7917691)) = box36647_3_gram321_run16 := by decide +kernel

private def box36647_3_gram321_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram321_run16.bind (run row36647Orientation.signs 8 0x927676a572a5a78576948594928498749574857482748273749274829872874287323210319774964296927692a47154745293a17691a961))).map Grid.toRows)
private def box36647_3_gram321_run24 : Option (Grid 11) := box36647_3_gram321_run24Rows.map Grid.ofRows
private theorem box36647_3_gram321_run24_eq : (box36647_3_gram321_run16.bind (run row36647Orientation.signs 8 0x927676a572a5a78576948594928498749574857482748273749274829872874287323210319774964296927692a47154745293a17691a961)) = box36647_3_gram321_run24 := by decide +kernel

private def box36647_3_gram321_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram321_run24.bind (run row36647Orientation.signs 8 0x927676a572a5a7857694859492849874957485748274827374927482987287428732321031977496))).map Grid.toRows)
private def box36647_3_gram321_run32 : Option (Grid 11) := box36647_3_gram321_run32Rows.map Grid.ofRows
private theorem box36647_3_gram321_run32_eq : (box36647_3_gram321_run24.bind (run row36647Orientation.signs 8 0x927676a572a5a7857694859492849874957485748274827374927482987287428732321031977496)) = box36647_3_gram321_run32 := by decide +kernel

private def box36647_3_gram321_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram321_run32.bind (run row36647Orientation.signs 8 0x927676a572a5a78576948594928498749574857482748273))).map Grid.toRows)
private def box36647_3_gram321_run40 : Option (Grid 11) := box36647_3_gram321_run40Rows.map Grid.ofRows
private theorem box36647_3_gram321_run40_eq : (box36647_3_gram321_run32.bind (run row36647Orientation.signs 8 0x927676a572a5a78576948594928498749574857482748273)) = box36647_3_gram321_run40 := by decide +kernel

private def box36647_3_gram321_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram321_run40.bind (run row36647Orientation.signs 4 0x927676a572a5a785))).map Grid.toRows)
private def box36647_3_gram321_run48 : Option (Grid 11) := box36647_3_gram321_run48Rows.map Grid.ofRows
private theorem box36647_3_gram321_run48_eq : (box36647_3_gram321_run40.bind (run row36647Orientation.signs 4 0x927676a572a5a785)) = box36647_3_gram321_run48 := by decide +kernel

private theorem box36647_3_gram321_run : box36647_3_gram319_right.bind (run row36647Orientation.signs 52 0x927676a572a5a78576948594928498749574857482748273749274829872874287323210319774964296927692a47154745293a17691a961749672a5a475a76582549154a7917691956142513120321095a682a6216561849864865491547154a961956174513120) = box36647_3_gram321_run48 :=
  run_from_eq row36647Orientation.signs 8 44 0x927676a572a5a78576948594928498749574857482748273749274829872874287323210319774964296927692a47154745293a17691a961749672a5a475a76582549154a7917691956142513120321095a682a6216561849864865491547154a961956174513120 box36647_3_gram321_run0_eq (run_from_eq row36647Orientation.signs 8 36 0x927676a572a5a78576948594928498749574857482748273749274829872874287323210319774964296927692a47154745293a17691a961749672a5a475a76582549154a7917691956142513120321095a682a621656184 box36647_3_gram321_run8_eq (run_from_eq row36647Orientation.signs 8 28 0x927676a572a5a78576948594928498749574857482748273749274829872874287323210319774964296927692a47154745293a17691a961749672a5a475a76582549154a7917691 box36647_3_gram321_run16_eq (run_from_eq row36647Orientation.signs 8 20 0x927676a572a5a78576948594928498749574857482748273749274829872874287323210319774964296927692a47154745293a17691a961 box36647_3_gram321_run24_eq (run_from_eq row36647Orientation.signs 8 12 0x927676a572a5a7857694859492849874957485748274827374927482987287428732321031977496 box36647_3_gram321_run32_eq (run_from_eq row36647Orientation.signs 8 4 0x927676a572a5a78576948594928498749574857482748273 box36647_3_gram321_run40_eq (box36647_3_gram321_run48_eq))))))

def box36647_3_gram321 : Tree 11 := .close 52 0x927676a572a5a78576948594928498749574857482748273749274829872874287323210319774964296927692a47154745293a17691a961749672a5a475a76582549154a7917691956142513120321095a682a6216561849864865491547154a961956174513120
private theorem box36647_3_gram321_checked : box36647_3_gram321.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram319_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram321_run (by decide +kernel)

def box36647_3_gram319 : Tree 11 := .split 45 0x95a62165618491648691a9616184986491648691618498648691618498649164915486919561915495619154956195a6915495619154a961956195a6915495619154a961956195a69154a961956142a6a2656184986486546152 4 5 (131618257127873) box36647_3_gram320 box36647_3_gram321
private theorem box36647_3_gram319_checked : box36647_3_gram319.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram311_right = true :=
  Tree.checkToFrom_split_eq box36647_3_gram319_run box36647_3_gram319_left_eq box36647_3_gram319_right_eq box36647_3_gram320_checked box36647_3_gram321_checked

def box36647_3_gram311 : Tree 11 := .split 21 0x81a9a9616184615281a921a66184a96181a96152a96121a6615221a6618481a9a9649864a49686947694 5 6 (67299320061414) box36647_3_gram312 box36647_3_gram319
private theorem box36647_3_gram311_checked : box36647_3_gram311.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram310_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram311_run box36647_3_gram311_left_eq box36647_3_gram311_right_eq box36647_3_gram312_checked box36647_3_gram319_checked

private def box36647_3_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram310_right.bind (run row36647Orientation.signs 3 0x21a661526194))).map Grid.toRows)
private def box36647_3_gram322_run0 : Option (Grid 11) := box36647_3_gram322_run0Rows.map Grid.ofRows
private theorem box36647_3_gram322_run0_eq : (box36647_3_gram310_right.bind (run row36647Orientation.signs 3 0x21a661526194)) = box36647_3_gram322_run0 := by decide +kernel

private theorem box36647_3_gram322_run : box36647_3_gram310_right.bind (run row36647Orientation.signs 3 0x21a661526194) = box36647_3_gram322_run0 :=
  box36647_3_gram322_run0_eq

private def box36647_3_gram322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram322_run0 0 0 5 6 (67299320061414) false).map Grid.toRows)
private def box36647_3_gram322_left : Option (Grid 11) := box36647_3_gram322_leftRows.map Grid.ofRows
private theorem box36647_3_gram322_left_eq : splitChild? row36647Orientation.signs box36647_3_gram322_run0 0 0 5 6 (67299320061414) false = box36647_3_gram322_left := by decide +kernel

private def box36647_3_gram322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram322_run0 0 0 5 6 (67299320061414) true).map Grid.toRows)
private def box36647_3_gram322_right : Option (Grid 11) := box36647_3_gram322_rightRows.map Grid.ofRows
private theorem box36647_3_gram322_right_eq : splitChild? row36647Orientation.signs box36647_3_gram322_run0 0 0 5 6 (67299320061414) true = box36647_3_gram322_right := by decide +kernel

private def box36647_3_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram322_left.bind (run row36647Orientation.signs 8 0x654242512154425121a64265615242a621a6a465a2656152))).map Grid.toRows)
private def box36647_3_gram323_run0 : Option (Grid 11) := box36647_3_gram323_run0Rows.map Grid.ofRows
private theorem box36647_3_gram323_run0_eq : (box36647_3_gram322_left.bind (run row36647Orientation.signs 8 0x654242512154425121a64265615242a621a6a465a2656152)) = box36647_3_gram323_run0 := by decide +kernel

private def box36647_3_gram323_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram323_run0.bind (run row36647Orientation.signs 4 0x6542425121544251))).map Grid.toRows)
private def box36647_3_gram323_run8 : Option (Grid 11) := box36647_3_gram323_run8Rows.map Grid.ofRows
private theorem box36647_3_gram323_run8_eq : (box36647_3_gram323_run0.bind (run row36647Orientation.signs 4 0x6542425121544251)) = box36647_3_gram323_run8 := by decide +kernel

private theorem box36647_3_gram323_run : box36647_3_gram322_left.bind (run row36647Orientation.signs 12 0x654242512154425121a64265615242a621a6a465a2656152) = box36647_3_gram323_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x654242512154425121a64265615242a621a6a465a2656152 box36647_3_gram323_run0_eq (box36647_3_gram323_run8_eq)

def box36647_3_gram323 : Tree 11 := .close 12 0x654242512154425121a64265615242a621a6a465a2656152
private theorem box36647_3_gram323_checked : box36647_3_gram323.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram322_left = true :=
  Tree.checkToFrom_close_eq box36647_3_gram323_run (by decide +kernel)

private def box36647_3_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram322_right.bind (run row36647Orientation.signs 8 0x65424251429692a42154a462a961425121a661949164615292a642a621a6a2656152))).map Grid.toRows)
private def box36647_3_gram324_run0 : Option (Grid 11) := box36647_3_gram324_run0Rows.map Grid.ofRows
private theorem box36647_3_gram324_run0_eq : (box36647_3_gram322_right.bind (run row36647Orientation.signs 8 0x65424251429692a42154a462a961425121a661949164615292a642a621a6a2656152)) = box36647_3_gram324_run0 := by decide +kernel

private def box36647_3_gram324_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram324_run0.bind (run row36647Orientation.signs 8 0x65424251429692a42154a462a961425121a6))).map Grid.toRows)
private def box36647_3_gram324_run8 : Option (Grid 11) := box36647_3_gram324_run8Rows.map Grid.ofRows
private theorem box36647_3_gram324_run8_eq : (box36647_3_gram324_run0.bind (run row36647Orientation.signs 8 0x65424251429692a42154a462a961425121a6)) = box36647_3_gram324_run8 := by decide +kernel

private def box36647_3_gram324_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram324_run8.bind (run row36647Orientation.signs 1 0x6542))).map Grid.toRows)
private def box36647_3_gram324_run16 : Option (Grid 11) := box36647_3_gram324_run16Rows.map Grid.ofRows
private theorem box36647_3_gram324_run16_eq : (box36647_3_gram324_run8.bind (run row36647Orientation.signs 1 0x6542)) = box36647_3_gram324_run16 := by decide +kernel

private theorem box36647_3_gram324_run : box36647_3_gram322_right.bind (run row36647Orientation.signs 17 0x65424251429692a42154a462a961425121a661949164615292a642a621a6a2656152) = box36647_3_gram324_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x65424251429692a42154a462a961425121a661949164615292a642a621a6a2656152 box36647_3_gram324_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x65424251429692a42154a462a961425121a6 box36647_3_gram324_run8_eq (box36647_3_gram324_run16_eq))

def box36647_3_gram324 : Tree 11 := .close 17 0x65424251429692a42154a462a961425121a661949164615292a642a621a6a2656152
private theorem box36647_3_gram324_checked : box36647_3_gram324.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram322_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram324_run (by decide +kernel)

def box36647_3_gram322 : Tree 11 := .split 3 0x21a661526194 5 6 (67299320061414) box36647_3_gram323 box36647_3_gram324
private theorem box36647_3_gram322_checked : box36647_3_gram322.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram310_right = true :=
  Tree.checkToFrom_split_eq box36647_3_gram322_run box36647_3_gram322_left_eq box36647_3_gram322_right_eq box36647_3_gram323_checked box36647_3_gram324_checked

def box36647_3_gram310 : Tree 11 := .split 3 0x9154a4517451 4 6 (-170209619367750) box36647_3_gram311 box36647_3_gram322
private theorem box36647_3_gram310_checked : box36647_3_gram310.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram292_right = true :=
  Tree.checkToFrom_split_eq box36647_3_gram310_run box36647_3_gram310_left_eq box36647_3_gram310_right_eq box36647_3_gram311_checked box36647_3_gram322_checked

def box36647_3_gram292 : Tree 11 := .split 1 0xa265 4 5 (118754469714581) box36647_3_gram293 box36647_3_gram310
private theorem box36647_3_gram292_checked : box36647_3_gram292.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram286_right = true :=
  Tree.checkToFrom_split_eq box36647_3_gram292_run box36647_3_gram292_left_eq box36647_3_gram292_right_eq box36647_3_gram293_checked box36647_3_gram310_checked

def box36647_3_gram286 : Tree 11 := .split 1 0xa496 5 6 (41571745234831) box36647_3_gram287 box36647_3_gram292
private theorem box36647_3_gram286_checked : box36647_3_gram286.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram285_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram286_run box36647_3_gram286_left_eq box36647_3_gram286_right_eq box36647_3_gram287_checked box36647_3_gram292_checked

private def box36647_3_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram285_right.bind (run row36647Orientation.signs 1 0x6194))).map Grid.toRows)
private def box36647_3_gram325_run0 : Option (Grid 11) := box36647_3_gram325_run0Rows.map Grid.ofRows
private theorem box36647_3_gram325_run0_eq : (box36647_3_gram285_right.bind (run row36647Orientation.signs 1 0x6194)) = box36647_3_gram325_run0 := by decide +kernel

private theorem box36647_3_gram325_run : box36647_3_gram285_right.bind (run row36647Orientation.signs 1 0x6194) = box36647_3_gram325_run0 :=
  box36647_3_gram325_run0_eq

private def box36647_3_gram325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram325_run0 0 0 5 6 (41571745234831) false).map Grid.toRows)
private def box36647_3_gram325_left : Option (Grid 11) := box36647_3_gram325_leftRows.map Grid.ofRows
private theorem box36647_3_gram325_left_eq : splitChild? row36647Orientation.signs box36647_3_gram325_run0 0 0 5 6 (41571745234831) false = box36647_3_gram325_left := by decide +kernel

private def box36647_3_gram325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram325_run0 0 0 5 6 (41571745234831) true).map Grid.toRows)
private def box36647_3_gram325_right : Option (Grid 11) := box36647_3_gram325_rightRows.map Grid.ofRows
private theorem box36647_3_gram325_right_eq : splitChild? row36647Orientation.signs box36647_3_gram325_run0 0 0 5 6 (41571745234831) true = box36647_3_gram325_right := by decide +kernel

private def box36647_3_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram325_left.bind (run row36647Orientation.signs 4 0x61545461645161a5))).map Grid.toRows)
private def box36647_3_gram326_run0 : Option (Grid 11) := box36647_3_gram326_run0Rows.map Grid.ofRows
private theorem box36647_3_gram326_run0_eq : (box36647_3_gram325_left.bind (run row36647Orientation.signs 4 0x61545461645161a5)) = box36647_3_gram326_run0 := by decide +kernel

private theorem box36647_3_gram326_run : box36647_3_gram325_left.bind (run row36647Orientation.signs 4 0x61545461645161a5) = box36647_3_gram326_run0 :=
  box36647_3_gram326_run0_eq

def box36647_3_gram326 : Tree 11 := .close 4 0x61545461645161a5
private theorem box36647_3_gram326_checked : box36647_3_gram326.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram325_left = true :=
  Tree.checkToFrom_close_eq box36647_3_gram326_run (by decide +kernel)

private def box36647_3_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram325_right.bind (run row36647Orientation.signs 4 0x615221a6a2656152))).map Grid.toRows)
private def box36647_3_gram327_run0 : Option (Grid 11) := box36647_3_gram327_run0Rows.map Grid.ofRows
private theorem box36647_3_gram327_run0_eq : (box36647_3_gram325_right.bind (run row36647Orientation.signs 4 0x615221a6a2656152)) = box36647_3_gram327_run0 := by decide +kernel

private theorem box36647_3_gram327_run : box36647_3_gram325_right.bind (run row36647Orientation.signs 4 0x615221a6a2656152) = box36647_3_gram327_run0 :=
  box36647_3_gram327_run0_eq

private def box36647_3_gram327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram327_run0 0 0 4 5 (118754469714581) false).map Grid.toRows)
private def box36647_3_gram327_left : Option (Grid 11) := box36647_3_gram327_leftRows.map Grid.ofRows
private theorem box36647_3_gram327_left_eq : splitChild? row36647Orientation.signs box36647_3_gram327_run0 0 0 4 5 (118754469714581) false = box36647_3_gram327_left := by decide +kernel

private def box36647_3_gram327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram327_run0 0 0 4 5 (118754469714581) true).map Grid.toRows)
private def box36647_3_gram327_right : Option (Grid 11) := box36647_3_gram327_rightRows.map Grid.ofRows
private theorem box36647_3_gram327_right_eq : splitChild? row36647Orientation.signs box36647_3_gram327_run0 0 0 4 5 (118754469714581) true = box36647_3_gram327_right := by decide +kernel

private def box36647_3_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram327_left.bind (run row36647Orientation.signs 8 0x546264526542425142a621a661949154))).map Grid.toRows)
private def box36647_3_gram328_run0 : Option (Grid 11) := box36647_3_gram328_run0Rows.map Grid.ofRows
private theorem box36647_3_gram328_run0_eq : (box36647_3_gram327_left.bind (run row36647Orientation.signs 8 0x546264526542425142a621a661949154)) = box36647_3_gram328_run0 := by decide +kernel

private theorem box36647_3_gram328_run : box36647_3_gram327_left.bind (run row36647Orientation.signs 8 0x546264526542425142a621a661949154) = box36647_3_gram328_run0 :=
  box36647_3_gram328_run0_eq

def box36647_3_gram328 : Tree 11 := .close 8 0x546264526542425142a621a661949154
private theorem box36647_3_gram328_checked : box36647_3_gram328.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram327_left = true :=
  Tree.checkToFrom_close_eq box36647_3_gram328_run (by decide +kernel)

private def box36647_3_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram327_right.bind (run row36647Orientation.signs 8 0x64526542425142a621a661949154a451))).map Grid.toRows)
private def box36647_3_gram329_run0 : Option (Grid 11) := box36647_3_gram329_run0Rows.map Grid.ofRows
private theorem box36647_3_gram329_run0_eq : (box36647_3_gram327_right.bind (run row36647Orientation.signs 8 0x64526542425142a621a661949154a451)) = box36647_3_gram329_run0 := by decide +kernel

private theorem box36647_3_gram329_run : box36647_3_gram327_right.bind (run row36647Orientation.signs 8 0x64526542425142a621a661949154a451) = box36647_3_gram329_run0 :=
  box36647_3_gram329_run0_eq

def box36647_3_gram329 : Tree 11 := .close 8 0x64526542425142a621a661949154a451
private theorem box36647_3_gram329_checked : box36647_3_gram329.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram327_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram329_run (by decide +kernel)

def box36647_3_gram327 : Tree 11 := .split 4 0x615221a6a2656152 4 5 (118754469714581) box36647_3_gram328 box36647_3_gram329
private theorem box36647_3_gram327_checked : box36647_3_gram327.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram325_right = true :=
  Tree.checkToFrom_split_eq box36647_3_gram327_run box36647_3_gram327_left_eq box36647_3_gram327_right_eq box36647_3_gram328_checked box36647_3_gram329_checked

def box36647_3_gram325 : Tree 11 := .split 1 0x6194 5 6 (41571745234831) box36647_3_gram326 box36647_3_gram327
private theorem box36647_3_gram325_checked : box36647_3_gram325.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram285_right = true :=
  Tree.checkToFrom_split_eq box36647_3_gram325_run box36647_3_gram325_left_eq box36647_3_gram325_right_eq box36647_3_gram326_checked box36647_3_gram327_checked

def box36647_3_gram285 : Tree 11 := .split 1 0x9154 4 6 (-144482044541166) box36647_3_gram286 box36647_3_gram325
theorem box36647_3_gram285_checked : box36647_3_gram285.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram284_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram285_run box36647_3_gram285_left_eq box36647_3_gram285_right_eq box36647_3_gram286_checked box36647_3_gram325_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
