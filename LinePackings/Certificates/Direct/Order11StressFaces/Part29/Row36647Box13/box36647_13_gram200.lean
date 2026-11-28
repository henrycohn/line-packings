module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box13.Bounds

/-! # Gram checks for row 36647 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_13_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram176_right.bind (run row36647Orientation.signs 1 0x21a6))).map Grid.toRows)
private def box36647_13_gram200_run0 : Option (Grid 11) := box36647_13_gram200_run0Rows.map Grid.ofRows
private theorem box36647_13_gram200_run0_eq : (box36647_13_gram176_right.bind (run row36647Orientation.signs 1 0x21a6)) = box36647_13_gram200_run0 := by decide +kernel

private theorem box36647_13_gram200_run : box36647_13_gram176_right.bind (run row36647Orientation.signs 1 0x21a6) = box36647_13_gram200_run0 :=
  box36647_13_gram200_run0_eq

private def box36647_13_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram200_run0 0 0 5 6 (88835589508000) false).map Grid.toRows)
private def box36647_13_gram200_left : Option (Grid 11) := box36647_13_gram200_leftRows.map Grid.ofRows
private theorem box36647_13_gram200_left_eq : splitChild? row36647Orientation.signs box36647_13_gram200_run0 0 0 5 6 (88835589508000) false = box36647_13_gram200_left := by decide +kernel

private def box36647_13_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram200_run0 0 0 5 6 (88835589508000) true).map Grid.toRows)
private def box36647_13_gram200_right : Option (Grid 11) := box36647_13_gram200_rightRows.map Grid.ofRows
private theorem box36647_13_gram200_right_eq : splitChild? row36647Orientation.signs box36647_13_gram200_run0 0 0 5 6 (88835589508000) true = box36647_13_gram200_right := by decide +kernel

private def box36647_13_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram200_left.bind (run row36647Orientation.signs 8 0x61527165216561949154615221a6a26595646152))).map Grid.toRows)
private def box36647_13_gram201_run0 : Option (Grid 11) := box36647_13_gram201_run0Rows.map Grid.ofRows
private theorem box36647_13_gram201_run0_eq : (box36647_13_gram200_left.bind (run row36647Orientation.signs 8 0x61527165216561949154615221a6a26595646152)) = box36647_13_gram201_run0 := by decide +kernel

private def box36647_13_gram201_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram201_run0.bind (run row36647Orientation.signs 2 0x61527165))).map Grid.toRows)
private def box36647_13_gram201_run8 : Option (Grid 11) := box36647_13_gram201_run8Rows.map Grid.ofRows
private theorem box36647_13_gram201_run8_eq : (box36647_13_gram201_run0.bind (run row36647Orientation.signs 2 0x61527165)) = box36647_13_gram201_run8 := by decide +kernel

private theorem box36647_13_gram201_run : box36647_13_gram200_left.bind (run row36647Orientation.signs 10 0x61527165216561949154615221a6a26595646152) = box36647_13_gram201_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x61527165216561949154615221a6a26595646152 box36647_13_gram201_run0_eq (box36647_13_gram201_run8_eq)

private def box36647_13_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram201_run8 0 0 4 5 (64079977208826) false).map Grid.toRows)
private def box36647_13_gram201_left : Option (Grid 11) := box36647_13_gram201_leftRows.map Grid.ofRows
private theorem box36647_13_gram201_left_eq : splitChild? row36647Orientation.signs box36647_13_gram201_run8 0 0 4 5 (64079977208826) false = box36647_13_gram201_left := by decide +kernel

private def box36647_13_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram201_run8 0 0 4 5 (64079977208826) true).map Grid.toRows)
private def box36647_13_gram201_right : Option (Grid 11) := box36647_13_gram201_rightRows.map Grid.ofRows
private theorem box36647_13_gram201_right_eq : splitChild? row36647Orientation.signs box36647_13_gram201_run8 0 0 4 5 (64079977208826) true = box36647_13_gram201_right := by decide +kernel

private def box36647_13_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram201_left.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_13_gram202_run0 : Option (Grid 11) := box36647_13_gram202_run0Rows.map Grid.ofRows
private theorem box36647_13_gram202_run0_eq : (box36647_13_gram201_left.bind (run row36647Orientation.signs 1 0x4251)) = box36647_13_gram202_run0 := by decide +kernel

private theorem box36647_13_gram202_run : box36647_13_gram201_left.bind (run row36647Orientation.signs 1 0x4251) = box36647_13_gram202_run0 :=
  box36647_13_gram202_run0_eq

private def box36647_13_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram202_run0 0 0 4 6 (-187858038704700) false).map Grid.toRows)
private def box36647_13_gram202_left : Option (Grid 11) := box36647_13_gram202_leftRows.map Grid.ofRows
private theorem box36647_13_gram202_left_eq : splitChild? row36647Orientation.signs box36647_13_gram202_run0 0 0 4 6 (-187858038704700) false = box36647_13_gram202_left := by decide +kernel

private def box36647_13_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram202_run0 0 0 4 6 (-187858038704700) true).map Grid.toRows)
private def box36647_13_gram202_right : Option (Grid 11) := box36647_13_gram202_rightRows.map Grid.ofRows
private theorem box36647_13_gram202_right_eq : splitChild? row36647Orientation.signs box36647_13_gram202_run0 0 0 4 6 (-187858038704700) true = box36647_13_gram202_right := by decide +kernel

private def box36647_13_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram202_left.bind (run row36647Orientation.signs 8 0x85a681a686a4502142a67495a465a1652165869495646154))).map Grid.toRows)
private def box36647_13_gram203_run0 : Option (Grid 11) := box36647_13_gram203_run0Rows.map Grid.ofRows
private theorem box36647_13_gram203_run0_eq : (box36647_13_gram202_left.bind (run row36647Orientation.signs 8 0x85a681a686a4502142a67495a465a1652165869495646154)) = box36647_13_gram203_run0 := by decide +kernel

private def box36647_13_gram203_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram203_run0.bind (run row36647Orientation.signs 4 0x85a681a686a45021))).map Grid.toRows)
private def box36647_13_gram203_run8 : Option (Grid 11) := box36647_13_gram203_run8Rows.map Grid.ofRows
private theorem box36647_13_gram203_run8_eq : (box36647_13_gram203_run0.bind (run row36647Orientation.signs 4 0x85a681a686a45021)) = box36647_13_gram203_run8 := by decide +kernel

private theorem box36647_13_gram203_run : box36647_13_gram202_left.bind (run row36647Orientation.signs 12 0x85a681a686a4502142a67495a465a1652165869495646154) = box36647_13_gram203_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x85a681a686a4502142a67495a465a1652165869495646154 box36647_13_gram203_run0_eq (box36647_13_gram203_run8_eq)

private def box36647_13_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram203_run8 0 0 4 5 (57891074134032) false).map Grid.toRows)
private def box36647_13_gram203_left : Option (Grid 11) := box36647_13_gram203_leftRows.map Grid.ofRows
private theorem box36647_13_gram203_left_eq : splitChild? row36647Orientation.signs box36647_13_gram203_run8 0 0 4 5 (57891074134032) false = box36647_13_gram203_left := by decide +kernel

private def box36647_13_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram203_run8 0 0 4 5 (57891074134032) true).map Grid.toRows)
private def box36647_13_gram203_right : Option (Grid 11) := box36647_13_gram203_rightRows.map Grid.ofRows
private theorem box36647_13_gram203_right_eq : splitChild? row36647Orientation.signs box36647_13_gram203_run8 0 0 4 5 (57891074134032) true = box36647_13_gram203_right := by decide +kernel

private def box36647_13_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram203_left.bind (run row36647Orientation.signs 8 0x95747492745171209254725470838742804182a674954265819495647254915481544051))).map Grid.toRows)
private def box36647_13_gram204_run0 : Option (Grid 11) := box36647_13_gram204_run0Rows.map Grid.ofRows
private theorem box36647_13_gram204_run0_eq : (box36647_13_gram203_left.bind (run row36647Orientation.signs 8 0x95747492745171209254725470838742804182a674954265819495647254915481544051)) = box36647_13_gram204_run0 := by decide +kernel

private def box36647_13_gram204_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram204_run0.bind (run row36647Orientation.signs 8 0x95747492745171209254725470838742804182a6))).map Grid.toRows)
private def box36647_13_gram204_run8 : Option (Grid 11) := box36647_13_gram204_run8Rows.map Grid.ofRows
private theorem box36647_13_gram204_run8_eq : (box36647_13_gram204_run0.bind (run row36647Orientation.signs 8 0x95747492745171209254725470838742804182a6)) = box36647_13_gram204_run8 := by decide +kernel

private def box36647_13_gram204_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram204_run8.bind (run row36647Orientation.signs 2 0x95747492))).map Grid.toRows)
private def box36647_13_gram204_run16 : Option (Grid 11) := box36647_13_gram204_run16Rows.map Grid.ofRows
private theorem box36647_13_gram204_run16_eq : (box36647_13_gram204_run8.bind (run row36647Orientation.signs 2 0x95747492)) = box36647_13_gram204_run16 := by decide +kernel

private theorem box36647_13_gram204_run : box36647_13_gram203_left.bind (run row36647Orientation.signs 18 0x95747492745171209254725470838742804182a674954265819495647254915481544051) = box36647_13_gram204_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x95747492745171209254725470838742804182a674954265819495647254915481544051 box36647_13_gram204_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x95747492745171209254725470838742804182a6 box36647_13_gram204_run8_eq (box36647_13_gram204_run16_eq))

def box36647_13_gram204 : Tree 11 := .close 18 0x95747492745171209254725470838742804182a674954265819495647254915481544051
private theorem box36647_13_gram204_checked : box36647_13_gram204.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram203_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram204_run (by decide +kernel)

private def box36647_13_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram203_right.bind (run row36647Orientation.signs 8 0x807380728742745170212170712072547154708374928742745180417021712082a686a49254725471547083874240518041502182a67495a46542652165956472548154615442514051))).map Grid.toRows)
private def box36647_13_gram205_run0 : Option (Grid 11) := box36647_13_gram205_run0Rows.map Grid.ofRows
private theorem box36647_13_gram205_run0_eq : (box36647_13_gram203_right.bind (run row36647Orientation.signs 8 0x807380728742745170212170712072547154708374928742745180417021712082a686a49254725471547083874240518041502182a67495a46542652165956472548154615442514051)) = box36647_13_gram205_run0 := by decide +kernel

private def box36647_13_gram205_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram205_run0.bind (run row36647Orientation.signs 8 0x807380728742745170212170712072547154708374928742745180417021712082a686a49254725471547083874240518041502182a67495a465))).map Grid.toRows)
private def box36647_13_gram205_run8 : Option (Grid 11) := box36647_13_gram205_run8Rows.map Grid.ofRows
private theorem box36647_13_gram205_run8_eq : (box36647_13_gram205_run0.bind (run row36647Orientation.signs 8 0x807380728742745170212170712072547154708374928742745180417021712082a686a49254725471547083874240518041502182a67495a465)) = box36647_13_gram205_run8 := by decide +kernel

private def box36647_13_gram205_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram205_run8.bind (run row36647Orientation.signs 8 0x807380728742745170212170712072547154708374928742745180417021712082a686a4925472547154))).map Grid.toRows)
private def box36647_13_gram205_run16 : Option (Grid 11) := box36647_13_gram205_run16Rows.map Grid.ofRows
private theorem box36647_13_gram205_run16_eq : (box36647_13_gram205_run8.bind (run row36647Orientation.signs 8 0x807380728742745170212170712072547154708374928742745180417021712082a686a4925472547154)) = box36647_13_gram205_run16 := by decide +kernel

private def box36647_13_gram205_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram205_run16.bind (run row36647Orientation.signs 8 0x8073807287427451702121707120725471547083749287427451))).map Grid.toRows)
private def box36647_13_gram205_run24 : Option (Grid 11) := box36647_13_gram205_run24Rows.map Grid.ofRows
private theorem box36647_13_gram205_run24_eq : (box36647_13_gram205_run16.bind (run row36647Orientation.signs 8 0x8073807287427451702121707120725471547083749287427451)) = box36647_13_gram205_run24 := by decide +kernel

private def box36647_13_gram205_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram205_run24.bind (run row36647Orientation.signs 5 0x80738072874274517021))).map Grid.toRows)
private def box36647_13_gram205_run32 : Option (Grid 11) := box36647_13_gram205_run32Rows.map Grid.ofRows
private theorem box36647_13_gram205_run32_eq : (box36647_13_gram205_run24.bind (run row36647Orientation.signs 5 0x80738072874274517021)) = box36647_13_gram205_run32 := by decide +kernel

private theorem box36647_13_gram205_run : box36647_13_gram203_right.bind (run row36647Orientation.signs 37 0x807380728742745170212170712072547154708374928742745180417021712082a686a49254725471547083874240518041502182a67495a46542652165956472548154615442514051) = box36647_13_gram205_run32 :=
  run_from_eq row36647Orientation.signs 8 29 0x807380728742745170212170712072547154708374928742745180417021712082a686a49254725471547083874240518041502182a67495a46542652165956472548154615442514051 box36647_13_gram205_run0_eq (run_from_eq row36647Orientation.signs 8 21 0x807380728742745170212170712072547154708374928742745180417021712082a686a49254725471547083874240518041502182a67495a465 box36647_13_gram205_run8_eq (run_from_eq row36647Orientation.signs 8 13 0x807380728742745170212170712072547154708374928742745180417021712082a686a4925472547154 box36647_13_gram205_run16_eq (run_from_eq row36647Orientation.signs 8 5 0x8073807287427451702121707120725471547083749287427451 box36647_13_gram205_run24_eq (box36647_13_gram205_run32_eq))))

def box36647_13_gram205 : Tree 11 := .close 37 0x807380728742745170212170712072547154708374928742745180417021712082a686a49254725471547083874240518041502182a67495a46542652165956472548154615442514051
private theorem box36647_13_gram205_checked : box36647_13_gram205.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram203_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram205_run (by decide +kernel)

def box36647_13_gram203 : Tree 11 := .split 12 0x85a681a686a4502142a67495a465a1652165869495646154 4 5 (57891074134032) box36647_13_gram204 box36647_13_gram205
private theorem box36647_13_gram203_checked : box36647_13_gram203.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram202_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram203_run box36647_13_gram203_left_eq box36647_13_gram203_right_eq box36647_13_gram204_checked box36647_13_gram205_checked

private def box36647_13_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram202_right.bind (run row36647Orientation.signs 8 0xa210a0988073907287427021712098647254715470837492a052874250619041804182a681a686a4a964925472549154a4526052405150217495a4654265a165216595646154))).map Grid.toRows)
private def box36647_13_gram206_run0 : Option (Grid 11) := box36647_13_gram206_run0Rows.map Grid.ofRows
private theorem box36647_13_gram206_run0_eq : (box36647_13_gram202_right.bind (run row36647Orientation.signs 8 0xa210a0988073907287427021712098647254715470837492a052874250619041804182a681a686a4a964925472549154a4526052405150217495a4654265a165216595646154)) = box36647_13_gram206_run0 := by decide +kernel

private def box36647_13_gram206_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram206_run0.bind (run row36647Orientation.signs 8 0xa210a0988073907287427021712098647254715470837492a052874250619041804182a681a686a4a964925472549154a45260524051))).map Grid.toRows)
private def box36647_13_gram206_run8 : Option (Grid 11) := box36647_13_gram206_run8Rows.map Grid.ofRows
private theorem box36647_13_gram206_run8_eq : (box36647_13_gram206_run0.bind (run row36647Orientation.signs 8 0xa210a0988073907287427021712098647254715470837492a052874250619041804182a681a686a4a964925472549154a45260524051)) = box36647_13_gram206_run8 := by decide +kernel

private def box36647_13_gram206_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram206_run8.bind (run row36647Orientation.signs 8 0xa210a0988073907287427021712098647254715470837492a052874250619041804182a681a6))).map Grid.toRows)
private def box36647_13_gram206_run16 : Option (Grid 11) := box36647_13_gram206_run16Rows.map Grid.ofRows
private theorem box36647_13_gram206_run16_eq : (box36647_13_gram206_run8.bind (run row36647Orientation.signs 8 0xa210a0988073907287427021712098647254715470837492a052874250619041804182a681a6)) = box36647_13_gram206_run16 := by decide +kernel

private def box36647_13_gram206_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram206_run16.bind (run row36647Orientation.signs 8 0xa210a098807390728742702171209864725471547083))).map Grid.toRows)
private def box36647_13_gram206_run24 : Option (Grid 11) := box36647_13_gram206_run24Rows.map Grid.ofRows
private theorem box36647_13_gram206_run24_eq : (box36647_13_gram206_run16.bind (run row36647Orientation.signs 8 0xa210a098807390728742702171209864725471547083)) = box36647_13_gram206_run24 := by decide +kernel

private def box36647_13_gram206_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram206_run24.bind (run row36647Orientation.signs 3 0xa210a0988073))).map Grid.toRows)
private def box36647_13_gram206_run32 : Option (Grid 11) := box36647_13_gram206_run32Rows.map Grid.ofRows
private theorem box36647_13_gram206_run32_eq : (box36647_13_gram206_run24.bind (run row36647Orientation.signs 3 0xa210a0988073)) = box36647_13_gram206_run32 := by decide +kernel

private theorem box36647_13_gram206_run : box36647_13_gram202_right.bind (run row36647Orientation.signs 35 0xa210a0988073907287427021712098647254715470837492a052874250619041804182a681a686a4a964925472549154a4526052405150217495a4654265a165216595646154) = box36647_13_gram206_run32 :=
  run_from_eq row36647Orientation.signs 8 27 0xa210a0988073907287427021712098647254715470837492a052874250619041804182a681a686a4a964925472549154a4526052405150217495a4654265a165216595646154 box36647_13_gram206_run0_eq (run_from_eq row36647Orientation.signs 8 19 0xa210a0988073907287427021712098647254715470837492a052874250619041804182a681a686a4a964925472549154a45260524051 box36647_13_gram206_run8_eq (run_from_eq row36647Orientation.signs 8 11 0xa210a0988073907287427021712098647254715470837492a052874250619041804182a681a6 box36647_13_gram206_run16_eq (run_from_eq row36647Orientation.signs 8 3 0xa210a098807390728742702171209864725471547083 box36647_13_gram206_run24_eq (box36647_13_gram206_run32_eq))))

def box36647_13_gram206 : Tree 11 := .close 35 0xa210a0988073907287427021712098647254715470837492a052874250619041804182a681a686a4a964925472549154a4526052405150217495a4654265a165216595646154
private theorem box36647_13_gram206_checked : box36647_13_gram206.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram202_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram206_run (by decide +kernel)

def box36647_13_gram202 : Tree 11 := .split 1 0x4251 4 6 (-187858038704700) box36647_13_gram203 box36647_13_gram206
private theorem box36647_13_gram202_checked : box36647_13_gram202.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram201_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram202_run box36647_13_gram202_left_eq box36647_13_gram202_right_eq box36647_13_gram203_checked box36647_13_gram206_checked

private def box36647_13_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram201_right.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_13_gram207_run0 : Option (Grid 11) := box36647_13_gram207_run0Rows.map Grid.ofRows
private theorem box36647_13_gram207_run0_eq : (box36647_13_gram201_right.bind (run row36647Orientation.signs 1 0x4251)) = box36647_13_gram207_run0 := by decide +kernel

private theorem box36647_13_gram207_run : box36647_13_gram201_right.bind (run row36647Orientation.signs 1 0x4251) = box36647_13_gram207_run0 :=
  box36647_13_gram207_run0_eq

private def box36647_13_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram207_run0 0 0 4 6 (-187858038704700) false).map Grid.toRows)
private def box36647_13_gram207_left : Option (Grid 11) := box36647_13_gram207_leftRows.map Grid.ofRows
private theorem box36647_13_gram207_left_eq : splitChild? row36647Orientation.signs box36647_13_gram207_run0 0 0 4 6 (-187858038704700) false = box36647_13_gram207_left := by decide +kernel

private def box36647_13_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram207_run0 0 0 4 6 (-187858038704700) true).map Grid.toRows)
private def box36647_13_gram207_right : Option (Grid 11) := box36647_13_gram207_rightRows.map Grid.ofRows
private theorem box36647_13_gram207_right_eq : splitChild? row36647Orientation.signs box36647_13_gram207_run0 0 0 4 6 (-187858038704700) true = box36647_13_gram207_right := by decide +kernel

private def box36647_13_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram207_left.bind (run row36647Orientation.signs 5 0x42a67495a46586949564))).map Grid.toRows)
private def box36647_13_gram208_run0 : Option (Grid 11) := box36647_13_gram208_run0Rows.map Grid.ofRows
private theorem box36647_13_gram208_run0_eq : (box36647_13_gram207_left.bind (run row36647Orientation.signs 5 0x42a67495a46586949564)) = box36647_13_gram208_run0 := by decide +kernel

private theorem box36647_13_gram208_run : box36647_13_gram207_left.bind (run row36647Orientation.signs 5 0x42a67495a46586949564) = box36647_13_gram208_run0 :=
  box36647_13_gram208_run0_eq

private def box36647_13_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram208_run0 0 0 4 5 (70268880283619) false).map Grid.toRows)
private def box36647_13_gram208_left : Option (Grid 11) := box36647_13_gram208_leftRows.map Grid.ofRows
private theorem box36647_13_gram208_left_eq : splitChild? row36647Orientation.signs box36647_13_gram208_run0 0 0 4 5 (70268880283619) false = box36647_13_gram208_left := by decide +kernel

private def box36647_13_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram208_run0 0 0 4 5 (70268880283619) true).map Grid.toRows)
private def box36647_13_gram208_right : Option (Grid 11) := box36647_13_gram208_rightRows.map Grid.ofRows
private theorem box36647_13_gram208_right_eq : splitChild? row36647Orientation.signs box36647_13_gram208_run0 0 0 4 5 (70268880283619) true = box36647_13_gram208_right := by decide +kernel

private def box36647_13_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram208_left.bind (run row36647Orientation.signs 8 0x20717251702121707120721070657694725471547083749280726072874276917651745180417021712082a998647254815471547083749260528742a9618041702185a682a681a686a4a964925472549154715421544051502142a67495a465a1659564615421544251))).map Grid.toRows)
private def box36647_13_gram209_run0 : Option (Grid 11) := box36647_13_gram209_run0Rows.map Grid.ofRows
private theorem box36647_13_gram209_run0_eq : (box36647_13_gram208_left.bind (run row36647Orientation.signs 8 0x20717251702121707120721070657694725471547083749280726072874276917651745180417021712082a998647254815471547083749260528742a9618041702185a682a681a686a4a964925472549154715421544051502142a67495a465a1659564615421544251)) = box36647_13_gram209_run0 := by decide +kernel

private def box36647_13_gram209_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram209_run0.bind (run row36647Orientation.signs 8 0x20717251702121707120721070657694725471547083749280726072874276917651745180417021712082a998647254815471547083749260528742a9618041702185a682a681a686a4a9649254725491547154215440515021))).map Grid.toRows)
private def box36647_13_gram209_run8 : Option (Grid 11) := box36647_13_gram209_run8Rows.map Grid.ofRows
private theorem box36647_13_gram209_run8_eq : (box36647_13_gram209_run0.bind (run row36647Orientation.signs 8 0x20717251702121707120721070657694725471547083749280726072874276917651745180417021712082a998647254815471547083749260528742a9618041702185a682a681a686a4a9649254725491547154215440515021)) = box36647_13_gram209_run8 := by decide +kernel

private def box36647_13_gram209_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram209_run8.bind (run row36647Orientation.signs 8 0x20717251702121707120721070657694725471547083749280726072874276917651745180417021712082a998647254815471547083749260528742a9618041702185a682a681a686a4))).map Grid.toRows)
private def box36647_13_gram209_run16 : Option (Grid 11) := box36647_13_gram209_run16Rows.map Grid.ofRows
private theorem box36647_13_gram209_run16_eq : (box36647_13_gram209_run8.bind (run row36647Orientation.signs 8 0x20717251702121707120721070657694725471547083749280726072874276917651745180417021712082a998647254815471547083749260528742a9618041702185a682a681a686a4)) = box36647_13_gram209_run16 := by decide +kernel

private def box36647_13_gram209_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram209_run16.bind (run row36647Orientation.signs 8 0x20717251702121707120721070657694725471547083749280726072874276917651745180417021712082a99864725481547154708374926052))).map Grid.toRows)
private def box36647_13_gram209_run24 : Option (Grid 11) := box36647_13_gram209_run24Rows.map Grid.ofRows
private theorem box36647_13_gram209_run24_eq : (box36647_13_gram209_run16.bind (run row36647Orientation.signs 8 0x20717251702121707120721070657694725471547083749280726072874276917651745180417021712082a99864725481547154708374926052)) = box36647_13_gram209_run24 := by decide +kernel

private def box36647_13_gram209_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram209_run24.bind (run row36647Orientation.signs 8 0x207172517021217071207210706576947254715470837492807260728742769176517451804170217120))).map Grid.toRows)
private def box36647_13_gram209_run32 : Option (Grid 11) := box36647_13_gram209_run32Rows.map Grid.ofRows
private theorem box36647_13_gram209_run32_eq : (box36647_13_gram209_run24.bind (run row36647Orientation.signs 8 0x207172517021217071207210706576947254715470837492807260728742769176517451804170217120)) = box36647_13_gram209_run32 := by decide +kernel

private def box36647_13_gram209_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram209_run32.bind (run row36647Orientation.signs 8 0x2071725170212170712072107065769472547154708374928072))).map Grid.toRows)
private def box36647_13_gram209_run40 : Option (Grid 11) := box36647_13_gram209_run40Rows.map Grid.ofRows
private theorem box36647_13_gram209_run40_eq : (box36647_13_gram209_run32.bind (run row36647Orientation.signs 8 0x2071725170212170712072107065769472547154708374928072)) = box36647_13_gram209_run40 := by decide +kernel

private def box36647_13_gram209_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram209_run40.bind (run row36647Orientation.signs 5 0x20717251702121707120))).map Grid.toRows)
private def box36647_13_gram209_run48 : Option (Grid 11) := box36647_13_gram209_run48Rows.map Grid.ofRows
private theorem box36647_13_gram209_run48_eq : (box36647_13_gram209_run40.bind (run row36647Orientation.signs 5 0x20717251702121707120)) = box36647_13_gram209_run48 := by decide +kernel

private theorem box36647_13_gram209_run : box36647_13_gram208_left.bind (run row36647Orientation.signs 53 0x20717251702121707120721070657694725471547083749280726072874276917651745180417021712082a998647254815471547083749260528742a9618041702185a682a681a686a4a964925472549154715421544051502142a67495a465a1659564615421544251) = box36647_13_gram209_run48 :=
  run_from_eq row36647Orientation.signs 8 45 0x20717251702121707120721070657694725471547083749280726072874276917651745180417021712082a998647254815471547083749260528742a9618041702185a682a681a686a4a964925472549154715421544051502142a67495a465a1659564615421544251 box36647_13_gram209_run0_eq (run_from_eq row36647Orientation.signs 8 37 0x20717251702121707120721070657694725471547083749280726072874276917651745180417021712082a998647254815471547083749260528742a9618041702185a682a681a686a4a9649254725491547154215440515021 box36647_13_gram209_run8_eq (run_from_eq row36647Orientation.signs 8 29 0x20717251702121707120721070657694725471547083749280726072874276917651745180417021712082a998647254815471547083749260528742a9618041702185a682a681a686a4 box36647_13_gram209_run16_eq (run_from_eq row36647Orientation.signs 8 21 0x20717251702121707120721070657694725471547083749280726072874276917651745180417021712082a99864725481547154708374926052 box36647_13_gram209_run24_eq (run_from_eq row36647Orientation.signs 8 13 0x207172517021217071207210706576947254715470837492807260728742769176517451804170217120 box36647_13_gram209_run32_eq (run_from_eq row36647Orientation.signs 8 5 0x2071725170212170712072107065769472547154708374928072 box36647_13_gram209_run40_eq (box36647_13_gram209_run48_eq))))))

def box36647_13_gram209 : Tree 11 := .close 53 0x20717251702121707120721070657694725471547083749280726072874276917651745180417021712082a998647254815471547083749260528742a9618041702185a682a681a686a4a964925472549154715421544051502142a67495a465a1659564615421544251
private theorem box36647_13_gram209_checked : box36647_13_gram209.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram208_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram209_run (by decide +kernel)

private def box36647_13_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram208_right.bind (run row36647Orientation.signs 8 0x814081a980a990a840a8a098a475a075a765a0657694905470838073749290728072607240728742769174514051804170215021712082a942a672a5a765986492547154215470837492a452a05287425042a7917691a961405180417021502181a982a642a686a4986492547254915471542154a452a9614051502142a67495a465a165216586a4a9649564765491546154a4524251))).map Grid.toRows)
private def box36647_13_gram210_run0 : Option (Grid 11) := box36647_13_gram210_run0Rows.map Grid.ofRows
private theorem box36647_13_gram210_run0_eq : (box36647_13_gram208_right.bind (run row36647Orientation.signs 8 0x814081a980a990a840a8a098a475a075a765a0657694905470838073749290728072607240728742769174514051804170215021712082a942a672a5a765986492547154215470837492a452a05287425042a7917691a961405180417021502181a982a642a686a4986492547254915471542154a452a9614051502142a67495a465a165216586a4a9649564765491546154a4524251)) = box36647_13_gram210_run0 := by decide +kernel

private def box36647_13_gram210_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram210_run0.bind (run row36647Orientation.signs 8 0x814081a980a990a840a8a098a475a075a765a0657694905470838073749290728072607240728742769174514051804170215021712082a942a672a5a765986492547154215470837492a452a05287425042a7917691a961405180417021502181a982a642a686a4986492547254915471542154a452a9614051502142a67495a465a1652165))).map Grid.toRows)
private def box36647_13_gram210_run8 : Option (Grid 11) := box36647_13_gram210_run8Rows.map Grid.ofRows
private theorem box36647_13_gram210_run8_eq : (box36647_13_gram210_run0.bind (run row36647Orientation.signs 8 0x814081a980a990a840a8a098a475a075a765a0657694905470838073749290728072607240728742769174514051804170215021712082a942a672a5a765986492547154215470837492a452a05287425042a7917691a961405180417021502181a982a642a686a4986492547254915471542154a452a9614051502142a67495a465a1652165)) = box36647_13_gram210_run8 := by decide +kernel

private def box36647_13_gram210_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram210_run8.bind (run row36647Orientation.signs 8 0x814081a980a990a840a8a098a475a075a765a0657694905470838073749290728072607240728742769174514051804170215021712082a942a672a5a765986492547154215470837492a452a05287425042a7917691a961405180417021502181a982a642a686a4986492547254915471542154a452))).map Grid.toRows)
private def box36647_13_gram210_run16 : Option (Grid 11) := box36647_13_gram210_run16Rows.map Grid.ofRows
private theorem box36647_13_gram210_run16_eq : (box36647_13_gram210_run8.bind (run row36647Orientation.signs 8 0x814081a980a990a840a8a098a475a075a765a0657694905470838073749290728072607240728742769174514051804170215021712082a942a672a5a765986492547154215470837492a452a05287425042a7917691a961405180417021502181a982a642a686a4986492547254915471542154a452)) = box36647_13_gram210_run16 := by decide +kernel

private def box36647_13_gram210_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram210_run16.bind (run row36647Orientation.signs 8 0x814081a980a990a840a8a098a475a075a765a0657694905470838073749290728072607240728742769174514051804170215021712082a942a672a5a765986492547154215470837492a452a05287425042a7917691a961405180417021502181a982a642a6))).map Grid.toRows)
private def box36647_13_gram210_run24 : Option (Grid 11) := box36647_13_gram210_run24Rows.map Grid.ofRows
private theorem box36647_13_gram210_run24_eq : (box36647_13_gram210_run16.bind (run row36647Orientation.signs 8 0x814081a980a990a840a8a098a475a075a765a0657694905470838073749290728072607240728742769174514051804170215021712082a942a672a5a765986492547154215470837492a452a05287425042a7917691a961405180417021502181a982a642a6)) = box36647_13_gram210_run24 := by decide +kernel

private def box36647_13_gram210_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram210_run24.bind (run row36647Orientation.signs 8 0x814081a980a990a840a8a098a475a075a765a0657694905470838073749290728072607240728742769174514051804170215021712082a942a672a5a765986492547154215470837492a452a05287425042a7917691))).map Grid.toRows)
private def box36647_13_gram210_run32 : Option (Grid 11) := box36647_13_gram210_run32Rows.map Grid.ofRows
private theorem box36647_13_gram210_run32_eq : (box36647_13_gram210_run24.bind (run row36647Orientation.signs 8 0x814081a980a990a840a8a098a475a075a765a0657694905470838073749290728072607240728742769174514051804170215021712082a942a672a5a765986492547154215470837492a452a05287425042a7917691)) = box36647_13_gram210_run32 := by decide +kernel

private def box36647_13_gram210_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram210_run32.bind (run row36647Orientation.signs 8 0x814081a980a990a840a8a098a475a075a765a0657694905470838073749290728072607240728742769174514051804170215021712082a942a672a5a7659864925471542154))).map Grid.toRows)
private def box36647_13_gram210_run40 : Option (Grid 11) := box36647_13_gram210_run40Rows.map Grid.ofRows
private theorem box36647_13_gram210_run40_eq : (box36647_13_gram210_run32.bind (run row36647Orientation.signs 8 0x814081a980a990a840a8a098a475a075a765a0657694905470838073749290728072607240728742769174514051804170215021712082a942a672a5a7659864925471542154)) = box36647_13_gram210_run40 := by decide +kernel

private def box36647_13_gram210_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram210_run40.bind (run row36647Orientation.signs 8 0x814081a980a990a840a8a098a475a075a765a06576949054708380737492907280726072407287427691745140518041702150217120))).map Grid.toRows)
private def box36647_13_gram210_run48 : Option (Grid 11) := box36647_13_gram210_run48Rows.map Grid.ofRows
private theorem box36647_13_gram210_run48_eq : (box36647_13_gram210_run40.bind (run row36647Orientation.signs 8 0x814081a980a990a840a8a098a475a075a765a06576949054708380737492907280726072407287427691745140518041702150217120)) = box36647_13_gram210_run48 := by decide +kernel

private def box36647_13_gram210_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram210_run48.bind (run row36647Orientation.signs 8 0x814081a980a990a840a8a098a475a075a765a065769490547083807374929072807260724072))).map Grid.toRows)
private def box36647_13_gram210_run56 : Option (Grid 11) := box36647_13_gram210_run56Rows.map Grid.ofRows
private theorem box36647_13_gram210_run56_eq : (box36647_13_gram210_run48.bind (run row36647Orientation.signs 8 0x814081a980a990a840a8a098a475a075a765a065769490547083807374929072807260724072)) = box36647_13_gram210_run56 := by decide +kernel

private def box36647_13_gram210_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram210_run56.bind (run row36647Orientation.signs 8 0x814081a980a990a840a8a098a475a075a765a0657694))).map Grid.toRows)
private def box36647_13_gram210_run64 : Option (Grid 11) := box36647_13_gram210_run64Rows.map Grid.ofRows
private theorem box36647_13_gram210_run64_eq : (box36647_13_gram210_run56.bind (run row36647Orientation.signs 8 0x814081a980a990a840a8a098a475a075a765a0657694)) = box36647_13_gram210_run64 := by decide +kernel

private def box36647_13_gram210_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram210_run64.bind (run row36647Orientation.signs 3 0x814081a980a9))).map Grid.toRows)
private def box36647_13_gram210_run72 : Option (Grid 11) := box36647_13_gram210_run72Rows.map Grid.ofRows
private theorem box36647_13_gram210_run72_eq : (box36647_13_gram210_run64.bind (run row36647Orientation.signs 3 0x814081a980a9)) = box36647_13_gram210_run72 := by decide +kernel

private theorem box36647_13_gram210_run : box36647_13_gram208_right.bind (run row36647Orientation.signs 75 0x814081a980a990a840a8a098a475a075a765a0657694905470838073749290728072607240728742769174514051804170215021712082a942a672a5a765986492547154215470837492a452a05287425042a7917691a961405180417021502181a982a642a686a4986492547254915471542154a452a9614051502142a67495a465a165216586a4a9649564765491546154a4524251) = box36647_13_gram210_run72 :=
  run_from_eq row36647Orientation.signs 8 67 0x814081a980a990a840a8a098a475a075a765a0657694905470838073749290728072607240728742769174514051804170215021712082a942a672a5a765986492547154215470837492a452a05287425042a7917691a961405180417021502181a982a642a686a4986492547254915471542154a452a9614051502142a67495a465a165216586a4a9649564765491546154a4524251 box36647_13_gram210_run0_eq (run_from_eq row36647Orientation.signs 8 59 0x814081a980a990a840a8a098a475a075a765a0657694905470838073749290728072607240728742769174514051804170215021712082a942a672a5a765986492547154215470837492a452a05287425042a7917691a961405180417021502181a982a642a686a4986492547254915471542154a452a9614051502142a67495a465a1652165 box36647_13_gram210_run8_eq (run_from_eq row36647Orientation.signs 8 51 0x814081a980a990a840a8a098a475a075a765a0657694905470838073749290728072607240728742769174514051804170215021712082a942a672a5a765986492547154215470837492a452a05287425042a7917691a961405180417021502181a982a642a686a4986492547254915471542154a452 box36647_13_gram210_run16_eq (run_from_eq row36647Orientation.signs 8 43 0x814081a980a990a840a8a098a475a075a765a0657694905470838073749290728072607240728742769174514051804170215021712082a942a672a5a765986492547154215470837492a452a05287425042a7917691a961405180417021502181a982a642a6 box36647_13_gram210_run24_eq (run_from_eq row36647Orientation.signs 8 35 0x814081a980a990a840a8a098a475a075a765a0657694905470838073749290728072607240728742769174514051804170215021712082a942a672a5a765986492547154215470837492a452a05287425042a7917691 box36647_13_gram210_run32_eq (run_from_eq row36647Orientation.signs 8 27 0x814081a980a990a840a8a098a475a075a765a0657694905470838073749290728072607240728742769174514051804170215021712082a942a672a5a7659864925471542154 box36647_13_gram210_run40_eq (run_from_eq row36647Orientation.signs 8 19 0x814081a980a990a840a8a098a475a075a765a06576949054708380737492907280726072407287427691745140518041702150217120 box36647_13_gram210_run48_eq (run_from_eq row36647Orientation.signs 8 11 0x814081a980a990a840a8a098a475a075a765a065769490547083807374929072807260724072 box36647_13_gram210_run56_eq (run_from_eq row36647Orientation.signs 8 3 0x814081a980a990a840a8a098a475a075a765a0657694 box36647_13_gram210_run64_eq (box36647_13_gram210_run72_eq)))))))))

def box36647_13_gram210 : Tree 11 := .close 75 0x814081a980a990a840a8a098a475a075a765a0657694905470838073749290728072607240728742769174514051804170215021712082a942a672a5a765986492547154215470837492a452a05287425042a7917691a961405180417021502181a982a642a686a4986492547254915471542154a452a9614051502142a67495a465a165216586a4a9649564765491546154a4524251
private theorem box36647_13_gram210_checked : box36647_13_gram210.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram208_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram210_run (by decide +kernel)

def box36647_13_gram208 : Tree 11 := .split 5 0x42a67495a46586949564 4 5 (70268880283619) box36647_13_gram209 box36647_13_gram210
private theorem box36647_13_gram208_checked : box36647_13_gram208.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram207_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram208_run box36647_13_gram208_left_eq box36647_13_gram208_right_eq box36647_13_gram209_checked box36647_13_gram210_checked

private def box36647_13_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram207_right.bind (run row36647Orientation.signs 8 0x40a990a840a8a0989864905480739072a452a052874270424051502182a942a686a4986492547254215470837492a4528742804182a942a681a686a4a964986492547254a4524051502182a642a67495a465a165216595646154))).map Grid.toRows)
private def box36647_13_gram211_run0 : Option (Grid 11) := box36647_13_gram211_run0Rows.map Grid.ofRows
private theorem box36647_13_gram211_run0_eq : (box36647_13_gram207_right.bind (run row36647Orientation.signs 8 0x40a990a840a8a0989864905480739072a452a052874270424051502182a942a686a4986492547254215470837492a4528742804182a942a681a686a4a964986492547254a4524051502182a642a67495a465a165216595646154)) = box36647_13_gram211_run0 := by decide +kernel

private def box36647_13_gram211_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram211_run0.bind (run row36647Orientation.signs 8 0x40a990a840a8a0989864905480739072a452a052874270424051502182a942a686a4986492547254215470837492a4528742804182a942a681a686a4a964986492547254a45240515021))).map Grid.toRows)
private def box36647_13_gram211_run8 : Option (Grid 11) := box36647_13_gram211_run8Rows.map Grid.ofRows
private theorem box36647_13_gram211_run8_eq : (box36647_13_gram211_run0.bind (run row36647Orientation.signs 8 0x40a990a840a8a0989864905480739072a452a052874270424051502182a942a686a4986492547254215470837492a4528742804182a942a681a686a4a964986492547254a45240515021)) = box36647_13_gram211_run8 := by decide +kernel

private def box36647_13_gram211_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram211_run8.bind (run row36647Orientation.signs 8 0x40a990a840a8a0989864905480739072a452a052874270424051502182a942a686a4986492547254215470837492a4528742804182a942a681a6))).map Grid.toRows)
private def box36647_13_gram211_run16 : Option (Grid 11) := box36647_13_gram211_run16Rows.map Grid.ofRows
private theorem box36647_13_gram211_run16_eq : (box36647_13_gram211_run8.bind (run row36647Orientation.signs 8 0x40a990a840a8a0989864905480739072a452a052874270424051502182a942a686a4986492547254215470837492a4528742804182a942a681a6)) = box36647_13_gram211_run16 := by decide +kernel

private def box36647_13_gram211_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram211_run16.bind (run row36647Orientation.signs 8 0x40a990a840a8a0989864905480739072a452a052874270424051502182a942a686a49864925472542154))).map Grid.toRows)
private def box36647_13_gram211_run24 : Option (Grid 11) := box36647_13_gram211_run24Rows.map Grid.ofRows
private theorem box36647_13_gram211_run24_eq : (box36647_13_gram211_run16.bind (run row36647Orientation.signs 8 0x40a990a840a8a0989864905480739072a452a052874270424051502182a942a686a49864925472542154)) = box36647_13_gram211_run24 := by decide +kernel

private def box36647_13_gram211_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram211_run24.bind (run row36647Orientation.signs 8 0x40a990a840a8a0989864905480739072a452a052874270424051))).map Grid.toRows)
private def box36647_13_gram211_run32 : Option (Grid 11) := box36647_13_gram211_run32Rows.map Grid.ofRows
private theorem box36647_13_gram211_run32_eq : (box36647_13_gram211_run24.bind (run row36647Orientation.signs 8 0x40a990a840a8a0989864905480739072a452a052874270424051)) = box36647_13_gram211_run32 := by decide +kernel

private def box36647_13_gram211_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram211_run32.bind (run row36647Orientation.signs 5 0x40a990a840a8a0989864))).map Grid.toRows)
private def box36647_13_gram211_run40 : Option (Grid 11) := box36647_13_gram211_run40Rows.map Grid.ofRows
private theorem box36647_13_gram211_run40_eq : (box36647_13_gram211_run32.bind (run row36647Orientation.signs 5 0x40a990a840a8a0989864)) = box36647_13_gram211_run40 := by decide +kernel

private theorem box36647_13_gram211_run : box36647_13_gram207_right.bind (run row36647Orientation.signs 45 0x40a990a840a8a0989864905480739072a452a052874270424051502182a942a686a4986492547254215470837492a4528742804182a942a681a686a4a964986492547254a4524051502182a642a67495a465a165216595646154) = box36647_13_gram211_run40 :=
  run_from_eq row36647Orientation.signs 8 37 0x40a990a840a8a0989864905480739072a452a052874270424051502182a942a686a4986492547254215470837492a4528742804182a942a681a686a4a964986492547254a4524051502182a642a67495a465a165216595646154 box36647_13_gram211_run0_eq (run_from_eq row36647Orientation.signs 8 29 0x40a990a840a8a0989864905480739072a452a052874270424051502182a942a686a4986492547254215470837492a4528742804182a942a681a686a4a964986492547254a45240515021 box36647_13_gram211_run8_eq (run_from_eq row36647Orientation.signs 8 21 0x40a990a840a8a0989864905480739072a452a052874270424051502182a942a686a4986492547254215470837492a4528742804182a942a681a6 box36647_13_gram211_run16_eq (run_from_eq row36647Orientation.signs 8 13 0x40a990a840a8a0989864905480739072a452a052874270424051502182a942a686a49864925472542154 box36647_13_gram211_run24_eq (run_from_eq row36647Orientation.signs 8 5 0x40a990a840a8a0989864905480739072a452a052874270424051 box36647_13_gram211_run32_eq (box36647_13_gram211_run40_eq)))))

def box36647_13_gram211 : Tree 11 := .close 45 0x40a990a840a8a0989864905480739072a452a052874270424051502182a942a686a4986492547254215470837492a4528742804182a942a681a686a4a964986492547254a4524051502182a642a67495a465a165216595646154
private theorem box36647_13_gram211_checked : box36647_13_gram211.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram207_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram211_run (by decide +kernel)

def box36647_13_gram207 : Tree 11 := .split 1 0x4251 4 6 (-187858038704700) box36647_13_gram208 box36647_13_gram211
private theorem box36647_13_gram207_checked : box36647_13_gram207.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram201_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram207_run box36647_13_gram207_left_eq box36647_13_gram207_right_eq box36647_13_gram208_checked box36647_13_gram211_checked

def box36647_13_gram201 : Tree 11 := .split 10 0x61527165216561949154615221a6a26595646152 4 5 (64079977208826) box36647_13_gram202 box36647_13_gram207
private theorem box36647_13_gram201_checked : box36647_13_gram201.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram200_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram201_run box36647_13_gram201_left_eq box36647_13_gram201_right_eq box36647_13_gram202_checked box36647_13_gram207_checked

private def box36647_13_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram200_right.bind (run row36647Orientation.signs 8 0x42a6a452425142a621a661949154a465a2659564))).map Grid.toRows)
private def box36647_13_gram212_run0 : Option (Grid 11) := box36647_13_gram212_run0Rows.map Grid.ofRows
private theorem box36647_13_gram212_run0_eq : (box36647_13_gram200_right.bind (run row36647Orientation.signs 8 0x42a6a452425142a621a661949154a465a2659564)) = box36647_13_gram212_run0 := by decide +kernel

private def box36647_13_gram212_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram212_run0.bind (run row36647Orientation.signs 2 0x42a6a452))).map Grid.toRows)
private def box36647_13_gram212_run8 : Option (Grid 11) := box36647_13_gram212_run8Rows.map Grid.ofRows
private theorem box36647_13_gram212_run8_eq : (box36647_13_gram212_run0.bind (run row36647Orientation.signs 2 0x42a6a452)) = box36647_13_gram212_run8 := by decide +kernel

private theorem box36647_13_gram212_run : box36647_13_gram200_right.bind (run row36647Orientation.signs 10 0x42a6a452425142a621a661949154a465a2659564) = box36647_13_gram212_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x42a6a452425142a621a661949154a465a2659564 box36647_13_gram212_run0_eq (box36647_13_gram212_run8_eq)

private def box36647_13_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram212_run8 0 0 4 5 (64079977208826) false).map Grid.toRows)
private def box36647_13_gram212_left : Option (Grid 11) := box36647_13_gram212_leftRows.map Grid.ofRows
private theorem box36647_13_gram212_left_eq : splitChild? row36647Orientation.signs box36647_13_gram212_run8 0 0 4 5 (64079977208826) false = box36647_13_gram212_left := by decide +kernel

private def box36647_13_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram212_run8 0 0 4 5 (64079977208826) true).map Grid.toRows)
private def box36647_13_gram212_right : Option (Grid 11) := box36647_13_gram212_rightRows.map Grid.ofRows
private theorem box36647_13_gram212_right_eq : splitChild? row36647Orientation.signs box36647_13_gram212_run8 0 0 4 5 (64079977208826) true = box36647_13_gram212_right := by decide +kernel

private def box36647_13_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram212_left.bind (run row36647Orientation.signs 8 0x42a6a45242a6a45242a6a45261524251426521544251))).map Grid.toRows)
private def box36647_13_gram213_run0 : Option (Grid 11) := box36647_13_gram213_run0Rows.map Grid.ofRows
private theorem box36647_13_gram213_run0_eq : (box36647_13_gram212_left.bind (run row36647Orientation.signs 8 0x42a6a45242a6a45242a6a45261524251426521544251)) = box36647_13_gram213_run0 := by decide +kernel

private def box36647_13_gram213_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram213_run0.bind (run row36647Orientation.signs 3 0x42a6a45242a6))).map Grid.toRows)
private def box36647_13_gram213_run8 : Option (Grid 11) := box36647_13_gram213_run8Rows.map Grid.ofRows
private theorem box36647_13_gram213_run8_eq : (box36647_13_gram213_run0.bind (run row36647Orientation.signs 3 0x42a6a45242a6)) = box36647_13_gram213_run8 := by decide +kernel

private theorem box36647_13_gram213_run : box36647_13_gram212_left.bind (run row36647Orientation.signs 11 0x42a6a45242a6a45242a6a45261524251426521544251) = box36647_13_gram213_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x42a6a45242a6a45242a6a45261524251426521544251 box36647_13_gram213_run0_eq (box36647_13_gram213_run8_eq)

private def box36647_13_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram213_run8 0 0 4 6 (-187858038704700) false).map Grid.toRows)
private def box36647_13_gram213_left : Option (Grid 11) := box36647_13_gram213_leftRows.map Grid.ofRows
private theorem box36647_13_gram213_left_eq : splitChild? row36647Orientation.signs box36647_13_gram213_run8 0 0 4 6 (-187858038704700) false = box36647_13_gram213_left := by decide +kernel

private def box36647_13_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram213_run8 0 0 4 6 (-187858038704700) true).map Grid.toRows)
private def box36647_13_gram213_right : Option (Grid 11) := box36647_13_gram213_rightRows.map Grid.ofRows
private theorem box36647_13_gram213_right_eq : splitChild? row36647Orientation.signs box36647_13_gram213_run8 0 0 4 6 (-187858038704700) true = box36647_13_gram213_right := by decide +kernel

private def box36647_13_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram213_left.bind (run row36647Orientation.signs 2 0x86a48694))).map Grid.toRows)
private def box36647_13_gram214_run0 : Option (Grid 11) := box36647_13_gram214_run0Rows.map Grid.ofRows
private theorem box36647_13_gram214_run0_eq : (box36647_13_gram213_left.bind (run row36647Orientation.signs 2 0x86a48694)) = box36647_13_gram214_run0 := by decide +kernel

private theorem box36647_13_gram214_run : box36647_13_gram213_left.bind (run row36647Orientation.signs 2 0x86a48694) = box36647_13_gram214_run0 :=
  box36647_13_gram214_run0_eq

private def box36647_13_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram214_run0 0 0 5 6 (95024492582794) false).map Grid.toRows)
private def box36647_13_gram214_left : Option (Grid 11) := box36647_13_gram214_leftRows.map Grid.ofRows
private theorem box36647_13_gram214_left_eq : splitChild? row36647Orientation.signs box36647_13_gram214_run0 0 0 5 6 (95024492582794) false = box36647_13_gram214_left := by decide +kernel

private def box36647_13_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram214_run0 0 0 5 6 (95024492582794) true).map Grid.toRows)
private def box36647_13_gram214_right : Option (Grid 11) := box36647_13_gram214_rightRows.map Grid.ofRows
private theorem box36647_13_gram214_right_eq : splitChild? row36647Orientation.signs box36647_13_gram214_run0 0 0 5 6 (95024492582794) true = box36647_13_gram214_right := by decide +kernel

private def box36647_13_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram214_left.bind (run row36647Orientation.signs 8 0x649774967694765174517120715470838742804172544051502182a642a681a67495a465a265a1652165956461546152))).map Grid.toRows)
private def box36647_13_gram215_run0 : Option (Grid 11) := box36647_13_gram215_run0Rows.map Grid.ofRows
private theorem box36647_13_gram215_run0_eq : (box36647_13_gram214_left.bind (run row36647Orientation.signs 8 0x649774967694765174517120715470838742804172544051502182a642a681a67495a465a265a1652165956461546152)) = box36647_13_gram215_run0 := by decide +kernel

private def box36647_13_gram215_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram215_run0.bind (run row36647Orientation.signs 8 0x649774967694765174517120715470838742804172544051502182a642a681a6))).map Grid.toRows)
private def box36647_13_gram215_run8 : Option (Grid 11) := box36647_13_gram215_run8Rows.map Grid.ofRows
private theorem box36647_13_gram215_run8_eq : (box36647_13_gram215_run0.bind (run row36647Orientation.signs 8 0x649774967694765174517120715470838742804172544051502182a642a681a6)) = box36647_13_gram215_run8 := by decide +kernel

private def box36647_13_gram215_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram215_run8.bind (run row36647Orientation.signs 8 0x64977496769476517451712071547083))).map Grid.toRows)
private def box36647_13_gram215_run16 : Option (Grid 11) := box36647_13_gram215_run16Rows.map Grid.ofRows
private theorem box36647_13_gram215_run16_eq : (box36647_13_gram215_run8.bind (run row36647Orientation.signs 8 0x64977496769476517451712071547083)) = box36647_13_gram215_run16 := by decide +kernel

private theorem box36647_13_gram215_run : box36647_13_gram214_left.bind (run row36647Orientation.signs 24 0x649774967694765174517120715470838742804172544051502182a642a681a67495a465a265a1652165956461546152) = box36647_13_gram215_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x649774967694765174517120715470838742804172544051502182a642a681a67495a465a265a1652165956461546152 box36647_13_gram215_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x649774967694765174517120715470838742804172544051502182a642a681a6 box36647_13_gram215_run8_eq (box36647_13_gram215_run16_eq))

def box36647_13_gram215 : Tree 11 := .close 24 0x649774967694765174517120715470838742804172544051502182a642a681a67495a465a265a1652165956461546152
private theorem box36647_13_gram215_checked : box36647_13_gram215.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram214_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram215_run (by decide +kernel)

private def box36647_13_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram214_right.bind (run row36647Orientation.signs 8 0x32103297319772a593759175a76571657694957453749354534276517451712043a853977254715470838742a3429342745180413270712042a672a59254815470834382a7428742804185a682a686a472549154a45240515021312043a842a681a67495a465a265a165216595646154))).map Grid.toRows)
private def box36647_13_gram216_run0 : Option (Grid 11) := box36647_13_gram216_run0Rows.map Grid.ofRows
private theorem box36647_13_gram216_run0_eq : (box36647_13_gram214_right.bind (run row36647Orientation.signs 8 0x32103297319772a593759175a76571657694957453749354534276517451712043a853977254715470838742a3429342745180413270712042a672a59254815470834382a7428742804185a682a686a472549154a45240515021312043a842a681a67495a465a265a165216595646154)) = box36647_13_gram216_run0 := by decide +kernel

private def box36647_13_gram216_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram216_run0.bind (run row36647Orientation.signs 8 0x32103297319772a593759175a76571657694957453749354534276517451712043a853977254715470838742a3429342745180413270712042a672a59254815470834382a7428742804185a682a686a472549154a45240515021312043a842a6))).map Grid.toRows)
private def box36647_13_gram216_run8 : Option (Grid 11) := box36647_13_gram216_run8Rows.map Grid.ofRows
private theorem box36647_13_gram216_run8_eq : (box36647_13_gram216_run0.bind (run row36647Orientation.signs 8 0x32103297319772a593759175a76571657694957453749354534276517451712043a853977254715470838742a3429342745180413270712042a672a59254815470834382a7428742804185a682a686a472549154a45240515021312043a842a6)) = box36647_13_gram216_run8 := by decide +kernel

private def box36647_13_gram216_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram216_run8.bind (run row36647Orientation.signs 8 0x32103297319772a593759175a76571657694957453749354534276517451712043a853977254715470838742a3429342745180413270712042a672a59254815470834382a7428742804185a682a686a4))).map Grid.toRows)
private def box36647_13_gram216_run16 : Option (Grid 11) := box36647_13_gram216_run16Rows.map Grid.ofRows
private theorem box36647_13_gram216_run16_eq : (box36647_13_gram216_run8.bind (run row36647Orientation.signs 8 0x32103297319772a593759175a76571657694957453749354534276517451712043a853977254715470838742a3429342745180413270712042a672a59254815470834382a7428742804185a682a686a4)) = box36647_13_gram216_run16 := by decide +kernel

private def box36647_13_gram216_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram216_run16.bind (run row36647Orientation.signs 8 0x32103297319772a593759175a76571657694957453749354534276517451712043a853977254715470838742a3429342745180413270712042a672a592548154))).map Grid.toRows)
private def box36647_13_gram216_run24 : Option (Grid 11) := box36647_13_gram216_run24Rows.map Grid.ofRows
private theorem box36647_13_gram216_run24_eq : (box36647_13_gram216_run16.bind (run row36647Orientation.signs 8 0x32103297319772a593759175a76571657694957453749354534276517451712043a853977254715470838742a3429342745180413270712042a672a592548154)) = box36647_13_gram216_run24 := by decide +kernel

private def box36647_13_gram216_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram216_run24.bind (run row36647Orientation.signs 8 0x32103297319772a593759175a76571657694957453749354534276517451712043a853977254715470838742a3429342))).map Grid.toRows)
private def box36647_13_gram216_run32 : Option (Grid 11) := box36647_13_gram216_run32Rows.map Grid.ofRows
private theorem box36647_13_gram216_run32_eq : (box36647_13_gram216_run24.bind (run row36647Orientation.signs 8 0x32103297319772a593759175a76571657694957453749354534276517451712043a853977254715470838742a3429342)) = box36647_13_gram216_run32 := by decide +kernel

private def box36647_13_gram216_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram216_run32.bind (run row36647Orientation.signs 8 0x32103297319772a593759175a765716576949574537493545342765174517120))).map Grid.toRows)
private def box36647_13_gram216_run40 : Option (Grid 11) := box36647_13_gram216_run40Rows.map Grid.ofRows
private theorem box36647_13_gram216_run40_eq : (box36647_13_gram216_run32.bind (run row36647Orientation.signs 8 0x32103297319772a593759175a765716576949574537493545342765174517120)) = box36647_13_gram216_run40 := by decide +kernel

private def box36647_13_gram216_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram216_run40.bind (run row36647Orientation.signs 8 0x32103297319772a593759175a7657165))).map Grid.toRows)
private def box36647_13_gram216_run48 : Option (Grid 11) := box36647_13_gram216_run48Rows.map Grid.ofRows
private theorem box36647_13_gram216_run48_eq : (box36647_13_gram216_run40.bind (run row36647Orientation.signs 8 0x32103297319772a593759175a7657165)) = box36647_13_gram216_run48 := by decide +kernel

private theorem box36647_13_gram216_run : box36647_13_gram214_right.bind (run row36647Orientation.signs 56 0x32103297319772a593759175a76571657694957453749354534276517451712043a853977254715470838742a3429342745180413270712042a672a59254815470834382a7428742804185a682a686a472549154a45240515021312043a842a681a67495a465a265a165216595646154) = box36647_13_gram216_run48 :=
  run_from_eq row36647Orientation.signs 8 48 0x32103297319772a593759175a76571657694957453749354534276517451712043a853977254715470838742a3429342745180413270712042a672a59254815470834382a7428742804185a682a686a472549154a45240515021312043a842a681a67495a465a265a165216595646154 box36647_13_gram216_run0_eq (run_from_eq row36647Orientation.signs 8 40 0x32103297319772a593759175a76571657694957453749354534276517451712043a853977254715470838742a3429342745180413270712042a672a59254815470834382a7428742804185a682a686a472549154a45240515021312043a842a6 box36647_13_gram216_run8_eq (run_from_eq row36647Orientation.signs 8 32 0x32103297319772a593759175a76571657694957453749354534276517451712043a853977254715470838742a3429342745180413270712042a672a59254815470834382a7428742804185a682a686a4 box36647_13_gram216_run16_eq (run_from_eq row36647Orientation.signs 8 24 0x32103297319772a593759175a76571657694957453749354534276517451712043a853977254715470838742a3429342745180413270712042a672a592548154 box36647_13_gram216_run24_eq (run_from_eq row36647Orientation.signs 8 16 0x32103297319772a593759175a76571657694957453749354534276517451712043a853977254715470838742a3429342 box36647_13_gram216_run32_eq (run_from_eq row36647Orientation.signs 8 8 0x32103297319772a593759175a765716576949574537493545342765174517120 box36647_13_gram216_run40_eq (box36647_13_gram216_run48_eq))))))

def box36647_13_gram216 : Tree 11 := .close 56 0x32103297319772a593759175a76571657694957453749354534276517451712043a853977254715470838742a3429342745180413270712042a672a59254815470834382a7428742804185a682a686a472549154a45240515021312043a842a681a67495a465a265a165216595646154
private theorem box36647_13_gram216_checked : box36647_13_gram216.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram214_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram216_run (by decide +kernel)

def box36647_13_gram214 : Tree 11 := .split 2 0x86a48694 5 6 (95024492582794) box36647_13_gram215 box36647_13_gram216
private theorem box36647_13_gram214_checked : box36647_13_gram214.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram213_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram214_run box36647_13_gram214_left_eq box36647_13_gram214_right_eq box36647_13_gram215_checked box36647_13_gram216_checked

private def box36647_13_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram213_right.bind (run row36647Orientation.signs 8 0x706576945074765470838073749280726072407260528742769170617651745140515021712082a942a67495a96498649254725471542154705470837492a4526052874250619541804182a642a681a686a481949164925472549154a45260524051502142a621a67495a16595646154a452))).map Grid.toRows)
private def box36647_13_gram217_run0 : Option (Grid 11) := box36647_13_gram217_run0Rows.map Grid.ofRows
private theorem box36647_13_gram217_run0_eq : (box36647_13_gram213_right.bind (run row36647Orientation.signs 8 0x706576945074765470838073749280726072407260528742769170617651745140515021712082a942a67495a96498649254725471542154705470837492a4526052874250619541804182a642a681a686a481949164925472549154a45260524051502142a621a67495a16595646154a452)) = box36647_13_gram217_run0 := by decide +kernel

private def box36647_13_gram217_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram217_run0.bind (run row36647Orientation.signs 8 0x706576945074765470838073749280726072407260528742769170617651745140515021712082a942a67495a96498649254725471542154705470837492a4526052874250619541804182a642a681a686a481949164925472549154a45260524051))).map Grid.toRows)
private def box36647_13_gram217_run8 : Option (Grid 11) := box36647_13_gram217_run8Rows.map Grid.ofRows
private theorem box36647_13_gram217_run8_eq : (box36647_13_gram217_run0.bind (run row36647Orientation.signs 8 0x706576945074765470838073749280726072407260528742769170617651745140515021712082a942a67495a96498649254725471542154705470837492a4526052874250619541804182a642a681a686a481949164925472549154a45260524051)) = box36647_13_gram217_run8 := by decide +kernel

private def box36647_13_gram217_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram217_run8.bind (run row36647Orientation.signs 8 0x706576945074765470838073749280726072407260528742769170617651745140515021712082a942a67495a96498649254725471542154705470837492a4526052874250619541804182a642a681a686a4))).map Grid.toRows)
private def box36647_13_gram217_run16 : Option (Grid 11) := box36647_13_gram217_run16Rows.map Grid.ofRows
private theorem box36647_13_gram217_run16_eq : (box36647_13_gram217_run8.bind (run row36647Orientation.signs 8 0x706576945074765470838073749280726072407260528742769170617651745140515021712082a942a67495a96498649254725471542154705470837492a4526052874250619541804182a642a681a686a4)) = box36647_13_gram217_run16 := by decide +kernel

private def box36647_13_gram217_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram217_run16.bind (run row36647Orientation.signs 8 0x706576945074765470838073749280726072407260528742769170617651745140515021712082a942a67495a96498649254725471542154705470837492a4526052))).map Grid.toRows)
private def box36647_13_gram217_run24 : Option (Grid 11) := box36647_13_gram217_run24Rows.map Grid.ofRows
private theorem box36647_13_gram217_run24_eq : (box36647_13_gram217_run16.bind (run row36647Orientation.signs 8 0x706576945074765470838073749280726072407260528742769170617651745140515021712082a942a67495a96498649254725471542154705470837492a4526052)) = box36647_13_gram217_run24 := by decide +kernel

private def box36647_13_gram217_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram217_run24.bind (run row36647Orientation.signs 8 0x706576945074765470838073749280726072407260528742769170617651745140515021712082a942a67495a96498649254))).map Grid.toRows)
private def box36647_13_gram217_run32 : Option (Grid 11) := box36647_13_gram217_run32Rows.map Grid.ofRows
private theorem box36647_13_gram217_run32_eq : (box36647_13_gram217_run24.bind (run row36647Orientation.signs 8 0x706576945074765470838073749280726072407260528742769170617651745140515021712082a942a67495a96498649254)) = box36647_13_gram217_run32 := by decide +kernel

private def box36647_13_gram217_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram217_run32.bind (run row36647Orientation.signs 8 0x70657694507476547083807374928072607240726052874276917061765174514051))).map Grid.toRows)
private def box36647_13_gram217_run40 : Option (Grid 11) := box36647_13_gram217_run40Rows.map Grid.ofRows
private theorem box36647_13_gram217_run40_eq : (box36647_13_gram217_run32.bind (run row36647Orientation.signs 8 0x70657694507476547083807374928072607240726052874276917061765174514051)) = box36647_13_gram217_run40 := by decide +kernel

private def box36647_13_gram217_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram217_run40.bind (run row36647Orientation.signs 8 0x706576945074765470838073749280726072))).map Grid.toRows)
private def box36647_13_gram217_run48 : Option (Grid 11) := box36647_13_gram217_run48Rows.map Grid.ofRows
private theorem box36647_13_gram217_run48_eq : (box36647_13_gram217_run40.bind (run row36647Orientation.signs 8 0x706576945074765470838073749280726072)) = box36647_13_gram217_run48 := by decide +kernel

private def box36647_13_gram217_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram217_run48.bind (run row36647Orientation.signs 1 0x7065))).map Grid.toRows)
private def box36647_13_gram217_run56 : Option (Grid 11) := box36647_13_gram217_run56Rows.map Grid.ofRows
private theorem box36647_13_gram217_run56_eq : (box36647_13_gram217_run48.bind (run row36647Orientation.signs 1 0x7065)) = box36647_13_gram217_run56 := by decide +kernel

private theorem box36647_13_gram217_run : box36647_13_gram213_right.bind (run row36647Orientation.signs 57 0x706576945074765470838073749280726072407260528742769170617651745140515021712082a942a67495a96498649254725471542154705470837492a4526052874250619541804182a642a681a686a481949164925472549154a45260524051502142a621a67495a16595646154a452) = box36647_13_gram217_run56 :=
  run_from_eq row36647Orientation.signs 8 49 0x706576945074765470838073749280726072407260528742769170617651745140515021712082a942a67495a96498649254725471542154705470837492a4526052874250619541804182a642a681a686a481949164925472549154a45260524051502142a621a67495a16595646154a452 box36647_13_gram217_run0_eq (run_from_eq row36647Orientation.signs 8 41 0x706576945074765470838073749280726072407260528742769170617651745140515021712082a942a67495a96498649254725471542154705470837492a4526052874250619541804182a642a681a686a481949164925472549154a45260524051 box36647_13_gram217_run8_eq (run_from_eq row36647Orientation.signs 8 33 0x706576945074765470838073749280726072407260528742769170617651745140515021712082a942a67495a96498649254725471542154705470837492a4526052874250619541804182a642a681a686a4 box36647_13_gram217_run16_eq (run_from_eq row36647Orientation.signs 8 25 0x706576945074765470838073749280726072407260528742769170617651745140515021712082a942a67495a96498649254725471542154705470837492a4526052 box36647_13_gram217_run24_eq (run_from_eq row36647Orientation.signs 8 17 0x706576945074765470838073749280726072407260528742769170617651745140515021712082a942a67495a96498649254 box36647_13_gram217_run32_eq (run_from_eq row36647Orientation.signs 8 9 0x70657694507476547083807374928072607240726052874276917061765174514051 box36647_13_gram217_run40_eq (run_from_eq row36647Orientation.signs 8 1 0x706576945074765470838073749280726072 box36647_13_gram217_run48_eq (box36647_13_gram217_run56_eq)))))))

def box36647_13_gram217 : Tree 11 := .close 57 0x706576945074765470838073749280726072407260528742769170617651745140515021712082a942a67495a96498649254725471542154705470837492a4526052874250619541804182a642a681a686a481949164925472549154a45260524051502142a621a67495a16595646154a452
private theorem box36647_13_gram217_checked : box36647_13_gram217.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram213_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram217_run (by decide +kernel)

def box36647_13_gram213 : Tree 11 := .split 11 0x42a6a45242a6a45242a6a45261524251426521544251 4 6 (-187858038704700) box36647_13_gram214 box36647_13_gram217
private theorem box36647_13_gram213_checked : box36647_13_gram213.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram212_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram213_run box36647_13_gram213_left_eq box36647_13_gram213_right_eq box36647_13_gram214_checked box36647_13_gram217_checked

private def box36647_13_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram212_right.bind (run row36647Orientation.signs 2 0x42512154))).map Grid.toRows)
private def box36647_13_gram218_run0 : Option (Grid 11) := box36647_13_gram218_run0Rows.map Grid.ofRows
private theorem box36647_13_gram218_run0_eq : (box36647_13_gram212_right.bind (run row36647Orientation.signs 2 0x42512154)) = box36647_13_gram218_run0 := by decide +kernel

private theorem box36647_13_gram218_run : box36647_13_gram212_right.bind (run row36647Orientation.signs 2 0x42512154) = box36647_13_gram218_run0 :=
  box36647_13_gram218_run0_eq

private def box36647_13_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram218_run0 0 0 4 6 (-187858038704700) false).map Grid.toRows)
private def box36647_13_gram218_left : Option (Grid 11) := box36647_13_gram218_leftRows.map Grid.ofRows
private theorem box36647_13_gram218_left_eq : splitChild? row36647Orientation.signs box36647_13_gram218_run0 0 0 4 6 (-187858038704700) false = box36647_13_gram218_left := by decide +kernel

private def box36647_13_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram218_run0 0 0 4 6 (-187858038704700) true).map Grid.toRows)
private def box36647_13_gram218_right : Option (Grid 11) := box36647_13_gram218_rightRows.map Grid.ofRows
private theorem box36647_13_gram218_right_eq : splitChild? row36647Orientation.signs box36647_13_gram218_run0 0 0 4 6 (-187858038704700) true = box36647_13_gram218_right := by decide +kernel

private def box36647_13_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram218_left.bind (run row36647Orientation.signs 8 0x986486a476549154a45242a67495a46586949564))).map Grid.toRows)
private def box36647_13_gram219_run0 : Option (Grid 11) := box36647_13_gram219_run0Rows.map Grid.ofRows
private theorem box36647_13_gram219_run0_eq : (box36647_13_gram218_left.bind (run row36647Orientation.signs 8 0x986486a476549154a45242a67495a46586949564)) = box36647_13_gram219_run0 := by decide +kernel

private def box36647_13_gram219_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram219_run0.bind (run row36647Orientation.signs 2 0x986486a4))).map Grid.toRows)
private def box36647_13_gram219_run8 : Option (Grid 11) := box36647_13_gram219_run8Rows.map Grid.ofRows
private theorem box36647_13_gram219_run8_eq : (box36647_13_gram219_run0.bind (run row36647Orientation.signs 2 0x986486a4)) = box36647_13_gram219_run8 := by decide +kernel

private theorem box36647_13_gram219_run : box36647_13_gram218_left.bind (run row36647Orientation.signs 10 0x986486a476549154a45242a67495a46586949564) = box36647_13_gram219_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x986486a476549154a45242a67495a46586949564 box36647_13_gram219_run0_eq (box36647_13_gram219_run8_eq)

private def box36647_13_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram219_run8 0 0 5 6 (95024492582794) false).map Grid.toRows)
private def box36647_13_gram219_left : Option (Grid 11) := box36647_13_gram219_leftRows.map Grid.ofRows
private theorem box36647_13_gram219_left_eq : splitChild? row36647Orientation.signs box36647_13_gram219_run8 0 0 5 6 (95024492582794) false = box36647_13_gram219_left := by decide +kernel

private def box36647_13_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram219_run8 0 0 5 6 (95024492582794) true).map Grid.toRows)
private def box36647_13_gram219_right : Option (Grid 11) := box36647_13_gram219_rightRows.map Grid.ofRows
private theorem box36647_13_gram219_right_eq : splitChild? row36647Orientation.signs box36647_13_gram219_run8 0 0 5 6 (95024492582794) true = box36647_13_gram219_right := by decide +kernel

private def box36647_13_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram219_left.bind (run row36647Orientation.signs 8 0x721072a5a76571657065769470837492807287427451712082a672a586a492547083a45260528742a791804181a982a672a591547154a742a9614051502142a67495a465a265a16571652165956461546152))).map Grid.toRows)
private def box36647_13_gram220_run0 : Option (Grid 11) := box36647_13_gram220_run0Rows.map Grid.ofRows
private theorem box36647_13_gram220_run0_eq : (box36647_13_gram219_left.bind (run row36647Orientation.signs 8 0x721072a5a76571657065769470837492807287427451712082a672a586a492547083a45260528742a791804181a982a672a591547154a742a9614051502142a67495a465a265a16571652165956461546152)) = box36647_13_gram220_run0 := by decide +kernel

private def box36647_13_gram220_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram220_run0.bind (run row36647Orientation.signs 8 0x721072a5a76571657065769470837492807287427451712082a672a586a492547083a45260528742a791804181a982a672a591547154a742a9614051502142a67495))).map Grid.toRows)
private def box36647_13_gram220_run8 : Option (Grid 11) := box36647_13_gram220_run8Rows.map Grid.ofRows
private theorem box36647_13_gram220_run8_eq : (box36647_13_gram220_run0.bind (run row36647Orientation.signs 8 0x721072a5a76571657065769470837492807287427451712082a672a586a492547083a45260528742a791804181a982a672a591547154a742a9614051502142a67495)) = box36647_13_gram220_run8 := by decide +kernel

private def box36647_13_gram220_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram220_run8.bind (run row36647Orientation.signs 8 0x721072a5a76571657065769470837492807287427451712082a672a586a492547083a45260528742a791804181a982a672a5))).map Grid.toRows)
private def box36647_13_gram220_run16 : Option (Grid 11) := box36647_13_gram220_run16Rows.map Grid.ofRows
private theorem box36647_13_gram220_run16_eq : (box36647_13_gram220_run8.bind (run row36647Orientation.signs 8 0x721072a5a76571657065769470837492807287427451712082a672a586a492547083a45260528742a791804181a982a672a5)) = box36647_13_gram220_run16 := by decide +kernel

private def box36647_13_gram220_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram220_run16.bind (run row36647Orientation.signs 8 0x721072a5a76571657065769470837492807287427451712082a672a586a492547083))).map Grid.toRows)
private def box36647_13_gram220_run24 : Option (Grid 11) := box36647_13_gram220_run24Rows.map Grid.ofRows
private theorem box36647_13_gram220_run24_eq : (box36647_13_gram220_run16.bind (run row36647Orientation.signs 8 0x721072a5a76571657065769470837492807287427451712082a672a586a492547083)) = box36647_13_gram220_run24 := by decide +kernel

private def box36647_13_gram220_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram220_run24.bind (run row36647Orientation.signs 8 0x721072a5a765716570657694708374928072))).map Grid.toRows)
private def box36647_13_gram220_run32 : Option (Grid 11) := box36647_13_gram220_run32Rows.map Grid.ofRows
private theorem box36647_13_gram220_run32_eq : (box36647_13_gram220_run24.bind (run row36647Orientation.signs 8 0x721072a5a765716570657694708374928072)) = box36647_13_gram220_run32 := by decide +kernel

private def box36647_13_gram220_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram220_run32.bind (run row36647Orientation.signs 1 0x7210))).map Grid.toRows)
private def box36647_13_gram220_run40 : Option (Grid 11) := box36647_13_gram220_run40Rows.map Grid.ofRows
private theorem box36647_13_gram220_run40_eq : (box36647_13_gram220_run32.bind (run row36647Orientation.signs 1 0x7210)) = box36647_13_gram220_run40 := by decide +kernel

private theorem box36647_13_gram220_run : box36647_13_gram219_left.bind (run row36647Orientation.signs 41 0x721072a5a76571657065769470837492807287427451712082a672a586a492547083a45260528742a791804181a982a672a591547154a742a9614051502142a67495a465a265a16571652165956461546152) = box36647_13_gram220_run40 :=
  run_from_eq row36647Orientation.signs 8 33 0x721072a5a76571657065769470837492807287427451712082a672a586a492547083a45260528742a791804181a982a672a591547154a742a9614051502142a67495a465a265a16571652165956461546152 box36647_13_gram220_run0_eq (run_from_eq row36647Orientation.signs 8 25 0x721072a5a76571657065769470837492807287427451712082a672a586a492547083a45260528742a791804181a982a672a591547154a742a9614051502142a67495 box36647_13_gram220_run8_eq (run_from_eq row36647Orientation.signs 8 17 0x721072a5a76571657065769470837492807287427451712082a672a586a492547083a45260528742a791804181a982a672a5 box36647_13_gram220_run16_eq (run_from_eq row36647Orientation.signs 8 9 0x721072a5a76571657065769470837492807287427451712082a672a586a492547083 box36647_13_gram220_run24_eq (run_from_eq row36647Orientation.signs 8 1 0x721072a5a765716570657694708374928072 box36647_13_gram220_run32_eq (box36647_13_gram220_run40_eq)))))

def box36647_13_gram220 : Tree 11 := .close 41 0x721072a5a76571657065769470837492807287427451712082a672a586a492547083a45260528742a791804181a982a672a591547154a742a9614051502142a67495a465a265a16571652165956461546152
private theorem box36647_13_gram220_checked : box36647_13_gram220.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram219_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram220_run (by decide +kernel)

private def box36647_13_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram219_right.bind (run row36647Orientation.signs 8 0x10844083807343824372807287428732706176513270712072a5a7657165706576947083749280726072874276917451712072a5a76571547083874270427691745140518041712081a972a59864708360528742a791a961506140518041502181a982a672a586a49254915471542154a4526052a742a9614051502142a67495a465a265a16571652165956461546152))).map Grid.toRows)
private def box36647_13_gram221_run0 : Option (Grid 11) := box36647_13_gram221_run0Rows.map Grid.ofRows
private theorem box36647_13_gram221_run0_eq : (box36647_13_gram219_right.bind (run row36647Orientation.signs 8 0x10844083807343824372807287428732706176513270712072a5a7657165706576947083749280726072874276917451712072a5a76571547083874270427691745140518041712081a972a59864708360528742a791a961506140518041502181a982a672a586a49254915471542154a4526052a742a9614051502142a67495a465a265a16571652165956461546152)) = box36647_13_gram221_run0 := by decide +kernel

private def box36647_13_gram221_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram221_run0.bind (run row36647Orientation.signs 8 0x10844083807343824372807287428732706176513270712072a5a7657165706576947083749280726072874276917451712072a5a76571547083874270427691745140518041712081a972a59864708360528742a791a961506140518041502181a982a672a586a49254915471542154a4526052a742a9614051502142a67495))).map Grid.toRows)
private def box36647_13_gram221_run8 : Option (Grid 11) := box36647_13_gram221_run8Rows.map Grid.ofRows
private theorem box36647_13_gram221_run8_eq : (box36647_13_gram221_run0.bind (run row36647Orientation.signs 8 0x10844083807343824372807287428732706176513270712072a5a7657165706576947083749280726072874276917451712072a5a76571547083874270427691745140518041712081a972a59864708360528742a791a961506140518041502181a982a672a586a49254915471542154a4526052a742a9614051502142a67495)) = box36647_13_gram221_run8 := by decide +kernel

private def box36647_13_gram221_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram221_run8.bind (run row36647Orientation.signs 8 0x10844083807343824372807287428732706176513270712072a5a7657165706576947083749280726072874276917451712072a5a76571547083874270427691745140518041712081a972a59864708360528742a791a961506140518041502181a982a672a586a49254915471542154))).map Grid.toRows)
private def box36647_13_gram221_run16 : Option (Grid 11) := box36647_13_gram221_run16Rows.map Grid.ofRows
private theorem box36647_13_gram221_run16_eq : (box36647_13_gram221_run8.bind (run row36647Orientation.signs 8 0x10844083807343824372807287428732706176513270712072a5a7657165706576947083749280726072874276917451712072a5a76571547083874270427691745140518041712081a972a59864708360528742a791a961506140518041502181a982a672a586a49254915471542154)) = box36647_13_gram221_run16 := by decide +kernel

private def box36647_13_gram221_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram221_run16.bind (run row36647Orientation.signs 8 0x10844083807343824372807287428732706176513270712072a5a7657165706576947083749280726072874276917451712072a5a76571547083874270427691745140518041712081a972a59864708360528742a791a9615061405180415021))).map Grid.toRows)
private def box36647_13_gram221_run24 : Option (Grid 11) := box36647_13_gram221_run24Rows.map Grid.ofRows
private theorem box36647_13_gram221_run24_eq : (box36647_13_gram221_run16.bind (run row36647Orientation.signs 8 0x10844083807343824372807287428732706176513270712072a5a7657165706576947083749280726072874276917451712072a5a76571547083874270427691745140518041712081a972a59864708360528742a791a9615061405180415021)) = box36647_13_gram221_run24 := by decide +kernel

private def box36647_13_gram221_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram221_run24.bind (run row36647Orientation.signs 8 0x10844083807343824372807287428732706176513270712072a5a7657165706576947083749280726072874276917451712072a5a76571547083874270427691745140518041712081a972a598647083))).map Grid.toRows)
private def box36647_13_gram221_run32 : Option (Grid 11) := box36647_13_gram221_run32Rows.map Grid.ofRows
private theorem box36647_13_gram221_run32_eq : (box36647_13_gram221_run24.bind (run row36647Orientation.signs 8 0x10844083807343824372807287428732706176513270712072a5a7657165706576947083749280726072874276917451712072a5a76571547083874270427691745140518041712081a972a598647083)) = box36647_13_gram221_run32 := by decide +kernel

private def box36647_13_gram221_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram221_run32.bind (run row36647Orientation.signs 8 0x10844083807343824372807287428732706176513270712072a5a7657165706576947083749280726072874276917451712072a5a76571547083874270427691))).map Grid.toRows)
private def box36647_13_gram221_run40 : Option (Grid 11) := box36647_13_gram221_run40Rows.map Grid.ofRows
private theorem box36647_13_gram221_run40_eq : (box36647_13_gram221_run32.bind (run row36647Orientation.signs 8 0x10844083807343824372807287428732706176513270712072a5a7657165706576947083749280726072874276917451712072a5a76571547083874270427691)) = box36647_13_gram221_run40 := by decide +kernel

private def box36647_13_gram221_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram221_run40.bind (run row36647Orientation.signs 8 0x10844083807343824372807287428732706176513270712072a5a7657165706576947083749280726072874276917451))).map Grid.toRows)
private def box36647_13_gram221_run48 : Option (Grid 11) := box36647_13_gram221_run48Rows.map Grid.ofRows
private theorem box36647_13_gram221_run48_eq : (box36647_13_gram221_run40.bind (run row36647Orientation.signs 8 0x10844083807343824372807287428732706176513270712072a5a7657165706576947083749280726072874276917451)) = box36647_13_gram221_run48 := by decide +kernel

private def box36647_13_gram221_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram221_run48.bind (run row36647Orientation.signs 8 0x10844083807343824372807287428732706176513270712072a5a76571657065))).map Grid.toRows)
private def box36647_13_gram221_run56 : Option (Grid 11) := box36647_13_gram221_run56Rows.map Grid.ofRows
private theorem box36647_13_gram221_run56_eq : (box36647_13_gram221_run48.bind (run row36647Orientation.signs 8 0x10844083807343824372807287428732706176513270712072a5a76571657065)) = box36647_13_gram221_run56 := by decide +kernel

private def box36647_13_gram221_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram221_run56.bind (run row36647Orientation.signs 8 0x10844083807343824372807287428732))).map Grid.toRows)
private def box36647_13_gram221_run64 : Option (Grid 11) := box36647_13_gram221_run64Rows.map Grid.ofRows
private theorem box36647_13_gram221_run64_eq : (box36647_13_gram221_run56.bind (run row36647Orientation.signs 8 0x10844083807343824372807287428732)) = box36647_13_gram221_run64 := by decide +kernel

private theorem box36647_13_gram221_run : box36647_13_gram219_right.bind (run row36647Orientation.signs 72 0x10844083807343824372807287428732706176513270712072a5a7657165706576947083749280726072874276917451712072a5a76571547083874270427691745140518041712081a972a59864708360528742a791a961506140518041502181a982a672a586a49254915471542154a4526052a742a9614051502142a67495a465a265a16571652165956461546152) = box36647_13_gram221_run64 :=
  run_from_eq row36647Orientation.signs 8 64 0x10844083807343824372807287428732706176513270712072a5a7657165706576947083749280726072874276917451712072a5a76571547083874270427691745140518041712081a972a59864708360528742a791a961506140518041502181a982a672a586a49254915471542154a4526052a742a9614051502142a67495a465a265a16571652165956461546152 box36647_13_gram221_run0_eq (run_from_eq row36647Orientation.signs 8 56 0x10844083807343824372807287428732706176513270712072a5a7657165706576947083749280726072874276917451712072a5a76571547083874270427691745140518041712081a972a59864708360528742a791a961506140518041502181a982a672a586a49254915471542154a4526052a742a9614051502142a67495 box36647_13_gram221_run8_eq (run_from_eq row36647Orientation.signs 8 48 0x10844083807343824372807287428732706176513270712072a5a7657165706576947083749280726072874276917451712072a5a76571547083874270427691745140518041712081a972a59864708360528742a791a961506140518041502181a982a672a586a49254915471542154 box36647_13_gram221_run16_eq (run_from_eq row36647Orientation.signs 8 40 0x10844083807343824372807287428732706176513270712072a5a7657165706576947083749280726072874276917451712072a5a76571547083874270427691745140518041712081a972a59864708360528742a791a9615061405180415021 box36647_13_gram221_run24_eq (run_from_eq row36647Orientation.signs 8 32 0x10844083807343824372807287428732706176513270712072a5a7657165706576947083749280726072874276917451712072a5a76571547083874270427691745140518041712081a972a598647083 box36647_13_gram221_run32_eq (run_from_eq row36647Orientation.signs 8 24 0x10844083807343824372807287428732706176513270712072a5a7657165706576947083749280726072874276917451712072a5a76571547083874270427691 box36647_13_gram221_run40_eq (run_from_eq row36647Orientation.signs 8 16 0x10844083807343824372807287428732706176513270712072a5a7657165706576947083749280726072874276917451 box36647_13_gram221_run48_eq (run_from_eq row36647Orientation.signs 8 8 0x10844083807343824372807287428732706176513270712072a5a76571657065 box36647_13_gram221_run56_eq (box36647_13_gram221_run64_eq))))))))

def box36647_13_gram221 : Tree 11 := .close 72 0x10844083807343824372807287428732706176513270712072a5a7657165706576947083749280726072874276917451712072a5a76571547083874270427691745140518041712081a972a59864708360528742a791a961506140518041502181a982a672a586a49254915471542154a4526052a742a9614051502142a67495a465a265a16571652165956461546152
private theorem box36647_13_gram221_checked : box36647_13_gram221.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram219_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram221_run (by decide +kernel)

def box36647_13_gram219 : Tree 11 := .split 10 0x986486a476549154a45242a67495a46586949564 5 6 (95024492582794) box36647_13_gram220 box36647_13_gram221
private theorem box36647_13_gram219_checked : box36647_13_gram219.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram218_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram219_run box36647_13_gram219_left_eq box36647_13_gram219_right_eq box36647_13_gram220_checked box36647_13_gram221_checked

private def box36647_13_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram218_right.bind (run row36647Orientation.signs 4 0x5462654242a6a465))).map Grid.toRows)
private def box36647_13_gram222_run0 : Option (Grid 11) := box36647_13_gram222_run0Rows.map Grid.ofRows
private theorem box36647_13_gram222_run0_eq : (box36647_13_gram218_right.bind (run row36647Orientation.signs 4 0x5462654242a6a465)) = box36647_13_gram222_run0 := by decide +kernel

private theorem box36647_13_gram222_run : box36647_13_gram218_right.bind (run row36647Orientation.signs 4 0x5462654242a6a465) = box36647_13_gram222_run0 :=
  box36647_13_gram222_run0_eq

def box36647_13_gram222 : Tree 11 := .close 4 0x5462654242a6a465
private theorem box36647_13_gram222_checked : box36647_13_gram222.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram218_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram222_run (by decide +kernel)

def box36647_13_gram218 : Tree 11 := .split 2 0x42512154 4 6 (-187858038704700) box36647_13_gram219 box36647_13_gram222
private theorem box36647_13_gram218_checked : box36647_13_gram218.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram212_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram218_run box36647_13_gram218_left_eq box36647_13_gram218_right_eq box36647_13_gram219_checked box36647_13_gram222_checked

def box36647_13_gram212 : Tree 11 := .split 10 0x42a6a452425142a621a661949154a465a2659564 4 5 (64079977208826) box36647_13_gram213 box36647_13_gram218
private theorem box36647_13_gram212_checked : box36647_13_gram212.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram200_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram212_run box36647_13_gram212_left_eq box36647_13_gram212_right_eq box36647_13_gram213_checked box36647_13_gram218_checked

def box36647_13_gram200 : Tree 11 := .split 1 0x21a6 5 6 (88835589508000) box36647_13_gram201 box36647_13_gram212
theorem box36647_13_gram200_checked : box36647_13_gram200.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram176_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram200_run box36647_13_gram200_left_eq box36647_13_gram200_right_eq box36647_13_gram201_checked box36647_13_gram212_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
