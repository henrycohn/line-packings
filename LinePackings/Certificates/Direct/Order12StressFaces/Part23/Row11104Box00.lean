module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11104 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11104_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11104Pattern row11104Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box11104_0_start : Option (Grid 12) := box11104_0_startRows.map Grid.ofRows
private theorem box11104_0_start_eq : (some (angleStart row11104Pattern row11104Cuts (203787883138514, 204157319045446))) = box11104_0_start := by decide +kernel

private def box11104_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_0_start.bind (run row11104Orientation.signs 4 0x321091a7a197a7b9))).map Grid.toRows)
private def box11104_0_gram0_run0 : Option (Grid 12) := box11104_0_gram0_run0Rows.map Grid.ofRows
private theorem box11104_0_gram0_run0_eq : (box11104_0_start.bind (run row11104Orientation.signs 4 0x321091a7a197a7b9)) = box11104_0_gram0_run0 := by decide +kernel

private theorem box11104_0_gram0_run : box11104_0_start.bind (run row11104Orientation.signs 4 0x321091a7a197a7b9) = box11104_0_gram0_run0 :=
  box11104_0_gram0_run0_eq

private def box11104_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_0_gram0_run0 0 0 3 6 (108883598559678) false).map Grid.toRows)
private def box11104_0_gram0_left : Option (Grid 12) := box11104_0_gram0_leftRows.map Grid.ofRows
private theorem box11104_0_gram0_left_eq : splitChild? row11104Orientation.signs box11104_0_gram0_run0 0 0 3 6 (108883598559678) false = box11104_0_gram0_left := by decide +kernel

private def box11104_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_0_gram0_run0 0 0 3 6 (108883598559678) true).map Grid.toRows)
private def box11104_0_gram0_right : Option (Grid 12) := box11104_0_gram0_rightRows.map Grid.ofRows
private theorem box11104_0_gram0_right_eq : splitChild? row11104Orientation.signs box11104_0_gram0_run0 0 0 3 6 (108883598559678) true = box11104_0_gram0_right := by decide +kernel

private theorem box11104_0_gram1_run : box11104_0_gram0_left.bind (run row11104Orientation.signs 0 0x0) = box11104_0_gram0_left :=
  run_from_zero row11104Orientation.signs 0 box11104_0_gram0_left

private def box11104_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_0_gram0_left 0 0 3 4 (98629372087334) false).map Grid.toRows)
private def box11104_0_gram1_left : Option (Grid 12) := box11104_0_gram1_leftRows.map Grid.ofRows
private theorem box11104_0_gram1_left_eq : splitChild? row11104Orientation.signs box11104_0_gram0_left 0 0 3 4 (98629372087334) false = box11104_0_gram1_left := by decide +kernel

private def box11104_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_0_gram0_left 0 0 3 4 (98629372087334) true).map Grid.toRows)
private def box11104_0_gram1_right : Option (Grid 12) := box11104_0_gram1_rightRows.map Grid.ofRows
private theorem box11104_0_gram1_right_eq : splitChild? row11104Orientation.signs box11104_0_gram0_left 0 0 3 4 (98629372087334) true = box11104_0_gram1_right := by decide +kernel

private theorem box11104_0_gram2_run : box11104_0_gram1_left.bind (run row11104Orientation.signs 0 0x0) = box11104_0_gram1_left :=
  run_from_zero row11104Orientation.signs 0 box11104_0_gram1_left

private def box11104_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_0_gram1_left 0 0 3 6 (61246738316794) false).map Grid.toRows)
private def box11104_0_gram2_left : Option (Grid 12) := box11104_0_gram2_leftRows.map Grid.ofRows
private theorem box11104_0_gram2_left_eq : splitChild? row11104Orientation.signs box11104_0_gram1_left 0 0 3 6 (61246738316794) false = box11104_0_gram2_left := by decide +kernel

private def box11104_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_0_gram1_left 0 0 3 6 (61246738316794) true).map Grid.toRows)
private def box11104_0_gram2_right : Option (Grid 12) := box11104_0_gram2_rightRows.map Grid.ofRows
private theorem box11104_0_gram2_right_eq : splitChild? row11104Orientation.signs box11104_0_gram1_left 0 0 3 6 (61246738316794) true = box11104_0_gram2_right := by decide +kernel

private def box11104_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_0_gram2_left.bind (run row11104Orientation.signs 2 0x90319364))).map Grid.toRows)
private def box11104_0_gram3_run0 : Option (Grid 12) := box11104_0_gram3_run0Rows.map Grid.ofRows
private theorem box11104_0_gram3_run0_eq : (box11104_0_gram2_left.bind (run row11104Orientation.signs 2 0x90319364)) = box11104_0_gram3_run0 := by decide +kernel

private theorem box11104_0_gram3_run : box11104_0_gram2_left.bind (run row11104Orientation.signs 2 0x90319364) = box11104_0_gram3_run0 :=
  box11104_0_gram3_run0_eq

private def box11104_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_0_gram3_run0 0 0 3 4 (56119625080622) false).map Grid.toRows)
private def box11104_0_gram3_left : Option (Grid 12) := box11104_0_gram3_leftRows.map Grid.ofRows
private theorem box11104_0_gram3_left_eq : splitChild? row11104Orientation.signs box11104_0_gram3_run0 0 0 3 4 (56119625080622) false = box11104_0_gram3_left := by decide +kernel

private def box11104_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_0_gram3_run0 0 0 3 4 (56119625080622) true).map Grid.toRows)
private def box11104_0_gram3_right : Option (Grid 12) := box11104_0_gram3_rightRows.map Grid.ofRows
private theorem box11104_0_gram3_right_eq : splitChild? row11104Orientation.signs box11104_0_gram3_run0 0 0 3 4 (56119625080622) true = box11104_0_gram3_right := by decide +kernel

private def box11104_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_0_gram3_left.bind (run row11104Orientation.signs 32 0x95a7216375612130321075ba2163321021303210216375312130321051a4b58454635163216365322130321021632130321021632130321021632130321021633240214081434031))).map Grid.toRows)
private def box11104_0_gram4_run0 : Option (Grid 12) := box11104_0_gram4_run0Rows.map Grid.ofRows
private theorem box11104_0_gram4_run0_eq : (box11104_0_gram3_left.bind (run row11104Orientation.signs 32 0x95a7216375612130321075ba2163321021303210216375312130321051a4b58454635163216365322130321021632130321021632130321021632130321021633240214081434031)) = box11104_0_gram4_run0 := by decide +kernel

private def box11104_0_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_0_gram4_run0.bind (run row11104Orientation.signs 4 0x95a7216375612130))).map Grid.toRows)
private def box11104_0_gram4_run32 : Option (Grid 12) := box11104_0_gram4_run32Rows.map Grid.ofRows
private theorem box11104_0_gram4_run32_eq : (box11104_0_gram4_run0.bind (run row11104Orientation.signs 4 0x95a7216375612130)) = box11104_0_gram4_run32 := by decide +kernel

private theorem box11104_0_gram4_run : box11104_0_gram3_left.bind (run row11104Orientation.signs 36 0x95a7216375612130321075ba2163321021303210216375312130321051a4b58454635163216365322130321021632130321021632130321021632130321021633240214081434031) = box11104_0_gram4_run32 :=
  run_from_eq row11104Orientation.signs 32 4 0x95a7216375612130321075ba2163321021303210216375312130321051a4b58454635163216365322130321021632130321021632130321021632130321021633240214081434031 box11104_0_gram4_run0_eq (box11104_0_gram4_run32_eq)

private def box11104_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_0_gram4_run32 0 0 3 6 (37428308195352) false).map Grid.toRows)
private def box11104_0_gram4_left : Option (Grid 12) := box11104_0_gram4_leftRows.map Grid.ofRows
private theorem box11104_0_gram4_left_eq : splitChild? row11104Orientation.signs box11104_0_gram4_run32 0 0 3 6 (37428308195352) false = box11104_0_gram4_left := by decide +kernel

private def box11104_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_0_gram4_run32 0 0 3 6 (37428308195352) true).map Grid.toRows)
private def box11104_0_gram4_right : Option (Grid 12) := box11104_0_gram4_rightRows.map Grid.ofRows
private theorem box11104_0_gram4_right_eq : splitChild? row11104Orientation.signs box11104_0_gram4_run32 0 0 3 6 (37428308195352) true = box11104_0_gram4_right := by decide +kernel

private def box11104_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_0_gram4_left.bind (run row11104Orientation.signs 25 0xa17575a451a4a764a15454635163a653753265327432a3717261213032105496a39493646173746372634263216365323210))).map Grid.toRows)
private def box11104_0_gram5_run0 : Option (Grid 12) := box11104_0_gram5_run0Rows.map Grid.ofRows
private theorem box11104_0_gram5_run0_eq : (box11104_0_gram4_left.bind (run row11104Orientation.signs 25 0xa17575a451a4a764a15454635163a653753265327432a3717261213032105496a39493646173746372634263216365323210)) = box11104_0_gram5_run0 := by decide +kernel

private theorem box11104_0_gram5_run : box11104_0_gram4_left.bind (run row11104Orientation.signs 25 0xa17575a451a4a764a15454635163a653753265327432a3717261213032105496a39493646173746372634263216365323210) = box11104_0_gram5_run0 :=
  box11104_0_gram5_run0_eq

def box11104_0_gram5 : Tree 12 := .close 25 0xa17575a451a4a764a15454635163a653753265327432a3717261213032105496a39493646173746372634263216365323210
private theorem box11104_0_gram5_checked : box11104_0_gram5.checkToFrom row11104Orientation.signs (fun _ => false) box11104_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box11104_0_gram5_run (by decide +kernel)

private def box11104_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_0_gram4_right.bind (run row11104Orientation.signs 18 0x108551a4a15454323210549642a5546321636532a2712130321072635163216321303210))).map Grid.toRows)
private def box11104_0_gram6_run0 : Option (Grid 12) := box11104_0_gram6_run0Rows.map Grid.ofRows
private theorem box11104_0_gram6_run0_eq : (box11104_0_gram4_right.bind (run row11104Orientation.signs 18 0x108551a4a15454323210549642a5546321636532a2712130321072635163216321303210)) = box11104_0_gram6_run0 := by decide +kernel

private theorem box11104_0_gram6_run : box11104_0_gram4_right.bind (run row11104Orientation.signs 18 0x108551a4a15454323210549642a5546321636532a2712130321072635163216321303210) = box11104_0_gram6_run0 :=
  box11104_0_gram6_run0_eq

def box11104_0_gram6 : Tree 12 := .close 18 0x108551a4a15454323210549642a5546321636532a2712130321072635163216321303210
private theorem box11104_0_gram6_checked : box11104_0_gram6.checkToFrom row11104Orientation.signs (fun _ => false) box11104_0_gram4_right = true :=
  Tree.checkToFrom_close_eq box11104_0_gram6_run (by decide +kernel)

def box11104_0_gram4 : Tree 12 := .split 36 0x95a7216375612130321075ba2163321021303210216375312130321051a4b58454635163216365322130321021632130321021632130321021632130321021633240214081434031 3 6 (37428308195352) box11104_0_gram5 box11104_0_gram6
private theorem box11104_0_gram4_checked : box11104_0_gram4.checkToFrom row11104Orientation.signs (fun _ => false) box11104_0_gram3_left = true :=
  Tree.checkToFrom_split_eq box11104_0_gram4_run box11104_0_gram4_left_eq box11104_0_gram4_right_eq box11104_0_gram5_checked box11104_0_gram6_checked

private def box11104_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_0_gram3_right.bind (run row11104Orientation.signs 17 0xa352a342a27172612130a37621a4a653a2536532a3403240a097a341a04190414031))).map Grid.toRows)
private def box11104_0_gram7_run0 : Option (Grid 12) := box11104_0_gram7_run0Rows.map Grid.ofRows
private theorem box11104_0_gram7_run0_eq : (box11104_0_gram3_right.bind (run row11104Orientation.signs 17 0xa352a342a27172612130a37621a4a653a2536532a3403240a097a341a04190414031)) = box11104_0_gram7_run0 := by decide +kernel

private theorem box11104_0_gram7_run : box11104_0_gram3_right.bind (run row11104Orientation.signs 17 0xa352a342a27172612130a37621a4a653a2536532a3403240a097a341a04190414031) = box11104_0_gram7_run0 :=
  box11104_0_gram7_run0_eq

def box11104_0_gram7 : Tree 12 := .close 17 0xa352a342a27172612130a37621a4a653a2536532a3403240a097a341a04190414031
private theorem box11104_0_gram7_checked : box11104_0_gram7.checkToFrom row11104Orientation.signs (fun _ => false) box11104_0_gram3_right = true :=
  Tree.checkToFrom_close_eq box11104_0_gram7_run (by decide +kernel)

def box11104_0_gram3 : Tree 12 := .split 2 0x90319364 3 4 (56119625080622) box11104_0_gram4 box11104_0_gram7
private theorem box11104_0_gram3_checked : box11104_0_gram3.checkToFrom row11104Orientation.signs (fun _ => false) box11104_0_gram2_left = true :=
  Tree.checkToFrom_split_eq box11104_0_gram3_run box11104_0_gram3_left_eq box11104_0_gram3_right_eq box11104_0_gram4_checked box11104_0_gram7_checked

private theorem box11104_0_gram8_run : box11104_0_gram2_right.bind (run row11104Orientation.signs 0 0x0) = box11104_0_gram2_right :=
  run_from_zero row11104Orientation.signs 0 box11104_0_gram2_right

private def box11104_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_0_gram2_right 0 0 3 4 (56119625080622) false).map Grid.toRows)
private def box11104_0_gram8_left : Option (Grid 12) := box11104_0_gram8_leftRows.map Grid.ofRows
private theorem box11104_0_gram8_left_eq : splitChild? row11104Orientation.signs box11104_0_gram2_right 0 0 3 4 (56119625080622) false = box11104_0_gram8_left := by decide +kernel

private def box11104_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_0_gram2_right 0 0 3 4 (56119625080622) true).map Grid.toRows)
private def box11104_0_gram8_right : Option (Grid 12) := box11104_0_gram8_rightRows.map Grid.ofRows
private theorem box11104_0_gram8_right_eq : splitChild? row11104Orientation.signs box11104_0_gram2_right 0 0 3 4 (56119625080622) true = box11104_0_gram8_right := by decide +kernel

private def box11104_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_0_gram8_left.bind (run row11104Orientation.signs 2 0x32404031))).map Grid.toRows)
private def box11104_0_gram9_run0 : Option (Grid 12) := box11104_0_gram9_run0Rows.map Grid.ofRows
private theorem box11104_0_gram9_run0_eq : (box11104_0_gram8_left.bind (run row11104Orientation.signs 2 0x32404031)) = box11104_0_gram9_run0 := by decide +kernel

private theorem box11104_0_gram9_run : box11104_0_gram8_left.bind (run row11104Orientation.signs 2 0x32404031) = box11104_0_gram9_run0 :=
  box11104_0_gram9_run0_eq

private def box11104_0_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_0_gram9_run0 0 0 3 6 (85065168438236) false).map Grid.toRows)
private def box11104_0_gram9_left : Option (Grid 12) := box11104_0_gram9_leftRows.map Grid.ofRows
private theorem box11104_0_gram9_left_eq : splitChild? row11104Orientation.signs box11104_0_gram9_run0 0 0 3 6 (85065168438236) false = box11104_0_gram9_left := by decide +kernel

private def box11104_0_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_0_gram9_run0 0 0 3 6 (85065168438236) true).map Grid.toRows)
private def box11104_0_gram9_right : Option (Grid 12) := box11104_0_gram9_rightRows.map Grid.ofRows
private theorem box11104_0_gram9_right_eq : splitChild? row11104Orientation.signs box11104_0_gram9_run0 0 0 3 6 (85065168438236) true = box11104_0_gram9_right := by decide +kernel

private def box11104_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_0_gram9_left.bind (run row11104Orientation.signs 1 0x7263))).map Grid.toRows)
private def box11104_0_gram10_run0 : Option (Grid 12) := box11104_0_gram10_run0Rows.map Grid.ofRows
private theorem box11104_0_gram10_run0_eq : (box11104_0_gram9_left.bind (run row11104Orientation.signs 1 0x7263)) = box11104_0_gram10_run0 := by decide +kernel

private theorem box11104_0_gram10_run : box11104_0_gram9_left.bind (run row11104Orientation.signs 1 0x7263) = box11104_0_gram10_run0 :=
  box11104_0_gram10_run0_eq

private def box11104_0_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_0_gram10_run0 0 0 3 4 (34864751577266) false).map Grid.toRows)
private def box11104_0_gram10_left : Option (Grid 12) := box11104_0_gram10_leftRows.map Grid.ofRows
private theorem box11104_0_gram10_left_eq : splitChild? row11104Orientation.signs box11104_0_gram10_run0 0 0 3 4 (34864751577266) false = box11104_0_gram10_left := by decide +kernel

private def box11104_0_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_0_gram10_run0 0 0 3 4 (34864751577266) true).map Grid.toRows)
private def box11104_0_gram10_right : Option (Grid 12) := box11104_0_gram10_rightRows.map Grid.ofRows
private theorem box11104_0_gram10_right_eq : splitChild? row11104Orientation.signs box11104_0_gram10_run0 0 0 3 4 (34864751577266) true = box11104_0_gram10_right := by decide +kernel

private def box11104_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_0_gram10_left.bind (run row11104Orientation.signs 29 0xa25454a35463a243a361539895a7a376a17575a451a4a674a7647563746354637432756151a472637562653232409364548351636543a3414031))).map Grid.toRows)
private def box11104_0_gram11_run0 : Option (Grid 12) := box11104_0_gram11_run0Rows.map Grid.ofRows
private theorem box11104_0_gram11_run0_eq : (box11104_0_gram10_left.bind (run row11104Orientation.signs 29 0xa25454a35463a243a361539895a7a376a17575a451a4a674a7647563746354637432756151a472637562653232409364548351636543a3414031)) = box11104_0_gram11_run0 := by decide +kernel

private theorem box11104_0_gram11_run : box11104_0_gram10_left.bind (run row11104Orientation.signs 29 0xa25454a35463a243a361539895a7a376a17575a451a4a674a7647563746354637432756151a472637562653232409364548351636543a3414031) = box11104_0_gram11_run0 :=
  box11104_0_gram11_run0_eq

def box11104_0_gram11 : Tree 12 := .close 29 0xa25454a35463a243a361539895a7a376a17575a451a4a674a7647563746354637432756151a472637562653232409364548351636543a3414031
private theorem box11104_0_gram11_checked : box11104_0_gram11.checkToFrom row11104Orientation.signs (fun _ => false) box11104_0_gram10_left = true :=
  Tree.checkToFrom_close_eq box11104_0_gram11_run (by decide +kernel)

private def box11104_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_0_gram10_right.bind (run row11104Orientation.signs 7 0xa2737263a253a2433240a3414031))).map Grid.toRows)
private def box11104_0_gram12_run0 : Option (Grid 12) := box11104_0_gram12_run0Rows.map Grid.ofRows
private theorem box11104_0_gram12_run0_eq : (box11104_0_gram10_right.bind (run row11104Orientation.signs 7 0xa2737263a253a2433240a3414031)) = box11104_0_gram12_run0 := by decide +kernel

private theorem box11104_0_gram12_run : box11104_0_gram10_right.bind (run row11104Orientation.signs 7 0xa2737263a253a2433240a3414031) = box11104_0_gram12_run0 :=
  box11104_0_gram12_run0_eq

def box11104_0_gram12 : Tree 12 := .close 7 0xa2737263a253a2433240a3414031
private theorem box11104_0_gram12_checked : box11104_0_gram12.checkToFrom row11104Orientation.signs (fun _ => false) box11104_0_gram10_right = true :=
  Tree.checkToFrom_close_eq box11104_0_gram12_run (by decide +kernel)

def box11104_0_gram10 : Tree 12 := .split 1 0x7263 3 4 (34864751577266) box11104_0_gram11 box11104_0_gram12
private theorem box11104_0_gram10_checked : box11104_0_gram10.checkToFrom row11104Orientation.signs (fun _ => false) box11104_0_gram9_left = true :=
  Tree.checkToFrom_split_eq box11104_0_gram10_run box11104_0_gram10_left_eq box11104_0_gram10_right_eq box11104_0_gram11_checked box11104_0_gram12_checked

private def box11104_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_0_gram9_right.bind (run row11104Orientation.signs 1 0x7263))).map Grid.toRows)
private def box11104_0_gram13_run0 : Option (Grid 12) := box11104_0_gram13_run0Rows.map Grid.ofRows
private theorem box11104_0_gram13_run0_eq : (box11104_0_gram9_right.bind (run row11104Orientation.signs 1 0x7263)) = box11104_0_gram13_run0 := by decide +kernel

private theorem box11104_0_gram13_run : box11104_0_gram9_right.bind (run row11104Orientation.signs 1 0x7263) = box11104_0_gram13_run0 :=
  box11104_0_gram13_run0_eq

private def box11104_0_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_0_gram13_run0 0 0 3 4 (34864751577266) false).map Grid.toRows)
private def box11104_0_gram13_left : Option (Grid 12) := box11104_0_gram13_leftRows.map Grid.ofRows
private theorem box11104_0_gram13_left_eq : splitChild? row11104Orientation.signs box11104_0_gram13_run0 0 0 3 4 (34864751577266) false = box11104_0_gram13_left := by decide +kernel

private def box11104_0_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_0_gram13_run0 0 0 3 4 (34864751577266) true).map Grid.toRows)
private def box11104_0_gram13_right : Option (Grid 12) := box11104_0_gram13_rightRows.map Grid.ofRows
private theorem box11104_0_gram13_right_eq : splitChild? row11104Orientation.signs box11104_0_gram13_run0 0 0 3 4 (34864751577266) true = box11104_0_gram13_right := by decide +kernel

private def box11104_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_0_gram13_left.bind (run row11104Orientation.signs 16 0x637575a454a375637562653254323240a376a6745483746365437432a3414031))).map Grid.toRows)
private def box11104_0_gram14_run0 : Option (Grid 12) := box11104_0_gram14_run0Rows.map Grid.ofRows
private theorem box11104_0_gram14_run0_eq : (box11104_0_gram13_left.bind (run row11104Orientation.signs 16 0x637575a454a375637562653254323240a376a6745483746365437432a3414031)) = box11104_0_gram14_run0 := by decide +kernel

private theorem box11104_0_gram14_run : box11104_0_gram13_left.bind (run row11104Orientation.signs 16 0x637575a454a375637562653254323240a376a6745483746365437432a3414031) = box11104_0_gram14_run0 :=
  box11104_0_gram14_run0_eq

def box11104_0_gram14 : Tree 12 := .close 16 0x637575a454a375637562653254323240a376a6745483746365437432a3414031
private theorem box11104_0_gram14_checked : box11104_0_gram14.checkToFrom row11104Orientation.signs (fun _ => false) box11104_0_gram13_left = true :=
  Tree.checkToFrom_close_eq box11104_0_gram14_run (by decide +kernel)

private def box11104_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_0_gram13_right.bind (run row11104Orientation.signs 10 0xa253a2433240a376a67474637432a34140313240))).map Grid.toRows)
private def box11104_0_gram15_run0 : Option (Grid 12) := box11104_0_gram15_run0Rows.map Grid.ofRows
private theorem box11104_0_gram15_run0_eq : (box11104_0_gram13_right.bind (run row11104Orientation.signs 10 0xa253a2433240a376a67474637432a34140313240)) = box11104_0_gram15_run0 := by decide +kernel

private theorem box11104_0_gram15_run : box11104_0_gram13_right.bind (run row11104Orientation.signs 10 0xa253a2433240a376a67474637432a34140313240) = box11104_0_gram15_run0 :=
  box11104_0_gram15_run0_eq

def box11104_0_gram15 : Tree 12 := .close 10 0xa253a2433240a376a67474637432a34140313240
private theorem box11104_0_gram15_checked : box11104_0_gram15.checkToFrom row11104Orientation.signs (fun _ => false) box11104_0_gram13_right = true :=
  Tree.checkToFrom_close_eq box11104_0_gram15_run (by decide +kernel)

def box11104_0_gram13 : Tree 12 := .split 1 0x7263 3 4 (34864751577266) box11104_0_gram14 box11104_0_gram15
private theorem box11104_0_gram13_checked : box11104_0_gram13.checkToFrom row11104Orientation.signs (fun _ => false) box11104_0_gram9_right = true :=
  Tree.checkToFrom_split_eq box11104_0_gram13_run box11104_0_gram13_left_eq box11104_0_gram13_right_eq box11104_0_gram14_checked box11104_0_gram15_checked

def box11104_0_gram9 : Tree 12 := .split 2 0x32404031 3 6 (85065168438236) box11104_0_gram10 box11104_0_gram13
private theorem box11104_0_gram9_checked : box11104_0_gram9.checkToFrom row11104Orientation.signs (fun _ => false) box11104_0_gram8_left = true :=
  Tree.checkToFrom_split_eq box11104_0_gram9_run box11104_0_gram9_left_eq box11104_0_gram9_right_eq box11104_0_gram10_checked box11104_0_gram13_checked

private def box11104_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_0_gram8_right.bind (run row11104Orientation.signs 7 0x42a5a273726354323240a3414031))).map Grid.toRows)
private def box11104_0_gram16_run0 : Option (Grid 12) := box11104_0_gram16_run0Rows.map Grid.ofRows
private theorem box11104_0_gram16_run0_eq : (box11104_0_gram8_right.bind (run row11104Orientation.signs 7 0x42a5a273726354323240a3414031)) = box11104_0_gram16_run0 := by decide +kernel

private theorem box11104_0_gram16_run : box11104_0_gram8_right.bind (run row11104Orientation.signs 7 0x42a5a273726354323240a3414031) = box11104_0_gram16_run0 :=
  box11104_0_gram16_run0_eq

def box11104_0_gram16 : Tree 12 := .close 7 0x42a5a273726354323240a3414031
private theorem box11104_0_gram16_checked : box11104_0_gram16.checkToFrom row11104Orientation.signs (fun _ => false) box11104_0_gram8_right = true :=
  Tree.checkToFrom_close_eq box11104_0_gram16_run (by decide +kernel)

def box11104_0_gram8 : Tree 12 := .split 0 0x0 3 4 (56119625080622) box11104_0_gram9 box11104_0_gram16
private theorem box11104_0_gram8_checked : box11104_0_gram8.checkToFrom row11104Orientation.signs (fun _ => false) box11104_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box11104_0_gram8_run box11104_0_gram8_left_eq box11104_0_gram8_right_eq box11104_0_gram9_checked box11104_0_gram16_checked

def box11104_0_gram2 : Tree 12 := .split 0 0x0 3 6 (61246738316794) box11104_0_gram3 box11104_0_gram8
private theorem box11104_0_gram2_checked : box11104_0_gram2.checkToFrom row11104Orientation.signs (fun _ => false) box11104_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box11104_0_gram2_run box11104_0_gram2_left_eq box11104_0_gram2_right_eq box11104_0_gram3_checked box11104_0_gram8_checked

private def box11104_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_0_gram1_right.bind (run row11104Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11104_0_gram17_run0 : Option (Grid 12) := box11104_0_gram17_run0Rows.map Grid.ofRows
private theorem box11104_0_gram17_run0_eq : (box11104_0_gram1_right.bind (run row11104Orientation.signs 1 0x3041)) = box11104_0_gram17_run0 := by decide +kernel

private theorem box11104_0_gram17_run : box11104_0_gram1_right.bind (run row11104Orientation.signs 1 0x3041) = box11104_0_gram17_run0 :=
  box11104_0_gram17_run0_eq

def box11104_0_gram17 : Tree 12 := .close 1 0x3041
private theorem box11104_0_gram17_checked : box11104_0_gram17.checkToFrom row11104Orientation.signs (fun _ => false) box11104_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box11104_0_gram17_run (by decide +kernel)

def box11104_0_gram1 : Tree 12 := .split 0 0x0 3 4 (98629372087334) box11104_0_gram2 box11104_0_gram17
private theorem box11104_0_gram1_checked : box11104_0_gram1.checkToFrom row11104Orientation.signs (fun _ => false) box11104_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box11104_0_gram1_run box11104_0_gram1_left_eq box11104_0_gram1_right_eq box11104_0_gram2_checked box11104_0_gram17_checked

private theorem box11104_0_gram18_run : box11104_0_gram0_right.bind (run row11104Orientation.signs 0 0x0) = box11104_0_gram0_right :=
  run_from_zero row11104Orientation.signs 0 box11104_0_gram0_right

private def box11104_0_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_0_gram0_right 0 0 3 4 (73215840669136) false).map Grid.toRows)
private def box11104_0_gram18_left : Option (Grid 12) := box11104_0_gram18_leftRows.map Grid.ofRows
private theorem box11104_0_gram18_left_eq : splitChild? row11104Orientation.signs box11104_0_gram0_right 0 0 3 4 (73215840669136) false = box11104_0_gram18_left := by decide +kernel

private def box11104_0_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_0_gram0_right 0 0 3 4 (73215840669136) true).map Grid.toRows)
private def box11104_0_gram18_right : Option (Grid 12) := box11104_0_gram18_rightRows.map Grid.ofRows
private theorem box11104_0_gram18_right_eq : splitChild? row11104Orientation.signs box11104_0_gram0_right 0 0 3 4 (73215840669136) true = box11104_0_gram18_right := by decide +kernel

private theorem box11104_0_gram19_run : box11104_0_gram18_left.bind (run row11104Orientation.signs 0 0x0) = box11104_0_gram18_left :=
  run_from_zero row11104Orientation.signs 0 box11104_0_gram18_left

private def box11104_0_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_0_gram18_left 0 0 3 6 (145308349847471) false).map Grid.toRows)
private def box11104_0_gram19_left : Option (Grid 12) := box11104_0_gram19_leftRows.map Grid.ofRows
private theorem box11104_0_gram19_left_eq : splitChild? row11104Orientation.signs box11104_0_gram18_left 0 0 3 6 (145308349847471) false = box11104_0_gram19_left := by decide +kernel

private def box11104_0_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_0_gram18_left 0 0 3 6 (145308349847471) true).map Grid.toRows)
private def box11104_0_gram19_right : Option (Grid 12) := box11104_0_gram19_rightRows.map Grid.ofRows
private theorem box11104_0_gram19_right_eq : splitChild? row11104Orientation.signs box11104_0_gram18_left 0 0 3 6 (145308349847471) true = box11104_0_gram19_right := by decide +kernel

private theorem box11104_0_gram20_run : box11104_0_gram19_left.bind (run row11104Orientation.signs 0 0x0) = box11104_0_gram19_left :=
  run_from_zero row11104Orientation.signs 0 box11104_0_gram19_left

private def box11104_0_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_0_gram19_left 0 0 3 4 (43412859371523) false).map Grid.toRows)
private def box11104_0_gram20_left : Option (Grid 12) := box11104_0_gram20_leftRows.map Grid.ofRows
private theorem box11104_0_gram20_left_eq : splitChild? row11104Orientation.signs box11104_0_gram19_left 0 0 3 4 (43412859371523) false = box11104_0_gram20_left := by decide +kernel

private def box11104_0_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_0_gram19_left 0 0 3 4 (43412859371523) true).map Grid.toRows)
private def box11104_0_gram20_right : Option (Grid 12) := box11104_0_gram20_rightRows.map Grid.ofRows
private theorem box11104_0_gram20_right_eq : splitChild? row11104Orientation.signs box11104_0_gram19_left 0 0 3 4 (43412859371523) true = box11104_0_gram20_right := by decide +kernel

private def box11104_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_0_gram20_left.bind (run row11104Orientation.signs 9 0x74327263654354323240b3989364a3414031))).map Grid.toRows)
private def box11104_0_gram21_run0 : Option (Grid 12) := box11104_0_gram21_run0Rows.map Grid.ofRows
private theorem box11104_0_gram21_run0_eq : (box11104_0_gram20_left.bind (run row11104Orientation.signs 9 0x74327263654354323240b3989364a3414031)) = box11104_0_gram21_run0 := by decide +kernel

private theorem box11104_0_gram21_run : box11104_0_gram20_left.bind (run row11104Orientation.signs 9 0x74327263654354323240b3989364a3414031) = box11104_0_gram21_run0 :=
  box11104_0_gram21_run0_eq

private def box11104_0_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_0_gram21_run0 0 0 3 6 (127095974203574) false).map Grid.toRows)
private def box11104_0_gram21_left : Option (Grid 12) := box11104_0_gram21_leftRows.map Grid.ofRows
private theorem box11104_0_gram21_left_eq : splitChild? row11104Orientation.signs box11104_0_gram21_run0 0 0 3 6 (127095974203574) false = box11104_0_gram21_left := by decide +kernel

private def box11104_0_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_0_gram21_run0 0 0 3 6 (127095974203574) true).map Grid.toRows)
private def box11104_0_gram21_right : Option (Grid 12) := box11104_0_gram21_rightRows.map Grid.ofRows
private theorem box11104_0_gram21_right_eq : splitChild? row11104Orientation.signs box11104_0_gram21_run0 0 0 3 6 (127095974203574) true = box11104_0_gram21_right := by decide +kernel

private def box11104_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_0_gram21_left.bind (run row11104Orientation.signs 17 0x3120327672a575a4a25454a3a763a643a243a397a376a67475637463546375626532))).map Grid.toRows)
private def box11104_0_gram22_run0 : Option (Grid 12) := box11104_0_gram22_run0Rows.map Grid.ofRows
private theorem box11104_0_gram22_run0_eq : (box11104_0_gram21_left.bind (run row11104Orientation.signs 17 0x3120327672a575a4a25454a3a763a643a243a397a376a67475637463546375626532)) = box11104_0_gram22_run0 := by decide +kernel

private theorem box11104_0_gram22_run : box11104_0_gram21_left.bind (run row11104Orientation.signs 17 0x3120327672a575a4a25454a3a763a643a243a397a376a67475637463546375626532) = box11104_0_gram22_run0 :=
  box11104_0_gram22_run0_eq

def box11104_0_gram22 : Tree 12 := .close 17 0x3120327672a575a4a25454a3a763a643a243a397a376a67475637463546375626532
private theorem box11104_0_gram22_checked : box11104_0_gram22.checkToFrom row11104Orientation.signs (fun _ => false) box11104_0_gram21_left = true :=
  Tree.checkToFrom_close_eq box11104_0_gram22_run (by decide +kernel)

private def box11104_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_0_gram21_right.bind (run row11104Orientation.signs 11 0xb36565b3b673b563b6536532b398b39793643264b673))).map Grid.toRows)
private def box11104_0_gram23_run0 : Option (Grid 12) := box11104_0_gram23_run0Rows.map Grid.ofRows
private theorem box11104_0_gram23_run0_eq : (box11104_0_gram21_right.bind (run row11104Orientation.signs 11 0xb36565b3b673b563b6536532b398b39793643264b673)) = box11104_0_gram23_run0 := by decide +kernel

private theorem box11104_0_gram23_run : box11104_0_gram21_right.bind (run row11104Orientation.signs 11 0xb36565b3b673b563b6536532b398b39793643264b673) = box11104_0_gram23_run0 :=
  box11104_0_gram23_run0_eq

def box11104_0_gram23 : Tree 12 := .close 11 0xb36565b3b673b563b6536532b398b39793643264b673
private theorem box11104_0_gram23_checked : box11104_0_gram23.checkToFrom row11104Orientation.signs (fun _ => false) box11104_0_gram21_right = true :=
  Tree.checkToFrom_close_eq box11104_0_gram23_run (by decide +kernel)

def box11104_0_gram21 : Tree 12 := .split 9 0x74327263654354323240b3989364a3414031 3 6 (127095974203574) box11104_0_gram22 box11104_0_gram23
private theorem box11104_0_gram21_checked : box11104_0_gram21.checkToFrom row11104Orientation.signs (fun _ => false) box11104_0_gram20_left = true :=
  Tree.checkToFrom_split_eq box11104_0_gram21_run box11104_0_gram21_left_eq box11104_0_gram21_right_eq box11104_0_gram22_checked box11104_0_gram23_checked

private def box11104_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_0_gram20_right.bind (run row11104Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11104_0_gram24_run0 : Option (Grid 12) := box11104_0_gram24_run0Rows.map Grid.ofRows
private theorem box11104_0_gram24_run0_eq : (box11104_0_gram20_right.bind (run row11104Orientation.signs 3 0x432032644031)) = box11104_0_gram24_run0 := by decide +kernel

private theorem box11104_0_gram24_run : box11104_0_gram20_right.bind (run row11104Orientation.signs 3 0x432032644031) = box11104_0_gram24_run0 :=
  box11104_0_gram24_run0_eq

def box11104_0_gram24 : Tree 12 := .close 3 0x432032644031
private theorem box11104_0_gram24_checked : box11104_0_gram24.checkToFrom row11104Orientation.signs (fun _ => false) box11104_0_gram20_right = true :=
  Tree.checkToFrom_close_eq box11104_0_gram24_run (by decide +kernel)

def box11104_0_gram20 : Tree 12 := .split 0 0x0 3 4 (43412859371523) box11104_0_gram21 box11104_0_gram24
private theorem box11104_0_gram20_checked : box11104_0_gram20.checkToFrom row11104Orientation.signs (fun _ => false) box11104_0_gram19_left = true :=
  Tree.checkToFrom_split_eq box11104_0_gram20_run box11104_0_gram20_left_eq box11104_0_gram20_right_eq box11104_0_gram21_checked box11104_0_gram24_checked

private def box11104_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_0_gram19_right.bind (run row11104Orientation.signs 4 0x946393b8b3979364))).map Grid.toRows)
private def box11104_0_gram25_run0 : Option (Grid 12) := box11104_0_gram25_run0Rows.map Grid.ofRows
private theorem box11104_0_gram25_run0_eq : (box11104_0_gram19_right.bind (run row11104Orientation.signs 4 0x946393b8b3979364)) = box11104_0_gram25_run0 := by decide +kernel

private theorem box11104_0_gram25_run : box11104_0_gram19_right.bind (run row11104Orientation.signs 4 0x946393b8b3979364) = box11104_0_gram25_run0 :=
  box11104_0_gram25_run0_eq

def box11104_0_gram25 : Tree 12 := .close 4 0x946393b8b3979364
private theorem box11104_0_gram25_checked : box11104_0_gram25.checkToFrom row11104Orientation.signs (fun _ => false) box11104_0_gram19_right = true :=
  Tree.checkToFrom_close_eq box11104_0_gram25_run (by decide +kernel)

def box11104_0_gram19 : Tree 12 := .split 0 0x0 3 6 (145308349847471) box11104_0_gram20 box11104_0_gram25
private theorem box11104_0_gram19_checked : box11104_0_gram19.checkToFrom row11104Orientation.signs (fun _ => false) box11104_0_gram18_left = true :=
  Tree.checkToFrom_split_eq box11104_0_gram19_run box11104_0_gram19_left_eq box11104_0_gram19_right_eq box11104_0_gram20_checked box11104_0_gram25_checked

private def box11104_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_0_gram18_right.bind (run row11104Orientation.signs 2 0x94639341))).map Grid.toRows)
private def box11104_0_gram26_run0 : Option (Grid 12) := box11104_0_gram26_run0Rows.map Grid.ofRows
private theorem box11104_0_gram26_run0_eq : (box11104_0_gram18_right.bind (run row11104Orientation.signs 2 0x94639341)) = box11104_0_gram26_run0 := by decide +kernel

private theorem box11104_0_gram26_run : box11104_0_gram18_right.bind (run row11104Orientation.signs 2 0x94639341) = box11104_0_gram26_run0 :=
  box11104_0_gram26_run0_eq

def box11104_0_gram26 : Tree 12 := .close 2 0x94639341
private theorem box11104_0_gram26_checked : box11104_0_gram26.checkToFrom row11104Orientation.signs (fun _ => false) box11104_0_gram18_right = true :=
  Tree.checkToFrom_close_eq box11104_0_gram26_run (by decide +kernel)

def box11104_0_gram18 : Tree 12 := .split 0 0x0 3 4 (73215840669136) box11104_0_gram19 box11104_0_gram26
private theorem box11104_0_gram18_checked : box11104_0_gram18.checkToFrom row11104Orientation.signs (fun _ => false) box11104_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box11104_0_gram18_run box11104_0_gram18_left_eq box11104_0_gram18_right_eq box11104_0_gram19_checked box11104_0_gram26_checked

def box11104_0_gram0 : Tree 12 := .split 4 0x321091a7a197a7b9 3 6 (108883598559678) box11104_0_gram1 box11104_0_gram18
private theorem box11104_0_gram0_checked : box11104_0_gram0.checkToFrom row11104Orientation.signs (fun _ => false) box11104_0_start = true :=
  Tree.checkToFrom_split_eq box11104_0_gram0_run box11104_0_gram0_left_eq box11104_0_gram0_right_eq box11104_0_gram1_checked box11104_0_gram18_checked

def box11104_0 : CoherenceTree 12 := .box box11104_0_gram0

theorem box11104_0_checked : box11104_0.withAngles row11104Pattern row11104Orientation.signs row11104Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11104Pattern) (s := row11104Orientation.signs) (cuts := row11104Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box11104_0_gram0)
    box11104_0_start_eq box11104_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
