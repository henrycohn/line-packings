module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12107Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12107Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12107 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12107_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12107Pattern row12107Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box12107_0_start : Option (Grid 12) := box12107_0_startRows.map Grid.ofRows
private theorem box12107_0_start_eq : (some (angleStart row12107Pattern row12107Cuts (203787883138514, 204157319045446))) = box12107_0_start := by decide +kernel

private def box12107_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_0_start.bind (run row12107Orientation.signs 20 0x403121304310321092b6b296403121303210b3a792b6b29643912130321092b6b296619491742130))).map Grid.toRows)
private def box12107_0_gram0_run0 : Option (Grid 12) := box12107_0_gram0_run0Rows.map Grid.ofRows
private theorem box12107_0_gram0_run0_eq : (box12107_0_start.bind (run row12107Orientation.signs 20 0x403121304310321092b6b296403121303210b3a792b6b29643912130321092b6b296619491742130)) = box12107_0_gram0_run0 := by decide +kernel

private theorem box12107_0_gram0_run : box12107_0_start.bind (run row12107Orientation.signs 20 0x403121304310321092b6b296403121303210b3a792b6b29643912130321092b6b296619491742130) = box12107_0_gram0_run0 :=
  box12107_0_gram0_run0_eq

private def box12107_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_0_gram0_run0 0 0 4 8 (122479484826298) false).map Grid.toRows)
private def box12107_0_gram0_left : Option (Grid 12) := box12107_0_gram0_leftRows.map Grid.ofRows
private theorem box12107_0_gram0_left_eq : splitChild? row12107Orientation.signs box12107_0_gram0_run0 0 0 4 8 (122479484826298) false = box12107_0_gram0_left := by decide +kernel

private def box12107_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_0_gram0_run0 0 0 4 8 (122479484826298) true).map Grid.toRows)
private def box12107_0_gram0_right : Option (Grid 12) := box12107_0_gram0_rightRows.map Grid.ofRows
private theorem box12107_0_gram0_right_eq : splitChild? row12107Orientation.signs box12107_0_gram0_run0 0 0 4 8 (122479484826298) true = box12107_0_gram0_right := by decide +kernel

private def box12107_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_0_gram0_left.bind (run row12107Orientation.signs 12 0x932121303210219792b6b296927193417230708440314310))).map Grid.toRows)
private def box12107_0_gram1_run0 : Option (Grid 12) := box12107_0_gram1_run0Rows.map Grid.ofRows
private theorem box12107_0_gram1_run0_eq : (box12107_0_gram0_left.bind (run row12107Orientation.signs 12 0x932121303210219792b6b296927193417230708440314310)) = box12107_0_gram1_run0 := by decide +kernel

private theorem box12107_0_gram1_run : box12107_0_gram0_left.bind (run row12107Orientation.signs 12 0x932121303210219792b6b296927193417230708440314310) = box12107_0_gram1_run0 :=
  box12107_0_gram1_run0_eq

def box12107_0_gram1 : Tree 12 := .close 12 0x932121303210219792b6b296927193417230708440314310
private theorem box12107_0_gram1_checked : box12107_0_gram1.checkToFrom row12107Orientation.signs (fun _ => false) box12107_0_gram0_left = true :=
  Tree.checkToFrom_close_eq box12107_0_gram1_run (by decide +kernel)

private def box12107_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_0_gram0_right.bind (run row12107Orientation.signs 7 0x40314310b098904140314310b4a8))).map Grid.toRows)
private def box12107_0_gram2_run0 : Option (Grid 12) := box12107_0_gram2_run0Rows.map Grid.ofRows
private theorem box12107_0_gram2_run0_eq : (box12107_0_gram0_right.bind (run row12107Orientation.signs 7 0x40314310b098904140314310b4a8)) = box12107_0_gram2_run0 := by decide +kernel

private theorem box12107_0_gram2_run : box12107_0_gram0_right.bind (run row12107Orientation.signs 7 0x40314310b098904140314310b4a8) = box12107_0_gram2_run0 :=
  box12107_0_gram2_run0_eq

private def box12107_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_0_gram2_run0 0 0 4 11 (-132784531065427) false).map Grid.toRows)
private def box12107_0_gram2_left : Option (Grid 12) := box12107_0_gram2_leftRows.map Grid.ofRows
private theorem box12107_0_gram2_left_eq : splitChild? row12107Orientation.signs box12107_0_gram2_run0 0 0 4 11 (-132784531065427) false = box12107_0_gram2_left := by decide +kernel

private def box12107_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_0_gram2_run0 0 0 4 11 (-132784531065427) true).map Grid.toRows)
private def box12107_0_gram2_right : Option (Grid 12) := box12107_0_gram2_rightRows.map Grid.ofRows
private theorem box12107_0_gram2_right_eq : splitChild? row12107Orientation.signs box12107_0_gram2_run0 0 0 4 11 (-132784531065427) true = box12107_0_gram2_right := by decide +kernel

private def box12107_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_0_gram2_left.bind (run row12107Orientation.signs 13 0x4031431040314310403143104031439142969174a96474ba64b9))).map Grid.toRows)
private def box12107_0_gram3_run0 : Option (Grid 12) := box12107_0_gram3_run0Rows.map Grid.ofRows
private theorem box12107_0_gram3_run0_eq : (box12107_0_gram2_left.bind (run row12107Orientation.signs 13 0x4031431040314310403143104031439142969174a96474ba64b9)) = box12107_0_gram3_run0 := by decide +kernel

private theorem box12107_0_gram3_run : box12107_0_gram2_left.bind (run row12107Orientation.signs 13 0x4031431040314310403143104031439142969174a96474ba64b9) = box12107_0_gram3_run0 :=
  box12107_0_gram3_run0_eq

private def box12107_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_0_gram3_run0 0 0 4 8 (163318401935872) false).map Grid.toRows)
private def box12107_0_gram3_left : Option (Grid 12) := box12107_0_gram3_leftRows.map Grid.ofRows
private theorem box12107_0_gram3_left_eq : splitChild? row12107Orientation.signs box12107_0_gram3_run0 0 0 4 8 (163318401935872) false = box12107_0_gram3_left := by decide +kernel

private def box12107_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_0_gram3_run0 0 0 4 8 (163318401935872) true).map Grid.toRows)
private def box12107_0_gram3_right : Option (Grid 12) := box12107_0_gram3_rightRows.map Grid.ofRows
private theorem box12107_0_gram3_right_eq : splitChild? row12107Orientation.signs box12107_0_gram3_run0 0 0 4 8 (163318401935872) true = box12107_0_gram3_right := by decide +kernel

private def box12107_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_0_gram3_left.bind (run row12107Orientation.signs 2 0x87946084))).map Grid.toRows)
private def box12107_0_gram4_run0 : Option (Grid 12) := box12107_0_gram4_run0Rows.map Grid.ofRows
private theorem box12107_0_gram4_run0_eq : (box12107_0_gram3_left.bind (run row12107Orientation.signs 2 0x87946084)) = box12107_0_gram4_run0 := by decide +kernel

private theorem box12107_0_gram4_run : box12107_0_gram3_left.bind (run row12107Orientation.signs 2 0x87946084) = box12107_0_gram4_run0 :=
  box12107_0_gram4_run0_eq

private def box12107_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_0_gram4_run0 0 0 4 11 (-168470925055437) false).map Grid.toRows)
private def box12107_0_gram4_left : Option (Grid 12) := box12107_0_gram4_leftRows.map Grid.ofRows
private theorem box12107_0_gram4_left_eq : splitChild? row12107Orientation.signs box12107_0_gram4_run0 0 0 4 11 (-168470925055437) false = box12107_0_gram4_left := by decide +kernel

private def box12107_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_0_gram4_run0 0 0 4 11 (-168470925055437) true).map Grid.toRows)
private def box12107_0_gram4_right : Option (Grid 12) := box12107_0_gram4_rightRows.map Grid.ofRows
private theorem box12107_0_gram4_right_eq : splitChild? row12107Orientation.signs box12107_0_gram4_run0 0 0 4 11 (-168470925055437) true = box12107_0_gram4_right := by decide +kernel

private def box12107_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_0_gram4_left.bind (run row12107Orientation.signs 28 0x81b6b896b196819661a486948674a174917487438143439176419321864021306120321074ba64b961b976a9a197219772b6a9b476b4b194))).map Grid.toRows)
private def box12107_0_gram5_run0 : Option (Grid 12) := box12107_0_gram5_run0Rows.map Grid.ofRows
private theorem box12107_0_gram5_run0_eq : (box12107_0_gram4_left.bind (run row12107Orientation.signs 28 0x81b6b896b196819661a486948674a174917487438143439176419321864021306120321074ba64b961b976a9a197219772b6a9b476b4b194)) = box12107_0_gram5_run0 := by decide +kernel

private theorem box12107_0_gram5_run : box12107_0_gram4_left.bind (run row12107Orientation.signs 28 0x81b6b896b196819661a486948674a174917487438143439176419321864021306120321074ba64b961b976a9a197219772b6a9b476b4b194) = box12107_0_gram5_run0 :=
  box12107_0_gram5_run0_eq

def box12107_0_gram5 : Tree 12 := .close 28 0x81b6b896b196819661a486948674a174917487438143439176419321864021306120321074ba64b961b976a9a197219772b6a9b476b4b194
private theorem box12107_0_gram5_checked : box12107_0_gram5.checkToFrom row12107Orientation.signs (fun _ => false) box12107_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box12107_0_gram5_run (by decide +kernel)

private def box12107_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_0_gram4_right.bind (run row12107Orientation.signs 9 0x80b4b0a4a064a073704374ba64b9a3b7b384))).map Grid.toRows)
private def box12107_0_gram6_run0 : Option (Grid 12) := box12107_0_gram6_run0Rows.map Grid.ofRows
private theorem box12107_0_gram6_run0_eq : (box12107_0_gram4_right.bind (run row12107Orientation.signs 9 0x80b4b0a4a064a073704374ba64b9a3b7b384)) = box12107_0_gram6_run0 := by decide +kernel

private theorem box12107_0_gram6_run : box12107_0_gram4_right.bind (run row12107Orientation.signs 9 0x80b4b0a4a064a073704374ba64b9a3b7b384) = box12107_0_gram6_run0 :=
  box12107_0_gram6_run0_eq

def box12107_0_gram6 : Tree 12 := .close 9 0x80b4b0a4a064a073704374ba64b9a3b7b384
private theorem box12107_0_gram6_checked : box12107_0_gram6.checkToFrom row12107Orientation.signs (fun _ => false) box12107_0_gram4_right = true :=
  Tree.checkToFrom_close_eq box12107_0_gram6_run (by decide +kernel)

def box12107_0_gram4 : Tree 12 := .split 2 0x87946084 4 11 (-168470925055437) box12107_0_gram5 box12107_0_gram6
private theorem box12107_0_gram4_checked : box12107_0_gram4.checkToFrom row12107Orientation.signs (fun _ => false) box12107_0_gram3_left = true :=
  Tree.checkToFrom_split_eq box12107_0_gram4_run box12107_0_gram4_left_eq box12107_0_gram4_right_eq box12107_0_gram5_checked box12107_0_gram6_checked

private def box12107_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_0_gram3_right.bind (run row12107Orientation.signs 32 0x7254548050b875a860a4b054548087ba50b8a085a864b0545480864050b860a4b05450b8a085a864b0545480864050b860a4b054421050b8b054934140315480431050b8a074b0544031431050b8a0858794a864b0544031548086404310))).map Grid.toRows)
private def box12107_0_gram7_run0 : Option (Grid 12) := box12107_0_gram7_run0Rows.map Grid.ofRows
private theorem box12107_0_gram7_run0_eq : (box12107_0_gram3_right.bind (run row12107Orientation.signs 32 0x7254548050b875a860a4b054548087ba50b8a085a864b0545480864050b860a4b05450b8a085a864b0545480864050b860a4b054421050b8b054934140315480431050b8a074b0544031431050b8a0858794a864b0544031548086404310)) = box12107_0_gram7_run0 := by decide +kernel

private def box12107_0_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_0_gram7_run0.bind (run row12107Orientation.signs 15 0x7254548050b875a860a4b054548087ba50b8a085a864b0545480864050b8))).map Grid.toRows)
private def box12107_0_gram7_run32 : Option (Grid 12) := box12107_0_gram7_run32Rows.map Grid.ofRows
private theorem box12107_0_gram7_run32_eq : (box12107_0_gram7_run0.bind (run row12107Orientation.signs 15 0x7254548050b875a860a4b054548087ba50b8a085a864b0545480864050b8)) = box12107_0_gram7_run32 := by decide +kernel

private theorem box12107_0_gram7_run : box12107_0_gram3_right.bind (run row12107Orientation.signs 47 0x7254548050b875a860a4b054548087ba50b8a085a864b0545480864050b860a4b05450b8a085a864b0545480864050b860a4b054421050b8b054934140315480431050b8a074b0544031431050b8a0858794a864b0544031548086404310) = box12107_0_gram7_run32 :=
  run_from_eq row12107Orientation.signs 32 15 0x7254548050b875a860a4b054548087ba50b8a085a864b0545480864050b860a4b05450b8a085a864b0545480864050b860a4b054421050b8b054934140315480431050b8a074b0544031431050b8a0858794a864b0544031548086404310 box12107_0_gram7_run0_eq (box12107_0_gram7_run32_eq)

private def box12107_0_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_0_gram7_run32 0 0 4 11 (-168470925055437) false).map Grid.toRows)
private def box12107_0_gram7_left : Option (Grid 12) := box12107_0_gram7_leftRows.map Grid.ofRows
private theorem box12107_0_gram7_left_eq : splitChild? row12107Orientation.signs box12107_0_gram7_run32 0 0 4 11 (-168470925055437) false = box12107_0_gram7_left := by decide +kernel

private def box12107_0_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_0_gram7_run32 0 0 4 11 (-168470925055437) true).map Grid.toRows)
private def box12107_0_gram7_right : Option (Grid 12) := box12107_0_gram7_rightRows.map Grid.ofRows
private theorem box12107_0_gram7_right_eq : splitChild? row12107Orientation.signs box12107_0_gram7_run32 0 0 4 11 (-168470925055437) true = box12107_0_gram7_right := by decide +kernel

private def box12107_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_0_gram7_left.bind (run row12107Orientation.signs 19 0x408686948674849343917641932121306120321074ba64b961b976a9219772b6a9b476b4b194))).map Grid.toRows)
private def box12107_0_gram8_run0 : Option (Grid 12) := box12107_0_gram8_run0Rows.map Grid.ofRows
private theorem box12107_0_gram8_run0_eq : (box12107_0_gram7_left.bind (run row12107Orientation.signs 19 0x408686948674849343917641932121306120321074ba64b961b976a9219772b6a9b476b4b194)) = box12107_0_gram8_run0 := by decide +kernel

private theorem box12107_0_gram8_run : box12107_0_gram7_left.bind (run row12107Orientation.signs 19 0x408686948674849343917641932121306120321074ba64b961b976a9219772b6a9b476b4b194) = box12107_0_gram8_run0 :=
  box12107_0_gram8_run0_eq

def box12107_0_gram8 : Tree 12 := .close 19 0x408686948674849343917641932121306120321074ba64b961b976a9219772b6a9b476b4b194
private theorem box12107_0_gram8_checked : box12107_0_gram8.checkToFrom row12107Orientation.signs (fun _ => false) box12107_0_gram7_left = true :=
  Tree.checkToFrom_close_eq box12107_0_gram8_run (by decide +kernel)

private def box12107_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_0_gram7_right.bind (run row12107Orientation.signs 12 0x706470546054704350626052654074ba54ba64b950b8b054))).map Grid.toRows)
private def box12107_0_gram9_run0 : Option (Grid 12) := box12107_0_gram9_run0Rows.map Grid.ofRows
private theorem box12107_0_gram9_run0_eq : (box12107_0_gram7_right.bind (run row12107Orientation.signs 12 0x706470546054704350626052654074ba54ba64b950b8b054)) = box12107_0_gram9_run0 := by decide +kernel

private theorem box12107_0_gram9_run : box12107_0_gram7_right.bind (run row12107Orientation.signs 12 0x706470546054704350626052654074ba54ba64b950b8b054) = box12107_0_gram9_run0 :=
  box12107_0_gram9_run0_eq

def box12107_0_gram9 : Tree 12 := .close 12 0x706470546054704350626052654074ba54ba64b950b8b054
private theorem box12107_0_gram9_checked : box12107_0_gram9.checkToFrom row12107Orientation.signs (fun _ => false) box12107_0_gram7_right = true :=
  Tree.checkToFrom_close_eq box12107_0_gram9_run (by decide +kernel)

def box12107_0_gram7 : Tree 12 := .split 47 0x7254548050b875a860a4b054548087ba50b8a085a864b0545480864050b860a4b05450b8a085a864b0545480864050b860a4b054421050b8b054934140315480431050b8a074b0544031431050b8a0858794a864b0544031548086404310 4 11 (-168470925055437) box12107_0_gram8 box12107_0_gram9
private theorem box12107_0_gram7_checked : box12107_0_gram7.checkToFrom row12107Orientation.signs (fun _ => false) box12107_0_gram3_right = true :=
  Tree.checkToFrom_split_eq box12107_0_gram7_run box12107_0_gram7_left_eq box12107_0_gram7_right_eq box12107_0_gram8_checked box12107_0_gram9_checked

def box12107_0_gram3 : Tree 12 := .split 13 0x4031431040314310403143104031439142969174a96474ba64b9 4 8 (163318401935872) box12107_0_gram4 box12107_0_gram7
private theorem box12107_0_gram3_checked : box12107_0_gram3.checkToFrom row12107Orientation.signs (fun _ => false) box12107_0_gram2_left = true :=
  Tree.checkToFrom_split_eq box12107_0_gram3_run box12107_0_gram3_left_eq box12107_0_gram3_right_eq box12107_0_gram4_checked box12107_0_gram7_checked

private def box12107_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_0_gram2_right.bind (run row12107Orientation.signs 10 0x70647043439174ba76b49174b48084ba74bab084))).map Grid.toRows)
private def box12107_0_gram10_run0 : Option (Grid 12) := box12107_0_gram10_run0Rows.map Grid.ofRows
private theorem box12107_0_gram10_run0_eq : (box12107_0_gram2_right.bind (run row12107Orientation.signs 10 0x70647043439174ba76b49174b48084ba74bab084)) = box12107_0_gram10_run0 := by decide +kernel

private theorem box12107_0_gram10_run : box12107_0_gram2_right.bind (run row12107Orientation.signs 10 0x70647043439174ba76b49174b48084ba74bab084) = box12107_0_gram10_run0 :=
  box12107_0_gram10_run0_eq

def box12107_0_gram10 : Tree 12 := .close 10 0x70647043439174ba76b49174b48084ba74bab084
private theorem box12107_0_gram10_checked : box12107_0_gram10.checkToFrom row12107Orientation.signs (fun _ => false) box12107_0_gram2_right = true :=
  Tree.checkToFrom_close_eq box12107_0_gram10_run (by decide +kernel)

def box12107_0_gram2 : Tree 12 := .split 7 0x40314310b098904140314310b4a8 4 11 (-132784531065427) box12107_0_gram3 box12107_0_gram10
private theorem box12107_0_gram2_checked : box12107_0_gram2.checkToFrom row12107Orientation.signs (fun _ => false) box12107_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box12107_0_gram2_run box12107_0_gram2_left_eq box12107_0_gram2_right_eq box12107_0_gram3_checked box12107_0_gram10_checked

def box12107_0_gram0 : Tree 12 := .split 20 0x403121304310321092b6b296403121303210b3a792b6b29643912130321092b6b296619491742130 4 8 (122479484826298) box12107_0_gram1 box12107_0_gram2
private theorem box12107_0_gram0_checked : box12107_0_gram0.checkToFrom row12107Orientation.signs (fun _ => false) box12107_0_start = true :=
  Tree.checkToFrom_split_eq box12107_0_gram0_run box12107_0_gram0_left_eq box12107_0_gram0_right_eq box12107_0_gram1_checked box12107_0_gram2_checked

def box12107_0 : CoherenceTree 12 := .box box12107_0_gram0

theorem box12107_0_checked : box12107_0.withAngles row12107Pattern row12107Orientation.signs row12107Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12107Pattern) (s := row12107Orientation.signs) (cuts := row12107Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box12107_0_gram0)
    box12107_0_start_eq box12107_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
