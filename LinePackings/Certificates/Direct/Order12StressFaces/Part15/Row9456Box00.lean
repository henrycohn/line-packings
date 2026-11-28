module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9456Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9456Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 9456 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box9456_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row9456Pattern row9456Cuts (203787883138514, 204526754952379)))).map Grid.toRows)
private def box9456_0_start : Option (Grid 12) := box9456_0_startRows.map Grid.ofRows
private theorem box9456_0_start_eq : (some (angleStart row9456Pattern row9456Cuts (203787883138514, 204526754952379))) = box9456_0_start := by decide +kernel

private def box9456_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_0_start.bind (run row9456Orientation.signs 22 0x4031438043103210217440314380214072304310708340314380431087934031438093877294967490839042))).map Grid.toRows)
private def box9456_0_gram0_run0 : Option (Grid 12) := box9456_0_gram0_run0Rows.map Grid.ofRows
private theorem box9456_0_gram0_run0_eq : (box9456_0_start.bind (run row9456Orientation.signs 22 0x4031438043103210217440314380214072304310708340314380431087934031438093877294967490839042)) = box9456_0_gram0_run0 := by decide +kernel

private theorem box9456_0_gram0_run : box9456_0_start.bind (run row9456Orientation.signs 22 0x4031438043103210217440314380214072304310708340314380431087934031438093877294967490839042) = box9456_0_gram0_run0 :=
  box9456_0_gram0_run0_eq

private def box9456_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_0_gram0_run0 0 0 5 6 (109068316513144) false).map Grid.toRows)
private def box9456_0_gram0_left : Option (Grid 12) := box9456_0_gram0_leftRows.map Grid.ofRows
private theorem box9456_0_gram0_left_eq : splitChild? row9456Orientation.signs box9456_0_gram0_run0 0 0 5 6 (109068316513144) false = box9456_0_gram0_left := by decide +kernel

private def box9456_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_0_gram0_run0 0 0 5 6 (109068316513144) true).map Grid.toRows)
private def box9456_0_gram0_right : Option (Grid 12) := box9456_0_gram0_rightRows.map Grid.ofRows
private theorem box9456_0_gram0_right_eq : splitChild? row9456Orientation.signs box9456_0_gram0_run0 0 0 5 6 (109068316513144) true = box9456_0_gram0_right := by decide +kernel

private def box9456_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_0_gram0_left.bind (run row9456Orientation.signs 32 0x7183813287412130321076b982a621848642813282402130321096b782a62184814386424031432143808240213032104031432143802130321082a621848143864240314321438082402130321082a62184814386424031432182402130321082a621848143864240314321438082402130321082a6864240314321438082402130321082a6864240314321438082402130321082a686718241403143212130321076b996b7217481432130431076b972b6b2a5a2654031438032404310))).map Grid.toRows)
private def box9456_0_gram1_run0 : Option (Grid 12) := box9456_0_gram1_run0Rows.map Grid.ofRows
private theorem box9456_0_gram1_run0_eq : (box9456_0_gram0_left.bind (run row9456Orientation.signs 32 0x7183813287412130321076b982a621848642813282402130321096b782a62184814386424031432143808240213032104031432143802130321082a621848143864240314321438082402130321082a62184814386424031432182402130321082a621848143864240314321438082402130321082a6864240314321438082402130321082a6864240314321438082402130321082a686718241403143212130321076b996b7217481432130431076b972b6b2a5a2654031438032404310)) = box9456_0_gram1_run0 := by decide +kernel

private def box9456_0_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_0_gram1_run0.bind (run row9456Orientation.signs 32 0x7183813287412130321076b982a621848642813282402130321096b782a62184814386424031432143808240213032104031432143802130321082a621848143864240314321438082402130321082a62184814386424031432182402130321082a621848143864240314321438082402130321082a68642403143214380))).map Grid.toRows)
private def box9456_0_gram1_run32 : Option (Grid 12) := box9456_0_gram1_run32Rows.map Grid.ofRows
private theorem box9456_0_gram1_run32_eq : (box9456_0_gram1_run0.bind (run row9456Orientation.signs 32 0x7183813287412130321076b982a621848642813282402130321096b782a62184814386424031432143808240213032104031432143802130321082a621848143864240314321438082402130321082a62184814386424031432182402130321082a621848143864240314321438082402130321082a68642403143214380)) = box9456_0_gram1_run32 := by decide +kernel

private def box9456_0_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_0_gram1_run32.bind (run row9456Orientation.signs 31 0x7183813287412130321076b982a621848642813282402130321096b782a62184814386424031432143808240213032104031432143802130321082a62184))).map Grid.toRows)
private def box9456_0_gram1_run64 : Option (Grid 12) := box9456_0_gram1_run64Rows.map Grid.ofRows
private theorem box9456_0_gram1_run64_eq : (box9456_0_gram1_run32.bind (run row9456Orientation.signs 31 0x7183813287412130321076b982a621848642813282402130321096b782a62184814386424031432143808240213032104031432143802130321082a62184)) = box9456_0_gram1_run64 := by decide +kernel

private theorem box9456_0_gram1_run : box9456_0_gram0_left.bind (run row9456Orientation.signs 95 0x7183813287412130321076b982a621848642813282402130321096b782a62184814386424031432143808240213032104031432143802130321082a621848143864240314321438082402130321082a62184814386424031432182402130321082a621848143864240314321438082402130321082a6864240314321438082402130321082a6864240314321438082402130321082a686718241403143212130321076b996b7217481432130431076b972b6b2a5a2654031438032404310) = box9456_0_gram1_run64 :=
  run_from_eq row9456Orientation.signs 32 63 0x7183813287412130321076b982a621848642813282402130321096b782a62184814386424031432143808240213032104031432143802130321082a621848143864240314321438082402130321082a62184814386424031432182402130321082a621848143864240314321438082402130321082a6864240314321438082402130321082a6864240314321438082402130321082a686718241403143212130321076b996b7217481432130431076b972b6b2a5a2654031438032404310 box9456_0_gram1_run0_eq (run_from_eq row9456Orientation.signs 32 31 0x7183813287412130321076b982a621848642813282402130321096b782a62184814386424031432143808240213032104031432143802130321082a621848143864240314321438082402130321082a62184814386424031432182402130321082a621848143864240314321438082402130321082a68642403143214380 box9456_0_gram1_run32_eq (box9456_0_gram1_run64_eq))

private def box9456_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_0_gram1_run64 0 0 6 9 (-111249337833499) false).map Grid.toRows)
private def box9456_0_gram1_left : Option (Grid 12) := box9456_0_gram1_leftRows.map Grid.ofRows
private theorem box9456_0_gram1_left_eq : splitChild? row9456Orientation.signs box9456_0_gram1_run64 0 0 6 9 (-111249337833499) false = box9456_0_gram1_left := by decide +kernel

private def box9456_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_0_gram1_run64 0 0 6 9 (-111249337833499) true).map Grid.toRows)
private def box9456_0_gram1_right : Option (Grid 12) := box9456_0_gram1_rightRows.map Grid.ofRows
private theorem box9456_0_gram1_right_eq : splitChild? row9456Orientation.signs box9456_0_gram1_run64 0 0 6 9 (-111249337833499) true = box9456_0_gram1_right := by decide +kernel

private def box9456_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_0_gram1_left.bind (run row9456Orientation.signs 32 0x7432326163214321428021306320321063b9b39896b793b7b897b397938782a6608461742174b8649864876487937183b3726372b432867140717261874176b996b7b3979387b276718370438132703287417241432121303210))).map Grid.toRows)
private def box9456_0_gram2_run0 : Option (Grid 12) := box9456_0_gram2_run0Rows.map Grid.ofRows
private theorem box9456_0_gram2_run0_eq : (box9456_0_gram1_left.bind (run row9456Orientation.signs 32 0x7432326163214321428021306320321063b9b39896b793b7b897b397938782a6608461742174b8649864876487937183b3726372b432867140717261874176b996b7b3979387b276718370438132703287417241432121303210)) = box9456_0_gram2_run0 := by decide +kernel

private def box9456_0_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_0_gram2_run0.bind (run row9456Orientation.signs 13 0x7432326163214321428021306320321063b9b39896b793b7b897))).map Grid.toRows)
private def box9456_0_gram2_run32 : Option (Grid 12) := box9456_0_gram2_run32Rows.map Grid.ofRows
private theorem box9456_0_gram2_run32_eq : (box9456_0_gram2_run0.bind (run row9456Orientation.signs 13 0x7432326163214321428021306320321063b9b39896b793b7b897)) = box9456_0_gram2_run32 := by decide +kernel

private theorem box9456_0_gram2_run : box9456_0_gram1_left.bind (run row9456Orientation.signs 45 0x7432326163214321428021306320321063b9b39896b793b7b897b397938782a6608461742174b8649864876487937183b3726372b432867140717261874176b996b7b3979387b276718370438132703287417241432121303210) = box9456_0_gram2_run32 :=
  run_from_eq row9456Orientation.signs 32 13 0x7432326163214321428021306320321063b9b39896b793b7b897b397938782a6608461742174b8649864876487937183b3726372b432867140717261874176b996b7b3979387b276718370438132703287417241432121303210 box9456_0_gram2_run0_eq (box9456_0_gram2_run32_eq)

def box9456_0_gram2 : Tree 12 := .close 45 0x7432326163214321428021306320321063b9b39896b793b7b897b397938782a6608461742174b8649864876487937183b3726372b432867140717261874176b996b7b3979387b276718370438132703287417241432121303210
private theorem box9456_0_gram2_checked : box9456_0_gram2.checkToFrom row9456Orientation.signs (fun _ => false) box9456_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box9456_0_gram2_run (by decide +kernel)

private def box9456_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_0_gram1_right.bind (run row9456Orientation.signs 13 0x107370437142704240314321428082a68671724176b971838741))).map Grid.toRows)
private def box9456_0_gram3_run0 : Option (Grid 12) := box9456_0_gram3_run0Rows.map Grid.ofRows
private theorem box9456_0_gram3_run0_eq : (box9456_0_gram1_right.bind (run row9456Orientation.signs 13 0x107370437142704240314321428082a68671724176b971838741)) = box9456_0_gram3_run0 := by decide +kernel

private theorem box9456_0_gram3_run : box9456_0_gram1_right.bind (run row9456Orientation.signs 13 0x107370437142704240314321428082a68671724176b971838741) = box9456_0_gram3_run0 :=
  box9456_0_gram3_run0_eq

def box9456_0_gram3 : Tree 12 := .close 13 0x107370437142704240314321428082a68671724176b971838741
private theorem box9456_0_gram3_checked : box9456_0_gram3.checkToFrom row9456Orientation.signs (fun _ => false) box9456_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box9456_0_gram3_run (by decide +kernel)

def box9456_0_gram1 : Tree 12 := .split 95 0x7183813287412130321076b982a621848642813282402130321096b782a62184814386424031432143808240213032104031432143802130321082a621848143864240314321438082402130321082a62184814386424031432182402130321082a621848143864240314321438082402130321082a6864240314321438082402130321082a6864240314321438082402130321082a686718241403143212130321076b996b7217481432130431076b972b6b2a5a2654031438032404310 6 9 (-111249337833499) box9456_0_gram2 box9456_0_gram3
private theorem box9456_0_gram1_checked : box9456_0_gram1.checkToFrom row9456Orientation.signs (fun _ => false) box9456_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box9456_0_gram1_run box9456_0_gram1_left_eq box9456_0_gram1_right_eq box9456_0_gram2_checked box9456_0_gram3_checked

private def box9456_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_0_gram0_right.bind (run row9456Orientation.signs 13 0x4031438043109387403143804310403143804310403143804310))).map Grid.toRows)
private def box9456_0_gram4_run0 : Option (Grid 12) := box9456_0_gram4_run0Rows.map Grid.ofRows
private theorem box9456_0_gram4_run0_eq : (box9456_0_gram0_right.bind (run row9456Orientation.signs 13 0x4031438043109387403143804310403143804310403143804310)) = box9456_0_gram4_run0 := by decide +kernel

private theorem box9456_0_gram4_run : box9456_0_gram0_right.bind (run row9456Orientation.signs 13 0x4031438043109387403143804310403143804310403143804310) = box9456_0_gram4_run0 :=
  box9456_0_gram4_run0_eq

private def box9456_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_0_gram4_run0 0 0 6 9 (-105126051532621) false).map Grid.toRows)
private def box9456_0_gram4_left : Option (Grid 12) := box9456_0_gram4_leftRows.map Grid.ofRows
private theorem box9456_0_gram4_left_eq : splitChild? row9456Orientation.signs box9456_0_gram4_run0 0 0 6 9 (-105126051532621) false = box9456_0_gram4_left := by decide +kernel

private def box9456_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9456Orientation.signs box9456_0_gram4_run0 0 0 6 9 (-105126051532621) true).map Grid.toRows)
private def box9456_0_gram4_right : Option (Grid 12) := box9456_0_gram4_rightRows.map Grid.ofRows
private theorem box9456_0_gram4_right_eq : splitChild? row9456Orientation.signs box9456_0_gram4_run0 0 0 6 9 (-105126051532621) true = box9456_0_gram4_right := by decide +kernel

private def box9456_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_0_gram4_left.bind (run row9456Orientation.signs 1 0x9065))).map Grid.toRows)
private def box9456_0_gram5_run0 : Option (Grid 12) := box9456_0_gram5_run0Rows.map Grid.ofRows
private theorem box9456_0_gram5_run0_eq : (box9456_0_gram4_left.bind (run row9456Orientation.signs 1 0x9065)) = box9456_0_gram5_run0 := by decide +kernel

private theorem box9456_0_gram5_run : box9456_0_gram4_left.bind (run row9456Orientation.signs 1 0x9065) = box9456_0_gram5_run0 :=
  box9456_0_gram5_run0_eq

def box9456_0_gram5 : Tree 12 := .close 1 0x9065
private theorem box9456_0_gram5_checked : box9456_0_gram5.checkToFrom row9456Orientation.signs (fun _ => false) box9456_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box9456_0_gram5_run (by decide +kernel)

private def box9456_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9456_0_gram4_right.bind (run row9456Orientation.signs 31 0x508686a560526542504286908590548085ba9085506260526542504290415480b85085bab8979176b0946084b8648764506276b974b96098b49686948793))).map Grid.toRows)
private def box9456_0_gram6_run0 : Option (Grid 12) := box9456_0_gram6_run0Rows.map Grid.ofRows
private theorem box9456_0_gram6_run0_eq : (box9456_0_gram4_right.bind (run row9456Orientation.signs 31 0x508686a560526542504286908590548085ba9085506260526542504290415480b85085bab8979176b0946084b8648764506276b974b96098b49686948793)) = box9456_0_gram6_run0 := by decide +kernel

private theorem box9456_0_gram6_run : box9456_0_gram4_right.bind (run row9456Orientation.signs 31 0x508686a560526542504286908590548085ba9085506260526542504290415480b85085bab8979176b0946084b8648764506276b974b96098b49686948793) = box9456_0_gram6_run0 :=
  box9456_0_gram6_run0_eq

def box9456_0_gram6 : Tree 12 := .close 31 0x508686a560526542504286908590548085ba9085506260526542504290415480b85085bab8979176b0946084b8648764506276b974b96098b49686948793
private theorem box9456_0_gram6_checked : box9456_0_gram6.checkToFrom row9456Orientation.signs (fun _ => false) box9456_0_gram4_right = true :=
  Tree.checkToFrom_close_eq box9456_0_gram6_run (by decide +kernel)

def box9456_0_gram4 : Tree 12 := .split 13 0x4031438043109387403143804310403143804310403143804310 6 9 (-105126051532621) box9456_0_gram5 box9456_0_gram6
private theorem box9456_0_gram4_checked : box9456_0_gram4.checkToFrom row9456Orientation.signs (fun _ => false) box9456_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box9456_0_gram4_run box9456_0_gram4_left_eq box9456_0_gram4_right_eq box9456_0_gram5_checked box9456_0_gram6_checked

def box9456_0_gram0 : Tree 12 := .split 22 0x4031438043103210217440314380214072304310708340314380431087934031438093877294967490839042 5 6 (109068316513144) box9456_0_gram1 box9456_0_gram4
private theorem box9456_0_gram0_checked : box9456_0_gram0.checkToFrom row9456Orientation.signs (fun _ => false) box9456_0_start = true :=
  Tree.checkToFrom_split_eq box9456_0_gram0_run box9456_0_gram0_left_eq box9456_0_gram0_right_eq box9456_0_gram1_checked box9456_0_gram4_checked

def box9456_0 : CoherenceTree 12 := .box box9456_0_gram0

theorem box9456_0_checked : box9456_0.withAngles row9456Pattern row9456Orientation.signs row9456Cuts
    (fun _ _ => false) (203787883138514, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row9456Pattern) (s := row9456Orientation.signs) (cuts := row9456Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204526754952379)) (t := box9456_0_gram0)
    box9456_0_start_eq box9456_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
