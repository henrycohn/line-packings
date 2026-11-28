module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part61.Row17629Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part61.Row17629Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17629 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17629_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17629Pattern row17629Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box17629_12_start : Option (Grid 12) := box17629_12_startRows.map Grid.ofRows
private theorem box17629_12_start_eq : (some (angleStart row17629Pattern row17629Cuts (208959985835573, 209329421742506))) = box17629_12_start := by decide +kernel

private def box17629_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_12_start.bind (run row17629Orientation.signs 16 0x32404031432132404321432032102164a2544062745242b5427561b476b2b062))).map Grid.toRows)
private def box17629_12_gram0_run0 : Option (Grid 12) := box17629_12_gram0_run0Rows.map Grid.ofRows
private theorem box17629_12_gram0_run0_eq : (box17629_12_start.bind (run row17629Orientation.signs 16 0x32404031432132404321432032102164a2544062745242b5427561b476b2b062)) = box17629_12_gram0_run0 := by decide +kernel

private theorem box17629_12_gram0_run : box17629_12_start.bind (run row17629Orientation.signs 16 0x32404031432132404321432032102164a2544062745242b5427561b476b2b062) = box17629_12_gram0_run0 :=
  box17629_12_gram0_run0_eq

private def box17629_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_12_gram0_run0 0 0 4 7 (-120665797196125) false).map Grid.toRows)
private def box17629_12_gram0_left : Option (Grid 12) := box17629_12_gram0_leftRows.map Grid.ofRows
private theorem box17629_12_gram0_left_eq : splitChild? row17629Orientation.signs box17629_12_gram0_run0 0 0 4 7 (-120665797196125) false = box17629_12_gram0_left := by decide +kernel

private def box17629_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_12_gram0_run0 0 0 4 7 (-120665797196125) true).map Grid.toRows)
private def box17629_12_gram0_right : Option (Grid 12) := box17629_12_gram0_rightRows.map Grid.ofRows
private theorem box17629_12_gram0_right_eq : splitChild? row17629Orientation.signs box17629_12_gram0_run0 0 0 4 7 (-120665797196125) true = box17629_12_gram0_right := by decide +kernel

private def box17629_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_12_gram0_left.bind (run row17629Orientation.signs 31 0x6142b042604240614031432121b0213032406142b04240614031432121b021306142b0426042324040314321213032404031432121303240403143212130))).map Grid.toRows)
private def box17629_12_gram1_run0 : Option (Grid 12) := box17629_12_gram1_run0Rows.map Grid.ofRows
private theorem box17629_12_gram1_run0_eq : (box17629_12_gram0_left.bind (run row17629Orientation.signs 31 0x6142b042604240614031432121b0213032406142b04240614031432121b021306142b0426042324040314321213032404031432121303240403143212130)) = box17629_12_gram1_run0 := by decide +kernel

private theorem box17629_12_gram1_run : box17629_12_gram0_left.bind (run row17629Orientation.signs 31 0x6142b042604240614031432121b0213032406142b04240614031432121b021306142b0426042324040314321213032404031432121303240403143212130) = box17629_12_gram1_run0 :=
  box17629_12_gram1_run0_eq

private def box17629_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_12_gram1_run0 0 0 4 7 (-152891940444539) false).map Grid.toRows)
private def box17629_12_gram1_left : Option (Grid 12) := box17629_12_gram1_leftRows.map Grid.ofRows
private theorem box17629_12_gram1_left_eq : splitChild? row17629Orientation.signs box17629_12_gram1_run0 0 0 4 7 (-152891940444539) false = box17629_12_gram1_left := by decide +kernel

private def box17629_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_12_gram1_run0 0 0 4 7 (-152891940444539) true).map Grid.toRows)
private def box17629_12_gram1_right : Option (Grid 12) := box17629_12_gram1_rightRows.map Grid.ofRows
private theorem box17629_12_gram1_right_eq : splitChild? row17629Orientation.signs box17629_12_gram1_run0 0 0 4 7 (-152891940444539) true = box17629_12_gram1_right := by decide +kernel

private def box17629_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_12_gram1_left.bind (run row17629Orientation.signs 13 0xa0b2a1b771a4ba74b765a1b4b7a4ba747452b742764275427142))).map Grid.toRows)
private def box17629_12_gram2_run0 : Option (Grid 12) := box17629_12_gram2_run0Rows.map Grid.ofRows
private theorem box17629_12_gram2_run0_eq : (box17629_12_gram1_left.bind (run row17629Orientation.signs 13 0xa0b2a1b771a4ba74b765a1b4b7a4ba747452b742764275427142)) = box17629_12_gram2_run0 := by decide +kernel

private theorem box17629_12_gram2_run : box17629_12_gram1_left.bind (run row17629Orientation.signs 13 0xa0b2a1b771a4ba74b765a1b4b7a4ba747452b742764275427142) = box17629_12_gram2_run0 :=
  box17629_12_gram2_run0_eq

private def box17629_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_12_gram2_run0 0 0 4 7 (-168755037562314) false).map Grid.toRows)
private def box17629_12_gram2_left : Option (Grid 12) := box17629_12_gram2_leftRows.map Grid.ofRows
private theorem box17629_12_gram2_left_eq : splitChild? row17629Orientation.signs box17629_12_gram2_run0 0 0 4 7 (-168755037562314) false = box17629_12_gram2_left := by decide +kernel

private def box17629_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_12_gram2_run0 0 0 4 7 (-168755037562314) true).map Grid.toRows)
private def box17629_12_gram2_right : Option (Grid 12) := box17629_12_gram2_rightRows.map Grid.ofRows
private theorem box17629_12_gram2_right_eq : splitChild? row17629Orientation.signs box17629_12_gram2_run0 0 0 4 7 (-168755037562314) true = box17629_12_gram2_right := by decide +kernel

private def box17629_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_12_gram2_left.bind (run row17629Orientation.signs 1 0x7042))).map Grid.toRows)
private def box17629_12_gram3_run0 : Option (Grid 12) := box17629_12_gram3_run0Rows.map Grid.ofRows
private theorem box17629_12_gram3_run0_eq : (box17629_12_gram2_left.bind (run row17629Orientation.signs 1 0x7042)) = box17629_12_gram3_run0 := by decide +kernel

private theorem box17629_12_gram3_run : box17629_12_gram2_left.bind (run row17629Orientation.signs 1 0x7042) = box17629_12_gram3_run0 :=
  box17629_12_gram3_run0_eq

def box17629_12_gram3 : Tree 12 := .close 1 0x7042
private theorem box17629_12_gram3_checked : box17629_12_gram3.checkToFrom row17629Orientation.signs (fun _ => false) box17629_12_gram2_left = true :=
  Tree.checkToFrom_close_eq box17629_12_gram3_run (by decide +kernel)

private def box17629_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_12_gram2_right.bind (run row17629Orientation.signs 11 0x40616142403143212174a0b171a4ba74a17471647642))).map Grid.toRows)
private def box17629_12_gram4_run0 : Option (Grid 12) := box17629_12_gram4_run0Rows.map Grid.ofRows
private theorem box17629_12_gram4_run0_eq : (box17629_12_gram2_right.bind (run row17629Orientation.signs 11 0x40616142403143212174a0b171a4ba74a17471647642)) = box17629_12_gram4_run0 := by decide +kernel

private theorem box17629_12_gram4_run : box17629_12_gram2_right.bind (run row17629Orientation.signs 11 0x40616142403143212174a0b171a4ba74a17471647642) = box17629_12_gram4_run0 :=
  box17629_12_gram4_run0_eq

private def box17629_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_12_gram4_run0 0 0 4 7 (-160823489003427) false).map Grid.toRows)
private def box17629_12_gram4_left : Option (Grid 12) := box17629_12_gram4_leftRows.map Grid.ofRows
private theorem box17629_12_gram4_left_eq : splitChild? row17629Orientation.signs box17629_12_gram4_run0 0 0 4 7 (-160823489003427) false = box17629_12_gram4_left := by decide +kernel

private def box17629_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_12_gram4_run0 0 0 4 7 (-160823489003427) true).map Grid.toRows)
private def box17629_12_gram4_right : Option (Grid 12) := box17629_12_gram4_rightRows.map Grid.ofRows
private theorem box17629_12_gram4_right_eq : splitChild? row17629Orientation.signs box17629_12_gram4_run0 0 0 4 7 (-160823489003427) true = box17629_12_gram4_right := by decide +kernel

private def box17629_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_12_gram4_left.bind (run row17629Orientation.signs 15 0x613063a960a9a0b7a6b5a375ba74a57453745364b7427542734263427042))).map Grid.toRows)
private def box17629_12_gram5_run0 : Option (Grid 12) := box17629_12_gram5_run0Rows.map Grid.ofRows
private theorem box17629_12_gram5_run0_eq : (box17629_12_gram4_left.bind (run row17629Orientation.signs 15 0x613063a960a9a0b7a6b5a375ba74a57453745364b7427542734263427042)) = box17629_12_gram5_run0 := by decide +kernel

private theorem box17629_12_gram5_run : box17629_12_gram4_left.bind (run row17629Orientation.signs 15 0x613063a960a9a0b7a6b5a375ba74a57453745364b7427542734263427042) = box17629_12_gram5_run0 :=
  box17629_12_gram5_run0_eq

def box17629_12_gram5 : Tree 12 := .close 15 0x613063a960a9a0b7a6b5a375ba74a57453745364b7427542734263427042
private theorem box17629_12_gram5_checked : box17629_12_gram5.checkToFrom row17629Orientation.signs (fun _ => false) box17629_12_gram4_left = true :=
  Tree.checkToFrom_close_eq box17629_12_gram5_run (by decide +kernel)

private def box17629_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_12_gram4_right.bind (run row17629Orientation.signs 32 0x604240616031613063a9a6b561a4ba74a1746174b7647164a34261426042b73240614321a69032402130738576a461745364a243b3427342a04260424061a690324076a4a243a0b2a3426142b042604240614321a69032402130321063a9a396a0b2a34263426142b042604240614321a6902130321063a9a0b2a3426142b04260424061432121303210a6b5ba7461742174534261426042403143212130b7a471a4a274b74276423240))).map Grid.toRows)
private def box17629_12_gram6_run0 : Option (Grid 12) := box17629_12_gram6_run0Rows.map Grid.ofRows
private theorem box17629_12_gram6_run0_eq : (box17629_12_gram4_right.bind (run row17629Orientation.signs 32 0x604240616031613063a9a6b561a4ba74a1746174b7647164a34261426042b73240614321a69032402130738576a461745364a243b3427342a04260424061a690324076a4a243a0b2a3426142b042604240614321a69032402130321063a9a396a0b2a34263426142b042604240614321a6902130321063a9a0b2a3426142b04260424061432121303210a6b5ba7461742174534261426042403143212130b7a471a4a274b74276423240)) = box17629_12_gram6_run0 := by decide +kernel

private def box17629_12_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_12_gram6_run0.bind (run row17629Orientation.signs 32 0x604240616031613063a9a6b561a4ba74a1746174b7647164a34261426042b73240614321a69032402130738576a461745364a243b3427342a04260424061a690324076a4a243a0b2a3426142b042604240614321a69032402130321063a9a396a0b2a34263426142b042))).map Grid.toRows)
private def box17629_12_gram6_run32 : Option (Grid 12) := box17629_12_gram6_run32Rows.map Grid.ofRows
private theorem box17629_12_gram6_run32_eq : (box17629_12_gram6_run0.bind (run row17629Orientation.signs 32 0x604240616031613063a9a6b561a4ba74a1746174b7647164a34261426042b73240614321a69032402130738576a461745364a243b3427342a04260424061a690324076a4a243a0b2a3426142b042604240614321a69032402130321063a9a396a0b2a34263426142b042)) = box17629_12_gram6_run32 := by decide +kernel

private def box17629_12_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_12_gram6_run32.bind (run row17629Orientation.signs 21 0x604240616031613063a9a6b561a4ba74a1746174b7647164a34261426042b73240614321a69032402130))).map Grid.toRows)
private def box17629_12_gram6_run64 : Option (Grid 12) := box17629_12_gram6_run64Rows.map Grid.ofRows
private theorem box17629_12_gram6_run64_eq : (box17629_12_gram6_run32.bind (run row17629Orientation.signs 21 0x604240616031613063a9a6b561a4ba74a1746174b7647164a34261426042b73240614321a69032402130)) = box17629_12_gram6_run64 := by decide +kernel

private theorem box17629_12_gram6_run : box17629_12_gram4_right.bind (run row17629Orientation.signs 85 0x604240616031613063a9a6b561a4ba74a1746174b7647164a34261426042b73240614321a69032402130738576a461745364a243b3427342a04260424061a690324076a4a243a0b2a3426142b042604240614321a69032402130321063a9a396a0b2a34263426142b042604240614321a6902130321063a9a0b2a3426142b04260424061432121303210a6b5ba7461742174534261426042403143212130b7a471a4a274b74276423240) = box17629_12_gram6_run64 :=
  run_from_eq row17629Orientation.signs 32 53 0x604240616031613063a9a6b561a4ba74a1746174b7647164a34261426042b73240614321a69032402130738576a461745364a243b3427342a04260424061a690324076a4a243a0b2a3426142b042604240614321a69032402130321063a9a396a0b2a34263426142b042604240614321a6902130321063a9a0b2a3426142b04260424061432121303210a6b5ba7461742174534261426042403143212130b7a471a4a274b74276423240 box17629_12_gram6_run0_eq (run_from_eq row17629Orientation.signs 32 21 0x604240616031613063a9a6b561a4ba74a1746174b7647164a34261426042b73240614321a69032402130738576a461745364a243b3427342a04260424061a690324076a4a243a0b2a3426142b042604240614321a69032402130321063a9a396a0b2a34263426142b042 box17629_12_gram6_run32_eq (box17629_12_gram6_run64_eq))

def box17629_12_gram6 : Tree 12 := .close 85 0x604240616031613063a9a6b561a4ba74a1746174b7647164a34261426042b73240614321a69032402130738576a461745364a243b3427342a04260424061a690324076a4a243a0b2a3426142b042604240614321a69032402130321063a9a396a0b2a34263426142b042604240614321a6902130321063a9a0b2a3426142b04260424061432121303210a6b5ba7461742174534261426042403143212130b7a471a4a274b74276423240
private theorem box17629_12_gram6_checked : box17629_12_gram6.checkToFrom row17629Orientation.signs (fun _ => false) box17629_12_gram4_right = true :=
  Tree.checkToFrom_close_eq box17629_12_gram6_run (by decide +kernel)

def box17629_12_gram4 : Tree 12 := .split 11 0x40616142403143212174a0b171a4ba74a17471647642 4 7 (-160823489003427) box17629_12_gram5 box17629_12_gram6
private theorem box17629_12_gram4_checked : box17629_12_gram4.checkToFrom row17629Orientation.signs (fun _ => false) box17629_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box17629_12_gram4_run box17629_12_gram4_left_eq box17629_12_gram4_right_eq box17629_12_gram5_checked box17629_12_gram6_checked

def box17629_12_gram2 : Tree 12 := .split 13 0xa0b2a1b771a4ba74b765a1b4b7a4ba747452b742764275427142 4 7 (-168755037562314) box17629_12_gram3 box17629_12_gram4
private theorem box17629_12_gram2_checked : box17629_12_gram2.checkToFrom row17629Orientation.signs (fun _ => false) box17629_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box17629_12_gram2_run box17629_12_gram2_left_eq box17629_12_gram2_right_eq box17629_12_gram3_checked box17629_12_gram4_checked

private def box17629_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_12_gram1_right.bind (run row17629Orientation.signs 14 0x71a4b34263426142432121b032402130b04240614031432121b03240))).map Grid.toRows)
private def box17629_12_gram7_run0 : Option (Grid 12) := box17629_12_gram7_run0Rows.map Grid.ofRows
private theorem box17629_12_gram7_run0_eq : (box17629_12_gram1_right.bind (run row17629Orientation.signs 14 0x71a4b34263426142432121b032402130b04240614031432121b03240)) = box17629_12_gram7_run0 := by decide +kernel

private theorem box17629_12_gram7_run : box17629_12_gram1_right.bind (run row17629Orientation.signs 14 0x71a4b34263426142432121b032402130b04240614031432121b03240) = box17629_12_gram7_run0 :=
  box17629_12_gram7_run0_eq

private def box17629_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_12_gram7_run0 0 0 4 7 (-136778868820332) false).map Grid.toRows)
private def box17629_12_gram7_left : Option (Grid 12) := box17629_12_gram7_leftRows.map Grid.ofRows
private theorem box17629_12_gram7_left_eq : splitChild? row17629Orientation.signs box17629_12_gram7_run0 0 0 4 7 (-136778868820332) false = box17629_12_gram7_left := by decide +kernel

private def box17629_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_12_gram7_run0 0 0 4 7 (-136778868820332) true).map Grid.toRows)
private def box17629_12_gram7_right : Option (Grid 12) := box17629_12_gram7_rightRows.map Grid.ofRows
private theorem box17629_12_gram7_right_eq : splitChild? row17629Orientation.signs box17629_12_gram7_run0 0 0 4 7 (-136778868820332) true = box17629_12_gram7_right := by decide +kernel

private theorem box17629_12_gram8_run : box17629_12_gram7_left.bind (run row17629Orientation.signs 0 0x0) = box17629_12_gram7_left :=
  run_from_zero row17629Orientation.signs 0 box17629_12_gram7_left

private def box17629_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_12_gram7_left 0 0 4 7 (-144835404632436) false).map Grid.toRows)
private def box17629_12_gram8_left : Option (Grid 12) := box17629_12_gram8_leftRows.map Grid.ofRows
private theorem box17629_12_gram8_left_eq : splitChild? row17629Orientation.signs box17629_12_gram7_left 0 0 4 7 (-144835404632436) false = box17629_12_gram8_left := by decide +kernel

private def box17629_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_12_gram7_left 0 0 4 7 (-144835404632436) true).map Grid.toRows)
private def box17629_12_gram8_right : Option (Grid 12) := box17629_12_gram8_rightRows.map Grid.ofRows
private theorem box17629_12_gram8_right_eq : splitChild? row17629Orientation.signs box17629_12_gram7_left 0 0 4 7 (-144835404632436) true = box17629_12_gram8_right := by decide +kernel

private def box17629_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_12_gram8_left.bind (run row17629Orientation.signs 5 0x76b2a2b5b7a4ba74b742))).map Grid.toRows)
private def box17629_12_gram9_run0 : Option (Grid 12) := box17629_12_gram9_run0Rows.map Grid.ofRows
private theorem box17629_12_gram9_run0_eq : (box17629_12_gram8_left.bind (run row17629Orientation.signs 5 0x76b2a2b5b7a4ba74b742)) = box17629_12_gram9_run0 := by decide +kernel

private theorem box17629_12_gram9_run : box17629_12_gram8_left.bind (run row17629Orientation.signs 5 0x76b2a2b5b7a4ba74b742) = box17629_12_gram9_run0 :=
  box17629_12_gram9_run0_eq

private def box17629_12_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_12_gram9_run0 0 0 4 7 (-148863672538488) false).map Grid.toRows)
private def box17629_12_gram9_left : Option (Grid 12) := box17629_12_gram9_leftRows.map Grid.ofRows
private theorem box17629_12_gram9_left_eq : splitChild? row17629Orientation.signs box17629_12_gram9_run0 0 0 4 7 (-148863672538488) false = box17629_12_gram9_left := by decide +kernel

private def box17629_12_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_12_gram9_run0 0 0 4 7 (-148863672538488) true).map Grid.toRows)
private def box17629_12_gram9_right : Option (Grid 12) := box17629_12_gram9_rightRows.map Grid.ofRows
private theorem box17629_12_gram9_right_eq : splitChild? row17629Orientation.signs box17629_12_gram9_run0 0 0 4 7 (-148863672538488) true = box17629_12_gram9_right := by decide +kernel

private def box17629_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_12_gram9_left.bind (run row17629Orientation.signs 11 0x63a9a3b8a8b7ba74a674b7427642b7a276a2a642a274))).map Grid.toRows)
private def box17629_12_gram10_run0 : Option (Grid 12) := box17629_12_gram10_run0Rows.map Grid.ofRows
private theorem box17629_12_gram10_run0_eq : (box17629_12_gram9_left.bind (run row17629Orientation.signs 11 0x63a9a3b8a8b7ba74a674b7427642b7a276a2a642a274)) = box17629_12_gram10_run0 := by decide +kernel

private theorem box17629_12_gram10_run : box17629_12_gram9_left.bind (run row17629Orientation.signs 11 0x63a9a3b8a8b7ba74a674b7427642b7a276a2a642a274) = box17629_12_gram10_run0 :=
  box17629_12_gram10_run0_eq

def box17629_12_gram10 : Tree 12 := .close 11 0x63a9a3b8a8b7ba74a674b7427642b7a276a2a642a274
private theorem box17629_12_gram10_checked : box17629_12_gram10.checkToFrom row17629Orientation.signs (fun _ => false) box17629_12_gram9_left = true :=
  Tree.checkToFrom_close_eq box17629_12_gram10_run (by decide +kernel)

private def box17629_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_12_gram9_right.bind (run row17629Orientation.signs 7 0x63a9a3b8a8b7ba74a674b7427642))).map Grid.toRows)
private def box17629_12_gram11_run0 : Option (Grid 12) := box17629_12_gram11_run0Rows.map Grid.ofRows
private theorem box17629_12_gram11_run0_eq : (box17629_12_gram9_right.bind (run row17629Orientation.signs 7 0x63a9a3b8a8b7ba74a674b7427642)) = box17629_12_gram11_run0 := by decide +kernel

private theorem box17629_12_gram11_run : box17629_12_gram9_right.bind (run row17629Orientation.signs 7 0x63a9a3b8a8b7ba74a674b7427642) = box17629_12_gram11_run0 :=
  box17629_12_gram11_run0_eq

def box17629_12_gram11 : Tree 12 := .close 7 0x63a9a3b8a8b7ba74a674b7427642
private theorem box17629_12_gram11_checked : box17629_12_gram11.checkToFrom row17629Orientation.signs (fun _ => false) box17629_12_gram9_right = true :=
  Tree.checkToFrom_close_eq box17629_12_gram11_run (by decide +kernel)

def box17629_12_gram9 : Tree 12 := .split 5 0x76b2a2b5b7a4ba74b742 4 7 (-148863672538488) box17629_12_gram10 box17629_12_gram11
private theorem box17629_12_gram9_checked : box17629_12_gram9.checkToFrom row17629Orientation.signs (fun _ => false) box17629_12_gram8_left = true :=
  Tree.checkToFrom_split_eq box17629_12_gram9_run box17629_12_gram9_left_eq box17629_12_gram9_right_eq box17629_12_gram10_checked box17629_12_gram11_checked

private def box17629_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_12_gram8_right.bind (run row17629Orientation.signs 8 0x613063a9a3b8a8b7ba74a674b7427642))).map Grid.toRows)
private def box17629_12_gram12_run0 : Option (Grid 12) := box17629_12_gram12_run0Rows.map Grid.ofRows
private theorem box17629_12_gram12_run0_eq : (box17629_12_gram8_right.bind (run row17629Orientation.signs 8 0x613063a9a3b8a8b7ba74a674b7427642)) = box17629_12_gram12_run0 := by decide +kernel

private theorem box17629_12_gram12_run : box17629_12_gram8_right.bind (run row17629Orientation.signs 8 0x613063a9a3b8a8b7ba74a674b7427642) = box17629_12_gram12_run0 :=
  box17629_12_gram12_run0_eq

def box17629_12_gram12 : Tree 12 := .close 8 0x613063a9a3b8a8b7ba74a674b7427642
private theorem box17629_12_gram12_checked : box17629_12_gram12.checkToFrom row17629Orientation.signs (fun _ => false) box17629_12_gram8_right = true :=
  Tree.checkToFrom_close_eq box17629_12_gram12_run (by decide +kernel)

def box17629_12_gram8 : Tree 12 := .split 0 0x0 4 7 (-144835404632436) box17629_12_gram9 box17629_12_gram12
private theorem box17629_12_gram8_checked : box17629_12_gram8.checkToFrom row17629Orientation.signs (fun _ => false) box17629_12_gram7_left = true :=
  Tree.checkToFrom_split_eq box17629_12_gram8_run box17629_12_gram8_left_eq box17629_12_gram8_right_eq box17629_12_gram9_checked box17629_12_gram12_checked

private def box17629_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_12_gram7_right.bind (run row17629Orientation.signs 15 0x217471432143437273424371324073b871b8716440727062b74276427342))).map Grid.toRows)
private def box17629_12_gram13_run0 : Option (Grid 12) := box17629_12_gram13_run0Rows.map Grid.ofRows
private theorem box17629_12_gram13_run0_eq : (box17629_12_gram7_right.bind (run row17629Orientation.signs 15 0x217471432143437273424371324073b871b8716440727062b74276427342)) = box17629_12_gram13_run0 := by decide +kernel

private theorem box17629_12_gram13_run : box17629_12_gram7_right.bind (run row17629Orientation.signs 15 0x217471432143437273424371324073b871b8716440727062b74276427342) = box17629_12_gram13_run0 :=
  box17629_12_gram13_run0_eq

def box17629_12_gram13 : Tree 12 := .close 15 0x217471432143437273424371324073b871b8716440727062b74276427342
private theorem box17629_12_gram13_checked : box17629_12_gram13.checkToFrom row17629Orientation.signs (fun _ => false) box17629_12_gram7_right = true :=
  Tree.checkToFrom_close_eq box17629_12_gram13_run (by decide +kernel)

def box17629_12_gram7 : Tree 12 := .split 14 0x71a4b34263426142432121b032402130b04240614031432121b03240 4 7 (-136778868820332) box17629_12_gram8 box17629_12_gram13
private theorem box17629_12_gram7_checked : box17629_12_gram7.checkToFrom row17629Orientation.signs (fun _ => false) box17629_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box17629_12_gram7_run box17629_12_gram7_left_eq box17629_12_gram7_right_eq box17629_12_gram8_checked box17629_12_gram13_checked

def box17629_12_gram1 : Tree 12 := .split 31 0x6142b042604240614031432121b0213032406142b04240614031432121b021306142b0426042324040314321213032404031432121303240403143212130 4 7 (-152891940444539) box17629_12_gram2 box17629_12_gram7
private theorem box17629_12_gram1_checked : box17629_12_gram1.checkToFrom row17629Orientation.signs (fun _ => false) box17629_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box17629_12_gram1_run box17629_12_gram1_left_eq box17629_12_gram1_right_eq box17629_12_gram2_checked box17629_12_gram7_checked

private def box17629_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_12_gram0_right.bind (run row17629Orientation.signs 21 0x74b2b7427432b781432132402140713073b8b76571644072716270627642b34273426142403143212130))).map Grid.toRows)
private def box17629_12_gram14_run0 : Option (Grid 12) := box17629_12_gram14_run0Rows.map Grid.ofRows
private theorem box17629_12_gram14_run0_eq : (box17629_12_gram0_right.bind (run row17629Orientation.signs 21 0x74b2b7427432b781432132402140713073b8b76571644072716270627642b34273426142403143212130)) = box17629_12_gram14_run0 := by decide +kernel

private theorem box17629_12_gram14_run : box17629_12_gram0_right.bind (run row17629Orientation.signs 21 0x74b2b7427432b781432132402140713073b8b76571644072716270627642b34273426142403143212130) = box17629_12_gram14_run0 :=
  box17629_12_gram14_run0_eq

def box17629_12_gram14 : Tree 12 := .close 21 0x74b2b7427432b781432132402140713073b8b76571644072716270627642b34273426142403143212130
private theorem box17629_12_gram14_checked : box17629_12_gram14.checkToFrom row17629Orientation.signs (fun _ => false) box17629_12_gram0_right = true :=
  Tree.checkToFrom_close_eq box17629_12_gram14_run (by decide +kernel)

def box17629_12_gram0 : Tree 12 := .split 16 0x32404031432132404321432032102164a2544062745242b5427561b476b2b062 4 7 (-120665797196125) box17629_12_gram1 box17629_12_gram14
private theorem box17629_12_gram0_checked : box17629_12_gram0.checkToFrom row17629Orientation.signs (fun _ => false) box17629_12_start = true :=
  Tree.checkToFrom_split_eq box17629_12_gram0_run box17629_12_gram0_left_eq box17629_12_gram0_right_eq box17629_12_gram1_checked box17629_12_gram14_checked

def box17629_12 : CoherenceTree 12 := .box box17629_12_gram0

theorem box17629_12_checked : box17629_12.withAngles row17629Pattern row17629Orientation.signs row17629Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17629Pattern) (s := row17629Orientation.signs) (cuts := row17629Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box17629_12_gram0)
    box17629_12_start_eq box17629_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
