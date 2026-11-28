module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box29.Bounds

/-! # Gram checks for row 30328 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_29_gram559_run : box30328_29_gram558_left.bind (run row30328Orientation.signs 0 0x0) = box30328_29_gram558_left :=
  run_from_zero row30328Orientation.signs 0 box30328_29_gram558_left

private def box30328_29_gram559_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram558_left 0 0 0 5 (186829134607672) false).map Grid.toRows)
private def box30328_29_gram559_left : Option (Grid 12) := box30328_29_gram559_leftRows.map Grid.ofRows
private theorem box30328_29_gram559_left_eq : splitChild? row30328Orientation.signs box30328_29_gram558_left 0 0 0 5 (186829134607672) false = box30328_29_gram559_left := by decide +kernel

private def box30328_29_gram559_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram558_left 0 0 0 5 (186829134607672) true).map Grid.toRows)
private def box30328_29_gram559_right : Option (Grid 12) := box30328_29_gram559_rightRows.map Grid.ofRows
private theorem box30328_29_gram559_right_eq : splitChild? row30328Orientation.signs box30328_29_gram558_left 0 0 0 5 (186829134607672) true = box30328_29_gram559_right := by decide +kernel

private theorem box30328_29_gram560_run : box30328_29_gram559_left.bind (run row30328Orientation.signs 0 0x0) = box30328_29_gram559_left :=
  run_from_zero row30328Orientation.signs 0 box30328_29_gram559_left

private def box30328_29_gram560_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram559_left 0 0 0 7 (96827986068339) false).map Grid.toRows)
private def box30328_29_gram560_left : Option (Grid 12) := box30328_29_gram560_leftRows.map Grid.ofRows
private theorem box30328_29_gram560_left_eq : splitChild? row30328Orientation.signs box30328_29_gram559_left 0 0 0 7 (96827986068339) false = box30328_29_gram560_left := by decide +kernel

private def box30328_29_gram560_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram559_left 0 0 0 7 (96827986068339) true).map Grid.toRows)
private def box30328_29_gram560_right : Option (Grid 12) := box30328_29_gram560_rightRows.map Grid.ofRows
private theorem box30328_29_gram560_right_eq : splitChild? row30328Orientation.signs box30328_29_gram559_left 0 0 0 7 (96827986068339) true = box30328_29_gram560_right := by decide +kernel

private theorem box30328_29_gram561_run : box30328_29_gram560_left.bind (run row30328Orientation.signs 0 0x0) = box30328_29_gram560_left :=
  run_from_zero row30328Orientation.signs 0 box30328_29_gram560_left

private def box30328_29_gram561_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram560_left 0 0 5 7 (-189358586733260) false).map Grid.toRows)
private def box30328_29_gram561_left : Option (Grid 12) := box30328_29_gram561_leftRows.map Grid.ofRows
private theorem box30328_29_gram561_left_eq : splitChild? row30328Orientation.signs box30328_29_gram560_left 0 0 5 7 (-189358586733260) false = box30328_29_gram561_left := by decide +kernel

private def box30328_29_gram561_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram560_left 0 0 5 7 (-189358586733260) true).map Grid.toRows)
private def box30328_29_gram561_right : Option (Grid 12) := box30328_29_gram561_rightRows.map Grid.ofRows
private theorem box30328_29_gram561_right_eq : splitChild? row30328Orientation.signs box30328_29_gram560_left 0 0 5 7 (-189358586733260) true = box30328_29_gram561_right := by decide +kernel

private def box30328_29_gram562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram561_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_29_gram562_run0 : Option (Grid 12) := box30328_29_gram562_run0Rows.map Grid.ofRows
private theorem box30328_29_gram562_run0_eq : (box30328_29_gram561_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_29_gram562_run0 := by decide +kernel

private theorem box30328_29_gram562_run : box30328_29_gram561_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_29_gram562_run0 :=
  box30328_29_gram562_run0_eq

def box30328_29_gram562 : Tree 12 := .close 1 0x7150
private theorem box30328_29_gram562_checked : box30328_29_gram562.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram561_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram562_run (by decide +kernel)

private def box30328_29_gram563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram561_right.bind (run row30328Orientation.signs 2 0xb2a5ba75))).map Grid.toRows)
private def box30328_29_gram563_run0 : Option (Grid 12) := box30328_29_gram563_run0Rows.map Grid.ofRows
private theorem box30328_29_gram563_run0_eq : (box30328_29_gram561_right.bind (run row30328Orientation.signs 2 0xb2a5ba75)) = box30328_29_gram563_run0 := by decide +kernel

private theorem box30328_29_gram563_run : box30328_29_gram561_right.bind (run row30328Orientation.signs 2 0xb2a5ba75) = box30328_29_gram563_run0 :=
  box30328_29_gram563_run0_eq

private def box30328_29_gram563_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram563_run0 0 0 0 5 (175578991040255) false).map Grid.toRows)
private def box30328_29_gram563_left : Option (Grid 12) := box30328_29_gram563_leftRows.map Grid.ofRows
private theorem box30328_29_gram563_left_eq : splitChild? row30328Orientation.signs box30328_29_gram563_run0 0 0 0 5 (175578991040255) false = box30328_29_gram563_left := by decide +kernel

private def box30328_29_gram563_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram563_run0 0 0 0 5 (175578991040255) true).map Grid.toRows)
private def box30328_29_gram563_right : Option (Grid 12) := box30328_29_gram563_rightRows.map Grid.ofRows
private theorem box30328_29_gram563_right_eq : splitChild? row30328Orientation.signs box30328_29_gram563_run0 0 0 0 5 (175578991040255) true = box30328_29_gram563_right := by decide +kernel

private def box30328_29_gram564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram563_left.bind (run row30328Orientation.signs 32 0x63723270b2a0b052a051a1b0b2a072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b0522150))).map Grid.toRows)
private def box30328_29_gram564_run0 : Option (Grid 12) := box30328_29_gram564_run0Rows.map Grid.ofRows
private theorem box30328_29_gram564_run0_eq : (box30328_29_gram563_left.bind (run row30328Orientation.signs 32 0x63723270b2a0b052a051a1b0b2a072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b0522150)) = box30328_29_gram564_run0 := by decide +kernel

private def box30328_29_gram564_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram564_run0.bind (run row30328Orientation.signs 2 0x63723270))).map Grid.toRows)
private def box30328_29_gram564_run32 : Option (Grid 12) := box30328_29_gram564_run32Rows.map Grid.ofRows
private theorem box30328_29_gram564_run32_eq : (box30328_29_gram564_run0.bind (run row30328Orientation.signs 2 0x63723270)) = box30328_29_gram564_run32 := by decide +kernel

private theorem box30328_29_gram564_run : box30328_29_gram563_left.bind (run row30328Orientation.signs 34 0x63723270b2a0b052a051a1b0b2a072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b0522150) = box30328_29_gram564_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0x63723270b2a0b052a051a1b0b2a072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b0522150 box30328_29_gram564_run0_eq (box30328_29_gram564_run32_eq)

private def box30328_29_gram564_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram564_run32 0 0 0 7 (85577842500922) false).map Grid.toRows)
private def box30328_29_gram564_left : Option (Grid 12) := box30328_29_gram564_leftRows.map Grid.ofRows
private theorem box30328_29_gram564_left_eq : splitChild? row30328Orientation.signs box30328_29_gram564_run32 0 0 0 7 (85577842500922) false = box30328_29_gram564_left := by decide +kernel

private def box30328_29_gram564_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram564_run32 0 0 0 7 (85577842500922) true).map Grid.toRows)
private def box30328_29_gram564_right : Option (Grid 12) := box30328_29_gram564_rightRows.map Grid.ofRows
private theorem box30328_29_gram564_right_eq : splitChild? row30328Orientation.signs box30328_29_gram564_run32 0 0 0 7 (85577842500922) true = box30328_29_gram564_right := by decide +kernel

private def box30328_29_gram565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram564_left.bind (run row30328Orientation.signs 4 0x6370607272a0a370))).map Grid.toRows)
private def box30328_29_gram565_run0 : Option (Grid 12) := box30328_29_gram565_run0Rows.map Grid.ofRows
private theorem box30328_29_gram565_run0_eq : (box30328_29_gram564_left.bind (run row30328Orientation.signs 4 0x6370607272a0a370)) = box30328_29_gram565_run0 := by decide +kernel

private theorem box30328_29_gram565_run : box30328_29_gram564_left.bind (run row30328Orientation.signs 4 0x6370607272a0a370) = box30328_29_gram565_run0 :=
  box30328_29_gram565_run0_eq

private def box30328_29_gram565_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram565_run0 0 0 5 7 (-179373169228637) false).map Grid.toRows)
private def box30328_29_gram565_left : Option (Grid 12) := box30328_29_gram565_leftRows.map Grid.ofRows
private theorem box30328_29_gram565_left_eq : splitChild? row30328Orientation.signs box30328_29_gram565_run0 0 0 5 7 (-179373169228637) false = box30328_29_gram565_left := by decide +kernel

private def box30328_29_gram565_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram565_run0 0 0 5 7 (-179373169228637) true).map Grid.toRows)
private def box30328_29_gram565_right : Option (Grid 12) := box30328_29_gram565_rightRows.map Grid.ofRows
private theorem box30328_29_gram565_right_eq : splitChild? row30328Orientation.signs box30328_29_gram565_run0 0 0 5 7 (-179373169228637) true = box30328_29_gram565_right := by decide +kernel

private def box30328_29_gram566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram565_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_29_gram566_run0 : Option (Grid 12) := box30328_29_gram566_run0Rows.map Grid.ofRows
private theorem box30328_29_gram566_run0_eq : (box30328_29_gram565_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_29_gram566_run0 := by decide +kernel

private theorem box30328_29_gram566_run : box30328_29_gram565_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_29_gram566_run0 :=
  box30328_29_gram566_run0_eq

def box30328_29_gram566 : Tree 12 := .close 1 0x7150
private theorem box30328_29_gram566_checked : box30328_29_gram566.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram565_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram566_run (by decide +kernel)

private def box30328_29_gram567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram565_right.bind (run row30328Orientation.signs 32 0x612061a9a6b59184658360738653538298729172607285326532a1b071b072a06370873076308130321063b881b782b692a6a0b5b3a5b1a5b0a5867380738753825397a26072b0528052a051a6b072a0b37063703170b3105310321063b882b692a6a2b586538253b3a2a67265726072a6b0a1b071b065a0b2a072a0b370a37063703270317063b8b3a7a2b5a0b5b1a5b0a58673a37231726072b052a051a6b0a1b071b0b2a082a072a0b370327063b8a8b7b3a782b6a2b572b5a0b5b1a571a5b0a5ba7586738073a85387535370))).map Grid.toRows)
private def box30328_29_gram567_run0 : Option (Grid 12) := box30328_29_gram567_run0Rows.map Grid.ofRows
private theorem box30328_29_gram567_run0_eq : (box30328_29_gram565_right.bind (run row30328Orientation.signs 32 0x612061a9a6b59184658360738653538298729172607285326532a1b071b072a06370873076308130321063b881b782b692a6a0b5b3a5b1a5b0a5867380738753825397a26072b0528052a051a6b072a0b37063703170b3105310321063b882b692a6a2b586538253b3a2a67265726072a6b0a1b071b065a0b2a072a0b370a37063703270317063b8b3a7a2b5a0b5b1a5b0a58673a37231726072b052a051a6b0a1b071b0b2a082a072a0b370327063b8a8b7b3a782b6a2b572b5a0b5b1a571a5b0a5ba7586738073a85387535370)) = box30328_29_gram567_run0 := by decide +kernel

private def box30328_29_gram567_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram567_run0.bind (run row30328Orientation.signs 32 0x612061a9a6b59184658360738653538298729172607285326532a1b071b072a06370873076308130321063b881b782b692a6a0b5b3a5b1a5b0a5867380738753825397a26072b0528052a051a6b072a0b37063703170b3105310321063b882b692a6a2b586538253b3a2a67265726072a6b0a1b071b065a0b2a072a0b370a37063703270317063b8b3a7a2b5a0b5))).map Grid.toRows)
private def box30328_29_gram567_run32 : Option (Grid 12) := box30328_29_gram567_run32Rows.map Grid.ofRows
private theorem box30328_29_gram567_run32_eq : (box30328_29_gram567_run0.bind (run row30328Orientation.signs 32 0x612061a9a6b59184658360738653538298729172607285326532a1b071b072a06370873076308130321063b881b782b692a6a0b5b3a5b1a5b0a5867380738753825397a26072b0528052a051a6b072a0b37063703170b3105310321063b882b692a6a2b586538253b3a2a67265726072a6b0a1b071b065a0b2a072a0b370a37063703270317063b8b3a7a2b5a0b5)) = box30328_29_gram567_run32 := by decide +kernel

private def box30328_29_gram567_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram567_run32.bind (run row30328Orientation.signs 32 0x612061a9a6b59184658360738653538298729172607285326532a1b071b072a06370873076308130321063b881b782b692a6a0b5b3a5b1a5b0a5867380738753825397a26072b0528052a051a6b0))).map Grid.toRows)
private def box30328_29_gram567_run64 : Option (Grid 12) := box30328_29_gram567_run64Rows.map Grid.ofRows
private theorem box30328_29_gram567_run64_eq : (box30328_29_gram567_run32.bind (run row30328Orientation.signs 32 0x612061a9a6b59184658360738653538298729172607285326532a1b071b072a06370873076308130321063b881b782b692a6a0b5b3a5b1a5b0a5867380738753825397a26072b0528052a051a6b0)) = box30328_29_gram567_run64 := by decide +kernel

private def box30328_29_gram567_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram567_run64.bind (run row30328Orientation.signs 7 0x612061a9a6b59184658360738653))).map Grid.toRows)
private def box30328_29_gram567_run96 : Option (Grid 12) := box30328_29_gram567_run96Rows.map Grid.ofRows
private theorem box30328_29_gram567_run96_eq : (box30328_29_gram567_run64.bind (run row30328Orientation.signs 7 0x612061a9a6b59184658360738653)) = box30328_29_gram567_run96 := by decide +kernel

private theorem box30328_29_gram567_run : box30328_29_gram565_right.bind (run row30328Orientation.signs 103 0x612061a9a6b59184658360738653538298729172607285326532a1b071b072a06370873076308130321063b881b782b692a6a0b5b3a5b1a5b0a5867380738753825397a26072b0528052a051a6b072a0b37063703170b3105310321063b882b692a6a2b586538253b3a2a67265726072a6b0a1b071b065a0b2a072a0b370a37063703270317063b8b3a7a2b5a0b5b1a5b0a58673a37231726072b052a051a6b0a1b071b0b2a082a072a0b370327063b8a8b7b3a782b6a2b572b5a0b5b1a571a5b0a5ba7586738073a85387535370) = box30328_29_gram567_run96 :=
  run_from_eq row30328Orientation.signs 32 71 0x612061a9a6b59184658360738653538298729172607285326532a1b071b072a06370873076308130321063b881b782b692a6a0b5b3a5b1a5b0a5867380738753825397a26072b0528052a051a6b072a0b37063703170b3105310321063b882b692a6a2b586538253b3a2a67265726072a6b0a1b071b065a0b2a072a0b370a37063703270317063b8b3a7a2b5a0b5b1a5b0a58673a37231726072b052a051a6b0a1b071b0b2a082a072a0b370327063b8a8b7b3a782b6a2b572b5a0b5b1a571a5b0a5ba7586738073a85387535370 box30328_29_gram567_run0_eq (run_from_eq row30328Orientation.signs 32 39 0x612061a9a6b59184658360738653538298729172607285326532a1b071b072a06370873076308130321063b881b782b692a6a0b5b3a5b1a5b0a5867380738753825397a26072b0528052a051a6b072a0b37063703170b3105310321063b882b692a6a2b586538253b3a2a67265726072a6b0a1b071b065a0b2a072a0b370a37063703270317063b8b3a7a2b5a0b5 box30328_29_gram567_run32_eq (run_from_eq row30328Orientation.signs 32 7 0x612061a9a6b59184658360738653538298729172607285326532a1b071b072a06370873076308130321063b881b782b692a6a0b5b3a5b1a5b0a5867380738753825397a26072b0528052a051a6b0 box30328_29_gram567_run64_eq (box30328_29_gram567_run96_eq)))

def box30328_29_gram567 : Tree 12 := .close 103 0x612061a9a6b59184658360738653538298729172607285326532a1b071b072a06370873076308130321063b881b782b692a6a0b5b3a5b1a5b0a5867380738753825397a26072b0528052a051a6b072a0b37063703170b3105310321063b882b692a6a2b586538253b3a2a67265726072a6b0a1b071b065a0b2a072a0b370a37063703270317063b8b3a7a2b5a0b5b1a5b0a58673a37231726072b052a051a6b0a1b071b0b2a082a072a0b370327063b8a8b7b3a782b6a2b572b5a0b5b1a571a5b0a5ba7586738073a85387535370
private theorem box30328_29_gram567_checked : box30328_29_gram567.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram565_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram567_run (by decide +kernel)

def box30328_29_gram565 : Tree 12 := .split 4 0x6370607272a0a370 5 7 (-179373169228637) box30328_29_gram566 box30328_29_gram567
private theorem box30328_29_gram565_checked : box30328_29_gram565.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram564_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram565_run box30328_29_gram565_left_eq box30328_29_gram565_right_eq box30328_29_gram566_checked box30328_29_gram567_checked

private def box30328_29_gram568_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram564_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_29_gram568_run0 : Option (Grid 12) := box30328_29_gram568_run0Rows.map Grid.ofRows
private theorem box30328_29_gram568_run0_eq : (box30328_29_gram564_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_29_gram568_run0 := by decide +kernel

private theorem box30328_29_gram568_run : box30328_29_gram564_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_29_gram568_run0 :=
  box30328_29_gram568_run0_eq

def box30328_29_gram568 : Tree 12 := .close 1 0x7150
private theorem box30328_29_gram568_checked : box30328_29_gram568.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram564_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram568_run (by decide +kernel)

def box30328_29_gram564 : Tree 12 := .split 34 0x63723270b2a0b052a051a1b0b2a072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b0522150 0 7 (85577842500922) box30328_29_gram565 box30328_29_gram568
private theorem box30328_29_gram564_checked : box30328_29_gram564.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram563_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram564_run box30328_29_gram564_left_eq box30328_29_gram564_right_eq box30328_29_gram565_checked box30328_29_gram568_checked

private def box30328_29_gram569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram563_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_29_gram569_run0 : Option (Grid 12) := box30328_29_gram569_run0Rows.map Grid.ofRows
private theorem box30328_29_gram569_run0_eq : (box30328_29_gram563_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_29_gram569_run0 := by decide +kernel

private theorem box30328_29_gram569_run : box30328_29_gram563_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_29_gram569_run0 :=
  box30328_29_gram569_run0_eq

def box30328_29_gram569 : Tree 12 := .close 1 0x7150
private theorem box30328_29_gram569_checked : box30328_29_gram569.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram563_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram569_run (by decide +kernel)

def box30328_29_gram563 : Tree 12 := .split 2 0xb2a5ba75 0 5 (175578991040255) box30328_29_gram564 box30328_29_gram569
private theorem box30328_29_gram563_checked : box30328_29_gram563.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram561_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram563_run box30328_29_gram563_left_eq box30328_29_gram563_right_eq box30328_29_gram564_checked box30328_29_gram569_checked

def box30328_29_gram561 : Tree 12 := .split 0 0x0 5 7 (-189358586733260) box30328_29_gram562 box30328_29_gram563
private theorem box30328_29_gram561_checked : box30328_29_gram561.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram560_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram561_run box30328_29_gram561_left_eq box30328_29_gram561_right_eq box30328_29_gram562_checked box30328_29_gram563_checked

private def box30328_29_gram570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram560_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_29_gram570_run0 : Option (Grid 12) := box30328_29_gram570_run0Rows.map Grid.ofRows
private theorem box30328_29_gram570_run0_eq : (box30328_29_gram560_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_29_gram570_run0 := by decide +kernel

private theorem box30328_29_gram570_run : box30328_29_gram560_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_29_gram570_run0 :=
  box30328_29_gram570_run0_eq

def box30328_29_gram570 : Tree 12 := .close 1 0x7150
private theorem box30328_29_gram570_checked : box30328_29_gram570.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram560_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram570_run (by decide +kernel)

def box30328_29_gram560 : Tree 12 := .split 0 0x0 0 7 (96827986068339) box30328_29_gram561 box30328_29_gram570
private theorem box30328_29_gram560_checked : box30328_29_gram560.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram559_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram560_run box30328_29_gram560_left_eq box30328_29_gram560_right_eq box30328_29_gram561_checked box30328_29_gram570_checked

private def box30328_29_gram571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram559_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_29_gram571_run0 : Option (Grid 12) := box30328_29_gram571_run0Rows.map Grid.ofRows
private theorem box30328_29_gram571_run0_eq : (box30328_29_gram559_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_29_gram571_run0 := by decide +kernel

private theorem box30328_29_gram571_run : box30328_29_gram559_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_29_gram571_run0 :=
  box30328_29_gram571_run0_eq

def box30328_29_gram571 : Tree 12 := .close 1 0x7150
private theorem box30328_29_gram571_checked : box30328_29_gram571.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram559_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram571_run (by decide +kernel)

def box30328_29_gram559 : Tree 12 := .split 0 0x0 0 5 (186829134607672) box30328_29_gram560 box30328_29_gram571
theorem box30328_29_gram559_checked : box30328_29_gram559.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram558_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram559_run box30328_29_gram559_left_eq box30328_29_gram559_right_eq box30328_29_gram560_checked box30328_29_gram571_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
