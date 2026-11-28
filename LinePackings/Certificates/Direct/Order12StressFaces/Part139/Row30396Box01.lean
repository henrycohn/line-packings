module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30396Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30396Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30396 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30396_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30396Pattern row30396Cuts (204526754952379, 205265626766245)))).map Grid.toRows)
private def box30396_1_start : Option (Grid 12) := box30396_1_startRows.map Grid.ofRows
private theorem box30396_1_start_eq : (some (angleStart row30396Pattern row30396Cuts (204526754952379, 205265626766245))) = box30396_1_start := by decide +kernel

private def box30396_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_1_start.bind (run row30396Orientation.signs 8 0x6032326075b943a8a984a38472637063))).map Grid.toRows)
private def box30396_1_gram0_run0 : Option (Grid 12) := box30396_1_gram0_run0Rows.map Grid.ofRows
private theorem box30396_1_gram0_run0_eq : (box30396_1_start.bind (run row30396Orientation.signs 8 0x6032326075b943a8a984a38472637063)) = box30396_1_gram0_run0 := by decide +kernel

private theorem box30396_1_gram0_run : box30396_1_start.bind (run row30396Orientation.signs 8 0x6032326075b943a8a984a38472637063) = box30396_1_gram0_run0 :=
  box30396_1_gram0_run0_eq

private def box30396_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_1_gram0_run0 0 0 0 6 (67084269263840) false).map Grid.toRows)
private def box30396_1_gram0_left : Option (Grid 12) := box30396_1_gram0_leftRows.map Grid.ofRows
private theorem box30396_1_gram0_left_eq : splitChild? row30396Orientation.signs box30396_1_gram0_run0 0 0 0 6 (67084269263840) false = box30396_1_gram0_left := by decide +kernel

private def box30396_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_1_gram0_run0 0 0 0 6 (67084269263840) true).map Grid.toRows)
private def box30396_1_gram0_right : Option (Grid 12) := box30396_1_gram0_rightRows.map Grid.ofRows
private theorem box30396_1_gram0_right_eq : splitChild? row30396Orientation.signs box30396_1_gram0_run0 0 0 0 6 (67084269263840) true = box30396_1_gram0_right := by decide +kernel

private def box30396_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_1_gram0_left.bind (run row30396Orientation.signs 11 0x31849140439640813190648061808093906340819086))).map Grid.toRows)
private def box30396_1_gram1_run0 : Option (Grid 12) := box30396_1_gram1_run0Rows.map Grid.ofRows
private theorem box30396_1_gram1_run0_eq : (box30396_1_gram0_left.bind (run row30396Orientation.signs 11 0x31849140439640813190648061808093906340819086)) = box30396_1_gram1_run0 := by decide +kernel

private theorem box30396_1_gram1_run : box30396_1_gram0_left.bind (run row30396Orientation.signs 11 0x31849140439640813190648061808093906340819086) = box30396_1_gram1_run0 :=
  box30396_1_gram1_run0_eq

private def box30396_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_1_gram1_run0 0 0 0 6 (41418899593863) false).map Grid.toRows)
private def box30396_1_gram1_left : Option (Grid 12) := box30396_1_gram1_leftRows.map Grid.ofRows
private theorem box30396_1_gram1_left_eq : splitChild? row30396Orientation.signs box30396_1_gram1_run0 0 0 0 6 (41418899593863) false = box30396_1_gram1_left := by decide +kernel

private def box30396_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_1_gram1_run0 0 0 0 6 (41418899593863) true).map Grid.toRows)
private def box30396_1_gram1_right : Option (Grid 12) := box30396_1_gram1_rightRows.map Grid.ofRows
private theorem box30396_1_gram1_right_eq : splitChild? row30396Orientation.signs box30396_1_gram1_run0 0 0 0 6 (41418899593863) true = box30396_1_gram1_right := by decide +kernel

private def box30396_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_1_gram1_left.bind (run row30396Orientation.signs 32 0x76b0b630763070b9b3a7b097b6a4ba73b0637063ba9276a1b361a361b041a260b16071603160b6407130b3a771b5b195b6a4ba9476a370a3a96340636143b092a361b041918031606430b1953184a08480939163906340636143a06261804360316064306130))).map Grid.toRows)
private def box30396_1_gram2_run0 : Option (Grid 12) := box30396_1_gram2_run0Rows.map Grid.ofRows
private theorem box30396_1_gram2_run0_eq : (box30396_1_gram1_left.bind (run row30396Orientation.signs 32 0x76b0b630763070b9b3a7b097b6a4ba73b0637063ba9276a1b361a361b041a260b16071603160b6407130b3a771b5b195b6a4ba9476a370a3a96340636143b092a361b041918031606430b1953184a08480939163906340636143a06261804360316064306130)) = box30396_1_gram2_run0 := by decide +kernel

private def box30396_1_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_1_gram2_run0.bind (run row30396Orientation.signs 19 0x76b0b630763070b9b3a7b097b6a4ba73b0637063ba9276a1b361a361b041a260b16071603160))).map Grid.toRows)
private def box30396_1_gram2_run32 : Option (Grid 12) := box30396_1_gram2_run32Rows.map Grid.ofRows
private theorem box30396_1_gram2_run32_eq : (box30396_1_gram2_run0.bind (run row30396Orientation.signs 19 0x76b0b630763070b9b3a7b097b6a4ba73b0637063ba9276a1b361a361b041a260b16071603160)) = box30396_1_gram2_run32 := by decide +kernel

private theorem box30396_1_gram2_run : box30396_1_gram1_left.bind (run row30396Orientation.signs 51 0x76b0b630763070b9b3a7b097b6a4ba73b0637063ba9276a1b361a361b041a260b16071603160b6407130b3a771b5b195b6a4ba9476a370a3a96340636143b092a361b041918031606430b1953184a08480939163906340636143a06261804360316064306130) = box30396_1_gram2_run32 :=
  run_from_eq row30396Orientation.signs 32 19 0x76b0b630763070b9b3a7b097b6a4ba73b0637063ba9276a1b361a361b041a260b16071603160b6407130b3a771b5b195b6a4ba9476a370a3a96340636143b092a361b041918031606430b1953184a08480939163906340636143a06261804360316064306130 box30396_1_gram2_run0_eq (box30396_1_gram2_run32_eq)

def box30396_1_gram2 : Tree 12 := .close 51 0x76b0b630763070b9b3a7b097b6a4ba73b0637063ba9276a1b361a361b041a260b16071603160b6407130b3a771b5b195b6a4ba9476a370a3a96340636143b092a361b041918031606430b1953184a08480939163906340636143a06261804360316064306130
private theorem box30396_1_gram2_checked : box30396_1_gram2.checkToFrom row30396Orientation.signs (fun _ => false) box30396_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box30396_1_gram2_run (by decide +kernel)

private def box30396_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_1_gram1_right.bind (run row30396Orientation.signs 32 0xa073a063706370a2a3626032a23072b9a3b732a7b285b8a4ba73a273b863a2637263a063b392ba32b632a360a260a3b7b3a7b2957295b6a4a08476a3a263a0634063ba43b392a3613160a3b792868263ba43b3924081a36161803160928682938093926382639063618032606120))).map Grid.toRows)
private def box30396_1_gram3_run0 : Option (Grid 12) := box30396_1_gram3_run0Rows.map Grid.ofRows
private theorem box30396_1_gram3_run0_eq : (box30396_1_gram1_right.bind (run row30396Orientation.signs 32 0xa073a063706370a2a3626032a23072b9a3b732a7b285b8a4ba73a273b863a2637263a063b392ba32b632a360a260a3b7b3a7b2957295b6a4a08476a3a263a0634063ba43b392a3613160a3b792868263ba43b3924081a36161803160928682938093926382639063618032606120)) = box30396_1_gram3_run0 := by decide +kernel

private def box30396_1_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_1_gram3_run0.bind (run row30396Orientation.signs 23 0xa073a063706370a2a3626032a23072b9a3b732a7b285b8a4ba73a273b863a2637263a063b392ba32b632a360a260))).map Grid.toRows)
private def box30396_1_gram3_run32 : Option (Grid 12) := box30396_1_gram3_run32Rows.map Grid.ofRows
private theorem box30396_1_gram3_run32_eq : (box30396_1_gram3_run0.bind (run row30396Orientation.signs 23 0xa073a063706370a2a3626032a23072b9a3b732a7b285b8a4ba73a273b863a2637263a063b392ba32b632a360a260)) = box30396_1_gram3_run32 := by decide +kernel

private theorem box30396_1_gram3_run : box30396_1_gram1_right.bind (run row30396Orientation.signs 55 0xa073a063706370a2a3626032a23072b9a3b732a7b285b8a4ba73a273b863a2637263a063b392ba32b632a360a260a3b7b3a7b2957295b6a4a08476a3a263a0634063ba43b392a3613160a3b792868263ba43b3924081a36161803160928682938093926382639063618032606120) = box30396_1_gram3_run32 :=
  run_from_eq row30396Orientation.signs 32 23 0xa073a063706370a2a3626032a23072b9a3b732a7b285b8a4ba73a273b863a2637263a063b392ba32b632a360a260a3b7b3a7b2957295b6a4a08476a3a263a0634063ba43b392a3613160a3b792868263ba43b3924081a36161803160928682938093926382639063618032606120 box30396_1_gram3_run0_eq (box30396_1_gram3_run32_eq)

def box30396_1_gram3 : Tree 12 := .close 55 0xa073a063706370a2a3626032a23072b9a3b732a7b285b8a4ba73a273b863a2637263a063b392ba32b632a360a260a3b7b3a7b2957295b6a4a08476a3a263a0634063ba43b392a3613160a3b792868263ba43b3924081a36161803160928682938093926382639063618032606120
private theorem box30396_1_gram3_checked : box30396_1_gram3.checkToFrom row30396Orientation.signs (fun _ => false) box30396_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box30396_1_gram3_run (by decide +kernel)

def box30396_1_gram1 : Tree 12 := .split 11 0x31849140439640813190648061808093906340819086 0 6 (41418899593863) box30396_1_gram2 box30396_1_gram3
private theorem box30396_1_gram1_checked : box30396_1_gram1.checkToFrom row30396Orientation.signs (fun _ => false) box30396_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box30396_1_gram1_run box30396_1_gram1_left_eq box30396_1_gram1_right_eq box30396_1_gram2_checked box30396_1_gram3_checked

private def box30396_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_1_gram0_right.bind (run row30396Orientation.signs 17 0x9286218671b57295b195826365929180618032609086829390638063603232606120))).map Grid.toRows)
private def box30396_1_gram4_run0 : Option (Grid 12) := box30396_1_gram4_run0Rows.map Grid.ofRows
private theorem box30396_1_gram4_run0_eq : (box30396_1_gram0_right.bind (run row30396Orientation.signs 17 0x9286218671b57295b195826365929180618032609086829390638063603232606120)) = box30396_1_gram4_run0 := by decide +kernel

private theorem box30396_1_gram4_run : box30396_1_gram0_right.bind (run row30396Orientation.signs 17 0x9286218671b57295b195826365929180618032609086829390638063603232606120) = box30396_1_gram4_run0 :=
  box30396_1_gram4_run0_eq

private def box30396_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_1_gram4_run0 0 0 0 6 (87419425072796) false).map Grid.toRows)
private def box30396_1_gram4_left : Option (Grid 12) := box30396_1_gram4_leftRows.map Grid.ofRows
private theorem box30396_1_gram4_left_eq : splitChild? row30396Orientation.signs box30396_1_gram4_run0 0 0 0 6 (87419425072796) false = box30396_1_gram4_left := by decide +kernel

private def box30396_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_1_gram4_run0 0 0 0 6 (87419425072796) true).map Grid.toRows)
private def box30396_1_gram4_right : Option (Grid 12) := box30396_1_gram4_rightRows.map Grid.ofRows
private theorem box30396_1_gram4_right_eq : splitChild? row30396Orientation.signs box30396_1_gram4_run0 0 0 0 6 (87419425072796) true = box30396_1_gram4_right := by decide +kernel

private def box30396_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_1_gram4_left.bind (run row30396Orientation.signs 20 0x32a7a273a263726376a1a3616180713072b9a3b7b29576a38063ba43b3927032a361326031606120))).map Grid.toRows)
private def box30396_1_gram5_run0 : Option (Grid 12) := box30396_1_gram5_run0Rows.map Grid.ofRows
private theorem box30396_1_gram5_run0_eq : (box30396_1_gram4_left.bind (run row30396Orientation.signs 20 0x32a7a273a263726376a1a3616180713072b9a3b7b29576a38063ba43b3927032a361326031606120)) = box30396_1_gram5_run0 := by decide +kernel

private theorem box30396_1_gram5_run : box30396_1_gram4_left.bind (run row30396Orientation.signs 20 0x32a7a273a263726376a1a3616180713072b9a3b7b29576a38063ba43b3927032a361326031606120) = box30396_1_gram5_run0 :=
  box30396_1_gram5_run0_eq

def box30396_1_gram5 : Tree 12 := .close 20 0x32a7a273a263726376a1a3616180713072b9a3b7b29576a38063ba43b3927032a361326031606120
private theorem box30396_1_gram5_checked : box30396_1_gram5.checkToFrom row30396Orientation.signs (fun _ => false) box30396_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box30396_1_gram5_run (by decide +kernel)

private def box30396_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_1_gram4_right.bind (run row30396Orientation.signs 25 0xb2737263b39276a161803260763071306120312092862186b295709580938263906350627132603261803260316021606120))).map Grid.toRows)
private def box30396_1_gram6_run0 : Option (Grid 12) := box30396_1_gram6_run0Rows.map Grid.ofRows
private theorem box30396_1_gram6_run0_eq : (box30396_1_gram4_right.bind (run row30396Orientation.signs 25 0xb2737263b39276a161803260763071306120312092862186b295709580938263906350627132603261803260316021606120)) = box30396_1_gram6_run0 := by decide +kernel

private theorem box30396_1_gram6_run : box30396_1_gram4_right.bind (run row30396Orientation.signs 25 0xb2737263b39276a161803260763071306120312092862186b295709580938263906350627132603261803260316021606120) = box30396_1_gram6_run0 :=
  box30396_1_gram6_run0_eq

def box30396_1_gram6 : Tree 12 := .close 25 0xb2737263b39276a161803260763071306120312092862186b295709580938263906350627132603261803260316021606120
private theorem box30396_1_gram6_checked : box30396_1_gram6.checkToFrom row30396Orientation.signs (fun _ => false) box30396_1_gram4_right = true :=
  Tree.checkToFrom_close_eq box30396_1_gram6_run (by decide +kernel)

def box30396_1_gram4 : Tree 12 := .split 17 0x9286218671b57295b195826365929180618032609086829390638063603232606120 0 6 (87419425072796) box30396_1_gram5 box30396_1_gram6
private theorem box30396_1_gram4_checked : box30396_1_gram4.checkToFrom row30396Orientation.signs (fun _ => false) box30396_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box30396_1_gram4_run box30396_1_gram4_left_eq box30396_1_gram4_right_eq box30396_1_gram5_checked box30396_1_gram6_checked

def box30396_1_gram0 : Tree 12 := .split 8 0x6032326075b943a8a984a38472637063 0 6 (67084269263840) box30396_1_gram1 box30396_1_gram4
private theorem box30396_1_gram0_checked : box30396_1_gram0.checkToFrom row30396Orientation.signs (fun _ => false) box30396_1_start = true :=
  Tree.checkToFrom_split_eq box30396_1_gram0_run box30396_1_gram0_left_eq box30396_1_gram0_right_eq box30396_1_gram1_checked box30396_1_gram4_checked

def box30396_1 : CoherenceTree 12 := .box box30396_1_gram0

theorem box30396_1_checked : box30396_1.withAngles row30396Pattern row30396Orientation.signs row30396Cuts
    (fun _ _ => false) (204526754952379, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30396Pattern) (s := row30396Orientation.signs) (cuts := row30396Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 205265626766245)) (t := box30396_1_gram0)
    box30396_1_start_eq box30396_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
