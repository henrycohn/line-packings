module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17149 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17149_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17149Pattern row17149Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box17149_0_start : Option (Grid 12) := box17149_0_startRows.map Grid.ofRows
private theorem box17149_0_start_eq : (some (angleStart row17149Pattern row17149Cuts (203787883138514, 204157319045446))) = box17149_0_start := by decide +kernel

private def box17149_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_0_start.bind (run row17149Orientation.signs 8 0x74a676a4402174a676a474a6a0967642))).map Grid.toRows)
private def box17149_0_gram0_run0 : Option (Grid 12) := box17149_0_gram0_run0Rows.map Grid.ofRows
private theorem box17149_0_gram0_run0_eq : (box17149_0_start.bind (run row17149Orientation.signs 8 0x74a676a4402174a676a474a6a0967642)) = box17149_0_gram0_run0 := by decide +kernel

private theorem box17149_0_gram0_run : box17149_0_start.bind (run row17149Orientation.signs 8 0x74a676a4402174a676a474a6a0967642) = box17149_0_gram0_run0 :=
  box17149_0_gram0_run0_eq

private def box17149_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_0_gram0_run0 0 0 4 5 (108883598559678) false).map Grid.toRows)
private def box17149_0_gram0_left : Option (Grid 12) := box17149_0_gram0_leftRows.map Grid.ofRows
private theorem box17149_0_gram0_left_eq : splitChild? row17149Orientation.signs box17149_0_gram0_run0 0 0 4 5 (108883598559678) false = box17149_0_gram0_left := by decide +kernel

private def box17149_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_0_gram0_run0 0 0 4 5 (108883598559678) true).map Grid.toRows)
private def box17149_0_gram0_right : Option (Grid 12) := box17149_0_gram0_rightRows.map Grid.ofRows
private theorem box17149_0_gram0_right_eq : splitChild? row17149Orientation.signs box17149_0_gram0_run0 0 0 4 5 (108883598559678) true = box17149_0_gram0_right := by decide +kernel

private def box17149_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_0_gram0_left.bind (run row17149Orientation.signs 18 0x74a676a474a676a474a676a474a676a474a676a474a676a474a676a474a676a474a676a4))).map Grid.toRows)
private def box17149_0_gram1_run0 : Option (Grid 12) := box17149_0_gram1_run0Rows.map Grid.ofRows
private theorem box17149_0_gram1_run0_eq : (box17149_0_gram0_left.bind (run row17149Orientation.signs 18 0x74a676a474a676a474a676a474a676a474a676a474a676a474a676a474a676a474a676a4)) = box17149_0_gram1_run0 := by decide +kernel

private theorem box17149_0_gram1_run : box17149_0_gram0_left.bind (run row17149Orientation.signs 18 0x74a676a474a676a474a676a474a676a474a676a474a676a474a676a474a676a474a676a4) = box17149_0_gram1_run0 :=
  box17149_0_gram1_run0_eq

private def box17149_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_0_gram1_run0 0 0 5 6 (113198363713346) false).map Grid.toRows)
private def box17149_0_gram1_left : Option (Grid 12) := box17149_0_gram1_leftRows.map Grid.ofRows
private theorem box17149_0_gram1_left_eq : splitChild? row17149Orientation.signs box17149_0_gram1_run0 0 0 5 6 (113198363713346) false = box17149_0_gram1_left := by decide +kernel

private def box17149_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_0_gram1_run0 0 0 5 6 (113198363713346) true).map Grid.toRows)
private def box17149_0_gram1_right : Option (Grid 12) := box17149_0_gram1_rightRows.map Grid.ofRows
private theorem box17149_0_gram1_right_eq : splitChild? row17149Orientation.signs box17149_0_gram1_run0 0 0 5 6 (113198363713346) true = box17149_0_gram1_right := by decide +kernel

private def box17149_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_0_gram1_left.bind (run row17149Orientation.signs 25 0x704242714031742121407130431074a676a44072734270424031431074a6706576a44072329074a650969265706550627652))).map Grid.toRows)
private def box17149_0_gram2_run0 : Option (Grid 12) := box17149_0_gram2_run0Rows.map Grid.ofRows
private theorem box17149_0_gram2_run0_eq : (box17149_0_gram1_left.bind (run row17149Orientation.signs 25 0x704242714031742121407130431074a676a44072734270424031431074a6706576a44072329074a650969265706550627652)) = box17149_0_gram2_run0 := by decide +kernel

private theorem box17149_0_gram2_run : box17149_0_gram1_left.bind (run row17149Orientation.signs 25 0x704242714031742121407130431074a676a44072734270424031431074a6706576a44072329074a650969265706550627652) = box17149_0_gram2_run0 :=
  box17149_0_gram2_run0_eq

def box17149_0_gram2 : Tree 12 := .close 25 0x704242714031742121407130431074a676a44072734270424031431074a6706576a44072329074a650969265706550627652
private theorem box17149_0_gram2_checked : box17149_0_gram2.checkToFrom row17149Orientation.signs (fun _ => false) box17149_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box17149_0_gram2_run (by decide +kernel)

private def box17149_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_0_gram1_right.bind (run row17149Orientation.signs 4 0x74a676a474a676a4))).map Grid.toRows)
private def box17149_0_gram3_run0 : Option (Grid 12) := box17149_0_gram3_run0Rows.map Grid.ofRows
private theorem box17149_0_gram3_run0_eq : (box17149_0_gram1_right.bind (run row17149Orientation.signs 4 0x74a676a474a676a4)) = box17149_0_gram3_run0 := by decide +kernel

private theorem box17149_0_gram3_run : box17149_0_gram1_right.bind (run row17149Orientation.signs 4 0x74a676a474a676a4) = box17149_0_gram3_run0 :=
  box17149_0_gram3_run0_eq

private def box17149_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_0_gram3_run0 0 0 4 5 (61246738316794) false).map Grid.toRows)
private def box17149_0_gram3_left : Option (Grid 12) := box17149_0_gram3_leftRows.map Grid.ofRows
private theorem box17149_0_gram3_left_eq : splitChild? row17149Orientation.signs box17149_0_gram3_run0 0 0 4 5 (61246738316794) false = box17149_0_gram3_left := by decide +kernel

private def box17149_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_0_gram3_run0 0 0 4 5 (61246738316794) true).map Grid.toRows)
private def box17149_0_gram3_right : Option (Grid 12) := box17149_0_gram3_rightRows.map Grid.ofRows
private theorem box17149_0_gram3_right_eq : splitChild? row17149Orientation.signs box17149_0_gram3_run0 0 0 4 5 (61246738316794) true = box17149_0_gram3_right := by decide +kernel

private def box17149_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_0_gram3_left.bind (run row17149Orientation.signs 2 0x40212140))).map Grid.toRows)
private def box17149_0_gram4_run0 : Option (Grid 12) := box17149_0_gram4_run0Rows.map Grid.ofRows
private theorem box17149_0_gram4_run0_eq : (box17149_0_gram3_left.bind (run row17149Orientation.signs 2 0x40212140)) = box17149_0_gram4_run0 := by decide +kernel

private theorem box17149_0_gram4_run : box17149_0_gram3_left.bind (run row17149Orientation.signs 2 0x40212140) = box17149_0_gram4_run0 :=
  box17149_0_gram4_run0_eq

private def box17149_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_0_gram4_run0 0 0 5 6 (158677841379396) false).map Grid.toRows)
private def box17149_0_gram4_left : Option (Grid 12) := box17149_0_gram4_leftRows.map Grid.ofRows
private theorem box17149_0_gram4_left_eq : splitChild? row17149Orientation.signs box17149_0_gram4_run0 0 0 5 6 (158677841379396) false = box17149_0_gram4_left := by decide +kernel

private def box17149_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_0_gram4_run0 0 0 5 6 (158677841379396) true).map Grid.toRows)
private def box17149_0_gram4_right : Option (Grid 12) := box17149_0_gram4_rightRows.map Grid.ofRows
private theorem box17149_0_gram4_right_eq : splitChild? row17149Orientation.signs box17149_0_gram4_run0 0 0 5 6 (158677841379396) true = box17149_0_gram4_right := by decide +kernel

private def box17149_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_0_gram4_left.bind (run row17149Orientation.signs 17 0x50424021214040727054504240212140407270545042402121404072705450425096))).map Grid.toRows)
private def box17149_0_gram5_run0 : Option (Grid 12) := box17149_0_gram5_run0Rows.map Grid.ofRows
private theorem box17149_0_gram5_run0_eq : (box17149_0_gram4_left.bind (run row17149Orientation.signs 17 0x50424021214040727054504240212140407270545042402121404072705450425096)) = box17149_0_gram5_run0 := by decide +kernel

private theorem box17149_0_gram5_run : box17149_0_gram4_left.bind (run row17149Orientation.signs 17 0x50424021214040727054504240212140407270545042402121404072705450425096) = box17149_0_gram5_run0 :=
  box17149_0_gram5_run0_eq

private def box17149_0_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_0_gram5_run0 0 0 4 5 (37428308195352) false).map Grid.toRows)
private def box17149_0_gram5_left : Option (Grid 12) := box17149_0_gram5_leftRows.map Grid.ofRows
private theorem box17149_0_gram5_left_eq : splitChild? row17149Orientation.signs box17149_0_gram5_run0 0 0 4 5 (37428308195352) false = box17149_0_gram5_left := by decide +kernel

private def box17149_0_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_0_gram5_run0 0 0 4 5 (37428308195352) true).map Grid.toRows)
private def box17149_0_gram5_right : Option (Grid 12) := box17149_0_gram5_rightRows.map Grid.ofRows
private theorem box17149_0_gram5_right_eq : splitChild? row17149Orientation.signs box17149_0_gram5_run0 0 0 4 5 (37428308195352) true = box17149_0_gram5_right := by decide +kernel

private def box17149_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_0_gram5_left.bind (run row17149Orientation.signs 24 0x64a774a676a47650742074a676a44072504240317420431074a640724031765043107054504240314310407270545042))).map Grid.toRows)
private def box17149_0_gram6_run0 : Option (Grid 12) := box17149_0_gram6_run0Rows.map Grid.ofRows
private theorem box17149_0_gram6_run0_eq : (box17149_0_gram5_left.bind (run row17149Orientation.signs 24 0x64a774a676a47650742074a676a44072504240317420431074a640724031765043107054504240314310407270545042)) = box17149_0_gram6_run0 := by decide +kernel

private theorem box17149_0_gram6_run : box17149_0_gram5_left.bind (run row17149Orientation.signs 24 0x64a774a676a47650742074a676a44072504240317420431074a640724031765043107054504240314310407270545042) = box17149_0_gram6_run0 :=
  box17149_0_gram6_run0_eq

def box17149_0_gram6 : Tree 12 := .close 24 0x64a774a676a47650742074a676a44072504240317420431074a640724031765043107054504240314310407270545042
private theorem box17149_0_gram6_checked : box17149_0_gram6.checkToFrom row17149Orientation.signs (fun _ => false) box17149_0_gram5_left = true :=
  Tree.checkToFrom_close_eq box17149_0_gram6_run (by decide +kernel)

private def box17149_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_0_gram5_right.bind (run row17149Orientation.signs 32 0xa542a571a2717540514021407130512074a642a6a276507676a471544072a56276427042504240317420431074a6a27676a476424031713074204310705440727342514250424031214043103210705440724031431070544072504240314310705450424031431040727054))).map Grid.toRows)
private def box17149_0_gram7_run0 : Option (Grid 12) := box17149_0_gram7_run0Rows.map Grid.ofRows
private theorem box17149_0_gram7_run0_eq : (box17149_0_gram5_right.bind (run row17149Orientation.signs 32 0xa542a571a2717540514021407130512074a642a6a276507676a471544072a56276427042504240317420431074a6a27676a476424031713074204310705440727342514250424031214043103210705440724031431070544072504240314310705450424031431040727054)) = box17149_0_gram7_run0 := by decide +kernel

private def box17149_0_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_0_gram7_run0.bind (run row17149Orientation.signs 22 0xa542a571a2717540514021407130512074a642a6a276507676a471544072a562764270425042403174204310))).map Grid.toRows)
private def box17149_0_gram7_run32 : Option (Grid 12) := box17149_0_gram7_run32Rows.map Grid.ofRows
private theorem box17149_0_gram7_run32_eq : (box17149_0_gram7_run0.bind (run row17149Orientation.signs 22 0xa542a571a2717540514021407130512074a642a6a276507676a471544072a562764270425042403174204310)) = box17149_0_gram7_run32 := by decide +kernel

private theorem box17149_0_gram7_run : box17149_0_gram5_right.bind (run row17149Orientation.signs 54 0xa542a571a2717540514021407130512074a642a6a276507676a471544072a56276427042504240317420431074a6a27676a476424031713074204310705440727342514250424031214043103210705440724031431070544072504240314310705450424031431040727054) = box17149_0_gram7_run32 :=
  run_from_eq row17149Orientation.signs 32 22 0xa542a571a2717540514021407130512074a642a6a276507676a471544072a56276427042504240317420431074a6a27676a476424031713074204310705440727342514250424031214043103210705440724031431070544072504240314310705450424031431040727054 box17149_0_gram7_run0_eq (box17149_0_gram7_run32_eq)

def box17149_0_gram7 : Tree 12 := .close 54 0xa542a571a2717540514021407130512074a642a6a276507676a471544072a56276427042504240317420431074a6a27676a476424031713074204310705440727342514250424031214043103210705440724031431070544072504240314310705450424031431040727054
private theorem box17149_0_gram7_checked : box17149_0_gram7.checkToFrom row17149Orientation.signs (fun _ => false) box17149_0_gram5_right = true :=
  Tree.checkToFrom_close_eq box17149_0_gram7_run (by decide +kernel)

def box17149_0_gram5 : Tree 12 := .split 17 0x50424021214040727054504240212140407270545042402121404072705450425096 4 5 (37428308195352) box17149_0_gram6 box17149_0_gram7
private theorem box17149_0_gram5_checked : box17149_0_gram5.checkToFrom row17149Orientation.signs (fun _ => false) box17149_0_gram4_left = true :=
  Tree.checkToFrom_split_eq box17149_0_gram5_run box17149_0_gram5_left_eq box17149_0_gram5_right_eq box17149_0_gram6_checked box17149_0_gram7_checked

private def box17149_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_0_gram4_right.bind (run row17149Orientation.signs 32 0x421021a740a6a27676a4a0647154a0727642514221407130742074a6429676a4a2946052405276427342704240319460742043103210509670546052504240315120431050964072605250424031431050967054605250424031431040727054504240314310405250969265))).map Grid.toRows)
private def box17149_0_gram8_run0 : Option (Grid 12) := box17149_0_gram8_run0Rows.map Grid.ofRows
private theorem box17149_0_gram8_run0_eq : (box17149_0_gram4_right.bind (run row17149Orientation.signs 32 0x421021a740a6a27676a4a0647154a0727642514221407130742074a6429676a4a2946052405276427342704240319460742043103210509670546052504240315120431050964072605250424031431050967054605250424031431040727054504240314310405250969265)) = box17149_0_gram8_run0 := by decide +kernel

private def box17149_0_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_0_gram8_run0.bind (run row17149Orientation.signs 22 0x421021a740a6a27676a4a0647154a0727642514221407130742074a6429676a4a29460524052764273427042))).map Grid.toRows)
private def box17149_0_gram8_run32 : Option (Grid 12) := box17149_0_gram8_run32Rows.map Grid.ofRows
private theorem box17149_0_gram8_run32_eq : (box17149_0_gram8_run0.bind (run row17149Orientation.signs 22 0x421021a740a6a27676a4a0647154a0727642514221407130742074a6429676a4a29460524052764273427042)) = box17149_0_gram8_run32 := by decide +kernel

private theorem box17149_0_gram8_run : box17149_0_gram4_right.bind (run row17149Orientation.signs 54 0x421021a740a6a27676a4a0647154a0727642514221407130742074a6429676a4a2946052405276427342704240319460742043103210509670546052504240315120431050964072605250424031431050967054605250424031431040727054504240314310405250969265) = box17149_0_gram8_run32 :=
  run_from_eq row17149Orientation.signs 32 22 0x421021a740a6a27676a4a0647154a0727642514221407130742074a6429676a4a2946052405276427342704240319460742043103210509670546052504240315120431050964072605250424031431050967054605250424031431040727054504240314310405250969265 box17149_0_gram8_run0_eq (box17149_0_gram8_run32_eq)

def box17149_0_gram8 : Tree 12 := .close 54 0x421021a740a6a27676a4a0647154a0727642514221407130742074a6429676a4a2946052405276427342704240319460742043103210509670546052504240315120431050964072605250424031431050967054605250424031431040727054504240314310405250969265
private theorem box17149_0_gram8_checked : box17149_0_gram8.checkToFrom row17149Orientation.signs (fun _ => false) box17149_0_gram4_right = true :=
  Tree.checkToFrom_close_eq box17149_0_gram8_run (by decide +kernel)

def box17149_0_gram4 : Tree 12 := .split 2 0x40212140 5 6 (158677841379396) box17149_0_gram5 box17149_0_gram8
private theorem box17149_0_gram4_checked : box17149_0_gram4.checkToFrom row17149Orientation.signs (fun _ => false) box17149_0_gram3_left = true :=
  Tree.checkToFrom_split_eq box17149_0_gram4_run box17149_0_gram4_left_eq box17149_0_gram4_right_eq box17149_0_gram5_checked box17149_0_gram8_checked

private def box17149_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_0_gram3_right.bind (run row17149Orientation.signs 2 0x50966542))).map Grid.toRows)
private def box17149_0_gram9_run0 : Option (Grid 12) := box17149_0_gram9_run0Rows.map Grid.ofRows
private theorem box17149_0_gram9_run0_eq : (box17149_0_gram3_right.bind (run row17149Orientation.signs 2 0x50966542)) = box17149_0_gram9_run0 := by decide +kernel

private theorem box17149_0_gram9_run : box17149_0_gram3_right.bind (run row17149Orientation.signs 2 0x50966542) = box17149_0_gram9_run0 :=
  box17149_0_gram9_run0_eq

private def box17149_0_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_0_gram9_run0 0 0 5 6 (146968149258927) false).map Grid.toRows)
private def box17149_0_gram9_left : Option (Grid 12) := box17149_0_gram9_leftRows.map Grid.ofRows
private theorem box17149_0_gram9_left_eq : splitChild? row17149Orientation.signs box17149_0_gram9_run0 0 0 5 6 (146968149258927) false = box17149_0_gram9_left := by decide +kernel

private def box17149_0_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_0_gram9_run0 0 0 5 6 (146968149258927) true).map Grid.toRows)
private def box17149_0_gram9_right : Option (Grid 12) := box17149_0_gram9_rightRows.map Grid.ofRows
private theorem box17149_0_gram9_right_eq : splitChild? row17149Orientation.signs box17149_0_gram9_run0 0 0 5 6 (146968149258927) true = box17149_0_gram9_right := by decide +kernel

private def box17149_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_0_gram9_left.bind (run row17149Orientation.signs 2 0x97629265))).map Grid.toRows)
private def box17149_0_gram10_run0 : Option (Grid 12) := box17149_0_gram10_run0Rows.map Grid.ofRows
private theorem box17149_0_gram10_run0_eq : (box17149_0_gram9_left.bind (run row17149Orientation.signs 2 0x97629265)) = box17149_0_gram10_run0 := by decide +kernel

private theorem box17149_0_gram10_run : box17149_0_gram9_left.bind (run row17149Orientation.signs 2 0x97629265) = box17149_0_gram10_run0 :=
  box17149_0_gram10_run0_eq

private def box17149_0_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_0_gram10_run0 0 0 4 5 (85065168438236) false).map Grid.toRows)
private def box17149_0_gram10_left : Option (Grid 12) := box17149_0_gram10_leftRows.map Grid.ofRows
private theorem box17149_0_gram10_left_eq : splitChild? row17149Orientation.signs box17149_0_gram10_run0 0 0 4 5 (85065168438236) false = box17149_0_gram10_left := by decide +kernel

private def box17149_0_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_0_gram10_run0 0 0 4 5 (85065168438236) true).map Grid.toRows)
private def box17149_0_gram10_right : Option (Grid 12) := box17149_0_gram10_rightRows.map Grid.ofRows
private theorem box17149_0_gram10_right_eq : splitChild? row17149Orientation.signs box17149_0_gram10_run0 0 0 4 5 (85065168438236) true = box17149_0_gram10_right := by decide +kernel

private def box17149_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_0_gram10_left.bind (run row17149Orientation.signs 1 0xb254))).map Grid.toRows)
private def box17149_0_gram11_run0 : Option (Grid 12) := box17149_0_gram11_run0Rows.map Grid.ofRows
private theorem box17149_0_gram11_run0_eq : (box17149_0_gram10_left.bind (run row17149Orientation.signs 1 0xb254)) = box17149_0_gram11_run0 := by decide +kernel

private theorem box17149_0_gram11_run : box17149_0_gram10_left.bind (run row17149Orientation.signs 1 0xb254) = box17149_0_gram11_run0 :=
  box17149_0_gram11_run0_eq

private def box17149_0_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_0_gram11_run0 0 0 5 6 (130083256486136) false).map Grid.toRows)
private def box17149_0_gram11_left : Option (Grid 12) := box17149_0_gram11_leftRows.map Grid.ofRows
private theorem box17149_0_gram11_left_eq : splitChild? row17149Orientation.signs box17149_0_gram11_run0 0 0 5 6 (130083256486136) false = box17149_0_gram11_left := by decide +kernel

private def box17149_0_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_0_gram11_run0 0 0 5 6 (130083256486136) true).map Grid.toRows)
private def box17149_0_gram11_right : Option (Grid 12) := box17149_0_gram11_rightRows.map Grid.ofRows
private theorem box17149_0_gram11_right_eq : splitChild? row17149Orientation.signs box17149_0_gram11_run0 0 0 5 6 (130083256486136) true = box17149_0_gram11_right := by decide +kernel

private def box17149_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_0_gram11_left.bind (run row17149Orientation.signs 32 0xa2712140713071a5a295a5b4ba62a5627342514270424031ba212140431074a6a27676a470544072b142504240312140431074a6706576a471a44072329074a65096b265926570657652))).map Grid.toRows)
private def box17149_0_gram12_run0 : Option (Grid 12) := box17149_0_gram12_run0Rows.map Grid.ofRows
private theorem box17149_0_gram12_run0_eq : (box17149_0_gram11_left.bind (run row17149Orientation.signs 32 0xa2712140713071a5a295a5b4ba62a5627342514270424031ba212140431074a6a27676a470544072b142504240312140431074a6706576a471a44072329074a65096b265926570657652)) = box17149_0_gram12_run0 := by decide +kernel

private def box17149_0_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_0_gram12_run0.bind (run row17149Orientation.signs 5 0xa2712140713071a5a295))).map Grid.toRows)
private def box17149_0_gram12_run32 : Option (Grid 12) := box17149_0_gram12_run32Rows.map Grid.ofRows
private theorem box17149_0_gram12_run32_eq : (box17149_0_gram12_run0.bind (run row17149Orientation.signs 5 0xa2712140713071a5a295)) = box17149_0_gram12_run32 := by decide +kernel

private theorem box17149_0_gram12_run : box17149_0_gram11_left.bind (run row17149Orientation.signs 37 0xa2712140713071a5a295a5b4ba62a5627342514270424031ba212140431074a6a27676a470544072b142504240312140431074a6706576a471a44072329074a65096b265926570657652) = box17149_0_gram12_run32 :=
  run_from_eq row17149Orientation.signs 32 5 0xa2712140713071a5a295a5b4ba62a5627342514270424031ba212140431074a6a27676a470544072b142504240312140431074a6706576a471a44072329074a65096b265926570657652 box17149_0_gram12_run0_eq (box17149_0_gram12_run32_eq)

def box17149_0_gram12 : Tree 12 := .close 37 0xa2712140713071a5a295a5b4ba62a5627342514270424031ba212140431074a6a27676a470544072b142504240312140431074a6706576a471a44072329074a65096b265926570657652
private theorem box17149_0_gram12_checked : box17149_0_gram12.checkToFrom row17149Orientation.signs (fun _ => false) box17149_0_gram11_left = true :=
  Tree.checkToFrom_close_eq box17149_0_gram12_run (by decide +kernel)

private def box17149_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_0_gram11_right.bind (run row17149Orientation.signs 32 0x72a1a271a26021407130731071a5a0647054407260527342514250424031214071204310321051a940a6509674a5a5b471a4a0947054a0724072ba62a5626052509674a5b254a2547054a5629462605251424021214042965096a29594659265a564))).map Grid.toRows)
private def box17149_0_gram13_run0 : Option (Grid 12) := box17149_0_gram13_run0Rows.map Grid.ofRows
private theorem box17149_0_gram13_run0_eq : (box17149_0_gram11_right.bind (run row17149Orientation.signs 32 0x72a1a271a26021407130731071a5a0647054407260527342514250424031214071204310321051a940a6509674a5a5b471a4a0947054a0724072ba62a5626052509674a5b254a2547054a5629462605251424021214042965096a29594659265a564)) = box17149_0_gram13_run0 := by decide +kernel

private def box17149_0_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_0_gram13_run0.bind (run row17149Orientation.signs 17 0x72a1a271a26021407130731071a5a064705440726052734251425042403121407120))).map Grid.toRows)
private def box17149_0_gram13_run32 : Option (Grid 12) := box17149_0_gram13_run32Rows.map Grid.ofRows
private theorem box17149_0_gram13_run32_eq : (box17149_0_gram13_run0.bind (run row17149Orientation.signs 17 0x72a1a271a26021407130731071a5a064705440726052734251425042403121407120)) = box17149_0_gram13_run32 := by decide +kernel

private theorem box17149_0_gram13_run : box17149_0_gram11_right.bind (run row17149Orientation.signs 49 0x72a1a271a26021407130731071a5a0647054407260527342514250424031214071204310321051a940a6509674a5a5b471a4a0947054a0724072ba62a5626052509674a5b254a2547054a5629462605251424021214042965096a29594659265a564) = box17149_0_gram13_run32 :=
  run_from_eq row17149Orientation.signs 32 17 0x72a1a271a26021407130731071a5a0647054407260527342514250424031214071204310321051a940a6509674a5a5b471a4a0947054a0724072ba62a5626052509674a5b254a2547054a5629462605251424021214042965096a29594659265a564 box17149_0_gram13_run0_eq (box17149_0_gram13_run32_eq)

def box17149_0_gram13 : Tree 12 := .close 49 0x72a1a271a26021407130731071a5a0647054407260527342514250424031214071204310321051a940a6509674a5a5b471a4a0947054a0724072ba62a5626052509674a5b254a2547054a5629462605251424021214042965096a29594659265a564
private theorem box17149_0_gram13_checked : box17149_0_gram13.checkToFrom row17149Orientation.signs (fun _ => false) box17149_0_gram11_right = true :=
  Tree.checkToFrom_close_eq box17149_0_gram13_run (by decide +kernel)

def box17149_0_gram11 : Tree 12 := .split 1 0xb254 5 6 (130083256486136) box17149_0_gram12 box17149_0_gram13
private theorem box17149_0_gram11_checked : box17149_0_gram11.checkToFrom row17149Orientation.signs (fun _ => false) box17149_0_gram10_left = true :=
  Tree.checkToFrom_split_eq box17149_0_gram11_run box17149_0_gram11_left_eq box17149_0_gram11_right_eq box17149_0_gram12_checked box17149_0_gram13_checked

private def box17149_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_0_gram10_right.bind (run row17149Orientation.signs 32 0x70a997a574a5a5b4a0649783a0724072ba62a56273424031431074a5a5b4a2b470544072ba6298a14031ba60431070544072a562b04240314310321074a5a294a0947054a0724072a562403194604310a2947054407240319460431074a570544072a5624031431074a5a29470544072a562403194604310a29470544072402194602140705440724021214074a57054a56240212140a2949465a564b254))).map Grid.toRows)
private def box17149_0_gram14_run0 : Option (Grid 12) := box17149_0_gram14_run0Rows.map Grid.ofRows
private theorem box17149_0_gram14_run0_eq : (box17149_0_gram10_right.bind (run row17149Orientation.signs 32 0x70a997a574a5a5b4a0649783a0724072ba62a56273424031431074a5a5b4a2b470544072ba6298a14031ba60431070544072a562b04240314310321074a5a294a0947054a0724072a562403194604310a2947054407240319460431074a570544072a5624031431074a5a29470544072a562403194604310a29470544072402194602140705440724021214074a57054a56240212140a2949465a564b254)) = box17149_0_gram14_run0 := by decide +kernel

private def box17149_0_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_0_gram14_run0.bind (run row17149Orientation.signs 32 0x70a997a574a5a5b4a0649783a0724072ba62a56273424031431074a5a5b4a2b470544072ba6298a14031ba60431070544072a562b04240314310321074a5a294a0947054a0724072a562403194604310a2947054407240319460431074a5))).map Grid.toRows)
private def box17149_0_gram14_run32 : Option (Grid 12) := box17149_0_gram14_run32Rows.map Grid.ofRows
private theorem box17149_0_gram14_run32_eq : (box17149_0_gram14_run0.bind (run row17149Orientation.signs 32 0x70a997a574a5a5b4a0649783a0724072ba62a56273424031431074a5a5b4a2b470544072ba6298a14031ba60431070544072a562b04240314310321074a5a294a0947054a0724072a562403194604310a2947054407240319460431074a5)) = box17149_0_gram14_run32 := by decide +kernel

private def box17149_0_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_0_gram14_run32.bind (run row17149Orientation.signs 15 0x70a997a574a5a5b4a0649783a0724072ba62a56273424031431074a5a5b4))).map Grid.toRows)
private def box17149_0_gram14_run64 : Option (Grid 12) := box17149_0_gram14_run64Rows.map Grid.ofRows
private theorem box17149_0_gram14_run64_eq : (box17149_0_gram14_run32.bind (run row17149Orientation.signs 15 0x70a997a574a5a5b4a0649783a0724072ba62a56273424031431074a5a5b4)) = box17149_0_gram14_run64 := by decide +kernel

private theorem box17149_0_gram14_run : box17149_0_gram10_right.bind (run row17149Orientation.signs 79 0x70a997a574a5a5b4a0649783a0724072ba62a56273424031431074a5a5b4a2b470544072ba6298a14031ba60431070544072a562b04240314310321074a5a294a0947054a0724072a562403194604310a2947054407240319460431074a570544072a5624031431074a5a29470544072a562403194604310a29470544072402194602140705440724021214074a57054a56240212140a2949465a564b254) = box17149_0_gram14_run64 :=
  run_from_eq row17149Orientation.signs 32 47 0x70a997a574a5a5b4a0649783a0724072ba62a56273424031431074a5a5b4a2b470544072ba6298a14031ba60431070544072a562b04240314310321074a5a294a0947054a0724072a562403194604310a2947054407240319460431074a570544072a5624031431074a5a29470544072a562403194604310a29470544072402194602140705440724021214074a57054a56240212140a2949465a564b254 box17149_0_gram14_run0_eq (run_from_eq row17149Orientation.signs 32 15 0x70a997a574a5a5b4a0649783a0724072ba62a56273424031431074a5a5b4a2b470544072ba6298a14031ba60431070544072a562b04240314310321074a5a294a0947054a0724072a562403194604310a2947054407240319460431074a5 box17149_0_gram14_run32_eq (box17149_0_gram14_run64_eq))

private def box17149_0_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_0_gram14_run64 0 0 5 6 (130083256486136) false).map Grid.toRows)
private def box17149_0_gram14_left : Option (Grid 12) := box17149_0_gram14_leftRows.map Grid.ofRows
private theorem box17149_0_gram14_left_eq : splitChild? row17149Orientation.signs box17149_0_gram14_run64 0 0 5 6 (130083256486136) false = box17149_0_gram14_left := by decide +kernel

private def box17149_0_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_0_gram14_run64 0 0 5 6 (130083256486136) true).map Grid.toRows)
private def box17149_0_gram14_right : Option (Grid 12) := box17149_0_gram14_rightRows.map Grid.ofRows
private theorem box17149_0_gram14_right_eq : splitChild? row17149Orientation.signs box17149_0_gram14_run64 0 0 5 6 (130083256486136) true = box17149_0_gram14_right := by decide +kernel

private def box17149_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_0_gram14_left.bind (run row17149Orientation.signs 5 0x64a774a676a476527420))).map Grid.toRows)
private def box17149_0_gram15_run0 : Option (Grid 12) := box17149_0_gram15_run0Rows.map Grid.ofRows
private theorem box17149_0_gram15_run0_eq : (box17149_0_gram14_left.bind (run row17149Orientation.signs 5 0x64a774a676a476527420)) = box17149_0_gram15_run0 := by decide +kernel

private theorem box17149_0_gram15_run : box17149_0_gram14_left.bind (run row17149Orientation.signs 5 0x64a774a676a476527420) = box17149_0_gram15_run0 :=
  box17149_0_gram15_run0_eq

def box17149_0_gram15 : Tree 12 := .close 5 0x64a774a676a476527420
private theorem box17149_0_gram15_checked : box17149_0_gram15.checkToFrom row17149Orientation.signs (fun _ => false) box17149_0_gram14_left = true :=
  Tree.checkToFrom_close_eq box17149_0_gram15_run (by decide +kernel)

private def box17149_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_0_gram14_right.bind (run row17149Orientation.signs 1 0x6054))).map Grid.toRows)
private def box17149_0_gram16_run0 : Option (Grid 12) := box17149_0_gram16_run0Rows.map Grid.ofRows
private theorem box17149_0_gram16_run0_eq : (box17149_0_gram14_right.bind (run row17149Orientation.signs 1 0x6054)) = box17149_0_gram16_run0 := by decide +kernel

private theorem box17149_0_gram16_run : box17149_0_gram14_right.bind (run row17149Orientation.signs 1 0x6054) = box17149_0_gram16_run0 :=
  box17149_0_gram16_run0_eq

def box17149_0_gram16 : Tree 12 := .close 1 0x6054
private theorem box17149_0_gram16_checked : box17149_0_gram16.checkToFrom row17149Orientation.signs (fun _ => false) box17149_0_gram14_right = true :=
  Tree.checkToFrom_close_eq box17149_0_gram16_run (by decide +kernel)

def box17149_0_gram14 : Tree 12 := .split 79 0x70a997a574a5a5b4a0649783a0724072ba62a56273424031431074a5a5b4a2b470544072ba6298a14031ba60431070544072a562b04240314310321074a5a294a0947054a0724072a562403194604310a2947054407240319460431074a570544072a5624031431074a5a29470544072a562403194604310a29470544072402194602140705440724021214074a57054a56240212140a2949465a564b254 5 6 (130083256486136) box17149_0_gram15 box17149_0_gram16
private theorem box17149_0_gram14_checked : box17149_0_gram14.checkToFrom row17149Orientation.signs (fun _ => false) box17149_0_gram10_right = true :=
  Tree.checkToFrom_split_eq box17149_0_gram14_run box17149_0_gram14_left_eq box17149_0_gram14_right_eq box17149_0_gram15_checked box17149_0_gram16_checked

def box17149_0_gram10 : Tree 12 := .split 2 0x97629265 4 5 (85065168438236) box17149_0_gram11 box17149_0_gram14
private theorem box17149_0_gram10_checked : box17149_0_gram10.checkToFrom row17149Orientation.signs (fun _ => false) box17149_0_gram9_left = true :=
  Tree.checkToFrom_split_eq box17149_0_gram10_run box17149_0_gram10_left_eq box17149_0_gram10_right_eq box17149_0_gram11_checked box17149_0_gram14_checked

private def box17149_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_0_gram9_right.bind (run row17149Orientation.signs 1 0x6054))).map Grid.toRows)
private def box17149_0_gram17_run0 : Option (Grid 12) := box17149_0_gram17_run0Rows.map Grid.ofRows
private theorem box17149_0_gram17_run0_eq : (box17149_0_gram9_right.bind (run row17149Orientation.signs 1 0x6054)) = box17149_0_gram17_run0 := by decide +kernel

private theorem box17149_0_gram17_run : box17149_0_gram9_right.bind (run row17149Orientation.signs 1 0x6054) = box17149_0_gram17_run0 :=
  box17149_0_gram17_run0_eq

def box17149_0_gram17 : Tree 12 := .close 1 0x6054
private theorem box17149_0_gram17_checked : box17149_0_gram17.checkToFrom row17149Orientation.signs (fun _ => false) box17149_0_gram9_right = true :=
  Tree.checkToFrom_close_eq box17149_0_gram17_run (by decide +kernel)

def box17149_0_gram9 : Tree 12 := .split 2 0x50966542 5 6 (146968149258927) box17149_0_gram10 box17149_0_gram17
private theorem box17149_0_gram9_checked : box17149_0_gram9.checkToFrom row17149Orientation.signs (fun _ => false) box17149_0_gram3_right = true :=
  Tree.checkToFrom_split_eq box17149_0_gram9_run box17149_0_gram9_left_eq box17149_0_gram9_right_eq box17149_0_gram10_checked box17149_0_gram17_checked

def box17149_0_gram3 : Tree 12 := .split 4 0x74a676a474a676a4 4 5 (61246738316794) box17149_0_gram4 box17149_0_gram9
private theorem box17149_0_gram3_checked : box17149_0_gram3.checkToFrom row17149Orientation.signs (fun _ => false) box17149_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box17149_0_gram3_run box17149_0_gram3_left_eq box17149_0_gram3_right_eq box17149_0_gram4_checked box17149_0_gram9_checked

def box17149_0_gram1 : Tree 12 := .split 18 0x74a676a474a676a474a676a474a676a474a676a474a676a474a676a474a676a474a676a4 5 6 (113198363713346) box17149_0_gram2 box17149_0_gram3
private theorem box17149_0_gram1_checked : box17149_0_gram1.checkToFrom row17149Orientation.signs (fun _ => false) box17149_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box17149_0_gram1_run box17149_0_gram1_left_eq box17149_0_gram1_right_eq box17149_0_gram2_checked box17149_0_gram3_checked

private def box17149_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_0_gram0_right.bind (run row17149Orientation.signs 26 0x407270424031431074a676a440724031431074a6706576a4407274a65096706576a476426542659074a642b576a4506276526542))).map Grid.toRows)
private def box17149_0_gram18_run0 : Option (Grid 12) := box17149_0_gram18_run0Rows.map Grid.ofRows
private theorem box17149_0_gram18_run0_eq : (box17149_0_gram0_right.bind (run row17149Orientation.signs 26 0x407270424031431074a676a440724031431074a6706576a4407274a65096706576a476426542659074a642b576a4506276526542)) = box17149_0_gram18_run0 := by decide +kernel

private theorem box17149_0_gram18_run : box17149_0_gram0_right.bind (run row17149Orientation.signs 26 0x407270424031431074a676a440724031431074a6706576a4407274a65096706576a476426542659074a642b576a4506276526542) = box17149_0_gram18_run0 :=
  box17149_0_gram18_run0_eq

def box17149_0_gram18 : Tree 12 := .close 26 0x407270424031431074a676a440724031431074a6706576a4407274a65096706576a476426542659074a642b576a4506276526542
private theorem box17149_0_gram18_checked : box17149_0_gram18.checkToFrom row17149Orientation.signs (fun _ => false) box17149_0_gram0_right = true :=
  Tree.checkToFrom_close_eq box17149_0_gram18_run (by decide +kernel)

def box17149_0_gram0 : Tree 12 := .split 8 0x74a676a4402174a676a474a6a0967642 4 5 (108883598559678) box17149_0_gram1 box17149_0_gram18
private theorem box17149_0_gram0_checked : box17149_0_gram0.checkToFrom row17149Orientation.signs (fun _ => false) box17149_0_start = true :=
  Tree.checkToFrom_split_eq box17149_0_gram0_run box17149_0_gram0_left_eq box17149_0_gram0_right_eq box17149_0_gram1_checked box17149_0_gram18_checked

def box17149_0 : CoherenceTree 12 := .box box17149_0_gram0

theorem box17149_0_checked : box17149_0.withAngles row17149Pattern row17149Orientation.signs row17149Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17149Pattern) (s := row17149Orientation.signs) (cuts := row17149Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box17149_0_gram0)
    box17149_0_start_eq box17149_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
