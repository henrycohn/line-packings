module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box05.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box05.Bounds

/-! # Gram checks for row 36647 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_5_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram340_left.bind (run row36647Orientation.signs 7 0x65a2a26565a2a26565a261a5a265))).map Grid.toRows)
private def box36647_5_gram341_run0 : Option (Grid 11) := box36647_5_gram341_run0Rows.map Grid.ofRows
private theorem box36647_5_gram341_run0_eq : (box36647_5_gram340_left.bind (run row36647Orientation.signs 7 0x65a2a26565a2a26565a261a5a265)) = box36647_5_gram341_run0 := by decide +kernel

private theorem box36647_5_gram341_run : box36647_5_gram340_left.bind (run row36647Orientation.signs 7 0x65a2a26565a2a26565a261a5a265) = box36647_5_gram341_run0 :=
  box36647_5_gram341_run0_eq

private def box36647_5_gram341_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram341_run0 0 0 4 5 (120189499548353) false).map Grid.toRows)
private def box36647_5_gram341_left : Option (Grid 11) := box36647_5_gram341_leftRows.map Grid.ofRows
private theorem box36647_5_gram341_left_eq : splitChild? row36647Orientation.signs box36647_5_gram341_run0 0 0 4 5 (120189499548353) false = box36647_5_gram341_left := by decide +kernel

private def box36647_5_gram341_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram341_run0 0 0 4 5 (120189499548353) true).map Grid.toRows)
private def box36647_5_gram341_right : Option (Grid 11) := box36647_5_gram341_rightRows.map Grid.ofRows
private theorem box36647_5_gram341_right_eq : splitChild? row36647Orientation.signs box36647_5_gram341_run0 0 0 4 5 (120189499548353) true = box36647_5_gram341_right := by decide +kernel

private def box36647_5_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram341_left.bind (run row36647Orientation.signs 1 0x9154))).map Grid.toRows)
private def box36647_5_gram342_run0 : Option (Grid 11) := box36647_5_gram342_run0Rows.map Grid.ofRows
private theorem box36647_5_gram342_run0_eq : (box36647_5_gram341_left.bind (run row36647Orientation.signs 1 0x9154)) = box36647_5_gram342_run0 := by decide +kernel

private theorem box36647_5_gram342_run : box36647_5_gram341_left.bind (run row36647Orientation.signs 1 0x9154) = box36647_5_gram342_run0 :=
  box36647_5_gram342_run0_eq

private def box36647_5_gram342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram342_run0 0 0 4 6 (-171261116067001) false).map Grid.toRows)
private def box36647_5_gram342_left : Option (Grid 11) := box36647_5_gram342_leftRows.map Grid.ofRows
private theorem box36647_5_gram342_left_eq : splitChild? row36647Orientation.signs box36647_5_gram342_run0 0 0 4 6 (-171261116067001) false = box36647_5_gram342_left := by decide +kernel

private def box36647_5_gram342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram342_run0 0 0 4 6 (-171261116067001) true).map Grid.toRows)
private def box36647_5_gram342_right : Option (Grid 11) := box36647_5_gram342_rightRows.map Grid.ofRows
private theorem box36647_5_gram342_right_eq : splitChild? row36647Orientation.signs box36647_5_gram342_run0 0 0 4 6 (-171261116067001) true = box36647_5_gram342_right := by decide +kernel

private def box36647_5_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram342_left.bind (run row36647Orientation.signs 8 0x40a8a098807398428742704240a1a96140517492a0626052502182a992a621656154a961425121a6a46542656194a9649864915482a642a6a49686949564))).map Grid.toRows)
private def box36647_5_gram343_run0 : Option (Grid 11) := box36647_5_gram343_run0Rows.map Grid.ofRows
private theorem box36647_5_gram343_run0_eq : (box36647_5_gram342_left.bind (run row36647Orientation.signs 8 0x40a8a098807398428742704240a1a96140517492a0626052502182a992a621656154a961425121a6a46542656194a9649864915482a642a6a49686949564)) = box36647_5_gram343_run0 := by decide +kernel

private def box36647_5_gram343_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram343_run0.bind (run row36647Orientation.signs 8 0x40a8a098807398428742704240a1a96140517492a0626052502182a992a621656154a961425121a6a46542656194))).map Grid.toRows)
private def box36647_5_gram343_run8 : Option (Grid 11) := box36647_5_gram343_run8Rows.map Grid.ofRows
private theorem box36647_5_gram343_run8_eq : (box36647_5_gram343_run0.bind (run row36647Orientation.signs 8 0x40a8a098807398428742704240a1a96140517492a0626052502182a992a621656154a961425121a6a46542656194)) = box36647_5_gram343_run8 := by decide +kernel

private def box36647_5_gram343_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram343_run8.bind (run row36647Orientation.signs 8 0x40a8a098807398428742704240a1a96140517492a0626052502182a992a6))).map Grid.toRows)
private def box36647_5_gram343_run16 : Option (Grid 11) := box36647_5_gram343_run16Rows.map Grid.ofRows
private theorem box36647_5_gram343_run16_eq : (box36647_5_gram343_run8.bind (run row36647Orientation.signs 8 0x40a8a098807398428742704240a1a96140517492a0626052502182a992a6)) = box36647_5_gram343_run16 := by decide +kernel

private def box36647_5_gram343_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram343_run16.bind (run row36647Orientation.signs 7 0x40a8a098807398428742704240a1))).map Grid.toRows)
private def box36647_5_gram343_run24 : Option (Grid 11) := box36647_5_gram343_run24Rows.map Grid.ofRows
private theorem box36647_5_gram343_run24_eq : (box36647_5_gram343_run16.bind (run row36647Orientation.signs 7 0x40a8a098807398428742704240a1)) = box36647_5_gram343_run24 := by decide +kernel

private theorem box36647_5_gram343_run : box36647_5_gram342_left.bind (run row36647Orientation.signs 31 0x40a8a098807398428742704240a1a96140517492a0626052502182a992a621656154a961425121a6a46542656194a9649864915482a642a6a49686949564) = box36647_5_gram343_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0x40a8a098807398428742704240a1a96140517492a0626052502182a992a621656154a961425121a6a46542656194a9649864915482a642a6a49686949564 box36647_5_gram343_run0_eq (run_from_eq row36647Orientation.signs 8 15 0x40a8a098807398428742704240a1a96140517492a0626052502182a992a621656154a961425121a6a46542656194 box36647_5_gram343_run8_eq (run_from_eq row36647Orientation.signs 8 7 0x40a8a098807398428742704240a1a96140517492a0626052502182a992a6 box36647_5_gram343_run16_eq (box36647_5_gram343_run24_eq)))

def box36647_5_gram343 : Tree 11 := .close 31 0x40a8a098807398428742704240a1a96140517492a0626052502182a992a621656154a961425121a6a46542656194a9649864915482a642a6a49686949564
private theorem box36647_5_gram343_checked : box36647_5_gram343.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram342_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram343_run (by decide +kernel)

private def box36647_5_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram342_right.bind (run row36647Orientation.signs 7 0x542121a64265a165615442a66194))).map Grid.toRows)
private def box36647_5_gram344_run0 : Option (Grid 11) := box36647_5_gram344_run0Rows.map Grid.ofRows
private theorem box36647_5_gram344_run0_eq : (box36647_5_gram342_right.bind (run row36647Orientation.signs 7 0x542121a64265a165615442a66194)) = box36647_5_gram344_run0 := by decide +kernel

private theorem box36647_5_gram344_run : box36647_5_gram342_right.bind (run row36647Orientation.signs 7 0x542121a64265a165615442a66194) = box36647_5_gram344_run0 :=
  box36647_5_gram344_run0_eq

def box36647_5_gram344 : Tree 11 := .close 7 0x542121a64265a165615442a66194
private theorem box36647_5_gram344_checked : box36647_5_gram344.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram342_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram344_run (by decide +kernel)

def box36647_5_gram342 : Tree 11 := .split 1 0x9154 4 6 (-171261116067001) box36647_5_gram343 box36647_5_gram344
private theorem box36647_5_gram342_checked : box36647_5_gram342.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram341_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram342_run box36647_5_gram342_left_eq box36647_5_gram342_right_eq box36647_5_gram343_checked box36647_5_gram344_checked

private def box36647_5_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram341_right.bind (run row36647Orientation.signs 2 0x61949154))).map Grid.toRows)
private def box36647_5_gram345_run0 : Option (Grid 11) := box36647_5_gram345_run0Rows.map Grid.ofRows
private theorem box36647_5_gram345_run0_eq : (box36647_5_gram341_right.bind (run row36647Orientation.signs 2 0x61949154)) = box36647_5_gram345_run0 := by decide +kernel

private theorem box36647_5_gram345_run : box36647_5_gram341_right.bind (run row36647Orientation.signs 2 0x61949154) = box36647_5_gram345_run0 :=
  box36647_5_gram345_run0_eq

private def box36647_5_gram345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram345_run0 0 0 4 6 (-171261116067001) false).map Grid.toRows)
private def box36647_5_gram345_left : Option (Grid 11) := box36647_5_gram345_leftRows.map Grid.ofRows
private theorem box36647_5_gram345_left_eq : splitChild? row36647Orientation.signs box36647_5_gram345_run0 0 0 4 6 (-171261116067001) false = box36647_5_gram345_left := by decide +kernel

private def box36647_5_gram345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram345_run0 0 0 4 6 (-171261116067001) true).map Grid.toRows)
private def box36647_5_gram345_right : Option (Grid 11) := box36647_5_gram345_rightRows.map Grid.ofRows
private theorem box36647_5_gram345_right_eq : splitChild? row36647Orientation.signs box36647_5_gram345_run0 0 0 4 6 (-171261116067001) true = box36647_5_gram345_right := by decide +kernel

private def box36647_5_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram345_left.bind (run row36647Orientation.signs 8 0x807387428042704240a182a980a97492a06260529842a96142514051502182a992a642a6a496a465a1652165a9616451615421a66184904181a991a4a9649864a496a4658694))).map Grid.toRows)
private def box36647_5_gram346_run0 : Option (Grid 11) := box36647_5_gram346_run0Rows.map Grid.ofRows
private theorem box36647_5_gram346_run0_eq : (box36647_5_gram345_left.bind (run row36647Orientation.signs 8 0x807387428042704240a182a980a97492a06260529842a96142514051502182a992a642a6a496a465a1652165a9616451615421a66184904181a991a4a9649864a496a4658694)) = box36647_5_gram346_run0 := by decide +kernel

private def box36647_5_gram346_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram346_run0.bind (run row36647Orientation.signs 8 0x807387428042704240a182a980a97492a06260529842a96142514051502182a992a642a6a496a465a1652165a9616451615421a66184))).map Grid.toRows)
private def box36647_5_gram346_run8 : Option (Grid 11) := box36647_5_gram346_run8Rows.map Grid.ofRows
private theorem box36647_5_gram346_run8_eq : (box36647_5_gram346_run0.bind (run row36647Orientation.signs 8 0x807387428042704240a182a980a97492a06260529842a96142514051502182a992a642a6a496a465a1652165a9616451615421a66184)) = box36647_5_gram346_run8 := by decide +kernel

private def box36647_5_gram346_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram346_run8.bind (run row36647Orientation.signs 8 0x807387428042704240a182a980a97492a06260529842a96142514051502182a992a642a6a496))).map Grid.toRows)
private def box36647_5_gram346_run16 : Option (Grid 11) := box36647_5_gram346_run16Rows.map Grid.ofRows
private theorem box36647_5_gram346_run16_eq : (box36647_5_gram346_run8.bind (run row36647Orientation.signs 8 0x807387428042704240a182a980a97492a06260529842a96142514051502182a992a642a6a496)) = box36647_5_gram346_run16 := by decide +kernel

private def box36647_5_gram346_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram346_run16.bind (run row36647Orientation.signs 8 0x807387428042704240a182a980a97492a06260529842))).map Grid.toRows)
private def box36647_5_gram346_run24 : Option (Grid 11) := box36647_5_gram346_run24Rows.map Grid.ofRows
private theorem box36647_5_gram346_run24_eq : (box36647_5_gram346_run16.bind (run row36647Orientation.signs 8 0x807387428042704240a182a980a97492a06260529842)) = box36647_5_gram346_run24 := by decide +kernel

private def box36647_5_gram346_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram346_run24.bind (run row36647Orientation.signs 3 0x807387428042))).map Grid.toRows)
private def box36647_5_gram346_run32 : Option (Grid 11) := box36647_5_gram346_run32Rows.map Grid.ofRows
private theorem box36647_5_gram346_run32_eq : (box36647_5_gram346_run24.bind (run row36647Orientation.signs 3 0x807387428042)) = box36647_5_gram346_run32 := by decide +kernel

private theorem box36647_5_gram346_run : box36647_5_gram345_left.bind (run row36647Orientation.signs 35 0x807387428042704240a182a980a97492a06260529842a96142514051502182a992a642a6a496a465a1652165a9616451615421a66184904181a991a4a9649864a496a4658694) = box36647_5_gram346_run32 :=
  run_from_eq row36647Orientation.signs 8 27 0x807387428042704240a182a980a97492a06260529842a96142514051502182a992a642a6a496a465a1652165a9616451615421a66184904181a991a4a9649864a496a4658694 box36647_5_gram346_run0_eq (run_from_eq row36647Orientation.signs 8 19 0x807387428042704240a182a980a97492a06260529842a96142514051502182a992a642a6a496a465a1652165a9616451615421a66184 box36647_5_gram346_run8_eq (run_from_eq row36647Orientation.signs 8 11 0x807387428042704240a182a980a97492a06260529842a96142514051502182a992a642a6a496 box36647_5_gram346_run16_eq (run_from_eq row36647Orientation.signs 8 3 0x807387428042704240a182a980a97492a06260529842 box36647_5_gram346_run24_eq (box36647_5_gram346_run32_eq))))

def box36647_5_gram346 : Tree 11 := .close 35 0x807387428042704240a182a980a97492a06260529842a96142514051502182a992a642a6a496a465a1652165a9616451615421a66184904181a991a4a9649864a496a4658694
private theorem box36647_5_gram346_checked : box36647_5_gram346.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram345_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram346_run (by decide +kernel)

private def box36647_5_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram345_right.bind (run row36647Orientation.signs 8 0x54a2a4625462425142a621a6a46561949164))).map Grid.toRows)
private def box36647_5_gram347_run0 : Option (Grid 11) := box36647_5_gram347_run0Rows.map Grid.ofRows
private theorem box36647_5_gram347_run0_eq : (box36647_5_gram345_right.bind (run row36647Orientation.signs 8 0x54a2a4625462425142a621a6a46561949164)) = box36647_5_gram347_run0 := by decide +kernel

private def box36647_5_gram347_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram347_run0.bind (run row36647Orientation.signs 1 0x54a2))).map Grid.toRows)
private def box36647_5_gram347_run8 : Option (Grid 11) := box36647_5_gram347_run8Rows.map Grid.ofRows
private theorem box36647_5_gram347_run8_eq : (box36647_5_gram347_run0.bind (run row36647Orientation.signs 1 0x54a2)) = box36647_5_gram347_run8 := by decide +kernel

private theorem box36647_5_gram347_run : box36647_5_gram345_right.bind (run row36647Orientation.signs 9 0x54a2a4625462425142a621a6a46561949164) = box36647_5_gram347_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x54a2a4625462425142a621a6a46561949164 box36647_5_gram347_run0_eq (box36647_5_gram347_run8_eq)

def box36647_5_gram347 : Tree 11 := .close 9 0x54a2a4625462425142a621a6a46561949164
private theorem box36647_5_gram347_checked : box36647_5_gram347.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram345_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram347_run (by decide +kernel)

def box36647_5_gram345 : Tree 11 := .split 2 0x61949154 4 6 (-171261116067001) box36647_5_gram346 box36647_5_gram347
private theorem box36647_5_gram345_checked : box36647_5_gram345.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram341_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram345_run box36647_5_gram345_left_eq box36647_5_gram345_right_eq box36647_5_gram346_checked box36647_5_gram347_checked

def box36647_5_gram341 : Tree 11 := .split 7 0x65a2a26565a2a26565a261a5a265 4 5 (120189499548353) box36647_5_gram342 box36647_5_gram345
theorem box36647_5_gram341_checked : box36647_5_gram341.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram340_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram341_run box36647_5_gram341_left_eq box36647_5_gram341_right_eq box36647_5_gram342_checked box36647_5_gram345_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
