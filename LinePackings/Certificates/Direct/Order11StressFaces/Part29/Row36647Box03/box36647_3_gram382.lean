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
private def box36647_3_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram354_right.bind (run row36647Orientation.signs 3 0x915495a69276))).map Grid.toRows)
private def box36647_3_gram382_run0 : Option (Grid 11) := box36647_3_gram382_run0Rows.map Grid.ofRows
private theorem box36647_3_gram382_run0_eq : (box36647_3_gram354_right.bind (run row36647Orientation.signs 3 0x915495a69276)) = box36647_3_gram382_run0 := by decide +kernel

private theorem box36647_3_gram382_run : box36647_3_gram354_right.bind (run row36647Orientation.signs 3 0x915495a69276) = box36647_3_gram382_run0 :=
  box36647_3_gram382_run0_eq

private def box36647_3_gram382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram382_run0 0 0 4 6 (-144482044541166) false).map Grid.toRows)
private def box36647_3_gram382_left : Option (Grid 11) := box36647_3_gram382_leftRows.map Grid.ofRows
private theorem box36647_3_gram382_left_eq : splitChild? row36647Orientation.signs box36647_3_gram382_run0 0 0 4 6 (-144482044541166) false = box36647_3_gram382_left := by decide +kernel

private def box36647_3_gram382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram382_run0 0 0 4 6 (-144482044541166) true).map Grid.toRows)
private def box36647_3_gram382_right : Option (Grid 11) := box36647_3_gram382_rightRows.map Grid.ofRows
private theorem box36647_3_gram382_right_eq : splitChild? row36647Orientation.signs box36647_3_gram382_run0 0 0 4 6 (-144482044541166) true = box36647_3_gram382_right := by decide +kernel

private def box36647_3_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram382_left.bind (run row36647Orientation.signs 3 0xa49698648654))).map Grid.toRows)
private def box36647_3_gram383_run0 : Option (Grid 11) := box36647_3_gram383_run0Rows.map Grid.ofRows
private theorem box36647_3_gram383_run0_eq : (box36647_3_gram382_left.bind (run row36647Orientation.signs 3 0xa49698648654)) = box36647_3_gram383_run0 := by decide +kernel

private theorem box36647_3_gram383_run : box36647_3_gram382_left.bind (run row36647Orientation.signs 3 0xa49698648654) = box36647_3_gram383_run0 :=
  box36647_3_gram383_run0_eq

private def box36647_3_gram383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram383_run0 0 0 5 6 (170209619367749) false).map Grid.toRows)
private def box36647_3_gram383_left : Option (Grid 11) := box36647_3_gram383_leftRows.map Grid.ofRows
private theorem box36647_3_gram383_left_eq : splitChild? row36647Orientation.signs box36647_3_gram383_run0 0 0 5 6 (170209619367749) false = box36647_3_gram383_left := by decide +kernel

private def box36647_3_gram383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram383_run0 0 0 5 6 (170209619367749) true).map Grid.toRows)
private def box36647_3_gram383_right : Option (Grid 11) := box36647_3_gram383_rightRows.map Grid.ofRows
private theorem box36647_3_gram383_right_eq : splitChild? row36647Orientation.signs box36647_3_gram383_run0 0 0 5 6 (170209619367749) true = box36647_3_gram383_right := by decide +kernel

private def box36647_3_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram383_left.bind (run row36647Orientation.signs 8 0x92767694745171a2615242a521a5a265))).map Grid.toRows)
private def box36647_3_gram384_run0 : Option (Grid 11) := box36647_3_gram384_run0Rows.map Grid.ofRows
private theorem box36647_3_gram384_run0_eq : (box36647_3_gram383_left.bind (run row36647Orientation.signs 8 0x92767694745171a2615242a521a5a265)) = box36647_3_gram384_run0 := by decide +kernel

private theorem box36647_3_gram384_run : box36647_3_gram383_left.bind (run row36647Orientation.signs 8 0x92767694745171a2615242a521a5a265) = box36647_3_gram384_run0 :=
  box36647_3_gram384_run0_eq

private def box36647_3_gram384_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram384_run0 0 0 4 5 (118754469714581) false).map Grid.toRows)
private def box36647_3_gram384_left : Option (Grid 11) := box36647_3_gram384_leftRows.map Grid.ofRows
private theorem box36647_3_gram384_left_eq : splitChild? row36647Orientation.signs box36647_3_gram384_run0 0 0 4 5 (118754469714581) false = box36647_3_gram384_left := by decide +kernel

private def box36647_3_gram384_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram384_run0 0 0 4 5 (118754469714581) true).map Grid.toRows)
private def box36647_3_gram384_right : Option (Grid 11) := box36647_3_gram384_rightRows.map Grid.ofRows
private theorem box36647_3_gram384_right_eq : splitChild? row36647Orientation.signs box36647_3_gram384_run0 0 0 4 5 (118754469714581) true = box36647_3_gram384_right := by decide +kernel

private def box36647_3_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram384_left.bind (run row36647Orientation.signs 8 0x73617651635153413120321063a843a886a57195619532a4915491a2a49243729562a45261529542a34292a1a96142518541312085a981a921a94296915443729562854292a1a9619154956292a182a66175a96491547154a4524251))).map Grid.toRows)
private def box36647_3_gram385_run0 : Option (Grid 11) := box36647_3_gram385_run0Rows.map Grid.ofRows
private theorem box36647_3_gram385_run0_eq : (box36647_3_gram384_left.bind (run row36647Orientation.signs 8 0x73617651635153413120321063a843a886a57195619532a4915491a2a49243729562a45261529542a34292a1a96142518541312085a981a921a94296915443729562854292a1a9619154956292a182a66175a96491547154a4524251)) = box36647_3_gram385_run0 := by decide +kernel

private def box36647_3_gram385_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram385_run0.bind (run row36647Orientation.signs 8 0x73617651635153413120321063a843a886a57195619532a4915491a2a49243729562a45261529542a34292a1a96142518541312085a981a921a94296915443729562854292a1a96191549562))).map Grid.toRows)
private def box36647_3_gram385_run8 : Option (Grid 11) := box36647_3_gram385_run8Rows.map Grid.ofRows
private theorem box36647_3_gram385_run8_eq : (box36647_3_gram385_run0.bind (run row36647Orientation.signs 8 0x73617651635153413120321063a843a886a57195619532a4915491a2a49243729562a45261529542a34292a1a96142518541312085a981a921a94296915443729562854292a1a96191549562)) = box36647_3_gram385_run8 := by decide +kernel

private def box36647_3_gram385_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram385_run8.bind (run row36647Orientation.signs 8 0x73617651635153413120321063a843a886a57195619532a4915491a2a49243729562a45261529542a34292a1a96142518541312085a981a921a94296))).map Grid.toRows)
private def box36647_3_gram385_run16 : Option (Grid 11) := box36647_3_gram385_run16Rows.map Grid.ofRows
private theorem box36647_3_gram385_run16_eq : (box36647_3_gram385_run8.bind (run row36647Orientation.signs 8 0x73617651635153413120321063a843a886a57195619532a4915491a2a49243729562a45261529542a34292a1a96142518541312085a981a921a94296)) = box36647_3_gram385_run16 := by decide +kernel

private def box36647_3_gram385_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram385_run16.bind (run row36647Orientation.signs 8 0x73617651635153413120321063a843a886a57195619532a4915491a2a49243729562a45261529542a34292a1))).map Grid.toRows)
private def box36647_3_gram385_run24 : Option (Grid 11) := box36647_3_gram385_run24Rows.map Grid.ofRows
private theorem box36647_3_gram385_run24_eq : (box36647_3_gram385_run16.bind (run row36647Orientation.signs 8 0x73617651635153413120321063a843a886a57195619532a4915491a2a49243729562a45261529542a34292a1)) = box36647_3_gram385_run24 := by decide +kernel

private def box36647_3_gram385_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram385_run24.bind (run row36647Orientation.signs 8 0x73617651635153413120321063a843a886a57195619532a4915491a2))).map Grid.toRows)
private def box36647_3_gram385_run32 : Option (Grid 11) := box36647_3_gram385_run32Rows.map Grid.ofRows
private theorem box36647_3_gram385_run32_eq : (box36647_3_gram385_run24.bind (run row36647Orientation.signs 8 0x73617651635153413120321063a843a886a57195619532a4915491a2)) = box36647_3_gram385_run32 := by decide +kernel

private def box36647_3_gram385_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram385_run32.bind (run row36647Orientation.signs 6 0x736176516351534131203210))).map Grid.toRows)
private def box36647_3_gram385_run40 : Option (Grid 11) := box36647_3_gram385_run40Rows.map Grid.ofRows
private theorem box36647_3_gram385_run40_eq : (box36647_3_gram385_run32.bind (run row36647Orientation.signs 6 0x736176516351534131203210)) = box36647_3_gram385_run40 := by decide +kernel

private theorem box36647_3_gram385_run : box36647_3_gram384_left.bind (run row36647Orientation.signs 46 0x73617651635153413120321063a843a886a57195619532a4915491a2a49243729562a45261529542a34292a1a96142518541312085a981a921a94296915443729562854292a1a9619154956292a182a66175a96491547154a4524251) = box36647_3_gram385_run40 :=
  run_from_eq row36647Orientation.signs 8 38 0x73617651635153413120321063a843a886a57195619532a4915491a2a49243729562a45261529542a34292a1a96142518541312085a981a921a94296915443729562854292a1a9619154956292a182a66175a96491547154a4524251 box36647_3_gram385_run0_eq (run_from_eq row36647Orientation.signs 8 30 0x73617651635153413120321063a843a886a57195619532a4915491a2a49243729562a45261529542a34292a1a96142518541312085a981a921a94296915443729562854292a1a96191549562 box36647_3_gram385_run8_eq (run_from_eq row36647Orientation.signs 8 22 0x73617651635153413120321063a843a886a57195619532a4915491a2a49243729562a45261529542a34292a1a96142518541312085a981a921a94296 box36647_3_gram385_run16_eq (run_from_eq row36647Orientation.signs 8 14 0x73617651635153413120321063a843a886a57195619532a4915491a2a49243729562a45261529542a34292a1 box36647_3_gram385_run24_eq (run_from_eq row36647Orientation.signs 8 6 0x73617651635153413120321063a843a886a57195619532a4915491a2 box36647_3_gram385_run32_eq (box36647_3_gram385_run40_eq)))))

def box36647_3_gram385 : Tree 11 := .close 46 0x73617651635153413120321063a843a886a57195619532a4915491a2a49243729562a45261529542a34292a1a96142518541312085a981a921a94296915443729562854292a1a9619154956292a182a66175a96491547154a4524251
private theorem box36647_3_gram385_checked : box36647_3_gram385.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram384_left = true :=
  Tree.checkToFrom_close_eq box36647_3_gram385_run (by decide +kernel)

private def box36647_3_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram384_right.bind (run row36647Orientation.signs 8 0x213021a932a431a4a2549154a49243729562a452a942a34292a1a96142519276217642a561757694a96471544372a45274514251))).map Grid.toRows)
private def box36647_3_gram386_run0 : Option (Grid 11) := box36647_3_gram386_run0Rows.map Grid.ofRows
private theorem box36647_3_gram386_run0_eq : (box36647_3_gram384_right.bind (run row36647Orientation.signs 8 0x213021a932a431a4a2549154a49243729562a452a942a34292a1a96142519276217642a561757694a96471544372a45274514251)) = box36647_3_gram386_run0 := by decide +kernel

private def box36647_3_gram386_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram386_run0.bind (run row36647Orientation.signs 8 0x213021a932a431a4a2549154a49243729562a452a942a34292a1a96142519276217642a5))).map Grid.toRows)
private def box36647_3_gram386_run8 : Option (Grid 11) := box36647_3_gram386_run8Rows.map Grid.ofRows
private theorem box36647_3_gram386_run8_eq : (box36647_3_gram386_run0.bind (run row36647Orientation.signs 8 0x213021a932a431a4a2549154a49243729562a452a942a34292a1a96142519276217642a5)) = box36647_3_gram386_run8 := by decide +kernel

private def box36647_3_gram386_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram386_run8.bind (run row36647Orientation.signs 8 0x213021a932a431a4a2549154a49243729562a452))).map Grid.toRows)
private def box36647_3_gram386_run16 : Option (Grid 11) := box36647_3_gram386_run16Rows.map Grid.ofRows
private theorem box36647_3_gram386_run16_eq : (box36647_3_gram386_run8.bind (run row36647Orientation.signs 8 0x213021a932a431a4a2549154a49243729562a452)) = box36647_3_gram386_run16 := by decide +kernel

private def box36647_3_gram386_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram386_run16.bind (run row36647Orientation.signs 2 0x213021a9))).map Grid.toRows)
private def box36647_3_gram386_run24 : Option (Grid 11) := box36647_3_gram386_run24Rows.map Grid.ofRows
private theorem box36647_3_gram386_run24_eq : (box36647_3_gram386_run16.bind (run row36647Orientation.signs 2 0x213021a9)) = box36647_3_gram386_run24 := by decide +kernel

private theorem box36647_3_gram386_run : box36647_3_gram384_right.bind (run row36647Orientation.signs 26 0x213021a932a431a4a2549154a49243729562a452a942a34292a1a96142519276217642a561757694a96471544372a45274514251) = box36647_3_gram386_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x213021a932a431a4a2549154a49243729562a452a942a34292a1a96142519276217642a561757694a96471544372a45274514251 box36647_3_gram386_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x213021a932a431a4a2549154a49243729562a452a942a34292a1a96142519276217642a5 box36647_3_gram386_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x213021a932a431a4a2549154a49243729562a452 box36647_3_gram386_run16_eq (box36647_3_gram386_run24_eq)))

def box36647_3_gram386 : Tree 11 := .close 26 0x213021a932a431a4a2549154a49243729562a452a942a34292a1a96142519276217642a561757694a96471544372a45274514251
private theorem box36647_3_gram386_checked : box36647_3_gram386.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram384_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram386_run (by decide +kernel)

def box36647_3_gram384 : Tree 11 := .split 8 0x92767694745171a2615242a521a5a265 4 5 (118754469714581) box36647_3_gram385 box36647_3_gram386
private theorem box36647_3_gram384_checked : box36647_3_gram384.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram383_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram384_run box36647_3_gram384_left_eq box36647_3_gram384_right_eq box36647_3_gram385_checked box36647_3_gram386_checked

private def box36647_3_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram383_right.bind (run row36647Orientation.signs 8 0x4175719491a274925462a94292a1a96142517496429621a4769492749174a964715471a2a45261524251649742977496927661a521a57465a2657652))).map Grid.toRows)
private def box36647_3_gram387_run0 : Option (Grid 11) := box36647_3_gram387_run0Rows.map Grid.ofRows
private theorem box36647_3_gram387_run0_eq : (box36647_3_gram383_right.bind (run row36647Orientation.signs 8 0x4175719491a274925462a94292a1a96142517496429621a4769492749174a964715471a2a45261524251649742977496927661a521a57465a2657652)) = box36647_3_gram387_run0 := by decide +kernel

private def box36647_3_gram387_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram387_run0.bind (run row36647Orientation.signs 8 0x4175719491a274925462a94292a1a96142517496429621a4769492749174a964715471a2a452615242516497))).map Grid.toRows)
private def box36647_3_gram387_run8 : Option (Grid 11) := box36647_3_gram387_run8Rows.map Grid.ofRows
private theorem box36647_3_gram387_run8_eq : (box36647_3_gram387_run0.bind (run row36647Orientation.signs 8 0x4175719491a274925462a94292a1a96142517496429621a4769492749174a964715471a2a452615242516497)) = box36647_3_gram387_run8 := by decide +kernel

private def box36647_3_gram387_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram387_run8.bind (run row36647Orientation.signs 8 0x4175719491a274925462a94292a1a96142517496429621a476949274))).map Grid.toRows)
private def box36647_3_gram387_run16 : Option (Grid 11) := box36647_3_gram387_run16Rows.map Grid.ofRows
private theorem box36647_3_gram387_run16_eq : (box36647_3_gram387_run8.bind (run row36647Orientation.signs 8 0x4175719491a274925462a94292a1a96142517496429621a476949274)) = box36647_3_gram387_run16 := by decide +kernel

private def box36647_3_gram387_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram387_run16.bind (run row36647Orientation.signs 6 0x4175719491a274925462a942))).map Grid.toRows)
private def box36647_3_gram387_run24 : Option (Grid 11) := box36647_3_gram387_run24Rows.map Grid.ofRows
private theorem box36647_3_gram387_run24_eq : (box36647_3_gram387_run16.bind (run row36647Orientation.signs 6 0x4175719491a274925462a942)) = box36647_3_gram387_run24 := by decide +kernel

private theorem box36647_3_gram387_run : box36647_3_gram383_right.bind (run row36647Orientation.signs 30 0x4175719491a274925462a94292a1a96142517496429621a4769492749174a964715471a2a45261524251649742977496927661a521a57465a2657652) = box36647_3_gram387_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0x4175719491a274925462a94292a1a96142517496429621a4769492749174a964715471a2a45261524251649742977496927661a521a57465a2657652 box36647_3_gram387_run0_eq (run_from_eq row36647Orientation.signs 8 14 0x4175719491a274925462a94292a1a96142517496429621a4769492749174a964715471a2a452615242516497 box36647_3_gram387_run8_eq (run_from_eq row36647Orientation.signs 8 6 0x4175719491a274925462a94292a1a96142517496429621a476949274 box36647_3_gram387_run16_eq (box36647_3_gram387_run24_eq)))

def box36647_3_gram387 : Tree 11 := .close 30 0x4175719491a274925462a94292a1a96142517496429621a4769492749174a964715471a2a45261524251649742977496927661a521a57465a2657652
private theorem box36647_3_gram387_checked : box36647_3_gram387.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram383_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram387_run (by decide +kernel)

def box36647_3_gram383 : Tree 11 := .split 3 0xa49698648654 5 6 (170209619367749) box36647_3_gram384 box36647_3_gram387
private theorem box36647_3_gram383_checked : box36647_3_gram383.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram382_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram383_run box36647_3_gram383_left_eq box36647_3_gram383_right_eq box36647_3_gram384_checked box36647_3_gram387_checked

private def box36647_3_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram382_right.bind (run row36647Orientation.signs 1 0xa964))).map Grid.toRows)
private def box36647_3_gram388_run0 : Option (Grid 11) := box36647_3_gram388_run0Rows.map Grid.ofRows
private theorem box36647_3_gram388_run0_eq : (box36647_3_gram382_right.bind (run row36647Orientation.signs 1 0xa964)) = box36647_3_gram388_run0 := by decide +kernel

private theorem box36647_3_gram388_run : box36647_3_gram382_right.bind (run row36647Orientation.signs 1 0xa964) = box36647_3_gram388_run0 :=
  box36647_3_gram388_run0_eq

private def box36647_3_gram388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram388_run0 0 0 5 6 (170209619367749) false).map Grid.toRows)
private def box36647_3_gram388_left : Option (Grid 11) := box36647_3_gram388_leftRows.map Grid.ofRows
private theorem box36647_3_gram388_left_eq : splitChild? row36647Orientation.signs box36647_3_gram388_run0 0 0 5 6 (170209619367749) false = box36647_3_gram388_left := by decide +kernel

private def box36647_3_gram388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram388_run0 0 0 5 6 (170209619367749) true).map Grid.toRows)
private def box36647_3_gram388_right : Option (Grid 11) := box36647_3_gram388_rightRows.map Grid.ofRows
private theorem box36647_3_gram388_right_eq : splitChild? row36647Orientation.signs box36647_3_gram388_run0 0 0 5 6 (170209619367749) true = box36647_3_gram388_right := by decide +kernel

private def box36647_3_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram388_left.bind (run row36647Orientation.signs 8 0x629492646472764242514296216521a476946194915491a295627462a45292a1a96142969276769461949154956292a17451a964915471a29562a452615292a1425142a621a5a265))).map Grid.toRows)
private def box36647_3_gram389_run0 : Option (Grid 11) := box36647_3_gram389_run0Rows.map Grid.ofRows
private theorem box36647_3_gram389_run0_eq : (box36647_3_gram388_left.bind (run row36647Orientation.signs 8 0x629492646472764242514296216521a476946194915491a295627462a45292a1a96142969276769461949154956292a17451a964915471a29562a452615292a1425142a621a5a265)) = box36647_3_gram389_run0 := by decide +kernel

private def box36647_3_gram389_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram389_run0.bind (run row36647Orientation.signs 8 0x629492646472764242514296216521a476946194915491a295627462a45292a1a96142969276769461949154956292a17451a964915471a2))).map Grid.toRows)
private def box36647_3_gram389_run8 : Option (Grid 11) := box36647_3_gram389_run8Rows.map Grid.ofRows
private theorem box36647_3_gram389_run8_eq : (box36647_3_gram389_run0.bind (run row36647Orientation.signs 8 0x629492646472764242514296216521a476946194915491a295627462a45292a1a96142969276769461949154956292a17451a964915471a2)) = box36647_3_gram389_run8 := by decide +kernel

private def box36647_3_gram389_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram389_run8.bind (run row36647Orientation.signs 8 0x629492646472764242514296216521a476946194915491a295627462a45292a1a961429692767694))).map Grid.toRows)
private def box36647_3_gram389_run16 : Option (Grid 11) := box36647_3_gram389_run16Rows.map Grid.ofRows
private theorem box36647_3_gram389_run16_eq : (box36647_3_gram389_run8.bind (run row36647Orientation.signs 8 0x629492646472764242514296216521a476946194915491a295627462a45292a1a961429692767694)) = box36647_3_gram389_run16 := by decide +kernel

private def box36647_3_gram389_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram389_run16.bind (run row36647Orientation.signs 8 0x629492646472764242514296216521a476946194915491a2))).map Grid.toRows)
private def box36647_3_gram389_run24 : Option (Grid 11) := box36647_3_gram389_run24Rows.map Grid.ofRows
private theorem box36647_3_gram389_run24_eq : (box36647_3_gram389_run16.bind (run row36647Orientation.signs 8 0x629492646472764242514296216521a476946194915491a2)) = box36647_3_gram389_run24 := by decide +kernel

private def box36647_3_gram389_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram389_run24.bind (run row36647Orientation.signs 4 0x6294926464727642))).map Grid.toRows)
private def box36647_3_gram389_run32 : Option (Grid 11) := box36647_3_gram389_run32Rows.map Grid.ofRows
private theorem box36647_3_gram389_run32_eq : (box36647_3_gram389_run24.bind (run row36647Orientation.signs 4 0x6294926464727642)) = box36647_3_gram389_run32 := by decide +kernel

private theorem box36647_3_gram389_run : box36647_3_gram388_left.bind (run row36647Orientation.signs 36 0x629492646472764242514296216521a476946194915491a295627462a45292a1a96142969276769461949154956292a17451a964915471a29562a452615292a1425142a621a5a265) = box36647_3_gram389_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0x629492646472764242514296216521a476946194915491a295627462a45292a1a96142969276769461949154956292a17451a964915471a29562a452615292a1425142a621a5a265 box36647_3_gram389_run0_eq (run_from_eq row36647Orientation.signs 8 20 0x629492646472764242514296216521a476946194915491a295627462a45292a1a96142969276769461949154956292a17451a964915471a2 box36647_3_gram389_run8_eq (run_from_eq row36647Orientation.signs 8 12 0x629492646472764242514296216521a476946194915491a295627462a45292a1a961429692767694 box36647_3_gram389_run16_eq (run_from_eq row36647Orientation.signs 8 4 0x629492646472764242514296216521a476946194915491a2 box36647_3_gram389_run24_eq (box36647_3_gram389_run32_eq))))

def box36647_3_gram389 : Tree 11 := .close 36 0x629492646472764242514296216521a476946194915491a295627462a45292a1a96142969276769461949154956292a17451a964915471a29562a452615292a1425142a621a5a265
private theorem box36647_3_gram389_checked : box36647_3_gram389.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram388_left = true :=
  Tree.checkToFrom_close_eq box36647_3_gram389_run (by decide +kernel)

private def box36647_3_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram388_right.bind (run row36647Orientation.signs 8 0x6294926464727642425121a94296927692a1a961745176a5a964915471a2a752a4526152425195a621a5a265))).map Grid.toRows)
private def box36647_3_gram390_run0 : Option (Grid 11) := box36647_3_gram390_run0Rows.map Grid.ofRows
private theorem box36647_3_gram390_run0_eq : (box36647_3_gram388_right.bind (run row36647Orientation.signs 8 0x6294926464727642425121a94296927692a1a961745176a5a964915471a2a752a4526152425195a621a5a265)) = box36647_3_gram390_run0 := by decide +kernel

private def box36647_3_gram390_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram390_run0.bind (run row36647Orientation.signs 8 0x6294926464727642425121a94296927692a1a961745176a5a9649154))).map Grid.toRows)
private def box36647_3_gram390_run8 : Option (Grid 11) := box36647_3_gram390_run8Rows.map Grid.ofRows
private theorem box36647_3_gram390_run8_eq : (box36647_3_gram390_run0.bind (run row36647Orientation.signs 8 0x6294926464727642425121a94296927692a1a961745176a5a9649154)) = box36647_3_gram390_run8 := by decide +kernel

private def box36647_3_gram390_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram390_run8.bind (run row36647Orientation.signs 6 0x6294926464727642425121a9))).map Grid.toRows)
private def box36647_3_gram390_run16 : Option (Grid 11) := box36647_3_gram390_run16Rows.map Grid.ofRows
private theorem box36647_3_gram390_run16_eq : (box36647_3_gram390_run8.bind (run row36647Orientation.signs 6 0x6294926464727642425121a9)) = box36647_3_gram390_run16 := by decide +kernel

private theorem box36647_3_gram390_run : box36647_3_gram388_right.bind (run row36647Orientation.signs 22 0x6294926464727642425121a94296927692a1a961745176a5a964915471a2a752a4526152425195a621a5a265) = box36647_3_gram390_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x6294926464727642425121a94296927692a1a961745176a5a964915471a2a752a4526152425195a621a5a265 box36647_3_gram390_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x6294926464727642425121a94296927692a1a961745176a5a9649154 box36647_3_gram390_run8_eq (box36647_3_gram390_run16_eq))

def box36647_3_gram390 : Tree 11 := .close 22 0x6294926464727642425121a94296927692a1a961745176a5a964915471a2a752a4526152425195a621a5a265
private theorem box36647_3_gram390_checked : box36647_3_gram390.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram388_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram390_run (by decide +kernel)

def box36647_3_gram388 : Tree 11 := .split 1 0xa964 5 6 (170209619367749) box36647_3_gram389 box36647_3_gram390
private theorem box36647_3_gram388_checked : box36647_3_gram388.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram382_right = true :=
  Tree.checkToFrom_split_eq box36647_3_gram388_run box36647_3_gram388_left_eq box36647_3_gram388_right_eq box36647_3_gram389_checked box36647_3_gram390_checked

def box36647_3_gram382 : Tree 11 := .split 3 0x915495a69276 4 6 (-144482044541166) box36647_3_gram383 box36647_3_gram388
theorem box36647_3_gram382_checked : box36647_3_gram382.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram354_right = true :=
  Tree.checkToFrom_split_eq box36647_3_gram382_run box36647_3_gram382_left_eq box36647_3_gram382_right_eq box36647_3_gram383_checked box36647_3_gram388_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
