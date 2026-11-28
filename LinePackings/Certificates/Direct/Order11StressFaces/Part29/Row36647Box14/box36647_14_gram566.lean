module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box14.Bounds

/-! # Gram checks for row 36647 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_14_gram566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram565_left.bind (run row36647Orientation.signs 2 0x42a6a265))).map Grid.toRows)
private def box36647_14_gram566_run0 : Option (Grid 11) := box36647_14_gram566_run0Rows.map Grid.ofRows
private theorem box36647_14_gram566_run0_eq : (box36647_14_gram565_left.bind (run row36647Orientation.signs 2 0x42a6a265)) = box36647_14_gram566_run0 := by decide +kernel

private theorem box36647_14_gram566_run : box36647_14_gram565_left.bind (run row36647Orientation.signs 2 0x42a6a265) = box36647_14_gram566_run0 :=
  box36647_14_gram566_run0_eq

private def box36647_14_gram566_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram566_run0 0 0 4 5 (15741129565987) false).map Grid.toRows)
private def box36647_14_gram566_left : Option (Grid 11) := box36647_14_gram566_leftRows.map Grid.ofRows
private theorem box36647_14_gram566_left_eq : splitChild? row36647Orientation.signs box36647_14_gram566_run0 0 0 4 5 (15741129565987) false = box36647_14_gram566_left := by decide +kernel

private def box36647_14_gram566_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram566_run0 0 0 4 5 (15741129565987) true).map Grid.toRows)
private def box36647_14_gram566_right : Option (Grid 11) := box36647_14_gram566_rightRows.map Grid.ofRows
private theorem box36647_14_gram566_right_eq : splitChild? row36647Orientation.signs box36647_14_gram566_run0 0 0 4 5 (15741129565987) true = box36647_14_gram566_right := by decide +kernel

private def box36647_14_gram567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram566_left.bind (run row36647Orientation.signs 1 0x5041))).map Grid.toRows)
private def box36647_14_gram567_run0 : Option (Grid 11) := box36647_14_gram567_run0Rows.map Grid.ofRows
private theorem box36647_14_gram567_run0_eq : (box36647_14_gram566_left.bind (run row36647Orientation.signs 1 0x5041)) = box36647_14_gram567_run0 := by decide +kernel

private theorem box36647_14_gram567_run : box36647_14_gram566_left.bind (run row36647Orientation.signs 1 0x5041) = box36647_14_gram567_run0 :=
  box36647_14_gram567_run0_eq

private def box36647_14_gram567_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram567_run0 0 0 4 6 (-163680793849423) false).map Grid.toRows)
private def box36647_14_gram567_left : Option (Grid 11) := box36647_14_gram567_leftRows.map Grid.ofRows
private theorem box36647_14_gram567_left_eq : splitChild? row36647Orientation.signs box36647_14_gram567_run0 0 0 4 6 (-163680793849423) false = box36647_14_gram567_left := by decide +kernel

private def box36647_14_gram567_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram567_run0 0 0 4 6 (-163680793849423) true).map Grid.toRows)
private def box36647_14_gram567_right : Option (Grid 11) := box36647_14_gram567_rightRows.map Grid.ofRows
private theorem box36647_14_gram567_right_eq : splitChild? row36647Orientation.signs box36647_14_gram567_run0 0 0 4 6 (-163680793849423) true = box36647_14_gram567_right := by decide +kernel

private def box36647_14_gram568_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram567_left.bind (run row36647Orientation.signs 4 0x43a882a6a4658694))).map Grid.toRows)
private def box36647_14_gram568_run0 : Option (Grid 11) := box36647_14_gram568_run0Rows.map Grid.ofRows
private theorem box36647_14_gram568_run0_eq : (box36647_14_gram567_left.bind (run row36647Orientation.signs 4 0x43a882a6a4658694)) = box36647_14_gram568_run0 := by decide +kernel

private theorem box36647_14_gram568_run : box36647_14_gram567_left.bind (run row36647Orientation.signs 4 0x43a882a6a4658694) = box36647_14_gram568_run0 :=
  box36647_14_gram568_run0_eq

private def box36647_14_gram568_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram568_run0 0 0 5 6 (163680793849423) false).map Grid.toRows)
private def box36647_14_gram568_left : Option (Grid 11) := box36647_14_gram568_leftRows.map Grid.ofRows
private theorem box36647_14_gram568_left_eq : splitChild? row36647Orientation.signs box36647_14_gram568_run0 0 0 5 6 (163680793849423) false = box36647_14_gram568_left := by decide +kernel

private def box36647_14_gram568_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram568_run0 0 0 5 6 (163680793849423) true).map Grid.toRows)
private def box36647_14_gram568_right : Option (Grid 11) := box36647_14_gram568_rightRows.map Grid.ofRows
private theorem box36647_14_gram568_right_eq : splitChild? row36647Orientation.signs box36647_14_gram568_run0 0 0 5 6 (163680793849423) true = box36647_14_gram568_right := by decide +kernel

private def box36647_14_gram569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram568_left.bind (run row36647Orientation.signs 8 0x8065638485a692a686a4a964a465a2654265956450626052))).map Grid.toRows)
private def box36647_14_gram569_run0 : Option (Grid 11) := box36647_14_gram569_run0Rows.map Grid.ofRows
private theorem box36647_14_gram569_run0_eq : (box36647_14_gram568_left.bind (run row36647Orientation.signs 8 0x8065638485a692a686a4a964a465a2654265956450626052)) = box36647_14_gram569_run0 := by decide +kernel

private def box36647_14_gram569_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram569_run0.bind (run row36647Orientation.signs 4 0x8065638485a692a6))).map Grid.toRows)
private def box36647_14_gram569_run8 : Option (Grid 11) := box36647_14_gram569_run8Rows.map Grid.ofRows
private theorem box36647_14_gram569_run8_eq : (box36647_14_gram569_run0.bind (run row36647Orientation.signs 4 0x8065638485a692a6)) = box36647_14_gram569_run8 := by decide +kernel

private theorem box36647_14_gram569_run : box36647_14_gram568_left.bind (run row36647Orientation.signs 12 0x8065638485a692a686a4a964a465a2654265956450626052) = box36647_14_gram569_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x8065638485a692a686a4a964a465a2654265956450626052 box36647_14_gram569_run0_eq (box36647_14_gram569_run8_eq)

private def box36647_14_gram569_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram569_run8 0 0 4 5 (9576976887510) false).map Grid.toRows)
private def box36647_14_gram569_left : Option (Grid 11) := box36647_14_gram569_leftRows.map Grid.ofRows
private theorem box36647_14_gram569_left_eq : splitChild? row36647Orientation.signs box36647_14_gram569_run8 0 0 4 5 (9576976887510) false = box36647_14_gram569_left := by decide +kernel

private def box36647_14_gram569_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram569_run8 0 0 4 5 (9576976887510) true).map Grid.toRows)
private def box36647_14_gram569_right : Option (Grid 11) := box36647_14_gram569_rightRows.map Grid.ofRows
private theorem box36647_14_gram569_right_eq : splitChild? row36647Orientation.signs box36647_14_gram569_run8 0 0 4 5 (9576976887510) true = box36647_14_gram569_right := by decide +kernel

private def box36647_14_gram570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram569_left.bind (run row36647Orientation.signs 8 0x432121a0327031606320a098908686a561946384a084a9649854865491542154805470834382605240528742854232a19041327031606320821082a985a67495a4654265819463849564985486549254915481546154315421548054a06270625062605240525041))).map Grid.toRows)
private def box36647_14_gram570_run0 : Option (Grid 11) := box36647_14_gram570_run0Rows.map Grid.ofRows
private theorem box36647_14_gram570_run0_eq : (box36647_14_gram569_left.bind (run row36647Orientation.signs 8 0x432121a0327031606320a098908686a561946384a084a9649854865491542154805470834382605240528742854232a19041327031606320821082a985a67495a4654265819463849564985486549254915481546154315421548054a06270625062605240525041)) = box36647_14_gram570_run0 := by decide +kernel

private def box36647_14_gram570_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram570_run0.bind (run row36647Orientation.signs 8 0x432121a0327031606320a098908686a561946384a084a9649854865491542154805470834382605240528742854232a19041327031606320821082a985a67495a46542658194638495649854865492549154815461543154))).map Grid.toRows)
private def box36647_14_gram570_run8 : Option (Grid 11) := box36647_14_gram570_run8Rows.map Grid.ofRows
private theorem box36647_14_gram570_run8_eq : (box36647_14_gram570_run0.bind (run row36647Orientation.signs 8 0x432121a0327031606320a098908686a561946384a084a9649854865491542154805470834382605240528742854232a19041327031606320821082a985a67495a46542658194638495649854865492549154815461543154)) = box36647_14_gram570_run8 := by decide +kernel

private def box36647_14_gram570_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram570_run8.bind (run row36647Orientation.signs 8 0x432121a0327031606320a098908686a561946384a084a9649854865491542154805470834382605240528742854232a19041327031606320821082a985a67495a465426581946384))).map Grid.toRows)
private def box36647_14_gram570_run16 : Option (Grid 11) := box36647_14_gram570_run16Rows.map Grid.ofRows
private theorem box36647_14_gram570_run16_eq : (box36647_14_gram570_run8.bind (run row36647Orientation.signs 8 0x432121a0327031606320a098908686a561946384a084a9649854865491542154805470834382605240528742854232a19041327031606320821082a985a67495a465426581946384)) = box36647_14_gram570_run16 := by decide +kernel

private def box36647_14_gram570_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram570_run16.bind (run row36647Orientation.signs 8 0x432121a0327031606320a098908686a561946384a084a9649854865491542154805470834382605240528742854232a19041327031606320))).map Grid.toRows)
private def box36647_14_gram570_run24 : Option (Grid 11) := box36647_14_gram570_run24Rows.map Grid.ofRows
private theorem box36647_14_gram570_run24_eq : (box36647_14_gram570_run16.bind (run row36647Orientation.signs 8 0x432121a0327031606320a098908686a561946384a084a9649854865491542154805470834382605240528742854232a19041327031606320)) = box36647_14_gram570_run24 := by decide +kernel

private def box36647_14_gram570_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram570_run24.bind (run row36647Orientation.signs 8 0x432121a0327031606320a098908686a561946384a084a96498548654915421548054708343826052))).map Grid.toRows)
private def box36647_14_gram570_run32 : Option (Grid 11) := box36647_14_gram570_run32Rows.map Grid.ofRows
private theorem box36647_14_gram570_run32_eq : (box36647_14_gram570_run24.bind (run row36647Orientation.signs 8 0x432121a0327031606320a098908686a561946384a084a96498548654915421548054708343826052)) = box36647_14_gram570_run32 := by decide +kernel

private def box36647_14_gram570_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram570_run32.bind (run row36647Orientation.signs 8 0x432121a0327031606320a098908686a561946384a084a964))).map Grid.toRows)
private def box36647_14_gram570_run40 : Option (Grid 11) := box36647_14_gram570_run40Rows.map Grid.ofRows
private theorem box36647_14_gram570_run40_eq : (box36647_14_gram570_run32.bind (run row36647Orientation.signs 8 0x432121a0327031606320a098908686a561946384a084a964)) = box36647_14_gram570_run40 := by decide +kernel

private def box36647_14_gram570_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram570_run40.bind (run row36647Orientation.signs 4 0x432121a032703160))).map Grid.toRows)
private def box36647_14_gram570_run48 : Option (Grid 11) := box36647_14_gram570_run48Rows.map Grid.ofRows
private theorem box36647_14_gram570_run48_eq : (box36647_14_gram570_run40.bind (run row36647Orientation.signs 4 0x432121a032703160)) = box36647_14_gram570_run48 := by decide +kernel

private theorem box36647_14_gram570_run : box36647_14_gram569_left.bind (run row36647Orientation.signs 52 0x432121a0327031606320a098908686a561946384a084a9649854865491542154805470834382605240528742854232a19041327031606320821082a985a67495a4654265819463849564985486549254915481546154315421548054a06270625062605240525041) = box36647_14_gram570_run48 :=
  run_from_eq row36647Orientation.signs 8 44 0x432121a0327031606320a098908686a561946384a084a9649854865491542154805470834382605240528742854232a19041327031606320821082a985a67495a4654265819463849564985486549254915481546154315421548054a06270625062605240525041 box36647_14_gram570_run0_eq (run_from_eq row36647Orientation.signs 8 36 0x432121a0327031606320a098908686a561946384a084a9649854865491542154805470834382605240528742854232a19041327031606320821082a985a67495a46542658194638495649854865492549154815461543154 box36647_14_gram570_run8_eq (run_from_eq row36647Orientation.signs 8 28 0x432121a0327031606320a098908686a561946384a084a9649854865491542154805470834382605240528742854232a19041327031606320821082a985a67495a465426581946384 box36647_14_gram570_run16_eq (run_from_eq row36647Orientation.signs 8 20 0x432121a0327031606320a098908686a561946384a084a9649854865491542154805470834382605240528742854232a19041327031606320 box36647_14_gram570_run24_eq (run_from_eq row36647Orientation.signs 8 12 0x432121a0327031606320a098908686a561946384a084a96498548654915421548054708343826052 box36647_14_gram570_run32_eq (run_from_eq row36647Orientation.signs 8 4 0x432121a0327031606320a098908686a561946384a084a964 box36647_14_gram570_run40_eq (box36647_14_gram570_run48_eq))))))

def box36647_14_gram570 : Tree 11 := .close 52 0x432121a0327031606320a098908686a561946384a084a9649854865491542154805470834382605240528742854232a19041327031606320821082a985a67495a4654265819463849564985486549254915481546154315421548054a06270625062605240525041
private theorem box36647_14_gram570_checked : box36647_14_gram570.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram569_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram570_run (by decide +kernel)

private def box36647_14_gram571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram569_right.bind (run row36647Orientation.signs 8 0xa120a098809686a5a9649854a083a4828542823082a932a1a321316063849854635480545342904143a885a6a165216586a46194915461524052a32131603120a4654265216561949564635491542154a05260525041))).map Grid.toRows)
private def box36647_14_gram571_run0 : Option (Grid 11) := box36647_14_gram571_run0Rows.map Grid.ofRows
private theorem box36647_14_gram571_run0_eq : (box36647_14_gram569_right.bind (run row36647Orientation.signs 8 0xa120a098809686a5a9649854a083a4828542823082a932a1a321316063849854635480545342904143a885a6a165216586a46194915461524052a32131603120a4654265216561949564635491542154a05260525041)) = box36647_14_gram571_run0 := by decide +kernel

private def box36647_14_gram571_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram571_run0.bind (run row36647Orientation.signs 8 0xa120a098809686a5a9649854a083a4828542823082a932a1a321316063849854635480545342904143a885a6a165216586a46194915461524052a32131603120a46542652165))).map Grid.toRows)
private def box36647_14_gram571_run8 : Option (Grid 11) := box36647_14_gram571_run8Rows.map Grid.ofRows
private theorem box36647_14_gram571_run8_eq : (box36647_14_gram571_run0.bind (run row36647Orientation.signs 8 0xa120a098809686a5a9649854a083a4828542823082a932a1a321316063849854635480545342904143a885a6a165216586a46194915461524052a32131603120a46542652165)) = box36647_14_gram571_run8 := by decide +kernel

private def box36647_14_gram571_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram571_run8.bind (run row36647Orientation.signs 8 0xa120a098809686a5a9649854a083a4828542823082a932a1a321316063849854635480545342904143a885a6a165216586a461949154))).map Grid.toRows)
private def box36647_14_gram571_run16 : Option (Grid 11) := box36647_14_gram571_run16Rows.map Grid.ofRows
private theorem box36647_14_gram571_run16_eq : (box36647_14_gram571_run8.bind (run row36647Orientation.signs 8 0xa120a098809686a5a9649854a083a4828542823082a932a1a321316063849854635480545342904143a885a6a165216586a461949154)) = box36647_14_gram571_run16 := by decide +kernel

private def box36647_14_gram571_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram571_run16.bind (run row36647Orientation.signs 8 0xa120a098809686a5a9649854a083a4828542823082a932a1a321316063849854635480545342))).map Grid.toRows)
private def box36647_14_gram571_run24 : Option (Grid 11) := box36647_14_gram571_run24Rows.map Grid.ofRows
private theorem box36647_14_gram571_run24_eq : (box36647_14_gram571_run16.bind (run row36647Orientation.signs 8 0xa120a098809686a5a9649854a083a4828542823082a932a1a321316063849854635480545342)) = box36647_14_gram571_run24 := by decide +kernel

private def box36647_14_gram571_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram571_run24.bind (run row36647Orientation.signs 8 0xa120a098809686a5a9649854a083a4828542823082a9))).map Grid.toRows)
private def box36647_14_gram571_run32 : Option (Grid 11) := box36647_14_gram571_run32Rows.map Grid.ofRows
private theorem box36647_14_gram571_run32_eq : (box36647_14_gram571_run24.bind (run row36647Orientation.signs 8 0xa120a098809686a5a9649854a083a4828542823082a9)) = box36647_14_gram571_run32 := by decide +kernel

private def box36647_14_gram571_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram571_run32.bind (run row36647Orientation.signs 3 0xa120a0988096))).map Grid.toRows)
private def box36647_14_gram571_run40 : Option (Grid 11) := box36647_14_gram571_run40Rows.map Grid.ofRows
private theorem box36647_14_gram571_run40_eq : (box36647_14_gram571_run32.bind (run row36647Orientation.signs 3 0xa120a0988096)) = box36647_14_gram571_run40 := by decide +kernel

private theorem box36647_14_gram571_run : box36647_14_gram569_right.bind (run row36647Orientation.signs 43 0xa120a098809686a5a9649854a083a4828542823082a932a1a321316063849854635480545342904143a885a6a165216586a46194915461524052a32131603120a4654265216561949564635491542154a05260525041) = box36647_14_gram571_run40 :=
  run_from_eq row36647Orientation.signs 8 35 0xa120a098809686a5a9649854a083a4828542823082a932a1a321316063849854635480545342904143a885a6a165216586a46194915461524052a32131603120a4654265216561949564635491542154a05260525041 box36647_14_gram571_run0_eq (run_from_eq row36647Orientation.signs 8 27 0xa120a098809686a5a9649854a083a4828542823082a932a1a321316063849854635480545342904143a885a6a165216586a46194915461524052a32131603120a46542652165 box36647_14_gram571_run8_eq (run_from_eq row36647Orientation.signs 8 19 0xa120a098809686a5a9649854a083a4828542823082a932a1a321316063849854635480545342904143a885a6a165216586a461949154 box36647_14_gram571_run16_eq (run_from_eq row36647Orientation.signs 8 11 0xa120a098809686a5a9649854a083a4828542823082a932a1a321316063849854635480545342 box36647_14_gram571_run24_eq (run_from_eq row36647Orientation.signs 8 3 0xa120a098809686a5a9649854a083a4828542823082a9 box36647_14_gram571_run32_eq (box36647_14_gram571_run40_eq)))))

def box36647_14_gram571 : Tree 11 := .close 43 0xa120a098809686a5a9649854a083a4828542823082a932a1a321316063849854635480545342904143a885a6a165216586a46194915461524052a32131603120a4654265216561949564635491542154a05260525041
private theorem box36647_14_gram571_checked : box36647_14_gram571.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram569_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram571_run (by decide +kernel)

def box36647_14_gram569 : Tree 11 := .split 12 0x8065638485a692a686a4a964a465a2654265956450626052 4 5 (9576976887510) box36647_14_gram570 box36647_14_gram571
private theorem box36647_14_gram569_checked : box36647_14_gram569.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram568_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram569_run box36647_14_gram569_left_eq box36647_14_gram569_right_eq box36647_14_gram570_checked box36647_14_gram571_checked

private def box36647_14_gram572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram568_right.bind (run row36647Orientation.signs 8 0x85a676a586a4a96421545062a7526052a465a26542659564))).map Grid.toRows)
private def box36647_14_gram572_run0 : Option (Grid 11) := box36647_14_gram572_run0Rows.map Grid.ofRows
private theorem box36647_14_gram572_run0_eq : (box36647_14_gram568_right.bind (run row36647Orientation.signs 8 0x85a676a586a4a96421545062a7526052a465a26542659564)) = box36647_14_gram572_run0 := by decide +kernel

private def box36647_14_gram572_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram572_run0.bind (run row36647Orientation.signs 4 0x85a676a586a4a964))).map Grid.toRows)
private def box36647_14_gram572_run8 : Option (Grid 11) := box36647_14_gram572_run8Rows.map Grid.ofRows
private theorem box36647_14_gram572_run8_eq : (box36647_14_gram572_run0.bind (run row36647Orientation.signs 4 0x85a676a586a4a964)) = box36647_14_gram572_run8 := by decide +kernel

private theorem box36647_14_gram572_run : box36647_14_gram568_right.bind (run row36647Orientation.signs 12 0x85a676a586a4a96421545062a7526052a465a26542659564) = box36647_14_gram572_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x85a676a586a4a96421545062a7526052a465a26542659564 box36647_14_gram572_run0_eq (box36647_14_gram572_run8_eq)

private def box36647_14_gram572_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram572_run8 0 0 4 5 (9576976887510) false).map Grid.toRows)
private def box36647_14_gram572_left : Option (Grid 11) := box36647_14_gram572_leftRows.map Grid.ofRows
private theorem box36647_14_gram572_left_eq : splitChild? row36647Orientation.signs box36647_14_gram572_run8 0 0 4 5 (9576976887510) false = box36647_14_gram572_left := by decide +kernel

private def box36647_14_gram572_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram572_run8 0 0 4 5 (9576976887510) true).map Grid.toRows)
private def box36647_14_gram572_right : Option (Grid 11) := box36647_14_gram572_rightRows.map Grid.ofRows
private theorem box36647_14_gram572_right_eq : splitChild? row36647Orientation.signs box36647_14_gram572_run8 0 0 4 5 (9576976887510) true = box36647_14_gram572_right := by decide +kernel

private def box36647_14_gram573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram572_left.bind (run row36647Orientation.signs 8 0xa210a0988096908686a5a9649854a154a48260528542a0619041821082a99254915481542154805440528542821085a982a9a46542658065619495649854915481545062a05260525041))).map Grid.toRows)
private def box36647_14_gram573_run0 : Option (Grid 11) := box36647_14_gram573_run0Rows.map Grid.ofRows
private theorem box36647_14_gram573_run0_eq : (box36647_14_gram572_left.bind (run row36647Orientation.signs 8 0xa210a0988096908686a5a9649854a154a48260528542a0619041821082a99254915481542154805440528542821085a982a9a46542658065619495649854915481545062a05260525041)) = box36647_14_gram573_run0 := by decide +kernel

private def box36647_14_gram573_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram573_run0.bind (run row36647Orientation.signs 8 0xa210a0988096908686a5a9649854a154a48260528542a0619041821082a99254915481542154805440528542821085a982a9a465426580656194))).map Grid.toRows)
private def box36647_14_gram573_run8 : Option (Grid 11) := box36647_14_gram573_run8Rows.map Grid.ofRows
private theorem box36647_14_gram573_run8_eq : (box36647_14_gram573_run0.bind (run row36647Orientation.signs 8 0xa210a0988096908686a5a9649854a154a48260528542a0619041821082a99254915481542154805440528542821085a982a9a465426580656194)) = box36647_14_gram573_run8 := by decide +kernel

private def box36647_14_gram573_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram573_run8.bind (run row36647Orientation.signs 8 0xa210a0988096908686a5a9649854a154a48260528542a0619041821082a9925491548154215480544052))).map Grid.toRows)
private def box36647_14_gram573_run16 : Option (Grid 11) := box36647_14_gram573_run16Rows.map Grid.ofRows
private theorem box36647_14_gram573_run16_eq : (box36647_14_gram573_run8.bind (run row36647Orientation.signs 8 0xa210a0988096908686a5a9649854a154a48260528542a0619041821082a9925491548154215480544052)) = box36647_14_gram573_run16 := by decide +kernel

private def box36647_14_gram573_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram573_run16.bind (run row36647Orientation.signs 8 0xa210a0988096908686a5a9649854a154a48260528542a0619041))).map Grid.toRows)
private def box36647_14_gram573_run24 : Option (Grid 11) := box36647_14_gram573_run24Rows.map Grid.ofRows
private theorem box36647_14_gram573_run24_eq : (box36647_14_gram573_run16.bind (run row36647Orientation.signs 8 0xa210a0988096908686a5a9649854a154a48260528542a0619041)) = box36647_14_gram573_run24 := by decide +kernel

private def box36647_14_gram573_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram573_run24.bind (run row36647Orientation.signs 5 0xa210a0988096908686a5))).map Grid.toRows)
private def box36647_14_gram573_run32 : Option (Grid 11) := box36647_14_gram573_run32Rows.map Grid.ofRows
private theorem box36647_14_gram573_run32_eq : (box36647_14_gram573_run24.bind (run row36647Orientation.signs 5 0xa210a0988096908686a5)) = box36647_14_gram573_run32 := by decide +kernel

private theorem box36647_14_gram573_run : box36647_14_gram572_left.bind (run row36647Orientation.signs 37 0xa210a0988096908686a5a9649854a154a48260528542a0619041821082a99254915481542154805440528542821085a982a9a46542658065619495649854915481545062a05260525041) = box36647_14_gram573_run32 :=
  run_from_eq row36647Orientation.signs 8 29 0xa210a0988096908686a5a9649854a154a48260528542a0619041821082a99254915481542154805440528542821085a982a9a46542658065619495649854915481545062a05260525041 box36647_14_gram573_run0_eq (run_from_eq row36647Orientation.signs 8 21 0xa210a0988096908686a5a9649854a154a48260528542a0619041821082a99254915481542154805440528542821085a982a9a465426580656194 box36647_14_gram573_run8_eq (run_from_eq row36647Orientation.signs 8 13 0xa210a0988096908686a5a9649854a154a48260528542a0619041821082a9925491548154215480544052 box36647_14_gram573_run16_eq (run_from_eq row36647Orientation.signs 8 5 0xa210a0988096908686a5a9649854a154a48260528542a0619041 box36647_14_gram573_run24_eq (box36647_14_gram573_run32_eq))))

def box36647_14_gram573 : Tree 11 := .close 37 0xa210a0988096908686a5a9649854a154a48260528542a0619041821082a99254915481542154805440528542821085a982a9a46542658065619495649854915481545062a05260525041
private theorem box36647_14_gram573_checked : box36647_14_gram573.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram572_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram573_run (by decide +kernel)

private def box36647_14_gram574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram572_right.bind (run row36647Orientation.signs 8 0x84a2a482823032a131606384438263723270821081548054605285427061821085a982a93176216586a481946194a96498549254915471548054405285a9a4657465426580659564985481545062605242515041))).map Grid.toRows)
private def box36647_14_gram574_run0 : Option (Grid 11) := box36647_14_gram574_run0Rows.map Grid.ofRows
private theorem box36647_14_gram574_run0_eq : (box36647_14_gram572_right.bind (run row36647Orientation.signs 8 0x84a2a482823032a131606384438263723270821081548054605285427061821085a982a93176216586a481946194a96498549254915471548054405285a9a4657465426580659564985481545062605242515041)) = box36647_14_gram574_run0 := by decide +kernel

private def box36647_14_gram574_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram574_run0.bind (run row36647Orientation.signs 8 0x84a2a482823032a131606384438263723270821081548054605285427061821085a982a93176216586a481946194a96498549254915471548054405285a9a46574654265))).map Grid.toRows)
private def box36647_14_gram574_run8 : Option (Grid 11) := box36647_14_gram574_run8Rows.map Grid.ofRows
private theorem box36647_14_gram574_run8_eq : (box36647_14_gram574_run0.bind (run row36647Orientation.signs 8 0x84a2a482823032a131606384438263723270821081548054605285427061821085a982a93176216586a481946194a96498549254915471548054405285a9a46574654265)) = box36647_14_gram574_run8 := by decide +kernel

private def box36647_14_gram574_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram574_run8.bind (run row36647Orientation.signs 8 0x84a2a482823032a131606384438263723270821081548054605285427061821085a982a93176216586a481946194a96498549254))).map Grid.toRows)
private def box36647_14_gram574_run16 : Option (Grid 11) := box36647_14_gram574_run16Rows.map Grid.ofRows
private theorem box36647_14_gram574_run16_eq : (box36647_14_gram574_run8.bind (run row36647Orientation.signs 8 0x84a2a482823032a131606384438263723270821081548054605285427061821085a982a93176216586a481946194a96498549254)) = box36647_14_gram574_run16 := by decide +kernel

private def box36647_14_gram574_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram574_run16.bind (run row36647Orientation.signs 8 0x84a2a482823032a131606384438263723270821081548054605285427061821085a982a9))).map Grid.toRows)
private def box36647_14_gram574_run24 : Option (Grid 11) := box36647_14_gram574_run24Rows.map Grid.ofRows
private theorem box36647_14_gram574_run24_eq : (box36647_14_gram574_run16.bind (run row36647Orientation.signs 8 0x84a2a482823032a131606384438263723270821081548054605285427061821085a982a9)) = box36647_14_gram574_run24 := by decide +kernel

private def box36647_14_gram574_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram574_run24.bind (run row36647Orientation.signs 8 0x84a2a482823032a1316063844382637232708210))).map Grid.toRows)
private def box36647_14_gram574_run32 : Option (Grid 11) := box36647_14_gram574_run32Rows.map Grid.ofRows
private theorem box36647_14_gram574_run32_eq : (box36647_14_gram574_run24.bind (run row36647Orientation.signs 8 0x84a2a482823032a1316063844382637232708210)) = box36647_14_gram574_run32 := by decide +kernel

private def box36647_14_gram574_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram574_run32.bind (run row36647Orientation.signs 2 0x84a2a482))).map Grid.toRows)
private def box36647_14_gram574_run40 : Option (Grid 11) := box36647_14_gram574_run40Rows.map Grid.ofRows
private theorem box36647_14_gram574_run40_eq : (box36647_14_gram574_run32.bind (run row36647Orientation.signs 2 0x84a2a482)) = box36647_14_gram574_run40 := by decide +kernel

private theorem box36647_14_gram574_run : box36647_14_gram572_right.bind (run row36647Orientation.signs 42 0x84a2a482823032a131606384438263723270821081548054605285427061821085a982a93176216586a481946194a96498549254915471548054405285a9a4657465426580659564985481545062605242515041) = box36647_14_gram574_run40 :=
  run_from_eq row36647Orientation.signs 8 34 0x84a2a482823032a131606384438263723270821081548054605285427061821085a982a93176216586a481946194a96498549254915471548054405285a9a4657465426580659564985481545062605242515041 box36647_14_gram574_run0_eq (run_from_eq row36647Orientation.signs 8 26 0x84a2a482823032a131606384438263723270821081548054605285427061821085a982a93176216586a481946194a96498549254915471548054405285a9a46574654265 box36647_14_gram574_run8_eq (run_from_eq row36647Orientation.signs 8 18 0x84a2a482823032a131606384438263723270821081548054605285427061821085a982a93176216586a481946194a96498549254 box36647_14_gram574_run16_eq (run_from_eq row36647Orientation.signs 8 10 0x84a2a482823032a131606384438263723270821081548054605285427061821085a982a9 box36647_14_gram574_run24_eq (run_from_eq row36647Orientation.signs 8 2 0x84a2a482823032a1316063844382637232708210 box36647_14_gram574_run32_eq (box36647_14_gram574_run40_eq)))))

def box36647_14_gram574 : Tree 11 := .close 42 0x84a2a482823032a131606384438263723270821081548054605285427061821085a982a93176216586a481946194a96498549254915471548054405285a9a4657465426580659564985481545062605242515041
private theorem box36647_14_gram574_checked : box36647_14_gram574.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram572_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram574_run (by decide +kernel)

def box36647_14_gram572 : Tree 11 := .split 12 0x85a676a586a4a96421545062a7526052a465a26542659564 4 5 (9576976887510) box36647_14_gram573 box36647_14_gram574
private theorem box36647_14_gram572_checked : box36647_14_gram572.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram568_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram572_run box36647_14_gram572_left_eq box36647_14_gram572_right_eq box36647_14_gram573_checked box36647_14_gram574_checked

def box36647_14_gram568 : Tree 11 := .split 4 0x43a882a6a4658694 5 6 (163680793849423) box36647_14_gram569 box36647_14_gram572
private theorem box36647_14_gram568_checked : box36647_14_gram568.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram567_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram568_run box36647_14_gram568_left_eq box36647_14_gram568_right_eq box36647_14_gram569_checked box36647_14_gram572_checked

private def box36647_14_gram575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram567_right.bind (run row36647Orientation.signs 7 0x9864215486a443a882a6a4654265))).map Grid.toRows)
private def box36647_14_gram575_run0 : Option (Grid 11) := box36647_14_gram575_run0Rows.map Grid.ofRows
private theorem box36647_14_gram575_run0_eq : (box36647_14_gram567_right.bind (run row36647Orientation.signs 7 0x9864215486a443a882a6a4654265)) = box36647_14_gram575_run0 := by decide +kernel

private theorem box36647_14_gram575_run : box36647_14_gram567_right.bind (run row36647Orientation.signs 7 0x9864215486a443a882a6a4654265) = box36647_14_gram575_run0 :=
  box36647_14_gram575_run0_eq

private def box36647_14_gram575_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram575_run0 0 0 5 6 (163680793849423) false).map Grid.toRows)
private def box36647_14_gram575_left : Option (Grid 11) := box36647_14_gram575_leftRows.map Grid.ofRows
private theorem box36647_14_gram575_left_eq : splitChild? row36647Orientation.signs box36647_14_gram575_run0 0 0 5 6 (163680793849423) false = box36647_14_gram575_left := by decide +kernel

private def box36647_14_gram575_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram575_run0 0 0 5 6 (163680793849423) true).map Grid.toRows)
private def box36647_14_gram575_right : Option (Grid 11) := box36647_14_gram575_rightRows.map Grid.ofRows
private theorem box36647_14_gram575_right_eq : splitChild? row36647Orientation.signs box36647_14_gram575_run0 0 0 5 6 (163680793849423) true = box36647_14_gram575_right := by decide +kernel

private def box36647_14_gram576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram575_left.bind (run row36647Orientation.signs 8 0x3270638485a686a4706261526052a465a26542654065956450626052))).map Grid.toRows)
private def box36647_14_gram576_run0 : Option (Grid 11) := box36647_14_gram576_run0Rows.map Grid.ofRows
private theorem box36647_14_gram576_run0_eq : (box36647_14_gram575_left.bind (run row36647Orientation.signs 8 0x3270638485a686a4706261526052a465a26542654065956450626052)) = box36647_14_gram576_run0 := by decide +kernel

private def box36647_14_gram576_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram576_run0.bind (run row36647Orientation.signs 6 0x3270638485a686a470626152))).map Grid.toRows)
private def box36647_14_gram576_run8 : Option (Grid 11) := box36647_14_gram576_run8Rows.map Grid.ofRows
private theorem box36647_14_gram576_run8_eq : (box36647_14_gram576_run0.bind (run row36647Orientation.signs 6 0x3270638485a686a470626152)) = box36647_14_gram576_run8 := by decide +kernel

private theorem box36647_14_gram576_run : box36647_14_gram575_left.bind (run row36647Orientation.signs 14 0x3270638485a686a4706261526052a465a26542654065956450626052) = box36647_14_gram576_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x3270638485a686a4706261526052a465a26542654065956450626052 box36647_14_gram576_run0_eq (box36647_14_gram576_run8_eq)

private def box36647_14_gram576_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram576_run8 0 0 4 5 (9576976887510) false).map Grid.toRows)
private def box36647_14_gram576_left : Option (Grid 11) := box36647_14_gram576_leftRows.map Grid.ofRows
private theorem box36647_14_gram576_left_eq : splitChild? row36647Orientation.signs box36647_14_gram576_run8 0 0 4 5 (9576976887510) false = box36647_14_gram576_left := by decide +kernel

private def box36647_14_gram576_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram576_run8 0 0 4 5 (9576976887510) true).map Grid.toRows)
private def box36647_14_gram576_right : Option (Grid 11) := box36647_14_gram576_rightRows.map Grid.ofRows
private theorem box36647_14_gram576_right_eq : splitChild? row36647Orientation.signs box36647_14_gram576_run8 0 0 4 5 (9576976887510) true = box36647_14_gram576_right := by decide +kernel

private def box36647_14_gram577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram576_left.bind (run row36647Orientation.signs 8 0x65a0a098809686a4a96498549054a05260525042a06190414210a465426561949564915440525041))).map Grid.toRows)
private def box36647_14_gram577_run0 : Option (Grid 11) := box36647_14_gram577_run0Rows.map Grid.ofRows
private theorem box36647_14_gram577_run0_eq : (box36647_14_gram576_left.bind (run row36647Orientation.signs 8 0x65a0a098809686a4a96498549054a05260525042a06190414210a465426561949564915440525041)) = box36647_14_gram577_run0 := by decide +kernel

private def box36647_14_gram577_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram577_run0.bind (run row36647Orientation.signs 8 0x65a0a098809686a4a96498549054a05260525042a0619041))).map Grid.toRows)
private def box36647_14_gram577_run8 : Option (Grid 11) := box36647_14_gram577_run8Rows.map Grid.ofRows
private theorem box36647_14_gram577_run8_eq : (box36647_14_gram577_run0.bind (run row36647Orientation.signs 8 0x65a0a098809686a4a96498549054a05260525042a0619041)) = box36647_14_gram577_run8 := by decide +kernel

private def box36647_14_gram577_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram577_run8.bind (run row36647Orientation.signs 4 0x65a0a098809686a4))).map Grid.toRows)
private def box36647_14_gram577_run16 : Option (Grid 11) := box36647_14_gram577_run16Rows.map Grid.ofRows
private theorem box36647_14_gram577_run16_eq : (box36647_14_gram577_run8.bind (run row36647Orientation.signs 4 0x65a0a098809686a4)) = box36647_14_gram577_run16 := by decide +kernel

private theorem box36647_14_gram577_run : box36647_14_gram576_left.bind (run row36647Orientation.signs 20 0x65a0a098809686a4a96498549054a05260525042a06190414210a465426561949564915440525041) = box36647_14_gram577_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x65a0a098809686a4a96498549054a05260525042a06190414210a465426561949564915440525041 box36647_14_gram577_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x65a0a098809686a4a96498549054a05260525042a0619041 box36647_14_gram577_run8_eq (box36647_14_gram577_run16_eq))

def box36647_14_gram577 : Tree 11 := .close 20 0x65a0a098809686a4a96498549054a05260525042a06190414210a465426561949564915440525041
private theorem box36647_14_gram577_checked : box36647_14_gram577.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram576_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram577_run (by decide +kernel)

private def box36647_14_gram578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram576_right.bind (run row36647Orientation.signs 8 0x509885a68096908686a598649054854250614061904182308610321085a982a98096216586a4a964816491548154615461526052504232a19041316063203120a4654265a165216561949564915460524052504242515041))).map Grid.toRows)
private def box36647_14_gram578_run0 : Option (Grid 11) := box36647_14_gram578_run0Rows.map Grid.ofRows
private theorem box36647_14_gram578_run0_eq : (box36647_14_gram576_right.bind (run row36647Orientation.signs 8 0x509885a68096908686a598649054854250614061904182308610321085a982a98096216586a4a964816491548154615461526052504232a19041316063203120a4654265a165216561949564915460524052504242515041)) = box36647_14_gram578_run0 := by decide +kernel

private def box36647_14_gram578_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram578_run0.bind (run row36647Orientation.signs 8 0x509885a68096908686a598649054854250614061904182308610321085a982a98096216586a4a964816491548154615461526052504232a19041316063203120a4654265a1652165))).map Grid.toRows)
private def box36647_14_gram578_run8 : Option (Grid 11) := box36647_14_gram578_run8Rows.map Grid.ofRows
private theorem box36647_14_gram578_run8_eq : (box36647_14_gram578_run0.bind (run row36647Orientation.signs 8 0x509885a68096908686a598649054854250614061904182308610321085a982a98096216586a4a964816491548154615461526052504232a19041316063203120a4654265a1652165)) = box36647_14_gram578_run8 := by decide +kernel

private def box36647_14_gram578_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram578_run8.bind (run row36647Orientation.signs 8 0x509885a68096908686a598649054854250614061904182308610321085a982a98096216586a4a964816491548154615461526052504232a1))).map Grid.toRows)
private def box36647_14_gram578_run16 : Option (Grid 11) := box36647_14_gram578_run16Rows.map Grid.ofRows
private theorem box36647_14_gram578_run16_eq : (box36647_14_gram578_run8.bind (run row36647Orientation.signs 8 0x509885a68096908686a598649054854250614061904182308610321085a982a98096216586a4a964816491548154615461526052504232a1)) = box36647_14_gram578_run16 := by decide +kernel

private def box36647_14_gram578_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram578_run16.bind (run row36647Orientation.signs 8 0x509885a68096908686a598649054854250614061904182308610321085a982a98096216586a4a964))).map Grid.toRows)
private def box36647_14_gram578_run24 : Option (Grid 11) := box36647_14_gram578_run24Rows.map Grid.ofRows
private theorem box36647_14_gram578_run24_eq : (box36647_14_gram578_run16.bind (run row36647Orientation.signs 8 0x509885a68096908686a598649054854250614061904182308610321085a982a98096216586a4a964)) = box36647_14_gram578_run24 := by decide +kernel

private def box36647_14_gram578_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram578_run24.bind (run row36647Orientation.signs 8 0x509885a68096908686a59864905485425061406190418230))).map Grid.toRows)
private def box36647_14_gram578_run32 : Option (Grid 11) := box36647_14_gram578_run32Rows.map Grid.ofRows
private theorem box36647_14_gram578_run32_eq : (box36647_14_gram578_run24.bind (run row36647Orientation.signs 8 0x509885a68096908686a59864905485425061406190418230)) = box36647_14_gram578_run32 := by decide +kernel

private def box36647_14_gram578_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram578_run32.bind (run row36647Orientation.signs 4 0x509885a680969086))).map Grid.toRows)
private def box36647_14_gram578_run40 : Option (Grid 11) := box36647_14_gram578_run40Rows.map Grid.ofRows
private theorem box36647_14_gram578_run40_eq : (box36647_14_gram578_run32.bind (run row36647Orientation.signs 4 0x509885a680969086)) = box36647_14_gram578_run40 := by decide +kernel

private theorem box36647_14_gram578_run : box36647_14_gram576_right.bind (run row36647Orientation.signs 44 0x509885a68096908686a598649054854250614061904182308610321085a982a98096216586a4a964816491548154615461526052504232a19041316063203120a4654265a165216561949564915460524052504242515041) = box36647_14_gram578_run40 :=
  run_from_eq row36647Orientation.signs 8 36 0x509885a68096908686a598649054854250614061904182308610321085a982a98096216586a4a964816491548154615461526052504232a19041316063203120a4654265a165216561949564915460524052504242515041 box36647_14_gram578_run0_eq (run_from_eq row36647Orientation.signs 8 28 0x509885a68096908686a598649054854250614061904182308610321085a982a98096216586a4a964816491548154615461526052504232a19041316063203120a4654265a1652165 box36647_14_gram578_run8_eq (run_from_eq row36647Orientation.signs 8 20 0x509885a68096908686a598649054854250614061904182308610321085a982a98096216586a4a964816491548154615461526052504232a1 box36647_14_gram578_run16_eq (run_from_eq row36647Orientation.signs 8 12 0x509885a68096908686a598649054854250614061904182308610321085a982a98096216586a4a964 box36647_14_gram578_run24_eq (run_from_eq row36647Orientation.signs 8 4 0x509885a68096908686a59864905485425061406190418230 box36647_14_gram578_run32_eq (box36647_14_gram578_run40_eq)))))

def box36647_14_gram578 : Tree 11 := .close 44 0x509885a68096908686a598649054854250614061904182308610321085a982a98096216586a4a964816491548154615461526052504232a19041316063203120a4654265a165216561949564915460524052504242515041
private theorem box36647_14_gram578_checked : box36647_14_gram578.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram576_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram578_run (by decide +kernel)

def box36647_14_gram576 : Tree 11 := .split 14 0x3270638485a686a4706261526052a465a26542654065956450626052 4 5 (9576976887510) box36647_14_gram577 box36647_14_gram578
private theorem box36647_14_gram576_checked : box36647_14_gram576.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram575_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram576_run box36647_14_gram576_left_eq box36647_14_gram576_right_eq box36647_14_gram577_checked box36647_14_gram578_checked

private def box36647_14_gram579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram575_right.bind (run row36647Orientation.signs 8 0x86a58694859498a2823085a992a892a6809686a4a964a48232a13160823042106372405263a132a1a32132703160809663846372605243a870619041a3213270316082a931766384985463725062615285a985a676a5216586a46194a9649254915471547062a752605240517495a465a2654265956450626052))).map Grid.toRows)
private def box36647_14_gram579_run0 : Option (Grid 11) := box36647_14_gram579_run0Rows.map Grid.ofRows
private theorem box36647_14_gram579_run0_eq : (box36647_14_gram575_right.bind (run row36647Orientation.signs 8 0x86a58694859498a2823085a992a892a6809686a4a964a48232a13160823042106372405263a132a1a32132703160809663846372605243a870619041a3213270316082a931766384985463725062615285a985a676a5216586a46194a9649254915471547062a752605240517495a465a2654265956450626052)) = box36647_14_gram579_run0 := by decide +kernel

private def box36647_14_gram579_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram579_run0.bind (run row36647Orientation.signs 8 0x86a58694859498a2823085a992a892a6809686a4a964a48232a13160823042106372405263a132a1a32132703160809663846372605243a870619041a3213270316082a931766384985463725062615285a985a676a5216586a46194a9649254915471547062a7526052))).map Grid.toRows)
private def box36647_14_gram579_run8 : Option (Grid 11) := box36647_14_gram579_run8Rows.map Grid.ofRows
private theorem box36647_14_gram579_run8_eq : (box36647_14_gram579_run0.bind (run row36647Orientation.signs 8 0x86a58694859498a2823085a992a892a6809686a4a964a48232a13160823042106372405263a132a1a32132703160809663846372605243a870619041a3213270316082a931766384985463725062615285a985a676a5216586a46194a9649254915471547062a7526052)) = box36647_14_gram579_run8 := by decide +kernel

private def box36647_14_gram579_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram579_run8.bind (run row36647Orientation.signs 8 0x86a58694859498a2823085a992a892a6809686a4a964a48232a13160823042106372405263a132a1a32132703160809663846372605243a870619041a3213270316082a931766384985463725062615285a985a676a5216586a4))).map Grid.toRows)
private def box36647_14_gram579_run16 : Option (Grid 11) := box36647_14_gram579_run16Rows.map Grid.ofRows
private theorem box36647_14_gram579_run16_eq : (box36647_14_gram579_run8.bind (run row36647Orientation.signs 8 0x86a58694859498a2823085a992a892a6809686a4a964a48232a13160823042106372405263a132a1a32132703160809663846372605243a870619041a3213270316082a931766384985463725062615285a985a676a5216586a4)) = box36647_14_gram579_run16 := by decide +kernel

private def box36647_14_gram579_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram579_run16.bind (run row36647Orientation.signs 8 0x86a58694859498a2823085a992a892a6809686a4a964a48232a13160823042106372405263a132a1a32132703160809663846372605243a870619041a3213270316082a9317663849854))).map Grid.toRows)
private def box36647_14_gram579_run24 : Option (Grid 11) := box36647_14_gram579_run24Rows.map Grid.ofRows
private theorem box36647_14_gram579_run24_eq : (box36647_14_gram579_run16.bind (run row36647Orientation.signs 8 0x86a58694859498a2823085a992a892a6809686a4a964a48232a13160823042106372405263a132a1a32132703160809663846372605243a870619041a3213270316082a9317663849854)) = box36647_14_gram579_run24 := by decide +kernel

private def box36647_14_gram579_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram579_run24.bind (run row36647Orientation.signs 8 0x86a58694859498a2823085a992a892a6809686a4a964a48232a13160823042106372405263a132a1a32132703160809663846372605243a87061))).map Grid.toRows)
private def box36647_14_gram579_run32 : Option (Grid 11) := box36647_14_gram579_run32Rows.map Grid.ofRows
private theorem box36647_14_gram579_run32_eq : (box36647_14_gram579_run24.bind (run row36647Orientation.signs 8 0x86a58694859498a2823085a992a892a6809686a4a964a48232a13160823042106372405263a132a1a32132703160809663846372605243a87061)) = box36647_14_gram579_run32 := by decide +kernel

private def box36647_14_gram579_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram579_run32.bind (run row36647Orientation.signs 8 0x86a58694859498a2823085a992a892a6809686a4a964a48232a13160823042106372405263a132a1a321))).map Grid.toRows)
private def box36647_14_gram579_run40 : Option (Grid 11) := box36647_14_gram579_run40Rows.map Grid.ofRows
private theorem box36647_14_gram579_run40_eq : (box36647_14_gram579_run32.bind (run row36647Orientation.signs 8 0x86a58694859498a2823085a992a892a6809686a4a964a48232a13160823042106372405263a132a1a321)) = box36647_14_gram579_run40 := by decide +kernel

private def box36647_14_gram579_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram579_run40.bind (run row36647Orientation.signs 8 0x86a58694859498a2823085a992a892a6809686a4a964a48232a1))).map Grid.toRows)
private def box36647_14_gram579_run48 : Option (Grid 11) := box36647_14_gram579_run48Rows.map Grid.ofRows
private theorem box36647_14_gram579_run48_eq : (box36647_14_gram579_run40.bind (run row36647Orientation.signs 8 0x86a58694859498a2823085a992a892a6809686a4a964a48232a1)) = box36647_14_gram579_run48 := by decide +kernel

private def box36647_14_gram579_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram579_run48.bind (run row36647Orientation.signs 5 0x86a58694859498a28230))).map Grid.toRows)
private def box36647_14_gram579_run56 : Option (Grid 11) := box36647_14_gram579_run56Rows.map Grid.ofRows
private theorem box36647_14_gram579_run56_eq : (box36647_14_gram579_run48.bind (run row36647Orientation.signs 5 0x86a58694859498a28230)) = box36647_14_gram579_run56 := by decide +kernel

private theorem box36647_14_gram579_run : box36647_14_gram575_right.bind (run row36647Orientation.signs 61 0x86a58694859498a2823085a992a892a6809686a4a964a48232a13160823042106372405263a132a1a32132703160809663846372605243a870619041a3213270316082a931766384985463725062615285a985a676a5216586a46194a9649254915471547062a752605240517495a465a2654265956450626052) = box36647_14_gram579_run56 :=
  run_from_eq row36647Orientation.signs 8 53 0x86a58694859498a2823085a992a892a6809686a4a964a48232a13160823042106372405263a132a1a32132703160809663846372605243a870619041a3213270316082a931766384985463725062615285a985a676a5216586a46194a9649254915471547062a752605240517495a465a2654265956450626052 box36647_14_gram579_run0_eq (run_from_eq row36647Orientation.signs 8 45 0x86a58694859498a2823085a992a892a6809686a4a964a48232a13160823042106372405263a132a1a32132703160809663846372605243a870619041a3213270316082a931766384985463725062615285a985a676a5216586a46194a9649254915471547062a7526052 box36647_14_gram579_run8_eq (run_from_eq row36647Orientation.signs 8 37 0x86a58694859498a2823085a992a892a6809686a4a964a48232a13160823042106372405263a132a1a32132703160809663846372605243a870619041a3213270316082a931766384985463725062615285a985a676a5216586a4 box36647_14_gram579_run16_eq (run_from_eq row36647Orientation.signs 8 29 0x86a58694859498a2823085a992a892a6809686a4a964a48232a13160823042106372405263a132a1a32132703160809663846372605243a870619041a3213270316082a9317663849854 box36647_14_gram579_run24_eq (run_from_eq row36647Orientation.signs 8 21 0x86a58694859498a2823085a992a892a6809686a4a964a48232a13160823042106372405263a132a1a32132703160809663846372605243a87061 box36647_14_gram579_run32_eq (run_from_eq row36647Orientation.signs 8 13 0x86a58694859498a2823085a992a892a6809686a4a964a48232a13160823042106372405263a132a1a321 box36647_14_gram579_run40_eq (run_from_eq row36647Orientation.signs 8 5 0x86a58694859498a2823085a992a892a6809686a4a964a48232a1 box36647_14_gram579_run48_eq (box36647_14_gram579_run56_eq)))))))

def box36647_14_gram579 : Tree 11 := .close 61 0x86a58694859498a2823085a992a892a6809686a4a964a48232a13160823042106372405263a132a1a32132703160809663846372605243a870619041a3213270316082a931766384985463725062615285a985a676a5216586a46194a9649254915471547062a752605240517495a465a2654265956450626052
private theorem box36647_14_gram579_checked : box36647_14_gram579.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram575_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram579_run (by decide +kernel)

def box36647_14_gram575 : Tree 11 := .split 7 0x9864215486a443a882a6a4654265 5 6 (163680793849423) box36647_14_gram576 box36647_14_gram579
private theorem box36647_14_gram575_checked : box36647_14_gram575.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram567_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram575_run box36647_14_gram575_left_eq box36647_14_gram575_right_eq box36647_14_gram576_checked box36647_14_gram579_checked

def box36647_14_gram567 : Tree 11 := .split 1 0x5041 4 6 (-163680793849423) box36647_14_gram568 box36647_14_gram575
private theorem box36647_14_gram567_checked : box36647_14_gram567.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram566_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram567_run box36647_14_gram567_left_eq box36647_14_gram567_right_eq box36647_14_gram568_checked box36647_14_gram575_checked

private def box36647_14_gram580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram566_right.bind (run row36647Orientation.signs 5 0x9154a062605295648154))).map Grid.toRows)
private def box36647_14_gram580_run0 : Option (Grid 11) := box36647_14_gram580_run0Rows.map Grid.ofRows
private theorem box36647_14_gram580_run0_eq : (box36647_14_gram566_right.bind (run row36647Orientation.signs 5 0x9154a062605295648154)) = box36647_14_gram580_run0 := by decide +kernel

private theorem box36647_14_gram580_run : box36647_14_gram566_right.bind (run row36647Orientation.signs 5 0x9154a062605295648154) = box36647_14_gram580_run0 :=
  box36647_14_gram580_run0_eq

private def box36647_14_gram580_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram580_run0 0 0 4 6 (-163680793849423) false).map Grid.toRows)
private def box36647_14_gram580_left : Option (Grid 11) := box36647_14_gram580_leftRows.map Grid.ofRows
private theorem box36647_14_gram580_left_eq : splitChild? row36647Orientation.signs box36647_14_gram580_run0 0 0 4 6 (-163680793849423) false = box36647_14_gram580_left := by decide +kernel

private def box36647_14_gram580_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram580_run0 0 0 4 6 (-163680793849423) true).map Grid.toRows)
private def box36647_14_gram580_right : Option (Grid 11) := box36647_14_gram580_rightRows.map Grid.ofRows
private theorem box36647_14_gram580_right_eq : splitChild? row36647Orientation.signs box36647_14_gram580_run0 0 0 4 6 (-163680793849423) true = box36647_14_gram580_right := by decide +kernel

private def box36647_14_gram581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram580_left.bind (run row36647Orientation.signs 7 0x21a66194915482a6869498649564))).map Grid.toRows)
private def box36647_14_gram581_run0 : Option (Grid 11) := box36647_14_gram581_run0Rows.map Grid.ofRows
private theorem box36647_14_gram581_run0_eq : (box36647_14_gram580_left.bind (run row36647Orientation.signs 7 0x21a66194915482a6869498649564)) = box36647_14_gram581_run0 := by decide +kernel

private theorem box36647_14_gram581_run : box36647_14_gram580_left.bind (run row36647Orientation.signs 7 0x21a66194915482a6869498649564) = box36647_14_gram581_run0 :=
  box36647_14_gram581_run0_eq

private def box36647_14_gram581_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram581_run0 0 0 5 6 (163680793849423) false).map Grid.toRows)
private def box36647_14_gram581_left : Option (Grid 11) := box36647_14_gram581_leftRows.map Grid.ofRows
private theorem box36647_14_gram581_left_eq : splitChild? row36647Orientation.signs box36647_14_gram581_run0 0 0 5 6 (163680793849423) false = box36647_14_gram581_left := by decide +kernel

private def box36647_14_gram581_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram581_run0 0 0 5 6 (163680793849423) true).map Grid.toRows)
private def box36647_14_gram581_right : Option (Grid 11) := box36647_14_gram581_rightRows.map Grid.ofRows
private theorem box36647_14_gram581_right_eq : splitChild? row36647Orientation.signs box36647_14_gram581_run0 0 0 5 6 (163680793849423) true = box36647_14_gram581_right := by decide +kernel

private def box36647_14_gram582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram581_left.bind (run row36647Orientation.signs 8 0x6052506161525021215485a6216586a46194a96491544251a465a26542659564))).map Grid.toRows)
private def box36647_14_gram582_run0 : Option (Grid 11) := box36647_14_gram582_run0Rows.map Grid.ofRows
private theorem box36647_14_gram582_run0_eq : (box36647_14_gram581_left.bind (run row36647Orientation.signs 8 0x6052506161525021215485a6216586a46194a96491544251a465a26542659564)) = box36647_14_gram582_run0 := by decide +kernel

private def box36647_14_gram582_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram582_run0.bind (run row36647Orientation.signs 8 0x6052506161525021215485a6216586a4))).map Grid.toRows)
private def box36647_14_gram582_run8 : Option (Grid 11) := box36647_14_gram582_run8Rows.map Grid.ofRows
private theorem box36647_14_gram582_run8_eq : (box36647_14_gram582_run0.bind (run row36647Orientation.signs 8 0x6052506161525021215485a6216586a4)) = box36647_14_gram582_run8 := by decide +kernel

private theorem box36647_14_gram582_run : box36647_14_gram581_left.bind (run row36647Orientation.signs 16 0x6052506161525021215485a6216586a46194a96491544251a465a26542659564) = box36647_14_gram582_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x6052506161525021215485a6216586a46194a96491544251a465a26542659564 box36647_14_gram582_run0_eq (box36647_14_gram582_run8_eq)

private def box36647_14_gram582_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram582_run8 0 0 4 5 (21905282244463) false).map Grid.toRows)
private def box36647_14_gram582_left : Option (Grid 11) := box36647_14_gram582_leftRows.map Grid.ofRows
private theorem box36647_14_gram582_left_eq : splitChild? row36647Orientation.signs box36647_14_gram582_run8 0 0 4 5 (21905282244463) false = box36647_14_gram582_left := by decide +kernel

private def box36647_14_gram582_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram582_run8 0 0 4 5 (21905282244463) true).map Grid.toRows)
private def box36647_14_gram582_right : Option (Grid 11) := box36647_14_gram582_rightRows.map Grid.ofRows
private theorem box36647_14_gram582_right_eq : splitChild? row36647Orientation.signs box36647_14_gram582_run8 0 0 4 5 (21905282244463) true = box36647_14_gram582_right := by decide +kernel

private def box36647_14_gram583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram582_left.bind (run row36647Orientation.signs 8 0x9082904182909280924082a990a840a8a084985490548054a961a0615021821040a885a686a4925491542154805461526052a0615061405190418041502181a6a4654265a16595646154215442514051))).map Grid.toRows)
private def box36647_14_gram583_run0 : Option (Grid 11) := box36647_14_gram583_run0Rows.map Grid.ofRows
private theorem box36647_14_gram583_run0_eq : (box36647_14_gram582_left.bind (run row36647Orientation.signs 8 0x9082904182909280924082a990a840a8a084985490548054a961a0615021821040a885a686a4925491542154805461526052a0615061405190418041502181a6a4654265a16595646154215442514051)) = box36647_14_gram583_run0 := by decide +kernel

private def box36647_14_gram583_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram583_run0.bind (run row36647Orientation.signs 8 0x9082904182909280924082a990a840a8a084985490548054a961a0615021821040a885a686a4925491542154805461526052a0615061405190418041502181a6))).map Grid.toRows)
private def box36647_14_gram583_run8 : Option (Grid 11) := box36647_14_gram583_run8Rows.map Grid.ofRows
private theorem box36647_14_gram583_run8_eq : (box36647_14_gram583_run0.bind (run row36647Orientation.signs 8 0x9082904182909280924082a990a840a8a084985490548054a961a0615021821040a885a686a4925491542154805461526052a0615061405190418041502181a6)) = box36647_14_gram583_run8 := by decide +kernel

private def box36647_14_gram583_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram583_run8.bind (run row36647Orientation.signs 8 0x9082904182909280924082a990a840a8a084985490548054a961a0615021821040a885a686a492549154215480546152))).map Grid.toRows)
private def box36647_14_gram583_run16 : Option (Grid 11) := box36647_14_gram583_run16Rows.map Grid.ofRows
private theorem box36647_14_gram583_run16_eq : (box36647_14_gram583_run8.bind (run row36647Orientation.signs 8 0x9082904182909280924082a990a840a8a084985490548054a961a0615021821040a885a686a492549154215480546152)) = box36647_14_gram583_run16 := by decide +kernel

private def box36647_14_gram583_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram583_run16.bind (run row36647Orientation.signs 8 0x9082904182909280924082a990a840a8a084985490548054a961a06150218210))).map Grid.toRows)
private def box36647_14_gram583_run24 : Option (Grid 11) := box36647_14_gram583_run24Rows.map Grid.ofRows
private theorem box36647_14_gram583_run24_eq : (box36647_14_gram583_run16.bind (run row36647Orientation.signs 8 0x9082904182909280924082a990a840a8a084985490548054a961a06150218210)) = box36647_14_gram583_run24 := by decide +kernel

private def box36647_14_gram583_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram583_run24.bind (run row36647Orientation.signs 8 0x9082904182909280924082a990a840a8))).map Grid.toRows)
private def box36647_14_gram583_run32 : Option (Grid 11) := box36647_14_gram583_run32Rows.map Grid.ofRows
private theorem box36647_14_gram583_run32_eq : (box36647_14_gram583_run24.bind (run row36647Orientation.signs 8 0x9082904182909280924082a990a840a8)) = box36647_14_gram583_run32 := by decide +kernel

private theorem box36647_14_gram583_run : box36647_14_gram582_left.bind (run row36647Orientation.signs 40 0x9082904182909280924082a990a840a8a084985490548054a961a0615021821040a885a686a4925491542154805461526052a0615061405190418041502181a6a4654265a16595646154215442514051) = box36647_14_gram583_run32 :=
  run_from_eq row36647Orientation.signs 8 32 0x9082904182909280924082a990a840a8a084985490548054a961a0615021821040a885a686a4925491542154805461526052a0615061405190418041502181a6a4654265a16595646154215442514051 box36647_14_gram583_run0_eq (run_from_eq row36647Orientation.signs 8 24 0x9082904182909280924082a990a840a8a084985490548054a961a0615021821040a885a686a4925491542154805461526052a0615061405190418041502181a6 box36647_14_gram583_run8_eq (run_from_eq row36647Orientation.signs 8 16 0x9082904182909280924082a990a840a8a084985490548054a961a0615021821040a885a686a492549154215480546152 box36647_14_gram583_run16_eq (run_from_eq row36647Orientation.signs 8 8 0x9082904182909280924082a990a840a8a084985490548054a961a06150218210 box36647_14_gram583_run24_eq (box36647_14_gram583_run32_eq))))

def box36647_14_gram583 : Tree 11 := .close 40 0x9082904182909280924082a990a840a8a084985490548054a961a0615021821040a885a686a4925491542154805461526052a0615061405190418041502181a6a4654265a16595646154215442514051
private theorem box36647_14_gram583_checked : box36647_14_gram583.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram582_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram583_run (by decide +kernel)

private def box36647_14_gram584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram582_right.bind (run row36647Orientation.signs 8 0x804181408120821082a981a980a990a840a8985490548054a452a961a06140519041502185a64265a165806586a492549154815461542154a4524251))).map Grid.toRows)
private def box36647_14_gram584_run0 : Option (Grid 11) := box36647_14_gram584_run0Rows.map Grid.ofRows
private theorem box36647_14_gram584_run0_eq : (box36647_14_gram582_right.bind (run row36647Orientation.signs 8 0x804181408120821082a981a980a990a840a8985490548054a452a961a06140519041502185a64265a165806586a492549154815461542154a4524251)) = box36647_14_gram584_run0 := by decide +kernel

private def box36647_14_gram584_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram584_run0.bind (run row36647Orientation.signs 8 0x804181408120821082a981a980a990a840a8985490548054a452a961a06140519041502185a64265a1658065))).map Grid.toRows)
private def box36647_14_gram584_run8 : Option (Grid 11) := box36647_14_gram584_run8Rows.map Grid.ofRows
private theorem box36647_14_gram584_run8_eq : (box36647_14_gram584_run0.bind (run row36647Orientation.signs 8 0x804181408120821082a981a980a990a840a8985490548054a452a961a06140519041502185a64265a1658065)) = box36647_14_gram584_run8 := by decide +kernel

private def box36647_14_gram584_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram584_run8.bind (run row36647Orientation.signs 8 0x804181408120821082a981a980a990a840a8985490548054a452a961))).map Grid.toRows)
private def box36647_14_gram584_run16 : Option (Grid 11) := box36647_14_gram584_run16Rows.map Grid.ofRows
private theorem box36647_14_gram584_run16_eq : (box36647_14_gram584_run8.bind (run row36647Orientation.signs 8 0x804181408120821082a981a980a990a840a8985490548054a452a961)) = box36647_14_gram584_run16 := by decide +kernel

private def box36647_14_gram584_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram584_run16.bind (run row36647Orientation.signs 6 0x804181408120821082a981a9))).map Grid.toRows)
private def box36647_14_gram584_run24 : Option (Grid 11) := box36647_14_gram584_run24Rows.map Grid.ofRows
private theorem box36647_14_gram584_run24_eq : (box36647_14_gram584_run16.bind (run row36647Orientation.signs 6 0x804181408120821082a981a9)) = box36647_14_gram584_run24 := by decide +kernel

private theorem box36647_14_gram584_run : box36647_14_gram582_right.bind (run row36647Orientation.signs 30 0x804181408120821082a981a980a990a840a8985490548054a452a961a06140519041502185a64265a165806586a492549154815461542154a4524251) = box36647_14_gram584_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0x804181408120821082a981a980a990a840a8985490548054a452a961a06140519041502185a64265a165806586a492549154815461542154a4524251 box36647_14_gram584_run0_eq (run_from_eq row36647Orientation.signs 8 14 0x804181408120821082a981a980a990a840a8985490548054a452a961a06140519041502185a64265a1658065 box36647_14_gram584_run8_eq (run_from_eq row36647Orientation.signs 8 6 0x804181408120821082a981a980a990a840a8985490548054a452a961 box36647_14_gram584_run16_eq (box36647_14_gram584_run24_eq)))

def box36647_14_gram584 : Tree 11 := .close 30 0x804181408120821082a981a980a990a840a8985490548054a452a961a06140519041502185a64265a165806586a492549154815461542154a4524251
private theorem box36647_14_gram584_checked : box36647_14_gram584.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram582_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram584_run (by decide +kernel)

def box36647_14_gram582 : Tree 11 := .split 16 0x6052506161525021215485a6216586a46194a96491544251a465a26542659564 4 5 (21905282244463) box36647_14_gram583 box36647_14_gram584
private theorem box36647_14_gram582_checked : box36647_14_gram582.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram581_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram582_run box36647_14_gram582_left_eq box36647_14_gram582_right_eq box36647_14_gram583_checked box36647_14_gram584_checked

private def box36647_14_gram585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram581_right.bind (run row36647Orientation.signs 8 0x21656194915485a621a6a26542659564))).map Grid.toRows)
private def box36647_14_gram585_run0 : Option (Grid 11) := box36647_14_gram585_run0Rows.map Grid.ofRows
private theorem box36647_14_gram585_run0_eq : (box36647_14_gram581_right.bind (run row36647Orientation.signs 8 0x21656194915485a621a6a26542659564)) = box36647_14_gram585_run0 := by decide +kernel

private theorem box36647_14_gram585_run : box36647_14_gram581_right.bind (run row36647Orientation.signs 8 0x21656194915485a621a6a26542659564) = box36647_14_gram585_run0 :=
  box36647_14_gram585_run0_eq

private def box36647_14_gram585_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram585_run0 0 0 4 5 (21905282244463) false).map Grid.toRows)
private def box36647_14_gram585_left : Option (Grid 11) := box36647_14_gram585_leftRows.map Grid.ofRows
private theorem box36647_14_gram585_left_eq : splitChild? row36647Orientation.signs box36647_14_gram585_run0 0 0 4 5 (21905282244463) false = box36647_14_gram585_left := by decide +kernel

private def box36647_14_gram585_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram585_run0 0 0 4 5 (21905282244463) true).map Grid.toRows)
private def box36647_14_gram585_right : Option (Grid 11) := box36647_14_gram585_rightRows.map Grid.ofRows
private theorem box36647_14_gram585_right_eq : splitChild? row36647Orientation.signs box36647_14_gram585_run0 0 0 4 5 (21905282244463) true = box36647_14_gram585_right := by decide +kernel

private def box36647_14_gram586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram585_left.bind (run row36647Orientation.signs 8 0xa654a482821082a981a98054a96185a98095985490546152a96140519041502185a9a96498549154615421546152a4654265216561949564915481544251))).map Grid.toRows)
private def box36647_14_gram586_run0 : Option (Grid 11) := box36647_14_gram586_run0Rows.map Grid.ofRows
private theorem box36647_14_gram586_run0_eq : (box36647_14_gram585_left.bind (run row36647Orientation.signs 8 0xa654a482821082a981a98054a96185a98095985490546152a96140519041502185a9a96498549154615421546152a4654265216561949564915481544251)) = box36647_14_gram586_run0 := by decide +kernel

private def box36647_14_gram586_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram586_run0.bind (run row36647Orientation.signs 8 0xa654a482821082a981a98054a96185a98095985490546152a96140519041502185a9a96498549154615421546152))).map Grid.toRows)
private def box36647_14_gram586_run8 : Option (Grid 11) := box36647_14_gram586_run8Rows.map Grid.ofRows
private theorem box36647_14_gram586_run8_eq : (box36647_14_gram586_run0.bind (run row36647Orientation.signs 8 0xa654a482821082a981a98054a96185a98095985490546152a96140519041502185a9a96498549154615421546152)) = box36647_14_gram586_run8 := by decide +kernel

private def box36647_14_gram586_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram586_run8.bind (run row36647Orientation.signs 8 0xa654a482821082a981a98054a96185a98095985490546152a96140519041))).map Grid.toRows)
private def box36647_14_gram586_run16 : Option (Grid 11) := box36647_14_gram586_run16Rows.map Grid.ofRows
private theorem box36647_14_gram586_run16_eq : (box36647_14_gram586_run8.bind (run row36647Orientation.signs 8 0xa654a482821082a981a98054a96185a98095985490546152a96140519041)) = box36647_14_gram586_run16 := by decide +kernel

private def box36647_14_gram586_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram586_run16.bind (run row36647Orientation.signs 7 0xa654a482821082a981a98054a961))).map Grid.toRows)
private def box36647_14_gram586_run24 : Option (Grid 11) := box36647_14_gram586_run24Rows.map Grid.ofRows
private theorem box36647_14_gram586_run24_eq : (box36647_14_gram586_run16.bind (run row36647Orientation.signs 7 0xa654a482821082a981a98054a961)) = box36647_14_gram586_run24 := by decide +kernel

private theorem box36647_14_gram586_run : box36647_14_gram585_left.bind (run row36647Orientation.signs 31 0xa654a482821082a981a98054a96185a98095985490546152a96140519041502185a9a96498549154615421546152a4654265216561949564915481544251) = box36647_14_gram586_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0xa654a482821082a981a98054a96185a98095985490546152a96140519041502185a9a96498549154615421546152a4654265216561949564915481544251 box36647_14_gram586_run0_eq (run_from_eq row36647Orientation.signs 8 15 0xa654a482821082a981a98054a96185a98095985490546152a96140519041502185a9a96498549154615421546152 box36647_14_gram586_run8_eq (run_from_eq row36647Orientation.signs 8 7 0xa654a482821082a981a98054a96185a98095985490546152a96140519041 box36647_14_gram586_run16_eq (box36647_14_gram586_run24_eq)))

def box36647_14_gram586 : Tree 11 := .close 31 0xa654a482821082a981a98054a96185a98095985490546152a96140519041502185a9a96498549154615421546152a4654265216561949564915481544251
private theorem box36647_14_gram586_checked : box36647_14_gram586.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram585_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram586_run (by decide +kernel)

private def box36647_14_gram587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram585_right.bind (run row36647Orientation.signs 8 0x80418120821082a981a940a898548054a961a06140518041a021502185a981a9a1659154615421546152405150214265a964956498542154a4524251))).map Grid.toRows)
private def box36647_14_gram587_run0 : Option (Grid 11) := box36647_14_gram587_run0Rows.map Grid.ofRows
private theorem box36647_14_gram587_run0_eq : (box36647_14_gram585_right.bind (run row36647Orientation.signs 8 0x80418120821082a981a940a898548054a961a06140518041a021502185a981a9a1659154615421546152405150214265a964956498542154a4524251)) = box36647_14_gram587_run0 := by decide +kernel

private def box36647_14_gram587_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram587_run0.bind (run row36647Orientation.signs 8 0x80418120821082a981a940a898548054a961a06140518041a021502185a981a9a16591546154215461524051))).map Grid.toRows)
private def box36647_14_gram587_run8 : Option (Grid 11) := box36647_14_gram587_run8Rows.map Grid.ofRows
private theorem box36647_14_gram587_run8_eq : (box36647_14_gram587_run0.bind (run row36647Orientation.signs 8 0x80418120821082a981a940a898548054a961a06140518041a021502185a981a9a16591546154215461524051)) = box36647_14_gram587_run8 := by decide +kernel

private def box36647_14_gram587_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram587_run8.bind (run row36647Orientation.signs 8 0x80418120821082a981a940a898548054a961a06140518041a0215021))).map Grid.toRows)
private def box36647_14_gram587_run16 : Option (Grid 11) := box36647_14_gram587_run16Rows.map Grid.ofRows
private theorem box36647_14_gram587_run16_eq : (box36647_14_gram587_run8.bind (run row36647Orientation.signs 8 0x80418120821082a981a940a898548054a961a06140518041a0215021)) = box36647_14_gram587_run16 := by decide +kernel

private def box36647_14_gram587_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram587_run16.bind (run row36647Orientation.signs 6 0x80418120821082a981a940a8))).map Grid.toRows)
private def box36647_14_gram587_run24 : Option (Grid 11) := box36647_14_gram587_run24Rows.map Grid.ofRows
private theorem box36647_14_gram587_run24_eq : (box36647_14_gram587_run16.bind (run row36647Orientation.signs 6 0x80418120821082a981a940a8)) = box36647_14_gram587_run24 := by decide +kernel

private theorem box36647_14_gram587_run : box36647_14_gram585_right.bind (run row36647Orientation.signs 30 0x80418120821082a981a940a898548054a961a06140518041a021502185a981a9a1659154615421546152405150214265a964956498542154a4524251) = box36647_14_gram587_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0x80418120821082a981a940a898548054a961a06140518041a021502185a981a9a1659154615421546152405150214265a964956498542154a4524251 box36647_14_gram587_run0_eq (run_from_eq row36647Orientation.signs 8 14 0x80418120821082a981a940a898548054a961a06140518041a021502185a981a9a16591546154215461524051 box36647_14_gram587_run8_eq (run_from_eq row36647Orientation.signs 8 6 0x80418120821082a981a940a898548054a961a06140518041a0215021 box36647_14_gram587_run16_eq (box36647_14_gram587_run24_eq)))

def box36647_14_gram587 : Tree 11 := .close 30 0x80418120821082a981a940a898548054a961a06140518041a021502185a981a9a1659154615421546152405150214265a964956498542154a4524251
private theorem box36647_14_gram587_checked : box36647_14_gram587.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram585_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram587_run (by decide +kernel)

def box36647_14_gram585 : Tree 11 := .split 8 0x21656194915485a621a6a26542659564 4 5 (21905282244463) box36647_14_gram586 box36647_14_gram587
private theorem box36647_14_gram585_checked : box36647_14_gram585.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram581_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram585_run box36647_14_gram585_left_eq box36647_14_gram585_right_eq box36647_14_gram586_checked box36647_14_gram587_checked

def box36647_14_gram581 : Tree 11 := .split 7 0x21a66194915482a6869498649564 5 6 (163680793849423) box36647_14_gram582 box36647_14_gram585
private theorem box36647_14_gram581_checked : box36647_14_gram581.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram580_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram581_run box36647_14_gram581_left_eq box36647_14_gram581_right_eq box36647_14_gram582_checked box36647_14_gram585_checked

private def box36647_14_gram588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram580_right.bind (run row36647Orientation.signs 8 0x42512165615282a621a661949154615221a6a465426561949564))).map Grid.toRows)
private def box36647_14_gram588_run0 : Option (Grid 11) := box36647_14_gram588_run0Rows.map Grid.ofRows
private theorem box36647_14_gram588_run0_eq : (box36647_14_gram580_right.bind (run row36647Orientation.signs 8 0x42512165615282a621a661949154615221a6a465426561949564)) = box36647_14_gram588_run0 := by decide +kernel

private def box36647_14_gram588_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram588_run0.bind (run row36647Orientation.signs 5 0x42512165615282a621a6))).map Grid.toRows)
private def box36647_14_gram588_run8 : Option (Grid 11) := box36647_14_gram588_run8Rows.map Grid.ofRows
private theorem box36647_14_gram588_run8_eq : (box36647_14_gram588_run0.bind (run row36647Orientation.signs 5 0x42512165615282a621a6)) = box36647_14_gram588_run8 := by decide +kernel

private theorem box36647_14_gram588_run : box36647_14_gram580_right.bind (run row36647Orientation.signs 13 0x42512165615282a621a661949154615221a6a465426561949564) = box36647_14_gram588_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x42512165615282a621a661949154615221a6a465426561949564 box36647_14_gram588_run0_eq (box36647_14_gram588_run8_eq)

private def box36647_14_gram588_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram588_run8 0 0 5 6 (163680793849423) false).map Grid.toRows)
private def box36647_14_gram588_left : Option (Grid 11) := box36647_14_gram588_leftRows.map Grid.ofRows
private theorem box36647_14_gram588_left_eq : splitChild? row36647Orientation.signs box36647_14_gram588_run8 0 0 5 6 (163680793849423) false = box36647_14_gram588_left := by decide +kernel

private def box36647_14_gram588_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram588_run8 0 0 5 6 (163680793849423) true).map Grid.toRows)
private def box36647_14_gram588_right : Option (Grid 11) := box36647_14_gram588_rightRows.map Grid.ofRows
private theorem box36647_14_gram588_right_eq : splitChild? row36647Orientation.signs box36647_14_gram588_run8 0 0 5 6 (163680793849423) true = box36647_14_gram588_right := by decide +kernel

private def box36647_14_gram589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram588_left.bind (run row36647Orientation.signs 8 0x80418120821082a981a980a990a8a165a08498549254915480546152a961a0614061954190418041402185a981a985a6a465a16586a486948194a964986495649164915461542154645261526052506140515021a465a2654265216586a486949564615464526152))).map Grid.toRows)
private def box36647_14_gram589_run0 : Option (Grid 11) := box36647_14_gram589_run0Rows.map Grid.ofRows
private theorem box36647_14_gram589_run0_eq : (box36647_14_gram588_left.bind (run row36647Orientation.signs 8 0x80418120821082a981a980a990a8a165a08498549254915480546152a961a0614061954190418041402185a981a985a6a465a16586a486948194a964986495649164915461542154645261526052506140515021a465a2654265216586a486949564615464526152)) = box36647_14_gram589_run0 := by decide +kernel

private def box36647_14_gram589_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram589_run0.bind (run row36647Orientation.signs 8 0x80418120821082a981a980a990a8a165a08498549254915480546152a961a0614061954190418041402185a981a985a6a465a16586a486948194a964986495649164915461542154645261526052506140515021a465a265))).map Grid.toRows)
private def box36647_14_gram589_run8 : Option (Grid 11) := box36647_14_gram589_run8Rows.map Grid.ofRows
private theorem box36647_14_gram589_run8_eq : (box36647_14_gram589_run0.bind (run row36647Orientation.signs 8 0x80418120821082a981a980a990a8a165a08498549254915480546152a961a0614061954190418041402185a981a985a6a465a16586a486948194a964986495649164915461542154645261526052506140515021a465a265)) = box36647_14_gram589_run8 := by decide +kernel

private def box36647_14_gram589_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram589_run8.bind (run row36647Orientation.signs 8 0x80418120821082a981a980a990a8a165a08498549254915480546152a961a0614061954190418041402185a981a985a6a465a16586a486948194a964986495649164915461542154))).map Grid.toRows)
private def box36647_14_gram589_run16 : Option (Grid 11) := box36647_14_gram589_run16Rows.map Grid.ofRows
private theorem box36647_14_gram589_run16_eq : (box36647_14_gram589_run8.bind (run row36647Orientation.signs 8 0x80418120821082a981a980a990a8a165a08498549254915480546152a961a0614061954190418041402185a981a985a6a465a16586a486948194a964986495649164915461542154)) = box36647_14_gram589_run16 := by decide +kernel

private def box36647_14_gram589_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram589_run16.bind (run row36647Orientation.signs 8 0x80418120821082a981a980a990a8a165a08498549254915480546152a961a0614061954190418041402185a981a985a6a465a16586a48694))).map Grid.toRows)
private def box36647_14_gram589_run24 : Option (Grid 11) := box36647_14_gram589_run24Rows.map Grid.ofRows
private theorem box36647_14_gram589_run24_eq : (box36647_14_gram589_run16.bind (run row36647Orientation.signs 8 0x80418120821082a981a980a990a8a165a08498549254915480546152a961a0614061954190418041402185a981a985a6a465a16586a48694)) = box36647_14_gram589_run24 := by decide +kernel

private def box36647_14_gram589_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram589_run24.bind (run row36647Orientation.signs 8 0x80418120821082a981a980a990a8a165a08498549254915480546152a961a0614061954190418041))).map Grid.toRows)
private def box36647_14_gram589_run32 : Option (Grid 11) := box36647_14_gram589_run32Rows.map Grid.ofRows
private theorem box36647_14_gram589_run32_eq : (box36647_14_gram589_run24.bind (run row36647Orientation.signs 8 0x80418120821082a981a980a990a8a165a08498549254915480546152a961a0614061954190418041)) = box36647_14_gram589_run32 := by decide +kernel

private def box36647_14_gram589_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram589_run32.bind (run row36647Orientation.signs 8 0x80418120821082a981a980a990a8a165a084985492549154))).map Grid.toRows)
private def box36647_14_gram589_run40 : Option (Grid 11) := box36647_14_gram589_run40Rows.map Grid.ofRows
private theorem box36647_14_gram589_run40_eq : (box36647_14_gram589_run32.bind (run row36647Orientation.signs 8 0x80418120821082a981a980a990a8a165a084985492549154)) = box36647_14_gram589_run40 := by decide +kernel

private def box36647_14_gram589_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram589_run40.bind (run row36647Orientation.signs 4 0x80418120821082a9))).map Grid.toRows)
private def box36647_14_gram589_run48 : Option (Grid 11) := box36647_14_gram589_run48Rows.map Grid.ofRows
private theorem box36647_14_gram589_run48_eq : (box36647_14_gram589_run40.bind (run row36647Orientation.signs 4 0x80418120821082a9)) = box36647_14_gram589_run48 := by decide +kernel

private theorem box36647_14_gram589_run : box36647_14_gram588_left.bind (run row36647Orientation.signs 52 0x80418120821082a981a980a990a8a165a08498549254915480546152a961a0614061954190418041402185a981a985a6a465a16586a486948194a964986495649164915461542154645261526052506140515021a465a2654265216586a486949564615464526152) = box36647_14_gram589_run48 :=
  run_from_eq row36647Orientation.signs 8 44 0x80418120821082a981a980a990a8a165a08498549254915480546152a961a0614061954190418041402185a981a985a6a465a16586a486948194a964986495649164915461542154645261526052506140515021a465a2654265216586a486949564615464526152 box36647_14_gram589_run0_eq (run_from_eq row36647Orientation.signs 8 36 0x80418120821082a981a980a990a8a165a08498549254915480546152a961a0614061954190418041402185a981a985a6a465a16586a486948194a964986495649164915461542154645261526052506140515021a465a265 box36647_14_gram589_run8_eq (run_from_eq row36647Orientation.signs 8 28 0x80418120821082a981a980a990a8a165a08498549254915480546152a961a0614061954190418041402185a981a985a6a465a16586a486948194a964986495649164915461542154 box36647_14_gram589_run16_eq (run_from_eq row36647Orientation.signs 8 20 0x80418120821082a981a980a990a8a165a08498549254915480546152a961a0614061954190418041402185a981a985a6a465a16586a48694 box36647_14_gram589_run24_eq (run_from_eq row36647Orientation.signs 8 12 0x80418120821082a981a980a990a8a165a08498549254915480546152a961a0614061954190418041 box36647_14_gram589_run32_eq (run_from_eq row36647Orientation.signs 8 4 0x80418120821082a981a980a990a8a165a084985492549154 box36647_14_gram589_run40_eq (box36647_14_gram589_run48_eq))))))

def box36647_14_gram589 : Tree 11 := .close 52 0x80418120821082a981a980a990a8a165a08498549254915480546152a961a0614061954190418041402185a981a985a6a465a16586a486948194a964986495649164915461542154645261526052506140515021a465a2654265216586a486949564615464526152
private theorem box36647_14_gram589_checked : box36647_14_gram589.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram588_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram589_run (by decide +kernel)

private def box36647_14_gram590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram588_right.bind (run row36647Orientation.signs 8 0x84a2a482821081548542821082a99854805485a981a9809598549054a961402185a96152854240519041502182a998642154216586a46194a96492549154a465a26542659564))).map Grid.toRows)
private def box36647_14_gram590_run0 : Option (Grid 11) := box36647_14_gram590_run0Rows.map Grid.ofRows
private theorem box36647_14_gram590_run0_eq : (box36647_14_gram588_right.bind (run row36647Orientation.signs 8 0x84a2a482821081548542821082a99854805485a981a9809598549054a961402185a96152854240519041502182a998642154216586a46194a96492549154a465a26542659564)) = box36647_14_gram590_run0 := by decide +kernel

private def box36647_14_gram590_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram590_run0.bind (run row36647Orientation.signs 8 0x84a2a482821081548542821082a99854805485a981a9809598549054a961402185a96152854240519041502182a998642154216586a4))).map Grid.toRows)
private def box36647_14_gram590_run8 : Option (Grid 11) := box36647_14_gram590_run8Rows.map Grid.ofRows
private theorem box36647_14_gram590_run8_eq : (box36647_14_gram590_run0.bind (run row36647Orientation.signs 8 0x84a2a482821081548542821082a99854805485a981a9809598549054a961402185a96152854240519041502182a998642154216586a4)) = box36647_14_gram590_run8 := by decide +kernel

private def box36647_14_gram590_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram590_run8.bind (run row36647Orientation.signs 8 0x84a2a482821081548542821082a99854805485a981a9809598549054a961402185a961528542))).map Grid.toRows)
private def box36647_14_gram590_run16 : Option (Grid 11) := box36647_14_gram590_run16Rows.map Grid.ofRows
private theorem box36647_14_gram590_run16_eq : (box36647_14_gram590_run8.bind (run row36647Orientation.signs 8 0x84a2a482821081548542821082a99854805485a981a9809598549054a961402185a961528542)) = box36647_14_gram590_run16 := by decide +kernel

private def box36647_14_gram590_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram590_run16.bind (run row36647Orientation.signs 8 0x84a2a482821081548542821082a99854805485a981a9))).map Grid.toRows)
private def box36647_14_gram590_run24 : Option (Grid 11) := box36647_14_gram590_run24Rows.map Grid.ofRows
private theorem box36647_14_gram590_run24_eq : (box36647_14_gram590_run16.bind (run row36647Orientation.signs 8 0x84a2a482821081548542821082a99854805485a981a9)) = box36647_14_gram590_run24 := by decide +kernel

private def box36647_14_gram590_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram590_run24.bind (run row36647Orientation.signs 3 0x84a2a4828210))).map Grid.toRows)
private def box36647_14_gram590_run32 : Option (Grid 11) := box36647_14_gram590_run32Rows.map Grid.ofRows
private theorem box36647_14_gram590_run32_eq : (box36647_14_gram590_run24.bind (run row36647Orientation.signs 3 0x84a2a4828210)) = box36647_14_gram590_run32 := by decide +kernel

private theorem box36647_14_gram590_run : box36647_14_gram588_right.bind (run row36647Orientation.signs 35 0x84a2a482821081548542821082a99854805485a981a9809598549054a961402185a96152854240519041502182a998642154216586a46194a96492549154a465a26542659564) = box36647_14_gram590_run32 :=
  run_from_eq row36647Orientation.signs 8 27 0x84a2a482821081548542821082a99854805485a981a9809598549054a961402185a96152854240519041502182a998642154216586a46194a96492549154a465a26542659564 box36647_14_gram590_run0_eq (run_from_eq row36647Orientation.signs 8 19 0x84a2a482821081548542821082a99854805485a981a9809598549054a961402185a96152854240519041502182a998642154216586a4 box36647_14_gram590_run8_eq (run_from_eq row36647Orientation.signs 8 11 0x84a2a482821081548542821082a99854805485a981a9809598549054a961402185a961528542 box36647_14_gram590_run16_eq (run_from_eq row36647Orientation.signs 8 3 0x84a2a482821081548542821082a99854805485a981a9 box36647_14_gram590_run24_eq (box36647_14_gram590_run32_eq))))

def box36647_14_gram590 : Tree 11 := .close 35 0x84a2a482821081548542821082a99854805485a981a9809598549054a961402185a96152854240519041502182a998642154216586a46194a96492549154a465a26542659564
private theorem box36647_14_gram590_checked : box36647_14_gram590.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram588_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram590_run (by decide +kernel)

def box36647_14_gram588 : Tree 11 := .split 13 0x42512165615282a621a661949154615221a6a465426561949564 5 6 (163680793849423) box36647_14_gram589 box36647_14_gram590
private theorem box36647_14_gram588_checked : box36647_14_gram588.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram580_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram588_run box36647_14_gram588_left_eq box36647_14_gram588_right_eq box36647_14_gram589_checked box36647_14_gram590_checked

def box36647_14_gram580 : Tree 11 := .split 5 0x9154a062605295648154 4 6 (-163680793849423) box36647_14_gram581 box36647_14_gram588
private theorem box36647_14_gram580_checked : box36647_14_gram580.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram566_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram580_run box36647_14_gram580_left_eq box36647_14_gram580_right_eq box36647_14_gram581_checked box36647_14_gram588_checked

def box36647_14_gram566 : Tree 11 := .split 2 0x42a6a265 4 5 (15741129565987) box36647_14_gram567 box36647_14_gram580
theorem box36647_14_gram566_checked : box36647_14_gram566.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram565_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram566_run box36647_14_gram566_left_eq box36647_14_gram566_right_eq box36647_14_gram567_checked box36647_14_gram580_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
