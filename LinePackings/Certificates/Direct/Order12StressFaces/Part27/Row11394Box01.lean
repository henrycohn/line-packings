module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11394Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11394Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11394 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11394_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11394Pattern row11394Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box11394_1_start : Option (Grid 12) := box11394_1_startRows.map Grid.ofRows
private theorem box11394_1_start_eq : (some (angleStart row11394Pattern row11394Cuts (204157319045446, 204526754952379))) = box11394_1_start := by decide +kernel

private def box11394_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_1_start.bind (run row11394Orientation.signs 20 0xb580b4a9b084a4b9b4a9a571a4b9b4a9a17240312130a4b9b4a9a2b6b276a1738143b07243813270))).map Grid.toRows)
private def box11394_1_gram0_run0 : Option (Grid 12) := box11394_1_gram0_run0Rows.map Grid.ofRows
private theorem box11394_1_gram0_run0_eq : (box11394_1_start.bind (run row11394Orientation.signs 20 0xb580b4a9b084a4b9b4a9a571a4b9b4a9a17240312130a4b9b4a9a2b6b276a1738143b07243813270)) = box11394_1_gram0_run0 := by decide +kernel

private theorem box11394_1_gram0_run : box11394_1_start.bind (run row11394Orientation.signs 20 0xb580b4a9b084a4b9b4a9a571a4b9b4a9a17240312130a4b9b4a9a2b6b276a1738143b07243813270) = box11394_1_gram0_run0 :=
  box11394_1_gram0_run0_eq

private def box11394_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_1_gram0_run0 0 0 5 11 (-97996526985914) false).map Grid.toRows)
private def box11394_1_gram0_left : Option (Grid 12) := box11394_1_gram0_leftRows.map Grid.ofRows
private theorem box11394_1_gram0_left_eq : splitChild? row11394Orientation.signs box11394_1_gram0_run0 0 0 5 11 (-97996526985914) false = box11394_1_gram0_left := by decide +kernel

private def box11394_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_1_gram0_run0 0 0 5 11 (-97996526985914) true).map Grid.toRows)
private def box11394_1_gram0_right : Option (Grid 12) := box11394_1_gram0_rightRows.map Grid.ofRows
private theorem box11394_1_gram0_right_eq : splitChild? row11394Orientation.signs box11394_1_gram0_run0 0 0 5 11 (-97996526985914) true = box11394_1_gram0_right := by decide +kernel

private theorem box11394_1_gram1_run : box11394_1_gram0_left.bind (run row11394Orientation.signs 0 0x0) = box11394_1_gram0_left :=
  run_from_zero row11394Orientation.signs 0 box11394_1_gram0_left

private def box11394_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_1_gram0_left 0 0 5 10 (82677674239825) false).map Grid.toRows)
private def box11394_1_gram1_left : Option (Grid 12) := box11394_1_gram1_leftRows.map Grid.ofRows
private theorem box11394_1_gram1_left_eq : splitChild? row11394Orientation.signs box11394_1_gram0_left 0 0 5 10 (82677674239825) false = box11394_1_gram1_left := by decide +kernel

private def box11394_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_1_gram0_left 0 0 5 10 (82677674239825) true).map Grid.toRows)
private def box11394_1_gram1_right : Option (Grid 12) := box11394_1_gram1_rightRows.map Grid.ofRows
private theorem box11394_1_gram1_right_eq : splitChild? row11394Orientation.signs box11394_1_gram0_left 0 0 5 10 (82677674239825) true = box11394_1_gram1_right := by decide +kernel

private theorem box11394_1_gram2_run : box11394_1_gram1_left.bind (run row11394Orientation.signs 0 0x0) = box11394_1_gram1_left :=
  run_from_zero row11394Orientation.signs 0 box11394_1_gram1_left

private def box11394_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_1_gram1_left 0 0 5 11 (-139654423364051) false).map Grid.toRows)
private def box11394_1_gram2_left : Option (Grid 12) := box11394_1_gram2_leftRows.map Grid.ofRows
private theorem box11394_1_gram2_left_eq : splitChild? row11394Orientation.signs box11394_1_gram1_left 0 0 5 11 (-139654423364051) false = box11394_1_gram2_left := by decide +kernel

private def box11394_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_1_gram1_left 0 0 5 11 (-139654423364051) true).map Grid.toRows)
private def box11394_1_gram2_right : Option (Grid 12) := box11394_1_gram2_rightRows.map Grid.ofRows
private theorem box11394_1_gram2_right_eq : splitChild? row11394Orientation.signs box11394_1_gram1_left 0 0 5 11 (-139654423364051) true = box11394_1_gram2_right := by decide +kernel

private def box11394_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_1_gram2_left.bind (run row11394Orientation.signs 8 0xa47242baa4b9a2b6b2a674b5a2b5b485))).map Grid.toRows)
private def box11394_1_gram3_run0 : Option (Grid 12) := box11394_1_gram3_run0Rows.map Grid.ofRows
private theorem box11394_1_gram3_run0_eq : (box11394_1_gram2_left.bind (run row11394Orientation.signs 8 0xa47242baa4b9a2b6b2a674b5a2b5b485)) = box11394_1_gram3_run0 := by decide +kernel

private theorem box11394_1_gram3_run : box11394_1_gram2_left.bind (run row11394Orientation.signs 8 0xa47242baa4b9a2b6b2a674b5a2b5b485) = box11394_1_gram3_run0 :=
  box11394_1_gram3_run0_eq

def box11394_1_gram3 : Tree 12 := .close 8 0xa47242baa4b9a2b6b2a674b5a2b5b485
private theorem box11394_1_gram3_checked : box11394_1_gram3.checkToFrom row11394Orientation.signs (fun _ => false) box11394_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box11394_1_gram3_run (by decide +kernel)

private def box11394_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_1_gram2_right.bind (run row11394Orientation.signs 1 0x82b5))).map Grid.toRows)
private def box11394_1_gram4_run0 : Option (Grid 12) := box11394_1_gram4_run0Rows.map Grid.ofRows
private theorem box11394_1_gram4_run0_eq : (box11394_1_gram2_right.bind (run row11394Orientation.signs 1 0x82b5)) = box11394_1_gram4_run0 := by decide +kernel

private theorem box11394_1_gram4_run : box11394_1_gram2_right.bind (run row11394Orientation.signs 1 0x82b5) = box11394_1_gram4_run0 :=
  box11394_1_gram4_run0_eq

private def box11394_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_1_gram4_run0 0 0 5 10 (48679204234732) false).map Grid.toRows)
private def box11394_1_gram4_left : Option (Grid 12) := box11394_1_gram4_leftRows.map Grid.ofRows
private theorem box11394_1_gram4_left_eq : splitChild? row11394Orientation.signs box11394_1_gram4_run0 0 0 5 10 (48679204234732) false = box11394_1_gram4_left := by decide +kernel

private def box11394_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_1_gram4_run0 0 0 5 10 (48679204234732) true).map Grid.toRows)
private def box11394_1_gram4_right : Option (Grid 12) := box11394_1_gram4_rightRows.map Grid.ofRows
private theorem box11394_1_gram4_right_eq : splitChild? row11394Orientation.signs box11394_1_gram4_run0 0 0 5 10 (48679204234732) true = box11394_1_gram4_right := by decide +kernel

private theorem box11394_1_gram5_run : box11394_1_gram4_left.bind (run row11394Orientation.signs 0 0x0) = box11394_1_gram4_left :=
  run_from_zero row11394Orientation.signs 0 box11394_1_gram4_left

private def box11394_1_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_1_gram4_left 0 0 5 11 (-118825475174983) false).map Grid.toRows)
private def box11394_1_gram5_left : Option (Grid 12) := box11394_1_gram5_leftRows.map Grid.ofRows
private theorem box11394_1_gram5_left_eq : splitChild? row11394Orientation.signs box11394_1_gram4_left 0 0 5 11 (-118825475174983) false = box11394_1_gram5_left := by decide +kernel

private def box11394_1_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_1_gram4_left 0 0 5 11 (-118825475174983) true).map Grid.toRows)
private def box11394_1_gram5_right : Option (Grid 12) := box11394_1_gram5_rightRows.map Grid.ofRows
private theorem box11394_1_gram5_right_eq : splitChild? row11394Orientation.signs box11394_1_gram4_left 0 0 5 11 (-118825475174983) true = box11394_1_gram5_right := by decide +kernel

private def box11394_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_1_gram5_left.bind (run row11394Orientation.signs 12 0xb2a9a2b692b6b2a6a2549254427195baa4b942a774b5b485))).map Grid.toRows)
private def box11394_1_gram6_run0 : Option (Grid 12) := box11394_1_gram6_run0Rows.map Grid.ofRows
private theorem box11394_1_gram6_run0_eq : (box11394_1_gram5_left.bind (run row11394Orientation.signs 12 0xb2a9a2b692b6b2a6a2549254427195baa4b942a774b5b485)) = box11394_1_gram6_run0 := by decide +kernel

private theorem box11394_1_gram6_run : box11394_1_gram5_left.bind (run row11394Orientation.signs 12 0xb2a9a2b692b6b2a6a2549254427195baa4b942a774b5b485) = box11394_1_gram6_run0 :=
  box11394_1_gram6_run0_eq

def box11394_1_gram6 : Tree 12 := .close 12 0xb2a9a2b692b6b2a6a2549254427195baa4b942a774b5b485
private theorem box11394_1_gram6_checked : box11394_1_gram6.checkToFrom row11394Orientation.signs (fun _ => false) box11394_1_gram5_left = true :=
  Tree.checkToFrom_close_eq box11394_1_gram6_run (by decide +kernel)

private def box11394_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_1_gram5_right.bind (run row11394Orientation.signs 1 0x74b5))).map Grid.toRows)
private def box11394_1_gram7_run0 : Option (Grid 12) := box11394_1_gram7_run0Rows.map Grid.ofRows
private theorem box11394_1_gram7_run0_eq : (box11394_1_gram5_right.bind (run row11394Orientation.signs 1 0x74b5)) = box11394_1_gram7_run0 := by decide +kernel

private theorem box11394_1_gram7_run : box11394_1_gram5_right.bind (run row11394Orientation.signs 1 0x74b5) = box11394_1_gram7_run0 :=
  box11394_1_gram7_run0_eq

private def box11394_1_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_1_gram7_run0 0 0 5 10 (31679969232186) false).map Grid.toRows)
private def box11394_1_gram7_left : Option (Grid 12) := box11394_1_gram7_leftRows.map Grid.ofRows
private theorem box11394_1_gram7_left_eq : splitChild? row11394Orientation.signs box11394_1_gram7_run0 0 0 5 10 (31679969232186) false = box11394_1_gram7_left := by decide +kernel

private def box11394_1_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_1_gram7_run0 0 0 5 10 (31679969232186) true).map Grid.toRows)
private def box11394_1_gram7_right : Option (Grid 12) := box11394_1_gram7_rightRows.map Grid.ofRows
private theorem box11394_1_gram7_right_eq : splitChild? row11394Orientation.signs box11394_1_gram7_run0 0 0 5 10 (31679969232186) true = box11394_1_gram7_right := by decide +kernel

private def box11394_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_1_gram7_left.bind (run row11394Orientation.signs 10 0x9654645295ba65ba64baa4b964b9b4a942a7a485))).map Grid.toRows)
private def box11394_1_gram8_run0 : Option (Grid 12) := box11394_1_gram8_run0Rows.map Grid.ofRows
private theorem box11394_1_gram8_run0_eq : (box11394_1_gram7_left.bind (run row11394Orientation.signs 10 0x9654645295ba65ba64baa4b964b9b4a942a7a485)) = box11394_1_gram8_run0 := by decide +kernel

private theorem box11394_1_gram8_run : box11394_1_gram7_left.bind (run row11394Orientation.signs 10 0x9654645295ba65ba64baa4b964b9b4a942a7a485) = box11394_1_gram8_run0 :=
  box11394_1_gram8_run0_eq

def box11394_1_gram8 : Tree 12 := .close 10 0x9654645295ba65ba64baa4b964b9b4a942a7a485
private theorem box11394_1_gram8_checked : box11394_1_gram8.checkToFrom row11394Orientation.signs (fun _ => false) box11394_1_gram7_left = true :=
  Tree.checkToFrom_close_eq box11394_1_gram8_run (by decide +kernel)

private def box11394_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_1_gram7_right.bind (run row11394Orientation.signs 17 0xb496b476647574657694645242a797b574b576a5b4956475a26595ba65baa7b574a5))).map Grid.toRows)
private def box11394_1_gram9_run0 : Option (Grid 12) := box11394_1_gram9_run0Rows.map Grid.ofRows
private theorem box11394_1_gram9_run0_eq : (box11394_1_gram7_right.bind (run row11394Orientation.signs 17 0xb496b476647574657694645242a797b574b576a5b4956475a26595ba65baa7b574a5)) = box11394_1_gram9_run0 := by decide +kernel

private theorem box11394_1_gram9_run : box11394_1_gram7_right.bind (run row11394Orientation.signs 17 0xb496b476647574657694645242a797b574b576a5b4956475a26595ba65baa7b574a5) = box11394_1_gram9_run0 :=
  box11394_1_gram9_run0_eq

def box11394_1_gram9 : Tree 12 := .close 17 0xb496b476647574657694645242a797b574b576a5b4956475a26595ba65baa7b574a5
private theorem box11394_1_gram9_checked : box11394_1_gram9.checkToFrom row11394Orientation.signs (fun _ => false) box11394_1_gram7_right = true :=
  Tree.checkToFrom_close_eq box11394_1_gram9_run (by decide +kernel)

def box11394_1_gram7 : Tree 12 := .split 1 0x74b5 5 10 (31679969232186) box11394_1_gram8 box11394_1_gram9
private theorem box11394_1_gram7_checked : box11394_1_gram7.checkToFrom row11394Orientation.signs (fun _ => false) box11394_1_gram5_right = true :=
  Tree.checkToFrom_split_eq box11394_1_gram7_run box11394_1_gram7_left_eq box11394_1_gram7_right_eq box11394_1_gram8_checked box11394_1_gram9_checked

def box11394_1_gram5 : Tree 12 := .split 0 0x0 5 11 (-118825475174983) box11394_1_gram6 box11394_1_gram7
private theorem box11394_1_gram5_checked : box11394_1_gram5.checkToFrom row11394Orientation.signs (fun _ => false) box11394_1_gram4_left = true :=
  Tree.checkToFrom_split_eq box11394_1_gram5_run box11394_1_gram5_left_eq box11394_1_gram5_right_eq box11394_1_gram6_checked box11394_1_gram7_checked

private def box11394_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_1_gram4_right.bind (run row11394Orientation.signs 32 0x4031402121304320321042baa4b9b4a921b8a2b6b2a6b4a5a274b154814381b2a472213043204210a4b9b4a942b851a774b5b4a574a582a5a472b172a172324140312130432042103210b4a942b821b8a2b6b2a6814381b24031213043203210a4b9b4a942b821b8a2b6b2a674b582a5b1548143403121304320a4b9b4a942b851a7a2b6b2a6a17232414031213043203210a4b9b4a942b821b8a2b6b2a682a5b1548143403121304320a4b9b4a942a751a7a2b6b2a6b172a172324140314320a4b942a7a2b6b2a674b5a2b5b4a574a5b1a5))).map Grid.toRows)
private def box11394_1_gram10_run0 : Option (Grid 12) := box11394_1_gram10_run0Rows.map Grid.ofRows
private theorem box11394_1_gram10_run0_eq : (box11394_1_gram4_right.bind (run row11394Orientation.signs 32 0x4031402121304320321042baa4b9b4a921b8a2b6b2a6b4a5a274b154814381b2a472213043204210a4b9b4a942b851a774b5b4a574a582a5a472b172a172324140312130432042103210b4a942b821b8a2b6b2a6814381b24031213043203210a4b9b4a942b821b8a2b6b2a674b582a5b1548143403121304320a4b9b4a942b851a7a2b6b2a6a17232414031213043203210a4b9b4a942b821b8a2b6b2a682a5b1548143403121304320a4b9b4a942a751a7a2b6b2a6b172a172324140314320a4b942a7a2b6b2a674b5a2b5b4a574a5b1a5)) = box11394_1_gram10_run0 := by decide +kernel

private def box11394_1_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_1_gram10_run0.bind (run row11394Orientation.signs 32 0x4031402121304320321042baa4b9b4a921b8a2b6b2a6b4a5a274b154814381b2a472213043204210a4b9b4a942b851a774b5b4a574a582a5a472b172a172324140312130432042103210b4a942b821b8a2b6b2a6814381b24031213043203210a4b9b4a942b821b8a2b6b2a674b582a5b1548143403121304320a4b9b4a942b851a7a2b6b2a6a17232414031213043203210))).map Grid.toRows)
private def box11394_1_gram10_run32 : Option (Grid 12) := box11394_1_gram10_run32Rows.map Grid.ofRows
private theorem box11394_1_gram10_run32_eq : (box11394_1_gram10_run0.bind (run row11394Orientation.signs 32 0x4031402121304320321042baa4b9b4a921b8a2b6b2a6b4a5a274b154814381b2a472213043204210a4b9b4a942b851a774b5b4a574a582a5a472b172a172324140312130432042103210b4a942b821b8a2b6b2a6814381b24031213043203210a4b9b4a942b821b8a2b6b2a674b582a5b1548143403121304320a4b9b4a942b851a7a2b6b2a6a17232414031213043203210)) = box11394_1_gram10_run32 := by decide +kernel

private def box11394_1_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_1_gram10_run32.bind (run row11394Orientation.signs 32 0x4031402121304320321042baa4b9b4a921b8a2b6b2a6b4a5a274b154814381b2a472213043204210a4b9b4a942b851a774b5b4a574a582a5a472b172a172324140312130432042103210b4a942b821b8a2b6))).map Grid.toRows)
private def box11394_1_gram10_run64 : Option (Grid 12) := box11394_1_gram10_run64Rows.map Grid.ofRows
private theorem box11394_1_gram10_run64_eq : (box11394_1_gram10_run32.bind (run row11394Orientation.signs 32 0x4031402121304320321042baa4b9b4a921b8a2b6b2a6b4a5a274b154814381b2a472213043204210a4b9b4a942b851a774b5b4a574a582a5a472b172a172324140312130432042103210b4a942b821b8a2b6)) = box11394_1_gram10_run64 := by decide +kernel

private def box11394_1_gram10_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_1_gram10_run64.bind (run row11394Orientation.signs 9 0x4031402121304320321042baa4b9b4a921b8))).map Grid.toRows)
private def box11394_1_gram10_run96 : Option (Grid 12) := box11394_1_gram10_run96Rows.map Grid.ofRows
private theorem box11394_1_gram10_run96_eq : (box11394_1_gram10_run64.bind (run row11394Orientation.signs 9 0x4031402121304320321042baa4b9b4a921b8)) = box11394_1_gram10_run96 := by decide +kernel

private theorem box11394_1_gram10_run : box11394_1_gram4_right.bind (run row11394Orientation.signs 105 0x4031402121304320321042baa4b9b4a921b8a2b6b2a6b4a5a274b154814381b2a472213043204210a4b9b4a942b851a774b5b4a574a582a5a472b172a172324140312130432042103210b4a942b821b8a2b6b2a6814381b24031213043203210a4b9b4a942b821b8a2b6b2a674b582a5b1548143403121304320a4b9b4a942b851a7a2b6b2a6a17232414031213043203210a4b9b4a942b821b8a2b6b2a682a5b1548143403121304320a4b9b4a942a751a7a2b6b2a6b172a172324140314320a4b942a7a2b6b2a674b5a2b5b4a574a5b1a5) = box11394_1_gram10_run96 :=
  run_from_eq row11394Orientation.signs 32 73 0x4031402121304320321042baa4b9b4a921b8a2b6b2a6b4a5a274b154814381b2a472213043204210a4b9b4a942b851a774b5b4a574a582a5a472b172a172324140312130432042103210b4a942b821b8a2b6b2a6814381b24031213043203210a4b9b4a942b821b8a2b6b2a674b582a5b1548143403121304320a4b9b4a942b851a7a2b6b2a6a17232414031213043203210a4b9b4a942b821b8a2b6b2a682a5b1548143403121304320a4b9b4a942a751a7a2b6b2a6b172a172324140314320a4b942a7a2b6b2a674b5a2b5b4a574a5b1a5 box11394_1_gram10_run0_eq (run_from_eq row11394Orientation.signs 32 41 0x4031402121304320321042baa4b9b4a921b8a2b6b2a6b4a5a274b154814381b2a472213043204210a4b9b4a942b851a774b5b4a574a582a5a472b172a172324140312130432042103210b4a942b821b8a2b6b2a6814381b24031213043203210a4b9b4a942b821b8a2b6b2a674b582a5b1548143403121304320a4b9b4a942b851a7a2b6b2a6a17232414031213043203210 box11394_1_gram10_run32_eq (run_from_eq row11394Orientation.signs 32 9 0x4031402121304320321042baa4b9b4a921b8a2b6b2a6b4a5a274b154814381b2a472213043204210a4b9b4a942b851a774b5b4a574a582a5a472b172a172324140312130432042103210b4a942b821b8a2b6 box11394_1_gram10_run64_eq (box11394_1_gram10_run96_eq)))

def box11394_1_gram10 : Tree 12 := .close 105 0x4031402121304320321042baa4b9b4a921b8a2b6b2a6b4a5a274b154814381b2a472213043204210a4b9b4a942b851a774b5b4a574a582a5a472b172a172324140312130432042103210b4a942b821b8a2b6b2a6814381b24031213043203210a4b9b4a942b821b8a2b6b2a674b582a5b1548143403121304320a4b9b4a942b851a7a2b6b2a6a17232414031213043203210a4b9b4a942b821b8a2b6b2a682a5b1548143403121304320a4b9b4a942a751a7a2b6b2a6b172a172324140314320a4b942a7a2b6b2a674b5a2b5b4a574a5b1a5
private theorem box11394_1_gram10_checked : box11394_1_gram10.checkToFrom row11394Orientation.signs (fun _ => false) box11394_1_gram4_right = true :=
  Tree.checkToFrom_close_eq box11394_1_gram10_run (by decide +kernel)

def box11394_1_gram4 : Tree 12 := .split 1 0x82b5 5 10 (48679204234732) box11394_1_gram5 box11394_1_gram10
private theorem box11394_1_gram4_checked : box11394_1_gram4.checkToFrom row11394Orientation.signs (fun _ => false) box11394_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box11394_1_gram4_run box11394_1_gram4_left_eq box11394_1_gram4_right_eq box11394_1_gram5_checked box11394_1_gram10_checked

def box11394_1_gram2 : Tree 12 := .split 0 0x0 5 11 (-139654423364051) box11394_1_gram3 box11394_1_gram4
private theorem box11394_1_gram2_checked : box11394_1_gram2.checkToFrom row11394Orientation.signs (fun _ => false) box11394_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box11394_1_gram2_run box11394_1_gram2_left_eq box11394_1_gram2_right_eq box11394_1_gram3_checked box11394_1_gram4_checked

private def box11394_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_1_gram1_right.bind (run row11394Orientation.signs 8 0xa254a5b2a4b942b8a2b6b2a6a2b5b4a5))).map Grid.toRows)
private def box11394_1_gram11_run0 : Option (Grid 12) := box11394_1_gram11_run0Rows.map Grid.ofRows
private theorem box11394_1_gram11_run0_eq : (box11394_1_gram1_right.bind (run row11394Orientation.signs 8 0xa254a5b2a4b942b8a2b6b2a6a2b5b4a5)) = box11394_1_gram11_run0 := by decide +kernel

private theorem box11394_1_gram11_run : box11394_1_gram1_right.bind (run row11394Orientation.signs 8 0xa254a5b2a4b942b8a2b6b2a6a2b5b4a5) = box11394_1_gram11_run0 :=
  box11394_1_gram11_run0_eq

def box11394_1_gram11 : Tree 12 := .close 8 0xa254a5b2a4b942b8a2b6b2a6a2b5b4a5
private theorem box11394_1_gram11_checked : box11394_1_gram11.checkToFrom row11394Orientation.signs (fun _ => false) box11394_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box11394_1_gram11_run (by decide +kernel)

def box11394_1_gram1 : Tree 12 := .split 0 0x0 5 10 (82677674239825) box11394_1_gram2 box11394_1_gram11
private theorem box11394_1_gram1_checked : box11394_1_gram1.checkToFrom row11394Orientation.signs (fun _ => false) box11394_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box11394_1_gram1_run box11394_1_gram1_left_eq box11394_1_gram1_right_eq box11394_1_gram2_checked box11394_1_gram11_checked

private theorem box11394_1_gram12_run : box11394_1_gram0_right.bind (run row11394Orientation.signs 0 0x0) = box11394_1_gram0_right :=
  run_from_zero row11394Orientation.signs 0 box11394_1_gram0_right

private def box11394_1_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_1_gram0_right 0 0 5 10 (97902055701873) false).map Grid.toRows)
private def box11394_1_gram12_left : Option (Grid 12) := box11394_1_gram12_leftRows.map Grid.ofRows
private theorem box11394_1_gram12_left_eq : splitChild? row11394Orientation.signs box11394_1_gram0_right 0 0 5 10 (97902055701873) false = box11394_1_gram12_left := by decide +kernel

private def box11394_1_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_1_gram0_right 0 0 5 10 (97902055701873) true).map Grid.toRows)
private def box11394_1_gram12_right : Option (Grid 12) := box11394_1_gram12_rightRows.map Grid.ofRows
private theorem box11394_1_gram12_right_eq : splitChild? row11394Orientation.signs box11394_1_gram0_right 0 0 5 10 (97902055701873) true = box11394_1_gram12_right := by decide +kernel

private theorem box11394_1_gram13_run : box11394_1_gram12_left.bind (run row11394Orientation.signs 0 0x0) = box11394_1_gram12_left :=
  run_from_zero row11394Orientation.signs 0 box11394_1_gram12_left

private def box11394_1_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_1_gram12_left 0 0 5 11 (-56338630607777) false).map Grid.toRows)
private def box11394_1_gram13_left : Option (Grid 12) := box11394_1_gram13_leftRows.map Grid.ofRows
private theorem box11394_1_gram13_left_eq : splitChild? row11394Orientation.signs box11394_1_gram12_left 0 0 5 11 (-56338630607777) false = box11394_1_gram13_left := by decide +kernel

private def box11394_1_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_1_gram12_left 0 0 5 11 (-56338630607777) true).map Grid.toRows)
private def box11394_1_gram13_right : Option (Grid 12) := box11394_1_gram13_rightRows.map Grid.ofRows
private theorem box11394_1_gram13_right_eq : splitChild? row11394Orientation.signs box11394_1_gram12_left 0 0 5 11 (-56338630607777) true = box11394_1_gram13_right := by decide +kernel

private theorem box11394_1_gram14_run : box11394_1_gram13_left.bind (run row11394Orientation.signs 0 0x0) = box11394_1_gram13_left :=
  run_from_zero row11394Orientation.signs 0 box11394_1_gram13_left

private def box11394_1_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_1_gram13_left 0 0 5 10 (56291394965756) false).map Grid.toRows)
private def box11394_1_gram14_left : Option (Grid 12) := box11394_1_gram14_leftRows.map Grid.ofRows
private theorem box11394_1_gram14_left_eq : splitChild? row11394Orientation.signs box11394_1_gram13_left 0 0 5 10 (56291394965756) false = box11394_1_gram14_left := by decide +kernel

private def box11394_1_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_1_gram13_left 0 0 5 10 (56291394965756) true).map Grid.toRows)
private def box11394_1_gram14_right : Option (Grid 12) := box11394_1_gram14_rightRows.map Grid.ofRows
private theorem box11394_1_gram14_right_eq : splitChild? row11394Orientation.signs box11394_1_gram13_left 0 0 5 10 (56291394965756) true = box11394_1_gram14_right := by decide +kernel

private theorem box11394_1_gram15_run : box11394_1_gram14_left.bind (run row11394Orientation.signs 0 0x0) = box11394_1_gram14_left :=
  run_from_zero row11394Orientation.signs 0 box11394_1_gram14_left

private def box11394_1_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_1_gram14_left 0 0 5 11 (-77167578796846) false).map Grid.toRows)
private def box11394_1_gram15_left : Option (Grid 12) := box11394_1_gram15_leftRows.map Grid.ofRows
private theorem box11394_1_gram15_left_eq : splitChild? row11394Orientation.signs box11394_1_gram14_left 0 0 5 11 (-77167578796846) false = box11394_1_gram15_left := by decide +kernel

private def box11394_1_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_1_gram14_left 0 0 5 11 (-77167578796846) true).map Grid.toRows)
private def box11394_1_gram15_right : Option (Grid 12) := box11394_1_gram15_rightRows.map Grid.ofRows
private theorem box11394_1_gram15_right_eq : splitChild? row11394Orientation.signs box11394_1_gram14_left 0 0 5 11 (-77167578796846) true = box11394_1_gram15_right := by decide +kernel

private def box11394_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_1_gram15_left.bind (run row11394Orientation.signs 1 0x74b5))).map Grid.toRows)
private def box11394_1_gram16_run0 : Option (Grid 12) := box11394_1_gram16_run0Rows.map Grid.ofRows
private theorem box11394_1_gram16_run0_eq : (box11394_1_gram15_left.bind (run row11394Orientation.signs 1 0x74b5)) = box11394_1_gram16_run0 := by decide +kernel

private theorem box11394_1_gram16_run : box11394_1_gram15_left.bind (run row11394Orientation.signs 1 0x74b5) = box11394_1_gram16_run0 :=
  box11394_1_gram16_run0_eq

private def box11394_1_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_1_gram16_run0 0 0 5 10 (35486064597698) false).map Grid.toRows)
private def box11394_1_gram16_left : Option (Grid 12) := box11394_1_gram16_leftRows.map Grid.ofRows
private theorem box11394_1_gram16_left_eq : splitChild? row11394Orientation.signs box11394_1_gram16_run0 0 0 5 10 (35486064597698) false = box11394_1_gram16_left := by decide +kernel

private def box11394_1_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_1_gram16_run0 0 0 5 10 (35486064597698) true).map Grid.toRows)
private def box11394_1_gram16_right : Option (Grid 12) := box11394_1_gram16_rightRows.map Grid.ofRows
private theorem box11394_1_gram16_right_eq : splitChild? row11394Orientation.signs box11394_1_gram16_run0 0 0 5 10 (35486064597698) true = box11394_1_gram16_right := by decide +kernel

private def box11394_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_1_gram16_left.bind (run row11394Orientation.signs 13 0x958498649564645295ba65ba64baa4b964b9b4a942a786a5a485))).map Grid.toRows)
private def box11394_1_gram17_run0 : Option (Grid 12) := box11394_1_gram17_run0Rows.map Grid.ofRows
private theorem box11394_1_gram17_run0_eq : (box11394_1_gram16_left.bind (run row11394Orientation.signs 13 0x958498649564645295ba65ba64baa4b964b9b4a942a786a5a485)) = box11394_1_gram17_run0 := by decide +kernel

private theorem box11394_1_gram17_run : box11394_1_gram16_left.bind (run row11394Orientation.signs 13 0x958498649564645295ba65ba64baa4b964b9b4a942a786a5a485) = box11394_1_gram17_run0 :=
  box11394_1_gram17_run0_eq

def box11394_1_gram17 : Tree 12 := .close 13 0x958498649564645295ba65ba64baa4b964b9b4a942a786a5a485
private theorem box11394_1_gram17_checked : box11394_1_gram17.checkToFrom row11394Orientation.signs (fun _ => false) box11394_1_gram16_left = true :=
  Tree.checkToFrom_close_eq box11394_1_gram17_run (by decide +kernel)

private def box11394_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_1_gram16_right.bind (run row11394Orientation.signs 20 0x749664757465769497647692645292ba42a797b574b564b576a592a5b495a265925495ba65ba42a7))).map Grid.toRows)
private def box11394_1_gram18_run0 : Option (Grid 12) := box11394_1_gram18_run0Rows.map Grid.ofRows
private theorem box11394_1_gram18_run0_eq : (box11394_1_gram16_right.bind (run row11394Orientation.signs 20 0x749664757465769497647692645292ba42a797b574b564b576a592a5b495a265925495ba65ba42a7)) = box11394_1_gram18_run0 := by decide +kernel

private theorem box11394_1_gram18_run : box11394_1_gram16_right.bind (run row11394Orientation.signs 20 0x749664757465769497647692645292ba42a797b574b564b576a592a5b495a265925495ba65ba42a7) = box11394_1_gram18_run0 :=
  box11394_1_gram18_run0_eq

def box11394_1_gram18 : Tree 12 := .close 20 0x749664757465769497647692645292ba42a797b574b564b576a592a5b495a265925495ba65ba42a7
private theorem box11394_1_gram18_checked : box11394_1_gram18.checkToFrom row11394Orientation.signs (fun _ => false) box11394_1_gram16_right = true :=
  Tree.checkToFrom_close_eq box11394_1_gram18_run (by decide +kernel)

def box11394_1_gram16 : Tree 12 := .split 1 0x74b5 5 10 (35486064597698) box11394_1_gram17 box11394_1_gram18
private theorem box11394_1_gram16_checked : box11394_1_gram16.checkToFrom row11394Orientation.signs (fun _ => false) box11394_1_gram15_left = true :=
  Tree.checkToFrom_split_eq box11394_1_gram16_run box11394_1_gram16_left_eq box11394_1_gram16_right_eq box11394_1_gram17_checked box11394_1_gram18_checked

private def box11394_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_1_gram15_right.bind (run row11394Orientation.signs 12 0xa27674b576b9a4b9b49898a698b597b586a576a595ba65ba))).map Grid.toRows)
private def box11394_1_gram19_run0 : Option (Grid 12) := box11394_1_gram19_run0Rows.map Grid.ofRows
private theorem box11394_1_gram19_run0_eq : (box11394_1_gram15_right.bind (run row11394Orientation.signs 12 0xa27674b576b9a4b9b49898a698b597b586a576a595ba65ba)) = box11394_1_gram19_run0 := by decide +kernel

private theorem box11394_1_gram19_run : box11394_1_gram15_right.bind (run row11394Orientation.signs 12 0xa27674b576b9a4b9b49898a698b597b586a576a595ba65ba) = box11394_1_gram19_run0 :=
  box11394_1_gram19_run0_eq

private def box11394_1_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_1_gram19_run0 0 0 5 10 (35486064597698) false).map Grid.toRows)
private def box11394_1_gram19_left : Option (Grid 12) := box11394_1_gram19_leftRows.map Grid.ofRows
private theorem box11394_1_gram19_left_eq : splitChild? row11394Orientation.signs box11394_1_gram19_run0 0 0 5 10 (35486064597698) false = box11394_1_gram19_left := by decide +kernel

private def box11394_1_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_1_gram19_run0 0 0 5 10 (35486064597698) true).map Grid.toRows)
private def box11394_1_gram19_right : Option (Grid 12) := box11394_1_gram19_rightRows.map Grid.ofRows
private theorem box11394_1_gram19_right_eq : splitChild? row11394Orientation.signs box11394_1_gram19_run0 0 0 5 10 (35486064597698) true = box11394_1_gram19_right := by decide +kernel

private def box11394_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_1_gram19_left.bind (run row11394Orientation.signs 10 0x9864645265ba64baa4b964b9b49842a798a686a5))).map Grid.toRows)
private def box11394_1_gram20_run0 : Option (Grid 12) := box11394_1_gram20_run0Rows.map Grid.ofRows
private theorem box11394_1_gram20_run0_eq : (box11394_1_gram19_left.bind (run row11394Orientation.signs 10 0x9864645265ba64baa4b964b9b49842a798a686a5)) = box11394_1_gram20_run0 := by decide +kernel

private theorem box11394_1_gram20_run : box11394_1_gram19_left.bind (run row11394Orientation.signs 10 0x9864645265ba64baa4b964b9b49842a798a686a5) = box11394_1_gram20_run0 :=
  box11394_1_gram20_run0_eq

def box11394_1_gram20 : Tree 12 := .close 10 0x9864645265ba64baa4b964b9b49842a798a686a5
private theorem box11394_1_gram20_checked : box11394_1_gram20.checkToFrom row11394Orientation.signs (fun _ => false) box11394_1_gram19_left = true :=
  Tree.checkToFrom_close_eq box11394_1_gram20_run (by decide +kernel)

private def box11394_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_1_gram19_right.bind (run row11394Orientation.signs 32 0x93849864936493a28692a3729372637297626452a2718271324121304320321064ba92ba87b9a4b9b49842a721a798a6b2a6a2969286a4b574b564b598a586a576a592a582a572a5b495a265925495ba65baa4b9b49842a798a6a7b587a586a5))).map Grid.toRows)
private def box11394_1_gram21_run0 : Option (Grid 12) := box11394_1_gram21_run0Rows.map Grid.ofRows
private theorem box11394_1_gram21_run0_eq : (box11394_1_gram19_right.bind (run row11394Orientation.signs 32 0x93849864936493a28692a3729372637297626452a2718271324121304320321064ba92ba87b9a4b9b49842a721a798a6b2a6a2969286a4b574b564b598a586a576a592a582a572a5b495a265925495ba65baa4b9b49842a798a6a7b587a586a5)) = box11394_1_gram21_run0 := by decide +kernel

private def box11394_1_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_1_gram21_run0.bind (run row11394Orientation.signs 16 0x93849864936493a28692a3729372637297626452a27182713241213043203210))).map Grid.toRows)
private def box11394_1_gram21_run32 : Option (Grid 12) := box11394_1_gram21_run32Rows.map Grid.ofRows
private theorem box11394_1_gram21_run32_eq : (box11394_1_gram21_run0.bind (run row11394Orientation.signs 16 0x93849864936493a28692a3729372637297626452a27182713241213043203210)) = box11394_1_gram21_run32 := by decide +kernel

private theorem box11394_1_gram21_run : box11394_1_gram19_right.bind (run row11394Orientation.signs 48 0x93849864936493a28692a3729372637297626452a2718271324121304320321064ba92ba87b9a4b9b49842a721a798a6b2a6a2969286a4b574b564b598a586a576a592a582a572a5b495a265925495ba65baa4b9b49842a798a6a7b587a586a5) = box11394_1_gram21_run32 :=
  run_from_eq row11394Orientation.signs 32 16 0x93849864936493a28692a3729372637297626452a2718271324121304320321064ba92ba87b9a4b9b49842a721a798a6b2a6a2969286a4b574b564b598a586a576a592a582a572a5b495a265925495ba65baa4b9b49842a798a6a7b587a586a5 box11394_1_gram21_run0_eq (box11394_1_gram21_run32_eq)

def box11394_1_gram21 : Tree 12 := .close 48 0x93849864936493a28692a3729372637297626452a2718271324121304320321064ba92ba87b9a4b9b49842a721a798a6b2a6a2969286a4b574b564b598a586a576a592a582a572a5b495a265925495ba65baa4b9b49842a798a6a7b587a586a5
private theorem box11394_1_gram21_checked : box11394_1_gram21.checkToFrom row11394Orientation.signs (fun _ => false) box11394_1_gram19_right = true :=
  Tree.checkToFrom_close_eq box11394_1_gram21_run (by decide +kernel)

def box11394_1_gram19 : Tree 12 := .split 12 0xa27674b576b9a4b9b49898a698b597b586a576a595ba65ba 5 10 (35486064597698) box11394_1_gram20 box11394_1_gram21
private theorem box11394_1_gram19_checked : box11394_1_gram19.checkToFrom row11394Orientation.signs (fun _ => false) box11394_1_gram15_right = true :=
  Tree.checkToFrom_split_eq box11394_1_gram19_run box11394_1_gram19_left_eq box11394_1_gram19_right_eq box11394_1_gram20_checked box11394_1_gram21_checked

def box11394_1_gram15 : Tree 12 := .split 0 0x0 5 11 (-77167578796846) box11394_1_gram16 box11394_1_gram19
private theorem box11394_1_gram15_checked : box11394_1_gram15.checkToFrom row11394Orientation.signs (fun _ => false) box11394_1_gram14_left = true :=
  Tree.checkToFrom_split_eq box11394_1_gram15_run box11394_1_gram15_left_eq box11394_1_gram15_right_eq box11394_1_gram16_checked box11394_1_gram19_checked

private theorem box11394_1_gram22_run : box11394_1_gram14_right.bind (run row11394Orientation.signs 0 0x0) = box11394_1_gram14_right :=
  run_from_zero row11394Orientation.signs 0 box11394_1_gram14_right

private def box11394_1_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_1_gram14_right 0 0 5 11 (-77167578796846) false).map Grid.toRows)
private def box11394_1_gram22_left : Option (Grid 12) := box11394_1_gram22_leftRows.map Grid.ofRows
private theorem box11394_1_gram22_left_eq : splitChild? row11394Orientation.signs box11394_1_gram14_right 0 0 5 11 (-77167578796846) false = box11394_1_gram22_left := by decide +kernel

private def box11394_1_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_1_gram14_right 0 0 5 11 (-77167578796846) true).map Grid.toRows)
private def box11394_1_gram22_right : Option (Grid 12) := box11394_1_gram22_rightRows.map Grid.ofRows
private theorem box11394_1_gram22_right_eq : splitChild? row11394Orientation.signs box11394_1_gram14_right 0 0 5 11 (-77167578796846) true = box11394_1_gram22_right := by decide +kernel

private def box11394_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_1_gram22_left.bind (run row11394Orientation.signs 6 0x42a751a774b5b4a9a47574b5))).map Grid.toRows)
private def box11394_1_gram23_run0 : Option (Grid 12) := box11394_1_gram23_run0Rows.map Grid.ofRows
private theorem box11394_1_gram23_run0_eq : (box11394_1_gram22_left.bind (run row11394Orientation.signs 6 0x42a751a774b5b4a9a47574b5)) = box11394_1_gram23_run0 := by decide +kernel

private theorem box11394_1_gram23_run : box11394_1_gram22_left.bind (run row11394Orientation.signs 6 0x42a751a774b5b4a9a47574b5) = box11394_1_gram23_run0 :=
  box11394_1_gram23_run0_eq

private def box11394_1_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_1_gram23_run0 0 0 5 10 (77096725333814) false).map Grid.toRows)
private def box11394_1_gram23_left : Option (Grid 12) := box11394_1_gram23_leftRows.map Grid.ofRows
private theorem box11394_1_gram23_left_eq : splitChild? row11394Orientation.signs box11394_1_gram23_run0 0 0 5 10 (77096725333814) false = box11394_1_gram23_left := by decide +kernel

private def box11394_1_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_1_gram23_run0 0 0 5 10 (77096725333814) true).map Grid.toRows)
private def box11394_1_gram23_right : Option (Grid 12) := box11394_1_gram23_rightRows.map Grid.ofRows
private theorem box11394_1_gram23_right_eq : splitChild? row11394Orientation.signs box11394_1_gram23_run0 0 0 5 10 (77096725333814) true = box11394_1_gram23_right := by decide +kernel

private def box11394_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_1_gram23_left.bind (run row11394Orientation.signs 21 0x6592956292a7a29797b692b6b27676949254645242a7a2b697b576a5b285647595ba65baa7b574a582a5))).map Grid.toRows)
private def box11394_1_gram24_run0 : Option (Grid 12) := box11394_1_gram24_run0Rows.map Grid.ofRows
private theorem box11394_1_gram24_run0_eq : (box11394_1_gram23_left.bind (run row11394Orientation.signs 21 0x6592956292a7a29797b692b6b27676949254645242a7a2b697b576a5b285647595ba65baa7b574a582a5)) = box11394_1_gram24_run0 := by decide +kernel

private theorem box11394_1_gram24_run : box11394_1_gram23_left.bind (run row11394Orientation.signs 21 0x6592956292a7a29797b692b6b27676949254645242a7a2b697b576a5b285647595ba65baa7b574a582a5) = box11394_1_gram24_run0 :=
  box11394_1_gram24_run0_eq

def box11394_1_gram24 : Tree 12 := .close 21 0x6592956292a7a29797b692b6b27676949254645242a7a2b697b576a5b285647595ba65baa7b574a582a5
private theorem box11394_1_gram24_checked : box11394_1_gram24.checkToFrom row11394Orientation.signs (fun _ => false) box11394_1_gram23_left = true :=
  Tree.checkToFrom_close_eq box11394_1_gram24_run (by decide +kernel)

private def box11394_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_1_gram23_right.bind (run row11394Orientation.signs 32 0x10959165906551b465949564b15490546054b482b182b1726172645261525042827140318721402121304320321095ba65ba64baa4b9b4a964a921b842a751a7a2b6b2a6a7b5a2b5b8a587a5b4a574a582a5b1a5a475b15440314320))).map Grid.toRows)
private def box11394_1_gram25_run0 : Option (Grid 12) := box11394_1_gram25_run0Rows.map Grid.ofRows
private theorem box11394_1_gram25_run0_eq : (box11394_1_gram23_right.bind (run row11394Orientation.signs 32 0x10959165906551b465949564b15490546054b482b182b1726172645261525042827140318721402121304320321095ba65ba64baa4b9b4a964a921b842a751a7a2b6b2a6a7b5a2b5b8a587a5b4a574a582a5b1a5a475b15440314320)) = box11394_1_gram25_run0 := by decide +kernel

private def box11394_1_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_1_gram25_run0.bind (run row11394Orientation.signs 14 0x10959165906551b465949564b15490546054b482b182b17261726452))).map Grid.toRows)
private def box11394_1_gram25_run32 : Option (Grid 12) := box11394_1_gram25_run32Rows.map Grid.ofRows
private theorem box11394_1_gram25_run32_eq : (box11394_1_gram25_run0.bind (run row11394Orientation.signs 14 0x10959165906551b465949564b15490546054b482b182b17261726452)) = box11394_1_gram25_run32 := by decide +kernel

private theorem box11394_1_gram25_run : box11394_1_gram23_right.bind (run row11394Orientation.signs 46 0x10959165906551b465949564b15490546054b482b182b1726172645261525042827140318721402121304320321095ba65ba64baa4b9b4a964a921b842a751a7a2b6b2a6a7b5a2b5b8a587a5b4a574a582a5b1a5a475b15440314320) = box11394_1_gram25_run32 :=
  run_from_eq row11394Orientation.signs 32 14 0x10959165906551b465949564b15490546054b482b182b1726172645261525042827140318721402121304320321095ba65ba64baa4b9b4a964a921b842a751a7a2b6b2a6a7b5a2b5b8a587a5b4a574a582a5b1a5a475b15440314320 box11394_1_gram25_run0_eq (box11394_1_gram25_run32_eq)

def box11394_1_gram25 : Tree 12 := .close 46 0x10959165906551b465949564b15490546054b482b182b1726172645261525042827140318721402121304320321095ba65ba64baa4b9b4a964a921b842a751a7a2b6b2a6a7b5a2b5b8a587a5b4a574a582a5b1a5a475b15440314320
private theorem box11394_1_gram25_checked : box11394_1_gram25.checkToFrom row11394Orientation.signs (fun _ => false) box11394_1_gram23_right = true :=
  Tree.checkToFrom_close_eq box11394_1_gram25_run (by decide +kernel)

def box11394_1_gram23 : Tree 12 := .split 6 0x42a751a774b5b4a9a47574b5 5 10 (77096725333814) box11394_1_gram24 box11394_1_gram25
private theorem box11394_1_gram23_checked : box11394_1_gram23.checkToFrom row11394Orientation.signs (fun _ => false) box11394_1_gram22_left = true :=
  Tree.checkToFrom_split_eq box11394_1_gram23_run box11394_1_gram23_left_eq box11394_1_gram23_right_eq box11394_1_gram24_checked box11394_1_gram25_checked

private def box11394_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_1_gram22_right.bind (run row11394Orientation.signs 2 0x74b582b5))).map Grid.toRows)
private def box11394_1_gram26_run0 : Option (Grid 12) := box11394_1_gram26_run0Rows.map Grid.ofRows
private theorem box11394_1_gram26_run0_eq : (box11394_1_gram22_right.bind (run row11394Orientation.signs 2 0x74b582b5)) = box11394_1_gram26_run0 := by decide +kernel

private theorem box11394_1_gram26_run : box11394_1_gram22_right.bind (run row11394Orientation.signs 2 0x74b582b5) = box11394_1_gram26_run0 :=
  box11394_1_gram26_run0_eq

private def box11394_1_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_1_gram26_run0 0 0 5 10 (77096725333814) false).map Grid.toRows)
private def box11394_1_gram26_left : Option (Grid 12) := box11394_1_gram26_leftRows.map Grid.ofRows
private theorem box11394_1_gram26_left_eq : splitChild? row11394Orientation.signs box11394_1_gram26_run0 0 0 5 10 (77096725333814) false = box11394_1_gram26_left := by decide +kernel

private def box11394_1_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_1_gram26_run0 0 0 5 10 (77096725333814) true).map Grid.toRows)
private def box11394_1_gram26_right : Option (Grid 12) := box11394_1_gram26_rightRows.map Grid.ofRows
private theorem box11394_1_gram26_right_eq : splitChild? row11394Orientation.signs box11394_1_gram26_run0 0 0 5 10 (77096725333814) true = box11394_1_gram26_right := by decide +kernel

private def box11394_1_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_1_gram26_left.bind (run row11394Orientation.signs 23 0x74966475769497647692645292ba76b942b8b27697b574b564b592a582a5b495a2659254765295ba65ba42a7a7b5))).map Grid.toRows)
private def box11394_1_gram27_run0 : Option (Grid 12) := box11394_1_gram27_run0Rows.map Grid.ofRows
private theorem box11394_1_gram27_run0_eq : (box11394_1_gram26_left.bind (run row11394Orientation.signs 23 0x74966475769497647692645292ba76b942b8b27697b574b564b592a582a5b495a2659254765295ba65ba42a7a7b5)) = box11394_1_gram27_run0 := by decide +kernel

private theorem box11394_1_gram27_run : box11394_1_gram26_left.bind (run row11394Orientation.signs 23 0x74966475769497647692645292ba76b942b8b27697b574b564b592a582a5b495a2659254765295ba65ba42a7a7b5) = box11394_1_gram27_run0 :=
  box11394_1_gram27_run0_eq

def box11394_1_gram27 : Tree 12 := .close 23 0x74966475769497647692645292ba76b942b8b27697b574b564b592a582a5b495a2659254765295ba65ba42a7a7b5
private theorem box11394_1_gram27_checked : box11394_1_gram27.checkToFrom row11394Orientation.signs (fun _ => false) box11394_1_gram26_left = true :=
  Tree.checkToFrom_close_eq box11394_1_gram27_run (by decide +kernel)

private def box11394_1_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_1_gram26_right.bind (run row11394Orientation.signs 18 0x965292baa2b692b6b2a6b296a296925442b8b28686a5928595ba65bab4a9b8a582a5a475))).map Grid.toRows)
private def box11394_1_gram28_run0 : Option (Grid 12) := box11394_1_gram28_run0Rows.map Grid.ofRows
private theorem box11394_1_gram28_run0_eq : (box11394_1_gram26_right.bind (run row11394Orientation.signs 18 0x965292baa2b692b6b2a6b296a296925442b8b28686a5928595ba65bab4a9b8a582a5a475)) = box11394_1_gram28_run0 := by decide +kernel

private theorem box11394_1_gram28_run : box11394_1_gram26_right.bind (run row11394Orientation.signs 18 0x965292baa2b692b6b2a6b296a296925442b8b28686a5928595ba65bab4a9b8a582a5a475) = box11394_1_gram28_run0 :=
  box11394_1_gram28_run0_eq

def box11394_1_gram28 : Tree 12 := .close 18 0x965292baa2b692b6b2a6b296a296925442b8b28686a5928595ba65bab4a9b8a582a5a475
private theorem box11394_1_gram28_checked : box11394_1_gram28.checkToFrom row11394Orientation.signs (fun _ => false) box11394_1_gram26_right = true :=
  Tree.checkToFrom_close_eq box11394_1_gram28_run (by decide +kernel)

def box11394_1_gram26 : Tree 12 := .split 2 0x74b582b5 5 10 (77096725333814) box11394_1_gram27 box11394_1_gram28
private theorem box11394_1_gram26_checked : box11394_1_gram26.checkToFrom row11394Orientation.signs (fun _ => false) box11394_1_gram22_right = true :=
  Tree.checkToFrom_split_eq box11394_1_gram26_run box11394_1_gram26_left_eq box11394_1_gram26_right_eq box11394_1_gram27_checked box11394_1_gram28_checked

def box11394_1_gram22 : Tree 12 := .split 0 0x0 5 11 (-77167578796846) box11394_1_gram23 box11394_1_gram26
private theorem box11394_1_gram22_checked : box11394_1_gram22.checkToFrom row11394Orientation.signs (fun _ => false) box11394_1_gram14_right = true :=
  Tree.checkToFrom_split_eq box11394_1_gram22_run box11394_1_gram22_left_eq box11394_1_gram22_right_eq box11394_1_gram23_checked box11394_1_gram26_checked

def box11394_1_gram14 : Tree 12 := .split 0 0x0 5 10 (56291394965756) box11394_1_gram15 box11394_1_gram22
private theorem box11394_1_gram14_checked : box11394_1_gram14.checkToFrom row11394Orientation.signs (fun _ => false) box11394_1_gram13_left = true :=
  Tree.checkToFrom_split_eq box11394_1_gram14_run box11394_1_gram14_left_eq box11394_1_gram14_right_eq box11394_1_gram15_checked box11394_1_gram22_checked

private theorem box11394_1_gram29_run : box11394_1_gram13_right.bind (run row11394Orientation.signs 0 0x0) = box11394_1_gram13_right :=
  run_from_zero row11394Orientation.signs 0 box11394_1_gram13_right

private def box11394_1_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_1_gram13_right 0 0 5 10 (56291394965756) false).map Grid.toRows)
private def box11394_1_gram29_left : Option (Grid 12) := box11394_1_gram29_leftRows.map Grid.ofRows
private theorem box11394_1_gram29_left_eq : splitChild? row11394Orientation.signs box11394_1_gram13_right 0 0 5 10 (56291394965756) false = box11394_1_gram29_left := by decide +kernel

private def box11394_1_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_1_gram13_right 0 0 5 10 (56291394965756) true).map Grid.toRows)
private def box11394_1_gram29_right : Option (Grid 12) := box11394_1_gram29_rightRows.map Grid.ofRows
private theorem box11394_1_gram29_right_eq : splitChild? row11394Orientation.signs box11394_1_gram13_right 0 0 5 10 (56291394965756) true = box11394_1_gram29_right := by decide +kernel

private def box11394_1_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_1_gram29_left.bind (run row11394Orientation.signs 32 0x8296829582658694659495849864925465a2645292ba42baa4b9b4a96498b2a6a276a4b5b2a595b465a264ba76b9a4b964b9b49892b798a6b276a27698b597b586a576a595ba65ba))).map Grid.toRows)
private def box11394_1_gram30_run0 : Option (Grid 12) := box11394_1_gram30_run0Rows.map Grid.ofRows
private theorem box11394_1_gram30_run0_eq : (box11394_1_gram29_left.bind (run row11394Orientation.signs 32 0x8296829582658694659495849864925465a2645292ba42baa4b9b4a96498b2a6a276a4b5b2a595b465a264ba76b9a4b964b9b49892b798a6b276a27698b597b586a576a595ba65ba)) = box11394_1_gram30_run0 := by decide +kernel

private def box11394_1_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_1_gram30_run0.bind (run row11394Orientation.signs 4 0x8296829582658694))).map Grid.toRows)
private def box11394_1_gram30_run32 : Option (Grid 12) := box11394_1_gram30_run32Rows.map Grid.ofRows
private theorem box11394_1_gram30_run32_eq : (box11394_1_gram30_run0.bind (run row11394Orientation.signs 4 0x8296829582658694)) = box11394_1_gram30_run32 := by decide +kernel

private theorem box11394_1_gram30_run : box11394_1_gram29_left.bind (run row11394Orientation.signs 36 0x8296829582658694659495849864925465a2645292ba42baa4b9b4a96498b2a6a276a4b5b2a595b465a264ba76b9a4b964b9b49892b798a6b276a27698b597b586a576a595ba65ba) = box11394_1_gram30_run32 :=
  run_from_eq row11394Orientation.signs 32 4 0x8296829582658694659495849864925465a2645292ba42baa4b9b4a96498b2a6a276a4b5b2a595b465a264ba76b9a4b964b9b49892b798a6b276a27698b597b586a576a595ba65ba box11394_1_gram30_run0_eq (box11394_1_gram30_run32_eq)

def box11394_1_gram30 : Tree 12 := .close 36 0x8296829582658694659495849864925465a2645292ba42baa4b9b4a96498b2a6a276a4b5b2a595b465a264ba76b9a4b964b9b49892b798a6b276a27698b597b586a576a595ba65ba
private theorem box11394_1_gram30_checked : box11394_1_gram30.checkToFrom row11394Orientation.signs (fun _ => false) box11394_1_gram29_left = true :=
  Tree.checkToFrom_close_eq box11394_1_gram30_run (by decide +kernel)

private def box11394_1_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_1_gram29_right.bind (run row11394Orientation.signs 3 0xb276765265ba))).map Grid.toRows)
private def box11394_1_gram31_run0 : Option (Grid 12) := box11394_1_gram31_run0Rows.map Grid.ofRows
private theorem box11394_1_gram31_run0_eq : (box11394_1_gram29_right.bind (run row11394Orientation.signs 3 0xb276765265ba)) = box11394_1_gram31_run0 := by decide +kernel

private theorem box11394_1_gram31_run : box11394_1_gram29_right.bind (run row11394Orientation.signs 3 0xb276765265ba) = box11394_1_gram31_run0 :=
  box11394_1_gram31_run0_eq

private def box11394_1_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_1_gram31_run0 0 0 5 11 (-35509682418709) false).map Grid.toRows)
private def box11394_1_gram31_left : Option (Grid 12) := box11394_1_gram31_leftRows.map Grid.ofRows
private theorem box11394_1_gram31_left_eq : splitChild? row11394Orientation.signs box11394_1_gram31_run0 0 0 5 11 (-35509682418709) false = box11394_1_gram31_left := by decide +kernel

private def box11394_1_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_1_gram31_run0 0 0 5 11 (-35509682418709) true).map Grid.toRows)
private def box11394_1_gram31_right : Option (Grid 12) := box11394_1_gram31_rightRows.map Grid.ofRows
private theorem box11394_1_gram31_right_eq : splitChild? row11394Orientation.signs box11394_1_gram31_run0 0 0 5 11 (-35509682418709) true = box11394_1_gram31_right := by decide +kernel

private def box11394_1_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_1_gram31_left.bind (run row11394Orientation.signs 9 0x8271a2b6b276873276b997b5827195ba87b5))).map Grid.toRows)
private def box11394_1_gram32_run0 : Option (Grid 12) := box11394_1_gram32_run0Rows.map Grid.ofRows
private theorem box11394_1_gram32_run0_eq : (box11394_1_gram31_left.bind (run row11394Orientation.signs 9 0x8271a2b6b276873276b997b5827195ba87b5)) = box11394_1_gram32_run0 := by decide +kernel

private theorem box11394_1_gram32_run : box11394_1_gram31_left.bind (run row11394Orientation.signs 9 0x8271a2b6b276873276b997b5827195ba87b5) = box11394_1_gram32_run0 :=
  box11394_1_gram32_run0_eq

private def box11394_1_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_1_gram32_run0 0 0 5 10 (77096725333814) false).map Grid.toRows)
private def box11394_1_gram32_left : Option (Grid 12) := box11394_1_gram32_leftRows.map Grid.ofRows
private theorem box11394_1_gram32_left_eq : splitChild? row11394Orientation.signs box11394_1_gram32_run0 0 0 5 10 (77096725333814) false = box11394_1_gram32_left := by decide +kernel

private def box11394_1_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_1_gram32_run0 0 0 5 10 (77096725333814) true).map Grid.toRows)
private def box11394_1_gram32_right : Option (Grid 12) := box11394_1_gram32_rightRows.map Grid.ofRows
private theorem box11394_1_gram32_right_eq : splitChild? row11394Orientation.signs box11394_1_gram32_run0 0 0 5 10 (77096725333814) true = box11394_1_gram32_right := by decide +kernel

private def box11394_1_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_1_gram32_left.bind (run row11394Orientation.signs 21 0x7065769476929762645264ba92ba76b9a4b942b897b574b564b5b4959285a265925495ba65ba42b882a5))).map Grid.toRows)
private def box11394_1_gram33_run0 : Option (Grid 12) := box11394_1_gram33_run0Rows.map Grid.ofRows
private theorem box11394_1_gram33_run0_eq : (box11394_1_gram32_left.bind (run row11394Orientation.signs 21 0x7065769476929762645264ba92ba76b9a4b942b897b574b564b5b4959285a265925495ba65ba42b882a5)) = box11394_1_gram33_run0 := by decide +kernel

private theorem box11394_1_gram33_run : box11394_1_gram32_left.bind (run row11394Orientation.signs 21 0x7065769476929762645264ba92ba76b9a4b942b897b574b564b5b4959285a265925495ba65ba42b882a5) = box11394_1_gram33_run0 :=
  box11394_1_gram33_run0_eq

def box11394_1_gram33 : Tree 12 := .close 21 0x7065769476929762645264ba92ba76b9a4b942b897b574b564b5b4959285a265925495ba65ba42b882a5
private theorem box11394_1_gram33_checked : box11394_1_gram33.checkToFrom row11394Orientation.signs (fun _ => false) box11394_1_gram32_left = true :=
  Tree.checkToFrom_close_eq box11394_1_gram33_run (by decide +kernel)

private def box11394_1_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_1_gram32_right.bind (run row11394Orientation.signs 18 0x62baa2b9b2a992b8a2b6b2a6b296a29698b582a59285a265925495ba65ba42b8b8a582a5))).map Grid.toRows)
private def box11394_1_gram34_run0 : Option (Grid 12) := box11394_1_gram34_run0Rows.map Grid.ofRows
private theorem box11394_1_gram34_run0_eq : (box11394_1_gram32_right.bind (run row11394Orientation.signs 18 0x62baa2b9b2a992b8a2b6b2a6b296a29698b582a59285a265925495ba65ba42b8b8a582a5)) = box11394_1_gram34_run0 := by decide +kernel

private theorem box11394_1_gram34_run : box11394_1_gram32_right.bind (run row11394Orientation.signs 18 0x62baa2b9b2a992b8a2b6b2a6b296a29698b582a59285a265925495ba65ba42b8b8a582a5) = box11394_1_gram34_run0 :=
  box11394_1_gram34_run0_eq

def box11394_1_gram34 : Tree 12 := .close 18 0x62baa2b9b2a992b8a2b6b2a6b296a29698b582a59285a265925495ba65ba42b8b8a582a5
private theorem box11394_1_gram34_checked : box11394_1_gram34.checkToFrom row11394Orientation.signs (fun _ => false) box11394_1_gram32_right = true :=
  Tree.checkToFrom_close_eq box11394_1_gram34_run (by decide +kernel)

def box11394_1_gram32 : Tree 12 := .split 9 0x8271a2b6b276873276b997b5827195ba87b5 5 10 (77096725333814) box11394_1_gram33 box11394_1_gram34
private theorem box11394_1_gram32_checked : box11394_1_gram32.checkToFrom row11394Orientation.signs (fun _ => false) box11394_1_gram31_left = true :=
  Tree.checkToFrom_split_eq box11394_1_gram32_run box11394_1_gram32_left_eq box11394_1_gram32_right_eq box11394_1_gram33_checked box11394_1_gram34_checked

private def box11394_1_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_1_gram31_right.bind (run row11394Orientation.signs 14 0xb2a6b285a285827187212130321021a7a2b6b27687b576b582b5b275))).map Grid.toRows)
private def box11394_1_gram35_run0 : Option (Grid 12) := box11394_1_gram35_run0Rows.map Grid.ofRows
private theorem box11394_1_gram35_run0_eq : (box11394_1_gram31_right.bind (run row11394Orientation.signs 14 0xb2a6b285a285827187212130321021a7a2b6b27687b576b582b5b275)) = box11394_1_gram35_run0 := by decide +kernel

private theorem box11394_1_gram35_run : box11394_1_gram31_right.bind (run row11394Orientation.signs 14 0xb2a6b285a285827187212130321021a7a2b6b27687b576b582b5b275) = box11394_1_gram35_run0 :=
  box11394_1_gram35_run0_eq

def box11394_1_gram35 : Tree 12 := .close 14 0xb2a6b285a285827187212130321021a7a2b6b27687b576b582b5b275
private theorem box11394_1_gram35_checked : box11394_1_gram35.checkToFrom row11394Orientation.signs (fun _ => false) box11394_1_gram31_right = true :=
  Tree.checkToFrom_close_eq box11394_1_gram35_run (by decide +kernel)

def box11394_1_gram31 : Tree 12 := .split 3 0xb276765265ba 5 11 (-35509682418709) box11394_1_gram32 box11394_1_gram35
private theorem box11394_1_gram31_checked : box11394_1_gram31.checkToFrom row11394Orientation.signs (fun _ => false) box11394_1_gram29_right = true :=
  Tree.checkToFrom_split_eq box11394_1_gram31_run box11394_1_gram31_left_eq box11394_1_gram31_right_eq box11394_1_gram32_checked box11394_1_gram35_checked

def box11394_1_gram29 : Tree 12 := .split 0 0x0 5 10 (56291394965756) box11394_1_gram30 box11394_1_gram31
private theorem box11394_1_gram29_checked : box11394_1_gram29.checkToFrom row11394Orientation.signs (fun _ => false) box11394_1_gram13_right = true :=
  Tree.checkToFrom_split_eq box11394_1_gram29_run box11394_1_gram29_left_eq box11394_1_gram29_right_eq box11394_1_gram30_checked box11394_1_gram31_checked

def box11394_1_gram13 : Tree 12 := .split 0 0x0 5 11 (-56338630607777) box11394_1_gram14 box11394_1_gram29
private theorem box11394_1_gram13_checked : box11394_1_gram13.checkToFrom row11394Orientation.signs (fun _ => false) box11394_1_gram12_left = true :=
  Tree.checkToFrom_split_eq box11394_1_gram13_run box11394_1_gram13_left_eq box11394_1_gram13_right_eq box11394_1_gram14_checked box11394_1_gram29_checked

private def box11394_1_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_1_gram12_right.bind (run row11394Orientation.signs 1 0x82a5))).map Grid.toRows)
private def box11394_1_gram36_run0 : Option (Grid 12) := box11394_1_gram36_run0Rows.map Grid.ofRows
private theorem box11394_1_gram36_run0_eq : (box11394_1_gram12_right.bind (run row11394Orientation.signs 1 0x82a5)) = box11394_1_gram36_run0 := by decide +kernel

private theorem box11394_1_gram36_run : box11394_1_gram12_right.bind (run row11394Orientation.signs 1 0x82a5) = box11394_1_gram36_run0 :=
  box11394_1_gram36_run0_eq

private def box11394_1_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_1_gram36_run0 0 0 5 11 (-56338630607777) false).map Grid.toRows)
private def box11394_1_gram36_left : Option (Grid 12) := box11394_1_gram36_leftRows.map Grid.ofRows
private theorem box11394_1_gram36_left_eq : splitChild? row11394Orientation.signs box11394_1_gram36_run0 0 0 5 11 (-56338630607777) false = box11394_1_gram36_left := by decide +kernel

private def box11394_1_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_1_gram36_run0 0 0 5 11 (-56338630607777) true).map Grid.toRows)
private def box11394_1_gram36_right : Option (Grid 12) := box11394_1_gram36_rightRows.map Grid.ofRows
private theorem box11394_1_gram36_right_eq : splitChild? row11394Orientation.signs box11394_1_gram36_run0 0 0 5 11 (-56338630607777) true = box11394_1_gram36_right := by decide +kernel

private def box11394_1_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_1_gram36_left.bind (run row11394Orientation.signs 32 0xa2b6b2a6a285b2438243b37232412130b32043203210b4a921b842a7b2a674b574a582a5b084b1548143a571403121304320a4b9b4a942a7a2b6b2a674b5b1a5a172324140314320a4b942b8a2b6b2a6a2b5b4a5))).map Grid.toRows)
private def box11394_1_gram37_run0 : Option (Grid 12) := box11394_1_gram37_run0Rows.map Grid.ofRows
private theorem box11394_1_gram37_run0_eq : (box11394_1_gram36_left.bind (run row11394Orientation.signs 32 0xa2b6b2a6a285b2438243b37232412130b32043203210b4a921b842a7b2a674b574a582a5b084b1548143a571403121304320a4b9b4a942a7a2b6b2a674b5b1a5a172324140314320a4b942b8a2b6b2a6a2b5b4a5)) = box11394_1_gram37_run0 := by decide +kernel

private def box11394_1_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_1_gram37_run0.bind (run row11394Orientation.signs 10 0xa2b6b2a6a285b2438243b37232412130b3204320))).map Grid.toRows)
private def box11394_1_gram37_run32 : Option (Grid 12) := box11394_1_gram37_run32Rows.map Grid.ofRows
private theorem box11394_1_gram37_run32_eq : (box11394_1_gram37_run0.bind (run row11394Orientation.signs 10 0xa2b6b2a6a285b2438243b37232412130b3204320)) = box11394_1_gram37_run32 := by decide +kernel

private theorem box11394_1_gram37_run : box11394_1_gram36_left.bind (run row11394Orientation.signs 42 0xa2b6b2a6a285b2438243b37232412130b32043203210b4a921b842a7b2a674b574a582a5b084b1548143a571403121304320a4b9b4a942a7a2b6b2a674b5b1a5a172324140314320a4b942b8a2b6b2a6a2b5b4a5) = box11394_1_gram37_run32 :=
  run_from_eq row11394Orientation.signs 32 10 0xa2b6b2a6a285b2438243b37232412130b32043203210b4a921b842a7b2a674b574a582a5b084b1548143a571403121304320a4b9b4a942a7a2b6b2a674b5b1a5a172324140314320a4b942b8a2b6b2a6a2b5b4a5 box11394_1_gram37_run0_eq (box11394_1_gram37_run32_eq)

def box11394_1_gram37 : Tree 12 := .close 42 0xa2b6b2a6a285b2438243b37232412130b32043203210b4a921b842a7b2a674b574a582a5b084b1548143a571403121304320a4b9b4a942a7a2b6b2a674b5b1a5a172324140314320a4b942b8a2b6b2a6a2b5b4a5
private theorem box11394_1_gram37_checked : box11394_1_gram37.checkToFrom row11394Orientation.signs (fun _ => false) box11394_1_gram36_left = true :=
  Tree.checkToFrom_close_eq box11394_1_gram37_run (by decide +kernel)

private theorem box11394_1_gram38_run : box11394_1_gram36_right.bind (run row11394Orientation.signs 0 0x0) = box11394_1_gram36_right :=
  run_from_zero row11394Orientation.signs 0 box11394_1_gram36_right

private def box11394_1_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_1_gram36_right 0 0 5 10 (139512716437990) false).map Grid.toRows)
private def box11394_1_gram38_left : Option (Grid 12) := box11394_1_gram38_leftRows.map Grid.ofRows
private theorem box11394_1_gram38_left_eq : splitChild? row11394Orientation.signs box11394_1_gram36_right 0 0 5 10 (139512716437990) false = box11394_1_gram38_left := by decide +kernel

private def box11394_1_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_1_gram36_right 0 0 5 10 (139512716437990) true).map Grid.toRows)
private def box11394_1_gram38_right : Option (Grid 12) := box11394_1_gram38_rightRows.map Grid.ofRows
private theorem box11394_1_gram38_right_eq : splitChild? row11394Orientation.signs box11394_1_gram36_right 0 0 5 10 (139512716437990) true = box11394_1_gram38_right := by decide +kernel

private def box11394_1_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_1_gram38_left.bind (run row11394Orientation.signs 11 0xb1758143875243818271817287528271875265ba82a5))).map Grid.toRows)
private def box11394_1_gram39_run0 : Option (Grid 12) := box11394_1_gram39_run0Rows.map Grid.ofRows
private theorem box11394_1_gram39_run0_eq : (box11394_1_gram38_left.bind (run row11394Orientation.signs 11 0xb1758143875243818271817287528271875265ba82a5)) = box11394_1_gram39_run0 := by decide +kernel

private theorem box11394_1_gram39_run : box11394_1_gram38_left.bind (run row11394Orientation.signs 11 0xb1758143875243818271817287528271875265ba82a5) = box11394_1_gram39_run0 :=
  box11394_1_gram39_run0_eq

private def box11394_1_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_1_gram39_run0 0 0 5 11 (-35509682418709) false).map Grid.toRows)
private def box11394_1_gram39_left : Option (Grid 12) := box11394_1_gram39_leftRows.map Grid.ofRows
private theorem box11394_1_gram39_left_eq : splitChild? row11394Orientation.signs box11394_1_gram39_run0 0 0 5 11 (-35509682418709) false = box11394_1_gram39_left := by decide +kernel

private def box11394_1_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_1_gram39_run0 0 0 5 11 (-35509682418709) true).map Grid.toRows)
private def box11394_1_gram39_right : Option (Grid 12) := box11394_1_gram39_rightRows.map Grid.ofRows
private theorem box11394_1_gram39_right_eq : splitChild? row11394Orientation.signs box11394_1_gram39_run0 0 0 5 11 (-35509682418709) true = box11394_1_gram39_right := by decide +kernel

private def box11394_1_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_1_gram39_left.bind (run row11394Orientation.signs 32 0x312021b8b2a682a5b1a5a285b194a1729172b452827187212130321092ba42b821b8a2b692b6b2a682a5b1a5a2859254827195bab4a9a2b6b27687b576b5a4b5))).map Grid.toRows)
private def box11394_1_gram40_run0 : Option (Grid 12) := box11394_1_gram40_run0Rows.map Grid.ofRows
private theorem box11394_1_gram40_run0_eq : (box11394_1_gram39_left.bind (run row11394Orientation.signs 32 0x312021b8b2a682a5b1a5a285b194a1729172b452827187212130321092ba42b821b8a2b692b6b2a682a5b1a5a2859254827195bab4a9a2b6b27687b576b5a4b5)) = box11394_1_gram40_run0 := by decide +kernel

private theorem box11394_1_gram40_run : box11394_1_gram39_left.bind (run row11394Orientation.signs 32 0x312021b8b2a682a5b1a5a285b194a1729172b452827187212130321092ba42b821b8a2b692b6b2a682a5b1a5a2859254827195bab4a9a2b6b27687b576b5a4b5) = box11394_1_gram40_run0 :=
  box11394_1_gram40_run0_eq

def box11394_1_gram40 : Tree 12 := .close 32 0x312021b8b2a682a5b1a5a285b194a1729172b452827187212130321092ba42b821b8a2b692b6b2a682a5b1a5a2859254827195bab4a9a2b6b27687b576b5a4b5
private theorem box11394_1_gram40_checked : box11394_1_gram40.checkToFrom row11394Orientation.signs (fun _ => false) box11394_1_gram39_left = true :=
  Tree.checkToFrom_close_eq box11394_1_gram40_run (by decide +kernel)

private def box11394_1_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_1_gram39_right.bind (run row11394Orientation.signs 8 0xa28582712130321021a7a2b687b5b275))).map Grid.toRows)
private def box11394_1_gram41_run0 : Option (Grid 12) := box11394_1_gram41_run0Rows.map Grid.ofRows
private theorem box11394_1_gram41_run0_eq : (box11394_1_gram39_right.bind (run row11394Orientation.signs 8 0xa28582712130321021a7a2b687b5b275)) = box11394_1_gram41_run0 := by decide +kernel

private theorem box11394_1_gram41_run : box11394_1_gram39_right.bind (run row11394Orientation.signs 8 0xa28582712130321021a7a2b687b5b275) = box11394_1_gram41_run0 :=
  box11394_1_gram41_run0_eq

def box11394_1_gram41 : Tree 12 := .close 8 0xa28582712130321021a7a2b687b5b275
private theorem box11394_1_gram41_checked : box11394_1_gram41.checkToFrom row11394Orientation.signs (fun _ => false) box11394_1_gram39_right = true :=
  Tree.checkToFrom_close_eq box11394_1_gram41_run (by decide +kernel)

def box11394_1_gram39 : Tree 12 := .split 11 0xb1758143875243818271817287528271875265ba82a5 5 11 (-35509682418709) box11394_1_gram40 box11394_1_gram41
private theorem box11394_1_gram39_checked : box11394_1_gram39.checkToFrom row11394Orientation.signs (fun _ => false) box11394_1_gram38_left = true :=
  Tree.checkToFrom_split_eq box11394_1_gram39_run box11394_1_gram39_left_eq box11394_1_gram39_right_eq box11394_1_gram40_checked box11394_1_gram41_checked

private def box11394_1_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_1_gram38_right.bind (run row11394Orientation.signs 6 0x312021a7a2b6b2a6a275a175))).map Grid.toRows)
private def box11394_1_gram42_run0 : Option (Grid 12) := box11394_1_gram42_run0Rows.map Grid.ofRows
private theorem box11394_1_gram42_run0_eq : (box11394_1_gram38_right.bind (run row11394Orientation.signs 6 0x312021a7a2b6b2a6a275a175)) = box11394_1_gram42_run0 := by decide +kernel

private theorem box11394_1_gram42_run : box11394_1_gram38_right.bind (run row11394Orientation.signs 6 0x312021a7a2b6b2a6a275a175) = box11394_1_gram42_run0 :=
  box11394_1_gram42_run0_eq

def box11394_1_gram42 : Tree 12 := .close 6 0x312021a7a2b6b2a6a275a175
private theorem box11394_1_gram42_checked : box11394_1_gram42.checkToFrom row11394Orientation.signs (fun _ => false) box11394_1_gram38_right = true :=
  Tree.checkToFrom_close_eq box11394_1_gram42_run (by decide +kernel)

def box11394_1_gram38 : Tree 12 := .split 0 0x0 5 10 (139512716437990) box11394_1_gram39 box11394_1_gram42
private theorem box11394_1_gram38_checked : box11394_1_gram38.checkToFrom row11394Orientation.signs (fun _ => false) box11394_1_gram36_right = true :=
  Tree.checkToFrom_split_eq box11394_1_gram38_run box11394_1_gram38_left_eq box11394_1_gram38_right_eq box11394_1_gram39_checked box11394_1_gram42_checked

def box11394_1_gram36 : Tree 12 := .split 1 0x82a5 5 11 (-56338630607777) box11394_1_gram37 box11394_1_gram38
private theorem box11394_1_gram36_checked : box11394_1_gram36.checkToFrom row11394Orientation.signs (fun _ => false) box11394_1_gram12_right = true :=
  Tree.checkToFrom_split_eq box11394_1_gram36_run box11394_1_gram36_left_eq box11394_1_gram36_right_eq box11394_1_gram37_checked box11394_1_gram38_checked

def box11394_1_gram12 : Tree 12 := .split 0 0x0 5 10 (97902055701873) box11394_1_gram13 box11394_1_gram36
private theorem box11394_1_gram12_checked : box11394_1_gram12.checkToFrom row11394Orientation.signs (fun _ => false) box11394_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box11394_1_gram12_run box11394_1_gram12_left_eq box11394_1_gram12_right_eq box11394_1_gram13_checked box11394_1_gram36_checked

def box11394_1_gram0 : Tree 12 := .split 20 0xb580b4a9b084a4b9b4a9a571a4b9b4a9a17240312130a4b9b4a9a2b6b276a1738143b07243813270 5 11 (-97996526985914) box11394_1_gram1 box11394_1_gram12
private theorem box11394_1_gram0_checked : box11394_1_gram0.checkToFrom row11394Orientation.signs (fun _ => false) box11394_1_start = true :=
  Tree.checkToFrom_split_eq box11394_1_gram0_run box11394_1_gram0_left_eq box11394_1_gram0_right_eq box11394_1_gram1_checked box11394_1_gram12_checked

def box11394_1 : CoherenceTree 12 := .box box11394_1_gram0

theorem box11394_1_checked : box11394_1.withAngles row11394Pattern row11394Orientation.signs row11394Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11394Pattern) (s := row11394Orientation.signs) (cuts := row11394Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box11394_1_gram0)
    box11394_1_start_eq box11394_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
