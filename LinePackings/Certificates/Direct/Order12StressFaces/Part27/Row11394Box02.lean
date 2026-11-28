module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11394Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11394Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11394 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11394_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11394Pattern row11394Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box11394_2_start : Option (Grid 12) := box11394_2_startRows.map Grid.ofRows
private theorem box11394_2_start_eq : (some (angleStart row11394Pattern row11394Cuts (204526754952379, 204896190859312))) = box11394_2_start := by decide +kernel

private def box11394_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_2_start.bind (run row11394Orientation.signs 23 0xb580b4a951a7b084a571a4b9b4a9a17240312130a4b9b4a94381a4b9b4a9a2b6b276a1848143a372b07243813270))).map Grid.toRows)
private def box11394_2_gram0_run0 : Option (Grid 12) := box11394_2_gram0_run0Rows.map Grid.ofRows
private theorem box11394_2_gram0_run0_eq : (box11394_2_start.bind (run row11394Orientation.signs 23 0xb580b4a951a7b084a571a4b9b4a9a17240312130a4b9b4a94381a4b9b4a9a2b6b276a1848143a372b07243813270)) = box11394_2_gram0_run0 := by decide +kernel

private theorem box11394_2_gram0_run : box11394_2_start.bind (run row11394Orientation.signs 23 0xb580b4a951a7b084a571a4b9b4a9a17240312130a4b9b4a94381a4b9b4a9a2b6b276a1848143a372b07243813270) = box11394_2_gram0_run0 :=
  box11394_2_gram0_run0_eq

private def box11394_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_2_gram0_run0 0 0 5 11 (-98052172407303) false).map Grid.toRows)
private def box11394_2_gram0_left : Option (Grid 12) := box11394_2_gram0_leftRows.map Grid.ofRows
private theorem box11394_2_gram0_left_eq : splitChild? row11394Orientation.signs box11394_2_gram0_run0 0 0 5 11 (-98052172407303) false = box11394_2_gram0_left := by decide +kernel

private def box11394_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_2_gram0_run0 0 0 5 11 (-98052172407303) true).map Grid.toRows)
private def box11394_2_gram0_right : Option (Grid 12) := box11394_2_gram0_rightRows.map Grid.ofRows
private theorem box11394_2_gram0_right_eq : splitChild? row11394Orientation.signs box11394_2_gram0_run0 0 0 5 11 (-98052172407303) true = box11394_2_gram0_right := by decide +kernel

private def box11394_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_2_gram0_left.bind (run row11394Orientation.signs 4 0xa5b874b582b5b154))).map Grid.toRows)
private def box11394_2_gram1_run0 : Option (Grid 12) := box11394_2_gram1_run0Rows.map Grid.ofRows
private theorem box11394_2_gram1_run0_eq : (box11394_2_gram0_left.bind (run row11394Orientation.signs 4 0xa5b874b582b5b154)) = box11394_2_gram1_run0 := by decide +kernel

private theorem box11394_2_gram1_run : box11394_2_gram0_left.bind (run row11394Orientation.signs 4 0xa5b874b582b5b154) = box11394_2_gram1_run0 :=
  box11394_2_gram1_run0_eq

private def box11394_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_2_gram1_run0 0 0 5 10 (83048328316780) false).map Grid.toRows)
private def box11394_2_gram1_left : Option (Grid 12) := box11394_2_gram1_leftRows.map Grid.ofRows
private theorem box11394_2_gram1_left_eq : splitChild? row11394Orientation.signs box11394_2_gram1_run0 0 0 5 10 (83048328316780) false = box11394_2_gram1_left := by decide +kernel

private def box11394_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_2_gram1_run0 0 0 5 10 (83048328316780) true).map Grid.toRows)
private def box11394_2_gram1_right : Option (Grid 12) := box11394_2_gram1_rightRows.map Grid.ofRows
private theorem box11394_2_gram1_right_eq : splitChild? row11394Orientation.signs box11394_2_gram1_run0 0 0 5 10 (83048328316780) true = box11394_2_gram1_right := by decide +kernel

private theorem box11394_2_gram2_run : box11394_2_gram1_left.bind (run row11394Orientation.signs 0 0x0) = box11394_2_gram1_left :=
  run_from_zero row11394Orientation.signs 0 box11394_2_gram1_left

private def box11394_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_2_gram1_left 0 0 5 11 (-139201493649012) false).map Grid.toRows)
private def box11394_2_gram2_left : Option (Grid 12) := box11394_2_gram2_leftRows.map Grid.ofRows
private theorem box11394_2_gram2_left_eq : splitChild? row11394Orientation.signs box11394_2_gram1_left 0 0 5 11 (-139201493649012) false = box11394_2_gram2_left := by decide +kernel

private def box11394_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_2_gram1_left 0 0 5 11 (-139201493649012) true).map Grid.toRows)
private def box11394_2_gram2_right : Option (Grid 12) := box11394_2_gram2_rightRows.map Grid.ofRows
private theorem box11394_2_gram2_right_eq : splitChild? row11394Orientation.signs box11394_2_gram1_left 0 0 5 11 (-139201493649012) true = box11394_2_gram2_right := by decide +kernel

private def box11394_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_2_gram2_left.bind (run row11394Orientation.signs 16 0xa472743232412130431042baa4b940b832a8a2b6b2a674b5a2b582b5b485b085))).map Grid.toRows)
private def box11394_2_gram3_run0 : Option (Grid 12) := box11394_2_gram3_run0Rows.map Grid.ofRows
private theorem box11394_2_gram3_run0_eq : (box11394_2_gram2_left.bind (run row11394Orientation.signs 16 0xa472743232412130431042baa4b940b832a8a2b6b2a674b5a2b582b5b485b085)) = box11394_2_gram3_run0 := by decide +kernel

private theorem box11394_2_gram3_run : box11394_2_gram2_left.bind (run row11394Orientation.signs 16 0xa472743232412130431042baa4b940b832a8a2b6b2a674b5a2b582b5b485b085) = box11394_2_gram3_run0 :=
  box11394_2_gram3_run0_eq

def box11394_2_gram3 : Tree 12 := .close 16 0xa472743232412130431042baa4b940b832a8a2b6b2a674b5a2b582b5b485b085
private theorem box11394_2_gram3_checked : box11394_2_gram3.checkToFrom row11394Orientation.signs (fun _ => false) box11394_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box11394_2_gram3_run (by decide +kernel)

private def box11394_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_2_gram2_right.bind (run row11394Orientation.signs 6 0xa17221303270708474b582b5))).map Grid.toRows)
private def box11394_2_gram4_run0 : Option (Grid 12) := box11394_2_gram4_run0Rows.map Grid.ofRows
private theorem box11394_2_gram4_run0_eq : (box11394_2_gram2_right.bind (run row11394Orientation.signs 6 0xa17221303270708474b582b5)) = box11394_2_gram4_run0 := by decide +kernel

private theorem box11394_2_gram4_run : box11394_2_gram2_right.bind (run row11394Orientation.signs 6 0xa17221303270708474b582b5) = box11394_2_gram4_run0 :=
  box11394_2_gram4_run0_eq

private def box11394_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_2_gram4_run0 0 0 5 10 (49400929120333) false).map Grid.toRows)
private def box11394_2_gram4_left : Option (Grid 12) := box11394_2_gram4_leftRows.map Grid.ofRows
private theorem box11394_2_gram4_left_eq : splitChild? row11394Orientation.signs box11394_2_gram4_run0 0 0 5 10 (49400929120333) false = box11394_2_gram4_left := by decide +kernel

private def box11394_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_2_gram4_run0 0 0 5 10 (49400929120333) true).map Grid.toRows)
private def box11394_2_gram4_right : Option (Grid 12) := box11394_2_gram4_rightRows.map Grid.ofRows
private theorem box11394_2_gram4_right_eq : splitChild? row11394Orientation.signs box11394_2_gram4_run0 0 0 5 10 (49400929120333) true = box11394_2_gram4_right := by decide +kernel

private theorem box11394_2_gram5_run : box11394_2_gram4_left.bind (run row11394Orientation.signs 0 0x0) = box11394_2_gram4_left :=
  run_from_zero row11394Orientation.signs 0 box11394_2_gram4_left

private def box11394_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_2_gram4_left 0 0 5 11 (-118626833028158) false).map Grid.toRows)
private def box11394_2_gram5_left : Option (Grid 12) := box11394_2_gram5_leftRows.map Grid.ofRows
private theorem box11394_2_gram5_left_eq : splitChild? row11394Orientation.signs box11394_2_gram4_left 0 0 5 11 (-118626833028158) false = box11394_2_gram5_left := by decide +kernel

private def box11394_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_2_gram4_left 0 0 5 11 (-118626833028158) true).map Grid.toRows)
private def box11394_2_gram5_right : Option (Grid 12) := box11394_2_gram5_rightRows.map Grid.ofRows
private theorem box11394_2_gram5_right_eq : splitChild? row11394Orientation.signs box11394_2_gram4_left 0 0 5 11 (-118626833028158) true = box11394_2_gram5_right := by decide +kernel

private def box11394_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_2_gram5_left.bind (run row11394Orientation.signs 14 0xb2a9a2b692b6b2a6a2549254427195baa4b942a7a2b674b5b485b285))).map Grid.toRows)
private def box11394_2_gram6_run0 : Option (Grid 12) := box11394_2_gram6_run0Rows.map Grid.ofRows
private theorem box11394_2_gram6_run0_eq : (box11394_2_gram5_left.bind (run row11394Orientation.signs 14 0xb2a9a2b692b6b2a6a2549254427195baa4b942a7a2b674b5b485b285)) = box11394_2_gram6_run0 := by decide +kernel

private theorem box11394_2_gram6_run : box11394_2_gram5_left.bind (run row11394Orientation.signs 14 0xb2a9a2b692b6b2a6a2549254427195baa4b942a7a2b674b5b485b285) = box11394_2_gram6_run0 :=
  box11394_2_gram6_run0_eq

def box11394_2_gram6 : Tree 12 := .close 14 0xb2a9a2b692b6b2a6a2549254427195baa4b942a7a2b674b5b485b285
private theorem box11394_2_gram6_checked : box11394_2_gram6.checkToFrom row11394Orientation.signs (fun _ => false) box11394_2_gram5_left = true :=
  Tree.checkToFrom_close_eq box11394_2_gram6_run (by decide +kernel)

private def box11394_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_2_gram5_right.bind (run row11394Orientation.signs 1 0x74b5))).map Grid.toRows)
private def box11394_2_gram7_run0 : Option (Grid 12) := box11394_2_gram7_run0Rows.map Grid.ofRows
private theorem box11394_2_gram7_run0_eq : (box11394_2_gram5_right.bind (run row11394Orientation.signs 1 0x74b5)) = box11394_2_gram7_run0 := by decide +kernel

private theorem box11394_2_gram7_run : box11394_2_gram5_right.bind (run row11394Orientation.signs 1 0x74b5) = box11394_2_gram7_run0 :=
  box11394_2_gram7_run0_eq

private def box11394_2_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_2_gram7_run0 0 0 5 10 (32577229522109) false).map Grid.toRows)
private def box11394_2_gram7_left : Option (Grid 12) := box11394_2_gram7_leftRows.map Grid.ofRows
private theorem box11394_2_gram7_left_eq : splitChild? row11394Orientation.signs box11394_2_gram7_run0 0 0 5 10 (32577229522109) false = box11394_2_gram7_left := by decide +kernel

private def box11394_2_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_2_gram7_run0 0 0 5 10 (32577229522109) true).map Grid.toRows)
private def box11394_2_gram7_right : Option (Grid 12) := box11394_2_gram7_rightRows.map Grid.ofRows
private theorem box11394_2_gram7_right_eq : splitChild? row11394Orientation.signs box11394_2_gram7_run0 0 0 5 10 (32577229522109) true = box11394_2_gram7_right := by decide +kernel

private def box11394_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_2_gram7_left.bind (run row11394Orientation.signs 10 0x9654645295ba65ba64baa4b964b9b4a942a7a485))).map Grid.toRows)
private def box11394_2_gram8_run0 : Option (Grid 12) := box11394_2_gram8_run0Rows.map Grid.ofRows
private theorem box11394_2_gram8_run0_eq : (box11394_2_gram7_left.bind (run row11394Orientation.signs 10 0x9654645295ba65ba64baa4b964b9b4a942a7a485)) = box11394_2_gram8_run0 := by decide +kernel

private theorem box11394_2_gram8_run : box11394_2_gram7_left.bind (run row11394Orientation.signs 10 0x9654645295ba65ba64baa4b964b9b4a942a7a485) = box11394_2_gram8_run0 :=
  box11394_2_gram8_run0_eq

def box11394_2_gram8 : Tree 12 := .close 10 0x9654645295ba65ba64baa4b964b9b4a942a7a485
private theorem box11394_2_gram8_checked : box11394_2_gram8.checkToFrom row11394Orientation.signs (fun _ => false) box11394_2_gram7_left = true :=
  Tree.checkToFrom_close_eq box11394_2_gram8_run (by decide +kernel)

private def box11394_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_2_gram7_right.bind (run row11394Orientation.signs 17 0xb4a6b496a496647576946452a4b942a797b574b5b4956475a26595ba65baa7b574a5))).map Grid.toRows)
private def box11394_2_gram9_run0 : Option (Grid 12) := box11394_2_gram9_run0Rows.map Grid.ofRows
private theorem box11394_2_gram9_run0_eq : (box11394_2_gram7_right.bind (run row11394Orientation.signs 17 0xb4a6b496a496647576946452a4b942a797b574b5b4956475a26595ba65baa7b574a5)) = box11394_2_gram9_run0 := by decide +kernel

private theorem box11394_2_gram9_run : box11394_2_gram7_right.bind (run row11394Orientation.signs 17 0xb4a6b496a496647576946452a4b942a797b574b5b4956475a26595ba65baa7b574a5) = box11394_2_gram9_run0 :=
  box11394_2_gram9_run0_eq

def box11394_2_gram9 : Tree 12 := .close 17 0xb4a6b496a496647576946452a4b942a797b574b5b4956475a26595ba65baa7b574a5
private theorem box11394_2_gram9_checked : box11394_2_gram9.checkToFrom row11394Orientation.signs (fun _ => false) box11394_2_gram7_right = true :=
  Tree.checkToFrom_close_eq box11394_2_gram9_run (by decide +kernel)

def box11394_2_gram7 : Tree 12 := .split 1 0x74b5 5 10 (32577229522109) box11394_2_gram8 box11394_2_gram9
private theorem box11394_2_gram7_checked : box11394_2_gram7.checkToFrom row11394Orientation.signs (fun _ => false) box11394_2_gram5_right = true :=
  Tree.checkToFrom_split_eq box11394_2_gram7_run box11394_2_gram7_left_eq box11394_2_gram7_right_eq box11394_2_gram8_checked box11394_2_gram9_checked

def box11394_2_gram5 : Tree 12 := .split 0 0x0 5 11 (-118626833028158) box11394_2_gram6 box11394_2_gram7
private theorem box11394_2_gram5_checked : box11394_2_gram5.checkToFrom row11394Orientation.signs (fun _ => false) box11394_2_gram4_left = true :=
  Tree.checkToFrom_split_eq box11394_2_gram5_run box11394_2_gram5_left_eq box11394_2_gram5_right_eq box11394_2_gram6_checked box11394_2_gram7_checked

private def box11394_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_2_gram4_right.bind (run row11394Orientation.signs 32 0x64b9b4a9b475a4726452743243204210321064baa4b9b4a964a921b842a7a2b6b2a674b5b4a582a5b154814381b2a472743232414031213043203210a4b9b4a921b842a751a7a2b6b2a674b582a5b1548143a1724031213043203210a4b9b4a921b842a751a7a2b6b2a674b582a5b1548143b172a1724031432065baa4b9b4a942a751a7a2b6b2a674b5a2b5b4a574a5b1a5a475))).map Grid.toRows)
private def box11394_2_gram10_run0 : Option (Grid 12) := box11394_2_gram10_run0Rows.map Grid.ofRows
private theorem box11394_2_gram10_run0_eq : (box11394_2_gram4_right.bind (run row11394Orientation.signs 32 0x64b9b4a9b475a4726452743243204210321064baa4b9b4a964a921b842a7a2b6b2a674b5b4a582a5b154814381b2a472743232414031213043203210a4b9b4a921b842a751a7a2b6b2a674b582a5b1548143a1724031213043203210a4b9b4a921b842a751a7a2b6b2a674b582a5b1548143b172a1724031432065baa4b9b4a942a751a7a2b6b2a674b5a2b5b4a574a5b1a5a475)) = box11394_2_gram10_run0 := by decide +kernel

private def box11394_2_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_2_gram10_run0.bind (run row11394Orientation.signs 32 0x64b9b4a9b475a4726452743243204210321064baa4b9b4a964a921b842a7a2b6b2a674b5b4a582a5b154814381b2a472743232414031213043203210a4b9b4a921b842a751a7a2b6b2a674b582a5b1548143a172))).map Grid.toRows)
private def box11394_2_gram10_run32 : Option (Grid 12) := box11394_2_gram10_run32Rows.map Grid.ofRows
private theorem box11394_2_gram10_run32_eq : (box11394_2_gram10_run0.bind (run row11394Orientation.signs 32 0x64b9b4a9b475a4726452743243204210321064baa4b9b4a964a921b842a7a2b6b2a674b5b4a582a5b154814381b2a472743232414031213043203210a4b9b4a921b842a751a7a2b6b2a674b582a5b1548143a172)) = box11394_2_gram10_run32 := by decide +kernel

private def box11394_2_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_2_gram10_run32.bind (run row11394Orientation.signs 10 0x64b9b4a9b475a4726452743243204210321064ba))).map Grid.toRows)
private def box11394_2_gram10_run64 : Option (Grid 12) := box11394_2_gram10_run64Rows.map Grid.ofRows
private theorem box11394_2_gram10_run64_eq : (box11394_2_gram10_run32.bind (run row11394Orientation.signs 10 0x64b9b4a9b475a4726452743243204210321064ba)) = box11394_2_gram10_run64 := by decide +kernel

private theorem box11394_2_gram10_run : box11394_2_gram4_right.bind (run row11394Orientation.signs 74 0x64b9b4a9b475a4726452743243204210321064baa4b9b4a964a921b842a7a2b6b2a674b5b4a582a5b154814381b2a472743232414031213043203210a4b9b4a921b842a751a7a2b6b2a674b582a5b1548143a1724031213043203210a4b9b4a921b842a751a7a2b6b2a674b582a5b1548143b172a1724031432065baa4b9b4a942a751a7a2b6b2a674b5a2b5b4a574a5b1a5a475) = box11394_2_gram10_run64 :=
  run_from_eq row11394Orientation.signs 32 42 0x64b9b4a9b475a4726452743243204210321064baa4b9b4a964a921b842a7a2b6b2a674b5b4a582a5b154814381b2a472743232414031213043203210a4b9b4a921b842a751a7a2b6b2a674b582a5b1548143a1724031213043203210a4b9b4a921b842a751a7a2b6b2a674b582a5b1548143b172a1724031432065baa4b9b4a942a751a7a2b6b2a674b5a2b5b4a574a5b1a5a475 box11394_2_gram10_run0_eq (run_from_eq row11394Orientation.signs 32 10 0x64b9b4a9b475a4726452743243204210321064baa4b9b4a964a921b842a7a2b6b2a674b5b4a582a5b154814381b2a472743232414031213043203210a4b9b4a921b842a751a7a2b6b2a674b582a5b1548143a172 box11394_2_gram10_run32_eq (box11394_2_gram10_run64_eq))

def box11394_2_gram10 : Tree 12 := .close 74 0x64b9b4a9b475a4726452743243204210321064baa4b9b4a964a921b842a7a2b6b2a674b5b4a582a5b154814381b2a472743232414031213043203210a4b9b4a921b842a751a7a2b6b2a674b582a5b1548143a1724031213043203210a4b9b4a921b842a751a7a2b6b2a674b582a5b1548143b172a1724031432065baa4b9b4a942a751a7a2b6b2a674b5a2b5b4a574a5b1a5a475
private theorem box11394_2_gram10_checked : box11394_2_gram10.checkToFrom row11394Orientation.signs (fun _ => false) box11394_2_gram4_right = true :=
  Tree.checkToFrom_close_eq box11394_2_gram10_run (by decide +kernel)

def box11394_2_gram4 : Tree 12 := .split 6 0xa17221303270708474b582b5 5 10 (49400929120333) box11394_2_gram5 box11394_2_gram10
private theorem box11394_2_gram4_checked : box11394_2_gram4.checkToFrom row11394Orientation.signs (fun _ => false) box11394_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box11394_2_gram4_run box11394_2_gram4_left_eq box11394_2_gram4_right_eq box11394_2_gram5_checked box11394_2_gram10_checked

def box11394_2_gram2 : Tree 12 := .split 0 0x0 5 11 (-139201493649012) box11394_2_gram3 box11394_2_gram4
private theorem box11394_2_gram2_checked : box11394_2_gram2.checkToFrom row11394Orientation.signs (fun _ => false) box11394_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box11394_2_gram2_run box11394_2_gram2_left_eq box11394_2_gram2_right_eq box11394_2_gram3_checked box11394_2_gram4_checked

private def box11394_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_2_gram1_right.bind (run row11394Orientation.signs 19 0xa48343a2a372a342324121304320321042baa4b9b4a921b8a2b6b2a6a2b5b4a582a5b1a5a475))).map Grid.toRows)
private def box11394_2_gram11_run0 : Option (Grid 12) := box11394_2_gram11_run0Rows.map Grid.ofRows
private theorem box11394_2_gram11_run0_eq : (box11394_2_gram1_right.bind (run row11394Orientation.signs 19 0xa48343a2a372a342324121304320321042baa4b9b4a921b8a2b6b2a6a2b5b4a582a5b1a5a475)) = box11394_2_gram11_run0 := by decide +kernel

private theorem box11394_2_gram11_run : box11394_2_gram1_right.bind (run row11394Orientation.signs 19 0xa48343a2a372a342324121304320321042baa4b9b4a921b8a2b6b2a6a2b5b4a582a5b1a5a475) = box11394_2_gram11_run0 :=
  box11394_2_gram11_run0_eq

def box11394_2_gram11 : Tree 12 := .close 19 0xa48343a2a372a342324121304320321042baa4b9b4a921b8a2b6b2a6a2b5b4a582a5b1a5a475
private theorem box11394_2_gram11_checked : box11394_2_gram11.checkToFrom row11394Orientation.signs (fun _ => false) box11394_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box11394_2_gram11_run (by decide +kernel)

def box11394_2_gram1 : Tree 12 := .split 4 0xa5b874b582b5b154 5 10 (83048328316780) box11394_2_gram2 box11394_2_gram11
private theorem box11394_2_gram1_checked : box11394_2_gram1.checkToFrom row11394Orientation.signs (fun _ => false) box11394_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box11394_2_gram1_run box11394_2_gram1_left_eq box11394_2_gram1_right_eq box11394_2_gram2_checked box11394_2_gram11_checked

private theorem box11394_2_gram12_run : box11394_2_gram0_right.bind (run row11394Orientation.signs 0 0x0) = box11394_2_gram0_right :=
  run_from_zero row11394Orientation.signs 0 box11394_2_gram0_right

private def box11394_2_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_2_gram0_right 0 0 5 10 (97951630943821) false).map Grid.toRows)
private def box11394_2_gram12_left : Option (Grid 12) := box11394_2_gram12_leftRows.map Grid.ofRows
private theorem box11394_2_gram12_left_eq : splitChild? row11394Orientation.signs box11394_2_gram0_right 0 0 5 10 (97951630943821) false = box11394_2_gram12_left := by decide +kernel

private def box11394_2_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_2_gram0_right 0 0 5 10 (97951630943821) true).map Grid.toRows)
private def box11394_2_gram12_right : Option (Grid 12) := box11394_2_gram12_rightRows.map Grid.ofRows
private theorem box11394_2_gram12_right_eq : splitChild? row11394Orientation.signs box11394_2_gram0_right 0 0 5 10 (97951630943821) true = box11394_2_gram12_right := by decide +kernel

private theorem box11394_2_gram13_run : box11394_2_gram12_left.bind (run row11394Orientation.signs 0 0x0) = box11394_2_gram12_left :=
  run_from_zero row11394Orientation.signs 0 box11394_2_gram12_left

private def box11394_2_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_2_gram12_left 0 0 5 11 (-56902851165595) false).map Grid.toRows)
private def box11394_2_gram13_left : Option (Grid 12) := box11394_2_gram13_leftRows.map Grid.ofRows
private theorem box11394_2_gram13_left_eq : splitChild? row11394Orientation.signs box11394_2_gram12_left 0 0 5 11 (-56902851165595) false = box11394_2_gram13_left := by decide +kernel

private def box11394_2_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_2_gram12_left 0 0 5 11 (-56902851165595) true).map Grid.toRows)
private def box11394_2_gram13_right : Option (Grid 12) := box11394_2_gram13_rightRows.map Grid.ofRows
private theorem box11394_2_gram13_right_eq : splitChild? row11394Orientation.signs box11394_2_gram12_left 0 0 5 11 (-56902851165595) true = box11394_2_gram13_right := by decide +kernel

private theorem box11394_2_gram14_run : box11394_2_gram13_left.bind (run row11394Orientation.signs 0 0x0) = box11394_2_gram13_left :=
  run_from_zero row11394Orientation.signs 0 box11394_2_gram13_left

private def box11394_2_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_2_gram13_left 0 0 5 10 (56852580433853) false).map Grid.toRows)
private def box11394_2_gram14_left : Option (Grid 12) := box11394_2_gram14_leftRows.map Grid.ofRows
private theorem box11394_2_gram14_left_eq : splitChild? row11394Orientation.signs box11394_2_gram13_left 0 0 5 10 (56852580433853) false = box11394_2_gram14_left := by decide +kernel

private def box11394_2_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_2_gram13_left 0 0 5 10 (56852580433853) true).map Grid.toRows)
private def box11394_2_gram14_right : Option (Grid 12) := box11394_2_gram14_rightRows.map Grid.ofRows
private theorem box11394_2_gram14_right_eq : splitChild? row11394Orientation.signs box11394_2_gram13_left 0 0 5 10 (56852580433853) true = box11394_2_gram14_right := by decide +kernel

private theorem box11394_2_gram15_run : box11394_2_gram14_left.bind (run row11394Orientation.signs 0 0x0) = box11394_2_gram14_left :=
  run_from_zero row11394Orientation.signs 0 box11394_2_gram14_left

private def box11394_2_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_2_gram14_left 0 0 5 11 (-77477511786449) false).map Grid.toRows)
private def box11394_2_gram15_left : Option (Grid 12) := box11394_2_gram15_leftRows.map Grid.ofRows
private theorem box11394_2_gram15_left_eq : splitChild? row11394Orientation.signs box11394_2_gram14_left 0 0 5 11 (-77477511786449) false = box11394_2_gram15_left := by decide +kernel

private def box11394_2_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_2_gram14_left 0 0 5 11 (-77477511786449) true).map Grid.toRows)
private def box11394_2_gram15_right : Option (Grid 12) := box11394_2_gram15_rightRows.map Grid.ofRows
private theorem box11394_2_gram15_right_eq : splitChild? row11394Orientation.signs box11394_2_gram14_left 0 0 5 11 (-77477511786449) true = box11394_2_gram15_right := by decide +kernel

private def box11394_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_2_gram15_left.bind (run row11394Orientation.signs 2 0x65ba74b5))).map Grid.toRows)
private def box11394_2_gram16_run0 : Option (Grid 12) := box11394_2_gram16_run0Rows.map Grid.ofRows
private theorem box11394_2_gram16_run0_eq : (box11394_2_gram15_left.bind (run row11394Orientation.signs 2 0x65ba74b5)) = box11394_2_gram16_run0 := by decide +kernel

private theorem box11394_2_gram16_run : box11394_2_gram15_left.bind (run row11394Orientation.signs 2 0x65ba74b5) = box11394_2_gram16_run0 :=
  box11394_2_gram16_run0_eq

private def box11394_2_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_2_gram16_run0 0 0 5 10 (36303055178869) false).map Grid.toRows)
private def box11394_2_gram16_left : Option (Grid 12) := box11394_2_gram16_leftRows.map Grid.ofRows
private theorem box11394_2_gram16_left_eq : splitChild? row11394Orientation.signs box11394_2_gram16_run0 0 0 5 10 (36303055178869) false = box11394_2_gram16_left := by decide +kernel

private def box11394_2_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_2_gram16_run0 0 0 5 10 (36303055178869) true).map Grid.toRows)
private def box11394_2_gram16_right : Option (Grid 12) := box11394_2_gram16_rightRows.map Grid.ofRows
private theorem box11394_2_gram16_right_eq : splitChild? row11394Orientation.signs box11394_2_gram16_run0 0 0 5 10 (36303055178869) true = box11394_2_gram16_right := by decide +kernel

private def box11394_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_2_gram16_left.bind (run row11394Orientation.signs 13 0x958498649564645295ba65ba64baa4b964b9b4a942a786a5a485))).map Grid.toRows)
private def box11394_2_gram17_run0 : Option (Grid 12) := box11394_2_gram17_run0Rows.map Grid.ofRows
private theorem box11394_2_gram17_run0_eq : (box11394_2_gram16_left.bind (run row11394Orientation.signs 13 0x958498649564645295ba65ba64baa4b964b9b4a942a786a5a485)) = box11394_2_gram17_run0 := by decide +kernel

private theorem box11394_2_gram17_run : box11394_2_gram16_left.bind (run row11394Orientation.signs 13 0x958498649564645295ba65ba64baa4b964b9b4a942a786a5a485) = box11394_2_gram17_run0 :=
  box11394_2_gram17_run0_eq

def box11394_2_gram17 : Tree 12 := .close 13 0x958498649564645295ba65ba64baa4b964b9b4a942a786a5a485
private theorem box11394_2_gram17_checked : box11394_2_gram17.checkToFrom row11394Orientation.signs (fun _ => false) box11394_2_gram16_left = true :=
  Tree.checkToFrom_close_eq box11394_2_gram17_run (by decide +kernel)

private def box11394_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_2_gram16_right.bind (run row11394Orientation.signs 21 0x749664757465769497647692645292ba42a797b574b576a5b2a592a5b4956475a265925495ba65ba42a7))).map Grid.toRows)
private def box11394_2_gram18_run0 : Option (Grid 12) := box11394_2_gram18_run0Rows.map Grid.ofRows
private theorem box11394_2_gram18_run0_eq : (box11394_2_gram16_right.bind (run row11394Orientation.signs 21 0x749664757465769497647692645292ba42a797b574b576a5b2a592a5b4956475a265925495ba65ba42a7)) = box11394_2_gram18_run0 := by decide +kernel

private theorem box11394_2_gram18_run : box11394_2_gram16_right.bind (run row11394Orientation.signs 21 0x749664757465769497647692645292ba42a797b574b576a5b2a592a5b4956475a265925495ba65ba42a7) = box11394_2_gram18_run0 :=
  box11394_2_gram18_run0_eq

def box11394_2_gram18 : Tree 12 := .close 21 0x749664757465769497647692645292ba42a797b574b576a5b2a592a5b4956475a265925495ba65ba42a7
private theorem box11394_2_gram18_checked : box11394_2_gram18.checkToFrom row11394Orientation.signs (fun _ => false) box11394_2_gram16_right = true :=
  Tree.checkToFrom_close_eq box11394_2_gram18_run (by decide +kernel)

def box11394_2_gram16 : Tree 12 := .split 2 0x65ba74b5 5 10 (36303055178869) box11394_2_gram17 box11394_2_gram18
private theorem box11394_2_gram16_checked : box11394_2_gram16.checkToFrom row11394Orientation.signs (fun _ => false) box11394_2_gram15_left = true :=
  Tree.checkToFrom_split_eq box11394_2_gram16_run box11394_2_gram16_left_eq box11394_2_gram16_right_eq box11394_2_gram17_checked box11394_2_gram18_checked

private def box11394_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_2_gram15_right.bind (run row11394Orientation.signs 2 0x95ba65ba))).map Grid.toRows)
private def box11394_2_gram19_run0 : Option (Grid 12) := box11394_2_gram19_run0Rows.map Grid.ofRows
private theorem box11394_2_gram19_run0_eq : (box11394_2_gram15_right.bind (run row11394Orientation.signs 2 0x95ba65ba)) = box11394_2_gram19_run0 := by decide +kernel

private theorem box11394_2_gram19_run : box11394_2_gram15_right.bind (run row11394Orientation.signs 2 0x95ba65ba) = box11394_2_gram19_run0 :=
  box11394_2_gram19_run0_eq

private def box11394_2_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_2_gram19_run0 0 0 5 10 (36303055178869) false).map Grid.toRows)
private def box11394_2_gram19_left : Option (Grid 12) := box11394_2_gram19_leftRows.map Grid.ofRows
private theorem box11394_2_gram19_left_eq : splitChild? row11394Orientation.signs box11394_2_gram19_run0 0 0 5 10 (36303055178869) false = box11394_2_gram19_left := by decide +kernel

private def box11394_2_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_2_gram19_run0 0 0 5 10 (36303055178869) true).map Grid.toRows)
private def box11394_2_gram19_right : Option (Grid 12) := box11394_2_gram19_rightRows.map Grid.ofRows
private theorem box11394_2_gram19_right_eq : splitChild? row11394Orientation.signs box11394_2_gram19_run0 0 0 5 10 (36303055178869) true = box11394_2_gram19_right := by decide +kernel

private def box11394_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_2_gram19_left.bind (run row11394Orientation.signs 13 0x9864645298ba86ba64baa4b964b942b8b49898a6b8a598a586a5))).map Grid.toRows)
private def box11394_2_gram20_run0 : Option (Grid 12) := box11394_2_gram20_run0Rows.map Grid.ofRows
private theorem box11394_2_gram20_run0_eq : (box11394_2_gram19_left.bind (run row11394Orientation.signs 13 0x9864645298ba86ba64baa4b964b942b8b49898a6b8a598a586a5)) = box11394_2_gram20_run0 := by decide +kernel

private theorem box11394_2_gram20_run : box11394_2_gram19_left.bind (run row11394Orientation.signs 13 0x9864645298ba86ba64baa4b964b942b8b49898a6b8a598a586a5) = box11394_2_gram20_run0 :=
  box11394_2_gram20_run0_eq

def box11394_2_gram20 : Tree 12 := .close 13 0x9864645298ba86ba64baa4b964b942b8b49898a6b8a598a586a5
private theorem box11394_2_gram20_checked : box11394_2_gram20.checkToFrom row11394Orientation.signs (fun _ => false) box11394_2_gram19_left = true :=
  Tree.checkToFrom_close_eq box11394_2_gram20_run (by decide +kernel)

private def box11394_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_2_gram19_right.bind (run row11394Orientation.signs 15 0x96849864645264baa4b942a798a674b564b598a586a5b495a26595ba65ba))).map Grid.toRows)
private def box11394_2_gram21_run0 : Option (Grid 12) := box11394_2_gram21_run0Rows.map Grid.ofRows
private theorem box11394_2_gram21_run0_eq : (box11394_2_gram19_right.bind (run row11394Orientation.signs 15 0x96849864645264baa4b942a798a674b564b598a586a5b495a26595ba65ba)) = box11394_2_gram21_run0 := by decide +kernel

private theorem box11394_2_gram21_run : box11394_2_gram19_right.bind (run row11394Orientation.signs 15 0x96849864645264baa4b942a798a674b564b598a586a5b495a26595ba65ba) = box11394_2_gram21_run0 :=
  box11394_2_gram21_run0_eq

def box11394_2_gram21 : Tree 12 := .close 15 0x96849864645264baa4b942a798a674b564b598a586a5b495a26595ba65ba
private theorem box11394_2_gram21_checked : box11394_2_gram21.checkToFrom row11394Orientation.signs (fun _ => false) box11394_2_gram19_right = true :=
  Tree.checkToFrom_close_eq box11394_2_gram21_run (by decide +kernel)

def box11394_2_gram19 : Tree 12 := .split 2 0x95ba65ba 5 10 (36303055178869) box11394_2_gram20 box11394_2_gram21
private theorem box11394_2_gram19_checked : box11394_2_gram19.checkToFrom row11394Orientation.signs (fun _ => false) box11394_2_gram15_right = true :=
  Tree.checkToFrom_split_eq box11394_2_gram19_run box11394_2_gram19_left_eq box11394_2_gram19_right_eq box11394_2_gram20_checked box11394_2_gram21_checked

def box11394_2_gram15 : Tree 12 := .split 0 0x0 5 11 (-77477511786449) box11394_2_gram16 box11394_2_gram19
private theorem box11394_2_gram15_checked : box11394_2_gram15.checkToFrom row11394Orientation.signs (fun _ => false) box11394_2_gram14_left = true :=
  Tree.checkToFrom_split_eq box11394_2_gram15_run box11394_2_gram15_left_eq box11394_2_gram15_right_eq box11394_2_gram16_checked box11394_2_gram19_checked

private theorem box11394_2_gram22_run : box11394_2_gram14_right.bind (run row11394Orientation.signs 0 0x0) = box11394_2_gram14_right :=
  run_from_zero row11394Orientation.signs 0 box11394_2_gram14_right

private def box11394_2_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_2_gram14_right 0 0 5 11 (-77477511786449) false).map Grid.toRows)
private def box11394_2_gram22_left : Option (Grid 12) := box11394_2_gram22_leftRows.map Grid.ofRows
private theorem box11394_2_gram22_left_eq : splitChild? row11394Orientation.signs box11394_2_gram14_right 0 0 5 11 (-77477511786449) false = box11394_2_gram22_left := by decide +kernel

private def box11394_2_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_2_gram14_right 0 0 5 11 (-77477511786449) true).map Grid.toRows)
private def box11394_2_gram22_right : Option (Grid 12) := box11394_2_gram22_rightRows.map Grid.ofRows
private theorem box11394_2_gram22_right_eq : splitChild? row11394Orientation.signs box11394_2_gram14_right 0 0 5 11 (-77477511786449) true = box11394_2_gram22_right := by decide +kernel

private def box11394_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_2_gram22_left.bind (run row11394Orientation.signs 16 0xb4a9a47532414031432042a7a2b674b5b285b4a982a5a47574b5b4a9a47574b5))).map Grid.toRows)
private def box11394_2_gram23_run0 : Option (Grid 12) := box11394_2_gram23_run0Rows.map Grid.ofRows
private theorem box11394_2_gram23_run0_eq : (box11394_2_gram22_left.bind (run row11394Orientation.signs 16 0xb4a9a47532414031432042a7a2b674b5b285b4a982a5a47574b5b4a9a47574b5)) = box11394_2_gram23_run0 := by decide +kernel

private theorem box11394_2_gram23_run : box11394_2_gram22_left.bind (run row11394Orientation.signs 16 0xb4a9a47532414031432042a7a2b674b5b285b4a982a5a47574b5b4a9a47574b5) = box11394_2_gram23_run0 :=
  box11394_2_gram23_run0_eq

private def box11394_2_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_2_gram23_run0 0 0 5 10 (77402105688837) false).map Grid.toRows)
private def box11394_2_gram23_left : Option (Grid 12) := box11394_2_gram23_leftRows.map Grid.ofRows
private theorem box11394_2_gram23_left_eq : splitChild? row11394Orientation.signs box11394_2_gram23_run0 0 0 5 10 (77402105688837) false = box11394_2_gram23_left := by decide +kernel

private def box11394_2_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_2_gram23_run0 0 0 5 10 (77402105688837) true).map Grid.toRows)
private def box11394_2_gram23_right : Option (Grid 12) := box11394_2_gram23_rightRows.map Grid.ofRows
private theorem box11394_2_gram23_right_eq : splitChild? row11394Orientation.signs box11394_2_gram23_run0 0 0 5 10 (77402105688837) true = box11394_2_gram23_right := by decide +kernel

private def box11394_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_2_gram23_left.bind (run row11394Orientation.signs 25 0x6592956292a7a29797b692b6a296b27676949254645242a7a2b692b697b576a5b285647595ba65baa7b574b5b8a574a582a5))).map Grid.toRows)
private def box11394_2_gram24_run0 : Option (Grid 12) := box11394_2_gram24_run0Rows.map Grid.ofRows
private theorem box11394_2_gram24_run0_eq : (box11394_2_gram23_left.bind (run row11394Orientation.signs 25 0x6592956292a7a29797b692b6a296b27676949254645242a7a2b692b697b576a5b285647595ba65baa7b574b5b8a574a582a5)) = box11394_2_gram24_run0 := by decide +kernel

private theorem box11394_2_gram24_run : box11394_2_gram23_left.bind (run row11394Orientation.signs 25 0x6592956292a7a29797b692b6a296b27676949254645242a7a2b692b697b576a5b285647595ba65baa7b574b5b8a574a582a5) = box11394_2_gram24_run0 :=
  box11394_2_gram24_run0_eq

def box11394_2_gram24 : Tree 12 := .close 25 0x6592956292a7a29797b692b6a296b27676949254645242a7a2b692b697b576a5b285647595ba65baa7b574b5b8a574a582a5
private theorem box11394_2_gram24_checked : box11394_2_gram24.checkToFrom row11394Orientation.signs (fun _ => false) box11394_2_gram23_left = true :=
  Tree.checkToFrom_close_eq box11394_2_gram24_run (by decide +kernel)

private def box11394_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_2_gram23_right.bind (run row11394Orientation.signs 32 0x10959165906551b465949564b15490546054b482b182b1726172645261525042827140318721402121304320321095ba65ba64baa4b9b4a964a921b842a751a7a2b6b2a6a7b5a2b5b8a587a5b4a574a582a5b1a5a475b1548143a172403121304320))).map Grid.toRows)
private def box11394_2_gram25_run0 : Option (Grid 12) := box11394_2_gram25_run0Rows.map Grid.ofRows
private theorem box11394_2_gram25_run0_eq : (box11394_2_gram23_right.bind (run row11394Orientation.signs 32 0x10959165906551b465949564b15490546054b482b182b1726172645261525042827140318721402121304320321095ba65ba64baa4b9b4a964a921b842a751a7a2b6b2a6a7b5a2b5b8a587a5b4a574a582a5b1a5a475b1548143a172403121304320)) = box11394_2_gram25_run0 := by decide +kernel

private def box11394_2_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_2_gram25_run0.bind (run row11394Orientation.signs 17 0x10959165906551b465949564b15490546054b482b182b17261726452615250428271))).map Grid.toRows)
private def box11394_2_gram25_run32 : Option (Grid 12) := box11394_2_gram25_run32Rows.map Grid.ofRows
private theorem box11394_2_gram25_run32_eq : (box11394_2_gram25_run0.bind (run row11394Orientation.signs 17 0x10959165906551b465949564b15490546054b482b182b17261726452615250428271)) = box11394_2_gram25_run32 := by decide +kernel

private theorem box11394_2_gram25_run : box11394_2_gram23_right.bind (run row11394Orientation.signs 49 0x10959165906551b465949564b15490546054b482b182b1726172645261525042827140318721402121304320321095ba65ba64baa4b9b4a964a921b842a751a7a2b6b2a6a7b5a2b5b8a587a5b4a574a582a5b1a5a475b1548143a172403121304320) = box11394_2_gram25_run32 :=
  run_from_eq row11394Orientation.signs 32 17 0x10959165906551b465949564b15490546054b482b182b1726172645261525042827140318721402121304320321095ba65ba64baa4b9b4a964a921b842a751a7a2b6b2a6a7b5a2b5b8a587a5b4a574a582a5b1a5a475b1548143a172403121304320 box11394_2_gram25_run0_eq (box11394_2_gram25_run32_eq)

def box11394_2_gram25 : Tree 12 := .close 49 0x10959165906551b465949564b15490546054b482b182b1726172645261525042827140318721402121304320321095ba65ba64baa4b9b4a964a921b842a751a7a2b6b2a6a7b5a2b5b8a587a5b4a574a582a5b1a5a475b1548143a172403121304320
private theorem box11394_2_gram25_checked : box11394_2_gram25.checkToFrom row11394Orientation.signs (fun _ => false) box11394_2_gram23_right = true :=
  Tree.checkToFrom_close_eq box11394_2_gram25_run (by decide +kernel)

def box11394_2_gram23 : Tree 12 := .split 16 0xb4a9a47532414031432042a7a2b674b5b285b4a982a5a47574b5b4a9a47574b5 5 10 (77402105688837) box11394_2_gram24 box11394_2_gram25
private theorem box11394_2_gram23_checked : box11394_2_gram23.checkToFrom row11394Orientation.signs (fun _ => false) box11394_2_gram22_left = true :=
  Tree.checkToFrom_split_eq box11394_2_gram23_run box11394_2_gram23_left_eq box11394_2_gram23_right_eq box11394_2_gram24_checked box11394_2_gram25_checked

private def box11394_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_2_gram22_right.bind (run row11394Orientation.signs 2 0x74b582b5))).map Grid.toRows)
private def box11394_2_gram26_run0 : Option (Grid 12) := box11394_2_gram26_run0Rows.map Grid.ofRows
private theorem box11394_2_gram26_run0_eq : (box11394_2_gram22_right.bind (run row11394Orientation.signs 2 0x74b582b5)) = box11394_2_gram26_run0 := by decide +kernel

private theorem box11394_2_gram26_run : box11394_2_gram22_right.bind (run row11394Orientation.signs 2 0x74b582b5) = box11394_2_gram26_run0 :=
  box11394_2_gram26_run0_eq

private def box11394_2_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_2_gram26_run0 0 0 5 10 (77402105688837) false).map Grid.toRows)
private def box11394_2_gram26_left : Option (Grid 12) := box11394_2_gram26_leftRows.map Grid.ofRows
private theorem box11394_2_gram26_left_eq : splitChild? row11394Orientation.signs box11394_2_gram26_run0 0 0 5 10 (77402105688837) false = box11394_2_gram26_left := by decide +kernel

private def box11394_2_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_2_gram26_run0 0 0 5 10 (77402105688837) true).map Grid.toRows)
private def box11394_2_gram26_right : Option (Grid 12) := box11394_2_gram26_rightRows.map Grid.ofRows
private theorem box11394_2_gram26_right_eq : splitChild? row11394Orientation.signs box11394_2_gram26_run0 0 0 5 10 (77402105688837) true = box11394_2_gram26_right := by decide +kernel

private def box11394_2_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_2_gram26_left.bind (run row11394Orientation.signs 27 0xb496b476b47564757465769497647692645292ba76b942b8b27697b574b564b576a592a582a5b495a265925495ba65ba42b8b8a582a5))).map Grid.toRows)
private def box11394_2_gram27_run0 : Option (Grid 12) := box11394_2_gram27_run0Rows.map Grid.ofRows
private theorem box11394_2_gram27_run0_eq : (box11394_2_gram26_left.bind (run row11394Orientation.signs 27 0xb496b476b47564757465769497647692645292ba76b942b8b27697b574b564b576a592a582a5b495a265925495ba65ba42b8b8a582a5)) = box11394_2_gram27_run0 := by decide +kernel

private theorem box11394_2_gram27_run : box11394_2_gram26_left.bind (run row11394Orientation.signs 27 0xb496b476b47564757465769497647692645292ba76b942b8b27697b574b564b576a592a582a5b495a265925495ba65ba42b8b8a582a5) = box11394_2_gram27_run0 :=
  box11394_2_gram27_run0_eq

def box11394_2_gram27 : Tree 12 := .close 27 0xb496b476b47564757465769497647692645292ba76b942b8b27697b574b564b576a592a582a5b495a265925495ba65ba42b8b8a582a5
private theorem box11394_2_gram27_checked : box11394_2_gram27.checkToFrom row11394Orientation.signs (fun _ => false) box11394_2_gram26_left = true :=
  Tree.checkToFrom_close_eq box11394_2_gram27_run (by decide +kernel)

private def box11394_2_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_2_gram26_right.bind (run row11394Orientation.signs 27 0x92a8a297a2968296928682a592859254986242b8a2b6b29682a5925442b8a2b6b28698b597b586a5928595ba65bab4a9b8a582a5a475))).map Grid.toRows)
private def box11394_2_gram28_run0 : Option (Grid 12) := box11394_2_gram28_run0Rows.map Grid.ofRows
private theorem box11394_2_gram28_run0_eq : (box11394_2_gram26_right.bind (run row11394Orientation.signs 27 0x92a8a297a2968296928682a592859254986242b8a2b6b29682a5925442b8a2b6b28698b597b586a5928595ba65bab4a9b8a582a5a475)) = box11394_2_gram28_run0 := by decide +kernel

private theorem box11394_2_gram28_run : box11394_2_gram26_right.bind (run row11394Orientation.signs 27 0x92a8a297a2968296928682a592859254986242b8a2b6b29682a5925442b8a2b6b28698b597b586a5928595ba65bab4a9b8a582a5a475) = box11394_2_gram28_run0 :=
  box11394_2_gram28_run0_eq

def box11394_2_gram28 : Tree 12 := .close 27 0x92a8a297a2968296928682a592859254986242b8a2b6b29682a5925442b8a2b6b28698b597b586a5928595ba65bab4a9b8a582a5a475
private theorem box11394_2_gram28_checked : box11394_2_gram28.checkToFrom row11394Orientation.signs (fun _ => false) box11394_2_gram26_right = true :=
  Tree.checkToFrom_close_eq box11394_2_gram28_run (by decide +kernel)

def box11394_2_gram26 : Tree 12 := .split 2 0x74b582b5 5 10 (77402105688837) box11394_2_gram27 box11394_2_gram28
private theorem box11394_2_gram26_checked : box11394_2_gram26.checkToFrom row11394Orientation.signs (fun _ => false) box11394_2_gram22_right = true :=
  Tree.checkToFrom_split_eq box11394_2_gram26_run box11394_2_gram26_left_eq box11394_2_gram26_right_eq box11394_2_gram27_checked box11394_2_gram28_checked

def box11394_2_gram22 : Tree 12 := .split 0 0x0 5 11 (-77477511786449) box11394_2_gram23 box11394_2_gram26
private theorem box11394_2_gram22_checked : box11394_2_gram22.checkToFrom row11394Orientation.signs (fun _ => false) box11394_2_gram14_right = true :=
  Tree.checkToFrom_split_eq box11394_2_gram22_run box11394_2_gram22_left_eq box11394_2_gram22_right_eq box11394_2_gram23_checked box11394_2_gram26_checked

def box11394_2_gram14 : Tree 12 := .split 0 0x0 5 10 (56852580433853) box11394_2_gram15 box11394_2_gram22
private theorem box11394_2_gram14_checked : box11394_2_gram14.checkToFrom row11394Orientation.signs (fun _ => false) box11394_2_gram13_left = true :=
  Tree.checkToFrom_split_eq box11394_2_gram14_run box11394_2_gram14_left_eq box11394_2_gram14_right_eq box11394_2_gram15_checked box11394_2_gram22_checked

private def box11394_2_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_2_gram13_right.bind (run row11394Orientation.signs 1 0x74b5))).map Grid.toRows)
private def box11394_2_gram29_run0 : Option (Grid 12) := box11394_2_gram29_run0Rows.map Grid.ofRows
private theorem box11394_2_gram29_run0_eq : (box11394_2_gram13_right.bind (run row11394Orientation.signs 1 0x74b5)) = box11394_2_gram29_run0 := by decide +kernel

private theorem box11394_2_gram29_run : box11394_2_gram13_right.bind (run row11394Orientation.signs 1 0x74b5) = box11394_2_gram29_run0 :=
  box11394_2_gram29_run0_eq

private def box11394_2_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_2_gram29_run0 0 0 5 10 (56852580433853) false).map Grid.toRows)
private def box11394_2_gram29_left : Option (Grid 12) := box11394_2_gram29_leftRows.map Grid.ofRows
private theorem box11394_2_gram29_left_eq : splitChild? row11394Orientation.signs box11394_2_gram29_run0 0 0 5 10 (56852580433853) false = box11394_2_gram29_left := by decide +kernel

private def box11394_2_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_2_gram29_run0 0 0 5 10 (56852580433853) true).map Grid.toRows)
private def box11394_2_gram29_right : Option (Grid 12) := box11394_2_gram29_rightRows.map Grid.ofRows
private theorem box11394_2_gram29_right_eq : splitChild? row11394Orientation.signs box11394_2_gram29_run0 0 0 5 10 (56852580433853) true = box11394_2_gram29_right := by decide +kernel

private def box11394_2_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_2_gram29_left.bind (run row11394Orientation.signs 32 0x43a2a3924392937297629342324193212130932043209120321092baa4b9b4a993b742a721a7b2a6a2967296a276927674a592549054b372506292ba76b9a4b9b4a942a792a6a27697b5a4b5749595b46084645264ba76b9a4b964b942b8b49898a6b27698b597b586a565a2765295ba65ba))).map Grid.toRows)
private def box11394_2_gram30_run0 : Option (Grid 12) := box11394_2_gram30_run0Rows.map Grid.ofRows
private theorem box11394_2_gram30_run0_eq : (box11394_2_gram29_left.bind (run row11394Orientation.signs 32 0x43a2a3924392937297629342324193212130932043209120321092baa4b9b4a993b742a721a7b2a6a2967296a276927674a592549054b372506292ba76b9a4b9b4a942a792a6a27697b5a4b5749595b46084645264ba76b9a4b964b942b8b49898a6b27698b597b586a565a2765295ba65ba)) = box11394_2_gram30_run0 := by decide +kernel

private def box11394_2_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_2_gram30_run0.bind (run row11394Orientation.signs 25 0x43a2a3924392937297629342324193212130932043209120321092baa4b9b4a993b742a721a7b2a6a2967296a276927674a5))).map Grid.toRows)
private def box11394_2_gram30_run32 : Option (Grid 12) := box11394_2_gram30_run32Rows.map Grid.ofRows
private theorem box11394_2_gram30_run32_eq : (box11394_2_gram30_run0.bind (run row11394Orientation.signs 25 0x43a2a3924392937297629342324193212130932043209120321092baa4b9b4a993b742a721a7b2a6a2967296a276927674a5)) = box11394_2_gram30_run32 := by decide +kernel

private theorem box11394_2_gram30_run : box11394_2_gram29_left.bind (run row11394Orientation.signs 57 0x43a2a3924392937297629342324193212130932043209120321092baa4b9b4a993b742a721a7b2a6a2967296a276927674a592549054b372506292ba76b9a4b9b4a942a792a6a27697b5a4b5749595b46084645264ba76b9a4b964b942b8b49898a6b27698b597b586a565a2765295ba65ba) = box11394_2_gram30_run32 :=
  run_from_eq row11394Orientation.signs 32 25 0x43a2a3924392937297629342324193212130932043209120321092baa4b9b4a993b742a721a7b2a6a2967296a276927674a592549054b372506292ba76b9a4b9b4a942a792a6a27697b5a4b5749595b46084645264ba76b9a4b964b942b8b49898a6b27698b597b586a565a2765295ba65ba box11394_2_gram30_run0_eq (box11394_2_gram30_run32_eq)

def box11394_2_gram30 : Tree 12 := .close 57 0x43a2a3924392937297629342324193212130932043209120321092baa4b9b4a993b742a721a7b2a6a2967296a276927674a592549054b372506292ba76b9a4b9b4a942a792a6a27697b5a4b5749595b46084645264ba76b9a4b964b942b8b49898a6b27698b597b586a565a2765295ba65ba
private theorem box11394_2_gram30_checked : box11394_2_gram30.checkToFrom row11394Orientation.signs (fun _ => false) box11394_2_gram29_left = true :=
  Tree.checkToFrom_close_eq box11394_2_gram30_run (by decide +kernel)

private def box11394_2_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_2_gram29_right.bind (run row11394Orientation.signs 4 0xb276765295ba65ba))).map Grid.toRows)
private def box11394_2_gram31_run0 : Option (Grid 12) := box11394_2_gram31_run0Rows.map Grid.ofRows
private theorem box11394_2_gram31_run0_eq : (box11394_2_gram29_right.bind (run row11394Orientation.signs 4 0xb276765295ba65ba)) = box11394_2_gram31_run0 := by decide +kernel

private theorem box11394_2_gram31_run : box11394_2_gram29_right.bind (run row11394Orientation.signs 4 0xb276765295ba65ba) = box11394_2_gram31_run0 :=
  box11394_2_gram31_run0_eq

private def box11394_2_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_2_gram31_run0 0 0 5 11 (-36328190544741) false).map Grid.toRows)
private def box11394_2_gram31_left : Option (Grid 12) := box11394_2_gram31_leftRows.map Grid.ofRows
private theorem box11394_2_gram31_left_eq : splitChild? row11394Orientation.signs box11394_2_gram31_run0 0 0 5 11 (-36328190544741) false = box11394_2_gram31_left := by decide +kernel

private def box11394_2_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_2_gram31_run0 0 0 5 11 (-36328190544741) true).map Grid.toRows)
private def box11394_2_gram31_right : Option (Grid 12) := box11394_2_gram31_rightRows.map Grid.ofRows
private theorem box11394_2_gram31_right_eq : splitChild? row11394Orientation.signs box11394_2_gram31_run0 0 0 5 11 (-36328190544741) true = box11394_2_gram31_right := by decide +kernel

private def box11394_2_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_2_gram31_left.bind (run row11394Orientation.signs 5 0x8271a2b6b27687b576b5))).map Grid.toRows)
private def box11394_2_gram32_run0 : Option (Grid 12) := box11394_2_gram32_run0Rows.map Grid.ofRows
private theorem box11394_2_gram32_run0_eq : (box11394_2_gram31_left.bind (run row11394Orientation.signs 5 0x8271a2b6b27687b576b5)) = box11394_2_gram32_run0 := by decide +kernel

private theorem box11394_2_gram32_run : box11394_2_gram31_left.bind (run row11394Orientation.signs 5 0x8271a2b6b27687b576b5) = box11394_2_gram32_run0 :=
  box11394_2_gram32_run0_eq

private def box11394_2_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_2_gram32_run0 0 0 5 10 (77402105688837) false).map Grid.toRows)
private def box11394_2_gram32_left : Option (Grid 12) := box11394_2_gram32_leftRows.map Grid.ofRows
private theorem box11394_2_gram32_left_eq : splitChild? row11394Orientation.signs box11394_2_gram32_run0 0 0 5 10 (77402105688837) false = box11394_2_gram32_left := by decide +kernel

private def box11394_2_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_2_gram32_run0 0 0 5 10 (77402105688837) true).map Grid.toRows)
private def box11394_2_gram32_right : Option (Grid 12) := box11394_2_gram32_rightRows.map Grid.ofRows
private theorem box11394_2_gram32_right_eq : splitChild? row11394Orientation.signs box11394_2_gram32_run0 0 0 5 10 (77402105688837) true = box11394_2_gram32_right := by decide +kernel

private def box11394_2_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_2_gram32_left.bind (run row11394Orientation.signs 22 0x70657694976476929762645264ba92ba42b874b564b576a592a582a5b495a2659754925495ba65ba42b882a5))).map Grid.toRows)
private def box11394_2_gram33_run0 : Option (Grid 12) := box11394_2_gram33_run0Rows.map Grid.ofRows
private theorem box11394_2_gram33_run0_eq : (box11394_2_gram32_left.bind (run row11394Orientation.signs 22 0x70657694976476929762645264ba92ba42b874b564b576a592a582a5b495a2659754925495ba65ba42b882a5)) = box11394_2_gram33_run0 := by decide +kernel

private theorem box11394_2_gram33_run : box11394_2_gram32_left.bind (run row11394Orientation.signs 22 0x70657694976476929762645264ba92ba42b874b564b576a592a582a5b495a2659754925495ba65ba42b882a5) = box11394_2_gram33_run0 :=
  box11394_2_gram33_run0_eq

def box11394_2_gram33 : Tree 12 := .close 22 0x70657694976476929762645264ba92ba42b874b564b576a592a582a5b495a2659754925495ba65ba42b882a5
private theorem box11394_2_gram33_checked : box11394_2_gram33.checkToFrom row11394Orientation.signs (fun _ => false) box11394_2_gram32_left = true :=
  Tree.checkToFrom_close_eq box11394_2_gram33_run (by decide +kernel)

private def box11394_2_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_2_gram32_right.bind (run row11394Orientation.signs 17 0x965292baa2b9b2a992b8b296a29698b582a59285a265925495ba65ba42b8b8a582a5))).map Grid.toRows)
private def box11394_2_gram34_run0 : Option (Grid 12) := box11394_2_gram34_run0Rows.map Grid.ofRows
private theorem box11394_2_gram34_run0_eq : (box11394_2_gram32_right.bind (run row11394Orientation.signs 17 0x965292baa2b9b2a992b8b296a29698b582a59285a265925495ba65ba42b8b8a582a5)) = box11394_2_gram34_run0 := by decide +kernel

private theorem box11394_2_gram34_run : box11394_2_gram32_right.bind (run row11394Orientation.signs 17 0x965292baa2b9b2a992b8b296a29698b582a59285a265925495ba65ba42b8b8a582a5) = box11394_2_gram34_run0 :=
  box11394_2_gram34_run0_eq

def box11394_2_gram34 : Tree 12 := .close 17 0x965292baa2b9b2a992b8b296a29698b582a59285a265925495ba65ba42b8b8a582a5
private theorem box11394_2_gram34_checked : box11394_2_gram34.checkToFrom row11394Orientation.signs (fun _ => false) box11394_2_gram32_right = true :=
  Tree.checkToFrom_close_eq box11394_2_gram34_run (by decide +kernel)

def box11394_2_gram32 : Tree 12 := .split 5 0x8271a2b6b27687b576b5 5 10 (77402105688837) box11394_2_gram33 box11394_2_gram34
private theorem box11394_2_gram32_checked : box11394_2_gram32.checkToFrom row11394Orientation.signs (fun _ => false) box11394_2_gram31_left = true :=
  Tree.checkToFrom_split_eq box11394_2_gram32_run box11394_2_gram32_left_eq box11394_2_gram32_right_eq box11394_2_gram33_checked box11394_2_gram34_checked

private def box11394_2_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_2_gram31_right.bind (run row11394Orientation.signs 23 0xb2a6b296a296927697b5b285925482712130321095ba92ba76b942b892b721a7a2b6b27697b587b576b582b5b275))).map Grid.toRows)
private def box11394_2_gram35_run0 : Option (Grid 12) := box11394_2_gram35_run0Rows.map Grid.ofRows
private theorem box11394_2_gram35_run0_eq : (box11394_2_gram31_right.bind (run row11394Orientation.signs 23 0xb2a6b296a296927697b5b285925482712130321095ba92ba76b942b892b721a7a2b6b27697b587b576b582b5b275)) = box11394_2_gram35_run0 := by decide +kernel

private theorem box11394_2_gram35_run : box11394_2_gram31_right.bind (run row11394Orientation.signs 23 0xb2a6b296a296927697b5b285925482712130321095ba92ba76b942b892b721a7a2b6b27697b587b576b582b5b275) = box11394_2_gram35_run0 :=
  box11394_2_gram35_run0_eq

def box11394_2_gram35 : Tree 12 := .close 23 0xb2a6b296a296927697b5b285925482712130321095ba92ba76b942b892b721a7a2b6b27697b587b576b582b5b275
private theorem box11394_2_gram35_checked : box11394_2_gram35.checkToFrom row11394Orientation.signs (fun _ => false) box11394_2_gram31_right = true :=
  Tree.checkToFrom_close_eq box11394_2_gram35_run (by decide +kernel)

def box11394_2_gram31 : Tree 12 := .split 4 0xb276765295ba65ba 5 11 (-36328190544741) box11394_2_gram32 box11394_2_gram35
private theorem box11394_2_gram31_checked : box11394_2_gram31.checkToFrom row11394Orientation.signs (fun _ => false) box11394_2_gram29_right = true :=
  Tree.checkToFrom_split_eq box11394_2_gram31_run box11394_2_gram31_left_eq box11394_2_gram31_right_eq box11394_2_gram32_checked box11394_2_gram35_checked

def box11394_2_gram29 : Tree 12 := .split 1 0x74b5 5 10 (56852580433853) box11394_2_gram30 box11394_2_gram31
private theorem box11394_2_gram29_checked : box11394_2_gram29.checkToFrom row11394Orientation.signs (fun _ => false) box11394_2_gram13_right = true :=
  Tree.checkToFrom_split_eq box11394_2_gram29_run box11394_2_gram29_left_eq box11394_2_gram29_right_eq box11394_2_gram30_checked box11394_2_gram31_checked

def box11394_2_gram13 : Tree 12 := .split 0 0x0 5 11 (-56902851165595) box11394_2_gram14 box11394_2_gram29
private theorem box11394_2_gram13_checked : box11394_2_gram13.checkToFrom row11394Orientation.signs (fun _ => false) box11394_2_gram12_left = true :=
  Tree.checkToFrom_split_eq box11394_2_gram13_run box11394_2_gram13_left_eq box11394_2_gram13_right_eq box11394_2_gram14_checked box11394_2_gram29_checked

private def box11394_2_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_2_gram12_right.bind (run row11394Orientation.signs 2 0x74a582a5))).map Grid.toRows)
private def box11394_2_gram36_run0 : Option (Grid 12) := box11394_2_gram36_run0Rows.map Grid.ofRows
private theorem box11394_2_gram36_run0_eq : (box11394_2_gram12_right.bind (run row11394Orientation.signs 2 0x74a582a5)) = box11394_2_gram36_run0 := by decide +kernel

private theorem box11394_2_gram36_run : box11394_2_gram12_right.bind (run row11394Orientation.signs 2 0x74a582a5) = box11394_2_gram36_run0 :=
  box11394_2_gram36_run0_eq

private def box11394_2_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_2_gram36_run0 0 0 5 11 (-56902851165595) false).map Grid.toRows)
private def box11394_2_gram36_left : Option (Grid 12) := box11394_2_gram36_leftRows.map Grid.ofRows
private theorem box11394_2_gram36_left_eq : splitChild? row11394Orientation.signs box11394_2_gram36_run0 0 0 5 11 (-56902851165595) false = box11394_2_gram36_left := by decide +kernel

private def box11394_2_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_2_gram36_run0 0 0 5 11 (-56902851165595) true).map Grid.toRows)
private def box11394_2_gram36_right : Option (Grid 12) := box11394_2_gram36_rightRows.map Grid.ofRows
private theorem box11394_2_gram36_right_eq : splitChild? row11394Orientation.signs box11394_2_gram36_run0 0 0 5 11 (-56902851165595) true = box11394_2_gram36_right := by decide +kernel

private def box11394_2_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_2_gram36_left.bind (run row11394Orientation.signs 32 0xa2858243324121304320321021b8a2b6b2a642b5b4a582a5b1948143a571403121304320b4a942a7a2b6b2a674b5b1a591a4a172324140314320a4b9b4a942b8a2b6b2a6a4b5a2b5b4a5))).map Grid.toRows)
private def box11394_2_gram37_run0 : Option (Grid 12) := box11394_2_gram37_run0Rows.map Grid.ofRows
private theorem box11394_2_gram37_run0_eq : (box11394_2_gram36_left.bind (run row11394Orientation.signs 32 0xa2858243324121304320321021b8a2b6b2a642b5b4a582a5b1948143a571403121304320b4a942a7a2b6b2a674b5b1a591a4a172324140314320a4b9b4a942b8a2b6b2a6a4b5a2b5b4a5)) = box11394_2_gram37_run0 := by decide +kernel

private def box11394_2_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_2_gram37_run0.bind (run row11394Orientation.signs 5 0xa2858243324121304320))).map Grid.toRows)
private def box11394_2_gram37_run32 : Option (Grid 12) := box11394_2_gram37_run32Rows.map Grid.ofRows
private theorem box11394_2_gram37_run32_eq : (box11394_2_gram37_run0.bind (run row11394Orientation.signs 5 0xa2858243324121304320)) = box11394_2_gram37_run32 := by decide +kernel

private theorem box11394_2_gram37_run : box11394_2_gram36_left.bind (run row11394Orientation.signs 37 0xa2858243324121304320321021b8a2b6b2a642b5b4a582a5b1948143a571403121304320b4a942a7a2b6b2a674b5b1a591a4a172324140314320a4b9b4a942b8a2b6b2a6a4b5a2b5b4a5) = box11394_2_gram37_run32 :=
  run_from_eq row11394Orientation.signs 32 5 0xa2858243324121304320321021b8a2b6b2a642b5b4a582a5b1948143a571403121304320b4a942a7a2b6b2a674b5b1a591a4a172324140314320a4b9b4a942b8a2b6b2a6a4b5a2b5b4a5 box11394_2_gram37_run0_eq (box11394_2_gram37_run32_eq)

def box11394_2_gram37 : Tree 12 := .close 37 0xa2858243324121304320321021b8a2b6b2a642b5b4a582a5b1948143a571403121304320b4a942a7a2b6b2a674b5b1a591a4a172324140314320a4b9b4a942b8a2b6b2a6a4b5a2b5b4a5
private theorem box11394_2_gram37_checked : box11394_2_gram37.checkToFrom row11394Orientation.signs (fun _ => false) box11394_2_gram36_left = true :=
  Tree.checkToFrom_close_eq box11394_2_gram37_run (by decide +kernel)

private theorem box11394_2_gram38_run : box11394_2_gram36_right.bind (run row11394Orientation.signs 0 0x0) = box11394_2_gram36_right :=
  run_from_zero row11394Orientation.signs 0 box11394_2_gram36_right

private def box11394_2_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_2_gram36_right 0 0 5 10 (139050681453789) false).map Grid.toRows)
private def box11394_2_gram38_left : Option (Grid 12) := box11394_2_gram38_leftRows.map Grid.ofRows
private theorem box11394_2_gram38_left_eq : splitChild? row11394Orientation.signs box11394_2_gram36_right 0 0 5 10 (139050681453789) false = box11394_2_gram38_left := by decide +kernel

private def box11394_2_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_2_gram36_right 0 0 5 10 (139050681453789) true).map Grid.toRows)
private def box11394_2_gram38_right : Option (Grid 12) := box11394_2_gram38_rightRows.map Grid.ofRows
private theorem box11394_2_gram38_right_eq : splitChild? row11394Orientation.signs box11394_2_gram36_right 0 0 5 10 (139050681453789) true = box11394_2_gram38_right := by decide +kernel

private def box11394_2_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_2_gram38_left.bind (run row11394Orientation.signs 12 0x4031b175814387524381827151a781438172875265ba82a5))).map Grid.toRows)
private def box11394_2_gram39_run0 : Option (Grid 12) := box11394_2_gram39_run0Rows.map Grid.ofRows
private theorem box11394_2_gram39_run0_eq : (box11394_2_gram38_left.bind (run row11394Orientation.signs 12 0x4031b175814387524381827151a781438172875265ba82a5)) = box11394_2_gram39_run0 := by decide +kernel

private theorem box11394_2_gram39_run : box11394_2_gram38_left.bind (run row11394Orientation.signs 12 0x4031b175814387524381827151a781438172875265ba82a5) = box11394_2_gram39_run0 :=
  box11394_2_gram39_run0_eq

private def box11394_2_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_2_gram39_run0 0 0 5 11 (-36328190544741) false).map Grid.toRows)
private def box11394_2_gram39_left : Option (Grid 12) := box11394_2_gram39_leftRows.map Grid.ofRows
private theorem box11394_2_gram39_left_eq : splitChild? row11394Orientation.signs box11394_2_gram39_run0 0 0 5 11 (-36328190544741) false = box11394_2_gram39_left := by decide +kernel

private def box11394_2_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_2_gram39_run0 0 0 5 11 (-36328190544741) true).map Grid.toRows)
private def box11394_2_gram39_right : Option (Grid 12) := box11394_2_gram39_rightRows.map Grid.ofRows
private theorem box11394_2_gram39_right_eq : splitChild? row11394Orientation.signs box11394_2_gram39_run0 0 0 5 11 (-36328190544741) true = box11394_2_gram39_right := by decide +kernel

private def box11394_2_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_2_gram39_left.bind (run row11394Orientation.signs 32 0x312021b8b2a682a5b1a5a285b1758143a17281728271872121304320321042b821b851a7a2b6b2a682a5b1a5a285a17281728271b4a9a2b6b27687b576b5a4b5))).map Grid.toRows)
private def box11394_2_gram40_run0 : Option (Grid 12) := box11394_2_gram40_run0Rows.map Grid.ofRows
private theorem box11394_2_gram40_run0_eq : (box11394_2_gram39_left.bind (run row11394Orientation.signs 32 0x312021b8b2a682a5b1a5a285b1758143a17281728271872121304320321042b821b851a7a2b6b2a682a5b1a5a285a17281728271b4a9a2b6b27687b576b5a4b5)) = box11394_2_gram40_run0 := by decide +kernel

private theorem box11394_2_gram40_run : box11394_2_gram39_left.bind (run row11394Orientation.signs 32 0x312021b8b2a682a5b1a5a285b1758143a17281728271872121304320321042b821b851a7a2b6b2a682a5b1a5a285a17281728271b4a9a2b6b27687b576b5a4b5) = box11394_2_gram40_run0 :=
  box11394_2_gram40_run0_eq

def box11394_2_gram40 : Tree 12 := .close 32 0x312021b8b2a682a5b1a5a285b1758143a17281728271872121304320321042b821b851a7a2b6b2a682a5b1a5a285a17281728271b4a9a2b6b27687b576b5a4b5
private theorem box11394_2_gram40_checked : box11394_2_gram40.checkToFrom row11394Orientation.signs (fun _ => false) box11394_2_gram39_left = true :=
  Tree.checkToFrom_close_eq box11394_2_gram40_run (by decide +kernel)

private def box11394_2_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_2_gram39_right.bind (run row11394Orientation.signs 9 0xa285827187212130321021a7a2b687b5b275))).map Grid.toRows)
private def box11394_2_gram41_run0 : Option (Grid 12) := box11394_2_gram41_run0Rows.map Grid.ofRows
private theorem box11394_2_gram41_run0_eq : (box11394_2_gram39_right.bind (run row11394Orientation.signs 9 0xa285827187212130321021a7a2b687b5b275)) = box11394_2_gram41_run0 := by decide +kernel

private theorem box11394_2_gram41_run : box11394_2_gram39_right.bind (run row11394Orientation.signs 9 0xa285827187212130321021a7a2b687b5b275) = box11394_2_gram41_run0 :=
  box11394_2_gram41_run0_eq

def box11394_2_gram41 : Tree 12 := .close 9 0xa285827187212130321021a7a2b687b5b275
private theorem box11394_2_gram41_checked : box11394_2_gram41.checkToFrom row11394Orientation.signs (fun _ => false) box11394_2_gram39_right = true :=
  Tree.checkToFrom_close_eq box11394_2_gram41_run (by decide +kernel)

def box11394_2_gram39 : Tree 12 := .split 12 0x4031b175814387524381827151a781438172875265ba82a5 5 11 (-36328190544741) box11394_2_gram40 box11394_2_gram41
private theorem box11394_2_gram39_checked : box11394_2_gram39.checkToFrom row11394Orientation.signs (fun _ => false) box11394_2_gram38_left = true :=
  Tree.checkToFrom_split_eq box11394_2_gram39_run box11394_2_gram39_left_eq box11394_2_gram39_right_eq box11394_2_gram40_checked box11394_2_gram41_checked

private def box11394_2_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_2_gram38_right.bind (run row11394Orientation.signs 6 0x312021a7a2b6b2a6a275a175))).map Grid.toRows)
private def box11394_2_gram42_run0 : Option (Grid 12) := box11394_2_gram42_run0Rows.map Grid.ofRows
private theorem box11394_2_gram42_run0_eq : (box11394_2_gram38_right.bind (run row11394Orientation.signs 6 0x312021a7a2b6b2a6a275a175)) = box11394_2_gram42_run0 := by decide +kernel

private theorem box11394_2_gram42_run : box11394_2_gram38_right.bind (run row11394Orientation.signs 6 0x312021a7a2b6b2a6a275a175) = box11394_2_gram42_run0 :=
  box11394_2_gram42_run0_eq

def box11394_2_gram42 : Tree 12 := .close 6 0x312021a7a2b6b2a6a275a175
private theorem box11394_2_gram42_checked : box11394_2_gram42.checkToFrom row11394Orientation.signs (fun _ => false) box11394_2_gram38_right = true :=
  Tree.checkToFrom_close_eq box11394_2_gram42_run (by decide +kernel)

def box11394_2_gram38 : Tree 12 := .split 0 0x0 5 10 (139050681453789) box11394_2_gram39 box11394_2_gram42
private theorem box11394_2_gram38_checked : box11394_2_gram38.checkToFrom row11394Orientation.signs (fun _ => false) box11394_2_gram36_right = true :=
  Tree.checkToFrom_split_eq box11394_2_gram38_run box11394_2_gram38_left_eq box11394_2_gram38_right_eq box11394_2_gram39_checked box11394_2_gram42_checked

def box11394_2_gram36 : Tree 12 := .split 2 0x74a582a5 5 11 (-56902851165595) box11394_2_gram37 box11394_2_gram38
private theorem box11394_2_gram36_checked : box11394_2_gram36.checkToFrom row11394Orientation.signs (fun _ => false) box11394_2_gram12_right = true :=
  Tree.checkToFrom_split_eq box11394_2_gram36_run box11394_2_gram36_left_eq box11394_2_gram36_right_eq box11394_2_gram37_checked box11394_2_gram38_checked

def box11394_2_gram12 : Tree 12 := .split 0 0x0 5 10 (97951630943821) box11394_2_gram13 box11394_2_gram36
private theorem box11394_2_gram12_checked : box11394_2_gram12.checkToFrom row11394Orientation.signs (fun _ => false) box11394_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box11394_2_gram12_run box11394_2_gram12_left_eq box11394_2_gram12_right_eq box11394_2_gram13_checked box11394_2_gram36_checked

def box11394_2_gram0 : Tree 12 := .split 23 0xb580b4a951a7b084a571a4b9b4a9a17240312130a4b9b4a94381a4b9b4a9a2b6b276a1848143a372b07243813270 5 11 (-98052172407303) box11394_2_gram1 box11394_2_gram12
private theorem box11394_2_gram0_checked : box11394_2_gram0.checkToFrom row11394Orientation.signs (fun _ => false) box11394_2_start = true :=
  Tree.checkToFrom_split_eq box11394_2_gram0_run box11394_2_gram0_left_eq box11394_2_gram0_right_eq box11394_2_gram1_checked box11394_2_gram12_checked

def box11394_2 : CoherenceTree 12 := .box box11394_2_gram0

theorem box11394_2_checked : box11394_2.withAngles row11394Pattern row11394Orientation.signs row11394Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11394Pattern) (s := row11394Orientation.signs) (cuts := row11394Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box11394_2_gram0)
    box11394_2_start_eq box11394_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
