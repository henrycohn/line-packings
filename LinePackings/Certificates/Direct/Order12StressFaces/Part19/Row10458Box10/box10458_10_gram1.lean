module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10458Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10458Box10.Bounds

/-! # Gram checks for row 10458 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box10458_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_10_gram0_left.bind (run row10458Orientation.signs 5 0xa0414380a19898319083))).map Grid.toRows)
private def box10458_10_gram1_run0 : Option (Grid 12) := box10458_10_gram1_run0Rows.map Grid.ofRows
private theorem box10458_10_gram1_run0_eq : (box10458_10_gram0_left.bind (run row10458Orientation.signs 5 0xa0414380a19898319083)) = box10458_10_gram1_run0 := by decide +kernel

private theorem box10458_10_gram1_run : box10458_10_gram0_left.bind (run row10458Orientation.signs 5 0xa0414380a19898319083) = box10458_10_gram1_run0 :=
  box10458_10_gram1_run0_eq

private def box10458_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_10_gram1_run0 0 0 3 9 (-166925020174882) false).map Grid.toRows)
private def box10458_10_gram1_left : Option (Grid 12) := box10458_10_gram1_leftRows.map Grid.ofRows
private theorem box10458_10_gram1_left_eq : splitChild? row10458Orientation.signs box10458_10_gram1_run0 0 0 3 9 (-166925020174882) false = box10458_10_gram1_left := by decide +kernel

private def box10458_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_10_gram1_run0 0 0 3 9 (-166925020174882) true).map Grid.toRows)
private def box10458_10_gram1_right : Option (Grid 12) := box10458_10_gram1_rightRows.map Grid.ofRows
private theorem box10458_10_gram1_right_eq : splitChild? row10458Orientation.signs box10458_10_gram1_run0 0 0 3 9 (-166925020174882) true = box10458_10_gram1_right := by decide +kernel

private def box10458_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_10_gram1_left.bind (run row10458Orientation.signs 1 0x9831))).map Grid.toRows)
private def box10458_10_gram2_run0 : Option (Grid 12) := box10458_10_gram2_run0Rows.map Grid.ofRows
private theorem box10458_10_gram2_run0_eq : (box10458_10_gram1_left.bind (run row10458Orientation.signs 1 0x9831)) = box10458_10_gram2_run0 := by decide +kernel

private theorem box10458_10_gram2_run : box10458_10_gram1_left.bind (run row10458Orientation.signs 1 0x9831) = box10458_10_gram2_run0 :=
  box10458_10_gram2_run0_eq

def box10458_10_gram2 : Tree 12 := .close 1 0x9831
private theorem box10458_10_gram2_checked : box10458_10_gram2.checkToFrom row10458Orientation.signs (fun _ => false) box10458_10_gram1_left = true :=
  Tree.checkToFrom_close_eq box10458_10_gram2_run (by decide +kernel)

private def box10458_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_10_gram1_right.bind (run row10458Orientation.signs 1 0x7093))).map Grid.toRows)
private def box10458_10_gram3_run0 : Option (Grid 12) := box10458_10_gram3_run0Rows.map Grid.ofRows
private theorem box10458_10_gram3_run0_eq : (box10458_10_gram1_right.bind (run row10458Orientation.signs 1 0x7093)) = box10458_10_gram3_run0 := by decide +kernel

private theorem box10458_10_gram3_run : box10458_10_gram1_right.bind (run row10458Orientation.signs 1 0x7093) = box10458_10_gram3_run0 :=
  box10458_10_gram3_run0_eq

private def box10458_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_10_gram3_run0 0 0 3 4 (85662882105109) false).map Grid.toRows)
private def box10458_10_gram3_left : Option (Grid 12) := box10458_10_gram3_leftRows.map Grid.ofRows
private theorem box10458_10_gram3_left_eq : splitChild? row10458Orientation.signs box10458_10_gram3_run0 0 0 3 4 (85662882105109) false = box10458_10_gram3_left := by decide +kernel

private def box10458_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_10_gram3_run0 0 0 3 4 (85662882105109) true).map Grid.toRows)
private def box10458_10_gram3_right : Option (Grid 12) := box10458_10_gram3_rightRows.map Grid.ofRows
private theorem box10458_10_gram3_right_eq : splitChild? row10458Orientation.signs box10458_10_gram3_run0 0 0 3 4 (85662882105109) true = box10458_10_gram3_right := by decide +kernel

private def box10458_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_10_gram3_left.bind (run row10458Orientation.signs 21 0xa74060a8a098a09490749873829182312170874080437043824143804270217040838143804370434031))).map Grid.toRows)
private def box10458_10_gram4_run0 : Option (Grid 12) := box10458_10_gram4_run0Rows.map Grid.ofRows
private theorem box10458_10_gram4_run0_eq : (box10458_10_gram3_left.bind (run row10458Orientation.signs 21 0xa74060a8a098a09490749873829182312170874080437043824143804270217040838143804370434031)) = box10458_10_gram4_run0 := by decide +kernel

private theorem box10458_10_gram4_run : box10458_10_gram3_left.bind (run row10458Orientation.signs 21 0xa74060a8a098a09490749873829182312170874080437043824143804270217040838143804370434031) = box10458_10_gram4_run0 :=
  box10458_10_gram4_run0_eq

private def box10458_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_10_gram4_run0 0 0 3 9 (-146092255298003) false).map Grid.toRows)
private def box10458_10_gram4_left : Option (Grid 12) := box10458_10_gram4_leftRows.map Grid.ofRows
private theorem box10458_10_gram4_left_eq : splitChild? row10458Orientation.signs box10458_10_gram4_run0 0 0 3 9 (-146092255298003) false = box10458_10_gram4_left := by decide +kernel

private def box10458_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_10_gram4_run0 0 0 3 9 (-146092255298003) true).map Grid.toRows)
private def box10458_10_gram4_right : Option (Grid 12) := box10458_10_gram4_rightRows.map Grid.ofRows
private theorem box10458_10_gram4_right_eq : splitChild? row10458Orientation.signs box10458_10_gram4_run0 0 0 3 9 (-146092255298003) true = box10458_10_gram4_right := by decide +kernel

private def box10458_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_10_gram4_left.bind (run row10458Orientation.signs 1 0x9043))).map Grid.toRows)
private def box10458_10_gram5_run0 : Option (Grid 12) := box10458_10_gram5_run0Rows.map Grid.ofRows
private theorem box10458_10_gram5_run0_eq : (box10458_10_gram4_left.bind (run row10458Orientation.signs 1 0x9043)) = box10458_10_gram5_run0 := by decide +kernel

private theorem box10458_10_gram5_run : box10458_10_gram4_left.bind (run row10458Orientation.signs 1 0x9043) = box10458_10_gram5_run0 :=
  box10458_10_gram5_run0_eq

def box10458_10_gram5 : Tree 12 := .close 1 0x9043
private theorem box10458_10_gram5_checked : box10458_10_gram5.checkToFrom row10458Orientation.signs (fun _ => false) box10458_10_gram4_left = true :=
  Tree.checkToFrom_close_eq box10458_10_gram5_run (by decide +kernel)

private def box10458_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_10_gram4_right.bind (run row10458Orientation.signs 25 0x82b6b291b1989286b9a3a39782b6b084b271a7418270b198b0a6b9a3b4a3b183a1837183a043b3a8a398a098a39787939873))).map Grid.toRows)
private def box10458_10_gram6_run0 : Option (Grid 12) := box10458_10_gram6_run0Rows.map Grid.ofRows
private theorem box10458_10_gram6_run0_eq : (box10458_10_gram4_right.bind (run row10458Orientation.signs 25 0x82b6b291b1989286b9a3a39782b6b084b271a7418270b198b0a6b9a3b4a3b183a1837183a043b3a8a398a098a39787939873)) = box10458_10_gram6_run0 := by decide +kernel

private theorem box10458_10_gram6_run : box10458_10_gram4_right.bind (run row10458Orientation.signs 25 0x82b6b291b1989286b9a3a39782b6b084b271a7418270b198b0a6b9a3b4a3b183a1837183a043b3a8a398a098a39787939873) = box10458_10_gram6_run0 :=
  box10458_10_gram6_run0_eq

private def box10458_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_10_gram6_run0 0 0 3 4 (70737634124339) false).map Grid.toRows)
private def box10458_10_gram6_left : Option (Grid 12) := box10458_10_gram6_leftRows.map Grid.ofRows
private theorem box10458_10_gram6_left_eq : splitChild? row10458Orientation.signs box10458_10_gram6_run0 0 0 3 4 (70737634124339) false = box10458_10_gram6_left := by decide +kernel

private def box10458_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_10_gram6_run0 0 0 3 4 (70737634124339) true).map Grid.toRows)
private def box10458_10_gram6_right : Option (Grid 12) := box10458_10_gram6_rightRows.map Grid.ofRows
private theorem box10458_10_gram6_right_eq : splitChild? row10458Orientation.signs box10458_10_gram6_run0 0 0 3 4 (70737634124339) true = box10458_10_gram6_right := by decide +kernel

private def box10458_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_10_gram6_left.bind (run row10458Orientation.signs 2 0x43104083))).map Grid.toRows)
private def box10458_10_gram7_run0 : Option (Grid 12) := box10458_10_gram7_run0Rows.map Grid.ofRows
private theorem box10458_10_gram7_run0_eq : (box10458_10_gram6_left.bind (run row10458Orientation.signs 2 0x43104083)) = box10458_10_gram7_run0 := by decide +kernel

private theorem box10458_10_gram7_run : box10458_10_gram6_left.bind (run row10458Orientation.signs 2 0x43104083) = box10458_10_gram7_run0 :=
  box10458_10_gram7_run0_eq

def box10458_10_gram7 : Tree 12 := .close 2 0x43104083
private theorem box10458_10_gram7_checked : box10458_10_gram7.checkToFrom row10458Orientation.signs (fun _ => false) box10458_10_gram6_left = true :=
  Tree.checkToFrom_close_eq box10458_10_gram7_run (by decide +kernel)

private def box10458_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_10_gram6_right.bind (run row10458Orientation.signs 14 0x92868270b3a860a8a397a394a094a783984387438143804370434031))).map Grid.toRows)
private def box10458_10_gram8_run0 : Option (Grid 12) := box10458_10_gram8_run0Rows.map Grid.ofRows
private theorem box10458_10_gram8_run0_eq : (box10458_10_gram6_right.bind (run row10458Orientation.signs 14 0x92868270b3a860a8a397a394a094a783984387438143804370434031)) = box10458_10_gram8_run0 := by decide +kernel

private theorem box10458_10_gram8_run : box10458_10_gram6_right.bind (run row10458Orientation.signs 14 0x92868270b3a860a8a397a394a094a783984387438143804370434031) = box10458_10_gram8_run0 :=
  box10458_10_gram8_run0_eq

private def box10458_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_10_gram8_run0 0 0 3 9 (-135675872859564) false).map Grid.toRows)
private def box10458_10_gram8_left : Option (Grid 12) := box10458_10_gram8_leftRows.map Grid.ofRows
private theorem box10458_10_gram8_left_eq : splitChild? row10458Orientation.signs box10458_10_gram8_run0 0 0 3 9 (-135675872859564) false = box10458_10_gram8_left := by decide +kernel

private def box10458_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_10_gram8_run0 0 0 3 9 (-135675872859564) true).map Grid.toRows)
private def box10458_10_gram8_right : Option (Grid 12) := box10458_10_gram8_rightRows.map Grid.ofRows
private theorem box10458_10_gram8_right_eq : splitChild? row10458Orientation.signs box10458_10_gram8_run0 0 0 3 9 (-135675872859564) true = box10458_10_gram8_right := by decide +kernel

private def box10458_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_10_gram8_left.bind (run row10458Orientation.signs 1 0x9043))).map Grid.toRows)
private def box10458_10_gram9_run0 : Option (Grid 12) := box10458_10_gram9_run0Rows.map Grid.ofRows
private theorem box10458_10_gram9_run0_eq : (box10458_10_gram8_left.bind (run row10458Orientation.signs 1 0x9043)) = box10458_10_gram9_run0 := by decide +kernel

private theorem box10458_10_gram9_run : box10458_10_gram8_left.bind (run row10458Orientation.signs 1 0x9043) = box10458_10_gram9_run0 :=
  box10458_10_gram9_run0_eq

def box10458_10_gram9 : Tree 12 := .close 1 0x9043
private theorem box10458_10_gram9_checked : box10458_10_gram9.checkToFrom row10458Orientation.signs (fun _ => false) box10458_10_gram8_left = true :=
  Tree.checkToFrom_close_eq box10458_10_gram9_run (by decide +kernel)

private def box10458_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_10_gram8_right.bind (run row10458Orientation.signs 32 0xb420421040ba21b9a0b8b298b19882b6b9a4b0a4ba94b984b062b48086bab2989286b9a3b062ba8082704270b0a8b2989286b9a3b4a37083a043b0628270b3a8b298a397b9a3879370939873))).map Grid.toRows)
private def box10458_10_gram10_run0 : Option (Grid 12) := box10458_10_gram10_run0Rows.map Grid.ofRows
private theorem box10458_10_gram10_run0_eq : (box10458_10_gram8_right.bind (run row10458Orientation.signs 32 0xb420421040ba21b9a0b8b298b19882b6b9a4b0a4ba94b984b062b48086bab2989286b9a3b062ba8082704270b0a8b2989286b9a3b4a37083a043b0628270b3a8b298a397b9a3879370939873)) = box10458_10_gram10_run0 := by decide +kernel

private def box10458_10_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_10_gram10_run0.bind (run row10458Orientation.signs 6 0xb420421040ba21b9a0b8b298))).map Grid.toRows)
private def box10458_10_gram10_run32 : Option (Grid 12) := box10458_10_gram10_run32Rows.map Grid.ofRows
private theorem box10458_10_gram10_run32_eq : (box10458_10_gram10_run0.bind (run row10458Orientation.signs 6 0xb420421040ba21b9a0b8b298)) = box10458_10_gram10_run32 := by decide +kernel

private theorem box10458_10_gram10_run : box10458_10_gram8_right.bind (run row10458Orientation.signs 38 0xb420421040ba21b9a0b8b298b19882b6b9a4b0a4ba94b984b062b48086bab2989286b9a3b062ba8082704270b0a8b2989286b9a3b4a37083a043b0628270b3a8b298a397b9a3879370939873) = box10458_10_gram10_run32 :=
  run_from_eq row10458Orientation.signs 32 6 0xb420421040ba21b9a0b8b298b19882b6b9a4b0a4ba94b984b062b48086bab2989286b9a3b062ba8082704270b0a8b2989286b9a3b4a37083a043b0628270b3a8b298a397b9a3879370939873 box10458_10_gram10_run0_eq (box10458_10_gram10_run32_eq)

def box10458_10_gram10 : Tree 12 := .close 38 0xb420421040ba21b9a0b8b298b19882b6b9a4b0a4ba94b984b062b48086bab2989286b9a3b062ba8082704270b0a8b2989286b9a3b4a37083a043b0628270b3a8b298a397b9a3879370939873
private theorem box10458_10_gram10_checked : box10458_10_gram10.checkToFrom row10458Orientation.signs (fun _ => false) box10458_10_gram8_right = true :=
  Tree.checkToFrom_close_eq box10458_10_gram10_run (by decide +kernel)

def box10458_10_gram8 : Tree 12 := .split 14 0x92868270b3a860a8a397a394a094a783984387438143804370434031 3 9 (-135675872859564) box10458_10_gram9 box10458_10_gram10
private theorem box10458_10_gram8_checked : box10458_10_gram8.checkToFrom row10458Orientation.signs (fun _ => false) box10458_10_gram6_right = true :=
  Tree.checkToFrom_split_eq box10458_10_gram8_run box10458_10_gram8_left_eq box10458_10_gram8_right_eq box10458_10_gram9_checked box10458_10_gram10_checked

def box10458_10_gram6 : Tree 12 := .split 25 0x82b6b291b1989286b9a3a39782b6b084b271a7418270b198b0a6b9a3b4a3b183a1837183a043b3a8a398a098a39787939873 3 4 (70737634124339) box10458_10_gram7 box10458_10_gram8
private theorem box10458_10_gram6_checked : box10458_10_gram6.checkToFrom row10458Orientation.signs (fun _ => false) box10458_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box10458_10_gram6_run box10458_10_gram6_left_eq box10458_10_gram6_right_eq box10458_10_gram7_checked box10458_10_gram8_checked

def box10458_10_gram4 : Tree 12 := .split 21 0xa74060a8a098a09490749873829182312170874080437043824143804270217040838143804370434031 3 9 (-146092255298003) box10458_10_gram5 box10458_10_gram6
private theorem box10458_10_gram4_checked : box10458_10_gram4.checkToFrom row10458Orientation.signs (fun _ => false) box10458_10_gram3_left = true :=
  Tree.checkToFrom_split_eq box10458_10_gram4_run box10458_10_gram4_left_eq box10458_10_gram4_right_eq box10458_10_gram5_checked box10458_10_gram6_checked

private def box10458_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_10_gram3_right.bind (run row10458Orientation.signs 1 0x9043))).map Grid.toRows)
private def box10458_10_gram11_run0 : Option (Grid 12) := box10458_10_gram11_run0Rows.map Grid.ofRows
private theorem box10458_10_gram11_run0_eq : (box10458_10_gram3_right.bind (run row10458Orientation.signs 1 0x9043)) = box10458_10_gram11_run0 := by decide +kernel

private theorem box10458_10_gram11_run : box10458_10_gram3_right.bind (run row10458Orientation.signs 1 0x9043) = box10458_10_gram11_run0 :=
  box10458_10_gram11_run0_eq

def box10458_10_gram11 : Tree 12 := .close 1 0x9043
private theorem box10458_10_gram11_checked : box10458_10_gram11.checkToFrom row10458Orientation.signs (fun _ => false) box10458_10_gram3_right = true :=
  Tree.checkToFrom_close_eq box10458_10_gram11_run (by decide +kernel)

def box10458_10_gram3 : Tree 12 := .split 1 0x7093 3 4 (85662882105109) box10458_10_gram4 box10458_10_gram11
private theorem box10458_10_gram3_checked : box10458_10_gram3.checkToFrom row10458Orientation.signs (fun _ => false) box10458_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box10458_10_gram3_run box10458_10_gram3_left_eq box10458_10_gram3_right_eq box10458_10_gram4_checked box10458_10_gram11_checked

def box10458_10_gram1 : Tree 12 := .split 5 0xa0414380a19898319083 3 9 (-166925020174882) box10458_10_gram2 box10458_10_gram3
theorem box10458_10_gram1_checked : box10458_10_gram1.checkToFrom row10458Orientation.signs (fun _ => false) box10458_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box10458_10_gram1_run box10458_10_gram1_left_eq box10458_10_gram1_right_eq box10458_10_gram2_checked box10458_10_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
