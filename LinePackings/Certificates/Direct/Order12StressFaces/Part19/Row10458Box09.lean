module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10458Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10458Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10458 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10458_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10458Pattern row10458Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box10458_9_start : Option (Grid 12) := box10458_9_startRows.map Grid.ofRows
private theorem box10458_9_start_eq : (some (angleStart row10458Pattern row10458Cuts (207851678114774, 208221114021707))) = box10458_9_start := by decide +kernel

private def box10458_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_9_start.bind (run row10458Orientation.signs 10 0x4271213086bab4a8429742969276a79293723270))).map Grid.toRows)
private def box10458_9_gram0_run0 : Option (Grid 12) := box10458_9_gram0_run0Rows.map Grid.ofRows
private theorem box10458_9_gram0_run0_eq : (box10458_9_start.bind (run row10458Orientation.signs 10 0x4271213086bab4a8429742969276a79293723270)) = box10458_9_gram0_run0 := by decide +kernel

private theorem box10458_9_gram0_run : box10458_9_start.bind (run row10458Orientation.signs 10 0x4271213086bab4a8429742969276a79293723270) = box10458_9_gram0_run0 :=
  box10458_9_gram0_run0_eq

private def box10458_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_9_gram0_run0 0 0 3 9 (-123895734610639) false).map Grid.toRows)
private def box10458_9_gram0_left : Option (Grid 12) := box10458_9_gram0_leftRows.map Grid.ofRows
private theorem box10458_9_gram0_left_eq : splitChild? row10458Orientation.signs box10458_9_gram0_run0 0 0 3 9 (-123895734610639) false = box10458_9_gram0_left := by decide +kernel

private def box10458_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_9_gram0_run0 0 0 3 9 (-123895734610639) true).map Grid.toRows)
private def box10458_9_gram0_right : Option (Grid 12) := box10458_9_gram0_rightRows.map Grid.ofRows
private theorem box10458_9_gram0_right_eq : splitChild? row10458Orientation.signs box10458_9_gram0_run0 0 0 3 9 (-123895734610639) true = box10458_9_gram0_right := by decide +kernel

private def box10458_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_9_gram0_left.bind (run row10458Orientation.signs 3 0x908398314380))).map Grid.toRows)
private def box10458_9_gram1_run0 : Option (Grid 12) := box10458_9_gram1_run0Rows.map Grid.ofRows
private theorem box10458_9_gram1_run0_eq : (box10458_9_gram0_left.bind (run row10458Orientation.signs 3 0x908398314380)) = box10458_9_gram1_run0 := by decide +kernel

private theorem box10458_9_gram1_run : box10458_9_gram0_left.bind (run row10458Orientation.signs 3 0x908398314380) = box10458_9_gram1_run0 :=
  box10458_9_gram1_run0_eq

private def box10458_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_9_gram1_run0 0 0 3 9 (-166058424316173) false).map Grid.toRows)
private def box10458_9_gram1_left : Option (Grid 12) := box10458_9_gram1_leftRows.map Grid.ofRows
private theorem box10458_9_gram1_left_eq : splitChild? row10458Orientation.signs box10458_9_gram1_run0 0 0 3 9 (-166058424316173) false = box10458_9_gram1_left := by decide +kernel

private def box10458_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_9_gram1_run0 0 0 3 9 (-166058424316173) true).map Grid.toRows)
private def box10458_9_gram1_right : Option (Grid 12) := box10458_9_gram1_rightRows.map Grid.ofRows
private theorem box10458_9_gram1_right_eq : splitChild? row10458Orientation.signs box10458_9_gram1_run0 0 0 3 9 (-166058424316173) true = box10458_9_gram1_right := by decide +kernel

private def box10458_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_9_gram1_left.bind (run row10458Orientation.signs 1 0x9831))).map Grid.toRows)
private def box10458_9_gram2_run0 : Option (Grid 12) := box10458_9_gram2_run0Rows.map Grid.ofRows
private theorem box10458_9_gram2_run0_eq : (box10458_9_gram1_left.bind (run row10458Orientation.signs 1 0x9831)) = box10458_9_gram2_run0 := by decide +kernel

private theorem box10458_9_gram2_run : box10458_9_gram1_left.bind (run row10458Orientation.signs 1 0x9831) = box10458_9_gram2_run0 :=
  box10458_9_gram2_run0_eq

def box10458_9_gram2 : Tree 12 := .close 1 0x9831
private theorem box10458_9_gram2_checked : box10458_9_gram2.checkToFrom row10458Orientation.signs (fun _ => false) box10458_9_gram1_left = true :=
  Tree.checkToFrom_close_eq box10458_9_gram2_run (by decide +kernel)

private def box10458_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_9_gram1_right.bind (run row10458Orientation.signs 1 0x7093))).map Grid.toRows)
private def box10458_9_gram3_run0 : Option (Grid 12) := box10458_9_gram3_run0Rows.map Grid.ofRows
private theorem box10458_9_gram3_run0_eq : (box10458_9_gram1_right.bind (run row10458Orientation.signs 1 0x7093)) = box10458_9_gram3_run0 := by decide +kernel

private theorem box10458_9_gram3_run : box10458_9_gram1_right.bind (run row10458Orientation.signs 1 0x7093) = box10458_9_gram3_run0 :=
  box10458_9_gram3_run0_eq

private def box10458_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_9_gram3_run0 0 0 3 4 (86121246160296) false).map Grid.toRows)
private def box10458_9_gram3_left : Option (Grid 12) := box10458_9_gram3_leftRows.map Grid.ofRows
private theorem box10458_9_gram3_left_eq : splitChild? row10458Orientation.signs box10458_9_gram3_run0 0 0 3 4 (86121246160296) false = box10458_9_gram3_left := by decide +kernel

private def box10458_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_9_gram3_run0 0 0 3 4 (86121246160296) true).map Grid.toRows)
private def box10458_9_gram3_right : Option (Grid 12) := box10458_9_gram3_rightRows.map Grid.ofRows
private theorem box10458_9_gram3_right_eq : splitChild? row10458Orientation.signs box10458_9_gram3_run0 0 0 3 4 (86121246160296) true = box10458_9_gram3_right := by decide +kernel

private def box10458_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_9_gram3_left.bind (run row10458Orientation.signs 32 0x9074874340314380a740a0948291823140314380874060a8a098a094907498738143804370438241a041403143804270327021708740a19840838143804370434031))).map Grid.toRows)
private def box10458_9_gram4_run0 : Option (Grid 12) := box10458_9_gram4_run0Rows.map Grid.ofRows
private theorem box10458_9_gram4_run0_eq : (box10458_9_gram3_left.bind (run row10458Orientation.signs 32 0x9074874340314380a740a0948291823140314380874060a8a098a094907498738143804370438241a041403143804270327021708740a19840838143804370434031)) = box10458_9_gram4_run0 := by decide +kernel

private def box10458_9_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_9_gram4_run0.bind (run row10458Orientation.signs 1 0x9074))).map Grid.toRows)
private def box10458_9_gram4_run32 : Option (Grid 12) := box10458_9_gram4_run32Rows.map Grid.ofRows
private theorem box10458_9_gram4_run32_eq : (box10458_9_gram4_run0.bind (run row10458Orientation.signs 1 0x9074)) = box10458_9_gram4_run32 := by decide +kernel

private theorem box10458_9_gram4_run : box10458_9_gram3_left.bind (run row10458Orientation.signs 33 0x9074874340314380a740a0948291823140314380874060a8a098a094907498738143804370438241a041403143804270327021708740a19840838143804370434031) = box10458_9_gram4_run32 :=
  run_from_eq row10458Orientation.signs 32 1 0x9074874340314380a740a0948291823140314380874060a8a098a094907498738143804370438241a041403143804270327021708740a19840838143804370434031 box10458_9_gram4_run0_eq (box10458_9_gram4_run32_eq)

private def box10458_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_9_gram4_run32 0 0 3 9 (-144977079463406) false).map Grid.toRows)
private def box10458_9_gram4_left : Option (Grid 12) := box10458_9_gram4_leftRows.map Grid.ofRows
private theorem box10458_9_gram4_left_eq : splitChild? row10458Orientation.signs box10458_9_gram4_run32 0 0 3 9 (-144977079463406) false = box10458_9_gram4_left := by decide +kernel

private def box10458_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_9_gram4_run32 0 0 3 9 (-144977079463406) true).map Grid.toRows)
private def box10458_9_gram4_right : Option (Grid 12) := box10458_9_gram4_rightRows.map Grid.ofRows
private theorem box10458_9_gram4_right_eq : splitChild? row10458Orientation.signs box10458_9_gram4_run32 0 0 3 9 (-144977079463406) true = box10458_9_gram4_right := by decide +kernel

private def box10458_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_9_gram4_left.bind (run row10458Orientation.signs 3 0x904343818193))).map Grid.toRows)
private def box10458_9_gram5_run0 : Option (Grid 12) := box10458_9_gram5_run0Rows.map Grid.ofRows
private theorem box10458_9_gram5_run0_eq : (box10458_9_gram4_left.bind (run row10458Orientation.signs 3 0x904343818193)) = box10458_9_gram5_run0 := by decide +kernel

private theorem box10458_9_gram5_run : box10458_9_gram4_left.bind (run row10458Orientation.signs 3 0x904343818193) = box10458_9_gram5_run0 :=
  box10458_9_gram5_run0_eq

def box10458_9_gram5 : Tree 12 := .close 3 0x904343818193
private theorem box10458_9_gram5_checked : box10458_9_gram5.checkToFrom row10458Orientation.signs (fun _ => false) box10458_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box10458_9_gram5_run (by decide +kernel)

private def box10458_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_9_gram4_right.bind (run row10458Orientation.signs 25 0xb9a3b3a8a39782b6b084b4a3b271a74182702170b198a397b0a6b9a3a783b183a1837183a043b3a8a398a098a39787939873))).map Grid.toRows)
private def box10458_9_gram6_run0 : Option (Grid 12) := box10458_9_gram6_run0Rows.map Grid.ofRows
private theorem box10458_9_gram6_run0_eq : (box10458_9_gram4_right.bind (run row10458Orientation.signs 25 0xb9a3b3a8a39782b6b084b4a3b271a74182702170b198a397b0a6b9a3a783b183a1837183a043b3a8a398a098a39787939873)) = box10458_9_gram6_run0 := by decide +kernel

private theorem box10458_9_gram6_run : box10458_9_gram4_right.bind (run row10458Orientation.signs 25 0xb9a3b3a8a39782b6b084b4a3b271a74182702170b198a397b0a6b9a3a783b183a1837183a043b3a8a398a098a39787939873) = box10458_9_gram6_run0 :=
  box10458_9_gram6_run0_eq

private def box10458_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_9_gram6_run0 0 0 3 4 (70227734987249) false).map Grid.toRows)
private def box10458_9_gram6_left : Option (Grid 12) := box10458_9_gram6_leftRows.map Grid.ofRows
private theorem box10458_9_gram6_left_eq : splitChild? row10458Orientation.signs box10458_9_gram6_run0 0 0 3 4 (70227734987249) false = box10458_9_gram6_left := by decide +kernel

private def box10458_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_9_gram6_run0 0 0 3 4 (70227734987249) true).map Grid.toRows)
private def box10458_9_gram6_right : Option (Grid 12) := box10458_9_gram6_rightRows.map Grid.ofRows
private theorem box10458_9_gram6_right_eq : splitChild? row10458Orientation.signs box10458_9_gram6_run0 0 0 3 4 (70227734987249) true = box10458_9_gram6_right := by decide +kernel

private def box10458_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_9_gram6_left.bind (run row10458Orientation.signs 2 0x43104083))).map Grid.toRows)
private def box10458_9_gram7_run0 : Option (Grid 12) := box10458_9_gram7_run0Rows.map Grid.ofRows
private theorem box10458_9_gram7_run0_eq : (box10458_9_gram6_left.bind (run row10458Orientation.signs 2 0x43104083)) = box10458_9_gram7_run0 := by decide +kernel

private theorem box10458_9_gram7_run : box10458_9_gram6_left.bind (run row10458Orientation.signs 2 0x43104083) = box10458_9_gram7_run0 :=
  box10458_9_gram7_run0_eq

def box10458_9_gram7 : Tree 12 := .close 2 0x43104083
private theorem box10458_9_gram7_checked : box10458_9_gram7.checkToFrom row10458Orientation.signs (fun _ => false) box10458_9_gram6_left = true :=
  Tree.checkToFrom_close_eq box10458_9_gram7_run (by decide +kernel)

private def box10458_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_9_gram6_right.bind (run row10458Orientation.signs 21 0xa0b8a0b4b0a4ba80b480b062b2912170b0a860a8b1989286a094b4a3987387438143a043804370434031))).map Grid.toRows)
private def box10458_9_gram8_run0 : Option (Grid 12) := box10458_9_gram8_run0Rows.map Grid.ofRows
private theorem box10458_9_gram8_run0_eq : (box10458_9_gram6_right.bind (run row10458Orientation.signs 21 0xa0b8a0b4b0a4ba80b480b062b2912170b0a860a8b1989286a094b4a3987387438143a043804370434031)) = box10458_9_gram8_run0 := by decide +kernel

private theorem box10458_9_gram8_run : box10458_9_gram6_right.bind (run row10458Orientation.signs 21 0xa0b8a0b4b0a4ba80b480b062b2912170b0a860a8b1989286a094b4a3987387438143a043804370434031) = box10458_9_gram8_run0 :=
  box10458_9_gram8_run0_eq

def box10458_9_gram8 : Tree 12 := .close 21 0xa0b8a0b4b0a4ba80b480b062b2912170b0a860a8b1989286a094b4a3987387438143a043804370434031
private theorem box10458_9_gram8_checked : box10458_9_gram8.checkToFrom row10458Orientation.signs (fun _ => false) box10458_9_gram6_right = true :=
  Tree.checkToFrom_close_eq box10458_9_gram8_run (by decide +kernel)

def box10458_9_gram6 : Tree 12 := .split 25 0xb9a3b3a8a39782b6b084b4a3b271a74182702170b198a397b0a6b9a3a783b183a1837183a043b3a8a398a098a39787939873 3 4 (70227734987249) box10458_9_gram7 box10458_9_gram8
private theorem box10458_9_gram6_checked : box10458_9_gram6.checkToFrom row10458Orientation.signs (fun _ => false) box10458_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box10458_9_gram6_run box10458_9_gram6_left_eq box10458_9_gram6_right_eq box10458_9_gram7_checked box10458_9_gram8_checked

def box10458_9_gram4 : Tree 12 := .split 33 0x9074874340314380a740a0948291823140314380874060a8a098a094907498738143804370438241a041403143804270327021708740a19840838143804370434031 3 9 (-144977079463406) box10458_9_gram5 box10458_9_gram6
private theorem box10458_9_gram4_checked : box10458_9_gram4.checkToFrom row10458Orientation.signs (fun _ => false) box10458_9_gram3_left = true :=
  Tree.checkToFrom_split_eq box10458_9_gram4_run box10458_9_gram4_left_eq box10458_9_gram4_right_eq box10458_9_gram5_checked box10458_9_gram6_checked

private def box10458_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_9_gram3_right.bind (run row10458Orientation.signs 1 0x9043))).map Grid.toRows)
private def box10458_9_gram9_run0 : Option (Grid 12) := box10458_9_gram9_run0Rows.map Grid.ofRows
private theorem box10458_9_gram9_run0_eq : (box10458_9_gram3_right.bind (run row10458Orientation.signs 1 0x9043)) = box10458_9_gram9_run0 := by decide +kernel

private theorem box10458_9_gram9_run : box10458_9_gram3_right.bind (run row10458Orientation.signs 1 0x9043) = box10458_9_gram9_run0 :=
  box10458_9_gram9_run0_eq

def box10458_9_gram9 : Tree 12 := .close 1 0x9043
private theorem box10458_9_gram9_checked : box10458_9_gram9.checkToFrom row10458Orientation.signs (fun _ => false) box10458_9_gram3_right = true :=
  Tree.checkToFrom_close_eq box10458_9_gram9_run (by decide +kernel)

def box10458_9_gram3 : Tree 12 := .split 1 0x7093 3 4 (86121246160296) box10458_9_gram4 box10458_9_gram9
private theorem box10458_9_gram3_checked : box10458_9_gram3.checkToFrom row10458Orientation.signs (fun _ => false) box10458_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box10458_9_gram3_run box10458_9_gram3_left_eq box10458_9_gram3_right_eq box10458_9_gram4_checked box10458_9_gram9_checked

def box10458_9_gram1 : Tree 12 := .split 3 0x908398314380 3 9 (-166058424316173) box10458_9_gram2 box10458_9_gram3
private theorem box10458_9_gram1_checked : box10458_9_gram1.checkToFrom row10458Orientation.signs (fun _ => false) box10458_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box10458_9_gram1_run box10458_9_gram1_left_eq box10458_9_gram1_right_eq box10458_9_gram2_checked box10458_9_gram3_checked

private def box10458_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_9_gram0_right.bind (run row10458Orientation.signs 13 0x4031438043104031438043104031438043104031438040314380))).map Grid.toRows)
private def box10458_9_gram10_run0 : Option (Grid 12) := box10458_9_gram10_run0Rows.map Grid.ofRows
private theorem box10458_9_gram10_run0_eq : (box10458_9_gram0_right.bind (run row10458Orientation.signs 13 0x4031438043104031438043104031438043104031438040314380)) = box10458_9_gram10_run0 := by decide +kernel

private theorem box10458_9_gram10_run : box10458_9_gram0_right.bind (run row10458Orientation.signs 13 0x4031438043104031438043104031438043104031438040314380) = box10458_9_gram10_run0 :=
  box10458_9_gram10_run0_eq

private def box10458_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_9_gram10_run0 0 0 3 4 (97285276063198) false).map Grid.toRows)
private def box10458_9_gram10_left : Option (Grid 12) := box10458_9_gram10_leftRows.map Grid.ofRows
private theorem box10458_9_gram10_left_eq : splitChild? row10458Orientation.signs box10458_9_gram10_run0 0 0 3 4 (97285276063198) false = box10458_9_gram10_left := by decide +kernel

private def box10458_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_9_gram10_run0 0 0 3 4 (97285276063198) true).map Grid.toRows)
private def box10458_9_gram10_right : Option (Grid 12) := box10458_9_gram10_rightRows.map Grid.ofRows
private theorem box10458_9_gram10_right_eq : splitChild? row10458Orientation.signs box10458_9_gram10_run0 0 0 3 4 (97285276063198) true = box10458_9_gram10_right := by decide +kernel

private def box10458_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_9_gram10_left.bind (run row10458Orientation.signs 6 0x403143809041403143804031))).map Grid.toRows)
private def box10458_9_gram11_run0 : Option (Grid 12) := box10458_9_gram11_run0Rows.map Grid.ofRows
private theorem box10458_9_gram11_run0_eq : (box10458_9_gram10_left.bind (run row10458Orientation.signs 6 0x403143809041403143804031)) = box10458_9_gram11_run0 := by decide +kernel

private theorem box10458_9_gram11_run : box10458_9_gram10_left.bind (run row10458Orientation.signs 6 0x403143809041403143804031) = box10458_9_gram11_run0 :=
  box10458_9_gram11_run0_eq

private def box10458_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_9_gram11_run0 0 0 3 9 (-81733044905105) false).map Grid.toRows)
private def box10458_9_gram11_left : Option (Grid 12) := box10458_9_gram11_leftRows.map Grid.ofRows
private theorem box10458_9_gram11_left_eq : splitChild? row10458Orientation.signs box10458_9_gram11_run0 0 0 3 9 (-81733044905105) false = box10458_9_gram11_left := by decide +kernel

private def box10458_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_9_gram11_run0 0 0 3 9 (-81733044905105) true).map Grid.toRows)
private def box10458_9_gram11_right : Option (Grid 12) := box10458_9_gram11_rightRows.map Grid.ofRows
private theorem box10458_9_gram11_right_eq : splitChild? row10458Orientation.signs box10458_9_gram11_run0 0 0 3 9 (-81733044905105) true = box10458_9_gram11_right := by decide +kernel

private theorem box10458_9_gram12_run : box10458_9_gram11_left.bind (run row10458Orientation.signs 0 0x0) = box10458_9_gram11_left :=
  run_from_zero row10458Orientation.signs 0 box10458_9_gram11_left

private def box10458_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_9_gram11_left 0 0 3 4 (73812367589434) false).map Grid.toRows)
private def box10458_9_gram12_left : Option (Grid 12) := box10458_9_gram12_leftRows.map Grid.ofRows
private theorem box10458_9_gram12_left_eq : splitChild? row10458Orientation.signs box10458_9_gram11_left 0 0 3 4 (73812367589434) false = box10458_9_gram12_left := by decide +kernel

private def box10458_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_9_gram11_left 0 0 3 4 (73812367589434) true).map Grid.toRows)
private def box10458_9_gram12_right : Option (Grid 12) := box10458_9_gram12_rightRows.map Grid.ofRows
private theorem box10458_9_gram12_right_eq : splitChild? row10458Orientation.signs box10458_9_gram11_left 0 0 3 4 (73812367589434) true = box10458_9_gram12_right := by decide +kernel

private def box10458_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_9_gram12_left.bind (run row10458Orientation.signs 32 0x42b3b243b342b432b4803240b3a8b0a8a3974296928693a4a094b084b4a3b052b29192716420b9a8b3a8b198a397b0a6829642965074b183718387435432927143808270427021709840a74032406420b9a8b3a860a8a3977183907387438143804370435043a042824190414380427021709840a7408740a097a384a08490844083907398438043704390414031))).map Grid.toRows)
private def box10458_9_gram13_run0 : Option (Grid 12) := box10458_9_gram13_run0Rows.map Grid.ofRows
private theorem box10458_9_gram13_run0_eq : (box10458_9_gram12_left.bind (run row10458Orientation.signs 32 0x42b3b243b342b432b4803240b3a8b0a8a3974296928693a4a094b084b4a3b052b29192716420b9a8b3a8b198a397b0a6829642965074b183718387435432927143808270427021709840a74032406420b9a8b3a860a8a3977183907387438143804370435043a042824190414380427021709840a7408740a097a384a08490844083907398438043704390414031)) = box10458_9_gram13_run0 := by decide +kernel

private def box10458_9_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_9_gram13_run0.bind (run row10458Orientation.signs 32 0x42b3b243b342b432b4803240b3a8b0a8a3974296928693a4a094b084b4a3b052b29192716420b9a8b3a8b198a397b0a6829642965074b183718387435432927143808270427021709840a7403240))).map Grid.toRows)
private def box10458_9_gram13_run32 : Option (Grid 12) := box10458_9_gram13_run32Rows.map Grid.ofRows
private theorem box10458_9_gram13_run32_eq : (box10458_9_gram13_run0.bind (run row10458Orientation.signs 32 0x42b3b243b342b432b4803240b3a8b0a8a3974296928693a4a094b084b4a3b052b29192716420b9a8b3a8b198a397b0a6829642965074b183718387435432927143808270427021709840a7403240)) = box10458_9_gram13_run32 := by decide +kernel

private def box10458_9_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_9_gram13_run32.bind (run row10458Orientation.signs 7 0x42b3b243b342b432b4803240b3a8))).map Grid.toRows)
private def box10458_9_gram13_run64 : Option (Grid 12) := box10458_9_gram13_run64Rows.map Grid.ofRows
private theorem box10458_9_gram13_run64_eq : (box10458_9_gram13_run32.bind (run row10458Orientation.signs 7 0x42b3b243b342b432b4803240b3a8)) = box10458_9_gram13_run64 := by decide +kernel

private theorem box10458_9_gram13_run : box10458_9_gram12_left.bind (run row10458Orientation.signs 71 0x42b3b243b342b432b4803240b3a8b0a8a3974296928693a4a094b084b4a3b052b29192716420b9a8b3a8b198a397b0a6829642965074b183718387435432927143808270427021709840a74032406420b9a8b3a860a8a3977183907387438143804370435043a042824190414380427021709840a7408740a097a384a08490844083907398438043704390414031) = box10458_9_gram13_run64 :=
  run_from_eq row10458Orientation.signs 32 39 0x42b3b243b342b432b4803240b3a8b0a8a3974296928693a4a094b084b4a3b052b29192716420b9a8b3a8b198a397b0a6829642965074b183718387435432927143808270427021709840a74032406420b9a8b3a860a8a3977183907387438143804370435043a042824190414380427021709840a7408740a097a384a08490844083907398438043704390414031 box10458_9_gram13_run0_eq (run_from_eq row10458Orientation.signs 32 7 0x42b3b243b342b432b4803240b3a8b0a8a3974296928693a4a094b084b4a3b052b29192716420b9a8b3a8b198a397b0a6829642965074b183718387435432927143808270427021709840a7403240 box10458_9_gram13_run32_eq (box10458_9_gram13_run64_eq))

def box10458_9_gram13 : Tree 12 := .close 71 0x42b3b243b342b432b4803240b3a8b0a8a3974296928693a4a094b084b4a3b052b29192716420b9a8b3a8b198a397b0a6829642965074b183718387435432927143808270427021709840a74032406420b9a8b3a860a8a3977183907387438143804370435043a042824190414380427021709840a7408740a097a384a08490844083907398438043704390414031
private theorem box10458_9_gram13_checked : box10458_9_gram13.checkToFrom row10458Orientation.signs (fun _ => false) box10458_9_gram12_left = true :=
  Tree.checkToFrom_close_eq box10458_9_gram13_run (by decide +kernel)

private def box10458_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_9_gram12_right.bind (run row10458Orientation.signs 11 0x71838743427032708740907381438043704390414031))).map Grid.toRows)
private def box10458_9_gram14_run0 : Option (Grid 12) := box10458_9_gram14_run0Rows.map Grid.ofRows
private theorem box10458_9_gram14_run0_eq : (box10458_9_gram12_right.bind (run row10458Orientation.signs 11 0x71838743427032708740907381438043704390414031)) = box10458_9_gram14_run0 := by decide +kernel

private theorem box10458_9_gram14_run : box10458_9_gram12_right.bind (run row10458Orientation.signs 11 0x71838743427032708740907381438043704390414031) = box10458_9_gram14_run0 :=
  box10458_9_gram14_run0_eq

private def box10458_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_9_gram14_run0 0 0 3 9 (-102814389757872) false).map Grid.toRows)
private def box10458_9_gram14_left : Option (Grid 12) := box10458_9_gram14_leftRows.map Grid.ofRows
private theorem box10458_9_gram14_left_eq : splitChild? row10458Orientation.signs box10458_9_gram14_run0 0 0 3 9 (-102814389757872) false = box10458_9_gram14_left := by decide +kernel

private def box10458_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_9_gram14_run0 0 0 3 9 (-102814389757872) true).map Grid.toRows)
private def box10458_9_gram14_right : Option (Grid 12) := box10458_9_gram14_rightRows.map Grid.ofRows
private theorem box10458_9_gram14_right_eq : splitChild? row10458Orientation.signs box10458_9_gram14_run0 0 0 3 9 (-102814389757872) true = box10458_9_gram14_right := by decide +kernel

private def box10458_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_9_gram14_left.bind (run row10458Orientation.signs 18 0xb084b4a3a183b083b3a8a397a741a183a341a098a397a1977183a741a041a19887939873))).map Grid.toRows)
private def box10458_9_gram15_run0 : Option (Grid 12) := box10458_9_gram15_run0Rows.map Grid.ofRows
private theorem box10458_9_gram15_run0_eq : (box10458_9_gram14_left.bind (run row10458Orientation.signs 18 0xb084b4a3a183b083b3a8a397a741a183a341a098a397a1977183a741a041a19887939873)) = box10458_9_gram15_run0 := by decide +kernel

private theorem box10458_9_gram15_run : box10458_9_gram14_left.bind (run row10458Orientation.signs 18 0xb084b4a3a183b083b3a8a397a741a183a341a098a397a1977183a741a041a19887939873) = box10458_9_gram15_run0 :=
  box10458_9_gram15_run0_eq

private def box10458_9_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_9_gram15_run0 0 0 3 4 (85548821826316) false).map Grid.toRows)
private def box10458_9_gram15_left : Option (Grid 12) := box10458_9_gram15_leftRows.map Grid.ofRows
private theorem box10458_9_gram15_left_eq : splitChild? row10458Orientation.signs box10458_9_gram15_run0 0 0 3 4 (85548821826316) false = box10458_9_gram15_left := by decide +kernel

private def box10458_9_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_9_gram15_run0 0 0 3 4 (85548821826316) true).map Grid.toRows)
private def box10458_9_gram15_right : Option (Grid 12) := box10458_9_gram15_rightRows.map Grid.ofRows
private theorem box10458_9_gram15_right_eq : splitChild? row10458Orientation.signs box10458_9_gram15_run0 0 0 3 4 (85548821826316) true = box10458_9_gram15_right := by decide +kernel

private def box10458_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_9_gram15_left.bind (run row10458Orientation.signs 32 0x10a9a0b8b0a8a0b490b4b9a4b984b062b480b2a3b062324042969286b2a3a243324082b642969286b2a382918231427021703240b0a860a882b6b2a3987382738743a04380437043a34140313240))).map Grid.toRows)
private def box10458_9_gram16_run0 : Option (Grid 12) := box10458_9_gram16_run0Rows.map Grid.ofRows
private theorem box10458_9_gram16_run0_eq : (box10458_9_gram15_left.bind (run row10458Orientation.signs 32 0x10a9a0b8b0a8a0b490b4b9a4b984b062b480b2a3b062324042969286b2a3a243324082b642969286b2a382918231427021703240b0a860a882b6b2a3987382738743a04380437043a34140313240)) = box10458_9_gram16_run0 := by decide +kernel

private def box10458_9_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_9_gram16_run0.bind (run row10458Orientation.signs 7 0x10a9a0b8b0a8a0b490b4b9a4b984))).map Grid.toRows)
private def box10458_9_gram16_run32 : Option (Grid 12) := box10458_9_gram16_run32Rows.map Grid.ofRows
private theorem box10458_9_gram16_run32_eq : (box10458_9_gram16_run0.bind (run row10458Orientation.signs 7 0x10a9a0b8b0a8a0b490b4b9a4b984)) = box10458_9_gram16_run32 := by decide +kernel

private theorem box10458_9_gram16_run : box10458_9_gram15_left.bind (run row10458Orientation.signs 39 0x10a9a0b8b0a8a0b490b4b9a4b984b062b480b2a3b062324042969286b2a3a243324082b642969286b2a382918231427021703240b0a860a882b6b2a3987382738743a04380437043a34140313240) = box10458_9_gram16_run32 :=
  run_from_eq row10458Orientation.signs 32 7 0x10a9a0b8b0a8a0b490b4b9a4b984b062b480b2a3b062324042969286b2a3a243324082b642969286b2a382918231427021703240b0a860a882b6b2a3987382738743a04380437043a34140313240 box10458_9_gram16_run0_eq (box10458_9_gram16_run32_eq)

def box10458_9_gram16 : Tree 12 := .close 39 0x10a9a0b8b0a8a0b490b4b9a4b984b062b480b2a3b062324042969286b2a3a243324082b642969286b2a382918231427021703240b0a860a882b6b2a3987382738743a04380437043a34140313240
private theorem box10458_9_gram16_checked : box10458_9_gram16.checkToFrom row10458Orientation.signs (fun _ => false) box10458_9_gram15_left = true :=
  Tree.checkToFrom_close_eq box10458_9_gram16_run (by decide +kernel)

private def box10458_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_9_gram15_right.bind (run row10458Orientation.signs 32 0x82b642969286b2a3a24382913240213082b642969286b2a382913240213082b642969286b2a38291324042969286a2438271829082b68273b271427021703240b19891a490a4b184b9a3718398738743a1438143a04380437043a3414031))).map Grid.toRows)
private def box10458_9_gram17_run0 : Option (Grid 12) := box10458_9_gram17_run0Rows.map Grid.ofRows
private theorem box10458_9_gram17_run0_eq : (box10458_9_gram15_right.bind (run row10458Orientation.signs 32 0x82b642969286b2a3a24382913240213082b642969286b2a382913240213082b642969286b2a38291324042969286a2438271829082b68273b271427021703240b19891a490a4b184b9a3718398738743a1438143a04380437043a3414031)) = box10458_9_gram17_run0 := by decide +kernel

private def box10458_9_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_9_gram17_run0.bind (run row10458Orientation.signs 15 0x82b642969286b2a3a24382913240213082b642969286b2a3829132402130))).map Grid.toRows)
private def box10458_9_gram17_run32 : Option (Grid 12) := box10458_9_gram17_run32Rows.map Grid.ofRows
private theorem box10458_9_gram17_run32_eq : (box10458_9_gram17_run0.bind (run row10458Orientation.signs 15 0x82b642969286b2a3a24382913240213082b642969286b2a3829132402130)) = box10458_9_gram17_run32 := by decide +kernel

private theorem box10458_9_gram17_run : box10458_9_gram15_right.bind (run row10458Orientation.signs 47 0x82b642969286b2a3a24382913240213082b642969286b2a382913240213082b642969286b2a38291324042969286a2438271829082b68273b271427021703240b19891a490a4b184b9a3718398738743a1438143a04380437043a3414031) = box10458_9_gram17_run32 :=
  run_from_eq row10458Orientation.signs 32 15 0x82b642969286b2a3a24382913240213082b642969286b2a382913240213082b642969286b2a38291324042969286a2438271829082b68273b271427021703240b19891a490a4b184b9a3718398738743a1438143a04380437043a3414031 box10458_9_gram17_run0_eq (box10458_9_gram17_run32_eq)

private def box10458_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_9_gram17_run32 0 0 3 9 (-113355062184256) false).map Grid.toRows)
private def box10458_9_gram17_left : Option (Grid 12) := box10458_9_gram17_leftRows.map Grid.ofRows
private theorem box10458_9_gram17_left_eq : splitChild? row10458Orientation.signs box10458_9_gram17_run32 0 0 3 9 (-113355062184256) false = box10458_9_gram17_left := by decide +kernel

private def box10458_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_9_gram17_run32 0 0 3 9 (-113355062184256) true).map Grid.toRows)
private def box10458_9_gram17_right : Option (Grid 12) := box10458_9_gram17_rightRows.map Grid.ofRows
private theorem box10458_9_gram17_right_eq : splitChild? row10458Orientation.signs box10458_9_gram17_run32 0 0 3 9 (-113355062184256) true = box10458_9_gram17_right := by decide +kernel

private def box10458_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_9_gram17_left.bind (run row10458Orientation.signs 27 0xba80a84080baa0b8b0a8b062b2a0a840a240a0b8b0a8a043b062b291213060a8b198a3979286a094b9a3a79398439043829132402130))).map Grid.toRows)
private def box10458_9_gram18_run0 : Option (Grid 12) := box10458_9_gram18_run0Rows.map Grid.ofRows
private theorem box10458_9_gram18_run0_eq : (box10458_9_gram17_left.bind (run row10458Orientation.signs 27 0xba80a84080baa0b8b0a8b062b2a0a840a240a0b8b0a8a043b062b291213060a8b198a3979286a094b9a3a79398439043829132402130)) = box10458_9_gram18_run0 := by decide +kernel

private theorem box10458_9_gram18_run : box10458_9_gram17_left.bind (run row10458Orientation.signs 27 0xba80a84080baa0b8b0a8b062b2a0a840a240a0b8b0a8a043b062b291213060a8b198a3979286a094b9a3a79398439043829132402130) = box10458_9_gram18_run0 :=
  box10458_9_gram18_run0_eq

def box10458_9_gram18 : Tree 12 := .close 27 0xba80a84080baa0b8b0a8b062b2a0a840a240a0b8b0a8a043b062b291213060a8b198a3979286a094b9a3a79398439043829132402130
private theorem box10458_9_gram18_checked : box10458_9_gram18.checkToFrom row10458Orientation.signs (fun _ => false) box10458_9_gram17_left = true :=
  Tree.checkToFrom_close_eq box10458_9_gram18_run (by decide +kernel)

private def box10458_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_9_gram17_right.bind (run row10458Orientation.signs 13 0xb2a3a24332404296928660a882b6b2a38270b3a8a39787939873))).map Grid.toRows)
private def box10458_9_gram19_run0 : Option (Grid 12) := box10458_9_gram19_run0Rows.map Grid.ofRows
private theorem box10458_9_gram19_run0_eq : (box10458_9_gram17_right.bind (run row10458Orientation.signs 13 0xb2a3a24332404296928660a882b6b2a38270b3a8a39787939873)) = box10458_9_gram19_run0 := by decide +kernel

private theorem box10458_9_gram19_run : box10458_9_gram17_right.bind (run row10458Orientation.signs 13 0xb2a3a24332404296928660a882b6b2a38270b3a8a39787939873) = box10458_9_gram19_run0 :=
  box10458_9_gram19_run0_eq

private def box10458_9_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_9_gram19_run0 0 0 3 4 (91417048944757) false).map Grid.toRows)
private def box10458_9_gram19_left : Option (Grid 12) := box10458_9_gram19_leftRows.map Grid.ofRows
private theorem box10458_9_gram19_left_eq : splitChild? row10458Orientation.signs box10458_9_gram19_run0 0 0 3 4 (91417048944757) false = box10458_9_gram19_left := by decide +kernel

private def box10458_9_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_9_gram19_run0 0 0 3 4 (91417048944757) true).map Grid.toRows)
private def box10458_9_gram19_right : Option (Grid 12) := box10458_9_gram19_rightRows.map Grid.ofRows
private theorem box10458_9_gram19_right_eq : splitChild? row10458Orientation.signs box10458_9_gram19_run0 0 0 3 4 (91417048944757) true = box10458_9_gram19_right := by decide +kernel

private def box10458_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_9_gram19_left.bind (run row10458Orientation.signs 12 0xb084b062b4a0b2a0b480a240a0b8b0a8a0438043b062a341))).map Grid.toRows)
private def box10458_9_gram20_run0 : Option (Grid 12) := box10458_9_gram20_run0Rows.map Grid.ofRows
private theorem box10458_9_gram20_run0_eq : (box10458_9_gram19_left.bind (run row10458Orientation.signs 12 0xb084b062b4a0b2a0b480a240a0b8b0a8a0438043b062a341)) = box10458_9_gram20_run0 := by decide +kernel

private theorem box10458_9_gram20_run : box10458_9_gram19_left.bind (run row10458Orientation.signs 12 0xb084b062b4a0b2a0b480a240a0b8b0a8a0438043b062a341) = box10458_9_gram20_run0 :=
  box10458_9_gram20_run0_eq

def box10458_9_gram20 : Tree 12 := .close 12 0xb084b062b4a0b2a0b480a240a0b8b0a8a0438043b062a341
private theorem box10458_9_gram20_checked : box10458_9_gram20.checkToFrom row10458Orientation.signs (fun _ => false) box10458_9_gram19_left = true :=
  Tree.checkToFrom_close_eq box10458_9_gram20_run (by decide +kernel)

private def box10458_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_9_gram19_right.bind (run row10458Orientation.signs 8 0xba80a840a0b8b0a8a0438043b0624031))).map Grid.toRows)
private def box10458_9_gram21_run0 : Option (Grid 12) := box10458_9_gram21_run0Rows.map Grid.ofRows
private theorem box10458_9_gram21_run0_eq : (box10458_9_gram19_right.bind (run row10458Orientation.signs 8 0xba80a840a0b8b0a8a0438043b0624031)) = box10458_9_gram21_run0 := by decide +kernel

private theorem box10458_9_gram21_run : box10458_9_gram19_right.bind (run row10458Orientation.signs 8 0xba80a840a0b8b0a8a0438043b0624031) = box10458_9_gram21_run0 :=
  box10458_9_gram21_run0_eq

def box10458_9_gram21 : Tree 12 := .close 8 0xba80a840a0b8b0a8a0438043b0624031
private theorem box10458_9_gram21_checked : box10458_9_gram21.checkToFrom row10458Orientation.signs (fun _ => false) box10458_9_gram19_right = true :=
  Tree.checkToFrom_close_eq box10458_9_gram21_run (by decide +kernel)

def box10458_9_gram19 : Tree 12 := .split 13 0xb2a3a24332404296928660a882b6b2a38270b3a8a39787939873 3 4 (91417048944757) box10458_9_gram20 box10458_9_gram21
private theorem box10458_9_gram19_checked : box10458_9_gram19.checkToFrom row10458Orientation.signs (fun _ => false) box10458_9_gram17_right = true :=
  Tree.checkToFrom_split_eq box10458_9_gram19_run box10458_9_gram19_left_eq box10458_9_gram19_right_eq box10458_9_gram20_checked box10458_9_gram21_checked

def box10458_9_gram17 : Tree 12 := .split 47 0x82b642969286b2a3a24382913240213082b642969286b2a382913240213082b642969286b2a38291324042969286a2438271829082b68273b271427021703240b19891a490a4b184b9a3718398738743a1438143a04380437043a3414031 3 9 (-113355062184256) box10458_9_gram18 box10458_9_gram19
private theorem box10458_9_gram17_checked : box10458_9_gram17.checkToFrom row10458Orientation.signs (fun _ => false) box10458_9_gram15_right = true :=
  Tree.checkToFrom_split_eq box10458_9_gram17_run box10458_9_gram17_left_eq box10458_9_gram17_right_eq box10458_9_gram18_checked box10458_9_gram19_checked

def box10458_9_gram15 : Tree 12 := .split 18 0xb084b4a3a183b083b3a8a397a741a183a341a098a397a1977183a741a041a19887939873 3 4 (85548821826316) box10458_9_gram16 box10458_9_gram17
private theorem box10458_9_gram15_checked : box10458_9_gram15.checkToFrom row10458Orientation.signs (fun _ => false) box10458_9_gram14_left = true :=
  Tree.checkToFrom_split_eq box10458_9_gram15_run box10458_9_gram15_left_eq box10458_9_gram15_right_eq box10458_9_gram16_checked box10458_9_gram17_checked

private def box10458_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_9_gram14_right.bind (run row10458Orientation.signs 32 0x928682313290213082b69286b2a3823132909286b3a8a39782b6b084b4a3b2a3a741a341823132902130b3a8a397b0a692767693a183a043a741a34163a8a397a1976390a74060a8a09871838273a0413290a198a0948793987390739031))).map Grid.toRows)
private def box10458_9_gram22_run0 : Option (Grid 12) := box10458_9_gram22_run0Rows.map Grid.ofRows
private theorem box10458_9_gram22_run0_eq : (box10458_9_gram14_right.bind (run row10458Orientation.signs 32 0x928682313290213082b69286b2a3823132909286b3a8a39782b6b084b4a3b2a3a741a341823132902130b3a8a397b0a692767693a183a043a741a34163a8a397a1976390a74060a8a09871838273a0413290a198a0948793987390739031)) = box10458_9_gram22_run0 := by decide +kernel

private def box10458_9_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_9_gram22_run0.bind (run row10458Orientation.signs 15 0x928682313290213082b69286b2a3823132909286b3a8a39782b6b084b4a3))).map Grid.toRows)
private def box10458_9_gram22_run32 : Option (Grid 12) := box10458_9_gram22_run32Rows.map Grid.ofRows
private theorem box10458_9_gram22_run32_eq : (box10458_9_gram22_run0.bind (run row10458Orientation.signs 15 0x928682313290213082b69286b2a3823132909286b3a8a39782b6b084b4a3)) = box10458_9_gram22_run32 := by decide +kernel

private theorem box10458_9_gram22_run : box10458_9_gram14_right.bind (run row10458Orientation.signs 47 0x928682313290213082b69286b2a3823132909286b3a8a39782b6b084b4a3b2a3a741a341823132902130b3a8a397b0a692767693a183a043a741a34163a8a397a1976390a74060a8a09871838273a0413290a198a0948793987390739031) = box10458_9_gram22_run32 :=
  run_from_eq row10458Orientation.signs 32 15 0x928682313290213082b69286b2a3823132909286b3a8a39782b6b084b4a3b2a3a741a341823132902130b3a8a397b0a692767693a183a043a741a34163a8a397a1976390a74060a8a09871838273a0413290a198a0948793987390739031 box10458_9_gram22_run0_eq (box10458_9_gram22_run32_eq)

private def box10458_9_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_9_gram22_run32 0 0 3 4 (85548821826316) false).map Grid.toRows)
private def box10458_9_gram22_left : Option (Grid 12) := box10458_9_gram22_leftRows.map Grid.ofRows
private theorem box10458_9_gram22_left_eq : splitChild? row10458Orientation.signs box10458_9_gram22_run32 0 0 3 4 (85548821826316) false = box10458_9_gram22_left := by decide +kernel

private def box10458_9_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_9_gram22_run32 0 0 3 4 (85548821826316) true).map Grid.toRows)
private def box10458_9_gram22_right : Option (Grid 12) := box10458_9_gram22_rightRows.map Grid.ofRows
private theorem box10458_9_gram22_right_eq : splitChild? row10458Orientation.signs box10458_9_gram22_run32 0 0 3 4 (85548821826316) true = box10458_9_gram22_right := by decide +kernel

private def box10458_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_9_gram22_left.bind (run row10458Orientation.signs 3 0x907390437043))).map Grid.toRows)
private def box10458_9_gram23_run0 : Option (Grid 12) := box10458_9_gram23_run0Rows.map Grid.ofRows
private theorem box10458_9_gram23_run0_eq : (box10458_9_gram22_left.bind (run row10458Orientation.signs 3 0x907390437043)) = box10458_9_gram23_run0 := by decide +kernel

private theorem box10458_9_gram23_run : box10458_9_gram22_left.bind (run row10458Orientation.signs 3 0x907390437043) = box10458_9_gram23_run0 :=
  box10458_9_gram23_run0_eq

def box10458_9_gram23 : Tree 12 := .close 3 0x907390437043
private theorem box10458_9_gram23_checked : box10458_9_gram23.checkToFrom row10458Orientation.signs (fun _ => false) box10458_9_gram22_left = true :=
  Tree.checkToFrom_close_eq box10458_9_gram23_run (by decide +kernel)

private def box10458_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_9_gram22_right.bind (run row10458Orientation.signs 32 0xb09690b4b9a4b0a4b974b743b062b4a0b3a0b2a0ba80b480a840a340a24060baa0b8b0a8a043b062a397b2a3a78390738743a24380437043a3414231403132902130))).map Grid.toRows)
private def box10458_9_gram24_run0 : Option (Grid 12) := box10458_9_gram24_run0Rows.map Grid.ofRows
private theorem box10458_9_gram24_run0_eq : (box10458_9_gram22_right.bind (run row10458Orientation.signs 32 0xb09690b4b9a4b0a4b974b743b062b4a0b3a0b2a0ba80b480a840a340a24060baa0b8b0a8a043b062a397b2a3a78390738743a24380437043a3414231403132902130)) = box10458_9_gram24_run0 := by decide +kernel

private def box10458_9_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_9_gram24_run0.bind (run row10458Orientation.signs 1 0xb096))).map Grid.toRows)
private def box10458_9_gram24_run32 : Option (Grid 12) := box10458_9_gram24_run32Rows.map Grid.ofRows
private theorem box10458_9_gram24_run32_eq : (box10458_9_gram24_run0.bind (run row10458Orientation.signs 1 0xb096)) = box10458_9_gram24_run32 := by decide +kernel

private theorem box10458_9_gram24_run : box10458_9_gram22_right.bind (run row10458Orientation.signs 33 0xb09690b4b9a4b0a4b974b743b062b4a0b3a0b2a0ba80b480a840a340a24060baa0b8b0a8a043b062a397b2a3a78390738743a24380437043a3414231403132902130) = box10458_9_gram24_run32 :=
  run_from_eq row10458Orientation.signs 32 1 0xb09690b4b9a4b0a4b974b743b062b4a0b3a0b2a0ba80b480a840a340a24060baa0b8b0a8a043b062a397b2a3a78390738743a24380437043a3414231403132902130 box10458_9_gram24_run0_eq (box10458_9_gram24_run32_eq)

def box10458_9_gram24 : Tree 12 := .close 33 0xb09690b4b9a4b0a4b974b743b062b4a0b3a0b2a0ba80b480a840a340a24060baa0b8b0a8a043b062a397b2a3a78390738743a24380437043a3414231403132902130
private theorem box10458_9_gram24_checked : box10458_9_gram24.checkToFrom row10458Orientation.signs (fun _ => false) box10458_9_gram22_right = true :=
  Tree.checkToFrom_close_eq box10458_9_gram24_run (by decide +kernel)

def box10458_9_gram22 : Tree 12 := .split 47 0x928682313290213082b69286b2a3823132909286b3a8a39782b6b084b4a3b2a3a741a341823132902130b3a8a397b0a692767693a183a043a741a34163a8a397a1976390a74060a8a09871838273a0413290a198a0948793987390739031 3 4 (85548821826316) box10458_9_gram23 box10458_9_gram24
private theorem box10458_9_gram22_checked : box10458_9_gram22.checkToFrom row10458Orientation.signs (fun _ => false) box10458_9_gram14_right = true :=
  Tree.checkToFrom_split_eq box10458_9_gram22_run box10458_9_gram22_left_eq box10458_9_gram22_right_eq box10458_9_gram23_checked box10458_9_gram24_checked

def box10458_9_gram14 : Tree 12 := .split 11 0x71838743427032708740907381438043704390414031 3 9 (-102814389757872) box10458_9_gram15 box10458_9_gram22
private theorem box10458_9_gram14_checked : box10458_9_gram14.checkToFrom row10458Orientation.signs (fun _ => false) box10458_9_gram12_right = true :=
  Tree.checkToFrom_split_eq box10458_9_gram14_run box10458_9_gram14_left_eq box10458_9_gram14_right_eq box10458_9_gram15_checked box10458_9_gram22_checked

def box10458_9_gram12 : Tree 12 := .split 0 0x0 3 4 (73812367589434) box10458_9_gram13 box10458_9_gram14
private theorem box10458_9_gram12_checked : box10458_9_gram12.checkToFrom row10458Orientation.signs (fun _ => false) box10458_9_gram11_left = true :=
  Tree.checkToFrom_split_eq box10458_9_gram12_run box10458_9_gram12_left_eq box10458_9_gram12_right_eq box10458_9_gram13_checked box10458_9_gram14_checked

private def box10458_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_9_gram11_right.bind (run row10458Orientation.signs 10 0x4391934143909130931090737043703232979031))).map Grid.toRows)
private def box10458_9_gram25_run0 : Option (Grid 12) := box10458_9_gram25_run0Rows.map Grid.ofRows
private theorem box10458_9_gram25_run0_eq : (box10458_9_gram11_right.bind (run row10458Orientation.signs 10 0x4391934143909130931090737043703232979031)) = box10458_9_gram25_run0 := by decide +kernel

private theorem box10458_9_gram25_run : box10458_9_gram11_right.bind (run row10458Orientation.signs 10 0x4391934143909130931090737043703232979031) = box10458_9_gram25_run0 :=
  box10458_9_gram25_run0_eq

def box10458_9_gram25 : Tree 12 := .close 10 0x4391934143909130931090737043703232979031
private theorem box10458_9_gram25_checked : box10458_9_gram25.checkToFrom row10458Orientation.signs (fun _ => false) box10458_9_gram11_right = true :=
  Tree.checkToFrom_close_eq box10458_9_gram25_run (by decide +kernel)

def box10458_9_gram11 : Tree 12 := .split 6 0x403143809041403143804031 3 9 (-81733044905105) box10458_9_gram12 box10458_9_gram25
private theorem box10458_9_gram11_checked : box10458_9_gram11.checkToFrom row10458Orientation.signs (fun _ => false) box10458_9_gram10_left = true :=
  Tree.checkToFrom_split_eq box10458_9_gram11_run box10458_9_gram11_left_eq box10458_9_gram11_right_eq box10458_9_gram12_checked box10458_9_gram25_checked

private def box10458_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_9_gram10_right.bind (run row10458Orientation.signs 32 0xa04142314031324021304310a19790a4718387438143a0438043a741a341a0414231403132402130431042314031324021304310a1974271a741823140313240823021304310814342314031324021304310a1989874718387438143804342314031327087404310704370324031431040314310))).map Grid.toRows)
private def box10458_9_gram26_run0 : Option (Grid 12) := box10458_9_gram26_run0Rows.map Grid.ofRows
private theorem box10458_9_gram26_run0_eq : (box10458_9_gram10_right.bind (run row10458Orientation.signs 32 0xa04142314031324021304310a19790a4718387438143a0438043a741a341a0414231403132402130431042314031324021304310a1974271a741823140313240823021304310814342314031324021304310a1989874718387438143804342314031327087404310704370324031431040314310)) = box10458_9_gram26_run0 := by decide +kernel

private def box10458_9_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_9_gram26_run0.bind (run row10458Orientation.signs 26 0xa04142314031324021304310a19790a4718387438143a0438043a741a341a0414231403132402130431042314031324021304310))).map Grid.toRows)
private def box10458_9_gram26_run32 : Option (Grid 12) := box10458_9_gram26_run32Rows.map Grid.ofRows
private theorem box10458_9_gram26_run32_eq : (box10458_9_gram26_run0.bind (run row10458Orientation.signs 26 0xa04142314031324021304310a19790a4718387438143a0438043a741a341a0414231403132402130431042314031324021304310)) = box10458_9_gram26_run32 := by decide +kernel

private theorem box10458_9_gram26_run : box10458_9_gram10_right.bind (run row10458Orientation.signs 58 0xa04142314031324021304310a19790a4718387438143a0438043a741a341a0414231403132402130431042314031324021304310a1974271a741823140313240823021304310814342314031324021304310a1989874718387438143804342314031327087404310704370324031431040314310) = box10458_9_gram26_run32 :=
  run_from_eq row10458Orientation.signs 32 26 0xa04142314031324021304310a19790a4718387438143a0438043a741a341a0414231403132402130431042314031324021304310a1974271a741823140313240823021304310814342314031324021304310a1989874718387438143804342314031327087404310704370324031431040314310 box10458_9_gram26_run0_eq (box10458_9_gram26_run32_eq)

private def box10458_9_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_9_gram26_run32 0 0 3 9 (-81733044905105) false).map Grid.toRows)
private def box10458_9_gram26_left : Option (Grid 12) := box10458_9_gram26_leftRows.map Grid.ofRows
private theorem box10458_9_gram26_left_eq : splitChild? row10458Orientation.signs box10458_9_gram26_run32 0 0 3 9 (-81733044905105) false = box10458_9_gram26_left := by decide +kernel

private def box10458_9_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_9_gram26_run32 0 0 3 9 (-81733044905105) true).map Grid.toRows)
private def box10458_9_gram26_right : Option (Grid 12) := box10458_9_gram26_rightRows.map Grid.ofRows
private theorem box10458_9_gram26_right_eq : splitChild? row10458Orientation.signs box10458_9_gram26_run32 0 0 3 9 (-81733044905105) true = box10458_9_gram26_right := by decide +kernel

private def box10458_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_9_gram26_left.bind (run row10458Orientation.signs 32 0xb05454a350b250a2a3425342b042504254b0a2b042b0b4a0b2a042a0ba80b480a280a840a340a240a0b882b6b2a3a243b062423132402130b0a842969286b2a3a243a0438043b0624231a84032402130431086bab3a860a882b642969286b2a398738743a243a043804350438271a34142314031a84032402130431086ba82b6b2a3a243a0438043a34142314031a84032402130431086bab3a8a397804342314031a840324021304310))).map Grid.toRows)
private def box10458_9_gram27_run0 : Option (Grid 12) := box10458_9_gram27_run0Rows.map Grid.ofRows
private theorem box10458_9_gram27_run0_eq : (box10458_9_gram26_left.bind (run row10458Orientation.signs 32 0xb05454a350b250a2a3425342b042504254b0a2b042b0b4a0b2a042a0ba80b480a280a840a340a240a0b882b6b2a3a243b062423132402130b0a842969286b2a3a243a0438043b0624231a84032402130431086bab3a860a882b642969286b2a398738743a243a043804350438271a34142314031a84032402130431086ba82b6b2a3a243a0438043a34142314031a84032402130431086bab3a8a397804342314031a840324021304310)) = box10458_9_gram27_run0 := by decide +kernel

private def box10458_9_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_9_gram27_run0.bind (run row10458Orientation.signs 32 0xb05454a350b250a2a3425342b042504254b0a2b042b0b4a0b2a042a0ba80b480a280a840a340a240a0b882b6b2a3a243b062423132402130b0a842969286b2a3a243a0438043b0624231a84032402130431086bab3a860a882b642969286b2a398738743a243a0438043))).map Grid.toRows)
private def box10458_9_gram27_run32 : Option (Grid 12) := box10458_9_gram27_run32Rows.map Grid.ofRows
private theorem box10458_9_gram27_run32_eq : (box10458_9_gram27_run0.bind (run row10458Orientation.signs 32 0xb05454a350b250a2a3425342b042504254b0a2b042b0b4a0b2a042a0ba80b480a280a840a340a240a0b882b6b2a3a243b062423132402130b0a842969286b2a3a243a0438043b0624231a84032402130431086bab3a860a882b642969286b2a398738743a243a0438043)) = box10458_9_gram27_run32 := by decide +kernel

private def box10458_9_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_9_gram27_run32.bind (run row10458Orientation.signs 21 0xb05454a350b250a2a3425342b042504254b0a2b042b0b4a0b2a042a0ba80b480a280a840a340a240a0b8))).map Grid.toRows)
private def box10458_9_gram27_run64 : Option (Grid 12) := box10458_9_gram27_run64Rows.map Grid.ofRows
private theorem box10458_9_gram27_run64_eq : (box10458_9_gram27_run32.bind (run row10458Orientation.signs 21 0xb05454a350b250a2a3425342b042504254b0a2b042b0b4a0b2a042a0ba80b480a280a840a340a240a0b8)) = box10458_9_gram27_run64 := by decide +kernel

private theorem box10458_9_gram27_run : box10458_9_gram26_left.bind (run row10458Orientation.signs 85 0xb05454a350b250a2a3425342b042504254b0a2b042b0b4a0b2a042a0ba80b480a280a840a340a240a0b882b6b2a3a243b062423132402130b0a842969286b2a3a243a0438043b0624231a84032402130431086bab3a860a882b642969286b2a398738743a243a043804350438271a34142314031a84032402130431086ba82b6b2a3a243a0438043a34142314031a84032402130431086bab3a8a397804342314031a840324021304310) = box10458_9_gram27_run64 :=
  run_from_eq row10458Orientation.signs 32 53 0xb05454a350b250a2a3425342b042504254b0a2b042b0b4a0b2a042a0ba80b480a280a840a340a240a0b882b6b2a3a243b062423132402130b0a842969286b2a3a243a0438043b0624231a84032402130431086bab3a860a882b642969286b2a398738743a243a043804350438271a34142314031a84032402130431086ba82b6b2a3a243a0438043a34142314031a84032402130431086bab3a8a397804342314031a840324021304310 box10458_9_gram27_run0_eq (run_from_eq row10458Orientation.signs 32 21 0xb05454a350b250a2a3425342b042504254b0a2b042b0b4a0b2a042a0ba80b480a280a840a340a240a0b882b6b2a3a243b062423132402130b0a842969286b2a3a243a0438043b0624231a84032402130431086bab3a860a882b642969286b2a398738743a243a0438043 box10458_9_gram27_run32_eq (box10458_9_gram27_run64_eq))

def box10458_9_gram27 : Tree 12 := .close 85 0xb05454a350b250a2a3425342b042504254b0a2b042b0b4a0b2a042a0ba80b480a280a840a340a240a0b882b6b2a3a243b062423132402130b0a842969286b2a3a243a0438043b0624231a84032402130431086bab3a860a882b642969286b2a398738743a243a043804350438271a34142314031a84032402130431086ba82b6b2a3a243a0438043a34142314031a84032402130431086bab3a8a397804342314031a840324021304310
private theorem box10458_9_gram27_checked : box10458_9_gram27.checkToFrom row10458Orientation.signs (fun _ => false) box10458_9_gram26_left = true :=
  Tree.checkToFrom_close_eq box10458_9_gram27_run (by decide +kernel)

private def box10458_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_9_gram26_right.bind (run row10458Orientation.signs 5 0x40939073704393729230))).map Grid.toRows)
private def box10458_9_gram28_run0 : Option (Grid 12) := box10458_9_gram28_run0Rows.map Grid.ofRows
private theorem box10458_9_gram28_run0_eq : (box10458_9_gram26_right.bind (run row10458Orientation.signs 5 0x40939073704393729230)) = box10458_9_gram28_run0 := by decide +kernel

private theorem box10458_9_gram28_run : box10458_9_gram26_right.bind (run row10458Orientation.signs 5 0x40939073704393729230) = box10458_9_gram28_run0 :=
  box10458_9_gram28_run0_eq

def box10458_9_gram28 : Tree 12 := .close 5 0x40939073704393729230
private theorem box10458_9_gram28_checked : box10458_9_gram28.checkToFrom row10458Orientation.signs (fun _ => false) box10458_9_gram26_right = true :=
  Tree.checkToFrom_close_eq box10458_9_gram28_run (by decide +kernel)

def box10458_9_gram26 : Tree 12 := .split 58 0xa04142314031324021304310a19790a4718387438143a0438043a741a341a0414231403132402130431042314031324021304310a1974271a741823140313240823021304310814342314031324021304310a1989874718387438143804342314031327087404310704370324031431040314310 3 9 (-81733044905105) box10458_9_gram27 box10458_9_gram28
private theorem box10458_9_gram26_checked : box10458_9_gram26.checkToFrom row10458Orientation.signs (fun _ => false) box10458_9_gram10_right = true :=
  Tree.checkToFrom_split_eq box10458_9_gram26_run box10458_9_gram26_left_eq box10458_9_gram26_right_eq box10458_9_gram27_checked box10458_9_gram28_checked

def box10458_9_gram10 : Tree 12 := .split 13 0x4031438043104031438043104031438043104031438040314380 3 4 (97285276063198) box10458_9_gram11 box10458_9_gram26
private theorem box10458_9_gram10_checked : box10458_9_gram10.checkToFrom row10458Orientation.signs (fun _ => false) box10458_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box10458_9_gram10_run box10458_9_gram10_left_eq box10458_9_gram10_right_eq box10458_9_gram11_checked box10458_9_gram26_checked

def box10458_9_gram0 : Tree 12 := .split 10 0x4271213086bab4a8429742969276a79293723270 3 9 (-123895734610639) box10458_9_gram1 box10458_9_gram10
private theorem box10458_9_gram0_checked : box10458_9_gram0.checkToFrom row10458Orientation.signs (fun _ => false) box10458_9_start = true :=
  Tree.checkToFrom_split_eq box10458_9_gram0_run box10458_9_gram0_left_eq box10458_9_gram0_right_eq box10458_9_gram1_checked box10458_9_gram10_checked

def box10458_9 : CoherenceTree 12 := .box box10458_9_gram0

theorem box10458_9_checked : box10458_9.withAngles row10458Pattern row10458Orientation.signs row10458Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10458Pattern) (s := row10458Orientation.signs) (cuts := row10458Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box10458_9_gram0)
    box10458_9_start_eq box10458_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
