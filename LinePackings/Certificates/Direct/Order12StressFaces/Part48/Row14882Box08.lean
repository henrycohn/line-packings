module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part48.Row14882Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part48.Row14882Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 14882 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box14882_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row14882Pattern row14882Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box14882_8_start : Option (Grid 12) := box14882_8_startRows.map Grid.ofRows
private theorem box14882_8_start_eq : (some (angleStart row14882Pattern row14882Cuts (206743370393976, 207112806300908))) = box14882_8_start := by decide +kernel

private def box14882_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_8_start.bind (run row14882Orientation.signs 4 0x928675b35183b973))).map Grid.toRows)
private def box14882_8_gram0_run0 : Option (Grid 12) := box14882_8_gram0_run0Rows.map Grid.ofRows
private theorem box14882_8_gram0_run0_eq : (box14882_8_start.bind (run row14882Orientation.signs 4 0x928675b35183b973)) = box14882_8_gram0_run0 := by decide +kernel

private theorem box14882_8_gram0_run : box14882_8_start.bind (run row14882Orientation.signs 4 0x928675b35183b973) = box14882_8_gram0_run0 :=
  box14882_8_gram0_run0_eq

private def box14882_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_8_gram0_run0 0 0 2 7 (114671920349500) false).map Grid.toRows)
private def box14882_8_gram0_left : Option (Grid 12) := box14882_8_gram0_leftRows.map Grid.ofRows
private theorem box14882_8_gram0_left_eq : splitChild? row14882Orientation.signs box14882_8_gram0_run0 0 0 2 7 (114671920349500) false = box14882_8_gram0_left := by decide +kernel

private def box14882_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_8_gram0_run0 0 0 2 7 (114671920349500) true).map Grid.toRows)
private def box14882_8_gram0_right : Option (Grid 12) := box14882_8_gram0_rightRows.map Grid.ofRows
private theorem box14882_8_gram0_right_eq : splitChild? row14882Orientation.signs box14882_8_gram0_run0 0 0 2 7 (114671920349500) true = box14882_8_gram0_right := by decide +kernel

private theorem box14882_8_gram1_run : box14882_8_gram0_left.bind (run row14882Orientation.signs 0 0x0) = box14882_8_gram0_left :=
  run_from_zero row14882Orientation.signs 0 box14882_8_gram0_left

private def box14882_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_8_gram0_left 0 0 2 3 (87516924182672) false).map Grid.toRows)
private def box14882_8_gram1_left : Option (Grid 12) := box14882_8_gram1_leftRows.map Grid.ofRows
private theorem box14882_8_gram1_left_eq : splitChild? row14882Orientation.signs box14882_8_gram0_left 0 0 2 3 (87516924182672) false = box14882_8_gram1_left := by decide +kernel

private def box14882_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_8_gram0_left 0 0 2 3 (87516924182672) true).map Grid.toRows)
private def box14882_8_gram1_right : Option (Grid 12) := box14882_8_gram1_rightRows.map Grid.ofRows
private theorem box14882_8_gram1_right_eq : splitChild? row14882Orientation.signs box14882_8_gram0_left 0 0 2 3 (87516924182672) true = box14882_8_gram1_right := by decide +kernel

private def box14882_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_8_gram1_left.bind (run row14882Orientation.signs 3 0x612092712130))).map Grid.toRows)
private def box14882_8_gram2_run0 : Option (Grid 12) := box14882_8_gram2_run0Rows.map Grid.ofRows
private theorem box14882_8_gram2_run0_eq : (box14882_8_gram1_left.bind (run row14882Orientation.signs 3 0x612092712130)) = box14882_8_gram2_run0 := by decide +kernel

private theorem box14882_8_gram2_run : box14882_8_gram1_left.bind (run row14882Orientation.signs 3 0x612092712130) = box14882_8_gram2_run0 :=
  box14882_8_gram2_run0_eq

private def box14882_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_8_gram2_run0 0 0 2 7 (68451477373796) false).map Grid.toRows)
private def box14882_8_gram2_left : Option (Grid 12) := box14882_8_gram2_leftRows.map Grid.ofRows
private theorem box14882_8_gram2_left_eq : splitChild? row14882Orientation.signs box14882_8_gram2_run0 0 0 2 7 (68451477373796) false = box14882_8_gram2_left := by decide +kernel

private def box14882_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_8_gram2_run0 0 0 2 7 (68451477373796) true).map Grid.toRows)
private def box14882_8_gram2_right : Option (Grid 12) := box14882_8_gram2_rightRows.map Grid.ofRows
private theorem box14882_8_gram2_right_eq : splitChild? row14882Orientation.signs box14882_8_gram2_run0 0 0 2 7 (68451477373796) true = box14882_8_gram2_right := by decide +kernel

private theorem box14882_8_gram3_run : box14882_8_gram2_left.bind (run row14882Orientation.signs 0 0x0) = box14882_8_gram2_left :=
  run_from_zero row14882Orientation.signs 0 box14882_8_gram2_left

private def box14882_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_8_gram2_left 0 0 2 3 (54873979290382) false).map Grid.toRows)
private def box14882_8_gram3_left : Option (Grid 12) := box14882_8_gram3_leftRows.map Grid.ofRows
private theorem box14882_8_gram3_left_eq : splitChild? row14882Orientation.signs box14882_8_gram2_left 0 0 2 3 (54873979290382) false = box14882_8_gram3_left := by decide +kernel

private def box14882_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_8_gram2_left 0 0 2 3 (54873979290382) true).map Grid.toRows)
private def box14882_8_gram3_right : Option (Grid 12) := box14882_8_gram3_rightRows.map Grid.ofRows
private theorem box14882_8_gram3_right_eq : splitChild? row14882Orientation.signs box14882_8_gram2_left 0 0 2 3 (54873979290382) true = box14882_8_gram3_right := by decide +kernel

private def box14882_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_8_gram3_left.bind (run row14882Orientation.signs 15 0x82656582b83282656582826565828265658286528273b253b87282712130))).map Grid.toRows)
private def box14882_8_gram4_run0 : Option (Grid 12) := box14882_8_gram4_run0Rows.map Grid.ofRows
private theorem box14882_8_gram4_run0_eq : (box14882_8_gram3_left.bind (run row14882Orientation.signs 15 0x82656582b83282656582826565828265658286528273b253b87282712130)) = box14882_8_gram4_run0 := by decide +kernel

private theorem box14882_8_gram4_run : box14882_8_gram3_left.bind (run row14882Orientation.signs 15 0x82656582b83282656582826565828265658286528273b253b87282712130) = box14882_8_gram4_run0 :=
  box14882_8_gram4_run0_eq

private def box14882_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_8_gram4_run0 0 0 2 7 (45341255885944) false).map Grid.toRows)
private def box14882_8_gram4_left : Option (Grid 12) := box14882_8_gram4_leftRows.map Grid.ofRows
private theorem box14882_8_gram4_left_eq : splitChild? row14882Orientation.signs box14882_8_gram4_run0 0 0 2 7 (45341255885944) false = box14882_8_gram4_left := by decide +kernel

private def box14882_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_8_gram4_run0 0 0 2 7 (45341255885944) true).map Grid.toRows)
private def box14882_8_gram4_right : Option (Grid 12) := box14882_8_gram4_rightRows.map Grid.ofRows
private theorem box14882_8_gram4_right_eq : splitChild? row14882Orientation.signs box14882_8_gram4_run0 0 0 2 7 (45341255885944) true = box14882_8_gram4_right := by decide +kernel

private def box14882_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_8_gram4_left.bind (run row14882Orientation.signs 31 0x21a6a296a286a1b4b1a4ba9296826182b9729672b1726172a16286527132728192718271618021303210329892872187a286b28592738273817260727132))).map Grid.toRows)
private def box14882_8_gram5_run0 : Option (Grid 12) := box14882_8_gram5_run0Rows.map Grid.ofRows
private theorem box14882_8_gram5_run0_eq : (box14882_8_gram4_left.bind (run row14882Orientation.signs 31 0x21a6a296a286a1b4b1a4ba9296826182b9729672b1726172a16286527132728192718271618021303210329892872187a286b28592738273817260727132)) = box14882_8_gram5_run0 := by decide +kernel

private theorem box14882_8_gram5_run : box14882_8_gram4_left.bind (run row14882Orientation.signs 31 0x21a6a296a286a1b4b1a4ba9296826182b9729672b1726172a16286527132728192718271618021303210329892872187a286b28592738273817260727132) = box14882_8_gram5_run0 :=
  box14882_8_gram5_run0_eq

def box14882_8_gram5 : Tree 12 := .close 31 0x21a6a296a286a1b4b1a4ba9296826182b9729672b1726172a16286527132728192718271618021303210329892872187a286b28592738273817260727132
private theorem box14882_8_gram5_checked : box14882_8_gram5.checkToFrom row14882Orientation.signs (fun _ => false) box14882_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box14882_8_gram5_run (by decide +kernel)

private def box14882_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_8_gram4_right.bind (run row14882Orientation.signs 5 0x82656532637260727032))).map Grid.toRows)
private def box14882_8_gram6_run0 : Option (Grid 12) := box14882_8_gram6_run0Rows.map Grid.ofRows
private theorem box14882_8_gram6_run0_eq : (box14882_8_gram4_right.bind (run row14882Orientation.signs 5 0x82656532637260727032)) = box14882_8_gram6_run0 := by decide +kernel

private theorem box14882_8_gram6_run : box14882_8_gram4_right.bind (run row14882Orientation.signs 5 0x82656532637260727032) = box14882_8_gram6_run0 :=
  box14882_8_gram6_run0_eq

private def box14882_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_8_gram6_run0 0 0 2 3 (38552506844237) false).map Grid.toRows)
private def box14882_8_gram6_left : Option (Grid 12) := box14882_8_gram6_leftRows.map Grid.ofRows
private theorem box14882_8_gram6_left_eq : splitChild? row14882Orientation.signs box14882_8_gram6_run0 0 0 2 3 (38552506844237) false = box14882_8_gram6_left := by decide +kernel

private def box14882_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_8_gram6_run0 0 0 2 3 (38552506844237) true).map Grid.toRows)
private def box14882_8_gram6_right : Option (Grid 12) := box14882_8_gram6_rightRows.map Grid.ofRows
private theorem box14882_8_gram6_right_eq : splitChild? row14882Orientation.signs box14882_8_gram6_run0 0 0 2 3 (38552506844237) true = box14882_8_gram6_right := by decide +kernel

private def box14882_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_8_gram6_left.bind (run row14882Orientation.signs 32 0x927696a5a58295826582a562a281a861a890a180618086a99587a5868265a1b4ba92a892b972a06260527532b132a281a081a861a0316180a1b4b253ba92a892658253825082b9729672b3728652b132a2865086b285826596839273827380736172a362b832653270322130))).map Grid.toRows)
private def box14882_8_gram7_run0 : Option (Grid 12) := box14882_8_gram7_run0Rows.map Grid.ofRows
private theorem box14882_8_gram7_run0_eq : (box14882_8_gram6_left.bind (run row14882Orientation.signs 32 0x927696a5a58295826582a562a281a861a890a180618086a99587a5868265a1b4ba92a892b972a06260527532b132a281a081a861a0316180a1b4b253ba92a892658253825082b9729672b3728652b132a2865086b285826596839273827380736172a362b832653270322130)) = box14882_8_gram7_run0 := by decide +kernel

private def box14882_8_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_8_gram7_run0.bind (run row14882Orientation.signs 22 0x927696a5a58295826582a562a281a861a890a180618086a99587a5868265a1b4ba92a892b972a06260527532))).map Grid.toRows)
private def box14882_8_gram7_run32 : Option (Grid 12) := box14882_8_gram7_run32Rows.map Grid.ofRows
private theorem box14882_8_gram7_run32_eq : (box14882_8_gram7_run0.bind (run row14882Orientation.signs 22 0x927696a5a58295826582a562a281a861a890a180618086a99587a5868265a1b4ba92a892b972a06260527532)) = box14882_8_gram7_run32 := by decide +kernel

private theorem box14882_8_gram7_run : box14882_8_gram6_left.bind (run row14882Orientation.signs 54 0x927696a5a58295826582a562a281a861a890a180618086a99587a5868265a1b4ba92a892b972a06260527532b132a281a081a861a0316180a1b4b253ba92a892658253825082b9729672b3728652b132a2865086b285826596839273827380736172a362b832653270322130) = box14882_8_gram7_run32 :=
  run_from_eq row14882Orientation.signs 32 22 0x927696a5a58295826582a562a281a861a890a180618086a99587a5868265a1b4ba92a892b972a06260527532b132a281a081a861a0316180a1b4b253ba92a892658253825082b9729672b3728652b132a2865086b285826596839273827380736172a362b832653270322130 box14882_8_gram7_run0_eq (box14882_8_gram7_run32_eq)

def box14882_8_gram7 : Tree 12 := .close 54 0x927696a5a58295826582a562a281a861a890a180618086a99587a5868265a1b4ba92a892b972a06260527532b132a281a081a861a0316180a1b4b253ba92a892658253825082b9729672b3728652b132a2865086b285826596839273827380736172a362b832653270322130
private theorem box14882_8_gram7_checked : box14882_8_gram7.checkToFrom row14882Orientation.signs (fun _ => false) box14882_8_gram6_left = true :=
  Tree.checkToFrom_close_eq box14882_8_gram7_run (by decide +kernel)

private def box14882_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_8_gram6_right.bind (run row14882Orientation.signs 23 0xb1a4ba92b972b172a1627132618092707230a296a286b28596839673927382738073b87263726072703272302130))).map Grid.toRows)
private def box14882_8_gram8_run0 : Option (Grid 12) := box14882_8_gram8_run0Rows.map Grid.ofRows
private theorem box14882_8_gram8_run0_eq : (box14882_8_gram6_right.bind (run row14882Orientation.signs 23 0xb1a4ba92b972b172a1627132618092707230a296a286b28596839673927382738073b87263726072703272302130)) = box14882_8_gram8_run0 := by decide +kernel

private theorem box14882_8_gram8_run : box14882_8_gram6_right.bind (run row14882Orientation.signs 23 0xb1a4ba92b972b172a1627132618092707230a296a286b28596839673927382738073b87263726072703272302130) = box14882_8_gram8_run0 :=
  box14882_8_gram8_run0_eq

def box14882_8_gram8 : Tree 12 := .close 23 0xb1a4ba92b972b172a1627132618092707230a296a286b28596839673927382738073b87263726072703272302130
private theorem box14882_8_gram8_checked : box14882_8_gram8.checkToFrom row14882Orientation.signs (fun _ => false) box14882_8_gram6_right = true :=
  Tree.checkToFrom_close_eq box14882_8_gram8_run (by decide +kernel)

def box14882_8_gram6 : Tree 12 := .split 5 0x82656532637260727032 2 3 (38552506844237) box14882_8_gram7 box14882_8_gram8
private theorem box14882_8_gram6_checked : box14882_8_gram6.checkToFrom row14882Orientation.signs (fun _ => false) box14882_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box14882_8_gram6_run box14882_8_gram6_left_eq box14882_8_gram6_right_eq box14882_8_gram7_checked box14882_8_gram8_checked

def box14882_8_gram4 : Tree 12 := .split 15 0x82656582b83282656582826565828265658286528273b253b87282712130 2 7 (45341255885944) box14882_8_gram5 box14882_8_gram6
private theorem box14882_8_gram4_checked : box14882_8_gram4.checkToFrom row14882Orientation.signs (fun _ => false) box14882_8_gram3_left = true :=
  Tree.checkToFrom_split_eq box14882_8_gram4_run box14882_8_gram4_left_eq box14882_8_gram4_right_eq box14882_8_gram5_checked box14882_8_gram6_checked

private def box14882_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_8_gram3_right.bind (run row14882Orientation.signs 1 0x7230))).map Grid.toRows)
private def box14882_8_gram9_run0 : Option (Grid 12) := box14882_8_gram9_run0Rows.map Grid.ofRows
private theorem box14882_8_gram9_run0_eq : (box14882_8_gram3_right.bind (run row14882Orientation.signs 1 0x7230)) = box14882_8_gram9_run0 := by decide +kernel

private theorem box14882_8_gram9_run : box14882_8_gram3_right.bind (run row14882Orientation.signs 1 0x7230) = box14882_8_gram9_run0 :=
  box14882_8_gram9_run0_eq

def box14882_8_gram9 : Tree 12 := .close 1 0x7230
private theorem box14882_8_gram9_checked : box14882_8_gram9.checkToFrom row14882Orientation.signs (fun _ => false) box14882_8_gram3_right = true :=
  Tree.checkToFrom_close_eq box14882_8_gram9_run (by decide +kernel)

def box14882_8_gram3 : Tree 12 := .split 0 0x0 2 3 (54873979290382) box14882_8_gram4 box14882_8_gram9
private theorem box14882_8_gram3_checked : box14882_8_gram3.checkToFrom row14882Orientation.signs (fun _ => false) box14882_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box14882_8_gram3_run box14882_8_gram3_left_eq box14882_8_gram3_right_eq box14882_8_gram4_checked box14882_8_gram9_checked

private theorem box14882_8_gram10_run : box14882_8_gram2_right.bind (run row14882Orientation.signs 0 0x0) = box14882_8_gram2_right :=
  run_from_zero row14882Orientation.signs 0 box14882_8_gram2_right

private def box14882_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_8_gram2_right 0 0 2 3 (54873979290382) false).map Grid.toRows)
private def box14882_8_gram10_left : Option (Grid 12) := box14882_8_gram10_leftRows.map Grid.ofRows
private theorem box14882_8_gram10_left_eq : splitChild? row14882Orientation.signs box14882_8_gram2_right 0 0 2 3 (54873979290382) false = box14882_8_gram10_left := by decide +kernel

private def box14882_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_8_gram2_right 0 0 2 3 (54873979290382) true).map Grid.toRows)
private def box14882_8_gram10_right : Option (Grid 12) := box14882_8_gram10_rightRows.map Grid.ofRows
private theorem box14882_8_gram10_right_eq : splitChild? row14882Orientation.signs box14882_8_gram2_right 0 0 2 3 (54873979290382) true = box14882_8_gram10_right := by decide +kernel

private theorem box14882_8_gram11_run : box14882_8_gram10_left.bind (run row14882Orientation.signs 0 0x0) = box14882_8_gram10_left :=
  run_from_zero row14882Orientation.signs 0 box14882_8_gram10_left

private def box14882_8_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_8_gram10_left 0 0 2 7 (91561698861648) false).map Grid.toRows)
private def box14882_8_gram11_left : Option (Grid 12) := box14882_8_gram11_leftRows.map Grid.ofRows
private theorem box14882_8_gram11_left_eq : splitChild? row14882Orientation.signs box14882_8_gram10_left 0 0 2 7 (91561698861648) false = box14882_8_gram11_left := by decide +kernel

private def box14882_8_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_8_gram10_left 0 0 2 7 (91561698861648) true).map Grid.toRows)
private def box14882_8_gram11_right : Option (Grid 12) := box14882_8_gram11_rightRows.map Grid.ofRows
private theorem box14882_8_gram11_right_eq : splitChild? row14882Orientation.signs box14882_8_gram10_left 0 0 2 7 (91561698861648) true = box14882_8_gram11_right := by decide +kernel

private def box14882_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_8_gram11_left.bind (run row14882Orientation.signs 8 0xb897b987b972b8726180927382736072))).map Grid.toRows)
private def box14882_8_gram12_run0 : Option (Grid 12) := box14882_8_gram12_run0Rows.map Grid.ofRows
private theorem box14882_8_gram12_run0_eq : (box14882_8_gram11_left.bind (run row14882Orientation.signs 8 0xb897b987b972b8726180927382736072)) = box14882_8_gram12_run0 := by decide +kernel

private theorem box14882_8_gram12_run : box14882_8_gram11_left.bind (run row14882Orientation.signs 8 0xb897b987b972b8726180927382736072) = box14882_8_gram12_run0 :=
  box14882_8_gram12_run0_eq

private def box14882_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_8_gram12_run0 0 0 2 3 (38552506844237) false).map Grid.toRows)
private def box14882_8_gram12_left : Option (Grid 12) := box14882_8_gram12_leftRows.map Grid.ofRows
private theorem box14882_8_gram12_left_eq : splitChild? row14882Orientation.signs box14882_8_gram12_run0 0 0 2 3 (38552506844237) false = box14882_8_gram12_left := by decide +kernel

private def box14882_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_8_gram12_run0 0 0 2 3 (38552506844237) true).map Grid.toRows)
private def box14882_8_gram12_right : Option (Grid 12) := box14882_8_gram12_rightRows.map Grid.ofRows
private theorem box14882_8_gram12_right_eq : splitChild? row14882Orientation.signs box14882_8_gram12_run0 0 0 2 3 (38552506844237) true = box14882_8_gram12_right := by decide +kernel

private def box14882_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_8_gram12_left.bind (run row14882Orientation.signs 12 0xb13286b7a286b285b632b897b97292738273b25363722130))).map Grid.toRows)
private def box14882_8_gram13_run0 : Option (Grid 12) := box14882_8_gram13_run0Rows.map Grid.ofRows
private theorem box14882_8_gram13_run0_eq : (box14882_8_gram12_left.bind (run row14882Orientation.signs 12 0xb13286b7a286b285b632b897b97292738273b25363722130)) = box14882_8_gram13_run0 := by decide +kernel

private theorem box14882_8_gram13_run : box14882_8_gram12_left.bind (run row14882Orientation.signs 12 0xb13286b7a286b285b632b897b97292738273b25363722130) = box14882_8_gram13_run0 :=
  box14882_8_gram13_run0_eq

private def box14882_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_8_gram13_run0 0 0 2 7 (80006588117722) false).map Grid.toRows)
private def box14882_8_gram13_left : Option (Grid 12) := box14882_8_gram13_leftRows.map Grid.ofRows
private theorem box14882_8_gram13_left_eq : splitChild? row14882Orientation.signs box14882_8_gram13_run0 0 0 2 7 (80006588117722) false = box14882_8_gram13_left := by decide +kernel

private def box14882_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_8_gram13_run0 0 0 2 7 (80006588117722) true).map Grid.toRows)
private def box14882_8_gram13_right : Option (Grid 12) := box14882_8_gram13_rightRows.map Grid.ofRows
private theorem box14882_8_gram13_right_eq : splitChild? row14882Orientation.signs box14882_8_gram13_run0 0 0 2 7 (80006588117722) true = box14882_8_gram13_right := by decide +kernel

private def box14882_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_8_gram13_left.bind (run row14882Orientation.signs 17 0xa731a721a321a296a1b4ba92b9729672b132a296a286b28596839673927382736372))).map Grid.toRows)
private def box14882_8_gram14_run0 : Option (Grid 12) := box14882_8_gram14_run0Rows.map Grid.ofRows
private theorem box14882_8_gram14_run0_eq : (box14882_8_gram13_left.bind (run row14882Orientation.signs 17 0xa731a721a321a296a1b4ba92b9729672b132a296a286b28596839673927382736372)) = box14882_8_gram14_run0 := by decide +kernel

private theorem box14882_8_gram14_run : box14882_8_gram13_left.bind (run row14882Orientation.signs 17 0xa731a721a321a296a1b4ba92b9729672b132a296a286b28596839673927382736372) = box14882_8_gram14_run0 :=
  box14882_8_gram14_run0_eq

def box14882_8_gram14 : Tree 12 := .close 17 0xa731a721a321a296a1b4ba92b9729672b132a296a286b28596839673927382736372
private theorem box14882_8_gram14_checked : box14882_8_gram14.checkToFrom row14882Orientation.signs (fun _ => false) box14882_8_gram13_left = true :=
  Tree.checkToFrom_close_eq box14882_8_gram14_run (by decide +kernel)

private def box14882_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_8_gram13_right.bind (run row14882Orientation.signs 20 0x72a1a271a76161a9a1b4a193ba92a762a3626132a281a896a296a1b4968392738273ba92b9726372))).map Grid.toRows)
private def box14882_8_gram15_run0 : Option (Grid 12) := box14882_8_gram15_run0Rows.map Grid.ofRows
private theorem box14882_8_gram15_run0_eq : (box14882_8_gram13_right.bind (run row14882Orientation.signs 20 0x72a1a271a76161a9a1b4a193ba92a762a3626132a281a896a296a1b4968392738273ba92b9726372)) = box14882_8_gram15_run0 := by decide +kernel

private theorem box14882_8_gram15_run : box14882_8_gram13_right.bind (run row14882Orientation.signs 20 0x72a1a271a76161a9a1b4a193ba92a762a3626132a281a896a296a1b4968392738273ba92b9726372) = box14882_8_gram15_run0 :=
  box14882_8_gram15_run0_eq

def box14882_8_gram15 : Tree 12 := .close 20 0x72a1a271a76161a9a1b4a193ba92a762a3626132a281a896a296a1b4968392738273ba92b9726372
private theorem box14882_8_gram15_checked : box14882_8_gram15.checkToFrom row14882Orientation.signs (fun _ => false) box14882_8_gram13_right = true :=
  Tree.checkToFrom_close_eq box14882_8_gram15_run (by decide +kernel)

def box14882_8_gram13 : Tree 12 := .split 12 0xb13286b7a286b285b632b897b97292738273b25363722130 2 7 (80006588117722) box14882_8_gram14 box14882_8_gram15
private theorem box14882_8_gram13_checked : box14882_8_gram13.checkToFrom row14882Orientation.signs (fun _ => false) box14882_8_gram12_left = true :=
  Tree.checkToFrom_split_eq box14882_8_gram13_run box14882_8_gram13_left_eq box14882_8_gram13_right_eq box14882_8_gram14_checked box14882_8_gram15_checked

private def box14882_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_8_gram12_right.bind (run row14882Orientation.signs 32 0x61a9918781a6a1b4a193a362a281ba90a89086b7b097a086a1b48193ba92a892b9729672a062b632b132b03260329130b097a286b285968392738273907380736372617271327032b0212130))).map Grid.toRows)
private def box14882_8_gram16_run0 : Option (Grid 12) := box14882_8_gram16_run0Rows.map Grid.ofRows
private theorem box14882_8_gram16_run0_eq : (box14882_8_gram12_right.bind (run row14882Orientation.signs 32 0x61a9918781a6a1b4a193a362a281ba90a89086b7b097a086a1b48193ba92a892b9729672a062b632b132b03260329130b097a286b285968392738273907380736372617271327032b0212130)) = box14882_8_gram16_run0 := by decide +kernel

private def box14882_8_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_8_gram16_run0.bind (run row14882Orientation.signs 6 0x61a9918781a6a1b4a193a362))).map Grid.toRows)
private def box14882_8_gram16_run32 : Option (Grid 12) := box14882_8_gram16_run32Rows.map Grid.ofRows
private theorem box14882_8_gram16_run32_eq : (box14882_8_gram16_run0.bind (run row14882Orientation.signs 6 0x61a9918781a6a1b4a193a362)) = box14882_8_gram16_run32 := by decide +kernel

private theorem box14882_8_gram16_run : box14882_8_gram12_right.bind (run row14882Orientation.signs 38 0x61a9918781a6a1b4a193a362a281ba90a89086b7b097a086a1b48193ba92a892b9729672a062b632b132b03260329130b097a286b285968392738273907380736372617271327032b0212130) = box14882_8_gram16_run32 :=
  run_from_eq row14882Orientation.signs 32 6 0x61a9918781a6a1b4a193a362a281ba90a89086b7b097a086a1b48193ba92a892b9729672a062b632b132b03260329130b097a286b285968392738273907380736372617271327032b0212130 box14882_8_gram16_run0_eq (box14882_8_gram16_run32_eq)

def box14882_8_gram16 : Tree 12 := .close 38 0x61a9918781a6a1b4a193a362a281ba90a89086b7b097a086a1b48193ba92a892b9729672a062b632b132b03260329130b097a286b285968392738273907380736372617271327032b0212130
private theorem box14882_8_gram16_checked : box14882_8_gram16.checkToFrom row14882Orientation.signs (fun _ => false) box14882_8_gram12_right = true :=
  Tree.checkToFrom_close_eq box14882_8_gram16_run (by decide +kernel)

def box14882_8_gram12 : Tree 12 := .split 8 0xb897b987b972b8726180927382736072 2 3 (38552506844237) box14882_8_gram13 box14882_8_gram16
private theorem box14882_8_gram12_checked : box14882_8_gram12.checkToFrom row14882Orientation.signs (fun _ => false) box14882_8_gram11_left = true :=
  Tree.checkToFrom_split_eq box14882_8_gram12_run box14882_8_gram12_left_eq box14882_8_gram12_right_eq box14882_8_gram13_checked box14882_8_gram16_checked

private def box14882_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_8_gram11_right.bind (run row14882Orientation.signs 9 0x86b7b897b972b6329273b253b87263726072))).map Grid.toRows)
private def box14882_8_gram17_run0 : Option (Grid 12) := box14882_8_gram17_run0Rows.map Grid.ofRows
private theorem box14882_8_gram17_run0_eq : (box14882_8_gram11_right.bind (run row14882Orientation.signs 9 0x86b7b897b972b6329273b253b87263726072)) = box14882_8_gram17_run0 := by decide +kernel

private theorem box14882_8_gram17_run : box14882_8_gram11_right.bind (run row14882Orientation.signs 9 0x86b7b897b972b6329273b253b87263726072) = box14882_8_gram17_run0 :=
  box14882_8_gram17_run0_eq

private def box14882_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_8_gram17_run0 0 0 2 3 (38552506844237) false).map Grid.toRows)
private def box14882_8_gram17_left : Option (Grid 12) := box14882_8_gram17_leftRows.map Grid.ofRows
private theorem box14882_8_gram17_left_eq : splitChild? row14882Orientation.signs box14882_8_gram17_run0 0 0 2 3 (38552506844237) false = box14882_8_gram17_left := by decide +kernel

private def box14882_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_8_gram17_run0 0 0 2 3 (38552506844237) true).map Grid.toRows)
private def box14882_8_gram17_right : Option (Grid 12) := box14882_8_gram17_rightRows.map Grid.ofRows
private theorem box14882_8_gram17_right_eq : splitChild? row14882Orientation.signs box14882_8_gram17_run0 0 0 2 3 (38552506844237) true = box14882_8_gram17_right := by decide +kernel

private def box14882_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_8_gram17_left.bind (run row14882Orientation.signs 32 0xa82181a0a890a810a1b4ba92a062b132a281a081a031a896a296a1b492b3b253ba92b372a36296b786b75386a28692b3b253b972b372b6326532b13286b753869273827390738073b253b3726372b6326532703260322130))).map Grid.toRows)
private def box14882_8_gram18_run0 : Option (Grid 12) := box14882_8_gram18_run0Rows.map Grid.ofRows
private theorem box14882_8_gram18_run0_eq : (box14882_8_gram17_left.bind (run row14882Orientation.signs 32 0xa82181a0a890a810a1b4ba92a062b132a281a081a031a896a296a1b492b3b253ba92b372a36296b786b75386a28692b3b253b972b372b6326532b13286b753869273827390738073b253b3726372b6326532703260322130)) = box14882_8_gram18_run0 := by decide +kernel

private def box14882_8_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_8_gram18_run0.bind (run row14882Orientation.signs 12 0xa82181a0a890a810a1b4ba92a062b132a281a081a031a896))).map Grid.toRows)
private def box14882_8_gram18_run32 : Option (Grid 12) := box14882_8_gram18_run32Rows.map Grid.ofRows
private theorem box14882_8_gram18_run32_eq : (box14882_8_gram18_run0.bind (run row14882Orientation.signs 12 0xa82181a0a890a810a1b4ba92a062b132a281a081a031a896)) = box14882_8_gram18_run32 := by decide +kernel

private theorem box14882_8_gram18_run : box14882_8_gram17_left.bind (run row14882Orientation.signs 44 0xa82181a0a890a810a1b4ba92a062b132a281a081a031a896a296a1b492b3b253ba92b372a36296b786b75386a28692b3b253b972b372b6326532b13286b753869273827390738073b253b3726372b6326532703260322130) = box14882_8_gram18_run32 :=
  run_from_eq row14882Orientation.signs 32 12 0xa82181a0a890a810a1b4ba92a062b132a281a081a031a896a296a1b492b3b253ba92b372a36296b786b75386a28692b3b253b972b372b6326532b13286b753869273827390738073b253b3726372b6326532703260322130 box14882_8_gram18_run0_eq (box14882_8_gram18_run32_eq)

def box14882_8_gram18 : Tree 12 := .close 44 0xa82181a0a890a810a1b4ba92a062b132a281a081a031a896a296a1b492b3b253ba92b372a36296b786b75386a28692b3b253b972b372b6326532b13286b753869273827390738073b253b3726372b6326532703260322130
private theorem box14882_8_gram18_checked : box14882_8_gram18.checkToFrom row14882Orientation.signs (fun _ => false) box14882_8_gram17_left = true :=
  Tree.checkToFrom_close_eq box14882_8_gram18_run (by decide +kernel)

private def box14882_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_8_gram17_right.bind (run row14882Orientation.signs 32 0xb1a4ba93a193a362a281a890a896a1b4a0b49683ba92b972a062b032603240b196b786b7b097b187a286b28592738273b073907380736372b632b132713270322130))).map Grid.toRows)
private def box14882_8_gram19_run0 : Option (Grid 12) := box14882_8_gram19_run0Rows.map Grid.ofRows
private theorem box14882_8_gram19_run0_eq : (box14882_8_gram17_right.bind (run row14882Orientation.signs 32 0xb1a4ba93a193a362a281a890a896a1b4a0b49683ba92b972a062b032603240b196b786b7b097b187a286b28592738273b073907380736372b632b132713270322130)) = box14882_8_gram19_run0 := by decide +kernel

private def box14882_8_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_8_gram19_run0.bind (run row14882Orientation.signs 1 0xb1a4))).map Grid.toRows)
private def box14882_8_gram19_run32 : Option (Grid 12) := box14882_8_gram19_run32Rows.map Grid.ofRows
private theorem box14882_8_gram19_run32_eq : (box14882_8_gram19_run0.bind (run row14882Orientation.signs 1 0xb1a4)) = box14882_8_gram19_run32 := by decide +kernel

private theorem box14882_8_gram19_run : box14882_8_gram17_right.bind (run row14882Orientation.signs 33 0xb1a4ba93a193a362a281a890a896a1b4a0b49683ba92b972a062b032603240b196b786b7b097b187a286b28592738273b073907380736372b632b132713270322130) = box14882_8_gram19_run32 :=
  run_from_eq row14882Orientation.signs 32 1 0xb1a4ba93a193a362a281a890a896a1b4a0b49683ba92b972a062b032603240b196b786b7b097b187a286b28592738273b073907380736372b632b132713270322130 box14882_8_gram19_run0_eq (box14882_8_gram19_run32_eq)

def box14882_8_gram19 : Tree 12 := .close 33 0xb1a4ba93a193a362a281a890a896a1b4a0b49683ba92b972a062b032603240b196b786b7b097b187a286b28592738273b073907380736372b632b132713270322130
private theorem box14882_8_gram19_checked : box14882_8_gram19.checkToFrom row14882Orientation.signs (fun _ => false) box14882_8_gram17_right = true :=
  Tree.checkToFrom_close_eq box14882_8_gram19_run (by decide +kernel)

def box14882_8_gram17 : Tree 12 := .split 9 0x86b7b897b972b6329273b253b87263726072 2 3 (38552506844237) box14882_8_gram18 box14882_8_gram19
private theorem box14882_8_gram17_checked : box14882_8_gram17.checkToFrom row14882Orientation.signs (fun _ => false) box14882_8_gram11_right = true :=
  Tree.checkToFrom_split_eq box14882_8_gram17_run box14882_8_gram17_left_eq box14882_8_gram17_right_eq box14882_8_gram18_checked box14882_8_gram19_checked

def box14882_8_gram11 : Tree 12 := .split 0 0x0 2 7 (91561698861648) box14882_8_gram12 box14882_8_gram17
private theorem box14882_8_gram11_checked : box14882_8_gram11.checkToFrom row14882Orientation.signs (fun _ => false) box14882_8_gram10_left = true :=
  Tree.checkToFrom_split_eq box14882_8_gram11_run box14882_8_gram11_left_eq box14882_8_gram11_right_eq box14882_8_gram12_checked box14882_8_gram17_checked

private def box14882_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_8_gram10_right.bind (run row14882Orientation.signs 32 0x61a4a172a7626481a28184b0a8908490648064a9a1b4a0b48432b03242b140b1827194b042b0ba90b897b097b187b2858193a892b97296726172a06240b192719680913084b7b897b097b187a286a0869273827390738073b9726072b032703292718271618072307130b897b297b097b987b972b8726072703292718271b02172302130))).map Grid.toRows)
private def box14882_8_gram20_run0 : Option (Grid 12) := box14882_8_gram20_run0Rows.map Grid.ofRows
private theorem box14882_8_gram20_run0_eq : (box14882_8_gram10_right.bind (run row14882Orientation.signs 32 0x61a4a172a7626481a28184b0a8908490648064a9a1b4a0b48432b03242b140b1827194b042b0ba90b897b097b187b2858193a892b97296726172a06240b192719680913084b7b897b097b187a286a0869273827390738073b9726072b032703292718271618072307130b897b297b097b987b972b8726072703292718271b02172302130)) = box14882_8_gram20_run0 := by decide +kernel

private def box14882_8_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_8_gram20_run0.bind (run row14882Orientation.signs 32 0x61a4a172a7626481a28184b0a8908490648064a9a1b4a0b48432b03242b140b1827194b042b0ba90b897b097b187b2858193a892b97296726172a06240b1927196809130))).map Grid.toRows)
private def box14882_8_gram20_run32 : Option (Grid 12) := box14882_8_gram20_run32Rows.map Grid.ofRows
private theorem box14882_8_gram20_run32_eq : (box14882_8_gram20_run0.bind (run row14882Orientation.signs 32 0x61a4a172a7626481a28184b0a8908490648064a9a1b4a0b48432b03242b140b1827194b042b0ba90b897b097b187b2858193a892b97296726172a06240b1927196809130)) = box14882_8_gram20_run32 := by decide +kernel

private def box14882_8_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_8_gram20_run32.bind (run row14882Orientation.signs 2 0x61a4a172))).map Grid.toRows)
private def box14882_8_gram20_run64 : Option (Grid 12) := box14882_8_gram20_run64Rows.map Grid.ofRows
private theorem box14882_8_gram20_run64_eq : (box14882_8_gram20_run32.bind (run row14882Orientation.signs 2 0x61a4a172)) = box14882_8_gram20_run64 := by decide +kernel

private theorem box14882_8_gram20_run : box14882_8_gram10_right.bind (run row14882Orientation.signs 66 0x61a4a172a7626481a28184b0a8908490648064a9a1b4a0b48432b03242b140b1827194b042b0ba90b897b097b187b2858193a892b97296726172a06240b192719680913084b7b897b097b187a286a0869273827390738073b9726072b032703292718271618072307130b897b297b097b987b972b8726072703292718271b02172302130) = box14882_8_gram20_run64 :=
  run_from_eq row14882Orientation.signs 32 34 0x61a4a172a7626481a28184b0a8908490648064a9a1b4a0b48432b03242b140b1827194b042b0ba90b897b097b187b2858193a892b97296726172a06240b192719680913084b7b897b097b187a286a0869273827390738073b9726072b032703292718271618072307130b897b297b097b987b972b8726072703292718271b02172302130 box14882_8_gram20_run0_eq (run_from_eq row14882Orientation.signs 32 2 0x61a4a172a7626481a28184b0a8908490648064a9a1b4a0b48432b03242b140b1827194b042b0ba90b897b097b187b2858193a892b97296726172a06240b1927196809130 box14882_8_gram20_run32_eq (box14882_8_gram20_run64_eq))

def box14882_8_gram20 : Tree 12 := .close 66 0x61a4a172a7626481a28184b0a8908490648064a9a1b4a0b48432b03242b140b1827194b042b0ba90b897b097b187b2858193a892b97296726172a06240b192719680913084b7b897b097b187a286a0869273827390738073b9726072b032703292718271618072307130b897b297b097b987b972b8726072703292718271b02172302130
private theorem box14882_8_gram20_checked : box14882_8_gram20.checkToFrom row14882Orientation.signs (fun _ => false) box14882_8_gram10_right = true :=
  Tree.checkToFrom_close_eq box14882_8_gram20_run (by decide +kernel)

def box14882_8_gram10 : Tree 12 := .split 0 0x0 2 3 (54873979290382) box14882_8_gram11 box14882_8_gram20
private theorem box14882_8_gram10_checked : box14882_8_gram10.checkToFrom row14882Orientation.signs (fun _ => false) box14882_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box14882_8_gram10_run box14882_8_gram10_left_eq box14882_8_gram10_right_eq box14882_8_gram11_checked box14882_8_gram20_checked

def box14882_8_gram2 : Tree 12 := .split 3 0x612092712130 2 7 (68451477373796) box14882_8_gram3 box14882_8_gram10
private theorem box14882_8_gram2_checked : box14882_8_gram2.checkToFrom row14882Orientation.signs (fun _ => false) box14882_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box14882_8_gram2_run box14882_8_gram2_left_eq box14882_8_gram2_right_eq box14882_8_gram3_checked box14882_8_gram10_checked

private def box14882_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_8_gram1_right.bind (run row14882Orientation.signs 1 0x7230))).map Grid.toRows)
private def box14882_8_gram21_run0 : Option (Grid 12) := box14882_8_gram21_run0Rows.map Grid.ofRows
private theorem box14882_8_gram21_run0_eq : (box14882_8_gram1_right.bind (run row14882Orientation.signs 1 0x7230)) = box14882_8_gram21_run0 := by decide +kernel

private theorem box14882_8_gram21_run : box14882_8_gram1_right.bind (run row14882Orientation.signs 1 0x7230) = box14882_8_gram21_run0 :=
  box14882_8_gram21_run0_eq

def box14882_8_gram21 : Tree 12 := .close 1 0x7230
private theorem box14882_8_gram21_checked : box14882_8_gram21.checkToFrom row14882Orientation.signs (fun _ => false) box14882_8_gram1_right = true :=
  Tree.checkToFrom_close_eq box14882_8_gram21_run (by decide +kernel)

def box14882_8_gram1 : Tree 12 := .split 0 0x0 2 3 (87516924182672) box14882_8_gram2 box14882_8_gram21
private theorem box14882_8_gram1_checked : box14882_8_gram1.checkToFrom row14882Orientation.signs (fun _ => false) box14882_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box14882_8_gram1_run box14882_8_gram1_left_eq box14882_8_gram1_right_eq box14882_8_gram2_checked box14882_8_gram21_checked

private def box14882_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_8_gram0_right.bind (run row14882Orientation.signs 21 0x5132213032105187752121303210615251322130321051877521213092b732b7b987b187a2766582b872))).map Grid.toRows)
private def box14882_8_gram22_run0 : Option (Grid 12) := box14882_8_gram22_run0Rows.map Grid.ofRows
private theorem box14882_8_gram22_run0_eq : (box14882_8_gram0_right.bind (run row14882Orientation.signs 21 0x5132213032105187752121303210615251322130321051877521213092b732b7b987b187a2766582b872)) = box14882_8_gram22_run0 := by decide +kernel

private theorem box14882_8_gram22_run : box14882_8_gram0_right.bind (run row14882Orientation.signs 21 0x5132213032105187752121303210615251322130321051877521213092b732b7b987b187a2766582b872) = box14882_8_gram22_run0 :=
  box14882_8_gram22_run0_eq

private def box14882_8_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_8_gram22_run0 0 0 2 3 (82446487847609) false).map Grid.toRows)
private def box14882_8_gram22_left : Option (Grid 12) := box14882_8_gram22_leftRows.map Grid.ofRows
private theorem box14882_8_gram22_left_eq : splitChild? row14882Orientation.signs box14882_8_gram22_run0 0 0 2 3 (82446487847609) false = box14882_8_gram22_left := by decide +kernel

private def box14882_8_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_8_gram22_run0 0 0 2 3 (82446487847609) true).map Grid.toRows)
private def box14882_8_gram22_right : Option (Grid 12) := box14882_8_gram22_rightRows.map Grid.ofRows
private theorem box14882_8_gram22_right_eq : splitChild? row14882Orientation.signs box14882_8_gram22_run0 0 0 2 3 (82446487847609) true = box14882_8_gram22_right := by decide +kernel

private def box14882_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_8_gram22_left.bind (run row14882Orientation.signs 1 0x2130))).map Grid.toRows)
private def box14882_8_gram23_run0 : Option (Grid 12) := box14882_8_gram23_run0Rows.map Grid.ofRows
private theorem box14882_8_gram23_run0_eq : (box14882_8_gram22_left.bind (run row14882Orientation.signs 1 0x2130)) = box14882_8_gram23_run0 := by decide +kernel

private theorem box14882_8_gram23_run : box14882_8_gram22_left.bind (run row14882Orientation.signs 1 0x2130) = box14882_8_gram23_run0 :=
  box14882_8_gram23_run0_eq

private def box14882_8_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_8_gram23_run0 0 0 2 7 (135646215784213) false).map Grid.toRows)
private def box14882_8_gram23_left : Option (Grid 12) := box14882_8_gram23_leftRows.map Grid.ofRows
private theorem box14882_8_gram23_left_eq : splitChild? row14882Orientation.signs box14882_8_gram23_run0 0 0 2 7 (135646215784213) false = box14882_8_gram23_left := by decide +kernel

private def box14882_8_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_8_gram23_run0 0 0 2 7 (135646215784213) true).map Grid.toRows)
private def box14882_8_gram23_right : Option (Grid 12) := box14882_8_gram23_rightRows.map Grid.ofRows
private theorem box14882_8_gram23_right_eq : splitChild? row14882Orientation.signs box14882_8_gram23_run0 0 0 2 7 (135646215784213) true = box14882_8_gram23_right := by decide +kernel

private def box14882_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_8_gram23_left.bind (run row14882Orientation.signs 31 0x71a2a762a281a861a89061a996b7a1b4ba92a892a172a762a062b632a281a041a1b4ba92a892b972b13240b1b297b0979273827380736372617260727032))).map Grid.toRows)
private def box14882_8_gram24_run0 : Option (Grid 12) := box14882_8_gram24_run0Rows.map Grid.ofRows
private theorem box14882_8_gram24_run0_eq : (box14882_8_gram23_left.bind (run row14882Orientation.signs 31 0x71a2a762a281a861a89061a996b7a1b4ba92a892a172a762a062b632a281a041a1b4ba92a892b972b13240b1b297b0979273827380736372617260727032)) = box14882_8_gram24_run0 := by decide +kernel

private theorem box14882_8_gram24_run : box14882_8_gram23_left.bind (run row14882Orientation.signs 31 0x71a2a762a281a861a89061a996b7a1b4ba92a892a172a762a062b632a281a041a1b4ba92a892b972b13240b1b297b0979273827380736372617260727032) = box14882_8_gram24_run0 :=
  box14882_8_gram24_run0_eq

def box14882_8_gram24 : Tree 12 := .close 31 0x71a2a762a281a861a89061a996b7a1b4ba92a892a172a762a062b632a281a041a1b4ba92a892b972b13240b1b297b0979273827380736372617260727032
private theorem box14882_8_gram24_checked : box14882_8_gram24.checkToFrom row14882Orientation.signs (fun _ => false) box14882_8_gram23_left = true :=
  Tree.checkToFrom_close_eq box14882_8_gram24_run (by decide +kernel)

private def box14882_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_8_gram23_right.bind (run row14882Orientation.signs 1 0x32b7))).map Grid.toRows)
private def box14882_8_gram25_run0 : Option (Grid 12) := box14882_8_gram25_run0Rows.map Grid.ofRows
private theorem box14882_8_gram25_run0_eq : (box14882_8_gram23_right.bind (run row14882Orientation.signs 1 0x32b7)) = box14882_8_gram25_run0 := by decide +kernel

private theorem box14882_8_gram25_run : box14882_8_gram23_right.bind (run row14882Orientation.signs 1 0x32b7) = box14882_8_gram25_run0 :=
  box14882_8_gram25_run0_eq

def box14882_8_gram25 : Tree 12 := .close 1 0x32b7
private theorem box14882_8_gram25_checked : box14882_8_gram25.checkToFrom row14882Orientation.signs (fun _ => false) box14882_8_gram23_right = true :=
  Tree.checkToFrom_close_eq box14882_8_gram25_run (by decide +kernel)

def box14882_8_gram23 : Tree 12 := .split 1 0x2130 2 7 (135646215784213) box14882_8_gram24 box14882_8_gram25
private theorem box14882_8_gram23_checked : box14882_8_gram23.checkToFrom row14882Orientation.signs (fun _ => false) box14882_8_gram22_left = true :=
  Tree.checkToFrom_split_eq box14882_8_gram23_run box14882_8_gram23_left_eq box14882_8_gram23_right_eq box14882_8_gram24_checked box14882_8_gram25_checked

private def box14882_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_8_gram22_right.bind (run row14882Orientation.signs 14 0xb97292b0b230723070b9b097b987b875b032b2717521b02172302130))).map Grid.toRows)
private def box14882_8_gram26_run0 : Option (Grid 12) := box14882_8_gram26_run0Rows.map Grid.ofRows
private theorem box14882_8_gram26_run0_eq : (box14882_8_gram22_right.bind (run row14882Orientation.signs 14 0xb97292b0b230723070b9b097b987b875b032b2717521b02172302130)) = box14882_8_gram26_run0 := by decide +kernel

private theorem box14882_8_gram26_run : box14882_8_gram22_right.bind (run row14882Orientation.signs 14 0xb97292b0b230723070b9b097b987b875b032b2717521b02172302130) = box14882_8_gram26_run0 :=
  box14882_8_gram26_run0_eq

def box14882_8_gram26 : Tree 12 := .close 14 0xb97292b0b230723070b9b097b987b875b032b2717521b02172302130
private theorem box14882_8_gram26_checked : box14882_8_gram26.checkToFrom row14882Orientation.signs (fun _ => false) box14882_8_gram22_right = true :=
  Tree.checkToFrom_close_eq box14882_8_gram26_run (by decide +kernel)

def box14882_8_gram22 : Tree 12 := .split 21 0x5132213032105187752121303210615251322130321051877521213092b732b7b987b187a2766582b872 2 3 (82446487847609) box14882_8_gram23 box14882_8_gram26
private theorem box14882_8_gram22_checked : box14882_8_gram22.checkToFrom row14882Orientation.signs (fun _ => false) box14882_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box14882_8_gram22_run box14882_8_gram22_left_eq box14882_8_gram22_right_eq box14882_8_gram23_checked box14882_8_gram26_checked

def box14882_8_gram0 : Tree 12 := .split 4 0x928675b35183b973 2 7 (114671920349500) box14882_8_gram1 box14882_8_gram22
private theorem box14882_8_gram0_checked : box14882_8_gram0.checkToFrom row14882Orientation.signs (fun _ => false) box14882_8_start = true :=
  Tree.checkToFrom_split_eq box14882_8_gram0_run box14882_8_gram0_left_eq box14882_8_gram0_right_eq box14882_8_gram1_checked box14882_8_gram22_checked

def box14882_8 : CoherenceTree 12 := .box box14882_8_gram0

theorem box14882_8_checked : box14882_8.withAngles row14882Pattern row14882Orientation.signs row14882Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14882Pattern) (s := row14882Orientation.signs) (cuts := row14882Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box14882_8_gram0)
    box14882_8_start_eq box14882_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
