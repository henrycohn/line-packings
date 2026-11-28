module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12107Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12107Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12107 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12107_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12107Pattern row12107Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box12107_4_start : Option (Grid 12) := box12107_4_startRows.map Grid.ofRows
private theorem box12107_4_start_eq : (some (angleStart row12107Pattern row12107Cuts (205265626766245, 205635062673177))) = box12107_4_start := by decide +kernel

private def box12107_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_4_start.bind (run row12107Orientation.signs 23 0xb3a792b6b29621303210a3b7b3a792b6b296a3b792b6b296439121303210b19792b6b29661949174b08321303210))).map Grid.toRows)
private def box12107_4_gram0_run0 : Option (Grid 12) := box12107_4_gram0_run0Rows.map Grid.ofRows
private theorem box12107_4_gram0_run0_eq : (box12107_4_start.bind (run row12107Orientation.signs 23 0xb3a792b6b29621303210a3b7b3a792b6b296a3b792b6b296439121303210b19792b6b29661949174b08321303210)) = box12107_4_gram0_run0 := by decide +kernel

private theorem box12107_4_gram0_run : box12107_4_start.bind (run row12107Orientation.signs 23 0xb3a792b6b29621303210a3b7b3a792b6b296a3b792b6b296439121303210b19792b6b29661949174b08321303210) = box12107_4_gram0_run0 :=
  box12107_4_gram0_run0_eq

private def box12107_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_4_gram0_run0 0 0 4 8 (120003059186577) false).map Grid.toRows)
private def box12107_4_gram0_left : Option (Grid 12) := box12107_4_gram0_leftRows.map Grid.ofRows
private theorem box12107_4_gram0_left_eq : splitChild? row12107Orientation.signs box12107_4_gram0_run0 0 0 4 8 (120003059186577) false = box12107_4_gram0_left := by decide +kernel

private def box12107_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_4_gram0_run0 0 0 4 8 (120003059186577) true).map Grid.toRows)
private def box12107_4_gram0_right : Option (Grid 12) := box12107_4_gram0_rightRows.map Grid.ofRows
private theorem box12107_4_gram0_right_eq : splitChild? row12107Orientation.signs box12107_4_gram0_run0 0 0 4 8 (120003059186577) true = box12107_4_gram0_right := by decide +kernel

private def box12107_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_4_gram0_left.bind (run row12107Orientation.signs 13 0xb48040314310b084403143104031723043108491708140318194))).map Grid.toRows)
private def box12107_4_gram1_run0 : Option (Grid 12) := box12107_4_gram1_run0Rows.map Grid.ofRows
private theorem box12107_4_gram1_run0_eq : (box12107_4_gram0_left.bind (run row12107Orientation.signs 13 0xb48040314310b084403143104031723043108491708140318194)) = box12107_4_gram1_run0 := by decide +kernel

private theorem box12107_4_gram1_run : box12107_4_gram0_left.bind (run row12107Orientation.signs 13 0xb48040314310b084403143104031723043108491708140318194) = box12107_4_gram1_run0 :=
  box12107_4_gram1_run0_eq

private def box12107_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_4_gram1_run0 0 0 4 11 (-139535451395371) false).map Grid.toRows)
private def box12107_4_gram1_left : Option (Grid 12) := box12107_4_gram1_leftRows.map Grid.ofRows
private theorem box12107_4_gram1_left_eq : splitChild? row12107Orientation.signs box12107_4_gram1_run0 0 0 4 11 (-139535451395371) false = box12107_4_gram1_left := by decide +kernel

private def box12107_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_4_gram1_run0 0 0 4 11 (-139535451395371) true).map Grid.toRows)
private def box12107_4_gram1_right : Option (Grid 12) := box12107_4_gram1_rightRows.map Grid.ofRows
private theorem box12107_4_gram1_right_eq : splitChild? row12107Orientation.signs box12107_4_gram1_run0 0 0 4 11 (-139535451395371) true = box12107_4_gram1_right := by decide +kernel

private def box12107_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_4_gram1_left.bind (run row12107Orientation.signs 6 0x403143919174a96474ba64b9))).map Grid.toRows)
private def box12107_4_gram2_run0 : Option (Grid 12) := box12107_4_gram2_run0Rows.map Grid.ofRows
private theorem box12107_4_gram2_run0_eq : (box12107_4_gram1_left.bind (run row12107Orientation.signs 6 0x403143919174a96474ba64b9)) = box12107_4_gram2_run0 := by decide +kernel

private theorem box12107_4_gram2_run : box12107_4_gram1_left.bind (run row12107Orientation.signs 6 0x403143919174a96474ba64b9) = box12107_4_gram2_run0 :=
  box12107_4_gram2_run0_eq

private def box12107_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_4_gram2_run0 0 0 4 8 (79862332411305) false).map Grid.toRows)
private def box12107_4_gram2_left : Option (Grid 12) := box12107_4_gram2_leftRows.map Grid.ofRows
private theorem box12107_4_gram2_left_eq : splitChild? row12107Orientation.signs box12107_4_gram2_run0 0 0 4 8 (79862332411305) false = box12107_4_gram2_left := by decide +kernel

private def box12107_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_4_gram2_run0 0 0 4 8 (79862332411305) true).map Grid.toRows)
private def box12107_4_gram2_right : Option (Grid 12) := box12107_4_gram2_rightRows.map Grid.ofRows
private theorem box12107_4_gram2_right_eq : splitChild? row12107Orientation.signs box12107_4_gram2_run0 0 0 4 8 (79862332411305) true = box12107_4_gram2_right := by decide +kernel

private def box12107_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_4_gram2_left.bind (run row12107Orientation.signs 15 0x9261923121306120321021b8619886948194b18491846084817487419341))).map Grid.toRows)
private def box12107_4_gram3_run0 : Option (Grid 12) := box12107_4_gram3_run0Rows.map Grid.ofRows
private theorem box12107_4_gram3_run0_eq : (box12107_4_gram2_left.bind (run row12107Orientation.signs 15 0x9261923121306120321021b8619886948194b18491846084817487419341)) = box12107_4_gram3_run0 := by decide +kernel

private theorem box12107_4_gram3_run : box12107_4_gram2_left.bind (run row12107Orientation.signs 15 0x9261923121306120321021b8619886948194b18491846084817487419341) = box12107_4_gram3_run0 :=
  box12107_4_gram3_run0_eq

def box12107_4_gram3 : Tree 12 := .close 15 0x9261923121306120321021b8619886948194b18491846084817487419341
private theorem box12107_4_gram3_checked : box12107_4_gram3.checkToFrom row12107Orientation.signs (fun _ => false) box12107_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box12107_4_gram3_run (by decide +kernel)

private def box12107_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_4_gram2_right.bind (run row12107Orientation.signs 9 0x40314310403161204310b184608440314310))).map Grid.toRows)
private def box12107_4_gram4_run0 : Option (Grid 12) := box12107_4_gram4_run0Rows.map Grid.ofRows
private theorem box12107_4_gram4_run0_eq : (box12107_4_gram2_right.bind (run row12107Orientation.signs 9 0x40314310403161204310b184608440314310)) = box12107_4_gram4_run0 := by decide +kernel

private theorem box12107_4_gram4_run : box12107_4_gram2_right.bind (run row12107Orientation.signs 9 0x40314310403161204310b184608440314310) = box12107_4_gram4_run0 :=
  box12107_4_gram4_run0_eq

private def box12107_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_4_gram4_run0 0 0 4 11 (-172585257034274) false).map Grid.toRows)
private def box12107_4_gram4_left : Option (Grid 12) := box12107_4_gram4_leftRows.map Grid.ofRows
private theorem box12107_4_gram4_left_eq : splitChild? row12107Orientation.signs box12107_4_gram4_run0 0 0 4 11 (-172585257034274) false = box12107_4_gram4_left := by decide +kernel

private def box12107_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_4_gram4_run0 0 0 4 11 (-172585257034274) true).map Grid.toRows)
private def box12107_4_gram4_right : Option (Grid 12) := box12107_4_gram4_rightRows.map Grid.ofRows
private theorem box12107_4_gram4_right_eq : splitChild? row12107Orientation.signs box12107_4_gram4_run0 0 0 4 11 (-172585257034274) true = box12107_4_gram4_right := by decide +kernel

private def box12107_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_4_gram4_left.bind (run row12107Orientation.signs 28 0x9062603292b132919271934190412160612063103210219772b6b1a461a460a476946384a1749174a041864074ba64b9a0b8a197a9b4b084))).map Grid.toRows)
private def box12107_4_gram5_run0 : Option (Grid 12) := box12107_4_gram5_run0Rows.map Grid.ofRows
private theorem box12107_4_gram5_run0_eq : (box12107_4_gram4_left.bind (run row12107Orientation.signs 28 0x9062603292b132919271934190412160612063103210219772b6b1a461a460a476946384a1749174a041864074ba64b9a0b8a197a9b4b084)) = box12107_4_gram5_run0 := by decide +kernel

private theorem box12107_4_gram5_run : box12107_4_gram4_left.bind (run row12107Orientation.signs 28 0x9062603292b132919271934190412160612063103210219772b6b1a461a460a476946384a1749174a041864074ba64b9a0b8a197a9b4b084) = box12107_4_gram5_run0 :=
  box12107_4_gram5_run0_eq

def box12107_4_gram5 : Tree 12 := .close 28 0x9062603292b132919271934190412160612063103210219772b6b1a461a460a476946384a1749174a041864074ba64b9a0b8a197a9b4b084
private theorem box12107_4_gram5_checked : box12107_4_gram5.checkToFrom row12107Orientation.signs (fun _ => false) box12107_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box12107_4_gram5_run (by decide +kernel)

private def box12107_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_4_gram4_right.bind (run row12107Orientation.signs 10 0x21b992b6b296b1749174927172b0b23074bab084))).map Grid.toRows)
private def box12107_4_gram6_run0 : Option (Grid 12) := box12107_4_gram6_run0Rows.map Grid.ofRows
private theorem box12107_4_gram6_run0_eq : (box12107_4_gram4_right.bind (run row12107Orientation.signs 10 0x21b992b6b296b1749174927172b0b23074bab084)) = box12107_4_gram6_run0 := by decide +kernel

private theorem box12107_4_gram6_run : box12107_4_gram4_right.bind (run row12107Orientation.signs 10 0x21b992b6b296b1749174927172b0b23074bab084) = box12107_4_gram6_run0 :=
  box12107_4_gram6_run0_eq

def box12107_4_gram6 : Tree 12 := .close 10 0x21b992b6b296b1749174927172b0b23074bab084
private theorem box12107_4_gram6_checked : box12107_4_gram6.checkToFrom row12107Orientation.signs (fun _ => false) box12107_4_gram4_right = true :=
  Tree.checkToFrom_close_eq box12107_4_gram6_run (by decide +kernel)

def box12107_4_gram4 : Tree 12 := .split 9 0x40314310403161204310b184608440314310 4 11 (-172585257034274) box12107_4_gram5 box12107_4_gram6
private theorem box12107_4_gram4_checked : box12107_4_gram4.checkToFrom row12107Orientation.signs (fun _ => false) box12107_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box12107_4_gram4_run box12107_4_gram4_left_eq box12107_4_gram4_right_eq box12107_4_gram5_checked box12107_4_gram6_checked

def box12107_4_gram2 : Tree 12 := .split 6 0x403143919174a96474ba64b9 4 8 (79862332411305) box12107_4_gram3 box12107_4_gram4
private theorem box12107_4_gram2_checked : box12107_4_gram2.checkToFrom row12107Orientation.signs (fun _ => false) box12107_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box12107_4_gram2_run box12107_4_gram2_left_eq box12107_4_gram2_right_eq box12107_4_gram3_checked box12107_4_gram4_checked

private def box12107_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_4_gram1_right.bind (run row12107Orientation.signs 6 0x92b6b296927172b0b230b084))).map Grid.toRows)
private def box12107_4_gram7_run0 : Option (Grid 12) := box12107_4_gram7_run0Rows.map Grid.ofRows
private theorem box12107_4_gram7_run0_eq : (box12107_4_gram1_right.bind (run row12107Orientation.signs 6 0x92b6b296927172b0b230b084)) = box12107_4_gram7_run0 := by decide +kernel

private theorem box12107_4_gram7_run : box12107_4_gram1_right.bind (run row12107Orientation.signs 6 0x92b6b296927172b0b230b084) = box12107_4_gram7_run0 :=
  box12107_4_gram7_run0_eq

def box12107_4_gram7 : Tree 12 := .close 6 0x92b6b296927172b0b230b084
private theorem box12107_4_gram7_checked : box12107_4_gram7.checkToFrom row12107Orientation.signs (fun _ => false) box12107_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box12107_4_gram7_run (by decide +kernel)

def box12107_4_gram1 : Tree 12 := .split 13 0xb48040314310b084403143104031723043108491708140318194 4 11 (-139535451395371) box12107_4_gram2 box12107_4_gram7
private theorem box12107_4_gram1_checked : box12107_4_gram1.checkToFrom row12107Orientation.signs (fun _ => false) box12107_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box12107_4_gram1_run box12107_4_gram1_left_eq box12107_4_gram1_right_eq box12107_4_gram2_checked box12107_4_gram7_checked

private def box12107_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_4_gram0_right.bind (run row12107Orientation.signs 7 0x431040314310403143104031b4a8))).map Grid.toRows)
private def box12107_4_gram8_run0 : Option (Grid 12) := box12107_4_gram8_run0Rows.map Grid.ofRows
private theorem box12107_4_gram8_run0_eq : (box12107_4_gram0_right.bind (run row12107Orientation.signs 7 0x431040314310403143104031b4a8)) = box12107_4_gram8_run0 := by decide +kernel

private theorem box12107_4_gram8_run : box12107_4_gram0_right.bind (run row12107Orientation.signs 7 0x431040314310403143104031b4a8) = box12107_4_gram8_run0 :=
  box12107_4_gram8_run0_eq

private def box12107_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_4_gram8_run0 0 0 4 11 (-138080972704547) false).map Grid.toRows)
private def box12107_4_gram8_left : Option (Grid 12) := box12107_4_gram8_leftRows.map Grid.ofRows
private theorem box12107_4_gram8_left_eq : splitChild? row12107Orientation.signs box12107_4_gram8_run0 0 0 4 11 (-138080972704547) false = box12107_4_gram8_left := by decide +kernel

private def box12107_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_4_gram8_run0 0 0 4 11 (-138080972704547) true).map Grid.toRows)
private def box12107_4_gram8_right : Option (Grid 12) := box12107_4_gram8_rightRows.map Grid.ofRows
private theorem box12107_4_gram8_right_eq : splitChild? row12107Orientation.signs box12107_4_gram8_run0 0 0 4 11 (-138080972704547) true = box12107_4_gram8_right := by decide +kernel

private def box12107_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_4_gram8_left.bind (run row12107Orientation.signs 6 0x403142969174a96474ba64b9))).map Grid.toRows)
private def box12107_4_gram9_run0 : Option (Grid 12) := box12107_4_gram9_run0Rows.map Grid.ofRows
private theorem box12107_4_gram9_run0_eq : (box12107_4_gram8_left.bind (run row12107Orientation.signs 6 0x403142969174a96474ba64b9)) = box12107_4_gram9_run0 := by decide +kernel

private theorem box12107_4_gram9_run : box12107_4_gram8_left.bind (run row12107Orientation.signs 6 0x403142969174a96474ba64b9) = box12107_4_gram9_run0 :=
  box12107_4_gram9_run0_eq

private def box12107_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_4_gram9_run0 0 0 4 8 (162819060929877) false).map Grid.toRows)
private def box12107_4_gram9_left : Option (Grid 12) := box12107_4_gram9_leftRows.map Grid.ofRows
private theorem box12107_4_gram9_left_eq : splitChild? row12107Orientation.signs box12107_4_gram9_run0 0 0 4 8 (162819060929877) false = box12107_4_gram9_left := by decide +kernel

private def box12107_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_4_gram9_run0 0 0 4 8 (162819060929877) true).map Grid.toRows)
private def box12107_4_gram9_right : Option (Grid 12) := box12107_4_gram9_rightRows.map Grid.ofRows
private theorem box12107_4_gram9_right_eq : splitChild? row12107Orientation.signs box12107_4_gram9_run0 0 0 4 8 (162819060929877) true = box12107_4_gram9_right := by decide +kernel

private theorem box12107_4_gram10_run : box12107_4_gram9_left.bind (run row12107Orientation.signs 0 0x0) = box12107_4_gram9_left :=
  run_from_zero row12107Orientation.signs 0 box12107_4_gram9_left

private def box12107_4_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_4_gram9_left 0 0 4 11 (-171858017688862) false).map Grid.toRows)
private def box12107_4_gram10_left : Option (Grid 12) := box12107_4_gram10_leftRows.map Grid.ofRows
private theorem box12107_4_gram10_left_eq : splitChild? row12107Orientation.signs box12107_4_gram9_left 0 0 4 11 (-171858017688862) false = box12107_4_gram10_left := by decide +kernel

private def box12107_4_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_4_gram9_left 0 0 4 11 (-171858017688862) true).map Grid.toRows)
private def box12107_4_gram10_right : Option (Grid 12) := box12107_4_gram10_rightRows.map Grid.ofRows
private theorem box12107_4_gram10_right_eq : splitChild? row12107Orientation.signs box12107_4_gram9_left 0 0 4 11 (-171858017688862) true = box12107_4_gram10_right := by decide +kernel

private def box12107_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_4_gram10_left.bind (run row12107Orientation.signs 22 0x21b992b6b296b196b1a461a49271213061203210219772b660a47694a1749174a074a04174ba64b9a197a9b4))).map Grid.toRows)
private def box12107_4_gram11_run0 : Option (Grid 12) := box12107_4_gram11_run0Rows.map Grid.ofRows
private theorem box12107_4_gram11_run0_eq : (box12107_4_gram10_left.bind (run row12107Orientation.signs 22 0x21b992b6b296b196b1a461a49271213061203210219772b660a47694a1749174a074a04174ba64b9a197a9b4)) = box12107_4_gram11_run0 := by decide +kernel

private theorem box12107_4_gram11_run : box12107_4_gram10_left.bind (run row12107Orientation.signs 22 0x21b992b6b296b196b1a461a49271213061203210219772b660a47694a1749174a074a04174ba64b9a197a9b4) = box12107_4_gram11_run0 :=
  box12107_4_gram11_run0_eq

def box12107_4_gram11 : Tree 12 := .close 22 0x21b992b6b296b196b1a461a49271213061203210219772b660a47694a1749174a074a04174ba64b9a197a9b4
private theorem box12107_4_gram11_checked : box12107_4_gram11.checkToFrom row12107Orientation.signs (fun _ => false) box12107_4_gram10_left = true :=
  Tree.checkToFrom_close_eq box12107_4_gram11_run (by decide +kernel)

private def box12107_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_4_gram10_right.bind (run row12107Orientation.signs 13 0x76416120219772b676b461a46084a174917474ba64b9a197a9b4))).map Grid.toRows)
private def box12107_4_gram12_run0 : Option (Grid 12) := box12107_4_gram12_run0Rows.map Grid.ofRows
private theorem box12107_4_gram12_run0_eq : (box12107_4_gram10_right.bind (run row12107Orientation.signs 13 0x76416120219772b676b461a46084a174917474ba64b9a197a9b4)) = box12107_4_gram12_run0 := by decide +kernel

private theorem box12107_4_gram12_run : box12107_4_gram10_right.bind (run row12107Orientation.signs 13 0x76416120219772b676b461a46084a174917474ba64b9a197a9b4) = box12107_4_gram12_run0 :=
  box12107_4_gram12_run0_eq

def box12107_4_gram12 : Tree 12 := .close 13 0x76416120219772b676b461a46084a174917474ba64b9a197a9b4
private theorem box12107_4_gram12_checked : box12107_4_gram12.checkToFrom row12107Orientation.signs (fun _ => false) box12107_4_gram10_right = true :=
  Tree.checkToFrom_close_eq box12107_4_gram12_run (by decide +kernel)

def box12107_4_gram10 : Tree 12 := .split 0 0x0 4 11 (-171858017688862) box12107_4_gram11 box12107_4_gram12
private theorem box12107_4_gram10_checked : box12107_4_gram10.checkToFrom row12107Orientation.signs (fun _ => false) box12107_4_gram9_left = true :=
  Tree.checkToFrom_split_eq box12107_4_gram10_run box12107_4_gram10_left_eq box12107_4_gram10_right_eq box12107_4_gram11_checked box12107_4_gram12_checked

private def box12107_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_4_gram9_right.bind (run row12107Orientation.signs 18 0x725475a887baa864864060a442105498a085a074a8649580904140314310879440314310))).map Grid.toRows)
private def box12107_4_gram13_run0 : Option (Grid 12) := box12107_4_gram13_run0Rows.map Grid.ofRows
private theorem box12107_4_gram13_run0_eq : (box12107_4_gram9_right.bind (run row12107Orientation.signs 18 0x725475a887baa864864060a442105498a085a074a8649580904140314310879440314310)) = box12107_4_gram13_run0 := by decide +kernel

private theorem box12107_4_gram13_run : box12107_4_gram9_right.bind (run row12107Orientation.signs 18 0x725475a887baa864864060a442105498a085a074a8649580904140314310879440314310) = box12107_4_gram13_run0 :=
  box12107_4_gram13_run0_eq

private def box12107_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_4_gram13_run0 0 0 4 11 (-171858017688862) false).map Grid.toRows)
private def box12107_4_gram13_left : Option (Grid 12) := box12107_4_gram13_leftRows.map Grid.ofRows
private theorem box12107_4_gram13_left_eq : splitChild? row12107Orientation.signs box12107_4_gram13_run0 0 0 4 11 (-171858017688862) false = box12107_4_gram13_left := by decide +kernel

private def box12107_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_4_gram13_run0 0 0 4 11 (-171858017688862) true).map Grid.toRows)
private def box12107_4_gram13_right : Option (Grid 12) := box12107_4_gram13_rightRows.map Grid.ofRows
private theorem box12107_4_gram13_right_eq : splitChild? row12107Orientation.signs box12107_4_gram13_run0 0 0 4 11 (-171858017688862) true = box12107_4_gram13_right := by decide +kernel

private def box12107_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_4_gram13_left.bind (run row12107Orientation.signs 21 0x70527291926172617641213061203210219772b661a460a47694a1749174a074a04174ba64b9a197a9b4))).map Grid.toRows)
private def box12107_4_gram14_run0 : Option (Grid 12) := box12107_4_gram14_run0Rows.map Grid.ofRows
private theorem box12107_4_gram14_run0_eq : (box12107_4_gram13_left.bind (run row12107Orientation.signs 21 0x70527291926172617641213061203210219772b661a460a47694a1749174a074a04174ba64b9a197a9b4)) = box12107_4_gram14_run0 := by decide +kernel

private theorem box12107_4_gram14_run : box12107_4_gram13_left.bind (run row12107Orientation.signs 21 0x70527291926172617641213061203210219772b661a460a47694a1749174a074a04174ba64b9a197a9b4) = box12107_4_gram14_run0 :=
  box12107_4_gram14_run0_eq

def box12107_4_gram14 : Tree 12 := .close 21 0x70527291926172617641213061203210219772b661a460a47694a1749174a074a04174ba64b9a197a9b4
private theorem box12107_4_gram14_checked : box12107_4_gram14.checkToFrom row12107Orientation.signs (fun _ => false) box12107_4_gram13_left = true :=
  Tree.checkToFrom_close_eq box12107_4_gram14_run (by decide +kernel)

private def box12107_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_4_gram13_right.bind (run row12107Orientation.signs 15 0x6120219772b672a576b475a461a460a4a1749174a07474ba64b9a197a9b4))).map Grid.toRows)
private def box12107_4_gram15_run0 : Option (Grid 12) := box12107_4_gram15_run0Rows.map Grid.ofRows
private theorem box12107_4_gram15_run0_eq : (box12107_4_gram13_right.bind (run row12107Orientation.signs 15 0x6120219772b672a576b475a461a460a4a1749174a07474ba64b9a197a9b4)) = box12107_4_gram15_run0 := by decide +kernel

private theorem box12107_4_gram15_run : box12107_4_gram13_right.bind (run row12107Orientation.signs 15 0x6120219772b672a576b475a461a460a4a1749174a07474ba64b9a197a9b4) = box12107_4_gram15_run0 :=
  box12107_4_gram15_run0_eq

def box12107_4_gram15 : Tree 12 := .close 15 0x6120219772b672a576b475a461a460a4a1749174a07474ba64b9a197a9b4
private theorem box12107_4_gram15_checked : box12107_4_gram15.checkToFrom row12107Orientation.signs (fun _ => false) box12107_4_gram13_right = true :=
  Tree.checkToFrom_close_eq box12107_4_gram15_run (by decide +kernel)

def box12107_4_gram13 : Tree 12 := .split 18 0x725475a887baa864864060a442105498a085a074a8649580904140314310879440314310 4 11 (-171858017688862) box12107_4_gram14 box12107_4_gram15
private theorem box12107_4_gram13_checked : box12107_4_gram13.checkToFrom row12107Orientation.signs (fun _ => false) box12107_4_gram9_right = true :=
  Tree.checkToFrom_split_eq box12107_4_gram13_run box12107_4_gram13_left_eq box12107_4_gram13_right_eq box12107_4_gram14_checked box12107_4_gram15_checked

def box12107_4_gram9 : Tree 12 := .split 6 0x403142969174a96474ba64b9 4 8 (162819060929877) box12107_4_gram10 box12107_4_gram13
private theorem box12107_4_gram9_checked : box12107_4_gram9.checkToFrom row12107Orientation.signs (fun _ => false) box12107_4_gram8_left = true :=
  Tree.checkToFrom_split_eq box12107_4_gram9_run box12107_4_gram9_left_eq box12107_4_gram9_right_eq box12107_4_gram10_checked box12107_4_gram13_checked

private def box12107_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_4_gram8_right.bind (run row12107Orientation.signs 13 0x407676b470434031b4804310b08440314391917484ba74ba64b9))).map Grid.toRows)
private def box12107_4_gram16_run0 : Option (Grid 12) := box12107_4_gram16_run0Rows.map Grid.ofRows
private theorem box12107_4_gram16_run0_eq : (box12107_4_gram8_right.bind (run row12107Orientation.signs 13 0x407676b470434031b4804310b08440314391917484ba74ba64b9)) = box12107_4_gram16_run0 := by decide +kernel

private theorem box12107_4_gram16_run : box12107_4_gram8_right.bind (run row12107Orientation.signs 13 0x407676b470434031b4804310b08440314391917484ba74ba64b9) = box12107_4_gram16_run0 :=
  box12107_4_gram16_run0_eq

def box12107_4_gram16 : Tree 12 := .close 13 0x407676b470434031b4804310b08440314391917484ba74ba64b9
private theorem box12107_4_gram16_checked : box12107_4_gram16.checkToFrom row12107Orientation.signs (fun _ => false) box12107_4_gram8_right = true :=
  Tree.checkToFrom_close_eq box12107_4_gram16_run (by decide +kernel)

def box12107_4_gram8 : Tree 12 := .split 7 0x431040314310403143104031b4a8 4 11 (-138080972704547) box12107_4_gram9 box12107_4_gram16
private theorem box12107_4_gram8_checked : box12107_4_gram8.checkToFrom row12107Orientation.signs (fun _ => false) box12107_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box12107_4_gram8_run box12107_4_gram8_left_eq box12107_4_gram8_right_eq box12107_4_gram9_checked box12107_4_gram16_checked

def box12107_4_gram0 : Tree 12 := .split 23 0xb3a792b6b29621303210a3b7b3a792b6b296a3b792b6b296439121303210b19792b6b29661949174b08321303210 4 8 (120003059186577) box12107_4_gram1 box12107_4_gram8
private theorem box12107_4_gram0_checked : box12107_4_gram0.checkToFrom row12107Orientation.signs (fun _ => false) box12107_4_start = true :=
  Tree.checkToFrom_split_eq box12107_4_gram0_run box12107_4_gram0_left_eq box12107_4_gram0_right_eq box12107_4_gram1_checked box12107_4_gram8_checked

def box12107_4 : CoherenceTree 12 := .box box12107_4_gram0

theorem box12107_4_checked : box12107_4.withAngles row12107Pattern row12107Orientation.signs row12107Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12107Pattern) (s := row12107Orientation.signs) (cuts := row12107Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box12107_4_gram0)
    box12107_4_start_eq box12107_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
