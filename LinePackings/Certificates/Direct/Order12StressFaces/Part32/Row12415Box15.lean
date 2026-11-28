module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12415Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12415Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12415 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12415_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12415Pattern row12415Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box12415_15_start : Option (Grid 12) := box12415_15_startRows.map Grid.ofRows
private theorem box12415_15_start_eq : (some (angleStart row12415Pattern row12415Cuts (209329421742506, 209698857649439))) = box12415_15_start := by decide +kernel

private def box12415_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_15_start.bind (run row12415Orientation.signs 2 0x61a46372))).map Grid.toRows)
private def box12415_15_gram0_run0 : Option (Grid 12) := box12415_15_gram0_run0Rows.map Grid.ofRows
private theorem box12415_15_gram0_run0_eq : (box12415_15_start.bind (run row12415Orientation.signs 2 0x61a46372)) = box12415_15_gram0_run0 := by decide +kernel

private theorem box12415_15_gram0_run : box12415_15_start.bind (run row12415Orientation.signs 2 0x61a46372) = box12415_15_gram0_run0 :=
  box12415_15_gram0_run0_eq

private def box12415_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_15_gram0_run0 0 0 1 5 (115906242516301) false).map Grid.toRows)
private def box12415_15_gram0_left : Option (Grid 12) := box12415_15_gram0_leftRows.map Grid.ofRows
private theorem box12415_15_gram0_left_eq : splitChild? row12415Orientation.signs box12415_15_gram0_run0 0 0 1 5 (115906242516301) false = box12415_15_gram0_left := by decide +kernel

private def box12415_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_15_gram0_run0 0 0 1 5 (115906242516301) true).map Grid.toRows)
private def box12415_15_gram0_right : Option (Grid 12) := box12415_15_gram0_rightRows.map Grid.ofRows
private theorem box12415_15_gram0_right_eq : splitChild? row12415Orientation.signs box12415_15_gram0_run0 0 0 1 5 (115906242516301) true = box12415_15_gram0_right := by decide +kernel

private def box12415_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_15_gram0_left.bind (run row12415Orientation.signs 23 0xb4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba64))).map Grid.toRows)
private def box12415_15_gram1_run0 : Option (Grid 12) := box12415_15_gram1_run0Rows.map Grid.ofRows
private theorem box12415_15_gram1_run0_eq : (box12415_15_gram0_left.bind (run row12415Orientation.signs 23 0xb4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba64)) = box12415_15_gram1_run0 := by decide +kernel

private theorem box12415_15_gram1_run : box12415_15_gram0_left.bind (run row12415Orientation.signs 23 0xb4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba64) = box12415_15_gram1_run0 :=
  box12415_15_gram1_run0_eq

private def box12415_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_15_gram1_run0 0 0 3 5 (-111695996987467) false).map Grid.toRows)
private def box12415_15_gram1_left : Option (Grid 12) := box12415_15_gram1_leftRows.map Grid.ofRows
private theorem box12415_15_gram1_left_eq : splitChild? row12415Orientation.signs box12415_15_gram1_run0 0 0 3 5 (-111695996987467) false = box12415_15_gram1_left := by decide +kernel

private def box12415_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_15_gram1_run0 0 0 3 5 (-111695996987467) true).map Grid.toRows)
private def box12415_15_gram1_right : Option (Grid 12) := box12415_15_gram1_rightRows.map Grid.ofRows
private theorem box12415_15_gram1_right_eq : splitChild? row12415Orientation.signs box12415_15_gram1_run0 0 0 3 5 (-111695996987467) true = box12415_15_gram1_right := by decide +kernel

private def box12415_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_15_gram1_left.bind (run row12415Orientation.signs 3 0x312021a44253))).map Grid.toRows)
private def box12415_15_gram2_run0 : Option (Grid 12) := box12415_15_gram2_run0Rows.map Grid.ofRows
private theorem box12415_15_gram2_run0_eq : (box12415_15_gram1_left.bind (run row12415Orientation.signs 3 0x312021a44253)) = box12415_15_gram2_run0 := by decide +kernel

private theorem box12415_15_gram2_run : box12415_15_gram1_left.bind (run row12415Orientation.signs 3 0x312021a44253) = box12415_15_gram2_run0 :=
  box12415_15_gram2_run0_eq

def box12415_15_gram2 : Tree 12 := .close 3 0x312021a44253
private theorem box12415_15_gram2_checked : box12415_15_gram2.checkToFrom row12415Orientation.signs (fun _ => false) box12415_15_gram1_left = true :=
  Tree.checkToFrom_close_eq box12415_15_gram2_run (by decide +kernel)

private def box12415_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_15_gram1_right.bind (run row12415Orientation.signs 11 0xb4a9ba94ba64b4a9ba94b4a9ba94ba64b4a9ba94ba64))).map Grid.toRows)
private def box12415_15_gram3_run0 : Option (Grid 12) := box12415_15_gram3_run0Rows.map Grid.ofRows
private theorem box12415_15_gram3_run0_eq : (box12415_15_gram1_right.bind (run row12415Orientation.signs 11 0xb4a9ba94ba64b4a9ba94b4a9ba94ba64b4a9ba94ba64)) = box12415_15_gram3_run0 := by decide +kernel

private theorem box12415_15_gram3_run : box12415_15_gram1_right.bind (run row12415Orientation.signs 11 0xb4a9ba94ba64b4a9ba94b4a9ba94ba64b4a9ba94ba64) = box12415_15_gram3_run0 :=
  box12415_15_gram3_run0_eq

private def box12415_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_15_gram3_run0 0 0 1 5 (74830063046596) false).map Grid.toRows)
private def box12415_15_gram3_left : Option (Grid 12) := box12415_15_gram3_leftRows.map Grid.ofRows
private theorem box12415_15_gram3_left_eq : splitChild? row12415Orientation.signs box12415_15_gram3_run0 0 0 1 5 (74830063046596) false = box12415_15_gram3_left := by decide +kernel

private def box12415_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_15_gram3_run0 0 0 1 5 (74830063046596) true).map Grid.toRows)
private def box12415_15_gram3_right : Option (Grid 12) := box12415_15_gram3_rightRows.map Grid.ofRows
private theorem box12415_15_gram3_right_eq : splitChild? row12415Orientation.signs box12415_15_gram3_run0 0 0 1 5 (74830063046596) true = box12415_15_gram3_right := by decide +kernel

private def box12415_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_15_gram3_left.bind (run row12415Orientation.signs 6 0xa54195a451a4a154a571a541))).map Grid.toRows)
private def box12415_15_gram4_run0 : Option (Grid 12) := box12415_15_gram4_run0Rows.map Grid.ofRows
private theorem box12415_15_gram4_run0_eq : (box12415_15_gram3_left.bind (run row12415Orientation.signs 6 0xa54195a451a4a154a571a541)) = box12415_15_gram4_run0 := by decide +kernel

private theorem box12415_15_gram4_run : box12415_15_gram3_left.bind (run row12415Orientation.signs 6 0xa54195a451a4a154a571a541) = box12415_15_gram4_run0 :=
  box12415_15_gram4_run0_eq

private def box12415_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_15_gram4_run0 0 0 3 5 (-74822048010184) false).map Grid.toRows)
private def box12415_15_gram4_left : Option (Grid 12) := box12415_15_gram4_leftRows.map Grid.ofRows
private theorem box12415_15_gram4_left_eq : splitChild? row12415Orientation.signs box12415_15_gram4_run0 0 0 3 5 (-74822048010184) false = box12415_15_gram4_left := by decide +kernel

private def box12415_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_15_gram4_run0 0 0 3 5 (-74822048010184) true).map Grid.toRows)
private def box12415_15_gram4_right : Option (Grid 12) := box12415_15_gram4_rightRows.map Grid.ofRows
private theorem box12415_15_gram4_right_eq : splitChild? row12415Orientation.signs box12415_15_gram4_run0 0 0 3 5 (-74822048010184) true = box12415_15_gram4_right := by decide +kernel

private theorem box12415_15_gram5_run : box12415_15_gram4_left.bind (run row12415Orientation.signs 0 0x0) = box12415_15_gram4_left :=
  run_from_zero row12415Orientation.signs 0 box12415_15_gram4_left

private def box12415_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_15_gram4_left 0 0 3 5 (-93259022498826) false).map Grid.toRows)
private def box12415_15_gram5_left : Option (Grid 12) := box12415_15_gram5_leftRows.map Grid.ofRows
private theorem box12415_15_gram5_left_eq : splitChild? row12415Orientation.signs box12415_15_gram4_left 0 0 3 5 (-93259022498826) false = box12415_15_gram5_left := by decide +kernel

private def box12415_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_15_gram4_left 0 0 3 5 (-93259022498826) true).map Grid.toRows)
private def box12415_15_gram5_right : Option (Grid 12) := box12415_15_gram5_rightRows.map Grid.ofRows
private theorem box12415_15_gram5_right_eq : splitChild? row12415Orientation.signs box12415_15_gram4_left 0 0 3 5 (-93259022498826) true = box12415_15_gram5_right := by decide +kernel

private def box12415_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_15_gram5_left.bind (run row12415Orientation.signs 13 0x84b998a4a89484b9a875987598b495a4a57184b9987587537153))).map Grid.toRows)
private def box12415_15_gram6_run0 : Option (Grid 12) := box12415_15_gram6_run0Rows.map Grid.ofRows
private theorem box12415_15_gram6_run0_eq : (box12415_15_gram5_left.bind (run row12415Orientation.signs 13 0x84b998a4a89484b9a875987598b495a4a57184b9987587537153)) = box12415_15_gram6_run0 := by decide +kernel

private theorem box12415_15_gram6_run : box12415_15_gram5_left.bind (run row12415Orientation.signs 13 0x84b998a4a89484b9a875987598b495a4a57184b9987587537153) = box12415_15_gram6_run0 :=
  box12415_15_gram6_run0_eq

def box12415_15_gram6 : Tree 12 := .close 13 0x84b998a4a89484b9a875987598b495a4a57184b9987587537153
private theorem box12415_15_gram6_checked : box12415_15_gram6.checkToFrom row12415Orientation.signs (fun _ => false) box12415_15_gram5_left = true :=
  Tree.checkToFrom_close_eq box12415_15_gram6_run (by decide +kernel)

private def box12415_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_15_gram5_right.bind (run row12415Orientation.signs 14 0xa571a54151a7a154718381538143a571431081758753715340515031))).map Grid.toRows)
private def box12415_15_gram7_run0 : Option (Grid 12) := box12415_15_gram7_run0Rows.map Grid.ofRows
private theorem box12415_15_gram7_run0_eq : (box12415_15_gram5_right.bind (run row12415Orientation.signs 14 0xa571a54151a7a154718381538143a571431081758753715340515031)) = box12415_15_gram7_run0 := by decide +kernel

private theorem box12415_15_gram7_run : box12415_15_gram5_right.bind (run row12415Orientation.signs 14 0xa571a54151a7a154718381538143a571431081758753715340515031) = box12415_15_gram7_run0 :=
  box12415_15_gram7_run0_eq

def box12415_15_gram7 : Tree 12 := .close 14 0xa571a54151a7a154718381538143a571431081758753715340515031
private theorem box12415_15_gram7_checked : box12415_15_gram7.checkToFrom row12415Orientation.signs (fun _ => false) box12415_15_gram5_right = true :=
  Tree.checkToFrom_close_eq box12415_15_gram7_run (by decide +kernel)

def box12415_15_gram5 : Tree 12 := .split 0 0x0 3 5 (-93259022498826) box12415_15_gram6 box12415_15_gram7
private theorem box12415_15_gram5_checked : box12415_15_gram5.checkToFrom row12415Orientation.signs (fun _ => false) box12415_15_gram4_left = true :=
  Tree.checkToFrom_split_eq box12415_15_gram5_run box12415_15_gram5_left_eq box12415_15_gram5_right_eq box12415_15_gram6_checked box12415_15_gram7_checked

private def box12415_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_15_gram4_right.bind (run row12415Orientation.signs 3 0x304140515031))).map Grid.toRows)
private def box12415_15_gram8_run0 : Option (Grid 12) := box12415_15_gram8_run0Rows.map Grid.ofRows
private theorem box12415_15_gram8_run0_eq : (box12415_15_gram4_right.bind (run row12415Orientation.signs 3 0x304140515031)) = box12415_15_gram8_run0 := by decide +kernel

private theorem box12415_15_gram8_run : box12415_15_gram4_right.bind (run row12415Orientation.signs 3 0x304140515031) = box12415_15_gram8_run0 :=
  box12415_15_gram8_run0_eq

def box12415_15_gram8 : Tree 12 := .close 3 0x304140515031
private theorem box12415_15_gram8_checked : box12415_15_gram8.checkToFrom row12415Orientation.signs (fun _ => false) box12415_15_gram4_right = true :=
  Tree.checkToFrom_close_eq box12415_15_gram8_run (by decide +kernel)

def box12415_15_gram4 : Tree 12 := .split 6 0xa54195a451a4a154a571a541 3 5 (-74822048010184) box12415_15_gram5 box12415_15_gram8
private theorem box12415_15_gram4_checked : box12415_15_gram4.checkToFrom row12415Orientation.signs (fun _ => false) box12415_15_gram3_left = true :=
  Tree.checkToFrom_split_eq box12415_15_gram4_run box12415_15_gram4_left_eq box12415_15_gram4_right_eq box12415_15_gram5_checked box12415_15_gram8_checked

private theorem box12415_15_gram9_run : box12415_15_gram3_right.bind (run row12415Orientation.signs 0 0x0) = box12415_15_gram3_right :=
  run_from_zero row12415Orientation.signs 0 box12415_15_gram3_right

private def box12415_15_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_15_gram3_right 0 0 3 5 (-70786184470535) false).map Grid.toRows)
private def box12415_15_gram9_left : Option (Grid 12) := box12415_15_gram9_leftRows.map Grid.ofRows
private theorem box12415_15_gram9_left_eq : splitChild? row12415Orientation.signs box12415_15_gram3_right 0 0 3 5 (-70786184470535) false = box12415_15_gram9_left := by decide +kernel

private def box12415_15_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_15_gram3_right 0 0 3 5 (-70786184470535) true).map Grid.toRows)
private def box12415_15_gram9_right : Option (Grid 12) := box12415_15_gram9_rightRows.map Grid.ofRows
private theorem box12415_15_gram9_right_eq : splitChild? row12415Orientation.signs box12415_15_gram3_right 0 0 3 5 (-70786184470535) true = box12415_15_gram9_right := by decide +kernel

private def box12415_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_15_gram9_left.bind (run row12415Orientation.signs 7 0x213032102130321074a242532153))).map Grid.toRows)
private def box12415_15_gram10_run0 : Option (Grid 12) := box12415_15_gram10_run0Rows.map Grid.ofRows
private theorem box12415_15_gram10_run0_eq : (box12415_15_gram9_left.bind (run row12415Orientation.signs 7 0x213032102130321074a242532153)) = box12415_15_gram10_run0 := by decide +kernel

private theorem box12415_15_gram10_run : box12415_15_gram9_left.bind (run row12415Orientation.signs 7 0x213032102130321074a242532153) = box12415_15_gram10_run0 :=
  box12415_15_gram10_run0_eq

private def box12415_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_15_gram10_run0 0 0 1 5 (95368152781448) false).map Grid.toRows)
private def box12415_15_gram10_left : Option (Grid 12) := box12415_15_gram10_leftRows.map Grid.ofRows
private theorem box12415_15_gram10_left_eq : splitChild? row12415Orientation.signs box12415_15_gram10_run0 0 0 1 5 (95368152781448) false = box12415_15_gram10_left := by decide +kernel

private def box12415_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_15_gram10_run0 0 0 1 5 (95368152781448) true).map Grid.toRows)
private def box12415_15_gram10_right : Option (Grid 12) := box12415_15_gram10_rightRows.map Grid.ofRows
private theorem box12415_15_gram10_right_eq : splitChild? row12415Orientation.signs box12415_15_gram10_run0 0 0 1 5 (95368152781448) true = box12415_15_gram10_right := by decide +kernel

private def box12415_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_15_gram10_left.bind (run row12415Orientation.signs 3 0x91544251a541))).map Grid.toRows)
private def box12415_15_gram11_run0 : Option (Grid 12) := box12415_15_gram11_run0Rows.map Grid.ofRows
private theorem box12415_15_gram11_run0_eq : (box12415_15_gram10_left.bind (run row12415Orientation.signs 3 0x91544251a541)) = box12415_15_gram11_run0 := by decide +kernel

private theorem box12415_15_gram11_run : box12415_15_gram10_left.bind (run row12415Orientation.signs 3 0x91544251a541) = box12415_15_gram11_run0 :=
  box12415_15_gram11_run0_eq

private def box12415_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_15_gram11_run0 0 0 3 5 (-91241090729001) false).map Grid.toRows)
private def box12415_15_gram11_left : Option (Grid 12) := box12415_15_gram11_leftRows.map Grid.ofRows
private theorem box12415_15_gram11_left_eq : splitChild? row12415Orientation.signs box12415_15_gram11_run0 0 0 3 5 (-91241090729001) false = box12415_15_gram11_left := by decide +kernel

private def box12415_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_15_gram11_run0 0 0 3 5 (-91241090729001) true).map Grid.toRows)
private def box12415_15_gram11_right : Option (Grid 12) := box12415_15_gram11_rightRows.map Grid.ofRows
private theorem box12415_15_gram11_right_eq : splitChild? row12415Orientation.signs box12415_15_gram11_run0 0 0 3 5 (-91241090729001) true = box12415_15_gram11_right := by decide +kernel

private def box12415_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_15_gram11_left.bind (run row12415Orientation.signs 32 0x81a7a8b6718681768795a87598b486b495a4ba94ba84a154a873a573a5438143a37276a18671a86187617621a321432181702130b4a961a8a2b6728586b4ba94ba8482738253b2438143713276a17081a86142516120321084b9b4a9a875987586b495a4ba84b384a543a571a861a3214321817021306120321084b9a875987586b495a4a543814371327032a5714251a241a32143212130321084b97285987595a4a154827382537132a57142516051a241213032107285a154827382537132a57121303210728582538643a54371326521a3216321213061203210728563b4b3848253708182716051a2416521432121306120321065a9875342532153814343525031))).map Grid.toRows)
private def box12415_15_gram12_run0 : Option (Grid 12) := box12415_15_gram12_run0Rows.map Grid.ofRows
private theorem box12415_15_gram12_run0_eq : (box12415_15_gram11_left.bind (run row12415Orientation.signs 32 0x81a7a8b6718681768795a87598b486b495a4ba94ba84a154a873a573a5438143a37276a18671a86187617621a321432181702130b4a961a8a2b6728586b4ba94ba8482738253b2438143713276a17081a86142516120321084b9b4a9a875987586b495a4ba84b384a543a571a861a3214321817021306120321084b9a875987586b495a4a543814371327032a5714251a241a32143212130321084b97285987595a4a154827382537132a57142516051a241213032107285a154827382537132a57121303210728582538643a54371326521a3216321213061203210728563b4b3848253708182716051a2416521432121306120321065a9875342532153814343525031)) = box12415_15_gram12_run0 := by decide +kernel

private def box12415_15_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_15_gram12_run0.bind (run row12415Orientation.signs 32 0x81a7a8b6718681768795a87598b486b495a4ba94ba84a154a873a573a5438143a37276a18671a86187617621a321432181702130b4a961a8a2b6728586b4ba94ba8482738253b2438143713276a17081a86142516120321084b9b4a9a875987586b495a4ba84b384a543a571a861a3214321817021306120321084b9a875987586b495a4a543814371327032a5714251a241a32143212130321084b97285987595a4a154827382537132a57142516051a241213032107285a154827382537132a5712130))).map Grid.toRows)
private def box12415_15_gram12_run32 : Option (Grid 12) := box12415_15_gram12_run32Rows.map Grid.ofRows
private theorem box12415_15_gram12_run32_eq : (box12415_15_gram12_run0.bind (run row12415Orientation.signs 32 0x81a7a8b6718681768795a87598b486b495a4ba94ba84a154a873a573a5438143a37276a18671a86187617621a321432181702130b4a961a8a2b6728586b4ba94ba8482738253b2438143713276a17081a86142516120321084b9b4a9a875987586b495a4ba84b384a543a571a861a3214321817021306120321084b9a875987586b495a4a543814371327032a5714251a241a32143212130321084b97285987595a4a154827382537132a57142516051a241213032107285a154827382537132a5712130)) = box12415_15_gram12_run32 := by decide +kernel

private def box12415_15_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_15_gram12_run32.bind (run row12415Orientation.signs 32 0x81a7a8b6718681768795a87598b486b495a4ba94ba84a154a873a573a5438143a37276a18671a86187617621a321432181702130b4a961a8a2b6728586b4ba94ba8482738253b2438143713276a17081a86142516120321084b9b4a9a875987586b495a4ba84b384a543a571a861a3214321817021306120321084b9a875987586b495a4))).map Grid.toRows)
private def box12415_15_gram12_run64 : Option (Grid 12) := box12415_15_gram12_run64Rows.map Grid.ofRows
private theorem box12415_15_gram12_run64_eq : (box12415_15_gram12_run32.bind (run row12415Orientation.signs 32 0x81a7a8b6718681768795a87598b486b495a4ba94ba84a154a873a573a5438143a37276a18671a86187617621a321432181702130b4a961a8a2b6728586b4ba94ba8482738253b2438143713276a17081a86142516120321084b9b4a9a875987586b495a4ba84b384a543a571a861a3214321817021306120321084b9a875987586b495a4)) = box12415_15_gram12_run64 := by decide +kernel

private def box12415_15_gram12_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_15_gram12_run64.bind (run row12415Orientation.signs 32 0x81a7a8b6718681768795a87598b486b495a4ba94ba84a154a873a573a5438143a37276a18671a86187617621a321432181702130b4a961a8a2b6728586b4ba94ba848273))).map Grid.toRows)
private def box12415_15_gram12_run96 : Option (Grid 12) := box12415_15_gram12_run96Rows.map Grid.ofRows
private theorem box12415_15_gram12_run96_eq : (box12415_15_gram12_run64.bind (run row12415Orientation.signs 32 0x81a7a8b6718681768795a87598b486b495a4ba94ba84a154a873a573a5438143a37276a18671a86187617621a321432181702130b4a961a8a2b6728586b4ba94ba848273)) = box12415_15_gram12_run96 := by decide +kernel

private def box12415_15_gram12_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_15_gram12_run96.bind (run row12415Orientation.signs 2 0x81a7a8b6))).map Grid.toRows)
private def box12415_15_gram12_run128 : Option (Grid 12) := box12415_15_gram12_run128Rows.map Grid.ofRows
private theorem box12415_15_gram12_run128_eq : (box12415_15_gram12_run96.bind (run row12415Orientation.signs 2 0x81a7a8b6)) = box12415_15_gram12_run128 := by decide +kernel

private theorem box12415_15_gram12_run : box12415_15_gram11_left.bind (run row12415Orientation.signs 130 0x81a7a8b6718681768795a87598b486b495a4ba94ba84a154a873a573a5438143a37276a18671a86187617621a321432181702130b4a961a8a2b6728586b4ba94ba8482738253b2438143713276a17081a86142516120321084b9b4a9a875987586b495a4ba84b384a543a571a861a3214321817021306120321084b9a875987586b495a4a543814371327032a5714251a241a32143212130321084b97285987595a4a154827382537132a57142516051a241213032107285a154827382537132a57121303210728582538643a54371326521a3216321213061203210728563b4b3848253708182716051a2416521432121306120321065a9875342532153814343525031) = box12415_15_gram12_run128 :=
  run_from_eq row12415Orientation.signs 32 98 0x81a7a8b6718681768795a87598b486b495a4ba94ba84a154a873a573a5438143a37276a18671a86187617621a321432181702130b4a961a8a2b6728586b4ba94ba8482738253b2438143713276a17081a86142516120321084b9b4a9a875987586b495a4ba84b384a543a571a861a3214321817021306120321084b9a875987586b495a4a543814371327032a5714251a241a32143212130321084b97285987595a4a154827382537132a57142516051a241213032107285a154827382537132a57121303210728582538643a54371326521a3216321213061203210728563b4b3848253708182716051a2416521432121306120321065a9875342532153814343525031 box12415_15_gram12_run0_eq (run_from_eq row12415Orientation.signs 32 66 0x81a7a8b6718681768795a87598b486b495a4ba94ba84a154a873a573a5438143a37276a18671a86187617621a321432181702130b4a961a8a2b6728586b4ba94ba8482738253b2438143713276a17081a86142516120321084b9b4a9a875987586b495a4ba84b384a543a571a861a3214321817021306120321084b9a875987586b495a4a543814371327032a5714251a241a32143212130321084b97285987595a4a154827382537132a57142516051a241213032107285a154827382537132a5712130 box12415_15_gram12_run32_eq (run_from_eq row12415Orientation.signs 32 34 0x81a7a8b6718681768795a87598b486b495a4ba94ba84a154a873a573a5438143a37276a18671a86187617621a321432181702130b4a961a8a2b6728586b4ba94ba8482738253b2438143713276a17081a86142516120321084b9b4a9a875987586b495a4ba84b384a543a571a861a3214321817021306120321084b9a875987586b495a4 box12415_15_gram12_run64_eq (run_from_eq row12415Orientation.signs 32 2 0x81a7a8b6718681768795a87598b486b495a4ba94ba84a154a873a573a5438143a37276a18671a86187617621a321432181702130b4a961a8a2b6728586b4ba94ba848273 box12415_15_gram12_run96_eq (box12415_15_gram12_run128_eq))))

def box12415_15_gram12 : Tree 12 := .close 130 0x81a7a8b6718681768795a87598b486b495a4ba94ba84a154a873a573a5438143a37276a18671a86187617621a321432181702130b4a961a8a2b6728586b4ba94ba8482738253b2438143713276a17081a86142516120321084b9b4a9a875987586b495a4ba84b384a543a571a861a3214321817021306120321084b9a875987586b495a4a543814371327032a5714251a241a32143212130321084b97285987595a4a154827382537132a57142516051a241213032107285a154827382537132a57121303210728582538643a54371326521a3216321213061203210728563b4b3848253708182716051a2416521432121306120321065a9875342532153814343525031
private theorem box12415_15_gram12_checked : box12415_15_gram12.checkToFrom row12415Orientation.signs (fun _ => false) box12415_15_gram11_left = true :=
  Tree.checkToFrom_close_eq box12415_15_gram12_run (by decide +kernel)

private def box12415_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_15_gram11_right.bind (run row12415Orientation.signs 2 0x87537153))).map Grid.toRows)
private def box12415_15_gram13_run0 : Option (Grid 12) := box12415_15_gram13_run0Rows.map Grid.ofRows
private theorem box12415_15_gram13_run0_eq : (box12415_15_gram11_right.bind (run row12415Orientation.signs 2 0x87537153)) = box12415_15_gram13_run0 := by decide +kernel

private theorem box12415_15_gram13_run : box12415_15_gram11_right.bind (run row12415Orientation.signs 2 0x87537153) = box12415_15_gram13_run0 :=
  box12415_15_gram13_run0_eq

private def box12415_15_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_15_gram13_run0 0 0 1 5 (85099107914022) false).map Grid.toRows)
private def box12415_15_gram13_left : Option (Grid 12) := box12415_15_gram13_leftRows.map Grid.ofRows
private theorem box12415_15_gram13_left_eq : splitChild? row12415Orientation.signs box12415_15_gram13_run0 0 0 1 5 (85099107914022) false = box12415_15_gram13_left := by decide +kernel

private def box12415_15_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_15_gram13_run0 0 0 1 5 (85099107914022) true).map Grid.toRows)
private def box12415_15_gram13_right : Option (Grid 12) := box12415_15_gram13_rightRows.map Grid.ofRows
private theorem box12415_15_gram13_right_eq : splitChild? row12415Orientation.signs box12415_15_gram13_run0 0 0 1 5 (85099107914022) true = box12415_15_gram13_right := by decide +kernel

private def box12415_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_15_gram13_left.bind (run row12415Orientation.signs 32 0x83a7a38787a5a8b4a3b4ba94b384b4a9ba94ba84a8b984b9b4a9a8759875a37598b495a4ba94ba84b493a541934184b9b398a875987598b497a495a491a4a154a5717451a541934191a4b384a154718381538143a5719351435143109375817595a491a4a1547153a57140515031))).map Grid.toRows)
private def box12415_15_gram14_run0 : Option (Grid 12) := box12415_15_gram14_run0Rows.map Grid.ofRows
private theorem box12415_15_gram14_run0_eq : (box12415_15_gram13_left.bind (run row12415Orientation.signs 32 0x83a7a38787a5a8b4a3b4ba94b384b4a9ba94ba84a8b984b9b4a9a8759875a37598b495a4ba94ba84b493a541934184b9b398a875987598b497a495a491a4a154a5717451a541934191a4b384a154718381538143a5719351435143109375817595a491a4a1547153a57140515031)) = box12415_15_gram14_run0 := by decide +kernel

private def box12415_15_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_15_gram14_run0.bind (run row12415Orientation.signs 23 0x83a7a38787a5a8b4a3b4ba94b384b4a9ba94ba84a8b984b9b4a9a8759875a37598b495a4ba94ba84b493a5419341))).map Grid.toRows)
private def box12415_15_gram14_run32 : Option (Grid 12) := box12415_15_gram14_run32Rows.map Grid.ofRows
private theorem box12415_15_gram14_run32_eq : (box12415_15_gram14_run0.bind (run row12415Orientation.signs 23 0x83a7a38787a5a8b4a3b4ba94b384b4a9ba94ba84a8b984b9b4a9a8759875a37598b495a4ba94ba84b493a5419341)) = box12415_15_gram14_run32 := by decide +kernel

private theorem box12415_15_gram14_run : box12415_15_gram13_left.bind (run row12415Orientation.signs 55 0x83a7a38787a5a8b4a3b4ba94b384b4a9ba94ba84a8b984b9b4a9a8759875a37598b495a4ba94ba84b493a541934184b9b398a875987598b497a495a491a4a154a5717451a541934191a4b384a154718381538143a5719351435143109375817595a491a4a1547153a57140515031) = box12415_15_gram14_run32 :=
  run_from_eq row12415Orientation.signs 32 23 0x83a7a38787a5a8b4a3b4ba94b384b4a9ba94ba84a8b984b9b4a9a8759875a37598b495a4ba94ba84b493a541934184b9b398a875987598b497a495a491a4a154a5717451a541934191a4b384a154718381538143a5719351435143109375817595a491a4a1547153a57140515031 box12415_15_gram14_run0_eq (box12415_15_gram14_run32_eq)

def box12415_15_gram14 : Tree 12 := .close 55 0x83a7a38787a5a8b4a3b4ba94b384b4a9ba94ba84a8b984b9b4a9a8759875a37598b495a4ba94ba84b493a541934184b9b398a875987598b497a495a491a4a154a5717451a541934191a4b384a154718381538143a5719351435143109375817595a491a4a1547153a57140515031
private theorem box12415_15_gram14_checked : box12415_15_gram14.checkToFrom row12415Orientation.signs (fun _ => false) box12415_15_gram13_left = true :=
  Tree.checkToFrom_close_eq box12415_15_gram14_run (by decide +kernel)

private def box12415_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_15_gram13_right.bind (run row12415Orientation.signs 25 0x4251213032102130321086b4864340312130321063b4b384a1548243a5714351432121303210847581757153215374514251))).map Grid.toRows)
private def box12415_15_gram15_run0 : Option (Grid 12) := box12415_15_gram15_run0Rows.map Grid.ofRows
private theorem box12415_15_gram15_run0_eq : (box12415_15_gram13_right.bind (run row12415Orientation.signs 25 0x4251213032102130321086b4864340312130321063b4b384a1548243a5714351432121303210847581757153215374514251)) = box12415_15_gram15_run0 := by decide +kernel

private theorem box12415_15_gram15_run : box12415_15_gram13_right.bind (run row12415Orientation.signs 25 0x4251213032102130321086b4864340312130321063b4b384a1548243a5714351432121303210847581757153215374514251) = box12415_15_gram15_run0 :=
  box12415_15_gram15_run0_eq

private def box12415_15_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_15_gram15_run0 0 0 3 5 (-81013637599768) false).map Grid.toRows)
private def box12415_15_gram15_left : Option (Grid 12) := box12415_15_gram15_leftRows.map Grid.ofRows
private theorem box12415_15_gram15_left_eq : splitChild? row12415Orientation.signs box12415_15_gram15_run0 0 0 3 5 (-81013637599768) false = box12415_15_gram15_left := by decide +kernel

private def box12415_15_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_15_gram15_run0 0 0 3 5 (-81013637599768) true).map Grid.toRows)
private def box12415_15_gram15_right : Option (Grid 12) := box12415_15_gram15_rightRows.map Grid.ofRows
private theorem box12415_15_gram15_right_eq : splitChild? row12415Orientation.signs box12415_15_gram15_run0 0 0 3 5 (-81013637599768) true = box12415_15_gram15_right := by decide +kernel

private def box12415_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_15_gram15_left.bind (run row12415Orientation.signs 32 0x312032a663b4b384b364a3726372a362643276a1a271b4a9a2b6728563b4ba94ba84b3848253b2436372617276a1a861425121303210b4a9a875ba84617276a1a871a861a5412130612032107285a87586b4b3846084a1548253a5712130321084758753745342538153715321534351))).map Grid.toRows)
private def box12415_15_gram16_run0 : Option (Grid 12) := box12415_15_gram16_run0Rows.map Grid.ofRows
private theorem box12415_15_gram16_run0_eq : (box12415_15_gram15_left.bind (run row12415Orientation.signs 32 0x312032a663b4b384b364a3726372a362643276a1a271b4a9a2b6728563b4ba94ba84b3848253b2436372617276a1a861425121303210b4a9a875ba84617276a1a871a861a5412130612032107285a87586b4b3846084a1548253a5712130321084758753745342538153715321534351)) = box12415_15_gram16_run0 := by decide +kernel

private def box12415_15_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_15_gram16_run0.bind (run row12415Orientation.signs 24 0x312032a663b4b384b364a3726372a362643276a1a271b4a9a2b6728563b4ba94ba84b3848253b2436372617276a1a861))).map Grid.toRows)
private def box12415_15_gram16_run32 : Option (Grid 12) := box12415_15_gram16_run32Rows.map Grid.ofRows
private theorem box12415_15_gram16_run32_eq : (box12415_15_gram16_run0.bind (run row12415Orientation.signs 24 0x312032a663b4b384b364a3726372a362643276a1a271b4a9a2b6728563b4ba94ba84b3848253b2436372617276a1a861)) = box12415_15_gram16_run32 := by decide +kernel

private theorem box12415_15_gram16_run : box12415_15_gram15_left.bind (run row12415Orientation.signs 56 0x312032a663b4b384b364a3726372a362643276a1a271b4a9a2b6728563b4ba94ba84b3848253b2436372617276a1a861425121303210b4a9a875ba84617276a1a871a861a5412130612032107285a87586b4b3846084a1548253a5712130321084758753745342538153715321534351) = box12415_15_gram16_run32 :=
  run_from_eq row12415Orientation.signs 32 24 0x312032a663b4b384b364a3726372a362643276a1a271b4a9a2b6728563b4ba94ba84b3848253b2436372617276a1a861425121303210b4a9a875ba84617276a1a871a861a5412130612032107285a87586b4b3846084a1548253a5712130321084758753745342538153715321534351 box12415_15_gram16_run0_eq (box12415_15_gram16_run32_eq)

def box12415_15_gram16 : Tree 12 := .close 56 0x312032a663b4b384b364a3726372a362643276a1a271b4a9a2b6728563b4ba94ba84b3848253b2436372617276a1a861425121303210b4a9a875ba84617276a1a871a861a5412130612032107285a87586b4b3846084a1548253a5712130321084758753745342538153715321534351
private theorem box12415_15_gram16_checked : box12415_15_gram16.checkToFrom row12415Orientation.signs (fun _ => false) box12415_15_gram15_left = true :=
  Tree.checkToFrom_close_eq box12415_15_gram16_run (by decide +kernel)

private def box12415_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_15_gram15_right.bind (run row12415Orientation.signs 32 0x312021a7a2b6b2a632a67285a3b463b482b4ba94ba84b384b243a372637276a1a2714251324021306120b4a921a7a2b642b67285a8b4ba94ba84b38460848253b24332402130b4a9ba94ba84b384a871425132402130b4a9ba84a154a871a57140313240a875847587537453815371538143435140515031))).map Grid.toRows)
private def box12415_15_gram17_run0 : Option (Grid 12) := box12415_15_gram17_run0Rows.map Grid.ofRows
private theorem box12415_15_gram17_run0_eq : (box12415_15_gram15_right.bind (run row12415Orientation.signs 32 0x312021a7a2b6b2a632a67285a3b463b482b4ba94ba84b384b243a372637276a1a2714251324021306120b4a921a7a2b642b67285a8b4ba94ba84b38460848253b24332402130b4a9ba94ba84b384a871425132402130b4a9ba84a154a871a57140313240a875847587537453815371538143435140515031)) = box12415_15_gram17_run0 := by decide +kernel

private def box12415_15_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_15_gram17_run0.bind (run row12415Orientation.signs 28 0x312021a7a2b6b2a632a67285a3b463b482b4ba94ba84b384b243a372637276a1a2714251324021306120b4a921a7a2b642b67285a8b4ba94))).map Grid.toRows)
private def box12415_15_gram17_run32 : Option (Grid 12) := box12415_15_gram17_run32Rows.map Grid.ofRows
private theorem box12415_15_gram17_run32_eq : (box12415_15_gram17_run0.bind (run row12415Orientation.signs 28 0x312021a7a2b6b2a632a67285a3b463b482b4ba94ba84b384b243a372637276a1a2714251324021306120b4a921a7a2b642b67285a8b4ba94)) = box12415_15_gram17_run32 := by decide +kernel

private theorem box12415_15_gram17_run : box12415_15_gram15_right.bind (run row12415Orientation.signs 60 0x312021a7a2b6b2a632a67285a3b463b482b4ba94ba84b384b243a372637276a1a2714251324021306120b4a921a7a2b642b67285a8b4ba94ba84b38460848253b24332402130b4a9ba94ba84b384a871425132402130b4a9ba84a154a871a57140313240a875847587537453815371538143435140515031) = box12415_15_gram17_run32 :=
  run_from_eq row12415Orientation.signs 32 28 0x312021a7a2b6b2a632a67285a3b463b482b4ba94ba84b384b243a372637276a1a2714251324021306120b4a921a7a2b642b67285a8b4ba94ba84b38460848253b24332402130b4a9ba94ba84b384a871425132402130b4a9ba84a154a871a57140313240a875847587537453815371538143435140515031 box12415_15_gram17_run0_eq (box12415_15_gram17_run32_eq)

def box12415_15_gram17 : Tree 12 := .close 60 0x312021a7a2b6b2a632a67285a3b463b482b4ba94ba84b384b243a372637276a1a2714251324021306120b4a921a7a2b642b67285a8b4ba94ba84b38460848253b24332402130b4a9ba94ba84b384a871425132402130b4a9ba84a154a871a57140313240a875847587537453815371538143435140515031
private theorem box12415_15_gram17_checked : box12415_15_gram17.checkToFrom row12415Orientation.signs (fun _ => false) box12415_15_gram15_right = true :=
  Tree.checkToFrom_close_eq box12415_15_gram17_run (by decide +kernel)

def box12415_15_gram15 : Tree 12 := .split 25 0x4251213032102130321086b4864340312130321063b4b384a1548243a5714351432121303210847581757153215374514251 3 5 (-81013637599768) box12415_15_gram16 box12415_15_gram17
private theorem box12415_15_gram15_checked : box12415_15_gram15.checkToFrom row12415Orientation.signs (fun _ => false) box12415_15_gram13_right = true :=
  Tree.checkToFrom_split_eq box12415_15_gram15_run box12415_15_gram15_left_eq box12415_15_gram15_right_eq box12415_15_gram16_checked box12415_15_gram17_checked

def box12415_15_gram13 : Tree 12 := .split 2 0x87537153 1 5 (85099107914022) box12415_15_gram14 box12415_15_gram15
private theorem box12415_15_gram13_checked : box12415_15_gram13.checkToFrom row12415Orientation.signs (fun _ => false) box12415_15_gram11_right = true :=
  Tree.checkToFrom_split_eq box12415_15_gram13_run box12415_15_gram13_left_eq box12415_15_gram13_right_eq box12415_15_gram14_checked box12415_15_gram15_checked

def box12415_15_gram11 : Tree 12 := .split 3 0x91544251a541 3 5 (-91241090729001) box12415_15_gram12 box12415_15_gram13
private theorem box12415_15_gram11_checked : box12415_15_gram11.checkToFrom row12415Orientation.signs (fun _ => false) box12415_15_gram10_left = true :=
  Tree.checkToFrom_split_eq box12415_15_gram11_run box12415_15_gram11_left_eq box12415_15_gram11_right_eq box12415_15_gram12_checked box12415_15_gram13_checked

private def box12415_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_15_gram10_right.bind (run row12415Orientation.signs 32 0x2130612063424251605165214321502132108643632121306120321042516051a24165212130321063b4b3846152432150212130321065a92153a57142515031))).map Grid.toRows)
private def box12415_15_gram18_run0 : Option (Grid 12) := box12415_15_gram18_run0Rows.map Grid.ofRows
private theorem box12415_15_gram18_run0_eq : (box12415_15_gram10_right.bind (run row12415Orientation.signs 32 0x2130612063424251605165214321502132108643632121306120321042516051a24165212130321063b4b3846152432150212130321065a92153a57142515031)) = box12415_15_gram18_run0 := by decide +kernel

private theorem box12415_15_gram18_run : box12415_15_gram10_right.bind (run row12415Orientation.signs 32 0x2130612063424251605165214321502132108643632121306120321042516051a24165212130321063b4b3846152432150212130321065a92153a57142515031) = box12415_15_gram18_run0 :=
  box12415_15_gram18_run0_eq

private def box12415_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_15_gram18_run0 0 0 3 5 (-88854068997886) false).map Grid.toRows)
private def box12415_15_gram18_left : Option (Grid 12) := box12415_15_gram18_leftRows.map Grid.ofRows
private theorem box12415_15_gram18_left_eq : splitChild? row12415Orientation.signs box12415_15_gram18_run0 0 0 3 5 (-88854068997886) false = box12415_15_gram18_left := by decide +kernel

private def box12415_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_15_gram18_run0 0 0 3 5 (-88854068997886) true).map Grid.toRows)
private def box12415_15_gram18_right : Option (Grid 12) := box12415_15_gram18_rightRows.map Grid.ofRows
private theorem box12415_15_gram18_right_eq : splitChild? row12415Orientation.signs box12415_15_gram18_run0 0 0 3 5 (-88854068997886) true = box12415_15_gram18_right := by decide +kernel

private def box12415_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_15_gram18_left.bind (run row12415Orientation.signs 1 0x2153))).map Grid.toRows)
private def box12415_15_gram19_run0 : Option (Grid 12) := box12415_15_gram19_run0Rows.map Grid.ofRows
private theorem box12415_15_gram19_run0_eq : (box12415_15_gram18_left.bind (run row12415Orientation.signs 1 0x2153)) = box12415_15_gram19_run0 := by decide +kernel

private theorem box12415_15_gram19_run : box12415_15_gram18_left.bind (run row12415Orientation.signs 1 0x2153) = box12415_15_gram19_run0 :=
  box12415_15_gram19_run0_eq

def box12415_15_gram19 : Tree 12 := .close 1 0x2153
private theorem box12415_15_gram19_checked : box12415_15_gram19.checkToFrom row12415Orientation.signs (fun _ => false) box12415_15_gram18_left = true :=
  Tree.checkToFrom_close_eq box12415_15_gram19_run (by decide +kernel)

private def box12415_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_15_gram18_right.bind (run row12415Orientation.signs 7 0x7132817072858753825382437032))).map Grid.toRows)
private def box12415_15_gram20_run0 : Option (Grid 12) := box12415_15_gram20_run0Rows.map Grid.ofRows
private theorem box12415_15_gram20_run0_eq : (box12415_15_gram18_right.bind (run row12415Orientation.signs 7 0x7132817072858753825382437032)) = box12415_15_gram20_run0 := by decide +kernel

private theorem box12415_15_gram20_run : box12415_15_gram18_right.bind (run row12415Orientation.signs 7 0x7132817072858753825382437032) = box12415_15_gram20_run0 :=
  box12415_15_gram20_run0_eq

private def box12415_15_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_15_gram20_run0 0 0 1 5 (105637197648874) false).map Grid.toRows)
private def box12415_15_gram20_left : Option (Grid 12) := box12415_15_gram20_leftRows.map Grid.ofRows
private theorem box12415_15_gram20_left_eq : splitChild? row12415Orientation.signs box12415_15_gram20_run0 0 0 1 5 (105637197648874) false = box12415_15_gram20_left := by decide +kernel

private def box12415_15_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_15_gram20_run0 0 0 1 5 (105637197648874) true).map Grid.toRows)
private def box12415_15_gram20_right : Option (Grid 12) := box12415_15_gram20_rightRows.map Grid.ofRows
private theorem box12415_15_gram20_right_eq : splitChild? row12415Orientation.signs box12415_15_gram20_run0 0 0 1 5 (105637197648874) true = box12415_15_gram20_right := by decide +kernel

private def box12415_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_15_gram20_left.bind (run row12415Orientation.signs 3 0xa154a5714251))).map Grid.toRows)
private def box12415_15_gram21_run0 : Option (Grid 12) := box12415_15_gram21_run0Rows.map Grid.ofRows
private theorem box12415_15_gram21_run0_eq : (box12415_15_gram20_left.bind (run row12415Orientation.signs 3 0xa154a5714251)) = box12415_15_gram21_run0 := by decide +kernel

private theorem box12415_15_gram21_run : box12415_15_gram20_left.bind (run row12415Orientation.signs 3 0xa154a5714251) = box12415_15_gram21_run0 :=
  box12415_15_gram21_run0_eq

private def box12415_15_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_15_gram21_run0 0 0 3 5 (-79820126734211) false).map Grid.toRows)
private def box12415_15_gram21_left : Option (Grid 12) := box12415_15_gram21_leftRows.map Grid.ofRows
private theorem box12415_15_gram21_left_eq : splitChild? row12415Orientation.signs box12415_15_gram21_run0 0 0 3 5 (-79820126734211) false = box12415_15_gram21_left := by decide +kernel

private def box12415_15_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_15_gram21_run0 0 0 3 5 (-79820126734211) true).map Grid.toRows)
private def box12415_15_gram21_right : Option (Grid 12) := box12415_15_gram21_rightRows.map Grid.ofRows
private theorem box12415_15_gram21_right_eq : splitChild? row12415Orientation.signs box12415_15_gram21_run0 0 0 3 5 (-79820126734211) true = box12415_15_gram21_right := by decide +kernel

private def box12415_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_15_gram21_left.bind (run row12415Orientation.signs 19 0xa273a263a3726372a362634276a1a271a2616351425143212130612032107285825371532153))).map Grid.toRows)
private def box12415_15_gram22_run0 : Option (Grid 12) := box12415_15_gram22_run0Rows.map Grid.ofRows
private theorem box12415_15_gram22_run0_eq : (box12415_15_gram21_left.bind (run row12415Orientation.signs 19 0xa273a263a3726372a362634276a1a271a2616351425143212130612032107285825371532153)) = box12415_15_gram22_run0 := by decide +kernel

private theorem box12415_15_gram22_run : box12415_15_gram21_left.bind (run row12415Orientation.signs 19 0xa273a263a3726372a362634276a1a271a2616351425143212130612032107285825371532153) = box12415_15_gram22_run0 :=
  box12415_15_gram22_run0_eq

def box12415_15_gram22 : Tree 12 := .close 19 0xa273a263a3726372a362634276a1a271a2616351425143212130612032107285825371532153
private theorem box12415_15_gram22_checked : box12415_15_gram22.checkToFrom row12415Orientation.signs (fun _ => false) box12415_15_gram21_left = true :=
  Tree.checkToFrom_close_eq box12415_15_gram22_run (by decide +kernel)

private def box12415_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_15_gram21_right.bind (run row12415Orientation.signs 32 0x605260426032425165412130321064a996b898b642b6b2a686b498a496a4ba846154215486734263b2436372617276326532643276a1a871a8619651b4a986b4ba84a1546372617276a1a871a571a271a86172858475875374538253815371536342435140515031))).map Grid.toRows)
private def box12415_15_gram23_run0 : Option (Grid 12) := box12415_15_gram23_run0Rows.map Grid.ofRows
private theorem box12415_15_gram23_run0_eq : (box12415_15_gram21_right.bind (run row12415Orientation.signs 32 0x605260426032425165412130321064a996b898b642b6b2a686b498a496a4ba846154215486734263b2436372617276326532643276a1a871a8619651b4a986b4ba84a1546372617276a1a871a571a271a86172858475875374538253815371536342435140515031)) = box12415_15_gram23_run0 := by decide +kernel

private def box12415_15_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_15_gram23_run0.bind (run row12415Orientation.signs 20 0x605260426032425165412130321064a996b898b642b6b2a686b498a496a4ba846154215486734263))).map Grid.toRows)
private def box12415_15_gram23_run32 : Option (Grid 12) := box12415_15_gram23_run32Rows.map Grid.ofRows
private theorem box12415_15_gram23_run32_eq : (box12415_15_gram23_run0.bind (run row12415Orientation.signs 20 0x605260426032425165412130321064a996b898b642b6b2a686b498a496a4ba846154215486734263)) = box12415_15_gram23_run32 := by decide +kernel

private theorem box12415_15_gram23_run : box12415_15_gram21_right.bind (run row12415Orientation.signs 52 0x605260426032425165412130321064a996b898b642b6b2a686b498a496a4ba846154215486734263b2436372617276326532643276a1a871a8619651b4a986b4ba84a1546372617276a1a871a571a271a86172858475875374538253815371536342435140515031) = box12415_15_gram23_run32 :=
  run_from_eq row12415Orientation.signs 32 20 0x605260426032425165412130321064a996b898b642b6b2a686b498a496a4ba846154215486734263b2436372617276326532643276a1a871a8619651b4a986b4ba84a1546372617276a1a871a571a271a86172858475875374538253815371536342435140515031 box12415_15_gram23_run0_eq (box12415_15_gram23_run32_eq)

def box12415_15_gram23 : Tree 12 := .close 52 0x605260426032425165412130321064a996b898b642b6b2a686b498a496a4ba846154215486734263b2436372617276326532643276a1a871a8619651b4a986b4ba84a1546372617276a1a871a571a271a86172858475875374538253815371536342435140515031
private theorem box12415_15_gram23_checked : box12415_15_gram23.checkToFrom row12415Orientation.signs (fun _ => false) box12415_15_gram21_right = true :=
  Tree.checkToFrom_close_eq box12415_15_gram23_run (by decide +kernel)

def box12415_15_gram21 : Tree 12 := .split 3 0xa154a5714251 3 5 (-79820126734211) box12415_15_gram22 box12415_15_gram23
private theorem box12415_15_gram21_checked : box12415_15_gram21.checkToFrom row12415Orientation.signs (fun _ => false) box12415_15_gram20_left = true :=
  Tree.checkToFrom_split_eq box12415_15_gram21_run box12415_15_gram21_left_eq box12415_15_gram21_right_eq box12415_15_gram22_checked box12415_15_gram23_checked

private def box12415_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_15_gram20_right.bind (run row12415Orientation.signs 23 0x206464a3a372a36263426042a2614251432163402130612032106154215365426532643263514251605140515031))).map Grid.toRows)
private def box12415_15_gram24_run0 : Option (Grid 12) := box12415_15_gram24_run0Rows.map Grid.ofRows
private theorem box12415_15_gram24_run0_eq : (box12415_15_gram20_right.bind (run row12415Orientation.signs 23 0x206464a3a372a36263426042a2614251432163402130612032106154215365426532643263514251605140515031)) = box12415_15_gram24_run0 := by decide +kernel

private theorem box12415_15_gram24_run : box12415_15_gram20_right.bind (run row12415Orientation.signs 23 0x206464a3a372a36263426042a2614251432163402130612032106154215365426532643263514251605140515031) = box12415_15_gram24_run0 :=
  box12415_15_gram24_run0_eq

def box12415_15_gram24 : Tree 12 := .close 23 0x206464a3a372a36263426042a2614251432163402130612032106154215365426532643263514251605140515031
private theorem box12415_15_gram24_checked : box12415_15_gram24.checkToFrom row12415Orientation.signs (fun _ => false) box12415_15_gram20_right = true :=
  Tree.checkToFrom_close_eq box12415_15_gram24_run (by decide +kernel)

def box12415_15_gram20 : Tree 12 := .split 7 0x7132817072858753825382437032 1 5 (105637197648874) box12415_15_gram21 box12415_15_gram24
private theorem box12415_15_gram20_checked : box12415_15_gram20.checkToFrom row12415Orientation.signs (fun _ => false) box12415_15_gram18_right = true :=
  Tree.checkToFrom_split_eq box12415_15_gram20_run box12415_15_gram20_left_eq box12415_15_gram20_right_eq box12415_15_gram21_checked box12415_15_gram24_checked

def box12415_15_gram18 : Tree 12 := .split 32 0x2130612063424251605165214321502132108643632121306120321042516051a24165212130321063b4b3846152432150212130321065a92153a57142515031 3 5 (-88854068997886) box12415_15_gram19 box12415_15_gram20
private theorem box12415_15_gram18_checked : box12415_15_gram18.checkToFrom row12415Orientation.signs (fun _ => false) box12415_15_gram10_right = true :=
  Tree.checkToFrom_split_eq box12415_15_gram18_run box12415_15_gram18_left_eq box12415_15_gram18_right_eq box12415_15_gram19_checked box12415_15_gram20_checked

def box12415_15_gram10 : Tree 12 := .split 7 0x213032102130321074a242532153 1 5 (95368152781448) box12415_15_gram11 box12415_15_gram18
private theorem box12415_15_gram10_checked : box12415_15_gram10.checkToFrom row12415Orientation.signs (fun _ => false) box12415_15_gram9_left = true :=
  Tree.checkToFrom_split_eq box12415_15_gram10_run box12415_15_gram10_left_eq box12415_15_gram10_right_eq box12415_15_gram11_checked box12415_15_gram18_checked

private def box12415_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_15_gram9_right.bind (run row12415Orientation.signs 3 0x875353878753))).map Grid.toRows)
private def box12415_15_gram25_run0 : Option (Grid 12) := box12415_15_gram25_run0Rows.map Grid.ofRows
private theorem box12415_15_gram25_run0_eq : (box12415_15_gram9_right.bind (run row12415Orientation.signs 3 0x875353878753)) = box12415_15_gram25_run0 := by decide +kernel

private theorem box12415_15_gram25_run : box12415_15_gram9_right.bind (run row12415Orientation.signs 3 0x875353878753) = box12415_15_gram25_run0 :=
  box12415_15_gram25_run0_eq

def box12415_15_gram25 : Tree 12 := .close 3 0x875353878753
private theorem box12415_15_gram25_checked : box12415_15_gram25.checkToFrom row12415Orientation.signs (fun _ => false) box12415_15_gram9_right = true :=
  Tree.checkToFrom_close_eq box12415_15_gram25_run (by decide +kernel)

def box12415_15_gram9 : Tree 12 := .split 0 0x0 3 5 (-70786184470535) box12415_15_gram10 box12415_15_gram25
private theorem box12415_15_gram9_checked : box12415_15_gram9.checkToFrom row12415Orientation.signs (fun _ => false) box12415_15_gram3_right = true :=
  Tree.checkToFrom_split_eq box12415_15_gram9_run box12415_15_gram9_left_eq box12415_15_gram9_right_eq box12415_15_gram10_checked box12415_15_gram25_checked

def box12415_15_gram3 : Tree 12 := .split 11 0xb4a9ba94ba64b4a9ba94b4a9ba94ba64b4a9ba94ba64 1 5 (74830063046596) box12415_15_gram4 box12415_15_gram9
private theorem box12415_15_gram3_checked : box12415_15_gram3.checkToFrom row12415Orientation.signs (fun _ => false) box12415_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box12415_15_gram3_run box12415_15_gram3_left_eq box12415_15_gram3_right_eq box12415_15_gram4_checked box12415_15_gram9_checked

def box12415_15_gram1 : Tree 12 := .split 23 0xb4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba64 3 5 (-111695996987467) box12415_15_gram2 box12415_15_gram3
private theorem box12415_15_gram1_checked : box12415_15_gram1.checkToFrom row12415Orientation.signs (fun _ => false) box12415_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box12415_15_gram1_run box12415_15_gram1_left_eq box12415_15_gram1_right_eq box12415_15_gram2_checked box12415_15_gram3_checked

private theorem box12415_15_gram26_run : box12415_15_gram0_right.bind (run row12415Orientation.signs 0 0x0) = box12415_15_gram0_right :=
  run_from_zero row12415Orientation.signs 0 box12415_15_gram0_right

private def box12415_15_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_15_gram0_right 0 0 3 5 (-67648761334264) false).map Grid.toRows)
private def box12415_15_gram26_left : Option (Grid 12) := box12415_15_gram26_leftRows.map Grid.ofRows
private theorem box12415_15_gram26_left_eq : splitChild? row12415Orientation.signs box12415_15_gram0_right 0 0 3 5 (-67648761334264) false = box12415_15_gram26_left := by decide +kernel

private def box12415_15_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12415Orientation.signs box12415_15_gram0_right 0 0 3 5 (-67648761334264) true).map Grid.toRows)
private def box12415_15_gram26_right : Option (Grid 12) := box12415_15_gram26_rightRows.map Grid.ofRows
private theorem box12415_15_gram26_right_eq : splitChild? row12415Orientation.signs box12415_15_gram0_right 0 0 3 5 (-67648761334264) true = box12415_15_gram26_right := by decide +kernel

private def box12415_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_15_gram26_left.bind (run row12415Orientation.signs 2 0x31202153))).map Grid.toRows)
private def box12415_15_gram27_run0 : Option (Grid 12) := box12415_15_gram27_run0Rows.map Grid.ofRows
private theorem box12415_15_gram27_run0_eq : (box12415_15_gram26_left.bind (run row12415Orientation.signs 2 0x31202153)) = box12415_15_gram27_run0 := by decide +kernel

private theorem box12415_15_gram27_run : box12415_15_gram26_left.bind (run row12415Orientation.signs 2 0x31202153) = box12415_15_gram27_run0 :=
  box12415_15_gram27_run0_eq

def box12415_15_gram27 : Tree 12 := .close 2 0x31202153
private theorem box12415_15_gram27_checked : box12415_15_gram27.checkToFrom row12415Orientation.signs (fun _ => false) box12415_15_gram26_left = true :=
  Tree.checkToFrom_close_eq box12415_15_gram27_run (by decide +kernel)

private def box12415_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12415_15_gram26_right.bind (run row12415Orientation.signs 1 0x8753))).map Grid.toRows)
private def box12415_15_gram28_run0 : Option (Grid 12) := box12415_15_gram28_run0Rows.map Grid.ofRows
private theorem box12415_15_gram28_run0_eq : (box12415_15_gram26_right.bind (run row12415Orientation.signs 1 0x8753)) = box12415_15_gram28_run0 := by decide +kernel

private theorem box12415_15_gram28_run : box12415_15_gram26_right.bind (run row12415Orientation.signs 1 0x8753) = box12415_15_gram28_run0 :=
  box12415_15_gram28_run0_eq

def box12415_15_gram28 : Tree 12 := .close 1 0x8753
private theorem box12415_15_gram28_checked : box12415_15_gram28.checkToFrom row12415Orientation.signs (fun _ => false) box12415_15_gram26_right = true :=
  Tree.checkToFrom_close_eq box12415_15_gram28_run (by decide +kernel)

def box12415_15_gram26 : Tree 12 := .split 0 0x0 3 5 (-67648761334264) box12415_15_gram27 box12415_15_gram28
private theorem box12415_15_gram26_checked : box12415_15_gram26.checkToFrom row12415Orientation.signs (fun _ => false) box12415_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box12415_15_gram26_run box12415_15_gram26_left_eq box12415_15_gram26_right_eq box12415_15_gram27_checked box12415_15_gram28_checked

def box12415_15_gram0 : Tree 12 := .split 2 0x61a46372 1 5 (115906242516301) box12415_15_gram1 box12415_15_gram26
private theorem box12415_15_gram0_checked : box12415_15_gram0.checkToFrom row12415Orientation.signs (fun _ => false) box12415_15_start = true :=
  Tree.checkToFrom_split_eq box12415_15_gram0_run box12415_15_gram0_left_eq box12415_15_gram0_right_eq box12415_15_gram1_checked box12415_15_gram26_checked

def box12415_15 : CoherenceTree 12 := .box box12415_15_gram0

theorem box12415_15_checked : box12415_15.withAngles row12415Pattern row12415Orientation.signs row12415Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12415Pattern) (s := row12415Orientation.signs) (cuts := row12415Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box12415_15_gram0)
    box12415_15_start_eq box12415_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
