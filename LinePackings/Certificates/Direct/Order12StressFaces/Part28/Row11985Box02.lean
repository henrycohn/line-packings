module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11985Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11985Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11985 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11985_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11985Pattern row11985Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box11985_2_start : Option (Grid 12) := box11985_2_startRows.map Grid.ofRows
private theorem box11985_2_start_eq : (some (angleStart row11985Pattern row11985Cuts (204526754952379, 204896190859312))) = box11985_2_start := by decide +kernel

private def box11985_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_2_start.bind (run row11985Orientation.signs 8 0x213092b6b4a6b276a964b37293723270))).map Grid.toRows)
private def box11985_2_gram0_run0 : Option (Grid 12) := box11985_2_gram0_run0Rows.map Grid.ofRows
private theorem box11985_2_gram0_run0_eq : (box11985_2_start.bind (run row11985Orientation.signs 8 0x213092b6b4a6b276a964b37293723270)) = box11985_2_gram0_run0 := by decide +kernel

private theorem box11985_2_gram0_run : box11985_2_start.bind (run row11985Orientation.signs 8 0x213092b6b4a6b276a964b37293723270) = box11985_2_gram0_run0 :=
  box11985_2_gram0_run0_eq

private def box11985_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_2_gram0_run0 0 0 5 11 (-110324860391599) false).map Grid.toRows)
private def box11985_2_gram0_left : Option (Grid 12) := box11985_2_gram0_leftRows.map Grid.ofRows
private theorem box11985_2_gram0_left_eq : splitChild? row11985Orientation.signs box11985_2_gram0_run0 0 0 5 11 (-110324860391599) false = box11985_2_gram0_left := by decide +kernel

private def box11985_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_2_gram0_run0 0 0 5 11 (-110324860391599) true).map Grid.toRows)
private def box11985_2_gram0_right : Option (Grid 12) := box11985_2_gram0_rightRows.map Grid.ofRows
private theorem box11985_2_gram0_right_eq : splitChild? row11985Orientation.signs box11985_2_gram0_run0 0 0 5 11 (-110324860391599) true = box11985_2_gram0_right := by decide +kernel

private def box11985_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_2_gram0_left.bind (run row11985Orientation.signs 1 0x53b8))).map Grid.toRows)
private def box11985_2_gram1_run0 : Option (Grid 12) := box11985_2_gram1_run0Rows.map Grid.ofRows
private theorem box11985_2_gram1_run0_eq : (box11985_2_gram0_left.bind (run row11985Orientation.signs 1 0x53b8)) = box11985_2_gram1_run0 := by decide +kernel

private theorem box11985_2_gram1_run : box11985_2_gram0_left.bind (run row11985Orientation.signs 1 0x53b8) = box11985_2_gram1_run0 :=
  box11985_2_gram1_run0_eq

private def box11985_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_2_gram1_run0 0 0 5 9 (-77747045627367) false).map Grid.toRows)
private def box11985_2_gram1_left : Option (Grid 12) := box11985_2_gram1_leftRows.map Grid.ofRows
private theorem box11985_2_gram1_left_eq : splitChild? row11985Orientation.signs box11985_2_gram1_run0 0 0 5 9 (-77747045627367) false = box11985_2_gram1_left := by decide +kernel

private def box11985_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_2_gram1_run0 0 0 5 9 (-77747045627367) true).map Grid.toRows)
private def box11985_2_gram1_right : Option (Grid 12) := box11985_2_gram1_rightRows.map Grid.ofRows
private theorem box11985_2_gram1_right_eq : splitChild? row11985Orientation.signs box11985_2_gram1_run0 0 0 5 9 (-77747045627367) true = box11985_2_gram1_right := by decide +kernel

private def box11985_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_2_gram1_left.bind (run row11985Orientation.signs 18 0xb194915495b251b2b1729172b452b142514254ba42b9b597219792b6b296429692b5b495))).map Grid.toRows)
private def box11985_2_gram2_run0 : Option (Grid 12) := box11985_2_gram2_run0Rows.map Grid.ofRows
private theorem box11985_2_gram2_run0_eq : (box11985_2_gram1_left.bind (run row11985Orientation.signs 18 0xb194915495b251b2b1729172b452b142514254ba42b9b597219792b6b296429692b5b495)) = box11985_2_gram2_run0 := by decide +kernel

private theorem box11985_2_gram2_run : box11985_2_gram1_left.bind (run row11985Orientation.signs 18 0xb194915495b251b2b1729172b452b142514254ba42b9b597219792b6b296429692b5b495) = box11985_2_gram2_run0 :=
  box11985_2_gram2_run0_eq

def box11985_2_gram2 : Tree 12 := .close 18 0xb194915495b251b2b1729172b452b142514254ba42b9b597219792b6b296429692b5b495
private theorem box11985_2_gram2_checked : box11985_2_gram2.checkToFrom row11985Orientation.signs (fun _ => false) box11985_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box11985_2_gram2_run (by decide +kernel)

private theorem box11985_2_gram3_run : box11985_2_gram1_right.bind (run row11985Orientation.signs 0 0x0) = box11985_2_gram1_right :=
  run_from_zero row11985Orientation.signs 0 box11985_2_gram1_right

private def box11985_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_2_gram1_right 0 0 5 11 (-156243662031965) false).map Grid.toRows)
private def box11985_2_gram3_left : Option (Grid 12) := box11985_2_gram3_leftRows.map Grid.ofRows
private theorem box11985_2_gram3_left_eq : splitChild? row11985Orientation.signs box11985_2_gram1_right 0 0 5 11 (-156243662031965) false = box11985_2_gram3_left := by decide +kernel

private def box11985_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_2_gram1_right 0 0 5 11 (-156243662031965) true).map Grid.toRows)
private def box11985_2_gram3_right : Option (Grid 12) := box11985_2_gram3_rightRows.map Grid.ofRows
private theorem box11985_2_gram3_right_eq : splitChild? row11985Orientation.signs box11985_2_gram1_right 0 0 5 11 (-156243662031965) true = box11985_2_gram3_right := by decide +kernel

private def box11985_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_2_gram3_left.bind (run row11985Orientation.signs 3 0x92b6b29692b5))).map Grid.toRows)
private def box11985_2_gram4_run0 : Option (Grid 12) := box11985_2_gram4_run0Rows.map Grid.ofRows
private theorem box11985_2_gram4_run0_eq : (box11985_2_gram3_left.bind (run row11985Orientation.signs 3 0x92b6b29692b5)) = box11985_2_gram4_run0 := by decide +kernel

private theorem box11985_2_gram4_run : box11985_2_gram3_left.bind (run row11985Orientation.signs 3 0x92b6b29692b5) = box11985_2_gram4_run0 :=
  box11985_2_gram4_run0_eq

def box11985_2_gram4 : Tree 12 := .close 3 0x92b6b29692b5
private theorem box11985_2_gram4_checked : box11985_2_gram4.checkToFrom row11985Orientation.signs (fun _ => false) box11985_2_gram3_left = true :=
  Tree.checkToFrom_close_eq box11985_2_gram4_run (by decide +kernel)

private def box11985_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_2_gram3_right.bind (run row11985Orientation.signs 3 0x875353b7a7b5))).map Grid.toRows)
private def box11985_2_gram5_run0 : Option (Grid 12) := box11985_2_gram5_run0Rows.map Grid.ofRows
private theorem box11985_2_gram5_run0_eq : (box11985_2_gram3_right.bind (run row11985Orientation.signs 3 0x875353b7a7b5)) = box11985_2_gram5_run0 := by decide +kernel

private theorem box11985_2_gram5_run : box11985_2_gram3_right.bind (run row11985Orientation.signs 3 0x875353b7a7b5) = box11985_2_gram5_run0 :=
  box11985_2_gram5_run0_eq

private def box11985_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_2_gram5_run0 0 0 5 9 (-46750287775627) false).map Grid.toRows)
private def box11985_2_gram5_left : Option (Grid 12) := box11985_2_gram5_leftRows.map Grid.ofRows
private theorem box11985_2_gram5_left_eq : splitChild? row11985Orientation.signs box11985_2_gram5_run0 0 0 5 9 (-46750287775627) false = box11985_2_gram5_left := by decide +kernel

private def box11985_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_2_gram5_run0 0 0 5 9 (-46750287775627) true).map Grid.toRows)
private def box11985_2_gram5_right : Option (Grid 12) := box11985_2_gram5_rightRows.map Grid.ofRows
private theorem box11985_2_gram5_right_eq : splitChild? row11985Orientation.signs box11985_2_gram5_run0 0 0 5 9 (-46750287775627) true = box11985_2_gram5_right := by decide +kernel

private def box11985_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_2_gram5_left.bind (run row11985Orientation.signs 23 0x51b7b1947194519451b2b1729172b4525142427142b9b19792b6b29642967495917274ba54ba92b6b29692b5b495))).map Grid.toRows)
private def box11985_2_gram6_run0 : Option (Grid 12) := box11985_2_gram6_run0Rows.map Grid.ofRows
private theorem box11985_2_gram6_run0_eq : (box11985_2_gram5_left.bind (run row11985Orientation.signs 23 0x51b7b1947194519451b2b1729172b4525142427142b9b19792b6b29642967495917274ba54ba92b6b29692b5b495)) = box11985_2_gram6_run0 := by decide +kernel

private theorem box11985_2_gram6_run : box11985_2_gram5_left.bind (run row11985Orientation.signs 23 0x51b7b1947194519451b2b1729172b4525142427142b9b19792b6b29642967495917274ba54ba92b6b29692b5b495) = box11985_2_gram6_run0 :=
  box11985_2_gram6_run0_eq

def box11985_2_gram6 : Tree 12 := .close 23 0x51b7b1947194519451b2b1729172b4525142427142b9b19792b6b29642967495917274ba54ba92b6b29692b5b495
private theorem box11985_2_gram6_checked : box11985_2_gram6.checkToFrom row11985Orientation.signs (fun _ => false) box11985_2_gram5_left = true :=
  Tree.checkToFrom_close_eq box11985_2_gram6_run (by decide +kernel)

private def box11985_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_2_gram5_right.bind (run row11985Orientation.signs 4 0x92b6b29592b6b295))).map Grid.toRows)
private def box11985_2_gram7_run0 : Option (Grid 12) := box11985_2_gram7_run0Rows.map Grid.ofRows
private theorem box11985_2_gram7_run0_eq : (box11985_2_gram5_right.bind (run row11985Orientation.signs 4 0x92b6b29592b6b295)) = box11985_2_gram7_run0 := by decide +kernel

private theorem box11985_2_gram7_run : box11985_2_gram5_right.bind (run row11985Orientation.signs 4 0x92b6b29592b6b295) = box11985_2_gram7_run0 :=
  box11985_2_gram7_run0_eq

private def box11985_2_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_2_gram7_run0 0 0 5 11 (-133284261211782) false).map Grid.toRows)
private def box11985_2_gram7_left : Option (Grid 12) := box11985_2_gram7_leftRows.map Grid.ofRows
private theorem box11985_2_gram7_left_eq : splitChild? row11985Orientation.signs box11985_2_gram7_run0 0 0 5 11 (-133284261211782) false = box11985_2_gram7_left := by decide +kernel

private def box11985_2_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_2_gram7_run0 0 0 5 11 (-133284261211782) true).map Grid.toRows)
private def box11985_2_gram7_right : Option (Grid 12) := box11985_2_gram7_rightRows.map Grid.ofRows
private theorem box11985_2_gram7_right_eq : splitChild? row11985Orientation.signs box11985_2_gram7_run0 0 0 5 11 (-133284261211782) true = box11985_2_gram7_right := by decide +kernel

private def box11985_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_2_gram7_left.bind (run row11985Orientation.signs 20 0x51a4a194519451839172213054ba53b8329853b781a792b6b296a7b587b592b582b5b495a1949172))).map Grid.toRows)
private def box11985_2_gram8_run0 : Option (Grid 12) := box11985_2_gram8_run0Rows.map Grid.ofRows
private theorem box11985_2_gram8_run0_eq : (box11985_2_gram7_left.bind (run row11985Orientation.signs 20 0x51a4a194519451839172213054ba53b8329853b781a792b6b296a7b587b592b582b5b495a1949172)) = box11985_2_gram8_run0 := by decide +kernel

private theorem box11985_2_gram8_run : box11985_2_gram7_left.bind (run row11985Orientation.signs 20 0x51a4a194519451839172213054ba53b8329853b781a792b6b296a7b587b592b582b5b495a1949172) = box11985_2_gram8_run0 :=
  box11985_2_gram8_run0_eq

def box11985_2_gram8 : Tree 12 := .close 20 0x51a4a194519451839172213054ba53b8329853b781a792b6b296a7b587b592b582b5b495a1949172
private theorem box11985_2_gram8_checked : box11985_2_gram8.checkToFrom row11985Orientation.signs (fun _ => false) box11985_2_gram7_left = true :=
  Tree.checkToFrom_close_eq box11985_2_gram8_run (by decide +kernel)

private def box11985_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_2_gram7_right.bind (run row11985Orientation.signs 10 0x91a7a19791a4a194a1729172a9b5a975a7b5a2b5))).map Grid.toRows)
private def box11985_2_gram9_run0 : Option (Grid 12) := box11985_2_gram9_run0Rows.map Grid.ofRows
private theorem box11985_2_gram9_run0_eq : (box11985_2_gram7_right.bind (run row11985Orientation.signs 10 0x91a7a19791a4a194a1729172a9b5a975a7b5a2b5)) = box11985_2_gram9_run0 := by decide +kernel

private theorem box11985_2_gram9_run : box11985_2_gram7_right.bind (run row11985Orientation.signs 10 0x91a7a19791a4a194a1729172a9b5a975a7b5a2b5) = box11985_2_gram9_run0 :=
  box11985_2_gram9_run0_eq

def box11985_2_gram9 : Tree 12 := .close 10 0x91a7a19791a4a194a1729172a9b5a975a7b5a2b5
private theorem box11985_2_gram9_checked : box11985_2_gram9.checkToFrom row11985Orientation.signs (fun _ => false) box11985_2_gram7_right = true :=
  Tree.checkToFrom_close_eq box11985_2_gram9_run (by decide +kernel)

def box11985_2_gram7 : Tree 12 := .split 4 0x92b6b29592b6b295 5 11 (-133284261211782) box11985_2_gram8 box11985_2_gram9
private theorem box11985_2_gram7_checked : box11985_2_gram7.checkToFrom row11985Orientation.signs (fun _ => false) box11985_2_gram5_right = true :=
  Tree.checkToFrom_split_eq box11985_2_gram7_run box11985_2_gram7_left_eq box11985_2_gram7_right_eq box11985_2_gram8_checked box11985_2_gram9_checked

def box11985_2_gram5 : Tree 12 := .split 3 0x875353b7a7b5 5 9 (-46750287775627) box11985_2_gram6 box11985_2_gram7
private theorem box11985_2_gram5_checked : box11985_2_gram5.checkToFrom row11985Orientation.signs (fun _ => false) box11985_2_gram3_right = true :=
  Tree.checkToFrom_split_eq box11985_2_gram5_run box11985_2_gram5_left_eq box11985_2_gram5_right_eq box11985_2_gram6_checked box11985_2_gram7_checked

def box11985_2_gram3 : Tree 12 := .split 0 0x0 5 11 (-156243662031965) box11985_2_gram4 box11985_2_gram5
private theorem box11985_2_gram3_checked : box11985_2_gram3.checkToFrom row11985Orientation.signs (fun _ => false) box11985_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box11985_2_gram3_run box11985_2_gram3_left_eq box11985_2_gram3_right_eq box11985_2_gram4_checked box11985_2_gram5_checked

def box11985_2_gram1 : Tree 12 := .split 1 0x53b8 5 9 (-77747045627367) box11985_2_gram2 box11985_2_gram3
private theorem box11985_2_gram1_checked : box11985_2_gram1.checkToFrom row11985Orientation.signs (fun _ => false) box11985_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box11985_2_gram1_run box11985_2_gram1_left_eq box11985_2_gram1_right_eq box11985_2_gram2_checked box11985_2_gram3_checked

private theorem box11985_2_gram10_run : box11985_2_gram0_right.bind (run row11985Orientation.signs 0 0x0) = box11985_2_gram0_right :=
  run_from_zero row11985Orientation.signs 0 box11985_2_gram0_right

private def box11985_2_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_2_gram0_right 0 0 5 9 (-103629267156897) false).map Grid.toRows)
private def box11985_2_gram10_left : Option (Grid 12) := box11985_2_gram10_leftRows.map Grid.ofRows
private theorem box11985_2_gram10_left_eq : splitChild? row11985Orientation.signs box11985_2_gram0_right 0 0 5 9 (-103629267156897) false = box11985_2_gram10_left := by decide +kernel

private def box11985_2_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_2_gram0_right 0 0 5 9 (-103629267156897) true).map Grid.toRows)
private def box11985_2_gram10_right : Option (Grid 12) := box11985_2_gram10_rightRows.map Grid.ofRows
private theorem box11985_2_gram10_right_eq : splitChild? row11985Orientation.signs box11985_2_gram0_right 0 0 5 9 (-103629267156897) true = box11985_2_gram10_right := by decide +kernel

private def box11985_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_2_gram10_left.bind (run row11985Orientation.signs 1 0xb495))).map Grid.toRows)
private def box11985_2_gram11_run0 : Option (Grid 12) := box11985_2_gram11_run0Rows.map Grid.ofRows
private theorem box11985_2_gram11_run0_eq : (box11985_2_gram10_left.bind (run row11985Orientation.signs 1 0xb495)) = box11985_2_gram11_run0 := by decide +kernel

private theorem box11985_2_gram11_run : box11985_2_gram10_left.bind (run row11985Orientation.signs 1 0xb495) = box11985_2_gram11_run0 :=
  box11985_2_gram11_run0_eq

private def box11985_2_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_2_gram11_run0 0 0 5 11 (-63039195157743) false).map Grid.toRows)
private def box11985_2_gram11_left : Option (Grid 12) := box11985_2_gram11_leftRows.map Grid.ofRows
private theorem box11985_2_gram11_left_eq : splitChild? row11985Orientation.signs box11985_2_gram11_run0 0 0 5 11 (-63039195157743) false = box11985_2_gram11_left := by decide +kernel

private def box11985_2_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_2_gram11_run0 0 0 5 11 (-63039195157743) true).map Grid.toRows)
private def box11985_2_gram11_right : Option (Grid 12) := box11985_2_gram11_rightRows.map Grid.ofRows
private theorem box11985_2_gram11_right_eq : splitChild? row11985Orientation.signs box11985_2_gram11_run0 0 0 5 11 (-63039195157743) true = box11985_2_gram11_right := by decide +kernel

private def box11985_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_2_gram11_left.bind (run row11985Orientation.signs 13 0x9174917297417495719495b2917274ba92b6b296a7b592b5b495))).map Grid.toRows)
private def box11985_2_gram12_run0 : Option (Grid 12) := box11985_2_gram12_run0Rows.map Grid.ofRows
private theorem box11985_2_gram12_run0_eq : (box11985_2_gram11_left.bind (run row11985Orientation.signs 13 0x9174917297417495719495b2917274ba92b6b296a7b592b5b495)) = box11985_2_gram12_run0 := by decide +kernel

private theorem box11985_2_gram12_run : box11985_2_gram11_left.bind (run row11985Orientation.signs 13 0x9174917297417495719495b2917274ba92b6b296a7b592b5b495) = box11985_2_gram12_run0 :=
  box11985_2_gram12_run0_eq

def box11985_2_gram12 : Tree 12 := .close 13 0x9174917297417495719495b2917274ba92b6b296a7b592b5b495
private theorem box11985_2_gram12_checked : box11985_2_gram12.checkToFrom row11985Orientation.signs (fun _ => false) box11985_2_gram11_left = true :=
  Tree.checkToFrom_close_eq box11985_2_gram12_run (by decide +kernel)

private def box11985_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_2_gram11_right.bind (run row11985Orientation.signs 5 0x31202197917474baa7b5))).map Grid.toRows)
private def box11985_2_gram13_run0 : Option (Grid 12) := box11985_2_gram13_run0Rows.map Grid.ofRows
private theorem box11985_2_gram13_run0_eq : (box11985_2_gram11_right.bind (run row11985Orientation.signs 5 0x31202197917474baa7b5)) = box11985_2_gram13_run0 := by decide +kernel

private theorem box11985_2_gram13_run : box11985_2_gram11_right.bind (run row11985Orientation.signs 5 0x31202197917474baa7b5) = box11985_2_gram13_run0 :=
  box11985_2_gram13_run0_eq

def box11985_2_gram13 : Tree 12 := .close 5 0x31202197917474baa7b5
private theorem box11985_2_gram13_checked : box11985_2_gram13.checkToFrom row11985Orientation.signs (fun _ => false) box11985_2_gram11_right = true :=
  Tree.checkToFrom_close_eq box11985_2_gram13_run (by decide +kernel)

def box11985_2_gram11 : Tree 12 := .split 1 0xb495 5 11 (-63039195157743) box11985_2_gram12 box11985_2_gram13
private theorem box11985_2_gram11_checked : box11985_2_gram11.checkToFrom row11985Orientation.signs (fun _ => false) box11985_2_gram10_left = true :=
  Tree.checkToFrom_split_eq box11985_2_gram11_run box11985_2_gram11_left_eq box11985_2_gram11_right_eq box11985_2_gram12_checked box11985_2_gram13_checked

private theorem box11985_2_gram14_run : box11985_2_gram10_right.bind (run row11985Orientation.signs 0 0x0) = box11985_2_gram10_right :=
  run_from_zero row11985Orientation.signs 0 box11985_2_gram10_right

private def box11985_2_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_2_gram10_right 0 0 5 11 (-63039195157743) false).map Grid.toRows)
private def box11985_2_gram14_left : Option (Grid 12) := box11985_2_gram14_leftRows.map Grid.ofRows
private theorem box11985_2_gram14_left_eq : splitChild? row11985Orientation.signs box11985_2_gram10_right 0 0 5 11 (-63039195157743) false = box11985_2_gram14_left := by decide +kernel

private def box11985_2_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_2_gram10_right 0 0 5 11 (-63039195157743) true).map Grid.toRows)
private def box11985_2_gram14_right : Option (Grid 12) := box11985_2_gram14_rightRows.map Grid.ofRows
private theorem box11985_2_gram14_right_eq : splitChild? row11985Orientation.signs box11985_2_gram10_right 0 0 5 11 (-63039195157743) true = box11985_2_gram14_right := by decide +kernel

private def box11985_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_2_gram14_left.bind (run row11985Orientation.signs 1 0xa7b5))).map Grid.toRows)
private def box11985_2_gram15_run0 : Option (Grid 12) := box11985_2_gram15_run0Rows.map Grid.ofRows
private theorem box11985_2_gram15_run0_eq : (box11985_2_gram14_left.bind (run row11985Orientation.signs 1 0xa7b5)) = box11985_2_gram15_run0 := by decide +kernel

private theorem box11985_2_gram15_run : box11985_2_gram14_left.bind (run row11985Orientation.signs 1 0xa7b5) = box11985_2_gram15_run0 :=
  box11985_2_gram15_run0_eq

private def box11985_2_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_2_gram15_run0 0 0 5 9 (-59691398540392) false).map Grid.toRows)
private def box11985_2_gram15_left : Option (Grid 12) := box11985_2_gram15_leftRows.map Grid.ofRows
private theorem box11985_2_gram15_left_eq : splitChild? row11985Orientation.signs box11985_2_gram15_run0 0 0 5 9 (-59691398540392) false = box11985_2_gram15_left := by decide +kernel

private def box11985_2_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_2_gram15_run0 0 0 5 9 (-59691398540392) true).map Grid.toRows)
private def box11985_2_gram15_right : Option (Grid 12) := box11985_2_gram15_rightRows.map Grid.ofRows
private theorem box11985_2_gram15_right_eq : splitChild? row11985Orientation.signs box11985_2_gram15_run0 0 0 5 9 (-59691398540392) true = box11985_2_gram15_right := by decide +kernel

private theorem box11985_2_gram16_run : box11985_2_gram15_left.bind (run row11985Orientation.signs 0 0x0) = box11985_2_gram15_left :=
  run_from_zero row11985Orientation.signs 0 box11985_2_gram15_left

private def box11985_2_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_2_gram15_left 0 0 5 11 (-86682027774671) false).map Grid.toRows)
private def box11985_2_gram16_left : Option (Grid 12) := box11985_2_gram16_leftRows.map Grid.ofRows
private theorem box11985_2_gram16_left_eq : splitChild? row11985Orientation.signs box11985_2_gram15_left 0 0 5 11 (-86682027774671) false = box11985_2_gram16_left := by decide +kernel

private def box11985_2_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_2_gram15_left 0 0 5 11 (-86682027774671) true).map Grid.toRows)
private def box11985_2_gram16_right : Option (Grid 12) := box11985_2_gram16_rightRows.map Grid.ofRows
private theorem box11985_2_gram16_right_eq : splitChild? row11985Orientation.signs box11985_2_gram15_left 0 0 5 11 (-86682027774671) true = box11985_2_gram16_right := by decide +kernel

private def box11985_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_2_gram16_left.bind (run row11985Orientation.signs 14 0xb19792b6b296b194917254ba53b853b792b6b296a7b5a2b592b5b495))).map Grid.toRows)
private def box11985_2_gram17_run0 : Option (Grid 12) := box11985_2_gram17_run0Rows.map Grid.ofRows
private theorem box11985_2_gram17_run0_eq : (box11985_2_gram16_left.bind (run row11985Orientation.signs 14 0xb19792b6b296b194917254ba53b853b792b6b296a7b5a2b592b5b495)) = box11985_2_gram17_run0 := by decide +kernel

private theorem box11985_2_gram17_run : box11985_2_gram16_left.bind (run row11985Orientation.signs 14 0xb19792b6b296b194917254ba53b853b792b6b296a7b5a2b592b5b495) = box11985_2_gram17_run0 :=
  box11985_2_gram17_run0_eq

private def box11985_2_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_2_gram17_run0 0 0 5 9 (-81660332848645) false).map Grid.toRows)
private def box11985_2_gram17_left : Option (Grid 12) := box11985_2_gram17_leftRows.map Grid.ofRows
private theorem box11985_2_gram17_left_eq : splitChild? row11985Orientation.signs box11985_2_gram17_run0 0 0 5 9 (-81660332848645) false = box11985_2_gram17_left := by decide +kernel

private def box11985_2_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_2_gram17_run0 0 0 5 9 (-81660332848645) true).map Grid.toRows)
private def box11985_2_gram17_right : Option (Grid 12) := box11985_2_gram17_rightRows.map Grid.ofRows
private theorem box11985_2_gram17_right_eq : splitChild? row11985Orientation.signs box11985_2_gram17_run0 0 0 5 9 (-81660332848645) true = box11985_2_gram17_right := by decide +kernel

private def box11985_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_2_gram17_left.bind (run row11985Orientation.signs 21 0xb175b194719451949174518381b2b17291725142427174ba54ba42b992b642b6b29692b5b49574958295))).map Grid.toRows)
private def box11985_2_gram18_run0 : Option (Grid 12) := box11985_2_gram18_run0Rows.map Grid.ofRows
private theorem box11985_2_gram18_run0_eq : (box11985_2_gram17_left.bind (run row11985Orientation.signs 21 0xb175b194719451949174518381b2b17291725142427174ba54ba42b992b642b6b29692b5b49574958295)) = box11985_2_gram18_run0 := by decide +kernel

private theorem box11985_2_gram18_run : box11985_2_gram17_left.bind (run row11985Orientation.signs 21 0xb175b194719451949174518381b2b17291725142427174ba54ba42b992b642b6b29692b5b49574958295) = box11985_2_gram18_run0 :=
  box11985_2_gram18_run0_eq

def box11985_2_gram18 : Tree 12 := .close 21 0xb175b194719451949174518381b2b17291725142427174ba54ba42b992b642b6b29692b5b49574958295
private theorem box11985_2_gram18_checked : box11985_2_gram18.checkToFrom row11985Orientation.signs (fun _ => false) box11985_2_gram17_left = true :=
  Tree.checkToFrom_close_eq box11985_2_gram18_run (by decide +kernel)

private def box11985_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_2_gram17_right.bind (run row11985Orientation.signs 28 0xa1b7b1a7b194a1949174b172917292b672a5b285a271b1978295a285a875a1947194917292b687b5b28587ba74bab895b49574958295a975))).map Grid.toRows)
private def box11985_2_gram19_run0 : Option (Grid 12) := box11985_2_gram19_run0Rows.map Grid.ofRows
private theorem box11985_2_gram19_run0_eq : (box11985_2_gram17_right.bind (run row11985Orientation.signs 28 0xa1b7b1a7b194a1949174b172917292b672a5b285a271b1978295a285a875a1947194917292b687b5b28587ba74bab895b49574958295a975)) = box11985_2_gram19_run0 := by decide +kernel

private theorem box11985_2_gram19_run : box11985_2_gram17_right.bind (run row11985Orientation.signs 28 0xa1b7b1a7b194a1949174b172917292b672a5b285a271b1978295a285a875a1947194917292b687b5b28587ba74bab895b49574958295a975) = box11985_2_gram19_run0 :=
  box11985_2_gram19_run0_eq

def box11985_2_gram19 : Tree 12 := .close 28 0xa1b7b1a7b194a1949174b172917292b672a5b285a271b1978295a285a875a1947194917292b687b5b28587ba74bab895b49574958295a975
private theorem box11985_2_gram19_checked : box11985_2_gram19.checkToFrom row11985Orientation.signs (fun _ => false) box11985_2_gram17_right = true :=
  Tree.checkToFrom_close_eq box11985_2_gram19_run (by decide +kernel)

def box11985_2_gram17 : Tree 12 := .split 14 0xb19792b6b296b194917254ba53b853b792b6b296a7b5a2b592b5b495 5 9 (-81660332848645) box11985_2_gram18 box11985_2_gram19
private theorem box11985_2_gram17_checked : box11985_2_gram17.checkToFrom row11985Orientation.signs (fun _ => false) box11985_2_gram16_left = true :=
  Tree.checkToFrom_split_eq box11985_2_gram17_run box11985_2_gram17_left_eq box11985_2_gram17_right_eq box11985_2_gram18_checked box11985_2_gram19_checked

private def box11985_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_2_gram16_right.bind (run row11985Orientation.signs 1 0xa7b5))).map Grid.toRows)
private def box11985_2_gram20_run0 : Option (Grid 12) := box11985_2_gram20_run0Rows.map Grid.ofRows
private theorem box11985_2_gram20_run0_eq : (box11985_2_gram16_right.bind (run row11985Orientation.signs 1 0xa7b5)) = box11985_2_gram20_run0 := by decide +kernel

private theorem box11985_2_gram20_run : box11985_2_gram16_right.bind (run row11985Orientation.signs 1 0xa7b5) = box11985_2_gram20_run0 :=
  box11985_2_gram20_run0_eq

private def box11985_2_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_2_gram20_run0 0 0 5 9 (-81660332848645) false).map Grid.toRows)
private def box11985_2_gram20_left : Option (Grid 12) := box11985_2_gram20_leftRows.map Grid.ofRows
private theorem box11985_2_gram20_left_eq : splitChild? row11985Orientation.signs box11985_2_gram20_run0 0 0 5 9 (-81660332848645) false = box11985_2_gram20_left := by decide +kernel

private def box11985_2_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_2_gram20_run0 0 0 5 9 (-81660332848645) true).map Grid.toRows)
private def box11985_2_gram20_right : Option (Grid 12) := box11985_2_gram20_rightRows.map Grid.ofRows
private theorem box11985_2_gram20_right_eq : splitChild? row11985Orientation.signs box11985_2_gram20_run0 0 0 5 9 (-81660332848645) true = box11985_2_gram20_right := by decide +kernel

private def box11985_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_2_gram20_left.bind (run row11985Orientation.signs 10 0x92b6b285829592b6b28574ba97b5b49574958295))).map Grid.toRows)
private def box11985_2_gram21_run0 : Option (Grid 12) := box11985_2_gram21_run0Rows.map Grid.ofRows
private theorem box11985_2_gram21_run0_eq : (box11985_2_gram20_left.bind (run row11985Orientation.signs 10 0x92b6b285829592b6b28574ba97b5b49574958295)) = box11985_2_gram21_run0 := by decide +kernel

private theorem box11985_2_gram21_run : box11985_2_gram20_left.bind (run row11985Orientation.signs 10 0x92b6b285829592b6b28574ba97b5b49574958295) = box11985_2_gram21_run0 :=
  box11985_2_gram21_run0_eq

private def box11985_2_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_2_gram21_run0 0 0 5 11 (-74860611466207) false).map Grid.toRows)
private def box11985_2_gram21_left : Option (Grid 12) := box11985_2_gram21_leftRows.map Grid.ofRows
private theorem box11985_2_gram21_left_eq : splitChild? row11985Orientation.signs box11985_2_gram21_run0 0 0 5 11 (-74860611466207) false = box11985_2_gram21_left := by decide +kernel

private def box11985_2_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_2_gram21_run0 0 0 5 11 (-74860611466207) true).map Grid.toRows)
private def box11985_2_gram21_right : Option (Grid 12) := box11985_2_gram21_rightRows.map Grid.ofRows
private theorem box11985_2_gram21_right_eq : splitChild? row11985Orientation.signs box11985_2_gram21_run0 0 0 5 11 (-74860611466207) true = box11985_2_gram21_right := by decide +kernel

private def box11985_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_2_gram21_left.bind (run row11985Orientation.signs 7 0x974174baa7b597b5b49571949172))).map Grid.toRows)
private def box11985_2_gram22_run0 : Option (Grid 12) := box11985_2_gram22_run0Rows.map Grid.ofRows
private theorem box11985_2_gram22_run0_eq : (box11985_2_gram21_left.bind (run row11985Orientation.signs 7 0x974174baa7b597b5b49571949172)) = box11985_2_gram22_run0 := by decide +kernel

private theorem box11985_2_gram22_run : box11985_2_gram21_left.bind (run row11985Orientation.signs 7 0x974174baa7b597b5b49571949172) = box11985_2_gram22_run0 :=
  box11985_2_gram22_run0_eq

def box11985_2_gram22 : Tree 12 := .close 7 0x974174baa7b597b5b49571949172
private theorem box11985_2_gram22_checked : box11985_2_gram22.checkToFrom row11985Orientation.signs (fun _ => false) box11985_2_gram21_left = true :=
  Tree.checkToFrom_close_eq box11985_2_gram22_run (by decide +kernel)

private def box11985_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_2_gram21_right.bind (run row11985Orientation.signs 7 0x91749172974174baa7b597b59172))).map Grid.toRows)
private def box11985_2_gram23_run0 : Option (Grid 12) := box11985_2_gram23_run0Rows.map Grid.ofRows
private theorem box11985_2_gram23_run0_eq : (box11985_2_gram21_right.bind (run row11985Orientation.signs 7 0x91749172974174baa7b597b59172)) = box11985_2_gram23_run0 := by decide +kernel

private theorem box11985_2_gram23_run : box11985_2_gram21_right.bind (run row11985Orientation.signs 7 0x91749172974174baa7b597b59172) = box11985_2_gram23_run0 :=
  box11985_2_gram23_run0_eq

def box11985_2_gram23 : Tree 12 := .close 7 0x91749172974174baa7b597b59172
private theorem box11985_2_gram23_checked : box11985_2_gram23.checkToFrom row11985Orientation.signs (fun _ => false) box11985_2_gram21_right = true :=
  Tree.checkToFrom_close_eq box11985_2_gram23_run (by decide +kernel)

def box11985_2_gram21 : Tree 12 := .split 10 0x92b6b285829592b6b28574ba97b5b49574958295 5 11 (-74860611466207) box11985_2_gram22 box11985_2_gram23
private theorem box11985_2_gram21_checked : box11985_2_gram21.checkToFrom row11985Orientation.signs (fun _ => false) box11985_2_gram20_left = true :=
  Tree.checkToFrom_split_eq box11985_2_gram21_run box11985_2_gram21_left_eq box11985_2_gram21_right_eq box11985_2_gram22_checked box11985_2_gram23_checked

private def box11985_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_2_gram20_right.bind (run row11985Orientation.signs 6 0xa194917291a4a9b597b5a975))).map Grid.toRows)
private def box11985_2_gram24_run0 : Option (Grid 12) := box11985_2_gram24_run0Rows.map Grid.ofRows
private theorem box11985_2_gram24_run0_eq : (box11985_2_gram20_right.bind (run row11985Orientation.signs 6 0xa194917291a4a9b597b5a975)) = box11985_2_gram24_run0 := by decide +kernel

private theorem box11985_2_gram24_run : box11985_2_gram20_right.bind (run row11985Orientation.signs 6 0xa194917291a4a9b597b5a975) = box11985_2_gram24_run0 :=
  box11985_2_gram24_run0_eq

private def box11985_2_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_2_gram24_run0 0 0 5 11 (-74860611466207) false).map Grid.toRows)
private def box11985_2_gram24_left : Option (Grid 12) := box11985_2_gram24_leftRows.map Grid.ofRows
private theorem box11985_2_gram24_left_eq : splitChild? row11985Orientation.signs box11985_2_gram24_run0 0 0 5 11 (-74860611466207) false = box11985_2_gram24_left := by decide +kernel

private def box11985_2_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_2_gram24_run0 0 0 5 11 (-74860611466207) true).map Grid.toRows)
private def box11985_2_gram24_right : Option (Grid 12) := box11985_2_gram24_rightRows.map Grid.ofRows
private theorem box11985_2_gram24_right_eq : splitChild? row11985Orientation.signs box11985_2_gram24_run0 0 0 5 11 (-74860611466207) true = box11985_2_gram24_right := by decide +kernel

private def box11985_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_2_gram24_left.bind (run row11985Orientation.signs 8 0x974174bab4a991a7a9b5a7b597b5b495))).map Grid.toRows)
private def box11985_2_gram25_run0 : Option (Grid 12) := box11985_2_gram25_run0Rows.map Grid.ofRows
private theorem box11985_2_gram25_run0_eq : (box11985_2_gram24_left.bind (run row11985Orientation.signs 8 0x974174bab4a991a7a9b5a7b597b5b495)) = box11985_2_gram25_run0 := by decide +kernel

private theorem box11985_2_gram25_run : box11985_2_gram24_left.bind (run row11985Orientation.signs 8 0x974174bab4a991a7a9b5a7b597b5b495) = box11985_2_gram25_run0 :=
  box11985_2_gram25_run0_eq

def box11985_2_gram25 : Tree 12 := .close 8 0x974174bab4a991a7a9b5a7b597b5b495
private theorem box11985_2_gram25_checked : box11985_2_gram25.checkToFrom row11985Orientation.signs (fun _ => false) box11985_2_gram24_left = true :=
  Tree.checkToFrom_close_eq box11985_2_gram25_run (by decide +kernel)

private def box11985_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_2_gram24_right.bind (run row11985Orientation.signs 9 0x974191a791a4a19474bab4a9a9b5a7b597b5))).map Grid.toRows)
private def box11985_2_gram26_run0 : Option (Grid 12) := box11985_2_gram26_run0Rows.map Grid.ofRows
private theorem box11985_2_gram26_run0_eq : (box11985_2_gram24_right.bind (run row11985Orientation.signs 9 0x974191a791a4a19474bab4a9a9b5a7b597b5)) = box11985_2_gram26_run0 := by decide +kernel

private theorem box11985_2_gram26_run : box11985_2_gram24_right.bind (run row11985Orientation.signs 9 0x974191a791a4a19474bab4a9a9b5a7b597b5) = box11985_2_gram26_run0 :=
  box11985_2_gram26_run0_eq

def box11985_2_gram26 : Tree 12 := .close 9 0x974191a791a4a19474bab4a9a9b5a7b597b5
private theorem box11985_2_gram26_checked : box11985_2_gram26.checkToFrom row11985Orientation.signs (fun _ => false) box11985_2_gram24_right = true :=
  Tree.checkToFrom_close_eq box11985_2_gram26_run (by decide +kernel)

def box11985_2_gram24 : Tree 12 := .split 6 0xa194917291a4a9b597b5a975 5 11 (-74860611466207) box11985_2_gram25 box11985_2_gram26
private theorem box11985_2_gram24_checked : box11985_2_gram24.checkToFrom row11985Orientation.signs (fun _ => false) box11985_2_gram20_right = true :=
  Tree.checkToFrom_split_eq box11985_2_gram24_run box11985_2_gram24_left_eq box11985_2_gram24_right_eq box11985_2_gram25_checked box11985_2_gram26_checked

def box11985_2_gram20 : Tree 12 := .split 1 0xa7b5 5 9 (-81660332848645) box11985_2_gram21 box11985_2_gram24
private theorem box11985_2_gram20_checked : box11985_2_gram20.checkToFrom row11985Orientation.signs (fun _ => false) box11985_2_gram16_right = true :=
  Tree.checkToFrom_split_eq box11985_2_gram20_run box11985_2_gram20_left_eq box11985_2_gram20_right_eq box11985_2_gram21_checked box11985_2_gram24_checked

def box11985_2_gram16 : Tree 12 := .split 0 0x0 5 11 (-86682027774671) box11985_2_gram17 box11985_2_gram20
private theorem box11985_2_gram16_checked : box11985_2_gram16.checkToFrom row11985Orientation.signs (fun _ => false) box11985_2_gram15_left = true :=
  Tree.checkToFrom_split_eq box11985_2_gram16_run box11985_2_gram16_left_eq box11985_2_gram16_right_eq box11985_2_gram17_checked box11985_2_gram20_checked

private def box11985_2_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_2_gram15_right.bind (run row11985Orientation.signs 2 0x9172a975))).map Grid.toRows)
private def box11985_2_gram27_run0 : Option (Grid 12) := box11985_2_gram27_run0Rows.map Grid.ofRows
private theorem box11985_2_gram27_run0_eq : (box11985_2_gram15_right.bind (run row11985Orientation.signs 2 0x9172a975)) = box11985_2_gram27_run0 := by decide +kernel

private theorem box11985_2_gram27_run : box11985_2_gram15_right.bind (run row11985Orientation.signs 2 0x9172a975) = box11985_2_gram27_run0 :=
  box11985_2_gram27_run0_eq

private def box11985_2_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_2_gram27_run0 0 0 5 11 (-86682027774671) false).map Grid.toRows)
private def box11985_2_gram27_left : Option (Grid 12) := box11985_2_gram27_leftRows.map Grid.ofRows
private theorem box11985_2_gram27_left_eq : splitChild? row11985Orientation.signs box11985_2_gram27_run0 0 0 5 11 (-86682027774671) false = box11985_2_gram27_left := by decide +kernel

private def box11985_2_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_2_gram27_run0 0 0 5 11 (-86682027774671) true).map Grid.toRows)
private def box11985_2_gram27_right : Option (Grid 12) := box11985_2_gram27_rightRows.map Grid.ofRows
private theorem box11985_2_gram27_right_eq : splitChild? row11985Orientation.signs box11985_2_gram27_run0 0 0 5 11 (-86682027774671) true = box11985_2_gram27_right := by decide +kernel

private def box11985_2_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_2_gram27_left.bind (run row11985Orientation.signs 20 0xa172713272a12130321021a7a194917221303210219792b6b2a572a5a27191a4a194a9b5a7b5a2b5))).map Grid.toRows)
private def box11985_2_gram28_run0 : Option (Grid 12) := box11985_2_gram28_run0Rows.map Grid.ofRows
private theorem box11985_2_gram28_run0_eq : (box11985_2_gram27_left.bind (run row11985Orientation.signs 20 0xa172713272a12130321021a7a194917221303210219792b6b2a572a5a27191a4a194a9b5a7b5a2b5)) = box11985_2_gram28_run0 := by decide +kernel

private theorem box11985_2_gram28_run : box11985_2_gram27_left.bind (run row11985Orientation.signs 20 0xa172713272a12130321021a7a194917221303210219792b6b2a572a5a27191a4a194a9b5a7b5a2b5) = box11985_2_gram28_run0 :=
  box11985_2_gram28_run0_eq

def box11985_2_gram28 : Tree 12 := .close 20 0xa172713272a12130321021a7a194917221303210219792b6b2a572a5a27191a4a194a9b5a7b5a2b5
private theorem box11985_2_gram28_checked : box11985_2_gram28.checkToFrom row11985Orientation.signs (fun _ => false) box11985_2_gram27_left = true :=
  Tree.checkToFrom_close_eq box11985_2_gram28_run (by decide +kernel)

private def box11985_2_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_2_gram27_right.bind (run row11985Orientation.signs 4 0x87b587ba74baa7b5))).map Grid.toRows)
private def box11985_2_gram29_run0 : Option (Grid 12) := box11985_2_gram29_run0Rows.map Grid.ofRows
private theorem box11985_2_gram29_run0_eq : (box11985_2_gram27_right.bind (run row11985Orientation.signs 4 0x87b587ba74baa7b5)) = box11985_2_gram29_run0 := by decide +kernel

private theorem box11985_2_gram29_run : box11985_2_gram27_right.bind (run row11985Orientation.signs 4 0x87b587ba74baa7b5) = box11985_2_gram29_run0 :=
  box11985_2_gram29_run0_eq

private def box11985_2_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_2_gram29_run0 0 0 5 9 (-37722464232139) false).map Grid.toRows)
private def box11985_2_gram29_left : Option (Grid 12) := box11985_2_gram29_leftRows.map Grid.ofRows
private theorem box11985_2_gram29_left_eq : splitChild? row11985Orientation.signs box11985_2_gram29_run0 0 0 5 9 (-37722464232139) false = box11985_2_gram29_left := by decide +kernel

private def box11985_2_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_2_gram29_run0 0 0 5 9 (-37722464232139) true).map Grid.toRows)
private def box11985_2_gram29_right : Option (Grid 12) := box11985_2_gram29_rightRows.map Grid.ofRows
private theorem box11985_2_gram29_right_eq : splitChild? row11985Orientation.signs box11985_2_gram29_run0 0 0 5 9 (-37722464232139) true = box11985_2_gram29_right := by decide +kernel

private def box11985_2_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_2_gram29_left.bind (run row11985Orientation.signs 19 0xa1b7b1a7b197a19471949174917221303210219774a676959265b1a491a4a19465b9a9b597b5))).map Grid.toRows)
private def box11985_2_gram30_run0 : Option (Grid 12) := box11985_2_gram30_run0Rows.map Grid.ofRows
private theorem box11985_2_gram30_run0_eq : (box11985_2_gram29_left.bind (run row11985Orientation.signs 19 0xa1b7b1a7b197a19471949174917221303210219774a676959265b1a491a4a19465b9a9b597b5)) = box11985_2_gram30_run0 := by decide +kernel

private theorem box11985_2_gram30_run : box11985_2_gram29_left.bind (run row11985Orientation.signs 19 0xa1b7b1a7b197a19471949174917221303210219774a676959265b1a491a4a19465b9a9b597b5) = box11985_2_gram30_run0 :=
  box11985_2_gram30_run0_eq

def box11985_2_gram30 : Tree 12 := .close 19 0xa1b7b1a7b197a19471949174917221303210219774a676959265b1a491a4a19465b9a9b597b5
private theorem box11985_2_gram30_checked : box11985_2_gram30.checkToFrom row11985Orientation.signs (fun _ => false) box11985_2_gram29_left = true :=
  Tree.checkToFrom_close_eq box11985_2_gram30_run (by decide +kernel)

private def box11985_2_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_2_gram29_right.bind (run row11985Orientation.signs 18 0x604242717421213032104297219774a6429676957285926591a4a19465b9a9b587958295))).map Grid.toRows)
private def box11985_2_gram31_run0 : Option (Grid 12) := box11985_2_gram31_run0Rows.map Grid.ofRows
private theorem box11985_2_gram31_run0_eq : (box11985_2_gram29_right.bind (run row11985Orientation.signs 18 0x604242717421213032104297219774a6429676957285926591a4a19465b9a9b587958295)) = box11985_2_gram31_run0 := by decide +kernel

private theorem box11985_2_gram31_run : box11985_2_gram29_right.bind (run row11985Orientation.signs 18 0x604242717421213032104297219774a6429676957285926591a4a19465b9a9b587958295) = box11985_2_gram31_run0 :=
  box11985_2_gram31_run0_eq

def box11985_2_gram31 : Tree 12 := .close 18 0x604242717421213032104297219774a6429676957285926591a4a19465b9a9b587958295
private theorem box11985_2_gram31_checked : box11985_2_gram31.checkToFrom row11985Orientation.signs (fun _ => false) box11985_2_gram29_right = true :=
  Tree.checkToFrom_close_eq box11985_2_gram31_run (by decide +kernel)

def box11985_2_gram29 : Tree 12 := .split 4 0x87b587ba74baa7b5 5 9 (-37722464232139) box11985_2_gram30 box11985_2_gram31
private theorem box11985_2_gram29_checked : box11985_2_gram29.checkToFrom row11985Orientation.signs (fun _ => false) box11985_2_gram27_right = true :=
  Tree.checkToFrom_split_eq box11985_2_gram29_run box11985_2_gram29_left_eq box11985_2_gram29_right_eq box11985_2_gram30_checked box11985_2_gram31_checked

def box11985_2_gram27 : Tree 12 := .split 2 0x9172a975 5 11 (-86682027774671) box11985_2_gram28 box11985_2_gram29
private theorem box11985_2_gram27_checked : box11985_2_gram27.checkToFrom row11985Orientation.signs (fun _ => false) box11985_2_gram15_right = true :=
  Tree.checkToFrom_split_eq box11985_2_gram27_run box11985_2_gram27_left_eq box11985_2_gram27_right_eq box11985_2_gram28_checked box11985_2_gram29_checked

def box11985_2_gram15 : Tree 12 := .split 1 0xa7b5 5 9 (-59691398540392) box11985_2_gram16 box11985_2_gram27
private theorem box11985_2_gram15_checked : box11985_2_gram15.checkToFrom row11985Orientation.signs (fun _ => false) box11985_2_gram14_left = true :=
  Tree.checkToFrom_split_eq box11985_2_gram15_run box11985_2_gram15_left_eq box11985_2_gram15_right_eq box11985_2_gram16_checked box11985_2_gram27_checked

private def box11985_2_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_2_gram14_right.bind (run row11985Orientation.signs 11 0xb5a7a7b5b5a7a7b5b5a7a7b5b5a7a7b565b9b5a7a7b5))).map Grid.toRows)
private def box11985_2_gram32_run0 : Option (Grid 12) := box11985_2_gram32_run0Rows.map Grid.ofRows
private theorem box11985_2_gram32_run0_eq : (box11985_2_gram14_right.bind (run row11985Orientation.signs 11 0xb5a7a7b5b5a7a7b5b5a7a7b5b5a7a7b565b9b5a7a7b5)) = box11985_2_gram32_run0 := by decide +kernel

private theorem box11985_2_gram32_run : box11985_2_gram14_right.bind (run row11985Orientation.signs 11 0xb5a7a7b5b5a7a7b5b5a7a7b5b5a7a7b565b9b5a7a7b5) = box11985_2_gram32_run0 :=
  box11985_2_gram32_run0_eq

private def box11985_2_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_2_gram32_run0 0 0 5 9 (-59691398540392) false).map Grid.toRows)
private def box11985_2_gram32_left : Option (Grid 12) := box11985_2_gram32_leftRows.map Grid.ofRows
private theorem box11985_2_gram32_left_eq : splitChild? row11985Orientation.signs box11985_2_gram32_run0 0 0 5 9 (-59691398540392) false = box11985_2_gram32_left := by decide +kernel

private def box11985_2_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_2_gram32_run0 0 0 5 9 (-59691398540392) true).map Grid.toRows)
private def box11985_2_gram32_right : Option (Grid 12) := box11985_2_gram32_rightRows.map Grid.ofRows
private theorem box11985_2_gram32_right_eq : splitChild? row11985Orientation.signs box11985_2_gram32_run0 0 0 5 9 (-59691398540392) true = box11985_2_gram32_right := by decide +kernel

private def box11985_2_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_2_gram32_left.bind (run row11985Orientation.signs 6 0x31202197917474ba97b5b495))).map Grid.toRows)
private def box11985_2_gram33_run0 : Option (Grid 12) := box11985_2_gram33_run0Rows.map Grid.ofRows
private theorem box11985_2_gram33_run0_eq : (box11985_2_gram32_left.bind (run row11985Orientation.signs 6 0x31202197917474ba97b5b495)) = box11985_2_gram33_run0 := by decide +kernel

private theorem box11985_2_gram33_run : box11985_2_gram32_left.bind (run row11985Orientation.signs 6 0x31202197917474ba97b5b495) = box11985_2_gram33_run0 :=
  box11985_2_gram33_run0_eq

def box11985_2_gram33 : Tree 12 := .close 6 0x31202197917474ba97b5b495
private theorem box11985_2_gram33_checked : box11985_2_gram33.checkToFrom row11985Orientation.signs (fun _ => false) box11985_2_gram32_left = true :=
  Tree.checkToFrom_close_eq box11985_2_gram33_run (by decide +kernel)

private def box11985_2_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_2_gram32_right.bind (run row11985Orientation.signs 25 0x97212130321091b7b1a721979276a7b576b5b1a491a4a1947194917274ba65b9b4a9b5a792b6b276a9b5a7b576b5a9756592))).map Grid.toRows)
private def box11985_2_gram34_run0 : Option (Grid 12) := box11985_2_gram34_run0Rows.map Grid.ofRows
private theorem box11985_2_gram34_run0_eq : (box11985_2_gram32_right.bind (run row11985Orientation.signs 25 0x97212130321091b7b1a721979276a7b576b5b1a491a4a1947194917274ba65b9b4a9b5a792b6b276a9b5a7b576b5a9756592)) = box11985_2_gram34_run0 := by decide +kernel

private theorem box11985_2_gram34_run : box11985_2_gram32_right.bind (run row11985Orientation.signs 25 0x97212130321091b7b1a721979276a7b576b5b1a491a4a1947194917274ba65b9b4a9b5a792b6b276a9b5a7b576b5a9756592) = box11985_2_gram34_run0 :=
  box11985_2_gram34_run0_eq

def box11985_2_gram34 : Tree 12 := .close 25 0x97212130321091b7b1a721979276a7b576b5b1a491a4a1947194917274ba65b9b4a9b5a792b6b276a9b5a7b576b5a9756592
private theorem box11985_2_gram34_checked : box11985_2_gram34.checkToFrom row11985Orientation.signs (fun _ => false) box11985_2_gram32_right = true :=
  Tree.checkToFrom_close_eq box11985_2_gram34_run (by decide +kernel)

def box11985_2_gram32 : Tree 12 := .split 11 0xb5a7a7b5b5a7a7b5b5a7a7b5b5a7a7b565b9b5a7a7b5 5 9 (-59691398540392) box11985_2_gram33 box11985_2_gram34
private theorem box11985_2_gram32_checked : box11985_2_gram32.checkToFrom row11985Orientation.signs (fun _ => false) box11985_2_gram14_right = true :=
  Tree.checkToFrom_split_eq box11985_2_gram32_run box11985_2_gram32_left_eq box11985_2_gram32_right_eq box11985_2_gram33_checked box11985_2_gram34_checked

def box11985_2_gram14 : Tree 12 := .split 0 0x0 5 11 (-63039195157743) box11985_2_gram15 box11985_2_gram32
private theorem box11985_2_gram14_checked : box11985_2_gram14.checkToFrom row11985Orientation.signs (fun _ => false) box11985_2_gram10_right = true :=
  Tree.checkToFrom_split_eq box11985_2_gram14_run box11985_2_gram14_left_eq box11985_2_gram14_right_eq box11985_2_gram15_checked box11985_2_gram32_checked

def box11985_2_gram10 : Tree 12 := .split 0 0x0 5 9 (-103629267156897) box11985_2_gram11 box11985_2_gram14
private theorem box11985_2_gram10_checked : box11985_2_gram10.checkToFrom row11985Orientation.signs (fun _ => false) box11985_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box11985_2_gram10_run box11985_2_gram10_left_eq box11985_2_gram10_right_eq box11985_2_gram11_checked box11985_2_gram14_checked

def box11985_2_gram0 : Tree 12 := .split 8 0x213092b6b4a6b276a964b37293723270 5 11 (-110324860391599) box11985_2_gram1 box11985_2_gram10
private theorem box11985_2_gram0_checked : box11985_2_gram0.checkToFrom row11985Orientation.signs (fun _ => false) box11985_2_start = true :=
  Tree.checkToFrom_split_eq box11985_2_gram0_run box11985_2_gram0_left_eq box11985_2_gram0_right_eq box11985_2_gram1_checked box11985_2_gram10_checked

def box11985_2 : CoherenceTree 12 := .box box11985_2_gram0

theorem box11985_2_checked : box11985_2.withAngles row11985Pattern row11985Orientation.signs row11985Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11985Pattern) (s := row11985Orientation.signs) (cuts := row11985Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box11985_2_gram0)
    box11985_2_start_eq box11985_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
