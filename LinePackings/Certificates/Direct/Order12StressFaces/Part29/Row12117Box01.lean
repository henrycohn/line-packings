module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12117Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12117Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12117 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12117_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12117Pattern row12117Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box12117_1_start : Option (Grid 12) := box12117_1_startRows.map Grid.ofRows
private theorem box12117_1_start_eq : (some (angleStart row12117Pattern row12117Cuts (204157319045446, 204526754952379))) = box12117_1_start := by decide +kernel

private def box12117_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_1_start.bind (run row12117Orientation.signs 17 0x2130321021303210b38787b3817321303210b38774a6437121307496a96487b33210))).map Grid.toRows)
private def box12117_1_gram0_run0 : Option (Grid 12) := box12117_1_gram0_run0Rows.map Grid.ofRows
private theorem box12117_1_gram0_run0_eq : (box12117_1_start.bind (run row12117Orientation.signs 17 0x2130321021303210b38787b3817321303210b38774a6437121307496a96487b33210)) = box12117_1_gram0_run0 := by decide +kernel

private theorem box12117_1_gram0_run : box12117_1_start.bind (run row12117Orientation.signs 17 0x2130321021303210b38787b3817321303210b38774a6437121307496a96487b33210) = box12117_1_gram0_run0 :=
  box12117_1_gram0_run0_eq

private def box12117_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_1_gram0_run0 0 0 5 9 (-109603744591010) false).map Grid.toRows)
private def box12117_1_gram0_left : Option (Grid 12) := box12117_1_gram0_leftRows.map Grid.ofRows
private theorem box12117_1_gram0_left_eq : splitChild? row12117Orientation.signs box12117_1_gram0_run0 0 0 5 9 (-109603744591010) false = box12117_1_gram0_left := by decide +kernel

private def box12117_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_1_gram0_run0 0 0 5 9 (-109603744591010) true).map Grid.toRows)
private def box12117_1_gram0_right : Option (Grid 12) := box12117_1_gram0_rightRows.map Grid.ofRows
private theorem box12117_1_gram0_right_eq : splitChild? row12117Orientation.signs box12117_1_gram0_run0 0 0 5 9 (-109603744591010) true = box12117_1_gram0_right := by decide +kernel

private def box12117_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_1_gram0_left.bind (run row12117Orientation.signs 1 0xb495))).map Grid.toRows)
private def box12117_1_gram1_run0 : Option (Grid 12) := box12117_1_gram1_run0Rows.map Grid.ofRows
private theorem box12117_1_gram1_run0_eq : (box12117_1_gram0_left.bind (run row12117Orientation.signs 1 0xb495)) = box12117_1_gram1_run0 := by decide +kernel

private theorem box12117_1_gram1_run : box12117_1_gram0_left.bind (run row12117Orientation.signs 1 0xb495) = box12117_1_gram1_run0 :=
  box12117_1_gram1_run0_eq

private def box12117_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_1_gram1_run0 0 0 5 11 (-81981842124596) false).map Grid.toRows)
private def box12117_1_gram1_left : Option (Grid 12) := box12117_1_gram1_leftRows.map Grid.ofRows
private theorem box12117_1_gram1_left_eq : splitChild? row12117Orientation.signs box12117_1_gram1_run0 0 0 5 11 (-81981842124596) false = box12117_1_gram1_left := by decide +kernel

private def box12117_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_1_gram1_run0 0 0 5 11 (-81981842124596) true).map Grid.toRows)
private def box12117_1_gram1_right : Option (Grid 12) := box12117_1_gram1_rightRows.map Grid.ofRows
private theorem box12117_1_gram1_right_eq : splitChild? row12117Orientation.signs box12117_1_gram1_run0 0 0 5 11 (-81981842124596) true = box12117_1_gram1_right := by decide +kernel

private def box12117_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_1_gram1_left.bind (run row12117Orientation.signs 8 0x312021977296917474b972b992b5b495))).map Grid.toRows)
private def box12117_1_gram2_run0 : Option (Grid 12) := box12117_1_gram2_run0Rows.map Grid.ofRows
private theorem box12117_1_gram2_run0_eq : (box12117_1_gram1_left.bind (run row12117Orientation.signs 8 0x312021977296917474b972b992b5b495)) = box12117_1_gram2_run0 := by decide +kernel

private theorem box12117_1_gram2_run : box12117_1_gram1_left.bind (run row12117Orientation.signs 8 0x312021977296917474b972b992b5b495) = box12117_1_gram2_run0 :=
  box12117_1_gram2_run0_eq

def box12117_1_gram2 : Tree 12 := .close 8 0x312021977296917474b972b992b5b495
private theorem box12117_1_gram2_checked : box12117_1_gram2.checkToFrom row12117Orientation.signs (fun _ => false) box12117_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box12117_1_gram2_run (by decide +kernel)

private theorem box12117_1_gram3_run : box12117_1_gram1_right.bind (run row12117Orientation.signs 0 0x0) = box12117_1_gram1_right :=
  run_from_zero row12117Orientation.signs 0 box12117_1_gram1_right

private def box12117_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_1_gram1_right 0 0 5 9 (-157065249771695) false).map Grid.toRows)
private def box12117_1_gram3_left : Option (Grid 12) := box12117_1_gram3_leftRows.map Grid.ofRows
private theorem box12117_1_gram3_left_eq : splitChild? row12117Orientation.signs box12117_1_gram1_right 0 0 5 9 (-157065249771695) false = box12117_1_gram3_left := by decide +kernel

private def box12117_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_1_gram1_right 0 0 5 9 (-157065249771695) true).map Grid.toRows)
private def box12117_1_gram3_right : Option (Grid 12) := box12117_1_gram3_rightRows.map Grid.ofRows
private theorem box12117_1_gram3_right_eq : splitChild? row12117Orientation.signs box12117_1_gram1_right 0 0 5 9 (-157065249771695) true = box12117_1_gram3_right := by decide +kernel

private def box12117_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_1_gram3_left.bind (run row12117Orientation.signs 4 0xa095a96464b9b495))).map Grid.toRows)
private def box12117_1_gram4_run0 : Option (Grid 12) := box12117_1_gram4_run0Rows.map Grid.ofRows
private theorem box12117_1_gram4_run0_eq : (box12117_1_gram3_left.bind (run row12117Orientation.signs 4 0xa095a96464b9b495)) = box12117_1_gram4_run0 := by decide +kernel

private theorem box12117_1_gram4_run : box12117_1_gram3_left.bind (run row12117Orientation.signs 4 0xa095a96464b9b495) = box12117_1_gram4_run0 :=
  box12117_1_gram4_run0_eq

def box12117_1_gram4 : Tree 12 := .close 4 0xa095a96464b9b495
private theorem box12117_1_gram4_checked : box12117_1_gram4.checkToFrom row12117Orientation.signs (fun _ => false) box12117_1_gram3_left = true :=
  Tree.checkToFrom_close_eq box12117_1_gram4_run (by decide +kernel)

private theorem box12117_1_gram5_run : box12117_1_gram3_right.bind (run row12117Orientation.signs 0 0x0) = box12117_1_gram3_right :=
  run_from_zero row12117Orientation.signs 0 box12117_1_gram3_right

private def box12117_1_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_1_gram3_right 0 0 5 11 (-48331288177118) false).map Grid.toRows)
private def box12117_1_gram5_left : Option (Grid 12) := box12117_1_gram5_leftRows.map Grid.ofRows
private theorem box12117_1_gram5_left_eq : splitChild? row12117Orientation.signs box12117_1_gram3_right 0 0 5 11 (-48331288177118) false = box12117_1_gram5_left := by decide +kernel

private def box12117_1_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_1_gram3_right 0 0 5 11 (-48331288177118) true).map Grid.toRows)
private def box12117_1_gram5_right : Option (Grid 12) := box12117_1_gram5_rightRows.map Grid.ofRows
private theorem box12117_1_gram5_right_eq : splitChild? row12117Orientation.signs box12117_1_gram3_right 0 0 5 11 (-48331288177118) true = box12117_1_gram5_right := by decide +kernel

private def box12117_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_1_gram5_left.bind (run row12117Orientation.signs 5 0x759454ba74b982b5b495))).map Grid.toRows)
private def box12117_1_gram6_run0 : Option (Grid 12) := box12117_1_gram6_run0Rows.map Grid.ofRows
private theorem box12117_1_gram6_run0_eq : (box12117_1_gram5_left.bind (run row12117Orientation.signs 5 0x759454ba74b982b5b495)) = box12117_1_gram6_run0 := by decide +kernel

private theorem box12117_1_gram6_run : box12117_1_gram5_left.bind (run row12117Orientation.signs 5 0x759454ba74b982b5b495) = box12117_1_gram6_run0 :=
  box12117_1_gram6_run0_eq

private def box12117_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_1_gram6_run0 0 0 5 9 (-133334497181353) false).map Grid.toRows)
private def box12117_1_gram6_left : Option (Grid 12) := box12117_1_gram6_leftRows.map Grid.ofRows
private theorem box12117_1_gram6_left_eq : splitChild? row12117Orientation.signs box12117_1_gram6_run0 0 0 5 9 (-133334497181353) false = box12117_1_gram6_left := by decide +kernel

private def box12117_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_1_gram6_run0 0 0 5 9 (-133334497181353) true).map Grid.toRows)
private def box12117_1_gram6_right : Option (Grid 12) := box12117_1_gram6_rightRows.map Grid.ofRows
private theorem box12117_1_gram6_right_eq : splitChild? row12117Orientation.signs box12117_1_gram6_run0 0 0 5 9 (-133334497181353) true = box12117_1_gram6_right := by decide +kernel

private def box12117_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_1_gram6_left.bind (run row12117Orientation.signs 9 0x31202197729672b5917475b974b992b5b495))).map Grid.toRows)
private def box12117_1_gram7_run0 : Option (Grid 12) := box12117_1_gram7_run0Rows.map Grid.ofRows
private theorem box12117_1_gram7_run0_eq : (box12117_1_gram6_left.bind (run row12117Orientation.signs 9 0x31202197729672b5917475b974b992b5b495)) = box12117_1_gram7_run0 := by decide +kernel

private theorem box12117_1_gram7_run : box12117_1_gram6_left.bind (run row12117Orientation.signs 9 0x31202197729672b5917475b974b992b5b495) = box12117_1_gram7_run0 :=
  box12117_1_gram7_run0_eq

def box12117_1_gram7 : Tree 12 := .close 9 0x31202197729672b5917475b974b992b5b495
private theorem box12117_1_gram7_checked : box12117_1_gram7.checkToFrom row12117Orientation.signs (fun _ => false) box12117_1_gram6_left = true :=
  Tree.checkToFrom_close_eq box12117_1_gram7_run (by decide +kernel)

private def box12117_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_1_gram6_right.bind (run row12117Orientation.signs 30 0x705272b175412130321051baa1b971b921b8519891b7b1975197b1769176b1a461a451a46194917481b2a1976197b1a491a4a197a7b975b9a796a9b5))).map Grid.toRows)
private def box12117_1_gram8_run0 : Option (Grid 12) := box12117_1_gram8_run0Rows.map Grid.ofRows
private theorem box12117_1_gram8_run0_eq : (box12117_1_gram6_right.bind (run row12117Orientation.signs 30 0x705272b175412130321051baa1b971b921b8519891b7b1975197b1769176b1a461a451a46194917481b2a1976197b1a491a4a197a7b975b9a796a9b5)) = box12117_1_gram8_run0 := by decide +kernel

private theorem box12117_1_gram8_run : box12117_1_gram6_right.bind (run row12117Orientation.signs 30 0x705272b175412130321051baa1b971b921b8519891b7b1975197b1769176b1a461a451a46194917481b2a1976197b1a491a4a197a7b975b9a796a9b5) = box12117_1_gram8_run0 :=
  box12117_1_gram8_run0_eq

def box12117_1_gram8 : Tree 12 := .close 30 0x705272b175412130321051baa1b971b921b8519891b7b1975197b1769176b1a461a451a46194917481b2a1976197b1a491a4a197a7b975b9a796a9b5
private theorem box12117_1_gram8_checked : box12117_1_gram8.checkToFrom row12117Orientation.signs (fun _ => false) box12117_1_gram6_right = true :=
  Tree.checkToFrom_close_eq box12117_1_gram8_run (by decide +kernel)

def box12117_1_gram6 : Tree 12 := .split 5 0x759454ba74b982b5b495 5 9 (-133334497181353) box12117_1_gram7 box12117_1_gram8
private theorem box12117_1_gram6_checked : box12117_1_gram6.checkToFrom row12117Orientation.signs (fun _ => false) box12117_1_gram5_left = true :=
  Tree.checkToFrom_split_eq box12117_1_gram6_run box12117_1_gram6_left_eq box12117_1_gram6_right_eq box12117_1_gram7_checked box12117_1_gram8_checked

private def box12117_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_1_gram5_right.bind (run row12117Orientation.signs 28 0xb5212130321021b85198b1975197b1769176b1a461a4619481b2b1a8a197619791a451a4a197b1a491a475baa7b9a197a796a9b5a8b582b5))).map Grid.toRows)
private def box12117_1_gram9_run0 : Option (Grid 12) := box12117_1_gram9_run0Rows.map Grid.ofRows
private theorem box12117_1_gram9_run0_eq : (box12117_1_gram5_right.bind (run row12117Orientation.signs 28 0xb5212130321021b85198b1975197b1769176b1a461a4619481b2b1a8a197619791a451a4a197b1a491a475baa7b9a197a796a9b5a8b582b5)) = box12117_1_gram9_run0 := by decide +kernel

private theorem box12117_1_gram9_run : box12117_1_gram5_right.bind (run row12117Orientation.signs 28 0xb5212130321021b85198b1975197b1769176b1a461a4619481b2b1a8a197619791a451a4a197b1a491a475baa7b9a197a796a9b5a8b582b5) = box12117_1_gram9_run0 :=
  box12117_1_gram9_run0_eq

def box12117_1_gram9 : Tree 12 := .close 28 0xb5212130321021b85198b1975197b1769176b1a461a4619481b2b1a8a197619791a451a4a197b1a491a475baa7b9a197a796a9b5a8b582b5
private theorem box12117_1_gram9_checked : box12117_1_gram9.checkToFrom row12117Orientation.signs (fun _ => false) box12117_1_gram5_right = true :=
  Tree.checkToFrom_close_eq box12117_1_gram9_run (by decide +kernel)

def box12117_1_gram5 : Tree 12 := .split 0 0x0 5 11 (-48331288177118) box12117_1_gram6 box12117_1_gram9
private theorem box12117_1_gram5_checked : box12117_1_gram5.checkToFrom row12117Orientation.signs (fun _ => false) box12117_1_gram3_right = true :=
  Tree.checkToFrom_split_eq box12117_1_gram5_run box12117_1_gram5_left_eq box12117_1_gram5_right_eq box12117_1_gram6_checked box12117_1_gram9_checked

def box12117_1_gram3 : Tree 12 := .split 0 0x0 5 9 (-157065249771695) box12117_1_gram4 box12117_1_gram5
private theorem box12117_1_gram3_checked : box12117_1_gram3.checkToFrom row12117Orientation.signs (fun _ => false) box12117_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box12117_1_gram3_run box12117_1_gram3_left_eq box12117_1_gram3_right_eq box12117_1_gram4_checked box12117_1_gram5_checked

def box12117_1_gram1 : Tree 12 := .split 1 0xb495 5 11 (-81981842124596) box12117_1_gram2 box12117_1_gram3
private theorem box12117_1_gram1_checked : box12117_1_gram1.checkToFrom row12117Orientation.signs (fun _ => false) box12117_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box12117_1_gram1_run box12117_1_gram1_left_eq box12117_1_gram1_right_eq box12117_1_gram2_checked box12117_1_gram3_checked

private def box12117_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_1_gram0_right.bind (run row12117Orientation.signs 6 0x431040314310403143104031))).map Grid.toRows)
private def box12117_1_gram10_run0 : Option (Grid 12) := box12117_1_gram10_run0Rows.map Grid.ofRows
private theorem box12117_1_gram10_run0_eq : (box12117_1_gram0_right.bind (run row12117Orientation.signs 6 0x431040314310403143104031)) = box12117_1_gram10_run0 := by decide +kernel

private theorem box12117_1_gram10_run : box12117_1_gram0_right.bind (run row12117Orientation.signs 6 0x431040314310403143104031) = box12117_1_gram10_run0 :=
  box12117_1_gram10_run0_eq

private def box12117_1_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_1_gram10_run0 0 0 5 11 (-109603744591010) false).map Grid.toRows)
private def box12117_1_gram10_left : Option (Grid 12) := box12117_1_gram10_leftRows.map Grid.ofRows
private theorem box12117_1_gram10_left_eq : splitChild? row12117Orientation.signs box12117_1_gram10_run0 0 0 5 11 (-109603744591010) false = box12117_1_gram10_left := by decide +kernel

private def box12117_1_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_1_gram10_run0 0 0 5 11 (-109603744591010) true).map Grid.toRows)
private def box12117_1_gram10_right : Option (Grid 12) := box12117_1_gram10_rightRows.map Grid.ofRows
private theorem box12117_1_gram10_right_eq : splitChild? row12117Orientation.signs box12117_1_gram10_run0 0 0 5 11 (-109603744591010) true = box12117_1_gram10_right := by decide +kernel

private def box12117_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_1_gram10_left.bind (run row12117Orientation.signs 6 0x82b554bab5a8a8b5b8a5b495))).map Grid.toRows)
private def box12117_1_gram11_run0 : Option (Grid 12) := box12117_1_gram11_run0Rows.map Grid.ofRows
private theorem box12117_1_gram11_run0_eq : (box12117_1_gram10_left.bind (run row12117Orientation.signs 6 0x82b554bab5a8a8b5b8a5b495)) = box12117_1_gram11_run0 := by decide +kernel

private theorem box12117_1_gram11_run : box12117_1_gram10_left.bind (run row12117Orientation.signs 6 0x82b554bab5a8a8b5b8a5b495) = box12117_1_gram11_run0 :=
  box12117_1_gram11_run0_eq

private def box12117_1_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_1_gram11_run0 0 0 5 9 (-62142239410325) false).map Grid.toRows)
private def box12117_1_gram11_left : Option (Grid 12) := box12117_1_gram11_leftRows.map Grid.ofRows
private theorem box12117_1_gram11_left_eq : splitChild? row12117Orientation.signs box12117_1_gram11_run0 0 0 5 9 (-62142239410325) false = box12117_1_gram11_left := by decide +kernel

private def box12117_1_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_1_gram11_run0 0 0 5 9 (-62142239410325) true).map Grid.toRows)
private def box12117_1_gram11_right : Option (Grid 12) := box12117_1_gram11_rightRows.map Grid.ofRows
private theorem box12117_1_gram11_right_eq : splitChild? row12117Orientation.signs box12117_1_gram11_run0 0 0 5 9 (-62142239410325) true = box12117_1_gram11_right := by decide +kernel

private def box12117_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_1_gram11_left.bind (run row12117Orientation.signs 10 0x54bab59672967285437175b965b974b992b5b495))).map Grid.toRows)
private def box12117_1_gram12_run0 : Option (Grid 12) := box12117_1_gram12_run0Rows.map Grid.ofRows
private theorem box12117_1_gram12_run0_eq : (box12117_1_gram11_left.bind (run row12117Orientation.signs 10 0x54bab59672967285437175b965b974b992b5b495)) = box12117_1_gram12_run0 := by decide +kernel

private theorem box12117_1_gram12_run : box12117_1_gram11_left.bind (run row12117Orientation.signs 10 0x54bab59672967285437175b965b974b992b5b495) = box12117_1_gram12_run0 :=
  box12117_1_gram12_run0_eq

private def box12117_1_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_1_gram12_run0 0 0 5 11 (-140152728494826) false).map Grid.toRows)
private def box12117_1_gram12_left : Option (Grid 12) := box12117_1_gram12_leftRows.map Grid.ofRows
private theorem box12117_1_gram12_left_eq : splitChild? row12117Orientation.signs box12117_1_gram12_run0 0 0 5 11 (-140152728494826) false = box12117_1_gram12_left := by decide +kernel

private def box12117_1_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_1_gram12_run0 0 0 5 11 (-140152728494826) true).map Grid.toRows)
private def box12117_1_gram12_right : Option (Grid 12) := box12117_1_gram12_rightRows.map Grid.ofRows
private theorem box12117_1_gram12_right_eq : splitChild? row12117Orientation.signs box12117_1_gram12_run0 0 0 5 11 (-140152728494826) true = box12117_1_gram12_right := by decide +kernel

private def box12117_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_1_gram12_left.bind (run row12117Orientation.signs 1 0xb8a5))).map Grid.toRows)
private def box12117_1_gram13_run0 : Option (Grid 12) := box12117_1_gram13_run0Rows.map Grid.ofRows
private theorem box12117_1_gram13_run0_eq : (box12117_1_gram12_left.bind (run row12117Orientation.signs 1 0xb8a5)) = box12117_1_gram13_run0 := by decide +kernel

private theorem box12117_1_gram13_run : box12117_1_gram12_left.bind (run row12117Orientation.signs 1 0xb8a5) = box12117_1_gram13_run0 :=
  box12117_1_gram13_run0_eq

def box12117_1_gram13 : Tree 12 := .close 1 0xb8a5
private theorem box12117_1_gram13_checked : box12117_1_gram13.checkToFrom row12117Orientation.signs (fun _ => false) box12117_1_gram12_left = true :=
  Tree.checkToFrom_close_eq box12117_1_gram13_run (by decide +kernel)

private def box12117_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_1_gram12_right.bind (run row12117Orientation.signs 2 0x43104031))).map Grid.toRows)
private def box12117_1_gram14_run0 : Option (Grid 12) := box12117_1_gram14_run0Rows.map Grid.ofRows
private theorem box12117_1_gram14_run0_eq : (box12117_1_gram12_right.bind (run row12117Orientation.signs 2 0x43104031)) = box12117_1_gram14_run0 := by decide +kernel

private theorem box12117_1_gram14_run : box12117_1_gram12_right.bind (run row12117Orientation.signs 2 0x43104031) = box12117_1_gram14_run0 :=
  box12117_1_gram14_run0_eq

private def box12117_1_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_1_gram14_run0 0 0 5 9 (-85872992000668) false).map Grid.toRows)
private def box12117_1_gram14_left : Option (Grid 12) := box12117_1_gram14_leftRows.map Grid.ofRows
private theorem box12117_1_gram14_left_eq : splitChild? row12117Orientation.signs box12117_1_gram14_run0 0 0 5 9 (-85872992000668) false = box12117_1_gram14_left := by decide +kernel

private def box12117_1_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_1_gram14_run0 0 0 5 9 (-85872992000668) true).map Grid.toRows)
private def box12117_1_gram14_right : Option (Grid 12) := box12117_1_gram14_rightRows.map Grid.ofRows
private theorem box12117_1_gram14_right_eq : splitChild? row12117Orientation.signs box12117_1_gram14_run0 0 0 5 9 (-85872992000668) true = box12117_1_gram14_right := by decide +kernel

private def box12117_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_1_gram14_left.bind (run row12117Orientation.signs 11 0x421021b7b19491749172427174b9729692b542b5b495))).map Grid.toRows)
private def box12117_1_gram15_run0 : Option (Grid 12) := box12117_1_gram15_run0Rows.map Grid.ofRows
private theorem box12117_1_gram15_run0_eq : (box12117_1_gram14_left.bind (run row12117Orientation.signs 11 0x421021b7b19491749172427174b9729692b542b5b495)) = box12117_1_gram15_run0 := by decide +kernel

private theorem box12117_1_gram15_run : box12117_1_gram14_left.bind (run row12117Orientation.signs 11 0x421021b7b19491749172427174b9729692b542b5b495) = box12117_1_gram15_run0 :=
  box12117_1_gram15_run0_eq

def box12117_1_gram15 : Tree 12 := .close 11 0x421021b7b19491749172427174b9729692b542b5b495
private theorem box12117_1_gram15_checked : box12117_1_gram15.checkToFrom row12117Orientation.signs (fun _ => false) box12117_1_gram14_left = true :=
  Tree.checkToFrom_close_eq box12117_1_gram15_run (by decide +kernel)

private def box12117_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_1_gram14_right.bind (run row12117Orientation.signs 7 0x918484958465869575b965b97596))).map Grid.toRows)
private def box12117_1_gram16_run0 : Option (Grid 12) := box12117_1_gram16_run0Rows.map Grid.ofRows
private theorem box12117_1_gram16_run0_eq : (box12117_1_gram14_right.bind (run row12117Orientation.signs 7 0x918484958465869575b965b97596)) = box12117_1_gram16_run0 := by decide +kernel

private theorem box12117_1_gram16_run : box12117_1_gram14_right.bind (run row12117Orientation.signs 7 0x918484958465869575b965b97596) = box12117_1_gram16_run0 :=
  box12117_1_gram16_run0_eq

private def box12117_1_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_1_gram16_run0 0 0 5 11 (-124878236542918) false).map Grid.toRows)
private def box12117_1_gram16_left : Option (Grid 12) := box12117_1_gram16_leftRows.map Grid.ofRows
private theorem box12117_1_gram16_left_eq : splitChild? row12117Orientation.signs box12117_1_gram16_run0 0 0 5 11 (-124878236542918) false = box12117_1_gram16_left := by decide +kernel

private def box12117_1_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_1_gram16_run0 0 0 5 11 (-124878236542918) true).map Grid.toRows)
private def box12117_1_gram16_right : Option (Grid 12) := box12117_1_gram16_rightRows.map Grid.ofRows
private theorem box12117_1_gram16_right_eq : splitChild? row12117Orientation.signs box12117_1_gram16_run0 0 0 5 11 (-124878236542918) true = box12117_1_gram16_right := by decide +kernel

private def box12117_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_1_gram16_left.bind (run row12117Orientation.signs 18 0xb1949174b1729172213074b932b8b1a8a1977296a9b5a8b5a7b592b582b5b8a5b4a5b495))).map Grid.toRows)
private def box12117_1_gram17_run0 : Option (Grid 12) := box12117_1_gram17_run0Rows.map Grid.ofRows
private theorem box12117_1_gram17_run0_eq : (box12117_1_gram16_left.bind (run row12117Orientation.signs 18 0xb1949174b1729172213074b932b8b1a8a1977296a9b5a8b5a7b592b582b5b8a5b4a5b495)) = box12117_1_gram17_run0 := by decide +kernel

private theorem box12117_1_gram17_run : box12117_1_gram16_left.bind (run row12117Orientation.signs 18 0xb1949174b1729172213074b932b8b1a8a1977296a9b5a8b5a7b592b582b5b8a5b4a5b495) = box12117_1_gram17_run0 :=
  box12117_1_gram17_run0_eq

def box12117_1_gram17 : Tree 12 := .close 18 0xb1949174b1729172213074b932b8b1a8a1977296a9b5a8b5a7b592b582b5b8a5b4a5b495
private theorem box12117_1_gram17_checked : box12117_1_gram17.checkToFrom row12117Orientation.signs (fun _ => false) box12117_1_gram16_left = true :=
  Tree.checkToFrom_close_eq box12117_1_gram17_run (by decide +kernel)

private def box12117_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_1_gram16_right.bind (run row12117Orientation.signs 31 0x704343727462406264526542703272b1427142512130321064b9b1a821b7a197519742a6a2b5b1a491a451a46054a7b8a2b8a197a187a9b5a8b5a7b5b4a5))).map Grid.toRows)
private def box12117_1_gram18_run0 : Option (Grid 12) := box12117_1_gram18_run0Rows.map Grid.ofRows
private theorem box12117_1_gram18_run0_eq : (box12117_1_gram16_right.bind (run row12117Orientation.signs 31 0x704343727462406264526542703272b1427142512130321064b9b1a821b7a197519742a6a2b5b1a491a451a46054a7b8a2b8a197a187a9b5a8b5a7b5b4a5)) = box12117_1_gram18_run0 := by decide +kernel

private theorem box12117_1_gram18_run : box12117_1_gram16_right.bind (run row12117Orientation.signs 31 0x704343727462406264526542703272b1427142512130321064b9b1a821b7a197519742a6a2b5b1a491a451a46054a7b8a2b8a197a187a9b5a8b5a7b5b4a5) = box12117_1_gram18_run0 :=
  box12117_1_gram18_run0_eq

def box12117_1_gram18 : Tree 12 := .close 31 0x704343727462406264526542703272b1427142512130321064b9b1a821b7a197519742a6a2b5b1a491a451a46054a7b8a2b8a197a187a9b5a8b5a7b5b4a5
private theorem box12117_1_gram18_checked : box12117_1_gram18.checkToFrom row12117Orientation.signs (fun _ => false) box12117_1_gram16_right = true :=
  Tree.checkToFrom_close_eq box12117_1_gram18_run (by decide +kernel)

def box12117_1_gram16 : Tree 12 := .split 7 0x918484958465869575b965b97596 5 11 (-124878236542918) box12117_1_gram17 box12117_1_gram18
private theorem box12117_1_gram16_checked : box12117_1_gram16.checkToFrom row12117Orientation.signs (fun _ => false) box12117_1_gram14_right = true :=
  Tree.checkToFrom_split_eq box12117_1_gram16_run box12117_1_gram16_left_eq box12117_1_gram16_right_eq box12117_1_gram17_checked box12117_1_gram18_checked

def box12117_1_gram14 : Tree 12 := .split 2 0x43104031 5 9 (-85872992000668) box12117_1_gram15 box12117_1_gram16
private theorem box12117_1_gram14_checked : box12117_1_gram14.checkToFrom row12117Orientation.signs (fun _ => false) box12117_1_gram12_right = true :=
  Tree.checkToFrom_split_eq box12117_1_gram14_run box12117_1_gram14_left_eq box12117_1_gram14_right_eq box12117_1_gram15_checked box12117_1_gram16_checked

def box12117_1_gram12 : Tree 12 := .split 10 0x54bab59672967285437175b965b974b992b5b495 5 11 (-140152728494826) box12117_1_gram13 box12117_1_gram14
private theorem box12117_1_gram12_checked : box12117_1_gram12.checkToFrom row12117Orientation.signs (fun _ => false) box12117_1_gram11_left = true :=
  Tree.checkToFrom_split_eq box12117_1_gram12_run box12117_1_gram12_left_eq box12117_1_gram12_right_eq box12117_1_gram13_checked box12117_1_gram14_checked

private def box12117_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_1_gram11_right.bind (run row12117Orientation.signs 2 0x75b97596))).map Grid.toRows)
private def box12117_1_gram19_run0 : Option (Grid 12) := box12117_1_gram19_run0Rows.map Grid.ofRows
private theorem box12117_1_gram19_run0_eq : (box12117_1_gram11_right.bind (run row12117Orientation.signs 2 0x75b97596)) = box12117_1_gram19_run0 := by decide +kernel

private theorem box12117_1_gram19_run : box12117_1_gram11_right.bind (run row12117Orientation.signs 2 0x75b97596) = box12117_1_gram19_run0 :=
  box12117_1_gram19_run0_eq

private def box12117_1_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_1_gram19_run0 0 0 5 11 (-143461553089946) false).map Grid.toRows)
private def box12117_1_gram19_left : Option (Grid 12) := box12117_1_gram19_leftRows.map Grid.ofRows
private theorem box12117_1_gram19_left_eq : splitChild? row12117Orientation.signs box12117_1_gram19_run0 0 0 5 11 (-143461553089946) false = box12117_1_gram19_left := by decide +kernel

private def box12117_1_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_1_gram19_run0 0 0 5 11 (-143461553089946) true).map Grid.toRows)
private def box12117_1_gram19_right : Option (Grid 12) := box12117_1_gram19_rightRows.map Grid.ofRows
private theorem box12117_1_gram19_right_eq : splitChild? row12117Orientation.signs box12117_1_gram19_run0 0 0 5 11 (-143461553089946) true = box12117_1_gram19_right := by decide +kernel

private def box12117_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_1_gram19_left.bind (run row12117Orientation.signs 1 0xb8a5))).map Grid.toRows)
private def box12117_1_gram20_run0 : Option (Grid 12) := box12117_1_gram20_run0Rows.map Grid.ofRows
private theorem box12117_1_gram20_run0_eq : (box12117_1_gram19_left.bind (run row12117Orientation.signs 1 0xb8a5)) = box12117_1_gram20_run0 := by decide +kernel

private theorem box12117_1_gram20_run : box12117_1_gram19_left.bind (run row12117Orientation.signs 1 0xb8a5) = box12117_1_gram20_run0 :=
  box12117_1_gram20_run0_eq

def box12117_1_gram20 : Tree 12 := .close 1 0xb8a5
private theorem box12117_1_gram20_checked : box12117_1_gram20.checkToFrom row12117Orientation.signs (fun _ => false) box12117_1_gram19_left = true :=
  Tree.checkToFrom_close_eq box12117_1_gram20_run (by decide +kernel)

private theorem box12117_1_gram21_run : box12117_1_gram19_right.bind (run row12117Orientation.signs 0 0x0) = box12117_1_gram19_right :=
  run_from_zero row12117Orientation.signs 0 box12117_1_gram19_right

private def box12117_1_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_1_gram19_right 0 0 5 9 (-38411486819983) false).map Grid.toRows)
private def box12117_1_gram21_left : Option (Grid 12) := box12117_1_gram21_leftRows.map Grid.ofRows
private theorem box12117_1_gram21_left_eq : splitChild? row12117Orientation.signs box12117_1_gram19_right 0 0 5 9 (-38411486819983) false = box12117_1_gram21_left := by decide +kernel

private def box12117_1_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_1_gram19_right 0 0 5 9 (-38411486819983) true).map Grid.toRows)
private def box12117_1_gram21_right : Option (Grid 12) := box12117_1_gram21_rightRows.map Grid.ofRows
private theorem box12117_1_gram21_right_eq : splitChild? row12117Orientation.signs box12117_1_gram19_right 0 0 5 9 (-38411486819983) true = box12117_1_gram21_right := by decide +kernel

private def box12117_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_1_gram21_left.bind (run row12117Orientation.signs 29 0x409590859064506460544031431040655062605450624031431060545062403143106054506240314310605440314371749554ba65b97596b495))).map Grid.toRows)
private def box12117_1_gram22_run0 : Option (Grid 12) := box12117_1_gram22_run0Rows.map Grid.ofRows
private theorem box12117_1_gram22_run0_eq : (box12117_1_gram21_left.bind (run row12117Orientation.signs 29 0x409590859064506460544031431040655062605450624031431060545062403143106054506240314310605440314371749554ba65b97596b495)) = box12117_1_gram22_run0 := by decide +kernel

private theorem box12117_1_gram22_run : box12117_1_gram21_left.bind (run row12117Orientation.signs 29 0x409590859064506460544031431040655062605450624031431060545062403143106054506240314310605440314371749554ba65b97596b495) = box12117_1_gram22_run0 :=
  box12117_1_gram22_run0_eq

def box12117_1_gram22 : Tree 12 := .close 29 0x409590859064506460544031431040655062605450624031431060545062403143106054506240314310605440314371749554ba65b97596b495
private theorem box12117_1_gram22_checked : box12117_1_gram22.checkToFrom row12117Orientation.signs (fun _ => false) box12117_1_gram21_left = true :=
  Tree.checkToFrom_close_eq box12117_1_gram22_run (by decide +kernel)

private def box12117_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_1_gram21_right.bind (run row12117Orientation.signs 24 0x74307410431040b84098b076b08590857084906450646054403143104371403184977495437175b965b9b49584957495))).map Grid.toRows)
private def box12117_1_gram23_run0 : Option (Grid 12) := box12117_1_gram23_run0Rows.map Grid.ofRows
private theorem box12117_1_gram23_run0_eq : (box12117_1_gram21_right.bind (run row12117Orientation.signs 24 0x74307410431040b84098b076b08590857084906450646054403143104371403184977495437175b965b9b49584957495)) = box12117_1_gram23_run0 := by decide +kernel

private theorem box12117_1_gram23_run : box12117_1_gram21_right.bind (run row12117Orientation.signs 24 0x74307410431040b84098b076b08590857084906450646054403143104371403184977495437175b965b9b49584957495) = box12117_1_gram23_run0 :=
  box12117_1_gram23_run0_eq

def box12117_1_gram23 : Tree 12 := .close 24 0x74307410431040b84098b076b08590857084906450646054403143104371403184977495437175b965b9b49584957495
private theorem box12117_1_gram23_checked : box12117_1_gram23.checkToFrom row12117Orientation.signs (fun _ => false) box12117_1_gram21_right = true :=
  Tree.checkToFrom_close_eq box12117_1_gram23_run (by decide +kernel)

def box12117_1_gram21 : Tree 12 := .split 0 0x0 5 9 (-38411486819983) box12117_1_gram22 box12117_1_gram23
private theorem box12117_1_gram21_checked : box12117_1_gram21.checkToFrom row12117Orientation.signs (fun _ => false) box12117_1_gram19_right = true :=
  Tree.checkToFrom_split_eq box12117_1_gram21_run box12117_1_gram21_left_eq box12117_1_gram21_right_eq box12117_1_gram22_checked box12117_1_gram23_checked

def box12117_1_gram19 : Tree 12 := .split 2 0x75b97596 5 11 (-143461553089946) box12117_1_gram20 box12117_1_gram21
private theorem box12117_1_gram19_checked : box12117_1_gram19.checkToFrom row12117Orientation.signs (fun _ => false) box12117_1_gram11_right = true :=
  Tree.checkToFrom_split_eq box12117_1_gram19_run box12117_1_gram19_left_eq box12117_1_gram19_right_eq box12117_1_gram20_checked box12117_1_gram21_checked

def box12117_1_gram11 : Tree 12 := .split 6 0x82b554bab5a8a8b5b8a5b495 5 9 (-62142239410325) box12117_1_gram12 box12117_1_gram19
private theorem box12117_1_gram11_checked : box12117_1_gram11.checkToFrom row12117Orientation.signs (fun _ => false) box12117_1_gram10_left = true :=
  Tree.checkToFrom_split_eq box12117_1_gram11_run box12117_1_gram11_left_eq box12117_1_gram11_right_eq box12117_1_gram12_checked box12117_1_gram19_checked

private theorem box12117_1_gram24_run : box12117_1_gram10_right.bind (run row12117Orientation.signs 0 0x0) = box12117_1_gram10_right :=
  run_from_zero row12117Orientation.signs 0 box12117_1_gram10_right

private def box12117_1_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_1_gram10_right 0 0 5 9 (-62142239410325) false).map Grid.toRows)
private def box12117_1_gram24_left : Option (Grid 12) := box12117_1_gram24_leftRows.map Grid.ofRows
private theorem box12117_1_gram24_left_eq : splitChild? row12117Orientation.signs box12117_1_gram10_right 0 0 5 9 (-62142239410325) false = box12117_1_gram24_left := by decide +kernel

private def box12117_1_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_1_gram10_right 0 0 5 9 (-62142239410325) true).map Grid.toRows)
private def box12117_1_gram24_right : Option (Grid 12) := box12117_1_gram24_rightRows.map Grid.ofRows
private theorem box12117_1_gram24_right_eq : splitChild? row12117Orientation.signs box12117_1_gram10_right 0 0 5 9 (-62142239410325) true = box12117_1_gram24_right := by decide +kernel

private theorem box12117_1_gram25_run : box12117_1_gram24_left.bind (run row12117Orientation.signs 0 0x0) = box12117_1_gram24_left :=
  run_from_zero row12117Orientation.signs 0 box12117_1_gram24_left

private def box12117_1_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_1_gram24_left 0 0 5 11 (-62142239410325) false).map Grid.toRows)
private def box12117_1_gram25_left : Option (Grid 12) := box12117_1_gram25_leftRows.map Grid.ofRows
private theorem box12117_1_gram25_left_eq : splitChild? row12117Orientation.signs box12117_1_gram24_left 0 0 5 11 (-62142239410325) false = box12117_1_gram25_left := by decide +kernel

private def box12117_1_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_1_gram24_left 0 0 5 11 (-62142239410325) true).map Grid.toRows)
private def box12117_1_gram25_right : Option (Grid 12) := box12117_1_gram25_rightRows.map Grid.ofRows
private theorem box12117_1_gram25_right_eq : splitChild? row12117Orientation.signs box12117_1_gram24_left 0 0 5 11 (-62142239410325) true = box12117_1_gram25_right := by decide +kernel

private def box12117_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_1_gram25_left.bind (run row12117Orientation.signs 1 0xb495))).map Grid.toRows)
private def box12117_1_gram26_run0 : Option (Grid 12) := box12117_1_gram26_run0Rows.map Grid.ofRows
private theorem box12117_1_gram26_run0_eq : (box12117_1_gram25_left.bind (run row12117Orientation.signs 1 0xb495)) = box12117_1_gram26_run0 := by decide +kernel

private theorem box12117_1_gram26_run : box12117_1_gram25_left.bind (run row12117Orientation.signs 1 0xb495) = box12117_1_gram26_run0 :=
  box12117_1_gram26_run0_eq

private def box12117_1_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_1_gram26_run0 0 0 5 9 (-85872992000668) false).map Grid.toRows)
private def box12117_1_gram26_left : Option (Grid 12) := box12117_1_gram26_leftRows.map Grid.ofRows
private theorem box12117_1_gram26_left_eq : splitChild? row12117Orientation.signs box12117_1_gram26_run0 0 0 5 9 (-85872992000668) false = box12117_1_gram26_left := by decide +kernel

private def box12117_1_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_1_gram26_run0 0 0 5 9 (-85872992000668) true).map Grid.toRows)
private def box12117_1_gram26_right : Option (Grid 12) := box12117_1_gram26_rightRows.map Grid.ofRows
private theorem box12117_1_gram26_right_eq : splitChild? row12117Orientation.signs box12117_1_gram26_run0 0 0 5 9 (-85872992000668) true = box12117_1_gram26_right := by decide +kernel

private theorem box12117_1_gram27_run : box12117_1_gram26_left.bind (run row12117Orientation.signs 0 0x0) = box12117_1_gram26_left :=
  run_from_zero row12117Orientation.signs 0 box12117_1_gram26_left

private def box12117_1_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_1_gram26_left 0 0 5 11 (-85872992000668) false).map Grid.toRows)
private def box12117_1_gram27_left : Option (Grid 12) := box12117_1_gram27_leftRows.map Grid.ofRows
private theorem box12117_1_gram27_left_eq : splitChild? row12117Orientation.signs box12117_1_gram26_left 0 0 5 11 (-85872992000668) false = box12117_1_gram27_left := by decide +kernel

private def box12117_1_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_1_gram26_left 0 0 5 11 (-85872992000668) true).map Grid.toRows)
private def box12117_1_gram27_right : Option (Grid 12) := box12117_1_gram27_rightRows.map Grid.ofRows
private theorem box12117_1_gram27_right_eq : splitChild? row12117Orientation.signs box12117_1_gram26_left 0 0 5 11 (-85872992000668) true = box12117_1_gram27_right := by decide +kernel

private def box12117_1_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_1_gram27_left.bind (run row12117Orientation.signs 4 0x72b554ba75b9b495))).map Grid.toRows)
private def box12117_1_gram28_run0 : Option (Grid 12) := box12117_1_gram28_run0Rows.map Grid.ofRows
private theorem box12117_1_gram28_run0_eq : (box12117_1_gram27_left.bind (run row12117Orientation.signs 4 0x72b554ba75b9b495)) = box12117_1_gram28_run0 := by decide +kernel

private theorem box12117_1_gram28_run : box12117_1_gram27_left.bind (run row12117Orientation.signs 4 0x72b554ba75b9b495) = box12117_1_gram28_run0 :=
  box12117_1_gram28_run0_eq

private def box12117_1_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_1_gram28_run0 0 0 5 9 (-97738368295839) false).map Grid.toRows)
private def box12117_1_gram28_left : Option (Grid 12) := box12117_1_gram28_leftRows.map Grid.ofRows
private theorem box12117_1_gram28_left_eq : splitChild? row12117Orientation.signs box12117_1_gram28_run0 0 0 5 9 (-97738368295839) false = box12117_1_gram28_left := by decide +kernel

private def box12117_1_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_1_gram28_run0 0 0 5 9 (-97738368295839) true).map Grid.toRows)
private def box12117_1_gram28_right : Option (Grid 12) := box12117_1_gram28_rightRows.map Grid.ofRows
private theorem box12117_1_gram28_right_eq : splitChild? row12117Orientation.signs box12117_1_gram28_run0 0 0 5 9 (-97738368295839) true = box12117_1_gram28_right := by decide +kernel

private def box12117_1_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_1_gram28_left.bind (run row12117Orientation.signs 7 0x31202197917474b9729692b5b495))).map Grid.toRows)
private def box12117_1_gram29_run0 : Option (Grid 12) := box12117_1_gram29_run0Rows.map Grid.ofRows
private theorem box12117_1_gram29_run0_eq : (box12117_1_gram28_left.bind (run row12117Orientation.signs 7 0x31202197917474b9729692b5b495)) = box12117_1_gram29_run0 := by decide +kernel

private theorem box12117_1_gram29_run : box12117_1_gram28_left.bind (run row12117Orientation.signs 7 0x31202197917474b9729692b5b495) = box12117_1_gram29_run0 :=
  box12117_1_gram29_run0_eq

def box12117_1_gram29 : Tree 12 := .close 7 0x31202197917474b9729692b5b495
private theorem box12117_1_gram29_checked : box12117_1_gram29.checkToFrom row12117Orientation.signs (fun _ => false) box12117_1_gram28_left = true :=
  Tree.checkToFrom_close_eq box12117_1_gram29_run (by decide +kernel)

private def box12117_1_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_1_gram28_right.bind (run row12117Orientation.signs 3 0x605465b97596))).map Grid.toRows)
private def box12117_1_gram30_run0 : Option (Grid 12) := box12117_1_gram30_run0Rows.map Grid.ofRows
private theorem box12117_1_gram30_run0_eq : (box12117_1_gram28_right.bind (run row12117Orientation.signs 3 0x605465b97596)) = box12117_1_gram30_run0 := by decide +kernel

private theorem box12117_1_gram30_run : box12117_1_gram28_right.bind (run row12117Orientation.signs 3 0x605465b97596) = box12117_1_gram30_run0 :=
  box12117_1_gram30_run0_eq

private def box12117_1_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_1_gram30_run0 0 0 5 11 (-97738368295839) false).map Grid.toRows)
private def box12117_1_gram30_left : Option (Grid 12) := box12117_1_gram30_leftRows.map Grid.ofRows
private theorem box12117_1_gram30_left_eq : splitChild? row12117Orientation.signs box12117_1_gram30_run0 0 0 5 11 (-97738368295839) false = box12117_1_gram30_left := by decide +kernel

private def box12117_1_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_1_gram30_run0 0 0 5 11 (-97738368295839) true).map Grid.toRows)
private def box12117_1_gram30_right : Option (Grid 12) := box12117_1_gram30_rightRows.map Grid.ofRows
private theorem box12117_1_gram30_right_eq : splitChild? row12117Orientation.signs box12117_1_gram30_run0 0 0 5 11 (-97738368295839) true = box12117_1_gram30_right := by decide +kernel

private def box12117_1_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_1_gram30_left.bind (run row12117Orientation.signs 8 0x312021b7b1a4a1977296a9b5a7b592b5))).map Grid.toRows)
private def box12117_1_gram31_run0 : Option (Grid 12) := box12117_1_gram31_run0Rows.map Grid.ofRows
private theorem box12117_1_gram31_run0_eq : (box12117_1_gram30_left.bind (run row12117Orientation.signs 8 0x312021b7b1a4a1977296a9b5a7b592b5)) = box12117_1_gram31_run0 := by decide +kernel

private theorem box12117_1_gram31_run : box12117_1_gram30_left.bind (run row12117Orientation.signs 8 0x312021b7b1a4a1977296a9b5a7b592b5) = box12117_1_gram31_run0 :=
  box12117_1_gram31_run0_eq

def box12117_1_gram31 : Tree 12 := .close 8 0x312021b7b1a4a1977296a9b5a7b592b5
private theorem box12117_1_gram31_checked : box12117_1_gram31.checkToFrom row12117Orientation.signs (fun _ => false) box12117_1_gram30_left = true :=
  Tree.checkToFrom_close_eq box12117_1_gram31_run (by decide +kernel)

private def box12117_1_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_1_gram30_right.bind (run row12117Orientation.signs 13 0x541051985197406591a45183506275b965b953b8a197a796a9b5))).map Grid.toRows)
private def box12117_1_gram32_run0 : Option (Grid 12) := box12117_1_gram32_run0Rows.map Grid.ofRows
private theorem box12117_1_gram32_run0_eq : (box12117_1_gram30_right.bind (run row12117Orientation.signs 13 0x541051985197406591a45183506275b965b953b8a197a796a9b5)) = box12117_1_gram32_run0 := by decide +kernel

private theorem box12117_1_gram32_run : box12117_1_gram30_right.bind (run row12117Orientation.signs 13 0x541051985197406591a45183506275b965b953b8a197a796a9b5) = box12117_1_gram32_run0 :=
  box12117_1_gram32_run0_eq

def box12117_1_gram32 : Tree 12 := .close 13 0x541051985197406591a45183506275b965b953b8a197a796a9b5
private theorem box12117_1_gram32_checked : box12117_1_gram32.checkToFrom row12117Orientation.signs (fun _ => false) box12117_1_gram30_right = true :=
  Tree.checkToFrom_close_eq box12117_1_gram32_run (by decide +kernel)

def box12117_1_gram30 : Tree 12 := .split 3 0x605465b97596 5 11 (-97738368295839) box12117_1_gram31 box12117_1_gram32
private theorem box12117_1_gram30_checked : box12117_1_gram30.checkToFrom row12117Orientation.signs (fun _ => false) box12117_1_gram28_right = true :=
  Tree.checkToFrom_split_eq box12117_1_gram30_run box12117_1_gram30_left_eq box12117_1_gram30_right_eq box12117_1_gram31_checked box12117_1_gram32_checked

def box12117_1_gram28 : Tree 12 := .split 4 0x72b554ba75b9b495 5 9 (-97738368295839) box12117_1_gram29 box12117_1_gram30
private theorem box12117_1_gram28_checked : box12117_1_gram28.checkToFrom row12117Orientation.signs (fun _ => false) box12117_1_gram27_left = true :=
  Tree.checkToFrom_split_eq box12117_1_gram28_run box12117_1_gram28_left_eq box12117_1_gram28_right_eq box12117_1_gram29_checked box12117_1_gram30_checked

private def box12117_1_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_1_gram27_right.bind (run row12117Orientation.signs 8 0x75b942a67596a2b565b9a2b8a8b582b5))).map Grid.toRows)
private def box12117_1_gram33_run0 : Option (Grid 12) := box12117_1_gram33_run0Rows.map Grid.ofRows
private theorem box12117_1_gram33_run0_eq : (box12117_1_gram27_right.bind (run row12117Orientation.signs 8 0x75b942a67596a2b565b9a2b8a8b582b5)) = box12117_1_gram33_run0 := by decide +kernel

private theorem box12117_1_gram33_run : box12117_1_gram27_right.bind (run row12117Orientation.signs 8 0x75b942a67596a2b565b9a2b8a8b582b5) = box12117_1_gram33_run0 :=
  box12117_1_gram33_run0_eq

private def box12117_1_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_1_gram33_run0 0 0 5 11 (-74007615705497) false).map Grid.toRows)
private def box12117_1_gram33_left : Option (Grid 12) := box12117_1_gram33_leftRows.map Grid.ofRows
private theorem box12117_1_gram33_left_eq : splitChild? row12117Orientation.signs box12117_1_gram33_run0 0 0 5 11 (-74007615705497) false = box12117_1_gram33_left := by decide +kernel

private def box12117_1_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_1_gram33_run0 0 0 5 11 (-74007615705497) true).map Grid.toRows)
private def box12117_1_gram33_right : Option (Grid 12) := box12117_1_gram33_rightRows.map Grid.ofRows
private theorem box12117_1_gram33_right_eq : splitChild? row12117Orientation.signs box12117_1_gram33_run0 0 0 5 11 (-74007615705497) true = box12117_1_gram33_right := by decide +kernel

private def box12117_1_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_1_gram33_left.bind (run row12117Orientation.signs 17 0xb15251424251b1a8519851b7a19742b5b1a491a451a454ba75b9a197a9b5a7b5b495))).map Grid.toRows)
private def box12117_1_gram34_run0 : Option (Grid 12) := box12117_1_gram34_run0Rows.map Grid.ofRows
private theorem box12117_1_gram34_run0_eq : (box12117_1_gram33_left.bind (run row12117Orientation.signs 17 0xb15251424251b1a8519851b7a19742b5b1a491a451a454ba75b9a197a9b5a7b5b495)) = box12117_1_gram34_run0 := by decide +kernel

private theorem box12117_1_gram34_run : box12117_1_gram33_left.bind (run row12117Orientation.signs 17 0xb15251424251b1a8519851b7a19742b5b1a491a451a454ba75b9a197a9b5a7b5b495) = box12117_1_gram34_run0 :=
  box12117_1_gram34_run0_eq

def box12117_1_gram34 : Tree 12 := .close 17 0xb15251424251b1a8519851b7a19742b5b1a491a451a454ba75b9a197a9b5a7b5b495
private theorem box12117_1_gram34_checked : box12117_1_gram34.checkToFrom row12117Orientation.signs (fun _ => false) box12117_1_gram33_left = true :=
  Tree.checkToFrom_close_eq box12117_1_gram34_run (by decide +kernel)

private def box12117_1_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_1_gram33_right.bind (run row12117Orientation.signs 13 0x9721213032102197927672b5926591a475b965b9a197a9b5a7b5))).map Grid.toRows)
private def box12117_1_gram35_run0 : Option (Grid 12) := box12117_1_gram35_run0Rows.map Grid.ofRows
private theorem box12117_1_gram35_run0_eq : (box12117_1_gram33_right.bind (run row12117Orientation.signs 13 0x9721213032102197927672b5926591a475b965b9a197a9b5a7b5)) = box12117_1_gram35_run0 := by decide +kernel

private theorem box12117_1_gram35_run : box12117_1_gram33_right.bind (run row12117Orientation.signs 13 0x9721213032102197927672b5926591a475b965b9a197a9b5a7b5) = box12117_1_gram35_run0 :=
  box12117_1_gram35_run0_eq

def box12117_1_gram35 : Tree 12 := .close 13 0x9721213032102197927672b5926591a475b965b9a197a9b5a7b5
private theorem box12117_1_gram35_checked : box12117_1_gram35.checkToFrom row12117Orientation.signs (fun _ => false) box12117_1_gram33_right = true :=
  Tree.checkToFrom_close_eq box12117_1_gram35_run (by decide +kernel)

def box12117_1_gram33 : Tree 12 := .split 8 0x75b942a67596a2b565b9a2b8a8b582b5 5 11 (-74007615705497) box12117_1_gram34 box12117_1_gram35
private theorem box12117_1_gram33_checked : box12117_1_gram33.checkToFrom row12117Orientation.signs (fun _ => false) box12117_1_gram27_right = true :=
  Tree.checkToFrom_split_eq box12117_1_gram33_run box12117_1_gram33_left_eq box12117_1_gram33_right_eq box12117_1_gram34_checked box12117_1_gram35_checked

def box12117_1_gram27 : Tree 12 := .split 0 0x0 5 11 (-85872992000668) box12117_1_gram28 box12117_1_gram33
private theorem box12117_1_gram27_checked : box12117_1_gram27.checkToFrom row12117Orientation.signs (fun _ => false) box12117_1_gram26_left = true :=
  Tree.checkToFrom_split_eq box12117_1_gram27_run box12117_1_gram27_left_eq box12117_1_gram27_right_eq box12117_1_gram28_checked box12117_1_gram33_checked

private def box12117_1_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_1_gram26_right.bind (run row12117Orientation.signs 1 0x7596))).map Grid.toRows)
private def box12117_1_gram36_run0 : Option (Grid 12) := box12117_1_gram36_run0Rows.map Grid.ofRows
private theorem box12117_1_gram36_run0_eq : (box12117_1_gram26_right.bind (run row12117Orientation.signs 1 0x7596)) = box12117_1_gram36_run0 := by decide +kernel

private theorem box12117_1_gram36_run : box12117_1_gram26_right.bind (run row12117Orientation.signs 1 0x7596) = box12117_1_gram36_run0 :=
  box12117_1_gram36_run0_eq

private def box12117_1_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_1_gram36_run0 0 0 5 11 (-85872992000668) false).map Grid.toRows)
private def box12117_1_gram36_left : Option (Grid 12) := box12117_1_gram36_leftRows.map Grid.ofRows
private theorem box12117_1_gram36_left_eq : splitChild? row12117Orientation.signs box12117_1_gram36_run0 0 0 5 11 (-85872992000668) false = box12117_1_gram36_left := by decide +kernel

private def box12117_1_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_1_gram36_run0 0 0 5 11 (-85872992000668) true).map Grid.toRows)
private def box12117_1_gram36_right : Option (Grid 12) := box12117_1_gram36_rightRows.map Grid.ofRows
private theorem box12117_1_gram36_right_eq : splitChild? row12117Orientation.signs box12117_1_gram36_run0 0 0 5 11 (-85872992000668) true = box12117_1_gram36_right := by decide +kernel

private def box12117_1_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_1_gram36_left.bind (run row12117Orientation.signs 4 0xa7b554ba75b9b495))).map Grid.toRows)
private def box12117_1_gram37_run0 : Option (Grid 12) := box12117_1_gram37_run0Rows.map Grid.ofRows
private theorem box12117_1_gram37_run0_eq : (box12117_1_gram36_left.bind (run row12117Orientation.signs 4 0xa7b554ba75b9b495)) = box12117_1_gram37_run0 := by decide +kernel

private theorem box12117_1_gram37_run : box12117_1_gram36_left.bind (run row12117Orientation.signs 4 0xa7b554ba75b9b495) = box12117_1_gram37_run0 :=
  box12117_1_gram37_run0_eq

private def box12117_1_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_1_gram37_run0 0 0 5 9 (-74007615705497) false).map Grid.toRows)
private def box12117_1_gram37_left : Option (Grid 12) := box12117_1_gram37_leftRows.map Grid.ofRows
private theorem box12117_1_gram37_left_eq : splitChild? row12117Orientation.signs box12117_1_gram37_run0 0 0 5 9 (-74007615705497) false = box12117_1_gram37_left := by decide +kernel

private def box12117_1_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_1_gram37_run0 0 0 5 9 (-74007615705497) true).map Grid.toRows)
private def box12117_1_gram37_right : Option (Grid 12) := box12117_1_gram37_rightRows.map Grid.ofRows
private theorem box12117_1_gram37_right_eq : splitChild? row12117Orientation.signs box12117_1_gram37_run0 0 0 5 9 (-74007615705497) true = box12117_1_gram37_right := by decide +kernel

private def box12117_1_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_1_gram37_left.bind (run row12117Orientation.signs 22 0x71b6b176b1a461a46194615251b8a1975197b495b1a491a451a454ba75b965b9a197a187a9b5a8b5b895b495))).map Grid.toRows)
private def box12117_1_gram38_run0 : Option (Grid 12) := box12117_1_gram38_run0Rows.map Grid.ofRows
private theorem box12117_1_gram38_run0_eq : (box12117_1_gram37_left.bind (run row12117Orientation.signs 22 0x71b6b176b1a461a46194615251b8a1975197b495b1a491a451a454ba75b965b9a197a187a9b5a8b5b895b495)) = box12117_1_gram38_run0 := by decide +kernel

private theorem box12117_1_gram38_run : box12117_1_gram37_left.bind (run row12117Orientation.signs 22 0x71b6b176b1a461a46194615251b8a1975197b495b1a491a451a454ba75b965b9a197a187a9b5a8b5b895b495) = box12117_1_gram38_run0 :=
  box12117_1_gram38_run0_eq

def box12117_1_gram38 : Tree 12 := .close 22 0x71b6b176b1a461a46194615251b8a1975197b495b1a491a451a454ba75b965b9a197a187a9b5a8b5b895b495
private theorem box12117_1_gram38_checked : box12117_1_gram38.checkToFrom row12117Orientation.signs (fun _ => false) box12117_1_gram37_left = true :=
  Tree.checkToFrom_close_eq box12117_1_gram38_run (by decide +kernel)

private def box12117_1_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_1_gram37_right.bind (run row12117Orientation.signs 19 0x541051985197406591a4605481735062a197a187a976a7b5605475b965b964b9a9b5a8b5b495))).map Grid.toRows)
private def box12117_1_gram39_run0 : Option (Grid 12) := box12117_1_gram39_run0Rows.map Grid.ofRows
private theorem box12117_1_gram39_run0_eq : (box12117_1_gram37_right.bind (run row12117Orientation.signs 19 0x541051985197406591a4605481735062a197a187a976a7b5605475b965b964b9a9b5a8b5b495)) = box12117_1_gram39_run0 := by decide +kernel

private theorem box12117_1_gram39_run : box12117_1_gram37_right.bind (run row12117Orientation.signs 19 0x541051985197406591a4605481735062a197a187a976a7b5605475b965b964b9a9b5a8b5b495) = box12117_1_gram39_run0 :=
  box12117_1_gram39_run0_eq

def box12117_1_gram39 : Tree 12 := .close 19 0x541051985197406591a4605481735062a197a187a976a7b5605475b965b964b9a9b5a8b5b495
private theorem box12117_1_gram39_checked : box12117_1_gram39.checkToFrom row12117Orientation.signs (fun _ => false) box12117_1_gram37_right = true :=
  Tree.checkToFrom_close_eq box12117_1_gram39_run (by decide +kernel)

def box12117_1_gram37 : Tree 12 := .split 4 0xa7b554ba75b9b495 5 9 (-74007615705497) box12117_1_gram38 box12117_1_gram39
private theorem box12117_1_gram37_checked : box12117_1_gram37.checkToFrom row12117Orientation.signs (fun _ => false) box12117_1_gram36_left = true :=
  Tree.checkToFrom_split_eq box12117_1_gram37_run box12117_1_gram37_left_eq box12117_1_gram37_right_eq box12117_1_gram38_checked box12117_1_gram39_checked

private def box12117_1_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_1_gram36_right.bind (run row12117Orientation.signs 32 0x51b851b7b1979175b1a491a451a4a194517353b281b2917221303210b1a8a1972197927682957295b1a491a4213032102197a18792767295a19487b3a7b8b387a9769276a7b572b58795729591759265517375b965b953b8a9b5a8b5b895))).map Grid.toRows)
private def box12117_1_gram40_run0 : Option (Grid 12) := box12117_1_gram40_run0Rows.map Grid.ofRows
private theorem box12117_1_gram40_run0_eq : (box12117_1_gram36_right.bind (run row12117Orientation.signs 32 0x51b851b7b1979175b1a491a451a4a194517353b281b2917221303210b1a8a1972197927682957295b1a491a4213032102197a18792767295a19487b3a7b8b387a9769276a7b572b58795729591759265517375b965b953b8a9b5a8b5b895)) = box12117_1_gram40_run0 := by decide +kernel

private def box12117_1_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_1_gram40_run0.bind (run row12117Orientation.signs 15 0x51b851b7b1979175b1a491a451a4a194517353b281b2917221303210b1a8))).map Grid.toRows)
private def box12117_1_gram40_run32 : Option (Grid 12) := box12117_1_gram40_run32Rows.map Grid.ofRows
private theorem box12117_1_gram40_run32_eq : (box12117_1_gram40_run0.bind (run row12117Orientation.signs 15 0x51b851b7b1979175b1a491a451a4a194517353b281b2917221303210b1a8)) = box12117_1_gram40_run32 := by decide +kernel

private theorem box12117_1_gram40_run : box12117_1_gram36_right.bind (run row12117Orientation.signs 47 0x51b851b7b1979175b1a491a451a4a194517353b281b2917221303210b1a8a1972197927682957295b1a491a4213032102197a18792767295a19487b3a7b8b387a9769276a7b572b58795729591759265517375b965b953b8a9b5a8b5b895) = box12117_1_gram40_run32 :=
  run_from_eq row12117Orientation.signs 32 15 0x51b851b7b1979175b1a491a451a4a194517353b281b2917221303210b1a8a1972197927682957295b1a491a4213032102197a18792767295a19487b3a7b8b387a9769276a7b572b58795729591759265517375b965b953b8a9b5a8b5b895 box12117_1_gram40_run0_eq (box12117_1_gram40_run32_eq)

def box12117_1_gram40 : Tree 12 := .close 47 0x51b851b7b1979175b1a491a451a4a194517353b281b2917221303210b1a8a1972197927682957295b1a491a4213032102197a18792767295a19487b3a7b8b387a9769276a7b572b58795729591759265517375b965b953b8a9b5a8b5b895
private theorem box12117_1_gram40_checked : box12117_1_gram40.checkToFrom row12117Orientation.signs (fun _ => false) box12117_1_gram36_right = true :=
  Tree.checkToFrom_close_eq box12117_1_gram40_run (by decide +kernel)

def box12117_1_gram36 : Tree 12 := .split 1 0x7596 5 11 (-85872992000668) box12117_1_gram37 box12117_1_gram40
private theorem box12117_1_gram36_checked : box12117_1_gram36.checkToFrom row12117Orientation.signs (fun _ => false) box12117_1_gram26_right = true :=
  Tree.checkToFrom_split_eq box12117_1_gram36_run box12117_1_gram36_left_eq box12117_1_gram36_right_eq box12117_1_gram37_checked box12117_1_gram40_checked

def box12117_1_gram26 : Tree 12 := .split 1 0xb495 5 9 (-85872992000668) box12117_1_gram27 box12117_1_gram36
private theorem box12117_1_gram26_checked : box12117_1_gram26.checkToFrom row12117Orientation.signs (fun _ => false) box12117_1_gram25_left = true :=
  Tree.checkToFrom_split_eq box12117_1_gram26_run box12117_1_gram26_left_eq box12117_1_gram26_right_eq box12117_1_gram27_checked box12117_1_gram36_checked

private def box12117_1_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_1_gram25_right.bind (run row12117Orientation.signs 18 0x92767295927672959276729592767295927672959276729575b97596928565b953b882b5))).map Grid.toRows)
private def box12117_1_gram41_run0 : Option (Grid 12) := box12117_1_gram41_run0Rows.map Grid.ofRows
private theorem box12117_1_gram41_run0_eq : (box12117_1_gram25_right.bind (run row12117Orientation.signs 18 0x92767295927672959276729592767295927672959276729575b97596928565b953b882b5)) = box12117_1_gram41_run0 := by decide +kernel

private theorem box12117_1_gram41_run : box12117_1_gram25_right.bind (run row12117Orientation.signs 18 0x92767295927672959276729592767295927672959276729575b97596928565b953b882b5) = box12117_1_gram41_run0 :=
  box12117_1_gram41_run0_eq

private def box12117_1_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_1_gram41_run0 0 0 5 9 (-85872992000668) false).map Grid.toRows)
private def box12117_1_gram41_left : Option (Grid 12) := box12117_1_gram41_leftRows.map Grid.ofRows
private theorem box12117_1_gram41_left_eq : splitChild? row12117Orientation.signs box12117_1_gram41_run0 0 0 5 9 (-85872992000668) false = box12117_1_gram41_left := by decide +kernel

private def box12117_1_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_1_gram41_run0 0 0 5 9 (-85872992000668) true).map Grid.toRows)
private def box12117_1_gram41_right : Option (Grid 12) := box12117_1_gram41_rightRows.map Grid.ofRows
private theorem box12117_1_gram41_right_eq : splitChild? row12117Orientation.signs box12117_1_gram41_run0 0 0 5 9 (-85872992000668) true = box12117_1_gram41_right := by decide +kernel

private def box12117_1_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_1_gram41_left.bind (run row12117Orientation.signs 32 0x75417431542143212130321021b5b194517353b242513210b197519791755183517353b281b22130321042b95497b1972197927672959175b194517353b2917221305120321075b921977296429692b5b495))).map Grid.toRows)
private def box12117_1_gram42_run0 : Option (Grid 12) := box12117_1_gram42_run0Rows.map Grid.ofRows
private theorem box12117_1_gram42_run0_eq : (box12117_1_gram41_left.bind (run row12117Orientation.signs 32 0x75417431542143212130321021b5b194517353b242513210b197519791755183517353b281b22130321042b95497b1972197927672959175b194517353b2917221305120321075b921977296429692b5b495)) = box12117_1_gram42_run0 := by decide +kernel

private def box12117_1_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_1_gram42_run0.bind (run row12117Orientation.signs 9 0x75417431542143212130321021b5b1945173))).map Grid.toRows)
private def box12117_1_gram42_run32 : Option (Grid 12) := box12117_1_gram42_run32Rows.map Grid.ofRows
private theorem box12117_1_gram42_run32_eq : (box12117_1_gram42_run0.bind (run row12117Orientation.signs 9 0x75417431542143212130321021b5b1945173)) = box12117_1_gram42_run32 := by decide +kernel

private theorem box12117_1_gram42_run : box12117_1_gram41_left.bind (run row12117Orientation.signs 41 0x75417431542143212130321021b5b194517353b242513210b197519791755183517353b281b22130321042b95497b1972197927672959175b194517353b2917221305120321075b921977296429692b5b495) = box12117_1_gram42_run32 :=
  run_from_eq row12117Orientation.signs 32 9 0x75417431542143212130321021b5b194517353b242513210b197519791755183517353b281b22130321042b95497b1972197927672959175b194517353b2917221305120321075b921977296429692b5b495 box12117_1_gram42_run0_eq (box12117_1_gram42_run32_eq)

def box12117_1_gram42 : Tree 12 := .close 41 0x75417431542143212130321021b5b194517353b242513210b197519791755183517353b281b22130321042b95497b1972197927672959175b194517353b2917221305120321075b921977296429692b5b495
private theorem box12117_1_gram42_checked : box12117_1_gram42.checkToFrom row12117Orientation.signs (fun _ => false) box12117_1_gram41_left = true :=
  Tree.checkToFrom_close_eq box12117_1_gram42_run (by decide +kernel)

private def box12117_1_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_1_gram41_right.bind (run row12117Orientation.signs 13 0x9273938293729271823172312130812032102197729692b59285))).map Grid.toRows)
private def box12117_1_gram43_run0 : Option (Grid 12) := box12117_1_gram43_run0Rows.map Grid.ofRows
private theorem box12117_1_gram43_run0_eq : (box12117_1_gram41_right.bind (run row12117Orientation.signs 13 0x9273938293729271823172312130812032102197729692b59285)) = box12117_1_gram43_run0 := by decide +kernel

private theorem box12117_1_gram43_run : box12117_1_gram41_right.bind (run row12117Orientation.signs 13 0x9273938293729271823172312130812032102197729692b59285) = box12117_1_gram43_run0 :=
  box12117_1_gram43_run0_eq

def box12117_1_gram43 : Tree 12 := .close 13 0x9273938293729271823172312130812032102197729692b59285
private theorem box12117_1_gram43_checked : box12117_1_gram43.checkToFrom row12117Orientation.signs (fun _ => false) box12117_1_gram41_right = true :=
  Tree.checkToFrom_close_eq box12117_1_gram43_run (by decide +kernel)

def box12117_1_gram41 : Tree 12 := .split 18 0x92767295927672959276729592767295927672959276729575b97596928565b953b882b5 5 9 (-85872992000668) box12117_1_gram42 box12117_1_gram43
private theorem box12117_1_gram41_checked : box12117_1_gram41.checkToFrom row12117Orientation.signs (fun _ => false) box12117_1_gram25_right = true :=
  Tree.checkToFrom_split_eq box12117_1_gram41_run box12117_1_gram41_left_eq box12117_1_gram41_right_eq box12117_1_gram42_checked box12117_1_gram43_checked

def box12117_1_gram25 : Tree 12 := .split 0 0x0 5 11 (-62142239410325) box12117_1_gram26 box12117_1_gram41
private theorem box12117_1_gram25_checked : box12117_1_gram25.checkToFrom row12117Orientation.signs (fun _ => false) box12117_1_gram24_left = true :=
  Tree.checkToFrom_split_eq box12117_1_gram25_run box12117_1_gram25_left_eq box12117_1_gram25_right_eq box12117_1_gram26_checked box12117_1_gram41_checked

private def box12117_1_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_1_gram24_right.bind (run row12117Orientation.signs 1 0x7596))).map Grid.toRows)
private def box12117_1_gram44_run0 : Option (Grid 12) := box12117_1_gram44_run0Rows.map Grid.ofRows
private theorem box12117_1_gram44_run0_eq : (box12117_1_gram24_right.bind (run row12117Orientation.signs 1 0x7596)) = box12117_1_gram44_run0 := by decide +kernel

private theorem box12117_1_gram44_run : box12117_1_gram24_right.bind (run row12117Orientation.signs 1 0x7596) = box12117_1_gram44_run0 :=
  box12117_1_gram44_run0_eq

private def box12117_1_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_1_gram44_run0 0 0 5 11 (-62142239410325) false).map Grid.toRows)
private def box12117_1_gram44_left : Option (Grid 12) := box12117_1_gram44_leftRows.map Grid.ofRows
private theorem box12117_1_gram44_left_eq : splitChild? row12117Orientation.signs box12117_1_gram44_run0 0 0 5 11 (-62142239410325) false = box12117_1_gram44_left := by decide +kernel

private def box12117_1_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_1_gram44_run0 0 0 5 11 (-62142239410325) true).map Grid.toRows)
private def box12117_1_gram44_right : Option (Grid 12) := box12117_1_gram44_rightRows.map Grid.ofRows
private theorem box12117_1_gram44_right_eq : splitChild? row12117Orientation.signs box12117_1_gram44_run0 0 0 5 11 (-62142239410325) true = box12117_1_gram44_right := by decide +kernel

private def box12117_1_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_1_gram44_left.bind (run row12117Orientation.signs 1 0xa8b5))).map Grid.toRows)
private def box12117_1_gram45_run0 : Option (Grid 12) := box12117_1_gram45_run0Rows.map Grid.ofRows
private theorem box12117_1_gram45_run0_eq : (box12117_1_gram44_left.bind (run row12117Orientation.signs 1 0xa8b5)) = box12117_1_gram45_run0 := by decide +kernel

private theorem box12117_1_gram45_run : box12117_1_gram44_left.bind (run row12117Orientation.signs 1 0xa8b5) = box12117_1_gram45_run0 :=
  box12117_1_gram45_run0_eq

private def box12117_1_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_1_gram45_run0 0 0 5 9 (-38411486819983) false).map Grid.toRows)
private def box12117_1_gram45_left : Option (Grid 12) := box12117_1_gram45_leftRows.map Grid.ofRows
private theorem box12117_1_gram45_left_eq : splitChild? row12117Orientation.signs box12117_1_gram45_run0 0 0 5 9 (-38411486819983) false = box12117_1_gram45_left := by decide +kernel

private def box12117_1_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_1_gram45_run0 0 0 5 9 (-38411486819983) true).map Grid.toRows)
private def box12117_1_gram45_right : Option (Grid 12) := box12117_1_gram45_rightRows.map Grid.ofRows
private theorem box12117_1_gram45_right_eq : splitChild? row12117Orientation.signs box12117_1_gram45_run0 0 0 5 9 (-38411486819983) true = box12117_1_gram45_right := by decide +kernel

private theorem box12117_1_gram46_run : box12117_1_gram45_left.bind (run row12117Orientation.signs 0 0x0) = box12117_1_gram45_left :=
  run_from_zero row12117Orientation.signs 0 box12117_1_gram45_left

private def box12117_1_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_1_gram45_left 0 0 5 11 (-85872992000668) false).map Grid.toRows)
private def box12117_1_gram46_left : Option (Grid 12) := box12117_1_gram46_leftRows.map Grid.ofRows
private theorem box12117_1_gram46_left_eq : splitChild? row12117Orientation.signs box12117_1_gram45_left 0 0 5 11 (-85872992000668) false = box12117_1_gram46_left := by decide +kernel

private def box12117_1_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12117Orientation.signs box12117_1_gram45_left 0 0 5 11 (-85872992000668) true).map Grid.toRows)
private def box12117_1_gram46_right : Option (Grid 12) := box12117_1_gram46_rightRows.map Grid.ofRows
private theorem box12117_1_gram46_right_eq : splitChild? row12117Orientation.signs box12117_1_gram45_left 0 0 5 11 (-85872992000668) true = box12117_1_gram46_right := by decide +kernel

private def box12117_1_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_1_gram46_left.bind (run row12117Orientation.signs 14 0xa94191a7a197a9b591a4a194a187a976a7b59175517375b953b8a8b5))).map Grid.toRows)
private def box12117_1_gram47_run0 : Option (Grid 12) := box12117_1_gram47_run0Rows.map Grid.ofRows
private theorem box12117_1_gram47_run0_eq : (box12117_1_gram46_left.bind (run row12117Orientation.signs 14 0xa94191a7a197a9b591a4a194a187a976a7b59175517375b953b8a8b5)) = box12117_1_gram47_run0 := by decide +kernel

private theorem box12117_1_gram47_run : box12117_1_gram46_left.bind (run row12117Orientation.signs 14 0xa94191a7a197a9b591a4a194a187a976a7b59175517375b953b8a8b5) = box12117_1_gram47_run0 :=
  box12117_1_gram47_run0_eq

def box12117_1_gram47 : Tree 12 := .close 14 0xa94191a7a197a9b591a4a194a187a976a7b59175517375b953b8a8b5
private theorem box12117_1_gram47_checked : box12117_1_gram47.checkToFrom row12117Orientation.signs (fun _ => false) box12117_1_gram46_left = true :=
  Tree.checkToFrom_close_eq box12117_1_gram47_run (by decide +kernel)

private def box12117_1_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_1_gram46_right.bind (run row12117Orientation.signs 19 0xa16461323210a19761972197a187a9769276a7b58795729591759265517375b965b9a9b5a8b5))).map Grid.toRows)
private def box12117_1_gram48_run0 : Option (Grid 12) := box12117_1_gram48_run0Rows.map Grid.ofRows
private theorem box12117_1_gram48_run0_eq : (box12117_1_gram46_right.bind (run row12117Orientation.signs 19 0xa16461323210a19761972197a187a9769276a7b58795729591759265517375b965b9a9b5a8b5)) = box12117_1_gram48_run0 := by decide +kernel

private theorem box12117_1_gram48_run : box12117_1_gram46_right.bind (run row12117Orientation.signs 19 0xa16461323210a19761972197a187a9769276a7b58795729591759265517375b965b9a9b5a8b5) = box12117_1_gram48_run0 :=
  box12117_1_gram48_run0_eq

def box12117_1_gram48 : Tree 12 := .close 19 0xa16461323210a19761972197a187a9769276a7b58795729591759265517375b965b9a9b5a8b5
private theorem box12117_1_gram48_checked : box12117_1_gram48.checkToFrom row12117Orientation.signs (fun _ => false) box12117_1_gram46_right = true :=
  Tree.checkToFrom_close_eq box12117_1_gram48_run (by decide +kernel)

def box12117_1_gram46 : Tree 12 := .split 0 0x0 5 11 (-85872992000668) box12117_1_gram47 box12117_1_gram48
private theorem box12117_1_gram46_checked : box12117_1_gram46.checkToFrom row12117Orientation.signs (fun _ => false) box12117_1_gram45_left = true :=
  Tree.checkToFrom_split_eq box12117_1_gram46_run box12117_1_gram46_left_eq box12117_1_gram46_right_eq box12117_1_gram47_checked box12117_1_gram48_checked

private def box12117_1_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_1_gram45_right.bind (run row12117Orientation.signs 12 0x51988197519791a451a48173a187a7b5879575b97598a985))).map Grid.toRows)
private def box12117_1_gram49_run0 : Option (Grid 12) := box12117_1_gram49_run0Rows.map Grid.ofRows
private theorem box12117_1_gram49_run0_eq : (box12117_1_gram45_right.bind (run row12117Orientation.signs 12 0x51988197519791a451a48173a187a7b5879575b97598a985)) = box12117_1_gram49_run0 := by decide +kernel

private theorem box12117_1_gram49_run : box12117_1_gram45_right.bind (run row12117Orientation.signs 12 0x51988197519791a451a48173a187a7b5879575b97598a985) = box12117_1_gram49_run0 :=
  box12117_1_gram49_run0_eq

def box12117_1_gram49 : Tree 12 := .close 12 0x51988197519791a451a48173a187a7b5879575b97598a985
private theorem box12117_1_gram49_checked : box12117_1_gram49.checkToFrom row12117Orientation.signs (fun _ => false) box12117_1_gram45_right = true :=
  Tree.checkToFrom_close_eq box12117_1_gram49_run (by decide +kernel)

def box12117_1_gram45 : Tree 12 := .split 1 0xa8b5 5 9 (-38411486819983) box12117_1_gram46 box12117_1_gram49
private theorem box12117_1_gram45_checked : box12117_1_gram45.checkToFrom row12117Orientation.signs (fun _ => false) box12117_1_gram44_left = true :=
  Tree.checkToFrom_split_eq box12117_1_gram45_run box12117_1_gram45_left_eq box12117_1_gram45_right_eq box12117_1_gram46_checked box12117_1_gram49_checked

private def box12117_1_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12117_1_gram44_right.bind (run row12117Orientation.signs 6 0x31202197729692b5928582b5))).map Grid.toRows)
private def box12117_1_gram50_run0 : Option (Grid 12) := box12117_1_gram50_run0Rows.map Grid.ofRows
private theorem box12117_1_gram50_run0_eq : (box12117_1_gram44_right.bind (run row12117Orientation.signs 6 0x31202197729692b5928582b5)) = box12117_1_gram50_run0 := by decide +kernel

private theorem box12117_1_gram50_run : box12117_1_gram44_right.bind (run row12117Orientation.signs 6 0x31202197729692b5928582b5) = box12117_1_gram50_run0 :=
  box12117_1_gram50_run0_eq

def box12117_1_gram50 : Tree 12 := .close 6 0x31202197729692b5928582b5
private theorem box12117_1_gram50_checked : box12117_1_gram50.checkToFrom row12117Orientation.signs (fun _ => false) box12117_1_gram44_right = true :=
  Tree.checkToFrom_close_eq box12117_1_gram50_run (by decide +kernel)

def box12117_1_gram44 : Tree 12 := .split 1 0x7596 5 11 (-62142239410325) box12117_1_gram45 box12117_1_gram50
private theorem box12117_1_gram44_checked : box12117_1_gram44.checkToFrom row12117Orientation.signs (fun _ => false) box12117_1_gram24_right = true :=
  Tree.checkToFrom_split_eq box12117_1_gram44_run box12117_1_gram44_left_eq box12117_1_gram44_right_eq box12117_1_gram45_checked box12117_1_gram50_checked

def box12117_1_gram24 : Tree 12 := .split 0 0x0 5 9 (-62142239410325) box12117_1_gram25 box12117_1_gram44
private theorem box12117_1_gram24_checked : box12117_1_gram24.checkToFrom row12117Orientation.signs (fun _ => false) box12117_1_gram10_right = true :=
  Tree.checkToFrom_split_eq box12117_1_gram24_run box12117_1_gram24_left_eq box12117_1_gram24_right_eq box12117_1_gram25_checked box12117_1_gram44_checked

def box12117_1_gram10 : Tree 12 := .split 6 0x431040314310403143104031 5 11 (-109603744591010) box12117_1_gram11 box12117_1_gram24
private theorem box12117_1_gram10_checked : box12117_1_gram10.checkToFrom row12117Orientation.signs (fun _ => false) box12117_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box12117_1_gram10_run box12117_1_gram10_left_eq box12117_1_gram10_right_eq box12117_1_gram11_checked box12117_1_gram24_checked

def box12117_1_gram0 : Tree 12 := .split 17 0x2130321021303210b38787b3817321303210b38774a6437121307496a96487b33210 5 9 (-109603744591010) box12117_1_gram1 box12117_1_gram10
private theorem box12117_1_gram0_checked : box12117_1_gram0.checkToFrom row12117Orientation.signs (fun _ => false) box12117_1_start = true :=
  Tree.checkToFrom_split_eq box12117_1_gram0_run box12117_1_gram0_left_eq box12117_1_gram0_right_eq box12117_1_gram1_checked box12117_1_gram10_checked

def box12117_1 : CoherenceTree 12 := .box box12117_1_gram0

theorem box12117_1_checked : box12117_1.withAngles row12117Pattern row12117Orientation.signs row12117Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12117Pattern) (s := row12117Orientation.signs) (cuts := row12117Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box12117_1_gram0)
    box12117_1_start_eq box12117_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
