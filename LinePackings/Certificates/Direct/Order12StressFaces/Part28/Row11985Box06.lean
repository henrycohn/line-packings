module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11985Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11985Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11985 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11985_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11985Pattern row11985Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box11985_6_start : Option (Grid 12) := box11985_6_startRows.map Grid.ofRows
private theorem box11985_6_start_eq : (some (angleStart row11985Pattern row11985Cuts (206004498580110, 206373934487043))) = box11985_6_start := by decide +kernel

private def box11985_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_6_start.bind (run row11985Orientation.signs 5 0x2130a3b8b37263723270))).map Grid.toRows)
private def box11985_6_gram0_run0 : Option (Grid 12) := box11985_6_gram0_run0Rows.map Grid.ofRows
private theorem box11985_6_gram0_run0_eq : (box11985_6_start.bind (run row11985Orientation.signs 5 0x2130a3b8b37263723270)) = box11985_6_gram0_run0 := by decide +kernel

private theorem box11985_6_gram0_run : box11985_6_start.bind (run row11985Orientation.signs 5 0x2130a3b8b37263723270) = box11985_6_gram0_run0 :=
  box11985_6_gram0_run0_eq

private def box11985_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_6_gram0_run0 0 0 5 11 (-113219021286511) false).map Grid.toRows)
private def box11985_6_gram0_left : Option (Grid 12) := box11985_6_gram0_leftRows.map Grid.ofRows
private theorem box11985_6_gram0_left_eq : splitChild? row11985Orientation.signs box11985_6_gram0_run0 0 0 5 11 (-113219021286511) false = box11985_6_gram0_left := by decide +kernel

private def box11985_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_6_gram0_run0 0 0 5 11 (-113219021286511) true).map Grid.toRows)
private def box11985_6_gram0_right : Option (Grid 12) := box11985_6_gram0_rightRows.map Grid.ofRows
private theorem box11985_6_gram0_right_eq : splitChild? row11985Orientation.signs box11985_6_gram0_run0 0 0 5 11 (-113219021286511) true = box11985_6_gram0_right := by decide +kernel

private def box11985_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_6_gram0_left.bind (run row11985Orientation.signs 5 0x53b892b6b29692b5b495))).map Grid.toRows)
private def box11985_6_gram1_run0 : Option (Grid 12) := box11985_6_gram1_run0Rows.map Grid.ofRows
private theorem box11985_6_gram1_run0_eq : (box11985_6_gram0_left.bind (run row11985Orientation.signs 5 0x53b892b6b29692b5b495)) = box11985_6_gram1_run0 := by decide +kernel

private theorem box11985_6_gram1_run : box11985_6_gram0_left.bind (run row11985Orientation.signs 5 0x53b892b6b29692b5b495) = box11985_6_gram1_run0 :=
  box11985_6_gram1_run0_eq

private def box11985_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_6_gram1_run0 0 0 5 9 (-77997531248710) false).map Grid.toRows)
private def box11985_6_gram1_left : Option (Grid 12) := box11985_6_gram1_leftRows.map Grid.ofRows
private theorem box11985_6_gram1_left_eq : splitChild? row11985Orientation.signs box11985_6_gram1_run0 0 0 5 9 (-77997531248710) false = box11985_6_gram1_left := by decide +kernel

private def box11985_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_6_gram1_run0 0 0 5 9 (-77997531248710) true).map Grid.toRows)
private def box11985_6_gram1_right : Option (Grid 12) := box11985_6_gram1_rightRows.map Grid.ofRows
private theorem box11985_6_gram1_right_eq : splitChild? row11985Orientation.signs box11985_6_gram1_run0 0 0 5 9 (-77997531248710) true = box11985_6_gram1_right := by decide +kernel

private def box11985_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_6_gram1_left.bind (run row11985Orientation.signs 3 0x92b6b29692b5))).map Grid.toRows)
private def box11985_6_gram2_run0 : Option (Grid 12) := box11985_6_gram2_run0Rows.map Grid.ofRows
private theorem box11985_6_gram2_run0_eq : (box11985_6_gram1_left.bind (run row11985Orientation.signs 3 0x92b6b29692b5)) = box11985_6_gram2_run0 := by decide +kernel

private theorem box11985_6_gram2_run : box11985_6_gram1_left.bind (run row11985Orientation.signs 3 0x92b6b29692b5) = box11985_6_gram2_run0 :=
  box11985_6_gram2_run0_eq

def box11985_6_gram2 : Tree 12 := .close 3 0x92b6b29692b5
private theorem box11985_6_gram2_checked : box11985_6_gram2.checkToFrom row11985Orientation.signs (fun _ => false) box11985_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box11985_6_gram2_run (by decide +kernel)

private def box11985_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_6_gram1_right.bind (run row11985Orientation.signs 2 0x508365b9))).map Grid.toRows)
private def box11985_6_gram3_run0 : Option (Grid 12) := box11985_6_gram3_run0Rows.map Grid.ofRows
private theorem box11985_6_gram3_run0_eq : (box11985_6_gram1_right.bind (run row11985Orientation.signs 2 0x508365b9)) = box11985_6_gram3_run0 := by decide +kernel

private theorem box11985_6_gram3_run : box11985_6_gram1_right.bind (run row11985Orientation.signs 2 0x508365b9) = box11985_6_gram3_run0 :=
  box11985_6_gram3_run0_eq

private def box11985_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_6_gram3_run0 0 0 5 11 (-153085894936832) false).map Grid.toRows)
private def box11985_6_gram3_left : Option (Grid 12) := box11985_6_gram3_leftRows.map Grid.ofRows
private theorem box11985_6_gram3_left_eq : splitChild? row11985Orientation.signs box11985_6_gram3_run0 0 0 5 11 (-153085894936832) false = box11985_6_gram3_left := by decide +kernel

private def box11985_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_6_gram3_run0 0 0 5 11 (-153085894936832) true).map Grid.toRows)
private def box11985_6_gram3_right : Option (Grid 12) := box11985_6_gram3_rightRows.map Grid.ofRows
private theorem box11985_6_gram3_right_eq : splitChild? row11985Orientation.signs box11985_6_gram3_run0 0 0 5 11 (-153085894936832) true = box11985_6_gram3_right := by decide +kernel

private def box11985_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_6_gram3_left.bind (run row11985Orientation.signs 3 0x92b6b29692b5))).map Grid.toRows)
private def box11985_6_gram4_run0 : Option (Grid 12) := box11985_6_gram4_run0Rows.map Grid.ofRows
private theorem box11985_6_gram4_run0_eq : (box11985_6_gram3_left.bind (run row11985Orientation.signs 3 0x92b6b29692b5)) = box11985_6_gram4_run0 := by decide +kernel

private theorem box11985_6_gram4_run : box11985_6_gram3_left.bind (run row11985Orientation.signs 3 0x92b6b29692b5) = box11985_6_gram4_run0 :=
  box11985_6_gram4_run0_eq

def box11985_6_gram4 : Tree 12 := .close 3 0x92b6b29692b5
private theorem box11985_6_gram4_checked : box11985_6_gram4.checkToFrom row11985Orientation.signs (fun _ => false) box11985_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box11985_6_gram4_run (by decide +kernel)

private def box11985_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_6_gram3_right.bind (run row11985Orientation.signs 9 0xb17321303285b375a37554ba53b7a7b582b5))).map Grid.toRows)
private def box11985_6_gram5_run0 : Option (Grid 12) := box11985_6_gram5_run0Rows.map Grid.ofRows
private theorem box11985_6_gram5_run0_eq : (box11985_6_gram3_right.bind (run row11985Orientation.signs 9 0xb17321303285b375a37554ba53b7a7b582b5)) = box11985_6_gram5_run0 := by decide +kernel

private theorem box11985_6_gram5_run : box11985_6_gram3_right.bind (run row11985Orientation.signs 9 0xb17321303285b375a37554ba53b7a7b582b5) = box11985_6_gram5_run0 :=
  box11985_6_gram5_run0_eq

private def box11985_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_6_gram5_run0 0 0 5 9 (-49030819667344) false).map Grid.toRows)
private def box11985_6_gram5_left : Option (Grid 12) := box11985_6_gram5_leftRows.map Grid.ofRows
private theorem box11985_6_gram5_left_eq : splitChild? row11985Orientation.signs box11985_6_gram5_run0 0 0 5 9 (-49030819667344) false = box11985_6_gram5_left := by decide +kernel

private def box11985_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_6_gram5_run0 0 0 5 9 (-49030819667344) true).map Grid.toRows)
private def box11985_6_gram5_right : Option (Grid 12) := box11985_6_gram5_rightRows.map Grid.ofRows
private theorem box11985_6_gram5_right_eq : splitChild? row11985Orientation.signs box11985_6_gram5_run0 0 0 5 9 (-49030819667344) true = box11985_6_gram5_right := by decide +kernel

private def box11985_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_6_gram5_left.bind (run row11985Orientation.signs 23 0x40717051405151b774a676957495b194519476b251b2b1729172514274ba54ba65b942b992b642b6b29692b5b495))).map Grid.toRows)
private def box11985_6_gram6_run0 : Option (Grid 12) := box11985_6_gram6_run0Rows.map Grid.ofRows
private theorem box11985_6_gram6_run0_eq : (box11985_6_gram5_left.bind (run row11985Orientation.signs 23 0x40717051405151b774a676957495b194519476b251b2b1729172514274ba54ba65b942b992b642b6b29692b5b495)) = box11985_6_gram6_run0 := by decide +kernel

private theorem box11985_6_gram6_run : box11985_6_gram5_left.bind (run row11985Orientation.signs 23 0x40717051405151b774a676957495b194519476b251b2b1729172514274ba54ba65b942b992b642b6b29692b5b495) = box11985_6_gram6_run0 :=
  box11985_6_gram6_run0_eq

def box11985_6_gram6 : Tree 12 := .close 23 0x40717051405151b774a676957495b194519476b251b2b1729172514274ba54ba65b942b992b642b6b29692b5b495
private theorem box11985_6_gram6_checked : box11985_6_gram6.checkToFrom row11985Orientation.signs (fun _ => false) box11985_6_gram5_left = true :=
  Tree.checkToFrom_close_eq box11985_6_gram6_run (by decide +kernel)

private def box11985_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_6_gram5_right.bind (run row11985Orientation.signs 32 0xa6436340431040959085906460544031431050b843a66354b0624031431043a6635460544031431050b843a66354b0624031431043a663546054403143104031431043a663724031431063a843a686957695403165b963a843a6869563959385))).map Grid.toRows)
private def box11985_6_gram7_run0 : Option (Grid 12) := box11985_6_gram7_run0Rows.map Grid.ofRows
private theorem box11985_6_gram7_run0_eq : (box11985_6_gram5_right.bind (run row11985Orientation.signs 32 0xa6436340431040959085906460544031431050b843a66354b0624031431043a6635460544031431050b843a66354b0624031431043a663546054403143104031431043a663724031431063a843a686957695403165b963a843a6869563959385)) = box11985_6_gram7_run0 := by decide +kernel

private def box11985_6_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_6_gram7_run0.bind (run row11985Orientation.signs 16 0xa6436340431040959085906460544031431050b843a66354b0624031431043a6))).map Grid.toRows)
private def box11985_6_gram7_run32 : Option (Grid 12) := box11985_6_gram7_run32Rows.map Grid.ofRows
private theorem box11985_6_gram7_run32_eq : (box11985_6_gram7_run0.bind (run row11985Orientation.signs 16 0xa6436340431040959085906460544031431050b843a66354b0624031431043a6)) = box11985_6_gram7_run32 := by decide +kernel

private theorem box11985_6_gram7_run : box11985_6_gram5_right.bind (run row11985Orientation.signs 48 0xa6436340431040959085906460544031431050b843a66354b0624031431043a6635460544031431050b843a66354b0624031431043a663546054403143104031431043a663724031431063a843a686957695403165b963a843a6869563959385) = box11985_6_gram7_run32 :=
  run_from_eq row11985Orientation.signs 32 16 0xa6436340431040959085906460544031431050b843a66354b0624031431043a6635460544031431050b843a66354b0624031431043a663546054403143104031431043a663724031431063a843a686957695403165b963a843a6869563959385 box11985_6_gram7_run0_eq (box11985_6_gram7_run32_eq)

def box11985_6_gram7 : Tree 12 := .close 48 0xa6436340431040959085906460544031431050b843a66354b0624031431043a6635460544031431050b843a66354b0624031431043a663546054403143104031431043a663724031431063a843a686957695403165b963a843a6869563959385
private theorem box11985_6_gram7_checked : box11985_6_gram7.checkToFrom row11985Orientation.signs (fun _ => false) box11985_6_gram5_right = true :=
  Tree.checkToFrom_close_eq box11985_6_gram7_run (by decide +kernel)

def box11985_6_gram5 : Tree 12 := .split 9 0xb17321303285b375a37554ba53b7a7b582b5 5 9 (-49030819667344) box11985_6_gram6 box11985_6_gram7
private theorem box11985_6_gram5_checked : box11985_6_gram5.checkToFrom row11985Orientation.signs (fun _ => false) box11985_6_gram3_right = true :=
  Tree.checkToFrom_split_eq box11985_6_gram5_run box11985_6_gram5_left_eq box11985_6_gram5_right_eq box11985_6_gram6_checked box11985_6_gram7_checked

def box11985_6_gram3 : Tree 12 := .split 2 0x508365b9 5 11 (-153085894936832) box11985_6_gram4 box11985_6_gram5
private theorem box11985_6_gram3_checked : box11985_6_gram3.checkToFrom row11985Orientation.signs (fun _ => false) box11985_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box11985_6_gram3_run box11985_6_gram3_left_eq box11985_6_gram3_right_eq box11985_6_gram4_checked box11985_6_gram5_checked

def box11985_6_gram1 : Tree 12 := .split 5 0x53b892b6b29692b5b495 5 9 (-77997531248710) box11985_6_gram2 box11985_6_gram3
private theorem box11985_6_gram1_checked : box11985_6_gram1.checkToFrom row11985Orientation.signs (fun _ => false) box11985_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box11985_6_gram1_run box11985_6_gram1_left_eq box11985_6_gram1_right_eq box11985_6_gram2_checked box11985_6_gram3_checked

private theorem box11985_6_gram8_run : box11985_6_gram0_right.bind (run row11985Orientation.signs 0 0x0) = box11985_6_gram0_right :=
  run_from_zero row11985Orientation.signs 0 box11985_6_gram0_right

private def box11985_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_6_gram0_right 0 0 5 9 (-104125013520711) false).map Grid.toRows)
private def box11985_6_gram8_left : Option (Grid 12) := box11985_6_gram8_leftRows.map Grid.ofRows
private theorem box11985_6_gram8_left_eq : splitChild? row11985Orientation.signs box11985_6_gram0_right 0 0 5 9 (-104125013520711) false = box11985_6_gram8_left := by decide +kernel

private def box11985_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_6_gram0_right 0 0 5 9 (-104125013520711) true).map Grid.toRows)
private def box11985_6_gram8_right : Option (Grid 12) := box11985_6_gram8_rightRows.map Grid.ofRows
private theorem box11985_6_gram8_right_eq : splitChild? row11985Orientation.signs box11985_6_gram0_right 0 0 5 9 (-104125013520711) true = box11985_6_gram8_right := by decide +kernel

private def box11985_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_6_gram8_left.bind (run row11985Orientation.signs 2 0xb4957495))).map Grid.toRows)
private def box11985_6_gram9_run0 : Option (Grid 12) := box11985_6_gram9_run0Rows.map Grid.ofRows
private theorem box11985_6_gram9_run0_eq : (box11985_6_gram8_left.bind (run row11985Orientation.signs 2 0xb4957495)) = box11985_6_gram9_run0 := by decide +kernel

private theorem box11985_6_gram9_run : box11985_6_gram8_left.bind (run row11985Orientation.signs 2 0xb4957495) = box11985_6_gram9_run0 :=
  box11985_6_gram9_run0_eq

private def box11985_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_6_gram9_run0 0 0 5 11 (-66641564686245) false).map Grid.toRows)
private def box11985_6_gram9_left : Option (Grid 12) := box11985_6_gram9_leftRows.map Grid.ofRows
private theorem box11985_6_gram9_left_eq : splitChild? row11985Orientation.signs box11985_6_gram9_run0 0 0 5 11 (-66641564686245) false = box11985_6_gram9_left := by decide +kernel

private def box11985_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_6_gram9_run0 0 0 5 11 (-66641564686245) true).map Grid.toRows)
private def box11985_6_gram9_right : Option (Grid 12) := box11985_6_gram9_rightRows.map Grid.ofRows
private theorem box11985_6_gram9_right_eq : splitChild? row11985Orientation.signs box11985_6_gram9_run0 0 0 5 11 (-66641564686245) true = box11985_6_gram9_right := by decide +kernel

private def box11985_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_6_gram9_left.bind (run row11985Orientation.signs 21 0x72412130321074ba42b921b88295b19495b2b172917292b6b296b19492b642b6b296a7b592b582b5b495))).map Grid.toRows)
private def box11985_6_gram10_run0 : Option (Grid 12) := box11985_6_gram10_run0Rows.map Grid.ofRows
private theorem box11985_6_gram10_run0_eq : (box11985_6_gram9_left.bind (run row11985Orientation.signs 21 0x72412130321074ba42b921b88295b19495b2b172917292b6b296b19492b642b6b296a7b592b582b5b495)) = box11985_6_gram10_run0 := by decide +kernel

private theorem box11985_6_gram10_run : box11985_6_gram9_left.bind (run row11985Orientation.signs 21 0x72412130321074ba42b921b88295b19495b2b172917292b6b296b19492b642b6b296a7b592b582b5b495) = box11985_6_gram10_run0 :=
  box11985_6_gram10_run0_eq

def box11985_6_gram10 : Tree 12 := .close 21 0x72412130321074ba42b921b88295b19495b2b172917292b6b296b19492b642b6b296a7b592b582b5b495
private theorem box11985_6_gram10_checked : box11985_6_gram10.checkToFrom row11985Orientation.signs (fun _ => false) box11985_6_gram9_left = true :=
  Tree.checkToFrom_close_eq box11985_6_gram10_run (by decide +kernel)

private def box11985_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_6_gram9_right.bind (run row11985Orientation.signs 9 0x3120219792b6b29692b5917474bab5a7a7b5))).map Grid.toRows)
private def box11985_6_gram11_run0 : Option (Grid 12) := box11985_6_gram11_run0Rows.map Grid.ofRows
private theorem box11985_6_gram11_run0_eq : (box11985_6_gram9_right.bind (run row11985Orientation.signs 9 0x3120219792b6b29692b5917474bab5a7a7b5)) = box11985_6_gram11_run0 := by decide +kernel

private theorem box11985_6_gram11_run : box11985_6_gram9_right.bind (run row11985Orientation.signs 9 0x3120219792b6b29692b5917474bab5a7a7b5) = box11985_6_gram11_run0 :=
  box11985_6_gram11_run0_eq

def box11985_6_gram11 : Tree 12 := .close 9 0x3120219792b6b29692b5917474bab5a7a7b5
private theorem box11985_6_gram11_checked : box11985_6_gram11.checkToFrom row11985Orientation.signs (fun _ => false) box11985_6_gram9_right = true :=
  Tree.checkToFrom_close_eq box11985_6_gram11_run (by decide +kernel)

def box11985_6_gram9 : Tree 12 := .split 2 0xb4957495 5 11 (-66641564686245) box11985_6_gram10 box11985_6_gram11
private theorem box11985_6_gram9_checked : box11985_6_gram9.checkToFrom row11985Orientation.signs (fun _ => false) box11985_6_gram8_left = true :=
  Tree.checkToFrom_split_eq box11985_6_gram9_run box11985_6_gram9_left_eq box11985_6_gram9_right_eq box11985_6_gram10_checked box11985_6_gram11_checked

private theorem box11985_6_gram12_run : box11985_6_gram8_right.bind (run row11985Orientation.signs 0 0x0) = box11985_6_gram8_right :=
  run_from_zero row11985Orientation.signs 0 box11985_6_gram8_right

private def box11985_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_6_gram8_right 0 0 5 11 (-66641564686245) false).map Grid.toRows)
private def box11985_6_gram12_left : Option (Grid 12) := box11985_6_gram12_leftRows.map Grid.ofRows
private theorem box11985_6_gram12_left_eq : splitChild? row11985Orientation.signs box11985_6_gram8_right 0 0 5 11 (-66641564686245) false = box11985_6_gram12_left := by decide +kernel

private def box11985_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_6_gram8_right 0 0 5 11 (-66641564686245) true).map Grid.toRows)
private def box11985_6_gram12_right : Option (Grid 12) := box11985_6_gram12_rightRows.map Grid.ofRows
private theorem box11985_6_gram12_right_eq : splitChild? row11985Orientation.signs box11985_6_gram8_right 0 0 5 11 (-66641564686245) true = box11985_6_gram12_right := by decide +kernel

private theorem box11985_6_gram13_run : box11985_6_gram12_left.bind (run row11985Orientation.signs 0 0x0) = box11985_6_gram12_left :=
  run_from_zero row11985Orientation.signs 0 box11985_6_gram12_left

private def box11985_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_6_gram12_left 0 0 5 9 (-62094560803345) false).map Grid.toRows)
private def box11985_6_gram13_left : Option (Grid 12) := box11985_6_gram13_leftRows.map Grid.ofRows
private theorem box11985_6_gram13_left_eq : splitChild? row11985Orientation.signs box11985_6_gram12_left 0 0 5 9 (-62094560803345) false = box11985_6_gram13_left := by decide +kernel

private def box11985_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_6_gram12_left 0 0 5 9 (-62094560803345) true).map Grid.toRows)
private def box11985_6_gram13_right : Option (Grid 12) := box11985_6_gram13_rightRows.map Grid.ofRows
private theorem box11985_6_gram13_right_eq : splitChild? row11985Orientation.signs box11985_6_gram12_left 0 0 5 9 (-62094560803345) true = box11985_6_gram13_right := by decide +kernel

private def box11985_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_6_gram13_left.bind (run row11985Orientation.signs 1 0xb495))).map Grid.toRows)
private def box11985_6_gram14_run0 : Option (Grid 12) := box11985_6_gram14_run0Rows.map Grid.ofRows
private theorem box11985_6_gram14_run0_eq : (box11985_6_gram13_left.bind (run row11985Orientation.signs 1 0xb495)) = box11985_6_gram14_run0 := by decide +kernel

private theorem box11985_6_gram14_run : box11985_6_gram13_left.bind (run row11985Orientation.signs 1 0xb495) = box11985_6_gram14_run0 :=
  box11985_6_gram14_run0_eq

private def box11985_6_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_6_gram14_run0 0 0 5 11 (-89930292986378) false).map Grid.toRows)
private def box11985_6_gram14_left : Option (Grid 12) := box11985_6_gram14_leftRows.map Grid.ofRows
private theorem box11985_6_gram14_left_eq : splitChild? row11985Orientation.signs box11985_6_gram14_run0 0 0 5 11 (-89930292986378) false = box11985_6_gram14_left := by decide +kernel

private def box11985_6_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_6_gram14_run0 0 0 5 11 (-89930292986378) true).map Grid.toRows)
private def box11985_6_gram14_right : Option (Grid 12) := box11985_6_gram14_rightRows.map Grid.ofRows
private theorem box11985_6_gram14_right_eq : splitChild? row11985Orientation.signs box11985_6_gram14_run0 0 0 5 11 (-89930292986378) true = box11985_6_gram14_right := by decide +kernel

private def box11985_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_6_gram14_left.bind (run row11985Orientation.signs 14 0x76b2917292b6b29692b6b296429674ba54ba92b6b296a7b592b5b495))).map Grid.toRows)
private def box11985_6_gram15_run0 : Option (Grid 12) := box11985_6_gram15_run0Rows.map Grid.ofRows
private theorem box11985_6_gram15_run0_eq : (box11985_6_gram14_left.bind (run row11985Orientation.signs 14 0x76b2917292b6b29692b6b296429674ba54ba92b6b296a7b592b5b495)) = box11985_6_gram15_run0 := by decide +kernel

private theorem box11985_6_gram15_run : box11985_6_gram14_left.bind (run row11985Orientation.signs 14 0x76b2917292b6b29692b6b296429674ba54ba92b6b296a7b592b5b495) = box11985_6_gram15_run0 :=
  box11985_6_gram15_run0_eq

private def box11985_6_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_6_gram15_run0 0 0 5 9 (-83109787162028) false).map Grid.toRows)
private def box11985_6_gram15_left : Option (Grid 12) := box11985_6_gram15_leftRows.map Grid.ofRows
private theorem box11985_6_gram15_left_eq : splitChild? row11985Orientation.signs box11985_6_gram15_run0 0 0 5 9 (-83109787162028) false = box11985_6_gram15_left := by decide +kernel

private def box11985_6_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_6_gram15_run0 0 0 5 9 (-83109787162028) true).map Grid.toRows)
private def box11985_6_gram15_right : Option (Grid 12) := box11985_6_gram15_rightRows.map Grid.ofRows
private theorem box11985_6_gram15_right_eq : splitChild? row11985Orientation.signs box11985_6_gram15_run0 0 0 5 9 (-83109787162028) true = box11985_6_gram15_right := by decide +kernel

private def box11985_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_6_gram15_left.bind (run row11985Orientation.signs 8 0xb572724142b992b6b29692b5b4957495))).map Grid.toRows)
private def box11985_6_gram16_run0 : Option (Grid 12) := box11985_6_gram16_run0Rows.map Grid.ofRows
private theorem box11985_6_gram16_run0_eq : (box11985_6_gram15_left.bind (run row11985Orientation.signs 8 0xb572724142b992b6b29692b5b4957495)) = box11985_6_gram16_run0 := by decide +kernel

private theorem box11985_6_gram16_run : box11985_6_gram15_left.bind (run row11985Orientation.signs 8 0xb572724142b992b6b29692b5b4957495) = box11985_6_gram16_run0 :=
  box11985_6_gram16_run0_eq

def box11985_6_gram16 : Tree 12 := .close 8 0xb572724142b992b6b29692b5b4957495
private theorem box11985_6_gram16_checked : box11985_6_gram16.checkToFrom row11985Orientation.signs (fun _ => false) box11985_6_gram15_left = true :=
  Tree.checkToFrom_close_eq box11985_6_gram16_run (by decide +kernel)

private def box11985_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_6_gram15_right.bind (run row11985Orientation.signs 3 0xa1947495a975))).map Grid.toRows)
private def box11985_6_gram17_run0 : Option (Grid 12) := box11985_6_gram17_run0Rows.map Grid.ofRows
private theorem box11985_6_gram17_run0_eq : (box11985_6_gram15_right.bind (run row11985Orientation.signs 3 0xa1947495a975)) = box11985_6_gram17_run0 := by decide +kernel

private theorem box11985_6_gram17_run : box11985_6_gram15_right.bind (run row11985Orientation.signs 3 0xa1947495a975) = box11985_6_gram17_run0 :=
  box11985_6_gram17_run0_eq

private def box11985_6_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_6_gram17_run0 0 0 5 11 (-101574657136445) false).map Grid.toRows)
private def box11985_6_gram17_left : Option (Grid 12) := box11985_6_gram17_leftRows.map Grid.ofRows
private theorem box11985_6_gram17_left_eq : splitChild? row11985Orientation.signs box11985_6_gram17_run0 0 0 5 11 (-101574657136445) false = box11985_6_gram17_left := by decide +kernel

private def box11985_6_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_6_gram17_run0 0 0 5 11 (-101574657136445) true).map Grid.toRows)
private def box11985_6_gram17_right : Option (Grid 12) := box11985_6_gram17_rightRows.map Grid.ofRows
private theorem box11985_6_gram17_right_eq : splitChild? row11985Orientation.signs box11985_6_gram17_run0 0 0 5 11 (-101574657136445) true = box11985_6_gram17_right := by decide +kernel

private def box11985_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_6_gram17_left.bind (run row11985Orientation.signs 17 0xa752a271724174ba42b9a2974297a19792b674a6b296a9b5a7b597b5a2b592b5b495))).map Grid.toRows)
private def box11985_6_gram18_run0 : Option (Grid 12) := box11985_6_gram18_run0Rows.map Grid.ofRows
private theorem box11985_6_gram18_run0_eq : (box11985_6_gram17_left.bind (run row11985Orientation.signs 17 0xa752a271724174ba42b9a2974297a19792b674a6b296a9b5a7b597b5a2b592b5b495)) = box11985_6_gram18_run0 := by decide +kernel

private theorem box11985_6_gram18_run : box11985_6_gram17_left.bind (run row11985Orientation.signs 17 0xa752a271724174ba42b9a2974297a19792b674a6b296a9b5a7b597b5a2b592b5b495) = box11985_6_gram18_run0 :=
  box11985_6_gram18_run0_eq

def box11985_6_gram18 : Tree 12 := .close 17 0xa752a271724174ba42b9a2974297a19792b674a6b296a9b5a7b597b5a2b592b5b495
private theorem box11985_6_gram18_checked : box11985_6_gram18.checkToFrom row11985Orientation.signs (fun _ => false) box11985_6_gram17_left = true :=
  Tree.checkToFrom_close_eq box11985_6_gram18_run (by decide +kernel)

private def box11985_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_6_gram17_right.bind (run row11985Orientation.signs 5 0x917474baa7b597b5b495))).map Grid.toRows)
private def box11985_6_gram19_run0 : Option (Grid 12) := box11985_6_gram19_run0Rows.map Grid.ofRows
private theorem box11985_6_gram19_run0_eq : (box11985_6_gram17_right.bind (run row11985Orientation.signs 5 0x917474baa7b597b5b495)) = box11985_6_gram19_run0 := by decide +kernel

private theorem box11985_6_gram19_run : box11985_6_gram17_right.bind (run row11985Orientation.signs 5 0x917474baa7b597b5b495) = box11985_6_gram19_run0 :=
  box11985_6_gram19_run0_eq

def box11985_6_gram19 : Tree 12 := .close 5 0x917474baa7b597b5b495
private theorem box11985_6_gram19_checked : box11985_6_gram19.checkToFrom row11985Orientation.signs (fun _ => false) box11985_6_gram17_right = true :=
  Tree.checkToFrom_close_eq box11985_6_gram19_run (by decide +kernel)

def box11985_6_gram17 : Tree 12 := .split 3 0xa1947495a975 5 11 (-101574657136445) box11985_6_gram18 box11985_6_gram19
private theorem box11985_6_gram17_checked : box11985_6_gram17.checkToFrom row11985Orientation.signs (fun _ => false) box11985_6_gram15_right = true :=
  Tree.checkToFrom_split_eq box11985_6_gram17_run box11985_6_gram17_left_eq box11985_6_gram17_right_eq box11985_6_gram18_checked box11985_6_gram19_checked

def box11985_6_gram15 : Tree 12 := .split 14 0x76b2917292b6b29692b6b296429674ba54ba92b6b296a7b592b5b495 5 9 (-83109787162028) box11985_6_gram16 box11985_6_gram17
private theorem box11985_6_gram15_checked : box11985_6_gram15.checkToFrom row11985Orientation.signs (fun _ => false) box11985_6_gram14_left = true :=
  Tree.checkToFrom_split_eq box11985_6_gram15_run box11985_6_gram15_left_eq box11985_6_gram15_right_eq box11985_6_gram16_checked box11985_6_gram17_checked

private def box11985_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_6_gram14_right.bind (run row11985Orientation.signs 2 0x87baa7b5))).map Grid.toRows)
private def box11985_6_gram20_run0 : Option (Grid 12) := box11985_6_gram20_run0Rows.map Grid.ofRows
private theorem box11985_6_gram20_run0_eq : (box11985_6_gram14_right.bind (run row11985Orientation.signs 2 0x87baa7b5)) = box11985_6_gram20_run0 := by decide +kernel

private theorem box11985_6_gram20_run : box11985_6_gram14_right.bind (run row11985Orientation.signs 2 0x87baa7b5) = box11985_6_gram20_run0 :=
  box11985_6_gram20_run0_eq

private def box11985_6_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_6_gram20_run0 0 0 5 9 (-83109787162028) false).map Grid.toRows)
private def box11985_6_gram20_left : Option (Grid 12) := box11985_6_gram20_leftRows.map Grid.ofRows
private theorem box11985_6_gram20_left_eq : splitChild? row11985Orientation.signs box11985_6_gram20_run0 0 0 5 9 (-83109787162028) false = box11985_6_gram20_left := by decide +kernel

private def box11985_6_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_6_gram20_run0 0 0 5 9 (-83109787162028) true).map Grid.toRows)
private def box11985_6_gram20_right : Option (Grid 12) := box11985_6_gram20_rightRows.map Grid.ofRows
private theorem box11985_6_gram20_right_eq : splitChild? row11985Orientation.signs box11985_6_gram20_run0 0 0 5 9 (-83109787162028) true = box11985_6_gram20_right := by decide +kernel

private def box11985_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_6_gram20_left.bind (run row11985Orientation.signs 11 0x92b6b2968295b194917292b6b29692b6b29692b5b495))).map Grid.toRows)
private def box11985_6_gram21_run0 : Option (Grid 12) := box11985_6_gram21_run0Rows.map Grid.ofRows
private theorem box11985_6_gram21_run0_eq : (box11985_6_gram20_left.bind (run row11985Orientation.signs 11 0x92b6b2968295b194917292b6b29692b6b29692b5b495)) = box11985_6_gram21_run0 := by decide +kernel

private theorem box11985_6_gram21_run : box11985_6_gram20_left.bind (run row11985Orientation.signs 11 0x92b6b2968295b194917292b6b29692b6b29692b5b495) = box11985_6_gram21_run0 :=
  box11985_6_gram21_run0_eq

private def box11985_6_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_6_gram21_run0 0 0 5 11 (-78285928836312) false).map Grid.toRows)
private def box11985_6_gram21_left : Option (Grid 12) := box11985_6_gram21_leftRows.map Grid.ofRows
private theorem box11985_6_gram21_left_eq : splitChild? row11985Orientation.signs box11985_6_gram21_run0 0 0 5 11 (-78285928836312) false = box11985_6_gram21_left := by decide +kernel

private def box11985_6_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_6_gram21_run0 0 0 5 11 (-78285928836312) true).map Grid.toRows)
private def box11985_6_gram21_right : Option (Grid 12) := box11985_6_gram21_rightRows.map Grid.ofRows
private theorem box11985_6_gram21_right_eq : splitChild? row11985Orientation.signs box11985_6_gram21_run0 0 0 5 11 (-78285928836312) true = box11985_6_gram21_right := by decide +kernel

private def box11985_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_6_gram21_left.bind (run row11985Orientation.signs 15 0x9174718381b2b172917274bab19792b6b296a7b597b587b592b5b895b495))).map Grid.toRows)
private def box11985_6_gram22_run0 : Option (Grid 12) := box11985_6_gram22_run0Rows.map Grid.ofRows
private theorem box11985_6_gram22_run0_eq : (box11985_6_gram21_left.bind (run row11985Orientation.signs 15 0x9174718381b2b172917274bab19792b6b296a7b597b587b592b5b895b495)) = box11985_6_gram22_run0 := by decide +kernel

private theorem box11985_6_gram22_run : box11985_6_gram21_left.bind (run row11985Orientation.signs 15 0x9174718381b2b172917274bab19792b6b296a7b597b587b592b5b895b495) = box11985_6_gram22_run0 :=
  box11985_6_gram22_run0_eq

def box11985_6_gram22 : Tree 12 := .close 15 0x9174718381b2b172917274bab19792b6b296a7b597b587b592b5b895b495
private theorem box11985_6_gram22_checked : box11985_6_gram22.checkToFrom row11985Orientation.signs (fun _ => false) box11985_6_gram21_left = true :=
  Tree.checkToFrom_close_eq box11985_6_gram22_run (by decide +kernel)

private def box11985_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_6_gram21_right.bind (run row11985Orientation.signs 6 0x31202197917474baa7b597b5))).map Grid.toRows)
private def box11985_6_gram23_run0 : Option (Grid 12) := box11985_6_gram23_run0Rows.map Grid.ofRows
private theorem box11985_6_gram23_run0_eq : (box11985_6_gram21_right.bind (run row11985Orientation.signs 6 0x31202197917474baa7b597b5)) = box11985_6_gram23_run0 := by decide +kernel

private theorem box11985_6_gram23_run : box11985_6_gram21_right.bind (run row11985Orientation.signs 6 0x31202197917474baa7b597b5) = box11985_6_gram23_run0 :=
  box11985_6_gram23_run0_eq

def box11985_6_gram23 : Tree 12 := .close 6 0x31202197917474baa7b597b5
private theorem box11985_6_gram23_checked : box11985_6_gram23.checkToFrom row11985Orientation.signs (fun _ => false) box11985_6_gram21_right = true :=
  Tree.checkToFrom_close_eq box11985_6_gram23_run (by decide +kernel)

def box11985_6_gram21 : Tree 12 := .split 11 0x92b6b2968295b194917292b6b29692b6b29692b5b495 5 11 (-78285928836312) box11985_6_gram22 box11985_6_gram23
private theorem box11985_6_gram21_checked : box11985_6_gram21.checkToFrom row11985Orientation.signs (fun _ => false) box11985_6_gram20_left = true :=
  Tree.checkToFrom_split_eq box11985_6_gram21_run box11985_6_gram21_left_eq box11985_6_gram21_right_eq box11985_6_gram22_checked box11985_6_gram23_checked

private def box11985_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_6_gram20_right.bind (run row11985Orientation.signs 5 0x829592b6b285b895a975))).map Grid.toRows)
private def box11985_6_gram24_run0 : Option (Grid 12) := box11985_6_gram24_run0Rows.map Grid.ofRows
private theorem box11985_6_gram24_run0_eq : (box11985_6_gram20_right.bind (run row11985Orientation.signs 5 0x829592b6b285b895a975)) = box11985_6_gram24_run0 := by decide +kernel

private theorem box11985_6_gram24_run : box11985_6_gram20_right.bind (run row11985Orientation.signs 5 0x829592b6b285b895a975) = box11985_6_gram24_run0 :=
  box11985_6_gram24_run0_eq

private def box11985_6_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_6_gram24_run0 0 0 5 11 (-78285928836312) false).map Grid.toRows)
private def box11985_6_gram24_left : Option (Grid 12) := box11985_6_gram24_leftRows.map Grid.ofRows
private theorem box11985_6_gram24_left_eq : splitChild? row11985Orientation.signs box11985_6_gram24_run0 0 0 5 11 (-78285928836312) false = box11985_6_gram24_left := by decide +kernel

private def box11985_6_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_6_gram24_run0 0 0 5 11 (-78285928836312) true).map Grid.toRows)
private def box11985_6_gram24_right : Option (Grid 12) := box11985_6_gram24_rightRows.map Grid.ofRows
private theorem box11985_6_gram24_right_eq : splitChild? row11985Orientation.signs box11985_6_gram24_run0 0 0 5 11 (-78285928836312) true = box11985_6_gram24_right := by decide +kernel

private def box11985_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_6_gram24_left.bind (run row11985Orientation.signs 16 0x974174ba91a7b49591a4a1947194917274ba54ba92b6a9b5a7b597b5b495b285))).map Grid.toRows)
private def box11985_6_gram25_run0 : Option (Grid 12) := box11985_6_gram25_run0Rows.map Grid.ofRows
private theorem box11985_6_gram25_run0_eq : (box11985_6_gram24_left.bind (run row11985Orientation.signs 16 0x974174ba91a7b49591a4a1947194917274ba54ba92b6a9b5a7b597b5b495b285)) = box11985_6_gram25_run0 := by decide +kernel

private theorem box11985_6_gram25_run : box11985_6_gram24_left.bind (run row11985Orientation.signs 16 0x974174ba91a7b49591a4a1947194917274ba54ba92b6a9b5a7b597b5b495b285) = box11985_6_gram25_run0 :=
  box11985_6_gram25_run0_eq

def box11985_6_gram25 : Tree 12 := .close 16 0x974174ba91a7b49591a4a1947194917274ba54ba92b6a9b5a7b597b5b495b285
private theorem box11985_6_gram25_checked : box11985_6_gram25.checkToFrom row11985Orientation.signs (fun _ => false) box11985_6_gram24_left = true :=
  Tree.checkToFrom_close_eq box11985_6_gram25_run (by decide +kernel)

private def box11985_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_6_gram24_right.bind (run row11985Orientation.signs 12 0x91a7a19491749172926591a474ba65b9b4a9a9b5a7b597b5))).map Grid.toRows)
private def box11985_6_gram26_run0 : Option (Grid 12) := box11985_6_gram26_run0Rows.map Grid.ofRows
private theorem box11985_6_gram26_run0_eq : (box11985_6_gram24_right.bind (run row11985Orientation.signs 12 0x91a7a19491749172926591a474ba65b9b4a9a9b5a7b597b5)) = box11985_6_gram26_run0 := by decide +kernel

private theorem box11985_6_gram26_run : box11985_6_gram24_right.bind (run row11985Orientation.signs 12 0x91a7a19491749172926591a474ba65b9b4a9a9b5a7b597b5) = box11985_6_gram26_run0 :=
  box11985_6_gram26_run0_eq

def box11985_6_gram26 : Tree 12 := .close 12 0x91a7a19491749172926591a474ba65b9b4a9a9b5a7b597b5
private theorem box11985_6_gram26_checked : box11985_6_gram26.checkToFrom row11985Orientation.signs (fun _ => false) box11985_6_gram24_right = true :=
  Tree.checkToFrom_close_eq box11985_6_gram26_run (by decide +kernel)

def box11985_6_gram24 : Tree 12 := .split 5 0x829592b6b285b895a975 5 11 (-78285928836312) box11985_6_gram25 box11985_6_gram26
private theorem box11985_6_gram24_checked : box11985_6_gram24.checkToFrom row11985Orientation.signs (fun _ => false) box11985_6_gram20_right = true :=
  Tree.checkToFrom_split_eq box11985_6_gram24_run box11985_6_gram24_left_eq box11985_6_gram24_right_eq box11985_6_gram25_checked box11985_6_gram26_checked

def box11985_6_gram20 : Tree 12 := .split 2 0x87baa7b5 5 9 (-83109787162028) box11985_6_gram21 box11985_6_gram24
private theorem box11985_6_gram20_checked : box11985_6_gram20.checkToFrom row11985Orientation.signs (fun _ => false) box11985_6_gram14_right = true :=
  Tree.checkToFrom_split_eq box11985_6_gram20_run box11985_6_gram20_left_eq box11985_6_gram20_right_eq box11985_6_gram21_checked box11985_6_gram24_checked

def box11985_6_gram14 : Tree 12 := .split 1 0xb495 5 11 (-89930292986378) box11985_6_gram15 box11985_6_gram20
private theorem box11985_6_gram14_checked : box11985_6_gram14.checkToFrom row11985Orientation.signs (fun _ => false) box11985_6_gram13_left = true :=
  Tree.checkToFrom_split_eq box11985_6_gram14_run box11985_6_gram14_left_eq box11985_6_gram14_right_eq box11985_6_gram15_checked box11985_6_gram20_checked

private theorem box11985_6_gram27_run : box11985_6_gram13_right.bind (run row11985Orientation.signs 0 0x0) = box11985_6_gram13_right :=
  run_from_zero row11985Orientation.signs 0 box11985_6_gram13_right

private def box11985_6_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_6_gram13_right 0 0 5 11 (-89930292986378) false).map Grid.toRows)
private def box11985_6_gram27_left : Option (Grid 12) := box11985_6_gram27_leftRows.map Grid.ofRows
private theorem box11985_6_gram27_left_eq : splitChild? row11985Orientation.signs box11985_6_gram13_right 0 0 5 11 (-89930292986378) false = box11985_6_gram27_left := by decide +kernel

private def box11985_6_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_6_gram13_right 0 0 5 11 (-89930292986378) true).map Grid.toRows)
private def box11985_6_gram27_right : Option (Grid 12) := box11985_6_gram27_rightRows.map Grid.ofRows
private theorem box11985_6_gram27_right_eq : splitChild? row11985Orientation.signs box11985_6_gram13_right 0 0 5 11 (-89930292986378) true = box11985_6_gram27_right := by decide +kernel

private def box11985_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_6_gram27_left.bind (run row11985Orientation.signs 6 0x54ba53b853b7a7b5a2b5b495))).map Grid.toRows)
private def box11985_6_gram28_run0 : Option (Grid 12) := box11985_6_gram28_run0Rows.map Grid.ofRows
private theorem box11985_6_gram28_run0_eq : (box11985_6_gram27_left.bind (run row11985Orientation.signs 6 0x54ba53b853b7a7b5a2b5b495)) = box11985_6_gram28_run0 := by decide +kernel

private theorem box11985_6_gram28_run : box11985_6_gram27_left.bind (run row11985Orientation.signs 6 0x54ba53b853b7a7b5a2b5b495) = box11985_6_gram28_run0 :=
  box11985_6_gram28_run0_eq

private def box11985_6_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_6_gram28_run0 0 0 5 9 (-41079334444662) false).map Grid.toRows)
private def box11985_6_gram28_left : Option (Grid 12) := box11985_6_gram28_leftRows.map Grid.ofRows
private theorem box11985_6_gram28_left_eq : splitChild? row11985Orientation.signs box11985_6_gram28_run0 0 0 5 9 (-41079334444662) false = box11985_6_gram28_left := by decide +kernel

private def box11985_6_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_6_gram28_run0 0 0 5 9 (-41079334444662) true).map Grid.toRows)
private def box11985_6_gram28_right : Option (Grid 12) := box11985_6_gram28_rightRows.map Grid.ofRows
private theorem box11985_6_gram28_right_eq : splitChild? row11985Orientation.signs box11985_6_gram28_run0 0 0 5 9 (-41079334444662) true = box11985_6_gram28_right := by decide +kernel

private def box11985_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_6_gram28_left.bind (run row11985Orientation.signs 14 0x92b6b29592b6b29592b6b29591a454ba92b6a9b597b5b4957495a975))).map Grid.toRows)
private def box11985_6_gram29_run0 : Option (Grid 12) := box11985_6_gram29_run0Rows.map Grid.ofRows
private theorem box11985_6_gram29_run0_eq : (box11985_6_gram28_left.bind (run row11985Orientation.signs 14 0x92b6b29592b6b29592b6b29591a454ba92b6a9b597b5b4957495a975)) = box11985_6_gram29_run0 := by decide +kernel

private theorem box11985_6_gram29_run : box11985_6_gram28_left.bind (run row11985Orientation.signs 14 0x92b6b29592b6b29592b6b29591a454ba92b6a9b597b5b4957495a975) = box11985_6_gram29_run0 :=
  box11985_6_gram29_run0_eq

private def box11985_6_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_6_gram29_run0 0 0 5 11 (-101574657136445) false).map Grid.toRows)
private def box11985_6_gram29_left : Option (Grid 12) := box11985_6_gram29_leftRows.map Grid.ofRows
private theorem box11985_6_gram29_left_eq : splitChild? row11985Orientation.signs box11985_6_gram29_run0 0 0 5 11 (-101574657136445) false = box11985_6_gram29_left := by decide +kernel

private def box11985_6_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_6_gram29_run0 0 0 5 11 (-101574657136445) true).map Grid.toRows)
private def box11985_6_gram29_right : Option (Grid 12) := box11985_6_gram29_rightRows.map Grid.ofRows
private theorem box11985_6_gram29_right_eq : splitChild? row11985Orientation.signs box11985_6_gram29_run0 0 0 5 11 (-101574657136445) true = box11985_6_gram29_right := by decide +kernel

private def box11985_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_6_gram29_left.bind (run row11985Orientation.signs 9 0x719474ba91a7a9b5a7b597b5b495a1949172))).map Grid.toRows)
private def box11985_6_gram30_run0 : Option (Grid 12) := box11985_6_gram30_run0Rows.map Grid.ofRows
private theorem box11985_6_gram30_run0_eq : (box11985_6_gram29_left.bind (run row11985Orientation.signs 9 0x719474ba91a7a9b5a7b597b5b495a1949172)) = box11985_6_gram30_run0 := by decide +kernel

private theorem box11985_6_gram30_run : box11985_6_gram29_left.bind (run row11985Orientation.signs 9 0x719474ba91a7a9b5a7b597b5b495a1949172) = box11985_6_gram30_run0 :=
  box11985_6_gram30_run0_eq

def box11985_6_gram30 : Tree 12 := .close 9 0x719474ba91a7a9b5a7b597b5b495a1949172
private theorem box11985_6_gram30_checked : box11985_6_gram30.checkToFrom row11985Orientation.signs (fun _ => false) box11985_6_gram29_left = true :=
  Tree.checkToFrom_close_eq box11985_6_gram30_run (by decide +kernel)

private def box11985_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_6_gram29_right.bind (run row11985Orientation.signs 26 0xa831a3212130321081a721a7a1972197a38787b5a875a375926591a4a194917287ba65b992b6a9b5a8b5a7b597b5a2b5b895b295))).map Grid.toRows)
private def box11985_6_gram31_run0 : Option (Grid 12) := box11985_6_gram31_run0Rows.map Grid.ofRows
private theorem box11985_6_gram31_run0_eq : (box11985_6_gram29_right.bind (run row11985Orientation.signs 26 0xa831a3212130321081a721a7a1972197a38787b5a875a375926591a4a194917287ba65b992b6a9b5a8b5a7b597b5a2b5b895b295)) = box11985_6_gram31_run0 := by decide +kernel

private theorem box11985_6_gram31_run : box11985_6_gram29_right.bind (run row11985Orientation.signs 26 0xa831a3212130321081a721a7a1972197a38787b5a875a375926591a4a194917287ba65b992b6a9b5a8b5a7b597b5a2b5b895b295) = box11985_6_gram31_run0 :=
  box11985_6_gram31_run0_eq

def box11985_6_gram31 : Tree 12 := .close 26 0xa831a3212130321081a721a7a1972197a38787b5a875a375926591a4a194917287ba65b992b6a9b5a8b5a7b597b5a2b5b895b295
private theorem box11985_6_gram31_checked : box11985_6_gram31.checkToFrom row11985Orientation.signs (fun _ => false) box11985_6_gram29_right = true :=
  Tree.checkToFrom_close_eq box11985_6_gram31_run (by decide +kernel)

def box11985_6_gram29 : Tree 12 := .split 14 0x92b6b29592b6b29592b6b29591a454ba92b6a9b597b5b4957495a975 5 11 (-101574657136445) box11985_6_gram30 box11985_6_gram31
private theorem box11985_6_gram29_checked : box11985_6_gram29.checkToFrom row11985Orientation.signs (fun _ => false) box11985_6_gram28_left = true :=
  Tree.checkToFrom_split_eq box11985_6_gram29_run box11985_6_gram29_left_eq box11985_6_gram29_right_eq box11985_6_gram30_checked box11985_6_gram31_checked

private def box11985_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_6_gram28_right.bind (run row11985Orientation.signs 28 0xa271a2512130321051a75197219792b6b2a572a551a45183a27181a7a1949172213032102197926591a4873265b9a9b597b587958295a975))).map Grid.toRows)
private def box11985_6_gram32_run0 : Option (Grid 12) := box11985_6_gram32_run0Rows.map Grid.ofRows
private theorem box11985_6_gram32_run0_eq : (box11985_6_gram28_right.bind (run row11985Orientation.signs 28 0xa271a2512130321051a75197219792b6b2a572a551a45183a27181a7a1949172213032102197926591a4873265b9a9b597b587958295a975)) = box11985_6_gram32_run0 := by decide +kernel

private theorem box11985_6_gram32_run : box11985_6_gram28_right.bind (run row11985Orientation.signs 28 0xa271a2512130321051a75197219792b6b2a572a551a45183a27181a7a1949172213032102197926591a4873265b9a9b597b587958295a975) = box11985_6_gram32_run0 :=
  box11985_6_gram32_run0_eq

def box11985_6_gram32 : Tree 12 := .close 28 0xa271a2512130321051a75197219792b6b2a572a551a45183a27181a7a1949172213032102197926591a4873265b9a9b597b587958295a975
private theorem box11985_6_gram32_checked : box11985_6_gram32.checkToFrom row11985Orientation.signs (fun _ => false) box11985_6_gram28_right = true :=
  Tree.checkToFrom_close_eq box11985_6_gram32_run (by decide +kernel)

def box11985_6_gram28 : Tree 12 := .split 6 0x54ba53b853b7a7b5a2b5b495 5 9 (-41079334444662) box11985_6_gram29 box11985_6_gram32
private theorem box11985_6_gram28_checked : box11985_6_gram28.checkToFrom row11985Orientation.signs (fun _ => false) box11985_6_gram27_left = true :=
  Tree.checkToFrom_split_eq box11985_6_gram28_run box11985_6_gram28_left_eq box11985_6_gram28_right_eq box11985_6_gram29_checked box11985_6_gram32_checked

private def box11985_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_6_gram27_right.bind (run row11985Orientation.signs 1 0xa7b5))).map Grid.toRows)
private def box11985_6_gram33_run0 : Option (Grid 12) := box11985_6_gram33_run0Rows.map Grid.ofRows
private theorem box11985_6_gram33_run0_eq : (box11985_6_gram27_right.bind (run row11985Orientation.signs 1 0xa7b5)) = box11985_6_gram33_run0 := by decide +kernel

private theorem box11985_6_gram33_run : box11985_6_gram27_right.bind (run row11985Orientation.signs 1 0xa7b5) = box11985_6_gram33_run0 :=
  box11985_6_gram33_run0_eq

private def box11985_6_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_6_gram33_run0 0 0 5 9 (-41079334444662) false).map Grid.toRows)
private def box11985_6_gram33_left : Option (Grid 12) := box11985_6_gram33_leftRows.map Grid.ofRows
private theorem box11985_6_gram33_left_eq : splitChild? row11985Orientation.signs box11985_6_gram33_run0 0 0 5 9 (-41079334444662) false = box11985_6_gram33_left := by decide +kernel

private def box11985_6_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_6_gram33_run0 0 0 5 9 (-41079334444662) true).map Grid.toRows)
private def box11985_6_gram33_right : Option (Grid 12) := box11985_6_gram33_rightRows.map Grid.ofRows
private theorem box11985_6_gram33_right_eq : splitChild? row11985Orientation.signs box11985_6_gram33_run0 0 0 5 9 (-41079334444662) true = box11985_6_gram33_right := by decide +kernel

private def box11985_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_6_gram33_left.bind (run row11985Orientation.signs 7 0xa1949172926591a465b9a9b5a975))).map Grid.toRows)
private def box11985_6_gram34_run0 : Option (Grid 12) := box11985_6_gram34_run0Rows.map Grid.ofRows
private theorem box11985_6_gram34_run0_eq : (box11985_6_gram33_left.bind (run row11985Orientation.signs 7 0xa1949172926591a465b9a9b5a975)) = box11985_6_gram34_run0 := by decide +kernel

private theorem box11985_6_gram34_run : box11985_6_gram33_left.bind (run row11985Orientation.signs 7 0xa1949172926591a465b9a9b5a975) = box11985_6_gram34_run0 :=
  box11985_6_gram34_run0_eq

private def box11985_6_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_6_gram34_run0 0 0 5 11 (-78285928836312) false).map Grid.toRows)
private def box11985_6_gram34_left : Option (Grid 12) := box11985_6_gram34_leftRows.map Grid.ofRows
private theorem box11985_6_gram34_left_eq : splitChild? row11985Orientation.signs box11985_6_gram34_run0 0 0 5 11 (-78285928836312) false = box11985_6_gram34_left := by decide +kernel

private def box11985_6_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_6_gram34_run0 0 0 5 11 (-78285928836312) true).map Grid.toRows)
private def box11985_6_gram34_right : Option (Grid 12) := box11985_6_gram34_rightRows.map Grid.ofRows
private theorem box11985_6_gram34_right_eq : splitChild? row11985Orientation.signs box11985_6_gram34_run0 0 0 5 11 (-78285928836312) true = box11985_6_gram34_right := by decide +kernel

private def box11985_6_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_6_gram34_left.bind (run row11985Orientation.signs 8 0x917474bab4a991a7a9b5a7b597b5b495))).map Grid.toRows)
private def box11985_6_gram35_run0 : Option (Grid 12) := box11985_6_gram35_run0Rows.map Grid.ofRows
private theorem box11985_6_gram35_run0_eq : (box11985_6_gram34_left.bind (run row11985Orientation.signs 8 0x917474bab4a991a7a9b5a7b597b5b495)) = box11985_6_gram35_run0 := by decide +kernel

private theorem box11985_6_gram35_run : box11985_6_gram34_left.bind (run row11985Orientation.signs 8 0x917474bab4a991a7a9b5a7b597b5b495) = box11985_6_gram35_run0 :=
  box11985_6_gram35_run0_eq

def box11985_6_gram35 : Tree 12 := .close 8 0x917474bab4a991a7a9b5a7b597b5b495
private theorem box11985_6_gram35_checked : box11985_6_gram35.checkToFrom row11985Orientation.signs (fun _ => false) box11985_6_gram34_left = true :=
  Tree.checkToFrom_close_eq box11985_6_gram35_run (by decide +kernel)

private def box11985_6_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_6_gram34_right.bind (run row11985Orientation.signs 13 0x974174ba91a7b495a1947194917274ba54bab4a9a9b5a7b597b5))).map Grid.toRows)
private def box11985_6_gram36_run0 : Option (Grid 12) := box11985_6_gram36_run0Rows.map Grid.ofRows
private theorem box11985_6_gram36_run0_eq : (box11985_6_gram34_right.bind (run row11985Orientation.signs 13 0x974174ba91a7b495a1947194917274ba54bab4a9a9b5a7b597b5)) = box11985_6_gram36_run0 := by decide +kernel

private theorem box11985_6_gram36_run : box11985_6_gram34_right.bind (run row11985Orientation.signs 13 0x974174ba91a7b495a1947194917274ba54bab4a9a9b5a7b597b5) = box11985_6_gram36_run0 :=
  box11985_6_gram36_run0_eq

def box11985_6_gram36 : Tree 12 := .close 13 0x974174ba91a7b495a1947194917274ba54bab4a9a9b5a7b597b5
private theorem box11985_6_gram36_checked : box11985_6_gram36.checkToFrom row11985Orientation.signs (fun _ => false) box11985_6_gram34_right = true :=
  Tree.checkToFrom_close_eq box11985_6_gram36_run (by decide +kernel)

def box11985_6_gram34 : Tree 12 := .split 7 0xa1949172926591a465b9a9b5a975 5 11 (-78285928836312) box11985_6_gram35 box11985_6_gram36
private theorem box11985_6_gram34_checked : box11985_6_gram34.checkToFrom row11985Orientation.signs (fun _ => false) box11985_6_gram33_left = true :=
  Tree.checkToFrom_split_eq box11985_6_gram34_run box11985_6_gram34_left_eq box11985_6_gram34_right_eq box11985_6_gram35_checked box11985_6_gram36_checked

private def box11985_6_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_6_gram33_right.bind (run row11985Orientation.signs 18 0x219792b6b296b29572959265659292712130321021977295926591a4a19465b9a9b5a975))).map Grid.toRows)
private def box11985_6_gram37_run0 : Option (Grid 12) := box11985_6_gram37_run0Rows.map Grid.ofRows
private theorem box11985_6_gram37_run0_eq : (box11985_6_gram33_right.bind (run row11985Orientation.signs 18 0x219792b6b296b29572959265659292712130321021977295926591a4a19465b9a9b5a975)) = box11985_6_gram37_run0 := by decide +kernel

private theorem box11985_6_gram37_run : box11985_6_gram33_right.bind (run row11985Orientation.signs 18 0x219792b6b296b29572959265659292712130321021977295926591a4a19465b9a9b5a975) = box11985_6_gram37_run0 :=
  box11985_6_gram37_run0_eq

def box11985_6_gram37 : Tree 12 := .close 18 0x219792b6b296b29572959265659292712130321021977295926591a4a19465b9a9b5a975
private theorem box11985_6_gram37_checked : box11985_6_gram37.checkToFrom row11985Orientation.signs (fun _ => false) box11985_6_gram33_right = true :=
  Tree.checkToFrom_close_eq box11985_6_gram37_run (by decide +kernel)

def box11985_6_gram33 : Tree 12 := .split 1 0xa7b5 5 9 (-41079334444662) box11985_6_gram34 box11985_6_gram37
private theorem box11985_6_gram33_checked : box11985_6_gram33.checkToFrom row11985Orientation.signs (fun _ => false) box11985_6_gram27_right = true :=
  Tree.checkToFrom_split_eq box11985_6_gram33_run box11985_6_gram33_left_eq box11985_6_gram33_right_eq box11985_6_gram34_checked box11985_6_gram37_checked

def box11985_6_gram27 : Tree 12 := .split 0 0x0 5 11 (-89930292986378) box11985_6_gram28 box11985_6_gram33
private theorem box11985_6_gram27_checked : box11985_6_gram27.checkToFrom row11985Orientation.signs (fun _ => false) box11985_6_gram13_right = true :=
  Tree.checkToFrom_split_eq box11985_6_gram27_run box11985_6_gram27_left_eq box11985_6_gram27_right_eq box11985_6_gram28_checked box11985_6_gram33_checked

def box11985_6_gram13 : Tree 12 := .split 0 0x0 5 9 (-62094560803345) box11985_6_gram14 box11985_6_gram27
private theorem box11985_6_gram13_checked : box11985_6_gram13.checkToFrom row11985Orientation.signs (fun _ => false) box11985_6_gram12_left = true :=
  Tree.checkToFrom_split_eq box11985_6_gram13_run box11985_6_gram13_left_eq box11985_6_gram13_right_eq box11985_6_gram14_checked box11985_6_gram27_checked

private def box11985_6_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_6_gram12_right.bind (run row11985Orientation.signs 12 0xb5a7a7b5b5a7a7b5b5a7a7b5b5a7a7b5b5a7a7b5b5a7a7b5))).map Grid.toRows)
private def box11985_6_gram38_run0 : Option (Grid 12) := box11985_6_gram38_run0Rows.map Grid.ofRows
private theorem box11985_6_gram38_run0_eq : (box11985_6_gram12_right.bind (run row11985Orientation.signs 12 0xb5a7a7b5b5a7a7b5b5a7a7b5b5a7a7b5b5a7a7b5b5a7a7b5)) = box11985_6_gram38_run0 := by decide +kernel

private theorem box11985_6_gram38_run : box11985_6_gram12_right.bind (run row11985Orientation.signs 12 0xb5a7a7b5b5a7a7b5b5a7a7b5b5a7a7b5b5a7a7b5b5a7a7b5) = box11985_6_gram38_run0 :=
  box11985_6_gram38_run0_eq

private def box11985_6_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_6_gram38_run0 0 0 5 9 (-62094560803345) false).map Grid.toRows)
private def box11985_6_gram38_left : Option (Grid 12) := box11985_6_gram38_leftRows.map Grid.ofRows
private theorem box11985_6_gram38_left_eq : splitChild? row11985Orientation.signs box11985_6_gram38_run0 0 0 5 9 (-62094560803345) false = box11985_6_gram38_left := by decide +kernel

private def box11985_6_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_6_gram38_run0 0 0 5 9 (-62094560803345) true).map Grid.toRows)
private def box11985_6_gram38_right : Option (Grid 12) := box11985_6_gram38_rightRows.map Grid.ofRows
private theorem box11985_6_gram38_right_eq : splitChild? row11985Orientation.signs box11985_6_gram38_run0 0 0 5 9 (-62094560803345) true = box11985_6_gram38_right := by decide +kernel

private def box11985_6_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_6_gram38_left.bind (run row11985Orientation.signs 8 0x3120219792b6b276917474ba97b5b495))).map Grid.toRows)
private def box11985_6_gram39_run0 : Option (Grid 12) := box11985_6_gram39_run0Rows.map Grid.ofRows
private theorem box11985_6_gram39_run0_eq : (box11985_6_gram38_left.bind (run row11985Orientation.signs 8 0x3120219792b6b276917474ba97b5b495)) = box11985_6_gram39_run0 := by decide +kernel

private theorem box11985_6_gram39_run : box11985_6_gram38_left.bind (run row11985Orientation.signs 8 0x3120219792b6b276917474ba97b5b495) = box11985_6_gram39_run0 :=
  box11985_6_gram39_run0_eq

def box11985_6_gram39 : Tree 12 := .close 8 0x3120219792b6b276917474ba97b5b495
private theorem box11985_6_gram39_checked : box11985_6_gram39.checkToFrom row11985Orientation.signs (fun _ => false) box11985_6_gram38_left = true :=
  Tree.checkToFrom_close_eq box11985_6_gram39_run (by decide +kernel)

private def box11985_6_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_6_gram38_right.bind (run row11985Orientation.signs 20 0x91a7a19471949174917221303210219774a6927697b576b591a465b9b5a792b6b276a9b5a7b5a975))).map Grid.toRows)
private def box11985_6_gram40_run0 : Option (Grid 12) := box11985_6_gram40_run0Rows.map Grid.ofRows
private theorem box11985_6_gram40_run0_eq : (box11985_6_gram38_right.bind (run row11985Orientation.signs 20 0x91a7a19471949174917221303210219774a6927697b576b591a465b9b5a792b6b276a9b5a7b5a975)) = box11985_6_gram40_run0 := by decide +kernel

private theorem box11985_6_gram40_run : box11985_6_gram38_right.bind (run row11985Orientation.signs 20 0x91a7a19471949174917221303210219774a6927697b576b591a465b9b5a792b6b276a9b5a7b5a975) = box11985_6_gram40_run0 :=
  box11985_6_gram40_run0_eq

def box11985_6_gram40 : Tree 12 := .close 20 0x91a7a19471949174917221303210219774a6927697b576b591a465b9b5a792b6b276a9b5a7b5a975
private theorem box11985_6_gram40_checked : box11985_6_gram40.checkToFrom row11985Orientation.signs (fun _ => false) box11985_6_gram38_right = true :=
  Tree.checkToFrom_close_eq box11985_6_gram40_run (by decide +kernel)

def box11985_6_gram38 : Tree 12 := .split 12 0xb5a7a7b5b5a7a7b5b5a7a7b5b5a7a7b5b5a7a7b5b5a7a7b5 5 9 (-62094560803345) box11985_6_gram39 box11985_6_gram40
private theorem box11985_6_gram38_checked : box11985_6_gram38.checkToFrom row11985Orientation.signs (fun _ => false) box11985_6_gram12_right = true :=
  Tree.checkToFrom_split_eq box11985_6_gram38_run box11985_6_gram38_left_eq box11985_6_gram38_right_eq box11985_6_gram39_checked box11985_6_gram40_checked

def box11985_6_gram12 : Tree 12 := .split 0 0x0 5 11 (-66641564686245) box11985_6_gram13 box11985_6_gram38
private theorem box11985_6_gram12_checked : box11985_6_gram12.checkToFrom row11985Orientation.signs (fun _ => false) box11985_6_gram8_right = true :=
  Tree.checkToFrom_split_eq box11985_6_gram12_run box11985_6_gram12_left_eq box11985_6_gram12_right_eq box11985_6_gram13_checked box11985_6_gram38_checked

def box11985_6_gram8 : Tree 12 := .split 0 0x0 5 9 (-104125013520711) box11985_6_gram9 box11985_6_gram12
private theorem box11985_6_gram8_checked : box11985_6_gram8.checkToFrom row11985Orientation.signs (fun _ => false) box11985_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box11985_6_gram8_run box11985_6_gram8_left_eq box11985_6_gram8_right_eq box11985_6_gram9_checked box11985_6_gram12_checked

def box11985_6_gram0 : Tree 12 := .split 5 0x2130a3b8b37263723270 5 11 (-113219021286511) box11985_6_gram1 box11985_6_gram8
private theorem box11985_6_gram0_checked : box11985_6_gram0.checkToFrom row11985Orientation.signs (fun _ => false) box11985_6_start = true :=
  Tree.checkToFrom_split_eq box11985_6_gram0_run box11985_6_gram0_left_eq box11985_6_gram0_right_eq box11985_6_gram1_checked box11985_6_gram8_checked

def box11985_6 : CoherenceTree 12 := .box box11985_6_gram0

theorem box11985_6_checked : box11985_6.withAngles row11985Pattern row11985Orientation.signs row11985Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11985Pattern) (s := row11985Orientation.signs) (cuts := row11985Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box11985_6_gram0)
    box11985_6_start_eq box11985_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
