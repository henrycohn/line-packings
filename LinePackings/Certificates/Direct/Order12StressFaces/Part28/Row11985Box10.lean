module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11985Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11985Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11985 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11985_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11985Pattern row11985Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box11985_10_start : Option (Grid 12) := box11985_10_startRows.map Grid.ofRows
private theorem box11985_10_start_eq : (some (angleStart row11985Pattern row11985Cuts (207482242207841, 207851678114774))) = box11985_10_start := by decide +kernel

private def box11985_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_10_start.bind (run row11985Orientation.signs 7 0x2130a3b892b6b276b37263723270))).map Grid.toRows)
private def box11985_10_gram0_run0 : Option (Grid 12) := box11985_10_gram0_run0Rows.map Grid.ofRows
private theorem box11985_10_gram0_run0_eq : (box11985_10_start.bind (run row11985Orientation.signs 7 0x2130a3b892b6b276b37263723270)) = box11985_10_gram0_run0 := by decide +kernel

private theorem box11985_10_gram0_run : box11985_10_start.bind (run row11985Orientation.signs 7 0x2130a3b892b6b276b37263723270) = box11985_10_gram0_run0 :=
  box11985_10_gram0_run0_eq

private def box11985_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_10_gram0_run0 0 0 5 11 (-114965182942013) false).map Grid.toRows)
private def box11985_10_gram0_left : Option (Grid 12) := box11985_10_gram0_leftRows.map Grid.ofRows
private theorem box11985_10_gram0_left_eq : splitChild? row11985Orientation.signs box11985_10_gram0_run0 0 0 5 11 (-114965182942013) false = box11985_10_gram0_left := by decide +kernel

private def box11985_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_10_gram0_run0 0 0 5 11 (-114965182942013) true).map Grid.toRows)
private def box11985_10_gram0_right : Option (Grid 12) := box11985_10_gram0_rightRows.map Grid.ofRows
private theorem box11985_10_gram0_right_eq : splitChild? row11985Orientation.signs box11985_10_gram0_run0 0 0 5 11 (-114965182942013) true = box11985_10_gram0_right := by decide +kernel

private def box11985_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_10_gram0_left.bind (run row11985Orientation.signs 12 0x54ba53b7b596b29674a565ba54ba53b892b6b29692b5b495))).map Grid.toRows)
private def box11985_10_gram1_run0 : Option (Grid 12) := box11985_10_gram1_run0Rows.map Grid.ofRows
private theorem box11985_10_gram1_run0_eq : (box11985_10_gram0_left.bind (run row11985Orientation.signs 12 0x54ba53b7b596b29674a565ba54ba53b892b6b29692b5b495)) = box11985_10_gram1_run0 := by decide +kernel

private theorem box11985_10_gram1_run : box11985_10_gram0_left.bind (run row11985Orientation.signs 12 0x54ba53b7b596b29674a565ba54ba53b892b6b29692b5b495) = box11985_10_gram1_run0 :=
  box11985_10_gram1_run0_eq

private def box11985_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_10_gram1_run0 0 0 5 9 (-64633560527788) false).map Grid.toRows)
private def box11985_10_gram1_left : Option (Grid 12) := box11985_10_gram1_leftRows.map Grid.ofRows
private theorem box11985_10_gram1_left_eq : splitChild? row11985Orientation.signs box11985_10_gram1_run0 0 0 5 9 (-64633560527788) false = box11985_10_gram1_left := by decide +kernel

private def box11985_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_10_gram1_run0 0 0 5 9 (-64633560527788) true).map Grid.toRows)
private def box11985_10_gram1_right : Option (Grid 12) := box11985_10_gram1_rightRows.map Grid.ofRows
private theorem box11985_10_gram1_right_eq : splitChild? row11985Orientation.signs box11985_10_gram1_run0 0 0 5 9 (-64633560527788) true = box11985_10_gram1_right := by decide +kernel

private def box11985_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_10_gram1_left.bind (run row11985Orientation.signs 3 0x92b6b29692b5))).map Grid.toRows)
private def box11985_10_gram2_run0 : Option (Grid 12) := box11985_10_gram2_run0Rows.map Grid.ofRows
private theorem box11985_10_gram2_run0_eq : (box11985_10_gram1_left.bind (run row11985Orientation.signs 3 0x92b6b29692b5)) = box11985_10_gram2_run0 := by decide +kernel

private theorem box11985_10_gram2_run : box11985_10_gram1_left.bind (run row11985Orientation.signs 3 0x92b6b29692b5) = box11985_10_gram2_run0 :=
  box11985_10_gram2_run0_eq

def box11985_10_gram2 : Tree 12 := .close 3 0x92b6b29692b5
private theorem box11985_10_gram2_checked : box11985_10_gram2.checkToFrom row11985Orientation.signs (fun _ => false) box11985_10_gram1_left = true :=
  Tree.checkToFrom_close_eq box11985_10_gram2_run (by decide +kernel)

private def box11985_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_10_gram1_right.bind (run row11985Orientation.signs 4 0x639565b974959385))).map Grid.toRows)
private def box11985_10_gram3_run0 : Option (Grid 12) := box11985_10_gram3_run0Rows.map Grid.ofRows
private theorem box11985_10_gram3_run0_eq : (box11985_10_gram1_right.bind (run row11985Orientation.signs 4 0x639565b974959385)) = box11985_10_gram3_run0 := by decide +kernel

private theorem box11985_10_gram3_run : box11985_10_gram1_right.bind (run row11985Orientation.signs 4 0x639565b974959385) = box11985_10_gram3_run0 :=
  box11985_10_gram3_run0_eq

private def box11985_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_10_gram3_run0 0 0 5 11 (-147765370969616) false).map Grid.toRows)
private def box11985_10_gram3_left : Option (Grid 12) := box11985_10_gram3_leftRows.map Grid.ofRows
private theorem box11985_10_gram3_left_eq : splitChild? row11985Orientation.signs box11985_10_gram3_run0 0 0 5 11 (-147765370969616) false = box11985_10_gram3_left := by decide +kernel

private def box11985_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_10_gram3_run0 0 0 5 11 (-147765370969616) true).map Grid.toRows)
private def box11985_10_gram3_right : Option (Grid 12) := box11985_10_gram3_rightRows.map Grid.ofRows
private theorem box11985_10_gram3_right_eq : splitChild? row11985Orientation.signs box11985_10_gram3_run0 0 0 5 11 (-147765370969616) true = box11985_10_gram3_right := by decide +kernel

private def box11985_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_10_gram3_left.bind (run row11985Orientation.signs 3 0x92b6b29692b5))).map Grid.toRows)
private def box11985_10_gram4_run0 : Option (Grid 12) := box11985_10_gram4_run0Rows.map Grid.ofRows
private theorem box11985_10_gram4_run0_eq : (box11985_10_gram3_left.bind (run row11985Orientation.signs 3 0x92b6b29692b5)) = box11985_10_gram4_run0 := by decide +kernel

private theorem box11985_10_gram4_run : box11985_10_gram3_left.bind (run row11985Orientation.signs 3 0x92b6b29692b5) = box11985_10_gram4_run0 :=
  box11985_10_gram4_run0_eq

def box11985_10_gram4 : Tree 12 := .close 3 0x92b6b29692b5
private theorem box11985_10_gram4_checked : box11985_10_gram4.checkToFrom row11985Orientation.signs (fun _ => false) box11985_10_gram3_left = true :=
  Tree.checkToFrom_close_eq box11985_10_gram4_run (by decide +kernel)

private def box11985_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_10_gram3_right.bind (run row11985Orientation.signs 16 0x4097709590859064506460544031431074a6439576b29372403143a6a375a7b5))).map Grid.toRows)
private def box11985_10_gram5_run0 : Option (Grid 12) := box11985_10_gram5_run0Rows.map Grid.ofRows
private theorem box11985_10_gram5_run0_eq : (box11985_10_gram3_right.bind (run row11985Orientation.signs 16 0x4097709590859064506460544031431074a6439576b29372403143a6a375a7b5)) = box11985_10_gram5_run0 := by decide +kernel

private theorem box11985_10_gram5_run : box11985_10_gram3_right.bind (run row11985Orientation.signs 16 0x4097709590859064506460544031431074a6439576b29372403143a6a375a7b5) = box11985_10_gram5_run0 :=
  box11985_10_gram5_run0_eq

def box11985_10_gram5 : Tree 12 := .close 16 0x4097709590859064506460544031431074a6439576b29372403143a6a375a7b5
private theorem box11985_10_gram5_checked : box11985_10_gram5.checkToFrom row11985Orientation.signs (fun _ => false) box11985_10_gram3_right = true :=
  Tree.checkToFrom_close_eq box11985_10_gram5_run (by decide +kernel)

def box11985_10_gram3 : Tree 12 := .split 4 0x639565b974959385 5 11 (-147765370969616) box11985_10_gram4 box11985_10_gram5
private theorem box11985_10_gram3_checked : box11985_10_gram3.checkToFrom row11985Orientation.signs (fun _ => false) box11985_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box11985_10_gram3_run box11985_10_gram3_left_eq box11985_10_gram3_right_eq box11985_10_gram4_checked box11985_10_gram5_checked

def box11985_10_gram1 : Tree 12 := .split 12 0x54ba53b7b596b29674a565ba54ba53b892b6b29692b5b495 5 9 (-64633560527788) box11985_10_gram2 box11985_10_gram3
private theorem box11985_10_gram1_checked : box11985_10_gram1.checkToFrom row11985Orientation.signs (fun _ => false) box11985_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box11985_10_gram1_run box11985_10_gram1_left_eq box11985_10_gram1_right_eq box11985_10_gram2_checked box11985_10_gram3_checked

private theorem box11985_10_gram6_run : box11985_10_gram0_right.bind (run row11985Orientation.signs 0 0x0) = box11985_10_gram0_right :=
  run_from_zero row11985Orientation.signs 0 box11985_10_gram0_right

private def box11985_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_10_gram0_right 0 0 5 9 (-104534014942024) false).map Grid.toRows)
private def box11985_10_gram6_left : Option (Grid 12) := box11985_10_gram6_leftRows.map Grid.ofRows
private theorem box11985_10_gram6_left_eq : splitChild? row11985Orientation.signs box11985_10_gram0_right 0 0 5 9 (-104534014942024) false = box11985_10_gram6_left := by decide +kernel

private def box11985_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_10_gram0_right 0 0 5 9 (-104534014942024) true).map Grid.toRows)
private def box11985_10_gram6_right : Option (Grid 12) := box11985_10_gram6_rightRows.map Grid.ofRows
private theorem box11985_10_gram6_right_eq : splitChild? row11985Orientation.signs box11985_10_gram0_right 0 0 5 9 (-104534014942024) true = box11985_10_gram6_right := by decide +kernel

private def box11985_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_10_gram6_left.bind (run row11985Orientation.signs 5 0x92b6b296b49574959275))).map Grid.toRows)
private def box11985_10_gram7_run0 : Option (Grid 12) := box11985_10_gram7_run0Rows.map Grid.ofRows
private theorem box11985_10_gram7_run0_eq : (box11985_10_gram6_left.bind (run row11985Orientation.signs 5 0x92b6b296b49574959275)) = box11985_10_gram7_run0 := by decide +kernel

private theorem box11985_10_gram7_run : box11985_10_gram6_left.bind (run row11985Orientation.signs 5 0x92b6b296b49574959275) = box11985_10_gram7_run0 :=
  box11985_10_gram7_run0_eq

private def box11985_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_10_gram7_run0 0 0 5 11 (-69685450903132) false).map Grid.toRows)
private def box11985_10_gram7_left : Option (Grid 12) := box11985_10_gram7_leftRows.map Grid.ofRows
private theorem box11985_10_gram7_left_eq : splitChild? row11985Orientation.signs box11985_10_gram7_run0 0 0 5 11 (-69685450903132) false = box11985_10_gram7_left := by decide +kernel

private def box11985_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_10_gram7_run0 0 0 5 11 (-69685450903132) true).map Grid.toRows)
private def box11985_10_gram7_right : Option (Grid 12) := box11985_10_gram7_rightRows.map Grid.ofRows
private theorem box11985_10_gram7_right_eq : splitChild? row11985Orientation.signs box11985_10_gram7_run0 0 0 5 11 (-69685450903132) true = box11985_10_gram7_right := by decide +kernel

private def box11985_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_10_gram7_left.bind (run row11985Orientation.signs 23 0x72412130321074ba42b921b892b6b296a7b582b58295b19495b2b592b1729172b14242b992b642b6b29692b5b495))).map Grid.toRows)
private def box11985_10_gram8_run0 : Option (Grid 12) := box11985_10_gram8_run0Rows.map Grid.ofRows
private theorem box11985_10_gram8_run0_eq : (box11985_10_gram7_left.bind (run row11985Orientation.signs 23 0x72412130321074ba42b921b892b6b296a7b582b58295b19495b2b592b1729172b14242b992b642b6b29692b5b495)) = box11985_10_gram8_run0 := by decide +kernel

private theorem box11985_10_gram8_run : box11985_10_gram7_left.bind (run row11985Orientation.signs 23 0x72412130321074ba42b921b892b6b296a7b582b58295b19495b2b592b1729172b14242b992b642b6b29692b5b495) = box11985_10_gram8_run0 :=
  box11985_10_gram8_run0_eq

def box11985_10_gram8 : Tree 12 := .close 23 0x72412130321074ba42b921b892b6b296a7b582b58295b19495b2b592b1729172b14242b992b642b6b29692b5b495
private theorem box11985_10_gram8_checked : box11985_10_gram8.checkToFrom row11985Orientation.signs (fun _ => false) box11985_10_gram7_left = true :=
  Tree.checkToFrom_close_eq box11985_10_gram8_run (by decide +kernel)

private def box11985_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_10_gram7_right.bind (run row11985Orientation.signs 5 0x31202197917474baa7b5))).map Grid.toRows)
private def box11985_10_gram9_run0 : Option (Grid 12) := box11985_10_gram9_run0Rows.map Grid.ofRows
private theorem box11985_10_gram9_run0_eq : (box11985_10_gram7_right.bind (run row11985Orientation.signs 5 0x31202197917474baa7b5)) = box11985_10_gram9_run0 := by decide +kernel

private theorem box11985_10_gram9_run : box11985_10_gram7_right.bind (run row11985Orientation.signs 5 0x31202197917474baa7b5) = box11985_10_gram9_run0 :=
  box11985_10_gram9_run0_eq

def box11985_10_gram9 : Tree 12 := .close 5 0x31202197917474baa7b5
private theorem box11985_10_gram9_checked : box11985_10_gram9.checkToFrom row11985Orientation.signs (fun _ => false) box11985_10_gram7_right = true :=
  Tree.checkToFrom_close_eq box11985_10_gram9_run (by decide +kernel)

def box11985_10_gram7 : Tree 12 := .split 5 0x92b6b296b49574959275 5 11 (-69685450903132) box11985_10_gram8 box11985_10_gram9
private theorem box11985_10_gram7_checked : box11985_10_gram7.checkToFrom row11985Orientation.signs (fun _ => false) box11985_10_gram6_left = true :=
  Tree.checkToFrom_split_eq box11985_10_gram7_run box11985_10_gram7_left_eq box11985_10_gram7_right_eq box11985_10_gram8_checked box11985_10_gram9_checked

private theorem box11985_10_gram10_run : box11985_10_gram6_right.bind (run row11985Orientation.signs 0 0x0) = box11985_10_gram6_right :=
  run_from_zero row11985Orientation.signs 0 box11985_10_gram6_right

private def box11985_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_10_gram6_right 0 0 5 11 (-69685450903132) false).map Grid.toRows)
private def box11985_10_gram10_left : Option (Grid 12) := box11985_10_gram10_leftRows.map Grid.ofRows
private theorem box11985_10_gram10_left_eq : splitChild? row11985Orientation.signs box11985_10_gram6_right 0 0 5 11 (-69685450903132) false = box11985_10_gram10_left := by decide +kernel

private def box11985_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_10_gram6_right 0 0 5 11 (-69685450903132) true).map Grid.toRows)
private def box11985_10_gram10_right : Option (Grid 12) := box11985_10_gram10_rightRows.map Grid.ofRows
private theorem box11985_10_gram10_right_eq : splitChild? row11985Orientation.signs box11985_10_gram6_right 0 0 5 11 (-69685450903132) true = box11985_10_gram10_right := by decide +kernel

private def box11985_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_10_gram10_left.bind (run row11985Orientation.signs 1 0xb495))).map Grid.toRows)
private def box11985_10_gram11_run0 : Option (Grid 12) := box11985_10_gram11_run0Rows.map Grid.ofRows
private theorem box11985_10_gram11_run0_eq : (box11985_10_gram10_left.bind (run row11985Orientation.signs 1 0xb495)) = box11985_10_gram11_run0 := by decide +kernel

private theorem box11985_10_gram11_run : box11985_10_gram10_left.bind (run row11985Orientation.signs 1 0xb495) = box11985_10_gram11_run0 :=
  box11985_10_gram11_run0_eq

private def box11985_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_10_gram11_run0 0 0 5 9 (-64469866903137) false).map Grid.toRows)
private def box11985_10_gram11_left : Option (Grid 12) := box11985_10_gram11_leftRows.map Grid.ofRows
private theorem box11985_10_gram11_left_eq : splitChild? row11985Orientation.signs box11985_10_gram11_run0 0 0 5 9 (-64469866903137) false = box11985_10_gram11_left := by decide +kernel

private def box11985_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_10_gram11_run0 0 0 5 9 (-64469866903137) true).map Grid.toRows)
private def box11985_10_gram11_right : Option (Grid 12) := box11985_10_gram11_rightRows.map Grid.ofRows
private theorem box11985_10_gram11_right_eq : splitChild? row11985Orientation.signs box11985_10_gram11_run0 0 0 5 9 (-64469866903137) true = box11985_10_gram11_right := by decide +kernel

private def box11985_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_10_gram11_left.bind (run row11985Orientation.signs 1 0x7495))).map Grid.toRows)
private def box11985_10_gram12_run0 : Option (Grid 12) := box11985_10_gram12_run0Rows.map Grid.ofRows
private theorem box11985_10_gram12_run0_eq : (box11985_10_gram11_left.bind (run row11985Orientation.signs 1 0x7495)) = box11985_10_gram12_run0 := by decide +kernel

private theorem box11985_10_gram12_run : box11985_10_gram11_left.bind (run row11985Orientation.signs 1 0x7495) = box11985_10_gram12_run0 :=
  box11985_10_gram12_run0_eq

private def box11985_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_10_gram12_run0 0 0 5 11 (-92325316922573) false).map Grid.toRows)
private def box11985_10_gram12_left : Option (Grid 12) := box11985_10_gram12_leftRows.map Grid.ofRows
private theorem box11985_10_gram12_left_eq : splitChild? row11985Orientation.signs box11985_10_gram12_run0 0 0 5 11 (-92325316922573) false = box11985_10_gram12_left := by decide +kernel

private def box11985_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_10_gram12_run0 0 0 5 11 (-92325316922573) true).map Grid.toRows)
private def box11985_10_gram12_right : Option (Grid 12) := box11985_10_gram12_rightRows.map Grid.ofRows
private theorem box11985_10_gram12_right_eq : splitChild? row11985Orientation.signs box11985_10_gram12_run0 0 0 5 11 (-92325316922573) true = box11985_10_gram12_right := by decide +kernel

private def box11985_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_10_gram12_left.bind (run row11985Orientation.signs 27 0x92b79741719497b291722130b29697b23270703272a592b6b296a2b5a2b892b6b296829592b6b29674ba92b6b296a7b592b582b5b495))).map Grid.toRows)
private def box11985_10_gram13_run0 : Option (Grid 12) := box11985_10_gram13_run0Rows.map Grid.ofRows
private theorem box11985_10_gram13_run0_eq : (box11985_10_gram12_left.bind (run row11985Orientation.signs 27 0x92b79741719497b291722130b29697b23270703272a592b6b296a2b5a2b892b6b296829592b6b29674ba92b6b296a7b592b582b5b495)) = box11985_10_gram13_run0 := by decide +kernel

private theorem box11985_10_gram13_run : box11985_10_gram12_left.bind (run row11985Orientation.signs 27 0x92b79741719497b291722130b29697b23270703272a592b6b296a2b5a2b892b6b296829592b6b29674ba92b6b296a7b592b582b5b495) = box11985_10_gram13_run0 :=
  box11985_10_gram13_run0_eq

def box11985_10_gram13 : Tree 12 := .close 27 0x92b79741719497b291722130b29697b23270703272a592b6b296a2b5a2b892b6b296829592b6b29674ba92b6b296a7b592b582b5b495
private theorem box11985_10_gram13_checked : box11985_10_gram13.checkToFrom row11985Orientation.signs (fun _ => false) box11985_10_gram12_left = true :=
  Tree.checkToFrom_close_eq box11985_10_gram13_run (by decide +kernel)

private def box11985_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_10_gram12_right.bind (run row11985Orientation.signs 1 0xa7b5))).map Grid.toRows)
private def box11985_10_gram14_run0 : Option (Grid 12) := box11985_10_gram14_run0Rows.map Grid.ofRows
private theorem box11985_10_gram14_run0_eq : (box11985_10_gram12_right.bind (run row11985Orientation.signs 1 0xa7b5)) = box11985_10_gram14_run0 := by decide +kernel

private theorem box11985_10_gram14_run : box11985_10_gram12_right.bind (run row11985Orientation.signs 1 0xa7b5) = box11985_10_gram14_run0 :=
  box11985_10_gram14_run0_eq

private def box11985_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_10_gram14_run0 0 0 5 9 (-84501940922581) false).map Grid.toRows)
private def box11985_10_gram14_left : Option (Grid 12) := box11985_10_gram14_leftRows.map Grid.ofRows
private theorem box11985_10_gram14_left_eq : splitChild? row11985Orientation.signs box11985_10_gram14_run0 0 0 5 9 (-84501940922581) false = box11985_10_gram14_left := by decide +kernel

private def box11985_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_10_gram14_run0 0 0 5 9 (-84501940922581) true).map Grid.toRows)
private def box11985_10_gram14_right : Option (Grid 12) := box11985_10_gram14_rightRows.map Grid.ofRows
private theorem box11985_10_gram14_right_eq : splitChild? row11985Orientation.signs box11985_10_gram14_run0 0 0 5 9 (-84501940922581) true = box11985_10_gram14_right := by decide +kernel

private def box11985_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_10_gram14_left.bind (run row11985Orientation.signs 14 0xb2968295a285b194917292b6b2964296829592b6b29692b5b4957495))).map Grid.toRows)
private def box11985_10_gram15_run0 : Option (Grid 12) := box11985_10_gram15_run0Rows.map Grid.ofRows
private theorem box11985_10_gram15_run0_eq : (box11985_10_gram14_left.bind (run row11985Orientation.signs 14 0xb2968295a285b194917292b6b2964296829592b6b29692b5b4957495)) = box11985_10_gram15_run0 := by decide +kernel

private theorem box11985_10_gram15_run : box11985_10_gram14_left.bind (run row11985Orientation.signs 14 0xb2968295a285b194917292b6b2964296829592b6b29692b5b4957495) = box11985_10_gram15_run0 :=
  box11985_10_gram15_run0_eq

private def box11985_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_10_gram15_run0 0 0 5 11 (-81005383912853) false).map Grid.toRows)
private def box11985_10_gram15_left : Option (Grid 12) := box11985_10_gram15_leftRows.map Grid.ofRows
private theorem box11985_10_gram15_left_eq : splitChild? row11985Orientation.signs box11985_10_gram15_run0 0 0 5 11 (-81005383912853) false = box11985_10_gram15_left := by decide +kernel

private def box11985_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_10_gram15_run0 0 0 5 11 (-81005383912853) true).map Grid.toRows)
private def box11985_10_gram15_right : Option (Grid 12) := box11985_10_gram15_rightRows.map Grid.ofRows
private theorem box11985_10_gram15_right_eq : splitChild? row11985Orientation.signs box11985_10_gram15_run0 0 0 5 11 (-81005383912853) true = box11985_10_gram15_right := by decide +kernel

private def box11985_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_10_gram15_left.bind (run row11985Orientation.signs 28 0x90424271724174212130321042b921b8429792b6b29672a58295b194719497b281b2b172917274ba92b6b296a7b5a2b592b582b572b5b495))).map Grid.toRows)
private def box11985_10_gram16_run0 : Option (Grid 12) := box11985_10_gram16_run0Rows.map Grid.ofRows
private theorem box11985_10_gram16_run0_eq : (box11985_10_gram15_left.bind (run row11985Orientation.signs 28 0x90424271724174212130321042b921b8429792b6b29672a58295b194719497b281b2b172917274ba92b6b296a7b5a2b592b582b572b5b495)) = box11985_10_gram16_run0 := by decide +kernel

private theorem box11985_10_gram16_run : box11985_10_gram15_left.bind (run row11985Orientation.signs 28 0x90424271724174212130321042b921b8429792b6b29672a58295b194719497b281b2b172917274ba92b6b296a7b5a2b592b582b572b5b495) = box11985_10_gram16_run0 :=
  box11985_10_gram16_run0_eq

def box11985_10_gram16 : Tree 12 := .close 28 0x90424271724174212130321042b921b8429792b6b29672a58295b194719497b281b2b172917274ba92b6b296a7b5a2b592b582b572b5b495
private theorem box11985_10_gram16_checked : box11985_10_gram16.checkToFrom row11985Orientation.signs (fun _ => false) box11985_10_gram15_left = true :=
  Tree.checkToFrom_close_eq box11985_10_gram16_run (by decide +kernel)

private def box11985_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_10_gram15_right.bind (run row11985Orientation.signs 15 0x917471839172817287b572a587957194917287ba74ba92b6a7b597b5a2b5))).map Grid.toRows)
private def box11985_10_gram17_run0 : Option (Grid 12) := box11985_10_gram17_run0Rows.map Grid.ofRows
private theorem box11985_10_gram17_run0_eq : (box11985_10_gram15_right.bind (run row11985Orientation.signs 15 0x917471839172817287b572a587957194917287ba74ba92b6a7b597b5a2b5)) = box11985_10_gram17_run0 := by decide +kernel

private theorem box11985_10_gram17_run : box11985_10_gram15_right.bind (run row11985Orientation.signs 15 0x917471839172817287b572a587957194917287ba74ba92b6a7b597b5a2b5) = box11985_10_gram17_run0 :=
  box11985_10_gram17_run0_eq

def box11985_10_gram17 : Tree 12 := .close 15 0x917471839172817287b572a587957194917287ba74ba92b6a7b597b5a2b5
private theorem box11985_10_gram17_checked : box11985_10_gram17.checkToFrom row11985Orientation.signs (fun _ => false) box11985_10_gram15_right = true :=
  Tree.checkToFrom_close_eq box11985_10_gram17_run (by decide +kernel)

def box11985_10_gram15 : Tree 12 := .split 14 0xb2968295a285b194917292b6b2964296829592b6b29692b5b4957495 5 11 (-81005383912853) box11985_10_gram16 box11985_10_gram17
private theorem box11985_10_gram15_checked : box11985_10_gram15.checkToFrom row11985Orientation.signs (fun _ => false) box11985_10_gram14_left = true :=
  Tree.checkToFrom_split_eq box11985_10_gram15_run box11985_10_gram15_left_eq box11985_10_gram15_right_eq box11985_10_gram16_checked box11985_10_gram17_checked

private def box11985_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_10_gram14_right.bind (run row11985Orientation.signs 13 0x92b6b285829592b6b285829592b6b28587ba97b5b8958295a975))).map Grid.toRows)
private def box11985_10_gram18_run0 : Option (Grid 12) := box11985_10_gram18_run0Rows.map Grid.ofRows
private theorem box11985_10_gram18_run0_eq : (box11985_10_gram14_right.bind (run row11985Orientation.signs 13 0x92b6b285829592b6b285829592b6b28587ba97b5b8958295a975)) = box11985_10_gram18_run0 := by decide +kernel

private theorem box11985_10_gram18_run : box11985_10_gram14_right.bind (run row11985Orientation.signs 13 0x92b6b285829592b6b285829592b6b28587ba97b5b8958295a975) = box11985_10_gram18_run0 :=
  box11985_10_gram18_run0_eq

private def box11985_10_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_10_gram18_run0 0 0 5 11 (-81005383912853) false).map Grid.toRows)
private def box11985_10_gram18_left : Option (Grid 12) := box11985_10_gram18_leftRows.map Grid.ofRows
private theorem box11985_10_gram18_left_eq : splitChild? row11985Orientation.signs box11985_10_gram18_run0 0 0 5 11 (-81005383912853) false = box11985_10_gram18_left := by decide +kernel

private def box11985_10_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_10_gram18_run0 0 0 5 11 (-81005383912853) true).map Grid.toRows)
private def box11985_10_gram18_right : Option (Grid 12) := box11985_10_gram18_rightRows.map Grid.ofRows
private theorem box11985_10_gram18_right_eq : splitChild? row11985Orientation.signs box11985_10_gram18_run0 0 0 5 11 (-81005383912853) true = box11985_10_gram18_right := by decide +kernel

private def box11985_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_10_gram18_left.bind (run row11985Orientation.signs 24 0x719491722130321074ba219792b6b296b495728591a454baa19792b6b296a9b5a7b597b587b592b582b5b895b4959172))).map Grid.toRows)
private def box11985_10_gram19_run0 : Option (Grid 12) := box11985_10_gram19_run0Rows.map Grid.ofRows
private theorem box11985_10_gram19_run0_eq : (box11985_10_gram18_left.bind (run row11985Orientation.signs 24 0x719491722130321074ba219792b6b296b495728591a454baa19792b6b296a9b5a7b597b587b592b582b5b895b4959172)) = box11985_10_gram19_run0 := by decide +kernel

private theorem box11985_10_gram19_run : box11985_10_gram18_left.bind (run row11985Orientation.signs 24 0x719491722130321074ba219792b6b296b495728591a454baa19792b6b296a9b5a7b597b587b592b582b5b895b4959172) = box11985_10_gram19_run0 :=
  box11985_10_gram19_run0_eq

def box11985_10_gram19 : Tree 12 := .close 24 0x719491722130321074ba219792b6b296b495728591a454baa19792b6b296a9b5a7b597b587b592b582b5b895b4959172
private theorem box11985_10_gram19_checked : box11985_10_gram19.checkToFrom row11985Orientation.signs (fun _ => false) box11985_10_gram18_left = true :=
  Tree.checkToFrom_close_eq box11985_10_gram19_run (by decide +kernel)

private def box11985_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_10_gram18_right.bind (run row11985Orientation.signs 1 0xa7b5))).map Grid.toRows)
private def box11985_10_gram20_run0 : Option (Grid 12) := box11985_10_gram20_run0Rows.map Grid.ofRows
private theorem box11985_10_gram20_run0_eq : (box11985_10_gram18_right.bind (run row11985Orientation.signs 1 0xa7b5)) = box11985_10_gram20_run0 := by decide +kernel

private theorem box11985_10_gram20_run : box11985_10_gram18_right.bind (run row11985Orientation.signs 1 0xa7b5) = box11985_10_gram20_run0 :=
  box11985_10_gram20_run0_eq

private def box11985_10_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_10_gram20_run0 0 0 5 9 (-74485903912859) false).map Grid.toRows)
private def box11985_10_gram20_left : Option (Grid 12) := box11985_10_gram20_leftRows.map Grid.ofRows
private theorem box11985_10_gram20_left_eq : splitChild? row11985Orientation.signs box11985_10_gram20_run0 0 0 5 9 (-74485903912859) false = box11985_10_gram20_left := by decide +kernel

private def box11985_10_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_10_gram20_run0 0 0 5 9 (-74485903912859) true).map Grid.toRows)
private def box11985_10_gram20_right : Option (Grid 12) := box11985_10_gram20_rightRows.map Grid.ofRows
private theorem box11985_10_gram20_right_eq : splitChild? row11985Orientation.signs box11985_10_gram20_run0 0 0 5 9 (-74485903912859) true = box11985_10_gram20_right := by decide +kernel

private def box11985_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_10_gram20_left.bind (run row11985Orientation.signs 8 0x21979265917474ba65b9b4a9a9b597b5))).map Grid.toRows)
private def box11985_10_gram21_run0 : Option (Grid 12) := box11985_10_gram21_run0Rows.map Grid.ofRows
private theorem box11985_10_gram21_run0_eq : (box11985_10_gram20_left.bind (run row11985Orientation.signs 8 0x21979265917474ba65b9b4a9a9b597b5)) = box11985_10_gram21_run0 := by decide +kernel

private theorem box11985_10_gram21_run : box11985_10_gram20_left.bind (run row11985Orientation.signs 8 0x21979265917474ba65b9b4a9a9b597b5) = box11985_10_gram21_run0 :=
  box11985_10_gram21_run0_eq

def box11985_10_gram21 : Tree 12 := .close 8 0x21979265917474ba65b9b4a9a9b597b5
private theorem box11985_10_gram21_checked : box11985_10_gram21.checkToFrom row11985Orientation.signs (fun _ => false) box11985_10_gram20_left = true :=
  Tree.checkToFrom_close_eq box11985_10_gram21_run (by decide +kernel)

private def box11985_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_10_gram20_right.bind (run row11985Orientation.signs 8 0x21979265917474ba65b9b4a9a9b597b5))).map Grid.toRows)
private def box11985_10_gram22_run0 : Option (Grid 12) := box11985_10_gram22_run0Rows.map Grid.ofRows
private theorem box11985_10_gram22_run0_eq : (box11985_10_gram20_right.bind (run row11985Orientation.signs 8 0x21979265917474ba65b9b4a9a9b597b5)) = box11985_10_gram22_run0 := by decide +kernel

private theorem box11985_10_gram22_run : box11985_10_gram20_right.bind (run row11985Orientation.signs 8 0x21979265917474ba65b9b4a9a9b597b5) = box11985_10_gram22_run0 :=
  box11985_10_gram22_run0_eq

def box11985_10_gram22 : Tree 12 := .close 8 0x21979265917474ba65b9b4a9a9b597b5
private theorem box11985_10_gram22_checked : box11985_10_gram22.checkToFrom row11985Orientation.signs (fun _ => false) box11985_10_gram20_right = true :=
  Tree.checkToFrom_close_eq box11985_10_gram22_run (by decide +kernel)

def box11985_10_gram20 : Tree 12 := .split 1 0xa7b5 5 9 (-74485903912859) box11985_10_gram21 box11985_10_gram22
private theorem box11985_10_gram20_checked : box11985_10_gram20.checkToFrom row11985Orientation.signs (fun _ => false) box11985_10_gram18_right = true :=
  Tree.checkToFrom_split_eq box11985_10_gram20_run box11985_10_gram20_left_eq box11985_10_gram20_right_eq box11985_10_gram21_checked box11985_10_gram22_checked

def box11985_10_gram18 : Tree 12 := .split 13 0x92b6b285829592b6b285829592b6b28587ba97b5b8958295a975 5 11 (-81005383912853) box11985_10_gram19 box11985_10_gram20
private theorem box11985_10_gram18_checked : box11985_10_gram18.checkToFrom row11985Orientation.signs (fun _ => false) box11985_10_gram14_right = true :=
  Tree.checkToFrom_split_eq box11985_10_gram18_run box11985_10_gram18_left_eq box11985_10_gram18_right_eq box11985_10_gram19_checked box11985_10_gram20_checked

def box11985_10_gram14 : Tree 12 := .split 1 0xa7b5 5 9 (-84501940922581) box11985_10_gram15 box11985_10_gram18
private theorem box11985_10_gram14_checked : box11985_10_gram14.checkToFrom row11985Orientation.signs (fun _ => false) box11985_10_gram12_right = true :=
  Tree.checkToFrom_split_eq box11985_10_gram14_run box11985_10_gram14_left_eq box11985_10_gram14_right_eq box11985_10_gram15_checked box11985_10_gram18_checked

def box11985_10_gram12 : Tree 12 := .split 1 0x7495 5 11 (-92325316922573) box11985_10_gram13 box11985_10_gram14
private theorem box11985_10_gram12_checked : box11985_10_gram12.checkToFrom row11985Orientation.signs (fun _ => false) box11985_10_gram11_left = true :=
  Tree.checkToFrom_split_eq box11985_10_gram12_run box11985_10_gram12_left_eq box11985_10_gram12_right_eq box11985_10_gram13_checked box11985_10_gram14_checked

private theorem box11985_10_gram23_run : box11985_10_gram11_right.bind (run row11985Orientation.signs 0 0x0) = box11985_10_gram11_right :=
  run_from_zero row11985Orientation.signs 0 box11985_10_gram11_right

private def box11985_10_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_10_gram11_right 0 0 5 11 (-92325316922573) false).map Grid.toRows)
private def box11985_10_gram23_left : Option (Grid 12) := box11985_10_gram23_leftRows.map Grid.ofRows
private theorem box11985_10_gram23_left_eq : splitChild? row11985Orientation.signs box11985_10_gram11_right 0 0 5 11 (-92325316922573) false = box11985_10_gram23_left := by decide +kernel

private def box11985_10_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_10_gram11_right 0 0 5 11 (-92325316922573) true).map Grid.toRows)
private def box11985_10_gram23_right : Option (Grid 12) := box11985_10_gram23_rightRows.map Grid.ofRows
private theorem box11985_10_gram23_right_eq : splitChild? row11985Orientation.signs box11985_10_gram11_right 0 0 5 11 (-92325316922573) true = box11985_10_gram23_right := by decide +kernel

private def box11985_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_10_gram23_left.bind (run row11985Orientation.signs 8 0xa375873254ba53b853b7a7b582b5b495))).map Grid.toRows)
private def box11985_10_gram24_run0 : Option (Grid 12) := box11985_10_gram24_run0Rows.map Grid.ofRows
private theorem box11985_10_gram24_run0_eq : (box11985_10_gram23_left.bind (run row11985Orientation.signs 8 0xa375873254ba53b853b7a7b582b5b495)) = box11985_10_gram24_run0 := by decide +kernel

private theorem box11985_10_gram24_run : box11985_10_gram23_left.bind (run row11985Orientation.signs 8 0xa375873254ba53b853b7a7b582b5b495) = box11985_10_gram24_run0 :=
  box11985_10_gram24_run0_eq

private def box11985_10_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_10_gram24_run0 0 0 5 9 (-44437792883694) false).map Grid.toRows)
private def box11985_10_gram24_left : Option (Grid 12) := box11985_10_gram24_leftRows.map Grid.ofRows
private theorem box11985_10_gram24_left_eq : splitChild? row11985Orientation.signs box11985_10_gram24_run0 0 0 5 9 (-44437792883694) false = box11985_10_gram24_left := by decide +kernel

private def box11985_10_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_10_gram24_run0 0 0 5 9 (-44437792883694) true).map Grid.toRows)
private def box11985_10_gram24_right : Option (Grid 12) := box11985_10_gram24_rightRows.map Grid.ofRows
private theorem box11985_10_gram24_right_eq : splitChild? row11985Orientation.signs box11985_10_gram24_run0 0 0 5 9 (-44437792883694) true = box11985_10_gram24_right := by decide +kernel

private def box11985_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_10_gram24_left.bind (run row11985Orientation.signs 12 0x92b6b29692b6b29654ba92b6b29692b5b49574959385a975))).map Grid.toRows)
private def box11985_10_gram25_run0 : Option (Grid 12) := box11985_10_gram25_run0Rows.map Grid.ofRows
private theorem box11985_10_gram25_run0_eq : (box11985_10_gram24_left.bind (run row11985Orientation.signs 12 0x92b6b29692b6b29654ba92b6b29692b5b49574959385a975)) = box11985_10_gram25_run0 := by decide +kernel

private theorem box11985_10_gram25_run : box11985_10_gram24_left.bind (run row11985Orientation.signs 12 0x92b6b29692b6b29654ba92b6b29692b5b49574959385a975) = box11985_10_gram25_run0 :=
  box11985_10_gram25_run0_eq

private def box11985_10_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_10_gram25_run0 0 0 5 11 (-103645249932293) false).map Grid.toRows)
private def box11985_10_gram25_left : Option (Grid 12) := box11985_10_gram25_leftRows.map Grid.ofRows
private theorem box11985_10_gram25_left_eq : splitChild? row11985Orientation.signs box11985_10_gram25_run0 0 0 5 11 (-103645249932293) false = box11985_10_gram25_left := by decide +kernel

private def box11985_10_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_10_gram25_run0 0 0 5 11 (-103645249932293) true).map Grid.toRows)
private def box11985_10_gram25_right : Option (Grid 12) := box11985_10_gram25_rightRows.map Grid.ofRows
private theorem box11985_10_gram25_right_eq : splitChild? row11985Orientation.signs box11985_10_gram25_run0 0 0 5 11 (-103645249932293) true = box11985_10_gram25_right := by decide +kernel

private def box11985_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_10_gram25_left.bind (run row11985Orientation.signs 24 0x51a7a1975197a97591a451a4a1947194a1729172213074ba54ba3298a29792b6b296a9b5a7b597b5a2b592b582b5b495))).map Grid.toRows)
private def box11985_10_gram26_run0 : Option (Grid 12) := box11985_10_gram26_run0Rows.map Grid.ofRows
private theorem box11985_10_gram26_run0_eq : (box11985_10_gram25_left.bind (run row11985Orientation.signs 24 0x51a7a1975197a97591a451a4a1947194a1729172213074ba54ba3298a29792b6b296a9b5a7b597b5a2b592b582b5b495)) = box11985_10_gram26_run0 := by decide +kernel

private theorem box11985_10_gram26_run : box11985_10_gram25_left.bind (run row11985Orientation.signs 24 0x51a7a1975197a97591a451a4a1947194a1729172213074ba54ba3298a29792b6b296a9b5a7b597b5a2b592b582b5b495) = box11985_10_gram26_run0 :=
  box11985_10_gram26_run0_eq

def box11985_10_gram26 : Tree 12 := .close 24 0x51a7a1975197a97591a451a4a1947194a1729172213074ba54ba3298a29792b6b296a9b5a7b597b5a2b592b582b5b495
private theorem box11985_10_gram26_checked : box11985_10_gram26.checkToFrom row11985Orientation.signs (fun _ => false) box11985_10_gram25_left = true :=
  Tree.checkToFrom_close_eq box11985_10_gram26_run (by decide +kernel)

private def box11985_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_10_gram25_right.bind (run row11985Orientation.signs 12 0x91a7a19491749172728591a474baa9b597b587b5b895b495))).map Grid.toRows)
private def box11985_10_gram27_run0 : Option (Grid 12) := box11985_10_gram27_run0Rows.map Grid.ofRows
private theorem box11985_10_gram27_run0_eq : (box11985_10_gram25_right.bind (run row11985Orientation.signs 12 0x91a7a19491749172728591a474baa9b597b587b5b895b495)) = box11985_10_gram27_run0 := by decide +kernel

private theorem box11985_10_gram27_run : box11985_10_gram25_right.bind (run row11985Orientation.signs 12 0x91a7a19491749172728591a474baa9b597b587b5b895b495) = box11985_10_gram27_run0 :=
  box11985_10_gram27_run0_eq

def box11985_10_gram27 : Tree 12 := .close 12 0x91a7a19491749172728591a474baa9b597b587b5b895b495
private theorem box11985_10_gram27_checked : box11985_10_gram27.checkToFrom row11985Orientation.signs (fun _ => false) box11985_10_gram25_right = true :=
  Tree.checkToFrom_close_eq box11985_10_gram27_run (by decide +kernel)

def box11985_10_gram25 : Tree 12 := .split 12 0x92b6b29692b6b29654ba92b6b29692b5b49574959385a975 5 11 (-103645249932293) box11985_10_gram26 box11985_10_gram27
private theorem box11985_10_gram25_checked : box11985_10_gram25.checkToFrom row11985Orientation.signs (fun _ => false) box11985_10_gram24_left = true :=
  Tree.checkToFrom_split_eq box11985_10_gram25_run box11985_10_gram25_left_eq box11985_10_gram25_right_eq box11985_10_gram26_checked box11985_10_gram27_checked

private def box11985_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_10_gram24_right.bind (run row11985Orientation.signs 32 0x4031431043a64095908590a45062403163204310a0b843a6a364b054605450626320605450624031431060545062403143106054403150b843a6b07263a88695a085a975a875873265b98795b4958295))).map Grid.toRows)
private def box11985_10_gram28_run0 : Option (Grid 12) := box11985_10_gram28_run0Rows.map Grid.ofRows
private theorem box11985_10_gram28_run0_eq : (box11985_10_gram24_right.bind (run row11985Orientation.signs 32 0x4031431043a64095908590a45062403163204310a0b843a6a364b054605450626320605450624031431060545062403143106054403150b843a6b07263a88695a085a975a875873265b98795b4958295)) = box11985_10_gram28_run0 := by decide +kernel

private def box11985_10_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_10_gram28_run0.bind (run row11985Orientation.signs 8 0x4031431043a64095908590a450624031))).map Grid.toRows)
private def box11985_10_gram28_run32 : Option (Grid 12) := box11985_10_gram28_run32Rows.map Grid.ofRows
private theorem box11985_10_gram28_run32_eq : (box11985_10_gram28_run0.bind (run row11985Orientation.signs 8 0x4031431043a64095908590a450624031)) = box11985_10_gram28_run32 := by decide +kernel

private theorem box11985_10_gram28_run : box11985_10_gram24_right.bind (run row11985Orientation.signs 40 0x4031431043a64095908590a45062403163204310a0b843a6a364b054605450626320605450624031431060545062403143106054403150b843a6b07263a88695a085a975a875873265b98795b4958295) = box11985_10_gram28_run32 :=
  run_from_eq row11985Orientation.signs 32 8 0x4031431043a64095908590a45062403163204310a0b843a6a364b054605450626320605450624031431060545062403143106054403150b843a6b07263a88695a085a975a875873265b98795b4958295 box11985_10_gram28_run0_eq (box11985_10_gram28_run32_eq)

def box11985_10_gram28 : Tree 12 := .close 40 0x4031431043a64095908590a45062403163204310a0b843a6a364b054605450626320605450624031431060545062403143106054403150b843a6b07263a88695a085a975a875873265b98795b4958295
private theorem box11985_10_gram28_checked : box11985_10_gram28.checkToFrom row11985Orientation.signs (fun _ => false) box11985_10_gram24_right = true :=
  Tree.checkToFrom_close_eq box11985_10_gram28_run (by decide +kernel)

def box11985_10_gram24 : Tree 12 := .split 8 0xa375873254ba53b853b7a7b582b5b495 5 9 (-44437792883694) box11985_10_gram25 box11985_10_gram28
private theorem box11985_10_gram24_checked : box11985_10_gram24.checkToFrom row11985Orientation.signs (fun _ => false) box11985_10_gram23_left = true :=
  Tree.checkToFrom_split_eq box11985_10_gram24_run box11985_10_gram24_left_eq box11985_10_gram24_right_eq box11985_10_gram25_checked box11985_10_gram28_checked

private def box11985_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_10_gram23_right.bind (run row11985Orientation.signs 1 0xa7b5))).map Grid.toRows)
private def box11985_10_gram29_run0 : Option (Grid 12) := box11985_10_gram29_run0Rows.map Grid.ofRows
private theorem box11985_10_gram29_run0_eq : (box11985_10_gram23_right.bind (run row11985Orientation.signs 1 0xa7b5)) = box11985_10_gram29_run0 := by decide +kernel

private theorem box11985_10_gram29_run : box11985_10_gram23_right.bind (run row11985Orientation.signs 1 0xa7b5) = box11985_10_gram29_run0 :=
  box11985_10_gram29_run0_eq

private def box11985_10_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_10_gram29_run0 0 0 5 9 (-44437792883694) false).map Grid.toRows)
private def box11985_10_gram29_left : Option (Grid 12) := box11985_10_gram29_leftRows.map Grid.ofRows
private theorem box11985_10_gram29_left_eq : splitChild? row11985Orientation.signs box11985_10_gram29_run0 0 0 5 9 (-44437792883694) false = box11985_10_gram29_left := by decide +kernel

private def box11985_10_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_10_gram29_run0 0 0 5 9 (-44437792883694) true).map Grid.toRows)
private def box11985_10_gram29_right : Option (Grid 12) := box11985_10_gram29_rightRows.map Grid.ofRows
private theorem box11985_10_gram29_right_eq : splitChild? row11985Orientation.signs box11985_10_gram29_run0 0 0 5 9 (-44437792883694) true = box11985_10_gram29_right := by decide +kernel

private def box11985_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_10_gram29_left.bind (run row11985Orientation.signs 1 0xa975))).map Grid.toRows)
private def box11985_10_gram30_run0 : Option (Grid 12) := box11985_10_gram30_run0Rows.map Grid.ofRows
private theorem box11985_10_gram30_run0_eq : (box11985_10_gram29_left.bind (run row11985Orientation.signs 1 0xa975)) = box11985_10_gram30_run0 := by decide +kernel

private theorem box11985_10_gram30_run : box11985_10_gram29_left.bind (run row11985Orientation.signs 1 0xa975) = box11985_10_gram30_run0 :=
  box11985_10_gram30_run0_eq

private def box11985_10_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_10_gram30_run0 0 0 5 11 (-81005383912853) false).map Grid.toRows)
private def box11985_10_gram30_left : Option (Grid 12) := box11985_10_gram30_leftRows.map Grid.ofRows
private theorem box11985_10_gram30_left_eq : splitChild? row11985Orientation.signs box11985_10_gram30_run0 0 0 5 11 (-81005383912853) false = box11985_10_gram30_left := by decide +kernel

private def box11985_10_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_10_gram30_run0 0 0 5 11 (-81005383912853) true).map Grid.toRows)
private def box11985_10_gram30_right : Option (Grid 12) := box11985_10_gram30_rightRows.map Grid.ofRows
private theorem box11985_10_gram30_right_eq : splitChild? row11985Orientation.signs box11985_10_gram30_run0 0 0 5 11 (-81005383912853) true = box11985_10_gram30_right := by decide +kernel

private def box11985_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_10_gram30_left.bind (run row11985Orientation.signs 13 0x91a7a19491749172926591a474ba65b9b4a9a9b5a7b597b5b495))).map Grid.toRows)
private def box11985_10_gram31_run0 : Option (Grid 12) := box11985_10_gram31_run0Rows.map Grid.ofRows
private theorem box11985_10_gram31_run0_eq : (box11985_10_gram30_left.bind (run row11985Orientation.signs 13 0x91a7a19491749172926591a474ba65b9b4a9a9b5a7b597b5b495)) = box11985_10_gram31_run0 := by decide +kernel

private theorem box11985_10_gram31_run : box11985_10_gram30_left.bind (run row11985Orientation.signs 13 0x91a7a19491749172926591a474ba65b9b4a9a9b5a7b597b5b495) = box11985_10_gram31_run0 :=
  box11985_10_gram31_run0_eq

def box11985_10_gram31 : Tree 12 := .close 13 0x91a7a19491749172926591a474ba65b9b4a9a9b5a7b597b5b495
private theorem box11985_10_gram31_checked : box11985_10_gram31.checkToFrom row11985Orientation.signs (fun _ => false) box11985_10_gram30_left = true :=
  Tree.checkToFrom_close_eq box11985_10_gram31_run (by decide +kernel)

private def box11985_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_10_gram30_right.bind (run row11985Orientation.signs 15 0x7194917491722130321074ba2197b495926591a465b9b4a9a9b5a7b597b5))).map Grid.toRows)
private def box11985_10_gram32_run0 : Option (Grid 12) := box11985_10_gram32_run0Rows.map Grid.ofRows
private theorem box11985_10_gram32_run0_eq : (box11985_10_gram30_right.bind (run row11985Orientation.signs 15 0x7194917491722130321074ba2197b495926591a465b9b4a9a9b5a7b597b5)) = box11985_10_gram32_run0 := by decide +kernel

private theorem box11985_10_gram32_run : box11985_10_gram30_right.bind (run row11985Orientation.signs 15 0x7194917491722130321074ba2197b495926591a465b9b4a9a9b5a7b597b5) = box11985_10_gram32_run0 :=
  box11985_10_gram32_run0_eq

def box11985_10_gram32 : Tree 12 := .close 15 0x7194917491722130321074ba2197b495926591a465b9b4a9a9b5a7b597b5
private theorem box11985_10_gram32_checked : box11985_10_gram32.checkToFrom row11985Orientation.signs (fun _ => false) box11985_10_gram30_right = true :=
  Tree.checkToFrom_close_eq box11985_10_gram32_run (by decide +kernel)

def box11985_10_gram30 : Tree 12 := .split 1 0xa975 5 11 (-81005383912853) box11985_10_gram31 box11985_10_gram32
private theorem box11985_10_gram30_checked : box11985_10_gram30.checkToFrom row11985Orientation.signs (fun _ => false) box11985_10_gram29_left = true :=
  Tree.checkToFrom_split_eq box11985_10_gram30_run box11985_10_gram30_left_eq box11985_10_gram30_right_eq box11985_10_gram31_checked box11985_10_gram32_checked

private def box11985_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_10_gram29_right.bind (run row11985Orientation.signs 6 0x7295926591a465b9a9b5a975))).map Grid.toRows)
private def box11985_10_gram33_run0 : Option (Grid 12) := box11985_10_gram33_run0Rows.map Grid.ofRows
private theorem box11985_10_gram33_run0_eq : (box11985_10_gram29_right.bind (run row11985Orientation.signs 6 0x7295926591a465b9a9b5a975)) = box11985_10_gram33_run0 := by decide +kernel

private theorem box11985_10_gram33_run : box11985_10_gram29_right.bind (run row11985Orientation.signs 6 0x7295926591a465b9a9b5a975) = box11985_10_gram33_run0 :=
  box11985_10_gram33_run0_eq

private def box11985_10_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_10_gram33_run0 0 0 5 11 (-81005383912853) false).map Grid.toRows)
private def box11985_10_gram33_left : Option (Grid 12) := box11985_10_gram33_leftRows.map Grid.ofRows
private theorem box11985_10_gram33_left_eq : splitChild? row11985Orientation.signs box11985_10_gram33_run0 0 0 5 11 (-81005383912853) false = box11985_10_gram33_left := by decide +kernel

private def box11985_10_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_10_gram33_run0 0 0 5 11 (-81005383912853) true).map Grid.toRows)
private def box11985_10_gram33_right : Option (Grid 12) := box11985_10_gram33_rightRows.map Grid.ofRows
private theorem box11985_10_gram33_right_eq : splitChild? row11985Orientation.signs box11985_10_gram33_run0 0 0 5 11 (-81005383912853) true = box11985_10_gram33_right := by decide +kernel

private def box11985_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_10_gram33_left.bind (run row11985Orientation.signs 15 0xb1a7b197b1a4a194719491722130321074bab4a92197a9b5a7b597b5b495))).map Grid.toRows)
private def box11985_10_gram34_run0 : Option (Grid 12) := box11985_10_gram34_run0Rows.map Grid.ofRows
private theorem box11985_10_gram34_run0_eq : (box11985_10_gram33_left.bind (run row11985Orientation.signs 15 0xb1a7b197b1a4a194719491722130321074bab4a92197a9b5a7b597b5b495)) = box11985_10_gram34_run0 := by decide +kernel

private theorem box11985_10_gram34_run : box11985_10_gram33_left.bind (run row11985Orientation.signs 15 0xb1a7b197b1a4a194719491722130321074bab4a92197a9b5a7b597b5b495) = box11985_10_gram34_run0 :=
  box11985_10_gram34_run0_eq

def box11985_10_gram34 : Tree 12 := .close 15 0xb1a7b197b1a4a194719491722130321074bab4a92197a9b5a7b597b5b495
private theorem box11985_10_gram34_checked : box11985_10_gram34.checkToFrom row11985Orientation.signs (fun _ => false) box11985_10_gram33_left = true :=
  Tree.checkToFrom_close_eq box11985_10_gram34_run (by decide +kernel)

private def box11985_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_10_gram33_right.bind (run row11985Orientation.signs 15 0x91b7b1a791a7b1a4a194719491722130321074bab4a92197a9b5a7b597b5))).map Grid.toRows)
private def box11985_10_gram35_run0 : Option (Grid 12) := box11985_10_gram35_run0Rows.map Grid.ofRows
private theorem box11985_10_gram35_run0_eq : (box11985_10_gram33_right.bind (run row11985Orientation.signs 15 0x91b7b1a791a7b1a4a194719491722130321074bab4a92197a9b5a7b597b5)) = box11985_10_gram35_run0 := by decide +kernel

private theorem box11985_10_gram35_run : box11985_10_gram33_right.bind (run row11985Orientation.signs 15 0x91b7b1a791a7b1a4a194719491722130321074bab4a92197a9b5a7b597b5) = box11985_10_gram35_run0 :=
  box11985_10_gram35_run0_eq

def box11985_10_gram35 : Tree 12 := .close 15 0x91b7b1a791a7b1a4a194719491722130321074bab4a92197a9b5a7b597b5
private theorem box11985_10_gram35_checked : box11985_10_gram35.checkToFrom row11985Orientation.signs (fun _ => false) box11985_10_gram33_right = true :=
  Tree.checkToFrom_close_eq box11985_10_gram35_run (by decide +kernel)

def box11985_10_gram33 : Tree 12 := .split 6 0x7295926591a465b9a9b5a975 5 11 (-81005383912853) box11985_10_gram34 box11985_10_gram35
private theorem box11985_10_gram33_checked : box11985_10_gram33.checkToFrom row11985Orientation.signs (fun _ => false) box11985_10_gram29_right = true :=
  Tree.checkToFrom_split_eq box11985_10_gram33_run box11985_10_gram33_left_eq box11985_10_gram33_right_eq box11985_10_gram34_checked box11985_10_gram35_checked

def box11985_10_gram29 : Tree 12 := .split 1 0xa7b5 5 9 (-44437792883694) box11985_10_gram30 box11985_10_gram33
private theorem box11985_10_gram29_checked : box11985_10_gram29.checkToFrom row11985Orientation.signs (fun _ => false) box11985_10_gram23_right = true :=
  Tree.checkToFrom_split_eq box11985_10_gram29_run box11985_10_gram29_left_eq box11985_10_gram29_right_eq box11985_10_gram30_checked box11985_10_gram33_checked

def box11985_10_gram23 : Tree 12 := .split 0 0x0 5 11 (-92325316922573) box11985_10_gram24 box11985_10_gram29
private theorem box11985_10_gram23_checked : box11985_10_gram23.checkToFrom row11985Orientation.signs (fun _ => false) box11985_10_gram11_right = true :=
  Tree.checkToFrom_split_eq box11985_10_gram23_run box11985_10_gram23_left_eq box11985_10_gram23_right_eq box11985_10_gram24_checked box11985_10_gram29_checked

def box11985_10_gram11 : Tree 12 := .split 1 0xb495 5 9 (-64469866903137) box11985_10_gram12 box11985_10_gram23
private theorem box11985_10_gram11_checked : box11985_10_gram11.checkToFrom row11985Orientation.signs (fun _ => false) box11985_10_gram10_left = true :=
  Tree.checkToFrom_split_eq box11985_10_gram11_run box11985_10_gram11_left_eq box11985_10_gram11_right_eq box11985_10_gram12_checked box11985_10_gram23_checked

private def box11985_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_10_gram10_right.bind (run row11985Orientation.signs 7 0xa7b5b5a7a7b5b5a7a7b5b5a7a7b5))).map Grid.toRows)
private def box11985_10_gram36_run0 : Option (Grid 12) := box11985_10_gram36_run0Rows.map Grid.ofRows
private theorem box11985_10_gram36_run0_eq : (box11985_10_gram10_right.bind (run row11985Orientation.signs 7 0xa7b5b5a7a7b5b5a7a7b5b5a7a7b5)) = box11985_10_gram36_run0 := by decide +kernel

private theorem box11985_10_gram36_run : box11985_10_gram10_right.bind (run row11985Orientation.signs 7 0xa7b5b5a7a7b5b5a7a7b5b5a7a7b5) = box11985_10_gram36_run0 :=
  box11985_10_gram36_run0_eq

def box11985_10_gram36 : Tree 12 := .close 7 0xa7b5b5a7a7b5b5a7a7b5b5a7a7b5
private theorem box11985_10_gram36_checked : box11985_10_gram36.checkToFrom row11985Orientation.signs (fun _ => false) box11985_10_gram10_right = true :=
  Tree.checkToFrom_close_eq box11985_10_gram36_run (by decide +kernel)

def box11985_10_gram10 : Tree 12 := .split 0 0x0 5 11 (-69685450903132) box11985_10_gram11 box11985_10_gram36
private theorem box11985_10_gram10_checked : box11985_10_gram10.checkToFrom row11985Orientation.signs (fun _ => false) box11985_10_gram6_right = true :=
  Tree.checkToFrom_split_eq box11985_10_gram10_run box11985_10_gram10_left_eq box11985_10_gram10_right_eq box11985_10_gram11_checked box11985_10_gram36_checked

def box11985_10_gram6 : Tree 12 := .split 0 0x0 5 9 (-104534014942024) box11985_10_gram7 box11985_10_gram10
private theorem box11985_10_gram6_checked : box11985_10_gram6.checkToFrom row11985Orientation.signs (fun _ => false) box11985_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box11985_10_gram6_run box11985_10_gram6_left_eq box11985_10_gram6_right_eq box11985_10_gram7_checked box11985_10_gram10_checked

def box11985_10_gram0 : Tree 12 := .split 7 0x2130a3b892b6b276b37263723270 5 11 (-114965182942013) box11985_10_gram1 box11985_10_gram6
private theorem box11985_10_gram0_checked : box11985_10_gram0.checkToFrom row11985Orientation.signs (fun _ => false) box11985_10_start = true :=
  Tree.checkToFrom_split_eq box11985_10_gram0_run box11985_10_gram0_left_eq box11985_10_gram0_right_eq box11985_10_gram1_checked box11985_10_gram6_checked

def box11985_10 : CoherenceTree 12 := .box box11985_10_gram0

theorem box11985_10_checked : box11985_10.withAngles row11985Pattern row11985Orientation.signs row11985Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11985Pattern) (s := row11985Orientation.signs) (cuts := row11985Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box11985_10_gram0)
    box11985_10_start_eq box11985_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
