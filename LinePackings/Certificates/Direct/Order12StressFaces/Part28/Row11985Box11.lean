module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11985Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11985Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11985 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11985_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11985Pattern row11985Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box11985_11_start : Option (Grid 12) := box11985_11_startRows.map Grid.ofRows
private theorem box11985_11_start_eq : (some (angleStart row11985Pattern row11985Cuts (207851678114774, 208221114021707))) = box11985_11_start := by decide +kernel

private def box11985_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_11_start.bind (run row11985Orientation.signs 6 0x2130a3b842a6b37263723270))).map Grid.toRows)
private def box11985_11_gram0_run0 : Option (Grid 12) := box11985_11_gram0_run0Rows.map Grid.ofRows
private theorem box11985_11_gram0_run0_eq : (box11985_11_start.bind (run row11985Orientation.signs 6 0x2130a3b842a6b37263723270)) = box11985_11_gram0_run0 := by decide +kernel

private theorem box11985_11_gram0_run : box11985_11_start.bind (run row11985Orientation.signs 6 0x2130a3b842a6b37263723270) = box11985_11_gram0_run0 :=
  box11985_11_gram0_run0_eq

private def box11985_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_11_gram0_run0 0 0 5 11 (-115052523533645) false).map Grid.toRows)
private def box11985_11_gram0_left : Option (Grid 12) := box11985_11_gram0_leftRows.map Grid.ofRows
private theorem box11985_11_gram0_left_eq : splitChild? row11985Orientation.signs box11985_11_gram0_run0 0 0 5 11 (-115052523533645) false = box11985_11_gram0_left := by decide +kernel

private def box11985_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_11_gram0_run0 0 0 5 11 (-115052523533645) true).map Grid.toRows)
private def box11985_11_gram0_right : Option (Grid 12) := box11985_11_gram0_rightRows.map Grid.ofRows
private theorem box11985_11_gram0_right_eq : splitChild? row11985Orientation.signs box11985_11_gram0_run0 0 0 5 11 (-115052523533645) true = box11985_11_gram0_right := by decide +kernel

private def box11985_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_11_gram0_left.bind (run row11985Orientation.signs 21 0x213042b992b6b296328592b6b29682b5875354ba53b792b6b596b296429665ba53b892b6b29692b5b495))).map Grid.toRows)
private def box11985_11_gram1_run0 : Option (Grid 12) := box11985_11_gram1_run0Rows.map Grid.ofRows
private theorem box11985_11_gram1_run0_eq : (box11985_11_gram0_left.bind (run row11985Orientation.signs 21 0x213042b992b6b296328592b6b29682b5875354ba53b792b6b596b296429665ba53b892b6b29692b5b495)) = box11985_11_gram1_run0 := by decide +kernel

private theorem box11985_11_gram1_run : box11985_11_gram0_left.bind (run row11985Orientation.signs 21 0x213042b992b6b296328592b6b29682b5875354ba53b792b6b596b296429665ba53b892b6b29692b5b495) = box11985_11_gram1_run0 :=
  box11985_11_gram1_run0_eq

private def box11985_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_11_gram1_run0 0 0 5 9 (-62647713119346) false).map Grid.toRows)
private def box11985_11_gram1_left : Option (Grid 12) := box11985_11_gram1_leftRows.map Grid.ofRows
private theorem box11985_11_gram1_left_eq : splitChild? row11985Orientation.signs box11985_11_gram1_run0 0 0 5 9 (-62647713119346) false = box11985_11_gram1_left := by decide +kernel

private def box11985_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_11_gram1_run0 0 0 5 9 (-62647713119346) true).map Grid.toRows)
private def box11985_11_gram1_right : Option (Grid 12) := box11985_11_gram1_rightRows.map Grid.ofRows
private theorem box11985_11_gram1_right_eq : splitChild? row11985Orientation.signs box11985_11_gram1_run0 0 0 5 9 (-62647713119346) true = box11985_11_gram1_right := by decide +kernel

private def box11985_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_11_gram1_left.bind (run row11985Orientation.signs 3 0x92b6b29692b5))).map Grid.toRows)
private def box11985_11_gram2_run0 : Option (Grid 12) := box11985_11_gram2_run0Rows.map Grid.ofRows
private theorem box11985_11_gram2_run0_eq : (box11985_11_gram1_left.bind (run row11985Orientation.signs 3 0x92b6b29692b5)) = box11985_11_gram2_run0 := by decide +kernel

private theorem box11985_11_gram2_run : box11985_11_gram1_left.bind (run row11985Orientation.signs 3 0x92b6b29692b5) = box11985_11_gram2_run0 :=
  box11985_11_gram2_run0_eq

def box11985_11_gram2 : Tree 12 := .close 3 0x92b6b29692b5
private theorem box11985_11_gram2_checked : box11985_11_gram2.checkToFrom row11985Orientation.signs (fun _ => false) box11985_11_gram1_left = true :=
  Tree.checkToFrom_close_eq box11985_11_gram2_run (by decide +kernel)

private def box11985_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_11_gram1_right.bind (run row11985Orientation.signs 13 0x9354934143204395934140314395937291727285879542959385))).map Grid.toRows)
private def box11985_11_gram3_run0 : Option (Grid 12) := box11985_11_gram3_run0Rows.map Grid.ofRows
private theorem box11985_11_gram3_run0_eq : (box11985_11_gram1_right.bind (run row11985Orientation.signs 13 0x9354934143204395934140314395937291727285879542959385)) = box11985_11_gram3_run0 := by decide +kernel

private theorem box11985_11_gram3_run : box11985_11_gram1_right.bind (run row11985Orientation.signs 13 0x9354934143204395934140314395937291727285879542959385) = box11985_11_gram3_run0 :=
  box11985_11_gram3_run0_eq

def box11985_11_gram3 : Tree 12 := .close 13 0x9354934143204395934140314395937291727285879542959385
private theorem box11985_11_gram3_checked : box11985_11_gram3.checkToFrom row11985Orientation.signs (fun _ => false) box11985_11_gram1_right = true :=
  Tree.checkToFrom_close_eq box11985_11_gram3_run (by decide +kernel)

def box11985_11_gram1 : Tree 12 := .split 21 0x213042b992b6b296328592b6b29682b5875354ba53b792b6b596b296429665ba53b892b6b29692b5b495 5 9 (-62647713119346) box11985_11_gram2 box11985_11_gram3
private theorem box11985_11_gram1_checked : box11985_11_gram1.checkToFrom row11985Orientation.signs (fun _ => false) box11985_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box11985_11_gram1_run box11985_11_gram1_left_eq box11985_11_gram1_right_eq box11985_11_gram2_checked box11985_11_gram3_checked

private theorem box11985_11_gram4_run : box11985_11_gram0_right.bind (run row11985Orientation.signs 0 0x0) = box11985_11_gram0_right :=
  run_from_zero row11985Orientation.signs 0 box11985_11_gram0_right

private def box11985_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_11_gram0_right 0 0 5 9 (-104621508048947) false).map Grid.toRows)
private def box11985_11_gram4_left : Option (Grid 12) := box11985_11_gram4_leftRows.map Grid.ofRows
private theorem box11985_11_gram4_left_eq : splitChild? row11985Orientation.signs box11985_11_gram0_right 0 0 5 9 (-104621508048947) false = box11985_11_gram4_left := by decide +kernel

private def box11985_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_11_gram0_right 0 0 5 9 (-104621508048947) true).map Grid.toRows)
private def box11985_11_gram4_right : Option (Grid 12) := box11985_11_gram4_rightRows.map Grid.ofRows
private theorem box11985_11_gram4_right_eq : splitChild? row11985Orientation.signs box11985_11_gram0_right 0 0 5 9 (-104621508048947) true = box11985_11_gram4_right := by decide +kernel

private def box11985_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_11_gram4_left.bind (run row11985Orientation.signs 5 0x92b6b296b49574959275))).map Grid.toRows)
private def box11985_11_gram5_run0 : Option (Grid 12) := box11985_11_gram5_run0Rows.map Grid.ofRows
private theorem box11985_11_gram5_run0_eq : (box11985_11_gram4_left.bind (run row11985Orientation.signs 5 0x92b6b296b49574959275)) = box11985_11_gram5_run0 := by decide +kernel

private theorem box11985_11_gram5_run : box11985_11_gram4_left.bind (run row11985Orientation.signs 5 0x92b6b296b49574959275) = box11985_11_gram5_run0 :=
  box11985_11_gram5_run0_eq

private def box11985_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_11_gram5_run0 0 0 5 11 (-70274246969372) false).map Grid.toRows)
private def box11985_11_gram5_left : Option (Grid 12) := box11985_11_gram5_leftRows.map Grid.ofRows
private theorem box11985_11_gram5_left_eq : splitChild? row11985Orientation.signs box11985_11_gram5_run0 0 0 5 11 (-70274246969372) false = box11985_11_gram5_left := by decide +kernel

private def box11985_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_11_gram5_run0 0 0 5 11 (-70274246969372) true).map Grid.toRows)
private def box11985_11_gram5_right : Option (Grid 12) := box11985_11_gram5_rightRows.map Grid.ofRows
private theorem box11985_11_gram5_right_eq : splitChild? row11985Orientation.signs box11985_11_gram5_run0 0 0 5 11 (-70274246969372) true = box11985_11_gram5_right := by decide +kernel

private def box11985_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_11_gram5_left.bind (run row11985Orientation.signs 23 0x9042427172412130321074ba42b921b892b6b296a7b58295b19495b2b592b1729172b14242b992b6b29692b5b495))).map Grid.toRows)
private def box11985_11_gram6_run0 : Option (Grid 12) := box11985_11_gram6_run0Rows.map Grid.ofRows
private theorem box11985_11_gram6_run0_eq : (box11985_11_gram5_left.bind (run row11985Orientation.signs 23 0x9042427172412130321074ba42b921b892b6b296a7b58295b19495b2b592b1729172b14242b992b6b29692b5b495)) = box11985_11_gram6_run0 := by decide +kernel

private theorem box11985_11_gram6_run : box11985_11_gram5_left.bind (run row11985Orientation.signs 23 0x9042427172412130321074ba42b921b892b6b296a7b58295b19495b2b592b1729172b14242b992b6b29692b5b495) = box11985_11_gram6_run0 :=
  box11985_11_gram6_run0_eq

def box11985_11_gram6 : Tree 12 := .close 23 0x9042427172412130321074ba42b921b892b6b296a7b58295b19495b2b592b1729172b14242b992b6b29692b5b495
private theorem box11985_11_gram6_checked : box11985_11_gram6.checkToFrom row11985Orientation.signs (fun _ => false) box11985_11_gram5_left = true :=
  Tree.checkToFrom_close_eq box11985_11_gram6_run (by decide +kernel)

private def box11985_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_11_gram5_right.bind (run row11985Orientation.signs 9 0x3120219792b6b29692b5917474bab5a7a7b5))).map Grid.toRows)
private def box11985_11_gram7_run0 : Option (Grid 12) := box11985_11_gram7_run0Rows.map Grid.ofRows
private theorem box11985_11_gram7_run0_eq : (box11985_11_gram5_right.bind (run row11985Orientation.signs 9 0x3120219792b6b29692b5917474bab5a7a7b5)) = box11985_11_gram7_run0 := by decide +kernel

private theorem box11985_11_gram7_run : box11985_11_gram5_right.bind (run row11985Orientation.signs 9 0x3120219792b6b29692b5917474bab5a7a7b5) = box11985_11_gram7_run0 :=
  box11985_11_gram7_run0_eq

def box11985_11_gram7 : Tree 12 := .close 9 0x3120219792b6b29692b5917474bab5a7a7b5
private theorem box11985_11_gram7_checked : box11985_11_gram7.checkToFrom row11985Orientation.signs (fun _ => false) box11985_11_gram5_right = true :=
  Tree.checkToFrom_close_eq box11985_11_gram7_run (by decide +kernel)

def box11985_11_gram5 : Tree 12 := .split 5 0x92b6b296b49574959275 5 11 (-70274246969372) box11985_11_gram6 box11985_11_gram7
private theorem box11985_11_gram5_checked : box11985_11_gram5.checkToFrom row11985Orientation.signs (fun _ => false) box11985_11_gram4_left = true :=
  Tree.checkToFrom_split_eq box11985_11_gram5_run box11985_11_gram5_left_eq box11985_11_gram5_right_eq box11985_11_gram6_checked box11985_11_gram7_checked

private theorem box11985_11_gram8_run : box11985_11_gram4_right.bind (run row11985Orientation.signs 0 0x0) = box11985_11_gram4_right :=
  run_from_zero row11985Orientation.signs 0 box11985_11_gram4_right

private def box11985_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_11_gram4_right 0 0 5 11 (-70274246969372) false).map Grid.toRows)
private def box11985_11_gram8_left : Option (Grid 12) := box11985_11_gram8_leftRows.map Grid.ofRows
private theorem box11985_11_gram8_left_eq : splitChild? row11985Orientation.signs box11985_11_gram4_right 0 0 5 11 (-70274246969372) false = box11985_11_gram8_left := by decide +kernel

private def box11985_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_11_gram4_right 0 0 5 11 (-70274246969372) true).map Grid.toRows)
private def box11985_11_gram8_right : Option (Grid 12) := box11985_11_gram8_rightRows.map Grid.ofRows
private theorem box11985_11_gram8_right_eq : splitChild? row11985Orientation.signs box11985_11_gram4_right 0 0 5 11 (-70274246969372) true = box11985_11_gram8_right := by decide +kernel

private theorem box11985_11_gram9_run : box11985_11_gram8_left.bind (run row11985Orientation.signs 0 0x0) = box11985_11_gram8_left :=
  run_from_zero row11985Orientation.signs 0 box11985_11_gram8_left

private def box11985_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_11_gram8_left 0 0 5 9 (-65058739227023) false).map Grid.toRows)
private def box11985_11_gram9_left : Option (Grid 12) := box11985_11_gram9_leftRows.map Grid.ofRows
private theorem box11985_11_gram9_left_eq : splitChild? row11985Orientation.signs box11985_11_gram8_left 0 0 5 9 (-65058739227023) false = box11985_11_gram9_left := by decide +kernel

private def box11985_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_11_gram8_left 0 0 5 9 (-65058739227023) true).map Grid.toRows)
private def box11985_11_gram9_right : Option (Grid 12) := box11985_11_gram9_rightRows.map Grid.ofRows
private theorem box11985_11_gram9_right_eq : splitChild? row11985Orientation.signs box11985_11_gram8_left 0 0 5 9 (-65058739227023) true = box11985_11_gram9_right := by decide +kernel

private def box11985_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_11_gram9_left.bind (run row11985Orientation.signs 1 0x7495))).map Grid.toRows)
private def box11985_11_gram10_run0 : Option (Grid 12) := box11985_11_gram10_run0Rows.map Grid.ofRows
private theorem box11985_11_gram10_run0_eq : (box11985_11_gram9_left.bind (run row11985Orientation.signs 1 0x7495)) = box11985_11_gram10_run0 := by decide +kernel

private theorem box11985_11_gram10_run : box11985_11_gram9_left.bind (run row11985Orientation.signs 1 0x7495) = box11985_11_gram10_run0 :=
  box11985_11_gram10_run0_eq

private def box11985_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_11_gram10_run0 0 0 5 11 (-92663385251509) false).map Grid.toRows)
private def box11985_11_gram10_left : Option (Grid 12) := box11985_11_gram10_leftRows.map Grid.ofRows
private theorem box11985_11_gram10_left_eq : splitChild? row11985Orientation.signs box11985_11_gram10_run0 0 0 5 11 (-92663385251509) false = box11985_11_gram10_left := by decide +kernel

private def box11985_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_11_gram10_run0 0 0 5 11 (-92663385251509) true).map Grid.toRows)
private def box11985_11_gram10_right : Option (Grid 12) := box11985_11_gram10_rightRows.map Grid.ofRows
private theorem box11985_11_gram10_right_eq : splitChild? row11985Orientation.signs box11985_11_gram10_run0 0 0 5 11 (-92663385251509) true = box11985_11_gram10_right := by decide +kernel

private def box11985_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_11_gram10_left.bind (run row11985Orientation.signs 32 0x91747451974151baa1b751b7a1947194917274212130b1947194518397b281b2b1729172327042b9429792b6b296a97672a5b19497b276b291727032a2b572a592b6b296a2b5a2b892b6b296829592b6b29674ba54ba53b853b792b6b296a7b592b582b5b495))).map Grid.toRows)
private def box11985_11_gram11_run0 : Option (Grid 12) := box11985_11_gram11_run0Rows.map Grid.ofRows
private theorem box11985_11_gram11_run0_eq : (box11985_11_gram10_left.bind (run row11985Orientation.signs 32 0x91747451974151baa1b751b7a1947194917274212130b1947194518397b281b2b1729172327042b9429792b6b296a97672a5b19497b276b291727032a2b572a592b6b296a2b5a2b892b6b296829592b6b29674ba54ba53b853b792b6b296a7b592b582b5b495)) = box11985_11_gram11_run0 := by decide +kernel

private def box11985_11_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_11_gram11_run0.bind (run row11985Orientation.signs 19 0x91747451974151baa1b751b7a1947194917274212130b1947194518397b281b2b17291723270))).map Grid.toRows)
private def box11985_11_gram11_run32 : Option (Grid 12) := box11985_11_gram11_run32Rows.map Grid.ofRows
private theorem box11985_11_gram11_run32_eq : (box11985_11_gram11_run0.bind (run row11985Orientation.signs 19 0x91747451974151baa1b751b7a1947194917274212130b1947194518397b281b2b17291723270)) = box11985_11_gram11_run32 := by decide +kernel

private theorem box11985_11_gram11_run : box11985_11_gram10_left.bind (run row11985Orientation.signs 51 0x91747451974151baa1b751b7a1947194917274212130b1947194518397b281b2b1729172327042b9429792b6b296a97672a5b19497b276b291727032a2b572a592b6b296a2b5a2b892b6b296829592b6b29674ba54ba53b853b792b6b296a7b592b582b5b495) = box11985_11_gram11_run32 :=
  run_from_eq row11985Orientation.signs 32 19 0x91747451974151baa1b751b7a1947194917274212130b1947194518397b281b2b1729172327042b9429792b6b296a97672a5b19497b276b291727032a2b572a592b6b296a2b5a2b892b6b296829592b6b29674ba54ba53b853b792b6b296a7b592b582b5b495 box11985_11_gram11_run0_eq (box11985_11_gram11_run32_eq)

def box11985_11_gram11 : Tree 12 := .close 51 0x91747451974151baa1b751b7a1947194917274212130b1947194518397b281b2b1729172327042b9429792b6b296a97672a5b19497b276b291727032a2b572a592b6b296a2b5a2b892b6b296829592b6b29674ba54ba53b853b792b6b296a7b592b582b5b495
private theorem box11985_11_gram11_checked : box11985_11_gram11.checkToFrom row11985Orientation.signs (fun _ => false) box11985_11_gram10_left = true :=
  Tree.checkToFrom_close_eq box11985_11_gram11_run (by decide +kernel)

private def box11985_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_11_gram10_right.bind (run row11985Orientation.signs 2 0x92b6a7b5))).map Grid.toRows)
private def box11985_11_gram12_run0 : Option (Grid 12) := box11985_11_gram12_run0Rows.map Grid.ofRows
private theorem box11985_11_gram12_run0_eq : (box11985_11_gram10_right.bind (run row11985Orientation.signs 2 0x92b6a7b5)) = box11985_11_gram12_run0 := by decide +kernel

private theorem box11985_11_gram12_run : box11985_11_gram10_right.bind (run row11985Orientation.signs 2 0x92b6a7b5) = box11985_11_gram12_run0 :=
  box11985_11_gram12_run0_eq

private def box11985_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_11_gram12_run0 0 0 5 9 (-84840123637985) false).map Grid.toRows)
private def box11985_11_gram12_left : Option (Grid 12) := box11985_11_gram12_leftRows.map Grid.ofRows
private theorem box11985_11_gram12_left_eq : splitChild? row11985Orientation.signs box11985_11_gram12_run0 0 0 5 9 (-84840123637985) false = box11985_11_gram12_left := by decide +kernel

private def box11985_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_11_gram12_run0 0 0 5 9 (-84840123637985) true).map Grid.toRows)
private def box11985_11_gram12_right : Option (Grid 12) := box11985_11_gram12_rightRows.map Grid.ofRows
private theorem box11985_11_gram12_right_eq : splitChild? row11985Orientation.signs box11985_11_gram12_run0 0 0 5 9 (-84840123637985) true = box11985_11_gram12_right := by decide +kernel

private def box11985_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_11_gram12_left.bind (run row11985Orientation.signs 15 0x72a5a2b5a285b296829592b6b29692b6b29692b6b29692b6b29692b5b495))).map Grid.toRows)
private def box11985_11_gram13_run0 : Option (Grid 12) := box11985_11_gram13_run0Rows.map Grid.ofRows
private theorem box11985_11_gram13_run0_eq : (box11985_11_gram12_left.bind (run row11985Orientation.signs 15 0x72a5a2b5a285b296829592b6b29692b6b29692b6b29692b6b29692b5b495)) = box11985_11_gram13_run0 := by decide +kernel

private theorem box11985_11_gram13_run : box11985_11_gram12_left.bind (run row11985Orientation.signs 15 0x72a5a2b5a285b296829592b6b29692b6b29692b6b29692b6b29692b5b495) = box11985_11_gram13_run0 :=
  box11985_11_gram13_run0_eq

private def box11985_11_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_11_gram13_run0 0 0 5 11 (-81468816110441) false).map Grid.toRows)
private def box11985_11_gram13_left : Option (Grid 12) := box11985_11_gram13_leftRows.map Grid.ofRows
private theorem box11985_11_gram13_left_eq : splitChild? row11985Orientation.signs box11985_11_gram13_run0 0 0 5 11 (-81468816110441) false = box11985_11_gram13_left := by decide +kernel

private def box11985_11_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_11_gram13_run0 0 0 5 11 (-81468816110441) true).map Grid.toRows)
private def box11985_11_gram13_right : Option (Grid 12) := box11985_11_gram13_rightRows.map Grid.ofRows
private theorem box11985_11_gram13_right_eq : splitChild? row11985Orientation.signs box11985_11_gram13_run0 0 0 5 11 (-81468816110441) true = box11985_11_gram13_right := by decide +kernel

private def box11985_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_11_gram13_left.bind (run row11985Orientation.signs 8 0x3120217474ba42b992b6b296a7b592b5))).map Grid.toRows)
private def box11985_11_gram14_run0 : Option (Grid 12) := box11985_11_gram14_run0Rows.map Grid.ofRows
private theorem box11985_11_gram14_run0_eq : (box11985_11_gram13_left.bind (run row11985Orientation.signs 8 0x3120217474ba42b992b6b296a7b592b5)) = box11985_11_gram14_run0 := by decide +kernel

private theorem box11985_11_gram14_run : box11985_11_gram13_left.bind (run row11985Orientation.signs 8 0x3120217474ba42b992b6b296a7b592b5) = box11985_11_gram14_run0 :=
  box11985_11_gram14_run0_eq

def box11985_11_gram14 : Tree 12 := .close 8 0x3120217474ba42b992b6b296a7b592b5
private theorem box11985_11_gram14_checked : box11985_11_gram14.checkToFrom row11985Orientation.signs (fun _ => false) box11985_11_gram13_left = true :=
  Tree.checkToFrom_close_eq box11985_11_gram14_run (by decide +kernel)

private def box11985_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_11_gram13_right.bind (run row11985Orientation.signs 18 0x8173817272a58295719471839172817274ba92b6b296a7b597b587b5a2b592b5b89587b2))).map Grid.toRows)
private def box11985_11_gram15_run0 : Option (Grid 12) := box11985_11_gram15_run0Rows.map Grid.ofRows
private theorem box11985_11_gram15_run0_eq : (box11985_11_gram13_right.bind (run row11985Orientation.signs 18 0x8173817272a58295719471839172817274ba92b6b296a7b597b587b5a2b592b5b89587b2)) = box11985_11_gram15_run0 := by decide +kernel

private theorem box11985_11_gram15_run : box11985_11_gram13_right.bind (run row11985Orientation.signs 18 0x8173817272a58295719471839172817274ba92b6b296a7b597b587b5a2b592b5b89587b2) = box11985_11_gram15_run0 :=
  box11985_11_gram15_run0_eq

def box11985_11_gram15 : Tree 12 := .close 18 0x8173817272a58295719471839172817274ba92b6b296a7b597b587b5a2b592b5b89587b2
private theorem box11985_11_gram15_checked : box11985_11_gram15.checkToFrom row11985Orientation.signs (fun _ => false) box11985_11_gram13_right = true :=
  Tree.checkToFrom_close_eq box11985_11_gram15_run (by decide +kernel)

def box11985_11_gram13 : Tree 12 := .split 15 0x72a5a2b5a285b296829592b6b29692b6b29692b6b29692b6b29692b5b495 5 11 (-81468816110441) box11985_11_gram14 box11985_11_gram15
private theorem box11985_11_gram13_checked : box11985_11_gram13.checkToFrom row11985Orientation.signs (fun _ => false) box11985_11_gram12_left = true :=
  Tree.checkToFrom_split_eq box11985_11_gram13_run box11985_11_gram13_left_eq box11985_11_gram13_right_eq box11985_11_gram14_checked box11985_11_gram15_checked

private def box11985_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_11_gram12_right.bind (run row11985Orientation.signs 5 0xa97587ba92b6b895b285))).map Grid.toRows)
private def box11985_11_gram16_run0 : Option (Grid 12) := box11985_11_gram16_run0Rows.map Grid.ofRows
private theorem box11985_11_gram16_run0_eq : (box11985_11_gram12_right.bind (run row11985Orientation.signs 5 0xa97587ba92b6b895b285)) = box11985_11_gram16_run0 := by decide +kernel

private theorem box11985_11_gram16_run : box11985_11_gram12_right.bind (run row11985Orientation.signs 5 0xa97587ba92b6b895b285) = box11985_11_gram16_run0 :=
  box11985_11_gram16_run0_eq

private def box11985_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_11_gram16_run0 0 0 5 11 (-81468816110441) false).map Grid.toRows)
private def box11985_11_gram16_left : Option (Grid 12) := box11985_11_gram16_leftRows.map Grid.ofRows
private theorem box11985_11_gram16_left_eq : splitChild? row11985Orientation.signs box11985_11_gram16_run0 0 0 5 11 (-81468816110441) false = box11985_11_gram16_left := by decide +kernel

private def box11985_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_11_gram16_run0 0 0 5 11 (-81468816110441) true).map Grid.toRows)
private def box11985_11_gram16_right : Option (Grid 12) := box11985_11_gram16_rightRows.map Grid.ofRows
private theorem box11985_11_gram16_right_eq : splitChild? row11985Orientation.signs box11985_11_gram16_run0 0 0 5 11 (-81468816110441) true = box11985_11_gram16_right := by decide +kernel

private def box11985_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_11_gram16_left.bind (run row11985Orientation.signs 23 0x974191a7a19791a4a19471949172a19792b6b2967285917274ba92b6b296a9b5a7b597b587b592b582b5b895b495))).map Grid.toRows)
private def box11985_11_gram17_run0 : Option (Grid 12) := box11985_11_gram17_run0Rows.map Grid.ofRows
private theorem box11985_11_gram17_run0_eq : (box11985_11_gram16_left.bind (run row11985Orientation.signs 23 0x974191a7a19791a4a19471949172a19792b6b2967285917274ba92b6b296a9b5a7b597b587b592b582b5b895b495)) = box11985_11_gram17_run0 := by decide +kernel

private theorem box11985_11_gram17_run : box11985_11_gram16_left.bind (run row11985Orientation.signs 23 0x974191a7a19791a4a19471949172a19792b6b2967285917274ba92b6b296a9b5a7b597b587b592b582b5b895b495) = box11985_11_gram17_run0 :=
  box11985_11_gram17_run0_eq

def box11985_11_gram17 : Tree 12 := .close 23 0x974191a7a19791a4a19471949172a19792b6b2967285917274ba92b6b296a9b5a7b597b587b592b582b5b895b495
private theorem box11985_11_gram17_checked : box11985_11_gram17.checkToFrom row11985Orientation.signs (fun _ => false) box11985_11_gram16_left = true :=
  Tree.checkToFrom_close_eq box11985_11_gram17_run (by decide +kernel)

private def box11985_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_11_gram16_right.bind (run row11985Orientation.signs 1 0xa7b5))).map Grid.toRows)
private def box11985_11_gram18_run0 : Option (Grid 12) := box11985_11_gram18_run0Rows.map Grid.ofRows
private theorem box11985_11_gram18_run0_eq : (box11985_11_gram16_right.bind (run row11985Orientation.signs 1 0xa7b5)) = box11985_11_gram18_run0 := by decide +kernel

private theorem box11985_11_gram18_run : box11985_11_gram16_right.bind (run row11985Orientation.signs 1 0xa7b5) = box11985_11_gram18_run0 :=
  box11985_11_gram18_run0_eq

private def box11985_11_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_11_gram18_run0 0 0 5 9 (-74949431432504) false).map Grid.toRows)
private def box11985_11_gram18_left : Option (Grid 12) := box11985_11_gram18_leftRows.map Grid.ofRows
private theorem box11985_11_gram18_left_eq : splitChild? row11985Orientation.signs box11985_11_gram18_run0 0 0 5 9 (-74949431432504) false = box11985_11_gram18_left := by decide +kernel

private def box11985_11_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_11_gram18_run0 0 0 5 9 (-74949431432504) true).map Grid.toRows)
private def box11985_11_gram18_right : Option (Grid 12) := box11985_11_gram18_rightRows.map Grid.ofRows
private theorem box11985_11_gram18_right_eq : splitChild? row11985Orientation.signs box11985_11_gram18_run0 0 0 5 9 (-74949431432504) true = box11985_11_gram18_right := by decide +kernel

private def box11985_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_11_gram18_left.bind (run row11985Orientation.signs 8 0x21979265917474ba65b9b4a9a9b597b5))).map Grid.toRows)
private def box11985_11_gram19_run0 : Option (Grid 12) := box11985_11_gram19_run0Rows.map Grid.ofRows
private theorem box11985_11_gram19_run0_eq : (box11985_11_gram18_left.bind (run row11985Orientation.signs 8 0x21979265917474ba65b9b4a9a9b597b5)) = box11985_11_gram19_run0 := by decide +kernel

private theorem box11985_11_gram19_run : box11985_11_gram18_left.bind (run row11985Orientation.signs 8 0x21979265917474ba65b9b4a9a9b597b5) = box11985_11_gram19_run0 :=
  box11985_11_gram19_run0_eq

def box11985_11_gram19 : Tree 12 := .close 8 0x21979265917474ba65b9b4a9a9b597b5
private theorem box11985_11_gram19_checked : box11985_11_gram19.checkToFrom row11985Orientation.signs (fun _ => false) box11985_11_gram18_left = true :=
  Tree.checkToFrom_close_eq box11985_11_gram19_run (by decide +kernel)

private def box11985_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_11_gram18_right.bind (run row11985Orientation.signs 8 0x21979265917474ba65b9b4a9a9b597b5))).map Grid.toRows)
private def box11985_11_gram20_run0 : Option (Grid 12) := box11985_11_gram20_run0Rows.map Grid.ofRows
private theorem box11985_11_gram20_run0_eq : (box11985_11_gram18_right.bind (run row11985Orientation.signs 8 0x21979265917474ba65b9b4a9a9b597b5)) = box11985_11_gram20_run0 := by decide +kernel

private theorem box11985_11_gram20_run : box11985_11_gram18_right.bind (run row11985Orientation.signs 8 0x21979265917474ba65b9b4a9a9b597b5) = box11985_11_gram20_run0 :=
  box11985_11_gram20_run0_eq

def box11985_11_gram20 : Tree 12 := .close 8 0x21979265917474ba65b9b4a9a9b597b5
private theorem box11985_11_gram20_checked : box11985_11_gram20.checkToFrom row11985Orientation.signs (fun _ => false) box11985_11_gram18_right = true :=
  Tree.checkToFrom_close_eq box11985_11_gram20_run (by decide +kernel)

def box11985_11_gram18 : Tree 12 := .split 1 0xa7b5 5 9 (-74949431432504) box11985_11_gram19 box11985_11_gram20
private theorem box11985_11_gram18_checked : box11985_11_gram18.checkToFrom row11985Orientation.signs (fun _ => false) box11985_11_gram16_right = true :=
  Tree.checkToFrom_split_eq box11985_11_gram18_run box11985_11_gram18_left_eq box11985_11_gram18_right_eq box11985_11_gram19_checked box11985_11_gram20_checked

def box11985_11_gram16 : Tree 12 := .split 5 0xa97587ba92b6b895b285 5 11 (-81468816110441) box11985_11_gram17 box11985_11_gram18
private theorem box11985_11_gram16_checked : box11985_11_gram16.checkToFrom row11985Orientation.signs (fun _ => false) box11985_11_gram12_right = true :=
  Tree.checkToFrom_split_eq box11985_11_gram16_run box11985_11_gram16_left_eq box11985_11_gram16_right_eq box11985_11_gram17_checked box11985_11_gram18_checked

def box11985_11_gram12 : Tree 12 := .split 2 0x92b6a7b5 5 9 (-84840123637985) box11985_11_gram13 box11985_11_gram16
private theorem box11985_11_gram12_checked : box11985_11_gram12.checkToFrom row11985Orientation.signs (fun _ => false) box11985_11_gram10_right = true :=
  Tree.checkToFrom_split_eq box11985_11_gram12_run box11985_11_gram12_left_eq box11985_11_gram12_right_eq box11985_11_gram13_checked box11985_11_gram16_checked

def box11985_11_gram10 : Tree 12 := .split 1 0x7495 5 11 (-92663385251509) box11985_11_gram11 box11985_11_gram12
private theorem box11985_11_gram10_checked : box11985_11_gram10.checkToFrom row11985Orientation.signs (fun _ => false) box11985_11_gram9_left = true :=
  Tree.checkToFrom_split_eq box11985_11_gram10_run box11985_11_gram10_left_eq box11985_11_gram10_right_eq box11985_11_gram11_checked box11985_11_gram12_checked

private theorem box11985_11_gram21_run : box11985_11_gram9_right.bind (run row11985Orientation.signs 0 0x0) = box11985_11_gram9_right :=
  run_from_zero row11985Orientation.signs 0 box11985_11_gram9_right

private def box11985_11_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_11_gram9_right 0 0 5 11 (-92663385251509) false).map Grid.toRows)
private def box11985_11_gram21_left : Option (Grid 12) := box11985_11_gram21_leftRows.map Grid.ofRows
private theorem box11985_11_gram21_left_eq : splitChild? row11985Orientation.signs box11985_11_gram9_right 0 0 5 11 (-92663385251509) false = box11985_11_gram21_left := by decide +kernel

private def box11985_11_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_11_gram9_right 0 0 5 11 (-92663385251509) true).map Grid.toRows)
private def box11985_11_gram21_right : Option (Grid 12) := box11985_11_gram21_rightRows.map Grid.ofRows
private theorem box11985_11_gram21_right_eq : splitChild? row11985Orientation.signs box11985_11_gram9_right 0 0 5 11 (-92663385251509) true = box11985_11_gram21_right := by decide +kernel

private def box11985_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_11_gram21_left.bind (run row11985Orientation.signs 8 0xa375873254ba53b853b7a7b582b5b495))).map Grid.toRows)
private def box11985_11_gram22_run0 : Option (Grid 12) := box11985_11_gram22_run0Rows.map Grid.ofRows
private theorem box11985_11_gram22_run0_eq : (box11985_11_gram21_left.bind (run row11985Orientation.signs 8 0xa375873254ba53b853b7a7b582b5b495)) = box11985_11_gram22_run0 := by decide +kernel

private theorem box11985_11_gram22_run : box11985_11_gram21_left.bind (run row11985Orientation.signs 8 0xa375873254ba53b853b7a7b582b5b495) = box11985_11_gram22_run0 :=
  box11985_11_gram22_run0_eq

private def box11985_11_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_11_gram22_run0 0 0 5 9 (-45277354816061) false).map Grid.toRows)
private def box11985_11_gram22_left : Option (Grid 12) := box11985_11_gram22_leftRows.map Grid.ofRows
private theorem box11985_11_gram22_left_eq : splitChild? row11985Orientation.signs box11985_11_gram22_run0 0 0 5 9 (-45277354816061) false = box11985_11_gram22_left := by decide +kernel

private def box11985_11_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_11_gram22_run0 0 0 5 9 (-45277354816061) true).map Grid.toRows)
private def box11985_11_gram22_right : Option (Grid 12) := box11985_11_gram22_rightRows.map Grid.ofRows
private theorem box11985_11_gram22_right_eq : splitChild? row11985Orientation.signs box11985_11_gram22_run0 0 0 5 9 (-45277354816061) true = box11985_11_gram22_right := by decide +kernel

private def box11985_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_11_gram22_left.bind (run row11985Orientation.signs 14 0x829592b6b296213092b6b2963295a975937254ba92b6b29692b5b495))).map Grid.toRows)
private def box11985_11_gram23_run0 : Option (Grid 12) := box11985_11_gram23_run0Rows.map Grid.ofRows
private theorem box11985_11_gram23_run0_eq : (box11985_11_gram22_left.bind (run row11985Orientation.signs 14 0x829592b6b296213092b6b2963295a975937254ba92b6b29692b5b495)) = box11985_11_gram23_run0 := by decide +kernel

private theorem box11985_11_gram23_run : box11985_11_gram22_left.bind (run row11985Orientation.signs 14 0x829592b6b296213092b6b2963295a975937254ba92b6b29692b5b495) = box11985_11_gram23_run0 :=
  box11985_11_gram23_run0_eq

private def box11985_11_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_11_gram23_run0 0 0 5 11 (-103857954392577) false).map Grid.toRows)
private def box11985_11_gram23_left : Option (Grid 12) := box11985_11_gram23_leftRows.map Grid.ofRows
private theorem box11985_11_gram23_left_eq : splitChild? row11985Orientation.signs box11985_11_gram23_run0 0 0 5 11 (-103857954392577) false = box11985_11_gram23_left := by decide +kernel

private def box11985_11_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_11_gram23_run0 0 0 5 11 (-103857954392577) true).map Grid.toRows)
private def box11985_11_gram23_right : Option (Grid 12) := box11985_11_gram23_rightRows.map Grid.ofRows
private theorem box11985_11_gram23_right_eq : splitChild? row11985Orientation.signs box11985_11_gram23_run0 0 0 5 11 (-103857954392577) true = box11985_11_gram23_right := by decide +kernel

private def box11985_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_11_gram23_left.bind (run row11985Orientation.signs 24 0x51a7a1975197a97591a451a4a1947194a1729172213074ba54ba3298a29792b6b296a9b5a7b597b5a2b592b582b5b495))).map Grid.toRows)
private def box11985_11_gram24_run0 : Option (Grid 12) := box11985_11_gram24_run0Rows.map Grid.ofRows
private theorem box11985_11_gram24_run0_eq : (box11985_11_gram23_left.bind (run row11985Orientation.signs 24 0x51a7a1975197a97591a451a4a1947194a1729172213074ba54ba3298a29792b6b296a9b5a7b597b5a2b592b582b5b495)) = box11985_11_gram24_run0 := by decide +kernel

private theorem box11985_11_gram24_run : box11985_11_gram23_left.bind (run row11985Orientation.signs 24 0x51a7a1975197a97591a451a4a1947194a1729172213074ba54ba3298a29792b6b296a9b5a7b597b5a2b592b582b5b495) = box11985_11_gram24_run0 :=
  box11985_11_gram24_run0_eq

def box11985_11_gram24 : Tree 12 := .close 24 0x51a7a1975197a97591a451a4a1947194a1729172213074ba54ba3298a29792b6b296a9b5a7b597b5a2b592b582b5b495
private theorem box11985_11_gram24_checked : box11985_11_gram24.checkToFrom row11985Orientation.signs (fun _ => false) box11985_11_gram23_left = true :=
  Tree.checkToFrom_close_eq box11985_11_gram24_run (by decide +kernel)

private def box11985_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_11_gram23_right.bind (run row11985Orientation.signs 23 0x219792b6b2a572a59174a271a2857285a87591a4a194917274ba92b6b296a9b5a7b597b587b5a2b582b5b895b495))).map Grid.toRows)
private def box11985_11_gram25_run0 : Option (Grid 12) := box11985_11_gram25_run0Rows.map Grid.ofRows
private theorem box11985_11_gram25_run0_eq : (box11985_11_gram23_right.bind (run row11985Orientation.signs 23 0x219792b6b2a572a59174a271a2857285a87591a4a194917274ba92b6b296a9b5a7b597b587b5a2b582b5b895b495)) = box11985_11_gram25_run0 := by decide +kernel

private theorem box11985_11_gram25_run : box11985_11_gram23_right.bind (run row11985Orientation.signs 23 0x219792b6b2a572a59174a271a2857285a87591a4a194917274ba92b6b296a9b5a7b597b587b5a2b582b5b895b495) = box11985_11_gram25_run0 :=
  box11985_11_gram25_run0_eq

def box11985_11_gram25 : Tree 12 := .close 23 0x219792b6b2a572a59174a271a2857285a87591a4a194917274ba92b6b296a9b5a7b597b587b5a2b582b5b895b495
private theorem box11985_11_gram25_checked : box11985_11_gram25.checkToFrom row11985Orientation.signs (fun _ => false) box11985_11_gram23_right = true :=
  Tree.checkToFrom_close_eq box11985_11_gram25_run (by decide +kernel)

def box11985_11_gram23 : Tree 12 := .split 14 0x829592b6b296213092b6b2963295a975937254ba92b6b29692b5b495 5 11 (-103857954392577) box11985_11_gram24 box11985_11_gram25
private theorem box11985_11_gram23_checked : box11985_11_gram23.checkToFrom row11985Orientation.signs (fun _ => false) box11985_11_gram22_left = true :=
  Tree.checkToFrom_split_eq box11985_11_gram23_run box11985_11_gram23_left_eq box11985_11_gram23_right_eq box11985_11_gram24_checked box11985_11_gram25_checked

private def box11985_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_11_gram22_right.bind (run row11985Orientation.signs 32 0x4031431043a64095908590a45062403163204310a0b8b0546054506260544031431050b8b084b054403150b843a6b07263a88695a085a975a875873265b98795b49584958295))).map Grid.toRows)
private def box11985_11_gram26_run0 : Option (Grid 12) := box11985_11_gram26_run0Rows.map Grid.ofRows
private theorem box11985_11_gram26_run0_eq : (box11985_11_gram22_right.bind (run row11985Orientation.signs 32 0x4031431043a64095908590a45062403163204310a0b8b0546054506260544031431050b8b084b054403150b843a6b07263a88695a085a975a875873265b98795b49584958295)) = box11985_11_gram26_run0 := by decide +kernel

private def box11985_11_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_11_gram26_run0.bind (run row11985Orientation.signs 3 0x4031431043a6))).map Grid.toRows)
private def box11985_11_gram26_run32 : Option (Grid 12) := box11985_11_gram26_run32Rows.map Grid.ofRows
private theorem box11985_11_gram26_run32_eq : (box11985_11_gram26_run0.bind (run row11985Orientation.signs 3 0x4031431043a6)) = box11985_11_gram26_run32 := by decide +kernel

private theorem box11985_11_gram26_run : box11985_11_gram22_right.bind (run row11985Orientation.signs 35 0x4031431043a64095908590a45062403163204310a0b8b0546054506260544031431050b8b084b054403150b843a6b07263a88695a085a975a875873265b98795b49584958295) = box11985_11_gram26_run32 :=
  run_from_eq row11985Orientation.signs 32 3 0x4031431043a64095908590a45062403163204310a0b8b0546054506260544031431050b8b084b054403150b843a6b07263a88695a085a975a875873265b98795b49584958295 box11985_11_gram26_run0_eq (box11985_11_gram26_run32_eq)

def box11985_11_gram26 : Tree 12 := .close 35 0x4031431043a64095908590a45062403163204310a0b8b0546054506260544031431050b8b084b054403150b843a6b07263a88695a085a975a875873265b98795b49584958295
private theorem box11985_11_gram26_checked : box11985_11_gram26.checkToFrom row11985Orientation.signs (fun _ => false) box11985_11_gram22_right = true :=
  Tree.checkToFrom_close_eq box11985_11_gram26_run (by decide +kernel)

def box11985_11_gram22 : Tree 12 := .split 8 0xa375873254ba53b853b7a7b582b5b495 5 9 (-45277354816061) box11985_11_gram23 box11985_11_gram26
private theorem box11985_11_gram22_checked : box11985_11_gram22.checkToFrom row11985Orientation.signs (fun _ => false) box11985_11_gram21_left = true :=
  Tree.checkToFrom_split_eq box11985_11_gram22_run box11985_11_gram22_left_eq box11985_11_gram22_right_eq box11985_11_gram23_checked box11985_11_gram26_checked

private def box11985_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_11_gram21_right.bind (run row11985Orientation.signs 1 0xa7b5))).map Grid.toRows)
private def box11985_11_gram27_run0 : Option (Grid 12) := box11985_11_gram27_run0Rows.map Grid.ofRows
private theorem box11985_11_gram27_run0_eq : (box11985_11_gram21_right.bind (run row11985Orientation.signs 1 0xa7b5)) = box11985_11_gram27_run0 := by decide +kernel

private theorem box11985_11_gram27_run : box11985_11_gram21_right.bind (run row11985Orientation.signs 1 0xa7b5) = box11985_11_gram27_run0 :=
  box11985_11_gram27_run0_eq

private def box11985_11_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_11_gram27_run0 0 0 5 9 (-45277354816061) false).map Grid.toRows)
private def box11985_11_gram27_left : Option (Grid 12) := box11985_11_gram27_leftRows.map Grid.ofRows
private theorem box11985_11_gram27_left_eq : splitChild? row11985Orientation.signs box11985_11_gram27_run0 0 0 5 9 (-45277354816061) false = box11985_11_gram27_left := by decide +kernel

private def box11985_11_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_11_gram27_run0 0 0 5 9 (-45277354816061) true).map Grid.toRows)
private def box11985_11_gram27_right : Option (Grid 12) := box11985_11_gram27_rightRows.map Grid.ofRows
private theorem box11985_11_gram27_right_eq : splitChild? row11985Orientation.signs box11985_11_gram27_run0 0 0 5 9 (-45277354816061) true = box11985_11_gram27_right := by decide +kernel

private def box11985_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_11_gram27_left.bind (run row11985Orientation.signs 2 0xb495a975))).map Grid.toRows)
private def box11985_11_gram28_run0 : Option (Grid 12) := box11985_11_gram28_run0Rows.map Grid.ofRows
private theorem box11985_11_gram28_run0_eq : (box11985_11_gram27_left.bind (run row11985Orientation.signs 2 0xb495a975)) = box11985_11_gram28_run0 := by decide +kernel

private theorem box11985_11_gram28_run : box11985_11_gram27_left.bind (run row11985Orientation.signs 2 0xb495a975) = box11985_11_gram28_run0 :=
  box11985_11_gram28_run0_eq

private def box11985_11_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_11_gram28_run0 0 0 5 11 (-81468816110441) false).map Grid.toRows)
private def box11985_11_gram28_left : Option (Grid 12) := box11985_11_gram28_leftRows.map Grid.ofRows
private theorem box11985_11_gram28_left_eq : splitChild? row11985Orientation.signs box11985_11_gram28_run0 0 0 5 11 (-81468816110441) false = box11985_11_gram28_left := by decide +kernel

private def box11985_11_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_11_gram28_run0 0 0 5 11 (-81468816110441) true).map Grid.toRows)
private def box11985_11_gram28_right : Option (Grid 12) := box11985_11_gram28_rightRows.map Grid.ofRows
private theorem box11985_11_gram28_right_eq : splitChild? row11985Orientation.signs box11985_11_gram28_run0 0 0 5 11 (-81468816110441) true = box11985_11_gram28_right := by decide +kernel

private def box11985_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_11_gram28_left.bind (run row11985Orientation.signs 28 0xa271a2512130321051a7a1975197219791a451a4a197a19471949172728587b5926591a487ba74ba65b9b4a9a9b5a7b597b582b5b895b495))).map Grid.toRows)
private def box11985_11_gram29_run0 : Option (Grid 12) := box11985_11_gram29_run0Rows.map Grid.ofRows
private theorem box11985_11_gram29_run0_eq : (box11985_11_gram28_left.bind (run row11985Orientation.signs 28 0xa271a2512130321051a7a1975197219791a451a4a197a19471949172728587b5926591a487ba74ba65b9b4a9a9b5a7b597b582b5b895b495)) = box11985_11_gram29_run0 := by decide +kernel

private theorem box11985_11_gram29_run : box11985_11_gram28_left.bind (run row11985Orientation.signs 28 0xa271a2512130321051a7a1975197219791a451a4a197a19471949172728587b5926591a487ba74ba65b9b4a9a9b5a7b597b582b5b895b495) = box11985_11_gram29_run0 :=
  box11985_11_gram29_run0_eq

def box11985_11_gram29 : Tree 12 := .close 28 0xa271a2512130321051a7a1975197219791a451a4a197a19471949172728587b5926591a487ba74ba65b9b4a9a9b5a7b597b582b5b895b495
private theorem box11985_11_gram29_checked : box11985_11_gram29.checkToFrom row11985Orientation.signs (fun _ => false) box11985_11_gram28_left = true :=
  Tree.checkToFrom_close_eq box11985_11_gram29_run (by decide +kernel)

private def box11985_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_11_gram28_right.bind (run row11985Orientation.signs 13 0x91a7a197a19491749172926591a474ba65b9b4a9a9b5a7b597b5))).map Grid.toRows)
private def box11985_11_gram30_run0 : Option (Grid 12) := box11985_11_gram30_run0Rows.map Grid.ofRows
private theorem box11985_11_gram30_run0_eq : (box11985_11_gram28_right.bind (run row11985Orientation.signs 13 0x91a7a197a19491749172926591a474ba65b9b4a9a9b5a7b597b5)) = box11985_11_gram30_run0 := by decide +kernel

private theorem box11985_11_gram30_run : box11985_11_gram28_right.bind (run row11985Orientation.signs 13 0x91a7a197a19491749172926591a474ba65b9b4a9a9b5a7b597b5) = box11985_11_gram30_run0 :=
  box11985_11_gram30_run0_eq

def box11985_11_gram30 : Tree 12 := .close 13 0x91a7a197a19491749172926591a474ba65b9b4a9a9b5a7b597b5
private theorem box11985_11_gram30_checked : box11985_11_gram30.checkToFrom row11985Orientation.signs (fun _ => false) box11985_11_gram28_right = true :=
  Tree.checkToFrom_close_eq box11985_11_gram30_run (by decide +kernel)

def box11985_11_gram28 : Tree 12 := .split 2 0xb495a975 5 11 (-81468816110441) box11985_11_gram29 box11985_11_gram30
private theorem box11985_11_gram28_checked : box11985_11_gram28.checkToFrom row11985Orientation.signs (fun _ => false) box11985_11_gram27_left = true :=
  Tree.checkToFrom_split_eq box11985_11_gram28_run box11985_11_gram28_left_eq box11985_11_gram28_right_eq box11985_11_gram29_checked box11985_11_gram30_checked

private def box11985_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_11_gram27_right.bind (run row11985Orientation.signs 6 0x4296926591a465b9a9b5a975))).map Grid.toRows)
private def box11985_11_gram31_run0 : Option (Grid 12) := box11985_11_gram31_run0Rows.map Grid.ofRows
private theorem box11985_11_gram31_run0_eq : (box11985_11_gram27_right.bind (run row11985Orientation.signs 6 0x4296926591a465b9a9b5a975)) = box11985_11_gram31_run0 := by decide +kernel

private theorem box11985_11_gram31_run : box11985_11_gram27_right.bind (run row11985Orientation.signs 6 0x4296926591a465b9a9b5a975) = box11985_11_gram31_run0 :=
  box11985_11_gram31_run0_eq

private def box11985_11_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_11_gram31_run0 0 0 5 11 (-81468816110441) false).map Grid.toRows)
private def box11985_11_gram31_left : Option (Grid 12) := box11985_11_gram31_leftRows.map Grid.ofRows
private theorem box11985_11_gram31_left_eq : splitChild? row11985Orientation.signs box11985_11_gram31_run0 0 0 5 11 (-81468816110441) false = box11985_11_gram31_left := by decide +kernel

private def box11985_11_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_11_gram31_run0 0 0 5 11 (-81468816110441) true).map Grid.toRows)
private def box11985_11_gram31_right : Option (Grid 12) := box11985_11_gram31_rightRows.map Grid.ofRows
private theorem box11985_11_gram31_right_eq : splitChild? row11985Orientation.signs box11985_11_gram31_run0 0 0 5 11 (-81468816110441) true = box11985_11_gram31_right := by decide +kernel

private def box11985_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_11_gram31_left.bind (run row11985Orientation.signs 23 0x974174212130321091a7429721977295926591a4a194719491722130321074ba65b9b4a92197a9b5a7b597b5b495))).map Grid.toRows)
private def box11985_11_gram32_run0 : Option (Grid 12) := box11985_11_gram32_run0Rows.map Grid.ofRows
private theorem box11985_11_gram32_run0_eq : (box11985_11_gram31_left.bind (run row11985Orientation.signs 23 0x974174212130321091a7429721977295926591a4a194719491722130321074ba65b9b4a92197a9b5a7b597b5b495)) = box11985_11_gram32_run0 := by decide +kernel

private theorem box11985_11_gram32_run : box11985_11_gram31_left.bind (run row11985Orientation.signs 23 0x974174212130321091a7429721977295926591a4a194719491722130321074ba65b9b4a92197a9b5a7b597b5b495) = box11985_11_gram32_run0 :=
  box11985_11_gram32_run0_eq

def box11985_11_gram32 : Tree 12 := .close 23 0x974174212130321091a7429721977295926591a4a194719491722130321074ba65b9b4a92197a9b5a7b597b5b495
private theorem box11985_11_gram32_checked : box11985_11_gram32.checkToFrom row11985Orientation.signs (fun _ => false) box11985_11_gram31_left = true :=
  Tree.checkToFrom_close_eq box11985_11_gram32_run (by decide +kernel)

private def box11985_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_11_gram31_right.bind (run row11985Orientation.signs 17 0x9042927142717421213032104297219774a676957295926591a465b9a9b5a7b597b5))).map Grid.toRows)
private def box11985_11_gram33_run0 : Option (Grid 12) := box11985_11_gram33_run0Rows.map Grid.ofRows
private theorem box11985_11_gram33_run0_eq : (box11985_11_gram31_right.bind (run row11985Orientation.signs 17 0x9042927142717421213032104297219774a676957295926591a465b9a9b5a7b597b5)) = box11985_11_gram33_run0 := by decide +kernel

private theorem box11985_11_gram33_run : box11985_11_gram31_right.bind (run row11985Orientation.signs 17 0x9042927142717421213032104297219774a676957295926591a465b9a9b5a7b597b5) = box11985_11_gram33_run0 :=
  box11985_11_gram33_run0_eq

def box11985_11_gram33 : Tree 12 := .close 17 0x9042927142717421213032104297219774a676957295926591a465b9a9b5a7b597b5
private theorem box11985_11_gram33_checked : box11985_11_gram33.checkToFrom row11985Orientation.signs (fun _ => false) box11985_11_gram31_right = true :=
  Tree.checkToFrom_close_eq box11985_11_gram33_run (by decide +kernel)

def box11985_11_gram31 : Tree 12 := .split 6 0x4296926591a465b9a9b5a975 5 11 (-81468816110441) box11985_11_gram32 box11985_11_gram33
private theorem box11985_11_gram31_checked : box11985_11_gram31.checkToFrom row11985Orientation.signs (fun _ => false) box11985_11_gram27_right = true :=
  Tree.checkToFrom_split_eq box11985_11_gram31_run box11985_11_gram31_left_eq box11985_11_gram31_right_eq box11985_11_gram32_checked box11985_11_gram33_checked

def box11985_11_gram27 : Tree 12 := .split 1 0xa7b5 5 9 (-45277354816061) box11985_11_gram28 box11985_11_gram31
private theorem box11985_11_gram27_checked : box11985_11_gram27.checkToFrom row11985Orientation.signs (fun _ => false) box11985_11_gram21_right = true :=
  Tree.checkToFrom_split_eq box11985_11_gram27_run box11985_11_gram27_left_eq box11985_11_gram27_right_eq box11985_11_gram28_checked box11985_11_gram31_checked

def box11985_11_gram21 : Tree 12 := .split 0 0x0 5 11 (-92663385251509) box11985_11_gram22 box11985_11_gram27
private theorem box11985_11_gram21_checked : box11985_11_gram21.checkToFrom row11985Orientation.signs (fun _ => false) box11985_11_gram9_right = true :=
  Tree.checkToFrom_split_eq box11985_11_gram21_run box11985_11_gram21_left_eq box11985_11_gram21_right_eq box11985_11_gram22_checked box11985_11_gram27_checked

def box11985_11_gram9 : Tree 12 := .split 0 0x0 5 9 (-65058739227023) box11985_11_gram10 box11985_11_gram21
private theorem box11985_11_gram9_checked : box11985_11_gram9.checkToFrom row11985Orientation.signs (fun _ => false) box11985_11_gram8_left = true :=
  Tree.checkToFrom_split_eq box11985_11_gram9_run box11985_11_gram9_left_eq box11985_11_gram9_right_eq box11985_11_gram10_checked box11985_11_gram21_checked

private def box11985_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_11_gram8_right.bind (run row11985Orientation.signs 5 0xa7b5b5a7a7b5b5a7a7b5))).map Grid.toRows)
private def box11985_11_gram34_run0 : Option (Grid 12) := box11985_11_gram34_run0Rows.map Grid.ofRows
private theorem box11985_11_gram34_run0_eq : (box11985_11_gram8_right.bind (run row11985Orientation.signs 5 0xa7b5b5a7a7b5b5a7a7b5)) = box11985_11_gram34_run0 := by decide +kernel

private theorem box11985_11_gram34_run : box11985_11_gram8_right.bind (run row11985Orientation.signs 5 0xa7b5b5a7a7b5b5a7a7b5) = box11985_11_gram34_run0 :=
  box11985_11_gram34_run0_eq

def box11985_11_gram34 : Tree 12 := .close 5 0xa7b5b5a7a7b5b5a7a7b5
private theorem box11985_11_gram34_checked : box11985_11_gram34.checkToFrom row11985Orientation.signs (fun _ => false) box11985_11_gram8_right = true :=
  Tree.checkToFrom_close_eq box11985_11_gram34_run (by decide +kernel)

def box11985_11_gram8 : Tree 12 := .split 0 0x0 5 11 (-70274246969372) box11985_11_gram9 box11985_11_gram34
private theorem box11985_11_gram8_checked : box11985_11_gram8.checkToFrom row11985Orientation.signs (fun _ => false) box11985_11_gram4_right = true :=
  Tree.checkToFrom_split_eq box11985_11_gram8_run box11985_11_gram8_left_eq box11985_11_gram8_right_eq box11985_11_gram9_checked box11985_11_gram34_checked

def box11985_11_gram4 : Tree 12 := .split 0 0x0 5 9 (-104621508048947) box11985_11_gram5 box11985_11_gram8
private theorem box11985_11_gram4_checked : box11985_11_gram4.checkToFrom row11985Orientation.signs (fun _ => false) box11985_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box11985_11_gram4_run box11985_11_gram4_left_eq box11985_11_gram4_right_eq box11985_11_gram5_checked box11985_11_gram8_checked

def box11985_11_gram0 : Tree 12 := .split 6 0x2130a3b842a6b37263723270 5 11 (-115052523533645) box11985_11_gram1 box11985_11_gram4
private theorem box11985_11_gram0_checked : box11985_11_gram0.checkToFrom row11985Orientation.signs (fun _ => false) box11985_11_start = true :=
  Tree.checkToFrom_split_eq box11985_11_gram0_run box11985_11_gram0_left_eq box11985_11_gram0_right_eq box11985_11_gram1_checked box11985_11_gram4_checked

def box11985_11 : CoherenceTree 12 := .box box11985_11_gram0

theorem box11985_11_checked : box11985_11.withAngles row11985Pattern row11985Orientation.signs row11985Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11985Pattern) (s := row11985Orientation.signs) (cuts := row11985Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box11985_11_gram0)
    box11985_11_start_eq box11985_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
