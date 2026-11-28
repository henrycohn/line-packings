module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11985Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11985Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11985 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11985_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11985Pattern row11985Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box11985_9_start : Option (Grid 12) := box11985_9_startRows.map Grid.ofRows
private theorem box11985_9_start_eq : (some (angleStart row11985Pattern row11985Cuts (207112806300908, 207482242207841))) = box11985_9_start := by decide +kernel

private def box11985_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_9_start.bind (run row11985Orientation.signs 6 0x21303270a3b8b3726372b072))).map Grid.toRows)
private def box11985_9_gram0_run0 : Option (Grid 12) := box11985_9_gram0_run0Rows.map Grid.ofRows
private theorem box11985_9_gram0_run0_eq : (box11985_9_start.bind (run row11985Orientation.signs 6 0x21303270a3b8b3726372b072)) = box11985_9_gram0_run0 := by decide +kernel

private theorem box11985_9_gram0_run : box11985_9_start.bind (run row11985Orientation.signs 6 0x21303270a3b8b3726372b072) = box11985_9_gram0_run0 :=
  box11985_9_gram0_run0_eq

private def box11985_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_9_gram0_run0 0 0 5 11 (-114872357371954) false).map Grid.toRows)
private def box11985_9_gram0_left : Option (Grid 12) := box11985_9_gram0_leftRows.map Grid.ofRows
private theorem box11985_9_gram0_left_eq : splitChild? row11985Orientation.signs box11985_9_gram0_run0 0 0 5 11 (-114872357371954) false = box11985_9_gram0_left := by decide +kernel

private def box11985_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_9_gram0_run0 0 0 5 11 (-114872357371954) true).map Grid.toRows)
private def box11985_9_gram0_right : Option (Grid 12) := box11985_9_gram0_rightRows.map Grid.ofRows
private theorem box11985_9_gram0_right_eq : splitChild? row11985Orientation.signs box11985_9_gram0_run0 0 0 5 11 (-114872357371954) true = box11985_9_gram0_right := by decide +kernel

private def box11985_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_9_gram0_left.bind (run row11985Orientation.signs 9 0x875354ba53b792b6b59665ba53b8b495b275))).map Grid.toRows)
private def box11985_9_gram1_run0 : Option (Grid 12) := box11985_9_gram1_run0Rows.map Grid.ofRows
private theorem box11985_9_gram1_run0_eq : (box11985_9_gram0_left.bind (run row11985Orientation.signs 9 0x875354ba53b792b6b59665ba53b8b495b275)) = box11985_9_gram1_run0 := by decide +kernel

private theorem box11985_9_gram1_run : box11985_9_gram0_left.bind (run row11985Orientation.signs 9 0x875354ba53b792b6b59665ba53b8b495b275) = box11985_9_gram1_run0 :=
  box11985_9_gram1_run0_eq

private def box11985_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_9_gram1_run0 0 0 5 9 (-66912318150567) false).map Grid.toRows)
private def box11985_9_gram1_left : Option (Grid 12) := box11985_9_gram1_leftRows.map Grid.ofRows
private theorem box11985_9_gram1_left_eq : splitChild? row11985Orientation.signs box11985_9_gram1_run0 0 0 5 9 (-66912318150567) false = box11985_9_gram1_left := by decide +kernel

private def box11985_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_9_gram1_run0 0 0 5 9 (-66912318150567) true).map Grid.toRows)
private def box11985_9_gram1_right : Option (Grid 12) := box11985_9_gram1_rightRows.map Grid.ofRows
private theorem box11985_9_gram1_right_eq : splitChild? row11985Orientation.signs box11985_9_gram1_run0 0 0 5 9 (-66912318150567) true = box11985_9_gram1_right := by decide +kernel

private def box11985_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_9_gram1_left.bind (run row11985Orientation.signs 3 0x92b6b29692b5))).map Grid.toRows)
private def box11985_9_gram2_run0 : Option (Grid 12) := box11985_9_gram2_run0Rows.map Grid.ofRows
private theorem box11985_9_gram2_run0_eq : (box11985_9_gram1_left.bind (run row11985Orientation.signs 3 0x92b6b29692b5)) = box11985_9_gram2_run0 := by decide +kernel

private theorem box11985_9_gram2_run : box11985_9_gram1_left.bind (run row11985Orientation.signs 3 0x92b6b29692b5) = box11985_9_gram2_run0 :=
  box11985_9_gram2_run0_eq

def box11985_9_gram2 : Tree 12 := .close 3 0x92b6b29692b5
private theorem box11985_9_gram2_checked : box11985_9_gram2.checkToFrom row11985Orientation.signs (fun _ => false) box11985_9_gram1_left = true :=
  Tree.checkToFrom_close_eq box11985_9_gram2_run (by decide +kernel)

private def box11985_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_9_gram1_right.bind (run row11985Orientation.signs 4 0x869565b963959385))).map Grid.toRows)
private def box11985_9_gram3_run0 : Option (Grid 12) := box11985_9_gram3_run0Rows.map Grid.ofRows
private theorem box11985_9_gram3_run0_eq : (box11985_9_gram1_right.bind (run row11985Orientation.signs 4 0x869565b963959385)) = box11985_9_gram3_run0 := by decide +kernel

private theorem box11985_9_gram3_run : box11985_9_gram1_right.bind (run row11985Orientation.signs 4 0x869565b963959385) = box11985_9_gram3_run0 :=
  box11985_9_gram3_run0_eq

private def box11985_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_9_gram3_run0 0 0 5 11 (-149098714127715) false).map Grid.toRows)
private def box11985_9_gram3_left : Option (Grid 12) := box11985_9_gram3_leftRows.map Grid.ofRows
private theorem box11985_9_gram3_left_eq : splitChild? row11985Orientation.signs box11985_9_gram3_run0 0 0 5 11 (-149098714127715) false = box11985_9_gram3_left := by decide +kernel

private def box11985_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_9_gram3_run0 0 0 5 11 (-149098714127715) true).map Grid.toRows)
private def box11985_9_gram3_right : Option (Grid 12) := box11985_9_gram3_rightRows.map Grid.ofRows
private theorem box11985_9_gram3_right_eq : splitChild? row11985Orientation.signs box11985_9_gram3_run0 0 0 5 11 (-149098714127715) true = box11985_9_gram3_right := by decide +kernel

private def box11985_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_9_gram3_left.bind (run row11985Orientation.signs 3 0x92b6b29692b5))).map Grid.toRows)
private def box11985_9_gram4_run0 : Option (Grid 12) := box11985_9_gram4_run0Rows.map Grid.ofRows
private theorem box11985_9_gram4_run0_eq : (box11985_9_gram3_left.bind (run row11985Orientation.signs 3 0x92b6b29692b5)) = box11985_9_gram4_run0 := by decide +kernel

private theorem box11985_9_gram4_run : box11985_9_gram3_left.bind (run row11985Orientation.signs 3 0x92b6b29692b5) = box11985_9_gram4_run0 :=
  box11985_9_gram4_run0_eq

def box11985_9_gram4 : Tree 12 := .close 3 0x92b6b29692b5
private theorem box11985_9_gram4_checked : box11985_9_gram4.checkToFrom row11985Orientation.signs (fun _ => false) box11985_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box11985_9_gram4_run (by decide +kernel)

private def box11985_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_9_gram3_right.bind (run row11985Orientation.signs 30 0x5064605440316540431050b843a663a4b0624031431043956054403150b843a6635443104031431043a69372403163a843a67285a375a7b587b582b5))).map Grid.toRows)
private def box11985_9_gram5_run0 : Option (Grid 12) := box11985_9_gram5_run0Rows.map Grid.ofRows
private theorem box11985_9_gram5_run0_eq : (box11985_9_gram3_right.bind (run row11985Orientation.signs 30 0x5064605440316540431050b843a663a4b0624031431043956054403150b843a6635443104031431043a69372403163a843a67285a375a7b587b582b5)) = box11985_9_gram5_run0 := by decide +kernel

private theorem box11985_9_gram5_run : box11985_9_gram3_right.bind (run row11985Orientation.signs 30 0x5064605440316540431050b843a663a4b0624031431043956054403150b843a6635443104031431043a69372403163a843a67285a375a7b587b582b5) = box11985_9_gram5_run0 :=
  box11985_9_gram5_run0_eq

def box11985_9_gram5 : Tree 12 := .close 30 0x5064605440316540431050b843a663a4b0624031431043956054403150b843a6635443104031431043a69372403163a843a67285a375a7b587b582b5
private theorem box11985_9_gram5_checked : box11985_9_gram5.checkToFrom row11985Orientation.signs (fun _ => false) box11985_9_gram3_right = true :=
  Tree.checkToFrom_close_eq box11985_9_gram5_run (by decide +kernel)

def box11985_9_gram3 : Tree 12 := .split 4 0x869565b963959385 5 11 (-149098714127715) box11985_9_gram4 box11985_9_gram5
private theorem box11985_9_gram3_checked : box11985_9_gram3.checkToFrom row11985Orientation.signs (fun _ => false) box11985_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box11985_9_gram3_run box11985_9_gram3_left_eq box11985_9_gram3_right_eq box11985_9_gram4_checked box11985_9_gram5_checked

def box11985_9_gram1 : Tree 12 := .split 9 0x875354ba53b792b6b59665ba53b8b495b275 5 9 (-66912318150567) box11985_9_gram2 box11985_9_gram3
private theorem box11985_9_gram1_checked : box11985_9_gram1.checkToFrom row11985Orientation.signs (fun _ => false) box11985_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box11985_9_gram1_run box11985_9_gram1_left_eq box11985_9_gram1_right_eq box11985_9_gram2_checked box11985_9_gram3_checked

private theorem box11985_9_gram6_run : box11985_9_gram0_right.bind (run row11985Orientation.signs 0 0x0) = box11985_9_gram0_right :=
  run_from_zero row11985Orientation.signs 0 box11985_9_gram0_right

private def box11985_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_9_gram0_right 0 0 5 9 (-104440445573128) false).map Grid.toRows)
private def box11985_9_gram6_left : Option (Grid 12) := box11985_9_gram6_leftRows.map Grid.ofRows
private theorem box11985_9_gram6_left_eq : splitChild? row11985Orientation.signs box11985_9_gram0_right 0 0 5 9 (-104440445573128) false = box11985_9_gram6_left := by decide +kernel

private def box11985_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_9_gram0_right 0 0 5 9 (-104440445573128) true).map Grid.toRows)
private def box11985_9_gram6_right : Option (Grid 12) := box11985_9_gram6_rightRows.map Grid.ofRows
private theorem box11985_9_gram6_right_eq : splitChild? row11985Orientation.signs box11985_9_gram0_right 0 0 5 9 (-104440445573128) true = box11985_9_gram6_right := by decide +kernel

private def box11985_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_9_gram6_left.bind (run row11985Orientation.signs 2 0xb4957495))).map Grid.toRows)
private def box11985_9_gram7_run0 : Option (Grid 12) := box11985_9_gram7_run0Rows.map Grid.ofRows
private theorem box11985_9_gram7_run0_eq : (box11985_9_gram6_left.bind (run row11985Orientation.signs 2 0xb4957495)) = box11985_9_gram7_run0 := by decide +kernel

private theorem box11985_9_gram7_run : box11985_9_gram6_left.bind (run row11985Orientation.signs 2 0xb4957495) = box11985_9_gram7_run0 :=
  box11985_9_gram7_run0_eq

private def box11985_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_9_gram7_run0 0 0 5 11 (-69094882116934) false).map Grid.toRows)
private def box11985_9_gram7_left : Option (Grid 12) := box11985_9_gram7_leftRows.map Grid.ofRows
private theorem box11985_9_gram7_left_eq : splitChild? row11985Orientation.signs box11985_9_gram7_run0 0 0 5 11 (-69094882116934) false = box11985_9_gram7_left := by decide +kernel

private def box11985_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_9_gram7_run0 0 0 5 11 (-69094882116934) true).map Grid.toRows)
private def box11985_9_gram7_right : Option (Grid 12) := box11985_9_gram7_rightRows.map Grid.ofRows
private theorem box11985_9_gram7_right_eq : splitChild? row11985Orientation.signs box11985_9_gram7_run0 0 0 5 11 (-69094882116934) true = box11985_9_gram7_right := by decide +kernel

private def box11985_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_9_gram7_left.bind (run row11985Orientation.signs 22 0x72412130321074ba42b921b892b6b2968295b19495b2b172917292b6b296a7b5b19492b642b6b29692b5b495))).map Grid.toRows)
private def box11985_9_gram8_run0 : Option (Grid 12) := box11985_9_gram8_run0Rows.map Grid.ofRows
private theorem box11985_9_gram8_run0_eq : (box11985_9_gram7_left.bind (run row11985Orientation.signs 22 0x72412130321074ba42b921b892b6b2968295b19495b2b172917292b6b296a7b5b19492b642b6b29692b5b495)) = box11985_9_gram8_run0 := by decide +kernel

private theorem box11985_9_gram8_run : box11985_9_gram7_left.bind (run row11985Orientation.signs 22 0x72412130321074ba42b921b892b6b2968295b19495b2b172917292b6b296a7b5b19492b642b6b29692b5b495) = box11985_9_gram8_run0 :=
  box11985_9_gram8_run0_eq

def box11985_9_gram8 : Tree 12 := .close 22 0x72412130321074ba42b921b892b6b2968295b19495b2b172917292b6b296a7b5b19492b642b6b29692b5b495
private theorem box11985_9_gram8_checked : box11985_9_gram8.checkToFrom row11985Orientation.signs (fun _ => false) box11985_9_gram7_left = true :=
  Tree.checkToFrom_close_eq box11985_9_gram8_run (by decide +kernel)

private def box11985_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_9_gram7_right.bind (run row11985Orientation.signs 9 0x3120219792b6b29692b5917474bab5a7a7b5))).map Grid.toRows)
private def box11985_9_gram9_run0 : Option (Grid 12) := box11985_9_gram9_run0Rows.map Grid.ofRows
private theorem box11985_9_gram9_run0_eq : (box11985_9_gram7_right.bind (run row11985Orientation.signs 9 0x3120219792b6b29692b5917474bab5a7a7b5)) = box11985_9_gram9_run0 := by decide +kernel

private theorem box11985_9_gram9_run : box11985_9_gram7_right.bind (run row11985Orientation.signs 9 0x3120219792b6b29692b5917474bab5a7a7b5) = box11985_9_gram9_run0 :=
  box11985_9_gram9_run0_eq

def box11985_9_gram9 : Tree 12 := .close 9 0x3120219792b6b29692b5917474bab5a7a7b5
private theorem box11985_9_gram9_checked : box11985_9_gram9.checkToFrom row11985Orientation.signs (fun _ => false) box11985_9_gram7_right = true :=
  Tree.checkToFrom_close_eq box11985_9_gram9_run (by decide +kernel)

def box11985_9_gram7 : Tree 12 := .split 2 0xb4957495 5 11 (-69094882116934) box11985_9_gram8 box11985_9_gram9
private theorem box11985_9_gram7_checked : box11985_9_gram7.checkToFrom row11985Orientation.signs (fun _ => false) box11985_9_gram6_left = true :=
  Tree.checkToFrom_split_eq box11985_9_gram7_run box11985_9_gram7_left_eq box11985_9_gram7_right_eq box11985_9_gram8_checked box11985_9_gram9_checked

private theorem box11985_9_gram10_run : box11985_9_gram6_right.bind (run row11985Orientation.signs 0 0x0) = box11985_9_gram6_right :=
  run_from_zero row11985Orientation.signs 0 box11985_9_gram6_right

private def box11985_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_9_gram6_right 0 0 5 11 (-69094882116934) false).map Grid.toRows)
private def box11985_9_gram10_left : Option (Grid 12) := box11985_9_gram10_leftRows.map Grid.ofRows
private theorem box11985_9_gram10_left_eq : splitChild? row11985Orientation.signs box11985_9_gram6_right 0 0 5 11 (-69094882116934) false = box11985_9_gram10_left := by decide +kernel

private def box11985_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_9_gram6_right 0 0 5 11 (-69094882116934) true).map Grid.toRows)
private def box11985_9_gram10_right : Option (Grid 12) := box11985_9_gram10_rightRows.map Grid.ofRows
private theorem box11985_9_gram10_right_eq : splitChild? row11985Orientation.signs box11985_9_gram6_right 0 0 5 11 (-69094882116934) true = box11985_9_gram10_right := by decide +kernel

private theorem box11985_9_gram11_run : box11985_9_gram10_left.bind (run row11985Orientation.signs 0 0x0) = box11985_9_gram10_left :=
  run_from_zero row11985Orientation.signs 0 box11985_9_gram10_left

private def box11985_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_9_gram10_left 0 0 5 9 (-63878926217521) false).map Grid.toRows)
private def box11985_9_gram11_left : Option (Grid 12) := box11985_9_gram11_leftRows.map Grid.ofRows
private theorem box11985_9_gram11_left_eq : splitChild? row11985Orientation.signs box11985_9_gram10_left 0 0 5 9 (-63878926217521) false = box11985_9_gram11_left := by decide +kernel

private def box11985_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_9_gram10_left 0 0 5 9 (-63878926217521) true).map Grid.toRows)
private def box11985_9_gram11_right : Option (Grid 12) := box11985_9_gram11_rightRows.map Grid.ofRows
private theorem box11985_9_gram11_right_eq : splitChild? row11985Orientation.signs box11985_9_gram10_left 0 0 5 9 (-63878926217521) true = box11985_9_gram11_right := by decide +kernel

private def box11985_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_9_gram11_left.bind (run row11985Orientation.signs 1 0xb495))).map Grid.toRows)
private def box11985_9_gram12_run0 : Option (Grid 12) := box11985_9_gram12_run0Rows.map Grid.ofRows
private theorem box11985_9_gram12_run0_eq : (box11985_9_gram11_left.bind (run row11985Orientation.signs 1 0xb495)) = box11985_9_gram12_run0 := by decide +kernel

private theorem box11985_9_gram12_run : box11985_9_gram11_left.bind (run row11985Orientation.signs 1 0xb495) = box11985_9_gram12_run0 :=
  box11985_9_gram12_run0_eq

private def box11985_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_9_gram12_run0 0 0 5 11 (-91983619744444) false).map Grid.toRows)
private def box11985_9_gram12_left : Option (Grid 12) := box11985_9_gram12_leftRows.map Grid.ofRows
private theorem box11985_9_gram12_left_eq : splitChild? row11985Orientation.signs box11985_9_gram12_run0 0 0 5 11 (-91983619744444) false = box11985_9_gram12_left := by decide +kernel

private def box11985_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_9_gram12_run0 0 0 5 11 (-91983619744444) true).map Grid.toRows)
private def box11985_9_gram12_right : Option (Grid 12) := box11985_9_gram12_rightRows.map Grid.ofRows
private theorem box11985_9_gram12_right_eq : splitChild? row11985Orientation.signs box11985_9_gram12_run0 0 0 5 11 (-91983619744444) true = box11985_9_gram12_right := by decide +kernel

private def box11985_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_9_gram12_left.bind (run row11985Orientation.signs 13 0x92b6b29692b6b29692b6b29674ba92b6b296a7b592b582b5b495))).map Grid.toRows)
private def box11985_9_gram13_run0 : Option (Grid 12) := box11985_9_gram13_run0Rows.map Grid.ofRows
private theorem box11985_9_gram13_run0_eq : (box11985_9_gram12_left.bind (run row11985Orientation.signs 13 0x92b6b29692b6b29692b6b29674ba92b6b296a7b592b582b5b495)) = box11985_9_gram13_run0 := by decide +kernel

private theorem box11985_9_gram13_run : box11985_9_gram12_left.bind (run row11985Orientation.signs 13 0x92b6b29692b6b29692b6b29674ba92b6b296a7b592b582b5b495) = box11985_9_gram13_run0 :=
  box11985_9_gram13_run0_eq

private def box11985_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_9_gram13_run0 0 0 5 9 (-84159685895325) false).map Grid.toRows)
private def box11985_9_gram13_left : Option (Grid 12) := box11985_9_gram13_leftRows.map Grid.ofRows
private theorem box11985_9_gram13_left_eq : splitChild? row11985Orientation.signs box11985_9_gram13_run0 0 0 5 9 (-84159685895325) false = box11985_9_gram13_left := by decide +kernel

private def box11985_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_9_gram13_run0 0 0 5 9 (-84159685895325) true).map Grid.toRows)
private def box11985_9_gram13_right : Option (Grid 12) := box11985_9_gram13_rightRows.map Grid.ofRows
private theorem box11985_9_gram13_right_eq : splitChild? row11985Orientation.signs box11985_9_gram13_run0 0 0 5 9 (-84159685895325) true = box11985_9_gram13_right := by decide +kernel

private def box11985_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_9_gram13_left.bind (run row11985Orientation.signs 11 0x904242717241742142b992b6b29692b5b49574954295))).map Grid.toRows)
private def box11985_9_gram14_run0 : Option (Grid 12) := box11985_9_gram14_run0Rows.map Grid.ofRows
private theorem box11985_9_gram14_run0_eq : (box11985_9_gram13_left.bind (run row11985Orientation.signs 11 0x904242717241742142b992b6b29692b5b49574954295)) = box11985_9_gram14_run0 := by decide +kernel

private theorem box11985_9_gram14_run : box11985_9_gram13_left.bind (run row11985Orientation.signs 11 0x904242717241742142b992b6b29692b5b49574954295) = box11985_9_gram14_run0 :=
  box11985_9_gram14_run0_eq

def box11985_9_gram14 : Tree 12 := .close 11 0x904242717241742142b992b6b29692b5b49574954295
private theorem box11985_9_gram14_checked : box11985_9_gram14.checkToFrom row11985Orientation.signs (fun _ => false) box11985_9_gram13_left = true :=
  Tree.checkToFrom_close_eq box11985_9_gram14_run (by decide +kernel)

private def box11985_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_9_gram13_right.bind (run row11985Orientation.signs 9 0x92b797417194917272a5a2b5a2b874958295))).map Grid.toRows)
private def box11985_9_gram15_run0 : Option (Grid 12) := box11985_9_gram15_run0Rows.map Grid.ofRows
private theorem box11985_9_gram15_run0_eq : (box11985_9_gram13_right.bind (run row11985Orientation.signs 9 0x92b797417194917272a5a2b5a2b874958295)) = box11985_9_gram15_run0 := by decide +kernel

private theorem box11985_9_gram15_run : box11985_9_gram13_right.bind (run row11985Orientation.signs 9 0x92b797417194917272a5a2b5a2b874958295) = box11985_9_gram15_run0 :=
  box11985_9_gram15_run0_eq

def box11985_9_gram15 : Tree 12 := .close 9 0x92b797417194917272a5a2b5a2b874958295
private theorem box11985_9_gram15_checked : box11985_9_gram15.checkToFrom row11985Orientation.signs (fun _ => false) box11985_9_gram13_right = true :=
  Tree.checkToFrom_close_eq box11985_9_gram15_run (by decide +kernel)

def box11985_9_gram13 : Tree 12 := .split 13 0x92b6b29692b6b29692b6b29674ba92b6b296a7b592b582b5b495 5 9 (-84159685895325) box11985_9_gram14 box11985_9_gram15
private theorem box11985_9_gram13_checked : box11985_9_gram13.checkToFrom row11985Orientation.signs (fun _ => false) box11985_9_gram12_left = true :=
  Tree.checkToFrom_split_eq box11985_9_gram13_run box11985_9_gram13_left_eq box11985_9_gram13_right_eq box11985_9_gram14_checked box11985_9_gram15_checked

private def box11985_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_9_gram12_right.bind (run row11985Orientation.signs 1 0xa7b5))).map Grid.toRows)
private def box11985_9_gram16_run0 : Option (Grid 12) := box11985_9_gram16_run0Rows.map Grid.ofRows
private theorem box11985_9_gram16_run0_eq : (box11985_9_gram12_right.bind (run row11985Orientation.signs 1 0xa7b5)) = box11985_9_gram16_run0 := by decide +kernel

private theorem box11985_9_gram16_run : box11985_9_gram12_right.bind (run row11985Orientation.signs 1 0xa7b5) = box11985_9_gram16_run0 :=
  box11985_9_gram16_run0_eq

private def box11985_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_9_gram16_run0 0 0 5 9 (-84159685895325) false).map Grid.toRows)
private def box11985_9_gram16_left : Option (Grid 12) := box11985_9_gram16_leftRows.map Grid.ofRows
private theorem box11985_9_gram16_left_eq : splitChild? row11985Orientation.signs box11985_9_gram16_run0 0 0 5 9 (-84159685895325) false = box11985_9_gram16_left := by decide +kernel

private def box11985_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_9_gram16_run0 0 0 5 9 (-84159685895325) true).map Grid.toRows)
private def box11985_9_gram16_right : Option (Grid 12) := box11985_9_gram16_rightRows.map Grid.ofRows
private theorem box11985_9_gram16_right_eq : splitChild? row11985Orientation.signs box11985_9_gram16_run0 0 0 5 9 (-84159685895325) true = box11985_9_gram16_right := by decide +kernel

private def box11985_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_9_gram16_left.bind (run row11985Orientation.signs 18 0xb197b2968295a285b194917292b6b29692b6b296829592b6b296429692b6b29692b5b495))).map Grid.toRows)
private def box11985_9_gram17_run0 : Option (Grid 12) := box11985_9_gram17_run0Rows.map Grid.ofRows
private theorem box11985_9_gram17_run0_eq : (box11985_9_gram16_left.bind (run row11985Orientation.signs 18 0xb197b2968295a285b194917292b6b29692b6b296829592b6b296429692b6b29692b5b495)) = box11985_9_gram17_run0 := by decide +kernel

private theorem box11985_9_gram17_run : box11985_9_gram16_left.bind (run row11985Orientation.signs 18 0xb197b2968295a285b194917292b6b29692b6b296829592b6b296429692b6b29692b5b495) = box11985_9_gram17_run0 :=
  box11985_9_gram17_run0_eq

private def box11985_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_9_gram17_run0 0 0 5 11 (-80539250930689) false).map Grid.toRows)
private def box11985_9_gram17_left : Option (Grid 12) := box11985_9_gram17_leftRows.map Grid.ofRows
private theorem box11985_9_gram17_left_eq : splitChild? row11985Orientation.signs box11985_9_gram17_run0 0 0 5 11 (-80539250930689) false = box11985_9_gram17_left := by decide +kernel

private def box11985_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_9_gram17_run0 0 0 5 11 (-80539250930689) true).map Grid.toRows)
private def box11985_9_gram17_right : Option (Grid 12) := box11985_9_gram17_rightRows.map Grid.ofRows
private theorem box11985_9_gram17_right_eq : splitChild? row11985Orientation.signs box11985_9_gram17_run0 0 0 5 11 (-80539250930689) true = box11985_9_gram17_right := by decide +kernel

private def box11985_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_9_gram17_left.bind (run row11985Orientation.signs 28 0x90424271724174212130321042b921b8429792b6b29672a58295b194719497b281b2b172917274ba92b6b296a7b5a2b592b582b572b5b495))).map Grid.toRows)
private def box11985_9_gram18_run0 : Option (Grid 12) := box11985_9_gram18_run0Rows.map Grid.ofRows
private theorem box11985_9_gram18_run0_eq : (box11985_9_gram17_left.bind (run row11985Orientation.signs 28 0x90424271724174212130321042b921b8429792b6b29672a58295b194719497b281b2b172917274ba92b6b296a7b5a2b592b582b572b5b495)) = box11985_9_gram18_run0 := by decide +kernel

private theorem box11985_9_gram18_run : box11985_9_gram17_left.bind (run row11985Orientation.signs 28 0x90424271724174212130321042b921b8429792b6b29672a58295b194719497b281b2b172917274ba92b6b296a7b5a2b592b582b572b5b495) = box11985_9_gram18_run0 :=
  box11985_9_gram18_run0_eq

def box11985_9_gram18 : Tree 12 := .close 28 0x90424271724174212130321042b921b8429792b6b29672a58295b194719497b281b2b172917274ba92b6b296a7b5a2b592b582b572b5b495
private theorem box11985_9_gram18_checked : box11985_9_gram18.checkToFrom row11985Orientation.signs (fun _ => false) box11985_9_gram17_left = true :=
  Tree.checkToFrom_close_eq box11985_9_gram18_run (by decide +kernel)

private def box11985_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_9_gram17_right.bind (run row11985Orientation.signs 13 0x8173817287b572a57194917287ba74baa7b597b5a2b572b5b895))).map Grid.toRows)
private def box11985_9_gram19_run0 : Option (Grid 12) := box11985_9_gram19_run0Rows.map Grid.ofRows
private theorem box11985_9_gram19_run0_eq : (box11985_9_gram17_right.bind (run row11985Orientation.signs 13 0x8173817287b572a57194917287ba74baa7b597b5a2b572b5b895)) = box11985_9_gram19_run0 := by decide +kernel

private theorem box11985_9_gram19_run : box11985_9_gram17_right.bind (run row11985Orientation.signs 13 0x8173817287b572a57194917287ba74baa7b597b5a2b572b5b895) = box11985_9_gram19_run0 :=
  box11985_9_gram19_run0_eq

def box11985_9_gram19 : Tree 12 := .close 13 0x8173817287b572a57194917287ba74baa7b597b5a2b572b5b895
private theorem box11985_9_gram19_checked : box11985_9_gram19.checkToFrom row11985Orientation.signs (fun _ => false) box11985_9_gram17_right = true :=
  Tree.checkToFrom_close_eq box11985_9_gram19_run (by decide +kernel)

def box11985_9_gram17 : Tree 12 := .split 18 0xb197b2968295a285b194917292b6b29692b6b296829592b6b296429692b6b29692b5b495 5 11 (-80539250930689) box11985_9_gram18 box11985_9_gram19
private theorem box11985_9_gram17_checked : box11985_9_gram17.checkToFrom row11985Orientation.signs (fun _ => false) box11985_9_gram16_left = true :=
  Tree.checkToFrom_split_eq box11985_9_gram17_run box11985_9_gram17_left_eq box11985_9_gram17_right_eq box11985_9_gram18_checked box11985_9_gram19_checked

private def box11985_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_9_gram16_right.bind (run row11985Orientation.signs 2 0xa97587ba))).map Grid.toRows)
private def box11985_9_gram20_run0 : Option (Grid 12) := box11985_9_gram20_run0Rows.map Grid.ofRows
private theorem box11985_9_gram20_run0_eq : (box11985_9_gram16_right.bind (run row11985Orientation.signs 2 0xa97587ba)) = box11985_9_gram20_run0 := by decide +kernel

private theorem box11985_9_gram20_run : box11985_9_gram16_right.bind (run row11985Orientation.signs 2 0xa97587ba) = box11985_9_gram20_run0 :=
  box11985_9_gram20_run0_eq

private def box11985_9_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_9_gram20_run0 0 0 5 11 (-80539250930689) false).map Grid.toRows)
private def box11985_9_gram20_left : Option (Grid 12) := box11985_9_gram20_leftRows.map Grid.ofRows
private theorem box11985_9_gram20_left_eq : splitChild? row11985Orientation.signs box11985_9_gram20_run0 0 0 5 11 (-80539250930689) false = box11985_9_gram20_left := by decide +kernel

private def box11985_9_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_9_gram20_run0 0 0 5 11 (-80539250930689) true).map Grid.toRows)
private def box11985_9_gram20_right : Option (Grid 12) := box11985_9_gram20_rightRows.map Grid.ofRows
private theorem box11985_9_gram20_right_eq : splitChild? row11985Orientation.signs box11985_9_gram20_run0 0 0 5 11 (-80539250930689) true = box11985_9_gram20_right := by decide +kernel

private def box11985_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_9_gram20_left.bind (run row11985Orientation.signs 20 0x974191a7a197a1947194917274ba92b6b296b495728592b6b296a9b5a7b597b587b592b582b5b895))).map Grid.toRows)
private def box11985_9_gram21_run0 : Option (Grid 12) := box11985_9_gram21_run0Rows.map Grid.ofRows
private theorem box11985_9_gram21_run0_eq : (box11985_9_gram20_left.bind (run row11985Orientation.signs 20 0x974191a7a197a1947194917274ba92b6b296b495728592b6b296a9b5a7b597b587b592b582b5b895)) = box11985_9_gram21_run0 := by decide +kernel

private theorem box11985_9_gram21_run : box11985_9_gram20_left.bind (run row11985Orientation.signs 20 0x974191a7a197a1947194917274ba92b6b296b495728592b6b296a9b5a7b597b587b592b582b5b895) = box11985_9_gram21_run0 :=
  box11985_9_gram21_run0_eq

def box11985_9_gram21 : Tree 12 := .close 20 0x974191a7a197a1947194917274ba92b6b296b495728592b6b296a9b5a7b597b587b592b582b5b895
private theorem box11985_9_gram21_checked : box11985_9_gram21.checkToFrom row11985Orientation.signs (fun _ => false) box11985_9_gram20_left = true :=
  Tree.checkToFrom_close_eq box11985_9_gram21_run (by decide +kernel)

private def box11985_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_9_gram20_right.bind (run row11985Orientation.signs 16 0x7194917221303210219791a4a19771949172926591a474ba65b9a9b5a7b597b5))).map Grid.toRows)
private def box11985_9_gram22_run0 : Option (Grid 12) := box11985_9_gram22_run0Rows.map Grid.ofRows
private theorem box11985_9_gram22_run0_eq : (box11985_9_gram20_right.bind (run row11985Orientation.signs 16 0x7194917221303210219791a4a19771949172926591a474ba65b9a9b5a7b597b5)) = box11985_9_gram22_run0 := by decide +kernel

private theorem box11985_9_gram22_run : box11985_9_gram20_right.bind (run row11985Orientation.signs 16 0x7194917221303210219791a4a19771949172926591a474ba65b9a9b5a7b597b5) = box11985_9_gram22_run0 :=
  box11985_9_gram22_run0_eq

def box11985_9_gram22 : Tree 12 := .close 16 0x7194917221303210219791a4a19771949172926591a474ba65b9a9b5a7b597b5
private theorem box11985_9_gram22_checked : box11985_9_gram22.checkToFrom row11985Orientation.signs (fun _ => false) box11985_9_gram20_right = true :=
  Tree.checkToFrom_close_eq box11985_9_gram22_run (by decide +kernel)

def box11985_9_gram20 : Tree 12 := .split 2 0xa97587ba 5 11 (-80539250930689) box11985_9_gram21 box11985_9_gram22
private theorem box11985_9_gram20_checked : box11985_9_gram20.checkToFrom row11985Orientation.signs (fun _ => false) box11985_9_gram16_right = true :=
  Tree.checkToFrom_split_eq box11985_9_gram20_run box11985_9_gram20_left_eq box11985_9_gram20_right_eq box11985_9_gram21_checked box11985_9_gram22_checked

def box11985_9_gram16 : Tree 12 := .split 1 0xa7b5 5 9 (-84159685895325) box11985_9_gram17 box11985_9_gram20
private theorem box11985_9_gram16_checked : box11985_9_gram16.checkToFrom row11985Orientation.signs (fun _ => false) box11985_9_gram12_right = true :=
  Tree.checkToFrom_split_eq box11985_9_gram16_run box11985_9_gram16_left_eq box11985_9_gram16_right_eq box11985_9_gram17_checked box11985_9_gram20_checked

def box11985_9_gram12 : Tree 12 := .split 1 0xb495 5 11 (-91983619744444) box11985_9_gram13 box11985_9_gram16
private theorem box11985_9_gram12_checked : box11985_9_gram12.checkToFrom row11985Orientation.signs (fun _ => false) box11985_9_gram11_left = true :=
  Tree.checkToFrom_split_eq box11985_9_gram12_run box11985_9_gram12_left_eq box11985_9_gram12_right_eq box11985_9_gram13_checked box11985_9_gram16_checked

private theorem box11985_9_gram23_run : box11985_9_gram11_right.bind (run row11985Orientation.signs 0 0x0) = box11985_9_gram11_right :=
  run_from_zero row11985Orientation.signs 0 box11985_9_gram11_right

private def box11985_9_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_9_gram11_right 0 0 5 11 (-91983619744444) false).map Grid.toRows)
private def box11985_9_gram23_left : Option (Grid 12) := box11985_9_gram23_leftRows.map Grid.ofRows
private theorem box11985_9_gram23_left_eq : splitChild? row11985Orientation.signs box11985_9_gram11_right 0 0 5 11 (-91983619744444) false = box11985_9_gram23_left := by decide +kernel

private def box11985_9_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_9_gram11_right 0 0 5 11 (-91983619744444) true).map Grid.toRows)
private def box11985_9_gram23_right : Option (Grid 12) := box11985_9_gram23_rightRows.map Grid.ofRows
private theorem box11985_9_gram23_right_eq : splitChild? row11985Orientation.signs box11985_9_gram11_right 0 0 5 11 (-91983619744444) true = box11985_9_gram23_right := by decide +kernel

private def box11985_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_9_gram23_left.bind (run row11985Orientation.signs 7 0xa37554ba53b850b853b7a7b5b495))).map Grid.toRows)
private def box11985_9_gram24_run0 : Option (Grid 12) := box11985_9_gram24_run0Rows.map Grid.ofRows
private theorem box11985_9_gram24_run0_eq : (box11985_9_gram23_left.bind (run row11985Orientation.signs 7 0xa37554ba53b850b853b7a7b5b495)) = box11985_9_gram24_run0 := by decide +kernel

private theorem box11985_9_gram24_run : box11985_9_gram23_left.bind (run row11985Orientation.signs 7 0xa37554ba53b850b853b7a7b5b495) = box11985_9_gram24_run0 :=
  box11985_9_gram24_run0_eq

private def box11985_9_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_9_gram24_run0 0 0 5 9 (-43598166539718) false).map Grid.toRows)
private def box11985_9_gram24_left : Option (Grid 12) := box11985_9_gram24_leftRows.map Grid.ofRows
private theorem box11985_9_gram24_left_eq : splitChild? row11985Orientation.signs box11985_9_gram24_run0 0 0 5 9 (-43598166539718) false = box11985_9_gram24_left := by decide +kernel

private def box11985_9_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_9_gram24_run0 0 0 5 9 (-43598166539718) true).map Grid.toRows)
private def box11985_9_gram24_right : Option (Grid 12) := box11985_9_gram24_rightRows.map Grid.ofRows
private theorem box11985_9_gram24_right_eq : splitChild? row11985Orientation.signs box11985_9_gram24_run0 0 0 5 9 (-43598166539718) true = box11985_9_gram24_right := by decide +kernel

private def box11985_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_9_gram24_left.bind (run row11985Orientation.signs 10 0x92b6b29592b6b29592b6b295a97554ba92b6b495))).map Grid.toRows)
private def box11985_9_gram25_run0 : Option (Grid 12) := box11985_9_gram25_run0Rows.map Grid.ofRows
private theorem box11985_9_gram25_run0_eq : (box11985_9_gram24_left.bind (run row11985Orientation.signs 10 0x92b6b29592b6b29592b6b295a97554ba92b6b495)) = box11985_9_gram25_run0 := by decide +kernel

private theorem box11985_9_gram25_run : box11985_9_gram24_left.bind (run row11985Orientation.signs 10 0x92b6b29592b6b29592b6b295a97554ba92b6b495) = box11985_9_gram25_run0 :=
  box11985_9_gram25_run0_eq

private def box11985_9_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_9_gram25_run0 0 0 5 11 (-103427988558199) false).map Grid.toRows)
private def box11985_9_gram25_left : Option (Grid 12) := box11985_9_gram25_leftRows.map Grid.ofRows
private theorem box11985_9_gram25_left_eq : splitChild? row11985Orientation.signs box11985_9_gram25_run0 0 0 5 11 (-103427988558199) false = box11985_9_gram25_left := by decide +kernel

private def box11985_9_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_9_gram25_run0 0 0 5 11 (-103427988558199) true).map Grid.toRows)
private def box11985_9_gram25_right : Option (Grid 12) := box11985_9_gram25_rightRows.map Grid.ofRows
private theorem box11985_9_gram25_right_eq : splitChild? row11985Orientation.signs box11985_9_gram25_run0 0 0 5 11 (-103427988558199) true = box11985_9_gram25_right := by decide +kernel

private def box11985_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_9_gram25_left.bind (run row11985Orientation.signs 14 0xa197a97591a4a194a1729172a29792b6b296a9b5a7b597b5a2b592b5))).map Grid.toRows)
private def box11985_9_gram26_run0 : Option (Grid 12) := box11985_9_gram26_run0Rows.map Grid.ofRows
private theorem box11985_9_gram26_run0_eq : (box11985_9_gram25_left.bind (run row11985Orientation.signs 14 0xa197a97591a4a194a1729172a29792b6b296a9b5a7b597b5a2b592b5)) = box11985_9_gram26_run0 := by decide +kernel

private theorem box11985_9_gram26_run : box11985_9_gram25_left.bind (run row11985Orientation.signs 14 0xa197a97591a4a194a1729172a29792b6b296a9b5a7b597b5a2b592b5) = box11985_9_gram26_run0 :=
  box11985_9_gram26_run0_eq

def box11985_9_gram26 : Tree 12 := .close 14 0xa197a97591a4a194a1729172a29792b6b296a9b5a7b597b5a2b592b5
private theorem box11985_9_gram26_checked : box11985_9_gram26.checkToFrom row11985Orientation.signs (fun _ => false) box11985_9_gram25_left = true :=
  Tree.checkToFrom_close_eq box11985_9_gram26_run (by decide +kernel)

private def box11985_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_9_gram25_right.bind (run row11985Orientation.signs 13 0x974191a7a19791a4a194917274ba92b6a9b5a7b597b5b495b295))).map Grid.toRows)
private def box11985_9_gram27_run0 : Option (Grid 12) := box11985_9_gram27_run0Rows.map Grid.ofRows
private theorem box11985_9_gram27_run0_eq : (box11985_9_gram25_right.bind (run row11985Orientation.signs 13 0x974191a7a19791a4a194917274ba92b6a9b5a7b597b5b495b295)) = box11985_9_gram27_run0 := by decide +kernel

private theorem box11985_9_gram27_run : box11985_9_gram25_right.bind (run row11985Orientation.signs 13 0x974191a7a19791a4a194917274ba92b6a9b5a7b597b5b495b295) = box11985_9_gram27_run0 :=
  box11985_9_gram27_run0_eq

def box11985_9_gram27 : Tree 12 := .close 13 0x974191a7a19791a4a194917274ba92b6a9b5a7b597b5b495b295
private theorem box11985_9_gram27_checked : box11985_9_gram27.checkToFrom row11985Orientation.signs (fun _ => false) box11985_9_gram25_right = true :=
  Tree.checkToFrom_close_eq box11985_9_gram27_run (by decide +kernel)

def box11985_9_gram25 : Tree 12 := .split 10 0x92b6b29592b6b29592b6b295a97554ba92b6b495 5 11 (-103427988558199) box11985_9_gram26 box11985_9_gram27
private theorem box11985_9_gram25_checked : box11985_9_gram25.checkToFrom row11985Orientation.signs (fun _ => false) box11985_9_gram24_left = true :=
  Tree.checkToFrom_split_eq box11985_9_gram25_run box11985_9_gram25_left_eq box11985_9_gram25_right_eq box11985_9_gram26_checked box11985_9_gram27_checked

private def box11985_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_9_gram24_right.bind (run row11985Orientation.signs 32 0x4031431043a64095908590a4506460545062403163204310a0b843a6a364b0546054506240316320431043a6605450626320605450624031431043a6a36460544031431050b8b084b0545062403143106054403143a663a88695a085a975a875873265b98795b49584958295))).map Grid.toRows)
private def box11985_9_gram28_run0 : Option (Grid 12) := box11985_9_gram28_run0Rows.map Grid.ofRows
private theorem box11985_9_gram28_run0_eq : (box11985_9_gram24_right.bind (run row11985Orientation.signs 32 0x4031431043a64095908590a4506460545062403163204310a0b843a6a364b0546054506240316320431043a6605450626320605450624031431043a6a36460544031431050b8b084b0545062403143106054403143a663a88695a085a975a875873265b98795b49584958295)) = box11985_9_gram28_run0 := by decide +kernel

private def box11985_9_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_9_gram28_run0.bind (run row11985Orientation.signs 22 0x4031431043a64095908590a4506460545062403163204310a0b843a6a364b0546054506240316320431043a6))).map Grid.toRows)
private def box11985_9_gram28_run32 : Option (Grid 12) := box11985_9_gram28_run32Rows.map Grid.ofRows
private theorem box11985_9_gram28_run32_eq : (box11985_9_gram28_run0.bind (run row11985Orientation.signs 22 0x4031431043a64095908590a4506460545062403163204310a0b843a6a364b0546054506240316320431043a6)) = box11985_9_gram28_run32 := by decide +kernel

private theorem box11985_9_gram28_run : box11985_9_gram24_right.bind (run row11985Orientation.signs 54 0x4031431043a64095908590a4506460545062403163204310a0b843a6a364b0546054506240316320431043a6605450626320605450624031431043a6a36460544031431050b8b084b0545062403143106054403143a663a88695a085a975a875873265b98795b49584958295) = box11985_9_gram28_run32 :=
  run_from_eq row11985Orientation.signs 32 22 0x4031431043a64095908590a4506460545062403163204310a0b843a6a364b0546054506240316320431043a6605450626320605450624031431043a6a36460544031431050b8b084b0545062403143106054403143a663a88695a085a975a875873265b98795b49584958295 box11985_9_gram28_run0_eq (box11985_9_gram28_run32_eq)

def box11985_9_gram28 : Tree 12 := .close 54 0x4031431043a64095908590a4506460545062403163204310a0b843a6a364b0546054506240316320431043a6605450626320605450624031431043a6a36460544031431050b8b084b0545062403143106054403143a663a88695a085a975a875873265b98795b49584958295
private theorem box11985_9_gram28_checked : box11985_9_gram28.checkToFrom row11985Orientation.signs (fun _ => false) box11985_9_gram24_right = true :=
  Tree.checkToFrom_close_eq box11985_9_gram28_run (by decide +kernel)

def box11985_9_gram24 : Tree 12 := .split 7 0xa37554ba53b850b853b7a7b5b495 5 9 (-43598166539718) box11985_9_gram25 box11985_9_gram28
private theorem box11985_9_gram24_checked : box11985_9_gram24.checkToFrom row11985Orientation.signs (fun _ => false) box11985_9_gram23_left = true :=
  Tree.checkToFrom_split_eq box11985_9_gram24_run box11985_9_gram24_left_eq box11985_9_gram24_right_eq box11985_9_gram25_checked box11985_9_gram28_checked

private def box11985_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_9_gram23_right.bind (run row11985Orientation.signs 3 0x74baa7b5a2b5))).map Grid.toRows)
private def box11985_9_gram29_run0 : Option (Grid 12) := box11985_9_gram29_run0Rows.map Grid.ofRows
private theorem box11985_9_gram29_run0_eq : (box11985_9_gram23_right.bind (run row11985Orientation.signs 3 0x74baa7b5a2b5)) = box11985_9_gram29_run0 := by decide +kernel

private theorem box11985_9_gram29_run : box11985_9_gram23_right.bind (run row11985Orientation.signs 3 0x74baa7b5a2b5) = box11985_9_gram29_run0 :=
  box11985_9_gram29_run0_eq

private def box11985_9_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_9_gram29_run0 0 0 5 9 (-43598166539718) false).map Grid.toRows)
private def box11985_9_gram29_left : Option (Grid 12) := box11985_9_gram29_leftRows.map Grid.ofRows
private theorem box11985_9_gram29_left_eq : splitChild? row11985Orientation.signs box11985_9_gram29_run0 0 0 5 9 (-43598166539718) false = box11985_9_gram29_left := by decide +kernel

private def box11985_9_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_9_gram29_run0 0 0 5 9 (-43598166539718) true).map Grid.toRows)
private def box11985_9_gram29_right : Option (Grid 12) := box11985_9_gram29_rightRows.map Grid.ofRows
private theorem box11985_9_gram29_right_eq : splitChild? row11985Orientation.signs box11985_9_gram29_run0 0 0 5 9 (-43598166539718) true = box11985_9_gram29_right := by decide +kernel

private def box11985_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_9_gram29_left.bind (run row11985Orientation.signs 1 0xa975))).map Grid.toRows)
private def box11985_9_gram30_run0 : Option (Grid 12) := box11985_9_gram30_run0Rows.map Grid.ofRows
private theorem box11985_9_gram30_run0_eq : (box11985_9_gram29_left.bind (run row11985Orientation.signs 1 0xa975)) = box11985_9_gram30_run0 := by decide +kernel

private theorem box11985_9_gram30_run : box11985_9_gram29_left.bind (run row11985Orientation.signs 1 0xa975) = box11985_9_gram30_run0 :=
  box11985_9_gram30_run0_eq

private def box11985_9_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_9_gram30_run0 0 0 5 11 (-80539250930689) false).map Grid.toRows)
private def box11985_9_gram30_left : Option (Grid 12) := box11985_9_gram30_leftRows.map Grid.ofRows
private theorem box11985_9_gram30_left_eq : splitChild? row11985Orientation.signs box11985_9_gram30_run0 0 0 5 11 (-80539250930689) false = box11985_9_gram30_left := by decide +kernel

private def box11985_9_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_9_gram30_run0 0 0 5 11 (-80539250930689) true).map Grid.toRows)
private def box11985_9_gram30_right : Option (Grid 12) := box11985_9_gram30_rightRows.map Grid.ofRows
private theorem box11985_9_gram30_right_eq : splitChild? row11985Orientation.signs box11985_9_gram30_run0 0 0 5 11 (-80539250930689) true = box11985_9_gram30_right := by decide +kernel

private def box11985_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_9_gram30_left.bind (run row11985Orientation.signs 16 0xa197a19491749172213032102197926591a474ba65b9b4a9a9b5a7b597b5b495))).map Grid.toRows)
private def box11985_9_gram31_run0 : Option (Grid 12) := box11985_9_gram31_run0Rows.map Grid.ofRows
private theorem box11985_9_gram31_run0_eq : (box11985_9_gram30_left.bind (run row11985Orientation.signs 16 0xa197a19491749172213032102197926591a474ba65b9b4a9a9b5a7b597b5b495)) = box11985_9_gram31_run0 := by decide +kernel

private theorem box11985_9_gram31_run : box11985_9_gram30_left.bind (run row11985Orientation.signs 16 0xa197a19491749172213032102197926591a474ba65b9b4a9a9b5a7b597b5b495) = box11985_9_gram31_run0 :=
  box11985_9_gram31_run0_eq

def box11985_9_gram31 : Tree 12 := .close 16 0xa197a19491749172213032102197926591a474ba65b9b4a9a9b5a7b597b5b495
private theorem box11985_9_gram31_checked : box11985_9_gram31.checkToFrom row11985Orientation.signs (fun _ => false) box11985_9_gram30_left = true :=
  Tree.checkToFrom_close_eq box11985_9_gram31_run (by decide +kernel)

private def box11985_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_9_gram30_right.bind (run row11985Orientation.signs 14 0x917491722130321074ba2197b495926591a465b9b4a9a9b5a7b597b5))).map Grid.toRows)
private def box11985_9_gram32_run0 : Option (Grid 12) := box11985_9_gram32_run0Rows.map Grid.ofRows
private theorem box11985_9_gram32_run0_eq : (box11985_9_gram30_right.bind (run row11985Orientation.signs 14 0x917491722130321074ba2197b495926591a465b9b4a9a9b5a7b597b5)) = box11985_9_gram32_run0 := by decide +kernel

private theorem box11985_9_gram32_run : box11985_9_gram30_right.bind (run row11985Orientation.signs 14 0x917491722130321074ba2197b495926591a465b9b4a9a9b5a7b597b5) = box11985_9_gram32_run0 :=
  box11985_9_gram32_run0_eq

def box11985_9_gram32 : Tree 12 := .close 14 0x917491722130321074ba2197b495926591a465b9b4a9a9b5a7b597b5
private theorem box11985_9_gram32_checked : box11985_9_gram32.checkToFrom row11985Orientation.signs (fun _ => false) box11985_9_gram30_right = true :=
  Tree.checkToFrom_close_eq box11985_9_gram32_run (by decide +kernel)

def box11985_9_gram30 : Tree 12 := .split 1 0xa975 5 11 (-80539250930689) box11985_9_gram31 box11985_9_gram32
private theorem box11985_9_gram30_checked : box11985_9_gram30.checkToFrom row11985Orientation.signs (fun _ => false) box11985_9_gram29_left = true :=
  Tree.checkToFrom_split_eq box11985_9_gram30_run box11985_9_gram30_left_eq box11985_9_gram30_right_eq box11985_9_gram31_checked box11985_9_gram32_checked

private def box11985_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_9_gram29_right.bind (run row11985Orientation.signs 32 0x51baa1b751b7b1a75197b1a47194b1729172517274a121303210b197219774a6b2a572a5a1947194917276a174a1a271213061203210a1949172617221303210219774a676957295926591a465b9a9b5a975))).map Grid.toRows)
private def box11985_9_gram33_run0 : Option (Grid 12) := box11985_9_gram33_run0Rows.map Grid.ofRows
private theorem box11985_9_gram33_run0_eq : (box11985_9_gram29_right.bind (run row11985Orientation.signs 32 0x51baa1b751b7b1a75197b1a47194b1729172517274a121303210b197219774a6b2a572a5a1947194917276a174a1a271213061203210a1949172617221303210219774a676957295926591a465b9a9b5a975)) = box11985_9_gram33_run0 := by decide +kernel

private def box11985_9_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_9_gram33_run0.bind (run row11985Orientation.signs 9 0x51baa1b751b7b1a75197b1a47194b1729172))).map Grid.toRows)
private def box11985_9_gram33_run32 : Option (Grid 12) := box11985_9_gram33_run32Rows.map Grid.ofRows
private theorem box11985_9_gram33_run32_eq : (box11985_9_gram33_run0.bind (run row11985Orientation.signs 9 0x51baa1b751b7b1a75197b1a47194b1729172)) = box11985_9_gram33_run32 := by decide +kernel

private theorem box11985_9_gram33_run : box11985_9_gram29_right.bind (run row11985Orientation.signs 41 0x51baa1b751b7b1a75197b1a47194b1729172517274a121303210b197219774a6b2a572a5a1947194917276a174a1a271213061203210a1949172617221303210219774a676957295926591a465b9a9b5a975) = box11985_9_gram33_run32 :=
  run_from_eq row11985Orientation.signs 32 9 0x51baa1b751b7b1a75197b1a47194b1729172517274a121303210b197219774a6b2a572a5a1947194917276a174a1a271213061203210a1949172617221303210219774a676957295926591a465b9a9b5a975 box11985_9_gram33_run0_eq (box11985_9_gram33_run32_eq)

def box11985_9_gram33 : Tree 12 := .close 41 0x51baa1b751b7b1a75197b1a47194b1729172517274a121303210b197219774a6b2a572a5a1947194917276a174a1a271213061203210a1949172617221303210219774a676957295926591a465b9a9b5a975
private theorem box11985_9_gram33_checked : box11985_9_gram33.checkToFrom row11985Orientation.signs (fun _ => false) box11985_9_gram29_right = true :=
  Tree.checkToFrom_close_eq box11985_9_gram33_run (by decide +kernel)

def box11985_9_gram29 : Tree 12 := .split 3 0x74baa7b5a2b5 5 9 (-43598166539718) box11985_9_gram30 box11985_9_gram33
private theorem box11985_9_gram29_checked : box11985_9_gram29.checkToFrom row11985Orientation.signs (fun _ => false) box11985_9_gram23_right = true :=
  Tree.checkToFrom_split_eq box11985_9_gram29_run box11985_9_gram29_left_eq box11985_9_gram29_right_eq box11985_9_gram30_checked box11985_9_gram33_checked

def box11985_9_gram23 : Tree 12 := .split 0 0x0 5 11 (-91983619744444) box11985_9_gram24 box11985_9_gram29
private theorem box11985_9_gram23_checked : box11985_9_gram23.checkToFrom row11985Orientation.signs (fun _ => false) box11985_9_gram11_right = true :=
  Tree.checkToFrom_split_eq box11985_9_gram23_run box11985_9_gram23_left_eq box11985_9_gram23_right_eq box11985_9_gram24_checked box11985_9_gram29_checked

def box11985_9_gram11 : Tree 12 := .split 0 0x0 5 9 (-63878926217521) box11985_9_gram12 box11985_9_gram23
private theorem box11985_9_gram11_checked : box11985_9_gram11.checkToFrom row11985Orientation.signs (fun _ => false) box11985_9_gram10_left = true :=
  Tree.checkToFrom_split_eq box11985_9_gram11_run box11985_9_gram11_left_eq box11985_9_gram11_right_eq box11985_9_gram12_checked box11985_9_gram23_checked

private def box11985_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_9_gram10_right.bind (run row11985Orientation.signs 11 0xa7b5b5a7a7b5b5a7a7b5b5a7a7b5b5a7a7b5b5a7a7b5))).map Grid.toRows)
private def box11985_9_gram34_run0 : Option (Grid 12) := box11985_9_gram34_run0Rows.map Grid.ofRows
private theorem box11985_9_gram34_run0_eq : (box11985_9_gram10_right.bind (run row11985Orientation.signs 11 0xa7b5b5a7a7b5b5a7a7b5b5a7a7b5b5a7a7b5b5a7a7b5)) = box11985_9_gram34_run0 := by decide +kernel

private theorem box11985_9_gram34_run : box11985_9_gram10_right.bind (run row11985Orientation.signs 11 0xa7b5b5a7a7b5b5a7a7b5b5a7a7b5b5a7a7b5b5a7a7b5) = box11985_9_gram34_run0 :=
  box11985_9_gram34_run0_eq

def box11985_9_gram34 : Tree 12 := .close 11 0xa7b5b5a7a7b5b5a7a7b5b5a7a7b5b5a7a7b5b5a7a7b5
private theorem box11985_9_gram34_checked : box11985_9_gram34.checkToFrom row11985Orientation.signs (fun _ => false) box11985_9_gram10_right = true :=
  Tree.checkToFrom_close_eq box11985_9_gram34_run (by decide +kernel)

def box11985_9_gram10 : Tree 12 := .split 0 0x0 5 11 (-69094882116934) box11985_9_gram11 box11985_9_gram34
private theorem box11985_9_gram10_checked : box11985_9_gram10.checkToFrom row11985Orientation.signs (fun _ => false) box11985_9_gram6_right = true :=
  Tree.checkToFrom_split_eq box11985_9_gram10_run box11985_9_gram10_left_eq box11985_9_gram10_right_eq box11985_9_gram11_checked box11985_9_gram34_checked

def box11985_9_gram6 : Tree 12 := .split 0 0x0 5 9 (-104440445573128) box11985_9_gram7 box11985_9_gram10
private theorem box11985_9_gram6_checked : box11985_9_gram6.checkToFrom row11985Orientation.signs (fun _ => false) box11985_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box11985_9_gram6_run box11985_9_gram6_left_eq box11985_9_gram6_right_eq box11985_9_gram7_checked box11985_9_gram10_checked

def box11985_9_gram0 : Tree 12 := .split 6 0x21303270a3b8b3726372b072 5 11 (-114872357371954) box11985_9_gram1 box11985_9_gram6
private theorem box11985_9_gram0_checked : box11985_9_gram0.checkToFrom row11985Orientation.signs (fun _ => false) box11985_9_start = true :=
  Tree.checkToFrom_split_eq box11985_9_gram0_run box11985_9_gram0_left_eq box11985_9_gram0_right_eq box11985_9_gram1_checked box11985_9_gram6_checked

def box11985_9 : CoherenceTree 12 := .box box11985_9_gram0

theorem box11985_9_checked : box11985_9.withAngles row11985Pattern row11985Orientation.signs row11985Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11985Pattern) (s := row11985Orientation.signs) (cuts := row11985Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box11985_9_gram0)
    box11985_9_start_eq box11985_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
