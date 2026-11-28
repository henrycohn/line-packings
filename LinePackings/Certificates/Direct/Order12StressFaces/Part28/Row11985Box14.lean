module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11985Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11985Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11985 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11985_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11985Pattern row11985Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box11985_14_start : Option (Grid 12) := box11985_14_startRows.map Grid.ofRows
private theorem box11985_14_start_eq : (some (angleStart row11985Pattern row11985Cuts (208959985835573, 209329421742506))) = box11985_14_start := by decide +kernel

private def box11985_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_14_start.bind (run row11985Orientation.signs 8 0x92b6b276a3b8a964b37293726372b072))).map Grid.toRows)
private def box11985_14_gram0_run0 : Option (Grid 12) := box11985_14_gram0_run0Rows.map Grid.ofRows
private theorem box11985_14_gram0_run0_eq : (box11985_14_start.bind (run row11985Orientation.signs 8 0x92b6b276a3b8a964b37293726372b072)) = box11985_14_gram0_run0 := by decide +kernel

private theorem box11985_14_gram0_run : box11985_14_start.bind (run row11985Orientation.signs 8 0x92b6b276a3b8a964b37293726372b072) = box11985_14_gram0_run0 :=
  box11985_14_gram0_run0_eq

private def box11985_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_14_gram0_run0 0 0 5 11 (-114810394951943) false).map Grid.toRows)
private def box11985_14_gram0_left : Option (Grid 12) := box11985_14_gram0_leftRows.map Grid.ofRows
private theorem box11985_14_gram0_left_eq : splitChild? row11985Orientation.signs box11985_14_gram0_run0 0 0 5 11 (-114810394951943) false = box11985_14_gram0_left := by decide +kernel

private def box11985_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_14_gram0_run0 0 0 5 11 (-114810394951943) true).map Grid.toRows)
private def box11985_14_gram0_right : Option (Grid 12) := box11985_14_gram0_rightRows.map Grid.ofRows
private theorem box11985_14_gram0_right_eq : splitChild? row11985Orientation.signs box11985_14_gram0_run0 0 0 5 11 (-114810394951943) true = box11985_14_gram0_right := by decide +kernel

private def box11985_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_14_gram0_left.bind (run row11985Orientation.signs 32 0x51b7b1949154518381ba51bab875a875b194a194875395b29172b1325132b130213054baa7b853b853b792b6b29672853285b875b37582738753b59253b8329853b792b6b596b29692b582b5b495b08565b2))).map Grid.toRows)
private def box11985_14_gram1_run0 : Option (Grid 12) := box11985_14_gram1_run0Rows.map Grid.ofRows
private theorem box11985_14_gram1_run0_eq : (box11985_14_gram0_left.bind (run row11985Orientation.signs 32 0x51b7b1949154518381ba51bab875a875b194a194875395b29172b1325132b130213054baa7b853b853b792b6b29672853285b875b37582738753b59253b8329853b792b6b596b29692b582b5b495b08565b2)) = box11985_14_gram1_run0 := by decide +kernel

private def box11985_14_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_14_gram1_run0.bind (run row11985Orientation.signs 9 0x51b7b1949154518381ba51bab875a875b194))).map Grid.toRows)
private def box11985_14_gram1_run32 : Option (Grid 12) := box11985_14_gram1_run32Rows.map Grid.ofRows
private theorem box11985_14_gram1_run32_eq : (box11985_14_gram1_run0.bind (run row11985Orientation.signs 9 0x51b7b1949154518381ba51bab875a875b194)) = box11985_14_gram1_run32 := by decide +kernel

private theorem box11985_14_gram1_run : box11985_14_gram0_left.bind (run row11985Orientation.signs 41 0x51b7b1949154518381ba51bab875a875b194a194875395b29172b1325132b130213054baa7b853b853b792b6b29672853285b875b37582738753b59253b8329853b792b6b596b29692b582b5b495b08565b2) = box11985_14_gram1_run32 :=
  run_from_eq row11985Orientation.signs 32 9 0x51b7b1949154518381ba51bab875a875b194a194875395b29172b1325132b130213054baa7b853b853b792b6b29672853285b875b37582738753b59253b8329853b792b6b596b29692b582b5b495b08565b2 box11985_14_gram1_run0_eq (box11985_14_gram1_run32_eq)

def box11985_14_gram1 : Tree 12 := .close 41 0x51b7b1949154518381ba51bab875a875b194a194875395b29172b1325132b130213054baa7b853b853b792b6b29672853285b875b37582738753b59253b8329853b792b6b596b29692b582b5b495b08565b2
private theorem box11985_14_gram1_checked : box11985_14_gram1.checkToFrom row11985Orientation.signs (fun _ => false) box11985_14_gram0_left = true :=
  Tree.checkToFrom_close_eq box11985_14_gram1_run (by decide +kernel)

private theorem box11985_14_gram2_run : box11985_14_gram0_right.bind (run row11985Orientation.signs 0 0x0) = box11985_14_gram0_right :=
  run_from_zero row11985Orientation.signs 0 box11985_14_gram0_right

private def box11985_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_14_gram0_right 0 0 5 9 (-104845622248727) false).map Grid.toRows)
private def box11985_14_gram2_left : Option (Grid 12) := box11985_14_gram2_leftRows.map Grid.ofRows
private theorem box11985_14_gram2_left_eq : splitChild? row11985Orientation.signs box11985_14_gram0_right 0 0 5 9 (-104845622248727) false = box11985_14_gram2_left := by decide +kernel

private def box11985_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_14_gram0_right 0 0 5 9 (-104845622248727) true).map Grid.toRows)
private def box11985_14_gram2_right : Option (Grid 12) := box11985_14_gram2_rightRows.map Grid.ofRows
private theorem box11985_14_gram2_right_eq : splitChild? row11985Orientation.signs box11985_14_gram0_right 0 0 5 9 (-104845622248727) true = box11985_14_gram2_right := by decide +kernel

private def box11985_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_14_gram2_left.bind (run row11985Orientation.signs 8 0x74ba92b642a6b296a795b49574959275))).map Grid.toRows)
private def box11985_14_gram3_run0 : Option (Grid 12) := box11985_14_gram3_run0Rows.map Grid.ofRows
private theorem box11985_14_gram3_run0_eq : (box11985_14_gram2_left.bind (run row11985Orientation.signs 8 0x74ba92b642a6b296a795b49574959275)) = box11985_14_gram3_run0 := by decide +kernel

private theorem box11985_14_gram3_run : box11985_14_gram2_left.bind (run row11985Orientation.signs 8 0x74ba92b642a6b296a795b49574959275) = box11985_14_gram3_run0 :=
  box11985_14_gram3_run0_eq

private def box11985_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_14_gram3_run0 0 0 5 11 (-71794378605327) false).map Grid.toRows)
private def box11985_14_gram3_left : Option (Grid 12) := box11985_14_gram3_leftRows.map Grid.ofRows
private theorem box11985_14_gram3_left_eq : splitChild? row11985Orientation.signs box11985_14_gram3_run0 0 0 5 11 (-71794378605327) false = box11985_14_gram3_left := by decide +kernel

private def box11985_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_14_gram3_run0 0 0 5 11 (-71794378605327) true).map Grid.toRows)
private def box11985_14_gram3_right : Option (Grid 12) := box11985_14_gram3_rightRows.map Grid.ofRows
private theorem box11985_14_gram3_right_eq : splitChild? row11985Orientation.signs box11985_14_gram3_run0 0 0 5 11 (-71794378605327) true = box11985_14_gram3_right := by decide +kernel

private def box11985_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_14_gram3_left.bind (run row11985Orientation.signs 18 0x74212130321074ba42b992b6b296a7b572b52174b592213042b9329792b6b29692b5b495))).map Grid.toRows)
private def box11985_14_gram4_run0 : Option (Grid 12) := box11985_14_gram4_run0Rows.map Grid.ofRows
private theorem box11985_14_gram4_run0_eq : (box11985_14_gram3_left.bind (run row11985Orientation.signs 18 0x74212130321074ba42b992b6b296a7b572b52174b592213042b9329792b6b29692b5b495)) = box11985_14_gram4_run0 := by decide +kernel

private theorem box11985_14_gram4_run : box11985_14_gram3_left.bind (run row11985Orientation.signs 18 0x74212130321074ba42b992b6b296a7b572b52174b592213042b9329792b6b29692b5b495) = box11985_14_gram4_run0 :=
  box11985_14_gram4_run0_eq

def box11985_14_gram4 : Tree 12 := .close 18 0x74212130321074ba42b992b6b296a7b572b52174b592213042b9329792b6b29692b5b495
private theorem box11985_14_gram4_checked : box11985_14_gram4.checkToFrom row11985Orientation.signs (fun _ => false) box11985_14_gram3_left = true :=
  Tree.checkToFrom_close_eq box11985_14_gram4_run (by decide +kernel)

private def box11985_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_14_gram3_right.bind (run row11985Orientation.signs 2 0xa5b7a7b5))).map Grid.toRows)
private def box11985_14_gram5_run0 : Option (Grid 12) := box11985_14_gram5_run0Rows.map Grid.ofRows
private theorem box11985_14_gram5_run0_eq : (box11985_14_gram3_right.bind (run row11985Orientation.signs 2 0xa5b7a7b5)) = box11985_14_gram5_run0 := by decide +kernel

private theorem box11985_14_gram5_run : box11985_14_gram3_right.bind (run row11985Orientation.signs 2 0xa5b7a7b5) = box11985_14_gram5_run0 :=
  box11985_14_gram5_run0_eq

def box11985_14_gram5 : Tree 12 := .close 2 0xa5b7a7b5
private theorem box11985_14_gram5_checked : box11985_14_gram5.checkToFrom row11985Orientation.signs (fun _ => false) box11985_14_gram3_right = true :=
  Tree.checkToFrom_close_eq box11985_14_gram5_run (by decide +kernel)

def box11985_14_gram3 : Tree 12 := .split 8 0x74ba92b642a6b296a795b49574959275 5 11 (-71794378605327) box11985_14_gram4 box11985_14_gram5
private theorem box11985_14_gram3_checked : box11985_14_gram3.checkToFrom row11985Orientation.signs (fun _ => false) box11985_14_gram2_left = true :=
  Tree.checkToFrom_split_eq box11985_14_gram3_run box11985_14_gram3_left_eq box11985_14_gram3_right_eq box11985_14_gram4_checked box11985_14_gram5_checked

private theorem box11985_14_gram6_run : box11985_14_gram2_right.bind (run row11985Orientation.signs 0 0x0) = box11985_14_gram2_right :=
  run_from_zero row11985Orientation.signs 0 box11985_14_gram2_right

private def box11985_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_14_gram2_right 0 0 5 11 (-71794378605327) false).map Grid.toRows)
private def box11985_14_gram6_left : Option (Grid 12) := box11985_14_gram6_leftRows.map Grid.ofRows
private theorem box11985_14_gram6_left_eq : splitChild? row11985Orientation.signs box11985_14_gram2_right 0 0 5 11 (-71794378605327) false = box11985_14_gram6_left := by decide +kernel

private def box11985_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_14_gram2_right 0 0 5 11 (-71794378605327) true).map Grid.toRows)
private def box11985_14_gram6_right : Option (Grid 12) := box11985_14_gram6_rightRows.map Grid.ofRows
private theorem box11985_14_gram6_right_eq : splitChild? row11985Orientation.signs box11985_14_gram2_right 0 0 5 11 (-71794378605327) true = box11985_14_gram6_right := by decide +kernel

private theorem box11985_14_gram7_run : box11985_14_gram6_left.bind (run row11985Orientation.signs 0 0x0) = box11985_14_gram6_left :=
  run_from_zero row11985Orientation.signs 0 box11985_14_gram6_left

private def box11985_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_14_gram6_left 0 0 5 9 (-66811992253719) false).map Grid.toRows)
private def box11985_14_gram7_left : Option (Grid 12) := box11985_14_gram7_leftRows.map Grid.ofRows
private theorem box11985_14_gram7_left_eq : splitChild? row11985Orientation.signs box11985_14_gram6_left 0 0 5 9 (-66811992253719) false = box11985_14_gram7_left := by decide +kernel

private def box11985_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_14_gram6_left 0 0 5 9 (-66811992253719) true).map Grid.toRows)
private def box11985_14_gram7_right : Option (Grid 12) := box11985_14_gram7_rightRows.map Grid.ofRows
private theorem box11985_14_gram7_right_eq : splitChild? row11985Orientation.signs box11985_14_gram6_left 0 0 5 9 (-66811992253719) true = box11985_14_gram7_right := by decide +kernel

private theorem box11985_14_gram8_run : box11985_14_gram7_left.bind (run row11985Orientation.signs 0 0x0) = box11985_14_gram7_left :=
  run_from_zero row11985Orientation.signs 0 box11985_14_gram7_left

private def box11985_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_14_gram7_left 0 0 5 11 (-93302386778635) false).map Grid.toRows)
private def box11985_14_gram8_left : Option (Grid 12) := box11985_14_gram8_leftRows.map Grid.ofRows
private theorem box11985_14_gram8_left_eq : splitChild? row11985Orientation.signs box11985_14_gram7_left 0 0 5 11 (-93302386778635) false = box11985_14_gram8_left := by decide +kernel

private def box11985_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_14_gram7_left 0 0 5 11 (-93302386778635) true).map Grid.toRows)
private def box11985_14_gram8_right : Option (Grid 12) := box11985_14_gram8_rightRows.map Grid.ofRows
private theorem box11985_14_gram8_right_eq : splitChild? row11985Orientation.signs box11985_14_gram7_left 0 0 5 11 (-93302386778635) true = box11985_14_gram8_right := by decide +kernel

private def box11985_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_14_gram8_left.bind (run row11985Orientation.signs 32 0x704240717031429772a5719497b291727032742121304297b296a2b572a5328597b242b992b6b296a2b572b5a2b892b6b296829574ba53b892b642b6b296a7b592b582b5b495))).map Grid.toRows)
private def box11985_14_gram9_run0 : Option (Grid 12) := box11985_14_gram9_run0Rows.map Grid.ofRows
private theorem box11985_14_gram9_run0_eq : (box11985_14_gram8_left.bind (run row11985Orientation.signs 32 0x704240717031429772a5719497b291727032742121304297b296a2b572a5328597b242b992b6b296a2b572b5a2b892b6b296829574ba53b892b642b6b296a7b592b582b5b495)) = box11985_14_gram9_run0 := by decide +kernel

private def box11985_14_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_14_gram9_run0.bind (run row11985Orientation.signs 3 0x704240717031))).map Grid.toRows)
private def box11985_14_gram9_run32 : Option (Grid 12) := box11985_14_gram9_run32Rows.map Grid.ofRows
private theorem box11985_14_gram9_run32_eq : (box11985_14_gram9_run0.bind (run row11985Orientation.signs 3 0x704240717031)) = box11985_14_gram9_run32 := by decide +kernel

private theorem box11985_14_gram9_run : box11985_14_gram8_left.bind (run row11985Orientation.signs 35 0x704240717031429772a5719497b291727032742121304297b296a2b572a5328597b242b992b6b296a2b572b5a2b892b6b296829574ba53b892b642b6b296a7b592b582b5b495) = box11985_14_gram9_run32 :=
  run_from_eq row11985Orientation.signs 32 3 0x704240717031429772a5719497b291727032742121304297b296a2b572a5328597b242b992b6b296a2b572b5a2b892b6b296829574ba53b892b642b6b296a7b592b582b5b495 box11985_14_gram9_run0_eq (box11985_14_gram9_run32_eq)

def box11985_14_gram9 : Tree 12 := .close 35 0x704240717031429772a5719497b291727032742121304297b296a2b572a5328597b242b992b6b296a2b572b5a2b892b6b296829574ba53b892b642b6b296a7b592b582b5b495
private theorem box11985_14_gram9_checked : box11985_14_gram9.checkToFrom row11985Orientation.signs (fun _ => false) box11985_14_gram8_left = true :=
  Tree.checkToFrom_close_eq box11985_14_gram9_run (by decide +kernel)

private def box11985_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_14_gram8_right.bind (run row11985Orientation.signs 2 0x873282b5))).map Grid.toRows)
private def box11985_14_gram10_run0 : Option (Grid 12) := box11985_14_gram10_run0Rows.map Grid.ofRows
private theorem box11985_14_gram10_run0_eq : (box11985_14_gram8_right.bind (run row11985Orientation.signs 2 0x873282b5)) = box11985_14_gram10_run0 := by decide +kernel

private theorem box11985_14_gram10_run : box11985_14_gram8_right.bind (run row11985Orientation.signs 2 0x873282b5) = box11985_14_gram10_run0 :=
  box11985_14_gram10_run0_eq

private def box11985_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_14_gram10_run0 0 0 5 9 (-85828807251223) false).map Grid.toRows)
private def box11985_14_gram10_left : Option (Grid 12) := box11985_14_gram10_leftRows.map Grid.ofRows
private theorem box11985_14_gram10_left_eq : splitChild? row11985Orientation.signs box11985_14_gram10_run0 0 0 5 9 (-85828807251223) false = box11985_14_gram10_left := by decide +kernel

private def box11985_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_14_gram10_run0 0 0 5 9 (-85828807251223) true).map Grid.toRows)
private def box11985_14_gram10_right : Option (Grid 12) := box11985_14_gram10_rightRows.map Grid.ofRows
private theorem box11985_14_gram10_right_eq : splitChild? row11985Orientation.signs box11985_14_gram10_run0 0 0 5 9 (-85828807251223) true = box11985_14_gram10_right := by decide +kernel

private def box11985_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_14_gram10_left.bind (run row11985Orientation.signs 8 0xa285b296829592b642b6b29692b5b495))).map Grid.toRows)
private def box11985_14_gram11_run0 : Option (Grid 12) := box11985_14_gram11_run0Rows.map Grid.ofRows
private theorem box11985_14_gram11_run0_eq : (box11985_14_gram10_left.bind (run row11985Orientation.signs 8 0xa285b296829592b642b6b29692b5b495)) = box11985_14_gram11_run0 := by decide +kernel

private theorem box11985_14_gram11_run : box11985_14_gram10_left.bind (run row11985Orientation.signs 8 0xa285b296829592b642b6b29692b5b495) = box11985_14_gram11_run0 :=
  box11985_14_gram11_run0_eq

private def box11985_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_14_gram11_run0 0 0 5 11 (-82548382691981) false).map Grid.toRows)
private def box11985_14_gram11_left : Option (Grid 12) := box11985_14_gram11_leftRows.map Grid.ofRows
private theorem box11985_14_gram11_left_eq : splitChild? row11985Orientation.signs box11985_14_gram11_run0 0 0 5 11 (-82548382691981) false = box11985_14_gram11_left := by decide +kernel

private def box11985_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_14_gram11_run0 0 0 5 11 (-82548382691981) true).map Grid.toRows)
private def box11985_14_gram11_right : Option (Grid 12) := box11985_14_gram11_rightRows.map Grid.ofRows
private theorem box11985_14_gram11_right_eq : splitChild? row11985Orientation.signs box11985_14_gram11_run0 0 0 5 11 (-82548382691981) true = box11985_14_gram11_right := by decide +kernel

private def box11985_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_14_gram11_left.bind (run row11985Orientation.signs 9 0x3120217474ba42b992b6b296a7b592b572b5))).map Grid.toRows)
private def box11985_14_gram12_run0 : Option (Grid 12) := box11985_14_gram12_run0Rows.map Grid.ofRows
private theorem box11985_14_gram12_run0_eq : (box11985_14_gram11_left.bind (run row11985Orientation.signs 9 0x3120217474ba42b992b6b296a7b592b572b5)) = box11985_14_gram12_run0 := by decide +kernel

private theorem box11985_14_gram12_run : box11985_14_gram11_left.bind (run row11985Orientation.signs 9 0x3120217474ba42b992b6b296a7b592b572b5) = box11985_14_gram12_run0 :=
  box11985_14_gram12_run0_eq

def box11985_14_gram12 : Tree 12 := .close 9 0x3120217474ba42b992b6b296a7b592b572b5
private theorem box11985_14_gram12_checked : box11985_14_gram12.checkToFrom row11985Orientation.signs (fun _ => false) box11985_14_gram11_left = true :=
  Tree.checkToFrom_close_eq box11985_14_gram12_run (by decide +kernel)

private def box11985_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_14_gram11_right.bind (run row11985Orientation.signs 27 0x917471839172817297412130719491723270213092b6b29697b597b27032327092b6b29672a58295708574ba92b6a7b587b5a2b5b895))).map Grid.toRows)
private def box11985_14_gram13_run0 : Option (Grid 12) := box11985_14_gram13_run0Rows.map Grid.ofRows
private theorem box11985_14_gram13_run0_eq : (box11985_14_gram11_right.bind (run row11985Orientation.signs 27 0x917471839172817297412130719491723270213092b6b29697b597b27032327092b6b29672a58295708574ba92b6a7b587b5a2b5b895)) = box11985_14_gram13_run0 := by decide +kernel

private theorem box11985_14_gram13_run : box11985_14_gram11_right.bind (run row11985Orientation.signs 27 0x917471839172817297412130719491723270213092b6b29697b597b27032327092b6b29672a58295708574ba92b6a7b587b5a2b5b895) = box11985_14_gram13_run0 :=
  box11985_14_gram13_run0_eq

def box11985_14_gram13 : Tree 12 := .close 27 0x917471839172817297412130719491723270213092b6b29697b597b27032327092b6b29672a58295708574ba92b6a7b587b5a2b5b895
private theorem box11985_14_gram13_checked : box11985_14_gram13.checkToFrom row11985Orientation.signs (fun _ => false) box11985_14_gram11_right = true :=
  Tree.checkToFrom_close_eq box11985_14_gram13_run (by decide +kernel)

def box11985_14_gram11 : Tree 12 := .split 8 0xa285b296829592b642b6b29692b5b495 5 11 (-82548382691981) box11985_14_gram12 box11985_14_gram13
private theorem box11985_14_gram11_checked : box11985_14_gram11.checkToFrom row11985Orientation.signs (fun _ => false) box11985_14_gram10_left = true :=
  Tree.checkToFrom_split_eq box11985_14_gram11_run box11985_14_gram11_left_eq box11985_14_gram11_right_eq box11985_14_gram12_checked box11985_14_gram13_checked

private theorem box11985_14_gram14_run : box11985_14_gram10_right.bind (run row11985Orientation.signs 0 0x0) = box11985_14_gram10_right :=
  run_from_zero row11985Orientation.signs 0 box11985_14_gram10_right

private def box11985_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_14_gram10_right 0 0 5 11 (-82548382691981) false).map Grid.toRows)
private def box11985_14_gram14_left : Option (Grid 12) := box11985_14_gram14_leftRows.map Grid.ofRows
private theorem box11985_14_gram14_left_eq : splitChild? row11985Orientation.signs box11985_14_gram10_right 0 0 5 11 (-82548382691981) false = box11985_14_gram14_left := by decide +kernel

private def box11985_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_14_gram10_right 0 0 5 11 (-82548382691981) true).map Grid.toRows)
private def box11985_14_gram14_right : Option (Grid 12) := box11985_14_gram14_rightRows.map Grid.ofRows
private theorem box11985_14_gram14_right_eq : splitChild? row11985Orientation.signs box11985_14_gram10_right 0 0 5 11 (-82548382691981) true = box11985_14_gram14_right := by decide +kernel

private def box11985_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_14_gram14_left.bind (run row11985Orientation.signs 32 0x7194718381bab1a791a7a197b194a1947194b17291a7a197b29672a5a19471949172213092b6b296a2b572a592b6b296a2b53295a28592b6b296a9b58295a975a87574ba53b853b7b19792b6b296a7b597b587b592b5b895b495))).map Grid.toRows)
private def box11985_14_gram15_run0 : Option (Grid 12) := box11985_14_gram15_run0Rows.map Grid.ofRows
private theorem box11985_14_gram15_run0_eq : (box11985_14_gram14_left.bind (run row11985Orientation.signs 32 0x7194718381bab1a791a7a197b194a1947194b17291a7a197b29672a5a19471949172213092b6b296a2b572a592b6b296a2b53295a28592b6b296a9b58295a975a87574ba53b853b7b19792b6b296a7b597b587b592b5b895b495)) = box11985_14_gram15_run0 := by decide +kernel

private def box11985_14_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_14_gram15_run0.bind (run row11985Orientation.signs 13 0x7194718381bab1a791a7a197b194a1947194b17291a7a197b296))).map Grid.toRows)
private def box11985_14_gram15_run32 : Option (Grid 12) := box11985_14_gram15_run32Rows.map Grid.ofRows
private theorem box11985_14_gram15_run32_eq : (box11985_14_gram15_run0.bind (run row11985Orientation.signs 13 0x7194718381bab1a791a7a197b194a1947194b17291a7a197b296)) = box11985_14_gram15_run32 := by decide +kernel

private theorem box11985_14_gram15_run : box11985_14_gram14_left.bind (run row11985Orientation.signs 45 0x7194718381bab1a791a7a197b194a1947194b17291a7a197b29672a5a19471949172213092b6b296a2b572a592b6b296a2b53295a28592b6b296a9b58295a975a87574ba53b853b7b19792b6b296a7b597b587b592b5b895b495) = box11985_14_gram15_run32 :=
  run_from_eq row11985Orientation.signs 32 13 0x7194718381bab1a791a7a197b194a1947194b17291a7a197b29672a5a19471949172213092b6b296a2b572a592b6b296a2b53295a28592b6b296a9b58295a975a87574ba53b853b7b19792b6b296a7b597b587b592b5b895b495 box11985_14_gram15_run0_eq (box11985_14_gram15_run32_eq)

def box11985_14_gram15 : Tree 12 := .close 45 0x7194718381bab1a791a7a197b194a1947194b17291a7a197b29672a5a19471949172213092b6b296a2b572a592b6b296a2b53295a28592b6b296a9b58295a975a87574ba53b853b7b19792b6b296a7b597b587b592b5b895b495
private theorem box11985_14_gram15_checked : box11985_14_gram15.checkToFrom row11985Orientation.signs (fun _ => false) box11985_14_gram14_left = true :=
  Tree.checkToFrom_close_eq box11985_14_gram15_run (by decide +kernel)

private def box11985_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_14_gram14_right.bind (run row11985Orientation.signs 6 0x213032707085a7b587b582b5))).map Grid.toRows)
private def box11985_14_gram16_run0 : Option (Grid 12) := box11985_14_gram16_run0Rows.map Grid.ofRows
private theorem box11985_14_gram16_run0_eq : (box11985_14_gram14_right.bind (run row11985Orientation.signs 6 0x213032707085a7b587b582b5)) = box11985_14_gram16_run0 := by decide +kernel

private theorem box11985_14_gram16_run : box11985_14_gram14_right.bind (run row11985Orientation.signs 6 0x213032707085a7b587b582b5) = box11985_14_gram16_run0 :=
  box11985_14_gram16_run0_eq

private def box11985_14_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_14_gram16_run0 0 0 5 9 (-76320399752471) false).map Grid.toRows)
private def box11985_14_gram16_left : Option (Grid 12) := box11985_14_gram16_leftRows.map Grid.ofRows
private theorem box11985_14_gram16_left_eq : splitChild? row11985Orientation.signs box11985_14_gram16_run0 0 0 5 9 (-76320399752471) false = box11985_14_gram16_left := by decide +kernel

private def box11985_14_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_14_gram16_run0 0 0 5 9 (-76320399752471) true).map Grid.toRows)
private def box11985_14_gram16_right : Option (Grid 12) := box11985_14_gram16_rightRows.map Grid.ofRows
private theorem box11985_14_gram16_right_eq : splitChild? row11985Orientation.signs box11985_14_gram16_run0 0 0 5 9 (-76320399752471) true = box11985_14_gram16_right := by decide +kernel

private def box11985_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_14_gram16_left.bind (run row11985Orientation.signs 7 0x31202197917474bab4a9a9b597b5))).map Grid.toRows)
private def box11985_14_gram17_run0 : Option (Grid 12) := box11985_14_gram17_run0Rows.map Grid.ofRows
private theorem box11985_14_gram17_run0_eq : (box11985_14_gram16_left.bind (run row11985Orientation.signs 7 0x31202197917474bab4a9a9b597b5)) = box11985_14_gram17_run0 := by decide +kernel

private theorem box11985_14_gram17_run : box11985_14_gram16_left.bind (run row11985Orientation.signs 7 0x31202197917474bab4a9a9b597b5) = box11985_14_gram17_run0 :=
  box11985_14_gram17_run0_eq

def box11985_14_gram17 : Tree 12 := .close 7 0x31202197917474bab4a9a9b597b5
private theorem box11985_14_gram17_checked : box11985_14_gram17.checkToFrom row11985Orientation.signs (fun _ => false) box11985_14_gram16_left = true :=
  Tree.checkToFrom_close_eq box11985_14_gram17_run (by decide +kernel)

private def box11985_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_14_gram16_right.bind (run row11985Orientation.signs 13 0x219772859265917474ba65b9b4a9a9b597b587b5b8958795b495))).map Grid.toRows)
private def box11985_14_gram18_run0 : Option (Grid 12) := box11985_14_gram18_run0Rows.map Grid.ofRows
private theorem box11985_14_gram18_run0_eq : (box11985_14_gram16_right.bind (run row11985Orientation.signs 13 0x219772859265917474ba65b9b4a9a9b597b587b5b8958795b495)) = box11985_14_gram18_run0 := by decide +kernel

private theorem box11985_14_gram18_run : box11985_14_gram16_right.bind (run row11985Orientation.signs 13 0x219772859265917474ba65b9b4a9a9b597b587b5b8958795b495) = box11985_14_gram18_run0 :=
  box11985_14_gram18_run0_eq

def box11985_14_gram18 : Tree 12 := .close 13 0x219772859265917474ba65b9b4a9a9b597b587b5b8958795b495
private theorem box11985_14_gram18_checked : box11985_14_gram18.checkToFrom row11985Orientation.signs (fun _ => false) box11985_14_gram16_right = true :=
  Tree.checkToFrom_close_eq box11985_14_gram18_run (by decide +kernel)

def box11985_14_gram16 : Tree 12 := .split 6 0x213032707085a7b587b582b5 5 9 (-76320399752471) box11985_14_gram17 box11985_14_gram18
private theorem box11985_14_gram16_checked : box11985_14_gram16.checkToFrom row11985Orientation.signs (fun _ => false) box11985_14_gram14_right = true :=
  Tree.checkToFrom_split_eq box11985_14_gram16_run box11985_14_gram16_left_eq box11985_14_gram16_right_eq box11985_14_gram17_checked box11985_14_gram18_checked

def box11985_14_gram14 : Tree 12 := .split 0 0x0 5 11 (-82548382691981) box11985_14_gram15 box11985_14_gram16
private theorem box11985_14_gram14_checked : box11985_14_gram14.checkToFrom row11985Orientation.signs (fun _ => false) box11985_14_gram10_right = true :=
  Tree.checkToFrom_split_eq box11985_14_gram14_run box11985_14_gram14_left_eq box11985_14_gram14_right_eq box11985_14_gram15_checked box11985_14_gram16_checked

def box11985_14_gram10 : Tree 12 := .split 2 0x873282b5 5 9 (-85828807251223) box11985_14_gram11 box11985_14_gram14
private theorem box11985_14_gram10_checked : box11985_14_gram10.checkToFrom row11985Orientation.signs (fun _ => false) box11985_14_gram8_right = true :=
  Tree.checkToFrom_split_eq box11985_14_gram10_run box11985_14_gram10_left_eq box11985_14_gram10_right_eq box11985_14_gram11_checked box11985_14_gram14_checked

def box11985_14_gram8 : Tree 12 := .split 0 0x0 5 11 (-93302386778635) box11985_14_gram9 box11985_14_gram10
private theorem box11985_14_gram8_checked : box11985_14_gram8.checkToFrom row11985Orientation.signs (fun _ => false) box11985_14_gram7_left = true :=
  Tree.checkToFrom_split_eq box11985_14_gram8_run box11985_14_gram8_left_eq box11985_14_gram8_right_eq box11985_14_gram9_checked box11985_14_gram10_checked

private theorem box11985_14_gram19_run : box11985_14_gram7_right.bind (run row11985Orientation.signs 0 0x0) = box11985_14_gram7_right :=
  run_from_zero row11985Orientation.signs 0 box11985_14_gram7_right

private def box11985_14_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_14_gram7_right 0 0 5 11 (-93302386778635) false).map Grid.toRows)
private def box11985_14_gram19_left : Option (Grid 12) := box11985_14_gram19_leftRows.map Grid.ofRows
private theorem box11985_14_gram19_left_eq : splitChild? row11985Orientation.signs box11985_14_gram7_right 0 0 5 11 (-93302386778635) false = box11985_14_gram19_left := by decide +kernel

private def box11985_14_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_14_gram7_right 0 0 5 11 (-93302386778635) true).map Grid.toRows)
private def box11985_14_gram19_right : Option (Grid 12) := box11985_14_gram19_rightRows.map Grid.ofRows
private theorem box11985_14_gram19_right_eq : splitChild? row11985Orientation.signs box11985_14_gram7_right 0 0 5 11 (-93302386778635) true = box11985_14_gram19_right := by decide +kernel

private def box11985_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_14_gram19_left.bind (run row11985Orientation.signs 8 0xa375873254ba53b853b7a7b582b5b495))).map Grid.toRows)
private def box11985_14_gram20_run0 : Option (Grid 12) := box11985_14_gram20_run0Rows.map Grid.ofRows
private theorem box11985_14_gram20_run0_eq : (box11985_14_gram19_left.bind (run row11985Orientation.signs 8 0xa375873254ba53b853b7a7b582b5b495)) = box11985_14_gram20_run0 := by decide +kernel

private theorem box11985_14_gram20_run : box11985_14_gram19_left.bind (run row11985Orientation.signs 8 0xa375873254ba53b853b7a7b582b5b495) = box11985_14_gram20_run0 :=
  box11985_14_gram20_run0_eq

private def box11985_14_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_14_gram20_run0 0 0 5 9 (-47795177256215) false).map Grid.toRows)
private def box11985_14_gram20_left : Option (Grid 12) := box11985_14_gram20_leftRows.map Grid.ofRows
private theorem box11985_14_gram20_left_eq : splitChild? row11985Orientation.signs box11985_14_gram20_run0 0 0 5 9 (-47795177256215) false = box11985_14_gram20_left := by decide +kernel

private def box11985_14_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_14_gram20_run0 0 0 5 9 (-47795177256215) true).map Grid.toRows)
private def box11985_14_gram20_right : Option (Grid 12) := box11985_14_gram20_rightRows.map Grid.ofRows
private theorem box11985_14_gram20_right_eq : splitChild? row11985Orientation.signs box11985_14_gram20_run0 0 0 5 9 (-47795177256215) true = box11985_14_gram20_right := by decide +kernel

private def box11985_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_14_gram20_left.bind (run row11985Orientation.signs 15 0x92b6b296213092b6b2964296329554ba92b6b29692b5b49574959385a975))).map Grid.toRows)
private def box11985_14_gram21_run0 : Option (Grid 12) := box11985_14_gram21_run0Rows.map Grid.ofRows
private theorem box11985_14_gram21_run0_eq : (box11985_14_gram20_left.bind (run row11985Orientation.signs 15 0x92b6b296213092b6b2964296329554ba92b6b29692b5b49574959385a975)) = box11985_14_gram21_run0 := by decide +kernel

private theorem box11985_14_gram21_run : box11985_14_gram20_left.bind (run row11985Orientation.signs 15 0x92b6b296213092b6b2964296329554ba92b6b29692b5b49574959385a975) = box11985_14_gram21_run0 :=
  box11985_14_gram21_run0_eq

private def box11985_14_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_14_gram21_run0 0 0 5 11 (-104056390865289) false).map Grid.toRows)
private def box11985_14_gram21_left : Option (Grid 12) := box11985_14_gram21_leftRows.map Grid.ofRows
private theorem box11985_14_gram21_left_eq : splitChild? row11985Orientation.signs box11985_14_gram21_run0 0 0 5 11 (-104056390865289) false = box11985_14_gram21_left := by decide +kernel

private def box11985_14_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_14_gram21_run0 0 0 5 11 (-104056390865289) true).map Grid.toRows)
private def box11985_14_gram21_right : Option (Grid 12) := box11985_14_gram21_rightRows.map Grid.ofRows
private theorem box11985_14_gram21_right_eq : splitChild? row11985Orientation.signs box11985_14_gram21_run0 0 0 5 11 (-104056390865289) true = box11985_14_gram21_right := by decide +kernel

private def box11985_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_14_gram21_left.bind (run row11985Orientation.signs 30 0x21a7a197a2b57285a97591a4a194719482738753a17291727241213074ba42b953b8329853b7a29792b6b296a9b5a7b597b587b5a2b592b582b5b495))).map Grid.toRows)
private def box11985_14_gram22_run0 : Option (Grid 12) := box11985_14_gram22_run0Rows.map Grid.ofRows
private theorem box11985_14_gram22_run0_eq : (box11985_14_gram21_left.bind (run row11985Orientation.signs 30 0x21a7a197a2b57285a97591a4a194719482738753a17291727241213074ba42b953b8329853b7a29792b6b296a9b5a7b597b587b5a2b592b582b5b495)) = box11985_14_gram22_run0 := by decide +kernel

private theorem box11985_14_gram22_run : box11985_14_gram21_left.bind (run row11985Orientation.signs 30 0x21a7a197a2b57285a97591a4a194719482738753a17291727241213074ba42b953b8329853b7a29792b6b296a9b5a7b597b587b5a2b592b582b5b495) = box11985_14_gram22_run0 :=
  box11985_14_gram22_run0_eq

def box11985_14_gram22 : Tree 12 := .close 30 0x21a7a197a2b57285a97591a4a194719482738753a17291727241213074ba42b953b8329853b7a29792b6b296a9b5a7b597b587b5a2b592b582b5b495
private theorem box11985_14_gram22_checked : box11985_14_gram22.checkToFrom row11985Orientation.signs (fun _ => false) box11985_14_gram21_left = true :=
  Tree.checkToFrom_close_eq box11985_14_gram22_run (by decide +kernel)

private def box11985_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_14_gram21_right.bind (run row11985Orientation.signs 11 0x7194917491a791a4a194917274baa9b5a7b597b5b495))).map Grid.toRows)
private def box11985_14_gram23_run0 : Option (Grid 12) := box11985_14_gram23_run0Rows.map Grid.ofRows
private theorem box11985_14_gram23_run0_eq : (box11985_14_gram21_right.bind (run row11985Orientation.signs 11 0x7194917491a791a4a194917274baa9b5a7b597b5b495)) = box11985_14_gram23_run0 := by decide +kernel

private theorem box11985_14_gram23_run : box11985_14_gram21_right.bind (run row11985Orientation.signs 11 0x7194917491a791a4a194917274baa9b5a7b597b5b495) = box11985_14_gram23_run0 :=
  box11985_14_gram23_run0_eq

def box11985_14_gram23 : Tree 12 := .close 11 0x7194917491a791a4a194917274baa9b5a7b597b5b495
private theorem box11985_14_gram23_checked : box11985_14_gram23.checkToFrom row11985Orientation.signs (fun _ => false) box11985_14_gram21_right = true :=
  Tree.checkToFrom_close_eq box11985_14_gram23_run (by decide +kernel)

def box11985_14_gram21 : Tree 12 := .split 15 0x92b6b296213092b6b2964296329554ba92b6b29692b5b49574959385a975 5 11 (-104056390865289) box11985_14_gram22 box11985_14_gram23
private theorem box11985_14_gram21_checked : box11985_14_gram21.checkToFrom row11985Orientation.signs (fun _ => false) box11985_14_gram20_left = true :=
  Tree.checkToFrom_split_eq box11985_14_gram21_run box11985_14_gram21_left_eq box11985_14_gram21_right_eq box11985_14_gram22_checked box11985_14_gram23_checked

private def box11985_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_14_gram20_right.bind (run row11985Orientation.signs 32 0x403143104095908590a4a0414031431050b843a6a194b0849172403163a892b643a686956395b285a085a8758273213065b9a9b597b58795b495849532959385a975))).map Grid.toRows)
private def box11985_14_gram24_run0 : Option (Grid 12) := box11985_14_gram24_run0Rows.map Grid.ofRows
private theorem box11985_14_gram24_run0_eq : (box11985_14_gram20_right.bind (run row11985Orientation.signs 32 0x403143104095908590a4a0414031431050b843a6a194b0849172403163a892b643a686956395b285a085a8758273213065b9a9b597b58795b495849532959385a975)) = box11985_14_gram24_run0 := by decide +kernel

private def box11985_14_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_14_gram24_run0.bind (run row11985Orientation.signs 1 0x4031))).map Grid.toRows)
private def box11985_14_gram24_run32 : Option (Grid 12) := box11985_14_gram24_run32Rows.map Grid.ofRows
private theorem box11985_14_gram24_run32_eq : (box11985_14_gram24_run0.bind (run row11985Orientation.signs 1 0x4031)) = box11985_14_gram24_run32 := by decide +kernel

private theorem box11985_14_gram24_run : box11985_14_gram20_right.bind (run row11985Orientation.signs 33 0x403143104095908590a4a0414031431050b843a6a194b0849172403163a892b643a686956395b285a085a8758273213065b9a9b597b58795b495849532959385a975) = box11985_14_gram24_run32 :=
  run_from_eq row11985Orientation.signs 32 1 0x403143104095908590a4a0414031431050b843a6a194b0849172403163a892b643a686956395b285a085a8758273213065b9a9b597b58795b495849532959385a975 box11985_14_gram24_run0_eq (box11985_14_gram24_run32_eq)

def box11985_14_gram24 : Tree 12 := .close 33 0x403143104095908590a4a0414031431050b843a6a194b0849172403163a892b643a686956395b285a085a8758273213065b9a9b597b58795b495849532959385a975
private theorem box11985_14_gram24_checked : box11985_14_gram24.checkToFrom row11985Orientation.signs (fun _ => false) box11985_14_gram20_right = true :=
  Tree.checkToFrom_close_eq box11985_14_gram24_run (by decide +kernel)

def box11985_14_gram20 : Tree 12 := .split 8 0xa375873254ba53b853b7a7b582b5b495 5 9 (-47795177256215) box11985_14_gram21 box11985_14_gram24
private theorem box11985_14_gram20_checked : box11985_14_gram20.checkToFrom row11985Orientation.signs (fun _ => false) box11985_14_gram19_left = true :=
  Tree.checkToFrom_split_eq box11985_14_gram20_run box11985_14_gram20_left_eq box11985_14_gram20_right_eq box11985_14_gram21_checked box11985_14_gram24_checked

private def box11985_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_14_gram19_right.bind (run row11985Orientation.signs 3 0x8732a7b582b5))).map Grid.toRows)
private def box11985_14_gram25_run0 : Option (Grid 12) := box11985_14_gram25_run0Rows.map Grid.ofRows
private theorem box11985_14_gram25_run0_eq : (box11985_14_gram19_right.bind (run row11985Orientation.signs 3 0x8732a7b582b5)) = box11985_14_gram25_run0 := by decide +kernel

private theorem box11985_14_gram25_run : box11985_14_gram19_right.bind (run row11985Orientation.signs 3 0x8732a7b582b5) = box11985_14_gram25_run0 :=
  box11985_14_gram25_run0_eq

private def box11985_14_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_14_gram25_run0 0 0 5 9 (-47795177256215) false).map Grid.toRows)
private def box11985_14_gram25_left : Option (Grid 12) := box11985_14_gram25_leftRows.map Grid.ofRows
private theorem box11985_14_gram25_left_eq : splitChild? row11985Orientation.signs box11985_14_gram25_run0 0 0 5 9 (-47795177256215) false = box11985_14_gram25_left := by decide +kernel

private def box11985_14_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_14_gram25_run0 0 0 5 9 (-47795177256215) true).map Grid.toRows)
private def box11985_14_gram25_right : Option (Grid 12) := box11985_14_gram25_rightRows.map Grid.ofRows
private theorem box11985_14_gram25_right_eq : splitChild? row11985Orientation.signs box11985_14_gram25_run0 0 0 5 9 (-47795177256215) true = box11985_14_gram25_right := by decide +kernel

private def box11985_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_14_gram25_left.bind (run row11985Orientation.signs 1 0xa975))).map Grid.toRows)
private def box11985_14_gram26_run0 : Option (Grid 12) := box11985_14_gram26_run0Rows.map Grid.ofRows
private theorem box11985_14_gram26_run0_eq : (box11985_14_gram25_left.bind (run row11985Orientation.signs 1 0xa975)) = box11985_14_gram26_run0 := by decide +kernel

private theorem box11985_14_gram26_run : box11985_14_gram25_left.bind (run row11985Orientation.signs 1 0xa975) = box11985_14_gram26_run0 :=
  box11985_14_gram26_run0_eq

private def box11985_14_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_14_gram26_run0 0 0 5 11 (-82548382691981) false).map Grid.toRows)
private def box11985_14_gram26_left : Option (Grid 12) := box11985_14_gram26_leftRows.map Grid.ofRows
private theorem box11985_14_gram26_left_eq : splitChild? row11985Orientation.signs box11985_14_gram26_run0 0 0 5 11 (-82548382691981) false = box11985_14_gram26_left := by decide +kernel

private def box11985_14_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_14_gram26_run0 0 0 5 11 (-82548382691981) true).map Grid.toRows)
private def box11985_14_gram26_right : Option (Grid 12) := box11985_14_gram26_rightRows.map Grid.ofRows
private theorem box11985_14_gram26_right_eq : splitChild? row11985Orientation.signs box11985_14_gram26_run0 0 0 5 11 (-82548382691981) true = box11985_14_gram26_right := by decide +kernel

private def box11985_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_14_gram26_left.bind (run row11985Orientation.signs 4 0x91a453b8a9b5a7b5))).map Grid.toRows)
private def box11985_14_gram27_run0 : Option (Grid 12) := box11985_14_gram27_run0Rows.map Grid.ofRows
private theorem box11985_14_gram27_run0_eq : (box11985_14_gram26_left.bind (run row11985Orientation.signs 4 0x91a453b8a9b5a7b5)) = box11985_14_gram27_run0 := by decide +kernel

private theorem box11985_14_gram27_run : box11985_14_gram26_left.bind (run row11985Orientation.signs 4 0x91a453b8a9b5a7b5) = box11985_14_gram27_run0 :=
  box11985_14_gram27_run0_eq

private def box11985_14_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_14_gram27_run0 0 0 5 9 (-57303584754967) false).map Grid.toRows)
private def box11985_14_gram27_left : Option (Grid 12) := box11985_14_gram27_leftRows.map Grid.ofRows
private theorem box11985_14_gram27_left_eq : splitChild? row11985Orientation.signs box11985_14_gram27_run0 0 0 5 9 (-57303584754967) false = box11985_14_gram27_left := by decide +kernel

private def box11985_14_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_14_gram27_run0 0 0 5 9 (-57303584754967) true).map Grid.toRows)
private def box11985_14_gram27_right : Option (Grid 12) := box11985_14_gram27_rightRows.map Grid.ofRows
private theorem box11985_14_gram27_right_eq : splitChild? row11985Orientation.signs box11985_14_gram27_run0 0 0 5 9 (-57303584754967) true = box11985_14_gram27_right := by decide +kernel

private def box11985_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_14_gram27_left.bind (run row11985Orientation.signs 15 0x2197728592659174213074ba65b9b4a9a9b597b587b5b895b49582953295))).map Grid.toRows)
private def box11985_14_gram28_run0 : Option (Grid 12) := box11985_14_gram28_run0Rows.map Grid.ofRows
private theorem box11985_14_gram28_run0_eq : (box11985_14_gram27_left.bind (run row11985Orientation.signs 15 0x2197728592659174213074ba65b9b4a9a9b597b587b5b895b49582953295)) = box11985_14_gram28_run0 := by decide +kernel

private theorem box11985_14_gram28_run : box11985_14_gram27_left.bind (run row11985Orientation.signs 15 0x2197728592659174213074ba65b9b4a9a9b597b587b5b895b49582953295) = box11985_14_gram28_run0 :=
  box11985_14_gram28_run0_eq

def box11985_14_gram28 : Tree 12 := .close 15 0x2197728592659174213074ba65b9b4a9a9b597b587b5b895b49582953295
private theorem box11985_14_gram28_checked : box11985_14_gram28.checkToFrom row11985Orientation.signs (fun _ => false) box11985_14_gram27_left = true :=
  Tree.checkToFrom_close_eq box11985_14_gram28_run (by decide +kernel)

private def box11985_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_14_gram27_right.bind (run row11985Orientation.signs 11 0x219792659174213074ba65b9b4a9a9b597b5b4953295))).map Grid.toRows)
private def box11985_14_gram29_run0 : Option (Grid 12) := box11985_14_gram29_run0Rows.map Grid.ofRows
private theorem box11985_14_gram29_run0_eq : (box11985_14_gram27_right.bind (run row11985Orientation.signs 11 0x219792659174213074ba65b9b4a9a9b597b5b4953295)) = box11985_14_gram29_run0 := by decide +kernel

private theorem box11985_14_gram29_run : box11985_14_gram27_right.bind (run row11985Orientation.signs 11 0x219792659174213074ba65b9b4a9a9b597b5b4953295) = box11985_14_gram29_run0 :=
  box11985_14_gram29_run0_eq

def box11985_14_gram29 : Tree 12 := .close 11 0x219792659174213074ba65b9b4a9a9b597b5b4953295
private theorem box11985_14_gram29_checked : box11985_14_gram29.checkToFrom row11985Orientation.signs (fun _ => false) box11985_14_gram27_right = true :=
  Tree.checkToFrom_close_eq box11985_14_gram29_run (by decide +kernel)

def box11985_14_gram27 : Tree 12 := .split 4 0x91a453b8a9b5a7b5 5 9 (-57303584754967) box11985_14_gram28 box11985_14_gram29
private theorem box11985_14_gram27_checked : box11985_14_gram27.checkToFrom row11985Orientation.signs (fun _ => false) box11985_14_gram26_left = true :=
  Tree.checkToFrom_split_eq box11985_14_gram27_run box11985_14_gram27_left_eq box11985_14_gram27_right_eq box11985_14_gram28_checked box11985_14_gram29_checked

private def box11985_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_14_gram26_right.bind (run row11985Orientation.signs 5 0x2130327091a4a9b5a7b5))).map Grid.toRows)
private def box11985_14_gram30_run0 : Option (Grid 12) := box11985_14_gram30_run0Rows.map Grid.ofRows
private theorem box11985_14_gram30_run0_eq : (box11985_14_gram26_right.bind (run row11985Orientation.signs 5 0x2130327091a4a9b5a7b5)) = box11985_14_gram30_run0 := by decide +kernel

private theorem box11985_14_gram30_run : box11985_14_gram26_right.bind (run row11985Orientation.signs 5 0x2130327091a4a9b5a7b5) = box11985_14_gram30_run0 :=
  box11985_14_gram30_run0_eq

private def box11985_14_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_14_gram30_run0 0 0 5 9 (-57303584754967) false).map Grid.toRows)
private def box11985_14_gram30_left : Option (Grid 12) := box11985_14_gram30_leftRows.map Grid.ofRows
private theorem box11985_14_gram30_left_eq : splitChild? row11985Orientation.signs box11985_14_gram30_run0 0 0 5 9 (-57303584754967) false = box11985_14_gram30_left := by decide +kernel

private def box11985_14_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_14_gram30_run0 0 0 5 9 (-57303584754967) true).map Grid.toRows)
private def box11985_14_gram30_right : Option (Grid 12) := box11985_14_gram30_rightRows.map Grid.ofRows
private theorem box11985_14_gram30_right_eq : splitChild? row11985Orientation.signs box11985_14_gram30_run0 0 0 5 9 (-57303584754967) true = box11985_14_gram30_right := by decide +kernel

private def box11985_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_14_gram30_left.bind (run row11985Orientation.signs 8 0x21979265917474ba65b9b4a9a9b597b5))).map Grid.toRows)
private def box11985_14_gram31_run0 : Option (Grid 12) := box11985_14_gram31_run0Rows.map Grid.ofRows
private theorem box11985_14_gram31_run0_eq : (box11985_14_gram30_left.bind (run row11985Orientation.signs 8 0x21979265917474ba65b9b4a9a9b597b5)) = box11985_14_gram31_run0 := by decide +kernel

private theorem box11985_14_gram31_run : box11985_14_gram30_left.bind (run row11985Orientation.signs 8 0x21979265917474ba65b9b4a9a9b597b5) = box11985_14_gram31_run0 :=
  box11985_14_gram31_run0_eq

def box11985_14_gram31 : Tree 12 := .close 8 0x21979265917474ba65b9b4a9a9b597b5
private theorem box11985_14_gram31_checked : box11985_14_gram31.checkToFrom row11985Orientation.signs (fun _ => false) box11985_14_gram30_left = true :=
  Tree.checkToFrom_close_eq box11985_14_gram31_run (by decide +kernel)

private def box11985_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_14_gram30_right.bind (run row11985Orientation.signs 8 0x21979265917474ba65b9b4a9a9b597b5))).map Grid.toRows)
private def box11985_14_gram32_run0 : Option (Grid 12) := box11985_14_gram32_run0Rows.map Grid.ofRows
private theorem box11985_14_gram32_run0_eq : (box11985_14_gram30_right.bind (run row11985Orientation.signs 8 0x21979265917474ba65b9b4a9a9b597b5)) = box11985_14_gram32_run0 := by decide +kernel

private theorem box11985_14_gram32_run : box11985_14_gram30_right.bind (run row11985Orientation.signs 8 0x21979265917474ba65b9b4a9a9b597b5) = box11985_14_gram32_run0 :=
  box11985_14_gram32_run0_eq

def box11985_14_gram32 : Tree 12 := .close 8 0x21979265917474ba65b9b4a9a9b597b5
private theorem box11985_14_gram32_checked : box11985_14_gram32.checkToFrom row11985Orientation.signs (fun _ => false) box11985_14_gram30_right = true :=
  Tree.checkToFrom_close_eq box11985_14_gram32_run (by decide +kernel)

def box11985_14_gram30 : Tree 12 := .split 5 0x2130327091a4a9b5a7b5 5 9 (-57303584754967) box11985_14_gram31 box11985_14_gram32
private theorem box11985_14_gram30_checked : box11985_14_gram30.checkToFrom row11985Orientation.signs (fun _ => false) box11985_14_gram26_right = true :=
  Tree.checkToFrom_split_eq box11985_14_gram30_run box11985_14_gram30_left_eq box11985_14_gram30_right_eq box11985_14_gram31_checked box11985_14_gram32_checked

def box11985_14_gram26 : Tree 12 := .split 1 0xa975 5 11 (-82548382691981) box11985_14_gram27 box11985_14_gram30
private theorem box11985_14_gram26_checked : box11985_14_gram26.checkToFrom row11985Orientation.signs (fun _ => false) box11985_14_gram25_left = true :=
  Tree.checkToFrom_split_eq box11985_14_gram26_run box11985_14_gram26_left_eq box11985_14_gram26_right_eq box11985_14_gram27_checked box11985_14_gram30_checked

private def box11985_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_14_gram25_right.bind (run row11985Orientation.signs 3 0x21303295a975))).map Grid.toRows)
private def box11985_14_gram33_run0 : Option (Grid 12) := box11985_14_gram33_run0Rows.map Grid.ofRows
private theorem box11985_14_gram33_run0_eq : (box11985_14_gram25_right.bind (run row11985Orientation.signs 3 0x21303295a975)) = box11985_14_gram33_run0 := by decide +kernel

private theorem box11985_14_gram33_run : box11985_14_gram25_right.bind (run row11985Orientation.signs 3 0x21303295a975) = box11985_14_gram33_run0 :=
  box11985_14_gram33_run0_eq

private def box11985_14_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_14_gram33_run0 0 0 5 11 (-82548382691981) false).map Grid.toRows)
private def box11985_14_gram33_left : Option (Grid 12) := box11985_14_gram33_leftRows.map Grid.ofRows
private theorem box11985_14_gram33_left_eq : splitChild? row11985Orientation.signs box11985_14_gram33_run0 0 0 5 11 (-82548382691981) false = box11985_14_gram33_left := by decide +kernel

private def box11985_14_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_14_gram33_run0 0 0 5 11 (-82548382691981) true).map Grid.toRows)
private def box11985_14_gram33_right : Option (Grid 12) := box11985_14_gram33_rightRows.map Grid.ofRows
private theorem box11985_14_gram33_right_eq : splitChild? row11985Orientation.signs box11985_14_gram33_run0 0 0 5 11 (-82548382691981) true = box11985_14_gram33_right := by decide +kernel

private def box11985_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_14_gram33_left.bind (run row11985Orientation.signs 19 0x91a7a197a194917491722130321074ba2197b4957295926591a454ba65b9b4a9a9b5a7b597b5))).map Grid.toRows)
private def box11985_14_gram34_run0 : Option (Grid 12) := box11985_14_gram34_run0Rows.map Grid.ofRows
private theorem box11985_14_gram34_run0_eq : (box11985_14_gram33_left.bind (run row11985Orientation.signs 19 0x91a7a197a194917491722130321074ba2197b4957295926591a454ba65b9b4a9a9b5a7b597b5)) = box11985_14_gram34_run0 := by decide +kernel

private theorem box11985_14_gram34_run : box11985_14_gram33_left.bind (run row11985Orientation.signs 19 0x91a7a197a194917491722130321074ba2197b4957295926591a454ba65b9b4a9a9b5a7b597b5) = box11985_14_gram34_run0 :=
  box11985_14_gram34_run0_eq

def box11985_14_gram34 : Tree 12 := .close 19 0x91a7a197a194917491722130321074ba2197b4957295926591a454ba65b9b4a9a9b5a7b597b5
private theorem box11985_14_gram34_checked : box11985_14_gram34.checkToFrom row11985Orientation.signs (fun _ => false) box11985_14_gram33_left = true :=
  Tree.checkToFrom_close_eq box11985_14_gram34_run (by decide +kernel)

private def box11985_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_14_gram33_right.bind (run row11985Orientation.signs 16 0x719491722130321074ba2197b4957295926591a454ba65b9b4a9a9b5a7b597b5))).map Grid.toRows)
private def box11985_14_gram35_run0 : Option (Grid 12) := box11985_14_gram35_run0Rows.map Grid.ofRows
private theorem box11985_14_gram35_run0_eq : (box11985_14_gram33_right.bind (run row11985Orientation.signs 16 0x719491722130321074ba2197b4957295926591a454ba65b9b4a9a9b5a7b597b5)) = box11985_14_gram35_run0 := by decide +kernel

private theorem box11985_14_gram35_run : box11985_14_gram33_right.bind (run row11985Orientation.signs 16 0x719491722130321074ba2197b4957295926591a454ba65b9b4a9a9b5a7b597b5) = box11985_14_gram35_run0 :=
  box11985_14_gram35_run0_eq

def box11985_14_gram35 : Tree 12 := .close 16 0x719491722130321074ba2197b4957295926591a454ba65b9b4a9a9b5a7b597b5
private theorem box11985_14_gram35_checked : box11985_14_gram35.checkToFrom row11985Orientation.signs (fun _ => false) box11985_14_gram33_right = true :=
  Tree.checkToFrom_close_eq box11985_14_gram35_run (by decide +kernel)

def box11985_14_gram33 : Tree 12 := .split 3 0x21303295a975 5 11 (-82548382691981) box11985_14_gram34 box11985_14_gram35
private theorem box11985_14_gram33_checked : box11985_14_gram33.checkToFrom row11985Orientation.signs (fun _ => false) box11985_14_gram25_right = true :=
  Tree.checkToFrom_split_eq box11985_14_gram33_run box11985_14_gram33_left_eq box11985_14_gram33_right_eq box11985_14_gram34_checked box11985_14_gram35_checked

def box11985_14_gram25 : Tree 12 := .split 3 0x8732a7b582b5 5 9 (-47795177256215) box11985_14_gram26 box11985_14_gram33
private theorem box11985_14_gram25_checked : box11985_14_gram25.checkToFrom row11985Orientation.signs (fun _ => false) box11985_14_gram19_right = true :=
  Tree.checkToFrom_split_eq box11985_14_gram25_run box11985_14_gram25_left_eq box11985_14_gram25_right_eq box11985_14_gram26_checked box11985_14_gram33_checked

def box11985_14_gram19 : Tree 12 := .split 0 0x0 5 11 (-93302386778635) box11985_14_gram20 box11985_14_gram25
private theorem box11985_14_gram19_checked : box11985_14_gram19.checkToFrom row11985Orientation.signs (fun _ => false) box11985_14_gram7_right = true :=
  Tree.checkToFrom_split_eq box11985_14_gram19_run box11985_14_gram19_left_eq box11985_14_gram19_right_eq box11985_14_gram20_checked box11985_14_gram25_checked

def box11985_14_gram7 : Tree 12 := .split 0 0x0 5 9 (-66811992253719) box11985_14_gram8 box11985_14_gram19
private theorem box11985_14_gram7_checked : box11985_14_gram7.checkToFrom row11985Orientation.signs (fun _ => false) box11985_14_gram6_left = true :=
  Tree.checkToFrom_split_eq box11985_14_gram7_run box11985_14_gram7_left_eq box11985_14_gram7_right_eq box11985_14_gram8_checked box11985_14_gram19_checked

private def box11985_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_14_gram6_right.bind (run row11985Orientation.signs 2 0xa5b7a7b5))).map Grid.toRows)
private def box11985_14_gram36_run0 : Option (Grid 12) := box11985_14_gram36_run0Rows.map Grid.ofRows
private theorem box11985_14_gram36_run0_eq : (box11985_14_gram6_right.bind (run row11985Orientation.signs 2 0xa5b7a7b5)) = box11985_14_gram36_run0 := by decide +kernel

private theorem box11985_14_gram36_run : box11985_14_gram6_right.bind (run row11985Orientation.signs 2 0xa5b7a7b5) = box11985_14_gram36_run0 :=
  box11985_14_gram36_run0_eq

def box11985_14_gram36 : Tree 12 := .close 2 0xa5b7a7b5
private theorem box11985_14_gram36_checked : box11985_14_gram36.checkToFrom row11985Orientation.signs (fun _ => false) box11985_14_gram6_right = true :=
  Tree.checkToFrom_close_eq box11985_14_gram36_run (by decide +kernel)

def box11985_14_gram6 : Tree 12 := .split 0 0x0 5 11 (-71794378605327) box11985_14_gram7 box11985_14_gram36
private theorem box11985_14_gram6_checked : box11985_14_gram6.checkToFrom row11985Orientation.signs (fun _ => false) box11985_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box11985_14_gram6_run box11985_14_gram6_left_eq box11985_14_gram6_right_eq box11985_14_gram7_checked box11985_14_gram36_checked

def box11985_14_gram2 : Tree 12 := .split 0 0x0 5 9 (-104845622248727) box11985_14_gram3 box11985_14_gram6
private theorem box11985_14_gram2_checked : box11985_14_gram2.checkToFrom row11985Orientation.signs (fun _ => false) box11985_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box11985_14_gram2_run box11985_14_gram2_left_eq box11985_14_gram2_right_eq box11985_14_gram3_checked box11985_14_gram6_checked

def box11985_14_gram0 : Tree 12 := .split 8 0x92b6b276a3b8a964b37293726372b072 5 11 (-114810394951943) box11985_14_gram1 box11985_14_gram2
private theorem box11985_14_gram0_checked : box11985_14_gram0.checkToFrom row11985Orientation.signs (fun _ => false) box11985_14_start = true :=
  Tree.checkToFrom_split_eq box11985_14_gram0_run box11985_14_gram0_left_eq box11985_14_gram0_right_eq box11985_14_gram1_checked box11985_14_gram2_checked

def box11985_14 : CoherenceTree 12 := .box box11985_14_gram0

theorem box11985_14_checked : box11985_14.withAngles row11985Pattern row11985Orientation.signs row11985Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11985Pattern) (s := row11985Orientation.signs) (cuts := row11985Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box11985_14_gram0)
    box11985_14_start_eq box11985_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
