module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11985Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11985Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11985 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11985_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11985Pattern row11985Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box11985_15_start : Option (Grid 12) := box11985_15_startRows.map Grid.ofRows
private theorem box11985_15_start_eq : (some (angleStart row11985Pattern row11985Cuts (209329421742506, 209698857649439))) = box11985_15_start := by decide +kernel

private def box11985_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_15_start.bind (run row11985Orientation.signs 9 0x92b6b276a3b842a6a964b37293726372b072))).map Grid.toRows)
private def box11985_15_gram0_run0 : Option (Grid 12) := box11985_15_gram0_run0Rows.map Grid.ofRows
private theorem box11985_15_gram0_run0_eq : (box11985_15_start.bind (run row11985Orientation.signs 9 0x92b6b276a3b842a6a964b37293726372b072)) = box11985_15_gram0_run0 := by decide +kernel

private theorem box11985_15_gram0_run : box11985_15_start.bind (run row11985Orientation.signs 9 0x92b6b276a3b842a6a964b37293726372b072) = box11985_15_gram0_run0 :=
  box11985_15_gram0_run0_eq

private def box11985_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_15_gram0_run0 0 0 5 11 (-114391044435157) false).map Grid.toRows)
private def box11985_15_gram0_left : Option (Grid 12) := box11985_15_gram0_leftRows.map Grid.ofRows
private theorem box11985_15_gram0_left_eq : splitChild? row11985Orientation.signs box11985_15_gram0_run0 0 0 5 11 (-114391044435157) false = box11985_15_gram0_left := by decide +kernel

private def box11985_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_15_gram0_run0 0 0 5 11 (-114391044435157) true).map Grid.toRows)
private def box11985_15_gram0_right : Option (Grid 12) := box11985_15_gram0_rightRows.map Grid.ofRows
private theorem box11985_15_gram0_right_eq : splitChild? row11985Orientation.signs box11985_15_gram0_run0 0 0 5 11 (-114391044435157) true = box11985_15_gram0_right := by decide +kernel

private def box11985_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_15_gram0_left.bind (run row11985Orientation.signs 32 0x715471835183815351b2b1327421213081ba51ba74a6b296a7b574953285b875a875b375b194a194b583875376b295b291725142b132213074ba42b9a7b853b8b19792b6b29682b572853285b875b37582738753b59254ba53b8329853b792b6b596b29692b582b5b49565b2))).map Grid.toRows)
private def box11985_15_gram1_run0 : Option (Grid 12) := box11985_15_gram1_run0Rows.map Grid.ofRows
private theorem box11985_15_gram1_run0_eq : (box11985_15_gram0_left.bind (run row11985Orientation.signs 32 0x715471835183815351b2b1327421213081ba51ba74a6b296a7b574953285b875a875b375b194a194b583875376b295b291725142b132213074ba42b9a7b853b8b19792b6b29682b572853285b875b37582738753b59254ba53b8329853b792b6b596b29692b582b5b49565b2)) = box11985_15_gram1_run0 := by decide +kernel

private def box11985_15_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_15_gram1_run0.bind (run row11985Orientation.signs 22 0x715471835183815351b2b1327421213081ba51ba74a6b296a7b574953285b875a875b375b194a194b5838753))).map Grid.toRows)
private def box11985_15_gram1_run32 : Option (Grid 12) := box11985_15_gram1_run32Rows.map Grid.ofRows
private theorem box11985_15_gram1_run32_eq : (box11985_15_gram1_run0.bind (run row11985Orientation.signs 22 0x715471835183815351b2b1327421213081ba51ba74a6b296a7b574953285b875a875b375b194a194b5838753)) = box11985_15_gram1_run32 := by decide +kernel

private theorem box11985_15_gram1_run : box11985_15_gram0_left.bind (run row11985Orientation.signs 54 0x715471835183815351b2b1327421213081ba51ba74a6b296a7b574953285b875a875b375b194a194b583875376b295b291725142b132213074ba42b9a7b853b8b19792b6b29682b572853285b875b37582738753b59254ba53b8329853b792b6b596b29692b582b5b49565b2) = box11985_15_gram1_run32 :=
  run_from_eq row11985Orientation.signs 32 22 0x715471835183815351b2b1327421213081ba51ba74a6b296a7b574953285b875a875b375b194a194b583875376b295b291725142b132213074ba42b9a7b853b8b19792b6b29682b572853285b875b37582738753b59254ba53b8329853b792b6b596b29692b582b5b49565b2 box11985_15_gram1_run0_eq (box11985_15_gram1_run32_eq)

def box11985_15_gram1 : Tree 12 := .close 54 0x715471835183815351b2b1327421213081ba51ba74a6b296a7b574953285b875a875b375b194a194b583875376b295b291725142b132213074ba42b9a7b853b8b19792b6b29682b572853285b875b37582738753b59254ba53b8329853b792b6b596b29692b582b5b49565b2
private theorem box11985_15_gram1_checked : box11985_15_gram1.checkToFrom row11985Orientation.signs (fun _ => false) box11985_15_gram0_left = true :=
  Tree.checkToFrom_close_eq box11985_15_gram1_run (by decide +kernel)

private theorem box11985_15_gram2_run : box11985_15_gram0_right.bind (run row11985Orientation.signs 0 0x0) = box11985_15_gram0_right :=
  run_from_zero row11985Orientation.signs 0 box11985_15_gram0_right

private def box11985_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_15_gram0_right 0 0 5 9 (-104906853276244) false).map Grid.toRows)
private def box11985_15_gram2_left : Option (Grid 12) := box11985_15_gram2_leftRows.map Grid.ofRows
private theorem box11985_15_gram2_left_eq : splitChild? row11985Orientation.signs box11985_15_gram0_right 0 0 5 9 (-104906853276244) false = box11985_15_gram2_left := by decide +kernel

private def box11985_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_15_gram0_right 0 0 5 9 (-104906853276244) true).map Grid.toRows)
private def box11985_15_gram2_right : Option (Grid 12) := box11985_15_gram2_rightRows.map Grid.ofRows
private theorem box11985_15_gram2_right_eq : splitChild? row11985Orientation.signs box11985_15_gram0_right 0 0 5 9 (-104906853276244) true = box11985_15_gram2_right := by decide +kernel

private def box11985_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_15_gram2_left.bind (run row11985Orientation.signs 7 0x74ba92b6b296a795b49574959275))).map Grid.toRows)
private def box11985_15_gram3_run0 : Option (Grid 12) := box11985_15_gram3_run0Rows.map Grid.ofRows
private theorem box11985_15_gram3_run0_eq : (box11985_15_gram2_left.bind (run row11985Orientation.signs 7 0x74ba92b6b296a795b49574959275)) = box11985_15_gram3_run0 := by decide +kernel

private theorem box11985_15_gram3_run : box11985_15_gram2_left.bind (run row11985Orientation.signs 7 0x74ba92b6b296a795b49574959275) = box11985_15_gram3_run0 :=
  box11985_15_gram3_run0_eq

private def box11985_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_15_gram3_run0 0 0 5 11 (-72133708194380) false).map Grid.toRows)
private def box11985_15_gram3_left : Option (Grid 12) := box11985_15_gram3_leftRows.map Grid.ofRows
private theorem box11985_15_gram3_left_eq : splitChild? row11985Orientation.signs box11985_15_gram3_run0 0 0 5 11 (-72133708194380) false = box11985_15_gram3_left := by decide +kernel

private def box11985_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_15_gram3_run0 0 0 5 11 (-72133708194380) true).map Grid.toRows)
private def box11985_15_gram3_right : Option (Grid 12) := box11985_15_gram3_rightRows.map Grid.ofRows
private theorem box11985_15_gram3_right_eq : splitChild? row11985Orientation.signs box11985_15_gram3_run0 0 0 5 11 (-72133708194380) true = box11985_15_gram3_right := by decide +kernel

private def box11985_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_15_gram3_left.bind (run row11985Orientation.signs 18 0x74212130321074ba42b992b6b296a7b572b52174b592213042b9329792b6b29692b5b495))).map Grid.toRows)
private def box11985_15_gram4_run0 : Option (Grid 12) := box11985_15_gram4_run0Rows.map Grid.ofRows
private theorem box11985_15_gram4_run0_eq : (box11985_15_gram3_left.bind (run row11985Orientation.signs 18 0x74212130321074ba42b992b6b296a7b572b52174b592213042b9329792b6b29692b5b495)) = box11985_15_gram4_run0 := by decide +kernel

private theorem box11985_15_gram4_run : box11985_15_gram3_left.bind (run row11985Orientation.signs 18 0x74212130321074ba42b992b6b296a7b572b52174b592213042b9329792b6b29692b5b495) = box11985_15_gram4_run0 :=
  box11985_15_gram4_run0_eq

def box11985_15_gram4 : Tree 12 := .close 18 0x74212130321074ba42b992b6b296a7b572b52174b592213042b9329792b6b29692b5b495
private theorem box11985_15_gram4_checked : box11985_15_gram4.checkToFrom row11985Orientation.signs (fun _ => false) box11985_15_gram3_left = true :=
  Tree.checkToFrom_close_eq box11985_15_gram4_run (by decide +kernel)

private def box11985_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_15_gram3_right.bind (run row11985Orientation.signs 2 0xa5b7a7b5))).map Grid.toRows)
private def box11985_15_gram5_run0 : Option (Grid 12) := box11985_15_gram5_run0Rows.map Grid.ofRows
private theorem box11985_15_gram5_run0_eq : (box11985_15_gram3_right.bind (run row11985Orientation.signs 2 0xa5b7a7b5)) = box11985_15_gram5_run0 := by decide +kernel

private theorem box11985_15_gram5_run : box11985_15_gram3_right.bind (run row11985Orientation.signs 2 0xa5b7a7b5) = box11985_15_gram5_run0 :=
  box11985_15_gram5_run0_eq

def box11985_15_gram5 : Tree 12 := .close 2 0xa5b7a7b5
private theorem box11985_15_gram5_checked : box11985_15_gram5.checkToFrom row11985Orientation.signs (fun _ => false) box11985_15_gram3_right = true :=
  Tree.checkToFrom_close_eq box11985_15_gram5_run (by decide +kernel)

def box11985_15_gram3 : Tree 12 := .split 7 0x74ba92b6b296a795b49574959275 5 11 (-72133708194380) box11985_15_gram4 box11985_15_gram5
private theorem box11985_15_gram3_checked : box11985_15_gram3.checkToFrom row11985Orientation.signs (fun _ => false) box11985_15_gram2_left = true :=
  Tree.checkToFrom_split_eq box11985_15_gram3_run box11985_15_gram3_left_eq box11985_15_gram3_right_eq box11985_15_gram4_checked box11985_15_gram5_checked

private theorem box11985_15_gram6_run : box11985_15_gram2_right.bind (run row11985Orientation.signs 0 0x0) = box11985_15_gram2_right :=
  run_from_zero row11985Orientation.signs 0 box11985_15_gram2_right

private def box11985_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_15_gram2_right 0 0 5 11 (-72133708194380) false).map Grid.toRows)
private def box11985_15_gram6_left : Option (Grid 12) := box11985_15_gram6_leftRows.map Grid.ofRows
private theorem box11985_15_gram6_left_eq : splitChild? row11985Orientation.signs box11985_15_gram2_right 0 0 5 11 (-72133708194380) false = box11985_15_gram6_left := by decide +kernel

private def box11985_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_15_gram2_right 0 0 5 11 (-72133708194380) true).map Grid.toRows)
private def box11985_15_gram6_right : Option (Grid 12) := box11985_15_gram6_rightRows.map Grid.ofRows
private theorem box11985_15_gram6_right_eq : splitChild? row11985Orientation.signs box11985_15_gram2_right 0 0 5 11 (-72133708194380) true = box11985_15_gram6_right := by decide +kernel

private theorem box11985_15_gram7_run : box11985_15_gram6_left.bind (run row11985Orientation.signs 0 0x0) = box11985_15_gram6_left :=
  run_from_zero row11985Orientation.signs 0 box11985_15_gram6_left

private def box11985_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_15_gram6_left 0 0 5 9 (-67391612614923) false).map Grid.toRows)
private def box11985_15_gram7_left : Option (Grid 12) := box11985_15_gram7_leftRows.map Grid.ofRows
private theorem box11985_15_gram7_left_eq : splitChild? row11985Orientation.signs box11985_15_gram6_left 0 0 5 9 (-67391612614923) false = box11985_15_gram7_left := by decide +kernel

private def box11985_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_15_gram6_left 0 0 5 9 (-67391612614923) true).map Grid.toRows)
private def box11985_15_gram7_right : Option (Grid 12) := box11985_15_gram7_rightRows.map Grid.ofRows
private theorem box11985_15_gram7_right_eq : splitChild? row11985Orientation.signs box11985_15_gram6_left 0 0 5 9 (-67391612614923) true = box11985_15_gram7_right := by decide +kernel

private theorem box11985_15_gram8_run : box11985_15_gram7_left.bind (run row11985Orientation.signs 0 0x0) = box11985_15_gram7_left :=
  run_from_zero row11985Orientation.signs 0 box11985_15_gram7_left

private def box11985_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_15_gram7_left 0 0 5 11 (-93262376314769) false).map Grid.toRows)
private def box11985_15_gram8_left : Option (Grid 12) := box11985_15_gram8_leftRows.map Grid.ofRows
private theorem box11985_15_gram8_left_eq : splitChild? row11985Orientation.signs box11985_15_gram7_left 0 0 5 11 (-93262376314769) false = box11985_15_gram8_left := by decide +kernel

private def box11985_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_15_gram7_left 0 0 5 11 (-93262376314769) true).map Grid.toRows)
private def box11985_15_gram8_right : Option (Grid 12) := box11985_15_gram8_rightRows.map Grid.ofRows
private theorem box11985_15_gram8_right_eq : splitChild? row11985Orientation.signs box11985_15_gram7_left 0 0 5 11 (-93262376314769) true = box11985_15_gram8_right := by decide +kernel

private def box11985_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_15_gram8_left.bind (run row11985Orientation.signs 26 0x703170217194217497b2917270327421213042b972a53285b296a2b5a2b892b6b296829574ba53b892b6b296a7b592b582b5b495))).map Grid.toRows)
private def box11985_15_gram9_run0 : Option (Grid 12) := box11985_15_gram9_run0Rows.map Grid.ofRows
private theorem box11985_15_gram9_run0_eq : (box11985_15_gram8_left.bind (run row11985Orientation.signs 26 0x703170217194217497b2917270327421213042b972a53285b296a2b5a2b892b6b296829574ba53b892b6b296a7b592b582b5b495)) = box11985_15_gram9_run0 := by decide +kernel

private theorem box11985_15_gram9_run : box11985_15_gram8_left.bind (run row11985Orientation.signs 26 0x703170217194217497b2917270327421213042b972a53285b296a2b5a2b892b6b296829574ba53b892b6b296a7b592b582b5b495) = box11985_15_gram9_run0 :=
  box11985_15_gram9_run0_eq

def box11985_15_gram9 : Tree 12 := .close 26 0x703170217194217497b2917270327421213042b972a53285b296a2b5a2b892b6b296829574ba53b892b6b296a7b592b582b5b495
private theorem box11985_15_gram9_checked : box11985_15_gram9.checkToFrom row11985Orientation.signs (fun _ => false) box11985_15_gram8_left = true :=
  Tree.checkToFrom_close_eq box11985_15_gram9_run (by decide +kernel)

private def box11985_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_15_gram8_right.bind (run row11985Orientation.signs 6 0x873292b6b296a7b592b582b5))).map Grid.toRows)
private def box11985_15_gram10_run0 : Option (Grid 12) := box11985_15_gram10_run0Rows.map Grid.ofRows
private theorem box11985_15_gram10_run0_eq : (box11985_15_gram8_right.bind (run row11985Orientation.signs 6 0x873292b6b296a7b592b582b5)) = box11985_15_gram10_run0 := by decide +kernel

private theorem box11985_15_gram10_run : box11985_15_gram8_right.bind (run row11985Orientation.signs 6 0x873292b6b296a7b592b582b5) = box11985_15_gram10_run0 :=
  box11985_15_gram10_run0_eq

private def box11985_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_15_gram10_run0 0 0 5 9 (-86149232945584) false).map Grid.toRows)
private def box11985_15_gram10_left : Option (Grid 12) := box11985_15_gram10_leftRows.map Grid.ofRows
private theorem box11985_15_gram10_left_eq : splitChild? row11985Orientation.signs box11985_15_gram10_run0 0 0 5 9 (-86149232945584) false = box11985_15_gram10_left := by decide +kernel

private def box11985_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_15_gram10_run0 0 0 5 9 (-86149232945584) true).map Grid.toRows)
private def box11985_15_gram10_right : Option (Grid 12) := box11985_15_gram10_rightRows.map Grid.ofRows
private theorem box11985_15_gram10_right_eq : splitChild? row11985Orientation.signs box11985_15_gram10_run0 0 0 5 9 (-86149232945584) true = box11985_15_gram10_right := by decide +kernel

private def box11985_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_15_gram10_left.bind (run row11985Orientation.signs 32 0x97b2327072a5829592b6b296a2b550427032327042b992b6b2967032327092b6b29672a592b6b296a2b5a285708592b6b296829554ba92b6b29692b58795b495))).map Grid.toRows)
private def box11985_15_gram11_run0 : Option (Grid 12) := box11985_15_gram11_run0Rows.map Grid.ofRows
private theorem box11985_15_gram11_run0_eq : (box11985_15_gram10_left.bind (run row11985Orientation.signs 32 0x97b2327072a5829592b6b296a2b550427032327042b992b6b2967032327092b6b29672a592b6b296a2b5a285708592b6b296829554ba92b6b29692b58795b495)) = box11985_15_gram11_run0 := by decide +kernel

private theorem box11985_15_gram11_run : box11985_15_gram10_left.bind (run row11985Orientation.signs 32 0x97b2327072a5829592b6b296a2b550427032327042b992b6b2967032327092b6b29672a592b6b296a2b5a285708592b6b296829554ba92b6b29692b58795b495) = box11985_15_gram11_run0 :=
  box11985_15_gram11_run0_eq

private def box11985_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_15_gram11_run0 0 0 5 11 (-82698042254575) false).map Grid.toRows)
private def box11985_15_gram11_left : Option (Grid 12) := box11985_15_gram11_leftRows.map Grid.ofRows
private theorem box11985_15_gram11_left_eq : splitChild? row11985Orientation.signs box11985_15_gram11_run0 0 0 5 11 (-82698042254575) false = box11985_15_gram11_left := by decide +kernel

private def box11985_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_15_gram11_run0 0 0 5 11 (-82698042254575) true).map Grid.toRows)
private def box11985_15_gram11_right : Option (Grid 12) := box11985_15_gram11_rightRows.map Grid.ofRows
private theorem box11985_15_gram11_right_eq : splitChild? row11985Orientation.signs box11985_15_gram11_run0 0 0 5 11 (-82698042254575) true = box11985_15_gram11_right := by decide +kernel

private def box11985_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_15_gram11_left.bind (run row11985Orientation.signs 8 0x3120217474ba42b992b6b296a7b592b5))).map Grid.toRows)
private def box11985_15_gram12_run0 : Option (Grid 12) := box11985_15_gram12_run0Rows.map Grid.ofRows
private theorem box11985_15_gram12_run0_eq : (box11985_15_gram11_left.bind (run row11985Orientation.signs 8 0x3120217474ba42b992b6b296a7b592b5)) = box11985_15_gram12_run0 := by decide +kernel

private theorem box11985_15_gram12_run : box11985_15_gram11_left.bind (run row11985Orientation.signs 8 0x3120217474ba42b992b6b296a7b592b5) = box11985_15_gram12_run0 :=
  box11985_15_gram12_run0_eq

def box11985_15_gram12 : Tree 12 := .close 8 0x3120217474ba42b992b6b296a7b592b5
private theorem box11985_15_gram12_checked : box11985_15_gram12.checkToFrom row11985Orientation.signs (fun _ => false) box11985_15_gram11_left = true :=
  Tree.checkToFrom_close_eq box11985_15_gram12_run (by decide +kernel)

private def box11985_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_15_gram11_right.bind (run row11985Orientation.signs 20 0x31202174718381722130429797b5719497b291723270213072a57085708374baa7b587b5a2b5b895))).map Grid.toRows)
private def box11985_15_gram13_run0 : Option (Grid 12) := box11985_15_gram13_run0Rows.map Grid.ofRows
private theorem box11985_15_gram13_run0_eq : (box11985_15_gram11_right.bind (run row11985Orientation.signs 20 0x31202174718381722130429797b5719497b291723270213072a57085708374baa7b587b5a2b5b895)) = box11985_15_gram13_run0 := by decide +kernel

private theorem box11985_15_gram13_run : box11985_15_gram11_right.bind (run row11985Orientation.signs 20 0x31202174718381722130429797b5719497b291723270213072a57085708374baa7b587b5a2b5b895) = box11985_15_gram13_run0 :=
  box11985_15_gram13_run0_eq

def box11985_15_gram13 : Tree 12 := .close 20 0x31202174718381722130429797b5719497b291723270213072a57085708374baa7b587b5a2b5b895
private theorem box11985_15_gram13_checked : box11985_15_gram13.checkToFrom row11985Orientation.signs (fun _ => false) box11985_15_gram11_right = true :=
  Tree.checkToFrom_close_eq box11985_15_gram13_run (by decide +kernel)

def box11985_15_gram11 : Tree 12 := .split 32 0x97b2327072a5829592b6b296a2b550427032327042b992b6b2967032327092b6b29672a592b6b296a2b5a285708592b6b296829554ba92b6b29692b58795b495 5 11 (-82698042254575) box11985_15_gram12 box11985_15_gram13
private theorem box11985_15_gram11_checked : box11985_15_gram11.checkToFrom row11985Orientation.signs (fun _ => false) box11985_15_gram10_left = true :=
  Tree.checkToFrom_split_eq box11985_15_gram11_run box11985_15_gram11_left_eq box11985_15_gram11_right_eq box11985_15_gram12_checked box11985_15_gram13_checked

private def box11985_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_15_gram10_right.bind (run row11985Orientation.signs 1 0x8295))).map Grid.toRows)
private def box11985_15_gram14_run0 : Option (Grid 12) := box11985_15_gram14_run0Rows.map Grid.ofRows
private theorem box11985_15_gram14_run0_eq : (box11985_15_gram10_right.bind (run row11985Orientation.signs 1 0x8295)) = box11985_15_gram14_run0 := by decide +kernel

private theorem box11985_15_gram14_run : box11985_15_gram10_right.bind (run row11985Orientation.signs 1 0x8295) = box11985_15_gram14_run0 :=
  box11985_15_gram14_run0_eq

private def box11985_15_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_15_gram14_run0 0 0 5 11 (-82698042254575) false).map Grid.toRows)
private def box11985_15_gram14_left : Option (Grid 12) := box11985_15_gram14_leftRows.map Grid.ofRows
private theorem box11985_15_gram14_left_eq : splitChild? row11985Orientation.signs box11985_15_gram14_run0 0 0 5 11 (-82698042254575) false = box11985_15_gram14_left := by decide +kernel

private def box11985_15_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_15_gram14_run0 0 0 5 11 (-82698042254575) true).map Grid.toRows)
private def box11985_15_gram14_right : Option (Grid 12) := box11985_15_gram14_rightRows.map Grid.ofRows
private theorem box11985_15_gram14_right_eq : splitChild? row11985Orientation.signs box11985_15_gram14_run0 0 0 5 11 (-82698042254575) true = box11985_15_gram14_right := by decide +kernel

private def box11985_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_15_gram14_left.bind (run row11985Orientation.signs 30 0x213092b6b29672a53295b19491722130a2b572a592b6b296a9b5a2b5a2853285a975a87574ba54ba53b853b792b6b296a7b597b587b592b5b895b495))).map Grid.toRows)
private def box11985_15_gram15_run0 : Option (Grid 12) := box11985_15_gram15_run0Rows.map Grid.ofRows
private theorem box11985_15_gram15_run0_eq : (box11985_15_gram14_left.bind (run row11985Orientation.signs 30 0x213092b6b29672a53295b19491722130a2b572a592b6b296a9b5a2b5a2853285a975a87574ba54ba53b853b792b6b296a7b597b587b592b5b895b495)) = box11985_15_gram15_run0 := by decide +kernel

private theorem box11985_15_gram15_run : box11985_15_gram14_left.bind (run row11985Orientation.signs 30 0x213092b6b29672a53295b19491722130a2b572a592b6b296a9b5a2b5a2853285a975a87574ba54ba53b853b792b6b296a7b597b587b592b5b895b495) = box11985_15_gram15_run0 :=
  box11985_15_gram15_run0_eq

private def box11985_15_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_15_gram15_run0 0 0 5 9 (-76770422780254) false).map Grid.toRows)
private def box11985_15_gram15_left : Option (Grid 12) := box11985_15_gram15_leftRows.map Grid.ofRows
private theorem box11985_15_gram15_left_eq : splitChild? row11985Orientation.signs box11985_15_gram15_run0 0 0 5 9 (-76770422780254) false = box11985_15_gram15_left := by decide +kernel

private def box11985_15_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_15_gram15_run0 0 0 5 9 (-76770422780254) true).map Grid.toRows)
private def box11985_15_gram15_right : Option (Grid 12) := box11985_15_gram15_rightRows.map Grid.ofRows
private theorem box11985_15_gram15_right_eq : splitChild? row11985Orientation.signs box11985_15_gram15_run0 0 0 5 9 (-76770422780254) true = box11985_15_gram15_right := by decide +kernel

private def box11985_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_15_gram15_left.bind (run row11985Orientation.signs 20 0x9174718391727421213081ba4297a19792b6b296a9b597b587b592b5b89574953295a194b1729172))).map Grid.toRows)
private def box11985_15_gram16_run0 : Option (Grid 12) := box11985_15_gram16_run0Rows.map Grid.ofRows
private theorem box11985_15_gram16_run0_eq : (box11985_15_gram15_left.bind (run row11985Orientation.signs 20 0x9174718391727421213081ba4297a19792b6b296a9b597b587b592b5b89574953295a194b1729172)) = box11985_15_gram16_run0 := by decide +kernel

private theorem box11985_15_gram16_run : box11985_15_gram15_left.bind (run row11985Orientation.signs 20 0x9174718391727421213081ba4297a19792b6b296a9b597b587b592b5b89574953295a194b1729172) = box11985_15_gram16_run0 :=
  box11985_15_gram16_run0_eq

def box11985_15_gram16 : Tree 12 := .close 20 0x9174718391727421213081ba4297a19792b6b296a9b597b587b592b5b89574953295a194b1729172
private theorem box11985_15_gram16_checked : box11985_15_gram16.checkToFrom row11985Orientation.signs (fun _ => false) box11985_15_gram15_left = true :=
  Tree.checkToFrom_close_eq box11985_15_gram16_run (by decide +kernel)

private def box11985_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_15_gram15_right.bind (run row11985Orientation.signs 10 0x974174ba91a7a197a9b597b5b495a19471949172))).map Grid.toRows)
private def box11985_15_gram17_run0 : Option (Grid 12) := box11985_15_gram17_run0Rows.map Grid.ofRows
private theorem box11985_15_gram17_run0_eq : (box11985_15_gram15_right.bind (run row11985Orientation.signs 10 0x974174ba91a7a197a9b597b5b495a19471949172)) = box11985_15_gram17_run0 := by decide +kernel

private theorem box11985_15_gram17_run : box11985_15_gram15_right.bind (run row11985Orientation.signs 10 0x974174ba91a7a197a9b597b5b495a19471949172) = box11985_15_gram17_run0 :=
  box11985_15_gram17_run0_eq

def box11985_15_gram17 : Tree 12 := .close 10 0x974174ba91a7a197a9b597b5b495a19471949172
private theorem box11985_15_gram17_checked : box11985_15_gram17.checkToFrom row11985Orientation.signs (fun _ => false) box11985_15_gram15_right = true :=
  Tree.checkToFrom_close_eq box11985_15_gram17_run (by decide +kernel)

def box11985_15_gram15 : Tree 12 := .split 30 0x213092b6b29672a53295b19491722130a2b572a592b6b296a9b5a2b5a2853285a975a87574ba54ba53b853b792b6b296a7b597b587b592b5b895b495 5 9 (-76770422780254) box11985_15_gram16 box11985_15_gram17
private theorem box11985_15_gram15_checked : box11985_15_gram15.checkToFrom row11985Orientation.signs (fun _ => false) box11985_15_gram14_left = true :=
  Tree.checkToFrom_split_eq box11985_15_gram15_run box11985_15_gram15_left_eq box11985_15_gram15_right_eq box11985_15_gram16_checked box11985_15_gram17_checked

private def box11985_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_15_gram14_right.bind (run row11985Orientation.signs 4 0x92b6b296a7b5a2b5))).map Grid.toRows)
private def box11985_15_gram18_run0 : Option (Grid 12) := box11985_15_gram18_run0Rows.map Grid.ofRows
private theorem box11985_15_gram18_run0_eq : (box11985_15_gram14_right.bind (run row11985Orientation.signs 4 0x92b6b296a7b5a2b5)) = box11985_15_gram18_run0 := by decide +kernel

private theorem box11985_15_gram18_run : box11985_15_gram14_right.bind (run row11985Orientation.signs 4 0x92b6b296a7b5a2b5) = box11985_15_gram18_run0 :=
  box11985_15_gram18_run0_eq

private def box11985_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_15_gram18_run0 0 0 5 9 (-76770422780254) false).map Grid.toRows)
private def box11985_15_gram18_left : Option (Grid 12) := box11985_15_gram18_leftRows.map Grid.ofRows
private theorem box11985_15_gram18_left_eq : splitChild? row11985Orientation.signs box11985_15_gram18_run0 0 0 5 9 (-76770422780254) false = box11985_15_gram18_left := by decide +kernel

private def box11985_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_15_gram18_run0 0 0 5 9 (-76770422780254) true).map Grid.toRows)
private def box11985_15_gram18_right : Option (Grid 12) := box11985_15_gram18_rightRows.map Grid.ofRows
private theorem box11985_15_gram18_right_eq : splitChild? row11985Orientation.signs box11985_15_gram18_run0 0 0 5 9 (-76770422780254) true = box11985_15_gram18_right := by decide +kernel

private def box11985_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_15_gram18_left.bind (run row11985Orientation.signs 30 0x7194917471838172974191a7a197a19471949172213072a582953295a285a8759375926574ba65b9b4a953b85387a9b597b587b592b5b89587958295))).map Grid.toRows)
private def box11985_15_gram19_run0 : Option (Grid 12) := box11985_15_gram19_run0Rows.map Grid.ofRows
private theorem box11985_15_gram19_run0_eq : (box11985_15_gram18_left.bind (run row11985Orientation.signs 30 0x7194917471838172974191a7a197a19471949172213072a582953295a285a8759375926574ba65b9b4a953b85387a9b597b587b592b5b89587958295)) = box11985_15_gram19_run0 := by decide +kernel

private theorem box11985_15_gram19_run : box11985_15_gram18_left.bind (run row11985Orientation.signs 30 0x7194917471838172974191a7a197a19471949172213072a582953295a285a8759375926574ba65b9b4a953b85387a9b597b587b592b5b89587958295) = box11985_15_gram19_run0 :=
  box11985_15_gram19_run0_eq

def box11985_15_gram19 : Tree 12 := .close 30 0x7194917471838172974191a7a197a19471949172213072a582953295a285a8759375926574ba65b9b4a953b85387a9b597b587b592b5b89587958295
private theorem box11985_15_gram19_checked : box11985_15_gram19.checkToFrom row11985Orientation.signs (fun _ => false) box11985_15_gram18_left = true :=
  Tree.checkToFrom_close_eq box11985_15_gram19_run (by decide +kernel)

private def box11985_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_15_gram18_right.bind (run row11985Orientation.signs 7 0x31202197917474bab4a9a9b597b5))).map Grid.toRows)
private def box11985_15_gram20_run0 : Option (Grid 12) := box11985_15_gram20_run0Rows.map Grid.ofRows
private theorem box11985_15_gram20_run0_eq : (box11985_15_gram18_right.bind (run row11985Orientation.signs 7 0x31202197917474bab4a9a9b597b5)) = box11985_15_gram20_run0 := by decide +kernel

private theorem box11985_15_gram20_run : box11985_15_gram18_right.bind (run row11985Orientation.signs 7 0x31202197917474bab4a9a9b597b5) = box11985_15_gram20_run0 :=
  box11985_15_gram20_run0_eq

def box11985_15_gram20 : Tree 12 := .close 7 0x31202197917474bab4a9a9b597b5
private theorem box11985_15_gram20_checked : box11985_15_gram20.checkToFrom row11985Orientation.signs (fun _ => false) box11985_15_gram18_right = true :=
  Tree.checkToFrom_close_eq box11985_15_gram20_run (by decide +kernel)

def box11985_15_gram18 : Tree 12 := .split 4 0x92b6b296a7b5a2b5 5 9 (-76770422780254) box11985_15_gram19 box11985_15_gram20
private theorem box11985_15_gram18_checked : box11985_15_gram18.checkToFrom row11985Orientation.signs (fun _ => false) box11985_15_gram14_right = true :=
  Tree.checkToFrom_split_eq box11985_15_gram18_run box11985_15_gram18_left_eq box11985_15_gram18_right_eq box11985_15_gram19_checked box11985_15_gram20_checked

def box11985_15_gram14 : Tree 12 := .split 1 0x8295 5 11 (-82698042254575) box11985_15_gram15 box11985_15_gram18
private theorem box11985_15_gram14_checked : box11985_15_gram14.checkToFrom row11985Orientation.signs (fun _ => false) box11985_15_gram10_right = true :=
  Tree.checkToFrom_split_eq box11985_15_gram14_run box11985_15_gram14_left_eq box11985_15_gram14_right_eq box11985_15_gram15_checked box11985_15_gram18_checked

def box11985_15_gram10 : Tree 12 := .split 6 0x873292b6b296a7b592b582b5 5 9 (-86149232945584) box11985_15_gram11 box11985_15_gram14
private theorem box11985_15_gram10_checked : box11985_15_gram10.checkToFrom row11985Orientation.signs (fun _ => false) box11985_15_gram8_right = true :=
  Tree.checkToFrom_split_eq box11985_15_gram10_run box11985_15_gram10_left_eq box11985_15_gram10_right_eq box11985_15_gram11_checked box11985_15_gram14_checked

def box11985_15_gram8 : Tree 12 := .split 0 0x0 5 11 (-93262376314769) box11985_15_gram9 box11985_15_gram10
private theorem box11985_15_gram8_checked : box11985_15_gram8.checkToFrom row11985Orientation.signs (fun _ => false) box11985_15_gram7_left = true :=
  Tree.checkToFrom_split_eq box11985_15_gram8_run box11985_15_gram8_left_eq box11985_15_gram8_right_eq box11985_15_gram9_checked box11985_15_gram10_checked

private theorem box11985_15_gram21_run : box11985_15_gram7_right.bind (run row11985Orientation.signs 0 0x0) = box11985_15_gram7_right :=
  run_from_zero row11985Orientation.signs 0 box11985_15_gram7_right

private def box11985_15_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_15_gram7_right 0 0 5 11 (-93262376314769) false).map Grid.toRows)
private def box11985_15_gram21_left : Option (Grid 12) := box11985_15_gram21_leftRows.map Grid.ofRows
private theorem box11985_15_gram21_left_eq : splitChild? row11985Orientation.signs box11985_15_gram7_right 0 0 5 11 (-93262376314769) false = box11985_15_gram21_left := by decide +kernel

private def box11985_15_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_15_gram7_right 0 0 5 11 (-93262376314769) true).map Grid.toRows)
private def box11985_15_gram21_right : Option (Grid 12) := box11985_15_gram21_rightRows.map Grid.ofRows
private theorem box11985_15_gram21_right_eq : splitChild? row11985Orientation.signs box11985_15_gram7_right 0 0 5 11 (-93262376314769) true = box11985_15_gram21_right := by decide +kernel

private def box11985_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_15_gram21_left.bind (run row11985Orientation.signs 9 0xa3758732328054ba53b853b7a7b582b5b495))).map Grid.toRows)
private def box11985_15_gram22_run0 : Option (Grid 12) := box11985_15_gram22_run0Rows.map Grid.ofRows
private theorem box11985_15_gram22_run0_eq : (box11985_15_gram21_left.bind (run row11985Orientation.signs 9 0xa3758732328054ba53b853b7a7b582b5b495)) = box11985_15_gram22_run0 := by decide +kernel

private theorem box11985_15_gram22_run : box11985_15_gram21_left.bind (run row11985Orientation.signs 9 0xa3758732328054ba53b853b7a7b582b5b495) = box11985_15_gram22_run0 :=
  box11985_15_gram22_run0_eq

private def box11985_15_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_15_gram22_run0 0 0 5 9 (-48633992284263) false).map Grid.toRows)
private def box11985_15_gram22_left : Option (Grid 12) := box11985_15_gram22_leftRows.map Grid.ofRows
private theorem box11985_15_gram22_left_eq : splitChild? row11985Orientation.signs box11985_15_gram22_run0 0 0 5 9 (-48633992284263) false = box11985_15_gram22_left := by decide +kernel

private def box11985_15_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_15_gram22_run0 0 0 5 9 (-48633992284263) true).map Grid.toRows)
private def box11985_15_gram22_right : Option (Grid 12) := box11985_15_gram22_rightRows.map Grid.ofRows
private theorem box11985_15_gram22_right_eq : splitChild? row11985Orientation.signs box11985_15_gram22_run0 0 0 5 9 (-48633992284263) true = box11985_15_gram22_right := by decide +kernel

private def box11985_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_15_gram22_left.bind (run row11985Orientation.signs 32 0x50b8b062403143206054403143204031432042b950b892b6b296b0545042403143204031432042b992b6b296439593724031431064b963a892b6b296b49543957285a875403154ba92b6b29687958695b49543958273937254ba65b997b592b58795b4959385))).map Grid.toRows)
private def box11985_15_gram23_run0 : Option (Grid 12) := box11985_15_gram23_run0Rows.map Grid.ofRows
private theorem box11985_15_gram23_run0_eq : (box11985_15_gram22_left.bind (run row11985Orientation.signs 32 0x50b8b062403143206054403143204031432042b950b892b6b296b0545042403143204031432042b992b6b296439593724031431064b963a892b6b296b49543957285a875403154ba92b6b29687958695b49543958273937254ba65b997b592b58795b4959385)) = box11985_15_gram23_run0 := by decide +kernel

private def box11985_15_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_15_gram23_run0.bind (run row11985Orientation.signs 19 0x50b8b062403143206054403143204031432042b950b892b6b296b05450424031432040314320))).map Grid.toRows)
private def box11985_15_gram23_run32 : Option (Grid 12) := box11985_15_gram23_run32Rows.map Grid.ofRows
private theorem box11985_15_gram23_run32_eq : (box11985_15_gram23_run0.bind (run row11985Orientation.signs 19 0x50b8b062403143206054403143204031432042b950b892b6b296b05450424031432040314320)) = box11985_15_gram23_run32 := by decide +kernel

private theorem box11985_15_gram23_run : box11985_15_gram22_left.bind (run row11985Orientation.signs 51 0x50b8b062403143206054403143204031432042b950b892b6b296b0545042403143204031432042b992b6b296439593724031431064b963a892b6b296b49543957285a875403154ba92b6b29687958695b49543958273937254ba65b997b592b58795b4959385) = box11985_15_gram23_run32 :=
  run_from_eq row11985Orientation.signs 32 19 0x50b8b062403143206054403143204031432042b950b892b6b296b0545042403143204031432042b992b6b296439593724031431064b963a892b6b296b49543957285a875403154ba92b6b29687958695b49543958273937254ba65b997b592b58795b4959385 box11985_15_gram23_run0_eq (box11985_15_gram23_run32_eq)

private def box11985_15_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_15_gram23_run32 0 0 5 11 (-103826710374963) false).map Grid.toRows)
private def box11985_15_gram23_left : Option (Grid 12) := box11985_15_gram23_leftRows.map Grid.ofRows
private theorem box11985_15_gram23_left_eq : splitChild? row11985Orientation.signs box11985_15_gram23_run32 0 0 5 11 (-103826710374963) false = box11985_15_gram23_left := by decide +kernel

private def box11985_15_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_15_gram23_run32 0 0 5 11 (-103826710374963) true).map Grid.toRows)
private def box11985_15_gram23_right : Option (Grid 12) := box11985_15_gram23_rightRows.map Grid.ofRows
private theorem box11985_15_gram23_right_eq : splitChild? row11985Orientation.signs box11985_15_gram23_run32 0 0 5 11 (-103826710374963) true = box11985_15_gram23_right := by decide +kernel

private def box11985_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_15_gram23_left.bind (run row11985Orientation.signs 14 0x917491727421213074ba42b9329892b6b296a7b597b592b582b5b495))).map Grid.toRows)
private def box11985_15_gram24_run0 : Option (Grid 12) := box11985_15_gram24_run0Rows.map Grid.ofRows
private theorem box11985_15_gram24_run0_eq : (box11985_15_gram23_left.bind (run row11985Orientation.signs 14 0x917491727421213074ba42b9329892b6b296a7b597b592b582b5b495)) = box11985_15_gram24_run0 := by decide +kernel

private theorem box11985_15_gram24_run : box11985_15_gram23_left.bind (run row11985Orientation.signs 14 0x917491727421213074ba42b9329892b6b296a7b597b592b582b5b495) = box11985_15_gram24_run0 :=
  box11985_15_gram24_run0_eq

def box11985_15_gram24 : Tree 12 := .close 14 0x917491727421213074ba42b9329892b6b296a7b597b592b582b5b495
private theorem box11985_15_gram24_checked : box11985_15_gram24.checkToFrom row11985Orientation.signs (fun _ => false) box11985_15_gram23_left = true :=
  Tree.checkToFrom_close_eq box11985_15_gram24_run (by decide +kernel)

private def box11985_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_15_gram23_right.bind (run row11985Orientation.signs 20 0x4031431043a6a3754065a39450645062403163204320a6b965b964b9a9b5a7b5b495605440314320))).map Grid.toRows)
private def box11985_15_gram25_run0 : Option (Grid 12) := box11985_15_gram25_run0Rows.map Grid.ofRows
private theorem box11985_15_gram25_run0_eq : (box11985_15_gram23_right.bind (run row11985Orientation.signs 20 0x4031431043a6a3754065a39450645062403163204320a6b965b964b9a9b5a7b5b495605440314320)) = box11985_15_gram25_run0 := by decide +kernel

private theorem box11985_15_gram25_run : box11985_15_gram23_right.bind (run row11985Orientation.signs 20 0x4031431043a6a3754065a39450645062403163204320a6b965b964b9a9b5a7b5b495605440314320) = box11985_15_gram25_run0 :=
  box11985_15_gram25_run0_eq

def box11985_15_gram25 : Tree 12 := .close 20 0x4031431043a6a3754065a39450645062403163204320a6b965b964b9a9b5a7b5b495605440314320
private theorem box11985_15_gram25_checked : box11985_15_gram25.checkToFrom row11985Orientation.signs (fun _ => false) box11985_15_gram23_right = true :=
  Tree.checkToFrom_close_eq box11985_15_gram25_run (by decide +kernel)

def box11985_15_gram23 : Tree 12 := .split 51 0x50b8b062403143206054403143204031432042b950b892b6b296b0545042403143204031432042b992b6b296439593724031431064b963a892b6b296b49543957285a875403154ba92b6b29687958695b49543958273937254ba65b997b592b58795b4959385 5 11 (-103826710374963) box11985_15_gram24 box11985_15_gram25
private theorem box11985_15_gram23_checked : box11985_15_gram23.checkToFrom row11985Orientation.signs (fun _ => false) box11985_15_gram22_left = true :=
  Tree.checkToFrom_split_eq box11985_15_gram23_run box11985_15_gram23_left_eq box11985_15_gram23_right_eq box11985_15_gram24_checked box11985_15_gram25_checked

private def box11985_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_15_gram22_right.bind (run row11985Orientation.signs 31 0x4095908590a450949064605440314310a0b850b843a69085b0844031431050b863a886954395a085a875b084403165b943a68795b495849563959385a975))).map Grid.toRows)
private def box11985_15_gram26_run0 : Option (Grid 12) := box11985_15_gram26_run0Rows.map Grid.ofRows
private theorem box11985_15_gram26_run0_eq : (box11985_15_gram22_right.bind (run row11985Orientation.signs 31 0x4095908590a450949064605440314310a0b850b843a69085b0844031431050b863a886954395a085a875b084403165b943a68795b495849563959385a975)) = box11985_15_gram26_run0 := by decide +kernel

private theorem box11985_15_gram26_run : box11985_15_gram22_right.bind (run row11985Orientation.signs 31 0x4095908590a450949064605440314310a0b850b843a69085b0844031431050b863a886954395a085a875b084403165b943a68795b495849563959385a975) = box11985_15_gram26_run0 :=
  box11985_15_gram26_run0_eq

def box11985_15_gram26 : Tree 12 := .close 31 0x4095908590a450949064605440314310a0b850b843a69085b0844031431050b863a886954395a085a875b084403165b943a68795b495849563959385a975
private theorem box11985_15_gram26_checked : box11985_15_gram26.checkToFrom row11985Orientation.signs (fun _ => false) box11985_15_gram22_right = true :=
  Tree.checkToFrom_close_eq box11985_15_gram26_run (by decide +kernel)

def box11985_15_gram22 : Tree 12 := .split 9 0xa3758732328054ba53b853b7a7b582b5b495 5 9 (-48633992284263) box11985_15_gram23 box11985_15_gram26
private theorem box11985_15_gram22_checked : box11985_15_gram22.checkToFrom row11985Orientation.signs (fun _ => false) box11985_15_gram21_left = true :=
  Tree.checkToFrom_split_eq box11985_15_gram22_run box11985_15_gram22_left_eq box11985_15_gram22_right_eq box11985_15_gram23_checked box11985_15_gram26_checked

private def box11985_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_15_gram21_right.bind (run row11985Orientation.signs 3 0x8732a7b582b5))).map Grid.toRows)
private def box11985_15_gram27_run0 : Option (Grid 12) := box11985_15_gram27_run0Rows.map Grid.ofRows
private theorem box11985_15_gram27_run0_eq : (box11985_15_gram21_right.bind (run row11985Orientation.signs 3 0x8732a7b582b5)) = box11985_15_gram27_run0 := by decide +kernel

private theorem box11985_15_gram27_run : box11985_15_gram21_right.bind (run row11985Orientation.signs 3 0x8732a7b582b5) = box11985_15_gram27_run0 :=
  box11985_15_gram27_run0_eq

private def box11985_15_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_15_gram27_run0 0 0 5 9 (-48633992284263) false).map Grid.toRows)
private def box11985_15_gram27_left : Option (Grid 12) := box11985_15_gram27_leftRows.map Grid.ofRows
private theorem box11985_15_gram27_left_eq : splitChild? row11985Orientation.signs box11985_15_gram27_run0 0 0 5 9 (-48633992284263) false = box11985_15_gram27_left := by decide +kernel

private def box11985_15_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_15_gram27_run0 0 0 5 9 (-48633992284263) true).map Grid.toRows)
private def box11985_15_gram27_right : Option (Grid 12) := box11985_15_gram27_rightRows.map Grid.ofRows
private theorem box11985_15_gram27_right_eq : splitChild? row11985Orientation.signs box11985_15_gram27_run0 0 0 5 9 (-48633992284263) true = box11985_15_gram27_right := by decide +kernel

private def box11985_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_15_gram27_left.bind (run row11985Orientation.signs 1 0xa975))).map Grid.toRows)
private def box11985_15_gram28_run0 : Option (Grid 12) := box11985_15_gram28_run0Rows.map Grid.ofRows
private theorem box11985_15_gram28_run0_eq : (box11985_15_gram27_left.bind (run row11985Orientation.signs 1 0xa975)) = box11985_15_gram28_run0 := by decide +kernel

private theorem box11985_15_gram28_run : box11985_15_gram27_left.bind (run row11985Orientation.signs 1 0xa975) = box11985_15_gram28_run0 :=
  box11985_15_gram28_run0_eq

private def box11985_15_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_15_gram28_run0 0 0 5 11 (-82698042254575) false).map Grid.toRows)
private def box11985_15_gram28_left : Option (Grid 12) := box11985_15_gram28_leftRows.map Grid.ofRows
private theorem box11985_15_gram28_left_eq : splitChild? row11985Orientation.signs box11985_15_gram28_run0 0 0 5 11 (-82698042254575) false = box11985_15_gram28_left := by decide +kernel

private def box11985_15_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_15_gram28_run0 0 0 5 11 (-82698042254575) true).map Grid.toRows)
private def box11985_15_gram28_right : Option (Grid 12) := box11985_15_gram28_rightRows.map Grid.ofRows
private theorem box11985_15_gram28_right_eq : splitChild? row11985Orientation.signs box11985_15_gram28_run0 0 0 5 11 (-82698042254575) true = box11985_15_gram28_right := by decide +kernel

private def box11985_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_15_gram28_left.bind (run row11985Orientation.signs 5 0x91a453b8a9b5a7b582b5))).map Grid.toRows)
private def box11985_15_gram29_run0 : Option (Grid 12) := box11985_15_gram29_run0Rows.map Grid.ofRows
private theorem box11985_15_gram29_run0_eq : (box11985_15_gram28_left.bind (run row11985Orientation.signs 5 0x91a453b8a9b5a7b582b5)) = box11985_15_gram29_run0 := by decide +kernel

private theorem box11985_15_gram29_run : box11985_15_gram28_left.bind (run row11985Orientation.signs 5 0x91a453b8a9b5a7b582b5) = box11985_15_gram29_run0 :=
  box11985_15_gram29_run0_eq

private def box11985_15_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_15_gram29_run0 0 0 5 9 (-58012802449593) false).map Grid.toRows)
private def box11985_15_gram29_left : Option (Grid 12) := box11985_15_gram29_leftRows.map Grid.ofRows
private theorem box11985_15_gram29_left_eq : splitChild? row11985Orientation.signs box11985_15_gram29_run0 0 0 5 9 (-58012802449593) false = box11985_15_gram29_left := by decide +kernel

private def box11985_15_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_15_gram29_run0 0 0 5 9 (-58012802449593) true).map Grid.toRows)
private def box11985_15_gram29_right : Option (Grid 12) := box11985_15_gram29_rightRows.map Grid.ofRows
private theorem box11985_15_gram29_right_eq : splitChild? row11985Orientation.signs box11985_15_gram29_run0 0 0 5 9 (-58012802449593) true = box11985_15_gram29_right := by decide +kernel

private def box11985_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_15_gram29_left.bind (run row11985Orientation.signs 14 0x2197728592659174213074ba65b9b4a9a9b597b587b5b895b4953295))).map Grid.toRows)
private def box11985_15_gram30_run0 : Option (Grid 12) := box11985_15_gram30_run0Rows.map Grid.ofRows
private theorem box11985_15_gram30_run0_eq : (box11985_15_gram29_left.bind (run row11985Orientation.signs 14 0x2197728592659174213074ba65b9b4a9a9b597b587b5b895b4953295)) = box11985_15_gram30_run0 := by decide +kernel

private theorem box11985_15_gram30_run : box11985_15_gram29_left.bind (run row11985Orientation.signs 14 0x2197728592659174213074ba65b9b4a9a9b597b587b5b895b4953295) = box11985_15_gram30_run0 :=
  box11985_15_gram30_run0_eq

def box11985_15_gram30 : Tree 12 := .close 14 0x2197728592659174213074ba65b9b4a9a9b597b587b5b895b4953295
private theorem box11985_15_gram30_checked : box11985_15_gram30.checkToFrom row11985Orientation.signs (fun _ => false) box11985_15_gram29_left = true :=
  Tree.checkToFrom_close_eq box11985_15_gram30_run (by decide +kernel)

private def box11985_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_15_gram29_right.bind (run row11985Orientation.signs 11 0x219792659174213074ba65b9b4a9a9b597b5b4953295))).map Grid.toRows)
private def box11985_15_gram31_run0 : Option (Grid 12) := box11985_15_gram31_run0Rows.map Grid.ofRows
private theorem box11985_15_gram31_run0_eq : (box11985_15_gram29_right.bind (run row11985Orientation.signs 11 0x219792659174213074ba65b9b4a9a9b597b5b4953295)) = box11985_15_gram31_run0 := by decide +kernel

private theorem box11985_15_gram31_run : box11985_15_gram29_right.bind (run row11985Orientation.signs 11 0x219792659174213074ba65b9b4a9a9b597b5b4953295) = box11985_15_gram31_run0 :=
  box11985_15_gram31_run0_eq

def box11985_15_gram31 : Tree 12 := .close 11 0x219792659174213074ba65b9b4a9a9b597b5b4953295
private theorem box11985_15_gram31_checked : box11985_15_gram31.checkToFrom row11985Orientation.signs (fun _ => false) box11985_15_gram29_right = true :=
  Tree.checkToFrom_close_eq box11985_15_gram31_run (by decide +kernel)

def box11985_15_gram29 : Tree 12 := .split 5 0x91a453b8a9b5a7b582b5 5 9 (-58012802449593) box11985_15_gram30 box11985_15_gram31
private theorem box11985_15_gram29_checked : box11985_15_gram29.checkToFrom row11985Orientation.signs (fun _ => false) box11985_15_gram28_left = true :=
  Tree.checkToFrom_split_eq box11985_15_gram29_run box11985_15_gram29_left_eq box11985_15_gram29_right_eq box11985_15_gram30_checked box11985_15_gram31_checked

private def box11985_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_15_gram28_right.bind (run row11985Orientation.signs 4 0x327091a4a9b5a7b5))).map Grid.toRows)
private def box11985_15_gram32_run0 : Option (Grid 12) := box11985_15_gram32_run0Rows.map Grid.ofRows
private theorem box11985_15_gram32_run0_eq : (box11985_15_gram28_right.bind (run row11985Orientation.signs 4 0x327091a4a9b5a7b5)) = box11985_15_gram32_run0 := by decide +kernel

private theorem box11985_15_gram32_run : box11985_15_gram28_right.bind (run row11985Orientation.signs 4 0x327091a4a9b5a7b5) = box11985_15_gram32_run0 :=
  box11985_15_gram32_run0_eq

private def box11985_15_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_15_gram32_run0 0 0 5 9 (-58012802449593) false).map Grid.toRows)
private def box11985_15_gram32_left : Option (Grid 12) := box11985_15_gram32_leftRows.map Grid.ofRows
private theorem box11985_15_gram32_left_eq : splitChild? row11985Orientation.signs box11985_15_gram32_run0 0 0 5 9 (-58012802449593) false = box11985_15_gram32_left := by decide +kernel

private def box11985_15_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_15_gram32_run0 0 0 5 9 (-58012802449593) true).map Grid.toRows)
private def box11985_15_gram32_right : Option (Grid 12) := box11985_15_gram32_rightRows.map Grid.ofRows
private theorem box11985_15_gram32_right_eq : splitChild? row11985Orientation.signs box11985_15_gram32_run0 0 0 5 9 (-58012802449593) true = box11985_15_gram32_right := by decide +kernel

private def box11985_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_15_gram32_left.bind (run row11985Orientation.signs 10 0x2197729592659174213074ba65b9b4a9a9b597b5))).map Grid.toRows)
private def box11985_15_gram33_run0 : Option (Grid 12) := box11985_15_gram33_run0Rows.map Grid.ofRows
private theorem box11985_15_gram33_run0_eq : (box11985_15_gram32_left.bind (run row11985Orientation.signs 10 0x2197729592659174213074ba65b9b4a9a9b597b5)) = box11985_15_gram33_run0 := by decide +kernel

private theorem box11985_15_gram33_run : box11985_15_gram32_left.bind (run row11985Orientation.signs 10 0x2197729592659174213074ba65b9b4a9a9b597b5) = box11985_15_gram33_run0 :=
  box11985_15_gram33_run0_eq

def box11985_15_gram33 : Tree 12 := .close 10 0x2197729592659174213074ba65b9b4a9a9b597b5
private theorem box11985_15_gram33_checked : box11985_15_gram33.checkToFrom row11985Orientation.signs (fun _ => false) box11985_15_gram32_left = true :=
  Tree.checkToFrom_close_eq box11985_15_gram33_run (by decide +kernel)

private def box11985_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_15_gram32_right.bind (run row11985Orientation.signs 10 0x2197729592659174213074ba65b9b4a9a9b597b5))).map Grid.toRows)
private def box11985_15_gram34_run0 : Option (Grid 12) := box11985_15_gram34_run0Rows.map Grid.ofRows
private theorem box11985_15_gram34_run0_eq : (box11985_15_gram32_right.bind (run row11985Orientation.signs 10 0x2197729592659174213074ba65b9b4a9a9b597b5)) = box11985_15_gram34_run0 := by decide +kernel

private theorem box11985_15_gram34_run : box11985_15_gram32_right.bind (run row11985Orientation.signs 10 0x2197729592659174213074ba65b9b4a9a9b597b5) = box11985_15_gram34_run0 :=
  box11985_15_gram34_run0_eq

def box11985_15_gram34 : Tree 12 := .close 10 0x2197729592659174213074ba65b9b4a9a9b597b5
private theorem box11985_15_gram34_checked : box11985_15_gram34.checkToFrom row11985Orientation.signs (fun _ => false) box11985_15_gram32_right = true :=
  Tree.checkToFrom_close_eq box11985_15_gram34_run (by decide +kernel)

def box11985_15_gram32 : Tree 12 := .split 4 0x327091a4a9b5a7b5 5 9 (-58012802449593) box11985_15_gram33 box11985_15_gram34
private theorem box11985_15_gram32_checked : box11985_15_gram32.checkToFrom row11985Orientation.signs (fun _ => false) box11985_15_gram28_right = true :=
  Tree.checkToFrom_split_eq box11985_15_gram32_run box11985_15_gram32_left_eq box11985_15_gram32_right_eq box11985_15_gram33_checked box11985_15_gram34_checked

def box11985_15_gram28 : Tree 12 := .split 1 0xa975 5 11 (-82698042254575) box11985_15_gram29 box11985_15_gram32
private theorem box11985_15_gram28_checked : box11985_15_gram28.checkToFrom row11985Orientation.signs (fun _ => false) box11985_15_gram27_left = true :=
  Tree.checkToFrom_split_eq box11985_15_gram28_run box11985_15_gram28_left_eq box11985_15_gram28_right_eq box11985_15_gram29_checked box11985_15_gram32_checked

private def box11985_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_15_gram27_right.bind (run row11985Orientation.signs 4 0x817353988795a975))).map Grid.toRows)
private def box11985_15_gram35_run0 : Option (Grid 12) := box11985_15_gram35_run0Rows.map Grid.ofRows
private theorem box11985_15_gram35_run0_eq : (box11985_15_gram27_right.bind (run row11985Orientation.signs 4 0x817353988795a975)) = box11985_15_gram35_run0 := by decide +kernel

private theorem box11985_15_gram35_run : box11985_15_gram27_right.bind (run row11985Orientation.signs 4 0x817353988795a975) = box11985_15_gram35_run0 :=
  box11985_15_gram35_run0_eq

private def box11985_15_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_15_gram35_run0 0 0 5 11 (-82698042254575) false).map Grid.toRows)
private def box11985_15_gram35_left : Option (Grid 12) := box11985_15_gram35_leftRows.map Grid.ofRows
private theorem box11985_15_gram35_left_eq : splitChild? row11985Orientation.signs box11985_15_gram35_run0 0 0 5 11 (-82698042254575) false = box11985_15_gram35_left := by decide +kernel

private def box11985_15_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11985Orientation.signs box11985_15_gram35_run0 0 0 5 11 (-82698042254575) true).map Grid.toRows)
private def box11985_15_gram35_right : Option (Grid 12) := box11985_15_gram35_rightRows.map Grid.ofRows
private theorem box11985_15_gram35_right_eq : splitChild? row11985Orientation.signs box11985_15_gram35_run0 0 0 5 11 (-82698042254575) true = box11985_15_gram35_right := by decide +kernel

private def box11985_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_15_gram35_left.bind (run row11985Orientation.signs 24 0xa75151a881a751a75197a19471949172213074bab49572953295a875926591a4518365b9b4a953b7a9b5a7b597b587b5))).map Grid.toRows)
private def box11985_15_gram36_run0 : Option (Grid 12) := box11985_15_gram36_run0Rows.map Grid.ofRows
private theorem box11985_15_gram36_run0_eq : (box11985_15_gram35_left.bind (run row11985Orientation.signs 24 0xa75151a881a751a75197a19471949172213074bab49572953295a875926591a4518365b9b4a953b7a9b5a7b597b587b5)) = box11985_15_gram36_run0 := by decide +kernel

private theorem box11985_15_gram36_run : box11985_15_gram35_left.bind (run row11985Orientation.signs 24 0xa75151a881a751a75197a19471949172213074bab49572953295a875926591a4518365b9b4a953b7a9b5a7b597b587b5) = box11985_15_gram36_run0 :=
  box11985_15_gram36_run0_eq

def box11985_15_gram36 : Tree 12 := .close 24 0xa75151a881a751a75197a19471949172213074bab49572953295a875926591a4518365b9b4a953b7a9b5a7b597b587b5
private theorem box11985_15_gram36_checked : box11985_15_gram36.checkToFrom row11985Orientation.signs (fun _ => false) box11985_15_gram35_left = true :=
  Tree.checkToFrom_close_eq box11985_15_gram36_run (by decide +kernel)

private def box11985_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_15_gram35_right.bind (run row11985Orientation.signs 19 0x91a7a1947194917491722130321074ba2197b4957295926591a454ba65b9b4a9a9b5a7b597b5))).map Grid.toRows)
private def box11985_15_gram37_run0 : Option (Grid 12) := box11985_15_gram37_run0Rows.map Grid.ofRows
private theorem box11985_15_gram37_run0_eq : (box11985_15_gram35_right.bind (run row11985Orientation.signs 19 0x91a7a1947194917491722130321074ba2197b4957295926591a454ba65b9b4a9a9b5a7b597b5)) = box11985_15_gram37_run0 := by decide +kernel

private theorem box11985_15_gram37_run : box11985_15_gram35_right.bind (run row11985Orientation.signs 19 0x91a7a1947194917491722130321074ba2197b4957295926591a454ba65b9b4a9a9b5a7b597b5) = box11985_15_gram37_run0 :=
  box11985_15_gram37_run0_eq

def box11985_15_gram37 : Tree 12 := .close 19 0x91a7a1947194917491722130321074ba2197b4957295926591a454ba65b9b4a9a9b5a7b597b5
private theorem box11985_15_gram37_checked : box11985_15_gram37.checkToFrom row11985Orientation.signs (fun _ => false) box11985_15_gram35_right = true :=
  Tree.checkToFrom_close_eq box11985_15_gram37_run (by decide +kernel)

def box11985_15_gram35 : Tree 12 := .split 4 0x817353988795a975 5 11 (-82698042254575) box11985_15_gram36 box11985_15_gram37
private theorem box11985_15_gram35_checked : box11985_15_gram35.checkToFrom row11985Orientation.signs (fun _ => false) box11985_15_gram27_right = true :=
  Tree.checkToFrom_split_eq box11985_15_gram35_run box11985_15_gram35_left_eq box11985_15_gram35_right_eq box11985_15_gram36_checked box11985_15_gram37_checked

def box11985_15_gram27 : Tree 12 := .split 3 0x8732a7b582b5 5 9 (-48633992284263) box11985_15_gram28 box11985_15_gram35
private theorem box11985_15_gram27_checked : box11985_15_gram27.checkToFrom row11985Orientation.signs (fun _ => false) box11985_15_gram21_right = true :=
  Tree.checkToFrom_split_eq box11985_15_gram27_run box11985_15_gram27_left_eq box11985_15_gram27_right_eq box11985_15_gram28_checked box11985_15_gram35_checked

def box11985_15_gram21 : Tree 12 := .split 0 0x0 5 11 (-93262376314769) box11985_15_gram22 box11985_15_gram27
private theorem box11985_15_gram21_checked : box11985_15_gram21.checkToFrom row11985Orientation.signs (fun _ => false) box11985_15_gram7_right = true :=
  Tree.checkToFrom_split_eq box11985_15_gram21_run box11985_15_gram21_left_eq box11985_15_gram21_right_eq box11985_15_gram22_checked box11985_15_gram27_checked

def box11985_15_gram7 : Tree 12 := .split 0 0x0 5 9 (-67391612614923) box11985_15_gram8 box11985_15_gram21
private theorem box11985_15_gram7_checked : box11985_15_gram7.checkToFrom row11985Orientation.signs (fun _ => false) box11985_15_gram6_left = true :=
  Tree.checkToFrom_split_eq box11985_15_gram7_run box11985_15_gram7_left_eq box11985_15_gram7_right_eq box11985_15_gram8_checked box11985_15_gram21_checked

private def box11985_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11985_15_gram6_right.bind (run row11985Orientation.signs 2 0xa5b7a7b5))).map Grid.toRows)
private def box11985_15_gram38_run0 : Option (Grid 12) := box11985_15_gram38_run0Rows.map Grid.ofRows
private theorem box11985_15_gram38_run0_eq : (box11985_15_gram6_right.bind (run row11985Orientation.signs 2 0xa5b7a7b5)) = box11985_15_gram38_run0 := by decide +kernel

private theorem box11985_15_gram38_run : box11985_15_gram6_right.bind (run row11985Orientation.signs 2 0xa5b7a7b5) = box11985_15_gram38_run0 :=
  box11985_15_gram38_run0_eq

def box11985_15_gram38 : Tree 12 := .close 2 0xa5b7a7b5
private theorem box11985_15_gram38_checked : box11985_15_gram38.checkToFrom row11985Orientation.signs (fun _ => false) box11985_15_gram6_right = true :=
  Tree.checkToFrom_close_eq box11985_15_gram38_run (by decide +kernel)

def box11985_15_gram6 : Tree 12 := .split 0 0x0 5 11 (-72133708194380) box11985_15_gram7 box11985_15_gram38
private theorem box11985_15_gram6_checked : box11985_15_gram6.checkToFrom row11985Orientation.signs (fun _ => false) box11985_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box11985_15_gram6_run box11985_15_gram6_left_eq box11985_15_gram6_right_eq box11985_15_gram7_checked box11985_15_gram38_checked

def box11985_15_gram2 : Tree 12 := .split 0 0x0 5 9 (-104906853276244) box11985_15_gram3 box11985_15_gram6
private theorem box11985_15_gram2_checked : box11985_15_gram2.checkToFrom row11985Orientation.signs (fun _ => false) box11985_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box11985_15_gram2_run box11985_15_gram2_left_eq box11985_15_gram2_right_eq box11985_15_gram3_checked box11985_15_gram6_checked

def box11985_15_gram0 : Tree 12 := .split 9 0x92b6b276a3b842a6a964b37293726372b072 5 11 (-114391044435157) box11985_15_gram1 box11985_15_gram2
private theorem box11985_15_gram0_checked : box11985_15_gram0.checkToFrom row11985Orientation.signs (fun _ => false) box11985_15_start = true :=
  Tree.checkToFrom_split_eq box11985_15_gram0_run box11985_15_gram0_left_eq box11985_15_gram0_right_eq box11985_15_gram1_checked box11985_15_gram2_checked

def box11985_15 : CoherenceTree 12 := .box box11985_15_gram0

theorem box11985_15_checked : box11985_15.withAngles row11985Pattern row11985Orientation.signs row11985Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11985Pattern) (s := row11985Orientation.signs) (cuts := row11985Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box11985_15_gram0)
    box11985_15_start_eq box11985_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
